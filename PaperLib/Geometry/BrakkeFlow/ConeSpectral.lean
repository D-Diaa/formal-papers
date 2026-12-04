module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Spectral, ODE, Gaussian-Cutoff, and Radial-Cone Optimization Estimates

Under standard Lean axioms, scalar differential-inequality lower bounds, Gaussian blow-up scaling
ratios, Euclidean
Gaussian-weighted smooth cutoff energy estimates, and exact Gamma-function evaluations and
spectral optimization for radial test functions on minimal cones with respect to the drift
Laplacian $L = \Delta - \frac{1}{2} x \cdot \nabla + \frac{1}{2}$.

## Main declarations

- **Exponential growth lower bound**:
  `MeasureTheory.exp_growth_of_hasDerivAt_ge_neg_mul`, `MeasureTheory.exp_growth_witness`,
  `MeasureTheory.exp_growth_not_of_faster_decay`.
- **Gaussian blow-up scaling ratio and Rayleigh divergence**:
  `MeasureTheory.gaussianBlowupRatio`, `MeasureTheory.gaussianBlowupRatio_def`,
  `MeasureTheory.gaussianBlowupRatio_pos`, `MeasureTheory.gaussianBlowupRatio_zero_right`,
  `MeasureTheory.gaussianBlowupRatio_zero_scale`, `MeasureTheory.gaussianBlowupRatio_eq_exp`,
  `MeasureTheory.tendsto_gaussianBlowupRatio_uniform`,
  `MeasureTheory.blowup_rayleigh_tendsto_atBot`.
- **Euclidean Gaussian-weighted cutoff energy vanishing**:
  `MeasureTheory.gaussianRadialCutoff`, `MeasureTheory.gaussianRadialCutoff_def`,
  `MeasureTheory.gaussianRadialCutoff_zero`, `MeasureTheory.contDiff_gaussianRadialCutoff`,
  `MeasureTheory.hasCompactSupport_gaussianRadialCutoff`,
  `MeasureTheory.gaussianRadialCutoff_eq_one_of_norm_le`,
  `MeasureTheory.gaussianRadialCutoff_eq_zero_of_norm_ge`,
  `MeasureTheory.gaussianRadialCutoff_mem_Icc`,
  `MeasureTheory.exists_gaussian_cutoff_rayleigh_lt`, `MeasureTheory.product_rayleigh_lt_add`.
- **Radial cone $L$-operator Rayleigh quotient, Gamma evaluation, and exact optimization**:
  `MeasureTheory.coneRadialRayleigh`, `MeasureTheory.coneRadialRayleigh_def`,
  `MeasureTheory.coneDelta`, `MeasureTheory.coneDelta_def`,
  `MeasureTheory.coneRadialGamma_integral`, `MeasureTheory.coneRadialRayleigh_integral_eq`,
  `MeasureTheory.exists_cone_radial_cutoff_rayleigh_lt`,
  `MeasureTheory.coneRadialRayleigh_ge_neg_one_sub_coneDelta`,
  `MeasureTheory.exists_coneRadialRayleigh_eq_min`, `MeasureTheory.sInf_coneRadialRayleigh_eq`,
  `MeasureTheory.coneRadialRayleigh_unbounded_below`, `MeasureTheory.coneDelta_pos`,
  `MeasureTheory.coneDelta_seven`, `MeasureTheory.tendsto_coneDelta_zero`.
-/

public section

open Filter Set Topology
open scoped ContDiff InnerProductSpace

namespace MeasureTheory

/-! ### 1. Exponential Growth Lower Bound -/

section ExpGrowth

/-- Grönwall lower bound for a continuous function `U : ℝ → ℝ` on `[τ₀, τ₁]` satisfying
`U'(τ) ≥ -μ * U τ` on `(τ₀, τ₁)`. -/
theorem exp_growth_of_hasDerivAt_ge_neg_mul {U : ℝ → ℝ} {μ τ₀ τ₁ : ℝ} (hτ : τ₀ ≤ τ₁)
    (hU_cont : ContinuousOn U (Icc τ₀ τ₁))
    (hU_deriv : ∀ τ ∈ Ioo τ₀ τ₁, ∃ d, HasDerivAt U d τ ∧ -μ * U τ ≤ d) :
    ∀ τ ∈ Icc τ₀ τ₁, Real.exp (-μ * (τ - τ₀)) * U τ₀ ≤ U τ := by
  let f : ℝ → ℝ := fun t ↦ Real.exp (μ * t) * U t
  have hf_deriv : ∀ t ∈ Ioo τ₀ τ₁, ∃ d', HasDerivAt f d' t ∧ 0 ≤ d' := by
    intro t ht
    obtain ⟨d, hd, hge⟩ := hU_deriv t ht
    have hexp : HasDerivAt (fun s ↦ Real.exp (μ * s)) (Real.exp (μ * t) * μ) t := by
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul μ).exp
    refine ⟨Real.exp (μ * t) * μ * U t + Real.exp (μ * t) * d, hexp.mul hd, ?_⟩
    rw [show Real.exp (μ * t) * μ * U t + Real.exp (μ * t) * d =
      Real.exp (μ * t) * (μ * U t + d) by ring]
    exact mul_nonneg (Real.exp_pos _).le (by linarith)
  have hf_mono : MonotoneOn f (Icc τ₀ τ₁) := by
    apply monotoneOn_of_deriv_nonneg (f := f) (convex_Icc τ₀ τ₁)
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hU_cont)
    · intro t ht; rw [interior_Icc] at ht
      obtain ⟨_, hd, _⟩ := hf_deriv t ht
      exact hd.differentiableAt.differentiableWithinAt
    · intro t ht; rw [interior_Icc] at ht
      obtain ⟨_, hd, hnn⟩ := hf_deriv t ht
      rwa [hd.deriv]
  intro τ hτ_mem
  have hmul := mul_le_mul_of_nonneg_left
    (hf_mono (left_mem_Icc.mpr hτ) hτ_mem hτ_mem.1) (Real.exp_pos (-μ * τ)).le
  calc Real.exp (-μ * (τ - τ₀)) * U τ₀ = Real.exp (-μ * τ) * (Real.exp (μ * τ₀) * U τ₀) := by
        rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
    _ ≤ Real.exp (-μ * τ) * (Real.exp (μ * τ) * U τ) := hmul
    _ = U τ := by
        rw [← mul_assoc, ← Real.exp_add, show -μ * τ + μ * τ = 0 by ring, Real.exp_zero, one_mul]

/-- Positive equality witness for `exp_growth_of_hasDerivAt_ge_neg_mul`:
`U τ = Real.exp (-μ * τ)` satisfies the differential inequality and achieves equality. -/
theorem exp_growth_witness (μ τ₀ τ₁ : ℝ) :
    ∃ U : ℝ → ℝ,
      ContinuousOn U (Icc τ₀ τ₁) ∧
      (∀ τ ∈ Ioo τ₀ τ₁, ∃ d, HasDerivAt U d τ ∧ -μ * U τ ≤ d) ∧
      ∀ τ ∈ Icc τ₀ τ₁, Real.exp (-μ * (τ - τ₀)) * U τ₀ = U τ :=
  ⟨fun τ ↦ Real.exp (-μ * τ),
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn,
    fun τ _ ↦ ⟨-μ * Real.exp (-μ * τ),
      by simpa [mul_comm] using ((hasDerivAt_id τ).const_mul (-μ)).exp, le_rfl⟩,
    fun τ _ ↦ by rw [← Real.exp_add]; congr 1; ring⟩

/-- Sharpness witness for `exp_growth_of_hasDerivAt_ge_neg_mul`: when `τ₀ < τ₁`,
`U τ = Real.exp (-(μ + 1) * τ)` decays strictly faster than rate `μ` and violates the lower
bound at `τ₁`. -/
theorem exp_growth_not_of_faster_decay (μ τ₀ τ₁ : ℝ) (hτ : τ₀ < τ₁) :
    ∃ U : ℝ → ℝ,
      ContinuousOn U (Icc τ₀ τ₁) ∧
      (∀ τ ∈ Ioo τ₀ τ₁, ∃ d, HasDerivAt U d τ ∧ -(μ + 1) * U τ ≤ d) ∧
      ¬ ∀ τ ∈ Icc τ₀ τ₁, Real.exp (-μ * (τ - τ₀)) * U τ₀ ≤ U τ := by
  refine ⟨fun τ ↦ Real.exp (-(μ + 1) * τ),
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn,
    fun τ _ ↦ ⟨-(μ + 1) * Real.exp (-(μ + 1) * τ),
      by simpa [mul_comm] using ((hasDerivAt_id τ).const_mul (-(μ + 1))).exp, le_rfl⟩, ?_⟩
  intro hall
  have h1 := hall τ₁ (right_mem_Icc.mpr hτ.le)
  rw [← Real.exp_add] at h1
  exact (Real.exp_lt_exp.mpr (by linarith :
    -(μ + 1) * τ₁ < -μ * (τ₁ - τ₀) + -(μ + 1) * τ₀)).not_ge h1

end ExpGrowth

/-! ### 2. Gaussian Blow-Up Scaling Ratio and Rayleigh Divergence -/

section BlowupRatio

/-- Ratio of the Gaussian weight `exp (-‖·‖² / 4)` at `x + c⁻¹ • y` to its value at `x`. -/
noncomputable def gaussianBlowupRatio {E : Type*} [SeminormedAddCommGroup E] [SMul ℝ E]
    (x : E) (c : ℝ) (y : E) : ℝ :=
  Real.exp ((1 / 4 : ℝ) * ‖x‖ ^ 2) * Real.exp (-(1 / 4 : ℝ) * ‖x + c⁻¹ • y‖ ^ 2)

/-- Definitional unfolding lemma for `gaussianBlowupRatio`. -/
theorem gaussianBlowupRatio_def {E : Type*} [SeminormedAddCommGroup E] [SMul ℝ E]
    (x : E) (c : ℝ) (y : E) :
    gaussianBlowupRatio x c y =
      Real.exp ((1 / 4 : ℝ) * ‖x‖ ^ 2) * Real.exp (-(1 / 4 : ℝ) * ‖x + c⁻¹ • y‖ ^ 2) := by
  rw [gaussianBlowupRatio]

/-- `gaussianBlowupRatio` is strictly positive everywhere. -/
theorem gaussianBlowupRatio_pos {E : Type*} [SeminormedAddCommGroup E] [SMul ℝ E]
    (x : E) (c : ℝ) (y : E) : 0 < gaussianBlowupRatio x c y := by
  rw [gaussianBlowupRatio_def]
  exact mul_pos (Real.exp_pos _) (Real.exp_pos _)

/-- Evaluating `gaussianBlowupRatio` at zero displacement `y = 0` yields `1`. -/
@[simp, grind =]
theorem gaussianBlowupRatio_zero_right {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (x : E) (c : ℝ) : gaussianBlowupRatio x c 0 = 1 := by
  rw [gaussianBlowupRatio_def, smul_zero, add_zero, ← Real.exp_add,
    show (1 / 4 : ℝ) * ‖x‖ ^ 2 + -(1 / 4 : ℝ) * ‖x‖ ^ 2 = 0 by ring, Real.exp_zero]

/-- Evaluating `gaussianBlowupRatio` at zero scale `c = 0` yields `1`. -/
@[simp, grind =]
theorem gaussianBlowupRatio_zero_scale {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (x y : E) : gaussianBlowupRatio x 0 y = 1 := by
  rw [gaussianBlowupRatio_def, inv_zero, zero_smul, add_zero, ← Real.exp_add,
    show (1 / 4 : ℝ) * ‖x‖ ^ 2 + -(1 / 4 : ℝ) * ‖x‖ ^ 2 = 0 by ring, Real.exp_zero]

/-- Explicit inner-product formula for `gaussianBlowupRatio` in a real inner product space. -/
theorem gaussianBlowupRatio_eq_exp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x : E) (c : ℝ) (y : E) :
    gaussianBlowupRatio x c y =
      Real.exp (-(1 / 2 : ℝ) * c⁻¹ * ⟪x, y⟫_ℝ - (1 / 4 : ℝ) * c⁻¹ ^ 2 * ‖y‖ ^ 2) := by
  rw [gaussianBlowupRatio_def, ← Real.exp_add, norm_add_sq_real, inner_smul_right, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs]
  congr 1; ring

/-- Along convergent basepoints `x i → x_inf` and diverging blow-up scales `lam i → +∞`, the
Gaussian blow-up ratio converges uniformly to `1` on every closed ball `closedBall 0 R`. -/
theorem tendsto_gaussianBlowupRatio_uniform {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} {l : Filter ι} {x : ι → E} {x_inf : E} {lam : ι → ℝ} {R : ℝ}
    (hx : Tendsto x l (𝓝 x_inf)) (hlam : Tendsto lam l atTop) (hR : 0 < R) :
    ∀ ε > 0, ∀ᶠ i in l, ∀ y ∈ Metric.closedBall (0 : E) R,
      |gaussianBlowupRatio (x i) (lam i) y - 1| < ε := by
  intro ε hε
  obtain ⟨δ, hδ, hδ_exp⟩ :=
    Metric.continuousAt_iff.mp (Real.continuous_exp.continuousAt (x := (0 : ℝ))) ε hε
  let M : ℝ := ‖x_inf‖ + 1
  let L : ℝ := max 1 (R * (2 * M + R) / (4 * δ) + 1)
  have hx_bd : ∀ᶠ i in l, ‖x i‖ ≤ M :=
    (hx.norm.eventually (Iio_mem_nhds (lt_add_one ‖x_inf‖))).mono fun _ hi ↦ hi.le
  filter_upwards [hx_bd, hlam.eventually (eventually_ge_atTop L)] with i hxi hlami y hy
  have hlam1 : 1 ≤ lam i := le_trans (le_max_left _ _) hlami
  have hlam_pos : 0 < lam i := lt_of_lt_of_le zero_lt_one hlam1
  have hinv_pos : 0 < (lam i)⁻¹ := inv_pos.mpr hlam_pos
  have hinv1 : (lam i)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hlam1
  set z : E := (lam i)⁻¹ • y
  have hz : ‖z‖ ≤ (lam i)⁻¹ * R := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hinv_pos]
    exact mul_le_mul_of_nonneg_left
      (by simpa [Metric.mem_closedBall, dist_zero_right] using hy) hinv_pos.le
  have hdiff : |(1 / 4 : ℝ) * ‖x i‖ ^ 2 + -(1 / 4 : ℝ) * ‖x i + z‖ ^ 2| < δ := by
    rw [show (1 / 4 : ℝ) * ‖x i‖ ^ 2 + -(1 / 4 : ℝ) * ‖x i + z‖ ^ 2 =
        (1 / 4 : ℝ) * ((‖x i‖ - ‖x i + z‖) * (‖x i‖ + ‖x i + z‖)) by ring,
      abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    have hsub : |‖x i‖ - ‖x i + z‖| ≤ (lam i)⁻¹ * R :=
      (abs_norm_sub_norm_le _ _).trans <| by
        simpa [sub_add_eq_sub_sub, sub_self, zero_sub, norm_neg] using hz
    have hsum : |‖x i‖ + ‖x i + z‖| ≤ 2 * M + R := by
      rw [abs_of_nonneg (by positivity)]; nlinarith [norm_add_le (x i) z]
    have hprod : (1 / 4 : ℝ) * (|‖x i‖ - ‖x i + z‖| * |‖x i‖ + ‖x i + z‖|) ≤
        (1 / 4 : ℝ) * (((lam i)⁻¹ * R) * (2 * M + R)) := by gcongr
    have hmul := (div_lt_iff₀ (by positivity : (0 : ℝ) < 4 * δ)).mp
      (by linarith [le_trans (le_max_right 1 (R * (2 * M + R) / (4 * δ) + 1)) hlami] :
        R * (2 * M + R) / (4 * δ) < lam i)
    refine lt_of_le_of_lt hprod ?_
    rw [show (1 / 4 : ℝ) * (((lam i)⁻¹ * R) * (2 * M + R)) =
        R * (2 * M + R) / (4 * lam i) by field_simp,
      div_lt_iff₀ (by positivity : (0 : ℝ) < 4 * lam i)]
    linarith
  rw [gaussianBlowupRatio_def, ← Real.exp_add]
  have hdist := hδ_exp (x := (1 / 4 : ℝ) * ‖x i‖ ^ 2 + -(1 / 4 : ℝ) * ‖x i + z‖ ^ 2)
    (by simpa [Real.dist_eq] using hdiff)
  simpa [Real.dist_eq, Real.exp_zero] using hdist

/-- If `lam → +∞` and `q i ≤ -δ * lam i ^ 2 - 1 / 2` eventually for some `δ > 0`, then
`q → -∞`. -/
theorem blowup_rayleigh_tendsto_atBot {ι : Type*} {l : Filter ι}
    {lam q : ι → ℝ} {δ : ℝ} (hlam : Tendsto lam l atTop) (hδ : 0 < δ)
    (hq : ∀ᶠ i in l, q i ≤ -δ * lam i ^ 2 - 1 / 2) :
    Tendsto q l atBot := by
  have hneg : Tendsto (fun i ↦ -(δ * lam i ^ 2)) l atBot :=
    tendsto_neg_atTop_atBot.comp
      (Tendsto.const_mul_atTop hδ ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hlam))
  have hsub : Tendsto (fun i ↦ -δ * lam i ^ 2 - 1 / 2) l atBot := by
    rw [show (fun i ↦ -δ * lam i ^ 2 - 1 / 2) = fun i ↦ -(δ * lam i ^ 2) + -(1 / 2 : ℝ) from
      funext fun _ ↦ by ring]
    exact hneg.atBot_add tendsto_const_nhds
  exact tendsto_atBot_mono' l hq hsub

end BlowupRatio

/-! ### 3. Euclidean Gaussian-Weighted Cutoff Energy Vanishing -/

section GaussianCutoff

/-- Smooth radial cutoff on `EuclideanSpace ℝ (Fin ℓ)` equal to `1` on `closedBall 0 R` and `0`
for `‖y‖ ≥ √2 * R`. -/
noncomputable def gaussianRadialCutoff (ℓ : ℕ) (R : ℝ) (y : EuclideanSpace ℝ (Fin ℓ)) : ℝ :=
  Real.smoothTransition (2 - ‖y‖ ^ 2 / R ^ 2)

/-- Definitional unfolding lemma for `gaussianRadialCutoff`. -/
theorem gaussianRadialCutoff_def (ℓ : ℕ) (R : ℝ) (y : EuclideanSpace ℝ (Fin ℓ)) :
    gaussianRadialCutoff ℓ R y = Real.smoothTransition (2 - ‖y‖ ^ 2 / R ^ 2) := by
  rw [gaussianRadialCutoff]

/-- `gaussianRadialCutoff ℓ R` equals `1` at the origin `0`. -/
@[simp, grind =]
theorem gaussianRadialCutoff_zero (ℓ : ℕ) (R : ℝ) : gaussianRadialCutoff ℓ R 0 = 1 := by
  rw [gaussianRadialCutoff_def, norm_zero, zero_pow two_ne_zero, zero_div, sub_zero]
  exact Real.smoothTransition.one_of_one_le (by norm_num)

/-- `gaussianRadialCutoff ℓ R` is infinitely smooth on `EuclideanSpace ℝ (Fin ℓ)`. -/
theorem contDiff_gaussianRadialCutoff (ℓ : ℕ) (R : ℝ) :
    ContDiff ℝ ∞ (gaussianRadialCutoff ℓ R) :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub ((contDiff_norm_sq ℝ).div_const (R ^ 2)))

/-- `gaussianRadialCutoff ℓ R` takes values in `[0, 1]`. -/
theorem gaussianRadialCutoff_mem_Icc (ℓ : ℕ) (R : ℝ) (y : EuclideanSpace ℝ (Fin ℓ)) :
    gaussianRadialCutoff ℓ R y ∈ Icc 0 1 := by
  rw [gaussianRadialCutoff_def]
  exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- `gaussianRadialCutoff ℓ R` equals `1` on the closed ball of radius `R`. -/
theorem gaussianRadialCutoff_eq_one_of_norm_le {ℓ : ℕ} {R : ℝ} (hR : 0 < R)
    {y : EuclideanSpace ℝ (Fin ℓ)} (hy : ‖y‖ ≤ R) :
    gaussianRadialCutoff ℓ R y = 1 := by
  rw [gaussianRadialCutoff_def]
  have hdiv : ‖y‖ ^ 2 / R ^ 2 ≤ 1 :=
    (div_le_one (sq_pos_of_pos hR)).mpr (pow_le_pow_left₀ (norm_nonneg y) hy 2)
  exact Real.smoothTransition.one_of_one_le (by linarith)

/-- `gaussianRadialCutoff ℓ R` vanishes for `‖y‖ ≥ √2 * R`. -/
theorem gaussianRadialCutoff_eq_zero_of_norm_ge {ℓ : ℕ} {R : ℝ} (hR : 0 < R)
    {y : EuclideanSpace ℝ (Fin ℓ)} (hy : Real.sqrt 2 * R ≤ ‖y‖) :
    gaussianRadialCutoff ℓ R y = 0 := by
  rw [gaussianRadialCutoff_def]
  have hsq : 2 * R ^ 2 ≤ ‖y‖ ^ 2 := by
    have h1 := pow_le_pow_left₀ (by positivity) hy 2
    rwa [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at h1
  have hdiv : 2 ≤ ‖y‖ ^ 2 / R ^ 2 := (le_div_iff₀ (sq_pos_of_pos hR)).mpr hsq
  exact Real.smoothTransition.zero_of_nonpos (by linarith)

/-- `gaussianRadialCutoff ℓ R` has compact support for every `R > 0`. -/
theorem hasCompactSupport_gaussianRadialCutoff {ℓ : ℕ} {R : ℝ} (hR : 0 < R) :
    HasCompactSupport (gaussianRadialCutoff ℓ R) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (Real.sqrt 2 * R)) ?_
  intro y hy
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hgt
  exact hy (gaussianRadialCutoff_eq_zero_of_norm_ge hR (le_of_not_ge hgt))

private lemma deriv_smoothTransition_eq_zero_of_not_mem_Ioo {t : ℝ} (ht : t ∉ Ioo (0 : ℝ) 1) :
    deriv Real.smoothTransition t = 0 := by
  have hdiff : DifferentiableAt ℝ Real.smoothTransition t :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero).differentiableAt
  rcases le_or_gt t 0 with hle | hgt
  · have hEq : EqOn Real.smoothTransition (fun _ ↦ (0 : ℝ)) (Iic 0) :=
      fun _ hs ↦ Real.smoothTransition.zero_of_nonpos hs
    exact (uniqueDiffOn_Iic 0 t hle).eq_deriv _ hdiff.hasDerivAt.hasDerivWithinAt
      ((hasDerivWithinAt_const t (Iic 0) (0 : ℝ)).congr hEq (hEq hle))
  · have hge : 1 ≤ t := by by_contra hlt; exact ht ⟨hgt, lt_of_not_ge hlt⟩
    have hEq : EqOn Real.smoothTransition (fun _ ↦ (1 : ℝ)) (Ici 1) :=
      fun _ hs ↦ Real.smoothTransition.one_of_one_le hs
    exact (uniqueDiffOn_Ici 1 t hge).eq_deriv _ hdiff.hasDerivAt.hasDerivWithinAt
      ((hasDerivWithinAt_const t (Ici 1) (1 : ℝ)).congr hEq (hEq hge))

private lemma exists_bound_deriv_smoothTransition :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, |deriv Real.smoothTransition t| ≤ M := by
  have hcont : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv (by simp)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) 1) hcont.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun t ↦ ?_⟩
  by_cases ht : t ∈ Ioo (0 : ℝ) 1
  · exact le_trans (by simpa [Real.norm_eq_abs] using hM t (Ioo_subset_Icc_self ht))
      (le_max_left _ _)
  · rw [deriv_smoothTransition_eq_zero_of_not_mem_Ioo ht, abs_zero]; exact le_max_right _ _

private lemma integrable_gaussian_euclideanSpace (ℓ : ℕ) :
    Integrable (fun y : EuclideanSpace ℝ (Fin ℓ) ↦ Real.exp (-(1 / 4 : ℝ) * ‖y‖ ^ 2)) := by
  rw [← (PiLp.volume_preserving_toLp (Fin ℓ)).integrable_comp_emb
    (MeasurableEquiv.toLp 2 _).measurableEmbedding]
  refine (Integrable.fintype_prod
    (f := fun (_ : Fin ℓ) (t : ℝ) ↦ Real.exp (-(1 / 4 : ℝ) * t ^ 2))
    (fun _ ↦ integrable_exp_neg_mul_sq (by norm_num))).congr (Eventually.of_forall fun v ↦ ?_)
  simp only [Function.comp_def, ← Real.exp_sum, ← Finset.mul_sum]
  congr 2; rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]

private lemma norm_fderiv_gaussianRadialCutoff_le {ℓ : ℕ} {R M : ℝ} (hR : 0 < R) (hM : 0 ≤ M)
    (hM_bd : ∀ t : ℝ, |deriv Real.smoothTransition t| ≤ M) (y : EuclideanSpace ℝ (Fin ℓ)) :
    ‖fderiv ℝ (gaussianRadialCutoff ℓ R) y‖ ≤ 4 * M / R := by
  by_cases hy : Real.sqrt 2 * R < ‖y‖
  · have hzero : gaussianRadialCutoff ℓ R =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hy] with z hz
      exact gaussianRadialCutoff_eq_zero_of_norm_ge hR hz.le
    rw [hzero.fderiv_eq, fderiv_const_apply, norm_zero]; positivity
  · have hy_le : ‖y‖ ≤ 2 * R := by
      have h1 : ‖y‖ ≤ Real.sqrt 2 * R := le_of_not_gt hy
      have h2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      nlinarith
    have hg : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin ℓ) ↦ 2 - ‖z‖ ^ 2 / R ^ 2)
        (-(R ^ 2)⁻¹ • ((2 : ℝ) • innerSL ℝ y)) y := by
      have hsq : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin ℓ) ↦ ‖z‖ ^ 2)
          ((2 : ℝ) • innerSL ℝ y) y := by
        have h0 := (hasStrictFDerivAt_norm_sq y).hasFDerivAt
        rwa [← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_ofNat] at h0
      have hdiv : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin ℓ) ↦ ‖z‖ ^ 2 / R ^ 2)
          ((R ^ 2)⁻¹ • ((2 : ℝ) • innerSL ℝ y)) y := by
        simpa [div_eq_inv_mul] using hsq.const_mul (R ^ 2)⁻¹
      simpa only [zero_sub, neg_smul] using hdiv.const_sub (2 : ℝ)
    have hs : HasDerivAt Real.smoothTransition
        (deriv Real.smoothTransition (2 - ‖y‖ ^ 2 / R ^ 2)) (2 - ‖y‖ ^ 2 / R ^ 2) :=
      ((Real.smoothTransition.contDiff (n := 1)).differentiable
        one_ne_zero).differentiableAt.hasDerivAt
    have hcomp : HasFDerivAt (gaussianRadialCutoff ℓ R)
        (deriv Real.smoothTransition (2 - ‖y‖ ^ 2 / R ^ 2) •
          (-(R ^ 2)⁻¹ • ((2 : ℝ) • innerSL ℝ y))) y := by
      rw [show gaussianRadialCutoff ℓ R =
          fun z : EuclideanSpace ℝ (Fin ℓ) ↦ Real.smoothTransition (2 - ‖z‖ ^ 2 / R ^ 2) from
        funext (gaussianRadialCutoff_def ℓ R)]
      exact hs.comp_hasFDerivAt y hg
    rw [hcomp.fderiv, norm_smul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_neg, abs_inv, abs_of_pos (sq_pos_of_pos hR),
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hinner_le : ‖innerSL ℝ y‖ ≤ ‖y‖ :=
      (ContinuousLinearMap.opNorm_le_iff (norm_nonneg y)).mpr fun v ↦ by
        simpa [innerSL_apply_apply] using abs_real_inner_le_norm y v
    have hstep :
        |deriv Real.smoothTransition (2 - ‖y‖ ^ 2 / R ^ 2)| *
            ((R ^ 2)⁻¹ * (2 * ‖innerSL ℝ y‖)) ≤ M * ((R ^ 2)⁻¹ * (2 * (2 * R))) := by
      gcongr
      · exact hM_bd _
      · exact le_trans hinner_le hy_le
    refine le_trans hstep (le_of_eq ?_)
    field_simp; ring

/-- For every dimension `ℓ` and tolerance `ε > 0`, there exists a smooth compactly supported
cutoff `χ` on `EuclideanSpace ℝ (Fin ℓ)` with strictly positive Gaussian $L^2$ norm and
Gaussian-weighted Dirichlet Rayleigh quotient strictly below `ε`. -/
theorem exists_gaussian_cutoff_rayleigh_lt (ℓ : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ χ : EuclideanSpace ℝ (Fin ℓ) → ℝ,
      ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      0 < ∫ y, χ y ^ 2 * Real.exp (-(1 / 4 : ℝ) * ‖y‖ ^ 2) ∧
      (∫ y, ‖fderiv ℝ χ y‖ ^ 2 * Real.exp (-(1 / 4 : ℝ) * ‖y‖ ^ 2)) /
        (∫ y, χ y ^ 2 * Real.exp (-(1 / 4 : ℝ) * ‖y‖ ^ 2)) < ε := by
  obtain ⟨M, hM, hM_bd⟩ := exists_bound_deriv_smoothTransition
  let w : EuclideanSpace ℝ (Fin ℓ) → ℝ := fun y ↦ Real.exp (-(1 / 4 : ℝ) * ‖y‖ ^ 2)
  have hw_cont : Continuous w :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_norm.pow 2))
  have hw_int : Integrable w := integrable_gaussian_euclideanSpace ℓ
  set Z : ℝ := ∫ y, w y
  set B : Set (EuclideanSpace ℝ (Fin ℓ)) := Metric.closedBall 0 1
  set D₀ : ℝ := ∫ y in B, w y
  have hD₀_pos : 0 < D₀ := by
    have hvol_pos : 0 < volume B :=
      lt_of_lt_of_le (Metric.measure_ball_pos volume 0 zero_lt_one)
        (measure_mono Metric.ball_subset_closedBall)
    have hvol_ne_top : volume B ≠ ⊤ :=
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin ℓ)) 1).measure_lt_top.ne
    have hle : ∫ _ in B, Real.exp (-(1 / 4 : ℝ)) ≤ D₀ := by
      refine setIntegral_mono_on (integrableOn_const (hs := hvol_ne_top))
        hw_int.integrableOn measurableSet_closedBall fun y hy ↦ ?_
      have hy1 : ‖y‖ ≤ 1 := by simpa [B, Metric.mem_closedBall, dist_zero_right] using hy
      exact Real.exp_le_exp.mpr (by nlinarith [norm_nonneg y])
    have hconst : ∫ _ in B, Real.exp (-(1 / 4 : ℝ)) =
        (volume B).toReal * Real.exp (-(1 / 4 : ℝ)) := by
      rw [setIntegral_const, smul_eq_mul, Measure.real_def]
    exact lt_of_lt_of_le
      (by rw [hconst]; exact mul_pos (ENNReal.toReal_pos hvol_pos.ne' hvol_ne_top) (Real.exp_pos _))
      hle
  have hZ_nonneg : 0 ≤ Z := integral_nonneg fun _ ↦ (Real.exp_pos _).le
  let R : ℝ := max 1 (16 * M ^ 2 * Z / (D₀ * ε) + 1)
  have hR_ge_one : 1 ≤ R := le_max_left _ _
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR_ge_one
  have hden_int : Integrable (fun y ↦ gaussianRadialCutoff ℓ R y ^ 2 * w y) := by
    refine hw_int.mono' (((contDiff_gaussianRadialCutoff ℓ R).continuous.pow 2).mul
      hw_cont).aestronglyMeasurable (Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
    have hmem := gaussianRadialCutoff_mem_Icc ℓ R y
    have hsq : gaussianRadialCutoff ℓ R y ^ 2 ≤ 1 := by nlinarith [hmem.1, hmem.2]
    exact mul_le_of_le_one_left (Real.exp_pos _).le hsq
  have hD₀_le : D₀ ≤ ∫ y, gaussianRadialCutoff ℓ R y ^ 2 * w y := by
    calc D₀ = ∫ y in B, gaussianRadialCutoff ℓ R y ^ 2 * w y := by
          refine setIntegral_congr_fun measurableSet_closedBall fun y hy ↦ ?_
          have hy_le : ‖y‖ ≤ R := le_trans
            (by simpa [B, Metric.mem_closedBall, dist_zero_right] using hy) hR_ge_one
          rw [gaussianRadialCutoff_eq_one_of_norm_le hR_pos hy_le, one_pow, one_mul]
      _ ≤ _ := setIntegral_le_integral hden_int
            (Eventually.of_forall fun _ ↦ mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
  have hpw : ∀ y, ‖fderiv ℝ (gaussianRadialCutoff ℓ R) y‖ ^ 2 * w y ≤ (4 * M / R) ^ 2 * w y :=
    fun y ↦ mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (norm_fderiv_gaussianRadialCutoff_le hR_pos hM hM_bd y) 2)
      (Real.exp_pos _).le
  have hnum_int : Integrable (fun y ↦ ‖fderiv ℝ (gaussianRadialCutoff ℓ R) y‖ ^ 2 * w y) := by
    have hfc : Continuous (fderiv ℝ (gaussianRadialCutoff ℓ R)) :=
      ((contDiff_gaussianRadialCutoff ℓ R).of_le
        (by simp : (1 : WithTop ℕ∞) ≤ ∞)).continuous_fderiv (by simp)
    refine (hw_int.const_mul ((4 * M / R) ^ 2)).mono'
      ((hfc.norm.pow 2).mul hw_cont).aestronglyMeasurable (Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
    exact hpw y
  have hnum_le : ∫ y, ‖fderiv ℝ (gaussianRadialCutoff ℓ R) y‖ ^ 2 * w y ≤ (4 * M / R) ^ 2 * Z := by
    rw [← integral_const_mul]; exact integral_mono hnum_int (hw_int.const_mul _) hpw
  refine ⟨gaussianRadialCutoff ℓ R, contDiff_gaussianRadialCutoff ℓ R,
    hasCompactSupport_gaussianRadialCutoff hR_pos, lt_of_lt_of_le hD₀_pos hD₀_le, ?_⟩
  refine lt_of_le_of_lt (div_le_div₀ (by positivity) hnum_le hD₀_pos hD₀_le) ?_
  have hR_sq : R ≤ R ^ 2 := by nlinarith
  have hR_gt : 16 * M ^ 2 * Z / (D₀ * ε) < R := by
    linarith [le_max_right (1 : ℝ) (16 * M ^ 2 * Z / (D₀ * ε) + 1)]
  have hmul := (div_lt_iff₀ (mul_pos hD₀_pos hε)).mp hR_gt
  rw [show ((4 * M / R) ^ 2 * Z) / D₀ = 16 * M ^ 2 * Z / (D₀ * R ^ 2) by field_simp; ring,
    div_lt_iff₀ (mul_pos hD₀_pos (sq_pos_of_pos hR_pos))]
  nlinarith [mul_pos hD₀_pos hε]

/-- Product Rayleigh quotient additivity bound. -/
theorem product_rayleigh_lt_add {A B G_num G_den ε : ℝ} (hB : 0 < B) (hG : 0 < G_den)
    (hε : G_num / G_den < ε) :
    (A * G_den + B * G_num) / (B * G_den) < A / B + ε := by
  rw [show (A * G_den + B * G_num) / (B * G_den) = A / B + G_num / G_den by
    field_simp [hB.ne', hG.ne']]
  linarith

end GaussianCutoff

/-! ### 4. Radial Cone $L$-Operator Rayleigh Quotient, Gamma Evaluation, and Optimization -/

section ConeSpectral

/-- Rayleigh quotient of the radial power test function `r ↦ r ^ α` for the cone drift operator
$L$ in dimension `n`, evaluated via the Euler Gamma identity. -/
noncomputable def coneRadialRayleigh (n : ℕ) (α : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ((α ^ 2 - 2 * α - 2 * (n : ℝ) + 3) / ((n : ℝ) + 2 * α - 2))

/-- Definitional unfolding lemma for `coneRadialRayleigh`. -/
theorem coneRadialRayleigh_def (n : ℕ) (α : ℝ) :
    coneRadialRayleigh n α =
      (1 / 2 : ℝ) * ((α ^ 2 - 2 * α - 2 * (n : ℝ) + 3) / ((n : ℝ) + 2 * α - 2)) := by
  rw [coneRadialRayleigh]

/-- Spectral gap defect `δ(n)` determining the exact infimum `-1 - coneDelta n` of
`coneRadialRayleigh n` for `n ≥ 7`. -/
noncomputable def coneDelta (n : ℕ) : ℝ :=
  (1 / 4 : ℝ) *
    (Real.sqrt ((n : ℝ) ^ 2 - 8 * (n : ℝ) + 16) - Real.sqrt ((n : ℝ) ^ 2 - 8 * (n : ℝ) + 8))

/-- Definitional unfolding lemma for `coneDelta`. -/
theorem coneDelta_def (n : ℕ) :
    coneDelta n =
      (1 / 4 : ℝ) *
        (Real.sqrt ((n : ℝ) ^ 2 - 8 * (n : ℝ) + 16) -
          Real.sqrt ((n : ℝ) ^ 2 - 8 * (n : ℝ) + 8)) := by
  rw [coneDelta]

private lemma integrableOn_exp_neg_quarter_sq_mul_rpow {q : ℝ} (hq : -1 < q) :
    IntegrableOn (fun r : ℝ ↦ Real.exp (-(1 / 4 : ℝ) * r ^ 2) * r ^ q) (Ioi 0) :=
  (integrableOn_rpow_mul_exp_neg_mul_sq (b := (1 / 4 : ℝ)) (by norm_num) hq).congr_fun
    (fun _ _ ↦ by ring) measurableSet_Ioi

private lemma integral_exp_neg_quarter_sq_mul_rpow {s : ℝ} (hs : 0 < s) :
    ∫ r in Ioi (0 : ℝ), Real.exp (-(1 / 4 : ℝ) * r ^ 2) * r ^ (s - 1) =
      2 ^ (s - 1) * Real.Gamma (s / 2) := by
  have hgam := integral_rpow_mul_exp_neg_mul_rpow (p := (2 : ℝ)) (q := s - 1) (b := (1 / 4 : ℝ))
    two_pos (by linarith) (by norm_num)
  have hlhs :
      ∫ r in Ioi (0 : ℝ), Real.exp (-(1 / 4 : ℝ) * r ^ 2) * r ^ (s - 1) =
        ∫ r in Ioi (0 : ℝ), r ^ (s - 1) * Real.exp (-(1 / 4 : ℝ) * r ^ (2 : ℝ)) :=
    setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ by rw [mul_comm, Real.rpow_two]
  rw [hlhs, hgam, show s - 1 + 1 = s by ring]
  have hpow : ((1 / 4 : ℝ) ^ (-s / 2)) * (1 / 2 : ℝ) = (2 : ℝ) ^ (s - 1) := by
    rw [show (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℝ) by norm_num,
      show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) by norm_num,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1; ring
  rw [hpow]

/-- Exact Gamma-function evaluation of the radial Gaussian weight integral on `(0, ∞)`. -/
theorem coneRadialGamma_integral (n : ℕ) {α : ℝ} (hα : (2 - (n : ℝ)) / 2 < α) :
    ∫ r in Ioi (0 : ℝ), Real.exp (-(1 / 4 : ℝ) * r ^ 2) * r ^ ((n : ℝ) + 2 * α - 1) =
      2 ^ ((n : ℝ) + 2 * α - 1) * Real.Gamma (((n : ℝ) + 2 * α) / 2) :=
  integral_exp_neg_quarter_sq_mul_rpow (s := (n : ℝ) + 2 * α) (by linarith)

/-- Exact evaluation of the radial cone quadratic form on `r ↦ r ^ α` in terms of
`coneRadialRayleigh n α`. -/
theorem coneRadialRayleigh_integral_eq (n : ℕ) {α : ℝ} (hα : (2 - (n : ℝ)) / 2 < α) :
    ∫ r in Ioi (0 : ℝ),
        ((α ^ 2 - ((n : ℝ) - 1)) * r ^ (-2 : ℝ) - 1 / 2) *
          Real.exp (-(1 / 4 : ℝ) * r ^ 2) * r ^ ((n : ℝ) + 2 * α - 1) =
      coneRadialRayleigh n α *
        ∫ r in Ioi (0 : ℝ),
          Real.exp (-(1 / 4 : ℝ) * r ^ 2) * r ^ ((n : ℝ) + 2 * α - 1) := by
  have hs0 : 0 < (n : ℝ) + 2 * α - 2 := by linarith
  have hint0 := integrableOn_exp_neg_quarter_sq_mul_rpow (q := (n : ℝ) + 2 * α - 3) (by linarith)
  have hint1 := integrableOn_exp_neg_quarter_sq_mul_rpow (q := (n : ℝ) + 2 * α - 1) (by linarith)
  have hsplit :
      ∫ r in Ioi (0 : ℝ),
          ((α ^ 2 - ((n : ℝ) - 1)) * r ^ (-2 : ℝ) - 1 / 2) *
            Real.exp (-(1 / 4 : ℝ) * r ^ 2) * r ^ ((n : ℝ) + 2 * α - 1) =
        (α ^ 2 - ((n : ℝ) - 1)) *
            (∫ r in Ioi (0 : ℝ), Real.exp (-(1 / 4 : ℝ) * r ^ 2) * r ^ ((n : ℝ) + 2 * α - 3)) -
          (1 / 2 : ℝ) *
            (∫ r in Ioi (0 : ℝ), Real.exp (-(1 / 4 : ℝ) * r ^ 2) * r ^ ((n : ℝ) + 2 * α - 1)) := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_sub (hint0.const_mul _) (hint1.const_mul _)]
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    have hrp : r ^ (-2 : ℝ) * r ^ ((n : ℝ) + 2 * α - 1) = r ^ ((n : ℝ) + 2 * α - 3) := by
      rw [← Real.rpow_add hr]; congr 1; ring
    have heq :
        ((α ^ 2 - ((n : ℝ) - 1)) * r ^ (-2 : ℝ) - 1 / 2) *
          Real.exp (-(1 / 4 : ℝ) * r ^ 2) * r ^ ((n : ℝ) + 2 * α - 1) =
        (α ^ 2 - ((n : ℝ) - 1)) * Real.exp (-(1 / 4 : ℝ) * r ^ 2) *
            (r ^ (-2 : ℝ) * r ^ ((n : ℝ) + 2 * α - 1)) -
          (1 / 2 : ℝ) * (Real.exp (-(1 / 4 : ℝ) * r ^ 2) * r ^ ((n : ℝ) + 2 * α - 1)) := by ring
    rw [heq, hrp]; ring
  rw [hsplit,
    show ∫ r in Ioi (0 : ℝ), Real.exp (-(1 / 4 : ℝ) * r ^ 2) * r ^ ((n : ℝ) + 2 * α - 3) =
        2 ^ ((n : ℝ) + 2 * α - 3) * Real.Gamma (((n : ℝ) + 2 * α - 2) / 2) by
      simpa only [show (n : ℝ) + 2 * α - 2 - 1 = (n : ℝ) + 2 * α - 3 by ring] using
        integral_exp_neg_quarter_sq_mul_rpow (s := (n : ℝ) + 2 * α - 2) hs0,
    coneRadialGamma_integral n hα, coneRadialRayleigh_def,
    show Real.Gamma (((n : ℝ) + 2 * α) / 2) =
        (((n : ℝ) + 2 * α - 2) / 2) * Real.Gamma (((n : ℝ) + 2 * α - 2) / 2) by
      rw [show ((n : ℝ) + 2 * α) / 2 = ((n : ℝ) + 2 * α - 2) / 2 + 1 by ring,
        Real.Gamma_add_one (by linarith)],
    show (2 : ℝ) ^ ((n : ℝ) + 2 * α - 1) = 4 * (2 : ℝ) ^ ((n : ℝ) + 2 * α - 3) by
      rw [show (n : ℝ) + 2 * α - 1 = 2 + ((n : ℝ) + 2 * α - 3) by ring,
        Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; norm_num]
  set P := (2 : ℝ) ^ ((n : ℝ) + 2 * α - 3) * Real.Gamma (((n : ℝ) + 2 * α - 2) / 2)
  set D := (n : ℝ) + 2 * α - 2
  calc (α ^ 2 - ((n : ℝ) - 1)) * P -
        1 / 2 * (4 * (2 : ℝ) ^ ((n : ℝ) + 2 * α - 3) * (D / 2 * Real.Gamma (D / 2)))
      = (α ^ 2 - 2 * α - 2 * (n : ℝ) + 3) * P := by dsimp [P, D]; ring
    _ = ((α ^ 2 - 2 * α - 2 * (n : ℝ) + 3) * (D / D)) * P := by rw [div_self hs0.ne', mul_one]
    _ = _ := by dsimp [P]; ring

private noncomputable def radialCutoff (ε r : ℝ) : ℝ :=
  Real.smoothTransition ((r - ε) / ε) * Real.smoothTransition (2 - ε * r)

private lemma contDiff_radialCutoff (ε : ℝ) : ContDiff ℝ ∞ (radialCutoff ε) :=
  (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const ε)).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id)))

private lemma radialCutoff_mem_Icc (ε r : ℝ) : radialCutoff ε r ∈ Icc 0 1 :=
  ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _), by
    dsimp [radialCutoff]
    nlinarith [Real.smoothTransition.nonneg ((r - ε) / ε),
      Real.smoothTransition.le_one ((r - ε) / ε), Real.smoothTransition.nonneg (2 - ε * r),
      Real.smoothTransition.le_one (2 - ε * r)]⟩

private lemma radialCutoff_eq_zero_of_le {ε r : ℝ} (hε : 0 < ε) (hr : r ≤ ε) :
    radialCutoff ε r = 0 := by
  have h0 : (r - ε) / ε ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le
  simp [radialCutoff, Real.smoothTransition.zero_of_nonpos h0]

private lemma radialCutoff_eq_zero_of_ge {ε r : ℝ} (hε : 0 < ε) (hr : 2 / ε ≤ r) :
    radialCutoff ε r = 0 := by
  have h0 : 2 - ε * r ≤ 0 := by linarith [(div_le_iff₀ hε).mp hr]
  simp [radialCutoff, Real.smoothTransition.zero_of_nonpos h0]

private lemma radialCutoff_eq_one_of_mem {ε r : ℝ} (hε : 0 < ε) (hr1 : 2 * ε ≤ r)
    (hr2 : r ≤ 1 / ε) : radialCutoff ε r = 1 := by
  have h1 : 1 ≤ (r - ε) / ε := (one_le_div hε).mpr (by linarith)
  have h2 : 1 ≤ 2 - ε * r := by linarith [(le_div_iff₀ hε).mp hr2]
  simp [radialCutoff, Real.smoothTransition.one_of_one_le h1,
    Real.smoothTransition.one_of_one_le h2]

private lemma abs_deriv_radialCutoff_le {M ε r : ℝ} (hM : 0 ≤ M)
    (hM_bd : ∀ t : ℝ, |deriv Real.smoothTransition t| ≤ M) (hε : 0 < ε) (hr : 0 < r) :
    |deriv (radialCutoff ε) r| ≤ 4 * M / r := by
  let s := Real.smoothTransition
  have hs_diff : Differentiable ℝ s :=
    (Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero
  have hprod : HasDerivAt (radialCutoff ε)
      (deriv s ((r - ε) / ε) * ε⁻¹ * s (2 - ε * r) +
        s ((r - ε) / ε) * (deriv s (2 - ε * r) * (-ε))) r :=
    ((hs_diff _).hasDerivAt.comp r (by simpa [div_eq_mul_inv] using
        ((hasDerivAt_id r).sub_const ε).mul_const ε⁻¹)).mul
      ((hs_diff _).hasDerivAt.comp r (by simpa using
        ((hasDerivAt_id r).const_mul ε).const_sub (2 : ℝ)))
  rw [hprod.deriv]
  have hb1 : |deriv s ((r - ε) / ε) * ε⁻¹| ≤ 2 * M / r := by
    by_cases hmem : (r - ε) / ε ∈ Ioo (0 : ℝ) 1
    · have hinv : ε⁻¹ ≤ 2 / r := by
        rw [inv_eq_one_div, div_le_div_iff₀ hε hr]; linarith [(div_lt_one hε).mp hmem.2]
      rw [abs_mul, abs_inv, abs_of_pos hε]
      exact (mul_le_mul (hM_bd _) hinv (inv_pos.mpr hε).le hM).trans (by ring_nf; rfl)
    · rw [deriv_smoothTransition_eq_zero_of_not_mem_Ioo hmem, zero_mul, abs_zero]; positivity
  have hb2 : |deriv s (2 - ε * r) * (-ε)| ≤ 2 * M / r := by
    by_cases hmem : 2 - ε * r ∈ Ioo (0 : ℝ) 1
    · have hε_le : ε ≤ 2 / r := (le_div_iff₀ hr).mpr (by linarith [hmem.1])
      rw [abs_mul, abs_neg, abs_of_pos hε]
      exact (mul_le_mul (hM_bd _) hε_le hε.le hM).trans (by ring_nf; rfl)
    · rw [deriv_smoothTransition_eq_zero_of_not_mem_Ioo hmem, zero_mul, abs_zero]; positivity
  have hs_le : ∀ t, |s t| ≤ 1 := fun t ↦ by
    rw [abs_of_nonneg (Real.smoothTransition.nonneg t)]; exact Real.smoothTransition.le_one t
  calc _ ≤ |deriv s ((r - ε) / ε) * ε⁻¹| * |s (2 - ε * r)| +
        |s ((r - ε) / ε)| * |deriv s (2 - ε * r) * (-ε)| := by
        simpa [abs_mul] using abs_add_le
          (deriv s ((r - ε) / ε) * ε⁻¹ * s (2 - ε * r))
          (s ((r - ε) / ε) * (deriv s (2 - ε * r) * (-ε)))
    _ ≤ (2 * M / r) * 1 + 1 * (2 * M / r) := by
          have := hs_le ((r - ε) / ε); have := hs_le (2 - ε * r); gcongr
    _ = 4 * M / r := by ring

private lemma contDiff_radialTest (α ε : ℝ) (hε : 0 < ε) :
    ContDiff ℝ ∞ (fun r : ℝ ↦ radialCutoff ε r * r ^ α) := by
  rw [contDiff_iff_contDiffAt]
  intro r
  rcases lt_or_ge r ε with hr | hr
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hr] with t ht
    rw [radialCutoff_eq_zero_of_le hε ht.le, zero_mul]
  · exact (contDiff_radialCutoff ε).contDiffAt.mul
      (Real.contDiffAt_rpow_const_of_ne (lt_of_lt_of_le hε hr).ne')

private lemma support_radialTest_subset_Icc (α ε : ℝ) (hε : 0 < ε) :
    Function.support (fun r : ℝ ↦ radialCutoff ε r * r ^ α) ⊆ Icc ε (2 / ε) := by
  intro r hr
  by_contra hnot
  rcases lt_or_ge r ε with h1 | h1
  · exact hr (by simp [radialCutoff_eq_zero_of_le hε h1.le])
  · exact hr (by simp [radialCutoff_eq_zero_of_ge hε (lt_of_not_ge fun h2 ↦ hnot ⟨h1, h2⟩).le])

private lemma rpow_sq_mul_pow_sub_one {n : ℕ} (hn : 2 ≤ n) {β r : ℝ} (hr : 0 < r) :
    (r ^ β) ^ 2 * r ^ (n - 1) = r ^ ((n : ℝ) + 2 * β - 1) := by
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  rw [← Real.rpow_natCast r (n - 1), hcast, sq, ← Real.rpow_add hr, ← Real.rpow_add hr]
  congr 1; ring

private lemma radialCutoff_eventuallyEq_one {r : ℝ} (hr : 0 < r) :
    ∃ K : ℕ, ∀ k ≥ K, radialCutoff (1 / ((k : ℝ) + 3)) =ᶠ[𝓝 r] fun _ ↦ (1 : ℝ) := by
  obtain ⟨K, hK⟩ := exists_nat_gt (max (4 / r) (2 * r))
  refine ⟨K, fun k hk ↦ ?_⟩
  have hk_gt : max (4 / r) (2 * r) < (k : ℝ) + 3 := by linarith [Nat.cast_le (α := ℝ).mpr hk]
  have h1 : 2 * (1 / ((k : ℝ) + 3)) < r := by
    have h2 := (div_lt_iff₀ hr).mp (lt_of_le_of_lt (le_max_left _ _) hk_gt)
    rw [mul_one_div, div_lt_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 3)]; linarith
  have h2 : r < 1 / (1 / ((k : ℝ) + 3)) := by
    rw [one_div_one_div]; linarith [lt_of_le_of_lt (le_max_right _ _) hk_gt]
  filter_upwards [isOpen_Ioo.mem_nhds ⟨h1, h2⟩] with t ht
  exact radialCutoff_eq_one_of_mem (by positivity) ht.1.le ht.2.le

private lemma tendsto_radialTest_den {n : ℕ} (hn : 2 ≤ n) {α : ℝ} (hα : (2 - (n : ℝ)) / 2 < α) :
    Tendsto
      (fun k : ℕ ↦ ∫ r in Ioi (0 : ℝ),
        (radialCutoff (1 / ((k : ℝ) + 3)) r * r ^ α) ^ 2 *
          Real.exp (-(1 / 4 : ℝ) * r ^ 2) * r ^ (n - 1))
      atTop
      (𝓝 (∫ r in Ioi (0 : ℝ), Real.exp (-(1 / 4 : ℝ) * r ^ 2) * r ^ ((n : ℝ) + 2 * α - 1))) := by
  refine tendsto_integral_of_dominated_convergence _ (fun k ↦ ?_)
    (integrableOn_exp_neg_quarter_sq_mul_rpow (q := (n : ℝ) + 2 * α - 1) (by linarith))
    (fun k ↦ ?_) ?_
  · exact ((((contDiff_radialTest α (1 / ((k : ℝ) + 3)) (by positivity)).continuous.pow 2).mul
      (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2)))).mul
      (continuous_pow (n - 1))).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hmem := radialCutoff_mem_Icc (1 / ((k : ℝ) + 3)) r
    have hsq : radialCutoff (1 / ((k : ℝ) + 3)) r ^ 2 ≤ 1 := by nlinarith [hmem.1, hmem.2]
    rw [Real.norm_eq_abs, abs_of_nonneg
        (mul_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) (pow_nonneg hr.le _)),
      show (radialCutoff (1 / ((k : ℝ) + 3)) r * r ^ α) ^ 2 *
          Real.exp (-(1 / 4 : ℝ) * r ^ 2) * r ^ (n - 1) =
        radialCutoff (1 / ((k : ℝ) + 3)) r ^ 2 *
          (Real.exp (-(1 / 4 : ℝ) * r ^ 2) * r ^ ((n : ℝ) + 2 * α - 1)) by
        rw [mul_pow, ← rpow_sq_mul_pow_sub_one hn hr]; ring]
    exact mul_le_of_le_one_left
      (mul_nonneg (Real.exp_pos _).le (Real.rpow_pos_of_pos hr _).le) hsq
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    obtain ⟨K, hK⟩ := radialCutoff_eventuallyEq_one hr
    refine tendsto_atTop_of_eventually_const (i₀ := K) fun k hk ↦ ?_
    rw [(hK k hk).self_of_nhds, one_mul, ← rpow_sq_mul_pow_sub_one hn hr]; ring

private lemma tendsto_radialTest_num {n : ℕ} (hn : 2 ≤ n) {α : ℝ} (hα : (2 - (n : ℝ)) / 2 < α) :
    let w : ℕ → ℝ → ℝ := fun k r ↦ radialCutoff (1 / ((k : ℝ) + 3)) r * r ^ α
    Tendsto
      (fun k : ℕ ↦ ∫ r in Ioi (0 : ℝ),
        (deriv (w k) r ^ 2 - (((n : ℝ) - 1) * r ^ (-2 : ℝ) + 1 / 2) * w k r ^ 2) *
          Real.exp (-(1 / 4 : ℝ) * r ^ 2) * r ^ (n - 1))
      atTop
      (𝓝 (∫ r in Ioi (0 : ℝ),
        ((α ^ 2 - ((n : ℝ) - 1)) * r ^ (-2 : ℝ) - 1 / 2) *
          Real.exp (-(1 / 4 : ℝ) * r ^ 2) * r ^ ((n : ℝ) + 2 * α - 1))) := by
  intro w
  obtain ⟨M, hM, hM_bd⟩ := exists_bound_deriv_smoothTransition
  have hw_deriv : ∀ k : ℕ, ∀ r : ℝ, 0 < r →
      deriv (w k) r = deriv (radialCutoff (1 / ((k : ℝ) + 3))) r * r ^ α +
        radialCutoff (1 / ((k : ℝ) + 3)) r * (α * r ^ (α - 1)) := fun k r hr ↦
    (((contDiff_radialCutoff _).differentiable (by simp)).differentiableAt.hasDerivAt.mul
      (Real.hasDerivAt_rpow_const (Or.inl hr.ne'))).deriv
  refine tendsto_integral_of_dominated_convergence
    (fun r : ℝ ↦
      ((4 * M + |α|) ^ 2 + ((n : ℝ) - 1)) *
          (Real.exp (-(1 / 4 : ℝ) * r ^ 2) * r ^ ((n : ℝ) + 2 * α - 3)) +
        (1 / 2 : ℝ) * (Real.exp (-(1 / 4 : ℝ) * r ^ 2) * r ^ ((n : ℝ) + 2 * α - 1)))
    (fun k ↦ ?_)
    (((integrableOn_exp_neg_quarter_sq_mul_rpow (by linarith)).const_mul _).add
      ((integrableOn_exp_neg_quarter_sq_mul_rpow (by linarith)).const_mul _)) (fun k ↦ ?_) ?_
  · have hc := contDiff_radialTest α (1 / ((k : ℝ) + 3)) (by positivity)
    have hcd := (hc.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).continuous_deriv (by simp)
    exact ((((hcd.measurable.pow_const 2).sub
      (((measurable_const.mul (measurable_id.pow_const _)).add measurable_const).mul
        (hc.continuous.measurable.pow_const 2))).mul
      (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2))).measurable).mul
      (continuous_pow (n - 1)).measurable).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hmem := radialCutoff_mem_Icc (1 / ((k : ℝ) + 3)) r
    have hdw_abs : |deriv (w k) r| ≤ (4 * M + |α|) * r ^ (α - 1) := by
      rw [hw_deriv k r hr]
      have hdb := abs_deriv_radialCutoff_le hM hM_bd (by positivity : 0 < 1 / ((k : ℝ) + 3)) hr
      have habs : |radialCutoff (1 / ((k : ℝ) + 3)) r| ≤ 1 := by
        rw [abs_of_nonneg hmem.1]; exact hmem.2
      have hp1 := Real.rpow_pos_of_pos hr α; have hp2 := Real.rpow_pos_of_pos hr (α - 1)
      calc _ ≤ |deriv (radialCutoff (1 / ((k : ℝ) + 3))) r| * r ^ α +
              |radialCutoff (1 / ((k : ℝ) + 3)) r| * (|α| * r ^ (α - 1)) := by
            simpa [abs_mul, abs_of_pos hp1, abs_of_pos hp2] using abs_add_le
              (deriv (radialCutoff (1 / ((k : ℝ) + 3))) r * r ^ α)
              (radialCutoff (1 / ((k : ℝ) + 3)) r * (α * r ^ (α - 1)))
        _ ≤ (4 * M / r) * r ^ α + 1 * (|α| * r ^ (α - 1)) := by gcongr
        _ = (4 * M + |α|) * r ^ (α - 1) := by
            rw [div_mul_eq_mul_div, mul_div_assoc, Real.rpow_sub hr, Real.rpow_one]; ring
    have hdw_sq : deriv (w k) r ^ 2 ≤ (4 * M + |α|) ^ 2 * (r ^ (α - 1)) ^ 2 := by
      have h1 := pow_le_pow_left₀ (abs_nonneg _) hdw_abs 2; rwa [sq_abs, mul_pow] at h1
    have hn1 : 0 ≤ (n : ℝ) - 1 := by have : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn; linarith
    have hw_sq : w k r ^ 2 ≤ (r ^ α) ^ 2 := by
      have hsq : radialCutoff (1 / ((k : ℝ) + 3)) r ^ 2 ≤ 1 := by nlinarith [hmem.1, hmem.2]
      dsimp [w]; rw [mul_pow]; exact mul_le_of_le_one_left (sq_nonneg _) hsq
    have hr_rel : r ^ (-2 : ℝ) * (r ^ α) ^ 2 = (r ^ (α - 1)) ^ 2 := by
      rw [sq, sq, ← Real.rpow_add hr, ← Real.rpow_add hr, ← Real.rpow_add hr]; congr 1; ring
    have hcoeff : 0 ≤ ((n : ℝ) - 1) * r ^ (-2 : ℝ) + 1 / 2 := by
      have := (Real.rpow_pos_of_pos hr (-2 : ℝ)).le; positivity
    have hmain : |deriv (w k) r ^ 2 - (((n : ℝ) - 1) * r ^ (-2 : ℝ) + 1 / 2) * w k r ^ 2| ≤
        ((4 * M + |α|) ^ 2 + ((n : ℝ) - 1)) * (r ^ (α - 1)) ^ 2 + (1 / 2 : ℝ) * (r ^ α) ^ 2 := by
      have hprod := mul_le_mul_of_nonneg_left hw_sq hcoeff
      calc _ ≤ |deriv (w k) r ^ 2| + |(((n : ℝ) - 1) * r ^ (-2 : ℝ) + 1 / 2) * w k r ^ 2| :=
            abs_sub _ _
        _ = deriv (w k) r ^ 2 + (((n : ℝ) - 1) * r ^ (-2 : ℝ) + 1 / 2) * w k r ^ 2 := by
            rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg (mul_nonneg hcoeff (sq_nonneg _))]
        _ ≤ (4 * M + |α|) ^ 2 * (r ^ (α - 1)) ^ 2 +
              (((n : ℝ) - 1) * r ^ (-2 : ℝ) + 1 / 2) * (r ^ α) ^ 2 := by linarith
        _ = _ := by rw [add_mul, mul_assoc, hr_rel]; ring
    have hwt : 0 ≤ Real.exp (-(1 / 4 : ℝ) * r ^ 2) * r ^ (n - 1) :=
      mul_nonneg (Real.exp_pos _).le (pow_nonneg hr.le _)
    have hrsub : (r ^ (α - 1)) ^ 2 * r ^ (n - 1) = r ^ ((n : ℝ) + 2 * α - 3) := by
      simpa only [show (n : ℝ) + 2 * (α - 1) - 1 = (n : ℝ) + 2 * α - 3 by ring] using
        rpow_sq_mul_pow_sub_one hn (β := α - 1) hr
    rw [Real.norm_eq_abs, mul_assoc, abs_mul, abs_of_nonneg hwt]
    calc _ ≤ (((4 * M + |α|) ^ 2 + ((n : ℝ) - 1)) * (r ^ (α - 1)) ^ 2 +
              (1 / 2 : ℝ) * (r ^ α) ^ 2) *
            (Real.exp (-(1 / 4 : ℝ) * r ^ 2) * r ^ (n - 1)) :=
          mul_le_mul_of_nonneg_right hmain hwt
      _ = _ := by rw [← hrsub, ← rpow_sq_mul_pow_sub_one hn hr]; ring
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    obtain ⟨K, hK⟩ := radialCutoff_eventuallyEq_one hr
    refine tendsto_atTop_of_eventually_const (i₀ := K) fun k hk ↦ ?_
    have hcut_eq := hK k hk
    have hdw_r : deriv (w k) r = α * r ^ (α - 1) := by
      rw [hw_deriv k r hr, hcut_eq.deriv_eq, deriv_const, hcut_eq.self_of_nhds,
        zero_mul, zero_add, one_mul]
    have hr_rel : (r ^ (α - 1)) ^ 2 = r ^ (-2 : ℝ) * (r ^ α) ^ 2 := by
      rw [sq, sq, ← Real.rpow_add hr, ← Real.rpow_add hr, ← Real.rpow_add hr]; congr 1; ring
    dsimp [w]
    rw [hdw_r, hcut_eq.self_of_nhds, one_mul, mul_pow, hr_rel, ← rpow_sq_mul_pow_sub_one hn hr]
    ring

/-- Smooth compactly supported radial test functions supported in `(0, ∞)` achieve Rayleigh
quotients arbitrarily close to `coneRadialRayleigh n α`. -/
theorem exists_cone_radial_cutoff_rayleigh_lt {n : ℕ} (hn : 2 ≤ n) {α : ℝ}
    (hα : (2 - (n : ℝ)) / 2 < α) {η : ℝ} (hη : 0 < η) :
    ∃ w : ℝ → ℝ,
      ContDiff ℝ ∞ w ∧ HasCompactSupport w ∧ tsupport w ⊆ Ioi 0 ∧
      0 < ∫ r in Ioi (0 : ℝ),
            w r ^ 2 * Real.exp (-(1 / 4 : ℝ) * r ^ 2) * r ^ (n - 1) ∧
      (∫ r in Ioi (0 : ℝ),
        (deriv w r ^ 2 - (((n : ℝ) - 1) * r ^ (-2 : ℝ) + 1 / 2) * w r ^ 2) *
          Real.exp (-(1 / 4 : ℝ) * r ^ 2) * r ^ (n - 1)) /
      (∫ r in Ioi (0 : ℝ),
        w r ^ 2 * Real.exp (-(1 / 4 : ℝ) * r ^ 2) * r ^ (n - 1)) <
      coneRadialRayleigh n α + η := by
  let w : ℕ → ℝ → ℝ := fun k r ↦ radialCutoff (1 / ((k : ℝ) + 3)) r * r ^ α
  have hden := tendsto_radialTest_den hn hα
  have hnum := tendsto_radialTest_num hn hα
  have hden_pos :
      0 < ∫ r in Ioi (0 : ℝ), Real.exp (-(1 / 4 : ℝ) * r ^ 2) * r ^ ((n : ℝ) + 2 * α - 1) := by
    rw [coneRadialGamma_integral n hα]
    exact mul_pos (Real.rpow_pos_of_pos two_pos _) (Real.Gamma_pos_of_pos (by linarith))
  have hquot := hnum.div hden hden_pos.ne'
  rw [coneRadialRayleigh_integral_eq n hα, mul_div_cancel_right₀ _ hden_pos.ne'] at hquot
  obtain ⟨k, hk_pos, hk_lt⟩ :=
    ((hden.eventually (Ioi_mem_nhds hden_pos)).and
      (hquot.eventually
        (Iio_mem_nhds (by linarith : coneRadialRayleigh n α < coneRadialRayleigh n α + η)))).exists
  have heps : 0 < 1 / ((k : ℝ) + 3) := by positivity
  exact ⟨w k, contDiff_radialTest α _ heps,
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc
      (support_radialTest_subset_Icc α _ heps),
    (closure_minimal (support_radialTest_subset_Icc α _ heps) isClosed_Icc).trans
      (fun _ hr ↦ lt_of_lt_of_le heps hr.1), hk_pos, hk_lt⟩

private lemma coneRadialRayleigh_eq_amgm (n : ℕ) {α : ℝ} (hα : (2 - (n : ℝ)) / 2 < α) :
    let u := (n : ℝ) + 2 * α - 2
    coneRadialRayleigh n α = (u + ((n : ℝ) ^ 2 - 8 * (n : ℝ) + 8) / u) / 8 - (n : ℝ) / 4 := by
  intro u
  have hu : u ≠ 0 := by dsimp [u]; linarith
  rw [coneRadialRayleigh_def]
  change (1 / 2 : ℝ) * ((α ^ 2 - 2 * α - 2 * (n : ℝ) + 3) / u) =
    (u + ((n : ℝ) ^ 2 - 8 * (n : ℝ) + 8) / u) / 8 - (n : ℝ) / 4
  field_simp [hu]; dsimp [u]; ring

private lemma neg_one_sub_coneDelta_eq {n : ℕ} (hn : 7 ≤ n) :
    -1 - coneDelta n = Real.sqrt ((n : ℝ) ^ 2 - 8 * (n : ℝ) + 8) / 4 - (n : ℝ) / 4 := by
  have hn' : (7 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
  rw [coneDelta_def, show (n : ℝ) ^ 2 - 8 * (n : ℝ) + 16 = ((n : ℝ) - 4) ^ 2 by ring,
    Real.sqrt_sq (by linarith)]
  ring

/-- For `n ≥ 7`, `coneRadialRayleigh n α` is bounded below by `-1 - coneDelta n` on
`((2 - n) / 2, ∞)`. -/
theorem coneRadialRayleigh_ge_neg_one_sub_coneDelta {n : ℕ} (hn : 7 ≤ n) {α : ℝ}
    (hα : (2 - (n : ℝ)) / 2 < α) :
    -1 - coneDelta n ≤ coneRadialRayleigh n α := by
  have hn' : (7 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
  have hc_nonneg : 0 ≤ (n : ℝ) ^ 2 - 8 * (n : ℝ) + 8 := by nlinarith
  set u : ℝ := (n : ℝ) + 2 * α - 2
  have hu : 0 < u := by dsimp [u]; linarith
  rw [coneRadialRayleigh_eq_amgm n hα, neg_one_sub_coneDelta_eq hn]
  have hamgm : 2 * Real.sqrt ((n : ℝ) ^ 2 - 8 * (n : ℝ) + 8) ≤
      u + ((n : ℝ) ^ 2 - 8 * (n : ℝ) + 8) / u := by
    rw [show u + ((n : ℝ) ^ 2 - 8 * (n : ℝ) + 8) / u =
        (u ^ 2 + ((n : ℝ) ^ 2 - 8 * (n : ℝ) + 8)) / u by field_simp [hu.ne'],
      le_div_iff₀ hu]
    nlinarith [sq_nonneg (u - Real.sqrt ((n : ℝ) ^ 2 - 8 * (n : ℝ) + 8)), Real.sq_sqrt hc_nonneg]
  linarith

/-- For `n ≥ 7`, the minimum `-1 - coneDelta n` of `coneRadialRayleigh n` is attained in
`((2 - n) / 2, ∞)`. -/
theorem exists_coneRadialRayleigh_eq_min {n : ℕ} (hn : 7 ≤ n) :
    ∃ α > (2 - (n : ℝ)) / 2, coneRadialRayleigh n α = -1 - coneDelta n := by
  have hn' : (7 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
  have hc_pos : 0 < (n : ℝ) ^ 2 - 8 * (n : ℝ) + 8 := by nlinarith
  set u₀ : ℝ := Real.sqrt ((n : ℝ) ^ 2 - 8 * (n : ℝ) + 8)
  have hu₀_pos : 0 < u₀ := Real.sqrt_pos.mpr hc_pos
  refine ⟨(2 - (n : ℝ) + u₀) / 2, by linarith, ?_⟩
  rw [coneRadialRayleigh_eq_amgm n (by linarith), neg_one_sub_coneDelta_eq hn,
    show (n : ℝ) + 2 * ((2 - (n : ℝ) + u₀) / 2) - 2 = u₀ by ring,
    show (n : ℝ) ^ 2 - 8 * (n : ℝ) + 8 = u₀ ^ 2 from (Real.sq_sqrt hc_pos.le).symm,
    Real.sqrt_sq hu₀_pos.le]
  field_simp [hu₀_pos.ne']; ring

/-- For `n ≥ 7`, the infimum of `coneRadialRayleigh n` over `((2 - n) / 2, ∞)` equals
`-1 - coneDelta n`. -/
theorem sInf_coneRadialRayleigh_eq {n : ℕ} (hn : 7 ≤ n) :
    sInf (coneRadialRayleigh n '' Ioi ((2 - (n : ℝ)) / 2)) = -1 - coneDelta n := by
  obtain ⟨α₀, hα₀, hmin⟩ := exists_coneRadialRayleigh_eq_min hn
  exact le_antisymm
    (csInf_le ⟨-1 - coneDelta n, by rintro _ ⟨α, hα, rfl⟩; exact
      coneRadialRayleigh_ge_neg_one_sub_coneDelta hn hα⟩ ⟨α₀, hα₀, hmin⟩)
    (le_csInf ⟨coneRadialRayleigh n α₀, α₀, hα₀, rfl⟩ <| by
      rintro _ ⟨α, hα, rfl⟩; exact coneRadialRayleigh_ge_neg_one_sub_coneDelta hn hα)

/-- For `2 ≤ n ≤ 6`, `coneRadialRayleigh n` is unbounded below on `((2 - n) / 2, ∞)`. -/
theorem coneRadialRayleigh_unbounded_below {n : ℕ} (hn2 : 2 ≤ n) (hn6 : n ≤ 6) (M : ℝ) :
    ∃ α > (2 - (n : ℝ)) / 2, coneRadialRayleigh n α < M := by
  have hc_le : (n : ℝ) ^ 2 - 8 * (n : ℝ) + 8 ≤ -4 := by
    have h2 : (2 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn2
    have h6 : (n : ℝ) ≤ 6 := Nat.cast_le.mpr hn6
    nlinarith
  let K : ℝ := max (-M) 0 + 1
  have hK : 1 ≤ K := by dsimp [K]; linarith [le_max_right (-M) 0]
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one hK
  let u : ℝ := 1 / (2 * K)
  have hu_pos : 0 < u := by positivity
  have hu_le : u ≤ 1 / 2 := by
    dsimp [u]; rw [div_le_div_iff₀ (by positivity) two_pos]; linarith
  let α : ℝ := (2 - (n : ℝ) + u) / 2
  have hα : (2 - (n : ℝ)) / 2 < α := by dsimp [α]; linarith
  refine ⟨α, hα, ?_⟩
  rw [coneRadialRayleigh_eq_amgm n hα, show (n : ℝ) + 2 * α - 2 = u by dsimp [α]; ring]
  have hterm : ((n : ℝ) ^ 2 - 8 * (n : ℝ) + 8) / u ≤ -4 / u :=
    div_le_div_of_nonneg_right hc_le hu_pos.le
  have h4u : -4 / u = -8 * K := by dsimp [u]; field_simp [hK_pos.ne']; ring
  have hMK : -M ≤ K - 1 := by dsimp [K]; linarith [le_max_left (-M) 0]
  have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  linarith

/-- For `n ≥ 7`, the spectral defect `coneDelta n` is strictly positive. -/
theorem coneDelta_pos {n : ℕ} (hn : 7 ≤ n) : 0 < coneDelta n := by
  have hn' : (7 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
  rw [coneDelta_def]
  have hsqrt := Real.sqrt_lt_sqrt (by nlinarith)
    (by linarith : (n : ℝ) ^ 2 - 8 * (n : ℝ) + 8 < (n : ℝ) ^ 2 - 8 * (n : ℝ) + 16)
  linarith

/-- In the critical dimension `n = 7`, `coneDelta 7 = 1 / 2`. -/
theorem coneDelta_seven : coneDelta 7 = 1 / 2 := by
  rw [coneDelta_def]
  rw [show ((7 : ℕ) : ℝ) ^ 2 - 8 * ((7 : ℕ) : ℝ) + 16 = 3 ^ 2 by norm_num,
    show ((7 : ℕ) : ℝ) ^ 2 - 8 * ((7 : ℕ) : ℝ) + 8 = 1 ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num), Real.sqrt_sq (by norm_num)]
  norm_num

/-- The spectral defect `coneDelta n` tends to `0` as `n → ∞`. -/
theorem tendsto_coneDelta_zero : Tendsto coneDelta atTop (𝓝 0) := by
  have hnonneg : ∀ᶠ n : ℕ in atTop, 0 ≤ coneDelta n := by
    filter_upwards [eventually_ge_atTop 7] with n hn; exact (coneDelta_pos hn).le
  have hupper : ∀ᶠ n : ℕ in atTop, coneDelta n ≤ 2 / ((n : ℝ) - 4) := by
    filter_upwards [eventually_ge_atTop 7] with n hn
    have hn' : (7 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    set s1 := Real.sqrt ((n : ℝ) ^ 2 - 8 * (n : ℝ) + 16)
    set s2 := Real.sqrt ((n : ℝ) ^ 2 - 8 * (n : ℝ) + 8)
    have hsq16 : s1 = (n : ℝ) - 4 := by
      dsimp [s1]
      rw [show (n : ℝ) ^ 2 - 8 * (n : ℝ) + 16 = ((n : ℝ) - 4) ^ 2 by ring,
        Real.sqrt_sq (by linarith)]
    have hsum_ge : (n : ℝ) - 4 ≤ s1 + s2 := by
      linarith [Real.sqrt_nonneg ((n : ℝ) ^ 2 - 8 * (n : ℝ) + 8)]
    have hsum_pos : 0 < s1 + s2 := by linarith
    have hdiff : (s1 - s2) * (s1 + s2) = 8 := by
      nlinarith [Real.sq_sqrt (show 0 ≤ (n : ℝ) ^ 2 - 8 * (n : ℝ) + 16 by nlinarith),
        Real.sq_sqrt (show 0 ≤ (n : ℝ) ^ 2 - 8 * (n : ℝ) + 8 by nlinarith)]
    have hrat : coneDelta n = 2 / (s1 + s2) := by
      rw [coneDelta_def]
      change (1 / 4 : ℝ) * (s1 - s2) = 2 / (s1 + s2)
      rw [eq_div_iff hsum_pos.ne']
      linarith
    rw [hrat]
    exact div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) (by linarith) hsum_ge
  exact squeeze_zero' hnonneg hupper
    (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))

end ConeSpectral

end MeasureTheory
