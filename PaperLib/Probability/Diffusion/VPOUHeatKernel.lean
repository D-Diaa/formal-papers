module

public import PaperLib.Analysis.Sobolev.WeightedSpace.Basic
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
public import TauCeti.Analysis.PDE.HeatKernel.Basic

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.PDE.HeatKernel.Derivatives

/-!
# Variance-Preserving Ornstein–Uhlenbeck Heat Kernel and Fokker–Planck Equation

Develops the variance-preserving Ornstein–Uhlenbeck (VP-OU) transition density on a
finite-dimensional real inner product space `E`, built on `TauCeti.heatKernel`, together with
weighted and marginal VP-OU densities, marginal probability measures via
`MeasureTheory.weightedLebesgue`, Gaussian tail and polynomial moment bounds, differentiation
under the integral sign, and the forward Fokker–Planck partial differential equation.

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

namespace ProbabilityTheory

open Filter MeasureTheory Real Set TauCeti
open scoped ContDiff ENNReal Gradient InnerProductSpace Laplacian MeasureTheory
  RealInnerProductSpace Topology

/-! ### VP-OU schedule coefficients -/

section Schedule

/-- Mean contraction coefficient `m(τ) = exp(-τ)` of the variance-preserving OU process. -/
def vpouMeanCoeff (τ : ℝ) : ℝ := Real.exp (-τ)

/-- Defining formula for `vpouMeanCoeff`. -/
theorem vpouMeanCoeff_def : vpouMeanCoeff = fun τ ↦ Real.exp (-τ) := by rfl

/-- Pointwise evaluation of `vpouMeanCoeff`. -/
@[simp] theorem vpouMeanCoeff_apply (τ : ℝ) : vpouMeanCoeff τ = Real.exp (-τ) := by rfl

/-- At `τ = 0`, the VP-OU mean coefficient equals `1`. -/
theorem vpouMeanCoeff_zero : vpouMeanCoeff 0 = 1 := by simp [vpouMeanCoeff_apply]

/-- The VP-OU mean coefficient is strictly positive everywhere. -/
theorem vpouMeanCoeff_pos (τ : ℝ) : 0 < vpouMeanCoeff τ := by
  rw [vpouMeanCoeff_apply]
  exact Real.exp_pos (-τ)

/-- The VP-OU mean coefficient is nonnegative everywhere. -/
theorem vpouMeanCoeff_nonneg (τ : ℝ) : 0 ≤ vpouMeanCoeff τ := (vpouMeanCoeff_pos τ).le

/-- For `τ ≥ 0`, the VP-OU mean coefficient is at most `1`. -/
theorem vpouMeanCoeff_le_one {τ : ℝ} (hτ : 0 ≤ τ) : vpouMeanCoeff τ ≤ 1 := by
  rw [vpouMeanCoeff_apply, Real.exp_le_one_iff]
  linarith

/-- Derivative of `vpouMeanCoeff`: `m'(τ) = -m(τ)`. -/
theorem hasDerivAt_vpouMeanCoeff (τ : ℝ) : HasDerivAt vpouMeanCoeff (-vpouMeanCoeff τ) τ := by
  rw [vpouMeanCoeff_def]
  have h := (hasDerivAt_id τ).neg.exp
  simpa [vpouMeanCoeff_apply] using h

/-- Smoothness of `vpouMeanCoeff`. -/
theorem contDiff_vpouMeanCoeff {k : WithTop ℕ∞} : ContDiff ℝ k vpouMeanCoeff := by
  rw [vpouMeanCoeff_def]
  exact Real.contDiff_exp.comp contDiff_neg

/-- Variance schedule `v(τ) = 1 - exp(-2τ)` of the variance-preserving OU process. -/
def vpouVar (τ : ℝ) : ℝ := 1 - Real.exp (-2 * τ)

/-- Defining formula for `vpouVar`. -/
theorem vpouVar_def : vpouVar = fun τ ↦ 1 - Real.exp (-2 * τ) := by rfl

/-- Pointwise evaluation of `vpouVar`. -/
@[simp] theorem vpouVar_apply (τ : ℝ) : vpouVar τ = 1 - Real.exp (-2 * τ) := by rfl

/-- At `τ = 0`, the VP-OU variance equals `0`. -/
theorem vpouVar_zero : vpouVar 0 = 0 := by simp [vpouVar_apply]

/-- For `τ > 0`, the VP-OU variance is strictly positive. -/
theorem vpouVar_pos {τ : ℝ} (hτ : 0 < τ) : 0 < vpouVar τ := by
  rw [vpouVar_apply, sub_pos, Real.exp_lt_one_iff]
  linarith

/-- For `τ ≥ 0`, the VP-OU variance is nonnegative. -/
theorem vpouVar_nonneg {τ : ℝ} (hτ : 0 ≤ τ) : 0 ≤ vpouVar τ := by
  rw [vpouVar_apply, sub_nonneg, Real.exp_le_one_iff]
  linarith

/-- The VP-OU variance is strictly less than `1`. -/
theorem vpouVar_lt_one (τ : ℝ) : vpouVar τ < 1 := by
  rw [vpouVar_apply]
  linarith [Real.exp_pos (-2 * τ)]

/-- The VP-OU variance is at most `1`. -/
theorem vpouVar_le_one (τ : ℝ) : vpouVar τ ≤ 1 := (vpouVar_lt_one τ).le

/-- Variance-preserving identity `m(τ)^2 + v(τ) = 1`. -/
theorem vpouMeanCoeff_sq_add_vpouVar (τ : ℝ) : vpouMeanCoeff τ ^ 2 + vpouVar τ = 1 := by
  rw [vpouMeanCoeff_apply, vpouVar_apply, ← Real.exp_nat_mul]
  ring_nf

/-- The VP-OU variance schedule is strictly increasing. -/
theorem vpouVar_strictMono : StrictMono vpouVar := by
  intro a b hab
  rw [vpouVar_apply, vpouVar_apply]
  have h : Real.exp (-2 * b) < Real.exp (-2 * a) := Real.exp_lt_exp.mpr (by linarith)
  linarith

/-- Derivative of `vpouVar`: `v'(τ) = 2 * (1 - v(τ))`. -/
theorem hasDerivAt_vpouVar (τ : ℝ) : HasDerivAt vpouVar (2 * (1 - vpouVar τ)) τ := by
  rw [vpouVar_def]
  have h1 : HasDerivAt (fun s : ℝ ↦ -2 * s) (-2) τ := by
    simpa using (hasDerivAt_id τ).const_mul (-2 : ℝ)
  have h2 : HasDerivAt (fun s : ℝ ↦ 1 - Real.exp (-2 * s)) (0 - Real.exp (-2 * τ) * (-2)) τ :=
    (hasDerivAt_const τ (1 : ℝ)).sub h1.exp
  convert h2 using 1
  dsimp only
  ring

/-- Smoothness of `vpouVar`. -/
theorem contDiff_vpouVar {k : WithTop ℕ∞} : ContDiff ℝ k vpouVar := by
  rw [vpouVar_def]
  exact contDiff_const.sub (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))

/-- Standard deviation schedule `σ(τ) = √(v(τ))` of the variance-preserving OU process. -/
def vpouStd (τ : ℝ) : ℝ := Real.sqrt (vpouVar τ)

/-- Defining formula for `vpouStd`. -/
theorem vpouStd_def : vpouStd = fun τ ↦ Real.sqrt (vpouVar τ) := by rfl

/-- Pointwise evaluation of `vpouStd`. -/
@[simp] theorem vpouStd_apply (τ : ℝ) : vpouStd τ = Real.sqrt (vpouVar τ) := by rfl

/-- At `τ = 0`, the VP-OU standard deviation equals `0`. -/
theorem vpouStd_zero : vpouStd 0 = 0 := by simp [vpouStd_apply]

/-- The VP-OU standard deviation is nonnegative everywhere. -/
theorem vpouStd_nonneg (τ : ℝ) : 0 ≤ vpouStd τ := by
  rw [vpouStd_apply]
  exact Real.sqrt_nonneg _

/-- For `τ > 0`, the VP-OU standard deviation is strictly positive. -/
theorem vpouStd_pos {τ : ℝ} (hτ : 0 < τ) : 0 < vpouStd τ := by
  rw [vpouStd_apply]
  exact Real.sqrt_pos.mpr (vpouVar_pos hτ)

/-- For `τ ≥ 0`, the square of `vpouStd τ` equals `vpouVar τ`. -/
theorem vpouStd_sq {τ : ℝ} (hτ : 0 ≤ τ) : vpouStd τ ^ 2 = vpouVar τ := by
  rw [vpouStd_apply]
  exact Real.sq_sqrt (vpouVar_nonneg hτ)

/-- The VP-OU standard deviation is at most `1`. -/
theorem vpouStd_le_one (τ : ℝ) : vpouStd τ ≤ 1 := by
  rw [vpouStd_apply]
  exact (Real.sqrt_le_sqrt (vpouVar_le_one τ)).trans (by simp)

/-- The VP-OU standard deviation is monotone increasing. -/
theorem vpouStd_mono : Monotone vpouStd := fun _ _ h ↦ by
  rw [vpouStd_apply, vpouStd_apply]
  exact Real.sqrt_le_sqrt (vpouVar_strictMono.monotone h)

end Schedule

/-! ### VP-OU Gaussian transition density -/

section TransitionDensity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Transition density `p_τ(x₀, x)` of the variance-preserving OU process, expressed via
`TauCeti.heatKernel` at time `vpouVar τ / 2` and displacement `x - vpouMeanCoeff τ • x₀`. -/
def vpouTransitionDensity (τ : ℝ) (x₀ x : E) : ℝ :=
  TauCeti.heatKernel (vpouVar τ / 2) (x - vpouMeanCoeff τ • x₀)

/-- Defining formula for `vpouTransitionDensity`. -/
theorem vpouTransitionDensity_def :
    vpouTransitionDensity (E := E) =
      fun τ x₀ x ↦ TauCeti.heatKernel (vpouVar τ / 2) (x - vpouMeanCoeff τ • x₀) := by rfl

/-- Pointwise evaluation of `vpouTransitionDensity`. -/
@[simp] theorem vpouTransitionDensity_apply (τ : ℝ) (x₀ x : E) :
    vpouTransitionDensity τ x₀ x =
      TauCeti.heatKernel (vpouVar τ / 2) (x - vpouMeanCoeff τ • x₀) := by rfl

/-- Explicit Gaussian formula for `vpouTransitionDensity`. -/
theorem vpouTransitionDensity_eq_exp (τ : ℝ) (x₀ x : E) :
    vpouTransitionDensity τ x₀ x =
      (2 * Real.pi * vpouVar τ) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        Real.exp (-‖x - vpouMeanCoeff τ • x₀‖ ^ 2 / (2 * vpouVar τ)) := by
  rw [vpouTransitionDensity_apply, TauCeti.heatKernel_apply]
  have h1 : 4 * Real.pi * (vpouVar τ / 2) = 2 * Real.pi * vpouVar τ := by ring
  have h2 : 4 * (vpouVar τ / 2) = 2 * vpouVar τ := by ring
  rw [h1, h2]

/-- The VP-OU transition density is strictly positive for `τ > 0`. -/
theorem vpouTransitionDensity_pos {τ : ℝ} (hτ : 0 < τ) (x₀ x : E) :
    0 < vpouTransitionDensity τ x₀ x := by
  rw [vpouTransitionDensity_apply]
  exact TauCeti.heatKernel_pos (half_pos (vpouVar_pos hτ)) _

/-- The VP-OU transition density is nonnegative for `τ > 0`. -/
theorem vpouTransitionDensity_nonneg {τ : ℝ} (hτ : 0 < τ) (x₀ x : E) :
    0 ≤ vpouTransitionDensity τ x₀ x :=
  (vpouTransitionDensity_pos hτ x₀ x).le

/-- Uniform pointwise upper bound on the VP-OU transition density for `τ > 0`. -/
theorem vpouTransitionDensity_le {τ : ℝ} (hτ : 0 < τ) (x₀ x : E) :
    vpouTransitionDensity τ x₀ x ≤
      (2 * Real.pi * vpouVar τ) ^ (-(Module.finrank ℝ E : ℝ) / 2) := by
  rw [vpouTransitionDensity_apply]
  have h1 : 4 * Real.pi * (vpouVar τ / 2) = 2 * Real.pi * vpouVar τ := by ring
  rw [← h1]
  exact TauCeti.heatKernel_le (half_pos (vpouVar_pos hτ)) (x - vpouMeanCoeff τ • x₀)

/-- Spatial smoothness of `vpouTransitionDensity τ x₀`. -/
theorem contDiff_vpouTransitionDensity_space (τ : ℝ) (x₀ : E) {k : WithTop ℕ∞} :
    ContDiff ℝ k (fun x : E ↦ vpouTransitionDensity τ x₀ x) := by
  have h : (fun x : E ↦ vpouTransitionDensity τ x₀ x) =
      (TauCeti.heatKernel (vpouVar τ / 2)) ∘ (fun x : E ↦ x - vpouMeanCoeff τ • x₀) := by
    ext x; exact vpouTransitionDensity_apply τ x₀ x
  rw [h]
  exact (TauCeti.contDiff_heatKernel (vpouVar τ / 2)).comp (contDiff_id.sub contDiff_const)

/-- Spatial Fréchet derivative of `vpouTransitionDensity τ x₀` for `τ > 0`. -/
theorem hasFDerivAt_vpouTransitionDensity_space {τ : ℝ} (hτ : 0 < τ) (x₀ x : E) :
    HasFDerivAt (fun y : E ↦ vpouTransitionDensity τ x₀ y)
      (innerSL ℝ
        ((-(vpouVar τ)⁻¹ * vpouTransitionDensity τ x₀ x) • (x - vpouMeanCoeff τ • x₀))) x := by
  have hv : 0 < vpouVar τ := vpouVar_pos hτ
  have hsub : HasFDerivAt (fun y : E ↦ y - vpouMeanCoeff τ • x₀)
      (ContinuousLinearMap.id ℝ E) x := (hasFDerivAt_id x).sub_const _
  have hnorm : HasFDerivAt (fun y : E ↦ ‖y - vpouMeanCoeff τ • x₀‖ ^ 2)
      ((2 : ℝ) • innerSL ℝ (x - vpouMeanCoeff τ • x₀)) x := by
    have hinner := hsub.inner ℝ hsub
    have heq : (fun y : E ↦ ‖y - vpouMeanCoeff τ • x₀‖ ^ 2) =
        fun y : E ↦ ⟪y - vpouMeanCoeff τ • x₀, y - vpouMeanCoeff τ • x₀⟫_ℝ := by
      ext y; exact (real_inner_self_eq_norm_sq _).symm
    rw [heq]
    convert hinner using 1
    ext v
    simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, fderivInnerCLM_apply,
      innerSL_apply_apply, smul_eq_mul]
    rw [real_inner_comm v]
    ring
  have harg : HasFDerivAt (fun y : E ↦ -‖y - vpouMeanCoeff τ • x₀‖ ^ 2 / (2 * vpouVar τ))
      ((-(2 * vpouVar τ)⁻¹) • ((2 : ℝ) • innerSL ℝ (x - vpouMeanCoeff τ • x₀))) x := by
    have heq : (fun y : E ↦ -‖y - vpouMeanCoeff τ • x₀‖ ^ 2 / (2 * vpouVar τ)) =
        fun y : E ↦ (-(2 * vpouVar τ)⁻¹) * ‖y - vpouMeanCoeff τ • x₀‖ ^ 2 := by
      ext y; ring
    rw [heq]
    exact hnorm.const_mul (-(2 * vpouVar τ)⁻¹)
  have hexp := harg.exp
  have hmul := hexp.const_mul ((2 * Real.pi * vpouVar τ) ^ (-(Module.finrank ℝ E : ℝ) / 2))
  have hfun : (fun y : E ↦ vpouTransitionDensity τ x₀ y) =
      fun y : E ↦ (2 * Real.pi * vpouVar τ) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        Real.exp (-‖y - vpouMeanCoeff τ • x₀‖ ^ 2 / (2 * vpouVar τ)) := by
    ext y; exact vpouTransitionDensity_eq_exp τ x₀ y
  rw [hfun]
  convert hmul using 1
  ext v
  simp only [FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply,
    real_inner_smul_left, smul_eq_mul]
  rw [vpouTransitionDensity_eq_exp]
  have hv0 : vpouVar τ ≠ 0 := hv.ne'
  field_simp [hv0]

/-- Explicit Gaussian tail upper bound on the VP-OU transition density for `‖x₀‖ ≤ R` and
`τ > 0`. -/
theorem vpouTransitionDensity_le_gaussian_tail {τ R : ℝ} (hτ : 0 < τ) :
    ∃ C > 0, ∃ c > 0, ∀ x₀ x : E, ‖x₀‖ ≤ R →
      vpouTransitionDensity τ x₀ x ≤ C * Real.exp (-c * ‖x‖ ^ 2) := by
  have hv : 0 < vpouVar τ := vpouVar_pos hτ
  refine ⟨(2 * Real.pi * vpouVar τ) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
      Real.exp (R ^ 2 / (2 * vpouVar τ)), by positivity, (4 * vpouVar τ)⁻¹, by positivity, ?_⟩
  intro x₀ x hx₀
  rw [vpouTransitionDensity_eq_exp]
  rw [mul_assoc ((2 * Real.pi * vpouVar τ) ^ (-(Module.finrank ℝ E : ℝ) / 2)), ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  have hnorm_x : ‖x‖ ≤ ‖x - vpouMeanCoeff τ • x₀‖ + ‖vpouMeanCoeff τ • x₀‖ := by
    simpa [sub_add_cancel] using norm_add_le (x - vpouMeanCoeff τ • x₀) (vpouMeanCoeff τ • x₀)
  have hsq : ‖x‖ ^ 2 ≤ 2 * ‖x - vpouMeanCoeff τ • x₀‖ ^ 2 + 2 * ‖vpouMeanCoeff τ • x₀‖ ^ 2 := by
    have h1 : ‖x‖ ^ 2 ≤ (‖x - vpouMeanCoeff τ • x₀‖ + ‖vpouMeanCoeff τ • x₀‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm_x 2
    nlinarith [sq_nonneg (‖x - vpouMeanCoeff τ • x₀‖ - ‖vpouMeanCoeff τ • x₀‖)]
  have hmx : ‖vpouMeanCoeff τ • x₀‖ ≤ R := by
    rw [norm_smul, Real.norm_of_nonneg (vpouMeanCoeff_nonneg τ)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (vpouMeanCoeff_le_one hτ.le)).trans hx₀
  have hmx_sq : ‖vpouMeanCoeff τ • x₀‖ ^ 2 ≤ R ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hmx 2
  have hnum : -‖x - vpouMeanCoeff τ • x₀‖ ^ 2 ≤ R ^ 2 - ‖x‖ ^ 2 / 2 := by linarith
  have hdiv : -‖x - vpouMeanCoeff τ • x₀‖ ^ 2 / (2 * vpouVar τ) ≤
      (R ^ 2 - ‖x‖ ^ 2 / 2) / (2 * vpouVar τ) :=
    div_le_div_of_nonneg_right hnum (by positivity)
  refine hdiv.trans_eq ?_
  have hv0 : vpouVar τ ≠ 0 := hv.ne'
  field_simp [hv0]
  ring

section FiniteDimDeriv

variable [FiniteDimensional ℝ E]

private lemma toDual_eq_innerSL (v : E) : InnerProductSpace.toDual ℝ E v = innerSL ℝ v := by
  ext w
  simp [InnerProductSpace.toDual_apply_apply]

/-- Spatial gradient of `vpouTransitionDensity τ x₀` for `τ > 0`. -/
theorem gradient_vpouTransitionDensity {τ : ℝ} (hτ : 0 < τ) (x₀ x : E) :
    ∇ (fun y : E ↦ vpouTransitionDensity τ x₀ y) x =
      (-(vpouVar τ)⁻¹ * vpouTransitionDensity τ x₀ x) • (x - vpouMeanCoeff τ • x₀) := by
  have h := hasFDerivAt_vpouTransitionDensity_space hτ x₀ x
  rw [← toDual_eq_innerSL] at h
  exact (hasGradientAt_iff_hasFDerivAt.mpr h).gradient

/-- Spatial Laplacian of `vpouTransitionDensity τ x₀` for `τ > 0`. -/
theorem laplacian_vpouTransitionDensity {τ : ℝ} (hτ : 0 < τ) (x₀ x : E) :
    Δ (fun y : E ↦ vpouTransitionDensity τ x₀ y) x =
      (‖x - vpouMeanCoeff τ • x₀‖ ^ 2 / vpouVar τ ^ 2 -
        (Module.finrank ℝ E : ℝ) / vpouVar τ) * vpouTransitionDensity τ x₀ x := by
  have hv : vpouVar τ ≠ 0 := (vpouVar_pos hτ).ne'
  have hshift : (fun y : E ↦ vpouTransitionDensity τ x₀ y) =
      fun y : E ↦ TauCeti.heatKernel (vpouVar τ / 2) (y + (-(vpouMeanCoeff τ • x₀))) := by
    ext y; simp [vpouTransitionDensity_apply, sub_eq_add_neg]
  rw [hshift, TauCeti.laplacian_comp_add_right]
  dsimp only
  rw [TauCeti.laplacian_heatKernel, ← sub_eq_add_neg, ← vpouTransitionDensity_apply]
  congr 1
  field_simp [hv]
  ring

/-- Pointwise forward VP-OU Fokker–Planck partial differential equation for `τ > 0`:
`∂_τ p_τ(x₀, x) = d · p_τ(x₀, x) + ⟪x, ∇_x p_τ(x₀, x)⟫ + Δ_x p_τ(x₀, x)`. -/
theorem hasDerivAt_vpouTransitionDensity_fokkerPlanck {τ : ℝ} (hτ : 0 < τ) (x₀ x : E) :
    HasDerivAt (fun s : ℝ ↦ vpouTransitionDensity s x₀ x)
      ((Module.finrank ℝ E : ℝ) * vpouTransitionDensity τ x₀ x +
        ⟪x, ∇ (fun y : E ↦ vpouTransitionDensity τ x₀ y) x⟫_ℝ +
        Δ (fun y : E ↦ vpouTransitionDensity τ x₀ y) x) τ := by
  have hv : 0 < vpouVar τ := vpouVar_pos hτ
  have hv0 : vpouVar τ ≠ 0 := hv.ne'
  have h2pv : 0 < 2 * Real.pi * vpouVar τ := by positivity
  set d : ℝ := (Module.finrank ℝ E : ℝ)
  set z : E := x - vpouMeanCoeff τ • x₀
  have hA_base : HasDerivAt (fun s : ℝ ↦ 2 * Real.pi * vpouVar s)
      (2 * Real.pi * (2 * (1 - vpouVar τ))) τ :=
    (hasDerivAt_vpouVar τ).const_mul (2 * Real.pi)
  have hA : HasDerivAt (fun s : ℝ ↦ (2 * Real.pi * vpouVar s) ^ (-d / 2))
      ((-d / 2) * (2 * Real.pi * vpouVar τ) ^ (-d / 2 - 1) *
        (2 * Real.pi * (2 * (1 - vpouVar τ)))) τ := by
    convert HasDerivAt.rpow_const hA_base (p := -d / 2) (Or.inl h2pv.ne') using 1
    ring
  have hz : HasDerivAt (fun s : ℝ ↦ x - vpouMeanCoeff s • x₀) (vpouMeanCoeff τ • x₀) τ := by
    have hm : HasDerivAt (fun s : ℝ ↦ vpouMeanCoeff s • x₀) ((-vpouMeanCoeff τ) • x₀) τ :=
      (hasDerivAt_vpouMeanCoeff τ).smul_const x₀
    have hsub := (hasDerivAt_const τ x).sub hm
    convert hsub using 1
    simp [neg_smul]
  have hnorm : HasDerivAt (fun s : ℝ ↦ ‖x - vpouMeanCoeff s • x₀‖ ^ 2)
      (2 * ⟪z, vpouMeanCoeff τ • x₀⟫_ℝ) τ := by
    have hinner : HasDerivAt (fun s : ℝ ↦ ⟪x - vpouMeanCoeff s • x₀, x - vpouMeanCoeff s • x₀⟫_ℝ)
        (⟪z, vpouMeanCoeff τ • x₀⟫_ℝ + ⟪vpouMeanCoeff τ • x₀, z⟫_ℝ) τ :=
      hz.inner ℝ hz
    have heq : (fun s : ℝ ↦ ‖x - vpouMeanCoeff s • x₀‖ ^ 2) =
        fun s : ℝ ↦ ⟪x - vpouMeanCoeff s • x₀, x - vpouMeanCoeff s • x₀⟫_ℝ := by
      ext s; exact (real_inner_self_eq_norm_sq _).symm
    rw [heq]
    convert hinner using 1
    rw [real_inner_comm (vpouMeanCoeff τ • x₀) z]
    ring
  have hden : HasDerivAt (fun s : ℝ ↦ 2 * vpouVar s) (2 * (2 * (1 - vpouVar τ))) τ :=
    (hasDerivAt_vpouVar τ).const_mul 2
  have hexp_arg : HasDerivAt
      (fun s : ℝ ↦ -‖x - vpouMeanCoeff s • x₀‖ ^ 2 / (2 * vpouVar s))
      ((-(2 * ⟪z, vpouMeanCoeff τ • x₀⟫_ℝ) * (2 * vpouVar τ) -
        (-‖z‖ ^ 2) * (2 * (2 * (1 - vpouVar τ)))) / (2 * vpouVar τ) ^ 2) τ :=
    hnorm.neg.div hden (by positivity)
  have hB : HasDerivAt
      (fun s : ℝ ↦ Real.exp (-‖x - vpouMeanCoeff s • x₀‖ ^ 2 / (2 * vpouVar s)))
      (Real.exp (-‖z‖ ^ 2 / (2 * vpouVar τ)) *
        ((-(2 * ⟪z, vpouMeanCoeff τ • x₀⟫_ℝ) * (2 * vpouVar τ) -
          (-‖z‖ ^ 2) * (2 * (2 * (1 - vpouVar τ)))) / (2 * vpouVar τ) ^ 2)) τ :=
    hexp_arg.exp
  have hfun : (fun s : ℝ ↦ vpouTransitionDensity s x₀ x) =
      fun s : ℝ ↦ (2 * Real.pi * vpouVar s) ^ (-d / 2) *
        Real.exp (-‖x - vpouMeanCoeff s • x₀‖ ^ 2 / (2 * vpouVar s)) := by
    ext s; exact vpouTransitionDensity_eq_exp s x₀ x
  rw [hfun]
  convert hA.mul hB using 1
  rw [gradient_vpouTransitionDensity hτ, laplacian_vpouTransitionDensity hτ,
    vpouTransitionDensity_eq_exp, real_inner_smul_right]
  have hrpow : (2 * Real.pi * vpouVar τ) ^ (-d / 2 - 1) =
      (2 * Real.pi * vpouVar τ) ^ (-d / 2) * (2 * Real.pi * vpouVar τ)⁻¹ := by
    rw [Real.rpow_sub h2pv, Real.rpow_one, div_eq_mul_inv]
  have hinner_split : ⟪z, vpouMeanCoeff τ • x₀⟫_ℝ = ⟪x, z⟫_ℝ - ‖z‖ ^ 2 := by
    have hmx : vpouMeanCoeff τ • x₀ = x - z := by simp [z]
    rw [hmx, inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm z x]
  rw [hrpow, hinner_split]
  have hpi0 : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hv0, hpi0]
  ring

end FiniteDimDeriv

section FiniteDimIntegral

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The VP-OU transition density integrates to `1` over `E` for `τ > 0`. -/
theorem integral_vpouTransitionDensity {τ : ℝ} (hτ : 0 < τ) (x₀ : E) :
    ∫ x : E, vpouTransitionDensity τ x₀ x = 1 := by
  simp_rw [vpouTransitionDensity_apply]
  rw [MeasureTheory.integral_sub_right_eq_self (TauCeti.heatKernel (vpouVar τ / 2))
    (vpouMeanCoeff τ • x₀)]
  exact TauCeti.integral_heatKernel (half_pos (vpouVar_pos hτ))

/-- The VP-OU transition density is Lebesgue-integrable over `E` for `τ > 0`. -/
theorem integrable_vpouTransitionDensity {τ : ℝ} (hτ : 0 < τ) (x₀ : E) :
    Integrable (fun x : E ↦ vpouTransitionDensity τ x₀ x) :=
  Integrable.of_integral_ne_zero (by rw [integral_vpouTransitionDensity hτ x₀]; norm_num)

end FiniteDimIntegral

end TransitionDensity

/-! ### Marginal and weighted VP-OU densities and measures -/

section MarginalAndWeightedDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]

/-- Weighted VP-OU density `∫ x₀, w x₀ * p_τ(x₀, x) ∂p₀`. -/
def vpouWeightedDensity (p₀ : Measure E) (w : E → ℝ) (τ : ℝ) (x : E) : ℝ :=
  ∫ x₀, w x₀ * vpouTransitionDensity τ x₀ x ∂p₀

/-- Defining formula for `vpouWeightedDensity`. -/
theorem vpouWeightedDensity_def (p₀ : Measure E) (w : E → ℝ) (τ : ℝ) :
    vpouWeightedDensity p₀ w τ = fun x ↦ ∫ x₀, w x₀ * vpouTransitionDensity τ x₀ x ∂p₀ := by rfl

/-- Pointwise evaluation of `vpouWeightedDensity`. -/
@[simp] theorem vpouWeightedDensity_apply (p₀ : Measure E) (w : E → ℝ) (τ : ℝ) (x : E) :
    vpouWeightedDensity p₀ w τ x = ∫ x₀, w x₀ * vpouTransitionDensity τ x₀ x ∂p₀ := by rfl

/-- Marginal VP-OU density `∫ x₀, p_τ(x₀, x) ∂p₀`. -/
def vpouMarginalDensity (p₀ : Measure E) (τ : ℝ) (x : E) : ℝ :=
  ∫ x₀, vpouTransitionDensity τ x₀ x ∂p₀

/-- Defining formula for `vpouMarginalDensity`. -/
theorem vpouMarginalDensity_def (p₀ : Measure E) (τ : ℝ) :
    vpouMarginalDensity p₀ τ = fun x ↦ ∫ x₀, vpouTransitionDensity τ x₀ x ∂p₀ := by rfl

/-- Pointwise evaluation of `vpouMarginalDensity`. -/
@[simp] theorem vpouMarginalDensity_apply (p₀ : Measure E) (τ : ℝ) (x : E) :
    vpouMarginalDensity p₀ τ x = ∫ x₀, vpouTransitionDensity τ x₀ x ∂p₀ := by rfl

/-- The marginal VP-OU density coincides with the weighted density with unit weight. -/
theorem vpouMarginalDensity_eq_vpouWeightedDensity_one (p₀ : Measure E) (τ : ℝ) (x : E) :
    vpouMarginalDensity p₀ τ x = vpouWeightedDensity p₀ (fun _ ↦ 1) τ x := by
  simp [vpouMarginalDensity_apply, vpouWeightedDensity_apply]

/-- The marginal VP-OU density is nonnegative for `τ > 0`. -/
theorem vpouMarginalDensity_nonneg {p₀ : Measure E} {τ : ℝ} (hτ : 0 < τ) (x : E) :
    0 ≤ vpouMarginalDensity p₀ τ x := by
  rw [vpouMarginalDensity_apply]
  exact integral_nonneg fun x₀ ↦ vpouTransitionDensity_nonneg hτ x₀ x

end MarginalAndWeightedDefs

section MarginalAndWeightedBorel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
private lemma continuous_vpouTransitionDensity_joint (τ : ℝ) :
    Continuous (fun p : E × E ↦ vpouTransitionDensity τ p.1 p.2) := by
  have h : (fun p : E × E ↦ vpouTransitionDensity τ p.1 p.2) =
      (TauCeti.heatKernel (vpouVar τ / 2)) ∘ (fun p : E × E ↦ p.2 - vpouMeanCoeff τ • p.1) := by
    ext p; exact vpouTransitionDensity_apply τ p.1 p.2
  rw [h]
  exact (TauCeti.contDiff_heatKernel (k := ⊤) (vpouVar τ / 2)).continuous.comp
    (continuous_snd.sub (continuous_const.smul continuous_fst))

omit [MeasurableSpace E] [BorelSpace E] in
private lemma continuous_vpouTransitionDensity_init (τ : ℝ) (x : E) :
    Continuous (fun x₀ : E ↦ vpouTransitionDensity τ x₀ x) :=
  (continuous_vpouTransitionDensity_joint τ).comp (continuous_id.prodMk continuous_const)

private lemma integrable_vpouTransitionDensity_init {p₀ : Measure E} [IsFiniteMeasure p₀]
    {τ : ℝ} (hτ : 0 < τ) (x : E) :
    Integrable (fun x₀ : E ↦ vpouTransitionDensity τ x₀ x) p₀ := by
  refine Integrable.of_bound (continuous_vpouTransitionDensity_init τ x).aestronglyMeasurable
    ((2 * Real.pi * vpouVar τ) ^ (-(Module.finrank ℝ E : ℝ) / 2)) ?_
  exact Eventually.of_forall fun x₀ ↦ by
    rw [Real.norm_of_nonneg (vpouTransitionDensity_nonneg hτ x₀ x)]
    exact vpouTransitionDensity_le hτ x₀ x

private lemma integrable_mul_vpouTransitionDensity_init {p₀ : Measure E} [IsFiniteMeasure p₀]
    {w : E → ℝ} {B τ : ℝ} (hτ : 0 < τ)
    (hw_meas : AEStronglyMeasurable w p₀) (hw_bdd : ∀ᵐ x₀ ∂p₀, |w x₀| ≤ B) (x : E) :
    Integrable (fun x₀ : E ↦ w x₀ * vpouTransitionDensity τ x₀ x) p₀ := by
  set M := (2 * Real.pi * vpouVar τ) ^ (-(Module.finrank ℝ E : ℝ) / 2)
  refine Integrable.of_bound
    (hw_meas.mul (continuous_vpouTransitionDensity_init τ x).aestronglyMeasurable)
    (max B 0 * M) ?_
  filter_upwards [hw_bdd] with x₀ hx₀
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (vpouTransitionDensity_nonneg hτ x₀ x)]
  exact mul_le_mul (hx₀.trans (le_max_left _ _)) (vpouTransitionDensity_le hτ x₀ x)
    (vpouTransitionDensity_nonneg hτ x₀ x) (le_max_right _ _)

/-- The marginal VP-OU density is strictly positive everywhere for any probability measure `p₀`
and `τ > 0`. -/
theorem vpouMarginalDensity_pos {p₀ : Measure E} [IsProbabilityMeasure p₀]
    {τ : ℝ} (hτ : 0 < τ) (x : E) : 0 < vpouMarginalDensity p₀ τ x := by
  rw [vpouMarginalDensity_apply]
  refine (integral_pos_iff_support_of_nonneg_ae
    (Eventually.of_forall fun x₀ ↦ vpouTransitionDensity_nonneg hτ x₀ x)
    (integrable_vpouTransitionDensity_init hτ x)).mpr ?_
  have hsupp : Function.support (fun x₀ : E ↦ vpouTransitionDensity τ x₀ x) = Set.univ := by
    ext x₀
    simp only [Function.mem_support, Set.mem_univ, iff_true]
    exact (vpouTransitionDensity_pos hτ x₀ x).ne'
  rw [hsupp, measure_univ]
  exact zero_lt_one

/-- Uniform pointwise upper bound on the marginal VP-OU density for `τ > 0`. -/
theorem vpouMarginalDensity_le {p₀ : Measure E} [IsProbabilityMeasure p₀]
    {τ : ℝ} (hτ : 0 < τ) (x : E) :
    vpouMarginalDensity p₀ τ x ≤
      (2 * Real.pi * vpouVar τ) ^ (-(Module.finrank ℝ E : ℝ) / 2) := by
  rw [vpouMarginalDensity_apply]
  calc ∫ x₀, vpouTransitionDensity τ x₀ x ∂p₀
      ≤ ∫ _x₀ : E, (2 * Real.pi * vpouVar τ) ^ (-(Module.finrank ℝ E : ℝ) / 2) ∂p₀ :=
        integral_mono (integrable_vpouTransitionDensity_init hτ x) (integrable_const _)
          (fun x₀ ↦ vpouTransitionDensity_le hτ x₀ x)
    _ = (2 * Real.pi * vpouVar τ) ^ (-(Module.finrank ℝ E : ℝ) / 2) := by
        simp [integral_const]

/-- The weighted VP-OU density is strictly positive when `w` is a.e. positive and bounded above. -/
theorem vpouWeightedDensity_pos {p₀ : Measure E} [IsProbabilityMeasure p₀]
    {w : E → ℝ} {B τ : ℝ} (hτ : 0 < τ)
    (hw_meas : AEStronglyMeasurable w p₀)
    (hw_pos : ∀ᵐ x₀ ∂p₀, 0 < w x₀)
    (hw_le : ∀ᵐ x₀ ∂p₀, w x₀ ≤ B) (x : E) :
    0 < vpouWeightedDensity p₀ w τ x := by
  have hw_abs : ∀ᵐ x₀ ∂p₀, |w x₀| ≤ B := by
    filter_upwards [hw_pos, hw_le] with x₀ h1 h2
    rwa [abs_of_pos h1]
  have hint := integrable_mul_vpouTransitionDensity_init hτ hw_meas hw_abs x
  have hnonneg : 0 ≤ᵐ[p₀] fun x₀ ↦ w x₀ * vpouTransitionDensity τ x₀ x := by
    filter_upwards [hw_pos] with x₀ h1
    exact mul_nonneg h1.le (vpouTransitionDensity_nonneg hτ x₀ x)
  rw [vpouWeightedDensity_apply]
  refine (integral_pos_iff_support_of_nonneg_ae hnonneg hint).mpr ?_
  have hpos_ae : ∀ᵐ x₀ ∂p₀, x₀ ∈ Function.support (fun y ↦ w y * vpouTransitionDensity τ y x) := by
    filter_upwards [hw_pos] with x₀ h1
    exact (mul_pos h1 (vpouTransitionDensity_pos hτ x₀ x)).ne'
  have hmeas_eq : p₀ (Function.support (fun y ↦ w y * vpouTransitionDensity τ y x)) = p₀ Set.univ :=
    measure_congr (by
      filter_upwards [hpos_ae] with x₀ hx₀
      exact ⟨fun _ ↦ trivial, fun _ ↦ hx₀⟩)
  rw [hmeas_eq, measure_univ]
  exact zero_lt_one

/-- Comparison bound `vpouWeightedDensity p₀ w τ x ≤ B * vpouMarginalDensity p₀ τ x` when
`0 ≤ w ≤ B` a.e. -/
theorem vpouWeightedDensity_le {p₀ : Measure E} [IsProbabilityMeasure p₀]
    {w : E → ℝ} {B τ : ℝ} (hτ : 0 < τ)
    (hw_meas : AEStronglyMeasurable w p₀)
    (hw_nonneg : ∀ᵐ x₀ ∂p₀, 0 ≤ w x₀)
    (hw_le : ∀ᵐ x₀ ∂p₀, w x₀ ≤ B) (x : E) :
    vpouWeightedDensity p₀ w τ x ≤ B * vpouMarginalDensity p₀ τ x := by
  have hw_abs : ∀ᵐ x₀ ∂p₀, |w x₀| ≤ B := by
    filter_upwards [hw_nonneg, hw_le] with x₀ h1 h2
    rwa [abs_of_nonneg h1]
  rw [vpouWeightedDensity_apply, vpouMarginalDensity_apply, ← integral_const_mul]
  refine integral_mono_ae (integrable_mul_vpouTransitionDensity_init hτ hw_meas hw_abs x)
    ((integrable_vpouTransitionDensity_init hτ x).const_mul B) ?_
  filter_upwards [hw_le] with x₀ hle
  exact mul_le_mul_of_nonneg_right hle (vpouTransitionDensity_nonneg hτ x₀ x)

private lemma continuous_vpouMarginalDensity {p₀ : Measure E} [IsFiniteMeasure p₀]
    {τ : ℝ} (hτ : 0 < τ) : Continuous (vpouMarginalDensity p₀ τ) := by
  rw [vpouMarginalDensity_def]
  refine continuous_of_dominated
    (fun x ↦ (continuous_vpouTransitionDensity_init τ x).aestronglyMeasurable)
    (fun x ↦ Eventually.of_forall fun x₀ ↦ by
      rw [Real.norm_of_nonneg (vpouTransitionDensity_nonneg hτ x₀ x)]
      exact vpouTransitionDensity_le hτ x₀ x)
    (integrable_const _)
    (Eventually.of_forall fun x₀ ↦
      (contDiff_vpouTransitionDensity_space (k := ⊤) τ x₀).continuous)

/-- Gaussian tail bound for the marginal VP-OU density when `p₀` is supported in a closed ball
of radius `R`. -/
theorem vpouMarginalDensity_le_gaussian_tail {p₀ : Measure E} [IsProbabilityMeasure p₀]
    {R τ : ℝ} (hτ : 0 < τ) (hsupp : ∀ᵐ x₀ ∂p₀, ‖x₀‖ ≤ R) :
    ∃ C > 0, ∃ c > 0, ∀ x : E,
      vpouMarginalDensity p₀ τ x ≤ C * Real.exp (-c * ‖x‖ ^ 2) := by
  obtain ⟨C, hC, c, hc, hbound⟩ := vpouTransitionDensity_le_gaussian_tail (E := E) (R := R) hτ
  refine ⟨C, hC, c, hc, fun x ↦ ?_⟩
  rw [vpouMarginalDensity_apply]
  calc ∫ x₀, vpouTransitionDensity τ x₀ x ∂p₀
      ≤ ∫ _x₀ : E, C * Real.exp (-c * ‖x‖ ^ 2) ∂p₀ := by
        refine integral_mono_ae (integrable_vpouTransitionDensity_init hτ x)
          (integrable_const _) ?_
        filter_upwards [hsupp] with x₀ hx₀
        exact hbound x₀ x hx₀
    _ = C * Real.exp (-c * ‖x‖ ^ 2) := by simp [integral_const]

end MarginalAndWeightedBorel

section MarginalAndWeighted

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Marginal VP-OU measure `p_τ(dx) = p_τ(x) dx`, defined via `MeasureTheory.weightedLebesgue`. -/
def vpouMarginalMeasure (p₀ : Measure E) (τ : ℝ) : Measure E :=
  MeasureTheory.weightedLebesgue (vpouMarginalDensity p₀ τ)

/-- Defining formula for `vpouMarginalMeasure`. -/
theorem vpouMarginalMeasure_def (p₀ : Measure E) (τ : ℝ) :
    vpouMarginalMeasure p₀ τ = MeasureTheory.weightedLebesgue (vpouMarginalDensity p₀ τ) := by rfl

private lemma lintegral_vpouMarginalDensity {p₀ : Measure E} [IsProbabilityMeasure p₀]
    {τ : ℝ} (hτ : 0 < τ) :
    ∫⁻ x : E, ENNReal.ofReal (vpouMarginalDensity p₀ τ x) = 1 := by
  have hmeas_joint :
      Measurable (fun p : E × E ↦ ENNReal.ofReal (vpouTransitionDensity τ p.2 p.1)) :=
    ENNReal.measurable_ofReal.comp
      ((continuous_vpouTransitionDensity_joint τ).comp continuous_swap).measurable
  have hpoint : ∀ x : E, ENNReal.ofReal (vpouMarginalDensity p₀ τ x) =
      ∫⁻ x₀, ENNReal.ofReal (vpouTransitionDensity τ x₀ x) ∂p₀ := fun x ↦ by
    rw [vpouMarginalDensity_apply,
      ← ofReal_integral_eq_lintegral_ofReal (integrable_vpouTransitionDensity_init hτ x)
        (Eventually.of_forall fun x₀ ↦ vpouTransitionDensity_nonneg hτ x₀ x)]
  simp_rw [hpoint]
  rw [lintegral_lintegral_swap (f := fun x x₀ ↦ ENNReal.ofReal (vpouTransitionDensity τ x₀ x))
    hmeas_joint.aemeasurable]
  have hinner : ∀ x₀ : E, ∫⁻ x : E, ENNReal.ofReal (vpouTransitionDensity τ x₀ x) = 1 := fun x₀ ↦ by
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_vpouTransitionDensity hτ x₀)
      (Eventually.of_forall fun x ↦ vpouTransitionDensity_nonneg hτ x₀ x),
      integral_vpouTransitionDensity hτ x₀, ENNReal.ofReal_one]
  simp_rw [hinner]
  simp

/-- The marginal VP-OU density is Lebesgue-integrable over `E` for `τ > 0`. -/
theorem integrable_vpouMarginalDensity {p₀ : Measure E} [IsProbabilityMeasure p₀]
    {τ : ℝ} (hτ : 0 < τ) : Integrable (vpouMarginalDensity p₀ τ) := by
  refine ⟨(continuous_vpouMarginalDensity hτ).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall (vpouMarginalDensity_nonneg hτ)),
    lintegral_vpouMarginalDensity hτ]
  exact ENNReal.one_lt_top

/-- The marginal VP-OU density integrates to `1` over `E` for `τ > 0`. -/
theorem integral_vpouMarginalDensity {p₀ : Measure E} [IsProbabilityMeasure p₀]
    {τ : ℝ} (hτ : 0 < τ) : ∫ x : E, vpouMarginalDensity p₀ τ x = 1 := by
  have h : ENNReal.ofReal (∫ x : E, vpouMarginalDensity p₀ τ x) = 1 := by
    rw [ofReal_integral_eq_lintegral_ofReal (integrable_vpouMarginalDensity hτ)
      (Eventually.of_forall (vpouMarginalDensity_nonneg hτ)),
      lintegral_vpouMarginalDensity hτ]
  have hnonneg : 0 ≤ ∫ x : E, vpouMarginalDensity p₀ τ x :=
    integral_nonneg (vpouMarginalDensity_nonneg hτ)
  have h2 := congrArg ENNReal.toReal h
  rwa [ENNReal.toReal_ofReal hnonneg, ENNReal.toReal_one] at h2

/-- The marginal VP-OU measure is a probability measure for `τ > 0`. -/
theorem isProbabilityMeasure_vpouMarginalMeasure {p₀ : Measure E} [IsProbabilityMeasure p₀]
    {τ : ℝ} (hτ : 0 < τ) : IsProbabilityMeasure (vpouMarginalMeasure p₀ τ) := by
  refine ⟨?_⟩
  rw [vpouMarginalMeasure_def, MeasureTheory.weightedLebesgue_def,
    MeasureTheory.withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact lintegral_vpouMarginalDensity hτ

/-! ### Polynomial moments and differentiation under the integral sign -/

section BoundedSupport

/-- Every polynomial moment `‖x‖ ^ m * vpouMarginalDensity p₀ τ x` is Lebesgue-integrable when
`p₀` is supported in a closed ball. -/
theorem integrable_norm_pow_mul_vpouMarginalDensity {p₀ : Measure E} [IsProbabilityMeasure p₀]
    {R τ : ℝ} (hτ : 0 < τ) (hsupp : ∀ᵐ x₀ ∂p₀, ‖x₀‖ ≤ R) (m : ℕ) :
    Integrable (fun x : E ↦ ‖x‖ ^ m * vpouMarginalDensity p₀ τ x) := by
  obtain ⟨C, hC, c, hc, hbound⟩ := vpouMarginalDensity_le_gaussian_tail hτ hsupp
  set t : ℝ := (4 * c)⁻¹
  have ht : 0 < t := by positivity
  set K : ℝ := C * (4 * Real.pi * t) ^ ((Module.finrank ℝ E : ℝ) / 2)
  have hint_hk : Integrable (fun x : E ↦ ‖x‖ ^ (m : ℝ) * TauCeti.heatKernel t x) :=
    TauCeti.integrable_norm_rpow_mul_heatKernel ht (α := (m : ℝ)) (Nat.cast_nonneg m)
  have hint_dom : Integrable (fun x : E ↦ K * (‖x‖ ^ (m : ℝ) * TauCeti.heatKernel t x)) :=
    hint_hk.const_mul K
  have hmeas : AEStronglyMeasurable (fun x : E ↦ ‖x‖ ^ m * vpouMarginalDensity p₀ τ x) volume :=
    ((continuous_norm.pow m).mul (continuous_vpouMarginalDensity hτ)).aestronglyMeasurable
  refine hint_dom.mono' hmeas (Eventually.of_forall fun x ↦ ?_)
  have hnonneg : 0 ≤ ‖x‖ ^ m * vpouMarginalDensity p₀ τ x :=
    mul_nonneg (pow_nonneg (norm_nonneg _) _) (vpouMarginalDensity_nonneg hτ x)
  rw [Real.norm_of_nonneg hnonneg, Real.rpow_natCast]
  have hexp_eq : Real.exp (-c * ‖x‖ ^ 2) =
      (4 * Real.pi * t) ^ ((Module.finrank ℝ E : ℝ) / 2) * TauCeti.heatKernel t x := by
    rw [TauCeti.heatKernel_apply, ← mul_assoc, ← Real.rpow_add (by positivity)]
    have hexp_zero : (Module.finrank ℝ E : ℝ) / 2 + -(Module.finrank ℝ E : ℝ) / 2 = 0 := by ring
    have harg : -‖x‖ ^ 2 / (4 * t) = -c * ‖x‖ ^ 2 := by
      have hc0 : c ≠ 0 := hc.ne'
      simp only [t]
      field_simp [hc0]
    rw [hexp_zero, Real.rpow_zero, one_mul, harg]
  calc ‖x‖ ^ m * vpouMarginalDensity p₀ τ x
      ≤ ‖x‖ ^ m * (C * Real.exp (-c * ‖x‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (hbound x) (pow_nonneg (norm_nonneg _) _)
    _ = K * (‖x‖ ^ m * TauCeti.heatKernel t x) := by rw [hexp_eq]; ring

/-- Every polynomial moment `x ↦ ‖x‖ ^ m` is integrable under `vpouMarginalMeasure p₀ τ` when
`p₀` is supported in a closed ball. -/
theorem integrable_norm_pow_vpouMarginalMeasure {p₀ : Measure E} [IsProbabilityMeasure p₀]
    {R τ : ℝ} (hτ : 0 < τ) (hsupp : ∀ᵐ x₀ ∂p₀, ‖x₀‖ ≤ R) (m : ℕ) :
    Integrable (fun x : E ↦ ‖x‖ ^ m) (vpouMarginalMeasure p₀ τ) := by
  rw [vpouMarginalMeasure_def, MeasureTheory.integrable_weightedLebesgue_iff
    (continuous_vpouMarginalDensity hτ).aestronglyMeasurable
    (Eventually.of_forall (vpouMarginalDensity_nonneg hτ))]
  simpa [smul_eq_mul, mul_comm] using integrable_norm_pow_mul_vpouMarginalDensity hτ hsupp m

private def vpouFDeriv1 (τ : ℝ) (x₀ y : E) : E →L[ℝ] ℝ :=
  innerSL ℝ ((-(vpouVar τ)⁻¹ * vpouTransitionDensity τ x₀ y) • (y - vpouMeanCoeff τ • x₀))

private def vpouHessLin (τ : ℝ) (x₀ y : E) : E →L[ℝ] E :=
  (((vpouVar τ) ^ 2)⁻¹ * vpouTransitionDensity τ x₀ y) •
      (innerSL ℝ (y - vpouMeanCoeff τ • x₀)).smulRight (y - vpouMeanCoeff τ • x₀) -
    ((vpouVar τ)⁻¹ * vpouTransitionDensity τ x₀ y) • ContinuousLinearMap.id ℝ E

private def vpouFDeriv2 (τ : ℝ) (x₀ y : E) : E →L[ℝ] (E →L[ℝ] ℝ) :=
  (innerSL ℝ).comp (vpouHessLin τ x₀ y)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma continuous_vpouFDeriv1_joint (τ : ℝ) :
    Continuous (fun p : E × E ↦ vpouFDeriv1 τ p.1 p.2) := by
  unfold vpouFDeriv1
  refine (innerSL ℝ).continuous.comp ?_
  exact (continuous_const.mul (continuous_vpouTransitionDensity_joint τ)).smul
    (continuous_snd.sub (continuous_const.smul continuous_fst))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma continuous_vpouFDeriv2_joint (τ : ℝ) :
    Continuous (fun p : E × E ↦ vpouFDeriv2 τ p.1 p.2) := by
  unfold vpouFDeriv2 vpouHessLin
  have hcomp : Continuous (fun L : E →L[ℝ] E ↦ (innerSL ℝ).comp L) :=
    (ContinuousLinearMap.compL ℝ E E (E →L[ℝ] ℝ) (innerSL ℝ)).continuous
  refine hcomp.comp ?_
  have hz : Continuous (fun p : E × E ↦ p.2 - vpouMeanCoeff τ • p.1) :=
    continuous_snd.sub (continuous_const.smul continuous_fst)
  have hsmulRight : Continuous (fun p : E × E ↦
      (innerSL ℝ (p.2 - vpouMeanCoeff τ • p.1)).smulRight (p.2 - vpouMeanCoeff τ • p.1)) := by
    have hbil : Continuous (fun q : (E →L[ℝ] ℝ) × E ↦ q.1.smulRight q.2) :=
      (ContinuousLinearMap.smulRightL ℝ E E).continuous₂
    exact hbil.comp (((innerSL ℝ).continuous.comp hz).prodMk hz)
  have h1 : Continuous (fun p : E × E ↦
      (((vpouVar τ) ^ 2)⁻¹ * vpouTransitionDensity τ p.1 p.2) •
        (innerSL ℝ (p.2 - vpouMeanCoeff τ • p.1)).smulRight (p.2 - vpouMeanCoeff τ • p.1)) :=
    (continuous_const.mul (continuous_vpouTransitionDensity_joint τ)).smul hsmulRight
  have h2 : Continuous (fun p : E × E ↦
      ((vpouVar τ)⁻¹ * vpouTransitionDensity τ p.1 p.2) • ContinuousLinearMap.id ℝ E) :=
    (continuous_const.mul (continuous_vpouTransitionDensity_joint τ)).smul continuous_const
  exact h1.sub h2

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma hasFDerivAt_vpouFDeriv1 {τ : ℝ} (hτ : 0 < τ) (x₀ y : E) :
    HasFDerivAt (fun z : E ↦ vpouFDeriv1 τ x₀ z) (vpouFDeriv2 τ x₀ y) y := by
  have hu := hasFDerivAt_vpouTransitionDensity_space hτ x₀ y
  have hcoeff : HasFDerivAt (fun z : E ↦ -(vpouVar τ)⁻¹ * vpouTransitionDensity τ x₀ z)
      (-(vpouVar τ)⁻¹ • vpouFDeriv1 τ x₀ y) y := hu.const_mul (-(vpouVar τ)⁻¹)
  have hz : HasFDerivAt (fun z : E ↦ z - vpouMeanCoeff τ • x₀)
      (ContinuousLinearMap.id ℝ E) y := (hasFDerivAt_id y).sub_const _
  have hgrad : HasFDerivAt
      (fun z : E ↦ (-(vpouVar τ)⁻¹ * vpouTransitionDensity τ x₀ z) • (z - vpouMeanCoeff τ • x₀))
      (vpouHessLin τ x₀ y) y := by
    have hsmul := hcoeff.smul hz
    convert hsmul using 1
    ext v
    simp only [vpouHessLin, vpouFDeriv1, FunLike.coe_sub, FunLike.coe_add,
      FunLike.coe_smul, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.id_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
      innerSL_apply_apply, real_inner_smul_left]
    rw [sub_eq_add_neg, add_comm]
    congr 1
    · rw [← neg_smul, neg_mul]
    · rw [smul_smul]
      congr 1
      simp only [smul_eq_mul]
      ring
  exact (innerSL ℝ).hasFDerivAt.comp y hgrad

omit [MeasurableSpace E] [BorelSpace E] in
private lemma exists_bound_on_ball_of_continuous {F : Type*} [NormedAddCommGroup F]
    {g : E × E → F} (hg : Continuous g) (R : ℝ) (x : E) :
    ∃ M ≥ 0, ∀ x₀ y : E, ‖x₀‖ ≤ R → y ∈ Metric.ball x 1 → ‖g (x₀, y)‖ ≤ M := by
  have hcomp : IsCompact (Metric.closedBall (0 : E) R ×ˢ Metric.closedBall x 1) :=
    (isCompact_closedBall (0 : E) R).prod (isCompact_closedBall x 1)
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hg.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun x₀ y hx₀ hy ↦ ?_⟩
  have hmem : (x₀, y) ∈ Metric.closedBall (0 : E) R ×ˢ Metric.closedBall x 1 :=
    ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hx₀, Metric.ball_subset_closedBall hy⟩
  exact (hM (x₀, y) hmem).trans (le_max_left _ _)

private lemma integrable_smul_gradient_vpouTransitionDensity {p₀ : Measure E}
    [IsProbabilityMeasure p₀] {w : E → ℝ} {R B τ : ℝ} (hτ : 0 < τ)
    (hsupp : ∀ᵐ x₀ ∂p₀, ‖x₀‖ ≤ R)
    (hw_meas : AEStronglyMeasurable w p₀)
    (hw_bdd : ∀ᵐ x₀ ∂p₀, |w x₀| ≤ B) (x : E) :
    Integrable (fun x₀ ↦ w x₀ • ∇ (fun y : E ↦ vpouTransitionDensity τ x₀ y) x) p₀ := by
  obtain ⟨M, _, hbound⟩ := exists_bound_on_ball_of_continuous
    (continuous_vpouFDeriv1_joint (E := E) τ) R x
  have hcont : Continuous (fun x₀ ↦ ∇ (fun y : E ↦ vpouTransitionDensity τ x₀ y) x) := by
    have heq : (fun x₀ ↦ ∇ (fun y : E ↦ vpouTransitionDensity τ x₀ y) x) =
        fun x₀ ↦ (-(vpouVar τ)⁻¹ * vpouTransitionDensity τ x₀ x) •
          (x - vpouMeanCoeff τ • x₀) := by
      ext x₀; exact gradient_vpouTransitionDensity hτ x₀ x
    rw [heq]
    exact (continuous_const.mul (continuous_vpouTransitionDensity_init τ x)).smul
      (continuous_const.sub (continuous_const.smul continuous_id))
  refine Integrable.of_bound (hw_meas.smul hcont.aestronglyMeasurable) (max B 0 * M) ?_
  filter_upwards [hsupp, hw_bdd] with x₀ hx₀ hwx
  rw [norm_smul, Real.norm_eq_abs]
  have hgn : ‖∇ (fun y : E ↦ vpouTransitionDensity τ x₀ y) x‖ = ‖vpouFDeriv1 τ x₀ x‖ := by
    rw [vpouFDeriv1, ← gradient_vpouTransitionDensity hτ, ← toDual_eq_innerSL,
      LinearIsometryEquiv.norm_map]
  rw [hgn]
  exact mul_le_mul (hwx.trans (le_max_left _ _))
    (hbound x₀ x hx₀ (Metric.mem_ball_self zero_lt_one)) (norm_nonneg _) (le_max_right _ _)

/-- Fréchet differentiability under the integral sign for `vpouWeightedDensity p₀ w τ`. -/
theorem hasFDerivAt_vpouWeightedDensity {p₀ : Measure E} [IsProbabilityMeasure p₀]
    {w : E → ℝ} {R B τ : ℝ} (hτ : 0 < τ)
    (hsupp : ∀ᵐ x₀ ∂p₀, ‖x₀‖ ≤ R)
    (hw_meas : AEStronglyMeasurable w p₀)
    (hw_bdd : ∀ᵐ x₀ ∂p₀, |w x₀| ≤ B) (x : E) :
    HasFDerivAt (vpouWeightedDensity p₀ w τ)
      (∫ x₀, w x₀ • innerSL ℝ (∇ (fun y : E ↦ vpouTransitionDensity τ x₀ y) x) ∂p₀) x := by
  obtain ⟨M, _, hbound⟩ := exists_bound_on_ball_of_continuous
    (continuous_vpouFDeriv1_joint (E := E) τ) R x
  have hF_meas : ∀ᶠ y in 𝓝 x,
      AEStronglyMeasurable (fun x₀ ↦ w x₀ * vpouTransitionDensity τ x₀ y) p₀ :=
    Eventually.of_forall fun y ↦
      hw_meas.mul (continuous_vpouTransitionDensity_init τ y).aestronglyMeasurable
  have hF_int : Integrable (fun x₀ ↦ w x₀ * vpouTransitionDensity τ x₀ x) p₀ :=
    integrable_mul_vpouTransitionDensity_init hτ hw_meas hw_bdd x
  have hF'_meas : AEStronglyMeasurable (fun x₀ ↦ w x₀ • vpouFDeriv1 τ x₀ x) p₀ :=
    hw_meas.smul ((continuous_vpouFDeriv1_joint τ).comp
      (continuous_id.prodMk continuous_const)).aestronglyMeasurable
  have h_bound : ∀ᵐ x₀ ∂p₀, ∀ y ∈ Metric.ball x 1,
      ‖w x₀ • vpouFDeriv1 τ x₀ y‖ ≤ max B 0 * M := by
    filter_upwards [hsupp, hw_bdd] with x₀ hx₀ hwx y hy
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (hwx.trans (le_max_left _ _)) (hbound x₀ y hx₀ hy)
      (norm_nonneg _) (le_max_right _ _)
  have h_diff : ∀ᵐ x₀ ∂p₀, ∀ y ∈ Metric.ball x 1,
      HasFDerivAt (fun z ↦ w x₀ * vpouTransitionDensity τ x₀ z) (w x₀ • vpouFDeriv1 τ x₀ y) y :=
    Eventually.of_forall fun x₀ y _ ↦
      (hasFDerivAt_vpouTransitionDensity_space hτ x₀ y).const_mul (w x₀)
  have hres := hasFDerivAt_integral_of_dominated_of_fderiv_le (Metric.ball_mem_nhds x zero_lt_one)
    hF_meas hF_int hF'_meas h_bound (integrable_const _) h_diff
  have hgrad_eq : ∀ x₀ : E, vpouFDeriv1 τ x₀ x =
      innerSL ℝ (∇ (fun y : E ↦ vpouTransitionDensity τ x₀ y) x) := fun x₀ ↦ by
    rw [vpouFDeriv1, gradient_vpouTransitionDensity hτ]
  simpa only [vpouWeightedDensity_def, hgrad_eq] using hres

/-- Spatial gradient of `vpouWeightedDensity p₀ w τ` via differentiation under the integral sign. -/
theorem gradient_vpouWeightedDensity {p₀ : Measure E} [IsProbabilityMeasure p₀]
    {w : E → ℝ} {R B τ : ℝ} (hτ : 0 < τ)
    (hsupp : ∀ᵐ x₀ ∂p₀, ‖x₀‖ ≤ R)
    (hw_meas : AEStronglyMeasurable w p₀)
    (hw_bdd : ∀ᵐ x₀ ∂p₀, |w x₀| ≤ B) (x : E) :
    ∇ (vpouWeightedDensity p₀ w τ) x =
      ∫ x₀, w x₀ • ∇ (fun y : E ↦ vpouTransitionDensity τ x₀ y) x ∂p₀ := by
  have hf := hasFDerivAt_vpouWeightedDensity hτ hsupp hw_meas hw_bdd x
  have hint_grad := integrable_smul_gradient_vpouTransitionDensity hτ hsupp hw_meas hw_bdd x
  have hcomm : ∫ x₀, w x₀ • innerSL ℝ (∇ (fun y : E ↦ vpouTransitionDensity τ x₀ y) x) ∂p₀ =
      innerSL ℝ (∫ x₀, w x₀ • ∇ (fun y : E ↦ vpouTransitionDensity τ x₀ y) x ∂p₀) := by
    have hmap : ∀ x₀, w x₀ • innerSL ℝ (∇ (fun y : E ↦ vpouTransitionDensity τ x₀ y) x) =
        innerSL ℝ (w x₀ • ∇ (fun y : E ↦ vpouTransitionDensity τ x₀ y) x) := fun x₀ ↦ by
      rw [map_smul]
    simp_rw [hmap]
    exact ContinuousLinearMap.integral_comp_comm (innerSL ℝ) hint_grad
  rw [hcomm, ← toDual_eq_innerSL] at hf
  exact (hasGradientAt_iff_hasFDerivAt.mpr hf).gradient

private lemma hasFDerivAt_fderiv_vpouWeightedDensity {p₀ : Measure E} [IsProbabilityMeasure p₀]
    {w : E → ℝ} {R B τ : ℝ} (hτ : 0 < τ)
    (hsupp : ∀ᵐ x₀ ∂p₀, ‖x₀‖ ≤ R)
    (hw_meas : AEStronglyMeasurable w p₀)
    (hw_bdd : ∀ᵐ x₀ ∂p₀, |w x₀| ≤ B) (x : E) :
    HasFDerivAt (fderiv ℝ (vpouWeightedDensity p₀ w τ))
      (∫ x₀, w x₀ • vpouFDeriv2 τ x₀ x ∂p₀) x := by
  have hfderiv_eq : fderiv ℝ (vpouWeightedDensity p₀ w τ) =
      fun y ↦ ∫ x₀, w x₀ • vpouFDeriv1 τ x₀ y ∂p₀ := by
    funext y
    have h1 := (hasFDerivAt_vpouWeightedDensity hτ hsupp hw_meas hw_bdd y).fderiv
    have h2 : ∀ x₀, innerSL ℝ (∇ (fun z : E ↦ vpouTransitionDensity τ x₀ z) y) =
        vpouFDeriv1 τ x₀ y := fun x₀ ↦ by
      rw [vpouFDeriv1, gradient_vpouTransitionDensity hτ]
    simp_rw [h2] at h1
    exact h1
  rw [hfderiv_eq]
  obtain ⟨M₁, _, hbound₁⟩ := exists_bound_on_ball_of_continuous
    (continuous_vpouFDeriv1_joint (E := E) τ) R x
  obtain ⟨M₂, _, hbound₂⟩ := exists_bound_on_ball_of_continuous
    (continuous_vpouFDeriv2_joint (E := E) τ) R x
  have hF_meas : ∀ᶠ y in 𝓝 x, AEStronglyMeasurable (fun x₀ ↦ w x₀ • vpouFDeriv1 τ x₀ y) p₀ :=
    Eventually.of_forall fun y ↦
      hw_meas.smul ((continuous_vpouFDeriv1_joint τ).comp
        (continuous_id.prodMk continuous_const)).aestronglyMeasurable
  have hF_int : Integrable (fun x₀ ↦ w x₀ • vpouFDeriv1 τ x₀ x) p₀ := by
    refine Integrable.of_bound (hF_meas.self_of_nhds) (max B 0 * M₁) ?_
    filter_upwards [hsupp, hw_bdd] with x₀ hx₀ hwx
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (hwx.trans (le_max_left _ _))
      (hbound₁ x₀ x hx₀ (Metric.mem_ball_self zero_lt_one)) (norm_nonneg _) (le_max_right _ _)
  have hF'_meas : AEStronglyMeasurable (fun x₀ ↦ w x₀ • vpouFDeriv2 τ x₀ x) p₀ :=
    hw_meas.smul ((continuous_vpouFDeriv2_joint τ).comp
      (continuous_id.prodMk continuous_const)).aestronglyMeasurable
  have h_bound : ∀ᵐ x₀ ∂p₀, ∀ y ∈ Metric.ball x 1,
      ‖w x₀ • vpouFDeriv2 τ x₀ y‖ ≤ max B 0 * M₂ := by
    filter_upwards [hsupp, hw_bdd] with x₀ hx₀ hwx y hy
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (hwx.trans (le_max_left _ _)) (hbound₂ x₀ y hx₀ hy)
      (norm_nonneg _) (le_max_right _ _)
  have h_diff : ∀ᵐ x₀ ∂p₀, ∀ y ∈ Metric.ball x 1,
      HasFDerivAt (fun z ↦ w x₀ • vpouFDeriv1 τ x₀ z) (w x₀ • vpouFDeriv2 τ x₀ y) y :=
    Eventually.of_forall fun x₀ y _ ↦ (hasFDerivAt_vpouFDeriv1 hτ x₀ y).const_smul (w x₀)
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le (Metric.ball_mem_nhds x zero_lt_one)
    hF_meas hF_int hF'_meas h_bound (integrable_const _) h_diff

/-- The weighted VP-OU density is `C²` in space when `p₀` is supported in a closed ball and `w`
is bounded measurable. -/
theorem contDiff_two_vpouWeightedDensity_space {p₀ : Measure E} [IsProbabilityMeasure p₀]
    {w : E → ℝ} {R B τ : ℝ} (hτ : 0 < τ)
    (hsupp : ∀ᵐ x₀ ∂p₀, ‖x₀‖ ≤ R)
    (hw_meas : AEStronglyMeasurable w p₀)
    (hw_bdd : ∀ᵐ x₀ ∂p₀, |w x₀| ≤ B) :
    ContDiff ℝ 2 (vpouWeightedDensity p₀ w τ) := by
  rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 by norm_num, contDiff_succ_iff_fderiv]
  refine ⟨fun x ↦ (hasFDerivAt_vpouWeightedDensity hτ hsupp hw_meas hw_bdd x).differentiableAt,
    by simp, ?_⟩
  rw [Nat.cast_one, contDiff_one_iff_fderiv]
  refine ⟨fun x ↦
      (hasFDerivAt_fderiv_vpouWeightedDensity hτ hsupp hw_meas hw_bdd x).differentiableAt, ?_⟩
  have hf2_eq : fderiv ℝ (fderiv ℝ (vpouWeightedDensity p₀ w τ)) =
      fun y ↦ ∫ x₀, w x₀ • vpouFDeriv2 τ x₀ y ∂p₀ := by
    funext y
    exact (hasFDerivAt_fderiv_vpouWeightedDensity hτ hsupp hw_meas hw_bdd y).fderiv
  rw [hf2_eq, continuous_iff_continuousAt]
  intro x
  obtain ⟨M₂, _, hbound₂⟩ := exists_bound_on_ball_of_continuous
    (continuous_vpouFDeriv2_joint (E := E) τ) R x
  refine continuousAt_of_dominated
    (Eventually.of_forall fun y ↦
      hw_meas.smul ((continuous_vpouFDeriv2_joint τ).comp
        (continuous_id.prodMk continuous_const)).aestronglyMeasurable)
    (Filter.Eventually.mono (Metric.ball_mem_nhds x zero_lt_one) fun y hy ↦ by
      filter_upwards [hsupp, hw_bdd] with x₀ hx₀ hwx
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (hwx.trans (le_max_left _ _)) (hbound₂ x₀ y hx₀ hy)
        (norm_nonneg _) (le_max_right _ _))
    (integrable_const _)
    (Eventually.of_forall fun x₀ ↦
      (((continuous_vpouFDeriv2_joint (E := E) τ).comp
        (continuous_const.prodMk continuous_id)).continuousAt).const_smul (w x₀))

/-- Spatial Laplacian of `vpouWeightedDensity p₀ w τ` via differentiation under the integral
sign. -/
theorem laplacian_vpouWeightedDensity {p₀ : Measure E} [IsProbabilityMeasure p₀]
    {w : E → ℝ} {R B τ : ℝ} (hτ : 0 < τ)
    (hsupp : ∀ᵐ x₀ ∂p₀, ‖x₀‖ ≤ R)
    (hw_meas : AEStronglyMeasurable w p₀)
    (hw_bdd : ∀ᵐ x₀ ∂p₀, |w x₀| ≤ B) (x : E) :
    Δ (vpouWeightedDensity p₀ w τ) x =
      ∫ x₀, w x₀ * Δ (fun y : E ↦ vpouTransitionDensity τ x₀ y) x ∂p₀ := by
  rw [TauCeti.laplacian_eq_traceL,
    (hasFDerivAt_fderiv_vpouWeightedDensity hτ hsupp hw_meas hw_bdd x).fderiv]
  obtain ⟨M₂, _, hbound₂⟩ := exists_bound_on_ball_of_continuous
    (continuous_vpouFDeriv2_joint (E := E) τ) R x
  have hint2 : Integrable (fun x₀ ↦ w x₀ • vpouFDeriv2 τ x₀ x) p₀ := by
    refine Integrable.of_bound
      (hw_meas.smul ((continuous_vpouFDeriv2_joint τ).comp
        (continuous_id.prodMk continuous_const)).aestronglyMeasurable)
      (max B 0 * M₂) ?_
    filter_upwards [hsupp, hw_bdd] with x₀ hx₀ hwx
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (hwx.trans (le_max_left _ _))
      (hbound₂ x₀ x hx₀ (Metric.mem_ball_self zero_lt_one)) (norm_nonneg _) (le_max_right _ _)
  rw [← ContinuousLinearMap.integral_comp_comm TauCeti.traceL hint2]
  refine integral_congr_ae (Eventually.of_forall fun x₀ ↦ ?_)
  dsimp only
  rw [map_smul, smul_eq_mul, TauCeti.laplacian_eq_traceL]
  congr 2
  have hf1 : fderiv ℝ (fun y : E ↦ vpouTransitionDensity τ x₀ y) =
      fun y ↦ vpouFDeriv1 τ x₀ y := by
    funext y
    exact (hasFDerivAt_vpouTransitionDensity_space hτ x₀ y).fderiv
  rw [hf1]
  exact (hasFDerivAt_vpouFDeriv1 hτ x₀ x).fderiv.symm

private def vpouTimeDerivExpr (s : ℝ) (x₀ x : E) : ℝ :=
  ((Module.finrank ℝ E : ℝ) -
    (vpouVar s)⁻¹ * ⟪x, x - vpouMeanCoeff s • x₀⟫_ℝ +
    (‖x - vpouMeanCoeff s • x₀‖ ^ 2 / vpouVar s ^ 2 -
      (Module.finrank ℝ E : ℝ) / vpouVar s)) * vpouTransitionDensity s x₀ x

omit [MeasurableSpace E] [BorelSpace E] in
private lemma vpouTimeDerivExpr_eq {s : ℝ} (hs : 0 < s) (x₀ x : E) :
    vpouTimeDerivExpr s x₀ x =
      (Module.finrank ℝ E : ℝ) * vpouTransitionDensity s x₀ x +
        ⟪x, ∇ (fun y : E ↦ vpouTransitionDensity s x₀ y) x⟫_ℝ +
        Δ (fun y : E ↦ vpouTransitionDensity s x₀ y) x := by
  rw [vpouTimeDerivExpr, gradient_vpouTransitionDensity hs, laplacian_vpouTransitionDensity hs,
    real_inner_smul_right]
  ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma continuousOn_vpouTimeDerivExpr (x : E) {a b : ℝ} (ha : 0 < a) (R : ℝ) :
    ContinuousOn (fun p : E × ℝ ↦ vpouTimeDerivExpr p.2 p.1 x)
      (Metric.closedBall (0 : E) R ×ˢ Set.Icc a b) := by
  have hv_pos : ∀ p ∈ Metric.closedBall (0 : E) R ×ˢ Set.Icc a b, 0 < vpouVar p.2 := fun p hp ↦
    vpouVar_pos (lt_of_lt_of_le ha hp.2.1)
  have hv_cont : Continuous (fun p : E × ℝ ↦ vpouVar p.2) :=
    (contDiff_vpouVar (k := ⊤)).continuous.comp continuous_snd
  have hm_cont : Continuous (fun p : E × ℝ ↦ vpouMeanCoeff p.2) :=
    (contDiff_vpouMeanCoeff (k := ⊤)).continuous.comp continuous_snd
  have hz_cont : Continuous (fun p : E × ℝ ↦ x - vpouMeanCoeff p.2 • p.1) :=
    continuous_const.sub (hm_cont.smul continuous_fst)
  have hdens : ContinuousOn (fun p : E × ℝ ↦ vpouTransitionDensity p.2 p.1 x)
      (Metric.closedBall (0 : E) R ×ˢ Set.Icc a b) := by
    have heq : (fun p : E × ℝ ↦ vpouTransitionDensity p.2 p.1 x) =
        fun p : E × ℝ ↦ (2 * Real.pi * vpouVar p.2) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
          Real.exp (-‖x - vpouMeanCoeff p.2 • p.1‖ ^ 2 / (2 * vpouVar p.2)) := by
      ext p; exact vpouTransitionDensity_eq_exp p.2 p.1 x
    rw [heq]
    refine ContinuousOn.mul ?_ ?_
    · refine ContinuousOn.rpow_const (continuous_const.mul hv_cont).continuousOn
        fun p hp ↦ Or.inl ?_
      have := hv_pos p hp
      positivity
    · refine Real.continuous_exp.comp_continuousOn ?_
      refine ((hz_cont.norm.pow 2).neg.continuousOn).div (continuous_const.mul hv_cont).continuousOn
        fun p hp ↦ ?_
      have := hv_pos p hp
      positivity
  unfold vpouTimeDerivExpr
  refine ContinuousOn.mul ?_ hdens
  refine (continuousOn_const.sub ?_).add ?_
  · refine (hv_cont.continuousOn.inv₀ fun p hp ↦ (hv_pos p hp).ne').mul ?_
    exact (continuous_const.inner hz_cont).continuousOn
  · refine ((hz_cont.norm.pow 2).continuousOn.div (hv_cont.pow 2).continuousOn
        fun p hp ↦ pow_ne_zero 2 (hv_pos p hp).ne').sub ?_
    exact continuousOn_const.div hv_cont.continuousOn fun p hp ↦ (hv_pos p hp).ne'

/-- Time differentiation under the integral sign for `vpouWeightedDensity p₀ w s x`. -/
theorem hasDerivAt_vpouWeightedDensity_time {p₀ : Measure E} [IsProbabilityMeasure p₀]
    {w : E → ℝ} {R B τ : ℝ} (hτ : 0 < τ)
    (hsupp : ∀ᵐ x₀ ∂p₀, ‖x₀‖ ≤ R)
    (hw_meas : AEStronglyMeasurable w p₀)
    (hw_bdd : ∀ᵐ x₀ ∂p₀, |w x₀| ≤ B) (x : E) :
    HasDerivAt (fun s : ℝ ↦ vpouWeightedDensity p₀ w s x)
      (∫ x₀, w x₀ * deriv (fun s : ℝ ↦ vpouTransitionDensity s x₀ x) τ ∂p₀) τ := by
  have hhalf : 0 < τ / 2 := half_pos hτ
  have hcomp : IsCompact (Metric.closedBall (0 : E) R ×ˢ Set.Icc (τ / 2) (3 * τ / 2)) :=
    (isCompact_closedBall (0 : E) R).prod isCompact_Icc
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn
    (continuousOn_vpouTimeDerivExpr x hhalf R)
  have hball_sub : Metric.ball τ (τ / 2) ⊆ Set.Icc (τ / 2) (3 * τ / 2) := fun s hs ↦ by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
    constructor <;> linarith
  have hF_meas : ∀ᶠ s in 𝓝 τ,
      AEStronglyMeasurable (fun x₀ ↦ w x₀ * vpouTransitionDensity s x₀ x) p₀ :=
    Eventually.of_forall fun s ↦
      hw_meas.mul (continuous_vpouTransitionDensity_init s x).aestronglyMeasurable
  have hF_int : Integrable (fun x₀ ↦ w x₀ * vpouTransitionDensity τ x₀ x) p₀ :=
    integrable_mul_vpouTransitionDensity_init hτ hw_meas hw_bdd x
  have hF'_meas : AEStronglyMeasurable (fun x₀ ↦ w x₀ * vpouTimeDerivExpr τ x₀ x) p₀ := by
    have hcont : Continuous (fun x₀ ↦ vpouTimeDerivExpr τ x₀ x) := by
      unfold vpouTimeDerivExpr
      have hz : Continuous (fun x₀ : E ↦ x - vpouMeanCoeff τ • x₀) :=
        continuous_const.sub (continuous_const.smul continuous_id)
      refine ((continuous_const.sub (continuous_const.mul (continuous_const.inner hz))).add
        (((hz.norm.pow 2).div_const _).sub continuous_const)).mul
        (continuous_vpouTransitionDensity_init τ x)
    exact hw_meas.mul hcont.aestronglyMeasurable
  have h_bound : ∀ᵐ x₀ ∂p₀, ∀ s ∈ Metric.ball τ (τ / 2),
      ‖w x₀ * vpouTimeDerivExpr s x₀ x‖ ≤ max B 0 * max M 0 := by
    filter_upwards [hsupp, hw_bdd] with x₀ hx₀ hwx s hs
    have hmem : (x₀, s) ∈ Metric.closedBall (0 : E) R ×ˢ Set.Icc (τ / 2) (3 * τ / 2) :=
      ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hx₀, hball_sub hs⟩
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul (hwx.trans (le_max_left _ _))
      ((hM (x₀, s) hmem).trans (le_max_left _ _)) (norm_nonneg _) (le_max_right _ _)
  have h_diff : ∀ᵐ x₀ ∂p₀, ∀ s ∈ Metric.ball τ (τ / 2),
      HasDerivAt (fun r ↦ w x₀ * vpouTransitionDensity r x₀ x)
        (w x₀ * vpouTimeDerivExpr s x₀ x) s := by
    refine Eventually.of_forall fun x₀ s hs ↦ ?_
    have hs_pos : 0 < s := lt_of_lt_of_le hhalf (hball_sub hs).1
    rw [vpouTimeDerivExpr_eq hs_pos]
    exact (hasDerivAt_vpouTransitionDensity_fokkerPlanck hs_pos x₀ x).const_mul (w x₀)
  have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds τ hhalf)
    hF_meas hF_int hF'_meas h_bound (integrable_const _) h_diff
  have hderiv_eq : ∀ x₀ : E, vpouTimeDerivExpr τ x₀ x =
      deriv (fun s : ℝ ↦ vpouTransitionDensity s x₀ x) τ := fun x₀ ↦ by
    rw [vpouTimeDerivExpr_eq hτ]
    exact (hasDerivAt_vpouTransitionDensity_fokkerPlanck hτ x₀ x).deriv.symm
  simpa only [vpouWeightedDensity_apply, hderiv_eq] using hres.2

/-- Forward VP-OU Fokker–Planck PDE for `vpouWeightedDensity p₀ w τ`:
`∂_τ u(τ, x) = d · u(τ, x) + ⟪x, ∇u(τ, x)⟫ + Δu(τ, x)`. -/
theorem hasDerivAt_vpouWeightedDensity_fokkerPlanck {p₀ : Measure E} [IsProbabilityMeasure p₀]
    {w : E → ℝ} {R B τ : ℝ} (hτ : 0 < τ)
    (hsupp : ∀ᵐ x₀ ∂p₀, ‖x₀‖ ≤ R)
    (hw_meas : AEStronglyMeasurable w p₀)
    (hw_bdd : ∀ᵐ x₀ ∂p₀, |w x₀| ≤ B) (x : E) :
    HasDerivAt (fun s : ℝ ↦ vpouWeightedDensity p₀ w s x)
      ((Module.finrank ℝ E : ℝ) * vpouWeightedDensity p₀ w τ x +
        ⟪x, ∇ (vpouWeightedDensity p₀ w τ) x⟫_ℝ +
        Δ (vpouWeightedDensity p₀ w τ) x) τ := by
  have htime := hasDerivAt_vpouWeightedDensity_time hτ hsupp hw_meas hw_bdd x
  convert htime using 1
  have hderiv : ∀ x₀ : E, deriv (fun s : ℝ ↦ vpouTransitionDensity s x₀ x) τ =
      (Module.finrank ℝ E : ℝ) * vpouTransitionDensity τ x₀ x +
        ⟪x, ∇ (fun y : E ↦ vpouTransitionDensity τ x₀ y) x⟫_ℝ +
        Δ (fun y : E ↦ vpouTransitionDensity τ x₀ y) x := fun x₀ ↦
    (hasDerivAt_vpouTransitionDensity_fokkerPlanck hτ x₀ x).deriv
  simp_rw [hderiv, mul_add]
  have hint1 : Integrable (fun x₀ ↦ w x₀ * ((Module.finrank ℝ E : ℝ) *
      vpouTransitionDensity τ x₀ x)) p₀ := by
    have heq : (fun x₀ ↦ w x₀ * ((Module.finrank ℝ E : ℝ) * vpouTransitionDensity τ x₀ x)) =
        fun x₀ ↦ (Module.finrank ℝ E : ℝ) * (w x₀ * vpouTransitionDensity τ x₀ x) := by
      ext x₀; ring
    rw [heq]
    exact (integrable_mul_vpouTransitionDensity_init hτ hw_meas hw_bdd x).const_mul _
  have hint_grad := integrable_smul_gradient_vpouTransitionDensity hτ hsupp hw_meas hw_bdd x
  have hint2 : Integrable
      (fun x₀ ↦ w x₀ * ⟪x, ∇ (fun y : E ↦ vpouTransitionDensity τ x₀ y) x⟫_ℝ) p₀ := by
    have heq : (fun x₀ ↦ w x₀ * ⟪x, ∇ (fun y : E ↦ vpouTransitionDensity τ x₀ y) x⟫_ℝ) =
        fun x₀ ↦ innerSL ℝ x (w x₀ • ∇ (fun y : E ↦ vpouTransitionDensity τ x₀ y) x) := by
      ext x₀; simp [innerSL_apply_apply]
    rw [heq]
    exact (innerSL ℝ x).integrable_comp hint_grad
  obtain ⟨M₂, _, hbound₂⟩ := exists_bound_on_ball_of_continuous
    (continuous_vpouFDeriv2_joint (E := E) τ) R x
  have hint3 : Integrable
      (fun x₀ ↦ w x₀ * Δ (fun y : E ↦ vpouTransitionDensity τ x₀ y) x) p₀ := by
    have heq : (fun x₀ ↦ w x₀ * Δ (fun y : E ↦ vpouTransitionDensity τ x₀ y) x) =
        fun x₀ ↦ TauCeti.traceL (E := E) (F := ℝ) (w x₀ • vpouFDeriv2 τ x₀ x) := by
      ext x₀
      rw [map_smul, smul_eq_mul, TauCeti.laplacian_eq_traceL]
      congr 2
      have hf1 : fderiv ℝ (fun y : E ↦ vpouTransitionDensity τ x₀ y) =
          fun y ↦ vpouFDeriv1 τ x₀ y := by
        funext y; exact (hasFDerivAt_vpouTransitionDensity_space hτ x₀ y).fderiv
      rw [hf1]
      exact (hasFDerivAt_vpouFDeriv1 hτ x₀ x).fderiv
    rw [heq]
    refine (TauCeti.traceL (E := E) (F := ℝ)).integrable_comp ?_
    refine Integrable.of_bound
      (hw_meas.smul ((continuous_vpouFDeriv2_joint τ).comp
        (continuous_id.prodMk continuous_const)).aestronglyMeasurable)
      (max B 0 * M₂) ?_
    filter_upwards [hsupp, hw_bdd] with x₀ hx₀ hwx
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (hwx.trans (le_max_left _ _))
      (hbound₂ x₀ x hx₀ (Metric.mem_ball_self zero_lt_one)) (norm_nonneg _) (le_max_right _ _)
  have hint12 : Integrable (fun x₀ ↦
      w x₀ * ((Module.finrank ℝ E : ℝ) * vpouTransitionDensity τ x₀ x) +
      w x₀ * ⟪x, ∇ (fun y : E ↦ vpouTransitionDensity τ x₀ y) x⟫_ℝ) p₀ :=
    hint1.add hint2
  rw [integral_add hint12 hint3, integral_add hint1 hint2]
  have hterm1 : ∫ x₀, w x₀ * ((Module.finrank ℝ E : ℝ) * vpouTransitionDensity τ x₀ x) ∂p₀ =
      (Module.finrank ℝ E : ℝ) * vpouWeightedDensity p₀ w τ x := by
    rw [vpouWeightedDensity_apply, ← integral_const_mul]
    congr 1; ext x₀; ring
  have hterm2 : ∫ x₀, w x₀ * ⟪x, ∇ (fun y : E ↦ vpouTransitionDensity τ x₀ y) x⟫_ℝ ∂p₀ =
      ⟪x, ∇ (vpouWeightedDensity p₀ w τ) x⟫_ℝ := by
    rw [gradient_vpouWeightedDensity hτ hsupp hw_meas hw_bdd x]
    have heq : (fun x₀ ↦ w x₀ * ⟪x, ∇ (fun y : E ↦ vpouTransitionDensity τ x₀ y) x⟫_ℝ) =
        fun x₀ ↦ innerSL ℝ x (w x₀ • ∇ (fun y : E ↦ vpouTransitionDensity τ x₀ y) x) := by
      ext x₀; simp [innerSL_apply_apply]
    rw [heq]
    simpa [innerSL_apply_apply] using
      ContinuousLinearMap.integral_comp_comm (innerSL ℝ x) hint_grad
  have hterm3 : ∫ x₀, w x₀ * Δ (fun y : E ↦ vpouTransitionDensity τ x₀ y) x ∂p₀ =
      Δ (vpouWeightedDensity p₀ w τ) x :=
    (laplacian_vpouWeightedDensity hτ hsupp hw_meas hw_bdd x).symm
  rw [hterm1, hterm2, hterm3]

/-! ### Corollaries for the marginal VP-OU density -/

/-- Spatial gradient of `vpouMarginalDensity p₀ τ` when `p₀` is supported in a closed ball. -/
theorem gradient_vpouMarginalDensity {p₀ : Measure E} [IsProbabilityMeasure p₀]
    {R τ : ℝ} (hτ : 0 < τ) (hsupp : ∀ᵐ x₀ ∂p₀, ‖x₀‖ ≤ R) (x : E) :
    ∇ (vpouMarginalDensity p₀ τ) x =
      ∫ x₀, ∇ (fun y : E ↦ vpouTransitionDensity τ x₀ y) x ∂p₀ := by
  have heq : vpouMarginalDensity p₀ τ = vpouWeightedDensity p₀ (fun _ ↦ 1) τ := by
    ext y; exact vpouMarginalDensity_eq_vpouWeightedDensity_one p₀ τ y
  rw [heq]
  have h := gradient_vpouWeightedDensity (w := fun _ ↦ 1) (B := 1) hτ hsupp
    aestronglyMeasurable_const (Eventually.of_forall fun _ ↦ by norm_num) x
  simpa only [one_smul] using h

/-- The marginal VP-OU density is `C²` in space when `p₀` is supported in a closed ball. -/
theorem contDiff_two_vpouMarginalDensity_space {p₀ : Measure E} [IsProbabilityMeasure p₀]
    {R τ : ℝ} (hτ : 0 < τ) (hsupp : ∀ᵐ x₀ ∂p₀, ‖x₀‖ ≤ R) :
    ContDiff ℝ 2 (vpouMarginalDensity p₀ τ) := by
  have heq : vpouMarginalDensity p₀ τ = vpouWeightedDensity p₀ (fun _ ↦ 1) τ := by
    ext y; exact vpouMarginalDensity_eq_vpouWeightedDensity_one p₀ τ y
  rw [heq]
  exact contDiff_two_vpouWeightedDensity_space (w := fun _ ↦ 1) (B := 1) hτ hsupp
    aestronglyMeasurable_const (Eventually.of_forall fun _ ↦ by norm_num)

/-- Spatial Laplacian of `vpouMarginalDensity p₀ τ` when `p₀` is supported in a closed ball. -/
theorem laplacian_vpouMarginalDensity {p₀ : Measure E} [IsProbabilityMeasure p₀]
    {R τ : ℝ} (hτ : 0 < τ) (hsupp : ∀ᵐ x₀ ∂p₀, ‖x₀‖ ≤ R) (x : E) :
    Δ (vpouMarginalDensity p₀ τ) x =
      ∫ x₀, Δ (fun y : E ↦ vpouTransitionDensity τ x₀ y) x ∂p₀ := by
  have heq : vpouMarginalDensity p₀ τ = vpouWeightedDensity p₀ (fun _ ↦ 1) τ := by
    ext y; exact vpouMarginalDensity_eq_vpouWeightedDensity_one p₀ τ y
  rw [heq]
  have h := laplacian_vpouWeightedDensity (w := fun _ ↦ 1) (B := 1) hτ hsupp
    aestronglyMeasurable_const (Eventually.of_forall fun _ ↦ by norm_num) x
  simpa only [one_mul] using h

/-- Forward VP-OU Fokker–Planck PDE for `vpouMarginalDensity p₀ τ` when `p₀` is supported in a
closed ball. -/
theorem hasDerivAt_vpouMarginalDensity_fokkerPlanck {p₀ : Measure E} [IsProbabilityMeasure p₀]
    {R τ : ℝ} (hτ : 0 < τ) (hsupp : ∀ᵐ x₀ ∂p₀, ‖x₀‖ ≤ R) (x : E) :
    HasDerivAt (fun s : ℝ ↦ vpouMarginalDensity p₀ s x)
      ((Module.finrank ℝ E : ℝ) * vpouMarginalDensity p₀ τ x +
        ⟪x, ∇ (vpouMarginalDensity p₀ τ) x⟫_ℝ +
        Δ (vpouMarginalDensity p₀ τ) x) τ := by
  have heq : (fun s : ℝ ↦ vpouMarginalDensity p₀ s x) =
      fun s : ℝ ↦ vpouWeightedDensity p₀ (fun _ ↦ 1) s x := by
    ext s; exact vpouMarginalDensity_eq_vpouWeightedDensity_one p₀ s x
  have heq_τ : vpouMarginalDensity p₀ τ = vpouWeightedDensity p₀ (fun _ ↦ 1) τ := by
    ext y; exact vpouMarginalDensity_eq_vpouWeightedDensity_one p₀ τ y
  rw [heq, heq_τ]
  exact hasDerivAt_vpouWeightedDensity_fokkerPlanck (w := fun _ ↦ 1) (B := 1) hτ hsupp
    aestronglyMeasurable_const (Eventually.of_forall fun _ ↦ by norm_num) x

end BoundedSupport

end MarginalAndWeighted

end ProbabilityTheory
