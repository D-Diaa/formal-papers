module

public import PaperLib.Probability.JumpDirichletHeatKernel.JumpHeatBound
import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# Finite-Rate Symmetric Jump Semigroups, Majorants, and Symmetry

This file develops the basic operator calculus for bounded-rate symmetric jump kernels
$K : \mathbb{R}^d \times \mathbb{R}^d \to [0, \infty)$ with uniform jump rate
$\sup_x \int_{\mathbb{R}^d} K(x, y)\,dy \le \Lambda < \infty$:

1. Uniformized Markov step operator `ProbabilityTheory.kernelStepOp`, bounded generator
   `ProbabilityTheory.kernelGenOp`, Poisson semigroup `ProbabilityTheory.kernelSemigroup`,
   its semigroup property, and global time differentiation.
2. Pointwise integrable majorant `ProbabilityTheory.kernelMajorant`, $L^1$ contraction,
   and $L^2$ symmetry of step, generator, and semigroup operators.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal BigOperators

@[expose] public section

namespace ProbabilityTheory

/-! ### 1. Bounded-Rate Symmetric Kernels and Uniformized Poisson Semigroups -/

section BoundedKernelSemigroup

variable {d : ℕ}

/-- A measurable, nonnegative, symmetric jump kernel $K$ on $\mathbb{R}^d$ with uniform total jump
rate bounded above by $\Lambda > 0$. -/
structure IsBoundedSymmetricKernel
    (K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (Λ : ℝ) : Prop where
  rate_pos : 0 < Λ
  measurable : Measurable (Function.uncurry K)
  nonneg : ∀ x y, 0 ≤ K x y
  symm : ∀ x y, K x y = K y x
  integrable : ∀ x, Integrable (K x) volume
  integral_le : ∀ x, ∫ y, K x y ≤ Λ

/-- Total jump rate $k(x) = \int_{\mathbb{R}^d} K(x, y)\,dy$. -/
noncomputable def kernelRate
    (K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ y, K x y

/-- Uniformized Markov step operator
$(Q f)(x) = \Lambda^{-1} \int K(x, y) f(y)\,dy + (1 - \Lambda^{-1} k(x)) f(x)$. -/
noncomputable def kernelStepOp
    (K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (Λ : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Λ⁻¹ * (∫ y, K x y * f y) + (1 - Λ⁻¹ * kernelRate K x) * f x

/-- Bounded jump generator $(L f)(x) = \int K(x, y) f(y)\,dy - k(x) f(x)$. -/
noncomputable def kernelGenOp
    (K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (∫ y, K x y * f y) - kernelRate K x * f x

/-- Uniformized Poisson semigroup
$(P_t f)(x) = e^{-\Lambda t} \sum_{n=0}^{\infty} \frac{(\Lambda t)^n}{n!} (Q^n f)(x)$. -/
noncomputable def kernelSemigroup
    (K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (Λ : ℝ) (t : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.exp (-(Λ * t)) *
    ∑' n : ℕ, ((Λ * t) ^ n / (n.factorial : ℝ)) * ((kernelStepOp K Λ)^[n] f x)

/-- Time-uniform integrable majorant on $|r| \le R$:
$H_R(f)(x) = \sum_{n=0}^{\infty} \frac{(\Lambda R)^n}{n!} (Q^n |f|)(x)$. -/
noncomputable def kernelMajorant
    (K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (Λ : ℝ) (R : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑' n : ℕ, ((Λ * R) ^ n / (n.factorial : ℝ)) * ((kernelStepOp K Λ)^[n] (fun y ↦ |f y|) x)

lemma kernelRate_def (K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    kernelRate K x = ∫ y, K x y := rfl

lemma kernelGenOp_def (K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    kernelGenOp K f x = (∫ y, K x y * f y) - kernelRate K x * f x := rfl

lemma kernelSemigroup_def (K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (Λ t : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    kernelSemigroup K Λ t f x = Real.exp (-(Λ * t)) *
      ∑' n : ℕ, ((Λ * t) ^ n / (n.factorial : ℝ)) * ((kernelStepOp K Λ)^[n] f x) := rfl

lemma kernelRate_nonneg {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {Λ : ℝ}
    (hK : IsBoundedSymmetricKernel K Λ) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ kernelRate K x :=
  integral_nonneg fun y ↦ hK.nonneg x y

lemma kernelRate_le {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {Λ : ℝ}
    (hK : IsBoundedSymmetricKernel K Λ) (x : EuclideanSpace ℝ (Fin d)) :
    kernelRate K x ≤ Λ :=
  hK.integral_le x

lemma one_sub_inv_mul_kernelRate_nonneg
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {Λ : ℝ}
    (hK : IsBoundedSymmetricKernel K Λ) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ 1 - Λ⁻¹ * kernelRate K x := by
  have h1 : Λ⁻¹ * kernelRate K x ≤ 1 := by
    rw [inv_mul_le_iff₀ hK.rate_pos, mul_one]
    exact hK.integral_le x
  linarith

lemma measurable_kernelRate
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {Λ : ℝ}
    (hK : IsBoundedSymmetricKernel K Λ) :
    Measurable (kernelRate K) :=
  hK.measurable.stronglyMeasurable.integral_prod_right'.measurable

lemma kernelGenOp_eq_scale_sub
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {Λ : ℝ}
    (hK : IsBoundedSymmetricKernel K Λ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    kernelGenOp K f x = Λ * (kernelStepOp K Λ f x - f x) := by
  dsimp only [kernelGenOp, kernelStepOp]
  have hΛ : Λ ≠ 0 := hK.rate_pos.ne'
  field_simp [hΛ]; ring

lemma integrable_kernel_mul_of_bdd
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {Λ M : ℝ}
    (hK : IsBoundedSymmetricKernel K Λ) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_meas : Measurable f) (hf_bdd : ∀ y, |f y| ≤ M) (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun y ↦ K x y * f y) volume := by
  refine ((hK.integrable x).mul_const M).mono'
    ((hK.measurable.comp (measurable_const.prodMk measurable_id)).mul hf_meas).aestronglyMeasurable
    (ae_of_all _ fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK.nonneg x y)]
  exact mul_le_mul_of_nonneg_left (hf_bdd y) (hK.nonneg x y)

lemma measurable_kernelStepOp
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {Λ : ℝ}
    (hK : IsBoundedSymmetricKernel K Λ) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_meas : Measurable f) :
    Measurable (kernelStepOp K Λ f) := by
  have hint : Measurable (fun x ↦ ∫ y, K x y * f y) :=
    (hK.measurable.mul (hf_meas.comp measurable_snd)).stronglyMeasurable.integral_prod_right'
      |>.measurable
  exact (measurable_const.mul hint).add
    ((measurable_const.sub (measurable_const.mul (measurable_kernelRate hK))).mul hf_meas)

lemma measurable_kernelGenOp
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {Λ : ℝ}
    (hK : IsBoundedSymmetricKernel K Λ) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_meas : Measurable f) :
    Measurable (kernelGenOp K f) := by
  have hint : Measurable (fun x ↦ ∫ y, K x y * f y) :=
    (hK.measurable.mul (hf_meas.comp measurable_snd)).stronglyMeasurable.integral_prod_right'
      |>.measurable
  exact hint.sub ((measurable_kernelRate hK).mul hf_meas)

lemma abs_kernelStepOp_le
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {Λ M : ℝ}
    (hK : IsBoundedSymmetricKernel K Λ) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_meas : Measurable f) (hf_bdd : ∀ y, |f y| ≤ M) (x : EuclideanSpace ℝ (Fin d)) :
    |kernelStepOp K Λ f x| ≤ M := by
  have hw := one_sub_inv_mul_kernelRate_nonneg hK x
  have hint_le : |∫ y, K x y * f y| ≤ kernelRate K x * M := by
    calc |∫ y, K x y * f y|
        ≤ ∫ y, |K x y * f y| := abs_integral_le_integral_abs
      _ ≤ ∫ y, K x y * M := by
          refine integral_mono (integrable_kernel_mul_of_bdd hK hf_meas hf_bdd x).abs
            ((hK.integrable x).mul_const M) fun y ↦ ?_
          rw [abs_mul, abs_of_nonneg (hK.nonneg x y)]
          exact mul_le_mul_of_nonneg_left (hf_bdd y) (hK.nonneg x y)
      _ = kernelRate K x * M := integral_mul_const M (K x)
  calc |kernelStepOp K Λ f x|
      ≤ |Λ⁻¹ * (∫ y, K x y * f y)| + |(1 - Λ⁻¹ * kernelRate K x) * f x| := abs_add_le _ _
    _ = Λ⁻¹ * |∫ y, K x y * f y| + (1 - Λ⁻¹ * kernelRate K x) * |f x| := by
        rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hK.rate_pos), abs_of_nonneg hw]
    _ ≤ Λ⁻¹ * (kernelRate K x * M) + (1 - Λ⁻¹ * kernelRate K x) * M :=
        add_le_add (mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hK.rate_pos.le))
          (mul_le_mul_of_nonneg_left (hf_bdd x) hw)
    _ = M := by ring

lemma abs_kernelStepOp_le_stepOp_abs
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {Λ M : ℝ}
    (hK : IsBoundedSymmetricKernel K Λ) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (_hf_meas : Measurable f) (_hf_bdd : ∀ y, |f y| ≤ M) (x : EuclideanSpace ℝ (Fin d)) :
    |kernelStepOp K Λ f x| ≤ kernelStepOp K Λ (fun y ↦ |f y|) x := by
  have hw := one_sub_inv_mul_kernelRate_nonneg hK x
  have hint_le : |∫ y, K x y * f y| ≤ ∫ y, K x y * |f y| := by
    calc |∫ y, K x y * f y|
        ≤ ∫ y, |K x y * f y| := abs_integral_le_integral_abs
      _ = ∫ y, K x y * |f y| := by
          refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
          dsimp only; rw [abs_mul, abs_of_nonneg (hK.nonneg x y)]
  calc |kernelStepOp K Λ f x|
      ≤ |Λ⁻¹ * (∫ y, K x y * f y)| + |(1 - Λ⁻¹ * kernelRate K x) * f x| := abs_add_le _ _
    _ = Λ⁻¹ * |∫ y, K x y * f y| + (1 - Λ⁻¹ * kernelRate K x) * |f x| := by
        rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hK.rate_pos), abs_of_nonneg hw]
    _ ≤ Λ⁻¹ * (∫ y, K x y * |f y|) + (1 - Λ⁻¹ * kernelRate K x) * |f x| :=
        add_le_add (mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hK.rate_pos.le)) le_rfl

lemma kernelStepOp_nonneg
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {Λ : ℝ}
    (hK : IsBoundedSymmetricKernel K Λ) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_nn : ∀ y, 0 ≤ f y) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ kernelStepOp K Λ f x :=
  add_nonneg
    (mul_nonneg (inv_nonneg.mpr hK.rate_pos.le)
      (integral_nonneg fun y ↦ mul_nonneg (hK.nonneg x y) (hf_nn y)))
    (mul_nonneg (one_sub_inv_mul_kernelRate_nonneg hK x) (hf_nn x))

lemma kernelStepOp_mono
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {Λ M₁ M₂ : ℝ}
    (hK : IsBoundedSymmetricKernel K Λ) {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_meas : Measurable f) (hf_bdd : ∀ y, |f y| ≤ M₁)
    (hg_meas : Measurable g) (hg_bdd : ∀ y, |g y| ≤ M₂)
    (hfg : ∀ y, f y ≤ g y) (x : EuclideanSpace ℝ (Fin d)) :
    kernelStepOp K Λ f x ≤ kernelStepOp K Λ g x :=
  add_le_add
    (mul_le_mul_of_nonneg_left
      (integral_mono (integrable_kernel_mul_of_bdd hK hf_meas hf_bdd x)
        (integrable_kernel_mul_of_bdd hK hg_meas hg_bdd x) fun y ↦
        mul_le_mul_of_nonneg_left (hfg y) (hK.nonneg x y))
      (inv_nonneg.mpr hK.rate_pos.le))
    (mul_le_mul_of_nonneg_left (hfg x) (one_sub_inv_mul_kernelRate_nonneg hK x))

lemma kernelStepOp_add
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {Λ M₁ M₂ : ℝ}
    (hK : IsBoundedSymmetricKernel K Λ) {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_meas : Measurable f) (hf_bdd : ∀ y, |f y| ≤ M₁)
    (hg_meas : Measurable g) (hg_bdd : ∀ y, |g y| ≤ M₂)
    (x : EuclideanSpace ℝ (Fin d)) :
    kernelStepOp K Λ (fun y ↦ f y + g y) x = kernelStepOp K Λ f x + kernelStepOp K Λ g x := by
  dsimp only [kernelStepOp]
  have h1 : (fun y ↦ K x y * (f y + g y)) = fun y ↦ K x y * f y + K x y * g y := by
    ext y; ring
  rw [h1, integral_add (integrable_kernel_mul_of_bdd hK hf_meas hf_bdd x)
    (integrable_kernel_mul_of_bdd hK hg_meas hg_bdd x)]
  ring

lemma kernelStepOp_const_mul
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {Λ : ℝ}
    (c : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    kernelStepOp K Λ (fun y ↦ c * f y) x = c * kernelStepOp K Λ f x := by
  dsimp only [kernelStepOp]
  have h1 : (fun y ↦ K x y * (c * f y)) = fun y ↦ c * (K x y * f y) := by ext y; ring
  rw [h1, integral_const_mul]; ring

lemma measurable_kernelStepOp_iter
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {Λ : ℝ}
    (hK : IsBoundedSymmetricKernel K Λ) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_meas : Measurable f) (n : ℕ) :
    Measurable ((kernelStepOp K Λ)^[n] f) := by
  induction n with
  | zero => exact hf_meas
  | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact measurable_kernelStepOp hK ih

lemma abs_kernelStepOp_iter_le
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {Λ M : ℝ}
    (hK : IsBoundedSymmetricKernel K Λ) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_meas : Measurable f) (hf_bdd : ∀ y, |f y| ≤ M) (n : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) :
    |(kernelStepOp K Λ)^[n] f x| ≤ M := by
  induction n generalizing x with
  | zero => exact hf_bdd x
  | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact abs_kernelStepOp_le hK (measurable_kernelStepOp_iter hK hf_meas n) ih x

lemma kernelStepOp_iter_nonneg
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {Λ : ℝ}
    (hK : IsBoundedSymmetricKernel K Λ) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_nn : ∀ y, 0 ≤ f y) (n : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ (kernelStepOp K Λ)^[n] f x := by
  induction n generalizing x with
  | zero => exact hf_nn x
  | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact kernelStepOp_nonneg hK ih x

lemma kernelStepOp_iter_mono
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {Λ M₁ M₂ : ℝ}
    (hK : IsBoundedSymmetricKernel K Λ) {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_meas : Measurable f) (hf_bdd : ∀ y, |f y| ≤ M₁)
    (hg_meas : Measurable g) (hg_bdd : ∀ y, |g y| ≤ M₂)
    (hfg : ∀ y, f y ≤ g y) (n : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    (kernelStepOp K Λ)^[n] f x ≤ (kernelStepOp K Λ)^[n] g x := by
  induction n generalizing x with
  | zero => exact hfg x
  | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact kernelStepOp_mono hK (measurable_kernelStepOp_iter hK hf_meas n)
        (abs_kernelStepOp_iter_le hK hf_meas hf_bdd n)
        (measurable_kernelStepOp_iter hK hg_meas n)
        (abs_kernelStepOp_iter_le hK hg_meas hg_bdd n) ih x

lemma abs_kernelStepOp_iter_le_iter_abs
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {Λ M : ℝ}
    (hK : IsBoundedSymmetricKernel K Λ) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_meas : Measurable f) (hf_bdd : ∀ y, |f y| ≤ M) (n : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) :
    |(kernelStepOp K Λ)^[n] f x| ≤ (kernelStepOp K Λ)^[n] (fun y ↦ |f y|) x := by
  induction n generalizing x with
  | zero => exact le_rfl
  | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      refine (abs_kernelStepOp_le_stepOp_abs hK (measurable_kernelStepOp_iter hK hf_meas n)
        (abs_kernelStepOp_iter_le hK hf_meas hf_bdd n) x).trans ?_
      have hf_abs_m : Measurable (fun y ↦ |f y|) := continuous_abs.measurable.comp hf_meas
      exact kernelStepOp_mono hK
        (continuous_abs.measurable.comp (measurable_kernelStepOp_iter hK hf_meas n))
        (fun y ↦ by
          dsimp only [Function.comp_apply]
          rw [abs_abs]; exact abs_kernelStepOp_iter_le hK hf_meas hf_bdd n y)
        (measurable_kernelStepOp_iter hK hf_abs_m n)
        (abs_kernelStepOp_iter_le hK hf_abs_m (fun y ↦ by rw [abs_abs]; exact hf_bdd y) n) ih x

lemma kernelStepOp_iter_add
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {Λ M₁ M₂ : ℝ}
    (hK : IsBoundedSymmetricKernel K Λ) {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_meas : Measurable f) (hf_bdd : ∀ y, |f y| ≤ M₁)
    (hg_meas : Measurable g) (hg_bdd : ∀ y, |g y| ≤ M₂) (n : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) :
    (kernelStepOp K Λ)^[n] (fun y ↦ f y + g y) x =
      (kernelStepOp K Λ)^[n] f x + (kernelStepOp K Λ)^[n] g x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply']
      have heq : (kernelStepOp K Λ)^[n] (fun y ↦ f y + g y) =
          fun y ↦ (kernelStepOp K Λ)^[n] f y + (kernelStepOp K Λ)^[n] g y := funext ih
      rw [heq]
      exact kernelStepOp_add hK (measurable_kernelStepOp_iter hK hf_meas n)
        (abs_kernelStepOp_iter_le hK hf_meas hf_bdd n)
        (measurable_kernelStepOp_iter hK hg_meas n)
        (abs_kernelStepOp_iter_le hK hg_meas hg_bdd n) x

lemma kernelStepOp_iter_const_mul
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {Λ : ℝ}
    (c : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) (n : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    (kernelStepOp K Λ)^[n] (fun y ↦ c * f y) x = c * (kernelStepOp K Λ)^[n] f x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      have heq : (kernelStepOp K Λ)^[n] (fun y ↦ c * f y) =
          fun y ↦ c * (kernelStepOp K Λ)^[n] f y := funext ih
      rw [heq]
      exact kernelStepOp_const_mul c _ x

lemma abs_kernelGenOp_le
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {Λ M : ℝ}
    (hK : IsBoundedSymmetricKernel K Λ) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_meas : Measurable f) (hf_bdd : ∀ y, |f y| ≤ M) (x : EuclideanSpace ℝ (Fin d)) :
    |kernelGenOp K f x| ≤ 2 * Λ * M := by
  rw [kernelGenOp_eq_scale_sub hK, abs_mul, abs_of_pos hK.rate_pos]
  have h1 : |kernelStepOp K Λ f x - f x| ≤ 2 * M := by
    calc |kernelStepOp K Λ f x - f x|
        ≤ |kernelStepOp K Λ f x| + |f x| := abs_sub _ _
      _ ≤ M + M := add_le_add (abs_kernelStepOp_le hK hf_meas hf_bdd x) (hf_bdd x)
      _ = 2 * M := by ring
  nlinarith [hK.rate_pos]

lemma summable_kernelSemigroup_term
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {Λ M : ℝ}
    (hK : IsBoundedSymmetricKernel K Λ) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_meas : Measurable f) (hf_bdd : ∀ y, |f y| ≤ M) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    Summable fun n : ℕ ↦ ((Λ * t) ^ n / (n.factorial : ℝ)) * ((kernelStepOp K Λ)^[n] f x) := by
  have hΛ := hK.rate_pos
  have hM : 0 ≤ M := (abs_nonneg (f x)).trans (hf_bdd x)
  refine Summable.of_norm_bounded
    ((Real.summable_pow_div_factorial (Λ * |t|)).mul_right M) fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_mul, abs_of_pos hK.rate_pos,
    Nat.abs_cast n.factorial]
  exact mul_le_mul_of_nonneg_left (abs_kernelStepOp_iter_le hK hf_meas hf_bdd n x) (by positivity)

lemma measurable_kernelSemigroup
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {Λ : ℝ}
    (hK : IsBoundedSymmetricKernel K Λ) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_meas : Measurable f) (t : ℝ) :
    Measurable (kernelSemigroup K Λ t f) := by
  refine measurable_const.mul (Measurable.tsum fun n ↦ ?_)
  exact measurable_const.mul (measurable_kernelStepOp_iter hK hf_meas n)

@[simp] lemma kernelSemigroup_zero
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {Λ : ℝ}
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    kernelSemigroup K Λ 0 f x = f x := by
  dsimp only [kernelSemigroup]
  rw [mul_zero, neg_zero, Real.exp_zero, one_mul, tsum_eq_single 0]
  · simp
  · intro n hn
    simp [zero_pow hn]

lemma abs_kernelSemigroup_le
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {Λ M : ℝ}
    (hK : IsBoundedSymmetricKernel K Λ) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_meas : Measurable f) (hf_bdd : ∀ y, |f y| ≤ M) {t : ℝ} (ht : 0 ≤ t)
    (x : EuclideanSpace ℝ (Fin d)) :
    |kernelSemigroup K Λ t f x| ≤ M := by
  have hM : 0 ≤ M := (abs_nonneg (f x)).trans (hf_bdd x)
  have hsum_norm : Summable fun n : ℕ ↦
      ‖((Λ * t) ^ n / (n.factorial : ℝ)) * ((kernelStepOp K Λ)^[n] f x)‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      ((Real.summable_pow_div_factorial (Λ * t)).mul_right M)
    rw [Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (div_nonneg (pow_nonneg (mul_nonneg hK.rate_pos.le ht) _)
        (Nat.cast_nonneg _))]
    exact mul_le_mul_of_nonneg_left (abs_kernelStepOp_iter_le hK hf_meas hf_bdd n x)
      (div_nonneg (pow_nonneg (mul_nonneg hK.rate_pos.le ht) _) (Nat.cast_nonneg _))
  dsimp only [kernelSemigroup]
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  have hts : |∑' n : ℕ, ((Λ * t) ^ n / (n.factorial : ℝ)) * ((kernelStepOp K Λ)^[n] f x)| ≤
      Real.exp (Λ * t) * M := by
    calc |∑' n : ℕ, ((Λ * t) ^ n / (n.factorial : ℝ)) * ((kernelStepOp K Λ)^[n] f x)|
        ≤ ∑' n : ℕ, ‖((Λ * t) ^ n / (n.factorial : ℝ)) * ((kernelStepOp K Λ)^[n] f x)‖ :=
          norm_tsum_le_tsum_norm hsum_norm
      _ ≤ ∑' n : ℕ, ((Λ * t) ^ n / (n.factorial : ℝ)) * M := by
          refine hsum_norm.tsum_le_tsum (fun n ↦ ?_)
            ((Real.summable_pow_div_factorial (Λ * t)).mul_right M)
          rw [Real.norm_eq_abs, abs_mul,
            abs_of_nonneg (div_nonneg (pow_nonneg (mul_nonneg hK.rate_pos.le ht) _)
              (Nat.cast_nonneg _))]
          exact mul_le_mul_of_nonneg_left (abs_kernelStepOp_iter_le hK hf_meas hf_bdd n x)
            (div_nonneg (pow_nonneg (mul_nonneg hK.rate_pos.le ht) _) (Nat.cast_nonneg _))
      _ = Real.exp (Λ * t) * M := by
          rw [tsum_mul_right, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  calc Real.exp (-(Λ * t)) *
        |∑' n : ℕ, ((Λ * t) ^ n / (n.factorial : ℝ)) * ((kernelStepOp K Λ)^[n] f x)|
      ≤ Real.exp (-(Λ * t)) * (Real.exp (Λ * t) * M) :=
        mul_le_mul_of_nonneg_left hts (Real.exp_pos _).le
    _ = M := by rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

lemma abs_kernelSemigroup_le_exp
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {Λ M : ℝ}
    (hK : IsBoundedSymmetricKernel K Λ) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_meas : Measurable f) (hf_bdd : ∀ y, |f y| ≤ M) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    |kernelSemigroup K Λ t f x| ≤ Real.exp (2 * Λ * |t|) * M := by
  have hΛ := hK.rate_pos
  have hM : 0 ≤ M := (abs_nonneg (f x)).trans (hf_bdd x)
  have hsum_norm : Summable fun n : ℕ ↦
      ‖((Λ * t) ^ n / (n.factorial : ℝ)) * ((kernelStepOp K Λ)^[n] f x)‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      ((Real.summable_pow_div_factorial (Λ * |t|)).mul_right M)
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_mul, abs_of_pos hK.rate_pos,
      Nat.abs_cast n.factorial]
    exact mul_le_mul_of_nonneg_left (abs_kernelStepOp_iter_le hK hf_meas hf_bdd n x) (by positivity)
  dsimp only [kernelSemigroup]
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  have hexp1 : Real.exp (-(Λ * t)) ≤ Real.exp (Λ * |t|) := by
    refine Real.exp_le_exp.mpr ?_
    have : -t ≤ |t| := neg_le_abs t
    nlinarith [hK.rate_pos]
  have hts : |∑' n : ℕ, ((Λ * t) ^ n / (n.factorial : ℝ)) * ((kernelStepOp K Λ)^[n] f x)| ≤
      Real.exp (Λ * |t|) * M := by
    calc |∑' n : ℕ, ((Λ * t) ^ n / (n.factorial : ℝ)) * ((kernelStepOp K Λ)^[n] f x)|
        ≤ ∑' n : ℕ, ‖((Λ * t) ^ n / (n.factorial : ℝ)) * ((kernelStepOp K Λ)^[n] f x)‖ :=
          norm_tsum_le_tsum_norm hsum_norm
      _ ≤ ∑' n : ℕ, ((Λ * |t|) ^ n / (n.factorial : ℝ)) * M := by
          refine hsum_norm.tsum_le_tsum (fun n ↦ ?_)
            ((Real.summable_pow_div_factorial (Λ * |t|)).mul_right M)
          rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_mul, abs_of_pos hK.rate_pos,
            Nat.abs_cast n.factorial]
          exact mul_le_mul_of_nonneg_left (abs_kernelStepOp_iter_le hK hf_meas hf_bdd n x)
            (by positivity)
      _ = Real.exp (Λ * |t|) * M := by
          rw [tsum_mul_right, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  calc Real.exp (-(Λ * t)) *
        |∑' n : ℕ, ((Λ * t) ^ n / (n.factorial : ℝ)) * ((kernelStepOp K Λ)^[n] f x)|
      ≤ Real.exp (Λ * |t|) * (Real.exp (Λ * |t|) * M) :=
        mul_le_mul hexp1 hts (abs_nonneg _) (Real.exp_pos _).le
    _ = Real.exp (2 * Λ * |t|) * M := by
        rw [← mul_assoc, ← Real.exp_add]; congr 2; ring

lemma kernelSemigroup_nonneg
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {Λ : ℝ}
    (hK : IsBoundedSymmetricKernel K Λ) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_nn : ∀ y, 0 ≤ f y) {t : ℝ} (ht : 0 ≤ t) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ kernelSemigroup K Λ t f x :=
  mul_nonneg (Real.exp_pos _).le <| tsum_nonneg fun n ↦
    mul_nonneg (div_nonneg (pow_nonneg (mul_nonneg hK.rate_pos.le ht) _) (Nat.cast_nonneg _))
      (kernelStepOp_iter_nonneg hK hf_nn n x)

lemma kernelSemigroup_mono
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {Λ M₁ M₂ : ℝ}
    (hK : IsBoundedSymmetricKernel K Λ) {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_meas : Measurable f) (hf_bdd : ∀ y, |f y| ≤ M₁)
    (hg_meas : Measurable g) (hg_bdd : ∀ y, |g y| ≤ M₂)
    (hfg : ∀ y, f y ≤ g y) {t : ℝ} (ht : 0 ≤ t) (x : EuclideanSpace ℝ (Fin d)) :
    kernelSemigroup K Λ t f x ≤ kernelSemigroup K Λ t g x := by
  refine mul_le_mul_of_nonneg_left
    ((summable_kernelSemigroup_term hK hf_meas hf_bdd t x).tsum_le_tsum (fun n ↦ ?_)
      (summable_kernelSemigroup_term hK hg_meas hg_bdd t x)) (Real.exp_pos _).le
  exact mul_le_mul_of_nonneg_left
    (kernelStepOp_iter_mono hK hf_meas hf_bdd hg_meas hg_bdd hfg n x)
    (div_nonneg (pow_nonneg (mul_nonneg hK.rate_pos.le ht) _) (Nat.cast_nonneg _))

lemma kernelSemigroup_add
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {Λ M₁ M₂ : ℝ}
    (hK : IsBoundedSymmetricKernel K Λ) {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_meas : Measurable f) (hf_bdd : ∀ y, |f y| ≤ M₁)
    (hg_meas : Measurable g) (hg_bdd : ∀ y, |g y| ≤ M₂) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    kernelSemigroup K Λ t (fun y ↦ f y + g y) x =
      kernelSemigroup K Λ t f x + kernelSemigroup K Λ t g x := by
  dsimp only [kernelSemigroup]
  have hterm : (fun n : ℕ ↦ ((Λ * t) ^ n / (n.factorial : ℝ)) *
      ((kernelStepOp K Λ)^[n] (fun y ↦ f y + g y) x)) =
      fun n : ℕ ↦ ((Λ * t) ^ n / (n.factorial : ℝ)) * ((kernelStepOp K Λ)^[n] f x) +
        ((Λ * t) ^ n / (n.factorial : ℝ)) * ((kernelStepOp K Λ)^[n] g x) := by
    ext n; rw [kernelStepOp_iter_add hK hf_meas hf_bdd hg_meas hg_bdd n x]; ring
  rw [hterm, (summable_kernelSemigroup_term hK hf_meas hf_bdd t x).tsum_add
    (summable_kernelSemigroup_term hK hg_meas hg_bdd t x), mul_add]

lemma kernelSemigroup_const_mul
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {Λ : ℝ}
    (c : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    kernelSemigroup K Λ t (fun y ↦ c * f y) x = c * kernelSemigroup K Λ t f x := by
  dsimp only [kernelSemigroup]
  have hterm : (fun n : ℕ ↦ ((Λ * t) ^ n / (n.factorial : ℝ)) *
      ((kernelStepOp K Λ)^[n] (fun y ↦ c * f y) x)) =
      fun n : ℕ ↦ c * (((Λ * t) ^ n / (n.factorial : ℝ)) * ((kernelStepOp K Λ)^[n] f x)) := by
    ext n; rw [kernelStepOp_iter_const_mul]; ring
  rw [hterm, tsum_mul_left]; ring

lemma kernelStepOp_kernelSemigroup_eq
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {Λ M : ℝ}
    (hK : IsBoundedSymmetricKernel K Λ) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_meas : Measurable f) (hf_bdd : ∀ y, |f y| ≤ M) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    kernelStepOp K Λ (kernelSemigroup K Λ t f) x =
      Real.exp (-(Λ * t)) *
        ∑' n : ℕ, ((Λ * t) ^ n / (n.factorial : ℝ)) * ((kernelStepOp K Λ)^[n + 1] f x) := by
  have hM : 0 ≤ M := (abs_nonneg (f x)).trans (hf_bdd x)
  let F : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun n y ↦
    K x y * (((Λ * t) ^ n / (n.factorial : ℝ)) * ((kernelStepOp K Λ)^[n] f y))
  have hF_int : ∀ n, Integrable (F n) volume := fun n ↦ by
    have h1 := integrable_kernel_mul_of_bdd hK (measurable_kernelStepOp_iter hK hf_meas n)
      (abs_kernelStepOp_iter_le hK hf_meas hf_bdd n) x
    have h2 : F n = fun y ↦ ((Λ * t) ^ n / (n.factorial : ℝ)) *
        (K x y * (kernelStepOp K Λ)^[n] f y) := by ext y; dsimp only [F]; ring
    rw [h2]; exact h1.const_mul _
  have hF_sum : Summable fun n ↦ ∫ y, ‖F n y‖ := by
    have hΛ := hK.rate_pos
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      ((Real.summable_pow_div_factorial (Λ * |t|)).mul_right (kernelRate K x * M))
    calc ∫ y, ‖F n y‖
        ≤ ∫ y, K x y * (((Λ * |t|) ^ n / (n.factorial : ℝ)) * M) := by
          refine integral_mono (hF_int n).norm ((hK.integrable x).mul_const _) fun y ↦ ?_
          dsimp only [F]
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hK.nonneg x y), abs_div,
            abs_pow, abs_mul, abs_of_pos hK.rate_pos, Nat.abs_cast _]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (abs_kernelStepOp_iter_le hK hf_meas hf_bdd n y)
              (by positivity)) (hK.nonneg x y)
      _ = ((Λ * |t|) ^ n / (n.factorial : ℝ)) * (kernelRate K x * M) := by
          rw [integral_mul_const]; dsimp only [kernelRate]; ring
  have hint_swap : ∫ y, K x y * kernelSemigroup K Λ t f y =
      Real.exp (-(Λ * t)) * ∑' n : ℕ, ((Λ * t) ^ n / (n.factorial : ℝ)) *
        (∫ y, K x y * (kernelStepOp K Λ)^[n] f y) := by
    have h1 : (fun y ↦ K x y * kernelSemigroup K Λ t f y) =
        fun y ↦ Real.exp (-(Λ * t)) * ∑' n : ℕ, F n y := by
      ext y; dsimp only [kernelSemigroup, F]
      rw [← mul_assoc, mul_comm (K x y), mul_assoc, ← tsum_mul_left]
    rw [h1, integral_const_mul, ← integral_tsum_of_summable_integral_norm hF_int hF_sum]
    congr 1; refine tsum_congr fun n ↦ ?_
    have h2 : F n = fun y ↦ ((Λ * t) ^ n / (n.factorial : ℝ)) *
        (K x y * (kernelStepOp K Λ)^[n] f y) := by ext y; dsimp only [F]; ring
    rw [h2, integral_const_mul]
  have hs1 : Summable fun n : ℕ ↦
      Λ⁻¹ * (((Λ * t) ^ n / (n.factorial : ℝ)) * (∫ y, K x y * (kernelStepOp K Λ)^[n] f y)) := by
    have hΛ := hK.rate_pos
    refine Summable.of_norm_bounded
      ((Real.summable_pow_div_factorial (Λ * |t|)).mul_right (Λ⁻¹ * (kernelRate K x * M)))
      fun n ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hK.rate_pos), abs_div,
      abs_pow, abs_mul, abs_of_pos hK.rate_pos, Nat.abs_cast _]
    have hi : |∫ y, K x y * (kernelStepOp K Λ)^[n] f y| ≤ kernelRate K x * M := by
      calc |∫ y, K x y * (kernelStepOp K Λ)^[n] f y|
          ≤ ∫ y, |K x y * (kernelStepOp K Λ)^[n] f y| := abs_integral_le_integral_abs
        _ ≤ ∫ y, K x y * M := by
            refine integral_mono
              (integrable_kernel_mul_of_bdd hK (measurable_kernelStepOp_iter hK hf_meas n)
                (abs_kernelStepOp_iter_le hK hf_meas hf_bdd n) x).abs
              ((hK.integrable x).mul_const M) fun y ↦ ?_
            rw [abs_mul, abs_of_nonneg (hK.nonneg x y)]
            exact mul_le_mul_of_nonneg_left (abs_kernelStepOp_iter_le hK hf_meas hf_bdd n y)
              (hK.nonneg x y)
        _ = kernelRate K x * M := integral_mul_const M (K x)
    have hstep := mul_le_mul_of_nonneg_left hi
      (by positivity : (0 : ℝ) ≤ (Λ * |t|) ^ n / n.factorial)
    have hstep2 := mul_le_mul_of_nonneg_left hstep (inv_nonneg.mpr hK.rate_pos.le)
    linarith
  have hs2 : Summable fun n : ℕ ↦ (1 - Λ⁻¹ * kernelRate K x) *
      (((Λ * t) ^ n / (n.factorial : ℝ)) * ((kernelStepOp K Λ)^[n] f x)) :=
    (summable_kernelSemigroup_term hK hf_meas hf_bdd t x).mul_left _
  dsimp only [kernelStepOp]
  rw [hint_swap]
  dsimp only [kernelSemigroup]
  have hre : Λ⁻¹ * (Real.exp (-(Λ * t)) * ∑' n : ℕ, ((Λ * t) ^ n / (n.factorial : ℝ)) *
        ∫ y, K x y * (kernelStepOp K Λ)^[n] f y) +
      (1 - Λ⁻¹ * kernelRate K x) * (Real.exp (-(Λ * t)) *
        ∑' n : ℕ, ((Λ * t) ^ n / (n.factorial : ℝ)) * ((kernelStepOp K Λ)^[n] f x)) =
      Real.exp (-(Λ * t)) * ((∑' n : ℕ, Λ⁻¹ * (((Λ * t) ^ n / (n.factorial : ℝ)) *
        ∫ y, K x y * (kernelStepOp K Λ)^[n] f y)) +
      (∑' n : ℕ, (1 - Λ⁻¹ * kernelRate K x) *
        (((Λ * t) ^ n / (n.factorial : ℝ)) * ((kernelStepOp K Λ)^[n] f x)))) := by
    rw [tsum_mul_left, tsum_mul_left]; ring
  rw [hre, ← hs1.tsum_add hs2]
  congr 1; refine tsum_congr fun n ↦ ?_
  rw [Function.iterate_succ_apply']
  dsimp only [kernelStepOp]; ring

lemma kernelStepOp_iter_kernelSemigroup_eq
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {Λ M : ℝ}
    (hK : IsBoundedSymmetricKernel K Λ) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_meas : Measurable f) (hf_bdd : ∀ y, |f y| ≤ M) (t : ℝ) (k : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) :
    (kernelStepOp K Λ)^[k] (kernelSemigroup K Λ t f) x =
      Real.exp (-(Λ * t)) *
        ∑' n : ℕ, ((Λ * t) ^ n / (n.factorial : ℝ)) * ((kernelStepOp K Λ)^[k + n] f x) := by
  induction k generalizing x with
  | zero => simp [kernelSemigroup]
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      have heq : (kernelStepOp K Λ)^[k] (kernelSemigroup K Λ t f) =
          kernelSemigroup K Λ t ((kernelStepOp K Λ)^[k] f) := by
        ext y
        rw [ih y]
        dsimp only [kernelSemigroup]
        congr 1; refine tsum_congr fun n ↦ ?_
        rw [← Function.iterate_add_apply, Nat.add_comm k n]
      rw [heq, kernelStepOp_kernelSemigroup_eq hK (measurable_kernelStepOp_iter hK hf_meas k)
        (abs_kernelStepOp_iter_le hK hf_meas hf_bdd k) t x]
      congr 1; refine tsum_congr fun n ↦ ?_
      rw [← Function.iterate_add_apply]
      have hidx : n + 1 + k = k + 1 + n := by omega
      rw [hidx]

/-- Exact time derivative of `kernelSemigroup` for every $t \in \mathbb{R}$ and
$x \in \mathbb{R}^d$. -/
theorem hasDerivAt_kernelSemigroup
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {Λ M : ℝ}
    (hK : IsBoundedSymmetricKernel K Λ) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_meas : Measurable f) (hf_bdd : ∀ y, |f y| ≤ M) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun s ↦ kernelSemigroup K Λ s f x)
      (kernelGenOp K (kernelSemigroup K Λ t f) x) t := by
  have hM : 0 ≤ M := (abs_nonneg (f x)).trans (hf_bdd x)
  let R : ℝ := |t| + 1
  have hR_pos : 0 < R := by dsimp only [R]; positivity
  let g : ℕ → ℝ → ℝ := fun n s ↦ ((Λ * s) ^ n / (n.factorial : ℝ)) * ((kernelStepOp K Λ)^[n] f x)
  let g' : ℕ → ℝ → ℝ := fun n s ↦
    if n = 0 then 0
    else Λ * ((Λ * s) ^ (n - 1) / ((n - 1).factorial : ℝ)) * ((kernelStepOp K Λ)^[n] f x)
  let u : ℕ → ℝ := fun n ↦
    if n = 0 then 0 else Λ * M * ((Λ * R) ^ (n - 1) / ((n - 1).factorial : ℝ))
  have hu_sum : Summable u := by
    rw [← summable_nat_add_iff 1]
    have h1 : (fun n : ℕ ↦ u (n + 1)) = fun n : ℕ ↦
        (Λ * M) * ((Λ * R) ^ n / (n.factorial : ℝ)) := by
      ext n; dsimp only [u]; simp
    rw [h1]
    exact (Real.summable_pow_div_factorial (Λ * R)).mul_left (Λ * M)
  have hg_deriv : ∀ n s, s ∈ Metric.ball t 1 → HasDerivAt (g n) (g' n s) s := fun n s _ ↦ by
    cases n with
    | zero =>
        have h0 : g 0 = fun _ ↦ f x := by ext r; simp [g]
        rw [h0]; simp only [g', ↓reduceIte]; exact hasDerivAt_const s (f x)
    | succ n =>
        have hlin : HasDerivAt (fun r ↦ Λ * r) Λ s := by
          simpa only [mul_one] using (hasDerivAt_id' s).const_mul Λ
        have hpow : HasDerivAt (fun r ↦ (Λ * r) ^ (n + 1))
            ((n + 1 : ℝ) * (Λ * s) ^ n * Λ) s := by
          simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel] using
            (hasDerivAt_pow (n + 1) (Λ * s)).comp s hlin
        have hdiv := hpow.div_const ((n + 1).factorial : ℝ)
        have hmul := hdiv.mul_const ((kernelStepOp K Λ)^[n + 1] f x)
        refine hmul.congr_deriv ?_
        simp only [g', Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        have hfac : ((n + 1).factorial : ℝ) = (n + 1 : ℝ) * (n.factorial : ℝ) := by
          rw [Nat.factorial_succ]; push_cast; ring
        rw [hfac]
        have hn1 : (n + 1 : ℝ) ≠ 0 := by positivity
        have hnf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
        field_simp [hn1, hnf]
  have hg'_bound : ∀ n s, s ∈ Metric.ball t 1 → ‖g' n s‖ ≤ u n := fun n s hs ↦ by
    have hΛ := hK.rate_pos
    cases n with
    | zero => simp [g', u]
    | succ n =>
        simp only [g', u, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        have hs_le : |s| ≤ R := by
          rw [Metric.mem_ball, Real.dist_eq] at hs
          have h1 : |s| - |t| ≤ |s - t| := abs_sub_abs_le_abs_sub s t
          dsimp only [R]; linarith
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hK.rate_pos, abs_div, abs_pow,
          abs_mul, abs_of_pos hK.rate_pos, Nat.abs_cast _]
        have hpow_le : (Λ * |s|) ^ n / (n.factorial : ℝ) ≤ (Λ * R) ^ n / (n.factorial : ℝ) :=
          div_le_div_of_nonneg_right
            (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hs_le hK.rate_pos.le) n)
            (Nat.cast_nonneg _)
        calc Λ * ((Λ * |s|) ^ n / (n.factorial : ℝ)) * |(kernelStepOp K Λ)^[n + 1] f x|
            ≤ Λ * ((Λ * R) ^ n / (n.factorial : ℝ)) * M :=
              mul_le_mul (mul_le_mul_of_nonneg_left hpow_le hK.rate_pos.le)
                (abs_kernelStepOp_iter_le hK hf_meas hf_bdd (n + 1) x) (abs_nonneg _)
                (by positivity)
          _ = Λ * M * ((Λ * R) ^ n / (n.factorial : ℝ)) := by ring
  have htsum_deriv : HasDerivAt (fun s ↦ ∑' n, g n s) (∑' n, g' n t) t :=
    hasDerivAt_tsum_of_isPreconnected hu_sum Metric.isOpen_ball (convex_ball t 1).isPreconnected
      hg_deriv hg'_bound (Metric.mem_ball_self zero_lt_one)
      (summable_kernelSemigroup_term hK hf_meas hf_bdd t x) (Metric.mem_ball_self zero_lt_one)
  have hexp_deriv : HasDerivAt (fun s ↦ Real.exp (-(Λ * s))) (-Λ * Real.exp (-(Λ * t))) t := by
    have h1 : HasDerivAt (fun s ↦ -(Λ * s)) (-Λ) t := by
      have h0 : HasDerivAt (fun s ↦ (-Λ) * s) (-Λ) t := by
        simpa only [mul_one] using (hasDerivAt_id' t).const_mul (-Λ)
      exact h0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ by ring)
    simpa only [mul_comm] using h1.exp
  have hprod := hexp_deriv.mul htsum_deriv
  refine hprod.congr_deriv ?_
  have hg'_tsum : ∑' n, g' n t =
      Λ * ∑' n : ℕ, ((Λ * t) ^ n / (n.factorial : ℝ)) * ((kernelStepOp K Λ)^[n + 1] f x) := by
    have hg'_sum : Summable (fun n ↦ g' n t) :=
      Summable.of_norm_bounded hu_sum fun n ↦ hg'_bound n t (Metric.mem_ball_self zero_lt_one)
    rw [hg'_sum.tsum_eq_zero_add]
    simp only [g', ↓reduceIte, zero_add, Nat.succ_ne_zero, Nat.add_sub_cancel]
    have hre : (fun n : ℕ ↦ Λ * ((Λ * t) ^ n / (n.factorial : ℝ)) *
        ((kernelStepOp K Λ)^[n + 1] f x)) =
        fun n : ℕ ↦ Λ * (((Λ * t) ^ n / (n.factorial : ℝ)) *
          ((kernelStepOp K Λ)^[n + 1] f x)) := by ext n; ring
    rw [hre, tsum_mul_left]
  rw [hg'_tsum, kernelGenOp_eq_scale_sub hK, kernelStepOp_kernelSemigroup_eq hK hf_meas hf_bdd t x]
  dsimp only [kernelSemigroup, g]; ring

/-- Semigroup property $P_{s + t} f = P_s (P_t f)$ for bounded measurable $f$. -/
theorem kernelSemigroup_add_time
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {Λ M : ℝ}
    (hK : IsBoundedSymmetricKernel K Λ) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_meas : Measurable f) (hf_bdd : ∀ y, |f y| ≤ M) (s t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    kernelSemigroup K Λ (s + t) f x =
      kernelSemigroup K Λ s (kernelSemigroup K Λ t f) x := by
  have hΛ := hK.rate_pos
  have hM : 0 ≤ M := (abs_nonneg (f x)).trans (hf_bdd x)
  let F : ℕ × ℕ → ℝ := fun p ↦
    ((Λ * s) ^ p.1 / (p.1.factorial : ℝ)) * ((Λ * t) ^ p.2 / (p.2.factorial : ℝ)) *
      ((kernelStepOp K Λ)^[p.1 + p.2] f x)
  have hF_summ : Summable F := by
    have hprod_sum : Summable fun p : ℕ × ℕ ↦
        (((Λ * |s|) ^ p.1 / (p.1.factorial : ℝ)) * ((Λ * |t|) ^ p.2 / (p.2.factorial : ℝ))) * M :=
      ((Real.summable_pow_div_factorial (Λ * |s|)).mul_of_nonneg
        (Real.summable_pow_div_factorial (Λ * |t|))
        (fun _ ↦ by positivity) (fun _ ↦ by positivity)).mul_right M
    refine Summable.of_norm_bounded hprod_sum fun p ↦ ?_
    dsimp only [F]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_div, abs_div, abs_pow, abs_pow, abs_mul, abs_mul,
      abs_of_pos hK.rate_pos, Nat.abs_cast _, Nat.abs_cast _]
    exact mul_le_mul_of_nonneg_left (abs_kernelStepOp_iter_le hK hf_meas hf_bdd _ x) (by positivity)
  have hF_sig := Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.summable_iff.mpr hF_summ
  have hlhs_sum : ∑' p : ℕ × ℕ, F p =
      ∑' m : ℕ, ((Λ * (s + t)) ^ m / (m.factorial : ℝ)) * ((kernelStepOp K Λ)^[m] f x) := by
    rw [← Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.tsum_eq F]
    change ∑' c : (n : ℕ) × Finset.antidiagonal n,
        (F ∘ Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd) c = _
    rw [hF_sig.tsum_sigma' (fun m ↦ (hasSum_fintype _).summable)]
    refine tsum_congr fun m ↦ ?_
    rw [tsum_fintype (L := .unconditional _)]
    have hcoe : ∑ b : Finset.antidiagonal m,
        (F ∘ Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd) ⟨m, b⟩ =
        ∑ p ∈ Finset.antidiagonal m, F p := by
      rw [← Finset.sum_attach (Finset.antidiagonal m) F]
      exact Finset.sum_congr (by ext x; simp) fun _ _ ↦ rfl
    rw [hcoe]
    have h1 : ∑ p ∈ Finset.antidiagonal m, F p =
        (∑ p ∈ Finset.antidiagonal m,
          ((Λ * s) ^ p.1 / (p.1.factorial : ℝ)) * ((Λ * t) ^ p.2 / (p.2.factorial : ℝ))) *
          ((kernelStepOp K Λ)^[m] f x) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      dsimp only [F]
      rw [Finset.mem_antidiagonal.mp hp]
    rw [h1]; congr 1
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun k l ↦ ((Λ * s) ^ k / (k.factorial : ℝ)) * ((Λ * t) ^ l / (l.factorial : ℝ))),
      mul_add, add_pow]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hch : (m.choose k : ℝ) * (k.factorial : ℝ) * ((m - k).factorial : ℝ) =
        (m.factorial : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkm
    have hchoose_ne : (m.choose k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hkm).ne'
    have hk_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hmk_ne : ((m - k).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - k))
    rw [← hch]; field_simp [hchoose_ne, hk_ne, hmk_ne]
  dsimp only [kernelSemigroup]
  have hrhs_eq : ∑' k : ℕ, ((Λ * s) ^ k / (k.factorial : ℝ)) *
      ((kernelStepOp K Λ)^[k] (kernelSemigroup K Λ t f) x) =
      Real.exp (-(Λ * t)) * ∑' k : ℕ, ∑' n : ℕ, F (k, n) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    rw [kernelStepOp_iter_kernelSemigroup_eq hK hf_meas hf_bdd t k x]
    have h1 : ((Λ * s) ^ k / (k.factorial : ℝ)) *
        (Real.exp (-(Λ * t)) * ∑' n : ℕ, ((Λ * t) ^ n / (n.factorial : ℝ)) *
          ((kernelStepOp K Λ)^[k + n] f x)) =
        Real.exp (-(Λ * t)) * ∑' n : ℕ, ((Λ * s) ^ k / (k.factorial : ℝ)) *
          (((Λ * t) ^ n / (n.factorial : ℝ)) * ((kernelStepOp K Λ)^[k + n] f x)) := by
      rw [tsum_mul_left]; ring
    rw [h1]; congr 1; refine tsum_congr fun n ↦ ?_; dsimp only [F]; ring
  rw [hrhs_eq, ← hF_summ.tsum_prod' (fun k ↦ hF_summ.comp_injective fun _ _ h ↦ by injection h),
    hlhs_sum, ← mul_assoc, ← Real.exp_add]
  congr 2; ring

end BoundedKernelSemigroup

/-! ### 2. Majorants, $L^1$ Contraction, Symmetry, Exact Dirichlet Form, and Duhamel Bound -/

section MajorantAndDuhamel

variable {d : ℕ}

lemma integrable_prod_mul_kernel
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {Λ M : ℝ}
    (hK : IsBoundedSymmetricKernel K Λ) {g f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_meas : Measurable g) (hg_int : Integrable g volume)
    (hf_meas : Measurable f) (hf_bdd : ∀ y, |f y| ≤ M) :
    Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      g p.1 * (K p.1 p.2 * f p.2)) (volume.prod volume) := by
  have hM : 0 ≤ M := (abs_nonneg (f 0)).trans (hf_bdd 0)
  have hmeas : AEStronglyMeasurable
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        g p.1 * (K p.1 p.2 * f p.2)) (volume.prod volume) :=
    ((hg_meas.comp measurable_fst).mul
      (hK.measurable.mul (hf_meas.comp measurable_snd))).aestronglyMeasurable
  rw [integrable_prod_iff hmeas]
  refine ⟨ae_of_all _ fun x ↦
      (integrable_kernel_mul_of_bdd hK hf_meas hf_bdd x).const_mul (g x), ?_⟩
  refine (hg_int.norm.const_mul (Λ * M)).mono'
    (hmeas.norm.integral_prod_right') (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
  calc ∫ y, ‖g x * (K x y * f y)‖
      ≤ ∫ y, (|g x| * M) * K x y := by
        refine integral_mono
          ((integrable_kernel_mul_of_bdd hK hf_meas hf_bdd x).const_mul (g x)).norm
          ((hK.integrable x).const_mul _) fun y ↦ ?_
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hK.nonneg x y)]
        have h1 := mul_le_mul_of_nonneg_left (hf_bdd y) (hK.nonneg x y)
        have h2 := mul_le_mul_of_nonneg_left h1 (abs_nonneg (g x))
        linarith
    _ = (|g x| * M) * kernelRate K x := integral_const_mul _ _
    _ ≤ Λ * M * ‖g x‖ := by
        rw [Real.norm_eq_abs]; dsimp only [kernelRate]
        have := mul_le_mul_of_nonneg_left (hK.integral_le x)
          (mul_nonneg (abs_nonneg (g x)) hM)
        linarith

lemma integral_mul_kernel_swap
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {Λ M₁ M₂ : ℝ}
    (hK : IsBoundedSymmetricKernel K Λ) {g f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_meas : Measurable g) (_hg_bdd : ∀ x, |g x| ≤ M₁) (hg_int : Integrable g volume)
    (hf_meas : Measurable f) (hf_bdd : ∀ y, |f y| ≤ M₂) :
    ∫ x, g x * (∫ y, K x y * f y) = ∫ y, (∫ x, K y x * g x) * f y := by
  have hint := integrable_prod_mul_kernel hK hg_meas hg_int hf_meas hf_bdd
  have h1 : ∀ x, g x * (∫ y, K x y * f y) = ∫ y, g x * (K x y * f y) := fun x ↦
    (integral_const_mul (g x) (fun y ↦ K x y * f y)).symm
  simp_rw [h1]
  rw [integral_integral_swap hint]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only
  have h2 : (fun x ↦ g x * (K x y * f y)) = fun x ↦ (K y x * g x) * f y := by
    ext x; rw [hK.symm x y]; ring
  rw [h2, integral_mul_const]

lemma integrable_kernelStepOp_and_le
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {Λ M : ℝ}
    (hK : IsBoundedSymmetricKernel K Λ) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_meas : Measurable f) (hf_bdd : ∀ y, |f y| ≤ M) (hf_int : Integrable f volume) :
    Integrable (kernelStepOp K Λ f) volume ∧ ∫ x, |kernelStepOp K Λ f x| ≤ ∫ x, |f x| := by
  have hf_abs_m : Measurable (fun y ↦ |f y|) := continuous_abs.measurable.comp hf_meas
  have hint_prod : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      K p.1 p.2 * |f p.2|) (volume.prod volume) := by
    have hswap := integrable_prod_mul_kernel hK hf_abs_m hf_int.abs
      (measurable_const (a := (1 : ℝ))) (M := 1) (fun _ ↦ by norm_num)
    have heq : (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        K p.1 p.2 * |f p.2|) =
        fun p ↦ |f p.2| * (K p.2 p.1 * (1 : ℝ)) := by
      ext ⟨x, y⟩; rw [hK.symm x y]; ring
    rw [heq]
    simpa only [Function.comp_def, Prod.fst_swap, Prod.snd_swap] using
      (Measure.measurePreserving_swap (μ := volume) (ν := volume)).integrable_comp_emb
        MeasurableEquiv.prodComm.measurableEmbedding |>.mpr hswap
  have hterm1_int : Integrable (fun x ↦ Λ⁻¹ * ∫ y, K x y * |f y|) volume :=
    (hint_prod.integral_prod_left).const_mul Λ⁻¹
  have hterm2_int : Integrable (fun x ↦ (1 - Λ⁻¹ * kernelRate K x) * |f x|) volume := by
    refine hf_int.abs.mono'
      (((measurable_const.sub (measurable_const.mul (measurable_kernelRate hK))).mul
        hf_abs_m).aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (one_sub_inv_mul_kernelRate_nonneg hK x), abs_abs]
    have hle : 1 - Λ⁻¹ * kernelRate K x ≤ 1 := by
      have : 0 ≤ Λ⁻¹ * kernelRate K x := mul_nonneg (inv_nonneg.mpr hK.rate_pos.le)
        (kernelRate_nonneg hK x)
      linarith
    exact mul_le_of_le_one_left (abs_nonneg _) hle
  have hstep_abs_int : Integrable (kernelStepOp K Λ (fun y ↦ |f y|)) volume :=
    hterm1_int.add hterm2_int
  have hstep_int : Integrable (kernelStepOp K Λ f) volume :=
    hstep_abs_int.mono' (measurable_kernelStepOp hK hf_meas).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs]
        exact abs_kernelStepOp_le_stepOp_abs hK hf_meas hf_bdd x)
  refine ⟨hstep_int, ?_⟩
  have hswap_eq : ∫ x, ∫ y, K x y * |f y| = ∫ y, kernelRate K y * |f y| := by
    rw [integral_integral_swap hint_prod]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only
    have h1 : (fun x ↦ K x y * |f y|) = fun x ↦ K y x * |f y| := by
      ext x; rw [hK.symm x y]
    rw [h1, integral_mul_const]; rfl
  have hsum_eq : ∫ x, kernelStepOp K Λ (fun y ↦ |f y|) x = ∫ x, |f x| := by
    dsimp only [kernelStepOp]
    rw [integral_add hterm1_int hterm2_int, integral_const_mul, hswap_eq, ← integral_const_mul]
    have h1 : Integrable (fun x ↦ Λ⁻¹ * (kernelRate K x * |f x|)) volume := by
      refine (hf_int.abs.const_mul 1).mono'
        ((measurable_const.mul ((measurable_kernelRate hK).mul
          (continuous_abs.measurable.comp hf_meas))).aestronglyMeasurable)
        (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hK.rate_pos),
        abs_of_nonneg (kernelRate_nonneg hK x), abs_abs, one_mul]
      have hle : Λ⁻¹ * kernelRate K x ≤ 1 := by
        rw [inv_mul_le_iff₀ hK.rate_pos, mul_one]; exact hK.integral_le x
      calc Λ⁻¹ * (kernelRate K x * |f x|) = (Λ⁻¹ * kernelRate K x) * |f x| := by ring
        _ ≤ 1 * |f x| := mul_le_mul_of_nonneg_right hle (abs_nonneg _)
        _ = |f x| := one_mul _
    rw [← integral_add h1 hterm2_int]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_); ring
  calc ∫ x, |kernelStepOp K Λ f x|
      ≤ ∫ x, kernelStepOp K Λ (fun y ↦ |f y|) x :=
        integral_mono hstep_int.abs hstep_abs_int fun x ↦
          abs_kernelStepOp_le_stepOp_abs hK hf_meas hf_bdd x
    _ = ∫ x, |f x| := hsum_eq

lemma integrable_kernelStepOp_iter_and_le
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {Λ M : ℝ}
    (hK : IsBoundedSymmetricKernel K Λ) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_meas : Measurable f) (hf_bdd : ∀ y, |f y| ≤ M) (hf_int : Integrable f volume) (n : ℕ) :
    Integrable ((kernelStepOp K Λ)^[n] f) volume ∧
      ∫ x, |(kernelStepOp K Λ)^[n] f x| ≤ ∫ x, |f x| := by
  induction n with
  | zero => exact ⟨hf_int, le_rfl⟩
  | succ n ih =>
      rw [Function.iterate_succ_apply']
      obtain ⟨h1, h2⟩ := integrable_kernelStepOp_and_le hK
        (measurable_kernelStepOp_iter hK hf_meas n)
        (abs_kernelStepOp_iter_le hK hf_meas hf_bdd n) ih.1
      exact ⟨h1, h2.trans ih.2⟩

lemma integrable_kernelGenOp_and_le
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {Λ M : ℝ}
    (hK : IsBoundedSymmetricKernel K Λ) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_meas : Measurable f) (hf_bdd : ∀ y, |f y| ≤ M) (hf_int : Integrable f volume) :
    Integrable (kernelGenOp K f) volume ∧ ∫ x, |kernelGenOp K f x| ≤ 2 * Λ * ∫ x, |f x| := by
  obtain ⟨hQ_int, hQ_le⟩ := integrable_kernelStepOp_and_le hK hf_meas hf_bdd hf_int
  have heq : kernelGenOp K f = fun x ↦ Λ * (kernelStepOp K Λ f x - f x) :=
    funext fun x ↦ kernelGenOp_eq_scale_sub hK f x
  rw [heq]
  have hint : Integrable (fun x ↦ Λ * (kernelStepOp K Λ f x - f x)) volume :=
    (hQ_int.sub hf_int).const_mul Λ
  refine ⟨hint, ?_⟩
  calc ∫ x, |Λ * (kernelStepOp K Λ f x - f x)|
      ≤ ∫ x, Λ * (|kernelStepOp K Λ f x| + |f x|) := by
        refine integral_mono hint.abs ((hQ_int.abs.add hf_int.abs).const_mul Λ) fun x ↦ ?_
        rw [abs_mul, abs_of_pos hK.rate_pos]
        exact mul_le_mul_of_nonneg_left (abs_sub _ _) hK.rate_pos.le
    _ = Λ * ((∫ x, |kernelStepOp K Λ f x|) + ∫ x, |f x|) := by
        rw [integral_const_mul, integral_add hQ_int.abs hf_int.abs]
    _ ≤ 2 * Λ * ∫ x, |f x| := by nlinarith [hK.rate_pos]

lemma kernelMajorant_props
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {Λ M R : ℝ}
    (hK : IsBoundedSymmetricKernel K Λ) (hR : 0 ≤ R) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_meas : Measurable f) (hf_bdd : ∀ y, |f y| ≤ M) (hf_int : Integrable f volume) :
    Measurable (kernelMajorant K Λ R f) ∧
      (∀ x, 0 ≤ kernelMajorant K Λ R f x) ∧
      (∀ x, kernelMajorant K Λ R f x ≤ Real.exp (Λ * R) * M) ∧
      Integrable (kernelMajorant K Λ R f) volume ∧
      ∫ x, kernelMajorant K Λ R f x ≤ Real.exp (Λ * R) * ∫ x, |f x| := by
  have hΛ := hK.rate_pos
  have hM : 0 ≤ M := (abs_nonneg (f 0)).trans (hf_bdd 0)
  have hf_abs_m : Measurable (fun y ↦ |f y|) := continuous_abs.measurable.comp hf_meas
  have hf_abs_bdd : ∀ y, |(|f y|)| ≤ M := fun y ↦ by rw [abs_abs]; exact hf_bdd y
  have hmeas : Measurable (kernelMajorant K Λ R f) :=
    Measurable.tsum fun n ↦
      measurable_const.mul (measurable_kernelStepOp_iter hK hf_abs_m n)
  have hnn : ∀ x, 0 ≤ kernelMajorant K Λ R f x := fun x ↦ tsum_nonneg fun n ↦
    mul_nonneg (div_nonneg (pow_nonneg (mul_nonneg hK.rate_pos.le hR) _) (Nat.cast_nonneg _))
      (kernelStepOp_iter_nonneg hK (fun _ ↦ abs_nonneg _) n x)
  have hbdd : ∀ x, kernelMajorant K Λ R f x ≤ Real.exp (Λ * R) * M := fun x ↦ by
    have hs := summable_kernelSemigroup_term hK hf_abs_m hf_abs_bdd R x
    calc kernelMajorant K Λ R f x
        ≤ ∑' n : ℕ, ((Λ * R) ^ n / (n.factorial : ℝ)) * M := by
          refine hs.tsum_le_tsum (fun n ↦ ?_)
            ((Real.summable_pow_div_factorial (Λ * R)).mul_right M)
          exact mul_le_mul_of_nonneg_left
            ((le_abs_self _).trans (abs_kernelStepOp_iter_le hK hf_abs_m hf_abs_bdd n x))
            (by positivity)
      _ = Real.exp (Λ * R) * M := by
          rw [tsum_mul_right, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  have hterm_int : ∀ n : ℕ, Integrable
      (fun x ↦ ((Λ * R) ^ n / (n.factorial : ℝ)) *
        ((kernelStepOp K Λ)^[n] (fun y ↦ |f y|) x)) volume := fun n ↦
    (integrable_kernelStepOp_iter_and_le hK hf_abs_m hf_abs_bdd hf_int.abs n).1.const_mul _
  have hterm_sum : Summable fun n : ℕ ↦
      ∫ x, ‖((Λ * R) ^ n / (n.factorial : ℝ)) *
        ((kernelStepOp K Λ)^[n] (fun y ↦ |f y|) x)‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      ((Real.summable_pow_div_factorial (Λ * R)).mul_right (∫ x, |f x|))
    have h1 : (fun x ↦ ‖((Λ * R) ^ n / (n.factorial : ℝ)) *
        ((kernelStepOp K Λ)^[n] (fun y ↦ |f y|) x)‖) =
        fun x ↦ ((Λ * R) ^ n / (n.factorial : ℝ)) *
          |(kernelStepOp K Λ)^[n] (fun y ↦ |f y|) x| := by
      ext x; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
    rw [h1, integral_const_mul]
    have hle := (integrable_kernelStepOp_iter_and_le hK hf_abs_m hf_abs_bdd hf_int.abs n).2
    simp_rw [abs_abs] at hle
    exact mul_le_mul_of_nonneg_left hle (by positivity)
  have hint : Integrable (kernelMajorant K Λ R f) volume := by
    refine ⟨hmeas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have heq : (fun x ↦ ‖kernelMajorant K Λ R f x‖ₑ) =
        fun x ↦ ∑' n : ℕ, ‖((Λ * R) ^ n / (n.factorial : ℝ)) *
          ((kernelStepOp K Λ)^[n] (fun y ↦ |f y|) x)‖ₑ := by
      ext x
      dsimp only [kernelMajorant]
      have hterm_nn : ∀ n, 0 ≤ ((Λ * R) ^ n / (n.factorial : ℝ)) *
          ((kernelStepOp K Λ)^[n] (fun y ↦ |f y|) x) := fun n ↦
        mul_nonneg (by positivity) (kernelStepOp_iter_nonneg hK (fun _ ↦ abs_nonneg _) n x)
      rw [Real.eNorm_eq_ofReal (tsum_nonneg hterm_nn),
        ENNReal.ofReal_tsum_of_nonneg hterm_nn
          (summable_kernelSemigroup_term hK hf_abs_m hf_abs_bdd R x)]
      exact tsum_congr fun n ↦ (Real.eNorm_eq_ofReal (hterm_nn n)).symm
    rw [heq, lintegral_tsum fun n ↦ (hterm_int n).1.eNorm]
    have hfin : ∑' n : ℕ, ∫⁻ x, ‖((Λ * R) ^ n / (n.factorial : ℝ)) *
        ((kernelStepOp K Λ)^[n] (fun y ↦ |f y|) x)‖ₑ =
        ∑' n : ℕ, ENNReal.ofReal (∫ x, ‖((Λ * R) ^ n / (n.factorial : ℝ)) *
          ((kernelStepOp K Λ)^[n] (fun y ↦ |f y|) x)‖) := by
      refine tsum_congr fun n ↦ ?_
      rw [ofReal_integral_norm_eq_lintegral_eNorm (hterm_int n)]
    rw [hfin, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      hterm_sum]
    exact ENNReal.ofReal_lt_top
  have hint_le : ∫ x, kernelMajorant K Λ R f x ≤ Real.exp (Λ * R) * ∫ x, |f x| := by
    dsimp only [kernelMajorant]
    rw [← integral_tsum_of_summable_integral_norm hterm_int hterm_sum]
    calc ∑' n : ℕ, ∫ x, ((Λ * R) ^ n / (n.factorial : ℝ)) *
          ((kernelStepOp K Λ)^[n] (fun y ↦ |f y|) x)
        ≤ ∑' n : ℕ, ((Λ * R) ^ n / (n.factorial : ℝ)) * ∫ x, |f x| := by
          refine (hterm_sum.of_norm_bounded fun n ↦ norm_integral_le_integral_norm _).tsum_le_tsum
            (fun n ↦ ?_) ((Real.summable_pow_div_factorial (Λ * R)).mul_right _)
          rw [integral_const_mul]
          have hle := (integrable_kernelStepOp_iter_and_le hK hf_abs_m hf_abs_bdd hf_int.abs n).2
          have hle' : ∫ x, (kernelStepOp K Λ)^[n] (fun y ↦ |f y|) x ≤ ∫ x, |f x| := by
            have h1 : ∫ x, (kernelStepOp K Λ)^[n] (fun y ↦ |f y|) x =
                ∫ x, |(kernelStepOp K Λ)^[n] (fun y ↦ |f y|) x| :=
              integral_congr_ae (ae_of_all _ fun x ↦
                (abs_of_nonneg (kernelStepOp_iter_nonneg hK (fun _ ↦ abs_nonneg _) n x)).symm)
            rw [h1]
            simpa only [abs_abs] using hle
          exact mul_le_mul_of_nonneg_left hle' (by positivity)
      _ = Real.exp (Λ * R) * ∫ x, |f x| := by
          rw [tsum_mul_right, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  exact ⟨hmeas, hnn, hbdd, hint, hint_le⟩

lemma abs_kernelSemigroup_le_majorant
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {Λ M R : ℝ}
    (hK : IsBoundedSymmetricKernel K Λ) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_meas : Measurable f) (hf_bdd : ∀ y, |f y| ≤ M) {t : ℝ} (ht : |t| ≤ R)
    (x : EuclideanSpace ℝ (Fin d)) :
    |kernelSemigroup K Λ t f x| ≤ Real.exp (Λ * R) * kernelMajorant K Λ R f x := by
  have hΛ := hK.rate_pos
  have hR : 0 ≤ R := (abs_nonneg t).trans ht
  have hf_abs_bdd : ∀ y, |(|f y|)| ≤ M := fun y ↦ by rw [abs_abs]; exact hf_bdd y
  have hsum_norm : Summable fun n : ℕ ↦
      ‖((Λ * t) ^ n / (n.factorial : ℝ)) * ((kernelStepOp K Λ)^[n] f x)‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (summable_kernelSemigroup_term hK (continuous_abs.measurable.comp hf_meas) hf_abs_bdd R x)
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_mul, abs_of_pos hK.rate_pos,
      Nat.abs_cast _]
    exact mul_le_mul
      (div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left ht hK.rate_pos.le) n)
        (Nat.cast_nonneg _))
      (abs_kernelStepOp_iter_le_iter_abs hK hf_meas hf_bdd n x) (abs_nonneg _) (by positivity)
  dsimp only [kernelSemigroup, kernelMajorant]
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  have hexp : Real.exp (-(Λ * t)) ≤ Real.exp (Λ * R) := by
    refine Real.exp_le_exp.mpr ?_
    have : -t ≤ R := (neg_le_abs t).trans ht
    nlinarith [hK.rate_pos]
  have hts : |∑' n : ℕ, ((Λ * t) ^ n / (n.factorial : ℝ)) * ((kernelStepOp K Λ)^[n] f x)| ≤
      ∑' n : ℕ, ((Λ * R) ^ n / (n.factorial : ℝ)) * ((kernelStepOp K Λ)^[n] (fun y ↦ |f y|) x) := by
    refine (norm_tsum_le_tsum_norm hsum_norm).trans
      (hsum_norm.tsum_le_tsum (fun n ↦ ?_)
        (summable_kernelSemigroup_term hK (continuous_abs.measurable.comp hf_meas) hf_abs_bdd R x))
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_mul, abs_of_pos hK.rate_pos,
      Nat.abs_cast _]
    exact mul_le_mul
      (div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left ht hK.rate_pos.le) n)
        (Nat.cast_nonneg _))
      (abs_kernelStepOp_iter_le_iter_abs hK hf_meas hf_bdd n x) (abs_nonneg _) (by positivity)
  exact mul_le_mul hexp hts (abs_nonneg _) (Real.exp_pos _).le

lemma abs_kernelGenOp_kernelSemigroup_le_majorant
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {Λ M R : ℝ}
    (hK : IsBoundedSymmetricKernel K Λ) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_meas : Measurable f) (hf_bdd : ∀ y, |f y| ≤ M) (hf_int : Integrable f volume)
    {t : ℝ} (ht : |t| ≤ R) (x : EuclideanSpace ℝ (Fin d)) :
    |kernelGenOp K (kernelSemigroup K Λ t f) x| ≤
      Λ * Real.exp (Λ * R) *
        (kernelStepOp K Λ (kernelMajorant K Λ R f) x + kernelMajorant K Λ R f x) := by
  have hR : 0 ≤ R := (abs_nonneg t).trans ht
  have hM : 0 ≤ M := (abs_nonneg (f 0)).trans (hf_bdd 0)
  obtain ⟨hH_meas, hH_nn, hH_bdd, _, _⟩ := kernelMajorant_props hK hR hf_meas hf_bdd hf_int
  rw [kernelGenOp_eq_scale_sub hK, abs_mul, abs_of_pos hK.rate_pos]
  have hPt_le : ∀ y, |kernelSemigroup K Λ t f y| ≤ Real.exp (Λ * R) * kernelMajorant K Λ R f y :=
    fun y ↦ abs_kernelSemigroup_le_majorant hK hf_meas hf_bdd ht y
  have hQ_le : |kernelStepOp K Λ (kernelSemigroup K Λ t f) x| ≤
      Real.exp (Λ * R) * kernelStepOp K Λ (kernelMajorant K Λ R f) x := by
    calc |kernelStepOp K Λ (kernelSemigroup K Λ t f) x|
        ≤ kernelStepOp K Λ (fun y ↦ |kernelSemigroup K Λ t f y|) x :=
          abs_kernelStepOp_le_stepOp_abs hK (measurable_kernelSemigroup hK hf_meas t)
            (abs_kernelSemigroup_le_exp hK hf_meas hf_bdd t) x
      _ ≤ kernelStepOp K Λ (fun y ↦ Real.exp (Λ * R) * kernelMajorant K Λ R f y) x :=
          kernelStepOp_mono hK
            (continuous_abs.measurable.comp (measurable_kernelSemigroup hK hf_meas t))
            (fun y ↦ by
              dsimp only [Function.comp_apply]
              rw [abs_abs]; exact abs_kernelSemigroup_le_exp hK hf_meas hf_bdd t y)
            (hH_meas.const_mul (Real.exp (Λ * R)))
            (fun y ↦ by
              rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg (hH_nn y)]
              exact mul_le_mul_of_nonneg_left (hH_bdd y) (Real.exp_pos _).le)
            hPt_le x
      _ = Real.exp (Λ * R) * kernelStepOp K Λ (kernelMajorant K Λ R f) x :=
          kernelStepOp_const_mul _ _ x
  have hsub : |kernelStepOp K Λ (kernelSemigroup K Λ t f) x - kernelSemigroup K Λ t f x| ≤
      Real.exp (Λ * R) *
        (kernelStepOp K Λ (kernelMajorant K Λ R f) x + kernelMajorant K Λ R f x) := by
    calc |kernelStepOp K Λ (kernelSemigroup K Λ t f) x - kernelSemigroup K Λ t f x|
        ≤ |kernelStepOp K Λ (kernelSemigroup K Λ t f) x| + |kernelSemigroup K Λ t f x| :=
          abs_sub _ _
      _ ≤ Real.exp (Λ * R) * kernelStepOp K Λ (kernelMajorant K Λ R f) x +
            Real.exp (Λ * R) * kernelMajorant K Λ R f x :=
          add_le_add hQ_le (hPt_le x)
      _ = Real.exp (Λ * R) *
            (kernelStepOp K Λ (kernelMajorant K Λ R f) x + kernelMajorant K Λ R f x) := by ring
  calc Λ * |kernelStepOp K Λ (kernelSemigroup K Λ t f) x - kernelSemigroup K Λ t f x|
      ≤ Λ * (Real.exp (Λ * R) *
          (kernelStepOp K Λ (kernelMajorant K Λ R f) x + kernelMajorant K Λ R f x)) :=
        mul_le_mul_of_nonneg_left hsub hK.rate_pos.le
    _ = Λ * Real.exp (Λ * R) *
          (kernelStepOp K Λ (kernelMajorant K Λ R f) x + kernelMajorant K Λ R f x) := by ring

lemma integrable_kernelSemigroup_and_le
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {Λ M : ℝ}
    (hK : IsBoundedSymmetricKernel K Λ) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_meas : Measurable f) (hf_bdd : ∀ y, |f y| ≤ M) (hf_int : Integrable f volume)
    {t : ℝ} (ht : 0 ≤ t) :
    Integrable (kernelSemigroup K Λ t f) volume ∧
      ∫ x, |kernelSemigroup K Λ t f x| ≤ ∫ x, |f x| := by
  have hΛ := hK.rate_pos
  obtain ⟨_, _, _, hH_int, hH_le⟩ := kernelMajorant_props hK ht hf_meas hf_bdd hf_int
  have hdom : ∀ x,
      |kernelSemigroup K Λ t f x| ≤ Real.exp (-(Λ * t)) * kernelMajorant K Λ t f x := by
    intro x
    have hf_abs_bdd : ∀ y, |(|f y|)| ≤ M := fun y ↦ by rw [abs_abs]; exact hf_bdd y
    have hsum_norm : Summable fun n : ℕ ↦
        ‖((Λ * t) ^ n / (n.factorial : ℝ)) * ((kernelStepOp K Λ)^[n] f x)‖ := by
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
        (summable_kernelSemigroup_term hK (continuous_abs.measurable.comp hf_meas)
          hf_abs_bdd t x)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (abs_kernelStepOp_iter_le_iter_abs hK hf_meas hf_bdd n x)
        (by positivity)
    dsimp only [kernelSemigroup, kernelMajorant]
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    refine mul_le_mul_of_nonneg_left ((norm_tsum_le_tsum_norm hsum_norm).trans
      (hsum_norm.tsum_le_tsum (fun n ↦ ?_)
        (summable_kernelSemigroup_term hK (continuous_abs.measurable.comp hf_meas)
          hf_abs_bdd t x))) (Real.exp_pos _).le
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (abs_kernelStepOp_iter_le_iter_abs hK hf_meas hf_bdd n x)
      (by positivity)
  have hint : Integrable (kernelSemigroup K Λ t f) volume :=
    (hH_int.const_mul (Real.exp (-(Λ * t)))).mono'
      (measurable_kernelSemigroup hK hf_meas t).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hdom x)
  refine ⟨hint, ?_⟩
  calc ∫ x, |kernelSemigroup K Λ t f x|
      ≤ ∫ x, Real.exp (-(Λ * t)) * kernelMajorant K Λ t f x :=
        integral_mono hint.abs (hH_int.const_mul _) hdom
    _ = Real.exp (-(Λ * t)) * ∫ x, kernelMajorant K Λ t f x := integral_const_mul _ _
    _ ≤ Real.exp (-(Λ * t)) * (Real.exp (Λ * t) * ∫ x, |f x|) :=
        mul_le_mul_of_nonneg_left hH_le (Real.exp_pos _).le
    _ = ∫ x, |f x| := by rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

lemma integral_mul_kernelStepOp_eq
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {Λ M₁ M₂ : ℝ}
    (hK : IsBoundedSymmetricKernel K Λ) {g f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_meas : Measurable g) (hg_bdd : ∀ x, |g x| ≤ M₁) (hg_int : Integrable g volume)
    (hf_meas : Measurable f) (hf_bdd : ∀ y, |f y| ≤ M₂) :
    ∫ x, g x * kernelStepOp K Λ f x = ∫ x, kernelStepOp K Λ g x * f x := by
  have h1 : (fun x ↦ g x * kernelStepOp K Λ f x) =
      fun x ↦ Λ⁻¹ * (g x * ∫ y, K x y * f y) + g x * ((1 - Λ⁻¹ * kernelRate K x) * f x) := by
    ext x; dsimp only [kernelStepOp]; ring
  have h2 : (fun x ↦ kernelStepOp K Λ g x * f x) =
      fun x ↦ Λ⁻¹ * ((∫ y, K x y * g y) * f x) + g x * ((1 - Λ⁻¹ * kernelRate K x) * f x) := by
    ext x; dsimp only [kernelStepOp]; ring
  have ha1 : Integrable (fun x ↦ Λ⁻¹ * (g x * ∫ y, K x y * f y)) volume :=
    ((integrable_prod_mul_kernel hK hg_meas hg_int hf_meas hf_bdd).integral_prod_left.congr
      (ae_of_all _ fun x ↦ by dsimp only; exact integral_const_mul _ _)).const_mul Λ⁻¹
  have ha2 : Integrable (fun x ↦ g x * ((1 - Λ⁻¹ * kernelRate K x) * f x)) volume := by
    have hM₂ : 0 ≤ M₂ := (abs_nonneg (f 0)).trans (hf_bdd 0)
    refine (hg_int.norm.mul_const M₂).mono'
      ((hg_meas.mul ((measurable_const.sub (measurable_const.mul
        (measurable_kernelRate hK))).mul hf_meas)).aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg (one_sub_inv_mul_kernelRate_nonneg hK x)]
    have hw : 1 - Λ⁻¹ * kernelRate K x ≤ 1 := by
      have : 0 ≤ Λ⁻¹ * kernelRate K x := mul_nonneg (inv_nonneg.mpr hK.rate_pos.le)
        (kernelRate_nonneg hK x)
      linarith
    have hstep := mul_le_mul hw (hf_bdd x) (abs_nonneg _) zero_le_one
    rw [one_mul] at hstep
    exact mul_le_mul_of_nonneg_left hstep (abs_nonneg _)
  have hb1 : Integrable (fun x ↦ Λ⁻¹ * ((∫ y, K x y * g y) * f x)) volume := by
    have hprod := integrable_prod_mul_kernel hK hg_meas hg_int hf_meas hf_bdd
    have hswap : Integrable (fun y ↦ ∫ x, (K y x * g x) * f y) volume := by
      have h3 := hprod.integral_prod_right
      refine h3.congr (ae_of_all _ fun y ↦ ?_)
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only
      rw [hK.symm x y]; ring
    exact (hswap.congr (ae_of_all _ fun y ↦ integral_mul_const _ _)).const_mul Λ⁻¹
  rw [h1, h2, integral_add ha1 ha2, integral_add hb1 ha2, integral_const_mul, integral_const_mul,
    integral_mul_kernel_swap hK hg_meas hg_bdd hg_int hf_meas hf_bdd]

lemma integral_mul_kernelGenOp_eq
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {Λ M₁ M₂ : ℝ}
    (hK : IsBoundedSymmetricKernel K Λ) {g f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_meas : Measurable g) (hg_bdd : ∀ x, |g x| ≤ M₁) (hg_int : Integrable g volume)
    (hf_meas : Measurable f) (hf_bdd : ∀ y, |f y| ≤ M₂) :
    ∫ x, g x * kernelGenOp K f x = ∫ x, kernelGenOp K g x * f x := by
  have h1 : (fun x ↦ g x * kernelGenOp K f x) =
      fun x ↦ Λ * (g x * kernelStepOp K Λ f x - g x * f x) := by
    ext x; rw [kernelGenOp_eq_scale_sub hK]; ring
  have h2 : (fun x ↦ kernelGenOp K g x * f x) =
      fun x ↦ Λ * (kernelStepOp K Λ g x * f x - g x * f x) := by
    ext x; rw [kernelGenOp_eq_scale_sub hK]; ring
  have hgf : Integrable (fun x ↦ g x * f x) volume :=
    (hg_int.norm.mul_const M₂).mono' (hg_meas.mul hf_meas).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_left (hf_bdd x) (abs_nonneg _))
  have hgQf : Integrable (fun x ↦ g x * kernelStepOp K Λ f x) volume :=
    (hg_int.norm.mul_const M₂).mono'
      (hg_meas.mul (measurable_kernelStepOp hK hf_meas)).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_left (abs_kernelStepOp_le hK hf_meas hf_bdd x) (abs_nonneg _))
  have hQgf : Integrable (fun x ↦ kernelStepOp K Λ g x * f x) volume :=
    ((integrable_kernelStepOp_and_le hK hg_meas hg_bdd hg_int).1.norm.mul_const M₂).mono'
      ((measurable_kernelStepOp hK hg_meas).mul hf_meas).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_left (hf_bdd x) (abs_nonneg _))
  rw [h1, h2, integral_const_mul, integral_const_mul, integral_sub hgQf hgf, integral_sub hQgf hgf,
    integral_mul_kernelStepOp_eq hK hg_meas hg_bdd hg_int hf_meas hf_bdd]

lemma integral_mul_kernelSemigroup_eq
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {Λ M₁ M₂ : ℝ}
    (hK : IsBoundedSymmetricKernel K Λ) {g f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_meas : Measurable g) (hg_bdd : ∀ x, |g x| ≤ M₁) (hg_int : Integrable g volume)
    (hf_meas : Measurable f) (hf_bdd : ∀ y, |f y| ≤ M₂) {t : ℝ} (ht : 0 ≤ t) :
    ∫ x, g x * kernelSemigroup K Λ t f x = ∫ x, kernelSemigroup K Λ t g x * f x := by
  have hΛ := hK.rate_pos
  have hM₁ : 0 ≤ M₁ := (abs_nonneg (g 0)).trans (hg_bdd 0)
  have hM₂ : 0 ≤ M₂ := (abs_nonneg (f 0)).trans (hf_bdd 0)
  have hiter_symm : ∀ n, ∫ x, g x * (kernelStepOp K Λ)^[n] f x =
      ∫ x, (kernelStepOp K Λ)^[n] g x * f x := fun n ↦ by
    induction n generalizing g with
    | zero => rfl
    | succ n ih =>
        have h1 := ih (g := kernelStepOp K Λ g) (measurable_kernelStepOp hK hg_meas)
          (abs_kernelStepOp_le hK hg_meas hg_bdd)
          (integrable_kernelStepOp_and_le hK hg_meas hg_bdd hg_int).1
        have h2 := integral_mul_kernelStepOp_eq hK hg_meas hg_bdd hg_int
          (measurable_kernelStepOp_iter hK hf_meas n)
          (abs_kernelStepOp_iter_le hK hf_meas hf_bdd n)
        calc ∫ x, g x * (kernelStepOp K Λ)^[n + 1] f x
            = ∫ x, g x * kernelStepOp K Λ ((kernelStepOp K Λ)^[n] f) x := by
                simp_rw [Function.iterate_succ_apply']
          _ = ∫ x, kernelStepOp K Λ g x * (kernelStepOp K Λ)^[n] f x := h2
          _ = ∫ x, (kernelStepOp K Λ)^[n] (kernelStepOp K Λ g) x * f x := h1
          _ = ∫ x, (kernelStepOp K Λ)^[n + 1] g x * f x := by
                simp_rw [Function.iterate_succ_apply]
  let F : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun n x ↦
    g x * (((Λ * t) ^ n / (n.factorial : ℝ)) * ((kernelStepOp K Λ)^[n] f x))
  let G : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun n x ↦
    (((Λ * t) ^ n / (n.factorial : ℝ)) * ((kernelStepOp K Λ)^[n] g x)) * f x
  have hF_int : ∀ n, Integrable (F n) volume := fun n ↦
    (hg_int.norm.mul_const (((Λ * t) ^ n / (n.factorial : ℝ)) * M₂)).mono'
      (hg_meas.mul ((measurable_kernelStepOp_iter hK hf_meas n).const_mul _)).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by
        have hc_nn : 0 ≤ (Λ * t) ^ n / (n.factorial : ℝ) := by positivity
        dsimp only [F]
        simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg hc_nn]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left
            (abs_kernelStepOp_iter_le hK hf_meas hf_bdd n x) hc_nn)
          (abs_nonneg _))
  have hG_int : ∀ n, Integrable (G n) volume := fun n ↦
    (((integrable_kernelStepOp_iter_and_le hK hg_meas hg_bdd hg_int n).1.norm.const_mul
        ((Λ * t) ^ n / (n.factorial : ℝ))).mul_const M₂).mono'
      (((measurable_kernelStepOp_iter hK hg_meas n).const_mul _).mul hf_meas).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by
        have hc_nn : 0 ≤ (Λ * t) ^ n / (n.factorial : ℝ) := by positivity
        dsimp only [G]
        simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg hc_nn]
        exact mul_le_mul_of_nonneg_left (hf_bdd x) (mul_nonneg hc_nn (abs_nonneg _)))
  have hF_sum : Summable fun n ↦ ∫ x, ‖F n x‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      ((Real.summable_pow_div_factorial (Λ * t)).mul_right (M₂ * ∫ x, |g x|))
    calc ∫ x, ‖F n x‖
        ≤ ∫ x, (((Λ * t) ^ n / (n.factorial : ℝ)) * M₂) * |g x| := by
          refine integral_mono (hF_int n).norm (hg_int.abs.const_mul _) fun x ↦ ?_
          have hc_nn : 0 ≤ (Λ * t) ^ n / (n.factorial : ℝ) := by positivity
          dsimp only [F]
          simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg hc_nn]
          have := mul_le_mul_of_nonneg_left (abs_kernelStepOp_iter_le hK hf_meas hf_bdd n x) hc_nn
          nlinarith [abs_nonneg (g x)]
      _ = ((Λ * t) ^ n / (n.factorial : ℝ)) * (M₂ * ∫ x, |g x|) := by
          rw [integral_const_mul]; ring
  have hG_sum : Summable fun n ↦ ∫ x, ‖G n x‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      ((Real.summable_pow_div_factorial (Λ * t)).mul_right (M₂ * ∫ x, |g x|))
    calc ∫ x, ‖G n x‖
        ≤ ∫ x, (((Λ * t) ^ n / (n.factorial : ℝ)) * M₂) * |(kernelStepOp K Λ)^[n] g x| := by
          refine integral_mono (hG_int n).norm
            ((integrable_kernelStepOp_iter_and_le hK hg_meas hg_bdd hg_int n).1.abs.const_mul _)
            fun x ↦ ?_
          have hc_nn : 0 ≤ (Λ * t) ^ n / (n.factorial : ℝ) := by positivity
          dsimp only [G]
          simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg hc_nn]
          have := mul_le_mul_of_nonneg_left (hf_bdd x)
            (mul_nonneg hc_nn (abs_nonneg ((kernelStepOp K Λ)^[n] g x)))
          linarith
      _ = (((Λ * t) ^ n / (n.factorial : ℝ)) * M₂) * ∫ x, |(kernelStepOp K Λ)^[n] g x| :=
          integral_const_mul _ _
      _ ≤ ((Λ * t) ^ n / (n.factorial : ℝ)) * (M₂ * ∫ x, |g x|) := by
          have := (integrable_kernelStepOp_iter_and_le hK hg_meas hg_bdd hg_int n).2
          have hc_nn : 0 ≤ (Λ * t) ^ n / (n.factorial : ℝ) := by positivity
          have hmul := mul_le_mul_of_nonneg_left this (mul_nonneg hc_nn hM₂)
          linarith
  have hlhs : ∫ x, g x * kernelSemigroup K Λ t f x =
      Real.exp (-(Λ * t)) * ∑' n, ∫ x, F n x := by
    have h1 : (fun x ↦ g x * kernelSemigroup K Λ t f x) =
        fun x ↦ Real.exp (-(Λ * t)) * ∑' n, F n x := by
      ext x; dsimp only [kernelSemigroup, F]
      rw [← mul_assoc, mul_comm (g x), mul_assoc, ← tsum_mul_left]
    rw [h1, integral_const_mul, ← integral_tsum_of_summable_integral_norm hF_int hF_sum]
  have hrhs : ∫ x, kernelSemigroup K Λ t g x * f x =
      Real.exp (-(Λ * t)) * ∑' n, ∫ x, G n x := by
    have h1 : (fun x ↦ kernelSemigroup K Λ t g x * f x) =
        fun x ↦ Real.exp (-(Λ * t)) * ∑' n, G n x := by
      ext x; dsimp only [kernelSemigroup, G]
      rw [mul_assoc, ← tsum_mul_right]
    rw [h1, integral_const_mul, ← integral_tsum_of_summable_integral_norm hG_int hG_sum]
  rw [hlhs, hrhs]; congr 1
  refine tsum_congr fun n ↦ ?_
  have hf1 : F n = fun x ↦ ((Λ * t) ^ n / (n.factorial : ℝ)) *
      (g x * (kernelStepOp K Λ)^[n] f x) := by ext x; dsimp only [F]; ring
  have hg1 : G n = fun x ↦ ((Λ * t) ^ n / (n.factorial : ℝ)) *
      ((kernelStepOp K Λ)^[n] g x * f x) := by ext x; dsimp only [G]; ring
  rw [hf1, hg1, integral_const_mul, integral_const_mul, hiter_symm n]

end MajorantAndDuhamel

end ProbabilityTheory

end
