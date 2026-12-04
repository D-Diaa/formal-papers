module

public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import PaperLib.Analysis.IntegralEquation.Volterra.Defs
public import PaperLib.Analysis.LaplaceTransform.WeightedL1Space

/-!
# Causal Volterra Integral Operators and Kernel Composition

This module extends the Banach-space Volterra integral operator `MeasureTheory.volterraOp` with
general interval-integrable additivity, congruence, and operator-norm bounds, develops scalar
causal Volterra integral operators and causal Volterra kernel composition (star product),
establishes the identification with causal convolution for translation-invariant kernels, and
records explicit evaluation witnesses, under standard Lean axioms.

## Main declarations

- `MeasureTheory.volterraOp_add_left`, `MeasureTheory.volterraOp_add_right`,
  `MeasureTheory.volterraOp_congr_on`, `MeasureTheory.norm_volterraOp_le`: Banach-space
  additivity, congruence, and operator-norm bounds extending `MeasureTheory.volterraOp`.
- `MeasureTheory.causalScalarVolterraOp`: scalar causal Volterra integral operator
  $(V_K f)(t) = \int_0^t K(t, s) f(s)\,ds$.
- `MeasureTheory.causalKernelComp`: causal Volterra kernel composition
  $(K_1 \star K_2)(t, s) = \int_s^t K_1(t, u) K_2(u, s)\,du$.
- `MeasureTheory.causalScalarVolterraOp_eq_realCausalConv`,
  `MeasureTheory.causalScalarVolterraOp_eq_realCausalConv_of_eqOn`,
  `MeasureTheory.causalKernelComp_conv`: identification of convolution-type Volterra operators
  and kernel compositions with `MeasureTheory.realCausalConv`.
- `MeasureTheory.causalScalarVolterraOp_const_one`, `MeasureTheory.causalKernelComp_const_one`,
  `MeasureTheory.volterraOp_id_const`, `MeasureTheory.causalKernelComp_const_one_ne_zero`:
  concrete evaluation and non-degeneracy witnesses.
-/

public section

namespace MeasureTheory

universe u v

section Definitions

/-- The scalar causal Volterra integral operator $(V_K f)(t) = \int_0^t K(t, s) f(s)\,ds$
associated with a real-valued kernel $K : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$. -/
noncomputable def causalScalarVolterraOp (K : ℝ → ℝ → ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, K t s * f s

/-- Function-level unfolding identity for `MeasureTheory.causalScalarVolterraOp`. -/
theorem causalScalarVolterraOp_def (K : ℝ → ℝ → ℝ) (f : ℝ → ℝ) :
    causalScalarVolterraOp K f = fun t ↦ ∫ s in (0 : ℝ)..t, K t s * f s := by
  rfl

/-- Pointwise unfolding identity for `MeasureTheory.causalScalarVolterraOp`. -/
@[simp]
theorem causalScalarVolterraOp_apply (K : ℝ → ℝ → ℝ) (f : ℝ → ℝ) (t : ℝ) :
    causalScalarVolterraOp K f t = ∫ s in (0 : ℝ)..t, K t s * f s := by
  rfl

/-- Evaluating a scalar causal Volterra operator at $t = 0$ yields $0$. -/
theorem causalScalarVolterraOp_at_zero (K : ℝ → ℝ → ℝ) (f : ℝ → ℝ) :
    causalScalarVolterraOp K f 0 = 0 := by
  rw [causalScalarVolterraOp_apply, intervalIntegral.integral_same]

/-- A scalar causal Volterra operator with zero kernel vanishes identically. -/
theorem causalScalarVolterraOp_zero_left (f : ℝ → ℝ) (t : ℝ) :
    causalScalarVolterraOp 0 f t = 0 := by
  rw [causalScalarVolterraOp_apply]
  simp

/-- A scalar causal Volterra operator applied to the zero function vanishes identically. -/
theorem causalScalarVolterraOp_zero_right (K : ℝ → ℝ → ℝ) (t : ℝ) :
    causalScalarVolterraOp K 0 t = 0 := by
  rw [causalScalarVolterraOp_apply]
  simp

/-- The causal Volterra kernel composition (star product)
$(K_1 \star K_2)(t, s) = \int_s^t K_1(t, u) K_2(u, s)\,du$ of two scalar kernels. -/
noncomputable def causalKernelComp (K₁ K₂ : ℝ → ℝ → ℝ) (t s : ℝ) : ℝ :=
  ∫ u in s..t, K₁ t u * K₂ u s

/-- Function-level unfolding identity for `MeasureTheory.causalKernelComp`. -/
theorem causalKernelComp_def (K₁ K₂ : ℝ → ℝ → ℝ) :
    causalKernelComp K₁ K₂ = fun t s ↦ ∫ u in s..t, K₁ t u * K₂ u s := by
  rfl

/-- Pointwise unfolding identity for `MeasureTheory.causalKernelComp`. -/
@[simp]
theorem causalKernelComp_apply (K₁ K₂ : ℝ → ℝ → ℝ) (t s : ℝ) :
    causalKernelComp K₁ K₂ t s = ∫ u in s..t, K₁ t u * K₂ u s := by
  rfl

/-- Causal Volterra kernel composition vanishes along the diagonal $s = t$. -/
theorem causalKernelComp_self (K₁ K₂ : ℝ → ℝ → ℝ) (t : ℝ) :
    causalKernelComp K₁ K₂ t t = 0 := by
  rw [causalKernelComp_apply, intervalIntegral.integral_same]

/-- Causal Volterra kernel composition with the zero kernel on the left vanishes. -/
theorem causalKernelComp_zero_left (K₂ : ℝ → ℝ → ℝ) (t s : ℝ) :
    causalKernelComp 0 K₂ t s = 0 := by
  rw [causalKernelComp_apply]
  simp

/-- Causal Volterra kernel composition with the zero kernel on the right vanishes. -/
theorem causalKernelComp_zero_right (K₁ : ℝ → ℝ → ℝ) (t s : ℝ) :
    causalKernelComp K₁ 0 t s = 0 := by
  rw [causalKernelComp_apply]
  simp

end Definitions

section BanachVolterraAPI

/-- Additivity of `MeasureTheory.volterraOp` in the operator kernel under interval integrability.
-/
theorem volterraOp_add_left {𝕜 : Type v} {E : Type u} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E]
    {K₁ K₂ : ℝ → ℝ → E →L[𝕜] E} {a : ℝ} {f : ℝ → E} {t : ℝ}
    (h₁ : IntervalIntegrable (fun s ↦ K₁ t s (f s)) volume a t)
    (h₂ : IntervalIntegrable (fun s ↦ K₂ t s (f s)) volume a t) :
    volterraOp (fun t s ↦ K₁ t s + K₂ t s) a f t =
      volterraOp K₁ a f t + volterraOp K₂ a f t := by
  rw [volterraOp_apply, volterraOp_apply, volterraOp_apply]
  simp_rw [add_apply]
  exact intervalIntegral.integral_add h₁ h₂

/-- Additivity of `MeasureTheory.volterraOp` in the input function under interval integrability. -/
theorem volterraOp_add_right {𝕜 : Type v} {E : Type u} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E]
    {K : ℝ → ℝ → E →L[𝕜] E} {a : ℝ} {f₁ f₂ : ℝ → E} {t : ℝ}
    (h₁ : IntervalIntegrable (fun s ↦ K t s (f₁ s)) volume a t)
    (h₂ : IntervalIntegrable (fun s ↦ K t s (f₂ s)) volume a t) :
    volterraOp K a (fun s ↦ f₁ s + f₂ s) t =
      volterraOp K a f₁ t + volterraOp K a f₂ t := by
  rw [volterraOp_apply, volterraOp_apply, volterraOp_apply]
  simp_rw [map_add]
  exact intervalIntegral.integral_add h₁ h₂

/-- Congruence of `MeasureTheory.volterraOp` on $[a, t]$ for $a \le t$. -/
theorem volterraOp_congr_on {𝕜 : Type v} {E : Type u} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E]
    {K₁ K₂ : ℝ → ℝ → E →L[𝕜] E} {a : ℝ} {f₁ f₂ : ℝ → E} {t : ℝ} (hat : a ≤ t)
    (hK : ∀ s ∈ Set.Icc a t, K₁ t s = K₂ t s) (hf : ∀ s ∈ Set.Icc a t, f₁ s = f₂ s) :
    volterraOp K₁ a f₁ t = volterraOp K₂ a f₂ t := by
  rw [volterraOp_apply, volterraOp_apply]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [Set.uIcc_of_le hat] at hs
  rw [hK s hs, hf s hs]

/-- Operator-norm bound for `MeasureTheory.volterraOp` on $[a, t]$ when $a \le t$. -/
theorem norm_volterraOp_le {𝕜 : Type v} {E : Type u} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E]
    {K : ℝ → ℝ → E →L[𝕜] E} {a : ℝ} {f : ℝ → E} {t : ℝ} (hat : a ≤ t)
    (hKf : IntervalIntegrable (fun s ↦ K t s (f s)) volume a t)
    (hbound : IntervalIntegrable (fun s ↦ ‖K t s‖ * ‖f s‖) volume a t) :
    ‖volterraOp K a f t‖ ≤ ∫ s in a..t, ‖K t s‖ * ‖f s‖ := by
  rw [volterraOp_apply]
  refine (intervalIntegral.norm_integral_le_integral_norm hat).trans ?_
  exact intervalIntegral.integral_mono_on hat hKf.norm hbound fun s _ ↦
    (K t s).le_opNorm (f s)

end BanachVolterraAPI

section ScalarVolterraAPI

/-- Scalar homogeneity of `MeasureTheory.causalScalarVolterraOp` in the kernel. -/
theorem causalScalarVolterraOp_const_mul_left (c : ℝ) (K : ℝ → ℝ → ℝ) (f : ℝ → ℝ) (t : ℝ) :
    causalScalarVolterraOp (fun t s ↦ c * K t s) f t = c * causalScalarVolterraOp K f t := by
  rw [causalScalarVolterraOp_apply, causalScalarVolterraOp_apply]
  have heq : (fun s ↦ (c * K t s) * f s) = fun s ↦ c * (K t s * f s) := by
    ext s; ring
  rw [heq]
  exact intervalIntegral.integral_const_mul c (fun s ↦ K t s * f s)

/-- Scalar homogeneity of `MeasureTheory.causalScalarVolterraOp` in the input function. -/
theorem causalScalarVolterraOp_const_mul_right (c : ℝ) (K : ℝ → ℝ → ℝ) (f : ℝ → ℝ) (t : ℝ) :
    causalScalarVolterraOp K (fun s ↦ c * f s) t = c * causalScalarVolterraOp K f t := by
  rw [causalScalarVolterraOp_apply, causalScalarVolterraOp_apply]
  have heq : (fun s ↦ K t s * (c * f s)) = fun s ↦ c * (K t s * f s) := by
    ext s; ring
  rw [heq]
  exact intervalIntegral.integral_const_mul c (fun s ↦ K t s * f s)

/-- Additivity of `MeasureTheory.causalScalarVolterraOp` in the kernel. -/
theorem causalScalarVolterraOp_add_left {K₁ K₂ : ℝ → ℝ → ℝ} {f : ℝ → ℝ} {t : ℝ}
    (h₁ : IntervalIntegrable (fun s ↦ K₁ t s * f s) volume 0 t)
    (h₂ : IntervalIntegrable (fun s ↦ K₂ t s * f s) volume 0 t) :
    causalScalarVolterraOp (fun t s ↦ K₁ t s + K₂ t s) f t =
      causalScalarVolterraOp K₁ f t + causalScalarVolterraOp K₂ f t := by
  rw [causalScalarVolterraOp_apply, causalScalarVolterraOp_apply, causalScalarVolterraOp_apply]
  have heq : (fun s ↦ (K₁ t s + K₂ t s) * f s) = fun s ↦ K₁ t s * f s + K₂ t s * f s := by
    ext s; ring
  rw [heq]
  exact intervalIntegral.integral_add h₁ h₂

/-- Additivity of `MeasureTheory.causalScalarVolterraOp` in the input function. -/
theorem causalScalarVolterraOp_add_right {K : ℝ → ℝ → ℝ} {f₁ f₂ : ℝ → ℝ} {t : ℝ}
    (h₁ : IntervalIntegrable (fun s ↦ K t s * f₁ s) volume 0 t)
    (h₂ : IntervalIntegrable (fun s ↦ K t s * f₂ s) volume 0 t) :
    causalScalarVolterraOp K (fun s ↦ f₁ s + f₂ s) t =
      causalScalarVolterraOp K f₁ t + causalScalarVolterraOp K f₂ t := by
  rw [causalScalarVolterraOp_apply, causalScalarVolterraOp_apply, causalScalarVolterraOp_apply]
  have heq : (fun s ↦ K t s * (f₁ s + f₂ s)) = fun s ↦ K t s * f₁ s + K t s * f₂ s := by
    ext s; ring
  rw [heq]
  exact intervalIntegral.integral_add h₁ h₂

/-- Nonnegativity of `MeasureTheory.causalScalarVolterraOp` at $t \ge 0$ when both kernel and
input are nonnegative on $[0, t]$. -/
theorem causalScalarVolterraOp_nonneg {K : ℝ → ℝ → ℝ} {f : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hK : ∀ s ∈ Set.Icc 0 t, 0 ≤ K t s) (hf : ∀ s ∈ Set.Icc 0 t, 0 ≤ f s) :
    0 ≤ causalScalarVolterraOp K f t := by
  rw [causalScalarVolterraOp_apply]
  exact intervalIntegral.integral_nonneg ht fun s hs ↦ mul_nonneg (hK s hs) (hf s hs)

/-- Pointwise monotonicity of `MeasureTheory.causalScalarVolterraOp` for nonnegative kernels and
signals on $[0, t]$ when $t \ge 0$. -/
theorem causalScalarVolterraOp_mono {K₁ K₂ : ℝ → ℝ → ℝ} {f₁ f₂ : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (h₁ : IntervalIntegrable (fun s ↦ K₁ t s * f₁ s) volume 0 t)
    (h₂ : IntervalIntegrable (fun s ↦ K₂ t s * f₂ s) volume 0 t)
    (hK : ∀ s ∈ Set.Icc 0 t, K₁ t s ≤ K₂ t s)
    (hK₂ : ∀ s ∈ Set.Icc 0 t, 0 ≤ K₂ t s)
    (hf : ∀ s ∈ Set.Icc 0 t, f₁ s ≤ f₂ s)
    (hf₁ : ∀ s ∈ Set.Icc 0 t, 0 ≤ f₁ s) :
    causalScalarVolterraOp K₁ f₁ t ≤ causalScalarVolterraOp K₂ f₂ t := by
  rw [causalScalarVolterraOp_apply, causalScalarVolterraOp_apply]
  exact intervalIntegral.integral_mono_on ht h₁ h₂ fun s hs ↦
    mul_le_mul (hK s hs) (hf s hs) (hf₁ s hs) (hK₂ s hs)

/-- Absolute-value domination for `MeasureTheory.causalScalarVolterraOp` at $t \ge 0$. -/
theorem abs_causalScalarVolterraOp_le (K : ℝ → ℝ → ℝ) (f : ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    |causalScalarVolterraOp K f t| ≤
      causalScalarVolterraOp (fun t s ↦ |K t s|) (fun s ↦ |f s|) t := by
  rw [causalScalarVolterraOp_apply, causalScalarVolterraOp_apply]
  have heq : (fun s ↦ |K t s| * |f s|) = fun s ↦ |K t s * f s| := by
    ext s; exact (abs_mul (K t s) (f s)).symm
  rw [heq]
  exact intervalIntegral.abs_integral_le_integral_abs ht

end ScalarVolterraAPI

section KernelCompositionAPI

/-- Left scalar homogeneity of `MeasureTheory.causalKernelComp`. -/
theorem causalKernelComp_const_mul_left (c : ℝ) (K₁ K₂ : ℝ → ℝ → ℝ) (t s : ℝ) :
    causalKernelComp (fun t u ↦ c * K₁ t u) K₂ t s = c * causalKernelComp K₁ K₂ t s := by
  rw [causalKernelComp_apply, causalKernelComp_apply]
  have heq : (fun u ↦ (c * K₁ t u) * K₂ u s) = fun u ↦ c * (K₁ t u * K₂ u s) := by
    ext u; ring
  rw [heq]
  exact intervalIntegral.integral_const_mul c (fun u ↦ K₁ t u * K₂ u s)

/-- Right scalar homogeneity of `MeasureTheory.causalKernelComp`. -/
theorem causalKernelComp_const_mul_right (c : ℝ) (K₁ K₂ : ℝ → ℝ → ℝ) (t s : ℝ) :
    causalKernelComp K₁ (fun u s ↦ c * K₂ u s) t s = c * causalKernelComp K₁ K₂ t s := by
  rw [causalKernelComp_apply, causalKernelComp_apply]
  have heq : (fun u ↦ K₁ t u * (c * K₂ u s)) = fun u ↦ c * (K₁ t u * K₂ u s) := by
    ext u; ring
  rw [heq]
  exact intervalIntegral.integral_const_mul c (fun u ↦ K₁ t u * K₂ u s)

/-- Left distributivity of `MeasureTheory.causalKernelComp`. -/
theorem causalKernelComp_add_left {K₁ K₂ K₃ : ℝ → ℝ → ℝ} {t s : ℝ}
    (h₁ : IntervalIntegrable (fun u ↦ K₁ t u * K₃ u s) volume s t)
    (h₂ : IntervalIntegrable (fun u ↦ K₂ t u * K₃ u s) volume s t) :
    causalKernelComp (fun t u ↦ K₁ t u + K₂ t u) K₃ t s =
      causalKernelComp K₁ K₃ t s + causalKernelComp K₂ K₃ t s := by
  rw [causalKernelComp_apply, causalKernelComp_apply, causalKernelComp_apply]
  have heq : (fun u ↦ (K₁ t u + K₂ t u) * K₃ u s) = fun u ↦ K₁ t u * K₃ u s + K₂ t u * K₃ u s := by
    ext u; ring
  rw [heq]
  exact intervalIntegral.integral_add h₁ h₂

/-- Right distributivity of `MeasureTheory.causalKernelComp`. -/
theorem causalKernelComp_add_right {K₁ K₂ K₃ : ℝ → ℝ → ℝ} {t s : ℝ}
    (h₁ : IntervalIntegrable (fun u ↦ K₁ t u * K₂ u s) volume s t)
    (h₂ : IntervalIntegrable (fun u ↦ K₁ t u * K₃ u s) volume s t) :
    causalKernelComp K₁ (fun u s ↦ K₂ u s + K₃ u s) t s =
      causalKernelComp K₁ K₂ t s + causalKernelComp K₁ K₃ t s := by
  rw [causalKernelComp_apply, causalKernelComp_apply, causalKernelComp_apply]
  have heq : (fun u ↦ K₁ t u * (K₂ u s + K₃ u s)) = fun u ↦ K₁ t u * K₂ u s + K₁ t u * K₃ u s := by
    ext u; ring
  rw [heq]
  exact intervalIntegral.integral_add h₁ h₂

/-- Nonnegativity of `MeasureTheory.causalKernelComp` for $s \le t$ when both kernels are
nonnegative on $[s, t]$. -/
theorem causalKernelComp_nonneg {K₁ K₂ : ℝ → ℝ → ℝ} {t s : ℝ} (hst : s ≤ t)
    (h₁ : ∀ u ∈ Set.Icc s t, 0 ≤ K₁ t u) (h₂ : ∀ u ∈ Set.Icc s t, 0 ≤ K₂ u s) :
    0 ≤ causalKernelComp K₁ K₂ t s := by
  rw [causalKernelComp_apply]
  exact intervalIntegral.integral_nonneg hst fun u hu ↦ mul_nonneg (h₁ u hu) (h₂ u hu)

/-- Absolute-value domination for `MeasureTheory.causalKernelComp` when $s \le t$. -/
theorem abs_causalKernelComp_le (K₁ K₂ : ℝ → ℝ → ℝ) {t s : ℝ} (hst : s ≤ t) :
    |causalKernelComp K₁ K₂ t s| ≤
      causalKernelComp (fun t u ↦ |K₁ t u|) (fun u s ↦ |K₂ u s|) t s := by
  rw [causalKernelComp_apply, causalKernelComp_apply]
  have heq : (fun u ↦ |K₁ t u| * |K₂ u s|) = fun u ↦ |K₁ t u * K₂ u s| := by
    ext u; exact (abs_mul (K₁ t u) (K₂ u s)).symm
  rw [heq]
  exact intervalIntegral.abs_integral_le_integral_abs hst

end KernelCompositionAPI

section ConvolutionConnection

/-- For a translation-invariant causal kernel $K(t, s) = k(t - s)$, the scalar causal Volterra
operator agrees with `MeasureTheory.realCausalConv`. -/
theorem causalScalarVolterraOp_eq_realCausalConv (k f : ℝ → ℝ) (t : ℝ) :
    causalScalarVolterraOp (fun t s ↦ k (t - s)) f t = realCausalConv k f t := by
  rw [causalScalarVolterraOp_apply, realCausalConv_apply]

/-- If $K(t, s) = k(t - s)$ for all $s \in [0, t]$ with $t \ge 0$, then the scalar causal
Volterra operator agrees with `MeasureTheory.realCausalConv` at $t$. -/
theorem causalScalarVolterraOp_eq_realCausalConv_of_eqOn {K : ℝ → ℝ → ℝ} {k f : ℝ → ℝ} {t : ℝ}
    (ht : 0 ≤ t) (hK : ∀ s ∈ Set.Icc 0 t, K t s = k (t - s)) :
    causalScalarVolterraOp K f t = realCausalConv k f t := by
  rw [causalScalarVolterraOp_apply, realCausalConv_apply]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [Set.uIcc_of_le ht] at hs
  rw [hK s hs]

/-- The causal Volterra composition of two convolution kernels $(t, u) \mapsto k_1(t - u)$ and
$(u, s) \mapsto k_2(u - s)$ reduces to `MeasureTheory.realCausalConv` evaluated at $t - s$. -/
theorem causalKernelComp_conv (k₁ k₂ : ℝ → ℝ) (t s : ℝ) :
    causalKernelComp (fun t u ↦ k₁ (t - u)) (fun u s ↦ k₂ (u - s)) t s =
      realCausalConv k₁ k₂ (t - s) := by
  rw [causalKernelComp_apply, realCausalConv_apply]
  have hsub := intervalIntegral.integral_comp_sub_right (a := s) (b := t)
    (fun v ↦ k₁ ((t - s) - v) * k₂ v) s
  have heq : (fun u ↦ k₁ (t - u) * k₂ (u - s)) = fun u ↦ k₁ ((t - s) - (u - s)) * k₂ (u - s) := by
    ext u
    rw [sub_sub_sub_cancel_right]
  rw [heq, hsub, sub_self]

end ConvolutionConnection

section Witnesses

/-- Concrete evaluation witness: integrating the constant kernel $1$ against the constant signal
$1$ on $[0, t]$ returns $t$. -/
theorem causalScalarVolterraOp_const_one (t : ℝ) :
    causalScalarVolterraOp (fun _ _ ↦ 1) (fun _ ↦ 1) t = t := by
  rw [causalScalarVolterraOp_apply]
  simp

/-- Concrete evaluation witness: the causal kernel composition of the constant kernel $1$ with
itself evaluated at $(t, s)$ equals $t - s$. -/
theorem causalKernelComp_const_one (t s : ℝ) :
    causalKernelComp (fun _ _ ↦ 1) (fun _ _ ↦ 1) t s = t - s := by
  rw [causalKernelComp_apply]
  simp

/-- Concrete Banach-space evaluation witness: applying the identity-operator Volterra
kernel anchored at $a \in \mathbb{R}$ to a constant vector $v \in E$ produces $(t - a) \cdot v$. -/
theorem volterraOp_id_const {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (a : ℝ) (v : E) (t : ℝ) :
    volterraOp (fun _ _ ↦ ContinuousLinearMap.id ℝ E) a (fun _ ↦ v) t = (t - a) • v := by
  rw [volterraOp_apply]
  simp [intervalIntegral.integral_const]

/-- Non-degeneracy witness: the causal kernel composition of the constant kernel $1$ with itself
is nonzero at $(2, 1)$. -/
theorem causalKernelComp_const_one_ne_zero :
    causalKernelComp (fun _ _ ↦ 1) (fun _ _ ↦ 1) 2 1 ≠ 0 := by
  rw [causalKernelComp_const_one]
  norm_num

end Witnesses

end MeasureTheory
