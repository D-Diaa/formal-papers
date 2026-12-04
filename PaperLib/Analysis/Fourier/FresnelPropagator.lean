/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Analysis.Fourier.L2Multiplier
public import TauCeti.Analysis.Fourier.LpSpace
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Fourier.Convolution
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Unitary Paraxial Fresnel Propagator and Pointwise Convolution Bridge

On a finite-dimensional real inner product space `E`, the paraxial Fresnel propagator with
dispersion parameter `c : ℝ` acts on `L²(E; ℂ)` as the Fourier multiplier with unimodular
quadratic-phase symbol

`fresnelSymbol c ξ = Complex.exp (-Complex.I * (c * ‖ξ‖ ^ 2 : ℝ))`.

Because `‖fresnelSymbol c ξ‖ = 1` everywhere, `Lp.fresnelMultiplierCLM c` defines a unitary linear
isometry equivalence `Lp.fresnelMultiplierLIE c : Lp ℂ 2 volume ≃ₗᵢ[ℂ] Lp ℂ 2 volume` satisfying
the semigroup laws `M_0 = id`, `M_{c₁} ∘ M_{c₂} = M_{c₁ + c₂}`, and Hilbert-space adjoint identity
`(M_c)† = M_{-c}`.

In two spatial dimensions (`E = EuclideanSpace ℝ (Fin 2)`), for `α > 0` and
`u ∈ L¹(ℝ²; ℂ) ∩ L²(ℝ²; ℂ)`, complex-Gaussian regularization `g_ε(z) = exp(-(ε - i α) ‖z‖²)` as
`ε → 0⁺` bridges the normalized pointwise Fresnel convolution operator

`((1 / (Complex.I * (Real.pi / α : ℝ)) : ℂ) * ∫ y, exp (i α ‖x - y‖²) * u y)`

to the unitary `L²` Fourier multiplier `Lp.fresnelMultiplierCLM (Real.pi ^ 2 / α) (hu2.toLp u)`
almost everywhere, establishing `L²` energy preservation for the pointwise Fresnel integral. We
also provide a concrete non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` using a 2D Gaussian.

## Main declarations

* `MeasureTheory.fresnelSymbol`, `MeasureTheory.fresnelSymbol_def`,
  `MeasureTheory.fresnelSymbol_apply`, `MeasureTheory.norm_fresnelSymbol`,
  `MeasureTheory.star_fresnelSymbol`, `MeasureTheory.star_mul_fresnelSymbol`,
  `MeasureTheory.fresnelSymbol_zero`, `MeasureTheory.fresnelSymbol_add`,
  `MeasureTheory.continuous_fresnelSymbol`, `MeasureTheory.memLp_fresnelSymbol_top`:
  unimodular quadratic-phase Fresnel symbol on finite-dimensional real inner product spaces.
* `MeasureTheory.Lp.fresnelMultiplierCLM`, `MeasureTheory.Lp.fresnelMultiplierCLM_def`,
  `MeasureTheory.Lp.fourier_fresnelMultiplierCLM`,
  `MeasureTheory.Lp.coeFn_fourier_fresnelMultiplierCLM`,
  `MeasureTheory.Lp.norm_fresnelMultiplierCLM_apply`,
  `MeasureTheory.Lp.inner_fresnelMultiplierCLM_apply`,
  `MeasureTheory.Lp.integral_norm_sq_fresnelMultiplierCLM`,
  `MeasureTheory.Lp.fresnelMultiplierCLM_zero`, `MeasureTheory.Lp.fresnelMultiplierCLM_comp`,
  `MeasureTheory.Lp.fresnelMultiplierCLM_comp_apply`,
  `MeasureTheory.Lp.adjoint_fresnelMultiplierCLM`, `MeasureTheory.Lp.fresnelMultiplierLIE`,
  `MeasureTheory.Lp.fresnelMultiplierLIE_apply`,
  `MeasureTheory.Lp.fresnelMultiplierLIE_toContinuousLinearMap`,
  `MeasureTheory.Lp.fresnelMultiplierLIE_symm`:
  unitary paraxial Fresnel multiplier on `L²(E; ℂ)` and its semigroup/adjoint laws.
* `MeasureTheory.fresnelIntegralKernel2D`, `MeasureTheory.fresnelIntegralKernel2D_def`,
  `MeasureTheory.fresnelIntegralKernel2D_apply`, `MeasureTheory.norm_fresnelIntegralKernel2D`,
  `MeasureTheory.continuous_fresnelIntegralKernel2D`, `MeasureTheory.fresnelIntegralOp2D`,
  `MeasureTheory.fresnelIntegralOp2D_def`, `MeasureTheory.fresnelIntegralOp2D_apply`,
  `MeasureTheory.integrable_fresnelIntegralKernel2D_mul`, `MeasureTheory.fresnelIntegralOp2D_add`,
  `MeasureTheory.fresnelIntegralOp2D_smul`:
  2D pointwise Fresnel integral kernel and convolution operator.
* `MeasureTheory.fresnelIntegralOp2D_ae_eq_fresnelMultiplierCLM`,
  `MeasureTheory.integral_norm_sq_fresnelIntegralOp2D`:
  pointwise-to-`L²` representation and `L²` energy preservation on `EuclideanSpace ℝ (Fin 2)`.
* `MeasureTheory.gaussian2D`, `MeasureTheory.gaussian2D_def`, `MeasureTheory.gaussian2D_apply`,
  `MeasureTheory.integrable_gaussian2D`, `MeasureTheory.memLp_gaussian2D_two`,
  `MeasureTheory.gaussian2DLp`, `MeasureTheory.norm_sq_gaussian2DLp`,
  `MeasureTheory.norm_sq_fresnelMultiplierLIE_gaussian2DLp`,
  `MeasureTheory.fresnelMultiplierLIE_gaussian2DLp_ne_zero`,
  `MeasureTheory.fresnelIntegralOp2D_gaussian2D`:
  concrete non-vacuity and closed-form propagation witnesses on `EuclideanSpace ℝ (Fin 2)`.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Real
open scoped Convolution ENNReal FourierTransform InnerProduct Topology

namespace MeasureTheory

/-! ### Quadratic-phase Fresnel symbol on finite-dimensional real inner product spaces -/

section Symbol

variable {E : Type*} [NormedAddCommGroup E]

/-- The quadratic-phase paraxial Fresnel symbol `ξ ↦ exp (-i c ‖ξ‖²)` on a normed space `E`. -/
def fresnelSymbol (c : ℝ) (ξ : E) : ℂ :=
  Complex.exp (-Complex.I * (c * ‖ξ‖ ^ 2 : ℝ))

theorem fresnelSymbol_def (c : ℝ) (ξ : E) :
    fresnelSymbol c ξ = Complex.exp (-Complex.I * (c * ‖ξ‖ ^ 2 : ℝ)) := rfl

@[simp, grind =]
theorem fresnelSymbol_apply (c : ℝ) (ξ : E) :
    fresnelSymbol c ξ = Complex.exp (-Complex.I * (c * ‖ξ‖ ^ 2 : ℝ)) := rfl

/-- The paraxial Fresnel symbol has unit modulus at every frequency. -/
theorem norm_fresnelSymbol (c : ℝ) (ξ : E) : ‖fresnelSymbol c ξ‖ = 1 := by
  rw [fresnelSymbol_apply, Complex.norm_exp]
  simp [-ofReal_mul]

/-- Complex conjugation reverses the dispersion parameter of the Fresnel symbol. -/
theorem star_fresnelSymbol (c : ℝ) (ξ : E) :
    star (fresnelSymbol c ξ) = fresnelSymbol (-c) ξ := by
  simp only [fresnelSymbol_apply, Complex.star_def, ← Complex.exp_conj, map_mul, map_neg,
    Complex.conj_I, Complex.conj_ofReal, neg_neg, ofReal_neg, mul_neg, neg_mul]

/-- The Fresnel symbol is unitary: `star (fresnelSymbol c ξ) * fresnelSymbol c ξ = 1`. -/
theorem star_mul_fresnelSymbol (c : ℝ) (ξ : E) :
    star (fresnelSymbol c ξ) * fresnelSymbol c ξ = 1 := by
  rw [star_fresnelSymbol]
  simp only [fresnelSymbol_apply, ← Complex.exp_add]
  convert Complex.exp_zero using 2
  push_cast
  ring

/-- At zero dispersion `c = 0`, the Fresnel symbol is identically `1`. -/
theorem fresnelSymbol_zero (ξ : E) : fresnelSymbol 0 ξ = 1 := by simp

/-- Pointwise multiplication law for Fresnel symbols: `m_{c₁ + c₂}(ξ) = m_{c₁}(ξ) * m_{c₂}(ξ)`. -/
theorem fresnelSymbol_add (c₁ c₂ : ℝ) (ξ : E) :
    fresnelSymbol (c₁ + c₂) ξ = fresnelSymbol c₁ ξ * fresnelSymbol c₂ ξ := by
  simp only [fresnelSymbol_apply, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- The Fresnel symbol is continuous in frequency. -/
theorem continuous_fresnelSymbol (c : ℝ) : Continuous (fresnelSymbol c : E → ℂ) := by
  unfold fresnelSymbol
  fun_prop

end Symbol

/-! ### Unitary `L²` paraxial Fresnel multiplier -/

section Propagator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The paraxial Fresnel symbol lies in `L^∞(E; ℂ)` with essential supremum bound `1`. -/
theorem memLp_fresnelSymbol_top (c : ℝ) : MemLp (fresnelSymbol c : E → ℂ) ∞ volume :=
  memLp_top_of_bound (continuous_fresnelSymbol c).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun ξ ↦ (norm_fresnelSymbol c ξ).le)

namespace Lp

/-- The unitary paraxial Fresnel multiplier on `L²(E; ℂ)` with dispersion parameter `c : ℝ`,
defined as the `L²` Fourier multiplier `u ↦ 𝓕⁻ (fresnelSymbol c • 𝓕 u)`. -/
def fresnelMultiplierCLM (c : ℝ) :
    Lp ℂ 2 (volume : Measure E) →L[ℂ] Lp ℂ 2 (volume : Measure E) :=
  MeasureTheory.Lp.fourierMultiplierCLM ℂ ((memLp_fresnelSymbol_top c).toLp (fresnelSymbol c))

theorem fresnelMultiplierCLM_def (c : ℝ) :
    fresnelMultiplierCLM (E := E) c =
      MeasureTheory.Lp.fourierMultiplierCLM ℂ
        ((memLp_fresnelSymbol_top c).toLp (fresnelSymbol c)) := rfl

/-- On the Fourier side, `Lp.fresnelMultiplierCLM c` acts as multiplication by the `L^∞` class of
`fresnelSymbol c`. -/
theorem fourier_fresnelMultiplierCLM (c : ℝ) (u : Lp ℂ 2 (volume : Measure E)) :
    𝓕 (fresnelMultiplierCLM c u) =
      ((memLp_fresnelSymbol_top (E := E) c).toLp (fresnelSymbol c) • 𝓕 u :
        Lp ℂ 2 (volume : Measure E)) :=
  Lp.fourier_fourierMultiplierCLM _ u

/-- Pointwise almost-everywhere action of `Lp.fresnelMultiplierCLM c` on the Fourier side. -/
theorem coeFn_fourier_fresnelMultiplierCLM (c : ℝ) (u : Lp ℂ 2 (volume : Measure E)) :
    ⇑(𝓕 (fresnelMultiplierCLM c u) : Lp ℂ 2 (volume : Measure E)) =ᵐ[volume]
      fun ξ ↦ fresnelSymbol c ξ * ⇑(𝓕 u : Lp ℂ 2 (volume : Measure E)) ξ := by
  rw [fourier_fresnelMultiplierCLM]
  filter_upwards [Lp.coeFn_lpSMul (r := 2)
    ((memLp_fresnelSymbol_top (E := E) c).toLp (fresnelSymbol c)) (𝓕 u),
    (memLp_fresnelSymbol_top (E := E) c).coeFn_toLp] with ξ h₁ h₂
  rw [h₁, Pi.smul_apply', h₂, smul_eq_mul]

/-- Plancherel isometry: `Lp.fresnelMultiplierCLM c` preserves the `L²` norm of every element. -/
theorem norm_fresnelMultiplierCLM_apply (c : ℝ) (u : Lp ℂ 2 (volume : Measure E)) :
    ‖fresnelMultiplierCLM c u‖ = ‖u‖ := by
  rw [← Lp.norm_fourier_eq (fresnelMultiplierCLM c u), ← Lp.norm_fourier_eq u,
    Lp.norm_def, Lp.norm_def]
  have he : eLpNorm ⇑(𝓕 (fresnelMultiplierCLM c u) : Lp ℂ 2 (volume : Measure E)) 2 volume =
      eLpNorm ⇑(𝓕 u : Lp ℂ 2 (volume : Measure E)) 2 volume := by
    refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ?_
    filter_upwards [coeFn_fourier_fresnelMultiplierCLM c u] with ξ hξ
    rw [hξ, norm_mul, norm_fresnelSymbol, one_mul]
  rw [he]

/-- The Fresnel multiplier preserves the `L²` inner product. -/
theorem inner_fresnelMultiplierCLM_apply (c : ℝ) (u v : Lp ℂ 2 (volume : Measure E)) :
    inner ℂ (fresnelMultiplierCLM c u) (fresnelMultiplierCLM c v) = inner ℂ u v := by
  rw [← Lp.inner_fourier_eq, ← Lp.inner_fourier_eq u v, MeasureTheory.L2.inner_def,
    MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_fourier_fresnelMultiplierCLM c u,
    coeFn_fourier_fresnelMultiplierCLM c v] with ξ hu hv
  rw [hu, hv, ← smul_eq_mul, ← smul_eq_mul, inner_smul_left, inner_smul_right, ← mul_assoc,
    ← Complex.star_def, star_mul_fresnelSymbol, one_mul]

/-- Integral form of `L²` norm conservation for `Lp.fresnelMultiplierCLM`. -/
theorem integral_norm_sq_fresnelMultiplierCLM (c : ℝ) (u : Lp ℂ 2 (volume : Measure E)) :
    ∫ x, ‖(fresnelMultiplierCLM c u : E → ℂ) x‖ ^ 2 = ∫ x, ‖(u : E → ℂ) x‖ ^ 2 := by
  rw [Lp.integral_norm_sq_eq_norm_sq, Lp.integral_norm_sq_eq_norm_sq,
    norm_fresnelMultiplierCLM_apply]

/-- At `c = 0`, `Lp.fresnelMultiplierCLM 0` is the identity operator on `L²(E; ℂ)`. -/
@[simp]
theorem fresnelMultiplierCLM_zero :
    fresnelMultiplierCLM (E := E) 0 =
      ContinuousLinearMap.id ℂ (Lp ℂ 2 (volume : Measure E)) := by
  rw [fresnelMultiplierCLM_def, Lp.fourierMultiplierCLM_of_ae_eq_const (c := 1) ?_, one_smul]
  filter_upwards [(memLp_fresnelSymbol_top 0).coeFn_toLp] with ξ h
  simp [h]

/-- Composition law for Fresnel multipliers: `M_{c₁} ∘ M_{c₂} = M_{c₁ + c₂}`. -/
theorem fresnelMultiplierCLM_comp (c₁ c₂ : ℝ) :
    fresnelMultiplierCLM (E := E) c₁ ∘L fresnelMultiplierCLM (E := E) c₂ =
      fresnelMultiplierCLM (E := E) (c₁ + c₂) := by
  rw [fresnelMultiplierCLM_def, fresnelMultiplierCLM_def,
    Lp.fourierMultiplierCLM_compL_fourierMultiplierCLM, fresnelMultiplierCLM_def]
  congr 1
  apply Lp.ext
  filter_upwards [(memLp_fresnelSymbol_top c₁).coeFn_toLp,
    (memLp_fresnelSymbol_top c₂).coeFn_toLp,
    (memLp_fresnelSymbol_top (c₁ + c₂)).coeFn_toLp,
    Lp.coeFn_lpSMul (r := ∞) ((memLp_fresnelSymbol_top c₁).toLp (fresnelSymbol c₁))
      ((memLp_fresnelSymbol_top c₂).toLp (fresnelSymbol c₂))] with ξ h₁ h₂ h₃ h₄
  rw [h₄, Pi.smul_apply', h₁, h₂, h₃, smul_eq_mul, fresnelSymbol_add]

/-- Pointwise application form of the composition law for Fresnel multipliers. -/
theorem fresnelMultiplierCLM_comp_apply (c₁ c₂ : ℝ) (u : Lp ℂ 2 (volume : Measure E)) :
    fresnelMultiplierCLM c₁ (fresnelMultiplierCLM c₂ u) =
      fresnelMultiplierCLM (c₁ + c₂) u := by
  rw [← ContinuousLinearMap.comp_apply, fresnelMultiplierCLM_comp]

/-- The Hilbert-space adjoint of `Lp.fresnelMultiplierCLM c` is `Lp.fresnelMultiplierCLM (-c)`. -/
theorem adjoint_fresnelMultiplierCLM (c : ℝ) :
    (fresnelMultiplierCLM (E := E) c)† = fresnelMultiplierCLM (E := E) (-c) := by
  rw [fresnelMultiplierCLM_def, Lp.adjoint_fourierMultiplierCLM, fresnelMultiplierCLM_def]
  congr 1
  apply Lp.ext
  filter_upwards [Lp.coeFn_star ((memLp_fresnelSymbol_top c).toLp (fresnelSymbol c)),
    (memLp_fresnelSymbol_top c).coeFn_toLp,
    (memLp_fresnelSymbol_top (-c)).coeFn_toLp] with ξ h₁ h₂ h₃
  rw [h₁, Pi.star_apply, h₂, h₃, star_fresnelSymbol]

/-- The unitary paraxial Fresnel propagator on `L²(E; ℂ)` as a linear isometry equivalence. -/
def fresnelMultiplierLIE (c : ℝ) :
    Lp ℂ 2 (volume : Measure E) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure E) where
  toFun := fresnelMultiplierCLM c
  invFun := fresnelMultiplierCLM (-c)
  left_inv u := by
    rw [fresnelMultiplierCLM_comp_apply, neg_add_cancel, fresnelMultiplierCLM_zero,
      ContinuousLinearMap.id_apply]
  right_inv u := by
    rw [fresnelMultiplierCLM_comp_apply, add_neg_cancel, fresnelMultiplierCLM_zero,
      ContinuousLinearMap.id_apply]
  map_add' := (fresnelMultiplierCLM c).map_add
  map_smul' := (fresnelMultiplierCLM c).map_smul
  norm_map' := norm_fresnelMultiplierCLM_apply c

@[simp]
theorem fresnelMultiplierLIE_apply (c : ℝ) (u : Lp ℂ 2 (volume : Measure E)) :
    fresnelMultiplierLIE c u = fresnelMultiplierCLM c u := rfl

theorem fresnelMultiplierLIE_toContinuousLinearMap (c : ℝ) :
    (fresnelMultiplierLIE (E := E) c :
      Lp ℂ 2 (volume : Measure E) →L[ℂ] Lp ℂ 2 (volume : Measure E)) =
      fresnelMultiplierCLM c := rfl

theorem fresnelMultiplierLIE_symm (c : ℝ) :
    (fresnelMultiplierLIE (E := E) c).symm = fresnelMultiplierLIE (-c) :=
  LinearIsometryEquiv.ext fun _ ↦ rfl

end Lp

end Propagator

/-! ### Two-dimensional pointwise Fresnel kernel and `L¹ ∩ L²` convolution bridge -/

section TwoDimFresnel

/-- The two-dimensional paraxial Fresnel integral kernel `(x, y) ↦ exp (i α ‖x - y‖²)` on
`EuclideanSpace ℝ (Fin 2)`. -/
def fresnelIntegralKernel2D (α : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  Complex.exp (Complex.I * (α * ‖x - y‖ ^ 2 : ℝ))

theorem fresnelIntegralKernel2D_def (α : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    fresnelIntegralKernel2D α x y = Complex.exp (Complex.I * (α * ‖x - y‖ ^ 2 : ℝ)) := rfl

@[simp, grind =]
theorem fresnelIntegralKernel2D_apply (α : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    fresnelIntegralKernel2D α x y = Complex.exp (Complex.I * (α * ‖x - y‖ ^ 2 : ℝ)) := rfl

/-- The 2D Fresnel integral kernel has unit modulus everywhere. -/
theorem norm_fresnelIntegralKernel2D (α : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    ‖fresnelIntegralKernel2D α x y‖ = 1 := by
  rw [fresnelIntegralKernel2D_apply, Complex.norm_exp]
  simp [-ofReal_mul]

/-- Joint continuity of the 2D Fresnel integral kernel. -/
theorem continuous_fresnelIntegralKernel2D (α : ℝ) :
    Continuous fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      fresnelIntegralKernel2D α p.1 p.2 := by
  unfold fresnelIntegralKernel2D
  fun_prop

/-- The two-dimensional pointwise paraxial Fresnel integral operator
`(P_α u)(x) = ∫ y, exp (i α ‖x - y‖²) * u y`. -/
def fresnelIntegralOp2D (α : ℝ) (u : EuclideanSpace ℝ (Fin 2) → ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  ∫ y, fresnelIntegralKernel2D α x y * u y

theorem fresnelIntegralOp2D_def (α : ℝ) (u : EuclideanSpace ℝ (Fin 2) → ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    fresnelIntegralOp2D α u x = ∫ y, fresnelIntegralKernel2D α x y * u y := rfl

@[simp, grind =]
theorem fresnelIntegralOp2D_apply (α : ℝ) (u : EuclideanSpace ℝ (Fin 2) → ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    fresnelIntegralOp2D α u x = ∫ y, fresnelIntegralKernel2D α x y * u y := rfl

/-- For every `u ∈ L¹(ℝ²; ℂ)` and `x ∈ ℝ²`, the Fresnel integrand `y ↦ K_α(x, y) u(y)` is
integrable. -/
theorem integrable_fresnelIntegralKernel2D_mul (α : ℝ)
    {u : EuclideanSpace ℝ (Fin 2) → ℂ} (hu : Integrable u)
    (x : EuclideanSpace ℝ (Fin 2)) :
    Integrable (fun y ↦ fresnelIntegralKernel2D α x y * u y) := by
  have hcont : Continuous (fun y ↦ fresnelIntegralKernel2D α x y) := by
    unfold fresnelIntegralKernel2D
    fun_prop
  refine hu.norm.mono' (hcont.aestronglyMeasurable.mul hu.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun y ↦ ?_)
  rw [norm_mul, norm_fresnelIntegralKernel2D, one_mul]

/-- Additivity of `fresnelIntegralOp2D` on integrable functions. -/
theorem fresnelIntegralOp2D_add (α : ℝ) {u v : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hu : Integrable u) (hv : Integrable v) (x : EuclideanSpace ℝ (Fin 2)) :
    fresnelIntegralOp2D α (u + v) x =
      fresnelIntegralOp2D α u x + fresnelIntegralOp2D α v x := by
  simp only [fresnelIntegralOp2D_apply, Pi.add_apply, mul_add]
  exact integral_add (integrable_fresnelIntegralKernel2D_mul α hu x)
    (integrable_fresnelIntegralKernel2D_mul α hv x)

/-- Complex scalar homogeneity of `fresnelIntegralOp2D`. -/
theorem fresnelIntegralOp2D_smul (α : ℝ) (c : ℂ) (u : EuclideanSpace ℝ (Fin 2) → ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    fresnelIntegralOp2D α (c • u) x = c * fresnelIntegralOp2D α u x := by
  simp only [fresnelIntegralOp2D_apply, Pi.smul_apply, smul_eq_mul]
  have hmul : (fun y ↦ fresnelIntegralKernel2D α x y * (c * u y)) =
      fun y ↦ c * (fresnelIntegralKernel2D α x y * u y) := by ext y; ring
  rw [hmul, integral_const_mul]

/-! #### Complex-Gaussian regularization helpers -/

private def regEps (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

private lemma regEps_pos (n : ℕ) : 0 < regEps n := by rw [regEps]; positivity

private def regParam (α ε : ℝ) : ℂ := (ε : ℂ) - Complex.I * (α : ℂ)

private lemma norm_regParam_ge {α : ℝ} (hα : 0 < α) (ε : ℝ) : α ≤ ‖regParam α ε‖ := by
  have habs : |-α| = α := by rw [abs_of_neg (neg_lt_zero.mpr hα), neg_neg]
  calc α = |-α| := habs.symm
    _ = |(regParam α ε).im| := by simp [regParam]
    _ ≤ ‖regParam α ε‖ := Complex.abs_im_le_norm _

private lemma tendsto_regParam (α : ℝ) :
    Tendsto (fun n : ℕ ↦ regParam α (regEps n)) atTop (𝓝 (-Complex.I * (α : ℂ))) := by
  have hreal : Tendsto regEps atTop (𝓝 (0 : ℝ)) :=
    tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have h0 : Tendsto (fun n : ℕ ↦ (regEps n : ℂ)) atTop (𝓝 (0 : ℂ)) :=
    (Complex.continuous_ofReal.tendsto 0).comp hreal
  simpa [regParam] using h0.sub tendsto_const_nhds

private def regGaussian2D (α ε : ℝ) (z : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  Complex.exp (-regParam α ε * (‖z‖ ^ 2 : ℝ))

private lemma norm_regGaussian2D (α ε : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    ‖regGaussian2D α ε z‖ = Real.exp (-ε * ‖z‖ ^ 2) := by
  rw [regGaussian2D, Complex.norm_exp]; congr 1; simp [regParam, -ofReal_pow]

private lemma norm_regGaussian2D_le_one (α : ℝ) {ε : ℝ} (hε : 0 < ε)
    (z : EuclideanSpace ℝ (Fin 2)) :
    ‖regGaussian2D α ε z‖ ≤ 1 := by
  rw [norm_regGaussian2D, Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hε.le) (sq_nonneg _)

private lemma integrable_regGaussian2D (α : ℝ) {ε : ℝ} (hε : 0 < ε) :
    Integrable (regGaussian2D α ε) := by
  have hb : 0 < (regParam α ε).re := by simpa [regParam] using hε
  have h := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add hb 0
    (0 : EuclideanSpace ℝ (Fin 2))
  refine h.congr (Filter.Eventually.of_forall fun z ↦ ?_)
  simp [regGaussian2D]

private lemma tendsto_regGaussian2D (α : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    Tendsto (fun n : ℕ ↦ regGaussian2D α (regEps n) (x - y)) atTop
      (𝓝 (fresnelIntegralKernel2D α x y)) := by
  have hexp : Tendsto (fun n : ℕ ↦ -regParam α (regEps n) * (‖x - y‖ ^ 2 : ℝ))
      atTop (𝓝 (Complex.I * (α * ‖x - y‖ ^ 2 : ℝ))) := by
    have hlim : -(-Complex.I * (α : ℂ)) * (‖x - y‖ ^ 2 : ℝ) =
        Complex.I * (α * ‖x - y‖ ^ 2 : ℝ) := by push_cast; ring
    rw [← hlim]
    exact (tendsto_regParam α).neg.mul_const _
  exact (Complex.continuous_exp.tendsto _).comp hexp

private lemma fourier_regGaussian2D (α : ℝ) {ε : ℝ} (hε : 0 < ε)
    (ξ : EuclideanSpace ℝ (Fin 2)) :
    𝓕 (regGaussian2D α ε) ξ =
      ((Real.pi : ℂ) / regParam α ε) *
        Complex.exp (-((Real.pi ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) / regParam α ε) := by
  have hb : 0 < (regParam α ε).re := by simpa [regParam] using hε
  have hfg := fourier_gaussian_innerProductSpace hb ξ
  simp_rw [← ofReal_pow] at hfg
  change 𝓕 (regGaussian2D α ε) ξ = _ at hfg
  rw [hfg]
  have hdim : (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) / 2 : ℂ) = 1 := by
    rw [finrank_euclideanSpace_fin]; norm_num
  rw [hdim, Complex.cpow_one]
  congr 2; push_cast; ring

private def fresnelNormFactor (α : ℝ) : ℂ := 1 / (Complex.I * (Real.pi / α : ℝ))

private def regMultiplierSymbol (α ε : ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  fresnelNormFactor α * 𝓕 (regGaussian2D α ε) ξ

private lemma norm_fresnelNormFactor_mul_pi_div {α : ℝ} (hα : 0 < α) (ε : ℝ) :
    ‖fresnelNormFactor α * ((Real.pi : ℂ) / regParam α ε)‖ ≤ 1 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have h1 : ‖fresnelNormFactor α‖ = α / Real.pi := by
    rw [fresnelNormFactor, norm_div, norm_one, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_of_nonneg (div_nonneg hpi.le hα.le), one_div_div]
  have h2 : ‖(Real.pi : ℂ) / regParam α ε‖ ≤ Real.pi / α := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hpi.le]
    exact div_le_div_of_nonneg_left hpi.le hα (norm_regParam_ge hα ε)
  rw [norm_mul, h1]
  calc (α / Real.pi) * ‖(Real.pi : ℂ) / regParam α ε‖
      ≤ (α / Real.pi) * (Real.pi / α) :=
        mul_le_mul_of_nonneg_left h2 (div_nonneg hα.le hpi.le)
    _ = 1 := by field_simp

private lemma norm_cexp_neg_div_regParam_le_one (α : ℝ) {ε : ℝ} (hε : 0 < ε)
    {r : ℝ} (hr : 0 ≤ r) :
    ‖Complex.exp (-(r : ℂ) / regParam α ε)‖ ≤ 1 := by
  rw [Complex.norm_exp, Real.exp_le_one_iff, Complex.div_re]
  simp only [regParam, neg_re, ofReal_re, neg_mul, neg_im, ofReal_im, neg_zero, sub_re,
    mul_re, I_re, I_im, zero_mul, one_mul, sub_self, sub_zero, zero_div, add_zero]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg hr hε.le))
    (Complex.normSq_nonneg _)

private lemma norm_regMultiplierSymbol_le_one {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε)
    (ξ : EuclideanSpace ℝ (Fin 2)) :
    ‖regMultiplierSymbol α ε ξ‖ ≤ 1 := by
  rw [regMultiplierSymbol, fourier_regGaussian2D α hε ξ, ← mul_assoc, norm_mul]
  calc ‖fresnelNormFactor α * ((Real.pi : ℂ) / regParam α ε)‖ *
        ‖Complex.exp (-((Real.pi ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) / regParam α ε)‖
      ≤ 1 * 1 := mul_le_mul (norm_fresnelNormFactor_mul_pi_div hα ε)
        (norm_cexp_neg_div_regParam_le_one α hε (by positivity)) (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

private lemma continuous_regMultiplierSymbol (α : ℝ) {ε : ℝ} (hε : 0 < ε) :
    Continuous (regMultiplierSymbol α ε) :=
  continuous_const.mul (integrable_regGaussian2D α hε).continuous_fourier

private lemma memLp_regMultiplierSymbol {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε) :
    MemLp (regMultiplierSymbol α ε) ∞ volume :=
  memLp_top_of_bound (continuous_regMultiplierSymbol α hε).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun ξ ↦ norm_regMultiplierSymbol_le_one hα hε ξ)

private lemma norm_toLp_regMultiplierSymbol_le_one {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε) :
    ‖(memLp_regMultiplierSymbol hα hε).toLp (regMultiplierSymbol α ε)‖ ≤ 1 := by
  refine Lp.norm_top_le_of_ae_bound zero_le_one ?_
  filter_upwards [(memLp_regMultiplierSymbol hα hε).coeFn_toLp] with ξ hξ
  rw [hξ]
  exact norm_regMultiplierSymbol_le_one hα hε ξ

private lemma tendsto_regMultiplierSymbol {α : ℝ} (hα : 0 < α)
    (ξ : EuclideanSpace ℝ (Fin 2)) :
    Tendsto (fun n : ℕ ↦ regMultiplierSymbol α (regEps n) ξ) atTop
      (𝓝 (fresnelSymbol (Real.pi ^ 2 / α) ξ)) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hαc : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
  have hlim_nz : -Complex.I * (α : ℂ) ≠ 0 := mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hαc
  have h_eq : ∀ n : ℕ, regMultiplierSymbol α (regEps n) ξ =
      (fresnelNormFactor α * ((Real.pi : ℂ) / regParam α (regEps n))) *
        Complex.exp (-((Real.pi ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) / regParam α (regEps n)) := by
    intro n; rw [regMultiplierSymbol, fourier_regGaussian2D α (regEps_pos n) ξ, mul_assoc]
  simp_rw [h_eq]
  have h1 : Tendsto
      (fun n : ℕ ↦ fresnelNormFactor α * ((Real.pi : ℂ) / regParam α (regEps n)))
      atTop (𝓝 1) := by
    have hval : fresnelNormFactor α * ((Real.pi : ℂ) / (-Complex.I * (α : ℂ))) = 1 := by
      rw [fresnelNormFactor]; push_cast; field_simp; rw [Complex.I_sq]
    rw [← hval]
    exact tendsto_const_nhds.mul (tendsto_const_nhds.div (tendsto_regParam α) hlim_nz)
  have h2 : Tendsto
      (fun n : ℕ ↦
        Complex.exp (-((Real.pi ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) / regParam α (regEps n)))
      atTop (𝓝 (fresnelSymbol (Real.pi ^ 2 / α) ξ)) := by
    have hexp_lim : -((Real.pi ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) / (-Complex.I * (α : ℂ)) =
        -Complex.I * ((Real.pi ^ 2 / α * ‖ξ‖ ^ 2 : ℝ) : ℂ) := by
      push_cast; field_simp; rw [Complex.I_sq]; ring
    rw [fresnelSymbol_apply, ← hexp_lim]
    exact (Complex.continuous_exp.tendsto _).comp
      (tendsto_const_nhds.div (tendsto_regParam α) hlim_nz)
  simpa using h1.mul h2

private def regConv (α ε : ℝ) (u : EuclideanSpace ℝ (Fin 2) → ℂ) :
    EuclideanSpace ℝ (Fin 2) → ℂ :=
  u ⋆[ContinuousLinearMap.mul ℂ ℂ] regGaussian2D α ε

private lemma regConv_apply (α ε : ℝ) (u : EuclideanSpace ℝ (Fin 2) → ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    regConv α ε u x = ∫ y, regGaussian2D α ε (x - y) * u y := by
  rw [regConv, MeasureTheory.convolution_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  simp [mul_comm]

private lemma integrable_regConv (α : ℝ) {ε : ℝ} (hε : 0 < ε)
    {u : EuclideanSpace ℝ (Fin 2) → ℂ} (hu1 : Integrable u) :
    Integrable (regConv α ε u) :=
  hu1.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) (integrable_regGaussian2D α hε)

private lemma norm_regConv_le (α : ℝ) {ε : ℝ} (hε : 0 < ε)
    {u : EuclideanSpace ℝ (Fin 2) → ℂ} (hu1 : Integrable u)
    (x : EuclideanSpace ℝ (Fin 2)) :
    ‖regConv α ε u x‖ ≤ ∫ y, ‖u y‖ := by
  rw [regConv_apply]
  refine (MeasureTheory.norm_integral_le_integral_norm _).trans
    (MeasureTheory.integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
      hu1.norm (Filter.Eventually.of_forall fun y ↦ ?_))
  dsimp only
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (norm_regGaussian2D_le_one α hε (x - y))

private lemma memLp_regConv_two (α : ℝ) {ε : ℝ} (hε : 0 < ε)
    {u : EuclideanSpace ℝ (Fin 2) → ℂ} (hu1 : Integrable u) :
    MemLp (regConv α ε u) 2 := by
  have hint : Integrable (regConv α ε u) := integrable_regConv α hε hu1
  rw [MeasureTheory.memLp_two_iff_integrable_sq_norm hint.aestronglyMeasurable]
  refine (hint.norm.const_mul (∫ y, ‖u y‖)).mono'
    (hint.aestronglyMeasurable.norm.pow 2) (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), sq, mul_comm]
  exact mul_le_mul_of_nonneg_right (norm_regConv_le α hε hu1 x) (norm_nonneg _)

private lemma scaled_regConv_toLp_eq {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε)
    {u : EuclideanSpace ℝ (Fin 2) → ℂ} (hu1 : Integrable u) (hu2 : MemLp u 2)
    (hh2 : MemLp (fun x ↦ fresnelNormFactor α * regConv α ε u x) 2) :
    hh2.toLp (fun x ↦ fresnelNormFactor α * regConv α ε u x) =
      Lp.fourierMultiplierCLM ℂ
        ((memLp_regMultiplierSymbol hα hε).toLp (regMultiplierSymbol α ε)) (hu2.toLp u) := by
  have hh1 : Integrable (fun x ↦ fresnelNormFactor α * regConv α ε u x) :=
    (integrable_regConv α hε hu1).const_mul _
  apply (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin 2)) ℂ).injective
  change 𝓕 (hh2.toLp _) = 𝓕 (Lp.fourierMultiplierCLM ℂ _ (hu2.toLp u))
  rw [Lp.fourier_fourierMultiplierCLM]
  apply Lp.ext
  filter_upwards [hh1.coeFn_fourier_toLp hh2, hu1.coeFn_fourier_toLp hu2,
    (memLp_regMultiplierSymbol hα hε).coeFn_toLp,
    Lp.coeFn_lpSMul (r := 2)
      ((memLp_regMultiplierSymbol hα hε).toLp (regMultiplierSymbol α ε))
      (𝓕 (hu2.toLp u))] with ξ hF1 hF2 hm hsmul
  rw [hF1, hsmul, Pi.smul_apply', hm, hF2, smul_eq_mul]
  have hfour_smul : 𝓕 (fun x ↦ fresnelNormFactor α * regConv α ε u x) ξ =
      fresnelNormFactor α * 𝓕 (regConv α ε u) ξ := by
    simp_rw [Real.fourier_eq, Circle.smul_def, smul_eq_mul]
    have hcomm :
        (fun x ↦ (𝐞 (-inner ℝ x ξ) : ℂ) * (fresnelNormFactor α * regConv α ε u x)) =
          fun x ↦ fresnelNormFactor α * ((𝐞 (-inner ℝ x ξ) : ℂ) * regConv α ε u x) := by
      ext x; ring
    rw [hcomm, integral_const_mul]
  rw [hfour_smul, regConv,
    Real.fourier_mul_convolution_eq hu1 (integrable_regGaussian2D α hε) ξ,
    mul_comm (𝓕 u ξ), regMultiplierSymbol, mul_assoc]

/-! #### Pointwise-to-`L²` Fresnel representation theorem -/

/-- **Pointwise-to-`L²` Fresnel representation theorem** on `EuclideanSpace ℝ (Fin 2)`:
for `α > 0` and `u ∈ L¹(ℝ²; ℂ) ∩ L²(ℝ²; ℂ)`, the normalized pointwise Fresnel convolution
operator `(1 / (i π / α)) ∫ y, exp (i α ‖x - y‖²) u(y) dy` agrees Lebesgue-almost everywhere
with the unitary `L²` Fresnel multiplier `Lp.fresnelMultiplierCLM (π² / α) (hu2.toLp u)`. -/
theorem fresnelIntegralOp2D_ae_eq_fresnelMultiplierCLM
    {α : ℝ} (hα : 0 < α) {u : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hu1 : Integrable u) (hu2 : MemLp u 2) :
    (fun x ↦ ((1 / (Complex.I * (Real.pi / α : ℝ)) : ℂ) * fresnelIntegralOp2D α u x)) =ᵐ[volume]
      (Lp.fresnelMultiplierCLM (Real.pi ^ 2 / α) (hu2.toLp u) :
        EuclideanSpace ℝ (Fin 2) → ℂ) := by
  let h : ℕ → EuclideanSpace ℝ (Fin 2) → ℂ :=
    fun n x ↦ fresnelNormFactor α * regConv α (regEps n) u x
  have hh2 : ∀ n : ℕ, MemLp (h n) 2 :=
    fun n ↦ (memLp_regConv_two α (regEps_pos n) hu1).const_mul _
  let m : ℕ → Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin 2))) :=
    fun n ↦ (memLp_regMultiplierSymbol hα (regEps_pos n)).toLp
      (regMultiplierSymbol α (regEps n))
  have hm_tendsto : ∀ᵐ ξ ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))),
      Tendsto (fun n ↦ (m n : EuclideanSpace ℝ (Fin 2) → ℂ) ξ) atTop
        (𝓝 (((memLp_fresnelSymbol_top (Real.pi ^ 2 / α)).toLp
          (fresnelSymbol (Real.pi ^ 2 / α)) :
            EuclideanSpace ℝ (Fin 2) → ℂ) ξ)) := by
    have hae_m : ∀ᵐ ξ ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))),
        ∀ n : ℕ, (m n : EuclideanSpace ℝ (Fin 2) → ℂ) ξ =
          regMultiplierSymbol α (regEps n) ξ :=
      ae_all_iff.2 fun n ↦ (memLp_regMultiplierSymbol hα (regEps_pos n)).coeFn_toLp
    filter_upwards [hae_m,
      (memLp_fresnelSymbol_top (Real.pi ^ 2 / α)).coeFn_toLp] with ξ hξm hξ0
    rw [hξ0]
    simpa only [hξm] using tendsto_regMultiplierSymbol hα ξ
  have hLp_tendsto : Tendsto (fun n ↦ (hh2 n).toLp (h n)) atTop
      (𝓝 (Lp.fresnelMultiplierCLM (Real.pi ^ 2 / α) (hu2.toLp u))) := by
    have heq : (fun n ↦ (hh2 n).toLp (h n)) =
        fun n ↦ Lp.fourierMultiplierCLM ℂ (m n) (hu2.toLp u) :=
      funext fun n ↦ scaled_regConv_toLp_eq hα (regEps_pos n) hu1 hu2 (hh2 n)
    rw [heq, Lp.fresnelMultiplierCLM_def]
    exact Lp.tendsto_fourierMultiplierCLM_apply (C := 1)
      (Filter.Eventually.of_forall fun n ↦
        norm_toLp_regMultiplierSymbol_le_one hα (regEps_pos n))
      hm_tendsto (hu2.toLp u)
  obtain ⟨ns, hns, hae_sub⟩ :=
    (tendstoInMeasure_of_tendsto_Lp hLp_tendsto).exists_seq_tendsto_ae
  have hae_coe : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))),
      ∀ n : ℕ, ((hh2 n).toLp (h n) : EuclideanSpace ℝ (Fin 2) → ℂ) x = h n x :=
    ae_all_iff.2 fun n ↦ (hh2 n).coeFn_toLp
  have hpt : ∀ x : EuclideanSpace ℝ (Fin 2),
      Tendsto (fun n ↦ h n x) atTop (𝓝 (fresnelNormFactor α * fresnelIntegralOp2D α u x)) := by
    intro x
    have hint_tendsto : Tendsto (fun n ↦ regConv α (regEps n) u x) atTop
        (𝓝 (fresnelIntegralOp2D α u x)) := by
      simp_rw [regConv_apply, fresnelIntegralOp2D_apply]
      refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun y ↦ ‖u y‖)
        (fun n ↦ ?_) hu1.norm (fun n ↦ Filter.Eventually.of_forall fun y ↦ ?_)
        (Filter.Eventually.of_forall fun y ↦ (tendsto_regGaussian2D α x y).mul_const (u y))
      · have hcont : Continuous (fun y ↦ regGaussian2D α (regEps n) (x - y)) := by
          unfold regGaussian2D; fun_prop
        exact hcont.aestronglyMeasurable.mul hu1.aestronglyMeasurable
      · rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _)
          (norm_regGaussian2D_le_one α (regEps_pos n) (x - y))
    exact tendsto_const_nhds.mul hint_tendsto
  filter_upwards [hae_sub, hae_coe] with x hxsub hxcoe
  have hlim1 : Tendsto (fun k ↦ h (ns k) x) atTop
      (𝓝 (fresnelNormFactor α * fresnelIntegralOp2D α u x)) :=
    (hpt x).comp hns.tendsto_atTop
  have hlim2 : Tendsto (fun k ↦ h (ns k) x) atTop
      (𝓝 ((Lp.fresnelMultiplierCLM (Real.pi ^ 2 / α) (hu2.toLp u) :
        EuclideanSpace ℝ (Fin 2) → ℂ) x)) := by
    simpa [Function.comp_def, hxcoe] using hxsub
  exact tendsto_nhds_unique hlim1 hlim2

/-- **`L²` energy preservation for the 2D pointwise Fresnel integral operator**: for `α > 0` and
`u ∈ L¹(ℝ²; ℂ) ∩ L²(ℝ²; ℂ)`, the normalized Fresnel integral operator preserves the `L²` norm. -/
theorem integral_norm_sq_fresnelIntegralOp2D
    {α : ℝ} (hα : 0 < α) {u : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hu1 : Integrable u) (hu2 : MemLp u 2) :
    ∫ x, ‖((1 / (Complex.I * (Real.pi / α : ℝ)) : ℂ) * fresnelIntegralOp2D α u x)‖ ^ 2 =
      ∫ x, ‖u x‖ ^ 2 := by
  have hae := fresnelIntegralOp2D_ae_eq_fresnelMultiplierCLM hα hu1 hu2
  calc ∫ x, ‖((1 / (Complex.I * (Real.pi / α : ℝ)) : ℂ) * fresnelIntegralOp2D α u x)‖ ^ 2
      = ∫ x, ‖(Lp.fresnelMultiplierCLM (Real.pi ^ 2 / α) (hu2.toLp u) :
          EuclideanSpace ℝ (Fin 2) → ℂ) x‖ ^ 2 := by
        refine integral_congr_ae ?_
        filter_upwards [hae] with x hx
        rw [hx]
    _ = ∫ x, ‖(hu2.toLp u : EuclideanSpace ℝ (Fin 2) → ℂ) x‖ ^ 2 :=
        Lp.integral_norm_sq_fresnelMultiplierCLM (Real.pi ^ 2 / α) (hu2.toLp u)
    _ = ∫ x, ‖u x‖ ^ 2 := by
        refine integral_congr_ae ?_
        filter_upwards [hu2.coeFn_toLp] with x hx
        rw [hx]

end TwoDimFresnel

/-! ### Concrete non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` -/

section Witness2D

/-- The standard isotropic 2D Gaussian `x ↦ exp (-‖x‖²)` on `EuclideanSpace ℝ (Fin 2)`. -/
def gaussian2D (x : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  Complex.exp (-(‖x‖ ^ 2 : ℝ))

theorem gaussian2D_def (x : EuclideanSpace ℝ (Fin 2)) :
    gaussian2D x = Complex.exp (-(‖x‖ ^ 2 : ℝ)) := rfl

@[simp, grind =]
theorem gaussian2D_apply (x : EuclideanSpace ℝ (Fin 2)) :
    gaussian2D x = Complex.exp (-(‖x‖ ^ 2 : ℝ)) := rfl

/-- The 2D Gaussian `gaussian2D` is integrable on `EuclideanSpace ℝ (Fin 2)`. -/
theorem integrable_gaussian2D : Integrable gaussian2D := by
  have h := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (b := (1 : ℂ)) (by norm_num) 0
    (0 : EuclideanSpace ℝ (Fin 2))
  refine h.congr (Filter.Eventually.of_forall fun x ↦ ?_)
  simp [gaussian2D]

/-- The 2D Gaussian `gaussian2D` is square-integrable on `EuclideanSpace ℝ (Fin 2)`. -/
theorem memLp_gaussian2D_two : MemLp gaussian2D 2 := by
  rw [MeasureTheory.memLp_two_iff_integrable_sq_norm
    integrable_gaussian2D.aestronglyMeasurable]
  have hint2 : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦
      Complex.exp (-(2 : ℂ) * ‖x‖ ^ 2 + (0 : ℂ) * inner ℝ (0 : EuclideanSpace ℝ (Fin 2)) x)) :=
    GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (b := (2 : ℂ)) (by norm_num) 0 0
  have hsq : (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖gaussian2D x‖ ^ 2) =
      fun x : EuclideanSpace ℝ (Fin 2) ↦
        ‖Complex.exp (-(2 : ℂ) * ‖x‖ ^ 2 +
          (0 : ℂ) * inner ℝ (0 : EuclideanSpace ℝ (Fin 2)) x)‖ := by
    ext x
    rw [gaussian2D_apply, Complex.norm_exp, Complex.norm_exp, ← Real.exp_nat_mul]
    congr 1
    simp [← ofReal_pow]
  rw [hsq]
  exact hint2.norm

/-- The `L²` class of the 2D Gaussian `gaussian2D`. -/
def gaussian2DLp : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))) :=
  memLp_gaussian2D_two.toLp gaussian2D

/-- Exact squared `L²` norm of `gaussian2DLp`: `‖gaussian2DLp‖² = π / 2`. -/
theorem norm_sq_gaussian2DLp : ‖gaussian2DLp‖ ^ 2 = Real.pi / 2 := by
  rw [gaussian2DLp, memLp_gaussian2D_two.norm_toLp_sq]
  have hsq : (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖gaussian2D x‖ ^ 2) =
      fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (-2 * ‖x‖ ^ 2) := by
    ext x
    rw [gaussian2D_apply, Complex.norm_exp, neg_re, ofReal_re, ← Real.exp_nat_mul]
    congr 1; ring
  rw [hsq, GaussianFourier.integral_rexp_neg_mul_sq_norm (b := (2 : ℝ)) (by norm_num),
    finrank_euclideanSpace_fin]
  norm_num

/-- Non-vacuity witness for `Lp.fresnelMultiplierLIE`: propagating `gaussian2DLp` preserves
its nonzero `L²` norm `‖Lp.fresnelMultiplierLIE c gaussian2DLp‖² = π / 2`. -/
theorem norm_sq_fresnelMultiplierLIE_gaussian2DLp (c : ℝ) :
    ‖Lp.fresnelMultiplierLIE c gaussian2DLp‖ ^ 2 = Real.pi / 2 := by
  rw [(Lp.fresnelMultiplierLIE c).norm_map, norm_sq_gaussian2DLp]

/-- Propagating the 2D Gaussian `gaussian2DLp` under `Lp.fresnelMultiplierLIE c` produces a
nonzero element of `L²(EuclideanSpace ℝ (Fin 2); ℂ)` for every `c : ℝ`. -/
theorem fresnelMultiplierLIE_gaussian2DLp_ne_zero (c : ℝ) :
    Lp.fresnelMultiplierLIE c gaussian2DLp ≠ 0 := by
  intro h
  have h0 : ‖Lp.fresnelMultiplierLIE c gaussian2DLp‖ ^ 2 = 0 := by simp [h]
  rw [norm_sq_fresnelMultiplierLIE_gaussian2DLp] at h0
  linarith [Real.pi_pos]

/-- Closed-form evaluation of the 2D pointwise Fresnel integral on `gaussian2D`:
`P_α(gaussian2D)(x) = (π / (1 - i α)) exp ((i α / (1 - i α)) ‖x‖²)`. -/
theorem fresnelIntegralOp2D_gaussian2D (α : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    fresnelIntegralOp2D α gaussian2D x =
      ((Real.pi : ℂ) / (1 - Complex.I * α)) *
        Complex.exp (Complex.I * α / (1 - Complex.I * α) * (‖x‖ ^ 2 : ℝ)) := by
  rw [fresnelIntegralOp2D_apply]
  have hb : 0 < (1 - Complex.I * (α : ℂ)).re := by simp
  have hne : (1 - Complex.I * (α : ℂ)) ≠ 0 := by
    intro h
    have hre : (1 - Complex.I * (α : ℂ)).re = 0 := by rw [h, Complex.zero_re]
    simp at hre
  have hint : ∀ y : EuclideanSpace ℝ (Fin 2),
      fresnelIntegralKernel2D α x y * gaussian2D y =
        Complex.exp (Complex.I * (α * ‖x‖ ^ 2 : ℝ)) *
          Complex.exp (-(1 - Complex.I * α) * ‖y‖ ^ 2 + (-2 * Complex.I * α) * inner ℝ x y) := by
    intro y
    rw [fresnelIntegralKernel2D_apply, gaussian2D_apply, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    have hnorm : ‖x - y‖ ^ 2 = ‖x‖ ^ 2 - 2 * inner ℝ x y + ‖y‖ ^ 2 := norm_sub_sq_real x y
    rw [hnorm]; push_cast; ring
  simp_rw [hint, integral_const_mul,
    GaussianFourier.integral_cexp_neg_mul_sq_norm_add hb (-2 * Complex.I * α) x]
  have hdim : (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) / 2 : ℂ) = 1 := by
    rw [finrank_euclideanSpace_fin]; norm_num
  rw [hdim, Complex.cpow_one, ← mul_assoc, mul_comm (Complex.exp (Complex.I * (α * ‖x‖ ^ 2 : ℝ))),
    mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  field_simp [hne]
  ring

end Witness2D

end MeasureTheory
