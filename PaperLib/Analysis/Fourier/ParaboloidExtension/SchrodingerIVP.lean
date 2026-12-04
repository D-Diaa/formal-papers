/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Fourier.ParaboloidExtension.Scaling
public import Mathlib.Analysis.Distribution.FourierMultiplier
public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.Analysis.Distribution.TemperateGrowth
import TauCeti.Analysis.Distribution.TemperedDistribution.Deriv
import TauCeti.Analysis.Distribution.TemperedDistribution.FourierMultiplier
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Distribution.TemperedDistribution.SmulLeft

/-!
# Paraboloid Pushforward and the Tempered-Distributional Schrödinger IVP

On a finite-dimensional real inner product space `E` and complex normed space `F`, we formalize the
paraboloid embedding `Φ(ξ) = (2π ‖ξ‖², ξ)` into Euclidean spacetime `WithLp 2 (ℝ × E)` and the
associated tempered-distributional solution theory for the free Schrödinger initial value problem
`(i ∂_t - Δ_x) u = 0`, `u(0, ·) = f`.

In Mathlib's Fourier normalization `𝓕 φ(ζ) = ∫ e^{-2πi ⟪z, ζ⟫} φ(z) dz`:
* the time derivative `∂_{e₀}` (`e₀ = (1, 0)`) acts on `𝓕⁻ g` by multiplying `g` by `2πi τ`, so
  `i ∂_t` has symbol `-2π τ`;
* the spatial Laplacian `Δ_x = ∑ᵢ ∂_{(0, bᵢ)}²` acts on `𝓕⁻ g` by multiplying `g` by
  `-4π² ‖ξ‖²`, so `-Δ_x` has symbol `+4π² ‖ξ‖²`.

Hence `i ∂_t - Δ_x` has Fourier symbol `σ(τ, ξ) = -2π τ + 4π² ‖ξ‖²`, which vanishes identically on
the paraboloid `Φ(ξ) = (2π ‖ξ‖², ξ)`. Pushing forward `𝓕 f` along `Φ` via
`Φ_* g (ψ) := g (ψ ∘ Φ)` and taking the spacetime inverse Fourier transform gives
`u_f = 𝓕⁻¹ (Φ_* (𝓕 f))`, solving `(i ∂_t - Δ_x) u_f = 0` for every tempered distribution
`f ∈ 𝓢'(E, F)`.

## Main declarations

* `MeasureTheory.paraboloidEmbed`: the paraboloid parameterization `ξ ↦ (2π ‖ξ‖², ξ)` in
  `WithLp 2 (ℝ × E)`.
* `SchwartzMap.paraboloidPullbackCLM`: Schwartz pullback
  `ψ ↦ ψ ∘ MeasureTheory.paraboloidEmbed E`.
* `TemperedDistribution.paraboloidPushforward`: pushforward
  `Φ_* : 𝓢'(E, F) →L[ℂ] 𝓢'(WithLp 2 (ℝ × E), F)`.
* `TemperedDistribution.schrodingerSymbol`: the symbol `(τ, ξ) ↦ -2π τ + 4π² ‖ξ‖²`.
* `TemperedDistribution.spatialLaplacian`: the spatial Laplacian `Δ_x` on `𝓢'(WithLp 2 (ℝ × E), F)`.
* `TemperedDistribution.schrodingerOp`: the Schrödinger operator `i ∂_t - Δ_x`.
* `TemperedDistribution.paraboloidSchrodingerSolution`: the propagator `u_f = 𝓕⁻ (Φ_* (𝓕 f))`.
* `TemperedDistribution.schrodingerOp_paraboloidSchrodingerSolution`: `(i ∂_t - Δ_x) u_f = 0`.
* `TemperedDistribution.fourierInv_paraboloidPushforward_lp_apply`: pairing of `𝓕⁻ (Φ_* g)` for
  `g ∈ L¹(E, ℂ)` with Schwartz test functions via `MeasureTheory.paraboloidExt`.
* `TemperedDistribution.paraboloidExt_fourier_represents_and_initial`,
  `TemperedDistribution.paraboloidExt_fourier_zero_time`: continuous oscillatory representation
  and exact initial condition `MeasureTheory.paraboloidExt (𝓕 f) (0, x) = f x` for `f ∈ 𝓢(E, ℂ)`.
* `TemperedDistribution.freeSchrodingerTimeSlice`: the spatial propagator `exp(4π² i t ‖·‖²)` on
  `𝓢'(E, F)`, satisfying `freeSchrodingerTimeSlice E F 0 = id` and the group law
  `freeSchrodingerTimeSlice E F (s + t) = freeSchrodingerTimeSlice E F s ∘L
  freeSchrodingerTimeSlice E F t`.
* `TemperedDistribution.spacetimeTimeShiftCLM`,
  `TemperedDistribution.spacetimeTimeShiftCLM_paraboloidSchrodingerSolution`,
  `TemperedDistribution.freeSchrodingerTimeSlice_schwartz_apply`: distributional time-translation
  intertwining `T_t u_f = u_{S(t) f}` for all `f ∈ 𝓢'(E, F)` and spatial oscillatory representation
  of `S(t) f` by `x ↦ paraboloidExt (𝓕 f) (t, x)` for `f ∈ 𝓢(E, ℂ)`.
* `TemperedDistribution.exists_nonzero_paraboloidSchrodingerSolution`: non-vacuity witness on any
  finite-dimensional real inner product space.
-/

@[expose] public section

noncomputable section

open MeasureTheory Complex Real SchwartzMap
open scoped FourierTransform LineDeriv RealInnerProductSpace Topology ContDiff

namespace MeasureTheory

section ParaboloidEmbed

/-- **Paraboloid parameterization** `Φ(ξ) = (2π ‖ξ‖², ξ)` into Euclidean spacetime
`WithLp 2 (ℝ × E)`. -/
def paraboloidEmbed (E : Type*) [NormedAddCommGroup E] (ξ : E) : WithLp 2 (ℝ × E) :=
  WithLp.toLp 2 (2 * π * ‖ξ‖ ^ 2, ξ)

@[simp, grind =]
theorem paraboloidEmbed_fst (E : Type*) [NormedAddCommGroup E] (ξ : E) :
    (paraboloidEmbed E ξ).fst = 2 * π * ‖ξ‖ ^ 2 :=
  rfl

@[simp, grind =]
theorem paraboloidEmbed_snd (E : Type*) [NormedAddCommGroup E] (ξ : E) :
    (paraboloidEmbed E ξ).snd = ξ :=
  rfl

theorem paraboloidEmbed_def (E : Type*) [NormedAddCommGroup E] (ξ : E) :
    paraboloidEmbed E ξ = WithLp.toLp 2 (2 * π * ‖ξ‖ ^ 2, ξ) :=
  rfl

/-- Polynomial lower bound on `paraboloidEmbed E`: `‖ξ‖ ≤ 1 * (1 + ‖paraboloidEmbed E ξ‖) ^ 1`. -/
theorem norm_le_one_add_norm_paraboloidEmbed {E : Type*} [NormedAddCommGroup E] (ξ : E) :
    ‖ξ‖ ≤ 1 * (1 + ‖paraboloidEmbed E ξ‖) ^ 1 := by
  have h : ‖ξ‖ ≤ ‖paraboloidEmbed E ξ‖ := by
    simpa [paraboloidEmbed_snd] using WithLp.norm_snd_le (x := paraboloidEmbed E ξ)
  linarith

section InnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The paraboloid parameterization `ξ ↦ (2π ‖ξ‖², ξ)` has temperate growth. -/
@[fun_prop]
theorem hasTemperateGrowth_paraboloidEmbed : (paraboloidEmbed E).HasTemperateGrowth := by
  have hfst : (fun ξ : E ↦ 2 * π * ‖ξ‖ ^ 2).HasTemperateGrowth :=
    (Function.HasTemperateGrowth.const (2 * π)).mul (Function.hasTemperateGrowth_norm_sq E)
  have h1 : (fun ξ : E ↦ (2 * π * ‖ξ‖ ^ 2, ξ)).HasTemperateGrowth := by
    have hsum :
        (fun ξ : E ↦
          ContinuousLinearMap.inl ℝ ℝ E (2 * π * ‖ξ‖ ^ 2) +
            ContinuousLinearMap.inr ℝ ℝ E ξ).HasTemperateGrowth :=
      ((ContinuousLinearMap.inl ℝ ℝ E).hasTemperateGrowth.comp hfst).add
        ((ContinuousLinearMap.inr ℝ ℝ E).hasTemperateGrowth.comp Function.HasTemperateGrowth.id)
    simpa [ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply] using hsum
  let heq := (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.toContinuousLinearMap
  convert heq.hasTemperateGrowth.comp h1 using 1
  ext ξ
  simp [paraboloidEmbed_def, heq]

/-- Spacetime inner product against the paraboloid:
`⟪paraboloidEmbed E ξ, p⟫_ℝ = 2π ‖ξ‖² p.fst + ⟪ξ, p.snd⟫_ℝ`. -/
@[grind =]
theorem inner_paraboloidEmbed_left (ξ : E) (p : WithLp 2 (ℝ × E)) :
    inner ℝ (paraboloidEmbed E ξ) p = 2 * π * ‖ξ‖ ^ 2 * p.fst + inner ℝ ξ p.snd := by
  rw [WithLp.prod_inner_apply]
  simp [paraboloidEmbed_fst, paraboloidEmbed_snd, RCLike.inner_apply, mul_comm]

/-- Spacetime inner product against the paraboloid on the right:
`⟪p, paraboloidEmbed E ξ⟫_ℝ = 2π ‖ξ‖² p.fst + ⟪p.snd, ξ⟫_ℝ`. -/
@[grind =]
theorem inner_paraboloidEmbed_right (p : WithLp 2 (ℝ × E)) (ξ : E) :
    inner ℝ p (paraboloidEmbed E ξ) = 2 * π * ‖ξ‖ ^ 2 * p.fst + inner ℝ p.snd ξ := by
  rw [real_inner_comm, inner_paraboloidEmbed_left, real_inner_comm]

/-- Spacetime inner product against `paraboloidEmbed E ξ` equals `MeasureTheory.paraboloidPhase`:
`⟪paraboloidEmbed E ξ, p⟫_ℝ = paraboloidPhase ξ p`. -/
theorem inner_paraboloidEmbed_eq_paraboloidPhase (ξ : E) (p : WithLp 2 (ℝ × E)) :
    inner ℝ (paraboloidEmbed E ξ) p = paraboloidPhase ξ p := by
  rw [inner_paraboloidEmbed_left, paraboloidPhase_def]

end InnerProduct

end ParaboloidEmbed

end MeasureTheory

namespace SchwartzMap

section ParaboloidPullback

variable (E F : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- **Schwartz pullback along the paraboloid** `ψ ↦ ψ ∘ Φ`, where `Φ(ξ) = (2π ‖ξ‖², ξ)`. -/
def paraboloidPullbackCLM : 𝓢(WithLp 2 (ℝ × E), F) →L[ℂ] 𝓢(E, F) :=
  SchwartzMap.compCLM ℂ hasTemperateGrowth_paraboloidEmbed
    ⟨1, 1, norm_le_one_add_norm_paraboloidEmbed⟩

variable {E F}

theorem paraboloidPullbackCLM_def :
    paraboloidPullbackCLM E F =
      SchwartzMap.compCLM ℂ (F := F) hasTemperateGrowth_paraboloidEmbed
        ⟨1, 1, norm_le_one_add_norm_paraboloidEmbed⟩ :=
  rfl

@[simp, grind =]
theorem paraboloidPullbackCLM_apply (ψ : 𝓢(WithLp 2 (ℝ × E), F)) (ξ : E) :
    paraboloidPullbackCLM E F ψ ξ = ψ (paraboloidEmbed E ξ) :=
  rfl

end ParaboloidPullback

end SchwartzMap

namespace TemperedDistribution

section Pushforward

variable (E F : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- **Paraboloid pushforward of tempered distributions**
`Φ_* : 𝓢'(E, F) →L[ℂ] 𝓢'(WithLp 2 (ℝ × E), F)` defined by duality `(Φ_* g) ψ = g (ψ ∘ Φ)`. -/
def paraboloidPushforward : 𝓢'(E, F) →L[ℂ] 𝓢'(WithLp 2 (ℝ × E), F) :=
  PointwiseConvergenceCLM.precomp F (SchwartzMap.paraboloidPullbackCLM E ℂ)

theorem paraboloidPushforward_def :
    paraboloidPushforward E F =
      PointwiseConvergenceCLM.precomp F (SchwartzMap.paraboloidPullbackCLM E ℂ) :=
  rfl

@[simp, grind =]
theorem paraboloidPushforward_apply (g : 𝓢'(E, F)) (ψ : 𝓢(WithLp 2 (ℝ × E), ℂ)) :
    paraboloidPushforward E F g ψ = g (SchwartzMap.paraboloidPullbackCLM E ℂ ψ) :=
  rfl

end Pushforward

section SchrodingerSymbol

variable (E : Type*) [NormedAddCommGroup E]

/-- **Schrödinger Fourier symbol** `σ(τ, ξ) = -2π τ + 4π² ‖ξ‖²` on `WithLp 2 (ℝ × E)`. -/
def schrodingerSymbol (p : WithLp 2 (ℝ × E)) : ℂ :=
  ((-2 * π * p.fst + 4 * π ^ 2 * ‖p.snd‖ ^ 2 : ℝ) : ℂ)

theorem schrodingerSymbol_def (p : WithLp 2 (ℝ × E)) :
    schrodingerSymbol E p = ((-2 * π * p.fst + 4 * π ^ 2 * ‖p.snd‖ ^ 2 : ℝ) : ℂ) :=
  rfl

@[simp, grind =]
theorem schrodingerSymbol_apply (τ : ℝ) (ξ : E) :
    schrodingerSymbol E (WithLp.toLp 2 (τ, ξ)) =
      ((-2 * π * τ + 4 * π ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) :=
  rfl

/-- The Schrödinger symbol vanishes identically along the paraboloid `Φ(ξ) = (2π ‖ξ‖², ξ)`. -/
@[simp, grind =]
theorem schrodingerSymbol_paraboloidEmbed (ξ : E) :
    schrodingerSymbol E (paraboloidEmbed E ξ) = 0 := by
  rw [schrodingerSymbol_def, paraboloidEmbed_fst, paraboloidEmbed_snd]
  push_cast
  ring

section Temperate

variable {E} [InnerProductSpace ℝ E]

/-- The Schrödinger symbol `σ(τ, ξ) = -2π τ + 4π² ‖ξ‖²` has temperate growth. -/
@[fun_prop]
theorem hasTemperateGrowth_schrodingerSymbol : (schrodingerSymbol E).HasTemperateGrowth := by
  have hfst : (fun p : WithLp 2 (ℝ × E) ↦ p.fst).HasTemperateGrowth :=
    (WithLp.fstL 2 ℝ ℝ E).hasTemperateGrowth
  have hsnd : (fun p : WithLp 2 (ℝ × E) ↦ ‖p.snd‖ ^ 2).HasTemperateGrowth :=
    (Function.hasTemperateGrowth_norm_sq E).comp (WithLp.sndL 2 ℝ ℝ E).hasTemperateGrowth
  have hreal :
      (fun p : WithLp 2 (ℝ × E) ↦ -2 * π * p.fst + 4 * π ^ 2 * ‖p.snd‖ ^ 2).HasTemperateGrowth :=
    ((Function.HasTemperateGrowth.const (-2 * π)).mul hfst).add
      ((Function.HasTemperateGrowth.const (4 * π ^ 2)).mul hsnd)
  exact Complex.hasTemperateGrowth_ofReal.comp hreal

/-- **Annihilation on the paraboloid**: multiplying `Φ_* g` by `schrodingerSymbol` gives `0`
(`σ · Φ_* g = 0`). -/
theorem smulLeftCLM_schrodingerSymbol_paraboloidPushforward {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℂ F] (g : 𝓢'(E, F)) :
    smulLeftCLM F (schrodingerSymbol E) (paraboloidPushforward E F g) = 0 := by
  ext ψ
  have hzero : SchwartzMap.paraboloidPullbackCLM E ℂ
      (SchwartzMap.smulLeftCLM ℂ (schrodingerSymbol E) ψ) = 0 := by
    ext ξ
    simp [SchwartzMap.smulLeftCLM_apply_apply hasTemperateGrowth_schrodingerSymbol]
  simp [paraboloidPushforward_apply, hzero]

end Temperate

end SchrodingerSymbol

section SchrodingerOp

variable (E F : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- **Spatial Laplacian** `Δ_x` on spacetime tempered distributions `𝓢'(WithLp 2 (ℝ × E), F)`,
defined by summing second spatial directional derivatives along the standard orthonormal basis. -/
def spatialLaplacian :
    𝓢'(WithLp 2 (ℝ × E), F) →L[ℂ] 𝓢'(WithLp 2 (ℝ × E), F) :=
  ∑ i : Fin (Module.finrank ℝ E),
    (LineDeriv.lineDerivOpCLM ℂ 𝓢'(WithLp 2 (ℝ × E), F)
      (WithLp.toLp 2 ((0 : ℝ), stdOrthonormalBasis ℝ E i))) ∘L
    (LineDeriv.lineDerivOpCLM ℂ 𝓢'(WithLp 2 (ℝ × E), F)
      (WithLp.toLp 2 ((0 : ℝ), stdOrthonormalBasis ℝ E i)))

/-- **Free Schrödinger differential operator** `i ∂_t - Δ_x` on `𝓢'(WithLp 2 (ℝ × E), F)`. -/
def schrodingerOp :
    𝓢'(WithLp 2 (ℝ × E), F) →L[ℂ] 𝓢'(WithLp 2 (ℝ × E), F) :=
  Complex.I • LineDeriv.lineDerivOpCLM ℂ 𝓢'(WithLp 2 (ℝ × E), F)
    (WithLp.toLp 2 ((1 : ℝ), (0 : E))) - spatialLaplacian E F

variable {E F}

theorem spatialLaplacian_def :
    spatialLaplacian E F =
      ∑ i : Fin (Module.finrank ℝ E),
        (LineDeriv.lineDerivOpCLM ℂ 𝓢'(WithLp 2 (ℝ × E), F)
          (WithLp.toLp 2 ((0 : ℝ), stdOrthonormalBasis ℝ E i))) ∘L
        (LineDeriv.lineDerivOpCLM ℂ 𝓢'(WithLp 2 (ℝ × E), F)
          (WithLp.toLp 2 ((0 : ℝ), stdOrthonormalBasis ℝ E i))) :=
  rfl

theorem schrodingerOp_def :
    schrodingerOp E F =
      Complex.I • LineDeriv.lineDerivOpCLM ℂ 𝓢'(WithLp 2 (ℝ × E), F)
        (WithLp.toLp 2 ((1 : ℝ), (0 : E))) - spatialLaplacian E F :=
  rfl

theorem spatialLaplacian_apply (u : 𝓢'(WithLp 2 (ℝ × E), F)) :
    spatialLaplacian E F u =
      ∑ i : Fin (Module.finrank ℝ E),
        ∂_{WithLp.toLp 2 ((0 : ℝ), stdOrthonormalBasis ℝ E i)}
          (∂_{WithLp.toLp 2 ((0 : ℝ), stdOrthonormalBasis ℝ E i)} u) := by
  simp [spatialLaplacian]

theorem schrodingerOp_apply (u : 𝓢'(WithLp 2 (ℝ × E), F)) :
    schrodingerOp E F u =
      Complex.I • ∂_{WithLp.toLp 2 ((1 : ℝ), (0 : E))} u - spatialLaplacian E F u :=
  rfl

private theorem lineDerivOp_spatial_twice_fourierInv [MeasurableSpace E] [BorelSpace E]
    (v : E) (g : 𝓢'(WithLp 2 (ℝ × E), F)) :
    ∂_{WithLp.toLp 2 ((0 : ℝ), v)} (∂_{WithLp.toLp 2 ((0 : ℝ), v)} (𝓕⁻ g)) =
      FourierTransform.fourierInv ((-(4 * π ^ 2) : ℂ) •
        smulLeftCLM F (fun p : WithLp 2 (ℝ × E) ↦ ((inner ℝ p.snd v ^ 2 : ℝ) : ℂ)) g) := by
  have hinner : (fun p : WithLp 2 (ℝ × E) ↦ ((inner ℝ p (WithLp.toLp 2 ((0 : ℝ), v)) : ℝ) : ℂ)) =
      fun p : WithLp 2 (ℝ × E) ↦ ((inner ℝ p.snd v : ℝ) : ℂ) := by
    ext p
    simp [WithLp.prod_inner_apply]
  have ht2 : (fun p : WithLp 2 (ℝ × E) ↦ ((inner ℝ p.snd v : ℝ) : ℂ)).HasTemperateGrowth :=
    Complex.hasTemperateGrowth_ofReal.comp
      ((Function.hasTemperateGrowth_inner_left v).comp (WithLp.sndL 2 ℝ ℝ E).hasTemperateGrowth)
  rw [lineDerivOp_fourierInv_eq, hinner, FourierTransform.fourierInv_smul,
    LineDeriv.lineDerivOp_smul, lineDerivOp_fourierInv_eq, hinner,
    ← FourierTransform.fourierInv_smul, smul_smul,
    smulLeftCLM_smulLeftCLM_apply ht2 ht2]
  have hmul : (fun p : WithLp 2 (ℝ × E) ↦ ((inner ℝ p.snd v : ℝ) : ℂ)) *
      (fun p : WithLp 2 (ℝ × E) ↦ ((inner ℝ p.snd v : ℝ) : ℂ)) =
      fun p : WithLp 2 (ℝ × E) ↦ ((inner ℝ p.snd v ^ 2 : ℝ) : ℂ) := by
    ext p
    simp [sq]
  have hc : (2 * π * Complex.I) * (2 * π * Complex.I) = -(4 * π ^ 2 : ℂ) := by
    linear_combination (4 * (π : ℂ) ^ 2) * Complex.I_sq
  rw [hmul, hc]

private theorem sum_lineDerivOp_spatial_twice_eq [MeasurableSpace E] [BorelSpace E]
    {κ : Type*} [Fintype κ] (c : OrthonormalBasis κ ℝ E) (u : 𝓢'(WithLp 2 (ℝ × E), F)) :
    ∑ i, ∂_{WithLp.toLp 2 ((0 : ℝ), c i)} (∂_{WithLp.toLp 2 ((0 : ℝ), c i)} u) =
      FourierTransform.fourierInv ((-(4 * π ^ 2) : ℂ) •
        smulLeftCLM F (fun p : WithLp 2 (ℝ × E) ↦ ((‖p.snd‖ ^ 2 : ℝ) : ℂ))
          (FourierTransform.fourier u)) := by
  have hu : u = 𝓕⁻ (𝓕 u : 𝓢'(WithLp 2 (ℝ × E), F)) :=
    (FourierTransform.fourierInv_fourier_eq u).symm
  have hterms : ∑ i, ∂_{WithLp.toLp 2 ((0 : ℝ), c i)} (∂_{WithLp.toLp 2 ((0 : ℝ), c i)} u) =
      ∑ i, FourierTransform.fourierInv ((-(4 * π ^ 2) : ℂ) •
        smulLeftCLM F (fun p : WithLp 2 (ℝ × E) ↦ ((inner ℝ p.snd (c i) ^ 2 : ℝ) : ℂ))
          (FourierTransform.fourier u)) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    conv_lhs => rw [hu, lineDerivOp_spatial_twice_fourierInv]
  rw [hterms, ← FourierTransform.fourierInv_sum, ← Finset.smul_sum]
  have htc : ∀ i ∈ (Finset.univ : Finset κ),
      (fun p : WithLp 2 (ℝ × E) ↦ ((inner ℝ p.snd (c i) ^ 2 : ℝ) : ℂ)).HasTemperateGrowth := by
    intro i _
    have ht1 : (fun p : WithLp 2 (ℝ × E) ↦ inner ℝ p.snd (c i)).HasTemperateGrowth :=
      (Function.hasTemperateGrowth_inner_left (c i)).comp
        (WithLp.sndL 2 ℝ ℝ E).hasTemperateGrowth
    exact Complex.hasTemperateGrowth_ofReal.comp (ht1.pow 2)
  have hsum_eq : (fun p : WithLp 2 (ℝ × E) ↦ ((‖p.snd‖ ^ 2 : ℝ) : ℂ)) =
      fun p : WithLp 2 (ℝ × E) ↦
        ∑ i : κ, ((inner ℝ p.snd (c i) ^ 2 : ℝ) : ℂ) := by
    ext p
    rw [← Complex.ofReal_sum, c.sum_sq_inner_left p.snd]
  rw [hsum_eq, smulLeftCLM_sum htc, sum_apply]

/-- Basis independence of the spatial Laplacian on `𝓢'(WithLp 2 (ℝ × E), F)`: for every finite
orthonormal basis `b` of `E`, `spatialLaplacian E F u = ∑ i, ∂_{(0, b i)} ∂_{(0, b i)} u`. -/
theorem spatialLaplacian_eq_sum [MeasurableSpace E] [BorelSpace E] {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) (u : 𝓢'(WithLp 2 (ℝ × E), F)) :
    spatialLaplacian E F u =
      ∑ i, ∂_{WithLp.toLp 2 ((0 : ℝ), b i)} (∂_{WithLp.toLp 2 ((0 : ℝ), b i)} u) := by
  rw [spatialLaplacian_apply, sum_lineDerivOp_spatial_twice_eq (stdOrthonormalBasis ℝ E),
    sum_lineDerivOp_spatial_twice_eq b]

/-- **Symbol of the spacetime Schrödinger operator** on `u = 𝓕⁻ g`:
`(i ∂_t - Δ_x) (𝓕⁻ g) = 𝓕⁻ (σ · g)` where `σ = schrodingerSymbol E`. -/
theorem schrodingerOp_fourierInv [MeasurableSpace E] [BorelSpace E]
    (g : 𝓢'(WithLp 2 (ℝ × E), F)) :
    schrodingerOp E F (𝓕⁻ g) = 𝓕⁻ (smulLeftCLM F (schrodingerSymbol E) g) := by
  have htime : Complex.I • ∂_{WithLp.toLp 2 ((1 : ℝ), (0 : E))} (𝓕⁻ g) =
      𝓕⁻ (smulLeftCLM F (fun p : WithLp 2 (ℝ × E) ↦ ((-2 * π * p.fst : ℝ) : ℂ)) g) := by
    have hinner :
        (fun p : WithLp 2 (ℝ × E) ↦ ((inner ℝ p (WithLp.toLp 2 ((1 : ℝ), (0 : E))) : ℝ) : ℂ)) =
          fun p : WithLp 2 (ℝ × E) ↦ (p.fst : ℂ) := by
      ext p
      simp [WithLp.prod_inner_apply]
    have hfstC : (fun p : WithLp 2 (ℝ × E) ↦ (p.fst : ℂ)).HasTemperateGrowth :=
      Complex.hasTemperateGrowth_ofReal.comp (WithLp.fstL 2 ℝ ℝ E).hasTemperateGrowth
    have hfun : (Complex.I * (2 * π * Complex.I)) • (fun p : WithLp 2 (ℝ × E) ↦ (p.fst : ℂ)) =
        fun p : WithLp 2 (ℝ × E) ↦ ((-2 * π * p.fst : ℝ) : ℂ) := by
      ext p
      simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_neg,
        Complex.ofReal_ofNat]
      linear_combination (2 * (π : ℂ) * p.fst) * Complex.I_sq
    rw [lineDerivOp_fourierInv_eq, hinner, ← FourierTransform.fourierInv_smul, smul_smul,
      ← smul_apply, ← smulLeftCLM_smul hfstC, hfun]
  have hspace : spatialLaplacian E F (𝓕⁻ g) =
      𝓕⁻ (smulLeftCLM F (fun p : WithLp 2 (ℝ × E) ↦ ((-4 * π ^ 2 * ‖p.snd‖ ^ 2 : ℝ) : ℂ)) g) := by
    have hsnd : (fun p : WithLp 2 (ℝ × E) ↦ ‖p.snd‖ ^ 2).HasTemperateGrowth :=
      (Function.hasTemperateGrowth_norm_sq E).comp (WithLp.sndL 2 ℝ ℝ E).hasTemperateGrowth
    have hsndC : (fun p : WithLp 2 (ℝ × E) ↦ ((‖p.snd‖ ^ 2 : ℝ) : ℂ)).HasTemperateGrowth :=
      Complex.hasTemperateGrowth_ofReal.comp hsnd
    have hfun : (-(4 * π ^ 2) : ℂ) • (fun p : WithLp 2 (ℝ × E) ↦ ((‖p.snd‖ ^ 2 : ℝ) : ℂ)) =
        fun p : WithLp 2 (ℝ × E) ↦ ((-4 * π ^ 2 * ‖p.snd‖ ^ 2 : ℝ) : ℂ) := by
      ext p
      simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_neg,
        Complex.ofReal_pow, Complex.ofReal_ofNat]
      ring
    rw [spatialLaplacian_apply, sum_lineDerivOp_spatial_twice_eq (stdOrthonormalBasis ℝ E),
      FourierTransform.fourier_fourierInv_eq, ← smul_apply, ← smulLeftCLM_smul hsndC, hfun]
  have h1 : (fun p : WithLp 2 (ℝ × E) ↦ ((-2 * π * p.fst : ℝ) : ℂ)).HasTemperateGrowth :=
    Complex.hasTemperateGrowth_ofReal.comp
      ((Function.HasTemperateGrowth.const (-2 * π)).mul (WithLp.fstL 2 ℝ ℝ E).hasTemperateGrowth)
  have h2 : (fun p : WithLp 2 (ℝ × E) ↦ ((-4 * π ^ 2 * ‖p.snd‖ ^ 2 : ℝ) : ℂ)).HasTemperateGrowth :=
    Complex.hasTemperateGrowth_ofReal.comp
      ((Function.HasTemperateGrowth.const (-4 * π ^ 2)).mul
        ((Function.hasTemperateGrowth_norm_sq E).comp (WithLp.sndL 2 ℝ ℝ E).hasTemperateGrowth))
  have hsub : schrodingerSymbol E =
      (fun p : WithLp 2 (ℝ × E) ↦ ((-2 * π * p.fst : ℝ) : ℂ)) -
        fun p : WithLp 2 (ℝ × E) ↦ ((-4 * π ^ 2 * ‖p.snd‖ ^ 2 : ℝ) : ℂ) := by
    ext p
    simp only [schrodingerSymbol_def, Pi.sub_apply, Complex.ofReal_add, Complex.ofReal_mul,
      Complex.ofReal_neg, Complex.ofReal_pow, Complex.ofReal_ofNat]
    ring
  rw [schrodingerOp_apply, htime, hspace, sub_eq_add_neg,
    ← neg_one_smul ℂ (𝓕⁻ _ : 𝓢'(WithLp 2 (ℝ × E), F)), ← FourierTransform.fourierInv_smul,
    neg_one_smul, ← FourierTransform.fourierInv_add, ← sub_eq_add_neg, hsub,
    smulLeftCLM_sub h1 h2, sub_apply]

variable (E F) in
/-- **Distributional Schrödinger paraboloid propagator**:
`u_f = 𝓕⁻ (Φ_* (𝓕 f)) : 𝓢'(E, F) →L[ℂ] 𝓢'(WithLp 2 (ℝ × E), F)`. -/
def paraboloidSchrodingerSolution [MeasurableSpace E] [BorelSpace E] :
    𝓢'(E, F) →L[ℂ] 𝓢'(WithLp 2 (ℝ × E), F) :=
  FourierTransform.fourierInvCLM ℂ 𝓢'(WithLp 2 (ℝ × E), F) ∘L
    paraboloidPushforward E F ∘L FourierTransform.fourierCLM ℂ 𝓢'(E, F)

theorem paraboloidSchrodingerSolution_def [MeasurableSpace E] [BorelSpace E] :
    paraboloidSchrodingerSolution E F =
      FourierTransform.fourierInvCLM ℂ 𝓢'(WithLp 2 (ℝ × E), F) ∘L
        paraboloidPushforward E F ∘L FourierTransform.fourierCLM ℂ 𝓢'(E, F) :=
  rfl

theorem paraboloidSchrodingerSolution_apply [MeasurableSpace E] [BorelSpace E] (f : 𝓢'(E, F)) :
    paraboloidSchrodingerSolution E F f = 𝓕⁻ (paraboloidPushforward E F (𝓕 f)) :=
  rfl

/-- **Main PDE Theorem**: for every tempered distribution `f ∈ 𝓢'(E, F)`, the paraboloid
propagator `u_f = 𝓕⁻ (Φ_* (𝓕 f))` satisfies the free Schrödinger equation
`(i ∂_t - Δ_x) u_f = 0` in `𝓢'(WithLp 2 (ℝ × E), F)`. -/
@[simp]
theorem schrodingerOp_paraboloidSchrodingerSolution [MeasurableSpace E] [BorelSpace E]
    (f : 𝓢'(E, F)) :
    schrodingerOp E F (paraboloidSchrodingerSolution E F f) = 0 := by
  rw [paraboloidSchrodingerSolution_apply, schrodingerOp_fourierInv,
    smulLeftCLM_schrodingerSymbol_paraboloidPushforward, FourierTransform.fourierInv_zero]

end SchrodingerOp

section Representation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Pointwise pairing formula for `L¹` frequency profiles**: if `g : Lp ℂ 1 volume` agrees
a.e. with `g₀ : E → ℂ` (integrable), then `𝓕⁻ (Φ_* g)` pairs with every Schwartz test function
`ψ ∈ 𝓢(WithLp 2 (ℝ × E), ℂ)` as `∫ p, ψ p * paraboloidExt g₀ p`. -/
theorem fourierInv_paraboloidPushforward_lp_apply (g : Lp ℂ 1 (volume : Measure E))
    {g₀ : E → ℂ} (hg₀ : Integrable g₀) (hgg₀ : (g : E → ℂ) =ᵐ[volume] g₀)
    (ψ : 𝓢(WithLp 2 (ℝ × E), ℂ)) :
    (𝓕⁻ (paraboloidPushforward E ℂ (g : 𝓢'(E, ℂ)))) ψ =
      ∫ p : WithLp 2 (ℝ × E), ψ p * paraboloidExt g₀ p := by
  rw [fourierInv_apply, paraboloidPushforward_apply]
  have h1 : ∫ ξ : E, (SchwartzMap.paraboloidPullbackCLM E ℂ (𝓕⁻ ψ)) ξ * (g : E → ℂ) ξ =
      ∫ ξ : E, (𝓕⁻ (ψ : WithLp 2 (ℝ × E) → ℂ) (paraboloidEmbed E ξ)) * g₀ ξ := by
    refine integral_congr_ae (hgg₀.mono fun ξ hξ ↦ ?_)
    dsimp only
    rw [SchwartzMap.paraboloidPullbackCLM_apply, SchwartzMap.fourierInv_coe, hξ]
  have hprod : Integrable (fun q : E × WithLp 2 (ℝ × E) ↦
      Real.fourierChar (inner ℝ q.2 (paraboloidEmbed E q.1)) • (ψ q.2 * g₀ q.1))
      ((volume : Measure E).prod volume) := by
    have hnorm : Integrable (fun q : E × WithLp 2 (ℝ × E) ↦ ‖g₀ q.1‖ * ‖ψ q.2‖)
        ((volume : Measure E).prod volume) :=
      hg₀.norm.mul_prod ψ.integrable.norm
    refine hnorm.mono ?_ (Filter.Eventually.of_forall fun q ↦ ?_)
    · have hc : Continuous fun q : E × WithLp 2 (ℝ × E) ↦
          Real.fourierChar (inner ℝ q.2 (paraboloidEmbed E q.1)) :=
        Real.continuous_fourierChar.comp
          (continuous_snd.inner
            (hasTemperateGrowth_paraboloidEmbed.1.continuous.comp continuous_fst))
      have hψg : AEStronglyMeasurable (fun q : E × WithLp 2 (ℝ × E) ↦ ψ q.2 * g₀ q.1)
          ((volume : Measure E).prod volume) :=
        ψ.continuous.aestronglyMeasurable.comp_snd.mul hg₀.aestronglyMeasurable.comp_fst
      exact hc.aestronglyMeasurable.smul hψg
    · simp only [Circle.norm_smul, norm_mul, norm_norm]
      rw [mul_comm ‖ψ q.2‖ ‖g₀ q.1‖]
  calc
    (g : 𝓢'(E, ℂ)) (SchwartzMap.paraboloidPullbackCLM E ℂ (𝓕⁻ ψ))
        = ∫ ξ : E, (SchwartzMap.paraboloidPullbackCLM E ℂ (𝓕⁻ ψ)) ξ * (g : E → ℂ) ξ := by
      simpa only [smul_eq_mul] using Lp.toTemperedDistribution_apply g _
    _ = ∫ ξ : E, (𝓕⁻ (ψ : WithLp 2 (ℝ × E) → ℂ) (paraboloidEmbed E ξ)) * g₀ ξ := h1
    _ = ∫ ξ : E, ∫ p : WithLp 2 (ℝ × E),
          Real.fourierChar (inner ℝ p (paraboloidEmbed E ξ)) • (ψ p * g₀ ξ) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
      dsimp only
      rw [Real.fourierInv_eq, ← integral_mul_const]
      refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
      dsimp only
      rw [smul_mul_assoc]
    _ = ∫ p : WithLp 2 (ℝ × E), ∫ ξ : E,
          Real.fourierChar (inner ℝ p (paraboloidEmbed E ξ)) • (ψ p * g₀ ξ) :=
      integral_integral_swap hprod
    _ = ∫ p : WithLp 2 (ℝ × E), ψ p * paraboloidExt g₀ p := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
      dsimp only
      rw [paraboloidExt_def, ← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
      dsimp only
      rw [real_inner_comm, inner_paraboloidEmbed_eq_paraboloidPhase, mul_smul_comm]

/-- **Schwartz solution representation and exact `t = 0` initial condition**: for every Schwartz
initial datum `f : 𝓢(E, ℂ)`, `paraboloidExt (𝓕 (f : E → ℂ))` is continuous, pairs with every
test function as `paraboloidSchrodingerSolution E ℂ f`, and satisfies
`paraboloidExt (𝓕 (f : E → ℂ)) (0, x) = f x` for every `x : E`. -/
theorem paraboloidExt_fourier_represents_and_initial (f : 𝓢(E, ℂ)) :
    Continuous (paraboloidExt (𝓕 (f : E → ℂ))) ∧
      (∀ ψ : 𝓢(WithLp 2 (ℝ × E), ℂ),
        paraboloidSchrodingerSolution E ℂ (f : 𝓢'(E, ℂ)) ψ =
          ∫ p : WithLp 2 (ℝ × E), ψ p * paraboloidExt (𝓕 (f : E → ℂ)) p) ∧
      (∀ x : E,
        paraboloidExt (𝓕 (f : E → ℂ)) (WithLp.toLp 2 ((0 : ℝ), x)) = f x) := by
  let g : 𝓢(E, ℂ) := 𝓕 f
  have hg_coe : (g : E → ℂ) = 𝓕 (f : E → ℂ) := SchwartzMap.fourier_coe f
  rw [← hg_coe]
  refine ⟨continuous_paraboloidExt g.integrable, ?_, ?_⟩
  · intro ψ
    rw [paraboloidSchrodingerSolution_apply, fourier_toTemperedDistributionCLM_eq f]
    change (𝓕⁻ (paraboloidPushforward E ℂ (g : 𝓢'(E, ℂ)))) ψ = _
    rw [← Lp.toTemperedDistribution_toLp_eq (p := 1) (μ := volume) g]
    exact fourierInv_paraboloidPushforward_lp_apply (g.toLp 1 volume) g.integrable
      (SchwartzMap.coeFn_toLp g 1 volume) ψ
  · intro x
    rw [paraboloidExt_zero_fst, ← SchwartzMap.fourierInv_coe]
    exact congrArg (fun h : 𝓢(E, ℂ) ↦ h x) (FourierTransform.fourierInv_fourier_eq f)

/-- **Exact `t = 0` initial condition** for Schwartz initial data:
`paraboloidExt (𝓕 (f : E → ℂ)) (0, x) = f x`. -/
theorem paraboloidExt_fourier_zero_time (f : 𝓢(E, ℂ)) (x : E) :
    paraboloidExt (𝓕 (f : E → ℂ)) (WithLp.toLp 2 ((0 : ℝ), x)) = f x :=
  (paraboloidExt_fourier_represents_and_initial f).2.2 x

end Representation

section FreeSchrodingerSymbol

variable {E : Type*} [NormedAddCommGroup E]

/-- The free Schrödinger time-slice multiplier symbol `ξ ↦ exp(4π² i t ‖ξ‖²)`. -/
def freeSchrodingerSymbol (t : ℝ) (ξ : E) : ℂ :=
  Complex.exp (((4 * π ^ 2 * t * ‖ξ‖ ^ 2 : ℝ) : ℂ) * Complex.I)

theorem freeSchrodingerSymbol_def (t : ℝ) (ξ : E) :
    freeSchrodingerSymbol t ξ = Complex.exp (((4 * π ^ 2 * t * ‖ξ‖ ^ 2 : ℝ) : ℂ) * Complex.I) :=
  rfl

@[simp, grind =]
theorem freeSchrodingerSymbol_zero (ξ : E) : freeSchrodingerSymbol (E := E) 0 ξ = 1 := by
  simp [freeSchrodingerSymbol_def]

theorem freeSchrodingerSymbol_add (s t : ℝ) (ξ : E) :
    freeSchrodingerSymbol (E := E) (s + t) ξ =
      freeSchrodingerSymbol s ξ * freeSchrodingerSymbol t ξ := by
  rw [freeSchrodingerSymbol_def, freeSchrodingerSymbol_def, freeSchrodingerSymbol_def,
    ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem freeSchrodingerSymbol_eq_fourierChar (t : ℝ) (ξ : E) :
    freeSchrodingerSymbol (E := E) t ξ = (Real.fourierChar (2 * π * ‖ξ‖ ^ 2 * t) : ℂ) := by
  rw [freeSchrodingerSymbol_def, Real.fourierChar_apply]
  congr 1
  push_cast
  ring

@[fun_prop]
theorem hasTemperateGrowth_freeSchrodingerSymbol [InnerProductSpace ℝ E] (t : ℝ) :
    (freeSchrodingerSymbol (E := E) t).HasTemperateGrowth := by
  have harg : (fun ξ : E ↦ 4 * π ^ 2 * t * ‖ξ‖ ^ 2).HasTemperateGrowth :=
    (Function.HasTemperateGrowth.const (4 * π ^ 2 * t)).mul (Function.hasTemperateGrowth_norm_sq E)
  exact Complex.hasTemperateGrowth_exp_mul_I.comp harg

end FreeSchrodingerSymbol

section SpacetimeTimeShift

variable (E F : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- **Distributional spacetime forward time-shift** `(T_t u)(τ, x) = u(τ + t, x)` on
`𝓢'(WithLp 2 (ℝ × E), F)`, defined by duality `(T_t u) ψ = u (ψ(· - (t, 0)))` via
`SchwartzMap.compSubConstCLM`. -/
def spacetimeTimeShiftCLM (t : ℝ) :
    𝓢'(WithLp 2 (ℝ × E), F) →L[ℂ] 𝓢'(WithLp 2 (ℝ × E), F) :=
  PointwiseConvergenceCLM.precomp F
    (SchwartzMap.compSubConstCLM ℂ (WithLp.toLp 2 (t, (0 : E))))

variable {E F}

theorem spacetimeTimeShiftCLM_def (t : ℝ) :
    spacetimeTimeShiftCLM E F t =
      PointwiseConvergenceCLM.precomp F
        (SchwartzMap.compSubConstCLM ℂ (WithLp.toLp 2 (t, (0 : E)))) :=
  rfl

@[simp, grind =]
theorem spacetimeTimeShiftCLM_apply (t : ℝ) (u : 𝓢'(WithLp 2 (ℝ × E), F))
    (ψ : 𝓢(WithLp 2 (ℝ × E), ℂ)) :
    spacetimeTimeShiftCLM E F t u ψ =
      u (ψ.compSubConstCLM ℂ (WithLp.toLp 2 (t, (0 : E)))) :=
  rfl

/-- At `t = 0`, `spacetimeTimeShiftCLM E F 0` is the identity operator on
`𝓢'(WithLp 2 (ℝ × E), F)`. -/
@[simp]
theorem spacetimeTimeShiftCLM_zero :
    spacetimeTimeShiftCLM E F 0 = ContinuousLinearMap.id ℂ 𝓢'(WithLp 2 (ℝ × E), F) := by
  ext u ψ
  have h0 : WithLp.toLp 2 ((0 : ℝ), (0 : E)) = 0 := rfl
  simp [spacetimeTimeShiftCLM_apply, h0]

/-- **Group law** for the distributional spacetime time-shift:
`spacetimeTimeShiftCLM E F (s + t) = spacetimeTimeShiftCLM E F s ∘L spacetimeTimeShiftCLM E F t`. -/
theorem spacetimeTimeShiftCLM_add (s t : ℝ) :
    spacetimeTimeShiftCLM E F (s + t) =
      spacetimeTimeShiftCLM E F s ∘L spacetimeTimeShiftCLM E F t := by
  ext u ψ
  have hadd : WithLp.toLp 2 (s + t, (0 : E)) =
      WithLp.toLp 2 (s, (0 : E)) + WithLp.toLp 2 (t, (0 : E)) := by
    apply (WithLp.ofLp_injective 2)
    ext <;> simp
  simp [spacetimeTimeShiftCLM_apply, hadd, ← SchwartzMap.compSubConstCLM_comp]

end SpacetimeTimeShift

section FreeSchrodingerTimeSlice

variable (E F : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- **Free Schrödinger time-`t` propagator** on `𝓢'(E, F)`, defined as the Fourier multiplier
with symbol `ξ ↦ exp(4π² i t ‖ξ‖²)` (corresponding to `i ∂_t u - Δ_x u = 0`). -/
def freeSchrodingerTimeSlice (t : ℝ) : 𝓢'(E, F) →L[ℂ] 𝓢'(E, F) :=
  fourierMultiplierCLM F (freeSchrodingerSymbol (E := E) t)

variable {E F}

theorem freeSchrodingerTimeSlice_def (t : ℝ) :
    freeSchrodingerTimeSlice E F t = fourierMultiplierCLM F (freeSchrodingerSymbol (E := E) t) :=
  rfl

/-- At `t = 0`, `freeSchrodingerTimeSlice E F 0` is the identity operator on `𝓢'(E, F)`. -/
@[simp]
theorem freeSchrodingerTimeSlice_zero :
    freeSchrodingerTimeSlice E F 0 = ContinuousLinearMap.id ℂ 𝓢'(E, F) := by
  have h1 : (freeSchrodingerSymbol (E := E) 0) = fun _ : E ↦ (1 : ℂ) := by
    ext ξ
    exact freeSchrodingerSymbol_zero ξ
  rw [freeSchrodingerTimeSlice_def, h1, fourierMultiplierCLM_const, one_smul]

/-- **Group law** for the distributional free Schrödinger propagator:
`S(s + t) = S(s) ∘L S(t)`. -/
theorem freeSchrodingerTimeSlice_add (s t : ℝ) :
    freeSchrodingerTimeSlice E F (s + t) =
      freeSchrodingerTimeSlice E F s ∘L freeSchrodingerTimeSlice E F t := by
  have hmul : freeSchrodingerSymbol (E := E) (s + t) =
      freeSchrodingerSymbol t * freeSchrodingerSymbol s := by
    ext ξ
    rw [Pi.mul_apply, freeSchrodingerSymbol_add, mul_comm]
  rw [freeSchrodingerTimeSlice_def, freeSchrodingerTimeSlice_def, freeSchrodingerTimeSlice_def,
    hmul, fourierMultiplierCLM_compL_fourierMultiplierCLM
      (hasTemperateGrowth_freeSchrodingerSymbol t) (hasTemperateGrowth_freeSchrodingerSymbol s)]

private theorem fourierInv_compSubConstCLM_paraboloidEmbed (t : ℝ)
    (ψ : 𝓢(WithLp 2 (ℝ × E), ℂ)) (ξ : E) :
    𝓕⁻ (ψ.compSubConstCLM ℂ (WithLp.toLp 2 (t, (0 : E)))) (paraboloidEmbed E ξ) =
      freeSchrodingerSymbol t ξ * 𝓕⁻ ψ (paraboloidEmbed E ξ) := by
  let a : WithLp 2 (ℝ × E) := WithLp.toLp 2 (t, (0 : E))
  rw [SchwartzMap.fourierInv_coe, SchwartzMap.fourierInv_coe, Real.fourierInv_eq,
    Real.fourierInv_eq]
  have hshift :
      ∫ p : WithLp 2 (ℝ × E),
          Real.fourierChar (inner ℝ p (paraboloidEmbed E ξ)) • (ψ.compSubConstCLM ℂ a p) =
        ∫ q : WithLp 2 (ℝ × E),
          Real.fourierChar (inner ℝ (q + a) (paraboloidEmbed E ξ)) • ψ q := by
    simpa [SchwartzMap.compSubConstCLM_apply] using
      (MeasureTheory.integral_add_right_eq_self
        (fun p : WithLp 2 (ℝ × E) ↦
          Real.fourierChar (inner ℝ p (paraboloidEmbed E ξ)) • ψ (p - a)) a).symm
  rw [hshift, ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun q ↦ ?_)
  dsimp only
  have hinner : inner ℝ (q + a) (paraboloidEmbed E ξ) =
      2 * π * ‖ξ‖ ^ 2 * t + inner ℝ q (paraboloidEmbed E ξ) := by
    rw [inner_add_left, inner_paraboloidEmbed_right a ξ]
    simp [a, add_comm]
  rw [hinner, AddChar.map_add_eq_mul, mul_smul]
  simp only [Circle.smul_def, smul_eq_mul, freeSchrodingerSymbol_eq_fourierChar, mul_assoc]

/-- **Distributional time-translation intertwining**: shifting the global paraboloid propagator
`paraboloidSchrodingerSolution E F f` forward in time by `t` equals the paraboloid propagator
applied to the evolved spatial distribution `freeSchrodingerTimeSlice E F t f`. -/
theorem spacetimeTimeShiftCLM_paraboloidSchrodingerSolution (t : ℝ) (f : 𝓢'(E, F)) :
    spacetimeTimeShiftCLM E F t (paraboloidSchrodingerSolution E F f) =
      paraboloidSchrodingerSolution E F (freeSchrodingerTimeSlice E F t f) := by
  ext ψ
  rw [spacetimeTimeShiftCLM_apply, paraboloidSchrodingerSolution_apply,
    paraboloidSchrodingerSolution_apply, fourierInv_apply, fourierInv_apply,
    paraboloidPushforward_apply, paraboloidPushforward_apply, freeSchrodingerTimeSlice_def,
    fourierMultiplierCLM_apply, FourierTransform.fourier_fourierInv_eq,
    smulLeftCLM_apply_apply]
  congr 1
  ext ξ
  rw [SchwartzMap.paraboloidPullbackCLM_apply,
    SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_freeSchrodingerSymbol t),
    SchwartzMap.paraboloidPullbackCLM_apply, smul_eq_mul]
  exact fourierInv_compSubConstCLM_paraboloidEmbed t ψ ξ

/-- **Spatial oscillatory representation of the Schwartz time-slice**: for every Schwartz initial
datum `f : 𝓢(E, ℂ)`, `t : ℝ`, and spatial test function `φ : 𝓢(E, ℂ)`, the evolved distribution
`freeSchrodingerTimeSlice E ℂ t f` pairs with `φ` against the slice
`x ↦ paraboloidExt (𝓕 (f : E → ℂ)) (t, x)`. -/
theorem freeSchrodingerTimeSlice_schwartz_apply (t : ℝ) (f φ : 𝓢(E, ℂ)) :
    (freeSchrodingerTimeSlice E ℂ t (f : 𝓢'(E, ℂ))) φ =
      ∫ x : E, φ x * paraboloidExt (𝓕 (f : E → ℂ)) (WithLp.toLp 2 (t, x)) := by
  let h : 𝓢(E, ℂ) :=
    SchwartzMap.fourierMultiplierCLM ℂ (freeSchrodingerSymbol (E := E) t) f
  rw [freeSchrodingerTimeSlice_def,
    fourierMultiplierCLM_toTemperedDistributionCLM_eq
      (hasTemperateGrowth_freeSchrodingerSymbol t) f]
  change (h : 𝓢'(E, ℂ)) φ = _
  rw [SchwartzMap.toTemperedDistributionCLM_apply_apply (μ := (volume : Measure E))]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [smul_eq_mul]
  congr 1
  change (𝓕⁻ (SchwartzMap.smulLeftCLM ℂ (freeSchrodingerSymbol (E := E) t) (𝓕 f)) : 𝓢(E, ℂ)) x = _
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq, paraboloidExt_def]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
  dsimp only
  rw [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_freeSchrodingerSymbol t),
    SchwartzMap.fourier_coe, paraboloidPhase_def]
  have hfstsnd : (WithLp.toLp 2 (t, x)).fst = t ∧ (WithLp.toLp 2 (t, x)).snd = x := ⟨rfl, rfl⟩
  rw [hfstsnd.1, hfstsnd.2, add_comm (2 * π * ‖ξ‖ ^ 2 * t), AddChar.map_add_eq_mul, mul_smul]
  simp only [Circle.smul_def, smul_eq_mul, freeSchrodingerSymbol_eq_fourierChar]

end FreeSchrodingerTimeSlice

section Witness

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Non-vacuity witness**: on every finite-dimensional Borel real inner product space `E`, there
exists a Schwartz initial datum `f : 𝓢(E, ℂ)` whose Schrödinger paraboloid propagator
`paraboloidSchrodingerSolution E ℂ f` is non-zero and solves `(i ∂_t - Δ_x) u_f = 0`. -/
theorem exists_nonzero_paraboloidSchrodingerSolution :
    ∃ f : 𝓢(E, ℂ), paraboloidSchrodingerSolution E ℂ (f : 𝓢'(E, ℂ)) ≠ 0 ∧
      schrodingerOp E ℂ (paraboloidSchrodingerSolution E ℂ (f : 𝓢'(E, ℂ))) = 0 := by
  let g : 𝓢(E, ℂ) := SchwartzMap.gaussian (V := E) (b := (π : ℂ))
    (by simpa using Real.pi_pos)
  let f : 𝓢(E, ℂ) := 𝓕⁻ g
  refine ⟨f, ?_, schrodingerOp_paraboloidSchrodingerSolution (f : 𝓢'(E, ℂ))⟩
  intro hzero
  let ψ : 𝓢(WithLp 2 (ℝ × E), ℂ) :=
    SchwartzMap.gaussian (V := WithLp 2 (ℝ × E)) (b := (π : ℂ)) (by simpa using Real.pi_pos)
  have hpair : paraboloidSchrodingerSolution E ℂ (f : 𝓢'(E, ℂ)) (𝓕 ψ) = 0 := by
    rw [hzero]; rfl
  rw [paraboloidSchrodingerSolution_apply, fourierInv_apply,
    FourierTransform.fourierInv_fourier_eq, paraboloidPushforward_apply,
    fourier_toTemperedDistributionCLM_eq, FourierTransform.fourier_fourierInv_eq] at hpair
  have hpair_int : ∫ ξ : E, (SchwartzMap.paraboloidPullbackCLM E ℂ ψ) ξ • g ξ = 0 := by
    rw [SchwartzMap.toTemperedDistributionCLM_apply_apply (μ := (volume : Measure E))] at hpair
    simpa only [smul_eq_mul, mul_comm] using hpair
  have hre : (∫ ξ : E, (SchwartzMap.paraboloidPullbackCLM E ℂ ψ) ξ • g ξ).re = 0 := by
    rw [hpair_int, Complex.zero_re]
  have hval : ∀ ξ : E,
      ((SchwartzMap.paraboloidPullbackCLM E ℂ ψ) ξ • g ξ).re =
        Real.exp (-π * (‖paraboloidEmbed E ξ‖ ^ 2 + ‖ξ‖ ^ 2)) := fun ξ ↦ by
    simp only [SchwartzMap.paraboloidPullbackCLM_apply, smul_eq_mul, ψ, g,
      SchwartzMap.gaussian_apply, ← Complex.exp_add]
    have hexp : -(π : ℂ) * (‖paraboloidEmbed E ξ‖ : ℂ) ^ 2 + -(π : ℂ) * (‖ξ‖ : ℂ) ^ 2 =
        ((-π * (‖paraboloidEmbed E ξ‖ ^ 2 + ‖ξ‖ ^ 2) : ℝ) : ℂ) := by
      push_cast; ring
    rw [hexp, ← Complex.ofReal_exp, Complex.ofReal_re]
  have hint : Integrable (fun ξ : E ↦
      (SchwartzMap.paraboloidPullbackCLM E ℂ ψ) ξ • g ξ) := by
    have hbdd : ∀ᵐ ξ : E ∂volume, ‖(SchwartzMap.paraboloidPullbackCLM E ℂ ψ) ξ‖ ≤ (1 : ℝ) := by
      refine Filter.Eventually.of_forall fun ξ ↦ ?_
      simp only [SchwartzMap.paraboloidPullbackCLM_apply, ψ, SchwartzMap.gaussian_apply,
        Complex.norm_exp]
      have hre_le : (-(π : ℂ) * (‖paraboloidEmbed E ξ‖ : ℂ) ^ 2).re ≤ 0 := by
        rw [← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_re]
        nlinarith [Real.pi_pos, sq_nonneg ‖paraboloidEmbed E ξ‖]
      exact Real.exp_le_one_iff.2 hre_le
    exact ((SchwartzMap.integrable g).bdd_mul
      (SchwartzMap.paraboloidPullbackCLM E ℂ ψ).continuous.aestronglyMeasurable
      hbdd).congr (Filter.Eventually.of_forall fun ξ ↦ by simp [smul_eq_mul])
  have hre_int :
      (∫ ξ : E, (SchwartzMap.paraboloidPullbackCLM E ℂ ψ) ξ • g ξ).re =
        ∫ ξ : E, Real.exp (-π * (‖paraboloidEmbed E ξ‖ ^ 2 + ‖ξ‖ ^ 2)) := by
    rw [← RCLike.re_eq_complex_re, ← integral_re hint]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
    exact hval ξ
  have hpos : 0 < ∫ ξ : E, Real.exp (-π * (‖paraboloidEmbed E ξ‖ ^ 2 + ‖ξ‖ ^ 2)) := by
    have hint_real : Integrable (fun ξ : E ↦
        Real.exp (-π * (‖paraboloidEmbed E ξ‖ ^ 2 + ‖ξ‖ ^ 2))) :=
      hint.re.congr (Filter.Eventually.of_forall fun ξ ↦ hval ξ)
    exact (integral_pos_iff_support_of_nonneg (fun _ ↦ (Real.exp_pos _).le) hint_real).2 <| by
      have hsupp : Function.support (fun ξ : E ↦
          Real.exp (-π * (‖paraboloidEmbed E ξ‖ ^ 2 + ‖ξ‖ ^ 2))) = Set.univ := by
        ext ξ; simp [(Real.exp_pos _).ne']
      rw [hsupp]
      exact lt_of_lt_of_le (Metric.measure_ball_pos volume (0 : E) zero_lt_one)
        (measure_mono (Set.subset_univ _))
  linarith [hre, hre_int, hpos]

end Witness

end TemperedDistribution
