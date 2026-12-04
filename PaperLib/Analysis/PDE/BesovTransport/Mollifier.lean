/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import PaperLib.Analysis.PDE.IncompressibleFluid
public import TauCeti.Analysis.Calculus.BumpFunction.Convolution
public import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity

import TauCeti.Analysis.Distribution.SchwartzSpace.Basic

/-!
# Spatial Radial-Bump Mollifiers and Expanding Smooth Cutoffs

This module provides spatial radial-bump mollifier operators on $L^p(E, \mu; F)$, reflected
Schwartz test kernels in $\mathcal{S}(E, \mathbb{k})$, expanding smooth spatial cutoffs
$\chi_R$ ($R > 0$), and divergence-by-parts and annulus tail estimates on finite-dimensional real
normed and inner product spaces $E$:

1. **Shrinking radial bumps (`mollifyBump`)**: normalized radial bump sequences of outer radius
   $R / (n + 1)$ for any $R > 0$.
2. **Spatial $L^p$ and pointwise mollifiers (`mollifyLp`, `mollifyFun`, `mollifySchwartz`)**:
   contraction and strong $L^p$ approximate identity convergence on $L^p(E, \mu; F)$
   ($1 \le p < \infty$), smooth pointwise convolution representatives for $1 \le p \le \infty$,
   pointwise $L^\infty$ and Fréchet-derivative bounds via Hölder conjugates, and reflected
   Schwartz test kernels $y \mapsto \rho(x - y)$ with values in any `RCLike` scalar field
   $\mathbb{k}$.
3. **Expanding smooth spatial cutoffs (`cutoffFun`)**: radial bump cutoffs
   $\chi_R \in C_c^\infty(E; [0, 1])$ ($R > 0$) equal to $1$ on $\overline{B}(0, R)$, vanishing
   outside $B(0, 2R)$, with derivative vanishing inside $B(0, R)$ and uniformly bounded by
   $C_\chi / R$.
4. **Cutoff energy convergence, divergence-by-parts, and annulus tail decay**: dominated
   convergence of $\int \chi_{r_i} \|g\|^2$ as $r_i \to \infty$, a standalone divergence-by-parts
   identity `integral_cutoff_inner_fderiv_eq` for smooth fields and compactly supported smooth
   cutoffs against weakly divergence-free vector fields, and a separate annulus tail bound
   `abs_integral_fderiv_cutoffFun_mul_norm_sq_le`.

## Main declarations

* `PaperLib.Analysis.PDE.BesovTransport.mollifyBump`,
  `PaperLib.Analysis.PDE.BesovTransport.rOut_mollifyBump`,
  `PaperLib.Analysis.PDE.BesovTransport.tendsto_rOut_mollifyBump`: shrinking radial smooth bumps of
  outer radius `R / (n + 1)`.
* `PaperLib.Analysis.PDE.BesovTransport.mollifyLp`,
  `PaperLib.Analysis.PDE.BesovTransport.mollifyFun`,
  `PaperLib.Analysis.PDE.BesovTransport.mollifySchwartz`,
  `PaperLib.Analysis.PDE.BesovTransport.mollifySchwartz_apply`,
  `PaperLib.Analysis.PDE.BesovTransport.fderiv_mollifySchwartz_apply`: spatial mollification
  operators on $L^p(E, \mu; F)$ and reflected Schwartz test kernels.
* `PaperLib.Analysis.PDE.BesovTransport.mollifyLp_ae_eq_mollifyFun`,
  `PaperLib.Analysis.PDE.BesovTransport.memLp_mollifyFun`,
  `PaperLib.Analysis.PDE.BesovTransport.norm_mollifyLp_le`,
  `PaperLib.Analysis.PDE.BesovTransport.tendsto_mollifyLp`,
  `PaperLib.Analysis.PDE.BesovTransport.integral_norm_sq_mollifyFun`,
  `PaperLib.Analysis.PDE.BesovTransport.mollifyFun_apply`,
  `PaperLib.Analysis.PDE.BesovTransport.mollifyFun_apply_smul`,
  `PaperLib.Analysis.PDE.BesovTransport.mollifyFun_sub`,
  `PaperLib.Analysis.PDE.BesovTransport.mollifyFun_toLp_schwartz`,
  `PaperLib.Analysis.PDE.BesovTransport.contDiff_mollifyFun`,
  `PaperLib.Analysis.PDE.BesovTransport.fderiv_mollifyFun_apply`,
  `PaperLib.Analysis.PDE.BesovTransport.norm_mollifyFun_le`,
  `PaperLib.Analysis.PDE.BesovTransport.norm_fderiv_mollifyFun_le`,
  `PaperLib.Analysis.PDE.BesovTransport.continuous_mollifyFun_eval`,
  `PaperLib.Analysis.PDE.BesovTransport.continuous_fderiv_mollifyFun_eval`: $L^p$ approximate
  identity properties, smoothness, and pointwise bounds for `mollifyFun`.
* `PaperLib.Analysis.PDE.BesovTransport.cutoffFun`,
  `PaperLib.Analysis.PDE.BesovTransport.contDiff_cutoffFun`,
  `PaperLib.Analysis.PDE.BesovTransport.hasCompactSupport_cutoffFun`,
  `PaperLib.Analysis.PDE.BesovTransport.cutoffFun_nonneg`,
  `PaperLib.Analysis.PDE.BesovTransport.cutoffFun_le_one`,
  `PaperLib.Analysis.PDE.BesovTransport.cutoffFun_eq_one_of_norm_le`,
  `PaperLib.Analysis.PDE.BesovTransport.cutoffFun_eq_zero_of_norm_ge`,
  `PaperLib.Analysis.PDE.BesovTransport.fderiv_cutoffFun_eq_zero_of_norm_lt`,
  `PaperLib.Analysis.PDE.BesovTransport.exists_fderiv_cutoffFun_uniform_bound`: expanding smooth
  radial cutoffs with $O(R^{-1})$ gradient decay.
* `PaperLib.Analysis.PDE.BesovTransport.tendsto_integral_cutoffFun_mul_norm_sq`,
  `PaperLib.Analysis.PDE.BesovTransport.integral_cutoff_inner_fderiv_eq`,
  `PaperLib.Analysis.PDE.BesovTransport.abs_integral_fderiv_cutoffFun_mul_norm_sq_le`: cutoff
  energy convergence, standalone divergence-by-parts identity, and annulus tail decay.
-/

noncomputable section

namespace PaperLib.Analysis.PDE.BesovTransport

open ContinuousLinearMap Filter Function MeasureTheory Metric Module SchwartzMap Set
  TopologicalSpace
open scoped ContDiff Convolution Distributions ENNReal Gradient InnerProductSpace NNReal
  Pointwise SchwartzMap Topology

/-! ### Shrinking Radial Bumps -/

section Bump

variable {E : Type*} [NormedAddCommGroup E]

/-- Standard shrinking radial bump of outer radius `R / (n + 1)` and inner radius
`R / (2 * (n + 1))` centered at the origin in `E`. -/
@[expose] public def mollifyBump {R : ℝ} (hR : 0 < R) (n : ℕ) : ContDiffBump (0 : E) :=
  ContDiffBump.shrinking (c := (0 : E)) hR n

/-- Outer radius `(mollifyBump hR n).rOut = R / ((n : ℝ) + 1)`. -/
@[simp, grind =]
public theorem rOut_mollifyBump {R : ℝ} (hR : 0 < R) (n : ℕ) :
    (mollifyBump (E := E) hR n).rOut = R / ((n : ℝ) + 1) :=
  ContDiffBump.rOut_shrinking hR n

/-- Outer radii of `mollifyBump hR` tend to `0` as `n → ∞`. -/
public theorem tendsto_rOut_mollifyBump {R : ℝ} (hR : 0 < R) :
    Tendsto (fun n : ℕ ↦ (mollifyBump (E := E) hR n).rOut) atTop (𝓝 0) :=
  ContDiffBump.tendsto_rOut_shrinking hR

end Bump

/-! ### Spatial Mollifiers on $L^p(E, \mu; F)$ and Reflected Schwartz Kernels -/

section MollifierLp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Spatial mollification operator on `L^p(E, μ; F)` associated to a radial smooth bump `φ`
centered at `0`. -/
@[expose] public def mollifyLp (φ : ContDiffBump (0 : E)) {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {p : ENNReal} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (μ : Measure E) [μ.IsAddHaarMeasure] :
    Lp F p μ →L[ℝ] Lp F p μ :=
  TauCeti.normedBumpLp hp φ μ

/-- Pointwise smooth spatial mollification `(φ.normed μ * f)(x) = ∫ y, ρ(y) • f(x - y) ∂μ`
of an `L^p(E, μ; F)` element `f`. -/
@[expose] public def mollifyFun (φ : ContDiffBump (0 : E)) (μ : Measure E) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {p : ENNReal} (f : Lp F p μ) : E → F :=
  φ.normed μ ⋆[lsmul ℝ ℝ, μ] (f : E → F)

/-- Compact support of the reflected `𝕜`-valued bump `y ↦ (φ.normed μ (x - y) : 𝕜)`. -/
public theorem hasCompactSupport_mollifySchwartz {𝕜 : Type*} [RCLike 𝕜]
    (φ : ContDiffBump (0 : E)) (μ : Measure E) [IsLocallyFiniteMeasure μ]
    [μ.IsOpenPosMeasure] (x : E) :
    HasCompactSupport (fun y : E ↦ (φ.normed μ (x - y) : 𝕜)) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x φ.rOut)
    fun y hy ↦ ?_
  simp only [Function.mem_support, ne_eq, RCLike.ofReal_eq_zero] at hy
  have hmem : x - y ∈ Function.support (φ.normed μ) := hy
  rw [φ.support_normed_eq, mem_ball, dist_zero_right] at hmem
  rw [mem_closedBall, dist_comm, dist_eq_norm]
  exact hmem.le

/-- Reflected mollifier kernel `y ↦ (φ.normed μ (x - y) : 𝕜)` packaged as a Schwartz test
function in `𝓢(E, 𝕜)`. -/
@[expose] public def mollifySchwartz {𝕜 : Type*} [RCLike 𝕜] (φ : ContDiffBump (0 : E))
    (μ : Measure E) [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure] (x : E) : 𝓢(E, 𝕜) :=
  (hasCompactSupport_mollifySchwartz (𝕜 := 𝕜) φ μ x).toSchwartzMap <|
    (RCLike.ofRealCLM (K := 𝕜)).contDiff.comp <|
      (φ.contDiff_normed (μ := μ)).comp (contDiff_const.sub contDiff_id)

/-- Pointwise evaluation of `mollifySchwartz φ μ x`. -/
@[simp, grind =]
public theorem mollifySchwartz_apply {𝕜 : Type*} [RCLike 𝕜] (φ : ContDiffBump (0 : E))
    (μ : Measure E) [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure] (x y : E) :
    mollifySchwartz (𝕜 := 𝕜) φ μ x y = (φ.normed μ (x - y) : 𝕜) :=
  HasCompactSupport.toSchwartzMap_toFun _ _ y

/-- Directional derivative of `mollifySchwartz φ μ x` at `y`:
`fderiv ℝ (mollifySchwartz φ μ x) y d = -((fderiv ℝ (φ.normed μ) (x - y) d : ℝ) : 𝕜)`. -/
public theorem fderiv_mollifySchwartz_apply {𝕜 : Type*} [RCLike 𝕜]
    (φ : ContDiffBump (0 : E)) (μ : Measure E) [IsLocallyFiniteMeasure μ]
    [μ.IsOpenPosMeasure] (x y d : E) :
    fderiv ℝ (mollifySchwartz (𝕜 := 𝕜) φ μ x : E → 𝕜) y d =
      -(fderiv ℝ (φ.normed μ) (x - y) d : 𝕜) := by
  set ρ : E → ℝ := φ.normed μ
  have hρ_diff : DifferentiableAt ℝ ρ (x - y) :=
    (φ.contDiff_normed (μ := μ) (n := 1)).differentiable one_ne_zero (x - y)
  have hsub : HasFDerivAt (fun z : E ↦ x - z) (-ContinuousLinearMap.id ℝ E) y := by
    convert (hasFDerivAt_const x y).sub (hasFDerivAt_id y) using 2 <;> simp
  have hcomp : HasFDerivAt (fun z : E ↦ (ρ (x - z) : 𝕜))
      ((RCLike.ofRealCLM (K := 𝕜)).comp
        ((fderiv ℝ ρ (x - y)).comp (-ContinuousLinearMap.id ℝ E))) y :=
    (RCLike.ofRealCLM (K := 𝕜)).hasFDerivAt.comp y (hρ_diff.hasFDerivAt.comp y hsub)
  have heq : (mollifySchwartz (𝕜 := 𝕜) φ μ x : E → 𝕜) = fun z ↦ (ρ (x - z) : 𝕜) :=
    funext (mollifySchwartz_apply (𝕜 := 𝕜) φ μ x)
  rw [heq, hcomp.fderiv]
  simp [RCLike.ofRealCLM_apply]

/-- `mollifyLp φ hp μ f` agrees almost everywhere with the smooth convolution
`mollifyFun φ μ f`. -/
public theorem mollifyLp_ae_eq_mollifyFun (φ : ContDiffBump (0 : E)) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {p : ENNReal} [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) (μ : Measure E) [μ.IsAddHaarMeasure] (f : Lp F p μ) :
    (mollifyLp φ hp μ f : E → F) =ᵐ[μ] mollifyFun φ μ f := by
  have hf := Lp.memLp f
  have htoLp : hf.toLp (f : E → F) = f := Lp.ext hf.coeFn_toLp
  simpa only [mollifyLp, mollifyFun, htoLp] using
    TauCeti.normedBumpLp_ae_eq_convolution (F := F) (p := p) hp φ hf

/-- `mollifyFun φ μ f` belongs to `L^p(E, μ; F)`. -/
public theorem memLp_mollifyFun (φ : ContDiffBump (0 : E)) {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {p : ENNReal} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (μ : Measure E) [μ.IsAddHaarMeasure] (f : Lp F p μ) :
    MemLp (mollifyFun φ μ f) p μ :=
  (Lp.memLp (mollifyLp φ hp μ f)).ae_eq (mollifyLp_ae_eq_mollifyFun φ hp μ f)

/-- `mollifyLp φ hp μ` is an `L^p` contraction: `‖mollifyLp φ hp μ f‖ ≤ ‖f‖`. -/
public theorem norm_mollifyLp_le (φ : ContDiffBump (0 : E)) {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {p : ENNReal} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (μ : Measure E) [μ.IsAddHaarMeasure] (f : Lp F p μ) :
    ‖mollifyLp φ hp μ f‖ ≤ ‖f‖ := by
  have h := (TauCeti.normedBumpLp (F := F) (p := p) hp φ μ).le_of_opNorm_le
    (TauCeti.norm_normedBumpLp_le_one (F := F) (p := p) hp φ) f
  simpa only [mollifyLp, one_mul] using h

/-- Strong `L^p` convergence `mollifyLp (φ i) hp μ f → f` along any filter `l` where the
outer radii `(φ i).rOut → 0`. -/
public theorem tendsto_mollifyLp {ι : Type*} {l : Filter ι} {φ : ι → ContDiffBump (0 : E)}
    (hφ : Tendsto (fun i ↦ (φ i).rOut) l (𝓝 0)) {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {p : ENNReal} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (μ : Measure E) [μ.IsAddHaarMeasure] (f : Lp F p μ) :
    Tendsto (fun i ↦ mollifyLp (φ i) hp μ f) l (𝓝 f) := by
  simpa only [mollifyLp] using TauCeti.tendsto_normedBumpLp (F := F) (p := p) hp hφ f

/-- Identity `∫ x, ‖mollifyFun φ μ f x‖ ^ 2 ∂μ = ‖mollifyLp φ _ μ f‖ ^ 2` and integrability
of `x ↦ ‖mollifyFun φ μ f x‖ ^ 2` for `f ∈ L²(E, μ; F)`. -/
public theorem integral_norm_sq_mollifyFun (φ : ContDiffBump (0 : E)) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (μ : Measure E)
    [μ.IsAddHaarMeasure] (f : Lp F 2 μ) :
    Integrable (fun x : E ↦ ‖mollifyFun φ μ f x‖ ^ 2) μ ∧
      (∫ x : E, ‖mollifyFun φ μ f x‖ ^ 2 ∂μ) =
        ‖mollifyLp φ ENNReal.ofNat_ne_top μ f‖ ^ 2 := by
  have hm := memLp_mollifyFun φ ENNReal.ofNat_ne_top μ f
  have hint : Integrable (fun x : E ↦ ‖mollifyFun φ μ f x‖ ^ 2) μ :=
    hm.integrable_norm_pow two_ne_zero
  refine ⟨hint, ?_⟩
  have htoLp : hm.toLp (mollifyFun φ μ f) = mollifyLp φ ENNReal.ofNat_ne_top μ f :=
    Lp.ext (hm.coeFn_toLp.trans (mollifyLp_ae_eq_mollifyFun φ ENNReal.ofNat_ne_top μ f).symm)
  have heLp : eLpNorm (mollifyFun φ μ f) 2 μ =
      ENNReal.ofReal ((∫ x : E, ‖mollifyFun φ μ f x‖ ^ 2 ∂μ) ^ (2 : ℝ)⁻¹) := by
    simpa using hm.eLpNorm_eq_integral_rpow_norm (by simp) ENNReal.ofNat_ne_top
  have hnorm : ‖mollifyLp φ ENNReal.ofNat_ne_top μ f‖ =
      (∫ x : E, ‖mollifyFun φ μ f x‖ ^ 2 ∂μ) ^ (2 : ℝ)⁻¹ := by
    rw [← htoLp, Lp.norm_def, eLpNorm_congr_ae hm.coeFn_toLp, heLp,
      ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) _)]
  rw [hnorm, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (integral_nonneg fun _ ↦ sq_nonneg _)]
  norm_num

/-- Pointwise scalar pairing formula
`mollifyFun φ μ f x = ∫ y, f y * mollifySchwartz (𝕜 := 𝕜) φ μ x y ∂μ`. -/
public theorem mollifyFun_apply (φ : ContDiffBump (0 : E)) {𝕜 : Type*} [RCLike 𝕜]
    {p : ENNReal} (μ : Measure E) [μ.IsAddHaarMeasure] (f : Lp 𝕜 p μ) (x : E) :
    mollifyFun φ μ f x = ∫ y : E, (f : E → 𝕜) y * mollifySchwartz (𝕜 := 𝕜) φ μ x y ∂μ := by
  rw [mollifyFun, ← convolution_flip, convolution_def]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  simp only [ContinuousLinearMap.flip_apply, lsmul_apply, mollifySchwartz_apply,
    RCLike.real_smul_eq_coe_mul, mul_comm]

/-- Pointwise vector pairing formula
`mollifyFun φ μ f x = ∫ y, mollifySchwartz (𝕜 := ℝ) φ μ x y • f y ∂μ`. -/
public theorem mollifyFun_apply_smul (φ : ContDiffBump (0 : E)) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {p : ENNReal} (μ : Measure E)
    [μ.IsAddHaarMeasure] (f : Lp F p μ) (x : E) :
    mollifyFun φ μ f x = ∫ y : E, mollifySchwartz (𝕜 := ℝ) φ μ x y • (f : E → F) y ∂μ := by
  rw [mollifyFun, ← convolution_flip, convolution_def]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  simp only [ContinuousLinearMap.flip_apply, lsmul_apply, mollifySchwartz_apply]
  rfl

/-- For a Schwartz function `ψ : 𝓢(E, F)`, `mollifyFun φ μ (ψ.toLp p μ)` coincides everywhere
with the classical convolution `φ.normed μ ⋆ ψ`. -/
public theorem mollifyFun_toLp_schwartz (φ : ContDiffBump (0 : E)) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [SecondCountableTopologyEither E F]
    {p : ENNReal} (μ : Measure E) [μ.IsAddHaarMeasure] [μ.HasTemperateGrowth]
    (ψ : 𝓢(E, F)) :
    mollifyFun φ μ (ψ.toLp p μ) = φ.normed μ ⋆[lsmul ℝ ℝ, μ] (ψ : E → F) := by
  ext z
  rw [mollifyFun, convolution_def, convolution_def]
  refine integral_congr_ae ?_
  have hae := (Measure.measurePreserving_sub_left μ z).quasiMeasurePreserving.ae
    (ψ.coeFn_toLp p μ)
  filter_upwards [hae] with t ht
  simp only [lsmul_apply]
  rw [ht]

/-- Smoothness `ContDiff ℝ ∞ (mollifyFun φ μ f)` of the spatial mollification. -/
public theorem contDiff_mollifyFun (φ : ContDiffBump (0 : E)) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {p : ENNReal} [Fact (1 ≤ p)]
    (μ : Measure E) [μ.IsAddHaarMeasure] (f : Lp F p μ) :
    ContDiff ℝ ∞ (mollifyFun φ μ f) :=
  (φ.hasCompactSupport_normed (μ := μ)).contDiff_convolution_left (lsmul ℝ ℝ)
    (φ.contDiff_normed (μ := μ)) ((Lp.memLp f).locallyIntegrable Fact.out)

/-- Fréchet derivative of `mollifyFun φ μ f`:
`fderiv ℝ (mollifyFun φ μ f) x d = ∫ y, fderiv ℝ (φ.normed μ) (x - y) d • f y ∂μ`. -/
public theorem fderiv_mollifyFun_apply (φ : ContDiffBump (0 : E)) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {p : ENNReal} [Fact (1 ≤ p)]
    (μ : Measure E) [μ.IsAddHaarMeasure] (f : Lp F p μ) (x d : E) :
    fderiv ℝ (mollifyFun φ μ f) x d =
      ∫ y : E, fderiv ℝ (φ.normed μ) (x - y) d • (f : E → F) y ∂μ := by
  have hflip : mollifyFun φ μ f = (f : E → F) ⋆[(lsmul ℝ ℝ).flip, μ] φ.normed μ := by
    rw [mollifyFun, ← convolution_flip]
  rw [hflip]
  simpa only [convolution_def, ContinuousLinearMap.flip_apply, lsmul_apply] using
    (φ.hasCompactSupport_normed (μ := μ)).fderiv_convolution_right_apply (lsmul ℝ ℝ).flip
      ((Lp.memLp f).locallyIntegrable Fact.out) (φ.contDiff_normed (μ := μ) (n := 1)) x d

/-- Uniform pointwise `L^∞` bound on `mollifyFun φ μ f` for any Hölder conjugate pair
`p.HolderConjugate q`: `‖mollifyFun φ μ f x‖ ≤ C * ‖f‖`. -/
public theorem norm_mollifyFun_le (φ : ContDiffBump (0 : E)) {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {p q : ENNReal} [hpq : p.HolderConjugate q]
    (μ : Measure E) [μ.IsAddHaarMeasure] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : Lp F p μ) (x : E), ‖mollifyFun φ μ f x‖ ≤ C * ‖f‖ := by
  have : Fact (1 ≤ q) := ⟨hpq.symm.one_le⟩
  set ρ : E → ℝ := φ.normed μ
  have hρ_mem : MemLp ρ q μ :=
    (φ.contDiff_normed (μ := μ) (n := 0)).continuous.memLp_of_hasCompactSupport
      (φ.hasCompactSupport_normed (μ := μ))
  set ρ_Lp : Lp ℝ q μ := hρ_mem.toLp ρ
  refine ⟨‖ρ_Lp‖, norm_nonneg ρ_Lp, fun f x ↦ ?_⟩
  have htr : MemLp (fun y : E ↦ (f : E → F) (x - y)) p μ :=
    (Lp.memLp f).comp_measurePreserving (Measure.measurePreserving_sub_left μ x)
  set f_tr : Lp F p μ := htr.toLp _
  have hf_tr_norm : ‖f_tr‖ = ‖f‖ := by
    rw [Lp.norm_def, Lp.norm_def]
    congr 1
    exact (eLpNorm_congr_ae htr.coeFn_toLp).trans
      (eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable f)
        (Measure.measurePreserving_sub_left μ x))
  have hae : ((ρ_Lp • f_tr : Lp F 1 μ) : E → F) =ᵐ[μ] fun y ↦ ρ y • (f : E → F) (x - y) := by
    filter_upwards [Lp.coeFn_lpSMul (r := 1) ρ_Lp f_tr, hρ_mem.coeFn_toLp, htr.coeFn_toLp]
      with y h1 h2 h3
    rw [h1, Pi.smul_apply', h2, h3]
  rw [mollifyFun, convolution_def]
  calc ‖∫ y : E, lsmul ℝ ℝ (ρ y) ((f : E → F) (x - y)) ∂μ‖
      ≤ ∫ y : E, ‖ρ y • (f : E → F) (x - y)‖ ∂μ := norm_integral_le_integral_norm _
    _ = ∫ y : E, ‖((ρ_Lp • f_tr : Lp F 1 μ) : E → F) y‖ ∂μ :=
        integral_congr_ae (hae.symm.mono fun y hy ↦ congrArg norm hy)
    _ = ‖(ρ_Lp • f_tr : Lp F 1 μ)‖ := by
        rw [Lp.norm_def, eLpNorm_one_eq_lintegral_eNorm
          (Lp.aestronglyMeasurable (ρ_Lp • f_tr : Lp F 1 μ)),
          ← integral_norm_eq_lintegral_eNorm
            (Lp.aestronglyMeasurable (ρ_Lp • f_tr : Lp F 1 μ))]
    _ ≤ ‖ρ_Lp‖ * ‖f_tr‖ := Lp.norm_smul_le (r := 1) ρ_Lp f_tr
    _ = ‖ρ_Lp‖ * ‖f‖ := by rw [hf_tr_norm]

/-- Uniform pointwise operator-norm bound on `fderiv ℝ (mollifyFun φ μ f) x` for any Hölder
conjugate pair `p.HolderConjugate q`: `‖fderiv ℝ (mollifyFun φ μ f) x‖ ≤ C * ‖f‖`. -/
public theorem norm_fderiv_mollifyFun_le (φ : ContDiffBump (0 : E)) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {p q : ENNReal}
    [hpq : p.HolderConjugate q] (μ : Measure E) [μ.IsAddHaarMeasure] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : Lp F p μ) (x : E),
      ‖fderiv ℝ (mollifyFun φ μ f) x‖ ≤ C * ‖f‖ := by
  have : Fact (1 ≤ p) := ⟨hpq.one_le⟩
  have : Fact (1 ≤ q) := ⟨hpq.symm.one_le⟩
  set ρ : E → ℝ := φ.normed μ
  have hρ1 : ContDiff ℝ 1 ρ := φ.contDiff_normed (μ := μ) (n := 1)
  have hdρ_mem : MemLp (fun y : E ↦ ‖fderiv ℝ ρ y‖) q μ :=
    (hρ1.continuous_fderiv one_ne_zero).norm.memLp_of_hasCompactSupport
      ((φ.hasCompactSupport_normed (μ := μ)).fderiv ℝ).norm
  set dρ_Lp : Lp ℝ q μ := hdρ_mem.toLp _
  refine ⟨‖dρ_Lp‖, norm_nonneg dρ_Lp, fun f x ↦ ?_⟩
  refine opNorm_le_bound _ (mul_nonneg (norm_nonneg dρ_Lp) (norm_nonneg f)) fun d ↦ ?_
  rw [fderiv_mollifyFun_apply]
  have htr : MemLp (fun y : E ↦ ‖(f : E → F) (x - y)‖) p μ :=
    ((Lp.memLp f).comp_measurePreserving (Measure.measurePreserving_sub_left μ x)).norm
  set f_tr : Lp ℝ p μ := htr.toLp _
  have hf_tr_norm : ‖f_tr‖ = ‖f‖ := by
    rw [Lp.norm_def, Lp.norm_def]
    congr 1
    exact (eLpNorm_congr_ae htr.coeFn_toLp).trans
      ((eLpNorm_norm (fun y : E ↦ (f : E → F) (x - y))
        ((Lp.aestronglyMeasurable f).comp_quasiMeasurePreserving
          (Measure.measurePreserving_sub_left μ x).quasiMeasurePreserving)).trans
        (eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable f)
          (Measure.measurePreserving_sub_left μ x)))
  have hsub_int : Integrable (fun y : E ↦ ‖fderiv ℝ ρ y‖ * ‖(f : E → F) (x - y)‖) μ :=
    memLp_one_iff_integrable.mp (hdρ_mem.mul htr)
  have hint_shift : Integrable (fun y : E ↦ ‖fderiv ℝ ρ (x - y)‖ * ‖(f : E → F) y‖) μ := by
    have h1 := hsub_int.comp_sub_left x
    exact h1.congr (Eventually.of_forall fun y ↦ by
      dsimp only [Function.comp_def]; rw [sub_sub_cancel])
  have hae : ((dρ_Lp • f_tr : Lp ℝ 1 μ) : E → ℝ) =ᵐ[μ]
      fun y ↦ ‖fderiv ℝ ρ y‖ * ‖(f : E → F) (x - y)‖ := by
    filter_upwards [Lp.coeFn_lpSMul (r := 1) dρ_Lp f_tr, hdρ_mem.coeFn_toLp, htr.coeFn_toLp]
      with y h1 h2 h3
    rw [h1, Pi.smul_apply', smul_eq_mul, h2, h3]
  calc ‖∫ y : E, fderiv ℝ ρ (x - y) d • (f : E → F) y ∂μ‖
      ≤ ∫ y : E, ‖fderiv ℝ ρ (x - y) d • (f : E → F) y‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ y : E, (‖fderiv ℝ ρ (x - y)‖ * ‖(f : E → F) y‖) * ‖d‖ ∂μ := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (hint_shift.mul_const ‖d‖) (Eventually.of_forall fun y ↦ ?_)
        dsimp only
        rw [norm_smul, Real.norm_eq_abs]
        calc |fderiv ℝ ρ (x - y) d| * ‖(f : E → F) y‖
            ≤ (‖fderiv ℝ ρ (x - y)‖ * ‖d‖) * ‖(f : E → F) y‖ :=
              mul_le_mul_of_nonneg_right ((fderiv ℝ ρ (x - y)).le_opNorm d) (norm_nonneg _)
          _ = (‖fderiv ℝ ρ (x - y)‖ * ‖(f : E → F) y‖) * ‖d‖ := by ring
    _ = (∫ y : E, ‖fderiv ℝ ρ (x - y)‖ * ‖(f : E → F) y‖ ∂μ) * ‖d‖ := integral_mul_const _ _
    _ = (∫ y : E, ‖fderiv ℝ ρ y‖ * ‖(f : E → F) (x - y)‖ ∂μ) * ‖d‖ := by
        congr 1
        have hcov := integral_sub_left_eq_self
          (fun y : E ↦ ‖fderiv ℝ ρ y‖ * ‖(f : E → F) (x - y)‖) μ x
        exact (integral_congr_ae (Eventually.of_forall fun y ↦ by
          simp only [sub_sub_cancel])).trans hcov
    _ = (∫ y : E, ‖((dρ_Lp • f_tr : Lp ℝ 1 μ) : E → ℝ) y‖ ∂μ) * ‖d‖ := by
        congr 1
        refine integral_congr_ae (hae.mono fun y hy ↦ ?_)
        dsimp only at hy ⊢
        rw [hy, Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    _ = ‖(dρ_Lp • f_tr : Lp ℝ 1 μ)‖ * ‖d‖ := by
        congr 1
        rw [Lp.norm_def, eLpNorm_one_eq_lintegral_eNorm
          (Lp.aestronglyMeasurable (dρ_Lp • f_tr : Lp ℝ 1 μ)),
          ← integral_norm_eq_lintegral_eNorm
            (Lp.aestronglyMeasurable (dρ_Lp • f_tr : Lp ℝ 1 μ))]
    _ ≤ (‖dρ_Lp‖ * ‖f_tr‖) * ‖d‖ :=
        mul_le_mul_of_nonneg_right (Lp.norm_smul_le (r := 1) dρ_Lp f_tr) (norm_nonneg _)
    _ = ‖dρ_Lp‖ * ‖f‖ * ‖d‖ := by rw [hf_tr_norm]

/-- Pointwise subtraction linearity of `mollifyFun φ μ`. -/
public theorem mollifyFun_sub (φ : ContDiffBump (0 : E)) {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {p : ENNReal} [Fact (1 ≤ p)] (μ : Measure E) [μ.IsAddHaarMeasure]
    (f g : Lp F p μ) :
    mollifyFun φ μ (f - g) = mollifyFun φ μ f - mollifyFun φ μ g := by
  ext x
  have hi_f : Integrable (fun y : E ↦ lsmul ℝ ℝ (φ.normed μ y) ((f : E → F) (x - y))) μ :=
    ((φ.hasCompactSupport_normed (μ := μ)).convolutionExists_left (lsmul ℝ ℝ)
      (φ.contDiff_normed (μ := μ) (n := 0)).continuous
      ((Lp.memLp f).locallyIntegrable Fact.out) x).integrable
  have hi_g : Integrable (fun y : E ↦ lsmul ℝ ℝ (φ.normed μ y) ((g : E → F) (x - y))) μ :=
    ((φ.hasCompactSupport_normed (μ := μ)).convolutionExists_left (lsmul ℝ ℝ)
      (φ.contDiff_normed (μ := μ) (n := 0)).continuous
      ((Lp.memLp g).locallyIntegrable Fact.out) x).integrable
  rw [Pi.sub_apply, mollifyFun, mollifyFun, mollifyFun, convolution_def, convolution_def,
    convolution_def, ← integral_sub hi_f hi_g]
  refine integral_congr_ae ?_
  have hae := (Measure.measurePreserving_sub_left μ x).quasiMeasurePreserving.ae (Lp.coeFn_sub f g)
  filter_upwards [hae] with y hy
  simp only [lsmul_apply]
  rw [hy, Pi.sub_apply, smul_sub]

/-- Continuity of `f ↦ mollifyFun φ μ f x` on `L^p(E, μ; F)` at any fixed point `x ∈ E`. -/
public theorem continuous_mollifyFun_eval (φ : ContDiffBump (0 : E)) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {p : ENNReal} [Fact (1 ≤ p)]
    (μ : Measure E) [μ.IsAddHaarMeasure] (x : E) :
    Continuous (fun f : Lp F p μ ↦ mollifyFun φ μ f x) := by
  have : p.HolderConjugate p.conjExponent := ENNReal.HolderConjugate.conjExponent Fact.out
  obtain ⟨C_u, hCu_nn, hCu⟩ := norm_mollifyFun_le (F := F) (p := p) (q := p.conjExponent) φ μ
  refine (LipschitzWith.of_dist_le_mul (K := C_u.toNNReal) fun f g ↦ ?_).continuous
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hCu_nn, ← Pi.sub_apply,
    ← mollifyFun_sub φ μ f g]
  exact hCu (f - g) x

/-- Continuity of `f ↦ fderiv ℝ (mollifyFun φ μ f) x` on `L^p(E, μ; F)` at any fixed point
`x ∈ E`. -/
public theorem continuous_fderiv_mollifyFun_eval (φ : ContDiffBump (0 : E)) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {p : ENNReal} [Fact (1 ≤ p)]
    (μ : Measure E) [μ.IsAddHaarMeasure] (x : E) :
    Continuous (fun f : Lp F p μ ↦ fderiv ℝ (mollifyFun φ μ f) x) := by
  have : p.HolderConjugate p.conjExponent := ENNReal.HolderConjugate.conjExponent Fact.out
  obtain ⟨C_du, hCdu_nn, hCdu⟩ :=
    norm_fderiv_mollifyFun_le (F := F) (p := p) (q := p.conjExponent) φ μ
  refine (LipschitzWith.of_dist_le_mul (K := C_du.toNNReal) fun f g ↦ ?_).continuous
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hCdu_nn]
  have hdf := (((contDiff_mollifyFun φ μ f).of_le (by simp)).differentiable
    one_ne_zero x).hasFDerivAt
  have hdg := (((contDiff_mollifyFun φ μ g).of_le (by simp)).differentiable
    one_ne_zero x).hasFDerivAt
  have hsub := hdf.sub hdg
  rw [← mollifyFun_sub φ μ f g] at hsub
  rw [← hsub.fderiv]
  exact hCdu (f - g) x

end MollifierLp

/-! ### Expanding Spatial Cutoffs `χ_R` with `O(R⁻¹)` Gradient Decay -/

section SpatialCutoffBasic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [HasContDiffBump E]

/-- Expanding smooth radial spatial cutoff `χ_R(x)` for `R > 0`: equals `1` on
`closedBall 0 R` and vanishes outside `ball 0 (2 * R)`. -/
@[expose] public def cutoffFun (R : ℝ) (x : E) : ℝ :=
  (⟨1, 2, one_pos, one_lt_two⟩ : ContDiffBump (0 : E)) (R⁻¹ • x)

/-- Smoothness `ContDiff ℝ ∞ (cutoffFun R)` of the spatial cutoff. -/
public theorem contDiff_cutoffFun (R : ℝ) : ContDiff ℝ ∞ (cutoffFun (E := E) R) :=
  (⟨1, 2, one_pos, one_lt_two⟩ : ContDiffBump (0 : E)).contDiff.comp (contDiff_const_smul R⁻¹)

/-- Nonnegativity `0 ≤ cutoffFun R x`. -/
public theorem cutoffFun_nonneg (R : ℝ) (x : E) : 0 ≤ cutoffFun R x :=
  (⟨1, 2, one_pos, one_lt_two⟩ : ContDiffBump (0 : E)).nonneg

/-- Upper bound `cutoffFun R x ≤ 1`. -/
public theorem cutoffFun_le_one (R : ℝ) (x : E) : cutoffFun R x ≤ 1 :=
  (⟨1, 2, one_pos, one_lt_two⟩ : ContDiffBump (0 : E)).le_one

/-- `cutoffFun R x = 1` whenever `‖x‖ ≤ R` and `0 < R`. -/
public theorem cutoffFun_eq_one_of_norm_le {R : ℝ} (hR : 0 < R) {x : E} (hx : ‖x‖ ≤ R) :
    cutoffFun R x = 1 := by
  let b : ContDiffBump (0 : E) := ⟨1, 2, one_pos, one_lt_two⟩
  have hmem : R⁻¹ • x ∈ closedBall (0 : E) b.rIn := by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity)]
    change R⁻¹ * ‖x‖ ≤ 1
    exact (inv_mul_le_iff₀ hR).mpr (by linarith)
  exact b.one_of_mem_closedBall hmem

/-- `cutoffFun R x = 0` whenever `2 * R ≤ ‖x‖` and `0 < R`. -/
public theorem cutoffFun_eq_zero_of_norm_ge {R : ℝ} (hR : 0 < R) {x : E} (hx : 2 * R ≤ ‖x‖) :
    cutoffFun R x = 0 := by
  let b : ContDiffBump (0 : E) := ⟨1, 2, one_pos, one_lt_two⟩
  have hnot : R⁻¹ • x ∉ Function.support b := by
    rw [b.support_eq, mem_ball_zero_iff]
    change ¬ ‖R⁻¹ • x‖ < 2
    rw [norm_smul, Real.norm_of_nonneg (by positivity), not_lt]
    exact (le_inv_mul_iff₀ hR).mpr (by linarith)
  exact Function.notMem_support.mp hnot

/-- `fderiv ℝ (cutoffFun R) x = 0` inside the inner ball `‖x‖ < R` (for `0 < R`). -/
public theorem fderiv_cutoffFun_eq_zero_of_norm_lt {R : ℝ} (hR : 0 < R) {x : E} (hx : ‖x‖ < R) :
    fderiv ℝ (cutoffFun R) x = 0 := by
  have hev : cutoffFun R =ᶠ[𝓝 x] fun _ : E ↦ (1 : ℝ) := by
    filter_upwards [isOpen_ball.mem_nhds (show x ∈ ball (0 : E) R by
      rwa [mem_ball_zero_iff])] with y hy
    rw [mem_ball_zero_iff] at hy
    exact cutoffFun_eq_one_of_norm_le hR hy.le
  rw [hev.fderiv_eq, fderiv_const_apply]

end SpatialCutoffBasic

section SpatialCutoffFiniteDim

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Compact support of `cutoffFun R` for `R ≠ 0`. -/
public theorem hasCompactSupport_cutoffFun {R : ℝ} (hR : R ≠ 0) :
    HasCompactSupport (cutoffFun (E := E) R) :=
  (⟨1, 2, one_pos, one_lt_two⟩ : ContDiffBump (0 : E)).hasCompactSupport.comp_smul
    (inv_ne_zero hR)

/-- Uniform gradient bound `‖fderiv ℝ (cutoffFun R) x‖ ≤ C_χ * R⁻¹` with `C_χ` depending only
on `E`. -/
public theorem exists_fderiv_cutoffFun_uniform_bound :
    ∃ C_χ : ℝ, 0 ≤ C_χ ∧ ∀ {R : ℝ}, 0 < R → ∀ x : E,
      ‖fderiv ℝ (cutoffFun R) x‖ ≤ C_χ * R⁻¹ := by
  let b : ContDiffBump (0 : E) := ⟨1, 2, one_pos, one_lt_two⟩
  have hd_cont : Continuous (fderiv ℝ (b : E → ℝ)) :=
    (b.contDiff (n := 1)).continuous_fderiv one_ne_zero
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : E) 2).exists_bound_of_continuousOn
    hd_cont.continuousOn
  refine ⟨max B 0, le_max_right _ _, fun {R} hR x ↦ ?_⟩
  have hd_unit : ∀ z : E, ‖fderiv ℝ (b : E → ℝ) z‖ ≤ max B 0 := fun z ↦ by
    by_cases hz : z ∈ closedBall (0 : E) 2
    · exact (hB z hz).trans (le_max_left _ _)
    · have hnot : z ∉ tsupport (b : E → ℝ) := by
        intro hm
        have hsub : tsupport (b : E → ℝ) ⊆ closedBall 0 2 :=
          closure_minimal (b.support_eq.subset.trans ball_subset_closedBall) isClosed_closedBall
        exact hz (hsub hm)
      have h0 : fderiv ℝ (b : E → ℝ) z = 0 :=
        image_eq_zero_of_notMem_tsupport (fun hm ↦ hnot (tsupport_fderiv_subset ℝ hm))
      rw [h0, norm_zero]
      exact le_max_right _ _
  have hcomp : HasFDerivAt (cutoffFun R)
      ((fderiv ℝ (b : E → ℝ) (R⁻¹ • x)).comp (R⁻¹ • ContinuousLinearMap.id ℝ E)) x :=
    ((b.contDiff (n := 1)).differentiable one_ne_zero (R⁻¹ • x)).hasFDerivAt.comp x
      ((hasFDerivAt_id x).const_smul R⁻¹)
  rw [hcomp.fderiv]
  refine opNorm_le_bound _ (mul_nonneg (le_max_right _ _) (by positivity)) fun v ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply, map_smul,
    norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ R⁻¹)]
  calc R⁻¹ * ‖fderiv ℝ (b : E → ℝ) (R⁻¹ • x) v‖
      ≤ R⁻¹ * (max B 0 * ‖v‖) :=
        mul_le_mul_of_nonneg_left
          ((le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (hd_unit _) (norm_nonneg _)))
          (by positivity)
    _ = max B 0 * R⁻¹ * ‖v‖ := by ring

end SpatialCutoffFiniteDim

/-! ### Cutoff Energy Convergence, Divergence-by-Parts Identity, and Annulus Tail Bound -/

section SpatialCutoffEnergy

/-- Dominated convergence for `∫ x, cutoffFun (r i) x * ‖g x‖ ^ 2 ∂μ → ∫ x, ‖g x‖ ^ 2 ∂μ`
along any filter where `r i → ∞`. -/
public theorem tendsto_integral_cutoffFun_mul_norm_sq {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [HasContDiffBump E] [MeasurableSpace E] [OpensMeasurableSpace E]
    [NormedAddCommGroup F] {μ : Measure E} {g : E → F} (hg_meas : AEStronglyMeasurable g μ)
    (hg_int : Integrable (fun x : E ↦ ‖g x‖ ^ 2) μ) {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {r : ι → ℝ} (hr : Tendsto r l atTop) :
    Tendsto (fun i ↦ ∫ x : E, cutoffFun (r i) x * ‖g x‖ ^ 2 ∂μ) l
      (𝓝 (∫ x : E, ‖g x‖ ^ 2 ∂μ)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun x : E ↦ ‖g x‖ ^ 2)
    (Eventually.of_forall fun i ↦
      ((contDiff_cutoffFun (r i)).continuous.aestronglyMeasurable.mul
        (hg_meas.norm.pow 2)))
    (Eventually.of_forall fun i ↦ Eventually.of_forall fun x ↦ ?_)
    hg_int
    (Eventually.of_forall fun x ↦ ?_)
  · rw [Real.norm_of_nonneg (mul_nonneg (cutoffFun_nonneg _ _) (sq_nonneg _))]
    exact mul_le_of_le_one_left (sq_nonneg _) (cutoffFun_le_one (r i) x)
  · refine tendsto_const_nhds.congr' ?_
    have h_ev := hr.eventually (eventually_ge_atTop (max ‖x‖ 1))
    filter_upwards [h_ev] with i hi
    have hpos : 0 < r i := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) hi)
    have hx_le : ‖x‖ ≤ r i := le_trans (le_max_left _ _) hi
    rw [cutoffFun_eq_one_of_norm_le hpos hx_le, one_mul]

/-- Standalone spatial divergence-by-parts identity on `E`: for any smooth compactly supported
cutoff `χ ∈ C_c^∞(E; ℝ)`, any smooth field `u ∈ C^∞(E; F)` valued in a real inner product space,
and any continuous weakly divergence-free vector field `w : E → E`,
`∫ x, χ x * (2 * ⟪u x, -fderiv ℝ u x (w x)⟫_ℝ) ∂μ = ∫ x, fderiv ℝ χ x (w x) * ‖u x‖ ^ 2 ∂μ`. -/
public theorem integral_cutoff_inner_fderiv_eq {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {μ : Measure E} [IsFiniteMeasureOnCompacts μ]
    {χ : E → ℝ} (hχ_cd : ContDiff ℝ ∞ χ) (hχ_cs : HasCompactSupport χ)
    {u : E → F} (hu_cd : ContDiff ℝ ∞ u)
    {w : E → E} (hw_cont : Continuous w) (hdiv : TauCeti.PDE.IsWeakDivergenceFreeOn μ ⊤ w) :
    (∫ x : E, χ x * (2 * ⟪u x, -fderiv ℝ u x (w x)⟫_ℝ) ∂μ) =
      ∫ x : E, fderiv ℝ χ x (w x) * ‖u x‖ ^ 2 ∂μ := by
  let φ_fn : E → ℝ := fun x ↦ χ x * ‖u x‖ ^ 2
  have hsq_cd : ContDiff ℝ ∞ (fun x : E ↦ ‖u x‖ ^ 2) := by
    have heq_sq : (fun x : E ↦ ‖u x‖ ^ 2) = fun x : E ↦ ⟪u x, u x⟫_ℝ :=
      funext fun x ↦ (real_inner_self_eq_norm_sq (u x)).symm
    rw [heq_sq]
    exact (contDiff_inner (𝕜 := ℝ)).comp (hu_cd.prodMk hu_cd)
  have hφ_cd : ContDiff ℝ ∞ φ_fn := hχ_cd.mul hsq_cd
  have hφ_cs : HasCompactSupport φ_fn := hχ_cs.mul_right
  let φ_test : 𝓓((⊤ : Opens E), ℝ) := ⟨φ_fn, hφ_cd, hφ_cs, subset_univ _⟩
  have horth : ∫ x : E, ⟪∇ (φ_test : E → ℝ) x, w x⟫_ℝ ∂μ = 0 :=
    hdiv.integral_gradient_inner_eq_zero φ_test
  have hfderiv_φ : ∀ x : E,
      fderiv ℝ φ_fn x (w x) =
        fderiv ℝ χ x (w x) * ‖u x‖ ^ 2 +
          χ x * (2 * ⟪u x, fderiv ℝ u x (w x)⟫_ℝ) := fun x ↦ by
    have hd_χ : HasFDerivAt χ (fderiv ℝ χ x) x :=
      (hχ_cd.of_le (by simp) |>.differentiable one_ne_zero x).hasFDerivAt
    have hd_u : HasFDerivAt u (fderiv ℝ u x) x :=
      (hu_cd.of_le (by simp) |>.differentiable one_ne_zero x).hasFDerivAt
    have hd_sq : HasFDerivAt (fun y : E ↦ ‖u y‖ ^ 2)
        ((innerSL ℝ (u x)).comp (fderiv ℝ u x) +
          (innerSL ℝ (u x)).comp (fderiv ℝ u x)) x := by
      have hd_in := hd_u.inner ℝ hd_u
      have heq_fn : (fun y : E ↦ ⟪u y, u y⟫_ℝ) = fun y : E ↦ ‖u y‖ ^ 2 :=
        funext fun y ↦ real_inner_self_eq_norm_sq (u y)
      rw [heq_fn] at hd_in
      refine hd_in.congr_fderiv ?_
      ext d
      simp [real_inner_comm _ (u x)]
    have hd_prod := hd_χ.mul hd_sq
    change fderiv ℝ (χ * fun y : E ↦ ‖u y‖ ^ 2) x (w x) = _
    rw [hd_prod.fderiv]
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      smul_eq_mul]
    ring
  have hi_t1 : Integrable (fun x : E ↦ fderiv ℝ χ x (w x) * ‖u x‖ ^ 2) μ := by
    have hcont1 : Continuous (fun x : E ↦ fderiv ℝ χ x (w x) * ‖u x‖ ^ 2) :=
      (((hχ_cd.of_le (by simp)).continuous_fderiv one_ne_zero).clm_apply hw_cont).mul
        hsq_cd.continuous
    have hcs1 : HasCompactSupport (fun x : E ↦ fderiv ℝ χ x (w x) * ‖u x‖ ^ 2) :=
      HasCompactSupport.of_support_subset_isCompact hχ_cs.isCompact fun x hx ↦ by
        simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or] at hx
        by_contra hnot
        have h0 : fderiv ℝ χ x = 0 :=
          image_eq_zero_of_notMem_tsupport (fun hm ↦ hnot (tsupport_fderiv_subset ℝ hm))
        exact hx.1 (by rw [h0, zero_apply])
    exact hcont1.integrable_of_hasCompactSupport hcs1
  have hi_t2 : Integrable (fun x : E ↦ χ x * (2 * ⟪u x, fderiv ℝ u x (w x)⟫_ℝ)) μ := by
    have hcont2 : Continuous (fun x : E ↦ χ x * (2 * ⟪u x, fderiv ℝ u x (w x)⟫_ℝ)) :=
      hχ_cd.continuous.mul <| continuous_const.mul <|
        hu_cd.continuous.inner (((hu_cd.of_le (by simp)).continuous_fderiv one_ne_zero).clm_apply
          hw_cont)
    exact hcont2.integrable_of_hasCompactSupport hχ_cs.mul_right
  have hpt : ∀ x : E, ⟪∇ (φ_test : E → ℝ) x, w x⟫_ℝ =
      fderiv ℝ χ x (w x) * ‖u x‖ ^ 2 + χ x * (2 * ⟪u x, fderiv ℝ u x (w x)⟫_ℝ) := fun x ↦ by
    rw [inner_gradient_left]
    exact hfderiv_φ x
  simp_rw [hpt] at horth
  rw [integral_add hi_t1 hi_t2] at horth
  have hneg_eq : (∫ x : E, χ x * (2 * ⟪u x, -fderiv ℝ u x (w x)⟫_ℝ) ∂μ) =
      -∫ x : E, χ x * (2 * ⟪u x, fderiv ℝ u x (w x)⟫_ℝ) ∂μ := by
    rw [← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [inner_neg_right]
    ring
  rw [hneg_eq]
  linarith

/-- Annulus tail decay bound for the radial cutoff derivative `fderiv ℝ (cutoffFun R)`:
if `‖w x‖ ≤ C₀ + K * ‖x‖` and `‖fderiv ℝ (cutoffFun R) x‖ ≤ C_χ * R⁻¹` for `R > 0`, then
`|∫ x, fderiv ℝ (cutoffFun R) x (w x) * ‖u x‖ ^ 2 ∂μ| ≤
  (C_χ * (R⁻¹ * C₀ + 2 * K)) * ∫ x in (ball 0 R)ᶜ, ‖u x‖ ^ 2 ∂μ`. -/
public theorem abs_integral_fderiv_cutoffFun_mul_norm_sq_le {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E]
    [NormedAddCommGroup F] {μ : Measure E} {R : ℝ} (hR : 0 < R) {u : E → F}
    (hu_int : Integrable (fun x : E ↦ ‖u x‖ ^ 2) μ) {w : E → E} {C₀ K : ℝ}
    (hC₀ : 0 ≤ C₀) (hK : 0 ≤ K) (hw_bound : ∀ x : E, ‖w x‖ ≤ C₀ + K * ‖x‖) {C_χ : ℝ}
    (hCχ : 0 ≤ C_χ) (hdχ : ∀ x : E, ‖fderiv ℝ (cutoffFun R) x‖ ≤ C_χ * R⁻¹) :
    |∫ x : E, fderiv ℝ (cutoffFun R) x (w x) * ‖u x‖ ^ 2 ∂μ| ≤
      (C_χ * (R⁻¹ * C₀ + 2 * K)) * ∫ x in (ball (0 : E) R)ᶜ, ‖u x‖ ^ 2 ∂μ := by
  set C_R : ℝ := C_χ * (R⁻¹ * C₀ + 2 * K)
  have hCR_nn : 0 ≤ C_R := by positivity
  have hdom : Integrable ((ball (0 : E) R)ᶜ.indicator fun x : E ↦ C_R * ‖u x‖ ^ 2) μ :=
    (hu_int.const_mul C_R).indicator isOpen_ball.measurableSet.compl
  calc |∫ x : E, fderiv ℝ (cutoffFun R) x (w x) * ‖u x‖ ^ 2 ∂μ|
      ≤ ∫ x : E, |fderiv ℝ (cutoffFun R) x (w x) * ‖u x‖ ^ 2| ∂μ :=
        abs_integral_le_integral_abs
    _ ≤ ∫ x : E, (ball (0 : E) R)ᶜ.indicator (fun y ↦ C_R * ‖u y‖ ^ 2) x ∂μ := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _) hdom
          (Eventually.of_forall fun x ↦ ?_)
        dsimp only
        by_cases hx_in : x ∈ ball (0 : E) R
        · rw [mem_ball_zero_iff] at hx_in
          rw [fderiv_cutoffFun_eq_zero_of_norm_lt hR hx_in, zero_apply, zero_mul, abs_zero]
          exact indicator_nonneg (fun _ _ ↦ mul_nonneg hCR_nn (sq_nonneg _)) x
        · rw [indicator_of_mem hx_in]
          by_cases hx_gt : 2 * R < ‖x‖
          · have hev : cutoffFun R =ᶠ[𝓝 x] fun _ : E ↦ (0 : ℝ) := by
              have hop : IsOpen {y : E | 2 * R < ‖y‖} :=
                isOpen_lt continuous_const continuous_norm
              filter_upwards [hop.mem_nhds hx_gt] with y hy
              exact cutoffFun_eq_zero_of_norm_ge hR (le_of_lt hy)
            rw [hev.fderiv_eq, fderiv_const_apply, zero_apply, zero_mul, abs_zero]
            exact mul_nonneg hCR_nn (sq_nonneg _)
          · have hx_le : ‖x‖ ≤ 2 * R := not_lt.mp hx_gt
            have hle : |fderiv ℝ (cutoffFun R) x (w x)| ≤ C_R := by
              calc |fderiv ℝ (cutoffFun R) x (w x)|
                  ≤ ‖fderiv ℝ (cutoffFun R) x‖ * ‖w x‖ := (fderiv ℝ (cutoffFun R) x).le_opNorm _
                _ ≤ (C_χ * R⁻¹) * (C₀ + K * (2 * R)) :=
                    mul_le_mul (hdχ x)
                      ((hw_bound x).trans (add_le_add_right
                        (mul_le_mul_of_nonneg_left hx_le hK) C₀))
                      (norm_nonneg _) (by positivity)
                _ = C_R := by
                    dsimp only [C_R]
                    have hpos : R ≠ 0 := hR.ne'
                    field_simp [hpos]
            rw [abs_mul, abs_of_nonneg (sq_nonneg ‖u x‖)]
            exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
    _ = C_R * ∫ x in (ball (0 : E) R)ᶜ, ‖u x‖ ^ 2 ∂μ := by
        rw [integral_indicator isOpen_ball.measurableSet.compl, integral_const_mul]

end SpatialCutoffEnergy

end PaperLib.Analysis.PDE.BesovTransport

end
