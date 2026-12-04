/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.StokesOseenExterior.TruncatedStokes.HalfSpaceCalculus

import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Fourier.Continuous

/-!
# Inverse Fourier Plancherel, Smooth Slice Decay, and Half-Space $L^2$ Boundary Limits

Provides the general Euclidean inverse Fourier Plancherel theorem, tangential Schwartz slice
calculus with arbitrary-order frequency decay and normal Lipschitz continuity, and the $L^2$
boundary-limit theorem for three-dimensional half-space Hardy--Mihlin boundary-layer operators:

## Main declarations
1. `norm_exp_two_pi_I_inner`, `invFourierFun`, `invFourierFun_apply`,
   `invFourierFun_eq_fourierInv`, `invFourierFun_eq_fourier_neg`, and `plancherel_invFourier`:
   pointwise inverse Fourier integral and $L^1 \cap L^2$ Plancherel identity on any
   finite-dimensional real inner product space $V$.
2. `horizSlice`, `horizSlice_apply`, `horizSliceSchwartz`, `horizSliceSchwartz_apply`,
   `invFourierFun_fourier_horizSlice`, `fourier_horizSlice_lineDeriv`, and
   `fourier_horizSlice_decay_and_lip`: tangential Schwartz slices of smooth compactly supported
   functions on $\mathbb{R} \times V$, Fourier inversion, tangential directional-derivative
   multipliers, and uniform arbitrary-order decay $(1 + \|\xi'\|^2)^{-n}$ with normal Lipschitz
   continuity.
3. `invFourier2D`, `invFourier2D_apply`, and `blOp3_boundary_limit_L2`: 2D tangential Fourier
   lifts on $\mathbb{R}^3_+$ and the $L^2$ boundary-limit theorem for `blOp3`.

All results are proved unconditionally under standard Lean axioms.

## References

* L. Grafakos, *Classical Fourier Analysis*, 3rd ed., Springer, 2014, doi:10.1007/978-1-4939-1194-3.
* M. E. Taylor, *Partial Differential Equations I*, Springer, 2010, doi:10.1007/978-1-4419-7055-8.
* S. Ukai, *Comm. Pure Appl. Math.* 40 (1987), 611–621, doi:10.1002/cpa.3160400506.
* Y. Shibata and S. Shimizu, *J. Math. Fluid Mech.* 3 (2001), 213–230, doi:10.1007/pl00000970.
-/

noncomputable section

namespace PaperLib.Analysis.StokesOseenExterior.TruncatedStokes

open _root_.MeasureTheory Metric Set Filter TopologicalSpace ContinuousLinearMap TauCeti.PDE
open scoped ContDiff Distributions ENNReal NNReal Topology InnerProductSpace SchwartzMap
open scoped FourierTransform Laplacian LineDeriv

/-! ### Section 1: Pointwise Inverse Fourier Integral and $L^1 \cap L^2$ Plancherel on $V$ -/

section GeneralFourier

/-- Unimodularity of the Fourier character $e^{2\pi i \langle x', \xi' \rangle}$ on any real
inner product space $V$. -/
public lemma norm_exp_two_pi_I_inner {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (x' ξ' : V) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (⟪x', ξ'⟫_ℝ : ℂ))‖ = 1 := by
  rw [Complex.norm_exp]
  have hre : (2 * Real.pi * Complex.I * (⟪x', ξ'⟫_ℝ : ℂ)).re = 0 := by
    simp [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  rw [hre, Real.exp_zero]

/-- Pointwise inverse Fourier integral $x' \mapsto \int_V e^{2\pi i \langle x', \xi' \rangle}
g(\xi')\,d\xi'$ on a real inner product space $V$ with a measure. -/
@[expose] public def invFourierFun {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MeasureSpace V] (g : V → ℂ) (x' : V) : ℂ :=
  ∫ ξ' : V, Complex.exp (2 * Real.pi * Complex.I * (⟪x', ξ'⟫_ℝ : ℂ)) * g ξ'

/-- Evaluation formula for `invFourierFun`. -/
public lemma invFourierFun_apply {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MeasureSpace V] (g : V → ℂ) (x' : V) :
    invFourierFun g x' =
      ∫ ξ' : V, Complex.exp (2 * Real.pi * Complex.I * (⟪x', ξ'⟫_ℝ : ℂ)) * g ξ' := rfl

/-- Vanishing of `invFourierFun` on zero. -/
@[simp] public lemma invFourierFun_zero {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [MeasureSpace V] (x' : V) :
    invFourierFun (0 : V → ℂ) x' = 0 := by simp [invFourierFun]

/-- Negation compatibility of `invFourierFun`. -/
@[simp] public lemma invFourierFun_neg {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [MeasureSpace V] (g : V → ℂ) (x' : V) :
    invFourierFun (-g) x' = -invFourierFun g x' := by
  simp [invFourierFun, integral_neg]

/-- Scalar-multiplication compatibility of `invFourierFun`. -/
@[simp] public lemma invFourierFun_smul {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [MeasureSpace V] (c : ℂ) (g : V → ℂ) (x' : V) :
    invFourierFun (c • g) x' = c * invFourierFun g x' := by
  simp [invFourierFun, mul_left_comm, integral_const_mul]

/-- Agreement of `invFourierFun g` with Mathlib's inverse Fourier integral `𝓕⁻ g`. -/
public lemma invFourierFun_eq_fourierInv {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (g : V → ℂ) (x' : V) :
    invFourierFun g x' = 𝓕⁻ g x' := by
  rw [invFourierFun, Real.fourierInv_eq']
  refine integral_congr_ae (Eventually.of_forall fun ξ' ↦ ?_)
  dsimp only
  rw [real_inner_comm, smul_eq_mul]
  congr 2; push_cast; ring

/-- Agreement of `invFourierFun g` with the forward Fourier transform of $\xi' \mapsto g(-\xi')$. -/
public lemma invFourierFun_eq_fourier_neg {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (g : V → ℂ) (x' : V) :
    invFourierFun g x' = 𝓕 (fun ξ' : V ↦ g (-ξ')) x' := by
  rw [invFourierFun, Real.fourier_eq', ← integral_neg_eq_self]
  refine integral_congr_ae (Eventually.of_forall fun ξ' ↦ ?_)
  dsimp only
  rw [inner_neg_right, real_inner_comm, smul_eq_mul]
  congr 2; push_cast; ring

/-- Plancherel theorem for `invFourierFun` on $L^1(V) \cap L^2(V)$ for any finite-dimensional
real inner product space $V$. -/
public theorem plancherel_invFourier {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {g : V → ℂ}
    (hg1 : Integrable g (volume : Measure V))
    (hg2 : MemLp g 2 (volume : Measure V)) :
    MemLp (invFourierFun g) 2 (volume : Measure V) ∧
      ∫⁻ x' : V, ‖invFourierFun g x'‖ₑ ^ (2 : ℝ) =
        ∫⁻ ξ' : V, ‖g ξ'‖ₑ ^ (2 : ℝ) := by
  have heq : invFourierFun g = 𝓕⁻ g := funext (invFourierFun_eq_fourierInv g)
  rw [heq]
  have hae : ⇑(𝓕⁻ (hg2.toLp g) : Lp ℂ 2 (volume : Measure V)) =ᵐ[volume] 𝓕⁻ g := by
    refine Lp.ae_eq_of_toTemperedDistribution_apply_eq _ hg1.continuous_fourierInv.locallyIntegrable
      fun φ ↦ ?_
    rw [← Lp.fourierInv_toTemperedDistribution_eq]
    exact Lp.fourierInv_toTemperedDistribution_apply _ hg1 hg2.coeFn_toLp φ
  have hnorm : eLpNorm (𝓕⁻ g) 2 (volume : Measure V) = eLpNorm g 2 (volume : Measure V) := by
    rw [← eLpNorm_congr_ae hae, ← eLpNorm_congr_ae hg2.coeFn_toLp,
      ← ENNReal.toReal_eq_toReal_iff' (Lp.eLpNorm_ne_top _) (Lp.eLpNorm_ne_top _),
      ← Lp.norm_def, ← Lp.norm_def]
    exact (Lp.fourierTransformₗᵢ V ℂ).symm.norm_map (hg2.toLp g)
  have hF2 : MemLp (𝓕⁻ g) 2 (volume : Measure V) :=
    memLp_iff.2 (hnorm.trans_lt hg2.eLpNorm_lt_top)
  refine ⟨hF2, ?_⟩
  have hpow := congrArg (fun a : ℝ≥0∞ ↦ a ^ (2 : ℝ)) hnorm
  have h2ne : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal h2ne ENNReal.ofNat_ne_top hF2.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal h2ne ENNReal.ofNat_ne_top hg2.aestronglyMeasurable]
    at hpow
  simp only [ENNReal.toReal_ofNat, one_div] at hpow
  rwa [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0),
    ENNReal.rpow_one, ENNReal.rpow_one] at hpow

end GeneralFourier

/-! ### Section 2: Tangential Schwartz Slices, Decay, and Normal Lipschitz Continuity -/

section SmoothSliceCalculus

/-- Horizontal slice $x' \mapsto (\varphi(t, x') : \mathbb{C})$ of a real-valued function on
$\mathbb{R} \times V$. -/
@[expose] public def horizSlice {V : Type*} (φ : ℝ × V → ℝ) (t : ℝ) (x' : V) : ℂ :=
  (φ (t, x') : ℂ)

/-- Evaluation formula for `horizSlice`. -/
public lemma horizSlice_apply {V : Type*} (φ : ℝ × V → ℝ) (t : ℝ) (x' : V) :
    horizSlice φ t x' = (φ (t, x') : ℂ) := rfl

/-- Vanishing of `horizSlice` on zero. -/
@[simp] public lemma horizSlice_zero {V : Type*} (t : ℝ) (x' : V) :
    horizSlice (0 : ℝ × V → ℝ) t x' = 0 := by simp [horizSlice]

/-- Negation compatibility of `horizSlice`. -/
@[simp] public lemma horizSlice_neg {V : Type*} (φ : ℝ × V → ℝ) (t : ℝ) (x' : V) :
    horizSlice (-φ) t x' = -horizSlice φ t x' := by simp [horizSlice]

/-- Additivity of `horizSlice`. -/
@[simp] public lemma horizSlice_add {V : Type*} (φ ψ : ℝ × V → ℝ) (t : ℝ) (x' : V) :
    horizSlice (φ + ψ) t x' = horizSlice φ t x' + horizSlice ψ t x' := by simp [horizSlice]

/-- Subtraction compatibility of `horizSlice`. -/
@[simp] public lemma horizSlice_sub {V : Type*} (φ ψ : ℝ × V → ℝ) (t : ℝ) (x' : V) :
    horizSlice (φ - ψ) t x' = horizSlice φ t x' - horizSlice ψ t x' := by simp [horizSlice]

/-- Real scalar-multiplication compatibility of `horizSlice`. -/
@[simp] public lemma horizSlice_smul {V : Type*} (c : ℝ) (φ : ℝ × V → ℝ) (t : ℝ) (x' : V) :
    horizSlice (c • φ) t x' = (c : ℂ) * horizSlice φ t x' := by simp [horizSlice]

/-- Continuity of `horizSlice` for continuous functions. -/
@[fun_prop] public lemma continuous_horizSlice {V : Type*} [TopologicalSpace V]
    {φ : ℝ × V → ℝ} (hφ : Continuous φ) (t : ℝ) : Continuous (horizSlice φ t) :=
  Complex.continuous_ofReal.comp (hφ.comp (continuous_const.prodMk continuous_id))

/-- Measurability of `horizSlice` for measurable functions. -/
@[fun_prop] public lemma measurable_horizSlice {V : Type*} [MeasurableSpace V]
    {φ : ℝ × V → ℝ} (hφ : Measurable φ) (t : ℝ) : Measurable (horizSlice φ t) :=
  Complex.continuous_ofReal.measurable.comp (hφ.comp (measurable_const.prodMk measurable_id))

/-- Schwartz-function packaging of the horizontal slice `horizSlice φ t` for any smooth compactly
supported $\varphi : \mathbb{R} \times V \to \mathbb{R}$. -/
public def horizSliceSchwartz {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [ProperSpace V]
    {φ : ℝ × V → ℝ} (hcs : HasCompactSupport φ) (hcd : ContDiff ℝ ∞ φ) (t : ℝ) : 𝓢(V, ℂ) :=
  have hcs_slice : HasCompactSupport (horizSlice φ t) := by
    obtain ⟨R, hR⟩ := hcs.isCompact.isBounded.subset_closedBall (0 : ℝ × V)
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : V) R)
      fun x' hx' ↦ ?_
    have hmem : (t, x') ∈ tsupport φ :=
      subset_tsupport φ (by intro h0; exact hx' (by simp [horizSlice, h0]))
    have hle : ‖(t, x')‖ ≤ R := by simpa [mem_closedBall_zero_iff] using hR hmem
    exact mem_closedBall_zero_iff.mpr ((le_max_right ‖t‖ ‖x'‖).trans hle)
  have hcd_slice : ContDiff ℝ ∞ (horizSlice φ t) :=
    Complex.ofRealCLM.contDiff.comp <| hcd.comp (contDiff_const.prodMk contDiff_id)
  hcs_slice.toSchwartzMap hcd_slice

/-- Evaluation formula for `horizSliceSchwartz`. -/
public lemma horizSliceSchwartz_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [ProperSpace V] {φ : ℝ × V → ℝ} (hcs : HasCompactSupport φ) (hcd : ContDiff ℝ ∞ φ)
    (t : ℝ) (x' : V) :
    horizSliceSchwartz hcs hcd t x' = horizSlice φ t x' := by
  unfold horizSliceSchwartz; rfl

/-- Pointwise Fourier inversion for horizontal slices `horizSlice φ t` of smooth compactly
supported functions on $\mathbb{R} \times V$. -/
public lemma invFourierFun_fourier_horizSlice {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {φ : ℝ × V → ℝ} (hcs : HasCompactSupport φ) (hcd : ContDiff ℝ ∞ φ) (t : ℝ) (x' : V) :
    invFourierFun (𝓕 (horizSlice φ t)) x' = horizSlice φ t x' := by
  have heq : 𝓕 (horizSlice φ t) = ⇑(𝓕 (horizSliceSchwartz hcs hcd t) : 𝓢(V, ℂ)) :=
    (SchwartzMap.fourier_coe (horizSliceSchwartz hcs hcd t)).symm
  rw [invFourierFun_eq_fourierInv, heq, ← SchwartzMap.fourierInv_coe,
    FourierTransform.fourierInv_fourier_eq, horizSliceSchwartz_apply]

private def dirDerivProd {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (w : ℝ × V) (φ : ℝ × V → ℝ) (p : ℝ × V) : ℝ :=
  fderiv ℝ φ p w

private lemma dirDerivProd_props {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (w : ℝ × V) {φ : ℝ × V → ℝ} (hcs : HasCompactSupport φ) (hcd : ContDiff ℝ ∞ φ) :
    HasCompactSupport (dirDerivProd w φ) ∧ ContDiff ℝ ∞ (dirDerivProd w φ) ∧
      tsupport (dirDerivProd w φ) ⊆ tsupport φ := by
  have hsub : tsupport (dirDerivProd w φ) ⊆ tsupport φ := by
    refine closure_minimal (fun p hp ↦ ?_) isClosed_closure
    by_contra hnot
    have hev : φ =ᶠ[𝓝 p] 0 := by
      filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hnot] with q hq
      exact image_eq_zero_of_notMem_tsupport hq
    exact hp (by simp [dirDerivProd, hev.fderiv_eq])
  have hcs' : HasCompactSupport (dirDerivProd w φ) :=
    HasCompactSupport.of_support_subset_isCompact hcs.isCompact ((subset_tsupport _).trans hsub)
  have hcd' : ContDiff ℝ ∞ (dirDerivProd w φ) :=
    (ContinuousLinearMap.apply ℝ ℝ w).contDiff.comp (hcd.fderiv_right (by simp))
  exact ⟨hcs', hcd', hsub⟩

private lemma horizSliceSchwartz_dirDerivTang {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [ProperSpace V] {φ : ℝ × V → ℝ} (hcs : HasCompactSupport φ) (hcd : ContDiff ℝ ∞ φ)
    (v : V) (t : ℝ) :
    horizSliceSchwartz (dirDerivProd_props (0, v) hcs hcd).1
        (dirDerivProd_props (0, v) hcs hcd).2.1 t =
      LineDeriv.lineDerivOp v (horizSliceSchwartz hcs hcd t) := by
  ext x'
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, horizSliceSchwartz_apply, horizSlice_apply]
  have hφd : HasFDerivAt φ (fderiv ℝ φ (t, x')) (t, x') :=
    (hcd.differentiable (by simp) (t, x')).hasFDerivAt
  have hcomp : HasFDerivAt (fun y' : V ↦ horizSliceSchwartz hcs hcd t y')
      (Complex.ofRealCLM.comp ((fderiv ℝ φ (t, x')).comp (ContinuousLinearMap.inr ℝ ℝ V))) x' := by
    have hEq : (fun y' : V ↦ horizSliceSchwartz hcs hcd t y') = fun y' ↦ (φ (t, y') : ℂ) :=
      funext fun y' ↦ by rw [horizSliceSchwartz_apply, horizSlice_apply]
    rw [hEq]
    exact Complex.ofRealCLM.hasFDerivAt.comp x'
      (hφd.comp x' ((hasFDerivAt_const t x').prodMk (hasFDerivAt_id x')))
  rw [hcomp.fderiv]
  simp [dirDerivProd]

/-- Tangential directional derivative identity on the Fourier side: for any smooth compactly
supported $\varphi : \mathbb{R} \times V \to \mathbb{R}$ and $v \in V$,
$\mathcal{F}((\partial_{(0,v)}\varphi)(t, \cdot))(\xi') =
2\pi i \langle \xi', v \rangle \mathcal{F}(\varphi(t, \cdot))(\xi')$. -/
public lemma fourier_horizSlice_lineDeriv {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {φ : ℝ × V → ℝ} (hcs : HasCompactSupport φ) (hcd : ContDiff ℝ ∞ φ)
    (v : V) (t : ℝ) (ξ' : V) :
    𝓕 (horizSlice (fun p : ℝ × V ↦ fderiv ℝ φ p (0, v)) t) ξ' =
      (2 * Real.pi * Complex.I * (⟪ξ', v⟫_ℝ : ℂ)) * 𝓕 (horizSlice φ t) ξ' := by
  have hline := horizSliceSchwartz_dirDerivTang hcs hcd v t
  have h := congrArg (fun S : 𝓢(V, ℂ) ↦ S ξ') (congrArg (𝓕 : 𝓢(V, ℂ) → 𝓢(V, ℂ)) hline)
  rw [SchwartzMap.fourier_lineDerivOp_eq] at h
  have hgt : Function.HasTemperateGrowth (fun ξ : V ↦ ⟪ξ, v⟫_ℝ) :=
    ((innerSL ℝ).flip v).hasTemperateGrowth
  rw [SchwartzMap.fourier_coe, smul_apply, SchwartzMap.smulLeftCLM_apply_apply hgt,
    SchwartzMap.fourier_coe] at h
  simp only [smul_eq_mul, Complex.real_smul] at h
  have hL : ⇑(horizSliceSchwartz (dirDerivProd_props (0, v) hcs hcd).1
      (dirDerivProd_props (0, v) hcs hcd).2.1 t) =
      horizSlice (fun p : ℝ × V ↦ fderiv ℝ φ p (0, v)) t :=
    funext fun x' ↦ horizSliceSchwartz_apply _ _ t x'
  have hR : ⇑(horizSliceSchwartz hcs hcd t) = horizSlice φ t :=
    funext fun x' ↦ horizSliceSchwartz_apply hcs hcd t x'
  rw [hL, hR] at h
  rw [h]; ring

private def oneSubTangLap {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (φ : ℝ × V → ℝ) (p : ℝ × V) : ℝ :=
  let b := stdOrthonormalBasis ℝ V
  φ p - (4 * Real.pi ^ 2)⁻¹ *
    ∑ i : Fin (Module.finrank ℝ V),
      dirDerivProd (0, b i) (dirDerivProd (0, b i) φ) p

private lemma oneSubTangLap_props {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {φ : ℝ × V → ℝ} (hcs : HasCompactSupport φ) (hcd : ContDiff ℝ ∞ φ) :
    HasCompactSupport (oneSubTangLap φ) ∧ ContDiff ℝ ∞ (oneSubTangLap φ) ∧
      tsupport (oneSubTangLap φ) ⊆ tsupport φ := by
  let b := stdOrthonormalBasis ℝ V
  have hterm (i : Fin (Module.finrank ℝ V)) :=
    dirDerivProd_props (0, b i) (dirDerivProd_props (0, b i) hcs hcd).1
      (dirDerivProd_props (0, b i) hcs hcd).2.1
  have hsum_cd : ContDiff ℝ ∞ (fun p : ℝ × V ↦
      ∑ i : Fin (Module.finrank ℝ V), dirDerivProd (0, b i) (dirDerivProd (0, b i) φ) p) :=
    ContDiff.sum fun i _ ↦ (hterm i).2.1
  have hcd' : ContDiff ℝ ∞ (oneSubTangLap φ) :=
    hcd.sub (contDiff_const.mul hsum_cd)
  have hsub : tsupport (oneSubTangLap φ) ⊆ tsupport φ := by
    refine closure_minimal (fun p hp ↦ ?_) isClosed_closure
    by_contra hnot
    have h0 : φ p = 0 := image_eq_zero_of_notMem_tsupport hnot
    have hti : ∀ i : Fin (Module.finrank ℝ V),
        dirDerivProd (0, b i) (dirDerivProd (0, b i) φ) p = 0 := fun i ↦
      image_eq_zero_of_notMem_tsupport fun hmem ↦
        hnot ((dirDerivProd_props (0, b i) hcs hcd).2.2 ((hterm i).2.2 hmem))
    exact hp (by simp [oneSubTangLap, b, h0, hti])
  have hcs' : HasCompactSupport (oneSubTangLap φ) :=
    HasCompactSupport.of_support_subset_isCompact hcs.isCompact ((subset_tsupport _).trans hsub)
  exact ⟨hcs', hcd', hsub⟩

private lemma oneSubTangLap_iter_props {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (n : ℕ) {φ : ℝ × V → ℝ}
    (hcs : HasCompactSupport φ) (hcd : ContDiff ℝ ∞ φ) :
    HasCompactSupport (oneSubTangLap^[n] φ) ∧ ContDiff ℝ ∞ (oneSubTangLap^[n] φ) ∧
      tsupport (oneSubTangLap^[n] φ) ⊆ tsupport φ := by
  induction n with
  | zero => exact ⟨hcs, hcd, Subset.rfl⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have hstep := oneSubTangLap_props ih.1 ih.2.1
    exact ⟨hstep.1, hstep.2.1, hstep.2.2.trans ih.2.2⟩

private lemma horizSliceSchwartz_oneSubTangLap {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {φ : ℝ × V → ℝ}
    (hcs : HasCompactSupport φ) (hcd : ContDiff ℝ ∞ φ) (t : ℝ) :
    horizSliceSchwartz (oneSubTangLap_props hcs hcd).1 (oneSubTangLap_props hcs hcd).2.1 t =
      horizSliceSchwartz hcs hcd t -
        ((4 * Real.pi ^ 2)⁻¹ : ℝ) • Δ (horizSliceSchwartz hcs hcd t) := by
  let b := stdOrthonormalBasis ℝ V
  ext x'
  rw [horizSliceSchwartz_apply, horizSlice_apply, sub_apply, smul_apply,
    horizSliceSchwartz_apply, horizSlice_apply, SchwartzMap.laplacian_eq_sum b,
    sum_apply, oneSubTangLap]
  have hterm (i : Fin (Module.finrank ℝ V)) :
      LineDeriv.lineDerivOp (b i) (LineDeriv.lineDerivOp (b i) (horizSliceSchwartz hcs hcd t)) x' =
        (dirDerivProd (0, b i) (dirDerivProd (0, b i) φ) (t, x') : ℂ) := by
    rw [← horizSliceSchwartz_dirDerivTang hcs hcd (b i) t,
      ← horizSliceSchwartz_dirDerivTang _ _ (b i) t, horizSliceSchwartz_apply, horizSlice_apply]
  simp_rw [hterm]
  simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_sum, b]

private lemma fourier_horizSlice_oneSubTangLap {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {φ : ℝ × V → ℝ} (hcs : HasCompactSupport φ) (hcd : ContDiff ℝ ∞ φ) (t : ℝ) (ξ' : V) :
    𝓕 (horizSlice (oneSubTangLap φ) t) ξ' =
      ((1 + ‖ξ'‖ ^ 2 : ℝ) : ℂ) * 𝓕 (horizSlice φ t) ξ' := by
  have hS := horizSliceSchwartz_oneSubTangLap hcs hcd t
  have hL : 𝓕 (horizSlice (oneSubTangLap φ) t) ξ' =
      𝓕 (horizSliceSchwartz (oneSubTangLap_props hcs hcd).1
        (oneSubTangLap_props hcs hcd).2.1 t) ξ' := by
    rw [show horizSlice (oneSubTangLap φ) t =
        ⇑(horizSliceSchwartz (oneSubTangLap_props hcs hcd).1
          (oneSubTangLap_props hcs hcd).2.1 t) from
      funext fun x' ↦ (horizSliceSchwartz_apply _ _ t x').symm, ← SchwartzMap.fourier_coe]
  have hR : 𝓕 (horizSlice φ t) ξ' = 𝓕 (horizSliceSchwartz hcs hcd t) ξ' := by
    rw [show horizSlice φ t = ⇑(horizSliceSchwartz hcs hcd t) from
      funext fun x' ↦ (horizSliceSchwartz_apply hcs hcd t x').symm, ← SchwartzMap.fourier_coe]
  rw [hL, hR, hS]
  have hlin : 𝓕 (horizSliceSchwartz hcs hcd t -
      ((4 * Real.pi ^ 2)⁻¹ : ℝ) • Δ (horizSliceSchwartz hcs hcd t)) =
      𝓕 (horizSliceSchwartz hcs hcd t) -
        ((4 * Real.pi ^ 2)⁻¹ : ℝ) • 𝓕 (Δ (horizSliceSchwartz hcs hcd t)) := by
    change SchwartzMap.fourierTransformCLM ℝ _ = _
    rw [map_sub, map_smul]; rfl
  rw [hlin, sub_apply, smul_apply, SchwartzMap.fourier_laplacian_apply]
  simp only [Complex.real_smul]
  push_cast
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hpi]
  ring

private lemma fourier_horizSlice_oneSubTangLap_iter {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (n : ℕ) {φ : ℝ × V → ℝ} (hcs : HasCompactSupport φ) (hcd : ContDiff ℝ ∞ φ)
    (t : ℝ) (ξ' : V) :
    𝓕 (horizSlice (oneSubTangLap^[n] φ) t) ξ' =
      (((1 + ‖ξ'‖ ^ 2) ^ n : ℝ) : ℂ) * 𝓕 (horizSlice φ t) ξ' := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have hk := oneSubTangLap_iter_props k hcs hcd
    rw [fourier_horizSlice_oneSubTangLap hk.1 hk.2.1 t ξ', ih]
    push_cast; ring

/-- Uniform rapid tangential frequency decay of arbitrary order $n \in \mathbb{N}$ and Lipschitz
continuity in the normal variable $t$ for $\mathcal{F}(\varphi(t, \cdot))(\xi')$, for any smooth
compactly supported $\varphi : \mathbb{R} \times V \to \mathbb{R}$. -/
public theorem fourier_horizSlice_decay_and_lip {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (n : ℕ) {φ : ℝ × V → ℝ} (hcs : HasCompactSupport φ) (hcd : ContDiff ℝ ∞ φ) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ t : ℝ, ∀ ξ' : V, ‖𝓕 (horizSlice φ t) ξ'‖ ≤ C / (1 + ‖ξ'‖ ^ 2) ^ n) ∧
      (∀ t s : ℝ, ∀ ξ' : V,
        ‖𝓕 (horizSlice φ t) ξ' - 𝓕 (horizSlice φ s) ξ'‖ ≤
          C * |t - s| / (1 + ‖ξ'‖ ^ 2) ^ n) := by
  let φn := oneSubTangLap^[n] φ
  have hφn := oneSubTangLap_iter_props n hcs hcd
  have hφn_dt := dirDerivProd_props ((1 : ℝ), (0 : V)) hφn.1 hφn.2.1
  obtain ⟨R, hR⟩ := hφn.1.isCompact.isBounded.subset_closedBall (0 : ℝ × V)
  obtain ⟨M₀, hM₀⟩ := hφn.1.exists_bound_of_continuous hφn.2.1.continuous
  obtain ⟨M₁, hM₁⟩ := hφn_dt.1.exists_bound_of_continuous hφn_dt.2.1.continuous
  let M : ℝ := max (max M₀ M₁) 0
  have hM_nn : 0 ≤ M := le_max_right _ _
  have hM₀' : ∀ p : ℝ × V, ‖φn p‖ ≤ M := fun p ↦
    (hM₀ p).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hM₁' : ∀ p : ℝ × V, ‖dirDerivProd ((1 : ℝ), (0 : V)) φn p‖ ≤ M := fun p ↦
    (hM₁ p).trans ((le_max_right _ _).trans (le_max_left _ _))
  let Vol : ℝ := (volume (closedBall (0 : V) R)).toReal
  have hsupp_x' : ∀ (r : ℝ) (x' : V), x' ∉ closedBall (0 : V) R → φn (r, x') = 0 :=
    fun r x' hx' ↦ by
      by_contra hne
      have hle : ‖(r, x')‖ ≤ R := by
        simpa [mem_closedBall_zero_iff] using hR (subset_tsupport _ hne)
      exact hx' (mem_closedBall_zero_iff.mpr ((le_max_right ‖r‖ ‖x'‖).trans hle))
  have hint_slice : ∀ r : ℝ, Integrable (horizSlice φn r) (volume : Measure V) := fun r ↦ by
    have heq : horizSlice φn r = ⇑(horizSliceSchwartz hφn.1 hφn.2.1 r) :=
      funext fun x' ↦ (horizSliceSchwartz_apply hφn.1 hφn.2.1 r x').symm
    rw [heq]; exact (horizSliceSchwartz hφn.1 hφn.2.1 r).integrable
  refine ⟨M * Vol, mul_nonneg hM_nn ENNReal.toReal_nonneg, fun t ξ' ↦ ?_, fun t s ξ' ↦ ?_⟩
  · have hpos : 0 < (1 + ‖ξ'‖ ^ 2) ^ n := by positivity
    rw [le_div_iff₀ hpos]
    have hnorm : ‖𝓕 (horizSlice φ t) ξ'‖ * (1 + ‖ξ'‖ ^ 2) ^ n = ‖𝓕 (horizSlice φn t) ξ'‖ := by
      rw [fourier_horizSlice_oneSubTangLap_iter n hcs hcd t ξ', norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hpos.le, mul_comm]
    rw [hnorm]
    calc ‖𝓕 (horizSlice φn t) ξ'‖
        ≤ ∫ x' : V, ‖horizSlice φn t x'‖ := Real.norm_fourier_le_integral_norm _ _
      _ ≤ ∫ x' : V, (closedBall (0 : V) R).indicator (fun _ ↦ M) x' := by
          refine integral_mono (hint_slice t).norm
            ((integrableOn_const (hs := measure_closedBall_lt_top.ne)).integrable_indicator
              measurableSet_closedBall) fun x' ↦ ?_
          by_cases hx' : x' ∈ closedBall (0 : V) R
          · rw [indicator_of_mem hx']; simpa [horizSlice] using hM₀' (t, x')
          · rw [indicator_of_notMem hx', horizSlice, hsupp_x' t x' hx']; simp
      _ = M * Vol := by
          rw [integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul,
            Measure.real, mul_comm]
  · have hpos : 0 < (1 + ‖ξ'‖ ^ 2) ^ n := by positivity
    rw [le_div_iff₀ hpos]
    have hnorm : ‖𝓕 (horizSlice φ t) ξ' - 𝓕 (horizSlice φ s) ξ'‖ * (1 + ‖ξ'‖ ^ 2) ^ n =
        ‖𝓕 (horizSlice φn t) ξ' - 𝓕 (horizSlice φn s) ξ'‖ := by
      rw [fourier_horizSlice_oneSubTangLap_iter n hcs hcd t ξ',
        fourier_horizSlice_oneSubTangLap_iter n hcs hcd s ξ', ← mul_sub, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg hpos.le, mul_comm]
    rw [hnorm]
    have hsub_f : 𝓕 (horizSlice φn t) ξ' - 𝓕 (horizSlice φn s) ξ' =
        𝓕 (fun x' ↦ horizSlice φn t x' - horizSlice φn s x') ξ' :=
      (congrFun ((hint_slice t).fourier_sub (hint_slice s)) ξ').symm
    rw [hsub_f]
    have hlip : ∀ x' : V, ‖horizSlice φn t x' - horizSlice φn s x'‖ ≤ M * |t - s| := fun x' ↦ by
      let g : ℝ → ℝ := fun r ↦ φn (r, x')
      have hg : ∀ r : ℝ, HasDerivAt g (dirDerivProd ((1 : ℝ), (0 : V)) φn (r, x')) r := fun r ↦ by
        have hlin : HasDerivAt (fun u : ℝ ↦ (u, x')) ((1 : ℝ), (0 : V)) r :=
          (hasDerivAt_id r).prodMk (hasDerivAt_const r x')
        exact (hφn.2.1.differentiable (by simp) (r, x')).hasFDerivAt.comp_hasDerivAt r hlin
      have hbd := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun r _ ↦ (hg r).hasDerivWithinAt) (fun r _ ↦ hM₁' (r, x'))
        convex_univ (mem_univ s) (mem_univ t)
      rw [horizSlice, horizSlice, ← Complex.ofReal_sub, Complex.norm_real]
      simpa [g, Real.dist_eq] using hbd
    calc ‖𝓕 (fun x' ↦ horizSlice φn t x' - horizSlice φn s x') ξ'‖
        ≤ ∫ x' : V, ‖horizSlice φn t x' - horizSlice φn s x'‖ :=
          Real.norm_fourier_le_integral_norm _ _
      _ ≤ ∫ x' : V, (closedBall (0 : V) R).indicator (fun _ ↦ M * |t - s|) x' := by
          refine integral_mono ((hint_slice t).sub (hint_slice s)).norm
            ((integrableOn_const (hs := measure_closedBall_lt_top.ne)).integrable_indicator
              measurableSet_closedBall) fun x' ↦ ?_
          by_cases hx' : x' ∈ closedBall (0 : V) R
          · rw [indicator_of_mem hx']; exact hlip x'
          · rw [indicator_of_notMem hx', horizSlice, horizSlice, hsupp_x' t x' hx',
              hsupp_x' s x' hx']; simp
      _ = M * Vol * |t - s| := by
          rw [integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul,
            Measure.real]; ring

end SmoothSliceCalculus

/-! ### Section 3: Half-Space 2D Fourier Lift and $L^2$ Boundary Limit for `blOp3` -/

section BoundaryLimitL2

private lemma prodToHalf3_fst_hl (t : ℝ) (x' : Euc2) : prodToHalf3 (t, x') 2 = t := by
  have h := congrArg Prod.fst (half3ToProd_prodToHalf3 (t, x'))
  rwa [half3ToProd_fst] at h

private lemma measurableEmbedding_prodToHalf3_hl : MeasurableEmbedding prodToHalf3 := by
  rw [prodToHalf3_eq_symm_bt]
  exact half3ToProdEquiv.symm.toHomeomorph.measurableEmbedding

private lemma setLIntegral_halfSpace3_eq_prod_hl (f : Euclid3 → ℝ≥0∞) (_hf : Measurable f) :
    ∫⁻ x in halfSpace3, f x = ∫⁻ z, f (prodToHalf3 z) ∂(μHalf Euc2) :=
  (measurePreserving_prodToHalf3_hs.lintegral_comp_emb measurableEmbedding_prodToHalf3_hl f).symm

private lemma norm_integral_mul_le_lpNorm_two_hl {f g : Euclid3 → ℂ}
    (hf : MemLp f (pQ3 2) μHs3) (hg : MemLp g (pQ3 2) μHs3) :
    ‖∫ x in halfSpace3, f x * g x‖ ≤ lpNorm f (pQ3 2) μHs3 * lpNorm g (pQ3 2) μHs3 := by
  have h2 : pQ3 2 = 2 := pQ3_two
  have hf2 : MemLp f 2 μHs3 := by rwa [h2] at hf
  have hg2 : MemLp g 2 μHs3 := by rwa [h2] at hg
  calc ‖∫ x in halfSpace3, f x * g x‖
      ≤ ∫ x in halfSpace3, ‖f x * g x‖ := norm_integral_le_integral_norm _
    _ = ∫ x in halfSpace3, ‖f x‖ * ‖g x‖ := by simp_rw [norm_mul]
    _ = (∫⁻ x in halfSpace3, ‖f x‖ₑ * ‖g x‖ₑ).toReal := by
        have hlint : ∫⁻ x in halfSpace3, ‖f x‖ₑ * ‖g x‖ₑ =
            ∫⁻ x in halfSpace3, ENNReal.ofReal (‖f x‖ * ‖g x‖) :=
          lintegral_congr fun x ↦ by
            rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm]
        rw [hlint, ← ofReal_integral_eq_lintegral_ofReal (by
            simpa [norm_mul] using (integrable_mul_of_memLp_two_hl hf hg).norm)
            (Eventually.of_forall fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)),
          ENNReal.toReal_ofReal
            (integral_nonneg fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    _ ≤ ((eLpNorm f 2 μHs3) * (eLpNorm g 2 μHs3)).toReal := by
        refine ENNReal.toReal_mono (ENNReal.mul_ne_top hf2.eLpNorm_ne_top hg2.eLpNorm_ne_top) ?_
        have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq μHs3 Real.HolderConjugate.two_two
          hf2.aestronglyMeasurable.eNorm hg2.aestronglyMeasurable.eNorm
        have h2ne : (2 : ℝ≥0∞) ≠ 0 := by norm_num
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal h2ne ENNReal.ofNat_ne_top
            hf2.aestronglyMeasurable,
          eLpNorm_eq_lintegral_rpow_eNorm_toReal h2ne ENNReal.ofNat_ne_top
            hg2.aestronglyMeasurable]
        simpa using hholder
    _ = lpNorm f (pQ3 2) μHs3 * lpNorm g (pQ3 2) μHs3 := by
        rw [ENNReal.toReal_mul]; simp only [lpNorm, h2]

private lemma comp_prodToHalf3_props {φ : Euclid3 → ℝ}
    (hφ : IsSmoothCompactSupportedOn Set.univ φ) :
    HasCompactSupport (φ ∘ prodToHalf3) ∧ ContDiff ℝ ∞ (φ ∘ prodToHalf3) := by
  have heq : φ ∘ prodToHalf3 = φ ∘ half3ToProdEquiv.symm := by
    ext z; simp [prodToHalf3_eq_symm_bt]
  rw [heq]
  exact ⟨hφ.1.comp_homeomorph half3ToProdEquiv.symm.toHomeomorph,
    hφ.2.1.comp half3ToProdEquiv.symm.contDiff⟩

/-- 2D Fourier-multiplier lift
`(y, x') ↦ invFourierFun (ξ' ↦ g y ξ' * 𝓕 (horizSlice (φ ∘ prodToHalf3) 0) ξ') x'` on `Euclid3`. -/
@[expose] public def invFourier2D (g : ℝ → Euc2 → ℂ) (φ : Euclid3 → ℝ) (z : Euclid3) : ℂ :=
  invFourierFun (fun ξ' ↦ g (z 2) ξ' * 𝓕 (horizSlice (φ ∘ prodToHalf3) 0) ξ') (half3ToProd z).2

/-- Evaluation formula for `invFourier2D`. -/
public lemma invFourier2D_apply (g : ℝ → Euc2 → ℂ) (φ : Euclid3 → ℝ) (z : Euclid3) :
    invFourier2D g φ z =
      invFourierFun (fun ξ' ↦ g (z 2) ξ' * 𝓕 (horizSlice (φ ∘ prodToHalf3) 0) ξ')
        (half3ToProd z).2 := rfl

/-- Vanishing of `invFourier2D` on the zero symbol. -/
@[simp] public lemma invFourier2D_zero (φ : Euclid3 → ℝ) (z : Euclid3) :
    invFourier2D (0 : ℝ → Euc2 → ℂ) φ z = 0 := by
  simp [invFourier2D, invFourierFun]

/-- Negation compatibility of `invFourier2D`. -/
@[simp] public lemma invFourier2D_neg (g : ℝ → Euc2 → ℂ) (φ : Euclid3 → ℝ) (z : Euclid3) :
    invFourier2D (-g) φ z = -invFourier2D g φ z := by
  simp [invFourier2D, invFourierFun, neg_mul, mul_neg, integral_neg]

private lemma continuous_fourier_slice_hl {φ : Euclid3 → ℝ}
    (hφ : IsSmoothCompactSupportedOn Set.univ φ) :
    Continuous (fun p : ℝ × Euc2 ↦ 𝓕 (horizSlice (φ ∘ prodToHalf3) p.1) p.2) := by
  have hcomp := comp_prodToHalf3_props hφ
  obtain ⟨Cφ, hCφ_nn, _, hφ_lip⟩ := fourier_horizSlice_decay_and_lip 4 hcomp.1 hcomp.2
  rw [Metric.continuous_iff]
  intro q δ hδ
  have hcont_q : Continuous (fun ξ' ↦ 𝓕 (horizSlice (φ ∘ prodToHalf3) q.1) ξ') := by
    have heq : horizSlice (φ ∘ prodToHalf3) q.1 =
        ⇑(horizSliceSchwartz hcomp.1 hcomp.2 q.1) :=
      funext fun x' ↦ (horizSliceSchwartz_apply hcomp.1 hcomp.2 q.1 x').symm
    rw [heq]
    exact (horizSliceSchwartz hcomp.1 hcomp.2 q.1).integrable.continuous_fourier
  obtain ⟨r₁, hr₁_pos, hball⟩ := Metric.continuousAt_iff.mp (hcont_q.continuousAt (x := q.2))
    (δ / 2) (half_pos hδ)
  let r₂ : ℝ := δ / (2 * (Cφ + 1))
  have hr₂_pos : 0 < r₂ := div_pos hδ (by linarith)
  refine ⟨min r₁ r₂, lt_min hr₁_pos hr₂_pos, fun p hp ↦ ?_⟩
  rw [Prod.dist_eq, max_lt_iff] at hp
  have ht : Cφ * |p.1 - q.1| < δ / 2 := by
    have h1 : |p.1 - q.1| < r₂ := by simpa [Real.dist_eq] using hp.1.trans_le (min_le_right _ _)
    calc Cφ * |p.1 - q.1| ≤ (Cφ + 1) * |p.1 - q.1| := by nlinarith [abs_nonneg (p.1 - q.1)]
      _ < (Cφ + 1) * r₂ := by gcongr
      _ = δ / 2 := by dsimp only [r₂]; field_simp [show Cφ + 1 ≠ 0 by linarith]
  have hξ : ‖𝓕 (horizSlice (φ ∘ prodToHalf3) q.1) p.2 -
      𝓕 (horizSlice (φ ∘ prodToHalf3) q.1) q.2‖ < δ / 2 := by
    simpa [dist_eq_norm] using hball (hp.2.trans_le (min_le_left _ _))
  rw [dist_eq_norm]
  calc ‖𝓕 (horizSlice (φ ∘ prodToHalf3) p.1) p.2 - 𝓕 (horizSlice (φ ∘ prodToHalf3) q.1) q.2‖
      ≤ ‖𝓕 (horizSlice (φ ∘ prodToHalf3) p.1) p.2 - 𝓕 (horizSlice (φ ∘ prodToHalf3) q.1) p.2‖ +
          ‖𝓕 (horizSlice (φ ∘ prodToHalf3) q.1) p.2 - 𝓕 (horizSlice (φ ∘ prodToHalf3) q.1) q.2‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ Cφ * |p.1 - q.1| / (1 + ‖p.2‖ ^ 2) ^ 4 + _ := by gcongr; exact hφ_lip p.1 q.1 p.2
    _ ≤ Cφ * |p.1 - q.1| + _ := by
        gcongr; exact div_le_self (by positivity) (one_le_pow₀ (by nlinarith [sq_nonneg ‖p.2‖]))
    _ < δ := by linarith

private lemma norm_sq_integral_prob_le {w : ℝ → ℝ} (hw_nn : ∀ x, 0 ≤ w x)
    (hw_int : IntegrableOn w (Ioi (0 : ℝ)) volume) (hw_one : ∫ x in Ioi (0 : ℝ), w x = 1)
    {h : ℝ → ℂ} (hh_int : IntegrableOn (fun x ↦ (w x : ℂ) * h x) (Ioi (0 : ℝ)) volume)
    (hh2_int : IntegrableOn (fun x ↦ w x * ‖h x‖ ^ 2) (Ioi (0 : ℝ)) volume) :
    ‖∫ x in Ioi (0 : ℝ), (w x : ℂ) * h x‖ ^ 2 ≤ ∫ x in Ioi (0 : ℝ), w x * ‖h x‖ ^ 2 := by
  have h1 : ‖∫ x in Ioi (0 : ℝ), (w x : ℂ) * h x‖ ≤ ∫ x in Ioi (0 : ℝ), w x * ‖h x‖ := by
    calc ‖∫ x in Ioi (0 : ℝ), (w x : ℂ) * h x‖
        ≤ ∫ x in Ioi (0 : ℝ), ‖(w x : ℂ) * h x‖ := norm_integral_le_integral_norm _
      _ = ∫ x in Ioi (0 : ℝ), w x * ‖h x‖ := by
          refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw_nn x)]
  have h2_int : IntegrableOn (fun x ↦ w x * ‖h x‖) (Ioi (0 : ℝ)) volume := by
    have := hh_int.norm
    exact this.congr (Eventually.of_forall fun x ↦ by
      dsimp only; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw_nn x)])
  let a : ℝ := ∫ x in Ioi (0 : ℝ), w x * ‖h x‖
  have hdiff : 0 ≤ ∫ x in Ioi (0 : ℝ), w x * (‖h x‖ - a) ^ 2 :=
    setIntegral_nonneg measurableSet_Ioi fun x _ ↦ mul_nonneg (hw_nn x) (sq_nonneg _)
  have hexp : ∫ x in Ioi (0 : ℝ), w x * (‖h x‖ - a) ^ 2 =
      (∫ x in Ioi (0 : ℝ), w x * ‖h x‖ ^ 2) - a ^ 2 := by
    have hEq : (fun x ↦ w x * (‖h x‖ - a) ^ 2) =
        fun x ↦ (w x * ‖h x‖ ^ 2 - (2 * a) * (w x * ‖h x‖)) + (a ^ 2) * w x := by
      ext x; ring
    have hsub_int : IntegrableOn (fun x ↦ w x * ‖h x‖ ^ 2 - (2 * a) * (w x * ‖h x‖))
        (Ioi (0 : ℝ)) volume := hh2_int.sub (h2_int.const_mul (2 * a))
    rw [hEq, integral_add hsub_int (hw_int.const_mul (a ^ 2)),
      integral_sub hh2_int (h2_int.const_mul (2 * a)), integral_const_mul, integral_const_mul,
      hw_one]
    change (∫ x in Ioi (0 : ℝ), w x * ‖h x‖ ^ 2) - 2 * a * a + a ^ 2 * 1 = _
    ring
  have ha_sq : a ^ 2 ≤ ∫ x in Ioi (0 : ℝ), w x * ‖h x‖ ^ 2 := by linarith
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans ha_sq

private lemma aestronglyMeasurable_of_continuousOn_null_compl {α : Type*} [TopologicalSpace α]
    [MeasurableSpace α] [BorelSpace α] {μ : Measure α} {U : Set α} (hU : MeasurableSet U)
    (hcompl : μ Uᶜ = 0) {f : α → ℂ} (hf : ContinuousOn f U) :
    AEStronglyMeasurable f μ := by
  refine (hf.aestronglyMeasurable (μ := μ) hU).mono_ac
    (Measure.AbsolutelyContinuous.mk fun s hs h0 ↦ ?_)
  rw [Measure.restrict_apply hs] at h0
  exact measure_mono_null (fun x hx ↦
    (em (x ∈ U)).imp (fun hxU ↦ ⟨hx, hxU⟩) id) (measure_union_null h0 hcompl)

private lemma integrable_one_add_pow4_div {n : ℕ} (hn : 4 ≤ n) :
    Integrable (fun ξ' : Euc2 ↦ (1 + ‖ξ'‖ ^ 4) / (1 + ‖ξ'‖ ^ 2) ^ n)
      (volume : Measure Euc2) := by
  have hint_base : Integrable (fun ξ' : Euc2 ↦ ((1 + ‖ξ'‖ ^ 2) ^ (n - 2))⁻¹)
      (volume : Measure Euc2) :=
    integrable_inv_one_add_norm_sq_pow (V := Euc2) (m := n - 2)
      (by rw [finrank_euclideanSpace_fin]; omega)
  refine (hint_base.const_mul 2).mono'
    ((continuous_const.add (continuous_norm.pow 4)).div
      ((continuous_const.add (continuous_norm.pow 2)).pow n)
      (fun ξ' ↦ ne_of_gt (pow_pos (by positivity : (0 : ℝ) < 1 + ‖ξ'‖ ^ 2) n))).aestronglyMeasurable
    (Eventually.of_forall fun ξ' ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have hnum : 1 + ‖ξ'‖ ^ 4 ≤ 2 * (1 + ‖ξ'‖ ^ 2) ^ 2 := by nlinarith [sq_nonneg ‖ξ'‖]
  have hpos : 0 < (1 + ‖ξ'‖ ^ 2) ^ n := by positivity
  rw [div_le_iff₀ hpos]
  have hpow : ((1 + ‖ξ'‖ ^ 2) ^ (n - 2))⁻¹ * (1 + ‖ξ'‖ ^ 2) ^ n = (1 + ‖ξ'‖ ^ 2) ^ 2 := by
    have hne : (1 + ‖ξ'‖ ^ 2) ≠ 0 := by positivity
    have hsp : (1 + ‖ξ'‖ ^ 2) ^ n = (1 + ‖ξ'‖ ^ 2) ^ (n - 2) * (1 + ‖ξ'‖ ^ 2) ^ 2 := by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]
    rw [hsp]; field_simp [hne]
  calc 1 + ‖ξ'‖ ^ 4 ≤ 2 * (1 + ‖ξ'‖ ^ 2) ^ 2 := hnum
    _ = 2 * ((1 + ‖ξ'‖ ^ 2) ^ (n - 2))⁻¹ * (1 + ‖ξ'‖ ^ 2) ^ n := by rw [mul_assoc, hpow]

private lemma μHalf_eq_prod_hl :
    μHalf Euc2 = (volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure Euc2) := rfl

private lemma blOp3_boundary_limit_target_props
    {φ : Euclid3 → ℝ} (hφ : IsSmoothCompactSupportedOn Set.univ φ)
    {Cφ : ℝ}
    (hφ_dec : ∀ x : ℝ, ∀ ξ' : Euc2,
      ‖𝓕 (horizSlice (φ ∘ prodToHalf3) x) ξ'‖ ≤ Cφ / (1 + ‖ξ'‖ ^ 2) ^ 4)
    {m₀ : ℝ → Euc2 → ℂ} (hm₀_meas : Measurable (fun p : ℝ × Euc2 ↦ m₀ p.1 p.2))
    {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hm₀_int : ∀ ξ' : Euc2, ξ' ≠ 0 →
      IntegrableOn (fun y : ℝ ↦ ‖m₀ y (-ξ')‖ ^ 2) (Ioi 0) volume)
    (hm₀_bd : ∀ ξ' : Euc2, ξ' ≠ 0 →
      ∫ y in Ioi (0 : ℝ), ‖m₀ y (-ξ')‖ ^ 2 ≤ C₀ * (1 + ‖ξ'‖ ^ 4)) :
    (∀ᵐ y ∂(volume.restrict (Ioi (0 : ℝ))),
      Integrable (fun ξ' ↦ m₀ y (-ξ') * 𝓕 (horizSlice (φ ∘ prodToHalf3) 0) ξ') volume ∧
      MemLp (fun ξ' ↦ m₀ y (-ξ') * 𝓕 (horizSlice (φ ∘ prodToHalf3) 0) ξ') 2 volume) ∧
    MemLp (invFourier2D (fun t ξ' ↦ m₀ t (-ξ')) φ) (pQ3 2) μHs3 := by
  have hcomp := comp_prodToHalf3_props hφ
  have hF0_cont : Continuous (fun ξ' : Euc2 ↦ 𝓕 (horizSlice (φ ∘ prodToHalf3) 0) ξ') := by
    have heq : horizSlice (φ ∘ prodToHalf3) 0 =
        ⇑(horizSliceSchwartz hcomp.1 hcomp.2 0) :=
      funext fun x' ↦ (horizSliceSchwartz_apply hcomp.1 hcomp.2 0 x').symm
    rw [heq]
    exact (horizSliceSchwartz hcomp.1 hcomp.2 0).integrable.continuous_fourier
  let T : Euclid3 → ℂ := invFourier2D (fun t ξ' ↦ m₀ t (-ξ')) φ
  let f₀ : ℝ × Euc2 → ℂ := fun p ↦ m₀ p.1 (-p.2) * 𝓕 (horizSlice (φ ∘ prodToHalf3) 0) p.2
  have hf₀_meas : Measurable f₀ :=
    (hm₀_meas.comp (measurable_fst.prodMk measurable_snd.neg)).mul
      (hF0_cont.measurable.comp measurable_snd)
  have hT_meas : StronglyMeasurable T := by
    have h1 : StronglyMeasurable (fun q : (ℝ × Euc2) × Euc2 ↦
        Complex.exp (2 * Real.pi * Complex.I * (⟪q.1.2, q.2⟫_ℝ : ℂ)) * f₀ (q.1.1, q.2)) :=
      ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_inner.comp
          ((continuous_snd.comp continuous_fst).prodMk continuous_snd))))).measurable.mul
        (hf₀_meas.comp
          ((measurable_fst.comp measurable_fst).prodMk measurable_snd))).stronglyMeasurable
    have h2 : StronglyMeasurable (fun z : ℝ × Euc2 ↦
        invFourierFun (fun ξ' ↦ f₀ (z.1, ξ')) z.2) := h1.integral_prod_right'
    have h3 : T = fun x ↦ invFourierFun (fun ξ' ↦ f₀ ((half3ToProdEquiv x).1, ξ'))
        (half3ToProdEquiv x).2 := by
      ext x; simp [T, invFourier2D_apply, f₀, half3ToProd_fst, half3ToProdEquiv_apply]
    rw [h3]
    exact h2.comp_measurable half3ToProdEquiv.continuous.measurable
  have hf₀_l2_prod : ∫⁻ y in Ioi (0 : ℝ), ∫⁻ ξ' : Euc2, ‖f₀ (y, ξ')‖ₑ ^ (2 : ℝ) < ⊤ := by
    rw [lintegral_lintegral_swap (hf₀_meas.eNorm.pow_const (2 : ℝ)).aemeasurable]
    have hbd : ∀ᵐ ξ' : Euc2 ∂volume,
        (∫⁻ y in Ioi (0 : ℝ), ‖f₀ (y, ξ')‖ₑ ^ (2 : ℝ)) ≤
          ENNReal.ofReal ((C₀ * Cφ ^ 2) * ((1 + ‖ξ'‖ ^ 4) / (1 + ‖ξ'‖ ^ 2) ^ 8)) := by
      filter_upwards [Measure.ae_ne (volume : Measure Euc2) 0] with ξ' hξ'
      have hfac : ∀ y : ℝ, ‖f₀ (y, ξ')‖ₑ ^ (2 : ℝ) =
          ENNReal.ofReal (‖m₀ y (-ξ')‖ ^ 2 * ‖𝓕 (horizSlice (φ ∘ prodToHalf3) 0) ξ'‖ ^ 2) :=
        fun y ↦ by
          rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _)
            (by norm_num : (0 : ℝ) ≤ 2)]
          simp [f₀, mul_pow]
      simp_rw [hfac]
      rw [← ofReal_integral_eq_lintegral_ofReal ((hm₀_int ξ' hξ').mul_const _)
        (Eventually.of_forall fun _ ↦ by positivity), integral_mul_const]
      refine ENNReal.ofReal_le_ofReal ?_
      have hF2 : ‖𝓕 (horizSlice (φ ∘ prodToHalf3) 0) ξ'‖ ^ 2 ≤ Cφ ^ 2 / (1 + ‖ξ'‖ ^ 2) ^ 8 := by
        have := pow_le_pow_left₀ (norm_nonneg _) (hφ_dec 0 ξ') 2
        simpa [div_pow, ← pow_mul] using this
      calc (∫ y in Ioi (0 : ℝ), ‖m₀ y (-ξ')‖ ^ 2) * ‖𝓕 (horizSlice (φ ∘ prodToHalf3) 0) ξ'‖ ^ 2
          ≤ (C₀ * (1 + ‖ξ'‖ ^ 4)) * (Cφ ^ 2 / (1 + ‖ξ'‖ ^ 2) ^ 8) :=
            mul_le_mul (hm₀_bd ξ' hξ') hF2 (sq_nonneg _) (by positivity)
        _ = (C₀ * Cφ ^ 2) * ((1 + ‖ξ'‖ ^ 4) / (1 + ‖ξ'‖ ^ 2) ^ 8) := by ring
    exact (lintegral_mono_ae hbd).trans_lt
      ((hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ by positivity)).mp
        ((integrable_one_add_pow4_div (n := 8) (by norm_num)).const_mul _).hasFiniteIntegral)
  have hf₀_w_meas : Measurable (fun p : ℝ × Euc2 ↦
      ‖f₀ p‖ₑ ^ (2 : ℝ) * ENNReal.ofReal ((1 + ‖p.2‖ ^ 2) ^ 4)) :=
    (hf₀_meas.eNorm.pow_const (2 : ℝ)).mul
      ((ENNReal.measurable_ofReal.comp
        ((continuous_const.add (continuous_norm.pow 2)).pow 4).measurable).comp measurable_snd)
  have hf₀_l1_prod : ∫⁻ y in Ioi (0 : ℝ), ∫⁻ ξ' : Euc2, ‖f₀ (y, ξ')‖ₑ ^ (2 : ℝ) *
      ENNReal.ofReal ((1 + ‖ξ'‖ ^ 2) ^ 4) < ⊤ := by
    rw [lintegral_lintegral_swap hf₀_w_meas.aemeasurable]
    have hbd : ∀ᵐ ξ' : Euc2 ∂volume,
        (∫⁻ y in Ioi (0 : ℝ), ‖f₀ (y, ξ')‖ₑ ^ (2 : ℝ) * ENNReal.ofReal ((1 + ‖ξ'‖ ^ 2) ^ 4)) ≤
          ENNReal.ofReal ((C₀ * Cφ ^ 2) * ((1 + ‖ξ'‖ ^ 4) / (1 + ‖ξ'‖ ^ 2) ^ 4)) := by
      filter_upwards [Measure.ae_ne (volume : Measure Euc2) 0] with ξ' hξ'
      have hmeas_y : Measurable (fun y : ℝ ↦ ‖f₀ (y, ξ')‖ₑ ^ (2 : ℝ)) :=
        (hf₀_meas.comp (measurable_id.prodMk measurable_const)).eNorm.pow_const (2 : ℝ)
      rw [lintegral_mul_const _ hmeas_y]
      have hfac : ∀ y : ℝ, ‖f₀ (y, ξ')‖ₑ ^ (2 : ℝ) =
          ENNReal.ofReal (‖m₀ y (-ξ')‖ ^ 2 * ‖𝓕 (horizSlice (φ ∘ prodToHalf3) 0) ξ'‖ ^ 2) :=
        fun y ↦ by
          rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _)
            (by norm_num : (0 : ℝ) ≤ 2)]
          simp [f₀, mul_pow]
      simp_rw [hfac]
      rw [← ofReal_integral_eq_lintegral_ofReal ((hm₀_int ξ' hξ').mul_const _)
        (Eventually.of_forall fun _ ↦ by positivity), integral_mul_const,
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hF2 : ‖𝓕 (horizSlice (φ ∘ prodToHalf3) 0) ξ'‖ ^ 2 ≤ Cφ ^ 2 / (1 + ‖ξ'‖ ^ 2) ^ 8 := by
        have := pow_le_pow_left₀ (norm_nonneg _) (hφ_dec 0 ξ') 2
        simpa [div_pow, ← pow_mul] using this
      have hne : (1 + ‖ξ'‖ ^ 2) ≠ 0 := by positivity
      calc (∫ y in Ioi (0 : ℝ), ‖m₀ y (-ξ')‖ ^ 2) *
              ‖𝓕 (horizSlice (φ ∘ prodToHalf3) 0) ξ'‖ ^ 2 * (1 + ‖ξ'‖ ^ 2) ^ 4
          ≤ (C₀ * (1 + ‖ξ'‖ ^ 4)) * (Cφ ^ 2 / (1 + ‖ξ'‖ ^ 2) ^ 8) * (1 + ‖ξ'‖ ^ 2) ^ 4 := by
            gcongr; exact hm₀_bd ξ' hξ'
        _ = (C₀ * Cφ ^ 2) * ((1 + ‖ξ'‖ ^ 4) / (1 + ‖ξ'‖ ^ 2) ^ 4) := by field_simp [hne]
    exact (lintegral_mono_ae hbd).trans_lt
      ((hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ by positivity)).mp
        ((integrable_one_add_pow4_div (n := 4) le_rfl).const_mul _).hasFiniteIntegral)
  have hf₀_ae : ∀ᵐ y ∂(volume.restrict (Ioi (0 : ℝ))),
      Integrable (fun ξ' ↦ f₀ (y, ξ')) volume ∧ MemLp (fun ξ' ↦ f₀ (y, ξ')) 2 volume := by
    have h2 := ae_lt_top (hf₀_meas.eNorm.pow_const (2 : ℝ)).lintegral_prod_right' hf₀_l2_prod.ne
    have h1 := ae_lt_top hf₀_w_meas.lintegral_prod_right' hf₀_l1_prod.ne
    filter_upwards [h1, h2] with y hy1 hy2
    have hmeas_y : AEStronglyMeasurable (fun ξ' ↦ f₀ (y, ξ')) volume :=
      (hf₀_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    have hmem2 : MemLp (fun ξ' ↦ f₀ (y, ξ')) 2 volume := by
      rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0)
        ENNReal.ofNat_ne_top hmeas_y]
      exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hy2.ne
    refine ⟨⟨hmeas_y, ?_⟩, hmem2⟩
    have hle : ∀ ξ' : Euc2, ‖f₀ (y, ξ')‖ₑ ≤
        ‖f₀ (y, ξ')‖ₑ ^ (2 : ℝ) * ENNReal.ofReal ((1 + ‖ξ'‖ ^ 2) ^ 4) +
          ENNReal.ofReal (((1 + ‖ξ'‖ ^ 2) ^ 4)⁻¹) := fun ξ' ↦ by
      have hpos : 0 < (1 + ‖ξ'‖ ^ 2) ^ 4 := by positivity
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _)
        (by norm_num : (0 : ℝ) ≤ 2), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [Real.rpow_two]
      have hsq := sq_nonneg (‖f₀ (y, ξ')‖ * (1 + ‖ξ'‖ ^ 2) ^ 2 - ((1 + ‖ξ'‖ ^ 2) ^ 2)⁻¹)
      have hne : (1 + ‖ξ'‖ ^ 2) ^ 2 ≠ 0 := by positivity
      have h1' : (‖f₀ (y, ξ')‖ * (1 + ‖ξ'‖ ^ 2) ^ 2) * ((1 + ‖ξ'‖ ^ 2) ^ 2)⁻¹ = ‖f₀ (y, ξ')‖ := by
        field_simp [hne]
      have h2' : (((1 + ‖ξ'‖ ^ 2) ^ 2)⁻¹) ^ 2 = ((1 + ‖ξ'‖ ^ 2) ^ 4)⁻¹ := by
        field_simp [hne]
      nlinarith
    have hint_inv : ∫⁻ ξ' : Euc2, ENNReal.ofReal (((1 + ‖ξ'‖ ^ 2) ^ 4)⁻¹) < ⊤ :=
      (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ by positivity)).mp
        (integrable_inv_one_add_norm_sq_pow (V := Euc2) (m := 4)
          (by rw [finrank_euclideanSpace_fin]; norm_num)).hasFiniteIntegral
    calc ∫⁻ ξ' : Euc2, ‖f₀ (y, ξ')‖ₑ
        ≤ ∫⁻ ξ' : Euc2, (‖f₀ (y, ξ')‖ₑ ^ (2 : ℝ) * ENNReal.ofReal ((1 + ‖ξ'‖ ^ 2) ^ 4) +
            ENNReal.ofReal (((1 + ‖ξ'‖ ^ 2) ^ 4)⁻¹)) := lintegral_mono hle
      _ = (∫⁻ ξ' : Euc2, ‖f₀ (y, ξ')‖ₑ ^ (2 : ℝ) * ENNReal.ofReal ((1 + ‖ξ'‖ ^ 2) ^ 4)) +
            ∫⁻ ξ' : Euc2, ENNReal.ofReal (((1 + ‖ξ'‖ ^ 2) ^ 4)⁻¹) :=
          lintegral_add_left
            (((hf₀_meas.comp (measurable_const.prodMk measurable_id)).eNorm.pow_const
              (2 : ℝ)).mul (ENNReal.measurable_ofReal.comp
                ((continuous_const.add (continuous_norm.pow 2)).pow 4).measurable)) _
      _ < ⊤ := ENNReal.add_lt_top.mpr ⟨hy1, hint_inv⟩
  refine ⟨hf₀_ae, ?_⟩
  have h2 : pQ3 2 = 2 := pQ3_two
  rw [h2, memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    ENNReal.ofNat_ne_top hT_meas.aestronglyMeasurable]
  refine ENNReal.rpow_lt_top_of_nonneg (by positivity) (ne_of_lt ?_)
  simp only [ENNReal.toReal_ofNat]
  rw [setLIntegral_halfSpace3_eq_prod_hl _ (hT_meas.eNorm.pow_const (2 : ℝ))]
  have hTm : Measurable (fun z : ℝ × Euc2 ↦ ‖T (prodToHalf3 z)‖ₑ ^ (2 : ℝ)) :=
    (hT_meas.comp_measurable measurableEmbedding_prodToHalf3_hl.measurable).eNorm.pow_const (2 : ℝ)
  rw [μHalf_eq_prod_hl, lintegral_prod _ hTm.aemeasurable]
  have heq_y : ∀ᵐ y ∂(volume.restrict (Ioi (0 : ℝ))),
      (∫⁻ x' : Euc2, ‖T (prodToHalf3 (y, x'))‖ₑ ^ (2 : ℝ)) =
        ∫⁻ ξ' : Euc2, ‖f₀ (y, ξ')‖ₑ ^ (2 : ℝ) := by
    filter_upwards [hf₀_ae] with y ⟨hy1, hy2⟩
    have hTeq : ∀ x' : Euc2, T (prodToHalf3 (y, x')) =
        invFourierFun (fun ξ' ↦ f₀ (y, ξ')) x' := fun x' ↦ by
      simp [T, invFourier2D_apply, f₀, prodToHalf3_fst_hl, half3ToProd_prodToHalf3]
    simp_rw [hTeq]
    exact (plancherel_invFourier hy1 hy2).2
  rw [lintegral_congr_ae heq_y]
  exact hf₀_l2_prod

private lemma blOp3_boundary_limit_slice_repr {m : ℝ → ℝ → Euc2 → ℂ} {A : ℝ≥0}
    (hm : IsHardyMihlinSymbol m A)
    {φ : Euclid3 → ℝ} (hφ : IsSmoothCompactSupportedOn Set.univ φ)
    {Cφ : ℝ}
    (hφ_dec : ∀ x : ℝ, ∀ ξ' : Euc2,
      ‖𝓕 (horizSlice (φ ∘ prodToHalf3) x) ξ'‖ ≤ Cφ / (1 + ‖ξ'‖ ^ 2) ^ 4)
    {m₀ : ℝ → Euc2 → ℂ} {ε : ℝ} (hε : 0 < ε)
    (hf₀_ae : ∀ᵐ y ∂(volume.restrict (Ioi (0 : ℝ))),
      Integrable (fun ξ' ↦ m₀ y (-ξ') * 𝓕 (horizSlice (φ ∘ prodToHalf3) 0) ξ') volume ∧
      MemLp (fun ξ' ↦ m₀ y (-ξ') * 𝓕 (horizSlice (φ ∘ prodToHalf3) 0) ξ') 2 volume) :
    let hψ_ε := normalCutoffDeriv1D_mul_isSmoothCompactSupportedOn hε hφ
    let Bε : Euclid3 → ℂ := fun y ↦ blTest (blTranspose m) (testOfReal3 hψ_ε) (half3ToProd y)
    let T : Euclid3 → ℂ := invFourier2D (fun t ξ' ↦ m₀ t (-ξ')) φ
    let gε : ℝ → Euc2 → ℂ := fun y ξ' ↦
      (∫ x in Ioi (0 : ℝ), m x y (-ξ') * (normalCutoffDeriv1D ε x : ℂ) *
          𝓕 (horizSlice (φ ∘ prodToHalf3) x) ξ') -
        m₀ y (-ξ') * 𝓕 (horizSlice (φ ∘ prodToHalf3) 0) ξ'
    ∀ᵐ y ∂(volume.restrict (Ioi (0 : ℝ))),
      Integrable (gε y) volume ∧ MemLp (gε y) 2 volume ∧
      ∀ x' : Euc2, Bε (prodToHalf3 (y, x')) - T (prodToHalf3 (y, x')) =
        invFourierFun (gε y) x' := by
  intro hψ_ε Bε T gε
  let f₀ : ℝ × Euc2 → ℂ := fun p ↦ m₀ p.1 (-p.2) * 𝓕 (horizSlice (φ ∘ prodToHalf3) 0) p.2
  filter_upwards [ae_restrict_mem measurableSet_Ioi, hf₀_ae] with y hy ⟨hy1, hy2⟩
  have hy0 : 0 < y := hy
  let H : ℝ × Euc2 → ℂ := fun p ↦
    m p.1 y (-p.2) * (normalCutoffDeriv1D ε p.1 : ℂ) * 𝓕 (horizSlice (φ ∘ prodToHalf3) p.1) p.2
  have hF_slice : ∀ x : ℝ, ∀ ξ' : Euc2,
      𝓕 (sliceTest (testOfReal3 hψ_ε) x) ξ' =
        (normalCutoffDeriv1D ε x : ℂ) * 𝓕 (horizSlice (φ ∘ prodToHalf3) x) ξ' := fun x ξ' ↦ by
    rw [SchwartzMap.fourier_coe, Real.fourier_eq', Real.fourier_eq', ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x' ↦ ?_)
    simp only [sliceTest_apply, testOfReal3_apply, horizSlice, Function.comp_apply, smul_eq_mul]
    rw [prodToHalf3_fst_hl]; push_cast; ring
  have hnull : ((volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure Euc2))
      (Ioi (0 : ℝ) ×ˢ ({0}ᶜ : Set Euc2))ᶜ = 0 := by
    have heq : (Ioi (0 : ℝ) ×ˢ ({0}ᶜ : Set Euc2))ᶜ =
        (Ioi (0 : ℝ))ᶜ ×ˢ univ ∪ univ ×ˢ ({0}ᶜ : Set Euc2)ᶜ := by
      ext ⟨x, ξ'⟩
      simp only [mem_compl_iff, mem_prod, mem_Ioi, mem_union, mem_univ, mem_singleton_iff,
        and_true, true_and, not_and_or, not_not]
    rw [heq]
    exact measure_union_null
      (by
        rw [Measure.prod_prod, Measure.restrict_apply measurableSet_Ioi.compl,
          compl_inter_self, measure_empty, zero_mul])
      (by rw [Measure.prod_prod]; simp)
  have hH_meas : AEStronglyMeasurable H ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
    have h1 : ContinuousOn (fun p : ℝ × Euc2 ↦ m p.1 y (-p.2))
        (Ioi (0 : ℝ) ×ˢ ({0}ᶜ : Set Euc2)) := by
      refine hm.2.2.comp ((continuous_fst.prodMk continuous_const).prodMk
        continuous_snd.neg).continuousOn fun p hp ↦ ?_
      exact ⟨⟨hp.1, hy0⟩, by simpa using hp.2⟩
    have h1m : AEStronglyMeasurable (fun p : ℝ × Euc2 ↦ m p.1 y (-p.2))
        ((volume.restrict (Ioi (0 : ℝ))).prod volume) :=
      aestronglyMeasurable_of_continuousOn_null_compl
        (isOpen_Ioi.prod isOpen_compl_singleton).measurableSet hnull h1
    have h2m : Continuous (fun p : ℝ × Euc2 ↦
        (normalCutoffDeriv1D ε p.1 : ℂ) * 𝓕 (horizSlice (φ ∘ prodToHalf3) p.1) p.2) :=
      (Complex.continuous_ofReal.comp
        ((normalCutoffDeriv1D_contDiff ε).continuous.comp continuous_fst)).mul
        (continuous_fourier_slice_hl hφ)
    exact (h1m.mul h2m.aestronglyMeasurable).congr
      (Eventually.of_forall fun p ↦ by simp only [Pi.mul_apply, H]; ring)
  have hH_dom : ∀ᵐ p : ℝ × Euc2 ∂((volume.restrict (Ioi (0 : ℝ))).prod volume),
      ‖H p‖ ≤ (A : ℝ) / y * normalCutoffDeriv1D ε p.1 * (Cφ / (1 + ‖p.2‖ ^ 2) ^ 4) := by
    filter_upwards [compl_mem_ae_iff.mpr hnull] with ⟨x, ξ'⟩ hp
    obtain ⟨hx, hξ'⟩ := notMem_compl_iff.mp hp
    have hx0 : 0 < x := hx
    have hξ0 : ξ' ≠ 0 := hξ'
    have hm0 : ‖m x y (-ξ')‖ ≤ (A : ℝ) / (x + y) := by
      have := hm.2.1 x hx0 y hy0 0 (by norm_num) (-ξ') (neg_ne_zero.mpr hξ0)
      simpa [norm_iteratedFDeriv_zero] using this
    have hm1 : ‖m x y (-ξ')‖ ≤ (A : ℝ) / y :=
      hm0.trans (div_le_div_of_nonneg_left A.coe_nonneg hy0 (by linarith))
    simp only [H, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (normalCutoffDeriv1D_nonneg hε x)]
    exact mul_le_mul (mul_le_mul_of_nonneg_right hm1 (normalCutoffDeriv1D_nonneg hε x))
      (hφ_dec x ξ') (norm_nonneg _)
      (mul_nonneg (div_nonneg A.coe_nonneg hy0.le) (normalCutoffDeriv1D_nonneg hε x))
  have hw_int : IntegrableOn (normalCutoffDeriv1D ε) (Ioi (0 : ℝ)) volume :=
    integrableOn_normalCutoffDeriv1D hε
  have hH_int : Integrable H ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
    have h2_int : Integrable (fun ξ' : Euc2 ↦ Cφ / (1 + ‖ξ'‖ ^ 2) ^ 4) volume :=
      ((integrable_inv_one_add_norm_sq_pow (V := Euc2) (m := 4)
        (by rw [finrank_euclideanSpace_fin]; norm_num)).const_mul Cφ).congr
        (Eventually.of_forall fun ξ' ↦ (div_eq_mul_inv _ _).symm)
    have hdom_int : Integrable (fun p : ℝ × Euc2 ↦
        ((A : ℝ) / y * normalCutoffDeriv1D ε p.1) * (Cφ / (1 + ‖p.2‖ ^ 2) ^ 4))
        ((volume.restrict (Ioi (0 : ℝ))).prod volume) :=
      (hw_int.const_mul ((A : ℝ) / y)).mul_prod h2_int
    exact hdom_int.mono' hH_meas hH_dom
  have hI1_int : Integrable (fun ξ' : Euc2 ↦ ∫ x in Ioi (0 : ℝ), H (x, ξ')) volume :=
    hH_int.integral_prod_right
  have hI1_bd : ∀ᵐ ξ' : Euc2 ∂volume,
      ‖∫ x in Ioi (0 : ℝ), H (x, ξ')‖ ≤ (A : ℝ) / y * (Cφ / (1 + ‖ξ'‖ ^ 2) ^ 4) := by
    filter_upwards [hH_int.prod_left_ae, Measure.ae_ne (volume : Measure Euc2) 0] with
      ξ' hξ_int hξ'
    have hdom_x : ∀ x ∈ Ioi (0 : ℝ),
        ‖H (x, ξ')‖ ≤ (A : ℝ) / y * normalCutoffDeriv1D ε x * (Cφ / (1 + ‖ξ'‖ ^ 2) ^ 4) :=
      fun x hx ↦ by
        have hx0 : 0 < x := hx
        have hm0 : ‖m x y (-ξ')‖ ≤ (A : ℝ) / (x + y) := by
          have := hm.2.1 x hx0 y hy0 0 (by norm_num) (-ξ') (neg_ne_zero.mpr hξ')
          simpa [norm_iteratedFDeriv_zero] using this
        have hm1 : ‖m x y (-ξ')‖ ≤ (A : ℝ) / y :=
          hm0.trans (div_le_div_of_nonneg_left A.coe_nonneg hy0 (by linarith))
        simp only [H, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (normalCutoffDeriv1D_nonneg hε x)]
        exact mul_le_mul (mul_le_mul_of_nonneg_right hm1 (normalCutoffDeriv1D_nonneg hε x))
          (hφ_dec x ξ') (norm_nonneg _)
          (mul_nonneg (div_nonneg A.coe_nonneg hy0.le) (normalCutoffDeriv1D_nonneg hε x))
    calc ‖∫ x in Ioi (0 : ℝ), H (x, ξ')‖
        ≤ ∫ x in Ioi (0 : ℝ), ‖H (x, ξ')‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ x in Ioi (0 : ℝ), (A : ℝ) / y * normalCutoffDeriv1D ε x *
            (Cφ / (1 + ‖ξ'‖ ^ 2) ^ 4) :=
          setIntegral_mono_on hξ_int.norm ((hw_int.const_mul _).mul_const _)
            measurableSet_Ioi hdom_x
      _ = (A : ℝ) / y * (Cφ / (1 + ‖ξ'‖ ^ 2) ^ 4) := by
          rw [integral_mul_const, integral_const_mul, integral_Ioi_normalCutoffDeriv1D hε,
            mul_one]
  have hI1_mem2 : MemLp (fun ξ' : Euc2 ↦ ∫ x in Ioi (0 : ℝ), H (x, ξ')) 2 volume := by
    rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      ENNReal.ofNat_ne_top hI1_int.aestronglyMeasurable]
    refine ENNReal.rpow_lt_top_of_nonneg (by positivity) (ne_of_lt ?_)
    have hle : ∀ᵐ ξ' : Euc2 ∂volume,
        ‖∫ x in Ioi (0 : ℝ), H (x, ξ')‖ₑ ^ (2 : ℝ) ≤
          ENNReal.ofReal (((A : ℝ) / y * Cφ) ^ 2 * ((1 + ‖ξ'‖ ^ 2) ^ 8)⁻¹) := by
      filter_upwards [hI1_bd] with ξ' hbd
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _)
        (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_two]
      refine ENNReal.ofReal_le_ofReal ?_
      have := pow_le_pow_left₀ (norm_nonneg _) hbd 2
      simpa [mul_pow, div_pow, ← pow_mul, div_eq_mul_inv, mul_assoc] using this
    refine (lintegral_mono_ae hle).trans_lt ?_
    exact (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ by positivity)).mp
      ((integrable_inv_one_add_norm_sq_pow (V := Euc2) (m := 8)
        (by rw [finrank_euclideanSpace_fin]; norm_num)).const_mul _).hasFiniteIntegral
  refine ⟨hI1_int.sub hy1, hI1_mem2.sub hy2, fun x' ↦ ?_⟩
  have hB_eq : Bε (prodToHalf3 (y, x')) =
      invFourierFun (fun ξ' ↦ ∫ x in Ioi (0 : ℝ), H (x, ξ')) x' := by
    have hbt : Bε (prodToHalf3 (y, x')) =
        ∫ x in Ioi (0 : ℝ), ∫ ξ' : Euc2,
          Complex.exp (2 * Real.pi * Complex.I * (⟪x', ξ'⟫_ℝ : ℂ)) * H (x, ξ') := by
      simp only [Bε, half3ToProd_prodToHalf3, blTest_apply, blTranspose_apply]
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
      refine integral_congr_ae (Eventually.of_forall fun ξ' ↦ ?_)
      dsimp only; rw [hF_slice x ξ']; simp only [H]; ring
    rw [hbt]
    have heH_int : Integrable (fun p : ℝ × Euc2 ↦
        Complex.exp (2 * Real.pi * Complex.I * (⟪x', p.2⟫_ℝ : ℂ)) * H p)
        ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
      have he_cont : Continuous (fun p : ℝ × Euc2 ↦
          Complex.exp (2 * Real.pi * Complex.I * (⟪x', p.2⟫_ℝ : ℂ))) :=
        Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
          ((innerSL ℝ x').continuous.comp continuous_snd)))
      refine hH_int.norm.mono' (he_cont.aestronglyMeasurable.mul hH_meas)
        (Eventually.of_forall fun p ↦ ?_)
      rw [norm_mul, norm_exp_two_pi_I_inner, one_mul]
    rw [integral_integral_swap heH_int]
    refine integral_congr_ae (Eventually.of_forall fun ξ' ↦ ?_)
    dsimp only; rw [integral_const_mul]
  have hT_eq : T (prodToHalf3 (y, x')) = invFourierFun (fun ξ' ↦ f₀ (y, ξ')) x' := by
    simp [T, invFourier2D_apply, f₀, prodToHalf3_fst_hl, half3ToProd_prodToHalf3]
  rw [hB_eq, hT_eq, invFourierFun_apply, invFourierFun_apply, invFourierFun_apply]
  have hint_e1 : Integrable (fun ξ' : Euc2 ↦
      Complex.exp (2 * Real.pi * Complex.I * (⟪x', ξ'⟫_ℝ : ℂ)) *
        ∫ x in Ioi (0 : ℝ), H (x, ξ')) volume := by
    refine hI1_int.norm.mono' ?_ (Eventually.of_forall fun ξ' ↦ by
      rw [norm_mul, norm_exp_two_pi_I_inner, one_mul])
    exact (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      (innerSL ℝ x').continuous))).aestronglyMeasurable.mul hI1_int.aestronglyMeasurable
  have hint_e0 : Integrable (fun ξ' : Euc2 ↦
      Complex.exp (2 * Real.pi * Complex.I * (⟪x', ξ'⟫_ℝ : ℂ)) * f₀ (y, ξ')) volume := by
    refine hy1.norm.mono' ?_ (Eventually.of_forall fun ξ' ↦ by
      rw [norm_mul, norm_exp_two_pi_I_inner, one_mul])
    exact (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      (innerSL ℝ x').continuous))).aestronglyMeasurable.mul hy1.aestronglyMeasurable
  rw [← integral_sub hint_e1 hint_e0]
  refine integral_congr_ae (Eventually.of_forall fun ξ' ↦ by simp only [gε, f₀]; ring)

private lemma norm_add_sq_le_two_hl (a b : ℂ) :
    ‖a + b‖ ^ 2 ≤ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  have h1 : ‖a + b‖ ≤ ‖a‖ + ‖b‖ := norm_add_le a b
  have h2 : 0 ≤ (‖a‖ - ‖b‖) ^ 2 := sq_nonneg _
  nlinarith [norm_nonneg (a + b)]

private lemma jensen_diff_bound_hl {w : ℝ → ℝ} (hw_cont : Continuous w)
    (hw_nn : ∀ x, 0 ≤ w x) (hw_int : IntegrableOn w (Ioi (0 : ℝ)) volume)
    (hw_one : ∫ x in Ioi (0 : ℝ), w x = 1)
    {a b : ℝ → ℂ} {a₀ b₀ : ℂ} {Ma Mb : ℝ} (hMa : 0 ≤ Ma)
    (ha_meas : AEStronglyMeasurable a (volume.restrict (Ioi (0 : ℝ))))
    (hb_cont : Continuous b)
    (ha_bd : ∀ x ∈ Ioi (0 : ℝ), ‖a x‖ ≤ Ma)
    (hb_bd : ∀ x, ‖b x‖ ≤ Mb) :
    ‖(∫ x in Ioi (0 : ℝ), a x * (w x : ℂ) * b x) - a₀ * b₀‖ₑ ^ (2 : ℝ) ≤
      ∫⁻ x in Ioi (0 : ℝ),
        ENNReal.ofReal (2 * w x * (‖a x - a₀‖ ^ 2 * ‖b x‖ ^ 2 +
          ‖a₀‖ ^ 2 * ‖b x - b₀‖ ^ 2)) := by
  let h : ℝ → ℂ := fun x ↦ a x * b x - a₀ * b₀
  have hbd_h : ∀ x ∈ Ioi (0 : ℝ), ‖h x‖ ≤ Ma * Mb + ‖a₀ * b₀‖ := fun x hx ↦
    (norm_sub_le _ _).trans (add_le_add
      ((norm_mul _ _).le.trans (mul_le_mul (ha_bd x hx) (hb_bd x) (norm_nonneg _) hMa)) le_rfl)
  have hh_meas : AEStronglyMeasurable h (volume.restrict (Ioi (0 : ℝ))) :=
    (ha_meas.mul hb_cont.aestronglyMeasurable).sub aestronglyMeasurable_const
  have hwC_meas : AEStronglyMeasurable (fun x ↦ (w x : ℂ)) (volume.restrict (Ioi (0 : ℝ))) :=
    (Complex.continuous_ofReal.comp hw_cont).aestronglyMeasurable
  have hg_eq : (∫ x in Ioi (0 : ℝ), a x * (w x : ℂ) * b x) - a₀ * b₀ =
      ∫ x in Ioi (0 : ℝ), (w x : ℂ) * h x := by
    have h1_int : IntegrableOn (fun x ↦ a x * (w x : ℂ) * b x) (Ioi (0 : ℝ)) volume := by
      refine (hw_int.const_mul (Ma * Mb)).mono'
        ((ha_meas.mul hwC_meas).mul hb_cont.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw_nn x)]
      have h1 : ‖a x‖ * w x * ‖b x‖ = (‖a x‖ * ‖b x‖) * w x := by ring
      rw [h1]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (ha_bd x hx) (hb_bd x) (norm_nonneg _) hMa) (hw_nn x)
    have h2_int : IntegrableOn (fun x ↦ (w x : ℂ) * (a₀ * b₀)) (Ioi (0 : ℝ)) volume :=
      hw_int.ofReal.mul_const _
    have h2_val : ∫ x in Ioi (0 : ℝ), (w x : ℂ) * (a₀ * b₀) = a₀ * b₀ := by
      have hwC : (∫ x in Ioi (0 : ℝ), (w x : ℂ)) = ((∫ x in Ioi (0 : ℝ), w x : ℝ) : ℂ) :=
        Complex.ofRealCLM.integral_comp_comm hw_int
      rw [integral_mul_const, hwC, hw_one, Complex.ofReal_one, one_mul]
    rw [← h2_val, ← integral_sub h1_int h2_int]
    exact setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by dsimp only [h]; ring
  have hh_int : IntegrableOn (fun x ↦ (w x : ℂ) * h x) (Ioi (0 : ℝ)) volume := by
    refine (hw_int.const_mul (Ma * Mb + ‖a₀ * b₀‖)).mono' (hwC_meas.mul hh_meas) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw_nn x), mul_comm]
    exact mul_le_mul_of_nonneg_right (hbd_h x hx) (hw_nn x)
  have hh2_int : IntegrableOn (fun x ↦ w x * ‖h x‖ ^ 2) (Ioi (0 : ℝ)) volume := by
    refine (hw_int.const_mul ((Ma * Mb + ‖a₀ * b₀‖) ^ 2)).mono'
      (hw_cont.aestronglyMeasurable.mul (hh_meas.norm.pow 2)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_of_nonneg (mul_nonneg (hw_nn x) (sq_nonneg _)), mul_comm]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (hbd_h x hx) 2) (hw_nn x)
  have hjen := norm_sq_integral_prob_le hw_nn hw_int hw_one hh_int hh2_int
  rw [← hg_eq] at hjen
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _)
    (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_two]
  refine (ENNReal.ofReal_le_ofReal hjen).trans ?_
  rw [ofReal_integral_eq_lintegral_ofReal hh2_int
    (Eventually.of_forall fun x ↦ mul_nonneg (hw_nn x) (sq_nonneg _))]
  refine lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal ?_
  have hsplit : h x = (a x - a₀) * b x + a₀ * (b x - b₀) := by dsimp only [h]; ring
  have hsq : ‖h x‖ ^ 2 ≤ 2 * (‖a x - a₀‖ ^ 2 * ‖b x‖ ^ 2 + ‖a₀‖ ^ 2 * ‖b x - b₀‖ ^ 2) := by
    rw [hsplit]
    simpa only [norm_mul, mul_pow] using norm_add_sq_le_two_hl ((a x - a₀) * b x) (a₀ * (b x - b₀))
  calc w x * ‖h x‖ ^ 2
      ≤ w x * (2 * (‖a x - a₀‖ ^ 2 * ‖b x‖ ^ 2 + ‖a₀‖ ^ 2 * ‖b x - b₀‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hsq (hw_nn x)
    _ = 2 * w x * (‖a x - a₀‖ ^ 2 * ‖b x‖ ^ 2 + ‖a₀‖ ^ 2 * ‖b x - b₀‖ ^ 2) := by ring

private lemma freq_bound_abstract_hl {w : ℝ → ℝ} {ε B₁ B₂ K₁ K₀ : ℝ}
    (hB₂ : 0 ≤ B₂) (hK₁ : 0 ≤ K₁) (hK₀ : 0 ≤ K₀)
    (hw_cont : Continuous w) (hw_nn : ∀ x, 0 ≤ w x)
    (hw_int : IntegrableOn w (Ioi (0 : ℝ)) volume) (hw_one : ∫ x in Ioi (0 : ℝ), w x = 1)
    (hw_zero : ∀ x, ε < x → w x = 0)
    {M : ℝ → ℝ → ℂ} {M₀ b : ℝ → ℂ}
    (hM_joint : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ M p.2 p.1)
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))))
    (hM_x_meas : ∀ y > 0, AEStronglyMeasurable (fun x ↦ M x y) (volume.restrict (Ioi (0 : ℝ))))
    (hM_x_bd : ∀ y > 0, ∃ Ma ≥ 0, ∀ x ∈ Ioi (0 : ℝ), ‖M x y‖ ≤ Ma)
    (hM₀_meas : Measurable M₀) (hb_cont : Continuous b)
    (hb_bd : ∀ x, ‖b x‖ ≤ B₁) (hb_lip : ∀ x, ‖b x - b 0‖ ≤ B₂ * |x|)
    (hM₀_int : IntegrableOn (fun y : ℝ ↦ ‖M₀ y‖ ^ 2) (Ioi (0 : ℝ)) volume)
    (hM₀_bd : ∫ y in Ioi (0 : ℝ), ‖M₀ y‖ ^ 2 ≤ K₀)
    (hdiff_int : ∀ x > 0, IntegrableOn (fun y : ℝ ↦ ‖M x y - M₀ y‖ ^ 2) (Ioi (0 : ℝ)) volume)
    (hdiff_bd : ∀ x > 0, ∫ y in Ioi (0 : ℝ), ‖M x y - M₀ y‖ ^ 2 ≤ K₁ * x ^ 2) :
    (∫⁻ y in Ioi (0 : ℝ),
      ‖(∫ x in Ioi (0 : ℝ), M x y * (w x : ℂ) * b x) - M₀ y * b 0‖ₑ ^ (2 : ℝ)) ≤
      ENNReal.ofReal (2 * (K₁ * B₁ ^ 2 + K₀ * B₂ ^ 2) * ε ^ 2) := by
  let μI : Measure (ℝ × ℝ) := (volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))
  have hM₀_p : Measurable (fun p : ℝ × ℝ ↦ M₀ p.1) := hM₀_meas.comp measurable_fst
  have hker_aem : AEMeasurable (fun p : ℝ × ℝ ↦
      ENNReal.ofReal (2 * w p.2 *
        (‖M p.2 p.1 - M₀ p.1‖ ^ 2 * ‖b p.2‖ ^ 2 + ‖M₀ p.1‖ ^ 2 * ‖b p.2 - b 0‖ ^ 2))) μI := by
    have h1 : AEMeasurable (fun p : ℝ × ℝ ↦ 2 * w p.2) μI :=
      aemeasurable_const.mul (hw_cont.comp continuous_snd).aemeasurable
    have h2 : AEMeasurable (fun p : ℝ × ℝ ↦ ‖M p.2 p.1 - M₀ p.1‖ ^ 2) μI :=
      ((hM_joint.sub hM₀_p.aestronglyMeasurable).norm.pow 2).aemeasurable
    have h3 : AEMeasurable (fun p : ℝ × ℝ ↦ ‖b p.2‖ ^ 2) μI :=
      ((hb_cont.comp continuous_snd).norm.pow 2).aemeasurable
    have h4 : AEMeasurable (fun p : ℝ × ℝ ↦ ‖M₀ p.1‖ ^ 2) μI :=
      (hM₀_p.norm.pow_const 2).aemeasurable
    have h5 : AEMeasurable (fun p : ℝ × ℝ ↦ ‖b p.2 - b 0‖ ^ 2) μI :=
      (((hb_cont.comp continuous_snd).sub continuous_const).norm.pow 2).aemeasurable
    exact ENNReal.continuous_ofReal.measurable.comp_aemeasurable
      (h1.mul ((h2.mul h3).add (h4.mul h5)))
  calc ∫⁻ y in Ioi (0 : ℝ),
        ‖(∫ x in Ioi (0 : ℝ), M x y * (w x : ℂ) * b x) - M₀ y * b 0‖ₑ ^ (2 : ℝ)
      ≤ ∫⁻ y in Ioi (0 : ℝ), ∫⁻ x in Ioi (0 : ℝ),
          ENNReal.ofReal (2 * w x *
            (‖M x y - M₀ y‖ ^ 2 * ‖b x‖ ^ 2 + ‖M₀ y‖ ^ 2 * ‖b x - b 0‖ ^ 2)) := by
        refine setLIntegral_mono_ae' measurableSet_Ioi (Eventually.of_forall fun y hy ↦ ?_)
        obtain ⟨Ma, hMa, hbd⟩ := hM_x_bd y hy
        exact jensen_diff_bound_hl hw_cont hw_nn hw_int hw_one hMa (hM_x_meas y hy) hb_cont
          hbd hb_bd
    _ = ∫⁻ x in Ioi (0 : ℝ), ∫⁻ y in Ioi (0 : ℝ),
          ENNReal.ofReal (2 * w x *
            (‖M x y - M₀ y‖ ^ 2 * ‖b x‖ ^ 2 + ‖M₀ y‖ ^ 2 * ‖b x - b 0‖ ^ 2)) :=
        lintegral_lintegral_swap hker_aem
    _ ≤ ∫⁻ x in Ioi (0 : ℝ),
          ENNReal.ofReal (2 * w x * ((K₁ * B₁ ^ 2 + K₀ * B₂ ^ 2) * ε ^ 2)) := by
        refine setLIntegral_mono_ae' measurableSet_Ioi (Eventually.of_forall fun x hx ↦ ?_)
        by_cases hgt : ε < x
        · simp [hw_zero x hgt]
        · have hx_le : x ≤ ε := not_lt.mp hgt
          have hx0 : 0 < x := hx
          have hint_y : IntegrableOn (fun y : ℝ ↦
              2 * w x * (‖M x y - M₀ y‖ ^ 2 * ‖b x‖ ^ 2 + ‖M₀ y‖ ^ 2 * ‖b x - b 0‖ ^ 2))
              (Ioi (0 : ℝ)) volume :=
            (((hdiff_int x hx0).mul_const _).add (hM₀_int.mul_const _)).const_mul _
          rw [← ofReal_integral_eq_lintegral_ofReal hint_y
            (Eventually.of_forall fun y ↦ mul_nonneg (mul_nonneg zero_le_two (hw_nn x))
              (add_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
                (mul_nonneg (sq_nonneg _) (sq_nonneg _))))]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [integral_const_mul,
            integral_add ((hdiff_int x hx0).mul_const _) (hM₀_int.mul_const _),
            integral_mul_const, integral_mul_const]
          have hF1 : ‖b x‖ ^ 2 ≤ B₁ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hb_bd x) 2
          have hF2 : ‖b x - b 0‖ ^ 2 ≤ B₂ ^ 2 * ε ^ 2 := by
            have h1 : ‖b x - b 0‖ ≤ B₂ * ε :=
              (hb_lip x).trans (by rw [abs_of_pos hx0]; exact mul_le_mul_of_nonneg_left hx_le hB₂)
            simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) h1 2
          have hx2 : x ^ 2 ≤ ε ^ 2 := pow_le_pow_left₀ hx0.le hx_le 2
          have hd1 : ∫ y in Ioi (0 : ℝ), ‖M x y - M₀ y‖ ^ 2 ≤ K₁ * ε ^ 2 :=
            (hdiff_bd x hx0).trans (mul_le_mul_of_nonneg_left hx2 hK₁)
          have ht1 : (∫ y in Ioi (0 : ℝ), ‖M x y - M₀ y‖ ^ 2) * ‖b x‖ ^ 2 ≤
              K₁ * B₁ ^ 2 * ε ^ 2 := by
            calc _ ≤ (K₁ * ε ^ 2) * B₁ ^ 2 :=
                  mul_le_mul hd1 hF1 (sq_nonneg _) (mul_nonneg hK₁ (sq_nonneg ε))
              _ = _ := by ring
          have ht2 : (∫ y in Ioi (0 : ℝ), ‖M₀ y‖ ^ 2) * ‖b x - b 0‖ ^ 2 ≤
              K₀ * B₂ ^ 2 * ε ^ 2 := by
            calc _ ≤ K₀ * (B₂ ^ 2 * ε ^ 2) := mul_le_mul hM₀_bd hF2 (sq_nonneg _) hK₀
              _ = _ := by ring
          have hsum : (∫ y in Ioi (0 : ℝ), ‖M x y - M₀ y‖ ^ 2) * ‖b x‖ ^ 2 +
              (∫ y in Ioi (0 : ℝ), ‖M₀ y‖ ^ 2) * ‖b x - b 0‖ ^ 2 ≤
              (K₁ * B₁ ^ 2 + K₀ * B₂ ^ 2) * ε ^ 2 := by
            calc _ ≤ K₁ * B₁ ^ 2 * ε ^ 2 + K₀ * B₂ ^ 2 * ε ^ 2 := add_le_add ht1 ht2
              _ = _ := by ring
          exact mul_le_mul_of_nonneg_left hsum (mul_nonneg zero_le_two (hw_nn x))
    _ = ENNReal.ofReal (2 * (K₁ * B₁ ^ 2 + K₀ * B₂ ^ 2) * ε ^ 2) := by
        have hconst_nn : 0 ≤ (K₁ * B₁ ^ 2 + K₀ * B₂ ^ 2) * ε ^ 2 :=
          mul_nonneg (add_nonneg (mul_nonneg hK₁ (sq_nonneg B₁)) (mul_nonneg hK₀ (sq_nonneg B₂)))
            (sq_nonneg ε)
        rw [← ofReal_integral_eq_lintegral_ofReal ((hw_int.const_mul 2).mul_const _)
          (Eventually.of_forall fun x ↦ mul_nonneg (mul_nonneg zero_le_two (hw_nn x)) hconst_nn),
          integral_mul_const, integral_const_mul, hw_one]
        congr 1; ring

private lemma blOp3_boundary_limit_freq_bound {m : ℝ → ℝ → Euc2 → ℂ} {A : ℝ≥0}
    (hm : IsHardyMihlinSymbol m A)
    {φ : Euclid3 → ℝ} (hφ : IsSmoothCompactSupportedOn Set.univ φ)
    {Cφ : ℝ} (hCφ_nn : 0 ≤ Cφ)
    (hφ_dec : ∀ x : ℝ, ∀ ξ' : Euc2,
      ‖𝓕 (horizSlice (φ ∘ prodToHalf3) x) ξ'‖ ≤ Cφ / (1 + ‖ξ'‖ ^ 2) ^ 4)
    (hφ_lip : ∀ x₁ x₂ : ℝ, ∀ ξ' : Euc2,
      ‖𝓕 (horizSlice (φ ∘ prodToHalf3) x₁) ξ' - 𝓕 (horizSlice (φ ∘ prodToHalf3) x₂) ξ'‖ ≤
        Cφ * |x₁ - x₂| / (1 + ‖ξ'‖ ^ 2) ^ 4)
    {m₀ : ℝ → Euc2 → ℂ} (hm₀_meas : Measurable (fun p : ℝ × Euc2 ↦ m₀ p.1 p.2))
    {C₀ C₁ : ℝ} (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hm₀_int : ∀ ξ' : Euc2, ξ' ≠ 0 →
      IntegrableOn (fun y : ℝ ↦ ‖m₀ y (-ξ')‖ ^ 2) (Ioi 0) volume)
    (hm₀_bd : ∀ ξ' : Euc2, ξ' ≠ 0 →
      ∫ y in Ioi (0 : ℝ), ‖m₀ y (-ξ')‖ ^ 2 ≤ C₀ * (1 + ‖ξ'‖ ^ 4))
    (hdiff_int : ∀ x > 0, ∀ ξ' : Euc2, ξ' ≠ 0 →
      IntegrableOn (fun y : ℝ ↦ ‖m x y (-ξ') - m₀ y (-ξ')‖ ^ 2) (Ioi 0) volume)
    (hdiff_bd : ∀ x > 0, ∀ ξ' : Euc2, ξ' ≠ 0 →
      ∫ y in Ioi (0 : ℝ), ‖m x y (-ξ') - m₀ y (-ξ')‖ ^ 2 ≤ C₁ * x ^ 2 * (1 + ‖ξ'‖ ^ 4))
    {ε : ℝ} (hε : 0 < ε) {ξ' : Euc2} (hξ' : ξ' ≠ 0) :
    (∫⁻ y in Ioi (0 : ℝ),
      ‖(∫ x in Ioi (0 : ℝ), m x y (-ξ') * (normalCutoffDeriv1D ε x : ℂ) *
          𝓕 (horizSlice (φ ∘ prodToHalf3) x) ξ') -
        m₀ y (-ξ') * 𝓕 (horizSlice (φ ∘ prodToHalf3) 0) ξ'‖ₑ ^ (2 : ℝ)) ≤
      ENNReal.ofReal (2 * (C₁ + C₀) * Cφ ^ 2 * ε ^ 2 *
        ((1 + ‖ξ'‖ ^ 4) / (1 + ‖ξ'‖ ^ 2) ^ 8)) := by
  let D : ℝ := (1 + ‖ξ'‖ ^ 2) ^ 4
  let N : ℝ := 1 + ‖ξ'‖ ^ 4
  have hD_pos : 0 < D := by dsimp only [D]; positivity
  have hN_nn : 0 ≤ N := by dsimp only [N]; positivity
  have hM_joint : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ m p.2 p.1 (-ξ'))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    have hc : ContinuousOn (fun p : ℝ × ℝ ↦ m p.2 p.1 (-ξ')) (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) :=
      hm.2.2.comp
        ((continuous_snd.prodMk continuous_fst).prodMk continuous_const).continuousOn
        fun p hp ↦ ⟨⟨hp.2, hp.1⟩, by simpa using hξ'⟩
    refine aestronglyMeasurable_of_continuousOn_null_compl
      (isOpen_Ioi.prod isOpen_Ioi).measurableSet ?_ hc
    have heq : (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ))ᶜ =
        (Ioi (0 : ℝ))ᶜ ×ˢ univ ∪ univ ×ˢ (Ioi (0 : ℝ))ᶜ := by
      ext ⟨a, b⟩
      simp only [mem_compl_iff, mem_prod, mem_Ioi, mem_union, mem_univ,
        and_true, true_and, not_and_or]
    rw [heq]
    exact measure_union_null
      (by
        rw [Measure.prod_prod, Measure.restrict_apply measurableSet_Ioi.compl,
          compl_inter_self, measure_empty, zero_mul])
      (by
        rw [Measure.prod_prod, Measure.restrict_apply measurableSet_Ioi.compl,
          compl_inter_self, measure_empty, mul_zero])
  have hM_x_meas : ∀ y > 0, AEStronglyMeasurable (fun x ↦ m x y (-ξ'))
      (volume.restrict (Ioi (0 : ℝ))) := fun y hy ↦
    (hm.2.2.comp ((continuous_id.prodMk continuous_const).prodMk continuous_const).continuousOn
      fun x hx ↦ ⟨⟨hx, hy⟩, by simpa using hξ'⟩).aestronglyMeasurable measurableSet_Ioi
  have hM_x_bd : ∀ y > 0, ∃ Ma ≥ 0, ∀ x ∈ Ioi (0 : ℝ), ‖m x y (-ξ')‖ ≤ Ma := fun y hy ↦
    ⟨(A : ℝ) / y, div_nonneg A.coe_nonneg hy.le, fun x hx ↦ by
      have hx0 : 0 < x := hx
      have h0 := hm.2.1 x hx0 y hy 0 (by norm_num) (-ξ') (neg_ne_zero.mpr hξ')
      simp only [norm_iteratedFDeriv_zero, pow_zero, div_one] at h0
      exact h0.trans (div_le_div_of_nonneg_left A.coe_nonneg hy (by linarith))⟩
  have hres := freq_bound_abstract_hl (B₁ := Cφ / D) (B₂ := Cφ / D)
    (K₁ := C₁ * N) (K₀ := C₀ * N) (M₀ := fun y ↦ m₀ y (-ξ'))
    (div_nonneg hCφ_nn hD_pos.le)
    (mul_nonneg hC₁ hN_nn) (mul_nonneg hC₀ hN_nn)
    (normalCutoffDeriv1D_contDiff ε).continuous (normalCutoffDeriv1D_nonneg hε)
    (integrableOn_normalCutoffDeriv1D hε) (integral_Ioi_normalCutoffDeriv1D hε)
    (fun x hgt ↦ normalCutoffDeriv1D_eq_zero_of_gt hε hgt)
    hM_joint hM_x_meas hM_x_bd
    (hm₀_meas.comp (measurable_id.prodMk measurable_const))
    ((continuous_fourier_slice_hl hφ).comp (continuous_id.prodMk continuous_const))
    (fun x ↦ hφ_dec x ξ')
    (fun x ↦ by
      have h1 := hφ_lip x 0 ξ'
      rw [sub_zero, mul_div_right_comm] at h1
      exact h1)
    (hm₀_int ξ' hξ') (hm₀_bd ξ' hξ')
    (fun x hx ↦ hdiff_int x hx ξ' hξ')
    (fun x hx ↦ (hdiff_bd x hx ξ' hξ').trans_eq (by dsimp only [N]; ring))
  refine hres.trans_eq (congrArg ENNReal.ofReal ?_)
  have hD2 : D ^ 2 = (1 + ‖ξ'‖ ^ 2) ^ 8 := by dsimp only [D]; rw [← pow_mul]
  rw [div_pow, hD2]
  dsimp only [N]
  ring

/-- **$L^2$ Boundary Limit for `blOp3`**: if `m x y (-ξ') → m₀ y (-ξ')` in $L^2_y(0, \infty)$
with rate $O(x (1 + \|\xi'\|^2))$, then pairing `blOp3 m f` with `(∂₂ η_ε) φ` converges as
$\varepsilon \to 0^+$ to pairing `f` with `invFourier2D (fun t ξ' ↦ m₀ t (-ξ')) φ`. -/
public theorem blOp3_boundary_limit_L2 {m : ℝ → ℝ → Euc2 → ℂ} {A : ℝ≥0}
    (hm : IsHardyMihlinSymbol m A)
    {f : Euclid3 → ℂ} (hf : MemLp f (pQ3 2) μHs3)
    {φ : Euclid3 → ℝ} (hφ : IsSmoothCompactSupportedOn Set.univ φ)
    {m₀ : ℝ → Euc2 → ℂ} (hm₀_meas : Measurable (fun p : ℝ × Euc2 ↦ m₀ p.1 p.2))
    {C₀ C₁ : ℝ} (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hm₀_int : ∀ ξ' : Euc2, ξ' ≠ 0 →
      IntegrableOn (fun y : ℝ ↦ ‖m₀ y (-ξ')‖ ^ 2) (Ioi 0) volume)
    (hm₀_bd : ∀ ξ' : Euc2, ξ' ≠ 0 →
      ∫ y in Ioi (0 : ℝ), ‖m₀ y (-ξ')‖ ^ 2 ≤ C₀ * (1 + ‖ξ'‖ ^ 4))
    (hdiff_int : ∀ x > 0, ∀ ξ' : Euc2, ξ' ≠ 0 →
      IntegrableOn (fun y : ℝ ↦ ‖m x y (-ξ') - m₀ y (-ξ')‖ ^ 2) (Ioi 0) volume)
    (hdiff_bd : ∀ x > 0, ∀ ξ' : Euc2, ξ' ≠ 0 →
      ∫ y in Ioi (0 : ℝ), ‖m x y (-ξ') - m₀ y (-ξ')‖ ^ 2 ≤ C₁ * x ^ 2 * (1 + ‖ξ'‖ ^ 4)) :
    Tendsto (fun ε : ℝ ↦
      ∫ x in halfSpace3, blOp3 (by norm_num : (1 : ℝ) < 2) hm hf x *
        ((normalCutoffDeriv1D ε (x 2) * φ x : ℝ) : ℂ))
      (𝓝[>] 0)
      (𝓝 (∫ y in halfSpace3, f y * invFourier2D (fun t ξ' ↦ m₀ t (-ξ')) φ y)) := by
  have h12 : (1 : ℝ) < 2 := by norm_num
  have hcomp := comp_prodToHalf3_props hφ
  obtain ⟨Cφ, hCφ_nn, hφ_dec, hφ_lip⟩ := fourier_horizSlice_decay_and_lip 4 hcomp.1 hcomp.2
  have hF0_cont : Continuous (fun ξ' : Euc2 ↦ 𝓕 (horizSlice (φ ∘ prodToHalf3) 0) ξ') := by
    have heq : horizSlice (φ ∘ prodToHalf3) 0 = ⇑(horizSliceSchwartz hcomp.1 hcomp.2 0) :=
      funext fun x' ↦ (horizSliceSchwartz_apply hcomp.1 hcomp.2 0 x').symm
    rw [heq]
    exact (horizSliceSchwartz hcomp.1 hcomp.2 0).integrable.continuous_fourier
  have hm_meas_ae : AEStronglyMeasurable
      (fun p : (ℝ × ℝ) × Euc2 ↦ m p.1.1 p.1.2 (-p.2))
      (((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))).prod
        (volume : Measure Euc2)) := by
    let U : Set ((ℝ × ℝ) × Euc2) := (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) ×ˢ ({0}ᶜ : Set Euc2)
    have hcont_m : ContinuousOn (fun p : (ℝ × ℝ) × Euc2 ↦ m p.1.1 p.1.2 (-p.2)) U :=
      hm.2.2.comp (continuous_fst.prodMk continuous_snd.neg).continuousOn
        fun p hp ↦ ⟨hp.1, by simpa using hp.2⟩
    refine aestronglyMeasurable_of_continuousOn_null_compl
      ((isOpen_Ioi.prod isOpen_Ioi).prod isOpen_compl_singleton).measurableSet ?_ hcont_m
    have h1 : (volume.restrict (Ioi (0 : ℝ))) (Ioi (0 : ℝ))ᶜ = 0 := by
      rw [Measure.restrict_apply measurableSet_Ioi.compl, compl_inter_self, measure_empty]
    have h2 : (volume : Measure Euc2) ({0}ᶜ : Set Euc2)ᶜ = 0 := by simp
    have hUeq : Uᶜ = (((Ioi (0 : ℝ))ᶜ ×ˢ univ) ∪ (univ ×ˢ (Ioi (0 : ℝ))ᶜ)) ×ˢ univ ∪
        univ ×ˢ ({0}ᶜ : Set Euc2)ᶜ := by
      ext ⟨⟨x, y⟩, ξ'⟩
      simp only [U, mem_compl_iff, mem_prod, mem_Ioi, mem_union, mem_univ, mem_singleton_iff,
        and_true, true_and, not_and_or, not_not]
    rw [hUeq]
    refine measure_union_null ?_ (by rw [Measure.prod_prod, h2, mul_zero])
    rw [Measure.prod_prod,
      measure_union_null (by rw [Measure.prod_prod, h1, zero_mul])
        (by rw [Measure.prod_prod, h1, mul_zero]), zero_mul]
  let T : Euclid3 → ℂ := invFourier2D (fun t ξ' ↦ m₀ t (-ξ')) φ
  let f₀ : ℝ × Euc2 → ℂ := fun p ↦ m₀ p.1 (-p.2) * 𝓕 (horizSlice (φ ∘ prodToHalf3) 0) p.2
  have hf₀_meas : Measurable f₀ :=
    (hm₀_meas.comp (measurable_fst.prodMk measurable_snd.neg)).mul
      (hF0_cont.measurable.comp measurable_snd)
  obtain ⟨hf₀_ae, hT_memLp⟩ :=
    blOp3_boundary_limit_target_props hφ hφ_dec hm₀_meas hC₀ hm₀_int hm₀_bd
  let K_int : ℝ := ∫ ξ' : Euc2, (1 + ‖ξ'‖ ^ 4) / (1 + ‖ξ'‖ ^ 2) ^ 8
  have hK_int : Integrable (fun ξ' : Euc2 ↦ (1 + ‖ξ'‖ ^ 4) / (1 + ‖ξ'‖ ^ 2) ^ 8) volume :=
    integrable_one_add_pow4_div (n := 8) (by norm_num)
  let C_tot : ℝ := Real.sqrt (2 * (C₁ + C₀) * Cφ ^ 2 * K_int)
  have hbound : ∀ ε > 0,
      ‖(∫ x in halfSpace3, blOp3 h12 hm hf x *
          ((normalCutoffDeriv1D ε (x 2) * φ x : ℝ) : ℂ)) -
        (∫ y in halfSpace3, f y * T y)‖ ≤ lpNorm f (pQ3 2) μHs3 * (C_tot * ε) := fun ε hε ↦ by
    have hψ_ε := normalCutoffDeriv1D_mul_isSmoothCompactSupportedOn hε hφ
    rw [blOp3_duality h12 hm hf hψ_ε]
    let Bε : Euclid3 → ℂ := fun y ↦ blTest (blTranspose m) (testOfReal3 hψ_ε) (half3ToProd y)
    have hBε_mem : MemLp Bε (pQ3 2) μHs3 := by
      simpa only [show (2 : ℝ) / (2 - 1) = 2 by norm_num] using
        blTest_transpose_memLp_hs3 h12 hm (testOfReal3 hψ_ε)
    rw [← integral_sub (integrable_mul_of_memLp_two_hl hf hBε_mem)
      (integrable_mul_of_memLp_two_hl hf hT_memLp)]
    have hsub_eq : (fun y ↦ f y * Bε y - f y * T y) = fun y ↦ f y * (Bε y - T y) := by
      ext y; ring
    rw [hsub_eq]
    refine (norm_integral_mul_le_lpNorm_two_hl hf (hBε_mem.sub hT_memLp)).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    let gε : ℝ → Euc2 → ℂ := fun y ξ' ↦
      (∫ x in Ioi (0 : ℝ), m x y (-ξ') * (normalCutoffDeriv1D ε x : ℂ) *
          𝓕 (horizSlice (φ ∘ prodToHalf3) x) ξ') -
        f₀ (y, ξ')
    have hgε_repr := blOp3_boundary_limit_slice_repr hm hφ hφ_dec hε hf₀_ae
    have h2 : pQ3 2 = 2 := pQ3_two
    have hBT_meas : AEStronglyMeasurable (fun x ↦ Bε x - T x) μHs3 :=
      (hBε_mem.sub hT_memLp).aestronglyMeasurable
    have hlint_BT : ∫⁻ x in halfSpace3, ‖Bε x - T x‖ₑ ^ (2 : ℝ) ≤
        ENNReal.ofReal (2 * (C₁ + C₀) * Cφ ^ 2 * K_int * ε ^ 2) := by
      have hcomp_meas : AEStronglyMeasurable (fun z : ℝ × Euc2 ↦
          Bε (prodToHalf3 z) - T (prodToHalf3 z)) (μHalf Euc2) :=
        hBT_meas.comp_measurePreserving measurePreserving_prodToHalf3_hs
      rw [μHalf_eq_prod_hl] at hcomp_meas
      have hstep1 : ∫⁻ x in halfSpace3, ‖Bε x - T x‖ₑ ^ (2 : ℝ) =
          ∫⁻ y in Ioi (0 : ℝ), ∫⁻ x' : Euc2,
            ‖Bε (prodToHalf3 (y, x')) - T (prodToHalf3 (y, x'))‖ₑ ^ (2 : ℝ) := by
        rw [← measurePreserving_prodToHalf3_hs.lintegral_comp_emb measurableEmbedding_prodToHalf3_hl
          (fun x ↦ ‖Bε x - T x‖ₑ ^ (2 : ℝ))]
        rw [μHalf_eq_prod_hl, lintegral_prod _ (hcomp_meas.eNorm.pow_const (2 : ℝ))]
      rw [hstep1]
      have hstep2 : ∫⁻ y in Ioi (0 : ℝ), ∫⁻ x' : Euc2,
            ‖Bε (prodToHalf3 (y, x')) - T (prodToHalf3 (y, x'))‖ₑ ^ (2 : ℝ) =
          ∫⁻ y in Ioi (0 : ℝ), ∫⁻ ξ' : Euc2, ‖gε y ξ'‖ₑ ^ (2 : ℝ) := by
        refine lintegral_congr_ae ?_
        dsimp only at hgε_repr
        filter_upwards [hgε_repr] with y ⟨hg1, hg2, heq⟩
        have heq' : ∀ x' : Euc2, Bε (prodToHalf3 (y, x')) - T (prodToHalf3 (y, x')) =
            invFourierFun (gε y) x' := heq
        simp_rw [heq']
        exact (plancherel_invFourier hg1 hg2).2
      rw [hstep2]
      have hgε_meas : AEStronglyMeasurable (fun p : ℝ × Euc2 ↦ gε p.1 p.2)
          ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
        have hF_cont : Continuous (fun p : ℝ × Euc2 ↦
            (normalCutoffDeriv1D ε p.1 : ℂ) * 𝓕 (horizSlice (φ ∘ prodToHalf3) p.1) p.2) :=
          (Complex.continuous_ofReal.comp
            ((normalCutoffDeriv1D_contDiff ε).continuous.comp continuous_fst)).mul
            (continuous_fourier_slice_hl hφ)
        have hprod_meas : AEStronglyMeasurable (fun q : (ℝ × Euc2) × ℝ ↦
            m q.2 q.1.1 (-q.1.2) *
              ((normalCutoffDeriv1D ε q.2 : ℂ) * 𝓕 (horizSlice (φ ∘ prodToHalf3) q.2) q.1.2))
            (((volume.restrict (Ioi (0 : ℝ))).prod volume).prod
              (volume.restrict (Ioi (0 : ℝ)))) := by
          let σ : (ℝ × Euc2) × ℝ → (ℝ × ℝ) × Euc2 := fun q ↦ ((q.2, q.1.1), q.1.2)
          have hmpσ : MeasurePreserving σ
              (((volume.restrict (Ioi (0 : ℝ))).prod volume).prod (volume.restrict (Ioi (0 : ℝ))))
              (((volume.restrict (Ioi (0 : ℝ))).prod
                (volume.restrict (Ioi (0 : ℝ)))).prod volume) := by
            have h1 := Measure.measurePreserving_swap
              (μ := (volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure Euc2))
              (ν := volume.restrict (Ioi (0 : ℝ)))
            have h2 := (measurePreserving_prodAssoc
              (volume.restrict (Ioi (0 : ℝ))) (volume.restrict (Ioi (0 : ℝ)))
              (volume : Measure Euc2)).symm
            exact h2.comp h1
          have h1 := hm_meas_ae.comp_measurePreserving hmpσ
          have h2 : Continuous (fun q : (ℝ × Euc2) × ℝ ↦
              (normalCutoffDeriv1D ε q.2 : ℂ) * 𝓕 (horizSlice (φ ∘ prodToHalf3) q.2) q.1.2) :=
            hF_cont.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst))
          exact h1.mul h2.aestronglyMeasurable
        have hint_m : AEStronglyMeasurable (fun p : ℝ × Euc2 ↦
            ∫ x in Ioi (0 : ℝ),
              m x p.1 (-p.2) * (normalCutoffDeriv1D ε x : ℂ) *
                𝓕 (horizSlice (φ ∘ prodToHalf3) x) p.2)
            ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
          have := hprod_meas.integral_prod_right'
          exact this.congr (Eventually.of_forall fun p ↦
            setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by ring)
        exact hint_m.sub hf₀_meas.aestronglyMeasurable
      rw [lintegral_lintegral_swap (hgε_meas.eNorm.pow_const (2 : ℝ))]
      have hξ_bd : ∀ᵐ ξ' : Euc2 ∂volume,
          (∫⁻ y in Ioi (0 : ℝ), ‖gε y ξ'‖ₑ ^ (2 : ℝ)) ≤
            ENNReal.ofReal (2 * (C₁ + C₀) * Cφ ^ 2 * ε ^ 2 *
              ((1 + ‖ξ'‖ ^ 4) / (1 + ‖ξ'‖ ^ 2) ^ 8)) := by
        filter_upwards [Measure.ae_ne (volume : Measure Euc2) 0] with ξ' hξ'
        exact blOp3_boundary_limit_freq_bound hm hφ hCφ_nn hφ_dec hφ_lip hm₀_meas hC₀ hC₁
          hm₀_int hm₀_bd hdiff_int hdiff_bd hε hξ'
      refine (lintegral_mono_ae hξ_bd).trans ?_
      rw [← ofReal_integral_eq_lintegral_ofReal (hK_int.const_mul _)
        (Eventually.of_forall fun _ ↦ by positivity), integral_const_mul]
      refine ENNReal.ofReal_le_ofReal (le_of_eq (by dsimp only [K_int]; ring))
    have hK_nn : 0 ≤ K_int := integral_nonneg fun _ ↦ by positivity
    simp only [lpNorm, h2]
    change (eLpNorm (fun x ↦ Bε x - T x) 2 μHs3).toReal ≤ C_tot * ε
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      ENNReal.ofNat_ne_top hBT_meas]
    simp only [ENNReal.toReal_ofNat, one_div]
    have h1 := ENNReal.rpow_le_rpow hlint_BT (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹)
    have h2' : (ENNReal.ofReal (2 * (C₁ + C₀) * Cφ ^ 2 * K_int * ε ^ 2)) ^ (2 : ℝ)⁻¹ =
        ENNReal.ofReal (C_tot * ε) := by
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹),
        ← one_div, ← Real.sqrt_eq_rpow, Real.sqrt_mul (by positivity), Real.sqrt_sq hε.le]
    rw [h2'] at h1
    calc ((∫⁻ x in halfSpace3, ‖Bε x - T x‖ₑ ^ (2 : ℝ)) ^ (2 : ℝ)⁻¹).toReal
        ≤ (ENNReal.ofReal (C_tot * ε)).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
      _ = C_tot * ε := ENNReal.toReal_ofReal (mul_nonneg (Real.sqrt_nonneg _) hε.le)
  rw [Metric.tendsto_nhds]
  intro δ hδ
  have hM_nn : 0 ≤ lpNorm f (pQ3 2) μHs3 * C_tot :=
    mul_nonneg ENNReal.toReal_nonneg (Real.sqrt_nonneg _)
  have hpos : 0 < lpNorm f (pQ3 2) μHs3 * C_tot + 1 := by linarith
  filter_upwards [Ioo_mem_nhdsGT (div_pos hδ hpos)] with ε ⟨hε0, hεlt⟩
  rw [dist_eq_norm]
  calc ‖(∫ x in halfSpace3, blOp3 h12 hm hf x *
            ((normalCutoffDeriv1D ε (x 2) * φ x : ℝ) : ℂ)) -
          (∫ y in halfSpace3, f y * T y)‖
      ≤ lpNorm f (pQ3 2) μHs3 * (C_tot * ε) := hbound ε hε0
    _ = (lpNorm f (pQ3 2) μHs3 * C_tot) * ε := by ring
    _ ≤ (lpNorm f (pQ3 2) μHs3 * C_tot) * (δ / (lpNorm f (pQ3 2) μHs3 * C_tot + 1)) := by
        gcongr
    _ < (lpNorm f (pQ3 2) μHs3 * C_tot + 1) * (δ / (lpNorm f (pQ3 2) μHs3 * C_tot + 1)) := by
        gcongr; linarith
    _ = δ := by field_simp [hpos.ne']

end BoundaryLimitL2

end PaperLib.Analysis.StokesOseenExterior.TruncatedStokes
