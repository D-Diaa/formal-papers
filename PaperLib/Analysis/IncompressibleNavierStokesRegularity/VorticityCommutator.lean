module

public import PaperLib.Analysis.IncompressibleNavierStokesRegularity.SliceVorticityPde
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Convolution

import PaperLib.Analysis.IncompressibleNavierStokesRegularity.Basic.Interpolation
import PaperLib.Analysis.IncompressibleNavierStokesRegularity.MollifiedPde
import PaperLib.Analysis.IncompressibleNavierStokesRegularity.SuitabilityScaling
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Space-Time Vorticity Mollification and Time-Regularization Convergence

Constructs domain-parameterized spatial and product space-time mollifications from arbitrary
`ContDiffBump` kernels, derives the pointwise smooth vorticity PDE for $\omega_{\varphi,\psi}$
on an arbitrary backward parabolic cylinder $Q(z_0, R_0)$ under $v_2 = 0$, and proves $L^2$
convergence as the temporal mollification radius tends to $0^+$ at fixed spatial kernel $\varphi$.

## Main definitions
* `spatialBump`, `spatialKer`, `stKer`: radial spatial bump, normalized spatial kernel, and
  product space-time mollifier kernel for general `ContDiffBump` kernels.
* `spatialMollify`, `stMollify`: domain-parameterized spatial and space-time mollifications.
* `sliceConv`, `sliceConvDeriv`: fixed-time spatial slice mollification and coordinate partials.

## Main results
* `stMollify_vorticityComp_pde`: pointwise advection-diffusion PDE for $\omega_{\varphi,\psi}$.
* `tendsto_setIntegral_sq_stMollify_sub_sliceConv`,
  `tendsto_setIntegral_sq_fderiv_fst_stMollify_sub_sliceConvDeriv`: $L^2(B \times I)$ convergence
  as the temporal bump radius tends to $0^+$.

## References
* K. O. Friedrichs, *The identity of weak and strong extensions of differential operators*,
  Trans. Amer. Math. Soc. **55** (1944), 132–151, DOI `10.1090/s0002-9947-1944-0009701-0`.
* J. Rauch, *Partial Differential Equations*, Springer, 1991, DOI `10.1007/978-1-4612-0953-9`.
-/

public section

noncomputable section

namespace PaperLib.Analysis.IncompressibleNavierStokesRegularity

open IncompressibleNavierStokes
open EuclideanSpace MeasureTheory Metric Set Filter Topology ContinuousLinearMap
open scoped ContDiff Convolution Gradient Laplacian RealInnerProductSpace Topology

local instance instIsAddHaarMeasureSpacetime3 :
    Measure.IsAddHaarMeasure (volume : Measure Spacetime3) :=
  Measure.prod.instIsAddHaarMeasure volume volume

local instance instIsNegInvariantSpacetime3 :
    (volume : Measure Spacetime3).IsNegInvariant :=
  ⟨by
    change Measure.map Neg.neg (volume.prod volume) = volume.prod volume
    have h1 : (Neg.neg : Spacetime3 → Spacetime3) = Prod.map Neg.neg Neg.neg := rfl
    rw [h1, ← Measure.map_prod_map _ _ measurable_neg measurable_neg,
      Measure.map_neg_eq_self, Measure.map_neg_eq_self]⟩

/-! ### 1. General bump kernels, domain mollification, and derivative calculus -/

/-- Radial spatial bump of inner radius `r / 2` and outer radius `r > 0` centered at `0 : Vec3`. -/
@[expose] def spatialBump {r : ℝ} (hr : 0 < r) : ContDiffBump (0 : Vec3) :=
  ⟨r / 2, r, half_pos hr, half_lt_self hr⟩

@[simp] lemma spatialBump_rIn {r : ℝ} (hr : 0 < r) : (spatialBump hr).rIn = r / 2 := rfl

@[simp] lemma spatialBump_rOut {r : ℝ} (hr : 0 < r) : (spatialBump hr).rOut = r := rfl

/-- Normalized radial spatial mollifier kernel `η_r` supported in `ball 0 r`. -/
abbrev spatialKer {r : ℝ} (hr : 0 < r) : Vec3 → ℝ :=
  (spatialBump hr).normed (volume : Measure Vec3)

/-- Product space-time mollifier kernel `K_{φ, ψ}(x, t) = φ.normed(x) * ψ.normed(t)`. -/
@[expose] def stKer (φ : ContDiffBump (0 : Vec3)) (ψ : ContDiffBump (0 : ℝ))
    (z : Spacetime3) : ℝ :=
  φ.normed (volume : Measure Vec3) z.1 * ψ.normed (volume : Measure ℝ) z.2

/-- Spatial mollification on a domain `U ⊆ ℝ³` extended by zero outside `U`. -/
def spatialMollify (U : Set Vec3) (φ : ContDiffBump (0 : Vec3)) (f : Vec3 → ℝ) : Vec3 → ℝ :=
  φ.normed (volume : Measure Vec3) ⋆[lsmul ℝ ℝ, volume] (U.indicator f)

/-- Space-time mollification on a domain `Q ⊆ ℝ³ × ℝ` extended by zero outside `Q`. -/
def stMollify (Q : Set Spacetime3) (φ : ContDiffBump (0 : Vec3)) (ψ : ContDiffBump (0 : ℝ))
    (f : Spacetime3 → ℝ) : Spacetime3 → ℝ :=
  stKer φ ψ ⋆[lsmul ℝ ℝ, volume] (Q.indicator f)

/-- Spatial slice mollification `sliceConv U φ f (x, t) = (φ_normed ⋆ (1_U f(·, t)))(x)`. -/
def sliceConv (U : Set Vec3) (φ : ContDiffBump (0 : Vec3)) (f : Spacetime3 → ℝ)
    (z : Spacetime3) : ℝ :=
  spatialMollify U φ (fun y ↦ f (y, z.2)) z.1

/-- Coordinate partial derivative of `sliceConv U φ f` in direction `j : Fin 3`. -/
def sliceConvDeriv (U : Set Vec3) (φ : ContDiffBump (0 : Vec3)) (f : Spacetime3 → ℝ)
    (j : Fin 3) (z : Spacetime3) : ℝ :=
  fderiv ℝ (spatialMollify U φ (fun y ↦ f (y, z.2))) z.1 (single j 1)

lemma spatialMollify_eq_convolution (U : Set Vec3) (φ : ContDiffBump (0 : Vec3)) (f : Vec3 → ℝ) :
    spatialMollify U φ f =
      φ.normed (volume : Measure Vec3) ⋆[lsmul ℝ ℝ, volume] (U.indicator f) := by
  rw [spatialMollify]

lemma sliceConv_apply (U : Set Vec3) (φ : ContDiffBump (0 : Vec3)) (f : Spacetime3 → ℝ)
    (z : Spacetime3) :
    sliceConv U φ f z = spatialMollify U φ (fun y ↦ f (y, z.2)) z.1 := by rw [sliceConv]

lemma sliceConvDeriv_apply (U : Set Vec3) (φ : ContDiffBump (0 : Vec3)) (f : Spacetime3 → ℝ)
    (j : Fin 3) (z : Spacetime3) :
    sliceConvDeriv U φ f j z =
      fderiv ℝ (spatialMollify U φ (fun y ↦ f (y, z.2))) z.1 (single j 1) := by rw [sliceConvDeriv]

@[simp] lemma spatialMollify_zero (U : Set Vec3) (φ : ContDiffBump (0 : Vec3)) (x : Vec3) :
    spatialMollify U φ 0 x = 0 := by simp [spatialMollify, convolution_def]

@[simp] lemma stMollify_zero (Q : Set Spacetime3) (φ : ContDiffBump (0 : Vec3))
    (ψ : ContDiffBump (0 : ℝ)) (z : Spacetime3) :
    stMollify Q φ ψ 0 z = 0 := by simp [stMollify, convolution_def]

private lemma bump_normed_eq_zero_of_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (φ : ContDiffBump (0 : E)) {μ : Measure E} [μ.IsAddHaarMeasure]
    {x : E} (hx : φ.rOut ≤ ‖x‖) : φ.normed μ x = 0 := by
  by_contra hne
  have hmem : x ∈ ball (0 : E) φ.rOut :=
    φ.support_normed_eq (μ := μ) ▸ Function.mem_support.mpr hne
  rw [mem_ball_zero_iff] at hmem; linarith

lemma contDiff_spatialKer {r : ℝ} (hr : 0 < r) : ContDiff ℝ ∞ (spatialKer hr) :=
  (spatialBump hr).contDiff_normed

lemma hasCompactSupport_spatialKer {r : ℝ} (hr : 0 < r) : HasCompactSupport (spatialKer hr) :=
  (spatialBump hr).hasCompactSupport_normed

lemma spatialKer_eq_zero_of_le {r : ℝ} (hr : 0 < r) {x : Vec3} (hx : r ≤ ‖x‖) :
    spatialKer hr x = 0 :=
  bump_normed_eq_zero_of_le (spatialBump hr) hx

lemma spatialKer_nonneg {r : ℝ} (hr : 0 < r) (x : Vec3) : 0 ≤ spatialKer hr x :=
  (spatialBump hr).nonneg_normed x

lemma spatialKer_neg {r : ℝ} (hr : 0 < r) (x : Vec3) : spatialKer hr (-x) = spatialKer hr x :=
  (spatialBump hr).normed_neg x

lemma integral_spatialKer {r : ℝ} (hr : 0 < r) : ∫ x : Vec3, spatialKer hr x = 1 :=
  (spatialBump hr).integral_normed

lemma contDiff_stKer (φ : ContDiffBump (0 : Vec3)) (ψ : ContDiffBump (0 : ℝ)) :
    ContDiff ℝ ∞ (stKer φ ψ) :=
  (φ.contDiff_normed.comp contDiff_fst).mul (ψ.contDiff_normed.comp contDiff_snd)

lemma hasCompactSupport_stKer (φ : ContDiffBump (0 : Vec3)) (ψ : ContDiffBump (0 : ℝ)) :
    HasCompactSupport (stKer φ ψ) := by
  refine HasCompactSupport.of_support_subset_isCompact
    ((isCompact_closedBall (0 : Vec3) φ.rOut).prod (isCompact_closedBall (0 : ℝ) ψ.rOut)) ?_
  intro z hz
  rw [Function.mem_support] at hz
  refine ⟨mem_closedBall_zero_iff.mpr (le_of_not_gt fun hlt ↦
      hz (by simp [stKer, bump_normed_eq_zero_of_le φ hlt.le])),
    mem_closedBall_zero_iff.mpr (by
      rw [Real.norm_eq_abs]; exact le_of_not_gt fun hlt ↦ hz (by
        simp [stKer, bump_normed_eq_zero_of_le ψ (by simpa [Real.norm_eq_abs] using hlt.le)]))⟩

lemma stKer_eq_zero_of_notMem (φ : ContDiffBump (0 : Vec3)) (ψ : ContDiffBump (0 : ℝ))
    {z : Spacetime3} (hz : ¬ (‖z.1‖ < φ.rOut ∧ |z.2| < ψ.rOut)) :
    stKer φ ψ z = 0 := by
  rw [not_and_or, not_lt, not_lt] at hz
  rcases hz with h1 | h2
  · simp [stKer, bump_normed_eq_zero_of_le φ h1]
  · simp [stKer, bump_normed_eq_zero_of_le ψ (by simpa [Real.norm_eq_abs] using h2)]

private lemma fderiv_convolution_left_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
    [SFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant]
    {k f : E → ℝ} (hk_cs : HasCompactSupport k) (hk_cd : ContDiff ℝ 1 k)
    (hf : LocallyIntegrable f μ) (x v : E) :
    fderiv ℝ (k ⋆[lsmul ℝ ℝ, μ] f) x v = ∫ y : E, fderiv ℝ k (x - y) v * f y ∂μ := by
  let L : ℝ →L[ℝ] (E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) := ContinuousLinearMap.precompR E (lsmul ℝ ℝ).flip
  have hfd := hk_cs.hasFDerivAt_convolution_right (lsmul ℝ ℝ).flip hf hk_cd x
  rw [← convolution_flip, hfd.fderiv, convolution_def, ContinuousLinearMap.integral_apply
    ((hk_cs.fderiv ℝ).convolutionExists_right L hf (hk_cd.continuous_fderiv one_ne_zero) x) v]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  change ((lsmul ℝ ℝ).flip (f y)) (fderiv ℝ k (x - y) v) = _
  simp [smul_eq_mul]

private lemma laplacian_vec3_eq_sum {f : Vec3 → ℝ} (hf : ContDiff ℝ 2 f) (x : Vec3) :
    Δ f x = ∑ j : Fin 3, fderiv ℝ (fun y ↦ fderiv ℝ f y (single j 1)) x (single j 1) := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  rw [congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f b) x]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [EuclideanSpace.basisFun_apply (Fin 3) ℝ j, iteratedFDeriv_two_apply]
  have hfd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x
  rw [(hfd.hasFDerivAt.clm_apply (hasFDerivAt_const (single j 1) x)).fderiv]
  simp only [add_apply, comp_apply, zero_apply, map_zero, zero_add, flip_apply]; rfl

lemma stMollify_eq_integral {Q : Set Spacetime3} (hQ : MeasurableSet Q)
    (φ : ContDiffBump (0 : Vec3)) (ψ : ContDiffBump (0 : ℝ)) (f : Spacetime3 → ℝ)
    (z : Spacetime3) :
    stMollify Q φ ψ f z = ∫ w in Q, stKer φ ψ (z - w) * f w := by
  dsimp only [stMollify]; rw [← convolution_flip, convolution_def, ← integral_indicator hQ]
  refine integral_congr_ae (Eventually.of_forall fun w ↦ by by_cases hw : w ∈ Q <;> simp [hw])

lemma contDiff_stMollify {Q : Set Spacetime3} (hQ : MeasurableSet Q)
    (φ : ContDiffBump (0 : Vec3)) (ψ : ContDiffBump (0 : ℝ)) {f : Spacetime3 → ℝ}
    (hf : IntegrableOn f Q volume) :
    ContDiff ℝ ∞ (stMollify Q φ ψ f) :=
  (hasCompactSupport_stKer φ ψ).contDiff_convolution_left (lsmul ℝ ℝ) (contDiff_stKer φ ψ)
    (hf.integrable_indicator hQ).locallyIntegrable

lemma fderiv_stMollify_apply {Q : Set Spacetime3} (hQ : MeasurableSet Q)
    (φ : ContDiffBump (0 : Vec3)) (ψ : ContDiffBump (0 : ℝ)) {f : Spacetime3 → ℝ}
    (hf : IntegrableOn f Q volume) (z v : Spacetime3) :
    fderiv ℝ (stMollify Q φ ψ f) z v =
      ∫ w in Q, fderiv ℝ (stKer φ ψ) (z - w) v * f w := by
  dsimp only [stMollify]
  rw [fderiv_convolution_left_apply (hasCompactSupport_stKer φ ψ)
    ((contDiff_stKer φ ψ).of_le (by simp)) (hf.integrable_indicator hQ).locallyIntegrable z v,
    ← integral_indicator hQ]
  refine integral_congr_ae (Eventually.of_forall fun w ↦ by by_cases hw : w ∈ Q <;> simp [hw])

private lemma fderiv_stKer_sub_fst (φ : ContDiffBump (0 : Vec3)) (ψ : ContDiffBump (0 : ℝ))
    (z : Spacetime3) (t : ℝ) (y : Vec3) (j : Fin 3) :
    fderiv ℝ (fun y' ↦ stKer φ ψ (z.1 - y', z.2 - t)) y (single j 1) =
      -fderiv ℝ (stKer φ ψ) (z.1 - y, z.2 - t) (single j 1, 0) := by
  have h1 := ((contDiff_stKer φ ψ).differentiable (by simp) (z.1 - y, z.2 - t)).hasFDerivAt
  have h2 : HasFDerivAt (fun y' : Vec3 ↦ (z.1 - y', z.2 - t))
      ((-ContinuousLinearMap.id ℝ Vec3).prod (0 : Vec3 →L[ℝ] ℝ)) y := by
    simpa using ((hasFDerivAt_const z.1 y).sub (hasFDerivAt_id y)).prodMk
      (hasFDerivAt_const (z.2 - t) y)
  change fderiv ℝ ((stKer φ ψ) ∘ fun y' : Vec3 ↦ (z.1 - y', z.2 - t)) y (single j 1) = _
  rw [(h1.comp y h2).fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    neg_apply, ContinuousLinearMap.id_apply, zero_apply]
  rw [show (-(single j (1 : ℝ)), (0 : ℝ)) = -((single j (1 : ℝ), (0 : ℝ))) from by
    ext <;> simp, map_neg]

private lemma second_fderiv_stKer_sub_fst (φ : ContDiffBump (0 : Vec3)) (ψ : ContDiffBump (0 : ℝ))
    (z w : Spacetime3) (j : Fin 3) :
    fderiv ℝ (fun y ↦ fderiv ℝ (fun y' ↦ stKer φ ψ (z.1 - y', z.2 - w.2)) y (single j 1))
        w.1 (single j 1) =
      fderiv ℝ (fun u ↦ fderiv ℝ (stKer φ ψ) u (single j 1, 0)) (z - w) (single j 1, 0) := by
  rw [show (fun y ↦ fderiv ℝ (fun y' ↦ stKer φ ψ (z.1 - y', z.2 - w.2)) y (single j 1)) =
      fun y ↦ -fderiv ℝ (stKer φ ψ) (z.1 - y, z.2 - w.2) (single j 1, 0) from
    funext fun y ↦ fderiv_stKer_sub_fst φ ψ z w.2 y j]
  have hd_cd : ContDiff ℝ ∞ (fun u : Spacetime3 ↦ fderiv ℝ (stKer φ ψ) u (single j 1, 0)) :=
    ((contDiff_stKer φ ψ).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have h1 := (hd_cd.differentiable (by simp) (z - w)).hasFDerivAt
  have h2 : HasFDerivAt (fun y : Vec3 ↦ (z.1 - y, z.2 - w.2))
      ((-ContinuousLinearMap.id ℝ Vec3).prod (0 : Vec3 →L[ℝ] ℝ)) w.1 := by
    simpa using ((hasFDerivAt_const z.1 w.1).sub (hasFDerivAt_id w.1)).prodMk
      (hasFDerivAt_const (z.2 - w.2) w.1)
  change fderiv ℝ (-((fun u ↦ fderiv ℝ (stKer φ ψ) u (single j 1, 0)) ∘
      fun y : Vec3 ↦ (z.1 - y, z.2 - w.2))) w.1 (single j 1) = _
  rw [(h1.comp w.1 h2).neg.fderiv]
  simp only [neg_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, zero_apply]
  rw [show (-(single j (1 : ℝ)), (0 : ℝ)) = -((single j (1 : ℝ), (0 : ℝ))) from by
    ext <;> simp, map_neg, neg_neg]

lemma deriv_snd_stMollify {Q : Set Spacetime3} (hQ : MeasurableSet Q)
    (φ : ContDiffBump (0 : Vec3)) (ψ : ContDiffBump (0 : ℝ)) {f : Spacetime3 → ℝ}
    (hf : IntegrableOn f Q volume) (z : Spacetime3) :
    deriv (fun s ↦ stMollify Q φ ψ f (z.1, s)) z.2 =
      ∫ w in Q, -deriv (fun s ↦ stKer φ ψ (z.1 - w.1, z.2 - s)) w.2 * f w := by
  have hcd := contDiff_stMollify hQ φ ψ hf
  rw [deriv_slice_snd (hcd.differentiable (by simp) z),
    fderiv_stMollify_apply hQ φ ψ hf z (0, 1)]
  refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
  have h1 := ((contDiff_stKer φ ψ).differentiable (by simp) (z.1 - w.1, z.2 - w.2)).hasFDerivAt
  have h2 : HasFDerivAt (fun s : ℝ ↦ (z.1 - w.1, z.2 - s))
      ((0 : ℝ →L[ℝ] Vec3).prod (-ContinuousLinearMap.id ℝ ℝ)) w.2 :=
    (hasFDerivAt_const (z.1 - w.1) w.2).prodMk ((hasFDerivAt_id w.2).const_sub z.2)
  have hd : deriv (fun s ↦ stKer φ ψ (z.1 - w.1, z.2 - s)) w.2 =
      ((fderiv ℝ (stKer φ ψ) (z.1 - w.1, z.2 - w.2)).comp
        ((0 : ℝ →L[ℝ] Vec3).prod (-ContinuousLinearMap.id ℝ ℝ))) 1 :=
    (by simpa only [Function.comp_def] using h1.comp w.2 h2 :
      HasFDerivAt (fun s : ℝ ↦ stKer φ ψ (z.1 - w.1, z.2 - s)) _ w.2).hasDerivAt.deriv
  dsimp only
  rw [hd, show (z.1 - w.1, z.2 - w.2) = z - w from rfl]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, zero_apply,
    neg_apply, ContinuousLinearMap.id_apply]
  rw [show ((0 : Vec3), (-1 : ℝ)) = -((0 : Vec3), (1 : ℝ)) from by ext <;> simp, map_neg,
    neg_neg]

lemma fderiv_fst_stMollify {Q : Set Spacetime3} (hQ : MeasurableSet Q)
    (φ : ContDiffBump (0 : Vec3)) (ψ : ContDiffBump (0 : ℝ)) {f : Spacetime3 → ℝ}
    (hf : IntegrableOn f Q volume) (z : Spacetime3) (j : Fin 3) :
    fderiv ℝ (fun x ↦ stMollify Q φ ψ f (x, z.2)) z.1 (single j 1) =
      ∫ w in Q, -fderiv ℝ (fun y ↦ stKer φ ψ (z.1 - y, z.2 - w.2)) w.1 (single j 1) * f w := by
  have hcd := contDiff_stMollify hQ φ ψ hf
  rw [fderiv_slice_fst (hcd.differentiable (by simp) z) (single j 1),
    fderiv_stMollify_apply hQ φ ψ hf z (single j 1, 0)]
  refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
  dsimp only; rw [fderiv_stKer_sub_fst φ ψ z w.2 w.1 j, neg_neg]; rfl

private lemma integrableOn_mul_of_hasCompactSupport {α : Type*} [TopologicalSpace α]
    [MeasurableSpace α] [OpensMeasurableSpace α] {μ : Measure α} {S : Set α} {f g : α → ℝ}
    (hf : IntegrableOn f S μ) (hg_c : Continuous g) (hg_cs : HasCompactSupport g) :
    IntegrableOn (fun w ↦ f w * g w) S μ := by
  obtain ⟨C, hC⟩ := hg_cs.exists_bound_of_continuous hg_c
  exact (hf.norm.const_mul C).mono' (hf.aestronglyMeasurable.mul hg_c.aestronglyMeasurable)
    (Eventually.of_forall fun w ↦ by
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm C]
      exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using hC w) (abs_nonneg _))

lemma laplacian_fst_stMollify {Q : Set Spacetime3} (hQ : MeasurableSet Q)
    (φ : ContDiffBump (0 : Vec3)) (ψ : ContDiffBump (0 : ℝ)) {f : Spacetime3 → ℝ}
    (hf : IntegrableOn f Q volume) (z : Spacetime3) :
    Δ (fun x ↦ stMollify Q φ ψ f (x, z.2)) z.1 =
      ∫ w in Q, Δ (fun y ↦ stKer φ ψ (z.1 - y, z.2 - w.2)) w.1 * f w := by
  have hcd := contDiff_stMollify hQ φ ψ hf
  have hcd_sl : ContDiff ℝ ∞ (fun x ↦ stMollify Q φ ψ f (x, z.2)) :=
    hcd.comp (contDiff_id.prodMk contDiff_const)
  rw [laplacian_vec3_eq_sum (hcd_sl.of_le (by simp)) z.1]
  have hg (j : Fin 3) :
      fderiv ℝ (fun x ↦ fderiv ℝ (fun y ↦ stMollify Q φ ψ f (y, z.2)) x (single j 1)) z.1
          (single j 1) =
        ∫ w in Q, fderiv ℝ (fun y ↦ fderiv ℝ (fun y' ↦ stKer φ ψ (z.1 - y', z.2 - w.2))
          y (single j 1)) w.1 (single j 1) * f w := by
    rw [show (fun x ↦ fderiv ℝ (fun y ↦ stMollify Q φ ψ f (y, z.2)) x (single j 1)) =
        fun x ↦ fderiv ℝ (stMollify Q φ ψ f) (x, z.2) (single j 1, 0) from
      funext fun x ↦ fderiv_slice_fst (hcd.differentiable (by simp) (x, z.2)) (single j 1),
      fderiv_slice_fst (((hcd.fderiv_right (m := ∞) (by simp)).clm_apply
        contDiff_const).differentiable (by simp) z) (single j 1)]
    have hd_cd :
        ContDiff ℝ ∞ (fun u : Spacetime3 ↦ fderiv ℝ (stKer φ ψ) u (single j 1, 0)) :=
      ((contDiff_stKer φ ψ).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    have hd_cs : HasCompactSupport
        (fun u : Spacetime3 ↦ fderiv ℝ (stKer φ ψ) u (single j 1, 0)) :=
      hasCompactSupport_fderiv_apply (hasCompactSupport_stKer φ ψ) (single j 1, 0)
    have hconv_eq : (fun u : Spacetime3 ↦ fderiv ℝ (stMollify Q φ ψ f) u (single j 1, 0)) =
        (fun u ↦ fderiv ℝ (stKer φ ψ) u (single j 1, 0)) ⋆[lsmul ℝ ℝ, volume] (Q.indicator f) := by
      ext u
      rw [fderiv_stMollify_apply hQ φ ψ hf u (single j 1, 0), ← convolution_flip, convolution_def,
        ← integral_indicator hQ]
      refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
      by_cases hw : w ∈ Q <;> simp [hw]
    rw [hconv_eq, fderiv_convolution_left_apply hd_cs (hd_cd.of_le (by simp))
      (hf.integrable_indicator hQ).locallyIntegrable z (single j 1, 0), ← integral_indicator hQ]
    refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
    by_cases hw : w ∈ Q
    · simp only [hw, indicator_of_mem]; rw [second_fderiv_stKer_sub_fst φ ψ z w j]
    · simp [hw]
  have hint_term (j : Fin 3) : IntegrableOn
      (fun w ↦ fderiv ℝ (fun y ↦ fderiv ℝ (fun y' ↦ stKer φ ψ (z.1 - y', z.2 - w.2)) y
        (single j 1)) w.1 (single j 1) * f w) Q volume := by
    let g_fn : Spacetime3 → ℝ := fun w ↦
      fderiv ℝ (fun u ↦ fderiv ℝ (stKer φ ψ) u (single j 1, 0)) (z - w) (single j 1, 0)
    have hg_cd : ContDiff ℝ ∞ g_fn :=
      ((((contDiff_stKer φ ψ).fderiv_right (m := ∞) (by simp)).clm_apply
        contDiff_const).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const |>.comp
        (contDiff_const.sub contDiff_id)
    have hg_cs : HasCompactSupport g_fn :=
      (hasCompactSupport_fderiv_apply (hasCompactSupport_fderiv_apply
        (hasCompactSupport_stKer φ ψ) (single j 1, 0)) (single j 1, 0)).comp_homeomorph
        (Homeomorph.subLeft z)
    rw [show (fun w ↦ fderiv ℝ (fun y ↦ fderiv ℝ (fun y' ↦ stKer φ ψ (z.1 - y', z.2 - w.2)) y
        (single j 1)) w.1 (single j 1) * f w) = fun w ↦ f w * g_fn w from
      funext fun w ↦ by rw [second_fderiv_stKer_sub_fst φ ψ z w j, mul_comm]]
    exact integrableOn_mul_of_hasCompactSupport hf hg_cd.continuous hg_cs
  simp_rw [hg, ← integral_finsetSum Finset.univ fun j _ ↦ hint_term j]
  refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
  dsimp only
  have hk_sl : ContDiff ℝ ∞ (fun y ↦ stKer φ ψ (z.1 - y, z.2 - w.2)) :=
    (contDiff_stKer φ ψ).comp ((contDiff_const.sub contDiff_id).prodMk contDiff_const)
  rw [laplacian_vec3_eq_sum (hk_sl.of_le (by simp)) w.1, Finset.sum_mul]

lemma spatialMollify_eq_integral {U : Set Vec3} (hU : MeasurableSet U)
    (φ : ContDiffBump (0 : Vec3)) (f : Vec3 → ℝ) (x : Vec3) :
    spatialMollify U φ f x = ∫ y in U, φ.normed (volume : Measure Vec3) (x - y) * f y := by
  dsimp only [spatialMollify]; rw [← convolution_flip, convolution_def, ← integral_indicator hU]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ by by_cases hy : y ∈ U <;> simp [hy])

lemma contDiff_spatialMollify {U : Set Vec3} (hU : MeasurableSet U)
    (φ : ContDiffBump (0 : Vec3)) {f : Vec3 → ℝ} (hf : IntegrableOn f U volume) :
    ContDiff ℝ ∞ (spatialMollify U φ f) :=
  φ.hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ)
    φ.contDiff_normed (hf.integrable_indicator hU).locallyIntegrable

private lemma neg_fderiv_bump_normed_sub (φ : ContDiffBump (0 : Vec3)) (x y v : Vec3) :
    -fderiv ℝ (fun y' ↦ φ.normed (volume : Measure Vec3) (x - y')) y v =
      fderiv ℝ (φ.normed (volume : Measure Vec3)) (x - y) v := by
  have h1 := ((φ.contDiff_normed (μ := (volume : Measure Vec3)) (n := 1)).differentiable
    one_ne_zero (x - y)).hasFDerivAt
  have h2 : HasFDerivAt (fun y' : Vec3 ↦ x - y') (-ContinuousLinearMap.id ℝ Vec3) y :=
    (hasFDerivAt_id y).const_sub x
  change -fderiv ℝ ((φ.normed (volume : Measure Vec3)) ∘ (fun y' : Vec3 ↦ x - y')) y v = _
  rw [(h1.comp y h2).fderiv]; simp

lemma fderiv_spatialMollify_apply {U : Set Vec3} (hU : MeasurableSet U)
    (φ : ContDiffBump (0 : Vec3)) {f : Vec3 → ℝ} (hf : IntegrableOn f U volume) (x v : Vec3) :
    fderiv ℝ (spatialMollify U φ f) x v =
      ∫ y in U, -fderiv ℝ (fun y' ↦ φ.normed (volume : Measure Vec3) (x - y')) y v * f y := by
  dsimp only [spatialMollify]
  rw [fderiv_convolution_left_apply φ.hasCompactSupport_normed
    (φ.contDiff_normed (μ := (volume : Measure Vec3)) (n := 1))
    (hf.integrable_indicator hU).locallyIntegrable x v, ← integral_indicator hU]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  by_cases hy : y ∈ U
  · simp only [hy, indicator_of_mem]
    rw [← neg_fderiv_bump_normed_sub φ x y v]
  · simp [hy]

lemma neg_fderiv_spatialKer_sub {r : ℝ} (hr : 0 < r) (x y v : Vec3) :
    -fderiv ℝ (fun y' ↦ spatialKer hr (x - y')) y v =
      fderiv ℝ (spatialKer hr) (x - y) v :=
  neg_fderiv_bump_normed_sub (spatialBump hr) x y v

/-! ### 2. Weak and pointwise mollified vorticity PDE on an arbitrary parabolic cylinder -/

private def parabolicAffineHomeomorph (z₀ : Spacetime3) {lam : ℝ} (hlam : 0 < lam) :
    Spacetime3 ≃ₜ Spacetime3 :=
  (Homeomorph.prodCongr (Homeomorph.smul (Units.mk0 lam hlam.ne'))
    (Homeomorph.mulLeft₀ (lam ^ 2) (sq_pos_of_pos hlam).ne')).trans (Homeomorph.addRight z₀)

private lemma parabolicAffineHomeomorph_apply (z₀ : Spacetime3) {lam : ℝ} (hlam : 0 < lam)
    (z : Spacetime3) :
    parabolicAffineHomeomorph z₀ hlam z = translateSpacetime z₀ (parabolicPointScale lam z) :=
  rfl

private lemma parabolicAffineHomeomorph_symm_apply (z₀ : Spacetime3) {lam : ℝ} (hlam : 0 < lam)
    (w : Spacetime3) :
    (parabolicAffineHomeomorph z₀ hlam).symm w =
      (lam⁻¹ • (w.1 - z₀.1), (lam ^ 2)⁻¹ * (w.2 - z₀.2)) :=
  rfl

private lemma integrableOn_comp_parabolicAffine {F : Type*} [NormedAddCommGroup F]
    (z₀ : Spacetime3) {lam : ℝ} (hlam : 0 < lam) {S : Set Spacetime3}
    (hS : MeasurableSet S) {f : Spacetime3 → F} (hf : IntegrableOn f S volume) :
    IntegrableOn (fun z ↦ f (parabolicAffineHomeomorph z₀ hlam z))
      (parabolicAffineHomeomorph z₀ hlam ⁻¹' S) volume := by
  have htr_mp : MeasurePreserving (translateSpacetime z₀)
      (volume.restrict (translateSpacetime z₀ ⁻¹' S)) (volume.restrict S) :=
    MeasurePreserving.restrict_preimage
      ⟨(Homeomorph.addRight z₀).measurable, map_addRight_spacetime_volume z₀⟩ hS
  have htr_int : IntegrableOn (fun w ↦ f (translateSpacetime z₀ w))
      (translateSpacetime z₀ ⁻¹' S) volume :=
    memLp_one_iff_integrable.mp ((memLp_one_iff_integrable.mpr hf).comp_measurePreserving htr_mp)
  have hm_tr : MeasurableSet (translateSpacetime z₀ ⁻¹' S) :=
    (Homeomorph.addRight z₀).measurable hS
  have hm_ps : Measurable (parabolicPointScale lam) :=
    (parabolicPointScaleMeasurableEquiv hlam).measurable
  have hmap_sc : Measure.map (parabolicPointScale lam)
      (volume.restrict (parabolicPointScale lam ⁻¹' (translateSpacetime z₀ ⁻¹' S))) =
      ENNReal.ofReal ((lam ^ 5)⁻¹) • volume.restrict (translateSpacetime z₀ ⁻¹' S) := by
    rw [← Measure.restrict_map hm_ps hm_tr, map_parabolicPointScale_volume hlam,
      Measure.restrict_smul]
  have h1 : Integrable (fun w ↦ f (translateSpacetime z₀ w))
      (Measure.map (parabolicPointScale lam)
        (volume.restrict (parabolicPointScale lam ⁻¹' (translateSpacetime z₀ ⁻¹' S)))) := by
    rw [hmap_sc]; exact htr_int.smul_measure ENNReal.ofReal_ne_top
  exact (integrable_map_measure h1.aestronglyMeasurable hm_ps.aemeasurable).mp h1

private lemma qmp_parabolicAffine (z₀ : Spacetime3) {lam : ℝ} (hlam : 0 < lam)
    {S : Set Spacetime3} (hS : MeasurableSet S) :
    QuasiMeasurePreserving (parabolicAffineHomeomorph z₀ hlam)
      (volume.restrict (parabolicAffineHomeomorph z₀ hlam ⁻¹' S)) (volume.restrict S) := by
  have hmp_tr : QuasiMeasurePreserving (translateSpacetime z₀)
      (volume.restrict (translateSpacetime z₀ ⁻¹' S)) (volume.restrict S) :=
    (MeasurePreserving.restrict_preimage
      ⟨(Homeomorph.addRight z₀).measurable, map_addRight_spacetime_volume z₀⟩
      hS).quasiMeasurePreserving
  have hqmp_sc : QuasiMeasurePreserving (parabolicPointScale lam)
      (volume.restrict (parabolicPointScale lam ⁻¹' (translateSpacetime z₀ ⁻¹' S)))
      (volume.restrict (translateSpacetime z₀ ⁻¹' S)) := by
    have hm_ps : Measurable (parabolicPointScale lam) :=
      (parabolicPointScaleMeasurableEquiv hlam).measurable
    refine ⟨hm_ps.aemeasurable, ?_⟩
    have hm_tr : MeasurableSet (translateSpacetime z₀ ⁻¹' S) :=
      (Homeomorph.addRight z₀).measurable hS
    change Measure.map (parabolicPointScale lam)
        (volume.restrict (parabolicPointScale lam ⁻¹' (translateSpacetime z₀ ⁻¹' S))) ≪ _
    rw [← Measure.restrict_map hm_ps hm_tr, map_parabolicPointScale_volume hlam,
      Measure.restrict_smul]
    exact fun _ h ↦ by simp [h]
  exact hmp_tr.comp hqmp_sc

private lemma setIntegral_parabolicAffine {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (z₀ : Spacetime3) {lam : ℝ} (hlam : 0 < lam) (S : Set Spacetime3) (f : Spacetime3 → F) :
    ∫ z in parabolicAffineHomeomorph z₀ hlam ⁻¹' S, f (parabolicAffineHomeomorph z₀ hlam z) =
      (lam ^ 5)⁻¹ • ∫ w in S, f w := by
  change ∫ z in parabolicPointScale lam ⁻¹' (translateSpacetime z₀ ⁻¹' S),
      (fun w ↦ f (translateSpacetime z₀ w)) (parabolicPointScale lam z) = _
  rw [setIntegral_parabolicPointScale hlam (f := fun w ↦ f (translateSpacetime z₀ w)),
    setIntegral_translateSpacetime z₀]

private lemma isDistributionalMomentumOn_translate_rescale {Ω : Set Vec3} {t₁ t₂ lam : ℝ}
    (hΩ : IsOpen Ω) (hlam : 0 < lam) (z₀ : Spacetime3)
    {u : Spacetime3 → Vec3} {G : Spacetime3 → VelGrad3} {π : Spacetime3 → ℝ}
    (hmom : IsDistributionalMomentumOn Ω t₁ t₂ u G π) :
    IsDistributionalMomentumOn
      ((fun x ↦ lam • x) ⁻¹' ((fun x ↦ x + z₀.1) ⁻¹' Ω))
      ((lam ^ 2)⁻¹ * (t₁ - z₀.2)) ((lam ^ 2)⁻¹ * (t₂ - z₀.2))
      (rescaleVel lam (fun z ↦ u (translateSpacetime z₀ z)))
      (rescaleVelGrad lam (fun z ↦ G (translateSpacetime z₀ z)))
      (rescalePress lam (fun z ↦ π (translateSpacetime z₀ z))) := by
  let Ω₂ : Set Vec3 := (fun x ↦ lam • x) ⁻¹' ((fun x ↦ x + z₀.1) ⁻¹' Ω)
  let a₂ : ℝ := (lam ^ 2)⁻¹ * (t₁ - z₀.2)
  let b₂ : ℝ := (lam ^ 2)⁻¹ * (t₂ - z₀.2)
  let e := parabolicAffineHomeomorph z₀ hlam
  have he_pre : e ⁻¹' (Ω ×ˢ Ioo t₁ t₂) = Ω₂ ×ˢ Ioo a₂ b₂ := by
    ext z
    simp only [mem_preimage, mem_prod, mem_Ioo, e, parabolicAffineHomeomorph_apply,
      translateSpacetime_def, parabolicPointScale_def, Ω₂, a₂, b₂]
    constructor <;> rintro ⟨hx, h1, h2⟩ <;> refine ⟨hx, ?_, ?_⟩
    · rw [inv_mul_lt_iff₀ (sq_pos_of_pos hlam)]; linarith
    · rw [lt_inv_mul_iff₀ (sq_pos_of_pos hlam)]; linarith
    · rw [inv_mul_lt_iff₀ (sq_pos_of_pos hlam)] at h1; linarith
    · rw [lt_inv_mul_iff₀ (sq_pos_of_pos hlam)] at h2; linarith
  intro ψ hψ_cd hψ_cs hψ_sub
  let φ : Spacetime3 → Vec3 := fun w ↦ ψ (e.symm w)
  have hφ_cd : ContDiff ℝ ∞ φ := by
    have h_symm_cd : ContDiff ℝ ∞ (e.symm : Spacetime3 → Spacetime3) := by
      rw [show (e.symm : Spacetime3 → Spacetime3) =
          fun w ↦ (lam⁻¹ • (w.1 - z₀.1), (lam ^ 2)⁻¹ * (w.2 - z₀.2)) from
        funext (parabolicAffineHomeomorph_symm_apply z₀ hlam)]
      exact ((contDiff_const (c := lam⁻¹)).smul
          (contDiff_fst.sub (contDiff_const (c := z₀.1)))).prodMk
        ((contDiff_const (c := (lam ^ 2)⁻¹)).mul
          (contDiff_snd.sub (contDiff_const (c := z₀.2))))
    exact hψ_cd.comp h_symm_cd
  have hφ_cs : HasCompactSupport φ := hψ_cs.comp_homeomorph e.symm
  have hφ_sub : tsupport φ ⊆ Ω ×ˢ Ioo t₁ t₂ := by
    change tsupport (ψ ∘ e.symm) ⊆ _
    rw [tsupport_comp_eq_preimage (g := ψ) e.symm]
    intro w hw
    have hw' : e.symm w ∈ Ω₂ ×ˢ Ioo a₂ b₂ := hψ_sub hw
    rwa [← he_pre, mem_preimage, e.apply_symm_apply] at hw'
  obtain ⟨hint_φ, heq_φ⟩ := hmom φ hφ_cd hφ_cs hφ_sub
  have hφ_dt (z : Spacetime3) :
      timeDerivSpacetime φ (e z) = (lam ^ 2)⁻¹ • timeDerivSpacetime ψ z := by
    rw [timeDerivSpacetime_apply, timeDerivSpacetime_apply]
    have hψ_sl : DifferentiableAt ℝ (fun s ↦ ψ (z.1, s)) z.2 :=
      (hψ_cd.comp ((contDiff_const (c := z.1)).prodMk contDiff_id)).differentiable (by simp) z.2
    have haff : HasDerivAt (fun s : ℝ ↦ (lam ^ 2)⁻¹ * (s - z₀.2)) (lam ^ 2)⁻¹
        (lam ^ 2 * z.2 + z₀.2) := by
      simpa using ((hasDerivAt_id (lam ^ 2 * z.2 + z₀.2)).sub_const z₀.2).const_mul (lam ^ 2)⁻¹
    have hval : (lam ^ 2)⁻¹ * (lam ^ 2 * z.2 + z₀.2 - z₀.2) = z.2 := by
      rw [add_sub_cancel_right, inv_mul_cancel_left₀ (pow_ne_zero 2 hlam.ne')]
    have hψ_sl' : DifferentiableAt ℝ (fun s ↦ ψ (z.1, s))
        ((lam ^ 2)⁻¹ * (lam ^ 2 * z.2 + z₀.2 - z₀.2)) := hval.symm ▸ hψ_sl
    have hfeq : (fun s ↦ φ ((e z).1, s)) =
        (fun s ↦ ψ (z.1, s)) ∘ (fun s ↦ (lam ^ 2)⁻¹ * (s - z₀.2)) := by
      ext s; simp [φ, e, parabolicAffineHomeomorph_symm_apply, parabolicAffineHomeomorph_apply,
        translateSpacetime_def, parabolicPointScale_def, inv_smul_smul₀ hlam.ne']
    change deriv (fun s ↦ φ ((e z).1, s)) (lam ^ 2 * z.2 + z₀.2) = _
    rw [hfeq, (hψ_sl'.hasDerivAt.scomp (lam ^ 2 * z.2 + z₀.2) haff).deriv, hval]
  have hφ_vg (z : Spacetime3) (i j : Fin 3) :
      spatialVelGrad φ (e z) i j = lam⁻¹ * spatialVelGrad ψ z i j := by
    rw [spatialVelGrad_apply, spatialVelGrad_apply]
    have hψ_sl : DifferentiableAt ℝ (fun x ↦ ψ (x, z.2) i) z.1 :=
      ((proj i : Vec3 →L[ℝ] ℝ).contDiff.comp
        (hψ_cd.comp (contDiff_id.prodMk (contDiff_const (c := z.2))))).differentiable
        (by simp) z.1
    have haff : HasFDerivAt (fun x : Vec3 ↦ lam⁻¹ • (x - z₀.1))
        (lam⁻¹ • ContinuousLinearMap.id ℝ Vec3) (lam • z.1 + z₀.1) :=
      ((hasFDerivAt_id (lam • z.1 + z₀.1) :
        HasFDerivAt id (ContinuousLinearMap.id ℝ Vec3) _).sub_const z₀.1).const_smul lam⁻¹
    have hval : lam⁻¹ • (lam • z.1 + z₀.1 - z₀.1) = z.1 := by simp [inv_smul_smul₀ hlam.ne']
    have hψ_sl' : DifferentiableAt ℝ (fun x ↦ ψ (x, z.2) i)
        (lam⁻¹ • (lam • z.1 + z₀.1 - z₀.1)) := hval.symm ▸ hψ_sl
    have hfeq : (fun x ↦ φ (x, (e z).2) i) =
        (fun x ↦ ψ (x, z.2) i) ∘ (fun x ↦ lam⁻¹ • (x - z₀.1)) := by
      ext x
      simp [φ, e, parabolicAffineHomeomorph_symm_apply, parabolicAffineHomeomorph_apply,
        translateSpacetime_def, parabolicPointScale_def,
        inv_mul_cancel_left₀ (pow_ne_zero 2 hlam.ne')]
    have hm (f : Vec3 → ℝ) (y : Vec3) : ∇ f y j = fderiv ℝ f y (single j 1) := by
      rw [← inner_gradient_left, PiLp.inner_apply]; simp
    rw [hm, hm, hfeq]
    change fderiv ℝ ((fun x ↦ ψ (x, z.2) i) ∘ (fun x ↦ lam⁻¹ • (x - z₀.1)))
        (lam • z.1 + z₀.1) (single j 1) = _
    rw [(hψ_sl'.hasFDerivAt.comp (lam • z.1 + z₀.1) haff).fderiv, hval]
    simp [smul_apply, smul_eq_mul]
  have hφ_div (z : Spacetime3) :
      spatialDiv (fun x ↦ φ (x, (e z).2)) (e z).1 =
        lam⁻¹ * spatialDiv (fun x ↦ ψ (x, z.2)) z.1 := by
    rw [spatialDiv_apply, spatialDiv_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hm (f : Vec3 → ℝ) (y : Vec3) : fderiv ℝ f y (single j 1) = ∇ f y j := by
      rw [← inner_gradient_left, PiLp.inner_apply]; simp
    rw [hm, hm]; exact hφ_vg z j j
  let I_φ : Spacetime3 → ℝ := fun w ↦ -⟪u w, timeDerivSpacetime φ w⟫ +
    velGradPairing (G w) (spatialVelGrad φ w) - convPairing (u w) (spatialVelGrad φ w) -
    π w * spatialDiv (fun x ↦ φ (x, w.2)) w.1
  have hpt (z : Spacetime3) :
      (-⟪rescaleVel lam (fun w ↦ u (translateSpacetime z₀ w)) z, timeDerivSpacetime ψ z⟫ +
        velGradPairing (rescaleVelGrad lam (fun w ↦ G (translateSpacetime z₀ w)) z)
          (spatialVelGrad ψ z) -
        convPairing (rescaleVel lam (fun w ↦ u (translateSpacetime z₀ w)) z)
          (spatialVelGrad ψ z) -
        rescalePress lam (fun w ↦ π (translateSpacetime z₀ w)) z *
          spatialDiv (fun x ↦ ψ (x, z.2)) z.1) = lam ^ 3 * I_φ (e z) := by
    have h1 : ⟪rescaleVel lam (fun w ↦ u (translateSpacetime z₀ w)) z, timeDerivSpacetime ψ z⟫ =
        lam ^ 3 * ⟪u (e z), timeDerivSpacetime φ (e z)⟫ := by
      rw [hφ_dt z, inner_smul_right, rescaleVel_apply, inner_smul_left]
      simp only [conj_trivial, e, parabolicAffineHomeomorph_apply]; field_simp [hlam.ne']
    have h2 : velGradPairing (rescaleVelGrad lam (fun w ↦ G (translateSpacetime z₀ w)) z)
          (spatialVelGrad ψ z) = lam ^ 3 * velGradPairing (G (e z)) (spatialVelGrad φ (e z)) := by
      simp only [velGradPairing_apply, Finset.mul_sum, rescaleVelGrad_apply, e,
        parabolicAffineHomeomorph_apply]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hvgz : spatialVelGrad φ (translateSpacetime z₀ (parabolicPointScale lam z)) i j =
          lam⁻¹ * spatialVelGrad ψ z i j := hφ_vg z i j
      rw [hvgz]; field_simp [hlam.ne']
    have h3 : convPairing (rescaleVel lam (fun w ↦ u (translateSpacetime z₀ w)) z)
          (spatialVelGrad ψ z) = lam ^ 3 * convPairing (u (e z)) (spatialVelGrad φ (e z)) := by
      simp only [convPairing_apply, Finset.mul_sum, rescaleVel_apply, PiLp.smul_apply, smul_eq_mul,
        e, parabolicAffineHomeomorph_apply]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hvgz : spatialVelGrad φ (translateSpacetime z₀ (parabolicPointScale lam z)) i j =
          lam⁻¹ * spatialVelGrad ψ z i j := hφ_vg z i j
      rw [hvgz]; field_simp [hlam.ne']
    have h4 : rescalePress lam (fun w ↦ π (translateSpacetime z₀ w)) z *
          spatialDiv (fun x ↦ ψ (x, z.2)) z.1 =
        lam ^ 3 * (π (e z) * spatialDiv (fun x ↦ φ (x, (e z).2)) (e z).1) := by
      rw [hφ_div z, rescalePress_apply]
      simp only [e, parabolicAffineHomeomorph_apply]; field_simp [hlam.ne']
    dsimp only [I_φ]; rw [h1, h2, h3, h4]; ring
  have hcomp_int : IntegrableOn (fun z ↦ I_φ (e z)) (Ω₂ ×ˢ Ioo a₂ b₂) volume :=
    he_pre ▸ integrableOn_comp_parabolicAffine z₀ hlam (hΩ.measurableSet.prod measurableSet_Ioo)
      hint_φ
  refine ⟨show IntegrableOn _ _ volume from ?_, ?_⟩
  · change Integrable _ (volume.restrict (Ω₂ ×ˢ Ioo a₂ b₂))
    simpa only [hpt] using hcomp_int.const_mul (lam ^ 3)
  simp_rw [hpt, integral_const_mul]
  rw [← he_pre, setIntegral_parabolicAffine z₀ hlam (Ω ×ˢ Ioo t₁ t₂) I_φ, smul_eq_mul, heq_φ,
    mul_zero, mul_zero]

private lemma integral_vorticityComp_test_eq_zero_on {z₀ : Spacetime3} {R₀ : ℝ} (hR₀ : 0 < R₀)
    {v : Spacetime3 → Vec3} {q : Spacetime3 → ℝ} {H : Spacetime3 → VelGrad3}
    (hsw : IsSuitableWeakSolutionOn (euclidBall z₀.1 R₀) (z₀.2 - R₀ ^ 2) z₀.2 v q)
    (hweak : ∀ᵐ t ∂volume.restrict (Ioo (z₀.2 - R₀ ^ 2) z₀.2),
      HasWeakVelGradOn (euclidBall z₀.1 R₀) (fun x ↦ v (x, t)) (fun x ↦ H (x, t)))
    (hH_meas : AEStronglyMeasurable H (volume.restrict (parabolicCyl z₀ R₀)))
    (hH_int : IntegrableOn (fun z ↦ velGradNormSq (H z)) (parabolicCyl z₀ R₀) volume)
    (hmom : IsDistributionalMomentumOn (euclidBall z₀.1 R₀) (z₀.2 - R₀ ^ 2) z₀.2 v H q)
    (hv2 : ∀ᵐ z ∂volume.restrict (parabolicCyl z₀ R₀), v z 2 = 0)
    {θ : Spacetime3 → ℝ} (hθ : ContDiff ℝ ∞ θ) (hθ_cs : HasCompactSupport θ)
    (hθ_sub : tsupport θ ⊆ parabolicCyl z₀ R₀) :
    ∫ z in parabolicCyl z₀ R₀, vorticityComp H z *
      (deriv (fun s ↦ θ (z.1, s)) z.2 + Δ (fun x ↦ θ (x, z.2)) z.1 +
        v z 0 * fderiv ℝ (fun x ↦ θ (x, z.2)) z.1 (single 0 1) +
        v z 1 * fderiv ℝ (fun x ↦ θ (x, z.2)) z.1 (single 1 1)) = 0 := by
  let lam : ℝ := R₀ / (3 / 4 : ℝ)
  have hlam : 0 < lam := div_pos hR₀ (by norm_num)
  let e := parabolicAffineHomeomorph z₀ hlam
  let v₁ : Spacetime3 → Vec3 := fun z ↦ v (translateSpacetime z₀ z)
  let q₁ : Spacetime3 → ℝ := fun z ↦ q (translateSpacetime z₀ z)
  let H₁ : Spacetime3 → VelGrad3 := fun z ↦ H (translateSpacetime z₀ z)
  let v' : Spacetime3 → Vec3 := rescaleVel lam v₁
  let q' : Spacetime3 → ℝ := rescalePress lam q₁
  let H' : Spacetime3 → VelGrad3 := rescaleVelGrad lam H₁
  have hB_tr : (fun x ↦ x + z₀.1) ⁻¹' euclidBall z₀.1 R₀ = euclidBall 0 R₀ := by
    ext x; simp [euclidBall_def, dist_eq_norm]
  have hB_sc : (fun x ↦ lam • x) ⁻¹' euclidBall 0 R₀ = euclidBall 0 (3 / 4) := by
    ext x
    simp only [mem_preimage, mem_euclidBall_iff, dist_zero_right, norm_smul,
      Real.norm_of_nonneg hlam.le]
    have hR₀_eq : R₀ = lam * (3 / 4 : ℝ) := by dsimp only [lam]; field_simp
    constructor <;> intro h <;> nlinarith
  have ht₁_eq : (lam ^ 2)⁻¹ * (z₀.2 - R₀ ^ 2 - z₀.2) = -(3 / 4 : ℝ) ^ 2 := by
    dsimp only [lam]; rw [sub_sub_cancel_left]; field_simp [hR₀.ne']
  have ht₂_eq : (lam ^ 2)⁻¹ * (z₀.2 - z₀.2) = 0 := by ring
  have hQ_pre : e ⁻¹' parabolicCyl z₀ R₀ = parabolicCyl (0, 0) (3 / 4) := by
    ext z
    simp only [mem_preimage, mem_parabolicCyl_iff, e, parabolicAffineHomeomorph_apply,
      translateSpacetime_def, parabolicPointScale_def, dist_zero_right, zero_sub]
    have hR₀_eq : R₀ ^ 2 = lam ^ 2 * (3 / 4 : ℝ) ^ 2 := by dsimp only [lam]; field_simp
    have hdist : dist (lam • z.1 + z₀.1) z₀.1 < R₀ ↔ ‖z.1‖ < 3 / 4 := by
      have : lam • z.1 ∈ euclidBall 0 R₀ ↔ z.1 ∈ euclidBall 0 (3 / 4) := by rw [← hB_sc]; rfl
      simpa [euclidBall_def, dist_eq_norm] using this
    rw [hdist]
    constructor <;> rintro ⟨hx, h1, h2⟩ <;>
      exact ⟨hx, by nlinarith [sq_pos_of_pos hlam], by nlinarith [sq_pos_of_pos hlam]⟩
  have hsw' : IsSuitableWeakSolutionOn (euclidBall 0 (3 / 4)) (-(3 / 4 : ℝ) ^ 2) 0 v' q' := by
    have h1 := (hsw.translate z₀).rescale hlam; rwa [hB_tr, hB_sc, ht₁_eq, ht₂_eq] at h1
  have hweak' : ∀ᵐ t ∂volume.restrict (Ioo (-(3 / 4 : ℝ) ^ 2) 0),
      HasWeakVelGradOn (euclidBall 0 (3 / 4)) (fun x ↦ v' (x, t)) (fun x ↦ H' (x, t)) := by
    have htr_I : (fun t : ℝ ↦ t + z₀.2) ⁻¹' Ioo (z₀.2 - R₀ ^ 2) z₀.2 = Ioo (-R₀ ^ 2) 0 := by
      ext t; simp
    have hsc_I : (fun t : ℝ ↦ lam ^ 2 * t) ⁻¹' Ioo (-R₀ ^ 2) 0 = Ioo (-(3 / 4 : ℝ) ^ 2) 0 := by
      ext t; have hR₀_eq : R₀ ^ 2 = lam ^ 2 * (3 / 4 : ℝ) ^ 2 := by dsimp only [lam]; field_simp
      simp only [mem_preimage, mem_Ioo]
      constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> nlinarith [sq_pos_of_pos hlam]
    have hmp_tr : QuasiMeasurePreserving (fun t : ℝ ↦ t + z₀.2)
        (volume.restrict (Ioo (-R₀ ^ 2) 0)) (volume.restrict (Ioo (z₀.2 - R₀ ^ 2) z₀.2)) :=
      htr_I ▸ ((measurePreserving_add_right volume z₀.2).restrict_preimage
        measurableSet_Ioo).quasiMeasurePreserving
    have hqmp_sc : QuasiMeasurePreserving (fun t : ℝ ↦ lam ^ 2 * t)
        (volume.restrict (Ioo (-(3 / 4 : ℝ) ^ 2) 0)) (volume.restrict (Ioo (-R₀ ^ 2) 0)) := by
      have hm : Measurable (fun t : ℝ ↦ lam ^ 2 * t) := measurable_const.mul measurable_id
      refine ⟨hm.aemeasurable, ?_⟩
      rw [← hsc_I, ← Measure.restrict_map hm measurableSet_Ioo,
        show Measure.map (fun t : ℝ ↦ lam ^ 2 * t) volume =
          ENNReal.ofReal ((lam ^ 2)⁻¹) • volume from map_mul_real_volume (sq_pos_of_pos hlam),
        Measure.restrict_smul]
      exact fun _ h ↦ by simp [h]
    filter_upwards [hqmp_sc.ae (hmp_tr.ae hweak)] with t ht
    have h1 : HasWeakVelGradOn (euclidBall 0 R₀) (fun x ↦ v₁ (x, lam ^ 2 * t))
        (fun x ↦ H₁ (x, lam ^ 2 * t)) := by
      have hpre : (fun x ↦ x + (-z₀.1)) ⁻¹' euclidBall 0 R₀ = euclidBall z₀.1 R₀ := by
        ext x; simp [euclidBall_def, dist_eq_norm, sub_eq_add_neg]
      simpa [v₁, H₁, translateSpacetime_def, sub_neg_eq_add] using
        hasWeakVelGradOn_comp_translate (isOpen_euclidBall 0 R₀) (-z₀.1) (hpre.symm ▸ ht)
    have hpre2 : (fun x ↦ lam⁻¹ • x) ⁻¹' euclidBall 0 (3 / 4) = euclidBall 0 R₀ := by
      ext x
      have : lam⁻¹ • x ∈ euclidBall 0 (3 / 4) ↔ lam • (lam⁻¹ • x) ∈ euclidBall 0 R₀ := by
        rw [← hB_sc]; rfl
      simpa [smul_inv_smul₀ hlam.ne'] using this
    have hv_eq : (fun x ↦ v' (x, t)) = fun x ↦ lam • v₁ (lam • x, lam ^ 2 * t) := by
      ext x; simp [v', rescaleVel_apply, parabolicPointScale_def]
    have hH_eq : (fun x ↦ H' (x, t)) = fun x i j ↦ lam ^ 2 * H₁ (lam • x, lam ^ 2 * t) i j := by
      ext x i j; simp [H', rescaleVelGrad_apply, parabolicPointScale_def]
    rw [hv_eq, hH_eq]
    exact hasWeakVelGradOn_comp_scale (isOpen_euclidBall 0 (3 / 4)) hlam (hpre2.symm ▸ h1)
  have hslice' : ∀ᵐ t ∂volume.restrict (Ioo (-(3 / 4 : ℝ) ^ 2) 0),
      MemLp (fun x ↦ v' (x, t)) 2 (volume.restrict (euclidBall 0 (3 / 4))) ∧
      (∫ x in euclidBall 0 (3 / 4), ‖v' (x, t)‖ ^ 2) ≤ (hsw'.2.2.2.2.2.2.2.2.choose) ∧
      HasWeakVelGradOn (euclidBall 0 (3 / 4)) (fun x ↦ v' (x, t)) (fun x ↦ H' (x, t)) := by
    filter_upwards [hsw'.2.2.2.2.2.2.2.2.choose_spec.choose_spec.2.1, hweak'] with t ⟨hm, hle, _⟩ hw
    exact ⟨hm, hle, hw⟩
  have hqmp_e : QuasiMeasurePreserving e
      (volume.restrict (parabolicCyl (0, 0) (3 / 4))) (volume.restrict (parabolicCyl z₀ R₀)) :=
    hQ_pre ▸ qmp_parabolicAffine z₀ hlam (measurableSet_parabolicCyl z₀ R₀)
  have hH'_meas : AEStronglyMeasurable H' (volume.restrict (parabolicCyl (0, 0) (3 / 4))) :=
    (continuous_pi fun i ↦ continuous_pi fun j ↦ continuous_const.mul
      ((continuous_apply j).comp (continuous_apply i))).comp_aestronglyMeasurable
      (hH_meas.comp_quasiMeasurePreserving hqmp_e)
  have hH'_int :
      IntegrableOn (fun z ↦ velGradNormSq (H' z)) (parabolicCyl (0, 0) (3 / 4)) volume := by
    simp_rw [show ∀ z : Spacetime3, velGradNormSq (H' z) = lam ^ 4 * velGradNormSq (H (e z)) from
      fun z ↦ by simp only [velGradNormSq_apply, H', H₁, rescaleVelGrad_apply, e,
        parabolicAffineHomeomorph_apply, mul_pow, ← Finset.mul_sum]; ring]
    exact (hQ_pre ▸ integrableOn_comp_parabolicAffine z₀ hlam (measurableSet_parabolicCyl z₀ R₀)
      hH_int).const_mul (lam ^ 4)
  have hmom' : IsDistributionalMomentumOn (euclidBall 0 (3 / 4)) (-(3 / 4 : ℝ) ^ 2) 0 v' H' q' := by
    have hm := isDistributionalMomentumOn_translate_rescale (isOpen_euclidBall z₀.1 R₀) hlam z₀ hmom
    rwa [hB_tr, hB_sc, ht₁_eq, ht₂_eq] at hm
  have hv2' : ∀ᵐ z ∂volume.restrict (parabolicCyl (0, 0) (3 / 4)), v' z 2 = 0 := by
    filter_upwards [hqmp_e.ae hv2] with z hz
    simp only [v', v₁, rescaleVel_apply, PiLp.smul_apply, smul_eq_mul]
    rw [show translateSpacetime z₀ (parabolicPointScale lam z) = e z from rfl, hz, mul_zero]
  let θ' : Spacetime3 → ℝ := fun w ↦ θ (e w)
  have hθ'_cd : ContDiff ℝ ∞ θ' := by
    have he_cd : ContDiff ℝ ∞ (e : Spacetime3 → Spacetime3) := by
      rw [show (e : Spacetime3 → Spacetime3) =
          fun w ↦ (lam • w.1 + z₀.1, lam ^ 2 * w.2 + z₀.2) from rfl]
      exact (((contDiff_const (c := lam)).smul contDiff_fst).add
          (contDiff_const (c := z₀.1))).prodMk
        (((contDiff_const (c := lam ^ 2)).mul contDiff_snd).add (contDiff_const (c := z₀.2)))
    exact hθ.comp he_cd
  have hθ'_cs : HasCompactSupport θ' := hθ_cs.comp_homeomorph e
  have hθ'_sub : tsupport θ' ⊆ parabolicCyl (0, 0) (3 / 4) := by
    change tsupport (θ ∘ e) ⊆ _
    rw [tsupport_comp_eq_preimage (g := θ) e, ← hQ_pre]; exact preimage_mono hθ_sub
  have htest := integral_vorticityComp_test_eq_zero hsw' hslice' hH'_meas hH'_int hmom' hv2'
    hθ'_cd hθ'_cs hθ'_sub
  let Φ : Spacetime3 → ℝ := fun z ↦ vorticityComp H z *
    (deriv (fun s ↦ θ (z.1, s)) z.2 + Δ (fun x ↦ θ (x, z.2)) z.1 +
      v z 0 * fderiv ℝ (fun x ↦ θ (x, z.2)) z.1 (single 0 1) +
      v z 1 * fderiv ℝ (fun x ↦ θ (x, z.2)) z.1 (single 1 1))
  have hpt_integrand (w : Spacetime3) :
      vorticityComp H' w *
        (deriv (fun s ↦ θ' (w.1, s)) w.2 + Δ (fun x ↦ θ' (x, w.2)) w.1 +
          v' w 0 * fderiv ℝ (fun x ↦ θ' (x, w.2)) w.1 (single 0 1) +
          v' w 1 * fderiv ℝ (fun x ↦ θ' (x, w.2)) w.1 (single 1 1)) =
      lam ^ 4 * Φ (e w) := by
    have hω : vorticityComp H' w = lam ^ 2 * vorticityComp H (e w) := by
      simp only [vorticityComp_apply, H', H₁, rescaleVelGrad_apply, e,
        parabolicAffineHomeomorph_apply]; ring
    have hdt : deriv (fun s ↦ θ' (w.1, s)) w.2 =
        lam ^ 2 * deriv (fun s ↦ θ ((e w).1, s)) (e w).2 := by
      have hθ_sl : DifferentiableAt ℝ (fun s ↦ θ ((e w).1, s)) (e w).2 :=
        (hθ.comp ((contDiff_const (c := (e w).1)).prodMk contDiff_id)).differentiable
          (by simp) (e w).2
      have haff : HasDerivAt (fun s : ℝ ↦ lam ^ 2 * s + z₀.2) (lam ^ 2) w.2 := by
        simpa using ((hasDerivAt_id w.2).const_mul (lam ^ 2)).add_const z₀.2
      change deriv ((fun s ↦ θ ((e w).1, s)) ∘ (fun s ↦ lam ^ 2 * s + z₀.2)) w.2 = _
      rw [(hθ_sl.hasDerivAt.comp w.2 haff).deriv]; ring
    have hdx_at (y : Vec3) (j : Fin 3) :
        fderiv ℝ (fun x ↦ θ' (x, w.2)) y (single j 1) =
          lam * fderiv ℝ (fun x ↦ θ (x, (e w).2)) (lam • y + z₀.1) (single j 1) := by
      have hθ_sl : DifferentiableAt ℝ (fun x ↦ θ (x, (e w).2)) (lam • y + z₀.1) :=
        (hθ.comp (contDiff_id.prodMk (contDiff_const (c := (e w).2)))).differentiable
          (by simp) (lam • y + z₀.1)
      have haff : HasFDerivAt (fun x : Vec3 ↦ lam • x + z₀.1)
          (lam • ContinuousLinearMap.id ℝ Vec3) y := by
        simpa using ((hasFDerivAt_id y).const_smul lam).add_const z₀.1
      change fderiv ℝ ((fun x ↦ θ (x, (e w).2)) ∘ (fun x ↦ lam • x + z₀.1)) y (single j 1) = _
      rw [(hθ_sl.hasFDerivAt.comp y haff).fderiv]; simp [smul_apply, smul_eq_mul]
    have hlap : Δ (fun x ↦ θ' (x, w.2)) w.1 = lam ^ 2 * Δ (fun x ↦ θ (x, (e w).2)) (e w).1 := by
      have h1 : ContDiff ℝ 2 (fun x ↦ θ' (x, w.2)) :=
        (hθ'_cd.comp (contDiff_id.prodMk contDiff_const)).of_le (by simp)
      have h2 : ContDiff ℝ 2 (fun x ↦ θ (x, (e w).2)) :=
        (hθ.comp (contDiff_id.prodMk contDiff_const)).of_le (by simp)
      rw [laplacian_vec3_eq_sum h1 w.1, laplacian_vec3_eq_sum h2 (e w).1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show (fun y ↦ fderiv ℝ (fun x ↦ θ' (x, w.2)) y (single j 1)) =
          fun y ↦ lam * fderiv ℝ (fun x ↦ θ (x, (e w).2)) (lam • y + z₀.1) (single j 1) from
        funext fun y ↦ hdx_at y j]
      have hd1 : DifferentiableAt ℝ
          (fun y' ↦ fderiv ℝ (fun x ↦ θ (x, (e w).2)) y' (single j 1)) (e w).1 :=
        (((hθ.comp (contDiff_id.prodMk (contDiff_const (c := (e w).2)))).fderiv_right
          (m := ∞) (by simp)).clm_apply (contDiff_const (c := single j 1))).differentiable
          (by simp) (e w).1
      have haff : HasFDerivAt (fun y : Vec3 ↦ lam • y + z₀.1)
          (lam • ContinuousLinearMap.id ℝ Vec3) w.1 := by
        simpa using ((hasFDerivAt_id w.1).const_smul lam).add_const z₀.1
      change fderiv ℝ (fun y ↦ lam * ((fun y' ↦ fderiv ℝ (fun x ↦ θ (x, (e w).2)) y' (single j 1))
        ∘ (fun y' ↦ lam • y' + z₀.1)) y) w.1 (single j 1) = _
      rw [((hd1.hasFDerivAt.comp w.1 haff).const_mul lam).fderiv]
      simp only [smul_apply, comp_apply, id_apply, map_smul, smul_eq_mul]; ring
    have hv_apply (j : Fin 3) : v' w j = lam * v (e w) j := by
      simp only [v', v₁, rescaleVel_apply, PiLp.smul_apply, smul_eq_mul]; rfl
    dsimp only [Φ]
    rw [hω, hdt, hlap, hdx_at w.1 0, hdx_at w.1 1, hv_apply 0, hv_apply 1]
    change _ = lam ^ 4 * (vorticityComp H (e w) * (deriv (fun s ↦ θ ((e w).1, s)) (e w).2 +
      Δ (fun x ↦ θ (x, (e w).2)) (e w).1 +
      v (e w) 0 * fderiv ℝ (fun x ↦ θ (x, (e w).2)) (lam • w.1 + z₀.1) (single 0 1) +
      v (e w) 1 * fderiv ℝ (fun x ↦ θ (x, (e w).2)) (lam • w.1 + z₀.1) (single 1 1)))
    ring
  simp_rw [hpt_integrand, integral_const_mul] at htest
  rw [← hQ_pre, setIntegral_parabolicAffine z₀ hlam (parabolicCyl z₀ R₀) Φ, smul_eq_mul] at htest
  exact (mul_eq_zero.mp (by rwa [← mul_assoc] at htest)).resolve_left
    (mul_ne_zero (pow_ne_zero 4 hlam.ne') (inv_ne_zero (pow_ne_zero 5 hlam.ne')))

/-- Pointwise smooth advection-diffusion PDE for the space-time mollification
$\omega_{\varphi,\psi}$ on $B(x_0, R) \times (t_0 - R^2, t_0 - \delta)$ inside an arbitrary
backward parabolic cylinder $Q(z_0, R_0)$ whenever $\varphi.\mathrm{rOut} < R_0 - R$ and
$\psi.\mathrm{rOut} < \min(R_0^2 - R^2, \delta)$. -/
theorem stMollify_vorticityComp_pde {z₀ : Spacetime3} {R₀ : ℝ} (hR₀ : 0 < R₀)
    {v : Spacetime3 → Vec3} {q : Spacetime3 → ℝ} {H : Spacetime3 → VelGrad3}
    (hsw : IsSuitableWeakSolutionOn (euclidBall z₀.1 R₀) (z₀.2 - R₀ ^ 2) z₀.2 v q)
    (hv_bdd : HasSliceL2BoundOn v z₀ R₀)
    (hweak : ∀ᵐ t ∂volume.restrict (Ioo (z₀.2 - R₀ ^ 2) z₀.2),
      HasWeakVelGradOn (euclidBall z₀.1 R₀) (fun x ↦ v (x, t)) (fun x ↦ H (x, t)))
    (hH_meas : AEStronglyMeasurable H (volume.restrict (parabolicCyl z₀ R₀)))
    (hH_int : IntegrableOn (fun z ↦ velGradNormSq (H z)) (parabolicCyl z₀ R₀) volume)
    (hmom : IsDistributionalMomentumOn (euclidBall z₀.1 R₀) (z₀.2 - R₀ ^ 2) z₀.2 v H q)
    (hv2 : ∀ᵐ z ∂volume.restrict (parabolicCyl z₀ R₀), v z 2 = 0)
    {R δ : ℝ} {φ : ContDiffBump (0 : Vec3)} {ψ : ContDiffBump (0 : ℝ)}
    (hφ_out : φ.rOut < R₀ - R)
    (hψ_t : ψ.rOut < R₀ ^ 2 - R ^ 2) (hψ_δ : ψ.rOut < δ)
    {z : Spacetime3} (hz1 : z.1 ∈ euclidBall z₀.1 R)
    (hz2 : z.2 ∈ Ioo (z₀.2 - R ^ 2) (z₀.2 - δ)) :
    deriv (fun s ↦ stMollify (parabolicCyl z₀ R₀) φ ψ (vorticityComp H) (z.1, s)) z.2 -
      Δ (fun x ↦ stMollify (parabolicCyl z₀ R₀) φ ψ (vorticityComp H) (x, z.2)) z.1 +
      fderiv ℝ (fun x ↦ stMollify (parabolicCyl z₀ R₀) φ ψ
        (fun w ↦ v w 0 * vorticityComp H w) (x, z.2)) z.1 (single 0 1) +
      fderiv ℝ (fun x ↦ stMollify (parabolicCyl z₀ R₀) φ ψ
        (fun w ↦ v w 1 * vorticityComp H w) (x, z.2)) z.1 (single 1 1) = 0 := by
  let Q : Set Spacetime3 := parabolicCyl z₀ R₀
  have hQ_m : MeasurableSet Q := measurableSet_parabolicCyl z₀ R₀
  have : IsFiniteMeasure (volume.restrict Q) := ⟨by simp [Q, volume_parabolicCyl_lt_top z₀ R₀]⟩
  have hQ_eq : Q = euclidBall z₀.1 R₀ ×ˢ Ioo (z₀.2 - R₀ ^ 2) z₀.2 := by
    ext w; simp [Q, parabolicCyl_def, euclidBall_def]
  have hv_m : AEStronglyMeasurable v (volume.restrict Q) := by
    rw [hQ_eq]; exact (isSuitableWeakSolutionOn_iff.mp hsw).2.2.1
  have hv_2 : MemLp v 2 (volume.restrict Q) := by
    have hm103 : MemLp v (ENNReal.ofReal (10 / 3)) (volume.restrict Q) :=
      (integrable_norm_rpow_iff hv_m (by norm_num) ENNReal.ofReal_ne_top).mp
        (by rw [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 10 / 3)]
            exact integrableOn_parabolicCyl_norm_rpow_ten_div_three hR₀ hv_m hv_bdd hH_int hweak)
    simpa using hm103.mono_exponent (ENNReal.ofReal_le_ofReal (by norm_num : (2 : ℝ) ≤ 10 / 3))
  have hH_2 (i j : Fin 3) : MemLp (fun w ↦ H w i j) 2 (volume.restrict Q) :=
    (memLp_two_iff_integrable_sq
      (((continuous_apply j).comp (continuous_apply i)).comp_aestronglyMeasurable hH_meas)).mpr
      (hH_int.mono' ((((continuous_apply j).comp (continuous_apply i)).comp_aestronglyMeasurable
        hH_meas).pow 2) (Eventually.of_forall fun w ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _), velGradNormSq_apply]
          exact (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)).trans
            (Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
              (Finset.mem_univ i))))
  have hω_2 : MemLp (vorticityComp H) 2 (volume.restrict Q) := (hH_2 1 0).sub (hH_2 0 1)
  have hω_1 : IntegrableOn (vorticityComp H) Q volume := hω_2.integrable one_le_two
  have hvω_1 (j : Fin 3) : IntegrableOn (fun w ↦ v w j * vorticityComp H w) Q volume :=
    ((memLp_piLp_iff.mp hv_2) j).integrable_mul hω_2
  let θ : Spacetime3 → ℝ := fun w ↦ stKer φ ψ (z - w)
  have hθ_cd : ContDiff ℝ ∞ θ := (contDiff_stKer φ ψ).comp (contDiff_const.sub contDiff_id)
  have hθ_cs : HasCompactSupport θ :=
    (hasCompactSupport_stKer φ ψ).comp_homeomorph (Homeomorph.subLeft z)
  have hθ_sub : tsupport θ ⊆ Q := by
    intro w hw
    have hmem : z - w ∈ closedBall (0 : Vec3) φ.rOut ×ˢ closedBall (0 : ℝ) ψ.rOut := by
      by_contra hnot
      have h0 : stKer φ ψ =ᶠ[𝓝 (z - w)] 0 := by
        filter_upwards [(isClosed_closedBall.prod isClosed_closedBall).isOpen_compl.mem_nhds hnot]
          with u hu
        exact stKer_eq_zero_of_notMem φ ψ fun ⟨h1, h2⟩ ↦
          hu ⟨mem_closedBall_zero_iff.mpr h1.le, by simpa [Real.norm_eq_abs] using h2.le⟩
      exact (notMem_tsupport_iff_eventuallyEq.mpr
        ((continuousAt_const.sub continuousAt_id).eventually h0)) hw
    rcases hmem with ⟨h1, h2⟩
    rw [mem_closedBall_zero_iff, Prod.fst_sub] at h1
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs, Prod.snd_sub, abs_sub_le_iff] at h2
    rw [hQ_eq, mem_prod, mem_euclidBall_iff, mem_Ioo]
    rw [mem_euclidBall_iff] at hz1
    have hw1 : dist w.1 z₀.1 ≤ dist z.1 z₀.1 + ‖z.1 - w.1‖ :=
      (dist_triangle w.1 z.1 z₀.1).trans_eq (by rw [dist_comm w.1 z.1, dist_eq_norm, add_comm])
    exact ⟨by linarith, ⟨by linarith [hz2.1], by linarith [hz2.2]⟩⟩
  have htest := integral_vorticityComp_test_eq_zero_on hR₀ hsw hweak hH_meas hH_int hmom hv2
    hθ_cd hθ_cs hθ_sub
  have hdt_cd : ContDiff ℝ ∞ (fun w : Spacetime3 ↦ deriv (fun s ↦ θ (w.1, s)) w.2) := by
    rw [show (fun w : Spacetime3 ↦ deriv (fun s ↦ θ (w.1, s)) w.2) =
        fun w ↦ fderiv ℝ θ w (0, 1) from
      funext fun w ↦ deriv_slice_snd (hθ_cd.differentiable (by simp) w)]
    exact (hθ_cd.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hdt_cs : HasCompactSupport (fun w : Spacetime3 ↦ deriv (fun s ↦ θ (w.1, s)) w.2) :=
    hθ_cs.mono' fun w hw ↦ by
      by_contra hnot
      have hsl : (fun s ↦ θ (w.1, s)) =ᶠ[𝓝 w.2] 0 :=
        (continuousAt_const.prodMk continuousAt_id).eventually
          (notMem_tsupport_iff_eventuallyEq.mp hnot)
      exact hw (by simp [hsl.deriv_eq])
  have hdx_cd (j : Fin 3) : ContDiff ℝ ∞
      (fun w : Spacetime3 ↦ fderiv ℝ (fun y ↦ θ (y, w.2)) w.1 (single j 1)) := by
    rw [show (fun w : Spacetime3 ↦ fderiv ℝ (fun y ↦ θ (y, w.2)) w.1 (single j 1)) =
        fun w ↦ fderiv ℝ θ w (single j 1, 0) from
      funext fun w ↦ fderiv_slice_fst (hθ_cd.differentiable (by simp) w) (single j 1)]
    exact (hθ_cd.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hdx_cs (j : Fin 3) : HasCompactSupport
      (fun w : Spacetime3 ↦ fderiv ℝ (fun y ↦ θ (y, w.2)) w.1 (single j 1)) :=
    hθ_cs.mono' fun w hw ↦ by
      by_contra hnot
      have hsl : (fun y ↦ θ (y, w.2)) =ᶠ[𝓝 w.1] 0 :=
        (continuousAt_id.prodMk continuousAt_const).eventually
          (notMem_tsupport_iff_eventuallyEq.mp hnot)
      exact hw (by simp [hsl.fderiv_eq])
  have hlap_cd : ContDiff ℝ ∞ (fun w : Spacetime3 ↦ Δ (fun y ↦ θ (y, w.2)) w.1) := by
    rw [show (fun w : Spacetime3 ↦ Δ (fun y ↦ θ (y, w.2)) w.1) = fun w ↦
        ∑ j : Fin 3, fderiv ℝ (fun u ↦ fderiv ℝ θ u (single j 1, 0)) w (single j 1, 0) from
      funext fun w ↦ spatialLaplacian_eq_sum_fderiv hθ_cd w]
    exact ContDiff.sum fun j _ ↦
      (((hθ_cd.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).fderiv_right
        (m := ∞) (by simp)).clm_apply contDiff_const
  have hlap_cs : HasCompactSupport (fun w : Spacetime3 ↦ Δ (fun y ↦ θ (y, w.2)) w.1) :=
    hθ_cs.mono' fun w hw ↦ by
      by_contra hnot
      have hsl : (fun y ↦ θ (y, w.2)) =ᶠ[𝓝 w.1] 0 :=
        (continuousAt_id.prodMk continuousAt_const).eventually
          (notMem_tsupport_iff_eventuallyEq.mp hnot)
      have hlap0 : Δ (fun y ↦ θ (y, w.2)) w.1 = 0 := by
        have hcd_sl : ContDiff ℝ ∞ (fun y ↦ θ (y, w.2)) :=
          hθ_cd.comp (contDiff_id.prodMk contDiff_const)
        rw [laplacian_vec3_eq_sum (hcd_sl.of_le (by simp)) w.1]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hfd0 : (fun y ↦ fderiv ℝ (fun x ↦ θ (x, w.2)) y (single j 1)) =ᶠ[𝓝 w.1] 0 :=
          hsl.eventually_nhds.mono fun y (hy : (fun x ↦ θ (x, w.2)) =ᶠ[𝓝 y] 0) ↦ by
            simp [hy.fderiv_eq]
        simp [hfd0.fderiv_eq]
      exact hw (by simp [hlap0])
  have hi_dt := integrableOn_mul_of_hasCompactSupport hω_1 hdt_cd.continuous hdt_cs
  have hi_lap := integrableOn_mul_of_hasCompactSupport hω_1 hlap_cd.continuous hlap_cs
  have hi_c0 := integrableOn_mul_of_hasCompactSupport (hvω_1 0) (hdx_cd 0).continuous (hdx_cs 0)
  have hi_c1 := integrableOn_mul_of_hasCompactSupport (hvω_1 1) (hdx_cd 1).continuous (hdx_cs 1)
  have hsplit : (∫ w in Q, vorticityComp H w *
      (deriv (fun s ↦ θ (w.1, s)) w.2 + Δ (fun y ↦ θ (y, w.2)) w.1 +
        v w 0 * fderiv ℝ (fun y ↦ θ (y, w.2)) w.1 (single 0 1) +
        v w 1 * fderiv ℝ (fun y ↦ θ (y, w.2)) w.1 (single 1 1))) =
      (∫ w in Q, vorticityComp H w * deriv (fun s ↦ θ (w.1, s)) w.2) +
        (∫ w in Q, vorticityComp H w * Δ (fun y ↦ θ (y, w.2)) w.1) +
        (∫ w in Q, (v w 0 * vorticityComp H w) *
          fderiv ℝ (fun y ↦ θ (y, w.2)) w.1 (single 0 1)) +
        (∫ w in Q, (v w 1 * vorticityComp H w) *
          fderiv ℝ (fun y ↦ θ (y, w.2)) w.1 (single 1 1)) := by
    have h1 := integral_add hi_dt hi_lap
    have h2 := integral_add (hi_dt.add hi_lap) hi_c0
    have h3 := integral_add ((hi_dt.add hi_lap).add hi_c0) hi_c1
    simp only [Pi.add_apply] at h1 h2 h3
    rw [← h1, ← h2, ← h3]; exact setIntegral_congr_fun hQ_m fun w _ ↦ by ring
  have hL0 : ∫ w in Q, vorticityComp H w * deriv (fun s ↦ θ (w.1, s)) w.2 =
      -deriv (fun s ↦ stMollify Q φ ψ (vorticityComp H) (z.1, s)) z.2 := by
    rw [deriv_snd_stMollify hQ_m φ ψ hω_1 z, ← integral_neg]
    exact setIntegral_congr_fun hQ_m fun w _ ↦ by simp only [θ, Prod.sub_def]; ring
  have hL1 : ∫ w in Q, vorticityComp H w * Δ (fun y ↦ θ (y, w.2)) w.1 =
      Δ (fun x ↦ stMollify Q φ ψ (vorticityComp H) (x, z.2)) z.1 := by
    rw [laplacian_fst_stMollify hQ_m φ ψ hω_1 z]
    exact setIntegral_congr_fun hQ_m fun w _ ↦ by simp only [θ, Prod.sub_def]; ring
  have hL2 : ∫ w in Q, (v w 0 * vorticityComp H w) *
        fderiv ℝ (fun y ↦ θ (y, w.2)) w.1 (single 0 1) =
      -fderiv ℝ (fun x ↦ stMollify Q φ ψ (fun w ↦ v w 0 * vorticityComp H w) (x, z.2))
        z.1 (single 0 1) := by
    rw [fderiv_fst_stMollify hQ_m φ ψ (hvω_1 0) z 0, ← integral_neg]
    exact setIntegral_congr_fun hQ_m fun w _ ↦ by simp only [θ, Prod.sub_def]; ring
  have hL3 : ∫ w in Q, (v w 1 * vorticityComp H w) *
        fderiv ℝ (fun y ↦ θ (y, w.2)) w.1 (single 1 1) =
      -fderiv ℝ (fun x ↦ stMollify Q φ ψ (fun w ↦ v w 1 * vorticityComp H w) (x, z.2))
        z.1 (single 1 1) := by
    rw [fderiv_fst_stMollify hQ_m φ ψ (hvω_1 1) z 1, ← integral_neg]
    exact setIntegral_congr_fun hQ_m fun w _ ↦ by simp only [θ, Prod.sub_def]; ring
  rw [hsplit, hL0, hL1, hL2, hL3] at htest; linarith

/-! ### 3. Passing temporal radius to `0⁺` at fixed spatial kernel in `L²(B × I)` -/

lemma sliceConv_eq_integral {U : Set Vec3} (hU : MeasurableSet U)
    (φ : ContDiffBump (0 : Vec3)) (f : Spacetime3 → ℝ) (z : Spacetime3) :
    sliceConv U φ f z =
      ∫ y in U, φ.normed (volume : Measure Vec3) (z.1 - y) * f (y, z.2) :=
  spatialMollify_eq_integral hU φ (fun y ↦ f (y, z.2)) z.1

lemma sliceConvDeriv_eq_integral {U : Set Vec3} (hU : MeasurableSet U)
    (φ : ContDiffBump (0 : Vec3)) {f : Spacetime3 → ℝ} {z : Spacetime3}
    (hfz : IntegrableOn (fun y ↦ f (y, z.2)) U volume) (j : Fin 3) :
    sliceConvDeriv U φ f j z =
      ∫ y in U,
        fderiv ℝ (φ.normed (volume : Measure Vec3)) (z.1 - y) (single j 1) * f (y, z.2) := by
  rw [sliceConvDeriv, fderiv_spatialMollify_apply hU φ hfz z.1 (single j 1)]
  refine setIntegral_congr_fun hU fun y _ ↦ ?_; rw [neg_fderiv_bump_normed_sub φ z.1 y (single j 1)]

private lemma volume_restrict_prod {A : Set Vec3} {B : Set ℝ} :
    (volume : Measure Spacetime3).restrict (A ×ˢ B) =
      (volume.restrict A).prod (volume.restrict B) := by
  rw [Measure.volume_eq_prod, Measure.prod_restrict]

lemma stMollify_eq_timeConv {U : Set Vec3} {I : Set ℝ} (hU : MeasurableSet U)
    (hI : MeasurableSet I) (φ : ContDiffBump (0 : Vec3)) (ψ : ContDiffBump (0 : ℝ))
    {f : Spacetime3 → ℝ} (hf : IntegrableOn f (U ×ˢ I) volume) (z : Spacetime3) :
    stMollify (U ×ˢ I) φ ψ f z =
      (ψ.normed (volume : Measure ℝ) ⋆[lsmul ℝ ℝ, volume]
        (I.indicator fun s ↦ sliceConv U φ f (z.1, s))) z.2 := by
  have hprod : (volume : Measure Spacetime3).restrict (U ×ˢ I) =
      (volume.restrict U).prod (volume.restrict I) := volume_restrict_prod
  have hint : Integrable (fun w : Spacetime3 ↦ stKer φ ψ (z - w) * f w)
      ((volume.restrict U).prod (volume.restrict I)) := by
    rw [← hprod]
    exact (integrableOn_mul_of_hasCompactSupport hf
      ((contDiff_stKer φ ψ).continuous.comp (continuous_const.sub continuous_id))
      ((hasCompactSupport_stKer φ ψ).comp_homeomorph (Homeomorph.subLeft z))).congr
      (Eventually.of_forall fun w ↦ by
        simp only [Function.comp_apply, Pi.sub_apply, id_eq]; rw [mul_comm])
  rw [stMollify_eq_integral (hU.prod hI) φ ψ, hprod, integral_prod_symm _ hint,
    ← integral_indicator hI, ← convolution_flip, convolution_def]
  refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
  simp only [ContinuousLinearMap.flip_apply, lsmul_apply, smul_eq_mul]; by_cases hs : s ∈ I
  · simp only [hs, indicator_of_mem]
    rw [sliceConv_eq_integral hU φ f (z.1, s), ← integral_const_mul]
    exact setIntegral_congr_fun hU fun y _ ↦ by dsimp only [stKer, Prod.fst_sub, Prod.snd_sub]; ring
  · simp [hs]

lemma fderiv_fst_stMollify_eq_timeConv {U : Set Vec3} {I : Set ℝ} (hU : MeasurableSet U)
    (hI : MeasurableSet I) (φ : ContDiffBump (0 : Vec3)) (ψ : ContDiffBump (0 : ℝ))
    {f : Spacetime3 → ℝ} (hf : IntegrableOn f (U ×ˢ I) volume) (z : Spacetime3) (j : Fin 3) :
    fderiv ℝ (fun x ↦ stMollify (U ×ˢ I) φ ψ f (x, z.2)) z.1 (single j 1) =
      (ψ.normed (volume : Measure ℝ) ⋆[lsmul ℝ ℝ, volume]
        (I.indicator fun s ↦ sliceConvDeriv U φ f j (z.1, s))) z.2 := by
  have hprod : (volume : Measure Spacetime3).restrict (U ×ˢ I) =
      (volume.restrict U).prod (volume.restrict I) := volume_restrict_prod
  have hder_eq (w : Spacetime3) :
      -fderiv ℝ (fun y ↦ stKer φ ψ (z.1 - y, z.2 - w.2)) w.1 (single j 1) =
        fderiv ℝ (φ.normed (volume : Measure Vec3)) (z.1 - w.1) (single j 1) *
          ψ.normed (volume : Measure ℝ) (z.2 - w.2) := by
    have h1 := ((φ.contDiff_normed (μ := (volume : Measure Vec3)) (n := 1)).differentiable
      one_ne_zero (z.1 - w.1)).hasFDerivAt
    have h2 : HasFDerivAt (fun y : Vec3 ↦ z.1 - y) (-ContinuousLinearMap.id ℝ Vec3) w.1 :=
      (hasFDerivAt_id w.1).const_sub z.1
    rw [show (fun y ↦ stKer φ ψ (z.1 - y, z.2 - w.2)) =
        fun y ↦ (φ.normed (volume : Measure Vec3) ∘ (fun y' : Vec3 ↦ z.1 - y')) y *
          ψ.normed (volume : Measure ℝ) (z.2 - w.2) from rfl,
      ((h1.comp w.1 h2).mul_const (ψ.normed (volume : Measure ℝ) (z.2 - w.2))).fderiv]
    simp [mul_comm]
  have hint : Integrable (fun w : Spacetime3 ↦
      fderiv ℝ (φ.normed (volume : Measure Vec3)) (z.1 - w.1) (single j 1) *
        ψ.normed (volume : Measure ℝ) (z.2 - w.2) * f w)
      ((volume.restrict U).prod (volume.restrict I)) := by
    let g_k : Vec3 → ℝ := fun u ↦ fderiv ℝ (φ.normed (volume : Measure Vec3)) u (single j 1)
    have hg_cd : Continuous g_k :=
      (((φ.contDiff_normed (μ := (volume : Measure Vec3)) (n := ⊤)).fderiv_right
        (m := ∞) (by simp)).clm_apply contDiff_const).continuous
    obtain ⟨C₁, hC₁⟩ := (hasCompactSupport_fderiv_apply φ.hasCompactSupport_normed
      (single j 1)).exists_bound_of_continuous hg_cd
    obtain ⟨C₂, hC₂⟩ := ψ.hasCompactSupport_normed.exists_bound_of_continuous
      (ψ.contDiff_normed (μ := (volume : Measure ℝ)) (n := 0)).continuous
    have hcont : Continuous (fun w : Spacetime3 ↦
        g_k (z.1 - w.1) * ψ.normed (volume : Measure ℝ) (z.2 - w.2)) :=
      (hg_cd.comp (continuous_const.sub continuous_fst)).mul
        ((ψ.contDiff_normed (μ := (volume : Measure ℝ)) (n := 0)).continuous.comp
          (continuous_const.sub continuous_snd))
    rw [← hprod]
    exact (hf.norm.const_mul (C₁ * C₂)).mono'
      (hcont.aestronglyMeasurable.mul hf.aestronglyMeasurable)
      (Eventually.of_forall fun w ↦ by
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_mul]
        have h1 : |g_k (z.1 - w.1)| ≤ C₁ := by simpa [Real.norm_eq_abs] using hC₁ (z.1 - w.1)
        have h2 : |ψ.normed (volume : Measure ℝ) (z.2 - w.2)| ≤ C₂ := by
          simpa [Real.norm_eq_abs] using hC₂ (z.2 - w.2)
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)) (abs_nonneg _))
  have hf_prod : Integrable f ((volume.restrict U).prod (volume.restrict I)) := by
    rwa [IntegrableOn, hprod] at hf
  have hslice_f := ((integrable_prod_iff' hf_prod.aestronglyMeasurable).mp hf_prod).1
  rw [fderiv_fst_stMollify (hU.prod hI) φ ψ hf z j,
    setIntegral_congr_fun (hU.prod hI) (fun w _ ↦ congrArg (· * f w) (hder_eq w)),
    hprod, integral_prod_symm _ hint, ← integral_indicator hI, ← convolution_flip, convolution_def]
  refine integral_congr_ae ?_
  filter_upwards [(ae_restrict_iff' hI).mp hslice_f] with s hfs
  simp only [ContinuousLinearMap.flip_apply, lsmul_apply, smul_eq_mul]; by_cases hs : s ∈ I
  · simp only [hs, indicator_of_mem]
    rw [sliceConvDeriv_eq_integral hU φ (z := (z.1, s)) (hfs hs) j, ← integral_const_mul]
    exact setIntegral_congr_fun hU fun y _ ↦ by dsimp only; ring
  · simp [hs]

private lemma sq_integral_mul_le {U : Set Vec3} (g h : Vec3 → ℝ)
    (hg_nn : ∀ y, 0 ≤ g y) (hh_nn : ∀ y, 0 ≤ h y)
    (hg : MemLp g (ENNReal.ofReal 2) (volume.restrict U))
    (hh : MemLp h (ENNReal.ofReal 2) (volume.restrict U)) :
    (∫ y in U, g y * h y) ^ 2 ≤ (∫ y in U, g y ^ 2) * (∫ y in U, h y ^ 2) := by
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := volume.restrict U)
    Real.HolderConjugate.two_two (Eventually.of_forall hg_nn) (Eventually.of_forall hh_nn) hg hh
  have hmul := pow_le_pow_left₀ (integral_nonneg fun y ↦ mul_nonneg (hg_nn y) (hh_nn y)) hcs 2
  have hg_nn' : 0 ≤ ∫ y in U, g y ^ (2 : ℝ) :=
    integral_nonneg fun y ↦ Real.rpow_nonneg (hg_nn y) _
  have hh_nn' : 0 ≤ ∫ y in U, h y ^ (2 : ℝ) :=
    integral_nonneg fun y ↦ Real.rpow_nonneg (hh_nn y) _
  have hhalf : (1 / 2 : ℝ) * 2 = 1 := by norm_num
  rw [mul_pow, ← Real.rpow_two (_ ^ (1 / 2 : ℝ)), ← Real.rpow_mul hg_nn',
    ← Real.rpow_two (_ ^ (1 / 2 : ℝ)), ← Real.rpow_mul hh_nn', hhalf,
    Real.rpow_one, Real.rpow_one] at hmul
  simpa only [Real.rpow_two] using hmul

lemma memLp_slice_integral_abs_of_memLp_two {U : Set Vec3} {I : Set ℝ}
    (hU_fin : volume U < ⊤) (hI_fin : volume I < ⊤) {f : Spacetime3 → ℝ}
    (hf : MemLp f 2 (volume.restrict (U ×ˢ I))) :
    MemLp (fun s ↦ ∫ y in U, |f (y, s)|) 2 (volume.restrict I) := by
  have hprod : (volume : Measure Spacetime3).restrict (U ×ˢ I) =
      (volume.restrict U).prod (volume.restrict I) := volume_restrict_prod
  have : IsFiniteMeasure (volume.restrict U) := ⟨by simp [hU_fin]⟩
  have : IsFiniteMeasure (volume.restrict I) := ⟨by simp [hI_fin]⟩
  have : IsFiniteMeasure (volume.restrict (U ×ˢ I)) := by rw [hprod]; infer_instance
  have hf_sq : Integrable (fun w ↦ |f w| ^ 2) ((volume.restrict U).prod (volume.restrict I)) := by
    rw [← hprod]; simpa [Real.norm_eq_abs] using hf.integrable_sq
  have hf_abs : Integrable (fun w ↦ |f w|) ((volume.restrict U).prod (volume.restrict I)) := by
    rw [← hprod]; exact (hf.integrable one_le_two).abs
  have hmeas := hf_abs.integral_prod_right.aestronglyMeasurable
  let C : ℝ := volume.real U
  refine (memLp_two_iff_integrable_sq hmeas).mpr
    ((hf_sq.integral_prod_right.const_mul C).mono' (hmeas.pow 2) ?_)
  filter_upwards [((integrable_prod_iff' hf_sq.aestronglyMeasurable).mp hf_sq).1,
    ((integrable_prod_iff' hf_abs.aestronglyMeasurable).mp hf_abs).1] with s hs_sq hs_abs
  have hs_abs_m : MemLp (fun y ↦ |f (y, s)|) (ENNReal.ofReal 2) (volume.restrict U) := by
    simpa using (memLp_two_iff_integrable_sq hs_abs.aestronglyMeasurable).mpr hs_sq
  have hmul := sq_integral_mul_le (U := U) (fun _ ↦ (1 : ℝ)) (fun y ↦ |f (y, s)|)
    (fun _ ↦ zero_le_one) (fun _ ↦ abs_nonneg _) (memLp_const 1) hs_abs_m
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  simpa [C, measureReal_def] using hmul

lemma memLp_slice_integral_abs_mul {z₀ : Spacetime3} {R₀ : ℝ}
    {v : Spacetime3 → Vec3} {w : Spacetime3 → ℝ}
    (hv_m : AEStronglyMeasurable v (volume.restrict (parabolicCyl z₀ R₀)))
    (hv_bdd : HasSliceL2BoundOn v z₀ R₀)
    (hω : MemLp w 2 (volume.restrict (parabolicCyl z₀ R₀))) (j : Fin 3) :
    MemLp (fun s ↦ ∫ y in euclidBall z₀.1 R₀, |v (y, s) j * w (y, s)|) 2
      (volume.restrict (Ioo (z₀.2 - R₀ ^ 2) z₀.2)) := by
  let U : Set Vec3 := euclidBall z₀.1 R₀
  let I : Set ℝ := Ioo (z₀.2 - R₀ ^ 2) z₀.2
  have hQ_eq : parabolicCyl z₀ R₀ = U ×ˢ I := by
    ext p; simp [parabolicCyl_def, euclidBall_def, U, I]
  have hprod : (volume : Measure Spacetime3).restrict (parabolicCyl z₀ R₀) =
      (volume.restrict U).prod (volume.restrict I) := by rw [hQ_eq]; exact volume_restrict_prod
  have : IsFiniteMeasure (volume.restrict (parabolicCyl z₀ R₀)) :=
    ⟨by simp [volume_parabolicCyl_lt_top z₀ R₀]⟩
  have hU_m : MeasurableSet U := (isOpen_euclidBall z₀.1 R₀).measurableSet
  obtain ⟨E, _hE0, hE⟩ := hv_bdd
  have hv_2 : MemLp v 2 (volume.restrict (parabolicCyl z₀ R₀)) := by
    refine (memLp_two_iff_integrable_sq_norm hv_m).mpr ?_
    rw [hprod]
    have hprod_m : AEStronglyMeasurable (fun p ↦ ‖v p‖ ^ 2)
        ((volume.restrict U).prod (volume.restrict I)) := by rw [← hprod]; exact hv_m.norm.pow 2
    refine (integrable_prod_iff' hprod_m).mpr ⟨?_, ?_⟩
    · filter_upwards [hE] with s ⟨hm_s, _⟩
      exact (memLp_two_iff_integrable_sq_norm hm_s.aestronglyMeasurable).mp hm_s
    · have : IsFiniteMeasure (volume.restrict I) := ⟨by simp [I]⟩
      let g' := hprod_m.mk (fun p ↦ ‖v p‖ ^ 2)
      have hgg'_s : ∀ᵐ s ∂volume.restrict I, ∀ᵐ y ∂volume.restrict U, ‖v (y, s)‖ ^ 2 = g' (y, s) :=
        Measure.ae_ae_of_ae_prod ((Measure.measurePreserving_swap (μ := volume.restrict I)
          (ν := volume.restrict U)).quasiMeasurePreserving.ae hprod_m.ae_eq_mk)
      have hsm_int : AEStronglyMeasurable (fun s ↦ ∫ y in U, ‖‖v (y, s)‖ ^ 2‖)
          (volume.restrict I) :=
        ((hprod_m.stronglyMeasurable_mk.norm.integral_prod_left'
          (μ := volume.restrict U)).aestronglyMeasurable).congr
          (hgg'_s.mono fun s hs ↦ (integral_congr_ae (hs.mono fun y hy ↦ by rw [hy])).symm)
      refine (integrable_const E).mono' hsm_int ?_
      filter_upwards [hE] with s ⟨_, hs_le⟩
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      exact (setIntegral_congr_fun hU_m fun _ _ ↦ Real.norm_of_nonneg (sq_nonneg _)).trans_le hs_le
  have hprod_int : Integrable (fun p ↦ |v p j * w p|)
      ((volume.restrict U).prod (volume.restrict I)) := by
    rw [← hprod]; exact (((memLp_piLp_iff.mp hv_2) j).integrable_mul hω).abs
  have hmeas := hprod_int.integral_prod_right.aestronglyMeasurable
  have hw_sq : Integrable (fun p ↦ |w p| ^ 2) ((volume.restrict U).prod (volume.restrict I)) := by
    rw [← hprod]; simpa [Real.norm_eq_abs] using hω.integrable_sq
  have hw_abs : Integrable (fun p ↦ |w p|) ((volume.restrict U).prod (volume.restrict I)) := by
    rw [← hprod]; exact (hω.integrable one_le_two).abs
  refine (memLp_two_iff_integrable_sq hmeas).mpr
    ((hw_sq.integral_prod_right.const_mul E).mono' (hmeas.pow 2) ?_)
  filter_upwards [((integrable_prod_iff' hw_sq.aestronglyMeasurable).mp hw_sq).1,
    ((integrable_prod_iff' hw_abs.aestronglyMeasurable).mp hw_abs).1,
    hE] with s hs_w hs_w_abs ⟨hm_v, hs_v⟩
  have hw_m : MemLp (fun y ↦ |w (y, s)|) (ENNReal.ofReal 2) (volume.restrict U) := by
    simpa using (memLp_two_iff_integrable_sq hs_w_abs.aestronglyMeasurable).mpr hs_w
  have hvj_m : MemLp (fun y ↦ |v (y, s) j|) (ENNReal.ofReal 2) (volume.restrict U) := by
    simpa only [ENNReal.ofReal_ofNat, Real.norm_eq_abs] using ((memLp_piLp_iff.mp hm_v) j).norm
  have hvj_sq_le : ∫ y in U, |v (y, s) j| ^ 2 ≤ E :=
    (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _)
      ((memLp_two_iff_integrable_sq_norm hm_v.aestronglyMeasurable).mp hm_v)
      (Eventually.of_forall fun y ↦ pow_le_pow_left₀ (abs_nonneg _)
        (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (v (y, s)) j) 2)).trans hs_v
  have hmul := sq_integral_mul_le (U := U) (fun y ↦ |v (y, s) j|) (fun y ↦ |w (y, s)|)
    (fun _ ↦ abs_nonneg _) (fun _ ↦ abs_nonneg _) hvj_m hw_m
  rw [Real.norm_of_nonneg (sq_nonneg _), setIntegral_congr_fun hU_m fun _ _ ↦ abs_mul _ _]
  exact hmul.trans (mul_le_mul_of_nonneg_right hvj_sq_le (integral_nonneg fun _ ↦ sq_nonneg _))

private lemma aestronglyMeasurable_spatialKernel_conv {U B : Set Vec3} {I : Set ℝ}
    {K : Vec3 → ℝ} (hK_cont : Continuous K) {f F : Spacetime3 → ℝ}
    (hf : IntegrableOn f (U ×ˢ I) volume)
    (hF_ae : ∀ᵐ z ∂(volume.restrict B).prod (volume.restrict I),
      F z = ∫ y in U, K (z.1 - y) * f (y, z.2)) :
    AEStronglyMeasurable F (volume.restrict (B ×ˢ I)) := by
  have hf_prod : Integrable f ((volume.restrict U).prod (volume.restrict I)) := by
    rwa [IntegrableOn, volume_restrict_prod] at hf
  let f' := hf_prod.aestronglyMeasurable.mk f
  have hff'_slice : ∀ᵐ s ∂volume.restrict I, ∀ᵐ y ∂volume.restrict U, f (y, s) = f' (y, s) :=
    Measure.ae_ae_of_ae_prod ((Measure.measurePreserving_swap (μ := volume.restrict I)
      (ν := volume.restrict U)).quasiMeasurePreserving.ae hf_prod.aestronglyMeasurable.ae_eq_mk)
  have hsm_k : StronglyMeasurable (fun p : Spacetime3 × Vec3 ↦
      K (p.1.1 - p.2) * f' (p.2, p.1.2)) :=
    (hK_cont.comp ((continuous_fst.comp continuous_fst).sub continuous_snd)).stronglyMeasurable.mul
      (hf_prod.aestronglyMeasurable.stronglyMeasurable_mk.comp_measurable
        (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))
  refine (hsm_k.integral_prod_right' (ν := volume.restrict U)).aestronglyMeasurable.congr ?_
  have hprod_ae : ∀ᵐ z ∂(volume.restrict B).prod (volume.restrict I),
      ∀ᵐ y ∂volume.restrict U, f (y, z.2) = f' (y, z.2) :=
    (Measure.quasiMeasurePreserving_snd (μ := volume.restrict B)
      (ν := volume.restrict I)).ae hff'_slice
  rw [volume_restrict_prod]
  filter_upwards [hF_ae, hprod_ae] with z hFz hz
  rw [hFz]; exact (integral_congr_ae (hz.mono fun y hy ↦ by rw [hy])).symm

/-- $L^2(B \times I)$ convergence of temporal mollifications of a spatial kernel convolution
as the temporal bump outer radius tends to $0^+$. -/
lemma tendsto_setIntegral_sq_timeConv_sub {U B : Set Vec3} {I : Set ℝ}
    (hI : MeasurableSet I) (hB_fin : volume B < ⊤)
    (K : Vec3 → ℝ) (hK_cont : Continuous K) (hK_bdd : ∃ M : ℝ, ∀ x, |K x| ≤ M)
    (ψ : ℝ → ContDiffBump (0 : ℝ)) (hψ_lim : Tendsto (fun ε ↦ (ψ ε).rOut) (𝓝[>] 0) (nhds 0))
    {f : Spacetime3 → ℝ} (hf_int : IntegrableOn f (U ×ˢ I) volume)
    (hf_slice : MemLp (fun s ↦ ∫ y in U, |f (y, s)|) 2 (volume.restrict I))
    (F : Spacetime3 → ℝ)
    (hF_ae : ∀ x : Vec3, ∀ᵐ s ∂volume.restrict I, F (x, s) = ∫ y in U, K (x - y) * f (y, s))
    (hF_m : AEStronglyMeasurable F (volume.restrict (B ×ˢ I))) :
    Tendsto (fun ε : ℝ ↦
        ∫ z in B ×ˢ I,
          |((ψ ε).normed (volume : Measure ℝ) ⋆[lsmul ℝ ℝ, volume]
            (I.indicator fun s ↦ F (z.1, s))) z.2 - F z| ^ 2)
      (𝓝[>] 0) (nhds 0) := by
  have hprodB : (volume : Measure Spacetime3).restrict (B ×ˢ I) =
      (volume.restrict B).prod (volume.restrict I) := volume_restrict_prod
  have hf_prod : Integrable f ((volume.restrict U).prod (volume.restrict I)) := by
    rwa [IntegrableOn, volume_restrict_prod] at hf_int
  have hslice_f := ((integrable_prod_iff' hf_prod.aestronglyMeasurable).mp hf_prod).1
  obtain ⟨M₀, hM₀⟩ := hK_bdd
  let M : ℝ := max M₀ 0; have hM0 : 0 ≤ M := le_max_right M₀ 0
  have hKM (x : Vec3) : |K x| ≤ M := (hM₀ x).trans (le_max_left M₀ 0)
  let g_sl : ℝ → ℝ := fun s ↦ ∫ y in U, |f (y, s)|
  let g_ind : ℝ → ℝ := I.indicator g_sl
  have hg_mem : MemLp g_ind 2 volume :=
    (memLp_indicator_iff_restrict hI.nullMeasurableSet).mpr hf_slice
  let C_g : ℝ := (eLpNorm g_ind 2 volume).toReal
  let F_x (x : Vec3) : ℝ → ℝ := I.indicator fun s ↦ F (x, s)
  have hFx_mem (x : Vec3) : MemLp (F_x x) 2 volume ∧
      eLpNorm (F_x x) 2 volume ≤ ENNReal.ofReal M * eLpNorm g_ind 2 volume := by
    have hK_int : Integrable (fun w : Spacetime3 ↦ K (x - w.1) * f w)
        ((volume.restrict U).prod (volume.restrict I)) :=
      (hf_prod.norm.const_mul M).mono'
        ((hK_cont.comp (continuous_const.sub continuous_fst)).aestronglyMeasurable.mul
          hf_prod.aestronglyMeasurable)
        (Eventually.of_forall fun w ↦ by
          rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (hKM (x - w.1)) (abs_nonneg _))
    have hFx_m : AEStronglyMeasurable (fun s ↦ F (x, s)) (volume.restrict I) :=
      hK_int.integral_prod_right.aestronglyMeasurable.congr ((hF_ae x).mono fun _ hs ↦ hs.symm)
    have hle_ae : ∀ᵐ s ∂volume, ‖F_x x s‖ ≤ M * ‖g_ind s‖ := by
      have hae_res : ∀ᵐ s ∂volume.restrict I, |F (x, s)| ≤ M * g_sl s := by
        filter_upwards [hF_ae x, hslice_f] with s hFs hfs
        rw [hFs]
        calc |∫ y in U, K (x - y) * f (y, s)| ≤ ∫ y in U, |K (x - y) * f (y, s)| := by
              simpa [Real.norm_eq_abs] using
                norm_integral_le_integral_norm (fun y ↦ K (x - y) * f (y, s))
          _ ≤ ∫ y in U, M * |f (y, s)| :=
              integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
                (hfs.abs.const_mul M) (Eventually.of_forall fun y ↦ by
                  dsimp only; rw [abs_mul]
                  exact mul_le_mul_of_nonneg_right (hKM (x - y)) (abs_nonneg _))
          _ = M * g_sl s := integral_const_mul M _
      rw [ae_restrict_iff' hI] at hae_res; filter_upwards [hae_res] with s hs
      by_cases hsI : s ∈ I
      · simp only [F_x, g_ind, hsI, indicator_of_mem, Real.norm_eq_abs]
        rw [abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)]; exact hs hsI
      · simp [F_x, g_ind, hsI]
    have hmem_ind : MemLp (F_x x) 2 volume := by
      rw [memLp_indicator_iff_restrict hI.nullMeasurableSet]
      refine (hf_slice.const_mul M).mono' hFx_m ?_
      rw [ae_restrict_iff' hI]; filter_upwards [hle_ae] with s hs hsI
      simp only [F_x, g_ind, hsI, indicator_of_mem, Real.norm_eq_abs] at hs
      rwa [abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)] at hs
    refine ⟨hmem_ind, ?_⟩
    calc eLpNorm (F_x x) 2 volume ≤ eLpNorm (fun s ↦ M * ‖g_ind s‖) 2 volume :=
          eLpNorm_mono_ae hmem_ind.aestronglyMeasurable (hle_ae.mono fun s hs ↦ by
            simpa only [Real.norm_of_nonneg (mul_nonneg hM0 (norm_nonneg (g_ind s)))] using hs)
      _ = ENNReal.ofReal M * eLpNorm g_ind 2 volume := by
          rw [show (fun s ↦ M * ‖g_ind s‖) = M • fun s ↦ ‖g_ind s‖ from rfl, eLpNorm_const_smul,
            Real.eNorm_eq_ofReal_abs, abs_of_nonneg hM0, eLpNorm_norm _ hg_mem.aestronglyMeasurable]
  let G (x : Vec3) (ε : ℝ) : ℝ → ℝ := (ψ ε).normed volume ⋆[lsmul ℝ ℝ, volume] (F_x x) - F_x x
  have hconv_mem (x : Vec3) (ε : ℝ) :
      MemLp ((ψ ε).normed volume ⋆[lsmul ℝ ℝ, volume] (F_x x)) 2 volume :=
    (Lp.memLp (TauCeti.normedBumpLp ENNReal.ofNat_ne_top (ψ ε) volume
      ((hFx_mem x).1.toLp (F_x x)))).ae_eq
      (TauCeti.normedBumpLp_ae_eq_convolution ENNReal.ofNat_ne_top (ψ ε) (hFx_mem x).1)
  have hg_mem_eps (x : Vec3) (ε : ℝ) : MemLp (G x ε) 2 volume :=
    (hconv_mem x ε).sub (hFx_mem x).1
  have hle_full (x : Vec3) (ε : ℝ) :
      ∫ t in I, |((ψ ε).normed volume ⋆[lsmul ℝ ℝ, volume] (F_x x)) t - F (x, t)| ^ 2 ≤
        ∫ t : ℝ, ‖G x ε t‖ ^ 2 := by
    rw [setIntegral_congr_fun hI (g := fun t ↦ ‖G x ε t‖ ^ 2) fun t ht ↦ by
      simp only [G, Pi.sub_apply, F_x, ht, indicator_of_mem, Real.norm_eq_abs]]
    exact setIntegral_le_integral ((hg_mem_eps x ε).integrable_sq.congr
      (Eventually.of_forall fun _ ↦ by simp only [Real.norm_eq_abs, sq_abs]))
      (Eventually.of_forall fun _ ↦ sq_nonneg _)
  have hpt (x : Vec3) : Tendsto (fun ε : ℝ ↦
      ∫ t in I, |((ψ ε).normed volume ⋆[lsmul ℝ ℝ, volume] (F_x x)) t - F (x, t)| ^ 2)
      (𝓝[>] 0) (nhds 0) := by
    have h_eLp := TauCeti.tendsto_eLpNorm_normed_convolution_sub (E := ℝ) (F := ℝ)
      (mu := volume) ENNReal.ofNat_ne_top hψ_lim (hFx_mem x).1
    have hfull0 : Tendsto (fun ε ↦ ∫ t : ℝ, ‖G x ε t‖ ^ 2) (𝓝[>] 0) (nhds 0) := by
      simpa using MeasureTheory.tendsto_integral_norm_sq_of_tendsto_eLpNorm_sub
        MemLp.zero (hg_mem_eps x) (by simpa only [sub_zero] using h_eLp)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hfull0
      (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
      (Eventually.of_forall fun ε ↦ hle_full x ε)
  let H_unif : ℝ := (2 * M * C_g) ^ 2
  have hunif (x : Vec3) (ε : ℝ) :
      ∫ t in I, |((ψ ε).normed volume ⋆[lsmul ℝ ℝ, volume] (F_x x)) t - F (x, t)| ^ 2 ≤
        H_unif := by
    have hnorm_le : ‖(hg_mem_eps x ε).toLp (G x ε)‖ ≤ 2 * M * C_g := by
      have h_eq : (hg_mem_eps x ε).toLp (G x ε) =
          (hconv_mem x ε).toLp _ - (hFx_mem x).1.toLp _ := by
        ext1; filter_upwards [(hg_mem_eps x ε).coeFn_toLp, (hconv_mem x ε).coeFn_toLp,
          (hFx_mem x).1.coeFn_toLp,
          Lp.coeFn_sub ((hconv_mem x ε).toLp _) ((hFx_mem x).1.toLp _)] with t ht1 ht2 ht3 hsub
        simp only [G, Pi.sub_apply] at ht1; rw [ht1, hsub, Pi.sub_apply, ht2, ht3]
      have h2_eLp : eLpNorm (F_x x) 2 volume ≤ ENNReal.ofReal (M * C_g) :=
        (hFx_mem x).2.trans (by
          rw [← ENNReal.ofReal_toReal hg_mem.eLpNorm_ne_top, ENNReal.ofReal_mul hM0])
      have h1_eLp : eLpNorm ((ψ ε).normed volume ⋆[lsmul ℝ ℝ, volume] (F_x x)) 2 volume ≤
          ENNReal.ofReal (M * C_g) :=
        (TauCeti.eLpNorm_normed_convolution_le ENNReal.ofNat_ne_top (ψ ε)
          (hFx_mem x).1).trans h2_eLp
      have h1_norm : ‖(hconv_mem x ε).toLp _‖ ≤ M * C_g := by
        rw [Lp.norm_toLp]; exact ENNReal.toReal_le_of_le_ofReal (by positivity) h1_eLp
      have h2_norm : ‖(hFx_mem x).1.toLp _‖ ≤ M * C_g := by
        rw [Lp.norm_toLp]; exact ENNReal.toReal_le_of_le_ofReal (by positivity) h2_eLp
      linarith [show ‖(hg_mem_eps x ε).toLp (G x ε)‖ ≤
        ‖(hconv_mem x ε).toLp _‖ + ‖(hFx_mem x).1.toLp _‖ from h_eq ▸ norm_sub_le _ _]
    exact (hle_full x ε).trans (((hg_mem_eps x ε).norm_toLp_sq).symm ▸
      pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2)
  let F' : Spacetime3 → ℝ := hF_m.mk F
  have hFF' : F =ᵐ[volume.restrict (B ×ˢ I)] F' := hF_m.ae_eq_mk
  have hFF'_slice : ∀ᵐ x ∂volume.restrict B, ∀ᵐ s ∂volume.restrict I, F (x, s) = F' (x, s) := by
    rw [hprodB] at hFF'; exact Measure.ae_ae_of_ae_prod hFF'
  have hsm_sq (ε : ℝ) : StronglyMeasurable (fun z : Spacetime3 ↦
      |(∫ s in I, (ψ ε).normed (volume : Measure ℝ) (z.2 - s) * F' (z.1, s)) - F' z| ^ 2) := by
    have hsm_ker : StronglyMeasurable (fun p : Spacetime3 × ℝ ↦
        (ψ ε).normed (volume : Measure ℝ) (p.1.2 - p.2) * F' (p.1.1, p.2)) :=
      (((ψ ε).contDiff_normed (n := 0)).continuous.comp
        (continuous_snd.comp continuous_fst |>.sub continuous_snd)).stronglyMeasurable.mul
        (hF_m.stronglyMeasurable_mk.comp_measurable
          ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
    exact (continuous_pow 2).comp_stronglyMeasurable (continuous_abs.comp_stronglyMeasurable
      ((hsm_ker.integral_prod_right' (ν := volume.restrict I)).sub hF_m.stronglyMeasurable_mk))
  have hconv_eq_mk (ε : ℝ) (x : Vec3)
      (hx : ∀ᵐ s ∂volume.restrict I, F (x, s) = F' (x, s)) (t : ℝ) :
      ((ψ ε).normed volume ⋆[lsmul ℝ ℝ, volume] (F_x x)) t =
        ∫ s in I, (ψ ε).normed (volume : Measure ℝ) (t - s) * F' (x, s) := by
    rw [← integral_indicator hI, ← convolution_flip, convolution_def]; refine integral_congr_ae ?_
    filter_upwards [(ae_restrict_iff' hI).mp hx] with s hs_eq
    by_cases hs : s ∈ I
    · simp [hs, F_x, hs_eq hs]
    · simp [F_x, hs]
  have hmeas_int (ε : ℝ) : AEStronglyMeasurable (fun x : Vec3 ↦
      ∫ t in I, |((ψ ε).normed volume ⋆[lsmul ℝ ℝ, volume] (F_x x)) t - F (x, t)| ^ 2)
      (volume.restrict B) := by
    refine ((hsm_sq ε).integral_prod_right' (ν := volume.restrict I)).aestronglyMeasurable.congr ?_
    filter_upwards [hFF'_slice] with x hx
    exact integral_congr_ae (hx.mono fun t ht ↦ by dsimp only; rw [← hconv_eq_mk ε x hx t, ← ht])
  have : IsFiniteMeasure (volume.restrict B) := ⟨by simp [hB_fin]⟩
  have hlim_outer : Tendsto (fun ε : ℝ ↦
      ∫ x in B, ∫ t in I, |((ψ ε).normed volume ⋆[lsmul ℝ ℝ, volume] (F_x x)) t - F (x, t)| ^ 2)
      (𝓝[>] 0) (nhds 0) := by
    conv_rhs => rw [← show ∫ _ in B, (0 : ℝ) = 0 from by simp]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ H_unif)
      (Eventually.of_forall hmeas_int) (Eventually.of_forall fun ε ↦ Eventually.of_forall fun x ↦
        by rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]; exact hunif x ε)
      (integrable_const H_unif) (Eventually.of_forall hpt)
  refine hlim_outer.congr' (Eventually.of_forall fun ε ↦ ?_)
  have hae_z : (fun z : Spacetime3 ↦
        |((ψ ε).normed volume ⋆[lsmul ℝ ℝ, volume] (F_x z.1)) z.2 - F z| ^ 2) =ᵐ[
      (volume.restrict B).prod (volume.restrict I)]
      fun z : Spacetime3 ↦
        |(∫ s in I, (ψ ε).normed (volume : Measure ℝ) (z.2 - s) * F' (z.1, s)) - F' z| ^ 2 := by
    filter_upwards [(hprodB ▸ hFF').and ((Measure.quasiMeasurePreserving_fst
      (μ := volume.restrict B) (ν := volume.restrict I)).ae hFF'_slice)] with z ⟨hz, hzs⟩
    simp only [hconv_eq_mk ε z.1 hzs z.2, hz]
  have hint_prod : Integrable (fun z : Spacetime3 ↦
        |((ψ ε).normed volume ⋆[lsmul ℝ ℝ, volume] (F_x z.1)) z.2 - F z| ^ 2)
      ((volume.restrict B).prod (volume.restrict I)) := by
    refine (integrable_prod_iff ((hsm_sq ε).aestronglyMeasurable.congr hae_z.symm)).mpr ⟨?_, ?_⟩
    · filter_upwards with x; refine ((hg_mem_eps x ε).integrable_sq.restrict).congr ?_
      filter_upwards [ae_restrict_mem hI] with t ht
      simp only [G, Pi.sub_apply, F_x, ht, indicator_of_mem, sq_abs]
    · refine (integrable_const H_unif).mono' ((hmeas_int ε).congr
        (Eventually.of_forall fun x ↦ setIntegral_congr_fun hI fun _ _ ↦
          (Real.norm_of_nonneg (sq_nonneg _)).symm)) ?_
      filter_upwards with x; rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      exact (setIntegral_congr_fun hI fun _ _ ↦ Real.norm_of_nonneg (sq_nonneg _)).trans_le
        (hunif x ε)
  dsimp only; rw [hprodB, integral_prod _ hint_prod]

/-- $L^2(B \times I)$ convergence of space-time mollifications `stMollify (U ×ˢ I) φ (ψ ε) f` to
`sliceConv U φ f` as `(ψ ε).rOut → 0⁺`. -/
theorem tendsto_setIntegral_sq_stMollify_sub_sliceConv {U B : Set Vec3} {I : Set ℝ}
    (hU : MeasurableSet U) (hB : MeasurableSet B) (hI : MeasurableSet I) (hB_fin : volume B < ⊤)
    (φ : ContDiffBump (0 : Vec3)) (ψ : ℝ → ContDiffBump (0 : ℝ))
    (hψ_lim : Tendsto (fun ε ↦ (ψ ε).rOut) (𝓝[>] 0) (nhds 0))
    {f : Spacetime3 → ℝ} (hf : IntegrableOn f (U ×ˢ I) volume)
    (hf_slice : MemLp (fun s ↦ ∫ y in U, |f (y, s)|) 2 (volume.restrict I)) :
    Tendsto (fun ε : ℝ ↦
        ∫ z in B ×ˢ I, |stMollify (U ×ˢ I) φ (ψ ε) f z - sliceConv U φ f z| ^ 2)
      (𝓝[>] 0) (nhds 0) := by
  have hF_m : AEStronglyMeasurable (sliceConv U φ f) (volume.restrict (B ×ˢ I)) :=
    aestronglyMeasurable_spatialKernel_conv (φ.contDiff_normed (n := 0)).continuous hf
      (Eventually.of_forall fun z ↦ sliceConv_eq_integral hU φ f z)
  refine (tendsto_setIntegral_sq_timeConv_sub hI hB_fin
    (φ.normed (volume : Measure Vec3)) (φ.contDiff_normed (n := 0)).continuous
    (φ.hasCompactSupport_normed.exists_bound_of_continuous
      (φ.contDiff_normed (n := 0)).continuous)
    ψ hψ_lim hf hf_slice (sliceConv U φ f)
    (fun x ↦ Eventually.of_forall fun s ↦ sliceConv_eq_integral hU φ f (x, s)) hF_m).congr'
    (Eventually.of_forall fun ε ↦ setIntegral_congr_fun (hB.prod hI) fun z _ ↦ by
      rw [stMollify_eq_timeConv hU hI φ (ψ ε) hf z])

/-- $L^2(B \times I)$ convergence of spatial derivatives of `stMollify (U ×ˢ I) φ (ψ ε) f` to
`sliceConvDeriv U φ f j` as `(ψ ε).rOut → 0⁺`. -/
theorem tendsto_setIntegral_sq_fderiv_fst_stMollify_sub_sliceConvDeriv {U B : Set Vec3} {I : Set ℝ}
    (hU : MeasurableSet U) (hB : MeasurableSet B) (hI : MeasurableSet I) (hB_fin : volume B < ⊤)
    (φ : ContDiffBump (0 : Vec3)) (ψ : ℝ → ContDiffBump (0 : ℝ))
    (hψ_lim : Tendsto (fun ε ↦ (ψ ε).rOut) (𝓝[>] 0) (nhds 0))
    {f : Spacetime3 → ℝ} (hf : IntegrableOn f (U ×ˢ I) volume)
    (hf_slice : MemLp (fun s ↦ ∫ y in U, |f (y, s)|) 2 (volume.restrict I)) (j : Fin 3) :
    Tendsto (fun ε : ℝ ↦
        ∫ z in B ×ˢ I,
          |fderiv ℝ (fun x ↦ stMollify (U ×ˢ I) φ (ψ ε) f (x, z.2)) z.1 (single j 1) -
            sliceConvDeriv U φ f j z| ^ 2)
      (𝓝[>] 0) (nhds 0) := by
  let K : Vec3 → ℝ := fun u ↦ fderiv ℝ (φ.normed (volume : Measure Vec3)) u (single j 1)
  have hK_cd : ContDiff ℝ ∞ K :=
    ((φ.contDiff_normed (μ := (volume : Measure Vec3)) (n := ⊤)).fderiv_right (m := ∞)
      (by simp)).clm_apply contDiff_const
  have hK_cs : HasCompactSupport K :=
    hasCompactSupport_fderiv_apply φ.hasCompactSupport_normed (single j 1)
  have hf_prod : Integrable f ((volume.restrict U).prod (volume.restrict I)) := by
    rwa [IntegrableOn, volume_restrict_prod] at hf
  have hslice_f := ((integrable_prod_iff' hf_prod.aestronglyMeasurable).mp hf_prod).1
  have hF_m : AEStronglyMeasurable (sliceConvDeriv U φ f j) (volume.restrict (B ×ˢ I)) :=
    aestronglyMeasurable_spatialKernel_conv hK_cd.continuous hf
      (((Measure.quasiMeasurePreserving_snd (μ := volume.restrict B)
        (ν := volume.restrict I)).ae hslice_f).mono fun z hfz ↦
        sliceConvDeriv_eq_integral hU φ hfz j)
  refine (tendsto_setIntegral_sq_timeConv_sub hI hB_fin K hK_cd.continuous
    (hK_cs.exists_bound_of_continuous hK_cd.continuous) ψ hψ_lim hf hf_slice
    (sliceConvDeriv U φ f j)
    (fun x ↦ hslice_f.mono fun s hfs ↦ sliceConvDeriv_eq_integral hU φ (z := (x, s)) hfs j)
    hF_m).congr'
    (Eventually.of_forall fun ε ↦ setIntegral_congr_fun (hB.prod hI) fun z _ ↦ by
      rw [fderiv_fst_stMollify_eq_timeConv hU hI φ (ψ ε) hf z j])

end PaperLib.Analysis.IncompressibleNavierStokesRegularity

end
