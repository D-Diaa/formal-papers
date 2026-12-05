module

public import PaperLib.Analysis.NonlinearParabolicRegularity.HeatResolventMultiplier
public import PaperLib.Analysis.NonlinearParabolicRegularity.ParabolicCylinder
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
public import TauCeti.Analysis.PDE.HeatKernel.HeatEquation

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Calculus.ContDiff.Convolution
import TauCeti.Analysis.InnerProductSpace.Laplacian.Convolution

/-!
# Smooth Whole-Space Causal Heat Resolvent and Spatial Slice Convolution

Studies the classical convolution `smoothHeatResolvent lam g := heatResolventKernel lam ⋆ g`
for smooth compactly supported functions `g : ℝ^N × ℝ → ℝ` and `lam > 0`:
1. Smoothness, causality, spatial orthogonal equivariance, and derivative formulas.
2. Spatial `Lᵖ` slice convolution `sliceConv`, proving continuity, `C¹` differentiability in time,
   causality, and a.e. spatial identification at every time `t`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TauCeti Real TopologicalSpace
open scoped Convolution ContDiff Distributions ENNReal Laplacian NNReal RealInnerProductSpace
  Topology

namespace TauCeti.PDE

private abbrev Euc (N : ℕ) := EuclideanSpace ℝ (Fin N)

private abbrev ST (N : ℕ) := WithLp 2 (Euc N × ℝ)

/-- Lebesgue measure on `EuclideanSpace ℝ (Fin N) × ℝ` is an additive Haar measure. -/
instance instIsAddHaarMeasureProdVolume (N : ℕ) :
    (volume : Measure (EuclideanSpace ℝ (Fin N) × ℝ)).IsAddHaarMeasure := by
  have hmap := (WithLp.volume_preserving_ofLp (U := Euc N) (V := ℝ)).map_eq
  rw [← hmap]
  exact (WithLp.prodContinuousLinearEquiv 2 ℝ (Euc N) ℝ).toAddEquiv.isAddHaarMeasure_map volume
    (WithLp.prodContinuousLinearEquiv 2 ℝ (Euc N) ℝ).continuous
    (WithLp.prodContinuousLinearEquiv 2 ℝ (Euc N) ℝ).symm.continuous

/-! ### Section 1: Definition, smoothness, causality, equivariance, and derivatives -/

section Basic

/-- Classical whole-space causal heat resolvent `(∂_t + λ - Δ)^{-1} g = G_λ ⋆ g`. -/
def smoothHeatResolvent {N : ℕ} (lam : ℝ) (g : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) :
    EuclideanSpace ℝ (Fin N) × ℝ → ℝ :=
  heatResolventKernel lam ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g

@[simp]
theorem smoothHeatResolvent_apply {N : ℕ} (lam : ℝ) (g : EuclideanSpace ℝ (Fin N) × ℝ → ℝ)
    (z : EuclideanSpace ℝ (Fin N) × ℝ) :
    smoothHeatResolvent lam g z =
      ∫ q : EuclideanSpace ℝ (Fin N) × ℝ, heatResolventKernel lam q * g (z - q) := by
  simp only [smoothHeatResolvent, convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]

@[simp]
theorem smoothHeatResolvent_zero {N : ℕ} (lam : ℝ) :
    smoothHeatResolvent (N := N) lam 0 = 0 := by
  ext z; simp

theorem integrable_kernel_mul_shift {N : ℕ} {k : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hk : Integrable k volume) {g : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} (hg : Continuous g)
    (hgc : HasCompactSupport g) (z : EuclideanSpace ℝ (Fin N) × ℝ) :
    Integrable (fun q : EuclideanSpace ℝ (Fin N) × ℝ => k q * g (z - q)) volume := by
  obtain ⟨M, hM⟩ := hg.bounded_above_of_compact_support hgc
  refine (hk.norm.mul_const M).mono'
    (hk.aestronglyMeasurable.mul
      (hg.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
    (ae_of_all _ fun q => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hM _) (norm_nonneg _)

theorem smoothHeatResolvent_add {N : ℕ} {lam : ℝ} (hlam : 0 < lam)
    {g₁ g₂ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hg₁ : Continuous g₁) (hc₁ : HasCompactSupport g₁)
    (hg₂ : Continuous g₂) (hc₂ : HasCompactSupport g₂) :
    smoothHeatResolvent lam (g₁ + g₂) =
      smoothHeatResolvent lam g₁ + smoothHeatResolvent lam g₂ := by
  ext z
  simp only [smoothHeatResolvent_apply, Pi.add_apply, mul_add]
  exact integral_add
    (integrable_kernel_mul_shift (integrable_heatResolventKernel hlam) hg₁ hc₁ z)
    (integrable_kernel_mul_shift (integrable_heatResolventKernel hlam) hg₂ hc₂ z)

theorem smoothHeatResolvent_smul {N : ℕ} (lam c : ℝ) (g : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) :
    smoothHeatResolvent lam (c • g) = c • smoothHeatResolvent lam g := by
  ext z
  simp only [smoothHeatResolvent_apply, Pi.smul_apply, smul_eq_mul]
  rw [← integral_const_mul]
  congr 1 with q; ring

/-- Smoothness of `smoothHeatResolvent lam g` for compactly supported `C^n` data. -/
theorem contDiff_smoothHeatResolvent {N : ℕ} {lam : ℝ} (hlam : 0 < lam) {n : ℕ∞}
    {g : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} (hg : ContDiff ℝ n g) (hgc : HasCompactSupport g) :
    ContDiff ℝ n (smoothHeatResolvent lam g) :=
  hgc.contDiff_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ)
    (integrable_heatResolventKernel hlam).locallyIntegrable hg

/-- Causality: if `g` vanishes for `t ≤ 0`, then `smoothHeatResolvent lam g` vanishes for
`t ≤ 0`. -/
theorem smoothHeatResolvent_eq_zero_of_nonpos {N : ℕ} (lam : ℝ)
    {g : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} (hg : ∀ x s, s ≤ 0 → g (x, s) = 0)
    (x : EuclideanSpace ℝ (Fin N)) {t : ℝ} (ht : t ≤ 0) :
    smoothHeatResolvent lam g (x, t) = 0 := by
  rw [smoothHeatResolvent_apply]
  refine integral_eq_zero_of_ae (ae_of_all _ fun q => ?_)
  by_cases hq : 0 < q.2
  · have hneg : t - q.2 ≤ 0 := by linarith
    change heatResolventKernel lam q * g (x - q.1, t - q.2) = 0
    rw [hg _ _ hneg, mul_zero]
  · simp [heatResolventKernel_apply, hq]

/-- Spatial orthogonal equivariance of `smoothHeatResolvent`. -/
theorem smoothHeatResolvent_comp_isometry {N : ℕ} (lam : ℝ)
    (O : EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N))
    (g : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) (x : EuclideanSpace ℝ (Fin N)) (t : ℝ) :
    smoothHeatResolvent lam (fun z => g (O z.1, z.2)) (x, t) =
      smoothHeatResolvent lam g (O x, t) := by
  have hK : ∀ q : Euc N × ℝ, heatResolventKernel lam (O q.1, q.2) = heatResolventKernel lam q := by
    intro q
    simp only [heatResolventKernel_apply, heatKernel_apply, O.norm_map]
  have hmp : MeasurePreserving (fun q : Euc N × ℝ => (O q.1, q.2)) volume volume := by
    rw [Measure.volume_eq_prod]
    exact (O.measurePreserving).prod (MeasurePreserving.id volume)
  rw [smoothHeatResolvent_apply, smoothHeatResolvent_apply]
  let e : (Euc N × ℝ) ≃ᵐ (Euc N × ℝ) :=
    (O.toHomeomorph.toMeasurableEquiv).prodCongr (MeasurableEquiv.refl ℝ)
  have hmp' : MeasurePreserving e volume volume := hmp
  rw [← hmp'.integral_comp'
    (g := fun q : Euc N × ℝ => heatResolventKernel lam q * g ((O x, t) - q))]
  refine integral_congr_ae (ae_of_all _ fun q => ?_)
  change heatResolventKernel lam q * g (O (x - q.1), t - q.2) =
    heatResolventKernel lam (O q.1, q.2) * g (O x - O q.1, t - q.2)
  rw [hK, map_sub]

/-- Directional Fréchet derivative of `smoothHeatResolvent lam g`. -/
theorem fderiv_smoothHeatResolvent_apply {N : ℕ} {lam : ℝ} (hlam : 0 < lam)
    {g : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g)
    (z v : EuclideanSpace ℝ (Fin N) × ℝ) :
    fderiv ℝ (smoothHeatResolvent lam g) z v =
      smoothHeatResolvent lam (fun y => fderiv ℝ g y v) z :=
  hgc.fderiv_convolution_right_apply (ContinuousLinearMap.lsmul ℝ ℝ)
    (integrable_heatResolventKernel hlam).locallyIntegrable hg z v

/-- Second directional Fréchet derivative of `smoothHeatResolvent lam g`. -/
theorem fderiv_fderiv_smoothHeatResolvent_apply {N : ℕ} {lam : ℝ} (hlam : 0 < lam)
    {g : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} (hg : ContDiff ℝ 2 g) (hgc : HasCompactSupport g)
    (z v w : EuclideanSpace ℝ (Fin N) × ℝ) :
    fderiv ℝ (fun y => fderiv ℝ (smoothHeatResolvent lam g) y w) z v =
      smoothHeatResolvent lam (fun y => fderiv ℝ (fun y' => fderiv ℝ g y' w) y v) z :=
  hgc.fderiv_fderiv_convolution_right_apply (ContinuousLinearMap.lsmul ℝ ℝ)
    (integrable_heatResolventKernel hlam).locallyIntegrable hg z v w

/-- Spatial slice Fréchet derivative equals the space-time derivative in direction `(v, 0)`. -/
theorem fderiv_slice_eq {N : ℕ} {u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hu : Differentiable ℝ u) (x v : EuclideanSpace ℝ (Fin N)) (t : ℝ) :
    fderiv ℝ (fun y => u (y, t)) x v = fderiv ℝ u (x, t) (v, 0) := by
  have h1 : HasFDerivAt (fun y : Euc N => (y, t)) (ContinuousLinearMap.inl ℝ (Euc N) ℝ) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const t x)
  have h2 := (hu (x, t)).hasFDerivAt.comp x h1
  change fderiv ℝ (u ∘ fun y => (y, t)) x v = _
  rw [h2.fderiv]
  rfl

/-- Second spatial slice Fréchet derivative equals the iterated space-time derivative in directions
`(v, 0)` and `(w, 0)`. -/
theorem fderiv_fderiv_slice_eq {N : ℕ} {u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hu : ContDiff ℝ 2 u) (x v w : EuclideanSpace ℝ (Fin N)) (t : ℝ) :
    fderiv ℝ (fun y => fderiv ℝ (fun y' => u (y', t)) y w) x v =
      fderiv ℝ (fun z => fderiv ℝ u z (w, 0)) (x, t) (v, 0) := by
  have hdiff : Differentiable ℝ u := hu.differentiable (by norm_num)
  have hfun : (fun y => fderiv ℝ (fun y' => u (y', t)) y w) =
      fun y => fderiv ℝ u (y, t) (w, 0) := by
    ext y; exact fderiv_slice_eq hdiff y w t
  rw [hfun]
  have hdiff1 : Differentiable ℝ (fun z => fderiv ℝ u z (w, 0)) :=
    ((hu.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).differentiable one_ne_zero
  exact fderiv_slice_eq hdiff1 x v t

/-- Time derivative of a differentiable space-time function equals its Fréchet derivative along
`(0, 1)`. -/
theorem deriv_time_eq {N : ℕ} {u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hu : Differentiable ℝ u) (x : EuclideanSpace ℝ (Fin N)) (t : ℝ) :
    deriv (fun s => u (x, s)) t = fderiv ℝ u (x, t) (0, 1) := by
  have h1 : HasDerivAt (fun s : ℝ => (x, s)) (0, (1 : ℝ)) t :=
    (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
  exact ((hu (x, t)).hasFDerivAt.comp_hasDerivAt t h1).deriv

/-- Spatial slice Laplacian equals the sum over the standard orthonormal basis of second directional
derivatives. -/
theorem laplacian_slice_eq_sum {N : ℕ} {u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hu : ContDiff ℝ 2 u) (x : EuclideanSpace ℝ (Fin N)) (t : ℝ) :
    Δ (fun y => u (y, t)) x =
      ∑ i : Fin N, fderiv ℝ (fun z => fderiv ℝ u z (EuclideanSpace.single i 1, 0)) (x, t)
        (EuclideanSpace.single i 1, 0) := by
  have hslice : ContDiff ℝ 2 (fun y : Euc N => u (y, t)) :=
    hu.comp (contDiff_id.prodMk contDiff_const)
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin N) ℝ)
    ((hslice.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hb : (EuclideanSpace.basisFun (Fin N) ℝ i : Euc N) = EuclideanSpace.single i 1 := by
    simp [EuclideanSpace.basisFun_apply]
  rw [hb]
  exact fderiv_fderiv_slice_eq hu x (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) t

/-- Norm of `iteratedFDeriv ℝ 1 f x` is bounded by the sum of absolute directional derivatives along
the standard orthonormal basis. -/
theorem norm_iteratedFDeriv_one_le_sum {N : ℕ} (f : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    ‖iteratedFDeriv ℝ 1 f x‖ ≤ ∑ i : Fin N, ‖fderiv ℝ f x (EuclideanSpace.single i 1)‖ := by
  rw [norm_iteratedFDeriv_one]
  refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    fun v => ?_
  have hv : v = ∑ i : Fin N, v.ofLp i • EuclideanSpace.single i (1 : ℝ) := by
    have h := ((EuclideanSpace.basisFun (Fin N) ℝ).sum_repr' v).symm
    simpa [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left] using h
  conv_lhs => rw [hv]
  rw [map_sum]
  calc ‖∑ i : Fin N, fderiv ℝ f x (v.ofLp i • EuclideanSpace.single i 1)‖
      ≤ ∑ i : Fin N, ‖fderiv ℝ f x (v.ofLp i • EuclideanSpace.single i 1)‖ := norm_sum_le _ _
    _ = ∑ i : Fin N, ‖v.ofLp i‖ * ‖fderiv ℝ f x (EuclideanSpace.single i 1)‖ := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, norm_smul]
    _ ≤ ∑ i : Fin N, ‖v‖ * ‖fderiv ℝ f x (EuclideanSpace.single i 1)‖ := by
        refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        exact PiLp.norm_apply_le v i
    _ = (∑ i : Fin N, ‖fderiv ℝ f x (EuclideanSpace.single i 1)‖) * ‖v‖ := by
        rw [← Finset.mul_sum, mul_comm]

/-- For a `C²` function, `iteratedFDeriv ℝ 2 f x ![v, w]` equals the iterated directional
derivative `fderiv (fun y => fderiv f y w) x v`. -/
theorem lsu_iterFDeriv2_eq_fderiv_fderiv {N : ℕ} {f : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf : ContDiff ℝ 2 f) (x v w : EuclideanSpace ℝ (Fin N)) :
    iteratedFDeriv ℝ 2 f x ![v, w] = fderiv ℝ (fun y => fderiv ℝ f y w) x v := by
  rw [iteratedFDeriv_two_apply]
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x
  have hcomp := (ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp x hd.hasFDerivAt
  change fderiv ℝ (fderiv ℝ f) x v w =
    fderiv ℝ ((ContinuousLinearMap.apply ℝ ℝ w) ∘ fderiv ℝ f) x v
  rw [hcomp.fderiv]
  rfl

/-- Norm of `iteratedFDeriv ℝ 2 f x` is bounded by the double sum of absolute second directional
derivatives along the standard orthonormal basis. -/
theorem norm_iteratedFDeriv_two_le_sum {N : ℕ} {f : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf : ContDiff ℝ 2 f) (x : EuclideanSpace ℝ (Fin N)) :
    ‖iteratedFDeriv ℝ 2 f x‖ ≤
      ∑ i : Fin N, ∑ j : Fin N,
        ‖fderiv ℝ (fun y => fderiv ℝ f y (EuclideanSpace.single j 1)) x
          (EuclideanSpace.single i 1)‖ := by
  refine ContinuousMultilinearMap.opNorm_le_bound
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) fun m => ?_
  have hm0 : m 0 = ∑ i : Fin N, (m 0).ofLp i • EuclideanSpace.single i (1 : ℝ) := by
    have h := ((EuclideanSpace.basisFun (Fin N) ℝ).sum_repr' (m 0)).symm
    simpa [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left] using h
  have hm1 : m 1 = ∑ j : Fin N, (m 1).ofLp j • EuclideanSpace.single j (1 : ℝ) := by
    have h := ((EuclideanSpace.basisFun (Fin N) ℝ).sum_repr' (m 1)).symm
    simpa [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left] using h
  have hprod : ∏ k : Fin 2, ‖m k‖ = ‖m 0‖ * ‖m 1‖ := Fin.prod_univ_two _
  rw [hprod, iteratedFDeriv_two_apply]
  conv_lhs => rw [hm0]
  rw [map_sum, FunLike.coe_sum, Finset.sum_apply]
  conv_lhs => arg 1; arg 2; ext i; rw [hm1]
  calc ‖∑ i : Fin N, fderiv ℝ (fderiv ℝ f) x ((m 0).ofLp i • EuclideanSpace.single i 1)
          (∑ j : Fin N, (m 1).ofLp j • EuclideanSpace.single j 1)‖
      ≤ ∑ i : Fin N, ‖fderiv ℝ (fderiv ℝ f) x ((m 0).ofLp i • EuclideanSpace.single i 1)
          (∑ j : Fin N, (m 1).ofLp j • EuclideanSpace.single j 1)‖ := norm_sum_le _ _
    _ ≤ ∑ i : Fin N, ∑ j : Fin N,
          ‖(m 0).ofLp i‖ * ‖(m 1).ofLp j‖ *
            ‖fderiv ℝ (fun y => fderiv ℝ f y (EuclideanSpace.single j 1)) x
              (EuclideanSpace.single i 1)‖ := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [map_smul, smul_apply, map_sum, Finset.smul_sum]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [map_smul, smul_comm, smul_smul, norm_smul, norm_mul]
        have heq := lsu_iterFDeriv2_eq_fderiv_fderiv hf x
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
        rw [iteratedFDeriv_two_apply] at heq
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at heq
        rw [heq, mul_comm ‖(m 1).ofLp j‖ ‖(m 0).ofLp i‖]
    _ ≤ ∑ i : Fin N, ∑ j : Fin N,
          ‖m 0‖ * ‖m 1‖ *
            ‖fderiv ℝ (fun y => fderiv ℝ f y (EuclideanSpace.single j 1)) x
              (EuclideanSpace.single i 1)‖ := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        exact mul_le_mul (PiLp.norm_apply_le (m 0) i) (PiLp.norm_apply_le (m 1) j)
          (norm_nonneg _) (norm_nonneg _)
    _ = (∑ i : Fin N, ∑ j : Fin N,
          ‖fderiv ℝ (fun y => fderiv ℝ f y (EuclideanSpace.single j 1)) x
            (EuclideanSpace.single i 1)‖) * (‖m 0‖ * ‖m 1‖) := by
        simp_rw [← Finset.mul_sum]; ring

end Basic

/-! ### Section 2: Spatial `Lᵖ` slice convolution and Bochner differentiability -/

section SliceConvolution

/-- Spatial `Lᵖ(ℝ^N)` slice curve of a continuous compactly supported function `g : ℝ^N × ℝ → ℝ`. -/
def sliceLp {N : ℕ} {p : ℝ≥0∞} {g : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hg : Continuous g) (hgc : HasCompactSupport g) (t : ℝ) :
    Lp ℝ p (volume : Measure (EuclideanSpace ℝ (Fin N))) :=
  (memLp_slice_of_hasCompactSupport (μ := volume) (p := p) hg hgc t).toLp (fun x => g (x, t))

theorem coeFn_sliceLp {N : ℕ} {p : ℝ≥0∞} {g : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hg : Continuous g) (hgc : HasCompactSupport g) (t : ℝ) :
    (sliceLp (p := p) hg hgc t : EuclideanSpace ℝ (Fin N) → ℝ) =ᵐ[volume] fun x => g (x, t) :=
  (memLp_slice_of_hasCompactSupport (μ := volume) (p := p) hg hgc t).coeFn_toLp

theorem continuous_sliceLp {N : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {g : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} (hg : Continuous g) (hgc : HasCompactSupport g) :
    Continuous (sliceLp (p := p) hg hgc) :=
  continuous_sliceLp_of_hasCompactSupport (μ := volume) (p := p) hg hgc

theorem hasCompactSupport_sliceLp {N : ℕ} {p : ℝ≥0∞}
    {g : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} (hg : Continuous g) (hgc : HasCompactSupport g) :
    HasCompactSupport (sliceLp (p := p) hg hgc) := by
  refine HasCompactSupport.of_support_subset_isCompact (hgc.image continuous_snd) fun t ht => ?_
  by_contra hnot
  refine Function.mem_support.1 ht (Lp.ext ((coeFn_sliceLp (p := p) hg hgc t).trans ?_))
  have hzero : (fun x : Euc N => g (x, t)) =ᵐ[volume] (0 : Euc N → ℝ) :=
    ae_of_all _ fun x => image_eq_zero_of_notMem_tsupport fun hmem => hnot ⟨(x, t), hmem, rfl⟩
  exact hzero.trans (Lp.coeFn_zero ℝ p volume).symm

theorem exists_norm_sliceLp_le {N : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {g : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} (hg : Continuous g) (hgc : HasCompactSupport g) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, ‖sliceLp (p := p) hg hgc t‖ ≤ M := by
  obtain ⟨M, hM⟩ := (continuous_sliceLp (p := p) hg hgc).bounded_above_of_compact_support
    (hasCompactSupport_sliceLp (p := p) hg hgc)
  exact ⟨max M 0, le_max_right _ _, fun t => (hM t).trans (le_max_left _ _)⟩

/-- Bochner spatial-slice convolution `t ↦ ∫ G_λ(q) • τ_{-q.1} (sliceLp g (t - q.2)) dq` in
`Lᵖ(ℝ^N)`. -/
def sliceConv {N : ℕ} (lam : ℝ) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {g : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} (hg : Continuous g) (hgc : HasCompactSupport g)
    (t : ℝ) : Lp ℝ p (volume : Measure (EuclideanSpace ℝ (Fin N))) :=
  ∫ q : EuclideanSpace ℝ (Fin N) × ℝ,
    heatResolventKernel lam q •
      (volume : Measure (EuclideanSpace ℝ (Fin N))).translateLp p (-q.1)
        (sliceLp (p := p) hg hgc (t - q.2))

private lemma continuous_translateLp_sliceLp {N : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ⊤)
    {g : Euc N × ℝ → ℝ} (hg : Continuous g) (hgc : HasCompactSupport g) (t : ℝ) :
    Continuous (fun q : Euc N × ℝ =>
      (volume : Measure (Euc N)).translateLp p (-q.1) (sliceLp (p := p) hg hgc (t - q.2))) := by
  rw [continuous_iff_continuousAt]
  intro q₀
  have h1 : Tendsto (fun q : Euc N × ℝ => -q.1) (𝓝 q₀) (𝓝 (-q₀.1)) :=
    continuous_fst.neg.continuousAt
  have h2 : Tendsto (fun q : Euc N × ℝ => sliceLp (p := p) hg hgc (t - q.2)) (𝓝 q₀)
      (𝓝 (sliceLp (p := p) hg hgc (t - q₀.2))) :=
    ((continuous_sliceLp hg hgc).comp (continuous_const.sub continuous_snd)).continuousAt
  have htr : Tendsto (fun q : Euc N × ℝ =>
      (volume : Measure (Euc N)).translateLp p (-q.1)
        (sliceLp (p := p) hg hgc (t - q₀.2))) (𝓝 q₀)
      (𝓝 ((volume : Measure (Euc N)).translateLp p (-q₀.1)
        (sliceLp (p := p) hg hgc (t - q₀.2)))) :=
    (Measure.continuous_translateLp (mu := volume) (p := p) hpt _).continuousAt.comp h1
  rw [ContinuousAt, Metric.tendsto_nhds]
  rw [Metric.tendsto_nhds] at h2 htr
  intro ε hε
  filter_upwards [h2 (ε / 2) (half_pos hε), htr (ε / 2) (half_pos hε)] with q hq2 hqtr
  calc dist ((volume : Measure (Euc N)).translateLp p (-q.1) (sliceLp hg hgc (t - q.2)))
          ((volume : Measure (Euc N)).translateLp p (-q₀.1) (sliceLp hg hgc (t - q₀.2)))
      ≤ dist ((volume : Measure (Euc N)).translateLp p (-q.1) (sliceLp hg hgc (t - q.2)))
          ((volume : Measure (Euc N)).translateLp p (-q.1) (sliceLp hg hgc (t - q₀.2))) +
        dist ((volume : Measure (Euc N)).translateLp p (-q.1) (sliceLp hg hgc (t - q₀.2)))
          ((volume : Measure (Euc N)).translateLp p (-q₀.1) (sliceLp hg hgc (t - q₀.2))) :=
        dist_triangle _ _ _
    _ = dist (sliceLp (p := p) hg hgc (t - q.2)) (sliceLp (p := p) hg hgc (t - q₀.2)) +
        dist ((volume : Measure (Euc N)).translateLp p (-q.1) (sliceLp hg hgc (t - q₀.2)))
          ((volume : Measure (Euc N)).translateLp p (-q₀.1) (sliceLp hg hgc (t - q₀.2))) := by
        rw [LinearIsometryEquiv.dist_map]
    _ < ε / 2 + ε / 2 := add_lt_add hq2 hqtr
    _ = ε := add_halves ε

theorem integrable_sliceConv_integrand {N : ℕ} {lam : ℝ} (hlam : 0 < lam)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ⊤)
    {g : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} (hg : Continuous g) (hgc : HasCompactSupport g)
    (t : ℝ) :
    Integrable (fun q : EuclideanSpace ℝ (Fin N) × ℝ =>
      heatResolventKernel lam q •
        (volume : Measure (EuclideanSpace ℝ (Fin N))).translateLp p (-q.1)
          (sliceLp (p := p) hg hgc (t - q.2))) volume := by
  obtain ⟨M, _, hM⟩ := exists_norm_sliceLp_le (p := p) hg hgc
  refine ((integrable_heatResolventKernel hlam).norm.mul_const M).mono'
    ((measurable_heatResolventKernel lam).aestronglyMeasurable.smul
      (continuous_translateLp_sliceLp hpt hg hgc t).aestronglyMeasurable)
    (ae_of_all _ fun q => ?_)
  rw [norm_smul, LinearIsometryEquiv.norm_map]
  exact mul_le_mul_of_nonneg_left (hM _) (norm_nonneg _)

/-- Continuity of the Bochner trajectory `t ↦ sliceConv lam hg hgc t` in `Lᵖ(ℝ^N)`. -/
theorem continuous_sliceConv {N : ℕ} {lam : ℝ} (hlam : 0 < lam)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ⊤)
    {g : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} (hg : Continuous g) (hgc : HasCompactSupport g) :
    Continuous (sliceConv lam (p := p) hg hgc) := by
  obtain ⟨M, _, hM⟩ := exists_norm_sliceLp_le (p := p) hg hgc
  refine continuous_of_dominated
    (bound := fun q : Euc N × ℝ => ‖heatResolventKernel lam q‖ * M)
    (fun t => (measurable_heatResolventKernel lam).aestronglyMeasurable.smul
      (continuous_translateLp_sliceLp hpt hg hgc t).aestronglyMeasurable)
    (fun t => ae_of_all _ fun q => by
      rw [norm_smul, LinearIsometryEquiv.norm_map]
      exact mul_le_mul_of_nonneg_left (hM _) (norm_nonneg _))
    ((integrable_heatResolventKernel hlam).norm.mul_const M)
    (ae_of_all _ fun q => ?_)
  exact (continuous_const : Continuous (fun _ : ℝ => heatResolventKernel lam q)).smul
    (((volume : Measure (Euc N)).translateLp p (-q.1)).continuous.comp
      ((continuous_sliceLp hg hgc).comp (continuous_id.sub continuous_const)))

/-- Causality of `sliceConv`: if `g` vanishes on `{t ≤ 0}`, then `sliceConv t = 0` for `t ≤ 0`. -/
theorem sliceConv_eq_zero_of_nonpos {N : ℕ} (lam : ℝ) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {g : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} (hg : Continuous g) (hgc : HasCompactSupport g)
    (h0 : ∀ x s, s ≤ 0 → g (x, s) = 0) {t : ℝ} (ht : t ≤ 0) :
    sliceConv lam (p := p) hg hgc t = 0 := by
  unfold sliceConv
  refine integral_eq_zero_of_ae (ae_of_all _ fun q => ?_)
  dsimp only [Pi.zero_apply]
  by_cases hq : 0 < q.2
  · have hneg : t - q.2 ≤ 0 := by linarith
    have hs0 : sliceLp (p := p) hg hgc (t - q.2) = 0 := by
      refine Lp.ext ((coeFn_sliceLp hg hgc (t - q.2)).trans ?_)
      have hzero : (fun x : Euc N => g (x, t - q.2)) =ᵐ[volume] (0 : Euc N → ℝ) :=
        ae_of_all _ fun x => h0 x _ hneg
      exact hzero.trans (Lp.coeFn_zero ℝ p volume).symm
    rw [hs0, map_zero, smul_zero]
  · simp [heatResolventKernel_apply, hq]

/-- For EVERY time `t`, `sliceConv lam hg hgc t` is represented a.e. in space by
`x ↦ smoothHeatResolvent lam g (x, t)`. -/
theorem coeFn_sliceConv {N : ℕ} {lam : ℝ} (hlam : 0 < lam)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ⊤)
    {g : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} (hg : Continuous g) (hgc : HasCompactSupport g)
    (t : ℝ) :
    (sliceConv lam (p := p) hg hgc t : EuclideanSpace ℝ (Fin N) → ℝ) =ᵐ[volume]
      fun x => smoothHeatResolvent lam g (x, t) := by
  obtain ⟨B, hB⟩ := hg.bounded_above_of_compact_support hgc
  have hprod : ∀ {s : Set (Euc N)}, volume s < ⊤ →
      Integrable (Function.uncurry fun (x : Euc N) (q : Euc N × ℝ) =>
        heatResolventKernel lam q * g (x - q.1, t - q.2))
        ((volume.restrict s).prod (volume : Measure (Euc N × ℝ))) := by
    intro s hs
    have _ : IsFiniteMeasure (volume.restrict s) := isFiniteMeasure_restrict.2 hs.ne
    have hmeas : AEStronglyMeasurable
        (Function.uncurry fun (x : Euc N) (q : Euc N × ℝ) =>
          heatResolventKernel lam q * g (x - q.1, t - q.2))
        ((volume.restrict s).prod (volume : Measure (Euc N × ℝ))) := by
      have hm1 : AEStronglyMeasurable
          (fun z : Euc N × (Euc N × ℝ) => heatResolventKernel lam z.2)
          ((volume.restrict s).prod volume) :=
        ((measurable_heatResolventKernel lam).comp measurable_snd).aestronglyMeasurable
      have hm2 : Continuous (fun z : Euc N × (Euc N × ℝ) => g (z.1 - z.2.1, t - z.2.2)) :=
        hg.comp ((continuous_fst.sub (continuous_fst.comp continuous_snd)).prodMk
          (continuous_const.sub (continuous_snd.comp continuous_snd)))
      exact hm1.mul hm2.aestronglyMeasurable
    have hdom : Integrable (fun z : Euc N × (Euc N × ℝ) => ‖heatResolventKernel lam z.2‖ * B)
        ((volume.restrict s).prod volume) :=
      ((integrable_const (1 : ℝ)).mul_prod
        ((integrable_heatResolventKernel hlam).norm.mul_const B)).congr
        (ae_of_all _ fun _ => one_mul _)
    exact hdom.mono' hmeas (ae_of_all _ fun ⟨x, q⟩ => by
      simp only [Function.uncurry_apply_pair, norm_mul]
      exact mul_le_mul_of_nonneg_left (hB _) (norm_nonneg _))
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
    (fun s _ hs => ?_) (fun s _ hs => ?_) (fun s _ hs => ?_)
  · have _ : IsFiniteMeasure (volume.restrict s) := isFiniteMeasure_restrict.2 hs.ne
    exact ((Lp.memLp _).restrict s).integrable Fact.out
  · have h := (hprod hs).integral_prod_left
    simp only [Function.uncurry_apply_pair] at h
    exact h.congr (ae_of_all _ fun x => by dsimp only; rw [smoothHeatResolvent_apply]; rfl)
  · set S := Set.setIntegralLp (𝕜 := ℝ) (F := ℝ) (p := p) (μ := (volume : Measure (Euc N))) s hs
    calc ∫ x in s, (sliceConv lam (p := p) hg hgc t : Euc N → ℝ) x
        = S (sliceConv lam (p := p) hg hgc t) := (Set.setIntegralLp_apply s hs _).symm
      _ = ∫ q : Euc N × ℝ, heatResolventKernel lam q * ∫ x in s, g (x - q.1, t - q.2) := by
          rw [sliceConv, ← S.integral_comp_comm (integrable_sliceConv_integrand hlam hpt hg hgc t)]
          refine integral_congr_ae (ae_of_all _ fun q => ?_)
          dsimp only
          rw [map_smul, smul_eq_mul, Set.setIntegralLp_apply]
          congr 1
          refine integral_congr_ae (ae_restrict_of_ae ?_)
          filter_upwards [(memLp_slice_of_hasCompactSupport (μ := volume) (p := p) hg hgc
            (t - q.2)).coeFn_translateLp_toLp (-q.1)] with x hx
          rw [sliceLp, hx, ← sub_eq_add_neg]
      _ = ∫ q : Euc N × ℝ, ∫ x in s, heatResolventKernel lam q * g (x - q.1, t - q.2) := by
          simp only [integral_const_mul]
      _ = ∫ x in s, smoothHeatResolvent lam g (x, t) := by
          rw [← integral_integral_swap (hprod hs)]
          refine integral_congr_ae (ae_of_all _ fun x => ?_)
          dsimp only
          rw [smoothHeatResolvent_apply]; rfl

private lemma hasDerivAt_sliceLp {N : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ⊤)
    {g : Euc N × ℝ → ℝ} (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g) (s : ℝ) :
    HasDerivAt (sliceLp (p := p) hg.continuous hgc)
      (sliceLp (p := p)
        ((hg.continuous_fderiv one_ne_zero).clm_apply continuous_const)
        (HasCompactSupport.comp_left (hgc.fderiv (𝕜 := ℝ)) (by simp)
          (g := fun L : (Euc N × ℝ) →L[ℝ] ℝ => L (0, 1))) s) s := by
  let gt : Euc N × ℝ → ℝ := fun z => fderiv ℝ g z (0, 1)
  have hgt_cont : Continuous gt := (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hgt_supp : HasCompactSupport gt :=
    HasCompactSupport.comp_left (hgc.fderiv (𝕜 := ℝ)) (by simp)
      (g := fun L : (Euc N × ℝ) →L[ℝ] ℝ => L (0, 1))
  have hgt_unif : UniformContinuous gt := hgt_supp.uniformContinuous_of_continuous hgt_cont
  set K : Set (Euc N) := Prod.fst '' tsupport g
  have hK : IsCompact K := hgc.image continuous_fst
  have hK_lt : (volume : Measure (Euc N)) K < ⊤ := hK.measure_lt_top
  have hK_meas : MeasurableSet K := hK.isClosed.measurableSet
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hpt
  set M : ℝ := ((volume : Measure (Euc N)) K).toReal ^ p.toReal⁻¹ + 1
  have hM_pos : 0 < M := by positivity
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ, hδ, hδ_unif⟩ := Metric.uniformContinuous_iff.1 hgt_unif (ε / M) (div_pos hε hM_pos)
  filter_upwards [Metric.ball_mem_nhds s hδ] with t ht
  rw [Metric.mem_ball, Real.dist_eq] at ht
  have hdiff_pt : ∀ x : Euc N,
      ‖g (x, t) - g (x, s) - (t - s) * gt (x, s)‖ ≤ (ε / M) * ‖t - s‖ := by
    intro x
    have hderiv : ∀ r : ℝ, HasDerivAt (fun τ => g (x, τ) - τ * gt (x, s))
        (gt (x, r) - gt (x, s)) r := fun r => by
      have hd1 : HasDerivAt (fun τ => g (x, τ)) (gt (x, r)) r :=
        ((hg.differentiable one_ne_zero (x, r)).hasFDerivAt.comp_hasDerivAt r
          ((hasDerivAt_const r x).prodMk (hasDerivAt_id r)))
      have hd2 : HasDerivAt (fun τ => τ * gt (x, s)) (gt (x, s)) r := by
        simpa using (hasDerivAt_id r).mul_const (gt (x, s))
      exact hd1.sub hd2
    have hbd : ∀ r ∈ uIcc s t, ‖gt (x, r) - gt (x, s)‖ ≤ ε / M := fun r hr => by
      have hrs : |r - s| < δ := by
        have hle : |r - s| ≤ |t - s| := by
          rcases le_total s t with hst | hts
          · rw [Set.uIcc_of_le hst] at hr
            rw [abs_of_nonneg (sub_nonneg.2 hr.1), abs_of_nonneg (sub_nonneg.2 hst)]
            linarith [hr.2]
          · rw [Set.uIcc_of_ge hts] at hr
            rw [abs_of_nonpos (sub_nonpos.2 hr.2), abs_of_nonpos (sub_nonpos.2 hts)]
            linarith [hr.1]
        exact hle.trans_lt ht
      have hdist : dist (x, r) (x, s) < δ := by
        rw [Prod.dist_eq, dist_self, Real.dist_eq]
        exact max_lt hδ hrs
      exact (Real.dist_eq _ _ ▸ hδ_unif hdist).le
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun τ => g (x, τ) - τ * gt (x, s)) (f' := fun r => gt (x, r) - gt (x, s))
      (s := uIcc s t) (C := ε / M)
      (fun r _ => (hderiv r).hasDerivWithinAt) hbd (convex_uIcc s t)
      Set.left_mem_uIcc Set.right_mem_uIcc
    have halg : (g (x, t) - t * gt (x, s)) - (g (x, s) - s * gt (x, s)) =
        g (x, t) - g (x, s) - (t - s) * gt (x, s) := by ring
    rwa [halg] at hmvt
  have hvanish : ∀ x : Euc N, x ∉ K → g (x, t) - g (x, s) - (t - s) * gt (x, s) = 0 := by
    intro x hx
    have h1 : g (x, t) = 0 := image_eq_zero_of_notMem_tsupport fun h => hx ⟨(x, t), h, rfl⟩
    have h2 : g (x, s) = 0 := image_eq_zero_of_notMem_tsupport fun h => hx ⟨(x, s), h, rfl⟩
    have h3 : gt (x, s) = 0 := by
      have hsub : tsupport ((fun L : (Euc N × ℝ) →L[ℝ] ℝ => L (0, 1)) ∘ fderiv ℝ g) ⊆
          tsupport g :=
        (tsupport_comp_subset (by simp : (0 : (Euc N × ℝ) →L[ℝ] ℝ) (0, 1) = 0) _).trans
          (tsupport_fderiv_subset ℝ)
      exact image_eq_zero_of_notMem_tsupport fun h => hx ⟨(x, s), hsub h, rfl⟩
    simp [h1, h2, h3]
  have hae : ((sliceLp (p := p) hg.continuous hgc t - sliceLp (p := p) hg.continuous hgc s -
      (t - s) • sliceLp (p := p) hgt_cont hgt_supp s : Lp ℝ p volume) : Euc N → ℝ) =ᵐ[volume]
      fun x => g (x, t) - g (x, s) - (t - s) * gt (x, s) := by
    filter_upwards [Lp.coeFn_sub
        (sliceLp (p := p) hg.continuous hgc t - sliceLp (p := p) hg.continuous hgc s)
        ((t - s) • sliceLp (p := p) hgt_cont hgt_supp s),
      Lp.coeFn_sub (sliceLp (p := p) hg.continuous hgc t) (sliceLp (p := p) hg.continuous hgc s),
      Lp.coeFn_smul (t - s) (sliceLp (p := p) hgt_cont hgt_supp s),
      coeFn_sliceLp (p := p) hg.continuous hgc t, coeFn_sliceLp (p := p) hg.continuous hgc s,
      coeFn_sliceLp (p := p) hgt_cont hgt_supp s] with x h1 h2 h3 h4 h5 h6
    rw [h1, Pi.sub_apply, h2, Pi.sub_apply, h3, Pi.smul_apply, smul_eq_mul, h4, h5, h6]
  have hnorm_le : ‖sliceLp (p := p) hg.continuous hgc t - sliceLp (p := p) hg.continuous hgc s -
      (t - s) • sliceLp (p := p) hgt_cont hgt_supp s‖ ≤
      ((ε / M) * ‖t - s‖) * ((volume : Measure (Euc N)) K).toReal ^ p.toReal⁻¹ := by
    rw [Lp.norm_def, eLpNorm_congr_ae hae]
    have hmeas_diff : AEStronglyMeasurable
        (fun x : Euc N => g (x, t) - g (x, s) - (t - s) * gt (x, s)) volume :=
      ((hg.continuous.comp (continuous_id.prodMk continuous_const)).sub
        (hg.continuous.comp (continuous_id.prodMk continuous_const))).sub
        (continuous_const.mul (hgt_cont.comp (continuous_id.prodMk continuous_const)))
        |>.aestronglyMeasurable
    have hle : eLpNorm (fun x => g (x, t) - g (x, s) - (t - s) * gt (x, s)) p volume ≤
        eLpNorm (K.indicator (fun _ => (ε / M) * ‖t - s‖)) p volume := by
      refine eLpNorm_mono hmeas_diff fun x => ?_
      by_cases hx : x ∈ K
      · simp only [Set.indicator_of_mem hx,
          Real.norm_of_nonneg (by positivity : 0 ≤ (ε / M) * ‖t - s‖)]
        exact hdiff_pt x
      · simp [Set.indicator_of_notMem hx, hvanish x hx]
    have hind : eLpNorm (K.indicator (fun _ : Euc N => (ε / M) * ‖t - s‖)) p volume =
        ENNReal.ofReal ((ε / M) * ‖t - s‖) * (volume K) ^ p.toReal⁻¹ := by
      rw [eLpNorm_indicator_const hK_meas.nullMeasurableSet hp0 hpt,
        Real.eNorm_eq_ofReal (by positivity), one_div]
    have hfin : ENNReal.ofReal ((ε / M) * ‖t - s‖) * (volume K) ^ p.toReal⁻¹ ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.rpow_ne_top_of_nonneg (by positivity) hK_lt.ne)
    calc (eLpNorm (fun x => g (x, t) - g (x, s) - (t - s) * gt (x, s)) p volume).toReal
        ≤ (ENNReal.ofReal ((ε / M) * ‖t - s‖) * (volume K) ^ p.toReal⁻¹).toReal :=
          ENNReal.toReal_mono hfin (hind ▸ hle)
      _ = ((ε / M) * ‖t - s‖) * ((volume : Measure (Euc N)) K).toReal ^ p.toReal⁻¹ := by
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_rpow]
  calc ‖sliceLp (p := p) hg.continuous hgc t - sliceLp (p := p) hg.continuous hgc s -
          (t - s) • sliceLp (p := p) hgt_cont hgt_supp s‖
      ≤ ((ε / M) * ‖t - s‖) * ((volume : Measure (Euc N)) K).toReal ^ p.toReal⁻¹ := hnorm_le
    _ = ε * (((volume : Measure (Euc N)) K).toReal ^ p.toReal⁻¹ / M) * ‖t - s‖ := by ring
    _ ≤ ε * 1 * ‖t - s‖ := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hε.le) (norm_nonneg _)
        exact (div_le_one hM_pos).2 (by linarith)
    _ = ε * ‖t - s‖ := by ring

/-- `C¹` time differentiability of `sliceConv` in `Lᵖ(ℝ^N)` for compactly supported `C¹` data. -/
theorem hasDerivAt_sliceConv {N : ℕ} {lam : ℝ} (hlam : 0 < lam)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ⊤)
    {g : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g)
    (t : ℝ) :
    HasDerivAt (sliceConv lam (p := p) hg.continuous hgc)
      (sliceConv lam (p := p)
        ((hg.continuous_fderiv one_ne_zero).clm_apply continuous_const)
        (HasCompactSupport.comp_left (hgc.fderiv (𝕜 := ℝ)) (by simp)
          (g := fun L : (EuclideanSpace ℝ (Fin N) × ℝ) →L[ℝ] ℝ => L (0, 1))) t) t := by
  let gt : Euc N × ℝ → ℝ := fun z => fderiv ℝ g z (0, 1)
  have hgt_cont : Continuous gt := (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hgt_supp : HasCompactSupport gt :=
    HasCompactSupport.comp_left (hgc.fderiv (𝕜 := ℝ)) (by simp)
      (g := fun L : (Euc N × ℝ) →L[ℝ] ℝ => L (0, 1))
  obtain ⟨M, _, hM⟩ := exists_norm_sliceLp_le (p := p) hgt_cont hgt_supp
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Set.univ) Filter.univ_mem
    (F := fun s (q : Euc N × ℝ) =>
      heatResolventKernel lam q •
        (volume : Measure (Euc N)).translateLp p (-q.1)
          (sliceLp (p := p) hg.continuous hgc (s - q.2)))
    (F' := fun s (q : Euc N × ℝ) =>
      heatResolventKernel lam q •
        (volume : Measure (Euc N)).translateLp p (-q.1)
          (sliceLp (p := p) hgt_cont hgt_supp (s - q.2)))
    (bound := fun q => ‖heatResolventKernel lam q‖ * M)
    (Filter.Eventually.of_forall fun s =>
      (integrable_sliceConv_integrand hlam hpt hg.continuous hgc s).aestronglyMeasurable)
    (integrable_sliceConv_integrand hlam hpt hg.continuous hgc t)
    (integrable_sliceConv_integrand hlam hpt hgt_cont hgt_supp t).aestronglyMeasurable
    (ae_of_all _ fun q s _ => by
      rw [norm_smul, LinearIsometryEquiv.norm_map]
      exact mul_le_mul_of_nonneg_left (hM _) (norm_nonneg _))
    ((integrable_heatResolventKernel hlam).norm.mul_const M)
    (ae_of_all _ fun q s _ => by
      have hd1 : HasDerivAt (fun τ : ℝ => τ - q.2) 1 s := by
        simpa using (hasDerivAt_id s).sub_const q.2
      have hd2 := (hasDerivAt_sliceLp (p := p) hpt hg hgc (s - q.2)).scomp s hd1
      rw [one_smul] at hd2
      have hd3 := (((volume : Measure (Euc N)).translateLp p (-q.1)
        ).toContinuousLinearEquiv.toContinuousLinearMap).hasFDerivAt.comp_hasDerivAt s hd2
      simpa only [Pi.smul_def, Function.comp_apply,
        LinearIsometryEquiv.coe_toContinuousLinearEquiv, ContinuousLinearEquiv.coe_coe] using
        hd3.const_smul (heatResolventKernel lam q))).2

end SliceConvolution

end TauCeti.PDE
