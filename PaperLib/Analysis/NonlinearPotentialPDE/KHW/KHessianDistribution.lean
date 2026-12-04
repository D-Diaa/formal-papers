/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.KHW.KhessWolffSubharm

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Distributional Ellipticity for Viscosity $k$-Subharmonic Functions

This module proves that every viscosity $k$-subharmonic function $w \in \Phi^k(\Omega)$
($w
ot\equiv -\infty$) on a connected open set $\Omega \subseteq \mathbb{R}^N$ ($1 \le k \le N$)
satisfies the distributional linearized $k$-Hessian inequality:

1. **Distributional $\Delta \ge 0$ for viscosity $\Delta$-subharmonic functions**: using
   second-order Taylor remainder via 1D FTC and ball symmetry, every $f
ot\equiv -\infty$
   satisfying `IsViscSubharmonicOn U f` satisfies
   $\int_U (f(x)).\mathrm{toReal}\,(\Delta \varphi)(x)\,dx \ge 0$ for every nonnegative
   $\varphi \in C^2_c(U)$.
2. **Positive-definite square roots and distributional $L_B \ge 0$**: for every $B \in \Gamma_k$,
   the Newton tensor $T_{k-1}(B)$ admits a symmetric invertible square root $R$ with
   $R^2 = T_{k-1}(B)$. Pulling back $w \in \Phi^k(\Omega)$ by $L_R$ produces a viscosity
   $\Delta$-subharmonic function, whence
   $\int_\Omega (w(x)).\mathrm{toReal}\,\mathrm{tr}(T_{k-1}(B) D^2\varphi(x))\,dx \ge 0$
   for all nonnegative $\varphi \in C^2_c(\Omega)$.

## Main declarations

* `TauCeti.PDE.integral_mul_laplacian_nonneg_of_isViscSubharmonicOn`
* `TauCeti.PDE.exists_hermitian_sq_eq_of_posDef`
* `TauCeti.PDE.kwMatCLM`, `TauCeti.PDE.matCLE`, `TauCeti.PDE.hessianMatrix_comp_matCLM`
* `TauCeti.PDE.phiKSubharmonic_locallyIntegrableOn`
* `TauCeti.PDE.integral_mul_trace_newtonTensor_hessian_nonneg`
-/

public section

noncomputable section

open Filter Laplacian MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Matrix Pointwise RealInnerProductSpace

namespace TauCeti.PDE

/-! ### 1. Second-Moment Symmetry on Balls and Distributional $\Delta \ge 0$ -/

section DistributionalLaplacian

variable {N : ℕ}

lemma continuous_hessianMatrix_of_contDiff {φ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hφ : ContDiff ℝ 2 φ) : Continuous (euclidHessian φ) := by
  refine continuous_matrix fun i j ↦ ?_
  have h1 : (fun x ↦ euclidHessian φ x i j) =
      fun x ↦ fderiv ℝ (fderiv ℝ φ) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) :=
    funext fun x ↦ hessianMatrix_apply_eq_fderiv_fderiv hφ.contDiffAt i j
  rw [h1]
  have hfd2_cont : Continuous (fderiv ℝ (fderiv ℝ φ)) :=
    (hφ.fderiv_right (by norm_num)).continuous_fderiv one_ne_zero
  exact (hfd2_cont.clm_apply continuous_const).clm_apply continuous_const

lemma lpv_hessMat_zero_notMem_tsupp {φ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hφ : ContDiff ℝ 2 φ) {x : EuclideanSpace ℝ (Fin N)} (hx : x ∉ tsupport φ) :
    euclidHessian φ x = 0 := by
  have hzero : φ =ᶠ[𝓝 x] (fun _ ↦ (0 : ℝ)) :=
    Filter.mem_of_superset ((isClosed_tsupport φ).isOpen_compl.mem_nhds hx)
      fun y hy ↦ image_eq_zero_of_notMem_tsupport hy
  have hfd0 : fderiv ℝ φ =ᶠ[𝓝 x] (fun _ ↦ (0 : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ)) := by
    filter_upwards [hzero.eventuallyEq_nhds] with y hy
    rw [hy.fderiv_eq, fderiv_const_apply]
  ext i j
  rw [hessianMatrix_apply_eq_fderiv_fderiv hφ.contDiffAt i j, hfd0.fderiv_eq, fderiv_const_apply]
  simp

private def coordFlipIso (i : Fin N) :
    EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N) :=
  { toFun := fun z ↦ WithLp.toLp 2 fun m ↦ if m = i then -z.ofLp m else z.ofLp m
    map_add' := fun u v ↦ by
      ext m; by_cases hm : m = i
      · simp [hm]; ring
      · simp [hm]
    map_smul' := fun r u ↦ by
      ext m; by_cases hm : m = i <;> simp [hm]
    invFun := fun z ↦ WithLp.toLp 2 fun m ↦ if m = i then -z.ofLp m else z.ofLp m
    left_inv := fun z ↦ by ext m; by_cases hm : m = i <;> simp [hm]
    right_inv := fun z ↦ by ext m; by_cases hm : m = i <;> simp [hm]
    norm_map' := fun z ↦ by
      simp only [EuclideanSpace.norm_eq]
      congr 1; refine Finset.sum_congr rfl fun m _ ↦ ?_
      by_cases hm : m = i <;> simp [hm] }

private def coordSwapIso (i j : Fin N) :
    EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N) :=
  { toFun := fun z ↦ WithLp.toLp 2 fun m ↦ z.ofLp (Equiv.swap i j m)
    map_add' := fun u v ↦ by ext m; simp
    map_smul' := fun r u ↦ by ext m; simp
    invFun := fun z ↦ WithLp.toLp 2 fun m ↦ z.ofLp (Equiv.swap i j m)
    left_inv := fun z ↦ by ext m; simp
    right_inv := fun z ↦ by ext m; simp
    norm_map' := fun z ↦ by
      simp only [EuclideanSpace.norm_eq]
      congr 1
      exact Equiv.sum_comp (Equiv.swap i j) fun m ↦ ‖z.ofLp m‖ ^ 2 }

private lemma integral_ball_coord_mul_eq_zero {h : ℝ} {i j : Fin N} (hij : i ≠ j) :
    ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) h, z.ofLp i * z.ofLp j = 0 := by
  let e := coordFlipIso i
  have hmp : MeasurePreserving e volume volume := e.measurePreserving
  have hEq : ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) h, z.ofLp i * z.ofLp j =
      ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) h,
        (e z).ofLp i * (e z).ofLp j := by
    rw [← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball]
    have hcomp := hmp.integral_comp e.toHomeomorph.measurableEmbedding
      ((Metric.ball (0 : EuclideanSpace ℝ (Fin N)) h).indicator
        fun z ↦ z.ofLp i * z.ofLp j)
    rw [← hcomp]
    congr 1; ext z
    by_cases hz : z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) h
    · have hz' : e z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) h := by
        simpa [Metric.mem_ball, dist_eq_norm] using hz
      simp [hz, hz']
    · have hz' : e z ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) h := by
        simpa [Metric.mem_ball, dist_eq_norm] using hz
      simp [hz, hz']
  have hneg : ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) h,
      (e z).ofLp i * (e z).ofLp j =
      -(∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) h, z.ofLp i * z.ofLp j) := by
    rw [← integral_neg]
    refine setIntegral_congr_fun measurableSet_ball fun z _ ↦ ?_
    simp [e, coordFlipIso, hij.symm]
  linarith

private lemma integral_ball_coord_sq_eq {h : ℝ} (i j : Fin N) :
    ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) h, (z.ofLp i) ^ 2 =
      ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) h, (z.ofLp j) ^ 2 := by
  let e := coordSwapIso i j
  have hmp : MeasurePreserving e volume volume := e.measurePreserving
  rw [← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball]
  have hcomp := hmp.integral_comp e.toHomeomorph.measurableEmbedding
    ((Metric.ball (0 : EuclideanSpace ℝ (Fin N)) h).indicator fun z ↦ (z.ofLp i) ^ 2)
  rw [← hcomp]
  congr 1; ext z
  by_cases hz : z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) h
  · have hz' : e z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) h := by
      simpa [Metric.mem_ball, dist_eq_norm] using hz
    rw [Set.indicator_of_mem hz', Set.indicator_of_mem hz]
    simp [e, coordSwapIso]
  · have hz' : e z ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) h := by
      simpa [Metric.mem_ball, dist_eq_norm] using hz
    simp [hz, hz']

private lemma integral_ball_norm_sq_pos (hN : 1 ≤ N) {h : ℝ} (hh : 0 < h) :
    0 < ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) h, ‖z‖ ^ 2 := by
  let i₀ : Fin N := ⟨0, by omega⟩
  let c : EuclideanSpace ℝ (Fin N) := (h / 2) • EuclideanSpace.single i₀ (1 : ℝ)
  have hc_norm : ‖c‖ = h / 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (half_pos hh),
      (EuclideanSpace.orthonormal_single (𝕜 := ℝ)).1 i₀, mul_one]
  have hsub : Metric.ball c (h / 4) ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) h := by
    intro z hz
    rw [Metric.mem_ball, dist_zero_right]
    have h1 : ‖z - c‖ < h / 4 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
    have h2 : ‖z‖ ≤ ‖z - c‖ + ‖c‖ := by simpa using norm_add_le (z - c) c
    linarith
  have hge : ∀ z ∈ Metric.ball c (h / 4), (h / 4) ^ 2 ≤ ‖z‖ ^ 2 := by
    intro z hz
    have h1 : ‖z - c‖ < h / 4 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
    have h2 : ‖c‖ ≤ ‖z‖ + ‖z - c‖ := by
      simpa [norm_sub_rev] using norm_add_le z (c - z)
    have h3 : h / 4 ≤ ‖z‖ := by linarith
    nlinarith
  have hint_big : IntegrableOn (fun z : EuclideanSpace ℝ (Fin N) ↦ ‖z‖ ^ 2)
      (Metric.ball 0 h) volume :=
    ((continuous_norm.pow 2).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 h)).mono_set Metric.ball_subset_closedBall
  have hpos_vol : 0 < volume.real (Metric.ball c (h / 4)) := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (Metric.measure_ball_pos volume c (by linarith)).ne'
      measure_ball_lt_top.ne
  calc (0 : ℝ) < volume.real (Metric.ball c (h / 4)) * (h / 4) ^ 2 := by positivity
    _ = ∫ _ in Metric.ball c (h / 4), (h / 4) ^ 2 := by rw [setIntegral_const, smul_eq_mul]
    _ ≤ ∫ z in Metric.ball c (h / 4), ‖z‖ ^ 2 :=
        setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne)
          (hint_big.mono_set hsub) measurableSet_ball hge
    _ ≤ ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) h, ‖z‖ ^ 2 :=
        setIntegral_mono_set hint_big (Eventually.of_forall fun _ ↦ sq_nonneg _)
          (Eventually.of_forall hsub)

private lemma integral_ball_quadForm_eq_trace (hN : 1 ≤ N) {h : ℝ}
    (A : Matrix (Fin N) (Fin N) ℝ) :
    ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) h,
        z.ofLp ⬝ᵥ (A *ᵥ z.ofLp) =
      ((∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) h, ‖z‖ ^ 2) / (N : ℝ)) *
        A.trace := by
  let i₀ : Fin N := ⟨0, by omega⟩
  set c_h : ℝ := ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) h, (z.ofLp i₀) ^ 2
  have hcoord_cont : ∀ m : Fin N, Continuous (fun z : EuclideanSpace ℝ (Fin N) ↦ z.ofLp m) :=
    fun m ↦ (EuclideanSpace.proj m).continuous
  have hmul_int : ∀ i j : Fin N,
      IntegrableOn (fun z : EuclideanSpace ℝ (Fin N) ↦ A i j * (z.ofLp i * z.ofLp j))
        (Metric.ball 0 h) volume := fun i j ↦
    ((continuous_const.mul ((hcoord_cont i).mul (hcoord_cont j))).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 h)).mono_set Metric.ball_subset_closedBall
  have hsq_int : ∀ i : Fin N,
      IntegrableOn (fun z : EuclideanSpace ℝ (Fin N) ↦ (z.ofLp i) ^ 2)
        (Metric.ball 0 h) volume := fun i ↦
    (((hcoord_cont i).pow 2).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 h)).mono_set Metric.ball_subset_closedBall
  have hnorm_sum : ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) h, ‖z‖ ^ 2 =
      (N : ℝ) * c_h := by
    have hfun : (fun z : EuclideanSpace ℝ (Fin N) ↦ ‖z‖ ^ 2) =
        fun z ↦ ∑ i : Fin N, (z.ofLp i) ^ 2 := funext fun z ↦ by
      rw [← dotProduct_ofLp_self_eq_norm_sq, dotProduct]
      exact Finset.sum_congr rfl fun i _ ↦ (sq (z.ofLp i)).symm
    rw [hfun, integral_finsetSum _ fun i _ ↦ hsq_int i]
    have hconst : ∀ i : Fin N,
        ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) h, (z.ofLp i) ^ 2 = c_h :=
      fun i ↦ integral_ball_coord_sq_eq i i₀
    simp [hconst]
  have hquad_expand : (fun z : EuclideanSpace ℝ (Fin N) ↦ z.ofLp ⬝ᵥ (A *ᵥ z.ofLp)) =
      fun z ↦ ∑ i : Fin N, ∑ j : Fin N, A i j * (z.ofLp i * z.ofLp j) := funext fun z ↦ by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hquad_expand, integral_finsetSum _ fun i _ ↦
    integrable_finsetSum _ fun j _ ↦ hmul_int i j]
  have hsum : ∑ i : Fin N,
      ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) h,
        ∑ j : Fin N, A i j * (z.ofLp i * z.ofLp j) = c_h * A.trace := by
    rw [Matrix.trace, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum _ fun j _ ↦ hmul_int i j]
    have hinner : ∀ j : Fin N,
        ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) h,
          A i j * (z.ofLp i * z.ofLp j) = if j = i then c_h * A i i else 0 := fun j ↦ by
      rw [integral_const_mul]
      by_cases hij : j = i
      · subst hij
        simp only [↓reduceIte]
        have hsq : (fun z : EuclideanSpace ℝ (Fin N) ↦ z.ofLp j * z.ofLp j) =
            fun z ↦ (z.ofLp j) ^ 2 := funext fun z ↦ (sq (z.ofLp j)).symm
        rw [hsq, integral_ball_coord_sq_eq j i₀, mul_comm]
      · simp only [hij, ↓reduceIte, integral_ball_coord_mul_eq_zero (Ne.symm hij), mul_zero]
    simp [hinner, Matrix.diag_apply]
  rw [hsum, hnorm_sum]
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hN_ne]

private lemma second_diff_sub_half_quadForm_bound {φ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hφ : ContDiff ℝ 2 φ) (y z : EuclideanSpace ℝ (Fin N)) {η : ℝ} (hη : 0 ≤ η)
    (hosc : ∀ w ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) ‖z‖, ∀ i j : Fin N,
      |euclidHessian φ (y + w) i j - euclidHessian φ y i j| ≤ η) :
    |(φ (y + z) + φ (y - z) - 2 * φ y) / 2 -
        (1 / 2 : ℝ) * (z.ofLp ⬝ᵥ (euclidHessian φ y *ᵥ z.ofLp))| ≤
      ((N : ℝ) / 2) * η * ‖z‖ ^ 2 := by
  let p : ℝ → ℝ := fun t ↦
    (φ (y + t • z) + φ (y + (-t) • z) - 2 * φ y) / 2 -
      (1 / 2 : ℝ) * t ^ 2 * (z.ofLp ⬝ᵥ (euclidHessian φ y *ᵥ z.ofLp))
  let p' : ℝ → ℝ := fun t ↦
    (fderiv ℝ φ (y + t • z) z - fderiv ℝ φ (y + (-t) • z) z) / 2 -
      t * (z.ofLp ⬝ᵥ (euclidHessian φ y *ᵥ z.ofLp))
  let p'' : ℝ → ℝ := fun t ↦
    (z.ofLp ⬝ᵥ (euclidHessian φ (y + t • z) *ᵥ z.ofLp) +
      z.ofLp ⬝ᵥ (euclidHessian φ (y + (-t) • z) *ᵥ z.ofLp)) / 2 -
      (z.ofLp ⬝ᵥ (euclidHessian φ y *ᵥ z.ofLp))
  have hline_pos : ∀ t : ℝ,
      HasDerivAt (fun s : ℝ ↦ φ (y + s • z)) (fderiv ℝ φ (y + t • z) z) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ y + s • z) z t := by
      simpa using (hasDerivAt_id t).smul_const z |>.const_add y
    exact (hφ.differentiable (by norm_num) (y + t • z)).hasFDerivAt.comp_hasDerivAt t h1
  have hline_neg : ∀ t : ℝ,
      HasDerivAt (fun s : ℝ ↦ φ (y + (-s) • z)) (-fderiv ℝ φ (y + (-t) • z) z) t := fun t ↦ by
    have hcomp := (hline_pos (-t)).comp t (hasDerivAt_neg t)
    exact hcomp.congr_deriv (by ring)
  have hp_deriv : ∀ t : ℝ, HasDerivAt p (p' t) t := fun t ↦ by
    have h1 := (((hline_pos t).add (hline_neg t)).sub_const (2 * φ y)).div_const 2
    have h2 : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * s ^ 2 *
        (z.ofLp ⬝ᵥ (euclidHessian φ y *ᵥ z.ofLp)))
        (t * (z.ofLp ⬝ᵥ (euclidHessian φ y *ᵥ z.ofLp))) t :=
      (((hasDerivAt_pow 2 t).const_mul (1 / 2 : ℝ)).mul_const
        (z.ofLp ⬝ᵥ (euclidHessian φ y *ᵥ z.ofLp))).congr_deriv (by ring)
    exact (h1.sub h2).congr_deriv (by dsimp only [p']; ring)
  have hfd_pos : ∀ t : ℝ,
      HasDerivAt (fun s : ℝ ↦ fderiv ℝ φ (y + s • z) z)
        (z.ofLp ⬝ᵥ (euclidHessian φ (y + t • z) *ᵥ z.ofLp)) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ y + s • z) z t := by
      simpa using (hasDerivAt_id t).smul_const z |>.const_add y
    have hfd_cd : ContDiff ℝ 1 (fderiv ℝ φ) := hφ.fderiv_right (by norm_num)
    have hfd_at : HasFDerivAt (fderiv ℝ φ)
        (fderiv ℝ (fderiv ℝ φ) (y + t • z)) (y + t • z) :=
      (hfd_cd.differentiable one_ne_zero _).hasFDerivAt
    have hclm : HasDerivAt (fun s : ℝ ↦ fderiv ℝ φ (y + s • z) z)
        (fderiv ℝ (fderiv ℝ φ) (y + t • z) z z) t := by
      simpa using (hfd_at.comp_hasDerivAt t h1).clm_apply (hasDerivAt_const t z)
    refine hclm.congr_deriv ?_
    have hcd_at : ContDiffAt ℝ 2 φ (y + t • z) := hφ.contDiffAt
    have hz_repr : z = ∑ i : Fin N, z.ofLp i • EuclideanSpace.single i (1 : ℝ) := by
      ext j
      rw [WithLp.ofLp_sum, Finset.sum_apply]
      simp
    let B := fderiv ℝ (fderiv ℝ φ) (y + t • z)
    change B z z = _
    conv_lhs => rw [hz_repr]
    simp only [map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hji : B (EuclideanSpace.single j 1) (EuclideanSpace.single i 1) =
        euclidHessian φ (y + t • z) j i :=
      (hessianMatrix_apply_eq_fderiv_fderiv hcd_at j i).symm
    have hsymm : euclidHessian φ (y + t • z) j i = euclidHessian φ (y + t • z) i j := by
      have hh := isHermitian_hessianMatrix_of_contDiffAt hcd_at
      simpa [Matrix.IsHermitian, Matrix.conjTranspose_apply] using congr_fun (congr_fun hh i) j
    rw [hji, hsymm]; ring
  have hfd_neg : ∀ t : ℝ,
      HasDerivAt (fun s : ℝ ↦ fderiv ℝ φ (y + (-s) • z) z)
        (-(z.ofLp ⬝ᵥ (euclidHessian φ (y + (-t) • z) *ᵥ z.ofLp))) t := fun t ↦ by
    have hcomp := (hfd_pos (-t)).comp t (hasDerivAt_neg t)
    exact hcomp.congr_deriv (by ring)
  have hp'_deriv : ∀ t : ℝ, HasDerivAt p' (p'' t) t := fun t ↦ by
    have h1 := ((hfd_pos t).sub (hfd_neg t)).div_const 2
    have h2 : HasDerivAt (fun s : ℝ ↦ s * (z.ofLp ⬝ᵥ (euclidHessian φ y *ᵥ z.ofLp)))
        (z.ofLp ⬝ᵥ (euclidHessian φ y *ᵥ z.ofLp)) t := by
      simpa using (hasDerivAt_id t).mul_const (z.ofLp ⬝ᵥ (euclidHessian φ y *ᵥ z.ofLp))
    exact (h1.sub h2).congr_deriv (by dsimp only [p'']; ring)
  let q : ℝ → ℝ := fun t ↦ p t + (1 - t) * p' t
  have hq_deriv : ∀ t : ℝ, HasDerivAt q ((1 - t) * p'' t) t := fun t ↦ by
    have h1 := (hp_deriv t).add (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).mul
      (hp'_deriv t))
    exact h1.congr_deriv (by dsimp only [Pi.sub_apply, id_eq]; ring)
  have hhess_cont : Continuous (euclidHessian φ) := continuous_hessianMatrix_of_contDiff hφ
  have hp''_cont : Continuous p'' := by
    have hquad_c : Continuous (fun w : EuclideanSpace ℝ (Fin N) ↦
        z.ofLp ⬝ᵥ (euclidHessian φ w *ᵥ z.ofLp)) := by
      have hfun : (fun w : EuclideanSpace ℝ (Fin N) ↦
            z.ofLp ⬝ᵥ (euclidHessian φ w *ᵥ z.ofLp)) =
          fun w ↦ ∑ i : Fin N, ∑ j : Fin N, z.ofLp i * (euclidHessian φ w i j * z.ofLp j) :=
        funext fun w ↦ by simp [dotProduct, Matrix.mulVec, Finset.mul_sum]
      rw [hfun]
      refine continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦ ?_
      exact continuous_const.mul
        ((hhess_cont.matrix_elem i j).mul continuous_const)
    exact (((hquad_c.comp (continuous_const.add (continuous_id.smul continuous_const))).add
      (hquad_c.comp (continuous_const.add (continuous_neg.smul continuous_const)))).div_const 2).sub
      continuous_const
  have hftc : ∫ t in (0 : ℝ)..1, (1 - t) * p'' t = q 1 - q 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hq_deriv t)
      (((continuous_const.sub continuous_id).mul hp''_cont).intervalIntegrable 0 1)
  have hq_diff : q 1 - q 0 = (φ (y + z) + φ (y - z) - 2 * φ y) / 2 -
      (1 / 2 : ℝ) * (z.ofLp ⬝ᵥ (euclidHessian φ y *ᵥ z.ofLp)) := by
    simp only [q, p, p', sub_self, zero_mul, add_zero, one_smul, neg_smul, sub_zero, one_mul,
      zero_smul, zero_pow two_ne_zero, mul_zero, ← sub_eq_add_neg]
    ring
  have hquad_osc : ∀ w ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) ‖z‖,
      |z.ofLp ⬝ᵥ (euclidHessian φ (y + w) *ᵥ z.ofLp) -
        z.ofLp ⬝ᵥ (euclidHessian φ y *ᵥ z.ofLp)| ≤ (N : ℝ) * η * ‖z‖ ^ 2 := by
    intro w hw
    have hdiff : z.ofLp ⬝ᵥ (euclidHessian φ (y + w) *ᵥ z.ofLp) -
        z.ofLp ⬝ᵥ (euclidHessian φ y *ᵥ z.ofLp) =
        ∑ i : Fin N, ∑ j : Fin N,
          (euclidHessian φ (y + w) i j - euclidHessian φ y i j) * (z.ofLp i * z.ofLp j) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hdiff]
    have hcs : (∑ i : Fin N, |z.ofLp i|) ^ 2 ≤ (N : ℝ) * ‖z‖ ^ 2 := by
      have h1 := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i : Fin N ↦ |z.ofLp i|)
      simp only [Finset.card_univ, Fintype.card_fin, sq_abs] at h1
      have hsq : ∑ i : Fin N, (z.ofLp i) ^ 2 = ‖z‖ ^ 2 := by
        rw [← dotProduct_ofLp_self_eq_norm_sq, dotProduct]
        exact Finset.sum_congr rfl fun i _ ↦ sq (z.ofLp i)
      rwa [hsq] at h1
    calc |∑ i : Fin N, ∑ j : Fin N,
            (euclidHessian φ (y + w) i j - euclidHessian φ y i j) * (z.ofLp i * z.ofLp j)|
        ≤ ∑ i : Fin N, ∑ j : Fin N,
            |(euclidHessian φ (y + w) i j - euclidHessian φ y i j) * (z.ofLp i * z.ofLp j)| :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ i : Fin N, ∑ j : Fin N, η * (|z.ofLp i| * |z.ofLp j|) := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          rw [abs_mul, abs_mul]
          exact mul_le_mul_of_nonneg_right (hosc w hw i j)
            (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      _ = η * (∑ i : Fin N, |z.ofLp i|) ^ 2 := by
          rw [sq, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]
      _ ≤ η * ((N : ℝ) * ‖z‖ ^ 2) := mul_le_mul_of_nonneg_left hcs hη
      _ = (N : ℝ) * η * ‖z‖ ^ 2 := by ring
  have hp''_bound : ∀ t ∈ Icc (0 : ℝ) 1,
      |(1 - t) * p'' t| ≤ (1 - t) * ((N : ℝ) * η * ‖z‖ ^ 2) := by
    intro t ht
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr ht.2)]
    refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr ht.2)
    have hmem_pos : t • z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) ‖z‖ := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
      exact mul_le_of_le_one_left (norm_nonneg z) ht.2
    have hmem_neg : (-t) • z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) ‖z‖ := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_neg,
        abs_of_nonneg ht.1]
      exact mul_le_of_le_one_left (norm_nonneg z) ht.2
    have h1 := hquad_osc (t • z) hmem_pos
    have h2 := hquad_osc ((-t) • z) hmem_neg
    have hsplit : p'' t =
        ((z.ofLp ⬝ᵥ (euclidHessian φ (y + t • z) *ᵥ z.ofLp) -
            z.ofLp ⬝ᵥ (euclidHessian φ y *ᵥ z.ofLp)) +
         (z.ofLp ⬝ᵥ (euclidHessian φ (y + (-t) • z) *ᵥ z.ofLp) -
            z.ofLp ⬝ᵥ (euclidHessian φ y *ᵥ z.ofLp))) / 2 := by
      dsimp only [p'']; ring
    rw [hsplit, abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
    exact (div_le_div_of_nonneg_right ((abs_add_le _ _).trans (add_le_add h1 h2))
      zero_le_two).trans_eq (by ring)
  rw [← hq_diff, ← hftc]
  calc |∫ t in (0 : ℝ)..1, (1 - t) * p'' t|
      ≤ ∫ t in (0 : ℝ)..1, |(1 - t) * p'' t| :=
        intervalIntegral.abs_integral_le_integral_abs zero_le_one
    _ ≤ ∫ t in (0 : ℝ)..1, (1 - t) * ((N : ℝ) * η * ‖z‖ ^ 2) :=
        intervalIntegral.integral_mono_on zero_le_one
          (((continuous_const.sub continuous_id).mul hp''_cont).abs.intervalIntegrable 0 1)
          (((continuous_const.sub continuous_id).mul continuous_const).intervalIntegrable 0 1)
          hp''_bound
    _ = ((N : ℝ) / 2) * η * ‖z‖ ^ 2 := by
        rw [intervalIntegral.integral_mul_const]
        have h1 : ∫ t in (0 : ℝ)..1, (1 - t) = 1 / 2 := by
          have hd : ∀ t ∈ uIcc (0 : ℝ) 1,
              HasDerivAt (fun s : ℝ ↦ s - s ^ 2 / 2) (1 - t) t := fun t _ ↦
            ((hasDerivAt_id t).sub ((hasDerivAt_pow 2 t).div_const 2)).congr_deriv (by ring)
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
            ((continuous_const.sub continuous_id).intervalIntegrable 0 1)]
          norm_num
        rw [h1]; ring

/-- **Distributional $\Delta \ge 0$ for viscosity $\Delta$-subharmonic functions**: if $f \not\equiv
-\infty$ is viscosity $\Delta$-subharmonic on a connected open set $U \subseteq \mathbb{R}^N$
($N \ge 1$), then $\int_U (f(x)).\mathrm{toReal}\,(\Delta \varphi)(x)\,dx \ge 0$ for every
nonnegative $\varphi \in C^2_c(U)$. -/
theorem integral_mul_laplacian_nonneg_of_isViscSubharmonicOn (hN : 1 ≤ N)
    {U : Set (EuclideanSpace ℝ (Fin N))} (hUo : IsOpen U) (hUc : IsConnected U)
    {f : EuclideanSpace ℝ (Fin N) → EReal} (hf : IsViscSubharmonicOn U f)
    (hne : ∃ x₀ ∈ U, f x₀ ≠ ⊥)
    {φ : EuclideanSpace ℝ (Fin N) → ℝ} (hφ_cd : ContDiff ℝ 2 φ)
    (hφ_supp : HasCompactSupport φ) (hφ_tsupp : tsupport φ ⊆ U)
    (hφ_nn : ∀ x, 0 ≤ φ x) :
    0 ≤ ∫ x in U, (f x).toReal * (Δ φ) x := by
  have hf' := isViscSubharmonicOn_iff.mp hf
  obtain ⟨hae_U, hloc, hmean⟩ := isViscSubharmonicOn_locallyIntegrableOn hN hUo hUc hf hne
  set K : Set (EuclideanSpace ℝ (Fin N)) := tsupport φ
  have hK_comp : IsCompact K := hφ_supp
  obtain ⟨δ₁, hδ₁, hthick₁⟩ := hK_comp.exists_thickening_subset_open hUo hφ_tsupp
  set δ₀ : ℝ := δ₁ / 2
  have hδ₀ : 0 < δ₀ := half_pos hδ₁
  have hδ₀_lt : δ₀ < δ₁ := half_lt_self hδ₁
  have hthick : ∀ x ∈ K, Metric.closedBall x δ₀ ⊆ U := fun x hxK z hz ↦ by
    apply hthick₁
    rw [Metric.mem_thickening_iff]
    exact ⟨x, hxK, (Metric.mem_closedBall.mp hz).trans_lt hδ₀_lt⟩
  set K₁ : Set (EuclideanSpace ℝ (Fin N)) :=
    K + Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) δ₀
  have hK₁_comp : IsCompact K₁ := hK_comp.add (isCompact_closedBall 0 δ₀)
  have hK₁_sub : K₁ ⊆ U := by
    rintro z ⟨x, hxK, w, hw, rfl⟩
    exact hthick x hxK (by simpa [Metric.mem_closedBall, dist_eq_norm] using hw)
  have hf_int_K₁ : IntegrableOn (fun x ↦ (f x).toReal) K₁ volume :=
    hloc.integrableOn_compact_subset hK₁_sub hK₁_comp
  let g : EuclideanSpace ℝ (Fin N) → ℝ := K₁.indicator fun x ↦ (f x).toReal
  have hg_int : Integrable g volume :=
    (integrable_indicator_iff hK₁_comp.measurableSet).mpr hf_int_K₁
  have hK_sub_K₁ : K ⊆ K₁ := fun x hxK ↦
    ⟨x, hxK, 0, Metric.mem_closedBall_self hδ₀.le, add_zero x⟩
  have hlap_eq_hess : ∀ x, (Δ φ) x = (euclidHessian φ x).trace :=
    fun x ↦ kw_laplacian_eq_trace_hess hφ_cd.contDiffAt
  have hlap_supp : ∀ x, x ∉ K → (Δ φ) x = 0 := fun x hxK ↦ by
    rw [hlap_eq_hess, lpv_hessMat_zero_notMem_tsupp hφ_cd hxK, Matrix.trace_zero]
  have htarget_eq : ∫ x in U, (f x).toReal * (Δ φ) x = ∫ x, g x * (Δ φ) x := by
    rw [← integral_indicator hUo.measurableSet]
    congr 1; ext x
    by_cases hxK : x ∈ K
    · simp [g, hφ_tsupp hxK, hK_sub_K₁ hxK]
    · simp [hlap_supp x hxK]
  rw [htarget_eq]
  have hhess_cont : Continuous (euclidHessian φ) := continuous_hessianMatrix_of_contDiff hφ_cd
  let Hφ : EuclideanSpace ℝ (Fin N) → (Fin N → Fin N → ℝ) := fun x i j ↦ euclidHessian φ x i j
  have hHφ_cont : Continuous Hφ :=
    continuous_pi fun i ↦ continuous_pi fun j ↦ hhess_cont.matrix_elem i j
  have hHφ_supp : HasCompactSupport Hφ :=
    HasCompactSupport.of_support_subset_isCompact hK_comp fun x hx ↦
      by_contra fun hxK ↦ hx (by
        have h0 := lpv_hessMat_zero_notMem_tsupp hφ_cd hxK
        ext i j; simp only [Hφ, h0]; rfl)
  have hhess_unif : UniformContinuous Hφ :=
    hHφ_supp.uniformContinuous_of_continuous hHφ_cont
  have hφ_bdd : ∃ Mφ : ℝ, 0 ≤ Mφ ∧ ∀ x, |φ x| ≤ Mφ := by
    obtain ⟨M, hM⟩ := hφ_cd.continuous.bounded_above_of_compact_support hφ_supp
    exact ⟨max M 0, le_max_right M 0, fun x ↦ (hM x).trans (le_max_left M 0)⟩
  obtain ⟨Mφ, hMφ_nn, hMφ⟩ := hφ_bdd
  have hstep : ∀ h : ℝ, 0 < h → h < δ₀ →
      0 ≤ ∫ y, g y *
        (∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) h,
          (φ (y + z) + φ (y - z) - 2 * φ y) / 2) := by
    intro h hh hhδ
    set ν : Measure (EuclideanSpace ℝ (Fin N)) :=
      volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) h)
    have hν_fin : IsFiniteMeasure ν := ⟨by
      rw [Measure.restrict_apply_univ]
      exact measure_ball_lt_top⟩
    let e : (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) ≃ᵐ
        (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) :=
      { toFun := fun p ↦ (p.2, p.1 + p.2)
        invFun := fun q ↦ (q.2 - q.1, q.1)
        left_inv := fun p ↦ by ext <;> simp
        right_inv := fun q ↦ by ext <;> simp
        measurable_toFun := measurable_snd.prodMk (measurable_fst.add measurable_snd)
        measurable_invFun := (measurable_snd.sub measurable_fst).prodMk measurable_fst }
    have hmp : MeasurePreserving e (volume.prod ν) (ν.prod volume) := by
      have hswap := measurePreserving_prod_add_swap (μ := (volume : Measure
        (EuclideanSpace ℝ (Fin N)))) (ν := ν)
      have heq : (e : _ → _) = fun p ↦ (p.2, p.2 + p.1) := by
        ext p <;> simp [e, add_comm]
      rwa [heq]
    let F : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ :=
      fun q ↦ φ q.2 * g (q.2 - q.1)
    have hFe_eq : F ∘ e = fun p ↦ φ (p.1 + p.2) * g p.1 := by
      ext p; simp [F, e]
    have hFe_int : Integrable (F ∘ e) (volume.prod ν) := by
      rw [hFe_eq]
      have hdom : Integrable (fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) ↦
          ‖g p.1‖ * Mφ) (volume.prod ν) :=
        Integrable.mul_prod hg_int.norm (integrable_const Mφ)
      refine hdom.mono'
        ((hφ_cd.continuous.comp (continuous_fst.add continuous_snd)).aestronglyMeasurable.mul
          hg_int.aestronglyMeasurable.comp_fst) ?_
      filter_upwards with p
      rw [Real.norm_eq_abs, abs_mul, mul_comm |φ (p.1 + p.2)|]
      exact mul_le_mul_of_nonneg_left (hMφ _) (abs_nonneg _)
    have hF_int : Integrable F (ν.prod volume) :=
      (hmp.integrable_comp_emb e.measurableEmbedding).mp hFe_int
    have hswap_eq :
        ∫ y, ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) h, φ (y + z) * g y =
          ∫ u, ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) h, φ u * g (u - z) := by
      have h1 : ∫ p, F (e p) ∂(volume.prod ν) = ∫ q, F q ∂(ν.prod volume) :=
        hmp.integral_comp e.measurableEmbedding F
      have hFe_pt : ∀ p, F (e p) = φ (p.1 + p.2) * g p.1 := fun p ↦ by simp [F, e]
      simp_rw [hFe_pt] at h1
      rw [integral_prod _ (by simpa [hFe_eq] using hFe_int)] at h1
      rw [integral_prod_symm _ hF_int] at h1
      exact h1
    have hsymm_z : ∀ y : EuclideanSpace ℝ (Fin N),
        ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) h,
          (φ (y + z) + φ (y - z) - 2 * φ y) / 2 =
        (∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) h, φ (y + z)) -
          volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) h) * φ y := by
      intro y
      have hneg_eq : ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) h, φ (y - z) =
          ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) h, φ (y + z) := by
        let negIso := LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin N))
        have hmp_neg : MeasurePreserving negIso volume volume := negIso.measurePreserving
        rw [← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball]
        rw [← hmp_neg.integral_comp negIso.toHomeomorph.measurableEmbedding
          ((Metric.ball 0 h).indicator fun z ↦ φ (y + z))]
        congr 1; ext z
        have hmem : negIso z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) h ↔
            z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) h := by
          simp [Metric.mem_ball, dist_eq_norm, negIso]
        by_cases hz : z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) h
        · rw [Set.indicator_of_mem hz, Set.indicator_of_mem (hmem.mpr hz)]
          simp [negIso, sub_eq_add_neg]
        · simp [hz, mt hmem.mp hz]
      have hint_pos : IntegrableOn (fun z ↦ φ (y + z)) (Metric.ball 0 h) volume :=
        ((hφ_cd.continuous.comp
          (continuous_const.add continuous_id)).continuousOn.integrableOn_compact
          (isCompact_closedBall 0 h)).mono_set Metric.ball_subset_closedBall
      have hint_neg : IntegrableOn (fun z ↦ φ (y - z)) (Metric.ball 0 h) volume :=
        ((hφ_cd.continuous.comp
          (continuous_const.sub continuous_id)).continuousOn.integrableOn_compact
          (isCompact_closedBall 0 h)).mono_set Metric.ball_subset_closedBall
      have hint_sum : IntegrableOn (fun z ↦ φ (y + z) + φ (y - z)) (Metric.ball 0 h) volume :=
        hint_pos.add hint_neg
      have hint_c : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin N) ↦ 2 * φ y)
          (Metric.ball 0 h) volume :=
        integrableOn_const measure_ball_lt_top.ne
      have hdiv : (fun z ↦ (φ (y + z) + φ (y - z) - 2 * φ y) / 2) =
          fun z ↦ (1 / 2 : ℝ) * (φ (y + z) + φ (y - z) - 2 * φ y) :=
        funext fun z ↦ by ring
      rw [hdiv, integral_const_mul, integral_sub hint_sum hint_c,
        integral_add hint_pos hint_neg, hneg_eq, setIntegral_const, smul_eq_mul]
      ring
    have hgφ_int : Integrable (fun y ↦ g y * φ y) volume := by
      refine (hg_int.norm.const_mul Mφ).mono'
        (hg_int.aestronglyMeasurable.mul hφ_cd.continuous.aestronglyMeasurable) ?_
      filter_upwards with y
      rw [Real.norm_eq_abs, abs_mul, mul_comm Mφ]
      exact mul_le_mul_of_nonneg_left (hMφ y) (abs_nonneg _)
    have hI1_int : Integrable (fun y ↦ ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) h,
        φ (y + z) * g y) volume :=
      (by simpa [hFe_eq] using hFe_int : Integrable
        (fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) ↦
          φ (p.1 + p.2) * g p.1)
        (volume.prod ν)).integral_prod_left
    have hI2_int : Integrable (fun u ↦ ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) h,
        φ u * g (u - z)) volume :=
      hF_int.integral_prod_right
    have hlhs_eq :
        ∫ y, g y *
          (∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) h,
            (φ (y + z) + φ (y - z) - 2 * φ y) / 2) =
        ∫ u, ((∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) h, φ u * g (u - z)) -
          volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) h) * (g u * φ u)) := by
      have hrewrite :
          (fun y ↦ g y *
            (∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) h,
              (φ (y + z) + φ (y - z) - 2 * φ y) / 2)) =
          fun y ↦ (∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) h, φ (y + z) * g y) -
            volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) h) * (g y * φ y) := by
        ext y
        rw [hsymm_z y, mul_sub, ← integral_const_mul]
        congr 1
        · refine setIntegral_congr_fun measurableSet_ball fun z _ ↦ mul_comm _ _
        · ring
      rw [hrewrite, integral_sub hI1_int (hgφ_int.const_mul _),
        integral_sub hI2_int (hgφ_int.const_mul _), hswap_eq]
    rw [hlhs_eq]
    refine integral_nonneg_of_ae ?_
    have hae_global : ∀ᵐ u ∂volume, u ∈ U → f u ≠ ⊥ := by
      rwa [ae_restrict_iff' hUo.measurableSet] at hae_U
    filter_upwards [hae_global] with u hu
    by_cases huK : u ∈ K
    · have huU : u ∈ U := hφ_tsupp huK
      have hne_bot : f u ≠ ⊥ := hu huU
      have hlt_top : f u < ⊤ := hf'.1 u huU
      have hcl_sub : Metric.closedBall u h ⊆ U :=
        (Metric.closedBall_subset_closedBall hhδ.le).trans (hthick u huK)
      have hball_sub_K₁ :
          ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) h, u - z ∈ K₁ := by
        intro z hz
        refine ⟨u, huK, -z, ?_, (sub_eq_add_neg u z).symm⟩
        rw [Metric.mem_closedBall, dist_zero_right, norm_neg]
        exact (mem_ball_zero_iff.mp hz).le.trans hhδ.le
      have hgu : g u = (f u).toReal := Set.indicator_of_mem (hK_sub_K₁ huK) _
      have hint_eq : ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) h, g (u - z) =
          ∫ w in Metric.ball u h, (f w).toReal := by
        have h1 : ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) h, g (u - z) =
            ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) h, (f (u - z)).toReal :=
          setIntegral_congr_fun measurableSet_ball fun z hz ↦
            Set.indicator_of_mem (hball_sub_K₁ z hz) _
        rw [h1, ← integral_indicator measurableSet_ball,
          ← integral_indicator measurableSet_ball]
        have htrans : ∫ z, (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) h).indicator
            (fun z ↦ (f (u - z)).toReal) z =
            ∫ w, (Metric.ball u h).indicator (fun w ↦ (f w).toReal) w := by
          have hsub := integral_sub_left_eq_self
            (fun w ↦ (Metric.ball u h).indicator (fun w ↦ (f w).toReal) w) volume u
          rw [← hsub]
          congr 1; ext z
          have hmem : u - z ∈ Metric.ball u h ↔
              z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) h := by
            simp [Metric.mem_ball, dist_eq_norm]
          by_cases hz : z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) h
          · simp [hz, hmem.mpr hz]
          · simp [hz, mt hmem.mp hz]
        exact htrans
      have hmean_u := hmean hh hcl_sub
      have hfu_coe : f u = ((f u).toReal : EReal) := (EReal.coe_toReal hlt_top.ne hne_bot).symm
      rw [hfu_coe, EReal.coe_le_coe_iff] at hmean_u
      have hvol_eq : volume.real (Metric.ball u h) =
          volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) h) := by
        have hpre : (fun z : EuclideanSpace ℝ (Fin N) ↦ u + z) ⁻¹' Metric.ball u h =
            Metric.ball 0 h := by
          ext z; simp [Metric.mem_ball, dist_eq_norm]
        rw [measureReal_def, measureReal_def,
          ← measure_preimage_add volume u (Metric.ball u h), hpre]
      have hvol_pos : 0 < volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) h) := by
        rw [measureReal_def]
        exact ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 hh).ne' measure_ball_lt_top.ne
      rw [setAverage_eq, smul_eq_mul, hvol_eq] at hmean_u
      have hmul_le : volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) h) * (f u).toReal ≤
          ∫ w in Metric.ball u h, (f w).toReal := by
        have h1 := mul_le_mul_of_nonneg_left hmean_u hvol_pos.le
        rwa [← mul_assoc, mul_inv_cancel₀ hvol_pos.ne', one_mul] at h1
      rw [integral_const_mul, hint_eq, hgu]
      have h0 : 0 ≤ φ u * ((∫ w in Metric.ball u h, (f w).toReal) -
          volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) h) * (f u).toReal) :=
        mul_nonneg (hφ_nn u) (sub_nonneg.mpr hmul_le)
      change (0 : ℝ) ≤ _
      linarith
    · have hφ0 : φ u = 0 := image_eq_zero_of_notMem_tsupport huK
      simp [hφ0]
  -- Pass to the limit h → 0⁺ using uniform continuity of D²φ
  by_contra hneg
  set I : ℝ := ∫ x, g x * (Δ φ) x
  have hI_neg : I < 0 := lt_of_not_ge hneg
  set M_g : ℝ := ∫ x, |g x|
  have hMg_nn : 0 ≤ M_g := integral_nonneg fun _ ↦ abs_nonneg _
  set η : ℝ := (-I) / (2 * ((N : ℝ) ^ 2 * (M_g + 1)))
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hη_pos : 0 < η := div_pos (neg_pos.mpr hI_neg) (by positivity)
  rw [Metric.uniformContinuous_iff] at hhess_unif
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := hhess_unif η hη_pos
  set h : ℝ := min (δ₀ / 2) (δ₂ / 2)
  have hh_pos : 0 < h := lt_min (half_pos hδ₀) (half_pos hδ₂_pos)
  have hh_lt_δ₀ : h < δ₀ := (min_le_left _ _).trans_lt (half_lt_self hδ₀)
  have hh_lt_δ₂ : h < δ₂ := (min_le_right _ _).trans_lt (half_lt_self hδ₂_pos)
  have hosc_all : ∀ y : EuclideanSpace ℝ (Fin N),
      ∀ w ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) h, ∀ i j : Fin N,
        |euclidHessian φ (y + w) i j - euclidHessian φ y i j| ≤ η := by
    intro y w hw i j
    have hdist : dist (y + w) y < δ₂ := by
      rw [dist_eq_norm, add_sub_cancel_left]
      exact (mem_closedBall_zero_iff.mp hw).trans_lt hh_lt_δ₂
    have hlt := hδ₂ hdist
    rw [dist_pi_lt_iff hη_pos] at hlt
    have hlt_i := hlt i
    rw [dist_pi_lt_iff hη_pos] at hlt_i
    exact (Real.dist_eq _ _ ▸ hlt_i j).le
  set S_h : ℝ := ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) h, ‖z‖ ^ 2
  have hSh_pos : 0 < S_h := integral_ball_norm_sq_pos hN hh_pos
  set c_h : ℝ := S_h / (2 * (N : ℝ))
  have hch_pos : 0 < c_h := div_pos hSh_pos (by positivity)
  have herr_pt : ∀ y : EuclideanSpace ℝ (Fin N),
      |(∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) h,
          (φ (y + z) + φ (y - z) - 2 * φ y) / 2) - c_h * (Δ φ) y| ≤
        c_h * ((N : ℝ) ^ 2 * η) := by
    intro y
    have hquad_int : ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) h,
        (1 / 2 : ℝ) * (z.ofLp ⬝ᵥ (euclidHessian φ y *ᵥ z.ofLp)) = c_h * (Δ φ) y := by
      rw [integral_const_mul, integral_ball_quadForm_eq_trace hN, hlap_eq_hess]
      dsimp only [c_h, S_h]; ring
    have hint_diff : IntegrableOn (fun z : EuclideanSpace ℝ (Fin N) ↦
        (φ (y + z) + φ (y - z) - 2 * φ y) / 2) (Metric.ball 0 h) volume := by
      have hc : Continuous (fun z : EuclideanSpace ℝ (Fin N) ↦
          (φ (y + z) + φ (y - z) - 2 * φ y) / 2) :=
        (((hφ_cd.continuous.comp (continuous_const.add continuous_id)).add
          (hφ_cd.continuous.comp (continuous_const.sub continuous_id))).sub
          continuous_const).div_const 2
      exact (hc.continuousOn.integrableOn_compact (isCompact_closedBall 0 h)).mono_set
        Metric.ball_subset_closedBall
    have hint_quad : IntegrableOn (fun z : EuclideanSpace ℝ (Fin N) ↦
        (1 / 2 : ℝ) * (z.ofLp ⬝ᵥ (euclidHessian φ y *ᵥ z.ofLp)))
        (Metric.ball 0 h) volume := by
      have hc : Continuous (fun z : EuclideanSpace ℝ (Fin N) ↦
          (1 / 2 : ℝ) * (z.ofLp ⬝ᵥ (euclidHessian φ y *ᵥ z.ofLp))) := by
        have hfun : (fun z : EuclideanSpace ℝ (Fin N) ↦
            (1 / 2 : ℝ) * (z.ofLp ⬝ᵥ (euclidHessian φ y *ᵥ z.ofLp))) =
            fun z ↦ (1 / 2 : ℝ) * ∑ i : Fin N, ∑ j : Fin N,
              z.ofLp i * (euclidHessian φ y i j * z.ofLp j) :=
          funext fun z ↦ by simp [dotProduct, Matrix.mulVec, Finset.mul_sum]
        rw [hfun]
        exact continuous_const.mul (continuous_finsetSum _ fun i _ ↦
          continuous_finsetSum _ fun j _ ↦
            (EuclideanSpace.proj i).continuous.mul
              (continuous_const.mul (EuclideanSpace.proj j).continuous))
      exact (hc.continuousOn.integrableOn_compact (isCompact_closedBall 0 h)).mono_set
        Metric.ball_subset_closedBall
    have hint_normsq : IntegrableOn (fun z : EuclideanSpace ℝ (Fin N) ↦
        ((N : ℝ) / 2) * η * ‖z‖ ^ 2) (Metric.ball 0 h) volume :=
      ((continuous_const.mul (continuous_norm.pow 2)).continuousOn.integrableOn_compact
        (isCompact_closedBall 0 h)).mono_set Metric.ball_subset_closedBall
    rw [← hquad_int, ← integral_sub hint_diff hint_quad]
    calc |∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) h,
            ((φ (y + z) + φ (y - z) - 2 * φ y) / 2 -
              (1 / 2 : ℝ) * (z.ofLp ⬝ᵥ (euclidHessian φ y *ᵥ z.ofLp)))|
        ≤ ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) h,
            |(φ (y + z) + φ (y - z) - 2 * φ y) / 2 -
              (1 / 2 : ℝ) * (z.ofLp ⬝ᵥ (euclidHessian φ y *ᵥ z.ofLp))| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) h,
            ((N : ℝ) / 2) * η * ‖z‖ ^ 2 := by
          refine setIntegral_mono_on (hint_diff.sub hint_quad).abs hint_normsq
            measurableSet_ball fun z hz ↦ ?_
          refine second_diff_sub_half_quadForm_bound hφ_cd y z hη_pos.le fun w hw i j ↦ ?_
          exact hosc_all y w (Metric.closedBall_subset_closedBall
            (mem_ball_zero_iff.mp hz).le hw) i j
      _ = c_h * ((N : ℝ) ^ 2 * η) := by
          rw [integral_const_mul]
          dsimp only [c_h, S_h]
          field_simp [hN_pos.ne']
  have hlap_cont : Continuous (Δ φ) := by
    have hfun : Δ φ = fun x ↦ ∑ i : Fin N, euclidHessian φ x i i := funext fun x ↦ by
      rw [hlap_eq_hess, Matrix.trace]; rfl
    rw [hfun]
    exact continuous_finsetSum _ fun i _ ↦ hhess_cont.matrix_elem i i
  have hlap_bdd : ∃ ML : ℝ, 0 ≤ ML ∧ ∀ x, |(Δ φ) x| ≤ ML := by
    have hlap_supp' : HasCompactSupport (Δ φ) :=
      HasCompactSupport.of_support_subset_isCompact hK_comp fun x hx ↦
        by_contra fun hxK ↦ hx (hlap_supp x hxK)
    obtain ⟨M, hM⟩ := hlap_cont.bounded_above_of_compact_support hlap_supp'
    exact ⟨max M 0, le_max_right M 0, fun x ↦ (hM x).trans (le_max_left M 0)⟩
  obtain ⟨ML, _, hML⟩ := hlap_bdd
  have hI_int : Integrable (fun y ↦ g y * (c_h * (Δ φ) y)) volume := by
    have hdom : Integrable (fun y ↦ (c_h * ML) * ‖g y‖) volume := hg_int.norm.const_mul _
    refine hdom.mono'
      (hg_int.aestronglyMeasurable.mul (continuous_const.mul hlap_cont).aestronglyMeasurable) ?_
    filter_upwards with y
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hch_pos, Real.norm_eq_abs]
    calc |g y| * (c_h * |(Δ φ) y|) ≤ |g y| * (c_h * ML) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hML y) hch_pos.le) (abs_nonneg _)
      _ = c_h * ML * |g y| := by ring
  have hA_int : Integrable (fun y ↦ g y *
      (∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) h,
        (φ (y + z) + φ (y - z) - 2 * φ y) / 2)) volume := by
    have hbound : ∀ y, |∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) h,
        (φ (y + z) + φ (y - z) - 2 * φ y) / 2| ≤
        c_h * ((N : ℝ) ^ 2 * η) + c_h * ML := fun y ↦ by
      have h1 := herr_pt y
      have h2 := hML y
      have h3 : |c_h * (Δ φ) y| ≤ c_h * ML := by
        rw [abs_mul, abs_of_pos hch_pos]
        exact mul_le_mul_of_nonneg_left h2 hch_pos.le
      calc |∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) h,
              (φ (y + z) + φ (y - z) - 2 * φ y) / 2|
          = |((∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) h,
              (φ (y + z) + φ (y - z) - 2 * φ y) / 2) - c_h * (Δ φ) y) + c_h * (Δ φ) y| := by
            rw [sub_add_cancel]
        _ ≤ _ := (abs_add_le _ _).trans (add_le_add h1 h3)
    have hcont_inner : Continuous (fun y : EuclideanSpace ℝ (Fin N) ↦
        ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) h,
          (φ (y + z) + φ (y - z) - 2 * φ y) / 2) := by
      refine continuous_of_dominated
        (bound := fun _ ↦ 2 * Mφ)
        (fun y ↦ (((hφ_cd.continuous.comp (continuous_const.add continuous_id)).add
          (hφ_cd.continuous.comp (continuous_const.sub continuous_id))).sub
          continuous_const).div_const 2 |>.aestronglyMeasurable)
        (fun y ↦ Eventually.of_forall fun z ↦ ?_)
        (integrableOn_const measure_ball_lt_top.ne)
        (Eventually.of_forall fun z ↦
          (((hφ_cd.continuous.comp (continuous_id.add continuous_const)).add
            (hφ_cd.continuous.comp (continuous_id.sub continuous_const))).sub
            (continuous_const.mul hφ_cd.continuous)).div_const 2)
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
      have h1 := hMφ (y + z)
      have h2 := hMφ (y - z)
      have h3 := hMφ y
      have htri :
          |φ (y + z) + φ (y - z) - 2 * φ y| ≤ |φ (y + z)| + |φ (y - z)| + 2 * |φ y| := by
        calc |φ (y + z) + φ (y - z) - 2 * φ y|
            ≤ |φ (y + z) + φ (y - z)| + |2 * φ y| := abs_sub _ _
          _ ≤ (|φ (y + z)| + |φ (y - z)|) + 2 * |φ y| := by
              rw [abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]
              exact add_le_add (abs_add_le _ _) le_rfl
      linarith
    refine (hg_int.norm.const_mul (c_h * ((N : ℝ) ^ 2 * η) + c_h * ML)).mono'
      (hg_int.aestronglyMeasurable.mul hcont_inner.aestronglyMeasurable) ?_
    filter_upwards with y
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs,
      mul_comm (c_h * ((N : ℝ) ^ 2 * η) + c_h * ML)]
    exact mul_le_mul_of_nonneg_left (hbound y) (abs_nonneg _)
  have hmain_err :
      |(∫ y, g y *
          (∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) h,
            (φ (y + z) + φ (y - z) - 2 * φ y) / 2)) - c_h * I| ≤
        c_h * ((N : ℝ) ^ 2 * η * M_g) := by
    have hchI : c_h * I = ∫ y, g y * (c_h * (Δ φ) y) := by
      dsimp only [I]
      rw [← integral_const_mul]
      congr 1; ext y; ring
    rw [hchI, ← integral_sub hA_int hI_int]
    calc |∫ y, (g y * (∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) h,
              (φ (y + z) + φ (y - z) - 2 * φ y) / 2) - g y * (c_h * (Δ φ) y))|
        ≤ ∫ y, |g y * (∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) h,
              (φ (y + z) + φ (y - z) - 2 * φ y) / 2) - g y * (c_h * (Δ φ) y)| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ y, |g y| * (c_h * ((N : ℝ) ^ 2 * η)) := by
          refine integral_mono (hA_int.sub hI_int).abs (hg_int.abs.mul_const _) fun y ↦ ?_
          rw [← mul_sub, abs_mul]
          exact mul_le_mul_of_nonneg_left (herr_pt y) (abs_nonneg _)
      _ = c_h * ((N : ℝ) ^ 2 * η * M_g) := by
          rw [integral_mul_const]
          dsimp only [M_g]; ring
  have hstep_h := hstep h hh_pos hh_lt_δ₀
  have h1 : -(c_h * ((N : ℝ) ^ 2 * η * M_g)) ≤ c_h * I := by
    have habs := (abs_le.mp hmain_err).2
    linarith
  have h2 : -((N : ℝ) ^ 2 * η * M_g) ≤ I := by
    nlinarith
  have h3 : (N : ℝ) ^ 2 * η * M_g ≤ (-I) / 2 := by
    dsimp only [η]
    have hpos_d : 0 < (N : ℝ) ^ 2 * (M_g + 1) := by positivity
    have hle_num : (N : ℝ) ^ 2 * M_g ≤ (N : ℝ) ^ 2 * (M_g + 1) := by nlinarith
    have hnegI_pos : 0 < -I := neg_pos.mpr hI_neg
    calc (N : ℝ) ^ 2 * (-I / (2 * ((N : ℝ) ^ 2 * (M_g + 1)))) * M_g
        = (-I / 2) * (((N : ℝ) ^ 2 * M_g) / ((N : ℝ) ^ 2 * (M_g + 1))) := by
          field_simp [hpos_d.ne']
      _ ≤ (-I / 2) * 1 := by
          refine mul_le_mul_of_nonneg_left ((div_le_one hpos_d).mpr hle_num) (by linarith)
      _ = -I / 2 := mul_one _
  linarith

end DistributionalLaplacian

/-! ### 2. Positive-Definite Square Roots and Distributional $L_B \ge 0$ -/

section PositiveDefiniteSqrt

variable {N : ℕ}

/-- Every symmetric positive-definite real $N \times N$ matrix $A$ admits a symmetric invertible
square root $R$ with $R^2 = A$ and $\det R \neq 0$. -/
theorem exists_hermitian_sq_eq_of_posDef {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsHermitian)
    (hpos : ∀ ξ : Fin N → ℝ, ξ ≠ 0 → 0 < ξ ⬝ᵥ (A *ᵥ ξ)) :
    ∃ R : Matrix (Fin N) (Fin N) ℝ, R.IsHermitian ∧ R * R = A ∧ R.det ≠ 0 := by
  have heig_pos : ∀ i : Fin N, 0 < hA.eigenvalues i := by
    intro i
    let v : Fin N → ℝ := ⇑(hA.eigenvectorBasis i)
    have hv_ne : v ≠ 0 := by
      intro h0
      have h1 : ‖hA.eigenvectorBasis i‖ = 1 := hA.eigenvectorBasis.orthonormal.1 i
      have h2 : hA.eigenvectorBasis i = 0 := by
        ext j
        have := congr_fun h0 j
        simpa [v] using this
      rw [h2, norm_zero] at h1
      norm_num at h1
    have hmul : A *ᵥ v = hA.eigenvalues i • v := hA.mulVec_eigenvectorBasis i
    have hv_dot : v ⬝ᵥ v = 1 := by
      have h1 : ‖hA.eigenvectorBasis i‖ = 1 := hA.eigenvectorBasis.orthonormal.1 i
      have h2 := dotProduct_ofLp_self_eq_norm_sq (hA.eigenvectorBasis i)
      simpa [v, h1] using h2
    have hpos_i := hpos v hv_ne
    rw [hmul, dotProduct_smul, smul_eq_mul, hv_dot, mul_one] at hpos_i
    exact hpos_i
  let U : Matrix (Fin N) (Fin N) ℝ := (hA.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ)
  let D : Matrix (Fin N) (Fin N) ℝ := Matrix.diagonal fun i ↦ Real.sqrt (hA.eigenvalues i)
  let R : Matrix (Fin N) (Fin N) ℝ := U * D * star U
  have hU_mul : star U * U = 1 := by
    simp [U]
  have hR_herm : R.IsHermitian := by
    rw [Matrix.IsHermitian]
    change star (U * D * star U) = U * D * star U
    rw [star_mul, star_mul, star_star, Matrix.mul_assoc]
    have hD_star : star D = D := by
      ext i j; simp [D, Matrix.diagonal]
      by_cases hij : i = j <;> simp [hij, eq_comm]
    rw [hD_star]
  have hR_sq : R * R = A := by
    have hspec : A = U * Matrix.diagonal hA.eigenvalues * star U := by
      simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def] using hA.spectral_theorem
    have hD_sq : D * D = Matrix.diagonal hA.eigenvalues := by
      rw [Matrix.diagonal_mul_diagonal]
      congr 1; ext i
      exact Real.mul_self_sqrt (heig_pos i).le
    calc R * R = U * D * (star U * U) * D * star U := by
            simp only [R, Matrix.mul_assoc]
      _ = U * (D * D) * star U := by rw [hU_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = A := by rw [hD_sq, ← hspec]
  have hA_det_pos : 0 < A.det := by
    rw [hA.det_eq_prod_eigenvalues]
    exact Finset.prod_pos fun i _ ↦ heig_pos i
  have hR_det_ne : R.det ≠ 0 := by
    intro h0
    have h1 : A.det = 0 := by rw [← hR_sq, Matrix.det_mul, h0, zero_mul]
    linarith
  exact ⟨R, hR_herm, hR_sq, hR_det_ne⟩

/-- Continuous linear map on `EuclideanSpace ℝ (Fin N)` induced by an $N \times N$ real matrix. -/
def kwMatCLM (M : Matrix (Fin N) (Fin N) ℝ) :
    EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
  ((EuclideanSpace.equiv (Fin N) ℝ).symm.toLinearMap.comp
    ((Matrix.toLin' M).comp (EuclideanSpace.equiv (Fin N) ℝ).toLinearMap)).toContinuousLinearMap

lemma matCLM_apply_ofLp (M : Matrix (Fin N) (Fin N) ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    (kwMatCLM M x).ofLp = M *ᵥ x.ofLp := by
  rfl

lemma matCLM_single (M : Matrix (Fin N) (Fin N) ℝ) (j : Fin N) :
    kwMatCLM M (EuclideanSpace.single j (1 : ℝ)) =
      ∑ i : Fin N, M i j • EuclideanSpace.single i (1 : ℝ) := by
  ext i
  simp only [matCLM_apply_ofLp, Matrix.mulVec, dotProduct]
  have h1 : (EuclideanSpace.single j (1 : ℝ)).ofLp = Pi.single j (1 : ℝ) := by
    ext m; simp [Pi.single_apply]
  rw [h1]
  simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  simp

/-- Continuous linear equivalence on `EuclideanSpace ℝ (Fin N)` induced by an invertible
matrix. -/
def matCLE (M : Matrix (Fin N) (Fin N) ℝ) (hM : M.det ≠ 0) :
    EuclideanSpace ℝ (Fin N) ≃L[ℝ] EuclideanSpace ℝ (Fin N) :=
  ContinuousLinearEquiv.equivOfInverse (kwMatCLM M) (kwMatCLM M⁻¹)
    (fun x ↦ by
      ext i
      have hinv : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hM)
      change ((M⁻¹ *ᵥ (M *ᵥ x.ofLp)) i) = x.ofLp i
      rw [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec])
    (fun x ↦ by
      ext i
      have hinv : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hM)
      change ((M *ᵥ (M⁻¹ *ᵥ x.ofLp)) i) = x.ofLp i
      rw [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec])

lemma matCLE_apply (M : Matrix (Fin N) (Fin N) ℝ) (hM : M.det ≠ 0)
    (x : EuclideanSpace ℝ (Fin N)) :
    matCLE M hM x = kwMatCLM M x := by
  rfl

lemma matCLE_coe_eq_matCLM (M : Matrix (Fin N) (Fin N) ℝ) (hM : M.det ≠ 0) :
    (matCLE M hM : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) =
      kwMatCLM M := by
  rfl

lemma matCLE_symm_eq (M : Matrix (Fin N) (Fin N) ℝ) (hM : M.det ≠ 0) :
    ((matCLE M hM).symm : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) =
      kwMatCLM M⁻¹ := by
  rfl

lemma det_matCLM (M : Matrix (Fin N) (Fin N) ℝ) :
    LinearMap.det
      (kwMatCLM M : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N)) = M.det := by
  let e : EuclideanSpace ℝ (Fin N) ≃ₗ[ℝ] (Fin N → ℝ) :=
    (EuclideanSpace.equiv (Fin N) ℝ).toLinearEquiv
  have hconj : (kwMatCLM M : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N)) =
      (e.symm : (Fin N → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin N)).comp
        ((Matrix.toLin' M).comp (e.symm.symm : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] (Fin N → ℝ))) := by
    rfl
  rw [hconj, LinearMap.det_conj, LinearMap.det_toLin']

/-- Chain rule for the Hessian matrix under composition with a linear map `kwMatCLM M`:
$D^2(u \circ M)(y) = M^T D^2 u(My) M$. -/
theorem hessianMatrix_comp_matCLM (M : Matrix (Fin N) (Fin N) ℝ)
    {u : EuclideanSpace ℝ (Fin N) → ℝ} {y : EuclideanSpace ℝ (Fin N)}
    (hu : ContDiffAt ℝ 2 u (kwMatCLM M y)) :
    euclidHessian (fun x ↦ u (kwMatCLM M x)) y =
      Mᵀ * euclidHessian u (kwMatCLM M y) * M := by
  let L := kwMatCLM M
  have hcomp_cd : ContDiffAt ℝ 2 (fun x ↦ u (L x)) y :=
    hu.comp y L.contDiff.contDiffAt
  have hfd_eq : fderiv ℝ (fun x ↦ u (L x)) =ᶠ[𝓝 y]
      fun x ↦ (fderiv ℝ u (L x)).comp L := by
    have hdiff_nhds : ∀ᶠ z in 𝓝 (L y), DifferentiableAt ℝ u z :=
      (hu.eventually (by norm_num)).mono fun z hz ↦ hz.differentiableAt (by norm_num)
    filter_upwards [L.continuous.continuousAt.preimage_mem_nhds hdiff_nhds] with x hx
    exact (hx.hasFDerivAt.comp x L.hasFDerivAt).fderiv
  have hfd2 : HasFDerivAt (fderiv ℝ (fun x ↦ u (L x)))
      ((((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin N))
          (EuclideanSpace ℝ (Fin N)) ℝ).flip L).comp
        (fderiv ℝ (fderiv ℝ u) (L y))).comp L) y := by
    have h1 : HasFDerivAt (fderiv ℝ u) (fderiv ℝ (fderiv ℝ u) (L y)) (L y) :=
      ((hu.fderiv_right (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
    have h2 : HasFDerivAt (fun x ↦ fderiv ℝ u (L x))
        ((fderiv ℝ (fderiv ℝ u) (L y)).comp L) y :=
      h1.comp y L.hasFDerivAt
    have h3 := (((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin N))
        (EuclideanSpace ℝ (Fin N)) ℝ).flip L).hasFDerivAt).comp y h2
    exact h3.congr_of_eventuallyEq hfd_eq
  ext i j
  rw [hessianMatrix_apply_eq_fderiv_fderiv hcomp_cd i j, hfd2.fderiv]
  change fderiv ℝ (fderiv ℝ u) (L y) (L (EuclideanSpace.single i 1))
      (L (EuclideanSpace.single j 1)) = (Mᵀ * euclidHessian u (L y) * M) i j
  rw [matCLM_single M i, matCLM_single M j]
  simp only [map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  have hab : fderiv ℝ (fderiv ℝ u) (L y) (EuclideanSpace.single b 1)
      (EuclideanSpace.single a 1) = euclidHessian u (L y) b a :=
    (hessianMatrix_apply_eq_fderiv_fderiv hu b a).symm
  have hsymm : euclidHessian u (L y) b a = euclidHessian u (L y) a b := by
    have hh := isHermitian_hessianMatrix_of_contDiffAt hu
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_apply] using congr_fun (congr_fun hh a) b
  rw [hab, hsymm]
  ring

/-- Pulling back a viscosity $k$-subharmonic function $w \in \Phi^k(\Omega)$ by the positive
square root $R$ of the Newton tensor $T_{k-1}(B)$ ($B \in \Gamma_k$) produces a viscosity
$\Delta$-subharmonic function on $R^{-1}(\Omega)$. -/
theorem isViscSubharmonicOn_comp_matCLE_sqrt {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {w : EuclideanSpace ℝ (Fin N) → EReal} (hw : IsKSubharmonicOn k Ω w)
    {B R : Matrix (Fin N) (Fin N) ℝ} (hB : IsStrictKAdmKW k B)
    (hR_herm : R.IsHermitian) (hR_sq : R * R = kwNewtonTensor (k - 1) B) (hR_det : R.det ≠ 0) :
    IsViscSubharmonicOn (matCLE R hR_det ⁻¹' Ω) (fun y ↦ w (matCLE R hR_det y)) := by
  let L := matCLE R hR_det
  have hw' := (isKSubharmonicOn_iff w).mp hw
  rw [isViscSubharmonicOn_iff]
  refine ⟨fun y hy ↦ hw'.1 (L y) hy, ?_,
      fun V hV hV_sub φ hφ y₀ hy₀ hwy₀ htouch ↦ ?_⟩
  · exact UpperSemicontinuousOn.comp hw'.2.1 L.continuous.continuousOn (fun _ hy ↦ hy)
  · set V' : Set (EuclideanSpace ℝ (Fin N)) := L '' V
    have hV'_open : IsOpen V' := L.toHomeomorph.isOpenMap V hV
    have hV'_sub : V' ⊆ Ω := by
      rintro x ⟨y, hyV, rfl⟩
      exact hV_sub hyV
    let ψ : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ φ (L.symm x)
    have hψ_cd : ContDiffOn ℝ 2 ψ V' :=
      hφ.comp L.symm.contDiff.contDiffOn (by
        rintro x ⟨y, hyV, rfl⟩; simpa using hyV)
    have hx₀ : L y₀ ∈ V' := ⟨y₀, hy₀, rfl⟩
    have hw_eq : w (L y₀) = (ψ (L y₀) : EReal) := by
      simpa [ψ] using hwy₀
    have htouch' : ∀ᶠ x in 𝓝 (L y₀), w x ≤ (ψ x : EReal) := by
      have hpre := L.symm.continuous.continuousAt.preimage_mem_nhds
        (by simpa [L] using htouch : ∀ᶠ y in 𝓝 (L.symm (L y₀)), w (L y) ≤ (φ y : EReal))
      filter_upwards [hpre] with x hx
      simpa [ψ, L] using hx
    have hadm := isKAdmissibleMatrix_of_isKSubharmonicOn_touch_above hk1 hkN hV'_open hV'_sub
      hw hψ_cd hx₀ hw_eq htouch'
    have htr_nn := (isKAdmissibleMatrix_iff_forall_trace_newtonTensor_nonneg hk1 hkN
      (isHermitian_hessianMatrix_of_contDiffAt (hψ_cd.contDiffAt (hV'_open.mem_nhds hx₀)))).mp
      hadm B hB
    have hφ_eq : φ = fun y ↦ ψ (kwMatCLM R y) := funext fun y ↦ by
      simp [ψ, L, ← matCLE_apply R hR_det y]
    have hhess_φ : euclidHessian φ y₀ = Rᵀ * euclidHessian ψ (L y₀) * R := by
      rw [hφ_eq]
      exact hessianMatrix_comp_matCLM R (hψ_cd.contDiffAt (hV'_open.mem_nhds hx₀))
    have hR_trans : Rᵀ = R := by
      simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hR_herm
    rw [hhess_φ, hR_trans, Matrix.trace_mul_comm (R * euclidHessian ψ (L y₀)) R,
      ← Matrix.mul_assoc, hR_sq]
    exact htr_nn

/-- Every viscosity $k$-subharmonic function $w \in \Phi^k(\Omega)$ with $w \not\equiv -\infty$ on
a connected open set $\Omega \subseteq \mathbb{R}^N$ ($1 \le k \le N$) is finite a.e., locally
integrable on $\Omega$, and satisfies the ball mean-value inequality. -/
theorem phiKSubharmonic_locallyIntegrableOn {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩo : IsOpen Ω) (hΩc : IsConnected Ω)
    {w : EuclideanSpace ℝ (Fin N) → EReal} (hw : IsKSubharmonicOn k Ω w)
    (hne : ∃ x₀ ∈ Ω, w x₀ ≠ ⊥) :
    (∀ᵐ x ∂(volume.restrict Ω), w x ≠ ⊥) ∧
    LocallyIntegrableOn (fun x ↦ (w x).toReal) Ω volume ∧
    ∀ ⦃x : EuclideanSpace ℝ (Fin N)⦄ ⦃r : ℝ⦄,
      0 < r → Metric.closedBall x r ⊆ Ω →
      w x ≤ (((⨍ y in Metric.ball x r, (w y).toReal : ℝ) : EReal)) :=
  isViscSubharmonicOn_locallyIntegrableOn (hk1.trans hkN) hΩo hΩc
    (hw.isViscSubharmonicOn hk1 hkN) hne

/-- **Distributional ellipticity for $k$-subharmonic functions**: for every $w \in \Phi^k(\Omega)$
with $w \not\equiv -\infty$ on a connected open set $\Omega \subseteq \mathbb{R}^N$, every
$B \in \Gamma_k$, and every nonnegative $\varphi \in C^2_c(\Omega)$,
$$\int_\Omega (w(x)).\mathrm{toReal}\,\mathrm{tr}\!\left(T_{k-1}(B)\,D^2\varphi(x)\right)\,dx
  \ge 0.$$ -/
theorem integral_mul_trace_newtonTensor_hessian_nonneg {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩo : IsOpen Ω) (hΩc : IsConnected Ω)
    {w : EuclideanSpace ℝ (Fin N) → EReal} (hw : IsKSubharmonicOn k Ω w)
    (hne : ∃ x₀ ∈ Ω, w x₀ ≠ ⊥)
    {B : Matrix (Fin N) (Fin N) ℝ} (hB : IsStrictKAdmKW k B)
    {φ : EuclideanSpace ℝ (Fin N) → ℝ} (hφ_cd : ContDiff ℝ 2 φ)
    (hφ_supp : HasCompactSupport φ) (hφ_tsupp : tsupport φ ⊆ Ω)
    (hφ_nn : ∀ x, 0 ≤ φ x) :
    0 ≤ ∫ x in Ω, (w x).toReal * (kwNewtonTensor (k - 1) B * euclidHessian φ x).trace := by
  have hB_herm : B.IsHermitian := ((isStrictKAdmKW_iff k B).mp hB).1
  have hT_herm : (kwNewtonTensor (k - 1) B).IsHermitian :=
    kwNewtonTensor_isHermitian (k - 1) hB_herm
  have hT_pos : ∀ ξ : Fin N → ℝ, ξ ≠ 0 →
      0 < ξ ⬝ᵥ (kwNewtonTensor (k - 1) B *ᵥ ξ) :=
    newtonTensor_posDef_of_isStrictKAdmissible hkN hB (Nat.sub_lt (by omega : 0 < k) zero_lt_one)
  obtain ⟨R, hR_herm, hR_sq, hR_det⟩ := exists_hermitian_sq_eq_of_posDef hT_herm hT_pos
  let L := matCLE R hR_det
  set U : Set (EuclideanSpace ℝ (Fin N)) := L ⁻¹' Ω
  have hUo : IsOpen U := hΩo.preimage L.continuous
  have hUc : IsConnected U := by
    have hEq : U = L.symm '' Ω := by
      ext y
      simp only [U, Set.mem_preimage, Set.mem_image]
      exact ⟨fun h ↦ ⟨L y, h, by simp⟩, by rintro ⟨x, hx, rfl⟩; simpa using hx⟩
    rw [hEq]
    exact hΩc.image L.symm L.symm.continuous.continuousOn
  have hf_visc : IsViscSubharmonicOn U (fun y ↦ w (L y)) :=
    isViscSubharmonicOn_comp_matCLE_sqrt hk1 hkN hw hB hR_herm hR_sq hR_det
  have hf_ne : ∃ y₀ ∈ U, w (L y₀) ≠ ⊥ := by
    obtain ⟨x₀, hx₀Ω, hx₀_ne⟩ := hne
    exact ⟨L.symm x₀, by simp [U, hx₀Ω], by simpa using hx₀_ne⟩
  let ψ : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ φ (L y)
  have hψ_cd : ContDiff ℝ 2 ψ := hφ_cd.comp L.contDiff
  have hψ_supp : HasCompactSupport ψ :=
    hφ_supp.comp_homeomorph L.toHomeomorph
  have hψ_tsupp : tsupport ψ ⊆ U := by
    have hpre : tsupport ψ = L ⁻¹' tsupport φ := by
      change closure (L ⁻¹' Function.support φ) = L ⁻¹' closure (Function.support φ)
      exact (L.toHomeomorph.preimage_closure (Function.support φ)).symm
    rw [hpre]
    exact Set.preimage_mono hφ_tsupp
  have hψ_nn : ∀ y, 0 ≤ ψ y := fun y ↦ hφ_nn (L y)
  have hlap_nn := integral_mul_laplacian_nonneg_of_isViscSubharmonicOn (hk1.trans hkN)
    hUo hUc hf_visc hf_ne hψ_cd hψ_supp hψ_tsupp hψ_nn
  have hR_trans : Rᵀ = R := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hR_herm
  have hlap_ψ : ∀ y, (Δ ψ) y = (kwNewtonTensor (k - 1) B * euclidHessian φ (L y)).trace := by
    intro y
    rw [kw_laplacian_eq_trace_hess hψ_cd.contDiffAt]
    have hhess := hessianMatrix_comp_matCLM R (hφ_cd.contDiffAt (x := kwMatCLM R y))
    change (euclidHessian (fun z ↦ φ (kwMatCLM R z)) y).trace = _
    rw [hhess, hR_trans, Matrix.trace_mul_comm (R * euclidHessian φ (kwMatCLM R y)) R,
      ← Matrix.mul_assoc, hR_sq]
    rfl
  let F : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦
    Ω.indicator (fun x ↦ (w x).toReal * (kwNewtonTensor (k - 1) B * euclidHessian φ x).trace) x
  have hL_lm : (L : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N)) =
      (kwMatCLM R : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N)) := by
    ext x; exact congr_fun (congr_arg WithLp.ofLp (matCLE_apply R hR_det x)) _
  have hdet_ne : LinearMap.det
      (L : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N)) ≠ 0 := by
    rw [hL_lm, det_matCLM]
    exact hR_det
  have hmap : Measure.map (L : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) volume =
      ENNReal.ofReal |(R.det)⁻¹| • volume := by
    have h1 := Measure.map_linearMap_addHaar_eq_smul_addHaar (μ := (volume : Measure
      (EuclideanSpace ℝ (Fin N)))) hdet_ne
    have hfn : (L : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) =
        ⇑(L : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N)) := rfl
    rw [hfn, h1, hL_lm, det_matCLM]
  have hF_aesm : AEStronglyMeasurable F
      (Measure.map (L : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) volume) := by
    rw [hmap]
    refine AEStronglyMeasurable.smul_measure ?_ _
    have hloc := (phiKSubharmonic_locallyIntegrableOn hk1 hkN hΩo hΩc hw hne).2.1
    have hhess_cont : Continuous (euclidHessian φ) := continuous_hessianMatrix_of_contDiff hφ_cd
    have hcont_tr : Continuous (fun x ↦ (kwNewtonTensor (k - 1) B * euclidHessian φ x).trace) := by
      have hfun : (fun x ↦ (kwNewtonTensor (k - 1) B * euclidHessian φ x).trace) =
          fun x ↦ ∑ i : Fin N, ∑ j : Fin N,
            kwNewtonTensor (k - 1) B i j * euclidHessian φ x j i :=
        funext fun x ↦ by simp [Matrix.trace, Matrix.mul_apply]
      rw [hfun]
      exact continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
        continuous_const.mul (hhess_cont.matrix_elem j i)
    have hint_K : IntegrableOn (fun x ↦ (w x).toReal) (tsupport φ) volume :=
      hloc.integrableOn_compact_subset hφ_tsupp hφ_supp.isCompact
    have hint_ind : Integrable ((tsupport φ).indicator fun x ↦ (w x).toReal) volume :=
      (integrable_indicator_iff (isClosed_tsupport φ).measurableSet).mpr hint_K
    have hF_eq_K : F = fun x ↦ ((tsupport φ).indicator (fun x ↦ (w x).toReal) x) *
        (kwNewtonTensor (k - 1) B * euclidHessian φ x).trace := by
      ext x
      by_cases hxK : x ∈ tsupport φ
      · simp [F, hφ_tsupp hxK, hxK]
      · have h0 : (kwNewtonTensor (k - 1) B * euclidHessian φ x).trace = 0 := by
          rw [lpv_hessMat_zero_notMem_tsupp hφ_cd hxK,
            Matrix.mul_zero, Matrix.trace_zero]
        simp [F, hxK, h0]
    rw [hF_eq_K]
    exact hint_ind.aestronglyMeasurable.mul hcont_tr.aestronglyMeasurable
  have hchg : ∫ y in U, (w (L y)).toReal * (Δ ψ) y =
      |(R.det)⁻¹| * ∫ x in Ω,
        (w x).toReal * (kwNewtonTensor (k - 1) B * euclidHessian φ x).trace := by
    rw [← integral_indicator hUo.measurableSet, ← integral_indicator hΩo.measurableSet]
    have hcomp : (fun y ↦ U.indicator (fun y ↦ (w (L y)).toReal * (Δ ψ) y) y) =
        fun y ↦ F (L y) := by
      ext y
      by_cases hy : y ∈ U
      · have hLy : L y ∈ Ω := hy
        simp [F, hy, hLy, hlap_ψ y]
      · have hLy : L y ∉ Ω := hy
        simp [F, hy, hLy]
    rw [hcomp, ← integral_map L.continuous.measurable.aemeasurable hF_aesm, hmap,
      integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _), smul_eq_mul]
  rw [hchg] at hlap_nn
  have hpos_det : 0 < |(R.det)⁻¹| := abs_pos.mpr (inv_ne_zero hR_det)
  exact nonneg_of_mul_nonneg_right hlap_nn hpos_det

end PositiveDefiniteSqrt

end TauCeti.PDE
