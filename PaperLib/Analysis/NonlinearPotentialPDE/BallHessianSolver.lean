/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.BallHessianClassical
public import PaperLib.Analysis.NonlinearPotentialPDE.KHessianMeasure.Classical
public import PaperLib.Analysis.NonlinearPotentialPDE.KHessianMeasure.Measure
public import PaperLib.Analysis.NonlinearPotentialPDE.KHessianMeasure.Subharmonic
public import PaperLib.Analysis.NonlinearPotentialPDE.TrudingerGradientBound

import PaperLib.Analysis.NonlinearPotentialPDE.HessianConeDuality
import PaperLib.Analysis.NonlinearPotentialPDE.HessianGardingCone
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Ball Dirichlet Solver, Classical Comparison, and Stability for the $k$-Hessian Equation

Builds on the unit-ball classical solver `TauCeti.PDE.exists_ball_kHessian_classical_sol` and
Trudinger's interior gradient bound `TauCeti.PDE.ball_trudinger_gradient_bound` to establish:

1. Classical comparison and quantitative $L^\infty$ stability on bounded open sets.
2. Scaled and translated classical $C^4$ solver on any Euclidean ball `ball x₀ R` ($R > 0$).
3. Stone–Weierstrass $C^\infty$ approximation on compact subsets of $\mathbb{R}^{n+1}$.
4. Continuous viscosity Dirichlet solver `TauCeti.PDE.ballKHessianSol` on any ball for continuous
   boundary data $\varphi$ and continuous $f \ge 0$, with uniqueness, monotonicity, stability,
   subadditive comparison, and interior Lipschitz regularity for $k$-harmonic ($f = 0$) solutions.
-/

public section

noncomputable section

open Filter Matrix Metric Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace TauCeti.PDE

section BallHessianSolver

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin (n + 1))

/-! ### 1. Hessian Matrix Algebra, Superadditivity, and Classical Comparison -/

/-- Hessian of a sum of `C²` functions on an open set. -/
theorem hessianMatrix_add_on {u v : E → ℝ} {D : Set E} (hD : IsOpen D) {x : E} (hx : x ∈ D)
    (hu : ContDiffOn ℝ 2 u D) (hv : ContDiffOn ℝ 2 v D) :
    euclidHessian (fun y => u y + v y) x = euclidHessian u x + euclidHessian v x := by
  have hu_at := hu.contDiffAt (hD.mem_nhds hx)
  have hv_at := hv.contDiffAt (hD.mem_nhds hx)
  have hu_df : DifferentiableAt ℝ (_root_.fderiv ℝ u) x :=
    (hu_at.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hv_df : DifferentiableAt ℝ (_root_.fderiv ℝ v) x :=
    (hv_at.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hev : ∀ᶠ y in 𝓝 x, _root_.fderiv ℝ (fun z => u z + v z) y =
      _root_.fderiv ℝ u y + _root_.fderiv ℝ v y :=
    Filter.mem_of_superset (hD.mem_nhds hx) fun y hy =>
      fderiv_fun_add ((hu.contDiffAt (hD.mem_nhds hy)).differentiableAt (by norm_num))
        ((hv.contDiffAt (hD.mem_nhds hy)).differentiableAt (by norm_num))
  ext i j
  rw [Matrix.add_apply, euclidHessian_apply, euclidHessian_apply, euclidHessian_apply]
  have hcongr :
      (fun y => _root_.fderiv ℝ (fun z => u z + v z) y (EuclideanSpace.single j 1)) =ᶠ[𝓝 x]
      fun y => _root_.fderiv ℝ u y (EuclideanSpace.single j 1) +
        _root_.fderiv ℝ v y (EuclideanSpace.single j 1) :=
    hev.mono fun y hy => by simp [hy]
  rw [hcongr.fderiv_eq, fderiv_fun_add
    (hu_df.clm_apply (differentiableAt_const (EuclideanSpace.single j 1)))
    (hv_df.clm_apply (differentiableAt_const (EuclideanSpace.single j 1)))]
  rfl

/-- Hessian of a difference of `C²` functions on an open set. -/
theorem hessianMatrix_sub_on {u v : E → ℝ} {D : Set E} (hD : IsOpen D) {x : E} (hx : x ∈ D)
    (hu : ContDiffOn ℝ 2 u D) (hv : ContDiffOn ℝ 2 v D) :
    euclidHessian (fun y => u y - v y) x = euclidHessian u x - euclidHessian v x := by
  have hu_at := hu.contDiffAt (hD.mem_nhds hx)
  have hv_at := hv.contDiffAt (hD.mem_nhds hx)
  have hu_df : DifferentiableAt ℝ (_root_.fderiv ℝ u) x :=
    (hu_at.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hv_df : DifferentiableAt ℝ (_root_.fderiv ℝ v) x :=
    (hv_at.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hev : ∀ᶠ y in 𝓝 x, _root_.fderiv ℝ (fun z => u z - v z) y =
      _root_.fderiv ℝ u y - _root_.fderiv ℝ v y :=
    Filter.mem_of_superset (hD.mem_nhds hx) fun y hy =>
      fderiv_fun_sub ((hu.contDiffAt (hD.mem_nhds hy)).differentiableAt (by norm_num))
        ((hv.contDiffAt (hD.mem_nhds hy)).differentiableAt (by norm_num))
  ext i j
  rw [Matrix.sub_apply, euclidHessian_apply, euclidHessian_apply, euclidHessian_apply]
  have hcongr :
      (fun y => _root_.fderiv ℝ (fun z => u z - v z) y (EuclideanSpace.single j 1)) =ᶠ[𝓝 x]
      fun y => _root_.fderiv ℝ u y (EuclideanSpace.single j 1) -
        _root_.fderiv ℝ v y (EuclideanSpace.single j 1) :=
    hev.mono fun y hy => by simp [hy]
  rw [hcongr.fderiv_eq, fderiv_fun_sub
    (hu_df.clm_apply (differentiableAt_const (EuclideanSpace.single j 1)))
    (hv_df.clm_apply (differentiableAt_const (EuclideanSpace.single j 1)))]
  rfl

/-- Hessian of a scalar multiple of a `C²` function on an open set. -/
theorem hessianMatrix_const_mul_on {u : E → ℝ} {D : Set E} (hD : IsOpen D) {x : E} (hx : x ∈ D)
    (hu : ContDiffOn ℝ 2 u D) (c : ℝ) :
    euclidHessian (fun y => c * u y) x = c • euclidHessian u x := by
  have hu_at := hu.contDiffAt (hD.mem_nhds hx)
  have hu_df : DifferentiableAt ℝ (_root_.fderiv ℝ u) x :=
    (hu_at.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hev : ∀ᶠ y in 𝓝 x, _root_.fderiv ℝ (fun z => c * u z) y = c • _root_.fderiv ℝ u y :=
    Filter.mem_of_superset (hD.mem_nhds hx) fun y hy =>
      fderiv_const_mul ((hu.contDiffAt (hD.mem_nhds hy)).differentiableAt (by norm_num)) c
  ext i j
  rw [Matrix.smul_apply, smul_eq_mul, euclidHessian_apply, euclidHessian_apply]
  have hcongr : (fun y => _root_.fderiv ℝ (fun z => c * u z) y (EuclideanSpace.single j 1)) =ᶠ[𝓝 x]
      fun y => c * _root_.fderiv ℝ u y (EuclideanSpace.single j 1) :=
    hev.mono fun y hy => by simp [hy]
  rw [hcongr.fderiv_eq,
    fderiv_const_mul (hu_df.clm_apply (differentiableAt_const (EuclideanSpace.single j 1))) c]
  simp

/-- Hessian of the shifted quadratic `y ↦ (c / 2) * ‖y - x₀‖ ^ 2 + d` is `c • 1`. -/
theorem hessianMatrix_quad_sub (c d : ℝ) (x₀ x : E) :
    euclidHessian (fun y : E => (c / 2) * ‖y - x₀‖ ^ 2 + d) x =
      c • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) := by
  have hfd : ∀ y : E, _root_.fderiv ℝ (fun z : E => (c / 2) * ‖z - x₀‖ ^ 2 + d) y =
      c • innerSL ℝ (y - x₀) := fun y => by
    have h1 : HasFDerivAt (fun z : E => z - x₀) (ContinuousLinearMap.id ℝ E) y :=
      (hasFDerivAt_id y).sub_const x₀
    have h2 := (h1.norm_sq.const_mul (c / 2)).add_const d
    have hL : (c / 2) • ((2 : ℕ) • (innerSL ℝ (y - x₀)).comp (ContinuousLinearMap.id ℝ E)) =
        c • innerSL ℝ (y - x₀) := by
      ext v; simp [two_smul]; ring
    exact (hL ▸ h2).fderiv
  ext i j
  simp only [euclidHessian_apply, hfd, smul_apply, smul_eq_mul,
    Matrix.smul_apply, Matrix.one_apply]
  have haff : (fun y : E => c * innerSL ℝ (y - x₀) (EuclideanSpace.single j 1)) =
      fun y : E => (c • innerSL ℝ (EuclideanSpace.single j 1)) y +
        (-(c * innerSL ℝ x₀ (EuclideanSpace.single j 1))) := funext fun y => by
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul,
      inner_sub_left, real_inner_comm (EuclideanSpace.single j 1) y]
    ring
  rw [haff, fderiv_add_const, ContinuousLinearMap.fderiv, smul_apply,
    innerSL_apply_apply, EuclideanSpace.inner_single_left, smul_eq_mul]
  by_cases hij : i = j <;> simp [hij, EuclideanSpace.single]

/-- Hessian of an affine rescaling `y ↦ u (a + r • y)`. -/
theorem pv_hessian_comp_aff {u : E → ℝ} {D : Set E} (hD : IsOpen D) {a y : E} {r : ℝ}
    (hy : a + r • y ∈ D) (hu : ContDiffOn ℝ 2 u D) :
    euclidHessian (fun z : E => u (a + r • z)) y = (r ^ 2) • euclidHessian u (a + r • y) := by
  have hT_cont : Continuous (fun z : E => a + r • z) :=
    continuous_const.add (continuous_id.const_smul r)
  have hT_ev : ∀ᶠ z in 𝓝 y, a + r • z ∈ D :=
    hT_cont.continuousAt.eventually (hD.mem_nhds hy)
  have hT_fderiv : ∀ z : E, HasFDerivAt (fun w : E => a + r • w)
      (r • ContinuousLinearMap.id ℝ E) z := fun z =>
    ((hasFDerivAt_id z).const_smul r).const_add a
  have hfd_ev : ∀ᶠ z in 𝓝 y, _root_.fderiv ℝ (fun w : E => u (a + r • w)) z =
      r • _root_.fderiv ℝ u (a + r • z) :=
    hT_ev.mono fun z hz => by
      have h1 := ((hu.contDiffAt (hD.mem_nhds hz)).differentiableAt (by norm_num)).hasFDerivAt
      have hc := h1.comp z (hT_fderiv z)
      have hL : (_root_.fderiv ℝ u (a + r • z)).comp (r • ContinuousLinearMap.id ℝ E) =
          r • _root_.fderiv ℝ u (a + r • z) := by ext v; simp
      exact (hL ▸ hc).fderiv
  have hu_df : DifferentiableAt ℝ (_root_.fderiv ℝ u) (a + r • y) :=
    ((hu.contDiffAt (hD.mem_nhds hy)).fderiv_right (m := 1) (by norm_num)).differentiableAt
      one_ne_zero
  ext i j
  rw [euclidHessian_apply, Matrix.smul_apply, smul_eq_mul, euclidHessian_apply]
  have hcongr : (fun z => _root_.fderiv ℝ (fun w => u (a + r • w)) z (EuclideanSpace.single j 1))
      =ᶠ[𝓝 y] fun z => r * _root_.fderiv ℝ u (a + r • z) (EuclideanSpace.single j 1) :=
    hfd_ev.mono fun z hz => by simp [hz]
  rw [hcongr.fderiv_eq]
  have hbase : HasFDerivAt (fun w => _root_.fderiv ℝ u w (EuclideanSpace.single j 1))
      (_root_.fderiv ℝ (fun w => _root_.fderiv ℝ u w (EuclideanSpace.single j 1)) (a + r • y))
      (a + r • y) :=
    (hu_df.clm_apply (differentiableAt_const (EuclideanSpace.single j 1))).hasFDerivAt
  have hcomp := (hbase.comp y (hT_fderiv y)).const_mul r
  rw [show (fun z : E => r * _root_.fderiv ℝ u (a + r • z) (EuclideanSpace.single j 1)) =
      fun z => r * ((fun w => _root_.fderiv ℝ u w (EuclideanSpace.single j 1)) ∘
        fun w => a + r • w) z from rfl, hcomp.fderiv]
  simp [sq, mul_assoc]

/-- Superadditivity of `kHessianOp` for sums of `C²` `k`-admissible functions. -/
theorem kHessianOp_add_ge {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ n + 1)
    {u v : E → ℝ} {D : Set E} (hD : IsOpen D) {x : E} (hx : x ∈ D)
    (hu : ContDiffOn ℝ 2 u D) (hv : ContDiffOn ℝ 2 v D)
    (hu_adm : IsKAdmissibleMatrix k (euclidHessian u x))
    (hv_adm : IsKAdmissibleMatrix k (euclidHessian v x)) :
    IsKAdmissibleMatrix k (euclidHessian (fun y => u y + v y) x) ∧
      kHessianOp k u x + kHessianOp k v x ≤ kHessianOp k (fun y => u y + v y) x := by
  refine ⟨?_, ?_⟩
  · rw [hessianMatrix_add_on hD hx hu hv]
    exact hu_adm.addPV hkN hv_adm
  · simp only [kHessianOp_def, hessianMatrix_add_on hD hx hu hv]
    exact elemSymmMatrix_add_ge_of_isKAdmissible hk1 hkN hu_adm hv_adm

/-- At an interior local maximum of a `C²` function `φ`, `-euclidHessian φ x₀` is positive
semidefinite. -/
theorem posSemidef_neg_hessianMatrix_of_isLocalMax {φ : E → ℝ} {D : Set E} (hD : IsOpen D)
    {x₀ : E} (hx₀ : x₀ ∈ D) (hφ : ContDiffOn ℝ 2 φ D) (hmax : IsLocalMax φ x₀) :
    (-euclidHessian φ x₀).PosSemidef := by
  have hφ_at : ContDiffAt ℝ 2 φ x₀ := hφ.contDiffAt (hD.mem_nhds hx₀)
  have hsym : (euclidHessian φ x₀).IsHermitian := by
    rw [← symMat_hessianMatrix hφ_at]
    exact symMat_isHermitian _
  have hneg_herm : (-euclidHessian φ x₀).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_neg, hsym]
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hneg_herm, fun w => ?_⟩
  simp only [star_trivial, Matrix.neg_mulVec, dotProduct_neg, neg_nonneg]
  let ξ : E := WithLp.toLp 2 w
  let γ : ℝ → E := fun s => x₀ + s • ξ
  have hγ0 : γ 0 = x₀ := by simp [γ]
  have hline_deriv : ∀ t : ℝ, HasDerivAt γ ξ t := fun t => by
    simpa [γ] using ((hasDerivAt_id t).smul_const ξ).const_add x₀
  have hline_cont : Continuous γ :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hline_max : IsLocalMax (fun s : ℝ => φ (γ s)) 0 :=
    (hγ0.symm ▸ hmax : IsLocalMax φ (γ 0)).comp_continuous hline_cont.continuousAt
  have hev_D : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ D :=
    hline_cont.continuousAt.eventually (by rw [hγ0]; exact hD.mem_nhds hx₀)
  have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt (fun s : ℝ => φ (γ s))
      (_root_.fderiv ℝ φ (γ t) ξ) t :=
    hev_D.mono fun t ht =>
      ((hφ.contDiffAt (hD.mem_nhds ht)).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt
        t (hline_deriv t)
  have hdiff_fd : DifferentiableAt ℝ (_root_.fderiv ℝ φ) x₀ :=
    (hφ_at.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have h2_raw : HasDerivAt (fun t : ℝ => _root_.fderiv ℝ φ (γ t) ξ)
      (_root_.fderiv ℝ (_root_.fderiv ℝ φ) x₀ ξ ξ) 0 := by
    have hf0 : HasFDerivAt (fun y : E => _root_.fderiv ℝ φ y ξ)
        ((_root_.fderiv ℝ φ x₀).comp (0 : E →L[ℝ] E) +
          (_root_.fderiv ℝ (_root_.fderiv ℝ φ) x₀).flip ξ) (γ 0) :=
      hγ0.symm ▸ (hdiff_fd.hasFDerivAt.clm_apply (hasFDerivAt_const ξ x₀))
    have hcomp := hf0.comp_hasDerivAt 0 (hline_deriv 0)
    have hval : ((_root_.fderiv ℝ φ x₀).comp (0 : E →L[ℝ] E) +
        (_root_.fderiv ℝ (_root_.fderiv ℝ φ) x₀).flip ξ) ξ =
        _root_.fderiv ℝ (_root_.fderiv ℝ φ) x₀ ξ ξ := by
      simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
        zero_apply, map_zero, zero_add]
    rw [hval] at hcomp
    exact hcomp
  have hquad : _root_.fderiv ℝ (_root_.fderiv ℝ φ) x₀ ξ ξ =
      w ⬝ᵥ (euclidHessian φ x₀ *ᵥ w) := by
    have hexpand : ξ = ∑ j : Fin (n + 1), w j • EuclideanSpace.single j (1 : ℝ) := by
      ext i; simp [ξ, Finset.sum_apply, EuclideanSpace.single, Pi.single_apply]
    have hsym2 := hφ_at.isSymmSndFDerivAt (by norm_num)
    have hmat_eq := symMat_hessianMatrix hφ_at
    conv_lhs => rw [hexpand]
    simp only [map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    simp_rw [dotProduct, Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hij : euclidHessian φ x₀ i j =
        _root_.fderiv ℝ (_root_.fderiv ℝ φ) x₀ (EuclideanSpace.single i 1)
          (EuclideanSpace.single j 1) := by
      rw [← hmat_eq, symMat_apply_of_symm hsym2]
    rw [hij, hsym2 (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)]
    ring
  have h2 : HasDerivAt (fun t : ℝ => _root_.fderiv ℝ φ (x₀ + t • ξ) ξ)
      (w ⬝ᵥ (euclidHessian φ x₀ *ᵥ w)) 0 := hquad ▸ h2_raw
  by_contra! hd2
  have hg0 : _root_.fderiv ℝ φ (x₀ + (0 : ℝ) • ξ) ξ = 0 :=
    hline_max.hasDerivAt_eq_zero h1.self_of_nhds
  have hpos_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < _root_.fderiv ℝ φ (x₀ + t • ξ) ξ := by
    refine ((h2.tendsto_slope_zero_right.eventually (Ioi_mem_nhds hd2)).and
      self_mem_nhdsWithin).mono fun t ⟨hsl, ht0⟩ => ?_
    simp only [zero_add, hg0, sub_zero, smul_eq_mul] at hsl
    have hmul := mul_pos ht0 hsl
    rwa [← mul_assoc, mul_inv_cancel₀ ht0.ne', one_mul] at hmul
  rcases Metric.mem_nhds_iff.mp (hline_max.and h1) with ⟨δ₁, hδ₁, hb₁⟩
  rcases Metric.mem_nhdsWithin_iff.mp hpos_ev with ⟨δ₂, hδ₂, hb₂⟩
  set r : ℝ := min δ₁ δ₂ / 2
  have hr : 0 < r := by positivity
  have hr1 : r < δ₁ := lt_of_le_of_lt (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
    (by linarith)
  have hr2 : r < δ₂ := lt_of_le_of_lt (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num))
    (by linarith)
  have hsub1 : ∀ t ∈ Icc 0 r, φ (x₀ + t • ξ) ≤ φ (x₀ + (0 : ℝ) • ξ) ∧
      HasDerivAt (fun s : ℝ => φ (x₀ + s • ξ)) (_root_.fderiv ℝ φ (x₀ + t • ξ) ξ) t :=
    fun t ht => hb₁ <| by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]; exact ht.2.trans_lt hr1
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun s : ℝ => φ (x₀ + s • ξ))
    (fun t : ℝ => _root_.fderiv ℝ φ (x₀ + t • ξ) ξ) hr
    (fun t ht => (hsub1 t ht).2.continuousAt.continuousWithinAt)
    (fun t ht => (hsub1 t ⟨ht.1.le, ht.2.le⟩).2)
  have hc_pos : 0 < _root_.fderiv ℝ φ (x₀ + c • ξ) ξ := hb₂ ⟨by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hc.1]; exact hc.2.trans hr2, hc.1⟩
  have hslope_le : (φ (x₀ + r • ξ) - φ (x₀ + (0 : ℝ) • ξ)) / (r - 0) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hsub1 r ⟨hr.le, le_rfl⟩).1) (by linarith)
  linarith

/-- **Classical comparison principle for the $k$-Hessian operator** on any bounded open set `U`. -/
theorem kHessian_classical_comparison {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ n + 1)
    {U : Set E} (hUo : IsOpen U) (hUb : Bornology.IsBounded U) {u v : E → ℝ}
    (hu_c2 : ContDiffOn ℝ 2 u U) (hu_cont : ContinuousOn u (closure U))
    (hv_c2 : ContDiffOn ℝ 2 v U) (hv_cont : ContinuousOn v (closure U))
    (hu_adm : ∀ x ∈ U, IsKAdmissibleMatrix k (euclidHessian u x))
    (_hv_adm : ∀ x ∈ U, IsKAdmissibleMatrix k (euclidHessian v x))
    (hop : ∀ x ∈ U, kHessianOp k v x ≤ kHessianOp k u x)
    (hbdry : ∀ x ∈ frontier U, u x ≤ v x) :
    ∀ x ∈ closure U, u x ≤ v x := by
  have hcl_cpt : IsCompact (closure U) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hUb.closure
  obtain ⟨R, hR_sub⟩ := hUb.closure.subset_closedBall (0 : E)
  set R' : ℝ := max R 1
  have hR'_pos : 0 < R' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hnorm_le : ∀ x ∈ closure U, ‖x‖ ≤ R' := fun x hx =>
    (mem_closedBall_zero_iff.mp (hR_sub hx)).trans (le_max_left R 1)
  intro x₀ hx₀
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set δ : ℝ := ε / R' ^ 2
  have hδ : 0 < δ := div_pos hε (sq_pos_of_pos hR'_pos)
  let q : E → ℝ := fun y => (δ / 2) * ‖y - 0‖ ^ 2 + (-(δ / 2) * R' ^ 2)
  have hq_c2 : ContDiff ℝ 2 q :=
    (contDiff_const.mul (((contDiff_norm_sq ℝ).of_le (by norm_cast)).comp
      (contDiff_id.sub contDiff_const))).add contDiff_const
  let uδ : E → ℝ := fun y => u y + q y
  obtain ⟨xStar, hxStar_cl, hmax⟩ := hcl_cpt.exists_isMaxOn ⟨x₀, hx₀⟩
    ((hu_cont.add hq_c2.continuous.continuousOn).sub hv_cont)
  have hmax_le0 : uδ xStar - v xStar ≤ 0 := by
    by_cases hxStar_U : xStar ∈ U
    · exfalso
      have hloc : IsLocalMax (fun y => uδ y - v y) xStar :=
        Filter.mem_of_superset (hUo.mem_nhds hxStar_U) fun y hy => hmax (subset_closure hy)
      have hpsd := posSemidef_neg_hessianMatrix_of_isLocalMax hUo hxStar_U
        ((hu_c2.add hq_c2.contDiffOn).sub hv_c2) hloc
      have hH_sub : -euclidHessian (fun y => uδ y - v y) xStar =
          euclidHessian v xStar - (euclidHessian u xStar +
            δ • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)) := by
        rw [hessianMatrix_sub_on hUo hxStar_U (hu_c2.add hq_c2.contDiffOn) hv_c2,
          hessianMatrix_add_on hUo hxStar_U hu_c2 hq_c2.contDiffOn,
          hessianMatrix_quad_sub δ (-(δ / 2) * R' ^ 2) 0 xStar, neg_sub]
      set P : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
        euclidHessian v xStar - (euclidHessian u xStar + δ • 1)
      have hP_adm : IsKAdmissibleMatrix k P := by
        have hpsd' : P.PosSemidef := hH_sub ▸ hpsd
        exact Matrix.PosSemidef.isKAdmissibleMatrix hpsd'
      have hδ1_adm : IsKAdmissibleMatrix k (δ • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)) :=
        (isKAdmissibleMatrix_one_matrix k).smulPV hδ.le
      have hdecomp : euclidHessian v xStar = (euclidHessian u xStar + δ • 1) + P := by
        simp only [P, add_sub_cancel]
      have hge1 := elemSymmMatrix_add_ge_of_isKAdmissible hk1 hkN
        ((hu_adm xStar hxStar_U).addPV hkN hδ1_adm) hP_adm
      have hge2 := elemSymmMatrix_add_ge_of_isKAdmissible hk1 hkN (hu_adm xStar hxStar_U) hδ1_adm
      have hP_nn : 0 ≤ elemSymmMatrix k P :=
        ((isKAdmissibleMatrix_iff k P).mp hP_adm).2 k hk1 le_rfl
      have hδ_pos : 0 < elemSymmMatrix k (δ • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)) := by
        rw [pvElemSymm_smul, elemSymmMatrix_one_matrix]
        exact mul_pos (pow_pos hδ k) (Nat.cast_pos.mpr (Nat.choose_pos hkN))
      have hstrict : kHessianOp k u xStar < kHessianOp k v xStar := by
        simp only [kHessianOp_def]
        rw [hdecomp]
        linarith
      exact not_lt_of_ge (hop xStar hxStar_U) hstrict
    · have hxStar_fr : xStar ∈ frontier U := ⟨hxStar_cl, by rwa [hUo.interior_eq]⟩
      have hq_nonpos : q xStar ≤ 0 := by
        simp only [q, sub_zero]
        have hn : ‖xStar‖ ^ 2 ≤ R' ^ 2 :=
          sq_le_sq' (by linarith [norm_nonneg xStar, hnorm_le xStar hxStar_cl])
            (hnorm_le xStar hxStar_cl)
        nlinarith
      linarith [hbdry xStar hxStar_fr]
  have hle : uδ x₀ - v x₀ ≤ 0 := (hmax hx₀).trans hmax_le0
  have hq0_ge : -(ε / 2) ≤ q x₀ := by
    simp only [q, sub_zero]
    have hsq : (δ / 2) * R' ^ 2 = ε / 2 := by
      dsimp only [δ]; field_simp [hR'_pos.ne']
    nlinarith [sq_nonneg ‖x₀‖]
  linarith [hε]

/-- Quantitative $L^\infty$ stability estimate for classical `C²` admissible functions on a
bounded open set `U ⊆ closedBall x₀ R`. -/
theorem kHessian_classical_stability {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ n + 1)
    {x₀ : E} {R : ℝ} (hR : 0 < R) {U : Set E} (hUo : IsOpen U) (hUsub : closure U ⊆ closedBall x₀ R)
    {u v : E → ℝ} (hu_c2 : ContDiffOn ℝ 2 u U) (hu_cont : ContinuousOn u (closure U))
    (hv_c2 : ContDiffOn ℝ 2 v U) (hv_cont : ContinuousOn v (closure U))
    (hu_adm : ∀ x ∈ U, IsKAdmissibleMatrix k (euclidHessian u x))
    (hv_adm : ∀ x ∈ U, IsKAdmissibleMatrix k (euclidHessian v x))
    {C δ : ℝ} (hδ : 0 ≤ δ)
    (hop : ∀ x ∈ U, kHessianOp k v x ≤ kHessianOp k u x + δ)
    (hbdry : ∀ x ∈ frontier U, u x ≤ v x + C) :
    ∀ x ∈ closure U,
      u x ≤ v x + C + (1 / 2 : ℝ) *
        (δ / (Nat.choose (n + 1) k : ℝ)) ^ ((1 : ℝ) / k) * R ^ 2 := by
  have hch_pos : (0 : ℝ) < (Nat.choose (n + 1) k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hkN)
  set a : ℝ := (δ / (Nat.choose (n + 1) k : ℝ)) ^ ((1 : ℝ) / k)
  have ha_nn : 0 ≤ a := Real.rpow_nonneg (div_nonneg hδ hch_pos.le) _
  have ha_pow : a ^ k * (Nat.choose (n + 1) k : ℝ) = δ := by
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hrp : a ^ k = δ / (Nat.choose (n + 1) k : ℝ) := by
      dsimp only [a]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg hδ hch_pos.le),
        one_div_mul_cancel hk_ne, Real.rpow_one]
    rw [hrp, div_mul_cancel₀ _ hch_pos.ne']
  let q : E → ℝ := fun y => (a / 2) * ‖y - x₀‖ ^ 2 + (-(a / 2) * R ^ 2)
  have hq_c2 : ContDiff ℝ 2 q :=
    (contDiff_const.mul (((contDiff_norm_sq ℝ).of_le (by norm_cast)).comp
      (contDiff_id.sub contDiff_const))).add contDiff_const
  have hUb : Bornology.IsBounded U :=
    (isBounded_closedBall.subset (subset_closure.trans hUsub))
  have hcomp := kHessian_classical_comparison hk1 hkN hUo hUb
    (u := fun y => u y + q y) (v := fun y => v y + C)
    (hu_c2.add hq_c2.contDiffOn) (hu_cont.add hq_c2.continuous.continuousOn)
    (hv_c2.add contDiffOn_const) (hv_cont.add continuousOn_const)
    (fun x hx => by
      rw [hessianMatrix_add_on hUo hx hu_c2 hq_c2.contDiffOn,
        hessianMatrix_quad_sub a (-(a / 2) * R ^ 2) x₀ x]
      exact (hu_adm x hx).addPV hkN ((isKAdmissibleMatrix_one_matrix k).smulPV ha_nn))
    (fun x hx => by rw [euclidHessian_add_const]; exact hv_adm x hx)
    (fun x hx => by
      rw [kHessianOp_add_const]
      have hge := (kHessianOp_add_ge hk1 hkN hUo hx hu_c2 hq_c2.contDiffOn
        (hu_adm x hx) (by
          rw [hessianMatrix_quad_sub]; exact (isKAdmissibleMatrix_one_matrix k).smulPV ha_nn)).2
      have hq_op : kHessianOp k q x = δ := by
        rw [kHessianOp_def, hessianMatrix_quad_sub, pvElemSymm_smul,
          elemSymmMatrix_one_matrix, ha_pow]
      linarith [hop x hx])
    (fun x hx => by
      have hdist : ‖x - x₀‖ ≤ R := by
        simpa [mem_closedBall, dist_eq_norm] using hUsub (frontier_subset_closure hx)
      have hq_le0 : q x ≤ 0 := by
        simp only [q]
        have hsq : ‖x - x₀‖ ^ 2 ≤ R ^ 2 := sq_le_sq' (by linarith [norm_nonneg (x - x₀)]) hdist
        nlinarith
      linarith [hbdry x hx])
  intro x hx
  have hle := hcomp x hx
  dsimp only [q] at hle
  nlinarith [sq_nonneg ‖x - x₀‖]

/-! ### 2. Scaled and Translated Classical Ball Solver -/

/-- Scaled and translated classical `C⁴` admissible Dirichlet solver on any ball `ball x₀ R`
(`R > 0`) for smooth boundary data `φ ∈ C⁵(E)` and smooth right-hand side `g ∈ C³(E)` with
`g > 0` on `closedBall x₀ R`: produces `v ∈ C⁴(ball x₀ R) ∩ C(closedBall x₀ R)` solving
`kHessianOp k v x = (g x) ^ k` in `ball x₀ R` and `v = φ` on `sphere x₀ R`. -/
theorem exists_ball_kHessian_classical_sol_on {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ n + 1)
    {x₀ : E} {R : ℝ} (hR : 0 < R) {φ g : E → ℝ} (hφ : ContDiff ℝ 5 φ) (hg : ContDiff ℝ 3 g)
    (hg_pos : ∀ x ∈ closedBall x₀ R, 0 < g x) :
    ∃ v : E → ℝ,
      ContinuousOn v (closedBall x₀ R) ∧
      ContDiffOn ℝ 4 v (ball x₀ R) ∧
      (∀ x ∈ ball x₀ R, IsStrictKAdmPV k (euclidHessian v x)) ∧
      (∀ x ∈ ball x₀ R, kHessianOp k v x = (g x) ^ k) ∧
      (∀ q ∈ sphere x₀ R, v q = φ q) := by
  let T : E → E := fun y => x₀ + R • y
  let Tinv : E → E := fun x => R⁻¹ • (x - x₀)
  have hT_c5 : ContDiff ℝ 5 T := contDiff_const.add (contDiff_id.const_smul R)
  have hT_c3 : ContDiff ℝ 3 T := hT_c5.of_le (by norm_num)
  have hTinv_c4 : ContDiff ℝ 4 Tinv := (contDiff_id.sub contDiff_const).const_smul R⁻¹
  let φ₁ : E → ℝ := fun y => φ (T y)
  let g₁ : E → ℝ := fun y => R ^ 2 * g (T y)
  have hφ₁ : ContDiff ℝ 5 φ₁ := hφ.comp hT_c5
  have hg₁ : ContDiff ℝ 3 g₁ := contDiff_const.mul (hg.comp hT_c3)
  have hT_cl : ∀ y ∈ closedBall (0 : E) 1, T y ∈ closedBall x₀ R := fun y hy => by
    rw [mem_closedBall, dist_eq_norm, show T y - x₀ = R • y by simp [T], norm_smul,
      Real.norm_of_nonneg hR.le]
    have hy1 : ‖y‖ ≤ 1 := by simpa [mem_closedBall_zero_iff] using hy
    nlinarith
  have hg₁_pos : ∀ y ∈ closedBall (0 : E) 1, 0 < g₁ y := fun y hy =>
    mul_pos (sq_pos_of_pos hR) (hg_pos (T y) (hT_cl y hy))
  obtain ⟨v₁, hv₁_cont, hv₁_c4, hv₁_cone, hv₁_pde, hv₁_bdry⟩ :=
    exists_ball_kHessian_classical_sol hk1 hkN hφ₁ hg₁ hg₁_pos
  let v : E → ℝ := fun x => v₁ (Tinv x)
  have hTinv_cl : MapsTo Tinv (closedBall x₀ R) (closedBall (0 : E) 1) := fun x hx => by
    rw [mem_closedBall_zero_iff, show Tinv x = R⁻¹ • (x - x₀) from rfl, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hR.le)]
    have hxR : ‖x - x₀‖ ≤ R := by simpa [mem_closedBall, dist_eq_norm] using hx
    rw [inv_mul_le_iff₀ hR, mul_one]; exact hxR
  have hTinv_ball : MapsTo Tinv (ball x₀ R) (ball (0 : E) 1) := fun x hx => by
    rw [mem_ball_zero_iff, show Tinv x = R⁻¹ • (x - x₀) from rfl, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hR.le)]
    have hxR : ‖x - x₀‖ < R := by simpa [mem_ball, dist_eq_norm] using hx
    rw [inv_mul_lt_iff₀ hR, mul_one]; exact hxR
  have hTTinv : ∀ x : E, T (Tinv x) = x := fun x => by
    simp only [T, Tinv, smul_smul, mul_inv_cancel₀ hR.ne', one_smul, add_sub_cancel]
  have hv_eq_aff : v = fun x : E => v₁ ((-(R⁻¹ • x₀)) + R⁻¹ • x) := funext fun x => by
    dsimp only [v, Tinv]
    rw [smul_sub, sub_eq_add_neg, add_comm]
  have hhess : ∀ x ∈ ball x₀ R,
      euclidHessian v x = (R⁻¹ ^ 2) • euclidHessian v₁ (Tinv x) := fun x hx => by
    have heq : -(R⁻¹ • x₀) + R⁻¹ • x = Tinv x := by
      dsimp only [Tinv]; rw [smul_sub, sub_eq_add_neg]; abel
    have h1 := pv_hessian_comp_aff (u := v₁) isOpen_ball (a := -(R⁻¹ • x₀)) (r := R⁻¹)
      (y := x) (by rw [heq]; exact hTinv_ball hx) (hv₁_c4.of_le (by norm_num))
    rw [hv_eq_aff, h1, heq]
  refine ⟨v, hv₁_cont.comp hTinv_c4.continuous.continuousOn hTinv_cl,
    hv₁_c4.comp hTinv_c4.contDiffOn hTinv_ball, ?_, ?_, ?_⟩
  · intro x hx
    rw [hhess x hx]
    have hv₁_at : ContDiffAt ℝ 2 v₁ (Tinv x) :=
      (hv₁_c4.of_le (by norm_num)).contDiffAt (isOpen_ball.mem_nhds (hTinv_ball hx))
    have hstrict : IsStrictKAdmPV k (euclidHessian v₁ (Tinv x)) := by
      rw [← symMat_hessianMatrix hv₁_at]
      exact hv₁_cone (Tinv x) (hTinv_ball hx)
    have hinv_pos : 0 < R⁻¹ ^ 2 := sq_pos_of_pos (inv_pos.mpr hR)
    refine ⟨?_, fun j hj1 hjk => ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, hstrict.1]
    · rw [pvElemSymm_smul]
      exact mul_pos (pow_pos hinv_pos j) (hstrict.2 j hj1 hjk)
  · intro x hx
    rw [kHessianOp_def, hhess x hx, pvElemSymm_smul]
    have hv₁_at : ContDiffAt ℝ 2 v₁ (Tinv x) :=
      (hv₁_c4.of_le (by norm_num)).contDiffAt (isOpen_ball.mem_nhds (hTinv_ball hx))
    have hroot := hv₁_pde (Tinv x) (hTinv_ball hx)
    have hSk_pos : 0 < elemSymmMatrix k (euclidHessian v₁ (Tinv x)) := by
      rw [← symMat_hessianMatrix hv₁_at]
      exact (hv₁_cone (Tinv x) (hTinv_ball hx)).2 k hk1 le_rfl
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hSk_eq : elemSymmMatrix k (euclidHessian v₁ (Tinv x)) = (g₁ (Tinv x)) ^ k := by
      rw [← hroot, kHessianRoot_apply, symMat_hessianMatrix hv₁_at,
        ← Real.rpow_natCast, ← Real.rpow_mul hSk_pos.le, one_div_mul_cancel hk_ne, Real.rpow_one]
    rw [hSk_eq]
    simp only [g₁, hTTinv]
    rw [mul_pow, ← mul_assoc, ← mul_pow, inv_pow, inv_mul_cancel₀ (sq_pos_of_pos hR).ne',
      one_pow, one_mul]
  · intro q hq
    have hq_sph : Tinv q ∈ sphere (0 : E) 1 := by
      rw [mem_sphere_zero_iff_norm, show Tinv q = R⁻¹ • (q - x₀) from rfl, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hR.le)]
      have hqR : ‖q - x₀‖ = R := by simpa [mem_sphere, dist_eq_norm] using hq
      rw [hqR, inv_mul_cancel₀ hR.ne']
    simp only [v, hv₁_bdry (Tinv q) hq_sph, φ₁, hTTinv]

/-! ### 3. Stone–Weierstrass Smooth Approximation on Compact Sets -/

/-- Uniform approximation of any continuous function on a compact set `K ⊆ ℝ^{n+1}` by a global
`C^∞` function. -/
theorem exists_contDiff_approx_compact {K : Set E} (hK : IsCompact K) {f : E → ℝ}
    (hf : ContinuousOn f K) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) g ∧ ∀ x ∈ K, |g x - f x| < ε := by
  let smoothAlg : Subalgebra ℝ C(E, ℝ) :=
    { carrier := {h : C(E, ℝ) | ContDiff ℝ (⊤ : ℕ∞) h}
      mul_mem' := fun {a b} ha hb => by
        change ContDiff ℝ (⊤ : ℕ∞) (fun x => a x * b x); exact ha.mul hb
      one_mem' := by change ContDiff ℝ (⊤ : ℕ∞) (fun _ : E => (1 : ℝ)); exact contDiff_const
      add_mem' := fun {a b} ha hb => by
        change ContDiff ℝ (⊤ : ℕ∞) (fun x => a x + b x); exact ha.add hb
      zero_mem' := by change ContDiff ℝ (⊤ : ℕ∞) (fun _ : E => (0 : ℝ)); exact contDiff_const
      algebraMap_mem' := fun c => by
        change ContDiff ℝ (⊤ : ℕ∞) (fun _ : E => c)
        exact contDiff_const }
  let restrictK : C(E, ℝ) →⋆ₐ[ℝ] C(K, ℝ) :=
    ContinuousMap.compStarAlgHom' ℝ ℝ ⟨Subtype.val, continuous_subtype_val⟩
  let AK : Subalgebra ℝ C(K, ℝ) := Subalgebra.map restrictK smoothAlg
  have hsep : AK.SeparatesPoints := by
    intro ⟨x, hx⟩ ⟨y, hy⟩ hxy
    have hne : x ≠ y := fun h => hxy (Subtype.ext h)
    have hcoord : ∃ i : Fin (n + 1), x i ≠ y i := by
      by_contra hall
      push Not at hall
      exact hne (by ext i; exact hall i)
    rcases hcoord with ⟨i, hi⟩
    let pi : C(E, ℝ) :=
      ⟨EuclideanSpace.proj (𝕜 := ℝ) i, (EuclideanSpace.proj (𝕜 := ℝ) i).continuous⟩
    have hpi_mem : pi ∈ smoothAlg := by
      change ContDiff ℝ (⊤ : ℕ∞) (EuclideanSpace.proj (𝕜 := ℝ) i)
      exact (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
    refine ⟨⇑(restrictK pi), ⟨restrictK pi, Subalgebra.mem_map.mpr ⟨pi, hpi_mem, rfl⟩, rfl⟩, ?_⟩
    simpa [restrictK, pi] using hi
  obtain ⟨⟨gK, hgK_mem⟩, hg_approx⟩ :=
    @ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints K _
      (isCompact_iff_compactSpace.mp hK) AK hsep (K.domRestrict f) hf.domRestrict ε hε
  obtain ⟨g, hg_mem, hg_eq⟩ := Subalgebra.mem_map.mp hgK_mem
  refine ⟨g, hg_mem, fun x hx => ?_⟩
  have hval : g x = gK ⟨x, hx⟩ := by
    rw [← hg_eq]; rfl
  simpa [Real.norm_eq_abs, hval] using hg_approx ⟨x, hx⟩

/-- Strictly positive smooth uniform approximation of any nonnegative continuous function on a
compact set `K ⊆ ℝ^{n+1}`. -/
theorem exists_contDiff_approx_compact_pos {K : Set E} (hK : IsCompact K) {f : E → ℝ}
    (hf : ContinuousOn f K) (hf_nn : ∀ x ∈ K, 0 ≤ f x) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) g ∧ ∀ x ∈ K, 0 < g x ∧ |g x - f x| < ε := by
  have hf' : ContinuousOn (fun x => f x + ε / 2) K := hf.add continuousOn_const
  obtain ⟨g, hg_cd, hg_approx⟩ := exists_contDiff_approx_compact hK hf' (half_pos hε)
  refine ⟨g, hg_cd, fun x hx => ?_⟩
  have h1 := abs_lt.mp (hg_approx x hx)
  refine ⟨by linarith [hf_nn x hx], abs_lt.mpr ⟨by linarith, by linarith⟩⟩

/-- Strictly positive smooth approximation of `f^{1/k}` so that `|(g x)^k - f x| < ε` on a
compact set `K ⊆ ℝ^{n+1}`. -/
theorem exists_contDiff_pow_approx_compact {k : ℕ} (hk1 : 1 ≤ k) {K : Set E} (hK : IsCompact K)
    {f : E → ℝ} (hf : ContinuousOn f K) (hf_nn : ∀ x ∈ K, 0 ≤ f x) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) g ∧
      ∀ x ∈ K, 0 < g x ∧ |(g x) ^ k - f x| < ε := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let r : E → ℝ := fun x => (f x) ^ ((1 : ℝ) / k)
  have hr_cont : ContinuousOn r K :=
    (Real.continuous_rpow_const (by positivity)).comp_continuousOn hf
  have hr_nn : ∀ x ∈ K, 0 ≤ r x := fun x hx => Real.rpow_nonneg (hf_nn x hx) _
  have hr_pow : ∀ x ∈ K, (r x) ^ k = f x := fun x hx => by
    dsimp only [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hf_nn x hx), one_div_mul_cancel hk_ne, Real.rpow_one]
  obtain ⟨M₀, hM₀⟩ := hK.exists_bound_of_continuousOn hr_cont
  set M : ℝ := max M₀ 0 + 1
  have hM_pos : 0 < M := by positivity
  have hr_le : ∀ x ∈ K, r x ≤ M - 1 := fun x hx => by
    have h := hM₀ x hx
    rw [Real.norm_eq_abs] at h
    have hle := (le_abs_self (r x)).trans (h.trans (le_max_left M₀ 0))
    dsimp only [M]
    linarith
  set δ : ℝ := min 1 (ε / ((k : ℝ) * M ^ (k - 1) + 1))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos hε (by positivity))
  obtain ⟨g, hg_cd, hg_approx⟩ := exists_contDiff_approx_compact_pos hK hr_cont hr_nn hδ_pos
  refine ⟨g, hg_cd, fun x hx => ⟨(hg_approx x hx).1, ?_⟩⟩
  have hdiff : |g x - r x| < δ := (hg_approx x hx).2
  have hg_le : g x ≤ M := by
    have h1 := (abs_lt.mp hdiff).2
    have h2 : δ ≤ 1 := min_le_left _ _
    linarith [hr_le x hx]
  have hr_leM : r x ≤ M := by linarith [hr_le x hx]
  have hpow_lip : |(g x) ^ k - (r x) ^ k| ≤ ((k : ℝ) * M ^ (k - 1)) * |g x - r x| := by
    have hsub : (g x) ^ k - (r x) ^ k =
        (g x - r x) * ∑ j ∈ Finset.range k, (g x) ^ j * (r x) ^ (k - 1 - j) := by
      rw [mul_comm, geom_sum₂_mul]
    rw [hsub, abs_mul, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    calc |∑ j ∈ Finset.range k, (g x) ^ j * (r x) ^ (k - 1 - j)|
        ≤ ∑ j ∈ Finset.range k, |(g x) ^ j * (r x) ^ (k - 1 - j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range k, M ^ (k - 1) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hj_lt : j < k := Finset.mem_range.mp hj
          rw [abs_of_nonneg (mul_nonneg (pow_nonneg (hg_approx x hx).1.le j)
            (pow_nonneg (hr_nn x hx) _))]
          calc (g x) ^ j * (r x) ^ (k - 1 - j)
              ≤ M ^ j * M ^ (k - 1 - j) :=
                mul_le_mul (pow_le_pow_left₀ (hg_approx x hx).1.le hg_le j)
                  (pow_le_pow_left₀ (hr_nn x hx) hr_leM _) (pow_nonneg (hr_nn x hx) _)
                  (pow_nonneg hM_pos.le j)
            _ = M ^ (j + (k - 1 - j)) := (pow_add M j (k - 1 - j)).symm
            _ = M ^ (k - 1) := by congr 1; omega
      _ = (k : ℝ) * M ^ (k - 1) := by simp
  rw [← hr_pow x hx]
  have hδ_le : δ ≤ ε / ((k : ℝ) * M ^ (k - 1) + 1) := min_le_right _ _
  have hden_pos : 0 < (k : ℝ) * M ^ (k - 1) + 1 := by positivity
  calc |(g x) ^ k - (r x) ^ k|
      ≤ ((k : ℝ) * M ^ (k - 1)) * |g x - r x| := hpow_lip
    _ < ((k : ℝ) * M ^ (k - 1) + 1) * δ := by
        nlinarith [abs_nonneg (g x - r x), hdiff, hδ_pos]
    _ ≤ ((k : ℝ) * M ^ (k - 1) + 1) * (ε / ((k : ℝ) * M ^ (k - 1) + 1)) :=
        mul_le_mul_of_nonneg_left hδ_le hden_pos.le
    _ = ε := mul_div_cancel₀ ε hden_pos.ne'

/-! ### 4. Continuous Viscosity Dirichlet Solver on Balls -/

/-- Specification of the unique continuous viscosity Dirichlet solution `v` of `F_k[v] = f` in
`ball x₀ R` with `v = φ` on `sphere x₀ R`: `v` is continuous on `closedBall x₀ R`, agrees with `φ`
on `sphere x₀ R`, and is uniformly approximable by classical `C⁴` strictly `k`-admissible
solutions of `F_k[w] = (g')^k` with `w = φ'` on `sphere x₀ R`. -/
def IsBallKHessianSol (k : ℕ) (x₀ : E) (R : ℝ) (φ f v : E → ℝ) : Prop :=
  ContinuousOn v (closedBall x₀ R) ∧
  (∀ q ∈ sphere x₀ R, v q = φ q) ∧
  ∀ ε : ℝ, 0 < ε →
    ∃ (φ' g' w : E → ℝ),
      ContDiff ℝ 5 φ' ∧ ContDiff ℝ 3 g' ∧
      (∀ x ∈ closedBall x₀ R, 0 < g' x) ∧
      ContinuousOn w (closedBall x₀ R) ∧
      ContDiffOn ℝ 4 w (ball x₀ R) ∧
      (∀ x ∈ ball x₀ R, IsStrictKAdmPV k (euclidHessian w x)) ∧
      (∀ x ∈ ball x₀ R, kHessianOp k w x = (g' x) ^ k) ∧
      (∀ q ∈ sphere x₀ R, w q = φ' q) ∧
      (∀ x ∈ closedBall x₀ R, |φ' x - φ x| < ε ∧ |(g' x) ^ k - f x| < ε ∧ |w x - v x| < ε)

/-- Specification equivalence for `IsBallKHessianSol`. -/
theorem isBallKHessianSol_iff {k : ℕ} {x₀ : E} {R : ℝ} {φ f v : E → ℝ} :
    IsBallKHessianSol k x₀ R φ f v ↔
      ContinuousOn v (closedBall x₀ R) ∧
      (∀ q ∈ sphere x₀ R, v q = φ q) ∧
      ∀ ε : ℝ, 0 < ε →
        ∃ (φ' g' w : E → ℝ),
          ContDiff ℝ 5 φ' ∧ ContDiff ℝ 3 g' ∧
          (∀ x ∈ closedBall x₀ R, 0 < g' x) ∧
          ContinuousOn w (closedBall x₀ R) ∧
          ContDiffOn ℝ 4 w (ball x₀ R) ∧
          (∀ x ∈ ball x₀ R, IsStrictKAdmPV k (euclidHessian w x)) ∧
          (∀ x ∈ ball x₀ R, kHessianOp k w x = (g' x) ^ k) ∧
          (∀ q ∈ sphere x₀ R, w q = φ' q) ∧
          (∀ x ∈ closedBall x₀ R,
            |φ' x - φ x| < ε ∧ |(g' x) ^ k - f x| < ε ∧ |w x - v x| < ε) := by
  rfl

/-- Quantitative stability between any two solutions satisfying `IsBallKHessianSol`. -/
theorem isBallKHessianSol_le_add {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ n + 1)
    {x₀ : E} {R : ℝ} (hR : 0 < R) {φ₁ f₁ v₁ φ₂ f₂ v₂ : E → ℝ}
    (hv₁ : IsBallKHessianSol k x₀ R φ₁ f₁ v₁) (hv₂ : IsBallKHessianSol k x₀ R φ₂ f₂ v₂)
    {C δ : ℝ} (hδ : 0 ≤ δ)
    (hf : ∀ x ∈ ball x₀ R, f₂ x ≤ f₁ x + δ)
    (hφ : ∀ q ∈ sphere x₀ R, φ₁ q ≤ φ₂ q + C) :
    ∀ x ∈ closedBall x₀ R,
      v₁ x ≤ v₂ x + C + (1 / 2 : ℝ) *
        (δ / (Nat.choose (n + 1) k : ℝ)) ^ ((1 : ℝ) / k) * R ^ 2 := by
  have hch_pos : (0 : ℝ) < (Nat.choose (n + 1) k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hkN)
  have hcont_err : Continuous (fun t : ℝ =>
      (1 / 2 : ℝ) * (t / (Nat.choose (n + 1) k : ℝ)) ^ ((1 : ℝ) / k) * R ^ 2) :=
    (continuous_const.mul ((Real.continuous_rpow_const (by positivity)).comp
      (continuous_id.div_const _))).mul continuous_const
  intro x hx
  have hbound : ∀ ε : ℝ, 0 < ε →
      v₁ x ≤ v₂ x + C + 4 * ε + (1 / 2 : ℝ) *
        ((δ + 2 * ε) / (Nat.choose (n + 1) k : ℝ)) ^ ((1 : ℝ) / k) * R ^ 2 := fun ε hε => by
    obtain ⟨φ₁', g₁', w₁, _, _, _, hw₁_cont, hw₁_c4, hw₁_adm, hw₁_pde, hw₁_bdry, hw₁_app⟩ :=
      hv₁.2.2 ε hε
    obtain ⟨φ₂', g₂', w₂, _, _, _, hw₂_cont, hw₂_c4, hw₂_adm, hw₂_pde, hw₂_bdry, hw₂_app⟩ :=
      hv₂.2.2 ε hε
    have hcl : closure (ball x₀ R) = closedBall x₀ R := closure_ball x₀ hR.ne'
    have hfr : frontier (ball x₀ R) = sphere x₀ R := frontier_ball x₀ hR.ne'
    have hstab := kHessian_classical_stability hk1 hkN hR isOpen_ball (by rw [hcl])
      (hw₁_c4.of_le (by norm_num)) (by rwa [hcl])
      (hw₂_c4.of_le (by norm_num)) (by rwa [hcl])
      (fun y hy => (hw₁_adm y hy).isKAdmissible)
      (fun y hy => (hw₂_adm y hy).isKAdmissible)
      (C := C + 2 * ε) (δ := δ + 2 * ε) (by linarith)
      (fun y hy => by
        rw [hw₁_pde y hy, hw₂_pde y hy]
        have h1 := abs_lt.mp (hw₁_app y (ball_subset_closedBall hy)).2.1
        have h2 := abs_lt.mp (hw₂_app y (ball_subset_closedBall hy)).2.1
        linarith [hf y hy])
      (fun q hq => by
        rw [hfr] at hq
        rw [hw₁_bdry q hq, hw₂_bdry q hq]
        have h1 := abs_lt.mp (hw₁_app q (sphere_subset_closedBall hq)).1
        have h2 := abs_lt.mp (hw₂_app q (sphere_subset_closedBall hq)).1
        linarith [hφ q hq])
      x (by rwa [hcl])
    have hx1 := abs_lt.mp (hw₁_app x hx).2.2
    have hx2 := abs_lt.mp (hw₂_app x hx).2.2
    linarith
  have hlim : Tendsto (fun t : ℝ => v₂ x + C + 4 * t + (1 / 2 : ℝ) *
        ((δ + 2 * t) / (Nat.choose (n + 1) k : ℝ)) ^ ((1 : ℝ) / k) * R ^ 2)
      (𝓝[>] 0)
      (𝓝 (v₂ x + C + (1 / 2 : ℝ) *
        (δ / (Nat.choose (n + 1) k : ℝ)) ^ ((1 : ℝ) / k) * R ^ 2)) := by
    have h1 : Tendsto (fun t : ℝ => v₂ x + C + 4 * t) (𝓝[>] 0) (𝓝 (v₂ x + C)) := by
      have hc : Continuous (fun t : ℝ => v₂ x + C + 4 * t) :=
        continuous_const.add (continuous_const.mul continuous_id)
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun t : ℝ => (1 / 2 : ℝ) *
          ((δ + 2 * t) / (Nat.choose (n + 1) k : ℝ)) ^ ((1 : ℝ) / k) * R ^ 2)
        (𝓝[>] 0)
        (𝓝 ((1 / 2 : ℝ) * (δ / (Nat.choose (n + 1) k : ℝ)) ^ ((1 : ℝ) / k) * R ^ 2)) := by
      have hc : Continuous (fun t : ℝ => δ + 2 * t) :=
        continuous_const.add (continuous_const.mul continuous_id)
      have h0 : Tendsto (fun t : ℝ => δ + 2 * t) (𝓝[>] 0) (𝓝 δ) := by
        simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      exact (hcont_err.tendsto δ).comp h0
    simpa [add_assoc] using h1.add h2
  exact ge_of_tendsto hlim (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht => hbound t ht)

/-- Existence of a continuous viscosity Dirichlet solution on `ball x₀ R` for continuous boundary
data `φ` and continuous nonnegative right-hand side `f`. -/
theorem exists_isBallKHessianSol {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ n + 1)
    {x₀ : E} {R : ℝ} (hR : 0 < R) {φ f : E → ℝ}
    (hφ : ContinuousOn φ (closedBall x₀ R)) (hf : ContinuousOn f (closedBall x₀ R))
    (hf_nn : ∀ x ∈ closedBall x₀ R, 0 ≤ f x) :
    ∃ v : E → ℝ, IsBallKHessianSol k x₀ R φ f v := by
  have hcl : closure (ball x₀ R) = closedBall x₀ R := closure_ball x₀ hR.ne'
  have hfr : frontier (ball x₀ R) = sphere x₀ R := frontier_ball x₀ hR.ne'
  have hK : IsCompact (closedBall x₀ R) := isCompact_closedBall x₀ R
  have hex_seq : ∀ m : ℕ, ∃ (φm gm wm : E → ℝ),
      ContDiff ℝ 5 φm ∧ ContDiff ℝ 3 gm ∧
      (∀ x ∈ closedBall x₀ R, 0 < gm x) ∧
      ContinuousOn wm (closedBall x₀ R) ∧
      ContDiffOn ℝ 4 wm (ball x₀ R) ∧
      (∀ x ∈ ball x₀ R, IsStrictKAdmPV k (euclidHessian wm x)) ∧
      (∀ x ∈ ball x₀ R, kHessianOp k wm x = (gm x) ^ k) ∧
      (∀ q ∈ sphere x₀ R, wm q = φm q) ∧
      (∀ x ∈ closedBall x₀ R, |φm x - φ x| < 1 / ((m : ℝ) + 1) ∧
        |(gm x) ^ k - f x| < 1 / ((m : ℝ) + 1)) := fun m => by
    have hε : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    obtain ⟨φm, hφm_cd, hφm_app⟩ := exists_contDiff_approx_compact hK hφ hε
    obtain ⟨gm, hgm_cd, hgm_app⟩ := exists_contDiff_pow_approx_compact hk1 hK hf hf_nn hε
    obtain ⟨wm, hwm_cont, hwm_c4, hwm_adm, hwm_pde, hwm_bdry⟩ :=
      exists_ball_kHessian_classical_sol_on hk1 hkN hR
        (hφm_cd.of_le (by norm_cast)) (hgm_cd.of_le (by norm_cast))
        (fun x hx => (hgm_app x hx).1)
    exact ⟨φm, gm, wm, hφm_cd.of_le (by norm_cast), hgm_cd.of_le (by norm_cast),
      fun x hx => (hgm_app x hx).1, hwm_cont, hwm_c4, hwm_adm, hwm_pde, hwm_bdry,
      fun x hx => ⟨hφm_app x hx, (hgm_app x hx).2⟩⟩
  choose φSeq gSeq wSeq hφ_c5 hg_c3 hg_pos hw_cont hw_c4 hw_adm hw_pde hw_bdry happ using hex_seq
  have hch_pos : (0 : ℝ) < (Nat.choose (n + 1) k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hkN)
  have hdiff_bound : ∀ m₁ m₂ : ℕ, ∀ x ∈ closedBall x₀ R,
      |wSeq m₁ x - wSeq m₂ x| ≤
        (1 / ((m₁ : ℝ) + 1) + 1 / ((m₂ : ℝ) + 1)) +
        (1 / 2 : ℝ) * ((1 / ((m₁ : ℝ) + 1) + 1 / ((m₂ : ℝ) + 1)) /
          (Nat.choose (n + 1) k : ℝ)) ^ ((1 : ℝ) / k) * R ^ 2 := by
    intro m₁ m₂ x hx
    have h12 : ∀ a b : ℕ, wSeq a x ≤ wSeq b x +
        (1 / ((a : ℝ) + 1) + 1 / ((b : ℝ) + 1)) +
        (1 / 2 : ℝ) * ((1 / ((a : ℝ) + 1) + 1 / ((b : ℝ) + 1)) /
          (Nat.choose (n + 1) k : ℝ)) ^ ((1 : ℝ) / k) * R ^ 2 := fun a b =>
      kHessian_classical_stability hk1 hkN hR isOpen_ball (by rw [hcl])
        ((hw_c4 a).of_le (by norm_num)) (by rw [hcl]; exact hw_cont a)
        ((hw_c4 b).of_le (by norm_num)) (by rw [hcl]; exact hw_cont b)
        (fun y hy => (hw_adm a y hy).isKAdmissible)
        (fun y hy => (hw_adm b y hy).isKAdmissible)
        (C := 1 / ((a : ℝ) + 1) + 1 / ((b : ℝ) + 1))
        (δ := 1 / ((a : ℝ) + 1) + 1 / ((b : ℝ) + 1)) (by positivity)
        (fun y hy => by
          rw [hw_pde a y hy, hw_pde b y hy]
          have ha := abs_lt.mp (happ a y (ball_subset_closedBall hy)).2
          have hb := abs_lt.mp (happ b y (ball_subset_closedBall hy)).2
          linarith)
        (fun q hq => by
          rw [hfr] at hq
          rw [hw_bdry a q hq, hw_bdry b q hq]
          have ha := abs_lt.mp (happ a q (sphere_subset_closedBall hq)).1
          have hb := abs_lt.mp (happ b q (sphere_subset_closedBall hq)).1
          linarith)
        x (by rw [hcl]; exact hx)
    have hA := h12 m₁ m₂
    have hB := h12 m₂ m₁
    rw [add_comm (1 / ((m₂ : ℝ) + 1))] at hB
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hη_lim : Tendsto (fun m : ℕ =>
      (2 / ((m : ℝ) + 1)) + (1 / 2 : ℝ) *
        ((2 / ((m : ℝ) + 1)) / (Nat.choose (n + 1) k : ℝ)) ^ ((1 : ℝ) / k) * R ^ 2)
      atTop (𝓝 0) := by
    have hinv : Tendsto (fun m : ℕ => (2 : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hcont : Continuous (fun t : ℝ =>
        t + (1 / 2 : ℝ) * (t / (Nat.choose (n + 1) k : ℝ)) ^ ((1 : ℝ) / k) * R ^ 2) :=
      continuous_id.add ((continuous_const.mul ((Real.continuous_rpow_const (by positivity)).comp
        (continuous_id.div_const _))).mul continuous_const)
    have h0 : (0 : ℝ) + (1 / 2 : ℝ) *
        ((0 : ℝ) / (Nat.choose (n + 1) k : ℝ)) ^ ((1 : ℝ) / k) * R ^ 2 = 0 := by
      have hk_ne : ((1 : ℝ) / k) ≠ 0 := one_div_ne_zero (Nat.cast_ne_zero.mpr (by omega))
      simp only [zero_div, Real.zero_rpow hk_ne, mul_zero, zero_mul, add_zero]
    exact h0 ▸ (hcont.tendsto 0).comp hinv
  have hmono_bound : ∀ {m₁ m₂ : ℕ}, m₁ ≤ m₂ → ∀ x ∈ closedBall x₀ R,
      |wSeq m₁ x - wSeq m₂ x| ≤ (2 / ((m₁ : ℝ) + 1)) + (1 / 2 : ℝ) *
        ((2 / ((m₁ : ℝ) + 1)) / (Nat.choose (n + 1) k : ℝ)) ^ ((1 : ℝ) / k) * R ^ 2 := by
    intro m₁ m₂ hm x hx
    have h12 : (1 : ℝ) / ((m₂ : ℝ) + 1) ≤ 1 / ((m₁ : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hm 1)
    have hsum : 1 / ((m₁ : ℝ) + 1) + 1 / ((m₂ : ℝ) + 1) ≤ 2 / ((m₁ : ℝ) + 1) := by
      have h2 : (2 : ℝ) / ((m₁ : ℝ) + 1) = 1 / ((m₁ : ℝ) + 1) + 1 / ((m₁ : ℝ) + 1) := by ring
      linarith
    have hrp : ((1 / ((m₁ : ℝ) + 1) + 1 / ((m₂ : ℝ) + 1)) / (Nat.choose (n + 1) k : ℝ)) ^
          ((1 : ℝ) / k) ≤
        ((2 / ((m₁ : ℝ) + 1)) / (Nat.choose (n + 1) k : ℝ)) ^ ((1 : ℝ) / k) :=
      Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right hsum hch_pos.le) (by positivity)
    have hbd := hdiff_bound m₁ m₂ x hx
    nlinarith [sq_nonneg R]
  have hcauchy : ∀ x ∈ closedBall x₀ R, CauchySeq (fun m => wSeq m x) := fun x hx => by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hη_lim) ε hε
    refine ⟨N, fun a ha b hb => ?_⟩
    rw [Real.dist_eq]
    have hN' : (2 / ((N : ℝ) + 1)) + (1 / 2 : ℝ) *
        ((2 / ((N : ℝ) + 1)) / (Nat.choose (n + 1) k : ℝ)) ^ ((1 : ℝ) / k) * R ^ 2 < ε := by
      have h := hN N le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
      exact h
    rcases le_total a b with hab | hba
    · have h1 := hmono_bound hab x hx
      have h2 : (2 / ((a : ℝ) + 1)) + (1 / 2 : ℝ) *
          ((2 / ((a : ℝ) + 1)) / (Nat.choose (n + 1) k : ℝ)) ^ ((1 : ℝ) / k) * R ^ 2 ≤
          (2 / ((N : ℝ) + 1)) + (1 / 2 : ℝ) *
          ((2 / ((N : ℝ) + 1)) / (Nat.choose (n + 1) k : ℝ)) ^ ((1 : ℝ) / k) * R ^ 2 := by
        have haN : (2 : ℝ) / ((a : ℝ) + 1) ≤ 2 / ((N : ℝ) + 1) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity)
            (by exact_mod_cast Nat.add_le_add_right ha 1)
        have hrp := Real.rpow_le_rpow (by positivity)
          (div_le_div_of_nonneg_right haN hch_pos.le) (by positivity : (0 : ℝ) ≤ (1 : ℝ) / k)
        nlinarith [sq_nonneg R]
      linarith
    · rw [abs_sub_comm]
      have h1 := hmono_bound hba x hx
      have h2 : (2 / ((b : ℝ) + 1)) + (1 / 2 : ℝ) *
          ((2 / ((b : ℝ) + 1)) / (Nat.choose (n + 1) k : ℝ)) ^ ((1 : ℝ) / k) * R ^ 2 ≤
          (2 / ((N : ℝ) + 1)) + (1 / 2 : ℝ) *
          ((2 / ((N : ℝ) + 1)) / (Nat.choose (n + 1) k : ℝ)) ^ ((1 : ℝ) / k) * R ^ 2 := by
        have hbN : (2 : ℝ) / ((b : ℝ) + 1) ≤ 2 / ((N : ℝ) + 1) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity)
            (by exact_mod_cast Nat.add_le_add_right hb 1)
        have hrp := Real.rpow_le_rpow (by positivity)
          (div_le_div_of_nonneg_right hbN hch_pos.le) (by positivity : (0 : ℝ) ≤ (1 : ℝ) / k)
        nlinarith [sq_nonneg R]
      linarith
  let v : E → ℝ := fun x => limUnder atTop (fun m => wSeq m x)
  have hv_lim : ∀ x ∈ closedBall x₀ R, Tendsto (fun m => wSeq m x) atTop (𝓝 (v x)) := fun x hx =>
    tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (hcauchy x hx))
  have hv_unif_bd : ∀ m : ℕ, ∀ x ∈ closedBall x₀ R,
      |wSeq m x - v x| ≤ (2 / ((m : ℝ) + 1)) + (1 / 2 : ℝ) *
        ((2 / ((m : ℝ) + 1)) / (Nat.choose (n + 1) k : ℝ)) ^ ((1 : ℝ) / k) * R ^ 2 := by
    intro m x hx
    have ht : Tendsto (fun j => |wSeq m x - wSeq j x|) atTop (𝓝 |wSeq m x - v x|) :=
      (continuous_abs.tendsto _).comp (tendsto_const_nhds.sub (hv_lim x hx))
    exact le_of_tendsto ht (Filter.eventually_atTop.mpr ⟨m, fun j hj => hmono_bound hj x hx⟩)
  have hv_unif : TendstoUniformlyOn wSeq v atTop (closedBall x₀ R) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hη_lim) ε hε
    refine Filter.eventually_atTop.mpr ⟨N, fun m hm x hx => ?_⟩
    rw [Real.dist_eq, abs_sub_comm]
    have hNm : (2 / ((m : ℝ) + 1)) + (1 / 2 : ℝ) *
        ((2 / ((m : ℝ) + 1)) / (Nat.choose (n + 1) k : ℝ)) ^ ((1 : ℝ) / k) * R ^ 2 < ε := by
      have h := hN m hm
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
      exact h
    exact (hv_unif_bd m x hx).trans_lt hNm
  refine ⟨v, hv_unif.continuousOn (Filter.Eventually.of_forall hw_cont).frequently, ?_, ?_⟩
  · intro q hq
    have hq_cl : q ∈ closedBall x₀ R := sphere_subset_closedBall hq
    have h1 : Tendsto (fun m => wSeq m q) atTop (𝓝 (v q)) := hv_lim q hq_cl
    have h2 : Tendsto (fun m => wSeq m q) atTop (𝓝 (φ q)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      refine ⟨N, fun m hm => ?_⟩
      rw [hw_bdry m q hq, Real.dist_eq]
      have hle : (1 : ℝ) / ((m : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hm 1)
      exact (happ m q hq_cl).1.trans (hle.trans_lt hN)
    exact tendsto_nhds_unique h1 h2
  · intro ε hε
    obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hη_lim) ε hε
    obtain ⟨N₂, hN₂⟩ := exists_nat_one_div_lt hε
    set m : ℕ := max N₁ N₂
    refine ⟨φSeq m, gSeq m, wSeq m, hφ_c5 m, hg_c3 m, hg_pos m, hw_cont m, hw_c4 m,
      hw_adm m, hw_pde m, hw_bdry m, fun x hx => ?_⟩
    have hm2 : (1 : ℝ) / ((m : ℝ) + 1) < ε :=
      (one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right (le_max_right N₁ N₂) 1)).trans_lt hN₂
    have hm1 : (2 / ((m : ℝ) + 1)) + (1 / 2 : ℝ) *
        ((2 / ((m : ℝ) + 1)) / (Nat.choose (n + 1) k : ℝ)) ^ ((1 : ℝ) / k) * R ^ 2 < ε := by
      have h := hN₁ m (le_max_left N₁ N₂)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
      exact h
    exact ⟨(happ m x hx).1.trans hm2, (happ m x hx).2.trans hm2,
      (hv_unif_bd m x hx).trans_lt hm1⟩

/-- The canonical continuous viscosity Dirichlet solution of `F_k[v] = f` in `ball x₀ R` with
`v = φ` on `sphere x₀ R`. -/
def ballKHessianSol (k : ℕ) (x₀ : E) (R : ℝ) (φ f : E → ℝ) : E → ℝ :=
  @dite _
    (1 ≤ k ∧ k ≤ n + 1 ∧ 0 < R ∧ ContinuousOn φ (closedBall x₀ R) ∧
      ContinuousOn f (closedBall x₀ R) ∧ ∀ x ∈ closedBall x₀ R, 0 ≤ f x)
    (Classical.propDecidable _)
    (fun h =>
      (exists_isBallKHessianSol h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2).choose)
    (fun _ => 0)

theorem isBallKHessianSol_ballKHessianSol {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ n + 1)
    {x₀ : E} {R : ℝ} (hR : 0 < R) {φ f : E → ℝ}
    (hφ : ContinuousOn φ (closedBall x₀ R)) (hf : ContinuousOn f (closedBall x₀ R))
    (hf_nn : ∀ x ∈ closedBall x₀ R, 0 ≤ f x) :
    IsBallKHessianSol k x₀ R φ f (ballKHessianSol k x₀ R φ f) := by
  unfold ballKHessianSol
  split_ifs with h
  · exact (exists_isBallKHessianSol hk1 hkN hR hφ hf hf_nn).choose_spec
  · exact absurd ⟨hk1, hkN, hR, hφ, hf, hf_nn⟩ h

theorem isBallKHessianSol_unique {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ n + 1)
    {x₀ : E} {R : ℝ} (hR : 0 < R) {φ f v₁ v₂ : E → ℝ}
    (hv₁ : IsBallKHessianSol k x₀ R φ f v₁) (hv₂ : IsBallKHessianSol k x₀ R φ f v₂) :
    ∀ x ∈ closedBall x₀ R, v₁ x = v₂ x := by
  have hk_ne : ((1 : ℝ) / k) ≠ 0 := one_div_ne_zero (Nat.cast_ne_zero.mpr (by omega))
  intro x hx
  have h1 := isBallKHessianSol_le_add hk1 hkN hR hv₁ hv₂ (C := 0) (δ := 0) le_rfl
    (fun y _ => by linarith) (fun q _ => by linarith) x hx
  have h2 := isBallKHessianSol_le_add hk1 hkN hR hv₂ hv₁ (C := 0) (δ := 0) le_rfl
    (fun y _ => by linarith) (fun q _ => by linarith) x hx
  simp only [add_zero, zero_div, Real.zero_rpow hk_ne, mul_zero, zero_mul] at h1 h2
  linarith

/-- Monotonicity of `IsBallKHessianSol`: larger boundary data and smaller right-hand side yield a
larger solution. -/
theorem isBallKHessianSol_mono {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ n + 1)
    {x₀ : E} {R : ℝ} (hR : 0 < R) {φ₁ f₁ v₁ φ₂ f₂ v₂ : E → ℝ}
    (hv₁ : IsBallKHessianSol k x₀ R φ₁ f₁ v₁) (hv₂ : IsBallKHessianSol k x₀ R φ₂ f₂ v₂)
    (hf : ∀ x ∈ ball x₀ R, f₂ x ≤ f₁ x) (hφ : ∀ q ∈ sphere x₀ R, φ₁ q ≤ φ₂ q) :
    ∀ x ∈ closedBall x₀ R, v₁ x ≤ v₂ x := by
  have hk_ne : ((1 : ℝ) / k) ≠ 0 := one_div_ne_zero (Nat.cast_ne_zero.mpr (by omega))
  intro x hx
  have h := isBallKHessianSol_le_add hk1 hkN hR hv₁ hv₂ (C := 0) (δ := 0) le_rfl
    (fun y hy => by linarith [hf y hy]) (fun q hq => by linarith [hφ q hq]) x hx
  simp only [add_zero, zero_div, Real.zero_rpow hk_ne, mul_zero, zero_mul] at h
  exact h

/-- Comparison of a continuous ball solution against a `C²` admissible supersolution. -/
theorem isBallKHessianSol_le_classical {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ n + 1)
    {x₀ : E} {R : ℝ} (hR : 0 < R) {φ f v u : E → ℝ}
    (hv : IsBallKHessianSol k x₀ R φ f v)
    (hu_c2 : ContDiffOn ℝ 2 u (ball x₀ R)) (hu_cont : ContinuousOn u (closedBall x₀ R))
    (hu_adm : ∀ x ∈ ball x₀ R, IsKAdmissibleMatrix k (euclidHessian u x))
    (hu_op : ∀ x ∈ ball x₀ R, kHessianOp k u x ≤ f x)
    (hbdry : ∀ q ∈ sphere x₀ R, φ q ≤ u q) :
    ∀ x ∈ closedBall x₀ R, v x ≤ u x := by
  have hcl : closure (ball x₀ R) = closedBall x₀ R := closure_ball x₀ hR.ne'
  have hfr : frontier (ball x₀ R) = sphere x₀ R := frontier_ball x₀ hR.ne'
  have hch_pos : (0 : ℝ) < (Nat.choose (n + 1) k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hkN)
  have hk_ne : ((1 : ℝ) / k) ≠ 0 := one_div_ne_zero (Nat.cast_ne_zero.mpr (by omega))
  intro x hx
  have hbd : ∀ ε : ℝ, 0 < ε → v x ≤ u x + 2 * ε + (1 / 2 : ℝ) *
      (ε / (Nat.choose (n + 1) k : ℝ)) ^ ((1 : ℝ) / k) * R ^ 2 := fun ε hε => by
    obtain ⟨φ', g', w, _, _, _, hw_cont, hw_c4, hw_adm, hw_pde, hw_bdry, hw_app⟩ := hv.2.2 ε hε
    have hstab := kHessian_classical_stability hk1 hkN hR isOpen_ball (by rw [hcl])
      (hw_c4.of_le (by norm_num)) (by rwa [hcl]) hu_c2 (by rwa [hcl])
      (fun y hy => (hw_adm y hy).isKAdmissible) hu_adm
      (C := ε) (δ := ε) hε.le
      (fun y hy => by
        rw [hw_pde y hy]
        have h1 := abs_lt.mp (hw_app y (ball_subset_closedBall hy)).2.1
        linarith [hu_op y hy])
      (fun q hq => by
        rw [hfr] at hq
        rw [hw_bdry q hq]
        have h1 := abs_lt.mp (hw_app q (sphere_subset_closedBall hq)).1
        linarith [hbdry q hq])
      x (by rwa [hcl])
    have hx1 := abs_lt.mp (hw_app x hx).2.2
    linarith
  have hlim : Tendsto (fun t : ℝ => u x + 2 * t + (1 / 2 : ℝ) *
        (t / (Nat.choose (n + 1) k : ℝ)) ^ ((1 : ℝ) / k) * R ^ 2)
      (𝓝[>] 0) (𝓝 (u x)) := by
    have hc : Continuous (fun t : ℝ => u x + 2 * t + (1 / 2 : ℝ) *
        (t / (Nat.choose (n + 1) k : ℝ)) ^ ((1 : ℝ) / k) * R ^ 2) :=
      (continuous_const.add (continuous_const.mul continuous_id)).add
        ((continuous_const.mul ((Real.continuous_rpow_const (by positivity)).comp
          (continuous_id.div_const _))).mul continuous_const)
    have h0 : u x + 2 * (0 : ℝ) + (1 / 2 : ℝ) *
        ((0 : ℝ) / (Nat.choose (n + 1) k : ℝ)) ^ ((1 : ℝ) / k) * R ^ 2 = u x := by
      simp only [zero_div, Real.zero_rpow hk_ne, mul_zero, zero_mul, add_zero]
    have ht := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    rwa [h0] at ht
  exact ge_of_tendsto hlim (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht => hbd t ht)

/-- Comparison of a `C²` admissible subsolution against a continuous ball solution. -/
theorem classical_le_isBallKHessianSol {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ n + 1)
    {x₀ : E} {R : ℝ} (hR : 0 < R) {φ f v u : E → ℝ}
    (hv : IsBallKHessianSol k x₀ R φ f v)
    (hu_c2 : ContDiffOn ℝ 2 u (ball x₀ R)) (hu_cont : ContinuousOn u (closedBall x₀ R))
    (hu_adm : ∀ x ∈ ball x₀ R, IsKAdmissibleMatrix k (euclidHessian u x))
    (hu_op : ∀ x ∈ ball x₀ R, f x ≤ kHessianOp k u x)
    (hbdry : ∀ q ∈ sphere x₀ R, u q ≤ φ q) :
    ∀ x ∈ closedBall x₀ R, u x ≤ v x := by
  have hcl : closure (ball x₀ R) = closedBall x₀ R := closure_ball x₀ hR.ne'
  have hfr : frontier (ball x₀ R) = sphere x₀ R := frontier_ball x₀ hR.ne'
  have hk_ne : ((1 : ℝ) / k) ≠ 0 := one_div_ne_zero (Nat.cast_ne_zero.mpr (by omega))
  intro x hx
  have hbd : ∀ ε : ℝ, 0 < ε → u x ≤ v x + 2 * ε + (1 / 2 : ℝ) *
      (ε / (Nat.choose (n + 1) k : ℝ)) ^ ((1 : ℝ) / k) * R ^ 2 := fun ε hε => by
    obtain ⟨φ', g', w, _, _, _, hw_cont, hw_c4, hw_adm, hw_pde, hw_bdry, hw_app⟩ := hv.2.2 ε hε
    have hstab := kHessian_classical_stability hk1 hkN hR isOpen_ball (by rw [hcl])
      hu_c2 (by rwa [hcl]) (hw_c4.of_le (by norm_num)) (by rwa [hcl])
      hu_adm (fun y hy => (hw_adm y hy).isKAdmissible)
      (C := ε) (δ := ε) hε.le
      (fun y hy => by
        rw [hw_pde y hy]
        have h1 := abs_lt.mp (hw_app y (ball_subset_closedBall hy)).2.1
        linarith [hu_op y hy])
      (fun q hq => by
        rw [hfr] at hq
        rw [hw_bdry q hq]
        have h1 := abs_lt.mp (hw_app q (sphere_subset_closedBall hq)).1
        linarith [hbdry q hq])
      x (by rwa [hcl])
    have hx1 := abs_lt.mp (hw_app x hx).2.2
    linarith
  have hlim : Tendsto (fun t : ℝ => v x + 2 * t + (1 / 2 : ℝ) *
        (t / (Nat.choose (n + 1) k : ℝ)) ^ ((1 : ℝ) / k) * R ^ 2)
      (𝓝[>] 0) (𝓝 (v x)) := by
    have hc : Continuous (fun t : ℝ => v x + 2 * t + (1 / 2 : ℝ) *
        (t / (Nat.choose (n + 1) k : ℝ)) ^ ((1 : ℝ) / k) * R ^ 2) :=
      (continuous_const.add (continuous_const.mul continuous_id)).add
        ((continuous_const.mul ((Real.continuous_rpow_const (by positivity)).comp
          (continuous_id.div_const _))).mul continuous_const)
    have h0 : v x + 2 * (0 : ℝ) + (1 / 2 : ℝ) *
        ((0 : ℝ) / (Nat.choose (n + 1) k : ℝ)) ^ ((1 : ℝ) / k) * R ^ 2 = v x := by
      simp only [zero_div, Real.zero_rpow hk_ne, mul_zero, zero_mul, add_zero]
    have ht := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    rwa [h0] at ht
  exact ge_of_tendsto hlim (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht => hbd t ht)

/-- **Subadditive comparison against the $k$-harmonic replacement** on a ball: if `v` solves
`F_k[v] = h` and `h₀` solves `F_k[h₀] = 0` with the same boundary trace `ψ` on `sphere x₀ R`, and
`C²` admissible `φ₁, φ₂` satisfy `0 ≤ h ≤ F_k[φ₁] + F_k[φ₂]` on `ball x₀ R` with `φ₁ ≤ M₁` and
`φ₂ ≤ M₂` on `sphere x₀ R`, then `h₀ + (φ₁ - M₁) + (φ₂ - M₂) ≤ v ≤ h₀` on `closedBall x₀ R`. -/
theorem isBallKHessianSol_subadd_lower_bound {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ n + 1)
    {x₀ : E} {R : ℝ} (hR : 0 < R) {ψ h v h₀ φ₁ φ₂ : E → ℝ} {M₁ M₂ : ℝ}
    (hv : IsBallKHessianSol k x₀ R ψ h v) (hh₀ : IsBallKHessianSol k x₀ R ψ 0 h₀)
    (hh_nn : ∀ x ∈ ball x₀ R, 0 ≤ h x)
    (hφ₁_c2 : ContDiffOn ℝ 2 φ₁ (ball x₀ R)) (hφ₁_cont : ContinuousOn φ₁ (closedBall x₀ R))
    (hφ₁_adm : ∀ x ∈ ball x₀ R, IsKAdmissibleMatrix k (euclidHessian φ₁ x))
    (hφ₂_c2 : ContDiffOn ℝ 2 φ₂ (ball x₀ R)) (hφ₂_cont : ContinuousOn φ₂ (closedBall x₀ R))
    (hφ₂_adm : ∀ x ∈ ball x₀ R, IsKAdmissibleMatrix k (euclidHessian φ₂ x))
    (hh_le : ∀ x ∈ ball x₀ R, h x ≤ kHessianOp k φ₁ x + kHessianOp k φ₂ x)
    (hM₁ : ∀ q ∈ sphere x₀ R, φ₁ q ≤ M₁) (hM₂ : ∀ q ∈ sphere x₀ R, φ₂ q ≤ M₂) :
    ∀ x ∈ closedBall x₀ R,
      h₀ x + (φ₁ x - M₁) + (φ₂ x - M₂) ≤ v x ∧ v x ≤ h₀ x := by
  intro x hx
  refine ⟨?_, isBallKHessianSol_mono hk1 hkN hR hv hh₀ hh_nn (fun _ _ => le_rfl) x hx⟩
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨ψ', g', w, _, _, _, hw_cont, hw_c4, hw_adm, hw_pde, hw_bdry, hw_app⟩ := hh₀.2.2 (ε / 2)
    (half_pos hε)
  let L : E → ℝ := fun y => w y + (φ₁ y - M₁) + (φ₂ y - M₂) - ε / 2
  have hL_c2 : ContDiffOn ℝ 2 L (ball x₀ R) :=
    ((((hw_c4.of_le (by norm_num)).add (hφ₁_c2.sub contDiffOn_const)).add
      (hφ₂_c2.sub contDiffOn_const)).sub contDiffOn_const)
  have hL_cont : ContinuousOn L (closedBall x₀ R) :=
    (((hw_cont.add (hφ₁_cont.sub continuousOn_const)).add
      (hφ₂_cont.sub continuousOn_const)).sub continuousOn_const)
  have hL_eq : L = fun y => (w y + (φ₁ y + φ₂ y)) + (-(M₁ + M₂ + ε / 2)) :=
    funext fun y => by simp only [L]; ring
  have hL_adm : ∀ y ∈ ball x₀ R, IsKAdmissibleMatrix k (euclidHessian L y) := fun y hy => by
    rw [hL_eq, euclidHessian_add_const,
      hessianMatrix_add_on isOpen_ball hy (hw_c4.of_le (by norm_num)) (hφ₁_c2.add hφ₂_c2),
      hessianMatrix_add_on isOpen_ball hy hφ₁_c2 hφ₂_c2]
    exact ((hw_adm y hy).isKAdmissible).addPV hkN ((hφ₁_adm y hy).addPV hkN (hφ₂_adm y hy))
  have hL_op : ∀ y ∈ ball x₀ R, h y ≤ kHessianOp k L y := fun y hy => by
    rw [hL_eq, kHessianOp_add_const]
    have h12 := kHessianOp_add_ge hk1 hkN isOpen_ball hy hφ₁_c2 hφ₂_c2 (hφ₁_adm y hy) (hφ₂_adm y hy)
    have hall := kHessianOp_add_ge hk1 hkN isOpen_ball hy (hw_c4.of_le (by norm_num))
      (hφ₁_c2.add hφ₂_c2) (hw_adm y hy).isKAdmissible h12.1
    have hw_nn : 0 ≤ kHessianOp k w y := by
      rw [kHessianOp_def]
      exact ((isKAdmissibleMatrix_iff k (euclidHessian w y)).mp
        (hw_adm y hy).isKAdmissible).2 k hk1 le_rfl
    linarith [hh_le y hy, h12.2, hall.2]
  have hL_bdry : ∀ q ∈ sphere x₀ R, L q ≤ ψ q := fun q hq => by
    dsimp only [L]
    rw [hw_bdry q hq]
    have h1 := (abs_lt.mp (hw_app q (sphere_subset_closedBall hq)).1).2
    linarith [hM₁ q hq, hM₂ q hq]
  have hL_le := classical_le_isBallKHessianSol hk1 hkN hR hv hL_c2 hL_cont hL_adm hL_op hL_bdry x hx
  have hwx := (abs_lt.mp (hw_app x hx).2.2).1
  dsimp only [L] at hL_le
  linarith

/-- **Trudinger interior Lipschitz estimate** for continuous $k$-harmonic ($f = 0$) ball solutions:
if `v` satisfies `IsBallKHessianSol k x₀ R φ 0 v` with `m ≤ φ ≤ M` on `sphere x₀ R`, then
`m ≤ v ≤ M` on `closedBall x₀ R` and `v` is `(128 √(n+1) (M - m) / R)`-Lipschitz on
`ball x₀ (R / 2)`. -/
theorem isBallKHessianSol_zero_lipschitz {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ n + 1)
    {x₀ : E} {R m M : ℝ} (hR : 0 < R) {φ v : E → ℝ}
    (hφ_cont : ContinuousOn φ (closedBall x₀ R))
    (hv : IsBallKHessianSol k x₀ R φ 0 v)
    (hbd : ∀ q ∈ sphere x₀ R, m ≤ φ q ∧ φ q ≤ M) :
    (∀ x ∈ closedBall x₀ R, m ≤ v x ∧ v x ≤ M) ∧
    ∀ x ∈ ball x₀ (R / 2), ∀ y ∈ ball x₀ (R / 2),
      |v x - v y| ≤ (128 * Real.sqrt (n + 1 : ℝ) * (M - m) / R) * ‖x - y‖ := by
  have hcl : closure (ball x₀ R) = closedBall x₀ R := closure_ball x₀ hR.ne'
  have hfr : frontier (ball x₀ R) = sphere x₀ R := frontier_ball x₀ hR.ne'
  have hK : IsCompact (closedBall x₀ R) := isCompact_closedBall x₀ R
  have hch_pos : (0 : ℝ) < (Nat.choose (n + 1) k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hkN)
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hinv_ne : ((1 : ℝ) / k) ≠ 0 := one_div_ne_zero hk_ne
  have hmM : m ≤ M := by
    let q₀ : E := x₀ + R • EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)
    have hq₀ : q₀ ∈ sphere x₀ R := by
      rw [mem_sphere, dist_eq_norm, show q₀ - x₀ = R • EuclideanSpace.single 0 1 by simp [q₀],
        norm_smul, Real.norm_of_nonneg hR.le, PiLp.norm_single, norm_one, mul_one]
    exact (hbd q₀ hq₀).1.trans (hbd q₀ hq₀).2
  have hv_le_M : ∀ x ∈ closedBall x₀ R, v x ≤ M :=
    isBallKHessianSol_le_classical hk1 hkN hR hv contDiffOn_const continuousOn_const
      (fun y _ => by rw [euclidHessian_const]; exact isKAdmissibleMatrix_zero k)
      (fun y _ => by simp [kHessianOp_const hk1]) (fun q hq => (hbd q hq).2)
  have hm_le_v : ∀ x ∈ closedBall x₀ R, m ≤ v x :=
    classical_le_isBallKHessianSol hk1 hkN hR hv contDiffOn_const continuousOn_const
      (fun y _ => by rw [euclidHessian_const]; exact isKAdmissibleMatrix_zero k)
      (fun y _ => by simp [kHessianOp_const hk1]) (fun q hq => (hbd q hq).1)
  refine ⟨fun x hx => ⟨hm_le_v x hx, hv_le_M x hx⟩, fun x hx y hy => ?_⟩
  have hlip_eps : ∀ ε : ℝ, 0 < ε →
      |v x - v y| ≤ (128 * Real.sqrt (n + 1 : ℝ) *
        (M - m + 2 * ε + (1 / 2 : ℝ) * (ε / (Nat.choose (n + 1) k : ℝ)) ^ ((1 : ℝ) / k) * R ^ 2) /
        R) * ‖x - y‖ +
        2 * (ε + (1 / 2 : ℝ) * (ε / (Nat.choose (n + 1) k : ℝ)) ^ ((1 : ℝ) / k) * R ^ 2) := by
    intro ε hε
    obtain ⟨φ', hφ'_cd, hφ'_app⟩ := exists_contDiff_approx_compact hK hφ_cont hε
    let c : ℝ := ε ^ ((1 : ℝ) / k)
    have hc_pos : 0 < c := Real.rpow_pos_of_pos hε _
    have hc_pow : c ^ k = ε := by
      dsimp only [c]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hε.le, one_div_mul_cancel hk_ne, Real.rpow_one]
    obtain ⟨w, hw_cont, hw_c4, hw_adm, hw_pde, hw_bdry⟩ :=
      exists_ball_kHessian_classical_sol_on hk1 hkN hR
        (hφ'_cd.of_le (by norm_cast)) contDiff_const (fun _ _ => hc_pos)
    have hw_const_pde : ∀ z ∈ ball x₀ R, elemSymmMatrix k (euclidHessian w z) = ε := fun z hz => by
      have h := hw_pde z hz
      rw [kHessianOp_def, hc_pow] at h
      exact h
    have hw_le : ∀ z ∈ closedBall x₀ R, w z ≤ M + ε := fun z hz => by
      have hcomp := kHessian_classical_comparison hk1 hkN isOpen_ball isBounded_ball
        (u := w) (v := fun _ => M + ε)
        (hw_c4.of_le (by norm_num)) (by rwa [hcl]) contDiffOn_const continuousOn_const
        (fun t ht => (hw_adm t ht).isKAdmissible)
        (fun t _ => by rw [euclidHessian_const]; exact isKAdmissibleMatrix_zero k)
        (fun t ht => by
          rw [kHessianOp_const hk1, kHessianOp_def, hw_const_pde t ht]; exact hε.le)
        (fun q hq => by
          rw [hfr] at hq
          rw [hw_bdry q hq]
          have h1 := (abs_lt.mp (hφ'_app q (sphere_subset_closedBall hq))).2
          linarith [(hbd q hq).2])
        z (by rwa [hcl])
      exact hcomp
    set err : ℝ := (1 / 2 : ℝ) * (ε / (Nat.choose (n + 1) k : ℝ)) ^ ((1 : ℝ) / k) * R ^ 2
    have hw_ge : ∀ z ∈ closedBall x₀ R, m - ε - err ≤ w z := fun z hz => by
      have hstab := kHessian_classical_stability hk1 hkN hR isOpen_ball (by rw [hcl])
        (u := fun _ => m - ε) (v := w) contDiffOn_const continuousOn_const
        (hw_c4.of_le (by norm_num)) (by rwa [hcl])
        (fun t _ => by rw [euclidHessian_const]; exact isKAdmissibleMatrix_zero k)
        (fun t ht => (hw_adm t ht).isKAdmissible)
        (C := 0) (δ := ε) hε.le
        (fun t ht => by
          rw [kHessianOp_const hk1, kHessianOp_def, hw_const_pde t ht]; linarith)
        (fun q hq => by
          rw [hfr] at hq
          rw [hw_bdry q hq]
          have h1 := (abs_lt.mp (hφ'_app q (sphere_subset_closedBall hq))).1
          linarith [(hbd q hq).1])
        z (by rwa [hcl])
      dsimp only [err]
      linarith
    have hgrad := ball_trudinger_gradient_bound hk1 hkN hR hε (hw_c4.of_le (by norm_num))
      hw_adm hw_const_pde
      (fun z hz => ⟨hw_ge z (ball_subset_closedBall hz), hw_le z (ball_subset_closedBall hz)⟩)
    set L : ℝ := 128 * Real.sqrt (n + 1 : ℝ) * ((M + ε) - (m - ε - err)) / R
    have hw_lip : |w x - w y| ≤ L * ‖x - y‖ := by
      have hconv : Convex ℝ (ball x₀ (R / 2)) := convex_ball x₀ (R / 2)
      have hdiff : DifferentiableOn ℝ w (ball x₀ (R / 2)) :=
        (hw_c4.differentiableOn (by norm_num)).mono (ball_subset_ball (by linarith))
      have hnorm := Convex.norm_image_sub_le_of_norm_fderiv_le (f := w) (s := ball x₀ (R / 2))
        (C := L) (fun z hz => (hdiff z hz).differentiableAt
          (isOpen_ball.mem_nhds hz)) (fun z hz => hgrad z hz) hconv hy hx
      simpa [Real.norm_eq_abs] using hnorm
    have hw_sol : IsBallKHessianSol k x₀ R φ' (fun _ => ε) w :=
      ⟨hw_cont, hw_bdry, fun ε' hε' =>
        ⟨φ', fun _ => c, w, hφ'_cd.of_le (by norm_cast), contDiff_const, fun _ _ => hc_pos,
          hw_cont, hw_c4, hw_adm, hw_pde, hw_bdry, fun z _ => by
            simp [hc_pow, hε']⟩⟩
    have hvw_bd : ∀ z ∈ closedBall x₀ R, |v z - w z| ≤ ε + err := fun z hz => by
      have h1 := isBallKHessianSol_le_add hk1 hkN hR hv hw_sol (C := ε) (δ := ε) hε.le
        (fun t _ => by simp)
        (fun q hq => by
          have h := (abs_lt.mp (hφ'_app q (sphere_subset_closedBall hq))).1; linarith) z hz
      have h2 := isBallKHessianSol_le_add hk1 hkN hR hw_sol hv (C := ε) (δ := 0) le_rfl
        (fun t _ => by simp [hε.le])
        (fun q hq => by
          have h := (abs_lt.mp (hφ'_app q (sphere_subset_closedBall hq))).2; linarith) z hz
      simp only [zero_div, Real.zero_rpow hinv_ne, mul_zero, zero_mul, add_zero] at h2
      have herr_nn : 0 ≤ err := by positivity
      dsimp only [err] at herr_nn ⊢
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hL_eq : (M + ε) - (m - ε - err) = M - m + 2 * ε + err := by ring
    have htri : |v x - v y| ≤ |v x - w x| + |w x - w y| + |v y - w y| := by
      have h1 : v x - v y = (v x - w x) + (w x - w y) - (v y - w y) := by ring
      rw [h1]
      linarith [abs_sub ((v x - w x) + (w x - w y)) (v y - w y),
        abs_add_le (v x - w x) (w x - w y)]
    have hvw_x := hvw_bd x (ball_subset_closedBall (ball_subset_ball (by linarith) hx))
    have hvw_y := hvw_bd y (ball_subset_closedBall (ball_subset_ball (by linarith) hy))
    dsimp only [L] at hw_lip
    rw [hL_eq] at hw_lip
    linarith
  have hlim : Tendsto (fun t : ℝ =>
      (128 * Real.sqrt (n + 1 : ℝ) *
        (M - m + 2 * t + (1 / 2 : ℝ) * (t / (Nat.choose (n + 1) k : ℝ)) ^ ((1 : ℝ) / k) * R ^ 2) /
        R) * ‖x - y‖ +
      2 * (t + (1 / 2 : ℝ) * (t / (Nat.choose (n + 1) k : ℝ)) ^ ((1 : ℝ) / k) * R ^ 2))
      (𝓝[>] 0) (𝓝 ((128 * Real.sqrt (n + 1 : ℝ) * (M - m) / R) * ‖x - y‖)) := by
    have herr_c : Continuous (fun t : ℝ =>
        (1 / 2 : ℝ) * (t / (Nat.choose (n + 1) k : ℝ)) ^ ((1 : ℝ) / k) * R ^ 2) :=
      (continuous_const.mul ((Real.continuous_rpow_const (by positivity)).comp
        (continuous_id.div_const _))).mul continuous_const
    have hc : Continuous (fun t : ℝ =>
        (128 * Real.sqrt (n + 1 : ℝ) *
          (M - m + 2 * t +
            (1 / 2 : ℝ) * (t / (Nat.choose (n + 1) k : ℝ)) ^ ((1 : ℝ) / k) * R ^ 2) / R) *
          ‖x - y‖ +
        2 * (t + (1 / 2 : ℝ) * (t / (Nat.choose (n + 1) k : ℝ)) ^ ((1 : ℝ) / k) * R ^ 2)) :=
      (((continuous_const.mul ((continuous_const.add (continuous_const.mul continuous_id)).add
        herr_c)).div_const R).mul continuous_const).add
        (continuous_const.mul (continuous_id.add herr_c))
    have h0 : (128 * Real.sqrt (n + 1 : ℝ) *
        (M - m + 2 * (0 : ℝ) +
          (1 / 2 : ℝ) * ((0 : ℝ) / (Nat.choose (n + 1) k : ℝ)) ^ ((1 : ℝ) / k) * R ^ 2) / R) *
        ‖x - y‖ +
        2 * ((0 : ℝ) +
          (1 / 2 : ℝ) * ((0 : ℝ) / (Nat.choose (n + 1) k : ℝ)) ^ ((1 : ℝ) / k) * R ^ 2) =
        (128 * Real.sqrt (n + 1 : ℝ) * (M - m) / R) * ‖x - y‖ := by
      simp only [zero_div, Real.zero_rpow hinv_ne, mul_zero, zero_mul, add_zero]
    have ht := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    rwa [h0] at ht
  exact ge_of_tendsto hlim (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht => hlip_eps t ht)

end BallHessianSolver

end TauCeti.PDE

end
