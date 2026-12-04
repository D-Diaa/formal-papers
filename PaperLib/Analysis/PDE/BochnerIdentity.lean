/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.SmoothDomainGreen
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import TauCeti.Analysis.Sobolev.Wkp.LineDeriv

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Trace
import TauCeti.Analysis.InnerProductSpace.Laplacian.Trace
import TauCeti.Analysis.Sobolev.LipschitzDomain.GlobalExtension
import TauCeti.Analysis.Sobolev.LipschitzDomain.Wkp.Density
import TauCeti.Topology.Algebra.Module.Trace

/-!
# Bochner–Reilly Identities and Higher-Order Sobolev Directional Derivative Extractors

This module develops basis-free Bochner–Reilly divergence identities on finite-dimensional real
inner product spaces, bounded directional derivative extractors on Sobolev spaces `W^{k,2}(Ω₀)`
for arbitrary open sets `Ω₀ ⊆ X`, and density transfers of Green's first identity and the
integral Bochner–Reilly boundary identity on smooth bounded convex domains:

1. **Smooth pointwise calculus**: the ambient Bochner vector field `PaperLib.bochnerVec` and its
   divergence `PaperLib.trace_fderiv_bochnerVec`, the divergence-free antisymmetric commutator
   vector field `PaperLib.antisymmDivVec` (`PaperLib.trace_fderiv_antisymmDivVec`,
   `PaperLib.inner_antisymmDivVec_of_unit_orthog`), the pointwise Bochner–Reilly boundary
   identity `PaperLib.smooth_bochner_reilly_bdry_pt`, and the Hilbert–Schmidt operator-norm
   bound `PaperLib.opNorm_sq_le_sum_norm_sq`.
2. **General Sobolev transfer operators**: bounded `L^∞` multiplication `PaperLib.mulL2BoundL`
   on `Lp ℝ 2 μ` (`PaperLib.mulL2BoundL_apply`, `PaperLib.mulL2BoundL_ae`,
   `PaperLib.memLp_top_frontier_of_continuous`, `PaperLib.coeFn_finset_sum_lp`), the
   `W^{1,2}(Ω₀)` continuous linear map constructor `PaperLib.mkW1pCLM` (`PaperLib.value_mkW1pCLM`,
   `PaperLib.gradient_mkW1pCLM`), and first- and second-order directional derivative extractors
   `PaperLib.wkpPartial1L` and `PaperLib.wkpPartial2L` on arbitrary open subsets `Ω₀ : Opens X`.
3. **Smooth bounded convex domains**: algebraic boundary congruence
   `PaperLib.bochner_reilly_rhs_alg`, Green's first identity `PaperLib.wkp_green_identity`, and
   the test-function Bochner–Reilly integral identity `PaperLib.testFun_bochner_reilly_eq`.

## Main declarations

* `PaperLib.opNorm_sq_le_sum_norm_sq`: Hilbert–Schmidt upper bound on `‖A‖ ^ 2`.
* `PaperLib.bochnerVec`, `PaperLib.contDiff_bochnerVec`, `PaperLib.trace_fderiv_bochnerVec`:
  ambient Bochner vector field and its pointwise divergence identity.
* `PaperLib.antisymmDivVec`, `PaperLib.contDiff_antisymmDivVec`,
  `PaperLib.trace_fderiv_antisymmDivVec`, `PaperLib.inner_antisymmDivVec_of_unit_orthog`:
  divergence-free antisymmetric commutator vector field and its normal boundary flux.
* `PaperLib.smooth_bochner_reilly_bdry_pt`: pointwise smooth Bochner–Reilly boundary identity.
* `PaperLib.mulL2BoundL`, `PaperLib.mulL2BoundL_apply`, `PaperLib.mulL2BoundL_ae`:
  bounded `L²(μ)` multiplication operator by an `L^∞` weight.
* `PaperLib.mkW1pCLM`, `PaperLib.value_mkW1pCLM`, `PaperLib.gradient_mkW1pCLM`:
  continuous linear map builder into `W1p volume Ω₀ 2` for arbitrary `Ω₀ : Opens X`.
* `PaperLib.wkpPartial1L`, `PaperLib.wkpPartial1L_value_ae`, `PaperLib.wkpPartial1L_gradient_ae`:
  directional derivative `W^{2,2}(Ω₀) →L[ℝ] W^{1,2}(Ω₀)`.
* `PaperLib.partial2ValMap`, `PaperLib.partial2ValMap_apply`, `PaperLib.partial2GradMap`,
  `PaperLib.partial2GradMap_inner`, `PaperLib.wkpPartial2L_hasWeakFDerivOn`,
  `PaperLib.wkpPartial2L`, `PaperLib.wkpPartial2L_value_ae`:
  second directional derivative `W^{3,2}(Ω₀) →L[ℝ] W^{1,2}(Ω₀)`.
* `PaperLib.testFun_iteratedGradient1_ae`, `PaperLib.lowerOrder_testFun3_eq_testFun2`:
  test-function Hessian and order-reduction identities.
* `PaperLib.bochner_reilly_rhs_alg`, `PaperLib.memLp_top_frontier_of_continuous`,
  `PaperLib.coeFn_finset_sum_lp`: boundary congruence and `L²`/`L^∞` trace helpers.
* `PaperLib.wkp_green_identity`: Green's first identity for `W^{3,2}(Ω₀)` against `W^{1,2}(Ω₀)`.
* `PaperLib.testFun_bochner_reilly_eq`: integral Bochner–Reilly identity on `𝓓(⊤, ℝ)`.
-/

public section

noncomputable section

open MeasureTheory Set Filter TopologicalSpace ContinuousLinearMap Module InnerProductSpace
open TauCeti
open scoped Topology ContDiff InnerProductSpace NNReal ENNReal Distributions Gradient Laplacian

namespace PaperLib

/-! ### Section 1: Basis-free ambient Bochner and antisymmetric-commutator identities -/

section SmoothCalculus

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]

omit [FiniteDimensional ℝ X] in
/-- Operator norm squared of `A : X →L[ℝ] X` is bounded by its Hilbert–Schmidt norm squared. -/
theorem opNorm_sq_le_sum_norm_sq (b : OrthonormalBasis (Fin (finrank ℝ X)) ℝ X)
    (A : X →L[ℝ] X) : ‖A‖ ^ 2 ≤ ∑ i, ‖A (b i)‖ ^ 2 := by
  have hsum_nn : 0 ≤ ∑ i, ‖A (b i)‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hop : ‖A‖ ≤ √(∑ i, ‖A (b i)‖ ^ 2) := by
    refine ContinuousLinearMap.opNorm_le_bound A (Real.sqrt_nonneg _) fun v ↦ ?_
    have hv_rep : A v = ∑ i, ⟪b i, v⟫_ℝ • A (b i) := by
      conv_lhs => rw [← b.sum_repr' v]
      simp [map_sum, map_smul]
    calc ‖A v‖ = ‖∑ i, ⟪b i, v⟫_ℝ • A (b i)‖ := by rw [hv_rep]
      _ ≤ ∑ i, ‖⟪b i, v⟫_ℝ • A (b i)‖ := norm_sum_le _ _
      _ = ∑ i, |⟪b i, v⟫_ℝ| * ‖A (b i)‖ :=
          Finset.sum_congr rfl fun i _ ↦ by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ √(∑ i, |⟪b i, v⟫_ℝ| ^ 2) * √(∑ i, ‖A (b i)‖ ^ 2) :=
          Real.sum_mul_le_sqrt_mul_sqrt _ _ _
      _ = ‖v‖ * √(∑ i, ‖A (b i)‖ ^ 2) := by
          congr 1
          have hparseval : ∑ i, |⟪b i, v⟫_ℝ| ^ 2 = ‖v‖ ^ 2 := by
            simp_rw [sq_abs]
            simpa [real_inner_self_eq_norm_sq] using b.sum_sq_inner_right v
          rw [hparseval, Real.sqrt_sq (norm_nonneg v)]
      _ = √(∑ i, ‖A (b i)‖ ^ 2) * ‖v‖ := mul_comm _ _
  calc ‖A‖ ^ 2 ≤ (√(∑ i, ‖A (b i)‖ ^ 2)) ^ 2 := by
        nlinarith [norm_nonneg A, Real.sqrt_nonneg (∑ i, ‖A (b i)‖ ^ 2)]
    _ = ∑ i, ‖A (b i)‖ ^ 2 := Real.sq_sqrt hsum_nn

omit [FiniteDimensional ℝ X] in
/-- Parseval identity in an orthonormal basis: `∑ k, ⟪b k, u⟫ * ⟪b k, w⟫ = ⟪u, w⟫`. -/
private theorem sum_inner_orthonormal_mul (b : OrthonormalBasis (Fin (finrank ℝ X)) ℝ X)
    (u w : X) : ∑ k, ⟪b k, u⟫_ℝ * ⟪b k, w⟫_ℝ = ⟪u, w⟫_ℝ := by
  calc ∑ k, ⟪b k, u⟫_ℝ * ⟪b k, w⟫_ℝ
      = ∑ k, ⟪⟪b k, u⟫_ℝ • b k, w⟫_ℝ :=
          Finset.sum_congr rfl fun k _ ↦ by rw [real_inner_smul_left]
    _ = ⟪∑ k, ⟪b k, u⟫_ℝ • b k, w⟫_ℝ := (sum_inner _ _ _).symm
    _ = ⟪u, w⟫_ℝ := by rw [b.sum_repr' u]

omit [FiniteDimensional ℝ X] in
/-- Differentiating `y ↦ ⟪v, f y⟫_ℝ` pulls `⟪v, ·⟫_ℝ` outside `fderiv`. -/
private theorem fderiv_inner_const_left {f : X → X} {x : X} (hf : DifferentiableAt ℝ f x)
    (v w : X) : fderiv ℝ (fun y ↦ ⟪v, f y⟫_ℝ) x w = ⟪v, fderiv ℝ f x w⟫_ℝ := by
  have h := ((innerSL ℝ v).hasFDerivAt.comp x hf.hasFDerivAt).fderiv
  have hfun : (fun y ↦ ⟪v, f y⟫_ℝ) = (innerSL ℝ v) ∘ f := rfl
  rw [hfun, h]
  rfl

omit [FiniteDimensional ℝ X] in
/-- Second-order partial derivative symmetry for a smooth scalar function. -/
private theorem fderiv_fderiv_apply_comm {f : X → ℝ} (hf : ContDiff ℝ ∞ f) (x v w : X) :
    fderiv ℝ (fun y ↦ fderiv ℝ f y v) x w = fderiv ℝ (fun y ↦ fderiv ℝ f y w) x v := by
  have hfd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
  have heq : ∀ u z, fderiv ℝ (fun y ↦ fderiv ℝ f y u) x z = fderiv ℝ (fderiv ℝ f) x z u :=
    fun u z ↦ by
      have h := ((ContinuousLinearMap.apply ℝ ℝ u).hasFDerivAt.comp x hfd.hasFDerivAt).fderiv
      have hfun : (fun y ↦ fderiv ℝ f y u) = (ContinuousLinearMap.apply ℝ ℝ u) ∘ fderiv ℝ f := rfl
      rw [hfun, h]
      rfl
  rw [heq v w, heq w v]
  exact hf.contDiffAt.isSymmSndFDerivAt (by simp) w v

/-- `⟪v, fderiv ℝ (gradient φ) x w⟫_ℝ = fderiv ℝ (fderiv ℝ φ) x w v` for `φ`. -/
private theorem inner_fderiv_gradient_eq_fderiv_fderiv (φ : X → ℝ)
    (x v w : X) : ⟪v, fderiv ℝ (gradient φ) x w⟫_ℝ = fderiv ℝ (fderiv ℝ φ) x w v := by
  have hg : gradient φ = (toDual ℝ X).symm.toContinuousLinearEquiv ∘ fderiv ℝ φ := by
    ext y; simp [gradient]
  rw [hg, ContinuousLinearEquiv.comp_fderiv]
  simp only [ContinuousLinearMap.comp_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    ContinuousLinearEquiv.coe_coe]
  rw [real_inner_comm, toDual_symm_apply]

/-- Symmetry of the Hessian endomorphism `fderiv ℝ (gradient φ) x` for smooth `φ`. -/
private theorem inner_fderiv_gradient_symm {φ : X → ℝ} (hφ : ContDiff ℝ ∞ φ) (x v w : X) :
    ⟪v, fderiv ℝ (gradient φ) x w⟫_ℝ = ⟪w, fderiv ℝ (gradient φ) x v⟫_ℝ := by
  rw [inner_fderiv_gradient_eq_fderiv_fderiv φ, inner_fderiv_gradient_eq_fderiv_fderiv φ]
  exact hφ.contDiffAt.isSymmSndFDerivAt (by simp) w v

/-- Third-order derivative symmetry for `⟪u, fderiv ℝ (gradient φ) y v⟫_ℝ`. -/
private theorem fderiv_inner_fderiv_gradient_comm {φ : X → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (x u v w : X) :
    fderiv ℝ (fun y ↦ ⟪u, fderiv ℝ (gradient φ) y v⟫_ℝ) x w =
      fderiv ℝ (fun y ↦ ⟪u, fderiv ℝ (gradient φ) y w⟫_ℝ) x v := by
  have hgrad : ContDiff ℝ ∞ (gradient φ) :=
    (toDual ℝ X).symm.contDiff.comp (hφ.fderiv_right (by simp))
  have hfun : ∀ z, (fun y ↦ ⟪u, fderiv ℝ (gradient φ) y z⟫_ℝ) =
      fun y ↦ fderiv ℝ (fun t ↦ ⟪u, gradient φ t⟫_ℝ) y z := fun z ↦
    funext fun y ↦ (fderiv_inner_const_left (hgrad.differentiable (by simp) y) u z).symm
  rw [hfun v, hfun w]
  exact fderiv_fderiv_apply_comm (contDiff_const.inner ℝ hgrad) x v w

/-- Ambient Bochner vector field `W(φ) = (Δφ) ∇φ - (D²φ)(∇φ)`. -/
@[expose] def bochnerVec (φ : X → ℝ) (x : X) : X :=
  Δ φ x • gradient φ x - fderiv ℝ (gradient φ) x (gradient φ x)

/-- Smoothness of the ambient Bochner vector field `bochnerVec φ`. -/
theorem contDiff_bochnerVec {φ : X → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (bochnerVec φ) := by
  have hgrad : ContDiff ℝ ∞ (gradient φ) :=
    (toDual ℝ X).symm.contDiff.comp (hφ.fderiv_right (by simp))
  have hH : ContDiff ℝ ∞ (fderiv ℝ (gradient φ)) := hgrad.fderiv_right (by simp)
  have hΔ : ContDiff ℝ ∞ (Δ φ) := by
    have heq : Δ φ = fun x ↦ traceCLM ℝ X (fderiv ℝ (gradient φ) x) := funext fun x ↦ by
      rw [laplacian_eq_trace_iteratedGradientChain_one, iteratedGradientChain_succ,
        iteratedGradientChain_zero, traceCLM_apply]
    rw [heq]
    exact (traceCLM ℝ X).contDiff.comp hH
  exact (hΔ.smul hgrad).sub (hH.clm_apply hgrad)

/-- Pointwise Bochner divergence identity: `div W(φ) = (Δφ)² - ∑_i ‖D²φ (b i)‖²`. -/
theorem trace_fderiv_bochnerVec (b : OrthonormalBasis (Fin (finrank ℝ X)) ℝ X)
    {φ : X → ℝ} (hφ : ContDiff ℝ ∞ φ) (x : X) :
    LinearMap.trace ℝ X (fderiv ℝ (bochnerVec φ) x : X →ₗ[ℝ] X) =
      (Δ φ x) ^ 2 - ∑ i, ‖fderiv ℝ (gradient φ) x (b i)‖ ^ 2 := by
  have hgrad : ContDiff ℝ ∞ (gradient φ) :=
    (toDual ℝ X).symm.contDiff.comp (hφ.fderiv_right (by simp))
  have hH : ContDiff ℝ ∞ (fderiv ℝ (gradient φ)) := hgrad.fderiv_right (by simp)
  have hΔ_eq : ∀ y, Δ φ y = ∑ i, ⟪b i, fderiv ℝ (gradient φ) y (b i)⟫_ℝ := fun y ↦ by
    rw [laplacian_eq_trace_iteratedGradientChain_one, iteratedGradientChain_succ,
      iteratedGradientChain_zero, LinearMap.trace_eq_sum_inner _ b]
    rfl
  have hΔ_cd : ContDiff ℝ ∞ (Δ φ) := by
    have heq : Δ φ = fun y ↦ ∑ i, ⟪b i, fderiv ℝ (gradient φ) y (b i)⟫_ℝ := funext hΔ_eq
    rw [heq]
    exact ContDiff.sum fun i _ ↦ contDiff_const.inner ℝ (hH.clm_apply contDiff_const)
  have hW_diff : DifferentiableAt ℝ (bochnerVec φ) x :=
    (contDiff_bochnerVec hφ).differentiable (by simp) x
  rw [LinearMap.trace_eq_sum_inner _ b]
  have hterm : ∀ i, ⟪b i, (fderiv ℝ (bochnerVec φ) x : X →ₗ[ℝ] X) (b i)⟫_ℝ =
      (fderiv ℝ (Δ φ) x (b i) * ⟪b i, gradient φ x⟫_ℝ +
        Δ φ x * ⟪b i, fderiv ℝ (gradient φ) x (b i)⟫_ℝ) -
      ∑ j, (⟪b j, fderiv ℝ (gradient φ) x (b i)⟫_ℝ * ⟪b i, fderiv ℝ (gradient φ) x (b j)⟫_ℝ +
        ⟪b j, gradient φ x⟫_ℝ *
          fderiv ℝ (fun y ↦ ⟪b i, fderiv ℝ (gradient φ) y (b j)⟫_ℝ) x (b i)) := fun i ↦ by
    change ⟪b i, fderiv ℝ (bochnerVec φ) x (b i)⟫_ℝ = _
    rw [← fderiv_inner_const_left hW_diff]
    have hexpand : (fun y ↦ ⟪b i, bochnerVec φ y⟫_ℝ) =
        fun y ↦ Δ φ y * ⟪b i, gradient φ y⟫_ℝ -
          ∑ j, ⟪b j, gradient φ y⟫_ℝ * ⟪b i, fderiv ℝ (gradient φ) y (b j)⟫_ℝ := by
      funext y
      simp only [bochnerVec, inner_sub_right, real_inner_smul_right]
      congr 1
      conv_lhs => rw [← b.sum_repr' (gradient φ y)]
      simp only [map_sum, map_smul, inner_sum, real_inner_smul_right]
    rw [hexpand]
    have h1 : HasFDerivAt (fun y ↦ Δ φ y * ⟪b i, gradient φ y⟫_ℝ)
        (Δ φ x • fderiv ℝ (fun y ↦ ⟪b i, gradient φ y⟫_ℝ) x +
          ⟪b i, gradient φ x⟫_ℝ • fderiv ℝ (Δ φ) x) x :=
      (hΔ_cd.differentiable (by simp) x).hasFDerivAt.fun_mul
        ((contDiff_const.inner ℝ hgrad).differentiable (by simp) x).hasFDerivAt
    have h2j : ∀ j, HasFDerivAt
        (fun y ↦ ⟪b j, gradient φ y⟫_ℝ * ⟪b i, fderiv ℝ (gradient φ) y (b j)⟫_ℝ)
        (⟪b j, gradient φ x⟫_ℝ •
            fderiv ℝ (fun y ↦ ⟪b i, fderiv ℝ (gradient φ) y (b j)⟫_ℝ) x +
          ⟪b i, fderiv ℝ (gradient φ) x (b j)⟫_ℝ •
            fderiv ℝ (fun y ↦ ⟪b j, gradient φ y⟫_ℝ) x) x := fun j ↦
      ((contDiff_const.inner ℝ hgrad).differentiable (by simp) x).hasFDerivAt.fun_mul
        ((contDiff_const.inner ℝ (hH.clm_apply contDiff_const)).differentiable
          (by simp) x).hasFDerivAt
    have h2 : HasFDerivAt
        (fun y ↦ ∑ j, ⟪b j, gradient φ y⟫_ℝ * ⟪b i, fderiv ℝ (gradient φ) y (b j)⟫_ℝ)
        (∑ j, (⟪b j, gradient φ x⟫_ℝ •
            fderiv ℝ (fun y ↦ ⟪b i, fderiv ℝ (gradient φ) y (b j)⟫_ℝ) x +
          ⟪b i, fderiv ℝ (gradient φ) x (b j)⟫_ℝ •
            fderiv ℝ (fun y ↦ ⟪b j, gradient φ y⟫_ℝ) x)) x :=
      HasFDerivAt.fun_sum fun j _ ↦ h2j j
    rw [(h1.fun_sub h2).fderiv]
    simp only [sub_apply, add_apply, smul_apply, smul_eq_mul, sum_apply,
      fderiv_inner_const_left (hgrad.differentiable (by simp) x)]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun j _ ↦ by ring
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hsum_Δ : ∑ i, Δ φ x * ⟪b i, fderiv ℝ (gradient φ) x (b i)⟫_ℝ = (Δ φ x) ^ 2 := by
    rw [← Finset.mul_sum, ← hΔ_eq x, sq]
  have hsum_H : ∑ i, ∑ j,
        ⟪b j, fderiv ℝ (gradient φ) x (b i)⟫_ℝ * ⟪b i, fderiv ℝ (gradient φ) x (b j)⟫_ℝ =
      ∑ i, ‖fderiv ℝ (gradient φ) x (b i)‖ ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have heq : ∀ j, ⟪b j, fderiv ℝ (gradient φ) x (b i)⟫_ℝ *
          ⟪b i, fderiv ℝ (gradient φ) x (b j)⟫_ℝ =
        ⟪b j, fderiv ℝ (gradient φ) x (b i)⟫_ℝ ^ 2 := fun j ↦ by
      rw [inner_fderiv_gradient_symm hφ x (b i) (b j), sq]
    simp_rw [heq]
    simpa [real_inner_self_eq_norm_sq] using b.sum_sq_inner_right (fderiv ℝ (gradient φ) x (b i))
  have hsum_cancel : ∑ i, ∑ j,
        ⟪b j, gradient φ x⟫_ℝ *
          fderiv ℝ (fun y ↦ ⟪b i, fderiv ℝ (gradient φ) y (b j)⟫_ℝ) x (b i) =
      ∑ i, fderiv ℝ (Δ φ) x (b i) * ⟪b i, gradient φ x⟫_ℝ := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hcomm : ∀ i, fderiv ℝ (fun y ↦ ⟪b i, fderiv ℝ (gradient φ) y (b j)⟫_ℝ) x (b i) =
        fderiv ℝ (fun y ↦ ⟪b i, fderiv ℝ (gradient φ) y (b i)⟫_ℝ) x (b j) :=
      fun i ↦ fderiv_inner_fderiv_gradient_comm hφ x (b i) (b j) (b i)
    simp_rw [hcomm, ← Finset.mul_sum]
    have hfd_Δ : fderiv ℝ (Δ φ) x (b j) =
        ∑ i, fderiv ℝ (fun y ↦ ⟪b i, fderiv ℝ (gradient φ) y (b i)⟫_ℝ) x (b j) := by
      have heq : Δ φ = fun y ↦ ∑ i, ⟪b i, fderiv ℝ (gradient φ) y (b i)⟫_ℝ := funext hΔ_eq
      rw [heq]
      have h : HasFDerivAt
          (fun y ↦ ∑ i : Fin (finrank ℝ X), ⟪b i, fderiv ℝ (gradient φ) y (b i)⟫_ℝ)
          (∑ i : Fin (finrank ℝ X),
            fderiv ℝ (fun y ↦ ⟪b i, fderiv ℝ (gradient φ) y (b i)⟫_ℝ) x) x :=
        HasFDerivAt.fun_sum fun i _ ↦
          ((contDiff_const.inner ℝ (hH.clm_apply contDiff_const)).differentiable
            (by simp) x).hasFDerivAt
      rw [h.fderiv]
      simp
    rw [← hfd_Δ, mul_comm]
  rw [hsum_Δ, hsum_H, hsum_cancel]
  ring

/-- Antisymmetric commutator vector field `J(V, N)` whose `k`-th coordinate is
`∑_i ∂_{b_i} (V_i N_k - N_i V_k)`. It is identically divergence-free on `X`. -/
@[expose] def antisymmDivVec (b : OrthonormalBasis (Fin (finrank ℝ X)) ℝ X)
    (V N : X → X) (x : X) : X :=
  ∑ k, (∑ i, fderiv ℝ (fun y ↦ ⟪b i, V y⟫_ℝ * ⟪b k, N y⟫_ℝ - ⟪b i, N y⟫_ℝ * ⟪b k, V y⟫_ℝ)
    x (b i)) • b k

omit [FiniteDimensional ℝ X] in
/-- Smoothness of the antisymmetric commutator vector field `antisymmDivVec b V N`. -/
theorem contDiff_antisymmDivVec (b : OrthonormalBasis (Fin (finrank ℝ X)) ℝ X)
    {V N : X → X} (hV : ContDiff ℝ ∞ V) (hN : ContDiff ℝ ∞ N) :
    ContDiff ℝ ∞ (antisymmDivVec b V N) := by
  refine ContDiff.sum fun k _ ↦ (ContDiff.sum fun i _ ↦ ?_).smul contDiff_const
  have hA : ContDiff ℝ ∞ (fun y ↦ ⟪b i, V y⟫_ℝ * ⟪b k, N y⟫_ℝ - ⟪b i, N y⟫_ℝ * ⟪b k, V y⟫_ℝ) :=
    ((contDiff_const.inner ℝ hV).mul (contDiff_const.inner ℝ hN)).sub
      ((contDiff_const.inner ℝ hN).mul (contDiff_const.inner ℝ hV))
  exact (ContinuousLinearMap.apply ℝ ℝ (b i)).contDiff.comp (hA.fderiv_right (by simp))

omit [FiniteDimensional ℝ X] in
/-- `antisymmDivVec b V N` is identically divergence-free on `X`. -/
theorem trace_fderiv_antisymmDivVec (b : OrthonormalBasis (Fin (finrank ℝ X)) ℝ X)
    {V N : X → X} (hV : ContDiff ℝ ∞ V) (hN : ContDiff ℝ ∞ N) (x : X) :
    LinearMap.trace ℝ X (fderiv ℝ (antisymmDivVec b V N) x : X →ₗ[ℝ] X) = 0 := by
  let A : Fin (finrank ℝ X) → Fin (finrank ℝ X) → X → ℝ :=
    fun i k y ↦ ⟪b i, V y⟫_ℝ * ⟪b k, N y⟫_ℝ - ⟪b i, N y⟫_ℝ * ⟪b k, V y⟫_ℝ
  have hA_cd : ∀ i k, ContDiff ℝ ∞ (A i k) := fun i k ↦
    ((contDiff_const.inner ℝ hV).mul (contDiff_const.inner ℝ hN)).sub
      ((contDiff_const.inner ℝ hN).mul (contDiff_const.inner ℝ hV))
  have hA_anti : ∀ i k, A k i = - A i k := fun i k ↦ by
    funext y; simp only [A, Pi.neg_apply]; ring
  have hJ_diff : DifferentiableAt ℝ (antisymmDivVec b V N) x :=
    (contDiff_antisymmDivVec b hV hN).differentiable (by simp) x
  rw [LinearMap.trace_eq_sum_inner _ b]
  have hcoord : ∀ k y, ⟪b k, antisymmDivVec b V N y⟫_ℝ = ∑ i, fderiv ℝ (A i k) y (b i) :=
    fun k y ↦ by
      simp only [antisymmDivVec, inner_sum, real_inner_smul_right,
        OrthonormalBasis.inner_eq_ite]
      simp [A]
  have hterm : ∀ k, ⟪b k, (fderiv ℝ (antisymmDivVec b V N) x : X →ₗ[ℝ] X) (b k)⟫_ℝ =
      ∑ i, fderiv ℝ (fun y ↦ fderiv ℝ (A i k) y (b i)) x (b k) := fun k ↦ by
    change ⟪b k, fderiv ℝ (antisymmDivVec b V N) x (b k)⟫_ℝ = _
    rw [← fderiv_inner_const_left hJ_diff]
    have hfun : (fun y ↦ ⟪b k, antisymmDivVec b V N y⟫_ℝ) =
        fun y ↦ ∑ i, fderiv ℝ (A i k) y (b i) := funext (hcoord k)
    rw [hfun]
    have hsum : HasFDerivAt (fun y ↦ ∑ i, fderiv ℝ (A i k) y (b i))
        (∑ i, fderiv ℝ (fun y ↦ fderiv ℝ (A i k) y (b i)) x) x :=
      HasFDerivAt.fun_sum (u := (Finset.univ : Finset (Fin (finrank ℝ X)))) fun i _ ↦
        (((ContinuousLinearMap.apply ℝ ℝ (b i)).contDiff.comp
          ((hA_cd i k).fderiv_right (m := ∞) (by simp))).differentiable (by simp) x).hasFDerivAt
    rw [hsum.fderiv]
    simp
  simp_rw [hterm]
  let c : Fin (finrank ℝ X) → Fin (finrank ℝ X) → ℝ :=
    fun i k ↦ fderiv ℝ (fun y ↦ fderiv ℝ (A i k) y (b i)) x (b k)
  have hc_anti : ∀ i k, c k i = - c i k := fun i k ↦ by
    change fderiv ℝ (fun y ↦ fderiv ℝ (A k i) y (b k)) x (b i) =
      - fderiv ℝ (fun y ↦ fderiv ℝ (A i k) y (b i)) x (b k)
    rw [fderiv_fderiv_apply_comm (hA_cd k i) x (b k) (b i), hA_anti i k]
    have hneg : (fun y ↦ fderiv ℝ (- A i k) y (b i)) =
        - fun y ↦ fderiv ℝ (A i k) y (b i) := by
      funext y; rw [fderiv_neg]; rfl
    rw [hneg, fderiv_neg]
    rfl
  have h2 : (∑ k, ∑ i, c i k) + (∑ k, ∑ i, c i k) = 0 := by
    calc (∑ k, ∑ i, c i k) + (∑ k, ∑ i, c i k)
        = (∑ k, ∑ i, c i k) + (∑ k, ∑ i, c k i) := by
            congr 1; exact Finset.sum_comm
      _ = ∑ k, ∑ i, (c i k + c k i) := by
            simp_rw [← Finset.sum_add_distrib]
      _ = 0 := Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun i _ ↦ by
            rw [hc_anti i k, add_neg_cancel]
  linarith

omit [FiniteDimensional ℝ X] in
/-- Boundary normal flux of `antisymmDivVec b V N` equals the surface divergence
`div V - ⟪DV(N), N⟫` whenever `‖N x‖ = 1`, `⟪V x, N x⟫ = 0`, and `⟪DN(·), N⟫ = 0`. -/
theorem inner_antisymmDivVec_of_unit_orthog
    (b : OrthonormalBasis (Fin (finrank ℝ X)) ℝ X) {V N : X → X}
    (hV : ContDiff ℝ ∞ V) (hN : ContDiff ℝ ∞ N) {x : X}
    (hN_unit : ‖N x‖ = 1) (hVN : ⟪V x, N x⟫_ℝ = 0)
    (hDN_orth : ∀ v, ⟪fderiv ℝ N x v, N x⟫_ℝ = 0) :
    ⟪antisymmDivVec b V N x, N x⟫_ℝ =
      LinearMap.trace ℝ X (fderiv ℝ V x : X →ₗ[ℝ] X) - ⟪fderiv ℝ V x (N x), N x⟫_ℝ := by
  have hVd : DifferentiableAt ℝ V x := hV.differentiable (by simp) x
  have hNd : DifferentiableAt ℝ N x := hN.differentiable (by simp) x
  have hfd_A : ∀ i k,
      fderiv ℝ (fun y ↦ ⟪b i, V y⟫_ℝ * ⟪b k, N y⟫_ℝ - ⟪b i, N y⟫_ℝ * ⟪b k, V y⟫_ℝ) x (b i) =
        ⟪b i, fderiv ℝ V x (b i)⟫_ℝ * ⟪b k, N x⟫_ℝ +
          ⟪b i, V x⟫_ℝ * ⟪b k, fderiv ℝ N x (b i)⟫_ℝ -
          ⟪b i, fderiv ℝ N x (b i)⟫_ℝ * ⟪b k, V x⟫_ℝ -
          ⟪b i, N x⟫_ℝ * ⟪b k, fderiv ℝ V x (b i)⟫_ℝ := fun i k ↦ by
    have h1 := (((contDiff_const (c := b i)).inner ℝ hV).differentiable
      (by simp) x).hasFDerivAt.fun_mul
      (((contDiff_const (c := b k)).inner ℝ hN).differentiable (by simp) x).hasFDerivAt
    have h2 := (((contDiff_const (c := b i)).inner ℝ hN).differentiable
      (by simp) x).hasFDerivAt.fun_mul
      (((contDiff_const (c := b k)).inner ℝ hV).differentiable (by simp) x).hasFDerivAt
    rw [(h1.fun_sub h2).fderiv]
    simp only [sub_apply, add_apply, smul_apply, smul_eq_mul,
      fderiv_inner_const_left hVd, fderiv_inner_const_left hNd]
    ring
  rw [antisymmDivVec, sum_inner]
  simp_rw [real_inner_smul_left, hfd_A, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hterm_i : ∀ i,
      ∑ k, (⟪b i, fderiv ℝ V x (b i)⟫_ℝ * ⟪b k, N x⟫_ℝ +
          ⟪b i, V x⟫_ℝ * ⟪b k, fderiv ℝ N x (b i)⟫_ℝ -
          ⟪b i, fderiv ℝ N x (b i)⟫_ℝ * ⟪b k, V x⟫_ℝ -
          ⟪b i, N x⟫_ℝ * ⟪b k, fderiv ℝ V x (b i)⟫_ℝ) * ⟪b k, N x⟫_ℝ =
        ⟪b i, fderiv ℝ V x (b i)⟫_ℝ - ⟪b i, N x⟫_ℝ * ⟪fderiv ℝ V x (b i), N x⟫_ℝ := fun i ↦ by
    have hexp : ∀ k, (⟪b i, fderiv ℝ V x (b i)⟫_ℝ * ⟪b k, N x⟫_ℝ +
          ⟪b i, V x⟫_ℝ * ⟪b k, fderiv ℝ N x (b i)⟫_ℝ -
          ⟪b i, fderiv ℝ N x (b i)⟫_ℝ * ⟪b k, V x⟫_ℝ -
          ⟪b i, N x⟫_ℝ * ⟪b k, fderiv ℝ V x (b i)⟫_ℝ) * ⟪b k, N x⟫_ℝ =
        ⟪b i, fderiv ℝ V x (b i)⟫_ℝ * (⟪b k, N x⟫_ℝ * ⟪b k, N x⟫_ℝ) +
          ⟪b i, V x⟫_ℝ * (⟪b k, fderiv ℝ N x (b i)⟫_ℝ * ⟪b k, N x⟫_ℝ) -
          ⟪b i, fderiv ℝ N x (b i)⟫_ℝ * (⟪b k, V x⟫_ℝ * ⟪b k, N x⟫_ℝ) -
          ⟪b i, N x⟫_ℝ * (⟪b k, fderiv ℝ V x (b i)⟫_ℝ * ⟪b k, N x⟫_ℝ) := fun k ↦ by ring
    simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      sum_inner_orthonormal_mul b, real_inner_self_eq_norm_sq, hN_unit, one_pow, mul_one,
      hDN_orth (b i), mul_zero, hVN]
    ring
  simp_rw [hterm_i, Finset.sum_sub_distrib]
  rw [LinearMap.trace_eq_sum_inner _ b]
  congr 1
  calc ∑ i, ⟪b i, N x⟫_ℝ * ⟪fderiv ℝ V x (b i), N x⟫_ℝ
      = ∑ i, ⟪fderiv ℝ V x (⟪b i, N x⟫_ℝ • b i), N x⟫_ℝ :=
          Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, real_inner_smul_left]
    _ = ⟪fderiv ℝ V x (∑ i, ⟪b i, N x⟫_ℝ • b i), N x⟫_ℝ := by
          rw [map_sum, sum_inner]
    _ = ⟪fderiv ℝ V x (N x), N x⟫_ℝ := by rw [b.sum_repr' (N x)]

/-- Pointwise combined Bochner–Reilly + Robin tangential-IBP boundary identity. -/
theorem smooth_bochner_reilly_bdry_pt
    (b : OrthonormalBasis (Fin (finrank ℝ X)) ℝ X)
    {φ : X → ℝ} (hφ : ContDiff ℝ ∞ φ) {N : X → X} (hN : ContDiff ℝ ∞ N) (σ : ℝ)
    {x : X} (hN_unit : ‖N x‖ = 1) (hDN_orth : ∀ v, ⟪fderiv ℝ N x v, N x⟫_ℝ = 0) :
    let g := gradient φ
    let H := fderiv ℝ g
    let f := fun y ↦ ⟪g y, N y⟫_ℝ
    let gT := fun y ↦ g y - f y • N y
    let V := fun y ↦ (f y - 2 * σ * φ y) • gT y
    ⟪bochnerVec φ x + antisymmDivVec b V N x, N x⟫_ℝ =
      ⟪gT x, fderiv ℝ N x (gT x)⟫_ℝ +
        (f x) ^ 2 * LinearMap.trace ℝ X (fderiv ℝ N x : X →ₗ[ℝ] X) -
        2 * σ * ‖gT x‖ ^ 2 +
        2 * (f x - σ * φ x) *
          (Δ φ x - ⟪H x (N x), N x⟫_ℝ -
            f x * LinearMap.trace ℝ X (fderiv ℝ N x : X →ₗ[ℝ] X)) := by
  intro g H f gT V
  have hgrad : ContDiff ℝ ∞ g := (toDual ℝ X).symm.contDiff.comp (hφ.fderiv_right (by simp))
  have hf_cd : ContDiff ℝ ∞ f := hgrad.inner ℝ hN
  have hgT_cd : ContDiff ℝ ∞ gT := hgrad.sub (hf_cd.smul hN)
  have ha_cd : ContDiff ℝ ∞ (fun y ↦ f y - 2 * σ * φ y) :=
    hf_cd.sub (contDiff_const.mul hφ)
  have hV_cd : ContDiff ℝ ∞ V := ha_cd.smul hgT_cd
  have hNN : ⟪N x, N x⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hN_unit, one_pow]
  have hgT_N : ⟪gT x, N x⟫_ℝ = 0 := by
    simp only [gT, f, inner_sub_left, real_inner_smul_left, hNN, mul_one, sub_self]
  have hVN : ⟪V x, N x⟫_ℝ = 0 := by
    simp only [V, real_inner_smul_left, hgT_N, mul_zero]
  have hJ := inner_antisymmDivVec_of_unit_orthog b hV_cd hN hN_unit hVN hDN_orth
  have hfd_f : ∀ w, fderiv ℝ f x w = ⟪H x w, N x⟫_ℝ + ⟪g x, fderiv ℝ N x w⟫_ℝ := fun w ↦ by
    have h := (hgrad.differentiable (by simp) x).hasFDerivAt.inner ℝ
      (hN.differentiable (by simp) x).hasFDerivAt
    rw [h.fderiv]
    simp only [ContinuousLinearMap.comp_apply, fderivInnerCLM_apply,
      ContinuousLinearMap.prod_apply]
    exact add_comm _ _
  have hfd_a : ∀ w, fderiv ℝ (fun y ↦ f y - 2 * σ * φ y) x w =
      fderiv ℝ f x w - 2 * σ * ⟪g x, w⟫_ℝ := fun w ↦ by
    have h1 := (hf_cd.differentiable (by simp) x).hasFDerivAt
    have h2 := (hφ.differentiable (by simp) x).hasFDerivAt.const_mul (2 * σ)
    rw [(h1.fun_sub h2).fderiv]
    simp only [sub_apply, smul_apply, smul_eq_mul]
    rw [show ⟪g x, w⟫_ℝ = fderiv ℝ φ x w from inner_gradient_left]
  have hfd_gT : ∀ w, fderiv ℝ gT x w =
      H x w - fderiv ℝ f x w • N x - f x • fderiv ℝ N x w := fun w ↦ by
    have h1 := (hgrad.differentiable (by simp) x).hasFDerivAt
    have h2 := (hf_cd.differentiable (by simp) x).hasFDerivAt.smul
      (hN.differentiable (by simp) x).hasFDerivAt
    change fderiv ℝ (g - f • N) x w = _
    rw [(h1.sub h2).fderiv]
    simp only [sub_apply, add_apply, smul_apply, smulRight_apply]
    abel
  have hfd_V : ∀ w, fderiv ℝ V x w =
      fderiv ℝ (fun y ↦ f y - 2 * σ * φ y) x w • gT x +
        (f x - 2 * σ * φ x) • fderiv ℝ gT x w := fun w ↦ by
    have h := (ha_cd.differentiable (by simp) x).hasFDerivAt.smul
      (hgT_cd.differentiable (by simp) x).hasFDerivAt
    change fderiv ℝ ((fun y ↦ f y - 2 * σ * φ y) • gT) x w = _
    rw [h.fderiv]
    simp only [add_apply, smul_apply, smulRight_apply]
    abel
  have hlin : ∀ (L : X →L[ℝ] ℝ) (v : X), ∑ i, ⟪b i, v⟫_ℝ * L (b i) = L v := fun L v ↦ by
    calc ∑ i, ⟪b i, v⟫_ℝ * L (b i)
        = ∑ i, L (⟪b i, v⟫_ℝ • b i) := Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul]
      _ = L (∑ i, ⟪b i, v⟫_ℝ • b i) := (map_sum _ _ _).symm
      _ = L v := by rw [b.sum_repr' v]
  have htr_gT : LinearMap.trace ℝ X (fderiv ℝ gT x : X →ₗ[ℝ] X) =
      Δ φ x - fderiv ℝ f x (N x) - f x * LinearMap.trace ℝ X (fderiv ℝ N x : X →ₗ[ℝ] X) := by
    rw [LinearMap.trace_eq_sum_inner _ b, laplacian_eq_trace_iteratedGradientChain_one,
      iteratedGradientChain_succ, iteratedGradientChain_zero,
      LinearMap.trace_eq_sum_inner _ b, LinearMap.trace_eq_sum_inner _ b,
      ← hlin (fderiv ℝ f x) (N x), Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [ContinuousLinearMap.coe_coe]
    rw [hfd_gT, inner_sub_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right]
    dsimp only [H, g]
    ring
  have htr_V : LinearMap.trace ℝ X (fderiv ℝ V x : X →ₗ[ℝ] X) =
      fderiv ℝ (fun y ↦ f y - 2 * σ * φ y) x (gT x) +
        (f x - 2 * σ * φ x) * LinearMap.trace ℝ X (fderiv ℝ gT x : X →ₗ[ℝ] X) := by
    rw [LinearMap.trace_eq_sum_inner _ b, LinearMap.trace_eq_sum_inner _ b,
      ← hlin (fderiv ℝ (fun y ↦ f y - 2 * σ * φ y) x) (gT x),
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [ContinuousLinearMap.coe_coe]
    rw [hfd_V, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    ring
  have hVN_deriv : ⟪fderiv ℝ V x (N x), N x⟫_ℝ =
      (f x - 2 * σ * φ x) * (⟪H x (N x), N x⟫_ℝ - fderiv ℝ f x (N x)) := by
    rw [hfd_V, inner_add_left, real_inner_smul_left, hgT_N, mul_zero, zero_add,
      real_inner_smul_left, hfd_gT, inner_sub_left, inner_sub_left,
      real_inner_smul_left, hNN, mul_one, real_inner_smul_left, hDN_orth (N x), mul_zero, sub_zero]
  have hga_gT : ⟪g x, gT x⟫_ℝ = ‖gT x‖ ^ 2 := by
    have hg_split : g x = gT x + f x • N x := by simp [gT]
    rw [hg_split, inner_add_left, real_inner_self_eq_norm_sq, real_inner_smul_left,
      real_inner_comm (gT x) (N x), hgT_N, mul_zero, add_zero]
  have hgDN_gT : ⟪g x, fderiv ℝ N x (gT x)⟫_ℝ = ⟪gT x, fderiv ℝ N x (gT x)⟫_ℝ := by
    have hg_split : g x = gT x + f x • N x := by simp [gT]
    rw [hg_split, inner_add_left, real_inner_smul_left,
      real_inner_comm (fderiv ℝ N x (gT x)) (N x), hDN_orth (gT x), mul_zero, add_zero]
  have hW_N : ⟪bochnerVec φ x, N x⟫_ℝ =
      Δ φ x * f x - f x * ⟪H x (N x), N x⟫_ℝ - ⟪H x (gT x), N x⟫_ℝ := by
    have hg_split : g x = gT x + f x • N x := by simp [gT]
    simp only [bochnerVec, inner_sub_left, real_inner_smul_left]
    change Δ φ x * f x - ⟪H x (g x), N x⟫_ℝ = _
    rw [hg_split, map_add, map_smul, inner_add_left, real_inner_smul_left]
    ring
  rw [inner_add_left, hW_N, hJ, htr_V, htr_gT, hVN_deriv, hfd_a, hfd_f, hga_gT, hgDN_gT]
  ring

end SmoothCalculus

/-! ### Section 2: Bounded derivative extractors and Sobolev transfer on open sets -/

section SobolevTransfer

/-- Multiplication by an `L^∞` function as a bounded linear operator on `L²(μ)`. -/
@[expose] def mulL2BoundL {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ}
    (hf : MemLp f ∞ μ) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  (ContinuousLinearMap.lsmul ℝ ℝ).holderL μ ∞ 2 2 (hf.toLp f)

/-- Application formula for `mulL2BoundL`. -/
theorem mulL2BoundL_apply {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ}
    (hf : MemLp f ∞ μ) (g : Lp ℝ 2 μ) :
    mulL2BoundL hf g = (ContinuousLinearMap.lsmul ℝ ℝ).holderL μ ∞ 2 2 (hf.toLp f) g := rfl

/-- Almost-everywhere evaluation formula for `mulL2BoundL`. -/
theorem mulL2BoundL_ae {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ}
    (hf : MemLp f ∞ μ) (g : Lp ℝ 2 μ) :
    (mulL2BoundL hf g : X → ℝ) =ᵐ[μ] fun x ↦ f x * g x := by
  filter_upwards [(ContinuousLinearMap.lsmul ℝ ℝ).coeFn_holder (r := 2) (hf.toLp f) g,
    hf.coeFn_toLp] with x hx hfx
  simpa only [mulL2BoundL, ContinuousLinearMap.holderL_apply_apply, hfx,
    ContinuousLinearMap.lsmul_apply, smul_eq_mul] using hx

/-- Assemble a bounded linear map into `W1p volume Ω₀ 2` from value and gradient CLMs. -/
@[expose] def mkW1pCLM {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {Ω₀ : Opens X}
    (valL : Y →L[ℝ] Lp ℝ 2 (volume.restrict (Ω₀ : Set X)))
    (gradL : Y →L[ℝ] Lp X 2 (volume.restrict (Ω₀ : Set X)))
    (hweak : ∀ u, HasWeakFDerivOn volume Ω₀ (valL u) (fun x ↦ innerSL ℝ (gradL u x))) :
    Y →L[ℝ] W1p volume Ω₀ 2 := by
  let f : Y →ₗ[ℝ] W1p volume Ω₀ 2 :=
    { toFun := fun u ↦ W1p.mk (valL u) (gradL u) (hweak u)
      map_add' := fun u v ↦ by
        apply W1p.ext_value
        calc W1p.value (W1p.mk (valL (u + v)) (gradL (u + v)) (hweak (u + v)))
            = valL (u + v) := W1p.value_mk _ _ _
          _ = valL u + valL v := map_add valL u v
          _ = W1p.value (W1p.mk (valL u) (gradL u) (hweak u)) +
                W1p.value (W1p.mk (valL v) (gradL v) (hweak v)) := by
              rw [W1p.value_mk, W1p.value_mk]
          _ = W1p.value (W1p.mk (valL u) (gradL u) (hweak u) +
                W1p.mk (valL v) (gradL v) (hweak v)) := by
              rw [← W1p.valueL_apply, ← W1p.valueL_apply, ← W1p.valueL_apply, map_add]
      map_smul' := fun c u ↦ by
        apply W1p.ext_value
        calc W1p.value (W1p.mk (valL (c • u)) (gradL (c • u)) (hweak (c • u)))
            = valL (c • u) := W1p.value_mk _ _ _
          _ = c • valL u := map_smul valL c u
          _ = c • W1p.value (W1p.mk (valL u) (gradL u) (hweak u)) := by rw [W1p.value_mk]
          _ = W1p.value (c • W1p.mk (valL u) (gradL u) (hweak u)) := by
              rw [← W1p.valueL_apply, ← W1p.valueL_apply, map_smul] }
  refine f.mkContinuous (‖valL‖ + ‖gradL‖) fun u ↦
    (W1p.norm_le_norm_value_add_norm_gradient (f u)).trans ?_
  have hval_f : W1p.value (f u) = valL u := W1p.value_mk _ _ _
  have hgrad_f : W1p.gradient (f u) = gradL u := W1p.gradient_mk _ _ _
  rw [hval_f, hgrad_f, add_mul]
  exact add_le_add (valL.le_opNorm u) (gradL.le_opNorm u)

/-- Value projection of `mkW1pCLM`. -/
@[simp]
theorem value_mkW1pCLM {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {Ω₀ : Opens X}
    (valL : Y →L[ℝ] Lp ℝ 2 (volume.restrict (Ω₀ : Set X)))
    (gradL : Y →L[ℝ] Lp X 2 (volume.restrict (Ω₀ : Set X)))
    (hweak : ∀ u, HasWeakFDerivOn volume Ω₀ (valL u) (fun x ↦ innerSL ℝ (gradL u x))) (u : Y) :
    W1p.value (mkW1pCLM valL gradL hweak u) = valL u :=
  W1p.value_mk _ _ _

/-- Gradient projection of `mkW1pCLM`. -/
@[simp]
theorem gradient_mkW1pCLM {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {Ω₀ : Opens X}
    (valL : Y →L[ℝ] Lp ℝ 2 (volume.restrict (Ω₀ : Set X)))
    (gradL : Y →L[ℝ] Lp X 2 (volume.restrict (Ω₀ : Set X)))
    (hweak : ∀ u, HasWeakFDerivOn volume Ω₀ (valL u) (fun x ↦ innerSL ℝ (gradL u x))) (u : Y) :
    W1p.gradient (mkW1pCLM valL gradL hweak u) = gradL u :=
  W1p.gradient_mk _ _ _

/-- First directional derivative `u ↦ ⟪∇u, e⟫` as a bounded linear map
`W^{2,2}(Ω₀) →L[ℝ] W^{1,2}(Ω₀)` on any open subset `Ω₀` of a finite-dimensional inner product
space `X`. -/
@[expose] def wkpPartial1L {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] {Ω₀ : Opens X} (e : X) :
    Wkp volume Ω₀ 2 2 →L[ℝ] W1p volume Ω₀ 2 := by
  let μ := volume.restrict (Ω₀ : Set X)
  let valL : Wkp volume Ω₀ 2 2 →L[ℝ] Lp ℝ 2 μ :=
    ((innerSL ℝ e).compLpL 2 μ).comp
      ((Wkp.iteratedGradientL (mu := volume) (Omega := Ω₀) (p := 2) 0).comp
        (Wkp.lowerOrderL (mu := volume) (Omega := Ω₀) (p := 2) 1))
  let gradL : Wkp volume Ω₀ 2 2 →L[ℝ] Lp X 2 μ :=
    ((ContinuousLinearMap.apply ℝ X e).compLpL 2 μ).comp
      (Wkp.iteratedGradientL (mu := volume) (Omega := Ω₀) (p := 2) 1)
  refine mkW1pCLM valL gradL fun u ↦ ?_
  have h0 := (Wkp.hasWeakFDerivOn_iteratedGradient 0 u).clm_comp (innerSL ℝ e)
  have hval_ae : (valL u : X → ℝ) =ᵐ[μ]
      fun x ↦ ⟪e, Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) x⟫_ℝ := by
    change (((innerSL ℝ e).compLpL 2 μ (Wkp.iteratedGradientL 0 (Wkp.lowerOrderL 1 u))) : _)
      =ᵐ[μ] _
    rw [Wkp.lowerOrderL_apply, Wkp.iteratedGradientL_apply]
    exact (innerSL ℝ e).coeFn_compLpL _
  have hgrad_ae : (fun x ↦ innerSL ℝ (gradL u x)) =ᵐ[μ]
      fun x ↦ (innerSL ℝ e).comp (Wkp.iteratedGradient 1 u x) := by
    have hge : gradL u = (ContinuousLinearMap.apply ℝ X e).compLpL 2 μ
        (Wkp.iteratedGradient 1 u) := by
      dsimp only [gradL]; rw [ContinuousLinearMap.comp_apply, Wkp.iteratedGradientL_apply]
    rw [hge]
    filter_upwards [(ContinuousLinearMap.apply ℝ X e).coeFn_compLpL (Wkp.iteratedGradient 1 u),
      Wkp.adjoint_iteratedGradient_one_ae_eq u] with x hgx hadj
    ext v
    simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply]
    rw [hgx, ContinuousLinearMap.apply_apply, ← ContinuousLinearMap.adjoint_inner_right, hadj,
      real_inner_comm]
  exact (h0.congr_ae hval_ae.symm).congr_ae_deriv hgrad_ae.symm

/-- Almost-everywhere value formula for `wkpPartial1L`. -/
theorem wkpPartial1L_value_ae {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] {Ω₀ : Opens X}
    (e : X) (u : Wkp volume Ω₀ 2 2) :
    (W1p.value (wkpPartial1L e u) : X → ℝ)
      =ᵐ[volume.restrict (Ω₀ : Set X)]
      fun x ↦ ⟪e, Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) x⟫_ℝ := by
  simp only [wkpPartial1L, mkW1pCLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
    W1p.value_mk, ContinuousLinearMap.comp_apply]
  rw [Wkp.lowerOrderL_apply, Wkp.iteratedGradientL_apply]
  exact (innerSL ℝ e).coeFn_compLpL _

/-- Almost-everywhere gradient formula for `wkpPartial1L`. -/
theorem wkpPartial1L_gradient_ae {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] {Ω₀ : Opens X}
    (e : X) (u : Wkp volume Ω₀ 2 2) :
    (W1p.gradient (wkpPartial1L e u) : X → X)
      =ᵐ[volume.restrict (Ω₀ : Set X)]
      fun x ↦ Wkp.iteratedGradient 1 u x e := by
  simp only [wkpPartial1L, mkW1pCLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
    W1p.gradient_mk, ContinuousLinearMap.comp_apply]
  rw [Wkp.iteratedGradientL_apply]
  exact (ContinuousLinearMap.apply ℝ X e).coeFn_compLpL _

/-- Pointwise contraction `H ↦ ⟪e₂, H e₁⟫` on `IteratedGradient X 1`. -/
@[expose] def partial2ValMap {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (e₁ e₂ : X) : IteratedGradient X 1 →L[ℝ] ℝ :=
  (innerSL ℝ e₂).comp (ContinuousLinearMap.apply ℝ X e₁)

/-- Application lemma for `partial2ValMap`. -/
theorem partial2ValMap_apply {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (e₁ e₂ : X) (H : IteratedGradient X 1) :
    partial2ValMap e₁ e₂ H = ⟪e₂, H e₁⟫_ℝ := rfl

/-- Pointwise gradient contraction `T ↦ toDual⁻¹(L_val ∘ T)` on `IteratedGradient X 2`. -/
@[expose] def partial2GradMap {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] (e₁ e₂ : X) : IteratedGradient X 2 →L[ℝ] X :=
  (toDual ℝ X).symm.toLinearIsometry.toContinuousLinearMap.comp
    (ContinuousLinearMap.compL ℝ X (IteratedGradient X 1) ℝ (partial2ValMap e₁ e₂))

/-- Inner product characterization of `partial2GradMap`. -/
theorem partial2GradMap_inner {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] (e₁ e₂ : X) (T : IteratedGradient X 2) (v : X) :
    ⟪partial2GradMap e₁ e₂ T, v⟫_ℝ = partial2ValMap e₁ e₂ (T v) := by
  change ⟪(toDual ℝ X).symm ((partial2ValMap e₁ e₂).comp T), v⟫_ℝ = _
  rw [toDual_symm_apply]
  rfl

/-- Weak Fréchet derivative of the second directional derivative entry of a `W^{3,2}` function. -/
theorem wkpPartial2L_hasWeakFDerivOn {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    {Ω₀ : Opens X} (e₁ e₂ : X) (U : Wkp volume Ω₀ 2 3) :
    HasWeakFDerivOn volume Ω₀
      ((((partial2ValMap e₁ e₂).compLpL 2 (volume.restrict (Ω₀ : Set X))).comp
        ((Wkp.iteratedGradientL (mu := volume) (Omega := Ω₀) (p := 2) 1).comp
          (Wkp.lowerOrderL (mu := volume) (Omega := Ω₀) (p := 2) 2))) U)
      (fun x ↦ innerSL ℝ
        ((((partial2GradMap e₁ e₂).compLpL 2 (volume.restrict (Ω₀ : Set X))).comp
          (Wkp.iteratedGradientL (mu := volume) (Omega := Ω₀) (p := 2) 2)) U x)) := by
  let μ := volume.restrict (Ω₀ : Set X)
  have h0 := (Wkp.hasWeakFDerivOn_iteratedGradient 1 U).clm_comp (partial2ValMap e₁ e₂)
  simp only [ContinuousLinearMap.comp_apply]
  rw [Wkp.lowerOrderL_apply, Wkp.iteratedGradientL_apply, Wkp.iteratedGradientL_apply]
  have hval_ae := (partial2ValMap e₁ e₂).coeFn_compLpL (p := 2) (μ := μ)
    (Wkp.iteratedGradient 1 (Wkp.lowerOrder 2 U))
  have hgrad_ae : (fun x ↦ innerSL ℝ (((partial2GradMap e₁ e₂).compLpL 2 μ)
        (Wkp.iteratedGradient 2 U) x)) =ᵐ[μ]
      fun x ↦ (partial2ValMap e₁ e₂).comp (Wkp.iteratedGradient 2 U x) := by
    filter_upwards [(partial2GradMap e₁ e₂).coeFn_compLpL (p := 2) (μ := μ)
      (Wkp.iteratedGradient 2 U)] with x hgx
    ext v
    simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply]
    rw [hgx, partial2GradMap_inner]
  exact (h0.congr_ae hval_ae.symm).congr_ae_deriv hgrad_ae.symm

/-- Second directional derivative `U ↦ ⟪e₂, (D²U) e₁⟫` as a bounded linear map
`W^{3,2}(Ω₀) →L[ℝ] W^{1,2}(Ω₀)` on any open subset `Ω₀` of a finite-dimensional inner product
space `X`. -/
@[expose] def wkpPartial2L {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] {Ω₀ : Opens X} (e₁ e₂ : X) :
    Wkp volume Ω₀ 2 3 →L[ℝ] W1p volume Ω₀ 2 :=
  mkW1pCLM
    (((partial2ValMap e₁ e₂).compLpL 2 (volume.restrict (Ω₀ : Set X))).comp
      ((Wkp.iteratedGradientL (mu := volume) (Omega := Ω₀) (p := 2) 1).comp
        (Wkp.lowerOrderL (mu := volume) (Omega := Ω₀) (p := 2) 2)))
    (((partial2GradMap e₁ e₂).compLpL 2 (volume.restrict (Ω₀ : Set X))).comp
      (Wkp.iteratedGradientL (mu := volume) (Omega := Ω₀) (p := 2) 2))
    (fun U ↦ wkpPartial2L_hasWeakFDerivOn e₁ e₂ U)

/-- Almost-everywhere value formula for `wkpPartial2L`. -/
theorem wkpPartial2L_value_ae {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] {Ω₀ : Opens X}
    (e₁ e₂ : X) (U : Wkp volume Ω₀ 2 3) :
    (W1p.value (wkpPartial2L e₁ e₂ U) : X → ℝ)
      =ᵐ[volume.restrict (Ω₀ : Set X)]
      fun x ↦ ⟪e₂, Wkp.iteratedGradient 1 (Wkp.lowerOrder 2 U) x e₁⟫_ℝ := by
  have heq : W1p.value (wkpPartial2L e₁ e₂ U) =
      ((partial2ValMap e₁ e₂).compLpL 2 (volume.restrict (Ω₀ : Set X)))
        (Wkp.iteratedGradient 1 (Wkp.lowerOrder 2 U)) := by
    simp only [wkpPartial2L, value_mkW1pCLM, ContinuousLinearMap.comp_apply]
    rw [Wkp.lowerOrderL_apply, Wkp.iteratedGradientL_apply]
  refine (EventuallyEq.of_eq (congrArg (fun g : Lp ℝ 2 _ ↦ (g : X → ℝ)) heq)).trans ?_
  exact (partial2ValMap e₁ e₂).coeFn_compLpL (p := 2) _

/-- Almost-everywhere Hessian formula for a restricted test function in `W^{2,2}(Ω₀)`. -/
theorem testFun_iteratedGradient1_ae {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] {Ω₀ : Opens X}
    (φ : 𝓓((⊤ : Opens X), ℝ)) :
    (Wkp.iteratedGradient 1 (Wkp.restrictL (le_top : Ω₀ ≤ ⊤) 2
      (Wkp.ofTestFunctionₗ (mu := volume) (Omega := ⊤) (p := 2) 2 φ)) :
      X → (X →L[ℝ] X))
      =ᵐ[volume.restrict (Ω₀ : Set X)]
      fderiv ℝ (gradient (φ : X → ℝ)) := by
  refine (Wkp.iteratedGradient_restrictL_ae (le_top : Ω₀ ≤ ⊤) 1 _).trans ?_
  rw [Wkp.iteratedGradient_ofTestFunctionₗ 1 φ]
  exact ((iteratedGradientTestFunctionLp_apply_ae (mu := volume) 2 1 φ).filter_mono
    (ae_mono (Measure.restrict_mono (le_top : Ω₀ ≤ ⊤) le_rfl))).mono fun x hx ↦ by
      simpa [iteratedGradientTestFunction_def, iteratedGradientChain_succ,
        iteratedGradientChain_zero] using hx

/-- `lowerOrder 2` of a restricted `W^{3,2}` test function is its `W^{2,2}` restriction. -/
theorem lowerOrder_testFun3_eq_testFun2 {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] {Ω₀ : Opens X}
    (φ : 𝓓((⊤ : Opens X), ℝ)) :
    Wkp.lowerOrder 2 (Wkp.restrictL (le_top : Ω₀ ≤ ⊤) 3
      (Wkp.ofTestFunctionₗ (mu := volume) (Omega := ⊤) (p := 2) 3 φ)) =
      Wkp.restrictL (le_top : Ω₀ ≤ ⊤) 2
        (Wkp.ofTestFunctionₗ (mu := volume) (Omega := ⊤) (p := 2) 2 φ) := by
  apply Wkp.ext 2; apply Lp.ext
  rw [← Wkp.value_succ 2]
  exact (Wkp.value_restrictL_ofTestFunctionₗ_ae (le_top : Ω₀ ≤ ⊤) 3 φ).trans
    (Wkp.value_restrictL_ofTestFunctionₗ_ae (le_top : Ω₀ ≤ ⊤) 2 φ).symm

/-- `L^∞` membership on `μ.restrict (frontier Ω₀)` for a continuous function on a bounded
domain's closure. -/
theorem memLp_top_frontier_of_continuous {X : Type*} [NormedAddCommGroup X] [ProperSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} {Ω₀ : Opens X}
    (hb : Bornology.IsBounded (Ω₀ : Set X)) {f : X → ℝ} (hf : Continuous f) :
    MemLp f ∞ (μ.restrict (frontier (Ω₀ : Set X))) := by
  obtain ⟨M, hM⟩ := hb.isCompact_closure.exists_bound_of_continuousOn hf.continuousOn
  exact memLp_top_of_bound hf.aestronglyMeasurable M <|
    (ae_restrict_mem isClosed_frontier.measurableSet).mono fun x hx ↦
      hM x (frontier_subset_closure hx)

/-- Pointwise a.e. evaluation of a finite sum in `Lp ℝ 2 μ`. -/
theorem coeFn_finset_sum_lp {X ι : Type*} [MeasurableSpace X] {μ : Measure X}
    (s : Finset ι) (g : ι → Lp ℝ 2 μ) :
    ((∑ i ∈ s, g i : Lp ℝ 2 μ) : X → ℝ) =ᵐ[μ] fun x ↦ ∑ i ∈ s, g i x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (Lp.coeFn_zero ℝ 2 μ).mono fun _ hx ↦ hx
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      filter_upwards [Lp.coeFn_add (g a) (∑ i ∈ s, g i), ih] with x h1 h2
      rw [h1, Pi.add_apply, h2, Finset.sum_insert ha]

end SobolevTransfer

/-! ### Section 3: Green and Bochner–Reilly integral identities on smooth convex domains -/

section SmoothConvexDomains

/-- Pure-algebra congruence for the pointwise Bochner–Reilly boundary integrand. -/
private theorem bochner_reilly_pt_congr {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] (A : X →L[ℝ] X) (trν σ : ℝ)
    {g₁ g₂ : X} {f₁ f₂ u₁ u₂ t₁ t₂ h₁ h₂ : ℝ}
    (hg : g₁ = g₂) (hf : f₁ = f₂) (hu : u₁ = u₂) (ht : t₁ = t₂) (hh : h₁ = h₂) :
    ⟪g₁, A g₁⟫_ℝ + f₁ ^ 2 * trν - 2 * σ * ‖g₁‖ ^ 2 +
        2 * (f₁ - σ * u₁) * (t₁ - h₁ - f₁ * trν) =
      ⟪g₂, A g₂⟫_ℝ + f₂ ^ 2 * trν - 2 * σ * ‖g₂‖ ^ 2 +
        2 * (f₂ - σ * u₂) * (t₂ - h₂ - f₂ * trν) := by
  rw [hg, hf, hu, ht, hh]

/-- Pure-algebra congruence assembling the Bochner–Reilly RHS from `Lp` evaluations. -/
theorem bochner_reilly_rhs_alg {d₁ d₂ f₁ f₂ t₁ n₁ n₂ w₁ w₂ q₁ trH Hnn trν σ : ℝ}
    (hd : d₁ = d₂) (hf : f₁ = f₂) (ht : t₁ = trν * f₂) (hn : n₁ = n₂)
    (hw : w₁ = w₂) (hq : q₁ = trH - Hnn - trν * f₂) :
    d₁ + f₁ * t₁ - 2 * σ * n₁ + 2 * (w₁ * q₁) =
      d₂ + f₂ ^ 2 * trν - 2 * σ * n₂ + 2 * w₂ * (trH - Hnn - f₂ * trν) := by
  rw [hd, hf, ht, hn, hw, hq]
  ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Evaluation of `wkpPartial1L` and `wkpPartial2L` traces on restricted test functions. -/
private theorem testFun_traces_wkp3
    {Ω₀ : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    (hΩ₀ : (Ω₀ : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : Bornology.IsBounded (Ω₀ : Set (WithLp 2 (ℝ × E))))
    (φ : 𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), ℝ)) :
    let σm := (μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
      (frontier (Ω₀ : Set (WithLp 2 (ℝ × E))))
    let Tr := W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ₀ hb
    let U := Wkp.restrictL (le_top : Ω₀ ≤ ⊤) 3
      (Wkp.ofTestFunctionₗ (mu := volume) (Omega := ⊤) (p := 2) 3 φ)
    ((Tr (Wkp.firstOrder 2 U) : WithLp 2 (ℝ × E) → ℝ) =ᵐ[σm] φ) ∧
    (∀ e : WithLp 2 (ℝ × E), (Tr (wkpPartial1L e (Wkp.lowerOrder 2 U)) : WithLp 2 (ℝ × E) → ℝ)
      =ᵐ[σm] fun x ↦ ⟪e, gradient (φ : WithLp 2 (ℝ × E) → ℝ) x⟫_ℝ) ∧
    (∀ e₁ e₂ : WithLp 2 (ℝ × E), (Tr (wkpPartial2L e₁ e₂ U) : WithLp 2 (ℝ × E) → ℝ)
      =ᵐ[σm] fun x ↦ ⟪e₂, fderiv ℝ (gradient (φ : WithLp 2 (ℝ × E) → ℝ)) x e₁⟫_ℝ) := by
  intro σm Tr U
  have hgrad_cd : ContDiff ℝ ∞ (gradient (φ : WithLp 2 (ℝ × E) → ℝ)) :=
    (toDual ℝ (WithLp 2 (ℝ × E))).symm.contDiff.comp (φ.contDiff.fderiv_right (by simp))
  have hH_cd : ContDiff ℝ ∞ (fderiv ℝ (gradient (φ : WithLp 2 (ℝ × E) → ℝ))) :=
    hgrad_cd.fderiv_right (by simp)
  have hval_U : (W1p.value (Wkp.firstOrder 2 U) : WithLp 2 (ℝ × E) → ℝ)
      =ᵐ[volume.restrict (Ω₀ : Set (WithLp 2 (ℝ × E)))] φ := by
    rw [Wkp.value_firstOrder 2 U]
    exact Wkp.value_restrictL_ofTestFunctionₗ_ae (le_top : Ω₀ ≤ ⊤) 3 φ
  have hgrad_U : (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 (Wkp.lowerOrder 2 U)) :
        WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E))
      =ᵐ[volume.restrict (Ω₀ : Set (WithLp 2 (ℝ × E)))] gradient (φ : WithLp 2 (ℝ × E) → ℝ) := by
    have hlo : Wkp.lowerOrder 1 (Wkp.lowerOrder 2 U) =
        Wkp.restrictL (le_top : Ω₀ ≤ ⊤) 1
          (Wkp.ofTestFunctionₗ (mu := volume) (Omega := ⊤) (p := 2) 1 φ) := by
      apply Wkp.ext 1; apply Lp.ext
      rw [← Wkp.value_succ 1, ← Wkp.value_succ 2, ← Wkp.value_firstOrder 2 U]
      exact hval_U.trans (Wkp.value_restrictL_ofTestFunctionₗ_ae (le_top : Ω₀ ≤ ⊤) 1 φ).symm
    rw [hlo]
    refine (Wkp.iteratedGradient_restrictL_ae (le_top : Ω₀ ≤ ⊤) 0 _).trans ?_
    rw [Wkp.iteratedGradient_ofTestFunctionₗ 0 φ]
    exact ((iteratedGradientTestFunctionLp_apply_ae (mu := volume) 2 0 φ).filter_mono
      (ae_mono (Measure.restrict_mono (le_top : Ω₀ ≤ ⊤) le_rfl))).mono fun x hx ↦ by
        simpa [iteratedGradientTestFunction_zero] using hx
  have hH_U : (Wkp.iteratedGradient 1 (Wkp.lowerOrder 2 U) :
        WithLp 2 (ℝ × E) → (WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E)))
      =ᵐ[volume.restrict (Ω₀ : Set (WithLp 2 (ℝ × E)))]
      fderiv ℝ (gradient (φ : WithLp 2 (ℝ × E) → ℝ)) := by
    rw [lowerOrder_testFun3_eq_testFun2 φ]
    exact testFun_iteratedGradient1_ae φ
  refine ⟨W1p.frontierTrace_ae_eq_of_continuousOn ENNReal.ofNat_ne_top hΩ₀ hb
      φ.continuous.continuousOn hval_U, fun e ↦ ?_, fun e₁ e₂ ↦ ?_⟩
  · refine W1p.frontierTrace_ae_eq_of_continuousOn ENNReal.ofNat_ne_top hΩ₀ hb
      (continuous_const.inner hgrad_cd.continuous).continuousOn ?_
    refine (wkpPartial1L_value_ae e (Wkp.lowerOrder 2 U)).trans ?_
    exact hgrad_U.mono fun x hx ↦ congrArg (⟪e, ·⟫_ℝ) hx
  · refine W1p.frontierTrace_ae_eq_of_continuousOn ENNReal.ofNat_ne_top hΩ₀ hb
      (continuous_const.inner (hH_cd.continuous.clm_apply continuous_const)).continuousOn ?_
    refine (wkpPartial2L_value_ae e₁ e₂ U).trans ?_
    exact hH_U.mono fun x hx ↦ congrArg (fun T ↦ ⟪e₂, T e₁⟫_ℝ) hx

/-- Auxiliary CLMs `(trHL, fTrL)` representing `ΔU` in `L²(Ω₀)` and `∂_ν U` in `L²(∂Ω₀)`. -/
private theorem exists_green_clms
    {Ω₀ : Opens (WithLp 2 (ℝ × E))} {ψ : WithLp 2 (ℝ × E) → ℝ} {r R : ℝ}
    (h : IsSmoothConvexDomain Ω₀ ψ r R) {L : ℝ≥0}
    (hΩ₀ : (Ω₀ : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    {ν_ext : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)} (hν_cd : ContDiff ℝ ∞ ν_ext) :
    let b := stdOrthonormalBasis ℝ (WithLp 2 (ℝ × E))
    let Tr := W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ₀ h.isBounded
    let μ := volume.restrict (Ω₀ : Set (WithLp 2 (ℝ × E)))
    let σm := (μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
      (frontier (Ω₀ : Set (WithLp 2 (ℝ × E))))
    ∃ (trHL : Wkp volume Ω₀ 2 3 →L[ℝ] Lp ℝ 2 μ) (fTrL : Wkp volume Ω₀ 2 3 →L[ℝ] Lp ℝ 2 σm),
      (∀ W, (trHL W : WithLp 2 (ℝ × E) → ℝ) =ᵐ[μ] fun x ↦ LinearMap.trace ℝ (WithLp 2 (ℝ × E))
        (Wkp.iteratedGradient 1 (Wkp.lowerOrder 2 W) x :
          WithLp 2 (ℝ × E) →ₗ[ℝ] WithLp 2 (ℝ × E))) ∧
      (∀ W, (fTrL W : WithLp 2 (ℝ × E) → ℝ) =ᵐ[σm]
        fun x ↦ ∑ i, ⟪ν_ext x, b i⟫_ℝ * Tr (wkpPartial1L (b i) (Wkp.lowerOrder 2 W)) x) := by
  intro b Tr μ σm
  have hν_mem : ∀ i, MemLp (fun x ↦ ⟪ν_ext x, b i⟫_ℝ) ∞ σm := fun i ↦
    memLp_top_frontier_of_continuous h.isBounded (hν_cd.continuous.inner continuous_const)
  refine ⟨((traceCLM ℝ (WithLp 2 (ℝ × E))).compLpL 2 μ).comp
      ((Wkp.iteratedGradientL 1).comp (Wkp.lowerOrderL 2)),
    ∑ i, (mulL2BoundL (hν_mem i)).comp
      (Tr.comp ((wkpPartial1L (b i)).comp (Wkp.lowerOrderL 2))), fun W ↦ ?_, fun W ↦ ?_⟩
  · have heq : (((traceCLM ℝ (WithLp 2 (ℝ × E))).compLpL 2 μ).comp
        ((Wkp.iteratedGradientL 1).comp (Wkp.lowerOrderL 2))) W =
        (traceCLM ℝ (WithLp 2 (ℝ × E))).compLpL 2 μ
          (Wkp.iteratedGradient 1 (Wkp.lowerOrder 2 W)) := by
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        Wkp.lowerOrderL_apply, Wkp.iteratedGradientL_apply]
    refine (EventuallyEq.of_eq (congrArg (fun g : Lp ℝ 2 μ ↦ (g : WithLp 2 (ℝ × E) → ℝ))
      heq)).trans ?_
    exact ((traceCLM ℝ (WithLp 2 (ℝ × E))).coeFn_compLpL _).mono fun x hx ↦ by
      simpa only [traceCLM_apply] using hx
  · have hfTr_eq : (∑ i, (mulL2BoundL (hν_mem i)).comp
        (Tr.comp ((wkpPartial1L (b i)).comp (Wkp.lowerOrderL 2)))) W = ∑ i,
        mulL2BoundL (hν_mem i) (Tr (wkpPartial1L (b i) (Wkp.lowerOrder 2 W))) := by
      rw [sum_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [ContinuousLinearMap.comp_apply]; rw [Wkp.lowerOrderL_apply]
    refine (EventuallyEq.of_eq (congrArg (fun g : Lp ℝ 2 σm ↦ (g : WithLp 2 (ℝ × E) → ℝ))
      hfTr_eq)).trans ?_
    filter_upwards [coeFn_finset_sum_lp Finset.univ fun i ↦
        mulL2BoundL (hν_mem i) (Tr (wkpPartial1L (b i) (Wkp.lowerOrder 2 W))),
      ae_all_iff.2 fun i ↦ mulL2BoundL_ae (hν_mem i)
        (Tr (wkpPartial1L (b i) (Wkp.lowerOrder 2 W)))] with x hx1 hx2
    exact hx1.trans (Finset.sum_congr rfl fun i _ ↦ hx2 i)

/-- Green's first identity evaluated on pairs of restricted `𝓓(⊤, ℝ)` test functions. -/
private theorem wkp_green_identity_testFun
    {Ω₀ : Opens (WithLp 2 (ℝ × E))} {ψ : WithLp 2 (ℝ × E) → ℝ} {r R : ℝ}
    (h : IsSmoothConvexDomain Ω₀ ψ r R) {L : ℝ≥0}
    (hΩ₀ : (Ω₀ : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    {ν_ext : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)}
    (hν_bdry : ∀ x ∈ frontier (Ω₀ : Set (WithLp 2 (ℝ × E))),
      ν_ext x = smoothOutwardNormal ψ x)
    {trHL : Wkp volume Ω₀ 2 3 →L[ℝ] Lp ℝ 2 (volume.restrict (Ω₀ : Set (WithLp 2 (ℝ × E))))}
    {fTrL : Wkp volume Ω₀ 2 3 →L[ℝ] Lp ℝ 2
      ((μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
        (frontier (Ω₀ : Set (WithLp 2 (ℝ × E)))))}
    (htrH_ae : ∀ W, (trHL W : WithLp 2 (ℝ × E) → ℝ) =ᵐ[volume.restrict (Ω₀ : Set _)]
      fun x ↦ LinearMap.trace ℝ (WithLp 2 (ℝ × E))
        (Wkp.iteratedGradient 1 (Wkp.lowerOrder 2 W) x :
          WithLp 2 (ℝ × E) →ₗ[ℝ] WithLp 2 (ℝ × E)))
    (hfTr_ae : ∀ W, (fTrL W : WithLp 2 (ℝ × E) → ℝ) =ᵐ[(μHE[finrank ℝ E] : Measure _).restrict
        (frontier (Ω₀ : Set _))]
      fun x ↦ ∑ i, ⟪ν_ext x, stdOrthonormalBasis ℝ (WithLp 2 (ℝ × E)) i⟫_ℝ *
        W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ₀ h.isBounded
          (wkpPartial1L (stdOrthonormalBasis ℝ (WithLp 2 (ℝ × E)) i) (Wkp.lowerOrder 2 W)) x)
    (φ ψ_v : 𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), ℝ)) :
    let W := Wkp.restrictL (le_top : Ω₀ ≤ ⊤) 3
      (Wkp.ofTestFunctionₗ (mu := volume) (Omega := ⊤) (p := 2) 3 φ)
    let w := W1p.restrictL (le_top : Ω₀ ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 ψ_v)
    ⟪W1p.gradient (Wkp.firstOrder 2 W), W1p.gradient w⟫_ℝ + ⟪trHL W, W1p.value w⟫_ℝ =
      ⟪fTrL W, W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ₀ h.isBounded w⟫_ℝ := by
  intro W w
  let b := stdOrthonormalBasis ℝ (WithLp 2 (ℝ × E))
  let Tr := W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ₀ h.isBounded
  let μ := volume.restrict (Ω₀ : Set (WithLp 2 (ℝ × E)))
  let σm := (μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
    (frontier (Ω₀ : Set (WithLp 2 (ℝ × E))))
  have hinner_real : ∀ a c : ℝ, a * c = ⟪a, c⟫_ℝ := fun a c ↦ by
    rw [RCLike.inner_apply, conj_trivial, mul_comm]
  have hgrad_φ : ContDiff ℝ ∞ (gradient (φ : WithLp 2 (ℝ × E) → ℝ)) :=
    (toDual ℝ (WithLp 2 (ℝ × E))).symm.contDiff.comp (φ.contDiff.fderiv_right (by simp))
  have hV_cd : ContDiff ℝ ∞ (fun x ↦ ψ_v x • gradient (φ : WithLp 2 (ℝ × E) → ℝ) x) :=
    ψ_v.contDiff.smul hgrad_φ
  have hgg := integral_trace_fderiv_eq_frontier_of_isSmoothConvexDomain h (hV_cd.of_le (by simp))
  have hdiv : ∀ x, LinearMap.trace ℝ (WithLp 2 (ℝ × E))
      (fderiv ℝ (fun y ↦ ψ_v y • gradient (φ : WithLp 2 (ℝ × E) → ℝ) y) x :
        WithLp 2 (ℝ × E) →ₗ[ℝ] WithLp 2 (ℝ × E)) =
      ⟪gradient (φ : WithLp 2 (ℝ × E) → ℝ) x, gradient (ψ_v : WithLp 2 (ℝ × E) → ℝ) x⟫_ℝ +
        Δ (φ : WithLp 2 (ℝ × E) → ℝ) x * ψ_v x := fun x ↦ by
    have hfd := (ψ_v.contDiff.differentiable (by simp) x).hasFDerivAt.smul
      (hgrad_φ.differentiable (by simp) x).hasFDerivAt
    have hfeq : fderiv ℝ (fun y ↦ ψ_v y • gradient (φ : WithLp 2 (ℝ × E) → ℝ) y) x =
        ψ_v x • fderiv ℝ (gradient (φ : WithLp 2 (ℝ × E) → ℝ)) x +
          (fderiv ℝ (ψ_v : WithLp 2 (ℝ × E) → ℝ) x).smulRight
            (gradient (φ : WithLp 2 (ℝ × E) → ℝ) x) := hfd.fderiv
    rw [hfeq, LinearMap.trace_eq_sum_inner _ b,
      laplacian_eq_trace_iteratedGradientChain_one, iteratedGradientChain_succ,
      iteratedGradientChain_zero, LinearMap.trace_eq_sum_inner _ b]
    have hsum : ∑ i, ⟪b i,
        ((ψ_v x • fderiv ℝ (gradient (φ : WithLp 2 (ℝ × E) → ℝ)) x +
          (fderiv ℝ (ψ_v : WithLp 2 (ℝ × E) → ℝ) x).smulRight
            (gradient (φ : WithLp 2 (ℝ × E) → ℝ) x) :
            WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E)) :
            WithLp 2 (ℝ × E) →ₗ[ℝ] WithLp 2 (ℝ × E)) (b i)⟫_ℝ =
        ψ_v x * (∑ i, ⟪b i, ((fderiv ℝ (gradient (φ : WithLp 2 (ℝ × E) → ℝ)) x :
            WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E)) :
            WithLp 2 (ℝ × E) →ₗ[ℝ] WithLp 2 (ℝ × E)) (b i)⟫_ℝ) +
          ∑ i, ⟪b i, gradient (φ : WithLp 2 (ℝ × E) → ℝ) x⟫_ℝ *
            ⟪b i, gradient (ψ_v : WithLp 2 (ℝ × E) → ℝ) x⟫_ℝ := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [ContinuousLinearMap.coe_coe, add_apply, smul_apply, smulRight_apply,
        inner_add_right, real_inner_smul_right]
      rw [← inner_gradient_left, real_inner_comm (gradient (ψ_v : WithLp 2 (ℝ × E) → ℝ) x) (b i)]
      ring
    rw [hsum, sum_inner_orthonormal_mul b]
    ring
  have hgrad_W : (W1p.gradient (Wkp.firstOrder 2 W) : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E))
      =ᵐ[μ] gradient (φ : WithLp 2 (ℝ × E) → ℝ) := by
    have h1 : Wkp.firstOrder 2 W =
        W1p.restrictL (le_top : Ω₀ ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 φ) :=
      W1p.ext_value <| (Wkp.value_firstOrder 2 W).trans <| Lp.ext <|
        (Wkp.value_restrictL_ofTestFunctionₗ_ae (le_top : Ω₀ ≤ ⊤) 3 φ).trans
          (W1p.value_restrictL_ofTestFunctionₗ_ae (le_top : Ω₀ ≤ ⊤) φ).symm
    rw [h1]
    exact (W1p.gradient_restrictL_ae (le_top : Ω₀ ≤ ⊤) _).trans
      (ae_restrict_of_ae (W1p.gradient_ofTestFunctionₗ_top_ae (p := 2) φ))
  have hgrad_w : (W1p.gradient w : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E))
      =ᵐ[μ] gradient (ψ_v : WithLp 2 (ℝ × E) → ℝ) :=
    (W1p.gradient_restrictL_ae (le_top : Ω₀ ≤ ⊤) _).trans
      (ae_restrict_of_ae (W1p.gradient_ofTestFunctionₗ_top_ae (p := 2) ψ_v))
  have hval_w : (W1p.value w : WithLp 2 (ℝ × E) → ℝ) =ᵐ[μ] ψ_v :=
    W1p.value_restrictL_ofTestFunctionₗ_ae (le_top : Ω₀ ≤ ⊤) ψ_v
  have htrH_W : (trHL W : WithLp 2 (ℝ × E) → ℝ) =ᵐ[μ] Δ (φ : WithLp 2 (ℝ × E) → ℝ) := by
    refine (htrH_ae W).trans ?_
    rw [lowerOrder_testFun3_eq_testFun2 φ]
    exact (testFun_iteratedGradient1_ae φ).mono fun x hx ↦ by
      dsimp only
      rw [hx, laplacian_eq_trace_iteratedGradientChain_one, iteratedGradientChain_succ,
        iteratedGradientChain_zero]
  have htr_w : (Tr w : WithLp 2 (ℝ × E) → ℝ) =ᵐ[σm] ψ_v :=
    W1p.frontierTrace_ae_eq_of_continuousOn ENNReal.ofNat_ne_top hΩ₀ h.isBounded
      ψ_v.continuous.continuousOn hval_w
  have htr_f : (fTrL W : WithLp 2 (ℝ × E) → ℝ) =ᵐ[σm]
      fun x ↦ ⟪gradient (φ : WithLp 2 (ℝ × E) → ℝ) x, smoothOutwardNormal ψ x⟫_ℝ := by
    have htr1 := (testFun_traces_wkp3 hΩ₀ h.isBounded φ).2.1
    filter_upwards [hfTr_ae W, ae_all_iff.2 fun i ↦ htr1 (b i),
      ae_restrict_mem isClosed_frontier.measurableSet] with x hx1 hx2 hxf
    rw [hx1, ← hν_bdry x hxf]
    calc ∑ i, ⟪ν_ext x, b i⟫_ℝ * Tr (wkpPartial1L (b i) (Wkp.lowerOrder 2 W)) x
        = ∑ i, ⟪b i, ν_ext x⟫_ℝ * ⟪b i, gradient (φ : WithLp 2 (ℝ × E) → ℝ) x⟫_ℝ :=
            Finset.sum_congr rfl fun i _ ↦ by rw [hx2 i, real_inner_comm (ν_ext x)]
      _ = ⟪ν_ext x, gradient (φ : WithLp 2 (ℝ × E) → ℝ) x⟫_ℝ :=
            sum_inner_orthonormal_mul b _ _
      _ = ⟪gradient (φ : WithLp 2 (ℝ × E) → ℝ) x, ν_ext x⟫_ℝ := real_inner_comm _ _
  rw [L2.inner_def, L2.inner_def, L2.inner_def,
    ← integral_add (L2.integrable_inner _ _) (L2.integrable_inner _ _)]
  have hL : (∫ x, (⟪W1p.gradient (Wkp.firstOrder 2 W) x, W1p.gradient w x⟫_ℝ +
        ⟪trHL W x, W1p.value w x⟫_ℝ) ∂μ) =
      ∫ x, LinearMap.trace ℝ (WithLp 2 (ℝ × E))
        (fderiv ℝ (fun y ↦ ψ_v y • gradient (φ : WithLp 2 (ℝ × E) → ℝ) y) x :
          WithLp 2 (ℝ × E) →ₗ[ℝ] WithLp 2 (ℝ × E)) ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [hgrad_W, hgrad_w, htrH_W, hval_w] with x h1 h2 h3 h4
    rw [h1, h2, h3, h4, ← hinner_real, ← hdiv x]
  have hR : (∫ x, ⟪fTrL W x, Tr w x⟫_ℝ ∂σm) =
      ∫ x in frontier (Ω₀ : Set (WithLp 2 (ℝ × E))),
        ⟪ψ_v x • gradient (φ : WithLp 2 (ℝ × E) → ℝ) x, smoothOutwardNormal ψ x⟫_ℝ
        ∂μHE[finrank ℝ E] := by
    refine integral_congr_ae ?_
    filter_upwards [htr_f, htr_w] with x h1 h2
    rw [h1, h2, real_inner_smul_left, ← hinner_real, mul_comm]
  exact hL.trans (hgg.trans hR.symm)

/-- Green's first identity for `U ∈ W^{3,2}(Ω₀)` and `v ∈ W^{1,2}(Ω₀)` on a smooth bounded
convex domain with smooth outward normal extension `ν_ext`. -/
theorem wkp_green_identity
    {Ω₀ : Opens (WithLp 2 (ℝ × E))} {ψ : WithLp 2 (ℝ × E) → ℝ} {r R : ℝ}
    (h : IsSmoothConvexDomain Ω₀ ψ r R) {L : ℝ≥0}
    (hΩ₀ : (Ω₀ : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    {ν_ext : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)} (hν_cd : ContDiff ℝ ∞ ν_ext)
    (hν_bdry : ∀ x ∈ frontier (Ω₀ : Set (WithLp 2 (ℝ × E))),
      ν_ext x = smoothOutwardNormal ψ x)
    (U : Wkp volume Ω₀ 2 3) (v : W1p volume Ω₀ 2) :
    let b := stdOrthonormalBasis ℝ (WithLp 2 (ℝ × E))
    let Tr := W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ₀ h.isBounded
    (∫ x in (Ω₀ : Set (WithLp 2 (ℝ × E))),
        ⟪W1p.gradient (Wkp.firstOrder 2 U) x, W1p.gradient v x⟫_ℝ) +
      (∫ x in (Ω₀ : Set (WithLp 2 (ℝ × E))),
        LinearMap.trace ℝ (WithLp 2 (ℝ × E))
          (Wkp.iteratedGradient 1 (Wkp.lowerOrder 2 U) x :
            WithLp 2 (ℝ × E) →ₗ[ℝ] WithLp 2 (ℝ × E)) *
          W1p.value v x) =
      ∫ x in frontier (Ω₀ : Set (WithLp 2 (ℝ × E))),
        (∑ i, ⟪ν_ext x, b i⟫_ℝ * Tr (wkpPartial1L (b i) (Wkp.lowerOrder 2 U)) x) * Tr v x
        ∂μHE[finrank ℝ E] := by
  intro b Tr
  let μ := volume.restrict (Ω₀ : Set (WithLp 2 (ℝ × E)))
  let σm := (μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
    (frontier (Ω₀ : Set (WithLp 2 (ℝ × E))))
  obtain ⟨trHL, fTrL, htrH_ae, hfTr_ae⟩ := exists_green_clms h hΩ₀ hν_cd
  have hinner_real : ∀ a c : ℝ, a * c = ⟪a, c⟫_ℝ := fun a c ↦ by
    rw [RCLike.inner_apply, conj_trivial, mul_comm]
  have hstep1 : ∀ (φ : 𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), ℝ)) (w : W1p volume Ω₀ 2),
      let W := Wkp.restrictL (le_top : Ω₀ ≤ ⊤) 3
        (Wkp.ofTestFunctionₗ (mu := volume) (Omega := ⊤) (p := 2) 3 φ)
      ⟪W1p.gradient (Wkp.firstOrder 2 W), W1p.gradient w⟫_ℝ + ⟪trHL W, W1p.value w⟫_ℝ =
        ⟪fTrL W, Tr w⟫_ℝ := fun φ ↦ by
    let W := Wkp.restrictL (le_top : Ω₀ ≤ ⊤) 3
      (Wkp.ofTestFunctionₗ (mu := volume) (Omega := ⊤) (p := 2) 3 φ)
    have hcL : Continuous fun w : W1p volume Ω₀ 2 ↦
        ⟪W1p.gradient (Wkp.firstOrder 2 W), W1p.gradient w⟫_ℝ + ⟪trHL W, W1p.value w⟫_ℝ := by
      have h1 : Continuous fun w : W1p volume Ω₀ 2 ↦
          ⟪W1p.gradient (Wkp.firstOrder 2 W), W1p.gradient w⟫_ℝ := by
        simpa only [W1p.gradientL_apply] using continuous_const.inner (𝕜 := ℝ)
          (W1p.gradientL (mu := volume) (Omega := Ω₀) (p := 2)).continuous
      have h2 : Continuous fun w : W1p volume Ω₀ 2 ↦ ⟪trHL W, W1p.value w⟫_ℝ := by
        simpa only [W1p.valueL_apply] using continuous_const.inner (𝕜 := ℝ)
          (W1p.valueL (mu := volume) (Omega := Ω₀) (p := 2)).continuous
      exact h1.add h2
    exact fun w ↦ congrFun ((W1p.denseRange_restrictL_ofTestFunctionₗ_top (p := 2)
      ENNReal.ofNat_ne_top hΩ₀ h.isBounded).equalizer hcL
      (continuous_const.inner (𝕜 := ℝ) Tr.continuous)
      (funext fun ψ_v ↦ wkp_green_identity_testFun h hΩ₀ hν_bdry htrH_ae hfTr_ae φ ψ_v)) w
  have hcL : Continuous fun Z : Wkp volume Ω₀ 2 3 ↦
      ⟪W1p.gradient (Wkp.firstOrder 2 Z), W1p.gradient v⟫_ℝ + ⟪trHL Z, W1p.value v⟫_ℝ := by
    have h1 : Continuous fun Z : Wkp volume Ω₀ 2 3 ↦
        ⟪W1p.gradient (Wkp.firstOrder 2 Z), W1p.gradient v⟫_ℝ :=
      (((W1p.gradientL (mu := volume) (Omega := Ω₀) (p := 2)).comp
        (Wkp.firstOrderL (mu := volume) (Omega := Ω₀) (p := 2) 2)).continuous.inner (𝕜 := ℝ)
        (continuous_const (y := W1p.gradient v))).congr fun Z ↦ by
          rw [ContinuousLinearMap.comp_apply, W1p.gradientL_apply, Wkp.firstOrderL_apply]
    exact h1.add (trHL.continuous.inner (𝕜 := ℝ) continuous_const)
  have h0 := congrFun ((Wkp.denseRange_restrictL_ofTestFunctionₗ_top_of_isLipschitzDomainWith
    (p := 2) ENNReal.ofNat_ne_top hΩ₀ h.isBounded 3).equalizer hcL
    (fTrL.continuous.inner (𝕜 := ℝ) continuous_const) (funext fun φ ↦ hstep1 φ v)) U
  rw [L2.inner_def, L2.inner_def, L2.inner_def] at h0
  have hI2 : (∫ x, ⟪trHL U x, W1p.value v x⟫_ℝ ∂μ) =
      ∫ x in (Ω₀ : Set (WithLp 2 (ℝ × E))),
        LinearMap.trace ℝ (WithLp 2 (ℝ × E))
          (Wkp.iteratedGradient 1 (Wkp.lowerOrder 2 U) x :
            WithLp 2 (ℝ × E) →ₗ[ℝ] WithLp 2 (ℝ × E)) * W1p.value v x :=
    integral_congr_ae <| (htrH_ae U).mono fun x hx ↦
      (hinner_real _ _).symm.trans (congrArg (· * W1p.value v x) hx)
  have hI3 : (∫ x, ⟪fTrL U x, Tr v x⟫_ℝ ∂σm) =
      ∫ x in frontier (Ω₀ : Set (WithLp 2 (ℝ × E))),
        (∑ i, ⟪ν_ext x, b i⟫_ℝ * Tr (wkpPartial1L (b i) (Wkp.lowerOrder 2 U)) x) * Tr v x
        ∂μHE[finrank ℝ E] :=
    integral_congr_ae <| (hfTr_ae U).mono fun x hx ↦
      (hinner_real _ _).symm.trans (congrArg (· * Tr v x) hx)
  exact (congr_arg₂ (· + ·) rfl hI2).symm.trans (h0.trans hI3)

/-- Integral form of the combined Bochner–Reilly boundary identity on `𝓓(⊤, ℝ)`. -/
theorem testFun_bochner_reilly_eq
    {Ω₀ : Opens (WithLp 2 (ℝ × E))} {ψ : WithLp 2 (ℝ × E) → ℝ} {r R : ℝ}
    (h : IsSmoothConvexDomain Ω₀ ψ r R) {L : ℝ≥0}
    (hΩ₀ : (Ω₀ : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L) (σ : ℝ)
    {ν_ext : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)} (hν_cd : ContDiff ℝ ∞ ν_ext)
    {U_nbhd : Set (WithLp 2 (ℝ × E))} (hU_open : IsOpen U_nbhd)
    (hU_sub : frontier (Ω₀ : Set (WithLp 2 (ℝ × E))) ⊆ U_nbhd)
    (hν_on : ∀ x ∈ U_nbhd, ν_ext x = smoothOutwardNormal ψ x)
    (φ : 𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), ℝ)) :
    let b := stdOrthonormalBasis ℝ (WithLp 2 (ℝ × E))
    let Tr := W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ₀ h.isBounded
    let W := Wkp.restrictL (le_top : Ω₀ ≤ ⊤) 3
      (Wkp.ofTestFunctionₗ (mu := volume) (Omega := ⊤) (p := 2) 3 φ)
    let f_tr : WithLp 2 (ℝ × E) → ℝ := fun x ↦
      ∑ i, ⟪ν_ext x, b i⟫_ℝ * Tr (wkpPartial1L (b i) (Wkp.lowerOrder 2 W)) x
    let gT_tr : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E) := fun x ↦
      ∑ i, (Tr (wkpPartial1L (b i) (Wkp.lowerOrder 2 W)) x - f_tr x * ⟪ν_ext x, b i⟫_ℝ) • b i
    let trH_tr : WithLp 2 (ℝ × E) → ℝ := fun x ↦ ∑ i, Tr (wkpPartial2L (b i) (b i) W) x
    let Hnn_tr : WithLp 2 (ℝ × E) → ℝ := fun x ↦
      ∑ i, ∑ j, ⟪ν_ext x, b i⟫_ℝ * ⟪ν_ext x, b j⟫_ℝ * Tr (wkpPartial2L (b i) (b j) W) x
    (∫ x in (Ω₀ : Set (WithLp 2 (ℝ × E))), ((Δ (φ : WithLp 2 (ℝ × E) → ℝ) x : ℝ) ^ 2)) -
      (∑ i, ∫ x in (Ω₀ : Set (WithLp 2 (ℝ × E))),
        ‖fderiv ℝ (gradient (φ : WithLp 2 (ℝ × E) → ℝ)) x (b i)‖ ^ 2) =
      ∫ x in frontier (Ω₀ : Set (WithLp 2 (ℝ × E))),
        (⟪gT_tr x, fderiv ℝ ν_ext x (gT_tr x)⟫_ℝ +
          (f_tr x) ^ 2 *
            LinearMap.trace ℝ (WithLp 2 (ℝ × E))
              (fderiv ℝ ν_ext x : WithLp 2 (ℝ × E) →ₗ[ℝ] WithLp 2 (ℝ × E)) -
          2 * σ * ‖gT_tr x‖ ^ 2 +
          2 * (f_tr x - σ * Tr (Wkp.firstOrder 2 W) x) *
            (trH_tr x - Hnn_tr x -
              f_tr x * LinearMap.trace ℝ (WithLp 2 (ℝ × E))
                (fderiv ℝ ν_ext x : WithLp 2 (ℝ × E) →ₗ[ℝ] WithLp 2 (ℝ × E))))
        ∂μHE[finrank ℝ E] := by
  intro b Tr W f_tr gT_tr trH_tr Hnn_tr
  let μ := volume.restrict (Ω₀ : Set (WithLp 2 (ℝ × E)))
  let g := gradient (φ : WithLp 2 (ℝ × E) → ℝ)
  let f := fun y ↦ ⟪g y, ν_ext y⟫_ℝ
  let gT := fun y ↦ g y - f y • ν_ext y
  let V := fun y ↦ (f y - 2 * σ * φ y) • gT y
  have hgrad_cd : ContDiff ℝ ∞ g :=
    (toDual ℝ (WithLp 2 (ℝ × E))).symm.contDiff.comp (φ.contDiff.fderiv_right (by simp))
  have hV_cd : ContDiff ℝ ∞ V :=
    ((hgrad_cd.inner ℝ hν_cd).sub (contDiff_const.mul φ.contDiff)).smul
      (hgrad_cd.sub ((hgrad_cd.inner ℝ hν_cd).smul hν_cd))
  have hZ_cd : ContDiff ℝ ∞
      (fun y ↦ bochnerVec (φ : WithLp 2 (ℝ × E) → ℝ) y + antisymmDivVec b V ν_ext y) :=
    (contDiff_bochnerVec φ.contDiff).add (contDiff_antisymmDivVec b hV_cd hν_cd)
  have hgg := integral_trace_fderiv_eq_frontier_of_isSmoothConvexDomain h (hZ_cd.of_le (by simp))
  have hΔ_cont : Continuous (Δ (φ : WithLp 2 (ℝ × E) → ℝ)) := by
    have heq : Δ (φ : WithLp 2 (ℝ × E) → ℝ) = fun x ↦ ∑ i, ⟪b i, fderiv ℝ g x (b i)⟫_ℝ :=
      funext fun x ↦ by
        rw [laplacian_eq_trace_iteratedGradientChain_one, iteratedGradientChain_succ,
          iteratedGradientChain_zero, LinearMap.trace_eq_sum_inner _ b]
        rfl
    rw [heq]
    exact continuous_finsetSum _ fun i _ ↦
      continuous_const.inner ((hgrad_cd.continuous_fderiv (by simp)).clm_apply continuous_const)
  have hint_Δ : Integrable (fun x ↦ (Δ (φ : WithLp 2 (ℝ × E) → ℝ) x) ^ 2) μ :=
    ((hΔ_cont.pow 2).continuousOn.integrableOn_compact h.isCompact_closure).mono_set
      subset_closure
  have hint_Hi : ∀ i, Integrable (fun x ↦ ‖fderiv ℝ g x (b i)‖ ^ 2) μ := fun i ↦
    ((((hgrad_cd.continuous_fderiv (by simp)).clm_apply continuous_const).norm.pow 2).continuousOn
      |>.integrableOn_compact h.isCompact_closure).mono_set subset_closure
  have hlhs_eq : (∫ x in (Ω₀ : Set (WithLp 2 (ℝ × E))), (Δ (φ : WithLp 2 (ℝ × E) → ℝ) x) ^ 2) -
        (∑ i, ∫ x in (Ω₀ : Set (WithLp 2 (ℝ × E))), ‖fderiv ℝ g x (b i)‖ ^ 2) =
      ∫ x in (Ω₀ : Set (WithLp 2 (ℝ × E))),
        LinearMap.trace ℝ (WithLp 2 (ℝ × E))
          (fderiv ℝ (fun y ↦ bochnerVec (φ : WithLp 2 (ℝ × E) → ℝ) y +
            antisymmDivVec b V ν_ext y) x :
            WithLp 2 (ℝ × E) →ₗ[ℝ] WithLp 2 (ℝ × E)) := by
    rw [← integral_finsetSum Finset.univ fun i _ ↦ hint_Hi i,
      ← integral_sub hint_Δ (integrable_finsetSum _ fun i _ ↦ hint_Hi i)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    have hfd_add : fderiv ℝ (fun y ↦ bochnerVec (φ : WithLp 2 (ℝ × E) → ℝ) y +
          antisymmDivVec b V ν_ext y) x =
        fderiv ℝ (bochnerVec (φ : WithLp 2 (ℝ × E) → ℝ)) x +
          fderiv ℝ (antisymmDivVec b V ν_ext) x :=
      fderiv_add ((contDiff_bochnerVec φ.contDiff).differentiable (by simp) x)
        ((contDiff_antisymmDivVec b hV_cd hν_cd).differentiable (by simp) x)
    rw [hfd_add]
    change _ = LinearMap.trace ℝ (WithLp 2 (ℝ × E))
      ((fderiv ℝ (bochnerVec (φ : WithLp 2 (ℝ × E) → ℝ)) x :
          WithLp 2 (ℝ × E) →ₗ[ℝ] WithLp 2 (ℝ × E)) +
        (fderiv ℝ (antisymmDivVec b V ν_ext) x :
          WithLp 2 (ℝ × E) →ₗ[ℝ] WithLp 2 (ℝ × E)))
    rw [map_add, trace_fderiv_bochnerVec b φ.contDiff x,
      trace_fderiv_antisymmDivVec b hV_cd hν_cd x, add_zero]
  have hrhs_eq : (∫ x in frontier (Ω₀ : Set (WithLp 2 (ℝ × E))),
        ⟪bochnerVec (φ : WithLp 2 (ℝ × E) → ℝ) x + antisymmDivVec b V ν_ext x,
          smoothOutwardNormal ψ x⟫_ℝ ∂μHE[finrank ℝ E]) =
      ∫ x in frontier (Ω₀ : Set (WithLp 2 (ℝ × E))),
        (⟪gT_tr x, fderiv ℝ ν_ext x (gT_tr x)⟫_ℝ +
          (f_tr x) ^ 2 *
            LinearMap.trace ℝ (WithLp 2 (ℝ × E))
              (fderiv ℝ ν_ext x : WithLp 2 (ℝ × E) →ₗ[ℝ] WithLp 2 (ℝ × E)) -
          2 * σ * ‖gT_tr x‖ ^ 2 +
          2 * (f_tr x - σ * Tr (Wkp.firstOrder 2 W) x) *
            (trH_tr x - Hnn_tr x -
              f_tr x * LinearMap.trace ℝ (WithLp 2 (ℝ × E))
                (fderiv ℝ ν_ext x : WithLp 2 (ℝ × E) →ₗ[ℝ] WithLp 2 (ℝ × E))))
        ∂μHE[finrank ℝ E] := by
    obtain ⟨ht0, ht1, ht2⟩ := testFun_traces_wkp3 hΩ₀ h.isBounded φ
    refine integral_congr_ae ?_
    filter_upwards [ht0, ae_all_iff.2 fun i ↦ ht1 (b i),
      ae_all_iff.2 fun i ↦ ae_all_iff.2 fun j ↦ ht2 (b i) (b j),
      ae_restrict_mem isClosed_frontier.measurableSet] with x h0 h1 h2 hxf
    have hνx : ν_ext x = smoothOutwardNormal ψ x := hν_on x (hU_sub hxf)
    have hN_unit : ‖ν_ext x‖ = 1 := by
      rw [hνx]; exact norm_smoothOutwardNormal (h.gradient_ne_zero hxf)
    have hDN_orth : ∀ v, ⟪fderiv ℝ ν_ext x v, ν_ext x⟫_ℝ = 0 := fun v ↦ by
      have hconst : (fun y ↦ ⟪ν_ext y, ν_ext y⟫_ℝ) =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := by
        filter_upwards [hU_open.mem_nhds (hU_sub hxf),
          (h.contDiff_gradient.continuous.isOpen_preimage _ isOpen_ne).mem_nhds
            (h.gradient_ne_zero hxf)] with y hyU hyne
        rw [hν_on y hyU, real_inner_self_eq_norm_sq, norm_smoothOutwardNormal hyne, one_pow]
      have hfd0 : fderiv ℝ (fun y ↦ ⟪ν_ext y, ν_ext y⟫_ℝ) x = 0 :=
        ((hasFDerivAt_const (1 : ℝ) x).congr_of_eventuallyEq hconst).fderiv
      have hfd_in := (hν_cd.differentiable (by simp) x).hasFDerivAt.inner ℝ
        (hν_cd.differentiable (by simp) x).hasFDerivAt
      have h0v : (fderiv ℝ (fun y ↦ ⟪ν_ext y, ν_ext y⟫_ℝ) x) v = 0 := by rw [hfd0]; rfl
      rw [hfd_in.fderiv] at h0v
      simp only [ContinuousLinearMap.comp_apply, fderivInnerCLM_apply,
        ContinuousLinearMap.prod_apply] at h0v
      rw [real_inner_comm (ν_ext x) (fderiv ℝ ν_ext x v)] at h0v
      rw [real_inner_comm]
      linarith
    have hfx : f_tr x = f x := by
      dsimp only [f_tr]
      calc ∑ k, ⟪ν_ext x, b k⟫_ℝ * Tr (wkpPartial1L (b k) (Wkp.lowerOrder 2 W)) x
          = ∑ k, ⟪b k, ν_ext x⟫_ℝ * ⟪b k, g x⟫_ℝ :=
              Finset.sum_congr rfl fun k _ ↦ by rw [h1 k, real_inner_comm (ν_ext x)]
        _ = ⟪ν_ext x, g x⟫_ℝ := sum_inner_orthonormal_mul b _ _
        _ = ⟪g x, ν_ext x⟫_ℝ := real_inner_comm _ _
    have hgTx : gT_tr x = gT x := by
      dsimp only [gT_tr]
      rw [hfx]
      calc ∑ i, (Tr (wkpPartial1L (b i) (Wkp.lowerOrder 2 W)) x - f x * ⟪ν_ext x, b i⟫_ℝ) • b i
          = (∑ i, ⟪b i, g x⟫_ℝ • b i) - f x • ∑ i, ⟪b i, ν_ext x⟫_ℝ • b i := by
              rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [h1 i, real_inner_comm (ν_ext x), sub_smul, smul_smul]
        _ = g x - f x • ν_ext x := by rw [b.sum_repr', b.sum_repr']
    have htrHx : trH_tr x = Δ (φ : WithLp 2 (ℝ × E) → ℝ) x := by
      dsimp only [trH_tr]
      rw [laplacian_eq_trace_iteratedGradientChain_one, iteratedGradientChain_succ,
        iteratedGradientChain_zero, LinearMap.trace_eq_sum_inner _ b]
      exact Finset.sum_congr rfl fun i _ ↦ h2 i i
    have hHnnx : Hnn_tr x = ⟪fderiv ℝ g x (ν_ext x), ν_ext x⟫_ℝ := by
      dsimp only [Hnn_tr]
      calc ∑ i, ∑ j, ⟪ν_ext x, b i⟫_ℝ * ⟪ν_ext x, b j⟫_ℝ * Tr (wkpPartial2L (b i) (b j) W) x
          = ∑ i, ∑ j, ⟪⟪b j, ν_ext x⟫_ℝ • b j,
              fderiv ℝ g x (⟪b i, ν_ext x⟫_ℝ • b i)⟫_ℝ := by
              refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
              rw [h2 i j, map_smul, real_inner_smul_left, real_inner_smul_right,
                real_inner_comm (ν_ext x) (b i), real_inner_comm (ν_ext x) (b j)]
              ring
        _ = ⟪∑ j, ⟪b j, ν_ext x⟫_ℝ • b j,
              fderiv ℝ g x (∑ i, ⟪b i, ν_ext x⟫_ℝ • b i)⟫_ℝ := by
              rw [Finset.sum_comm, map_sum]
              simp_rw [← inner_sum, ← sum_inner]
        _ = ⟪fderiv ℝ g x (ν_ext x), ν_ext x⟫_ℝ := by
              rw [b.sum_repr', real_inner_comm]
    calc ⟪bochnerVec (φ : WithLp 2 (ℝ × E) → ℝ) x + antisymmDivVec b V ν_ext x,
            smoothOutwardNormal ψ x⟫_ℝ
        = ⟪bochnerVec (φ : WithLp 2 (ℝ × E) → ℝ) x + antisymmDivVec b V ν_ext x, ν_ext x⟫_ℝ :=
            congrArg (⟪_, ·⟫_ℝ) hνx.symm
      _ = _ := (smooth_bochner_reilly_bdry_pt b φ.contDiff hν_cd σ hN_unit hDN_orth).trans
            (bochner_reilly_pt_congr _ _ _ hgTx.symm hfx.symm h0.symm htrHx.symm hHnnx.symm)
  exact hlhs_eq.trans (hgg.trans hrhs_eq)

end SmoothConvexDomains

end PaperLib
