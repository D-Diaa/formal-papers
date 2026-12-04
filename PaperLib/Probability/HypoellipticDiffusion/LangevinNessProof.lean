/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.HypoellipticDiffusion.BoundaryLangevin

import PaperLib.Probability.HypoellipticDiffusion.DensityPositivity
import PaperLib.Probability.HypoellipticDiffusion.EntropyBalance
import PaperLib.Probability.HypoellipticDiffusion.GaussianNESS
import PaperLib.Probability.HypoellipticDiffusion.KohnAdjoint
import PaperLib.Probability.HypoellipticDiffusion.KohnRegularity
import PaperLib.Probability.HypoellipticDiffusion.LinearLyapunov
import PaperLib.Probability.HypoellipticDiffusion.RadialCutoff
import PaperLib.Probability.HypoellipticDiffusion.StationaryExistence

/-!
# Existence and Uniqueness Proof for Stationary Hypoelliptic Langevin NESS

This module assembles the complete proof under standard Lean axioms of the Bernardin–Olla /
Hörmander stationary
NESS theorem for parabolic-hypoelliptic boundary-driven Langevin diffusions with linear
energy-conserving bulk vector fields:

* For $\gamma = 0$, the exact Gaussian NESS and Fourier-analytic uniqueness are established in
  `GaussianNESS`.
* For $\gamma > 0$, existence of a generator-stationary measure with polynomial moments
  (`StationaryExistence`), smooth Lebesgue density solving the stationary Fokker–Planck PDE
  (`KohnRegularity`), strict positivity via the Hopf/Bony maximum principle (`DensityPositivity`),
  and the stationary entropy-production balance (`EntropyBalance`) give a smooth stationary NESS.
* Uniqueness for $\gamma > 0$ follows by testing the stationary Fokker–Planck equation against
  the strictly convex $L^1$-dominated test functional $\Phi(t) = (\sqrt{1 + t} - 1)^2$ applied to
  the density ratio $u = \rho_2 / \rho_1$, passing to the limit along radial cutoffs via
  Lebesgue integration by parts and Fatou's lemma, and applying Hörmander controllability
  (`BoundaryLangevinDiffusion.controllable_subspace_eq_top`) to conclude that $u$ is constant.

## Main declarations

* `ProbabilityTheory.BoundaryLangevinDiffusion.exists_unique_stationaryNESS_proof`:
  complete proof under standard Lean axioms of existence and uniqueness of the smooth stationary
  NESS.
-/

@[expose] public section

open Set Filter Topology MeasureTheory LineDeriv
open scoped ContDiff NNReal ENNReal

namespace ProbabilityTheory

universe u v

section LebesgueAdjointIBP

private lemma vecFieldAct_comp_of_hasDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : E → E) {g : ℝ → ℝ} {f : E → ℝ} {g' : ℝ} {x : E}
    (hg : HasDerivAt g g' (f x)) (hf : DifferentiableAt ℝ f x) :
    vecFieldAct M (fun y ↦ g (f y)) x = g' * vecFieldAct M f x := by
  have hcomp : HasFDerivAt (fun y ↦ g (f y)) (g' • fderiv ℝ f x) x :=
    (hg.hasFDerivAt.comp x hf.hasFDerivAt).congr_fderiv (by ext v; simp [mul_comm])
  rw [vecFieldAct_eq_fderiv M hcomp.differentiableAt, hcomp.fderiv, vecFieldAct_eq_fderiv M hf]
  simp [smul_eq_mul]

private lemma coordPartial_mul_of_diff {ι : Type*} [Finite ι] [DecidableEq ι]
    (i : ι) {f g : (ι → ℝ) → ℝ} {x : ι → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    coordPartial i (fun y ↦ f y * g y) x =
      coordPartial i f x * g x + f x * coordPartial i g x := by
  obtain ⟨_⟩ := nonempty_fintype ι
  exact vecFieldAct_mul (fun _ ↦ Pi.single i 1) hf hg

private lemma hasCompactSupport_vecFieldAct_lebesgue {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [R1Space E] [ContinuousAdd E] [ContinuousSMul ℝ E]
    (M : E → E) {F : E → ℝ} (hsupp : HasCompactSupport F) :
    HasCompactSupport (vecFieldAct M F) := by
  refine HasCompactSupport.of_support_subset_isCompact hsupp fun x hx ↦ ?_
  by_contra hnot
  have hev : F =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := notMem_tsupport_iff_eventuallyEq.mp hnot
  have hcont_fn : Continuous (fun t : ℝ ↦ x + t • M x) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hcont : Tendsto (fun t : ℝ ↦ x + t • M x) (𝓝 (0 : ℝ)) (𝓝 x) := by
    simpa using (hcont_fn.continuousAt (x := (0 : ℝ))).tendsto
  have hev0 : (fun t : ℝ ↦ F (x + t • M x)) =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ (0 : ℝ) :=
    hev.comp_tendsto hcont
  exact hx (by rw [vecFieldAct_apply, lineDeriv, hev0.deriv_eq, deriv_const])

private lemma hasCompactSupport_coordPartial_lebesgue {ι : Type*} [DecidableEq ι]
    (i : ι) {F : (ι → ℝ) → ℝ} (hsupp : HasCompactSupport F) :
    HasCompactSupport (coordPartial i F) :=
  hasCompactSupport_vecFieldAct_lebesgue (fun _ ↦ Pi.single i 1) hsupp

private lemma coordPartial_inv_gaussianRefDensity_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i : ι) (x : ι → ℝ) :
    coordPartial i (fun y ↦ (gaussianRefDensity ι 1 y)⁻¹) x =
      x i * (gaussianRefDensity ι 1 x)⁻¹ := by
  set c : ℝ := ((2 * Real.pi * ((1 : ℝ≥0) : ℝ)) ^ (-(Fintype.card ι : ℝ) / 2))⁻¹
  have hinv : ∀ y : ι → ℝ,
      (gaussianRefDensity ι 1 y)⁻¹ = c * Real.exp (halfSumSq y) := fun y ↦ by
    rw [gaussianRefDensity_eq_exp_halfSumSq (ι := ι) one_ne_zero y, mul_inv,
      ← Real.exp_neg]
    simp [c]
  have hupd : ∀ t : ℝ, halfSumSq (Function.update x i t) =
      halfSumSq x - (1 / 2 : ℝ) * (x i) ^ 2 + (1 / 2 : ℝ) * t ^ 2 := fun t ↦ by
    have hsum : ∑ j : ι, (Function.update x i t j) ^ 2 =
        (∑ j : ι, (x j) ^ 2) - (x i) ^ 2 + t ^ 2 := by
      have h1 := Finset.add_sum_erase Finset.univ (fun j : ι ↦ (Function.update x i t j) ^ 2)
        (Finset.mem_univ i)
      have h2 := Finset.add_sum_erase Finset.univ (fun j : ι ↦ (x j) ^ 2) (Finset.mem_univ i)
      have her : ∑ j ∈ Finset.univ.erase i, (Function.update x i t j) ^ 2 =
          ∑ j ∈ Finset.univ.erase i, (x j) ^ 2 :=
        Finset.sum_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      rw [Function.update_self, her] at h1; linarith
    simp only [halfSumSq_apply, hsum]; ring
  let g0 : ℝ → ℝ := fun t ↦ halfSumSq x - (1 / 2 : ℝ) * (x i) ^ 2 + (1 / 2 : ℝ) * t ^ 2
  rw [coordPartial_eq_deriv_update, hinv x, show (fun t : ℝ ↦
      (gaussianRefDensity ι 1 (Function.update x i t))⁻¹) =
      fun t : ℝ ↦ c * Real.exp (g0 t) from funext fun t ↦ by rw [hinv, hupd]]
  have hd_arg : HasDerivAt g0 (x i) (x i) :=
    (((by simpa using hasDerivAt_pow 2 (x i) : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x i) (x i)
      ).const_mul (1 / 2 : ℝ)).const_add (halfSumSq x - (1 / 2 : ℝ) * (x i) ^ 2)
      ).congr_deriv (by ring)
  exact ((hd_arg.exp.const_mul c).congr_deriv (by
    have hgx : g0 (x i) = halfSumSq x := by dsimp only [g0]; ring
    rw [hgx]; ring)).deriv

private lemma integral_coordPartial_eq_zero_volume {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i : ι) {G : (ι → ℝ) → ℝ} (hG : ContDiff ℝ ∞ G) (hsupp : HasCompactSupport G) :
    ∫ x, coordPartial i G x ∂(volume : Measure (ι → ℝ)) = 0 := by
  let p : (ι → ℝ) → ℝ := gaussianRefDensity ι 1
  let ν₁ : Measure (ι → ℝ) := gaussianRefMeasure ι 1
  let H : (ι → ℝ) → ℝ := fun x ↦ G x * (p x)⁻¹
  have hp_sm : ContDiff ℝ ∞ p := contDiff_gaussianRefDensity 1
  have hp_pos : ∀ x, 0 < p x := gaussianRefDensity_pos one_ne_zero
  have hpinv_sm : ContDiff ℝ ∞ (fun x ↦ (p x)⁻¹) := hp_sm.inv fun x ↦ (hp_pos x).ne'
  have hH_sm : ContDiff ℝ ∞ H := hG.mul hpinv_sm
  have hH_supp : HasCompactSupport H := hsupp.mul_right
  have hstein := integral_coordPartial_of_differentiable i (T := 1) one_ne_zero
    (hH_sm.differentiable (by simp))
    ((contDiff_coordPartial i hH_sm).continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_coordPartial_lebesgue i hH_supp))
    (((continuous_apply i).fun_mul hH_sm.continuous).integrable_of_hasCompactSupport
      hH_supp.mul_left)
  have hcp_H : coordPartial i H = fun x ↦ coordPartial i G x * (p x)⁻¹ + x i * H x :=
    funext fun x ↦ by
      rw [coordPartial_mul_of_diff i (hG.differentiable (by simp) x)
        (hpinv_sm.differentiable (by simp) x),
        coordPartial_inv_gaussianRefDensity_one i x]
      dsimp only [H, p]; ring
  have hint1 : Integrable (fun x ↦ coordPartial i G x * (p x)⁻¹) ν₁ :=
    ((contDiff_coordPartial i hG).continuous.mul
      hpinv_sm.continuous).integrable_of_hasCompactSupport
      (hasCompactSupport_coordPartial_lebesgue i hsupp).mul_right
  have hint2 : Integrable (fun x ↦ x i * H x) ν₁ :=
    ((continuous_apply i).fun_mul hH_sm.continuous).integrable_of_hasCompactSupport
      hH_supp.mul_left
  have hzero_ν₁ : ∫ x, coordPartial i G x * (p x)⁻¹ ∂ν₁ = 0 := by
    rw [hcp_H, integral_add hint1 hint2] at hstein
    simp only [NNReal.coe_one, inv_one, one_mul] at hstein
    linarith
  have hν₁_eq : ν₁ = (volume : Measure (ι → ℝ)).withDensity (fun x ↦ ENNReal.ofReal (p x)) :=
    gaussianRefMeasure_eq_withDensity one_ne_zero
  rw [hν₁_eq, integral_withDensity_eq_integral_toReal_smul
    (hp_sm.continuous.measurable.ennreal_ofReal)
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at hzero_ν₁
  have hsimp : (fun x ↦ (ENNReal.ofReal (p x)).toReal • (coordPartial i G x * (p x)⁻¹)) =
      fun x ↦ coordPartial i G x := funext fun x ↦ by
    rw [ENNReal.toReal_ofReal (hp_pos x).le, smul_eq_mul, mul_comm (coordPartial i G x),
      ← mul_assoc, mul_inv_cancel₀ (hp_pos x).ne', one_mul]
  rwa [hsimp] at hzero_ν₁

private lemma integral_mul_coordPartial_volume {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i : ι) {φ g : (ι → ℝ) → ℝ} (hφ : ContDiff ℝ ∞ φ) (hsupp : HasCompactSupport φ)
    (hg : ContDiff ℝ ∞ g) :
    ∫ x, φ x * coordPartial i g x ∂(volume : Measure (ι → ℝ)) =
      -∫ x, coordPartial i φ x * g x ∂(volume : Measure (ι → ℝ)) := by
  have h0 := integral_coordPartial_eq_zero_volume i (hφ.mul hg) hsupp.mul_right
  have hcp : coordPartial i (fun x ↦ φ x * g x) =
      fun x ↦ coordPartial i φ x * g x + φ x * coordPartial i g x := funext fun x ↦
    coordPartial_mul_of_diff i (hφ.differentiable (by simp) x) (hg.differentiable (by simp) x)
  have hint1 : Integrable (fun x ↦ coordPartial i φ x * g x) (volume : Measure (ι → ℝ)) :=
    ((contDiff_coordPartial i hφ).continuous.mul hg.continuous).integrable_of_hasCompactSupport
      (hasCompactSupport_coordPartial_lebesgue i hsupp).mul_right
  have hint2 : Integrable (fun x ↦ φ x * coordPartial i g x) (volume : Measure (ι → ℝ)) :=
    (hφ.continuous.mul (contDiff_coordPartial i hg).continuous).integrable_of_hasCompactSupport
      hsupp.mul_right
  rw [hcp, integral_add hint1 hint2] at h0
  linarith

private lemma integral_mul_coordPartial_twice_volume {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i : ι) {φ g : (ι → ℝ) → ℝ} (hφ : ContDiff ℝ ∞ φ) (hsupp : HasCompactSupport φ)
    (hg : ContDiff ℝ ∞ g) :
    ∫ x, φ x * coordPartial i (coordPartial i g) x ∂(volume : Measure (ι → ℝ)) =
      ∫ x, coordPartial i (coordPartial i φ) x * g x ∂(volume : Measure (ι → ℝ)) := by
  rw [integral_mul_coordPartial_volume i hφ hsupp (contDiff_coordPartial i hg),
    integral_mul_coordPartial_volume i (contDiff_coordPartial i hφ)
      (hasCompactSupport_coordPartial_lebesgue i hsupp) hg, neg_neg]

private lemma integral_mul_coordDamp_volume {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i : ι) {φ g : (ι → ℝ) → ℝ} (hφ : ContDiff ℝ ∞ φ) (hsupp : HasCompactSupport φ)
    (hg : ContDiff ℝ ∞ g) :
    ∫ x, φ x * (x i * coordPartial i g x + g x) ∂(volume : Measure (ι → ℝ)) =
      -∫ x, x i * coordPartial i φ x * g x ∂(volume : Measure (ι → ℝ)) := by
  let pr : (ι → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have h1 : ContDiff ℝ ∞ (fun y : ι → ℝ ↦ φ y * y i) := hφ.mul pr.contDiff
  have h0 := integral_coordPartial_eq_zero_volume i (h1.mul hg)
    (hsupp.mul_right.mul_right)
  have hcp : coordPartial i (fun y ↦ φ y * y i * g y) =
      fun x ↦ x i * coordPartial i φ x * g x +
        φ x * (x i * coordPartial i g x + g x) := funext fun x ↦ by
    have hpr_d : DifferentiableAt ℝ (fun y : ι → ℝ ↦ y i) x := pr.differentiableAt
    rw [coordPartial_mul_of_diff i (h1.differentiable (by simp) x)
        (hg.differentiable (by simp) x),
      coordPartial_mul_of_diff i (hφ.differentiable (by simp) x) hpr_d,
      coordPartial_eval]
    simp only [↓reduceIte]
    ring
  have hint1 : Integrable (fun x ↦ x i * coordPartial i φ x * g x) (volume : Measure (ι → ℝ)) :=
    (((continuous_apply i).fun_mul (contDiff_coordPartial i hφ).continuous).mul
      hg.continuous).integrable_of_hasCompactSupport
      ((hasCompactSupport_coordPartial_lebesgue i hsupp).mul_left.mul_right)
  have hint2 : Integrable (fun x ↦ φ x * (x i * coordPartial i g x + g x))
      (volume : Measure (ι → ℝ)) :=
    (hφ.continuous.mul (((continuous_apply i).fun_mul
      (contDiff_coordPartial i hg).continuous).add hg.continuous)).integrable_of_hasCompactSupport
      hsupp.mul_right
  rw [hcp, integral_add hint1 hint2] at h0
  linarith

private lemma integral_mul_vecFieldAct_skew_volume {ι : Type*} [Fintype ι]
    {M : (ι → ℝ) → (ι → ℝ)} (hM_lin : IsLinearMap ℝ M)
    (hM_skew : ∀ x : ι → ℝ, ∑ i : ι, x i * M x i = 0)
    {φ g : (ι → ℝ) → ℝ} (hφ : ContDiff ℝ ∞ φ) (hsupp : HasCompactSupport φ)
    (hg : ContDiff ℝ ∞ g) :
    ∫ x, φ x * vecFieldAct M g x ∂(volume : Measure (ι → ℝ)) =
      -∫ x, vecFieldAct M φ x * g x ∂(volume : Measure (ι → ℝ)) := by
  classical
  let ML : (ι → ℝ) →L[ℝ] (ι → ℝ) := hM_lin.mk'.toContinuousLinearMap
  have hM_sm : ContDiff ℝ ∞ M := ML.contDiff
  have hdiag : ∀ i : ι, M (Pi.single i 1) i = 0 := fun i ↦ by
    simpa [Pi.single_apply] using hM_skew (Pi.single i 1)
  have hM_cp : ∀ (i : ι) (x : ι → ℝ), coordPartial i (fun y ↦ M y i) x = 0 := fun i x ↦ by
    let pr : (ι → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
    have hlin : (fun y : ι → ℝ ↦ M y i) = pr.comp ML := rfl
    rw [hlin, coordPartial_apply,
      (pr.comp ML).hasFDerivAt.differentiableAt.lineDeriv_eq_fderiv,
      ContinuousLinearMap.fderiv]
    exact hdiag i
  have hexp : ∀ {u : (ι → ℝ) → ℝ}, ContDiff ℝ ∞ u →
      vecFieldAct M u = fun x ↦ ∑ i : ι, M x i * coordPartial i u x := fun {u} hu ↦
    funext fun x ↦ by
      rw [vecFieldAct_eq_fderiv M (hu.differentiable (by simp) x)]
      have hMx : M x = ∑ i : ι, M x i • Pi.single i (1 : ℝ) := by
        ext j; simp [Pi.single_apply]
      conv_lhs => rw [hMx]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, smul_eq_mul, coordPartial_apply,
        (hu.differentiable (by simp) x).lineDeriv_eq_fderiv]
  have hterm : ∀ i : ι,
      ∫ x, φ x * (M x i * coordPartial i g x) ∂(volume : Measure (ι → ℝ)) =
        -∫ x, M x i * coordPartial i φ x * g x ∂(volume : Measure (ι → ℝ)) := fun i ↦ by
    let pr : (ι → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
    have hMi_sm : ContDiff ℝ ∞ (fun y ↦ M y i) := pr.contDiff.comp hM_sm
    have h1 := hφ.mul hMi_sm
    have h0 := integral_coordPartial_eq_zero_volume i (h1.mul hg) (hsupp.mul_right.mul_right)
    have hcp : coordPartial i (fun y ↦ φ y * M y i * g y) =
        fun x ↦ M x i * coordPartial i φ x * g x + φ x * (M x i * coordPartial i g x) :=
      funext fun x ↦ by
        rw [coordPartial_mul_of_diff i (h1.differentiable (by simp) x)
            (hg.differentiable (by simp) x),
          coordPartial_mul_of_diff i (hφ.differentiable (by simp) x)
            (hMi_sm.differentiable (by simp) x), hM_cp i x]
        ring
    have hint1 : Integrable (fun x ↦ M x i * coordPartial i φ x * g x)
        (volume : Measure (ι → ℝ)) :=
      ((hMi_sm.continuous.mul (contDiff_coordPartial i hφ).continuous).mul
        hg.continuous).integrable_of_hasCompactSupport
        ((hasCompactSupport_coordPartial_lebesgue i hsupp).mul_left.mul_right)
    have hint2 : Integrable (fun x ↦ φ x * (M x i * coordPartial i g x))
        (volume : Measure (ι → ℝ)) :=
      (hφ.continuous.mul (hMi_sm.continuous.mul
        (contDiff_coordPartial i hg).continuous)).integrable_of_hasCompactSupport hsupp.mul_right
    rw [hcp, integral_add hint1 hint2] at h0
    linarith
  have hintA : ∀ i : ι, Integrable (fun x ↦ φ x * (M x i * coordPartial i g x))
      (volume : Measure (ι → ℝ)) := fun i ↦ by
    let pr : (ι → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
    exact (hφ.continuous.mul ((pr.continuous.comp hM_sm.continuous).mul
      (contDiff_coordPartial i hg).continuous)).integrable_of_hasCompactSupport hsupp.mul_right
  have hintB : ∀ i : ι, Integrable (fun x ↦ M x i * coordPartial i φ x * g x)
      (volume : Measure (ι → ℝ)) := fun i ↦ by
    let pr : (ι → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
    exact (((pr.continuous.comp hM_sm.continuous).mul
      (contDiff_coordPartial i hφ).continuous).mul
      hg.continuous).integrable_of_hasCompactSupport
      ((hasCompactSupport_coordPartial_lebesgue i hsupp).mul_left.mul_right)
  have hLHS : (fun x ↦ φ x * vecFieldAct M g x) =
      fun x ↦ ∑ i : ι, φ x * (M x i * coordPartial i g x) := funext fun x ↦ by
    rw [hexp hg, Finset.mul_sum]
  have hRHS : (fun x ↦ vecFieldAct M φ x * g x) =
      fun x ↦ ∑ i : ι, M x i * coordPartial i φ x * g x := funext fun x ↦ by
    rw [hexp hφ, Finset.sum_mul]
  rw [hLHS, hRHS, integral_finsetSum Finset.univ fun i _ ↦ hintA i,
    integral_finsetSum Finset.univ fun i _ ↦ hintB i]
  simp_rw [hterm, Finset.sum_neg_distrib]

private lemma integral_mul_vecFieldAct_skew_twice_volume {ι : Type*} [Fintype ι]
    {M : (ι → ℝ) → (ι → ℝ)} (hM_lin : IsLinearMap ℝ M)
    (hM_skew : ∀ x : ι → ℝ, ∑ i : ι, x i * M x i = 0)
    {φ g : (ι → ℝ) → ℝ} (hφ : ContDiff ℝ ∞ φ) (hsupp : HasCompactSupport φ)
    (hg : ContDiff ℝ ∞ g) :
    ∫ x, φ x * vecFieldAct M (vecFieldAct M g) x ∂(volume : Measure (ι → ℝ)) =
      ∫ x, vecFieldAct M (vecFieldAct M φ) x * g x ∂(volume : Measure (ι → ℝ)) := by
  let ML : (ι → ℝ) →L[ℝ] (ι → ℝ) := hM_lin.mk'.toContinuousLinearMap
  have hM_sm : ContDiff ℝ ∞ M := ML.contDiff
  rw [integral_mul_vecFieldAct_skew_volume hM_lin hM_skew hφ hsupp (contDiff_vecFieldAct hM_sm hg),
    integral_mul_vecFieldAct_skew_volume hM_lin hM_skew (contDiff_vecFieldAct hM_sm hφ)
      (hasCompactSupport_vecFieldAct_lebesgue M hsupp) hg, neg_neg]

private lemma integral_mul_unscaledAdjointAt0_volume {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] (B : BoundaryLangevinDiffusion ι κ)
    (hA₀ : IsLinearMap ℝ B.A₀) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k))
    {φ g : (ι → ℝ) → ℝ} (hφ : ContDiff ℝ ∞ φ) (hsupp : HasCompactSupport φ)
    (hg : ContDiff ℝ ∞ g) :
    ∫ x, φ x * B.unscaledAdjointAt0 g x ∂(volume : Measure (ι → ℝ)) =
      ∫ x, B.unscaledGeneratorAt 0 φ x * g x ∂(volume : Measure (ι → ℝ)) := by
  have hdrift_eq : ∀ {u : (ι → ℝ) → ℝ}, ContDiff ℝ ∞ u → ∀ x,
      vecFieldAct (B.driftAt 0) u x =
        vecFieldAct B.A₀ u x + B.τExt 0 * coordPartial B.iPlus u x := fun {u} hu x ↦ by
    rw [vecFieldAct_eq_fderiv _ (hu.differentiable (by simp) x), B.driftAt_apply, map_add,
      map_smul, smul_eq_mul, vecFieldAct_eq_fderiv _ (hu.differentiable (by simp) x),
      coordPartial_apply, (hu.differentiable (by simp) x).lineDeriv_eq_fderiv]
  have hI_A0 := integral_mul_vecFieldAct_skew_volume hA₀ B.sum_mul_A₀_eq_zero hφ hsupp hg
  have hI_tau := integral_mul_coordPartial_volume B.iPlus hφ hsupp hg
  have hI_Xk : ∀ k : κ,
      ∫ x, φ x * vecFieldAct (B.X k) (vecFieldAct (B.X k) g) x ∂(volume : Measure (ι → ℝ)) =
        ∫ x, vecFieldAct (B.X k) (vecFieldAct (B.X k) φ) x * g x
          ∂(volume : Measure (ι → ℝ)) := fun k ↦
    integral_mul_vecFieldAct_skew_twice_volume (hX k) (B.sum_mul_X_eq_zero k) hφ hsupp hg
  have hI_m2 := integral_mul_coordPartial_twice_volume B.iMinus hφ hsupp hg
  have hI_p2 := integral_mul_coordPartial_twice_volume B.iPlus hφ hsupp hg
  have hI_md := integral_mul_coordDamp_volume B.iMinus hφ hsupp hg
  have hI_pd := integral_mul_coordDamp_volume B.iPlus hφ hsupp hg
  have hL_split : (fun x ↦ φ x * B.unscaledAdjointAt0 g x) = fun x ↦
      -(φ x * vecFieldAct B.A₀ g x) +
      (-B.τExt 0) * (φ x * coordPartial B.iPlus g x) +
      (B.γ / 2) * (∑ k : κ, φ x * vecFieldAct (B.X k) (vecFieldAct (B.X k) g) x) +
      (B.γTilde / 2) * ((B.TMinus : ℝ) * (φ x * coordPartial B.iMinus (coordPartial B.iMinus g) x) +
        φ x * (x B.iMinus * coordPartial B.iMinus g x + g x) +
        (B.TPlus : ℝ) * (φ x * coordPartial B.iPlus (coordPartial B.iPlus g) x) +
        φ x * (x B.iPlus * coordPartial B.iPlus g x + g x)) := funext fun x ↦ by
    rw [B.unscaledAdjointAt0_apply, hdrift_eq hg x, ← Finset.mul_sum]; ring
  have hR_split : (fun x ↦ B.unscaledGeneratorAt 0 φ x * g x) = fun x ↦
      vecFieldAct B.A₀ φ x * g x +
      B.τExt 0 * (coordPartial B.iPlus φ x * g x) +
      (B.γ / 2) * (∑ k : κ, vecFieldAct (B.X k) (vecFieldAct (B.X k) φ) x * g x) +
      (B.γTilde / 2) * ((B.TMinus : ℝ) * (coordPartial B.iMinus (coordPartial B.iMinus φ) x * g x) -
        x B.iMinus * coordPartial B.iMinus φ x * g x +
        (B.TPlus : ℝ) * (coordPartial B.iPlus (coordPartial B.iPlus φ) x * g x) -
        x B.iPlus * coordPartial B.iPlus φ x * g x) := funext fun x ↦ by
    rw [B.unscaledGeneratorAt_apply, hdrift_eq hφ x, coordOrnsteinUhlenbeck_apply,
      coordOrnsteinUhlenbeck_apply, ← Finset.sum_mul]; ring
  have hLA0 : Integrable (fun x ↦ φ x * vecFieldAct B.A₀ g x) (volume : Measure (ι → ℝ)) :=
    (hφ.continuous.mul (contDiff_vecFieldAct B.contDiff_A₀ hg).continuous
      ).integrable_of_hasCompactSupport hsupp.mul_right
  have hLtau : Integrable (fun x ↦ φ x * coordPartial B.iPlus g x) (volume : Measure (ι → ℝ)) :=
    (hφ.continuous.mul (contDiff_coordPartial B.iPlus hg).continuous
      ).integrable_of_hasCompactSupport hsupp.mul_right
  have hLXk : ∀ k : κ, Integrable (fun x ↦ φ x * vecFieldAct (B.X k) (vecFieldAct (B.X k) g) x)
      (volume : Measure (ι → ℝ)) := fun k ↦
    (hφ.continuous.mul (contDiff_vecFieldAct (B.contDiff_X k)
      (contDiff_vecFieldAct (B.contDiff_X k) hg)).continuous
      ).integrable_of_hasCompactSupport hsupp.mul_right
  have hLm2 : Integrable (fun x ↦ φ x * coordPartial B.iMinus (coordPartial B.iMinus g) x)
      (volume : Measure (ι → ℝ)) :=
    (hφ.continuous.mul (contDiff_coordPartial B.iMinus
      (contDiff_coordPartial B.iMinus hg)).continuous
      ).integrable_of_hasCompactSupport hsupp.mul_right
  have hLp2 : Integrable (fun x ↦ φ x * coordPartial B.iPlus (coordPartial B.iPlus g) x)
      (volume : Measure (ι → ℝ)) :=
    (hφ.continuous.mul (contDiff_coordPartial B.iPlus
      (contDiff_coordPartial B.iPlus hg)).continuous
      ).integrable_of_hasCompactSupport hsupp.mul_right
  have hLmd : Integrable (fun x ↦ φ x * (x B.iMinus * coordPartial B.iMinus g x + g x))
      (volume : Measure (ι → ℝ)) :=
    (hφ.continuous.mul (((continuous_apply B.iMinus).fun_mul
      (contDiff_coordPartial B.iMinus hg).continuous).add hg.continuous)
      ).integrable_of_hasCompactSupport hsupp.mul_right
  have hLpd : Integrable (fun x ↦ φ x * (x B.iPlus * coordPartial B.iPlus g x + g x))
      (volume : Measure (ι → ℝ)) :=
    (hφ.continuous.mul (((continuous_apply B.iPlus).fun_mul
      (contDiff_coordPartial B.iPlus hg).continuous).add hg.continuous)
      ).integrable_of_hasCompactSupport hsupp.mul_right
  have hRA0 : Integrable (fun x ↦ vecFieldAct B.A₀ φ x * g x) (volume : Measure (ι → ℝ)) :=
    ((contDiff_vecFieldAct B.contDiff_A₀ hφ).continuous.mul hg.continuous
      ).integrable_of_hasCompactSupport (hasCompactSupport_vecFieldAct_lebesgue _ hsupp).mul_right
  have hRtau : Integrable (fun x ↦ coordPartial B.iPlus φ x * g x) (volume : Measure (ι → ℝ)) :=
    ((contDiff_coordPartial B.iPlus hφ).continuous.mul hg.continuous
      ).integrable_of_hasCompactSupport
      (hasCompactSupport_coordPartial_lebesgue B.iPlus hsupp).mul_right
  have hRXk : ∀ k : κ, Integrable (fun x ↦ vecFieldAct (B.X k) (vecFieldAct (B.X k) φ) x * g x)
      (volume : Measure (ι → ℝ)) := fun k ↦
    ((contDiff_vecFieldAct (B.contDiff_X k)
      (contDiff_vecFieldAct (B.contDiff_X k) hφ)).continuous.mul hg.continuous
      ).integrable_of_hasCompactSupport
      (hasCompactSupport_vecFieldAct_lebesgue _
        (hasCompactSupport_vecFieldAct_lebesgue _ hsupp)).mul_right
  have hRm2 : Integrable (fun x ↦ coordPartial B.iMinus (coordPartial B.iMinus φ) x * g x)
      (volume : Measure (ι → ℝ)) :=
    ((contDiff_coordPartial B.iMinus (contDiff_coordPartial B.iMinus hφ)).continuous.mul
      hg.continuous).integrable_of_hasCompactSupport
      (hasCompactSupport_coordPartial_lebesgue _
        (hasCompactSupport_coordPartial_lebesgue _ hsupp)).mul_right
  have hRp2 : Integrable (fun x ↦ coordPartial B.iPlus (coordPartial B.iPlus φ) x * g x)
      (volume : Measure (ι → ℝ)) :=
    ((contDiff_coordPartial B.iPlus (contDiff_coordPartial B.iPlus hφ)).continuous.mul
      hg.continuous).integrable_of_hasCompactSupport
      (hasCompactSupport_coordPartial_lebesgue _
        (hasCompactSupport_coordPartial_lebesgue _ hsupp)).mul_right
  have hRmd : Integrable (fun x ↦ x B.iMinus * coordPartial B.iMinus φ x * g x)
      (volume : Measure (ι → ℝ)) :=
    (((continuous_apply B.iMinus).fun_mul
      (contDiff_coordPartial B.iMinus hφ).continuous).mul hg.continuous
      ).integrable_of_hasCompactSupport
      ((hasCompactSupport_coordPartial_lebesgue B.iMinus hsupp).mul_left.mul_right)
  have hRpd : Integrable (fun x ↦ x B.iPlus * coordPartial B.iPlus φ x * g x)
      (volume : Measure (ι → ℝ)) :=
    (((continuous_apply B.iPlus).fun_mul
      (contDiff_coordPartial B.iPlus hφ).continuous).mul hg.continuous
      ).integrable_of_hasCompactSupport
      ((hasCompactSupport_coordPartial_lebesgue B.iPlus hsupp).mul_left.mul_right)
  have hLX : Integrable (fun x ↦ (B.γ / 2) *
      ∑ k : κ, φ x * vecFieldAct (B.X k) (vecFieldAct (B.X k) g) x)
      (volume : Measure (ι → ℝ)) :=
    (integrable_finsetSum Finset.univ fun k _ ↦ hLXk k).const_mul (B.γ / 2)
  have hLbd : Integrable (fun x ↦ (B.γTilde / 2) *
      ((B.TMinus : ℝ) * (φ x * coordPartial B.iMinus (coordPartial B.iMinus g) x) +
        φ x * (x B.iMinus * coordPartial B.iMinus g x + g x) +
        (B.TPlus : ℝ) * (φ x * coordPartial B.iPlus (coordPartial B.iPlus g) x) +
        φ x * (x B.iPlus * coordPartial B.iPlus g x + g x))) (volume : Measure (ι → ℝ)) :=
    ((((hLm2.const_mul (B.TMinus : ℝ)).fun_add hLmd).fun_add
      (hLp2.const_mul (B.TPlus : ℝ))).fun_add hLpd).const_mul (B.γTilde / 2)
  have hRX : Integrable (fun x ↦ (B.γ / 2) *
      ∑ k : κ, vecFieldAct (B.X k) (vecFieldAct (B.X k) φ) x * g x)
      (volume : Measure (ι → ℝ)) :=
    (integrable_finsetSum Finset.univ fun k _ ↦ hRXk k).const_mul (B.γ / 2)
  have hRbd : Integrable (fun x ↦ (B.γTilde / 2) *
      ((B.TMinus : ℝ) * (coordPartial B.iMinus (coordPartial B.iMinus φ) x * g x) -
        x B.iMinus * coordPartial B.iMinus φ x * g x +
        (B.TPlus : ℝ) * (coordPartial B.iPlus (coordPartial B.iPlus φ) x * g x) -
        x B.iPlus * coordPartial B.iPlus φ x * g x)) (volume : Measure (ι → ℝ)) :=
    ((((hRm2.const_mul (B.TMinus : ℝ)).sub' hRmd).fun_add
      (hRp2.const_mul (B.TPlus : ℝ))).sub' hRpd).const_mul (B.γTilde / 2)
  have hLA0_neg : Integrable (fun x ↦ -(φ x * vecFieldAct B.A₀ g x))
      (volume : Measure (ι → ℝ)) := hLA0.neg
  have hL12 : Integrable (fun x ↦ -(φ x * vecFieldAct B.A₀ g x) +
      (-B.τExt 0) * (φ x * coordPartial B.iPlus g x)) (volume : Measure (ι → ℝ)) :=
    hLA0_neg.fun_add (hLtau.const_mul (-B.τExt 0))
  have hR12 : Integrable (fun x ↦ vecFieldAct B.A₀ φ x * g x +
      B.τExt 0 * (coordPartial B.iPlus φ x * g x)) (volume : Measure (ι → ℝ)) :=
    hRA0.fun_add (hRtau.const_mul (B.τExt 0))
  rw [hL_split, hR_split,
    integral_add (hL12.fun_add hLX) hLbd, integral_add hL12 hLX,
    integral_add hLA0_neg (hLtau.const_mul _),
    integral_add (hR12.fun_add hRX) hRbd, integral_add hR12 hRX,
    integral_add hRA0 (hRtau.const_mul _),
    integral_neg, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_finsetSum Finset.univ fun k _ ↦ hLXk k,
    integral_finsetSum Finset.univ fun k _ ↦ hRXk k,
    integral_add (((hLm2.const_mul _).fun_add hLmd).fun_add (hLp2.const_mul _)) hLpd,
    integral_add ((hLm2.const_mul _).fun_add hLmd) (hLp2.const_mul _),
    integral_add (hLm2.const_mul _) hLmd,
    integral_sub (((hRm2.const_mul _).sub' hRmd).fun_add (hRp2.const_mul _)) hRpd,
    integral_add ((hRm2.const_mul _).sub' hRmd) (hRp2.const_mul _),
    integral_sub (hRm2.const_mul _) hRmd,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
  simp_rw [hI_Xk]
  rw [hI_A0, hI_tau, hI_m2, hI_p2, hI_md, hI_pd]
  ring

end LebesgueAdjointIBP

section ConvexEntropyUniqueness

private noncomputable def phiSqrt (t : ℝ) : ℝ := (Real.sqrt (1 + t) - 1) ^ 2

private noncomputable def phiSqrt' (t : ℝ) : ℝ := 1 - (Real.sqrt (1 + t))⁻¹

private noncomputable def phiSqrt'' (t : ℝ) : ℝ := (1 / 2 : ℝ) * ((Real.sqrt (1 + t))⁻¹) ^ 3

private lemma phiSqrt_nonneg (t : ℝ) : 0 ≤ phiSqrt t := sq_nonneg _

private lemma phiSqrt_le {t : ℝ} (ht : 0 < t) : phiSqrt t ≤ 1 + t := by
  have h1 : (1 : ℝ) ≤ Real.sqrt (1 + t) :=
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (1 + t) := Real.sqrt_le_sqrt (by linarith)
  have h2 : 0 ≤ Real.sqrt (1 + t) - 1 := by linarith
  have h3 : Real.sqrt (1 + t) - 1 ≤ Real.sqrt (1 + t) := by linarith
  calc phiSqrt t = (Real.sqrt (1 + t) - 1) ^ 2 := rfl
    _ ≤ (Real.sqrt (1 + t)) ^ 2 := by nlinarith
    _ = 1 + t := Real.sq_sqrt (by linarith)

private lemma phiSqrt''_pos {t : ℝ} (ht : 0 < t) : 0 < phiSqrt'' t := by
  have hs : 0 < Real.sqrt (1 + t) := Real.sqrt_pos.mpr (by linarith)
  dsimp only [phiSqrt'']
  positivity

private lemma hasDerivAt_phiSqrt {t : ℝ} (ht : 0 < t) :
    HasDerivAt phiSqrt (phiSqrt' t) t := by
  have h1t : (1 + t : ℝ) ≠ 0 := by linarith
  have hs_pos : 0 < Real.sqrt (1 + t) := Real.sqrt_pos.mpr (by linarith)
  have hs : HasDerivAt (fun y : ℝ ↦ Real.sqrt (1 + y)) (1 / (2 * Real.sqrt (1 + t))) t :=
    ((hasDerivAt_id t).const_add 1).sqrt h1t
  have hd : HasDerivAt phiSqrt
      ((1 / (2 * Real.sqrt (1 + t))) * (Real.sqrt (1 + t) - 1) +
        (Real.sqrt (1 + t) - 1) * (1 / (2 * Real.sqrt (1 + t)))) t :=
    ((hs.sub_const 1).mul (hs.sub_const 1)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ sq (Real.sqrt (1 + y) - 1))
  refine hd.congr_deriv ?_
  dsimp only [phiSqrt']
  have hne : Real.sqrt (1 + t) ≠ 0 := hs_pos.ne'
  field_simp [hne]
  ring

private lemma hasDerivAt_phiSqrt' {t : ℝ} (ht : 0 < t) :
    HasDerivAt phiSqrt' (phiSqrt'' t) t := by
  have h1t : (1 + t : ℝ) ≠ 0 := by linarith
  have hs_pos : 0 < Real.sqrt (1 + t) := Real.sqrt_pos.mpr (by linarith)
  have hne : Real.sqrt (1 + t) ≠ 0 := hs_pos.ne'
  have hs : HasDerivAt (fun y : ℝ ↦ Real.sqrt (1 + y)) (1 / (2 * Real.sqrt (1 + t))) t :=
    ((hasDerivAt_id t).const_add 1).sqrt h1t
  have hinv := hs.inv hne
  have hd := hinv.const_sub 1
  refine hd.congr_deriv ?_
  dsimp only [phiSqrt'']
  field_simp [hne]

private lemma vecFieldAct_mul_phiSqrt_sub {ι : Type*} [Fintype ι]
    (M : (ι → ℝ) → (ι → ℝ)) {ρ₁ u : (ι → ℝ) → ℝ}
    (hρ₁ : ContDiff ℝ ∞ ρ₁) (hu : ContDiff ℝ ∞ u) (hu_pos : ∀ x, 0 < u x) (x : ι → ℝ) :
    vecFieldAct M (fun y ↦ ρ₁ y * phiSqrt (u y)) x -
        (phiSqrt (u x) - u x * phiSqrt' (u x)) * vecFieldAct M ρ₁ x -
        phiSqrt' (u x) * vecFieldAct M (fun y ↦ ρ₁ y * u y) x = 0 := by
  have hphi_sm : ContDiff ℝ ∞ (fun y ↦ phiSqrt (u y)) :=
    (((contDiff_const.add hu).sqrt fun y ↦ by linarith [hu_pos y]).sub contDiff_const).pow 2
  have h1 := vecFieldAct_mul M (hρ₁.differentiable (by simp) x)
    (hphi_sm.differentiable (by simp) x)
  have h2 := vecFieldAct_comp_of_hasDerivAt M (hasDerivAt_phiSqrt (hu_pos x))
    (hu.differentiable (by simp) x)
  have h3 := vecFieldAct_mul M (hρ₁.differentiable (by simp) x) (hu.differentiable (by simp) x)
  rw [h1, h2, h3]; ring

private lemma vecFieldAct_twice_mul_phiSqrt_sub {ι : Type*} [Fintype ι]
    {M : (ι → ℝ) → (ι → ℝ)} (hM : ContDiff ℝ ∞ M) {ρ₁ u : (ι → ℝ) → ℝ}
    (hρ₁ : ContDiff ℝ ∞ ρ₁) (hu : ContDiff ℝ ∞ u) (hu_pos : ∀ x, 0 < u x) (x : ι → ℝ) :
    vecFieldAct M (vecFieldAct M (fun y ↦ ρ₁ y * phiSqrt (u y))) x -
        (phiSqrt (u x) - u x * phiSqrt' (u x)) * vecFieldAct M (vecFieldAct M ρ₁) x -
        phiSqrt' (u x) * vecFieldAct M (vecFieldAct M (fun y ↦ ρ₁ y * u y)) x =
      ρ₁ x * phiSqrt'' (u x) * (vecFieldAct M u x) ^ 2 := by
  have hs_sm : ContDiff ℝ ∞ (fun y ↦ Real.sqrt (1 + u y)) :=
    (contDiff_const.add hu).sqrt fun y ↦ by linarith [hu_pos y]
  have hphi_sm : ContDiff ℝ ∞ (fun y ↦ phiSqrt (u y)) := (hs_sm.sub contDiff_const).pow 2
  have hphi'_sm : ContDiff ℝ ∞ (fun y ↦ phiSqrt' (u y)) :=
    contDiff_const.sub (hs_sm.inv fun y ↦ (Real.sqrt_pos.mpr (by linarith [hu_pos y])).ne')
  have hDρ₁ : ContDiff ℝ ∞ (vecFieldAct M ρ₁) := contDiff_vecFieldAct hM hρ₁
  have hDu : ContDiff ℝ ∞ (vecFieldAct M u) := contDiff_vecFieldAct hM hu
  have hG1 : vecFieldAct M (fun y ↦ ρ₁ y * phiSqrt (u y)) =
      fun y ↦ vecFieldAct M ρ₁ y * phiSqrt (u y) +
        ρ₁ y * (phiSqrt' (u y) * vecFieldAct M u y) := funext fun y ↦ by
    rw [vecFieldAct_mul M (hρ₁.differentiable (by simp) y) (hphi_sm.differentiable (by simp) y),
      vecFieldAct_comp_of_hasDerivAt M (hasDerivAt_phiSqrt (hu_pos y))
        (hu.differentiable (by simp) y)]
  have hR1 : vecFieldAct M (fun y ↦ ρ₁ y * u y) =
      fun y ↦ vecFieldAct M ρ₁ y * u y + ρ₁ y * vecFieldAct M u y := funext fun y ↦
    vecFieldAct_mul M (hρ₁.differentiable (by simp) y) (hu.differentiable (by simp) y)
  have hG2 : vecFieldAct M (vecFieldAct M (fun y ↦ ρ₁ y * phiSqrt (u y))) x =
      vecFieldAct M (vecFieldAct M ρ₁) x * phiSqrt (u x) +
      2 * vecFieldAct M ρ₁ x * phiSqrt' (u x) * vecFieldAct M u x +
      ρ₁ x * phiSqrt'' (u x) * (vecFieldAct M u x) ^ 2 +
      ρ₁ x * phiSqrt' (u x) * vecFieldAct M (vecFieldAct M u) x := by
    rw [hG1, vecFieldAct_add M ((hDρ₁.mul hphi_sm).differentiable (by simp) x)
        ((hρ₁.mul (hphi'_sm.mul hDu)).differentiable (by simp) x),
      vecFieldAct_mul M (hDρ₁.differentiable (by simp) x) (hphi_sm.differentiable (by simp) x),
      vecFieldAct_comp_of_hasDerivAt M (hasDerivAt_phiSqrt (hu_pos x))
        (hu.differentiable (by simp) x),
      vecFieldAct_mul M (hρ₁.differentiable (by simp) x)
        ((hphi'_sm.mul hDu).differentiable (by simp) x),
      vecFieldAct_mul M (hphi'_sm.differentiable (by simp) x) (hDu.differentiable (by simp) x),
      vecFieldAct_comp_of_hasDerivAt M (hasDerivAt_phiSqrt' (hu_pos x))
        (hu.differentiable (by simp) x)]
    ring
  have hR2 : vecFieldAct M (vecFieldAct M (fun y ↦ ρ₁ y * u y)) x =
      vecFieldAct M (vecFieldAct M ρ₁) x * u x +
      2 * vecFieldAct M ρ₁ x * vecFieldAct M u x +
      ρ₁ x * vecFieldAct M (vecFieldAct M u) x := by
    rw [hR1, vecFieldAct_add M ((hDρ₁.mul hu).differentiable (by simp) x)
        ((hρ₁.mul hDu).differentiable (by simp) x),
      vecFieldAct_mul M (hDρ₁.differentiable (by simp) x) (hu.differentiable (by simp) x),
      vecFieldAct_mul M (hρ₁.differentiable (by simp) x) (hDu.differentiable (by simp) x)]
    ring
  rw [hG2, hR2]; ring

private lemma unscaledAdjointAt0_phiSqrt_eq {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (B : BoundaryLangevinDiffusion ι κ) {ρ₁ ρ₂ : (ι → ℝ) → ℝ}
    (hρ₁_sm : ContDiff ℝ ∞ ρ₁) (hρ₂_sm : ContDiff ℝ ∞ ρ₂)
    (hρ₁_pos : ∀ x, 0 < ρ₁ x) (hρ₂_pos : ∀ x, 0 < ρ₂ x)
    (hpde₁ : ∀ x, B.unscaledAdjointAt0 ρ₁ x = 0)
    (hpde₂ : ∀ x, B.unscaledAdjointAt0 ρ₂ x = 0) (x : ι → ℝ) :
    B.unscaledAdjointAt0 (fun y ↦ ρ₁ y * phiSqrt (ρ₂ y / ρ₁ y)) x =
      (B.γ / 2) * ∑ k : κ,
        ρ₁ x * phiSqrt'' (ρ₂ x / ρ₁ x) * (vecFieldAct (B.X k) (fun y ↦ ρ₂ y / ρ₁ y) x) ^ 2 +
      (B.γTilde / 2) *
        ((B.TMinus : ℝ) *
          (ρ₁ x * phiSqrt'' (ρ₂ x / ρ₁ x) * (coordPartial B.iMinus (fun y ↦ ρ₂ y / ρ₁ y) x) ^ 2) +
        (B.TPlus : ℝ) *
          (ρ₁ x * phiSqrt'' (ρ₂ x / ρ₁ x) *
            (coordPartial B.iPlus (fun y ↦ ρ₂ y / ρ₁ y) x) ^ 2)) := by
  let u : (ι → ℝ) → ℝ := fun y ↦ ρ₂ y / ρ₁ y
  have hu_sm : ContDiff ℝ ∞ u := hρ₂_sm.div hρ₁_sm fun y ↦ (hρ₁_pos y).ne'
  have hu_pos : ∀ y, 0 < u y := fun y ↦ div_pos (hρ₂_pos y) (hρ₁_pos y)
  have hρ₂_eq : ρ₂ = fun y ↦ ρ₁ y * u y := funext fun y ↦ by
    dsimp only [u]; exact (mul_div_cancel₀ (ρ₂ y) (hρ₁_pos y).ne').symm
  have hcomb : B.unscaledAdjointAt0 (fun y ↦ ρ₁ y * phiSqrt (u y)) x =
      B.unscaledAdjointAt0 (fun y ↦ ρ₁ y * phiSqrt (u y)) x -
        (phiSqrt (u x) - u x * phiSqrt' (u x)) * B.unscaledAdjointAt0 ρ₁ x -
        phiSqrt' (u x) * B.unscaledAdjointAt0 (fun y ↦ ρ₁ y * u y) x := by
    rw [hpde₁ x, ← hρ₂_eq, hpde₂ x]; ring
  rw [hcomb, B.unscaledAdjointAt0_apply, B.unscaledAdjointAt0_apply, B.unscaledAdjointAt0_apply]
  have hdr := vecFieldAct_mul_phiSqrt_sub (B.driftAt 0) hρ₁_sm hu_sm hu_pos x
  have hm1 := vecFieldAct_mul_phiSqrt_sub (fun _ ↦ Pi.single B.iMinus 1) hρ₁_sm hu_sm hu_pos x
  have hp1 := vecFieldAct_mul_phiSqrt_sub (fun _ ↦ Pi.single B.iPlus 1) hρ₁_sm hu_sm hu_pos x
  have hm2 := vecFieldAct_twice_mul_phiSqrt_sub (M := fun _ ↦ Pi.single B.iMinus 1)
    contDiff_const hρ₁_sm hu_sm hu_pos x
  have hp2 := vecFieldAct_twice_mul_phiSqrt_sub (M := fun _ ↦ Pi.single B.iPlus 1)
    contDiff_const hρ₁_sm hu_sm hu_pos x
  have hXk : ∀ k : κ,
      vecFieldAct (B.X k) (vecFieldAct (B.X k) (fun y ↦ ρ₁ y * phiSqrt (u y))) x -
          (phiSqrt (u x) - u x * phiSqrt' (u x)) *
            vecFieldAct (B.X k) (vecFieldAct (B.X k) ρ₁) x -
          phiSqrt' (u x) * vecFieldAct (B.X k) (vecFieldAct (B.X k) (fun y ↦ ρ₁ y * u y)) x =
        ρ₁ x * phiSqrt'' (u x) * (vecFieldAct (B.X k) u x) ^ 2 := fun k ↦
    vecFieldAct_twice_mul_phiSqrt_sub (B.contDiff_X k) hρ₁_sm hu_sm hu_pos x
  have hsum :
      (∑ k : κ, vecFieldAct (B.X k) (vecFieldAct (B.X k) (fun y ↦ ρ₁ y * phiSqrt (u y))) x) -
        (phiSqrt (u x) - u x * phiSqrt' (u x)) *
          (∑ k : κ, vecFieldAct (B.X k) (vecFieldAct (B.X k) ρ₁) x) -
        phiSqrt' (u x) *
          (∑ k : κ, vecFieldAct (B.X k) (vecFieldAct (B.X k) (fun y ↦ ρ₁ y * u y)) x) =
      ∑ k : κ, ρ₁ x * phiSqrt'' (u x) * (vecFieldAct (B.X k) u x) ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ hXk k
  have hcp_fn : ∀ (i : ι) (f : (ι → ℝ) → ℝ),
      vecFieldAct (fun _ ↦ Pi.single i 1) f = coordPartial i f := fun i f ↦ by
    rw [vecFieldAct_def, coordPartial_def]
  have hcp_pt : ∀ (i : ι) (f : (ι → ℝ) → ℝ) (y : ι → ℝ),
      vecFieldAct (fun _ ↦ Pi.single i 1) f y = coordPartial i f y := fun i f y ↦ by
    rw [vecFieldAct_apply, coordPartial_apply]
  simp only [hcp_fn, hcp_pt] at hm1 hp1 hm2 hp2
  have halg : ∀ (a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ d₁ d₂ d₃ e₁ e₂ e₃ f₁ f₂ f₃ : ℝ),
      a₁ - (phiSqrt (u x) - u x * phiSqrt' (u x)) * a₂ - phiSqrt' (u x) * a₃ = 0 →
      c₁ - (phiSqrt (u x) - u x * phiSqrt' (u x)) * c₂ - phiSqrt' (u x) * c₃ = 0 →
      d₁ - (phiSqrt (u x) - u x * phiSqrt' (u x)) * d₂ - phiSqrt' (u x) * d₃ = 0 →
      (-a₁ + (B.γ / 2) * b₁ + (B.γTilde / 2) *
          ((B.TMinus : ℝ) * e₁ + x B.iMinus * c₁ + (B.TPlus : ℝ) * f₁ + x B.iPlus * d₁ +
            2 * (ρ₁ x * phiSqrt (u x)))) -
        (phiSqrt (u x) - u x * phiSqrt' (u x)) *
          (-a₂ + (B.γ / 2) * b₂ + (B.γTilde / 2) *
            ((B.TMinus : ℝ) * e₂ + x B.iMinus * c₂ + (B.TPlus : ℝ) * f₂ + x B.iPlus * d₂ +
              2 * ρ₁ x)) -
        phiSqrt' (u x) *
          (-a₃ + (B.γ / 2) * b₃ + (B.γTilde / 2) *
            ((B.TMinus : ℝ) * e₃ + x B.iMinus * c₃ + (B.TPlus : ℝ) * f₃ + x B.iPlus * d₃ +
              2 * (ρ₁ x * u x))) =
      (B.γ / 2) * (b₁ - (phiSqrt (u x) - u x * phiSqrt' (u x)) * b₂ - phiSqrt' (u x) * b₃) +
      (B.γTilde / 2) *
        ((B.TMinus : ℝ) *
            (e₁ - (phiSqrt (u x) - u x * phiSqrt' (u x)) * e₂ - phiSqrt' (u x) * e₃) +
          (B.TPlus : ℝ) *
            (f₁ - (phiSqrt (u x) - u x * phiSqrt' (u x)) * f₂ - phiSqrt' (u x) * f₃)) := by
    intro a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ d₁ d₂ d₃ e₁ e₂ e₃ f₁ f₂ f₃ ha hc hd
    have ha' : a₁ = (phiSqrt (u x) - u x * phiSqrt' (u x)) * a₂ + phiSqrt' (u x) * a₃ := by
      linarith
    have hc' : c₁ = (phiSqrt (u x) - u x * phiSqrt' (u x)) * c₂ + phiSqrt' (u x) * c₃ := by
      linarith
    have hd' : d₁ = (phiSqrt (u x) - u x * phiSqrt' (u x)) * d₂ + phiSqrt' (u x) * d₃ := by
      linarith
    rw [ha', hc', hd']; ring
  rw [halg _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hdr hm1 hp1, hsum, hm2, hp2]

private lemma fderiv_apply_linear_eq_zero_of_vecFieldAct_eq_zero {ι : Type*} [Fintype ι]
    {u : (ι → ℝ) → ℝ} (hu : ContDiff ℝ ∞ u) {L : (ι → ℝ) → (ι → ℝ)} (hL : IsLinearMap ℝ L)
    (hLu : ∀ x, vecFieldAct L u x = 0) {v : ι → ℝ} (hv : ∀ x, fderiv ℝ u x v = 0) :
    ∀ x, fderiv ℝ u x (L v) = 0 := by
  intro x
  let LL : (ι → ℝ) →L[ℝ] (ι → ℝ) := hL.mk'.toContinuousLinearMap
  have hLL : ∀ y, LL y = L y := fun _ ↦ rfl
  let f' : (ι → ℝ) → (ι → ℝ) →L[ℝ] ℝ := fderiv ℝ u
  have hf'_sm : ContDiff ℝ ∞ f' := hu.fderiv_right (by simp)
  have hf'_diff : DifferentiableAt ℝ f' x := hf'_sm.differentiable (by simp) x
  have hzero_g : (fun y ↦ f' y (LL y)) = fun _ ↦ (0 : ℝ) := funext fun y ↦ by
    rw [hLL y, ← vecFieldAct_eq_fderiv L (hu.differentiable (by simp) y)]
    exact hLu y
  have hfd_g : HasFDerivAt (fun y ↦ f' y (LL y))
      ((f' x).comp LL + (fderiv ℝ f' x).flip (LL x)) x :=
    hf'_diff.hasFDerivAt.clm_apply LL.hasFDerivAt
  have hsum_zero : f' x (LL v) + (fderiv ℝ f' x v) (LL x) = 0 := by
    have h0 : fderiv ℝ (fun y ↦ f' y (LL y)) x v = 0 := by
      rw [hzero_g, fderiv_const_apply]; rfl
    rw [hfd_g.fderiv] at h0
    simpa [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply] using h0
  have hsymm : (fderiv ℝ f' x v) (LL x) = (fderiv ℝ f' x (LL x)) v :=
    (hu.contDiffAt.isSymmSndFDerivAt (by simp)) v (LL x)
  have hzero_h : (fun y ↦ f' y v) = fun _ ↦ (0 : ℝ) := funext hv
  have hfd_h : HasFDerivAt (fun y ↦ f' y v)
      ((f' x).comp (0 : (ι → ℝ) →L[ℝ] (ι → ℝ)) + (fderiv ℝ f' x).flip v) x :=
    hf'_diff.hasFDerivAt.clm_apply (hasFDerivAt_const v x)
  have h2_zero : (fderiv ℝ f' x (LL x)) v = 0 := by
    have h0 : fderiv ℝ (fun y ↦ f' y v) x (LL x) = 0 := by
      rw [hzero_h, fderiv_const_apply]; rfl
    rw [hfd_h.fderiv] at h0
    simpa [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply] using h0
  rw [hsymm, h2_zero, add_zero] at hsum_zero
  exact hsum_zero

private lemma unique_isGeneratorStationaryMeasure_of_gamma_pos {ι κ : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype κ] (B : BoundaryLangevinDiffusion ι κ) [B.IsHypoelliptic]
    (hγ : 0 < B.γ) (hA₀ : IsLinearMap ℝ B.A₀) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k))
    {ν₁ ν₂ : Measure (ι → ℝ)}
    (hν₁ : IsGeneratorStationaryMeasure B ν₁) (hν₂ : IsGeneratorStationaryMeasure B ν₂) :
    ν₁ = ν₂ := by
  obtain ⟨ρ₁, hρ₁_sm, hρ₁_nn, hρ₁_int, hρ₁_one, hν₁_eq, hpde₁⟩ :=
    B.exists_ness_sm_density_of_isGeneratorStationaryMeasur hA₀ hX hν₁
  obtain ⟨ρ₂, hρ₂_sm, hρ₂_nn, hρ₂_int, hρ₂_one, hν₂_eq, hpde₂⟩ :=
    B.exists_ness_sm_density_of_isGeneratorStationaryMeasur hA₀ hX hν₂
  have hρ₁_pos : ∀ x, 0 < ρ₁ x :=
    PaperLib.ProbabilityTheory.BoundaryLangevinDiffusion.pos_of_unscaledAdjointAt0_eq_zero
      B hA₀ hX hρ₁_sm hρ₁_nn hρ₁_one hpde₁
  have hρ₂_pos : ∀ x, 0 < ρ₂ x :=
    PaperLib.ProbabilityTheory.BoundaryLangevinDiffusion.pos_of_unscaledAdjointAt0_eq_zero
      B hA₀ hX hρ₂_sm hρ₂_nn hρ₂_one hpde₂
  let u : (ι → ℝ) → ℝ := fun x ↦ ρ₂ x / ρ₁ x
  let G : (ι → ℝ) → ℝ := fun x ↦ ρ₁ x * phiSqrt (u x)
  have hu_sm : ContDiff ℝ ∞ u := hρ₂_sm.div hρ₁_sm fun x ↦ (hρ₁_pos x).ne'
  have hu_pos : ∀ x, 0 < u x := fun x ↦ div_pos (hρ₂_pos x) (hρ₁_pos x)
  have hG_sm : ContDiff ℝ ∞ G :=
    hρ₁_sm.mul ((((contDiff_const.add hu_sm).sqrt fun x ↦ by linarith [hu_pos x]).sub
      contDiff_const).pow 2)
  have hG_nn : ∀ x, 0 ≤ G x := fun x ↦ mul_nonneg (hρ₁_pos x).le (phiSqrt_nonneg (u x))
  have hG_le : ∀ x, G x ≤ ρ₁ x + ρ₂ x := fun x ↦ by
    have h1 := phiSqrt_le (hu_pos x)
    calc G x = ρ₁ x * phiSqrt (u x) := rfl
      _ ≤ ρ₁ x * (1 + u x) := mul_le_mul_of_nonneg_left h1 (hρ₁_pos x).le
      _ = ρ₁ x + ρ₂ x := by
          dsimp only [u]; rw [mul_add, mul_one, mul_div_cancel₀ (ρ₂ x) (hρ₁_pos x).ne']
  have hLG_eq : ∀ x, B.unscaledAdjointAt0 G x =
      (B.γ / 2) * ∑ k : κ, ρ₁ x * phiSqrt'' (u x) * (vecFieldAct (B.X k) u x) ^ 2 +
      (B.γTilde / 2) *
        ((B.TMinus : ℝ) * (ρ₁ x * phiSqrt'' (u x) * (coordPartial B.iMinus u x) ^ 2) +
        (B.TPlus : ℝ) * (ρ₁ x * phiSqrt'' (u x) * (coordPartial B.iPlus u x) ^ 2)) :=
    fun x ↦ unscaledAdjointAt0_phiSqrt_eq B hρ₁_sm hρ₂_sm hρ₁_pos hρ₂_pos hpde₁ hpde₂ x
  have hLG_nn : ∀ x, 0 ≤ B.unscaledAdjointAt0 G x := fun x ↦ by
    rw [hLG_eq x]
    have h1 : 0 ≤ ∑ k : κ, ρ₁ x * phiSqrt'' (u x) * (vecFieldAct (B.X k) u x) ^ 2 :=
      Finset.sum_nonneg fun k _ ↦
        mul_nonneg (mul_nonneg (hρ₁_pos x).le (phiSqrt''_pos (hu_pos x)).le) (sq_nonneg _)
    have h2 : 0 ≤ (B.TMinus : ℝ) * (ρ₁ x * phiSqrt'' (u x) * (coordPartial B.iMinus u x) ^ 2) :=
      mul_nonneg (NNReal.coe_nonneg _)
        (mul_nonneg (mul_nonneg (hρ₁_pos x).le (phiSqrt''_pos (hu_pos x)).le) (sq_nonneg _))
    have h3 : 0 ≤ (B.TPlus : ℝ) * (ρ₁ x * phiSqrt'' (u x) * (coordPartial B.iPlus u x) ^ 2) :=
      mul_nonneg (NNReal.coe_nonneg _)
        (mul_nonneg (mul_nonneg (hρ₁_pos x).le (phiSqrt''_pos (hu_pos x)).le) (sq_nonneg _))
    have hγt : 0 ≤ B.γTilde := B.γTilde_pos.le
    linarith [mul_nonneg (show 0 ≤ B.γ / 2 by linarith) h1,
      mul_nonneg (show 0 ≤ B.γTilde / 2 by linarith) (add_nonneg h2 h3)]
  have hLG_cont : Continuous (B.unscaledAdjointAt0 G) :=
    (B.contDiff_unscaledAdjointAt0 hG_sm).continuous
  -- Apply Lebesgue IBP along radial cutoffs χ(m + 1) and send m → ∞
  obtain ⟨χ, C, hC_nn, hχ_sm, hχ_bnd, hχ_supp, hχ_one, _, hχ_der, hχ_d0, hχ_ann, _⟩ :=
    B.exists_radial_cutoff_family
  let Rseq : ℕ → ℝ := fun m ↦ (m + 1 : ℝ)
  have hR_ge1 : ∀ m : ℕ, 1 ≤ Rseq m := fun m ↦ by dsimp only [Rseq]; linarith
  have hR_pos : ∀ m : ℕ, 0 < Rseq m := fun m ↦ by linarith [hR_ge1 m]
  have hLχ_eq : ∀ (m : ℕ) (x : ι → ℝ), B.unscaledGeneratorAt 0 (χ (Rseq m)) x =
      B.τExt 0 * coordPartial B.iPlus (χ (Rseq m)) x +
      (B.γTilde / 2) *
        ((B.TMinus : ℝ) * coordPartial B.iMinus (coordPartial B.iMinus (χ (Rseq m))) x -
          x B.iMinus * coordPartial B.iMinus (χ (Rseq m)) x +
        ((B.TPlus : ℝ) * coordPartial B.iPlus (coordPartial B.iPlus (χ (Rseq m))) x -
          x B.iPlus * coordPartial B.iPlus (χ (Rseq m)) x)) := fun m x ↦ by
    have hdr : vecFieldAct (B.driftAt 0) (χ (Rseq m)) x =
        B.τExt 0 * coordPartial B.iPlus (χ (Rseq m)) x := by
      rw [vecFieldAct_eq_fderiv _ ((hχ_sm (Rseq m)).differentiable (by simp) x),
        B.driftAt_apply, map_add, map_smul, smul_eq_mul,
        ← vecFieldAct_eq_fderiv B.A₀ ((hχ_sm (Rseq m)).differentiable (by simp) x),
        (hχ_ann (Rseq m) x).1, zero_add, coordPartial_apply,
        ((hχ_sm (Rseq m)).differentiable (by simp) x).lineDeriv_eq_fderiv]
    have hXk0 : ∀ k : κ,
        vecFieldAct (B.X k) (vecFieldAct (B.X k) (χ (Rseq m))) x = 0 := fun k ↦ by
      have hfn : vecFieldAct (B.X k) (χ (Rseq m)) = fun _ ↦ (0 : ℝ) :=
        funext fun y ↦ (hχ_ann (Rseq m) y).2 k
      rw [hfn, vecFieldAct_eq_fderiv _ (differentiableAt_const _), fderiv_const_apply]
      rfl
    rw [B.unscaledGeneratorAt_apply, hdr, coordOrnsteinUhlenbeck_apply,
      coordOrnsteinUhlenbeck_apply]
    simp [hXk0]
  let M_B : ℝ :=
    (|B.τExt 0| + (B.γTilde / 2) * ((B.TMinus : ℝ) + 1 + (B.TPlus : ℝ) + 1)) * C
  have hLχ_bd : ∀ (m : ℕ) (x : ι → ℝ), |B.unscaledGeneratorAt 0 (χ (Rseq m)) x| ≤ M_B :=
    fun m x ↦ by
      rw [hLχ_eq m x]
      have hRm := hR_ge1 m
      have hRp := hR_pos m
      have hm := hχ_der hRp B.iMinus x
      have hp := hχ_der hRp B.iPlus x
      have hCR : C / Rseq m ≤ C := div_le_self hC_nn hRm
      have hCR2 : C / (Rseq m) ^ 2 ≤ C :=
        div_le_self hC_nn (by nlinarith)
      have h1 : |B.τExt 0 * coordPartial B.iPlus (χ (Rseq m)) x| ≤ |B.τExt 0| * C := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hp.1.trans hCR) (abs_nonneg _)
      have h2 : |(B.TMinus : ℝ) *
          coordPartial B.iMinus (coordPartial B.iMinus (χ (Rseq m))) x| ≤ (B.TMinus : ℝ) * C := by
        rw [abs_mul, abs_of_nonneg (NNReal.coe_nonneg _)]
        exact mul_le_mul_of_nonneg_left (hm.2.2.trans hCR2) (NNReal.coe_nonneg _)
      have h3 : |(B.TPlus : ℝ) *
          coordPartial B.iPlus (coordPartial B.iPlus (χ (Rseq m))) x| ≤ (B.TPlus : ℝ) * C := by
        rw [abs_mul, abs_of_nonneg (NNReal.coe_nonneg _)]
        exact mul_le_mul_of_nonneg_left (hp.2.2.trans hCR2) (NNReal.coe_nonneg _)
      have h4 : |(B.TMinus : ℝ) * coordPartial B.iMinus (coordPartial B.iMinus (χ (Rseq m))) x -
          x B.iMinus * coordPartial B.iMinus (χ (Rseq m)) x +
          ((B.TPlus : ℝ) * coordPartial B.iPlus (coordPartial B.iPlus (χ (Rseq m))) x -
            x B.iPlus * coordPartial B.iPlus (χ (Rseq m)) x)| ≤
          ((B.TMinus : ℝ) + 1 + (B.TPlus : ℝ) + 1) * C := by
        have ha := abs_add_le
          ((B.TMinus : ℝ) * coordPartial B.iMinus (coordPartial B.iMinus (χ (Rseq m))) x -
            x B.iMinus * coordPartial B.iMinus (χ (Rseq m)) x)
          ((B.TPlus : ℝ) * coordPartial B.iPlus (coordPartial B.iPlus (χ (Rseq m))) x -
            x B.iPlus * coordPartial B.iPlus (χ (Rseq m)) x)
        have hb := abs_sub
          ((B.TMinus : ℝ) * coordPartial B.iMinus (coordPartial B.iMinus (χ (Rseq m))) x)
          (x B.iMinus * coordPartial B.iMinus (χ (Rseq m)) x)
        have hc := abs_sub
          ((B.TPlus : ℝ) * coordPartial B.iPlus (coordPartial B.iPlus (χ (Rseq m))) x)
          (x B.iPlus * coordPartial B.iPlus (χ (Rseq m)) x)
        linarith [hm.2.1, hp.2.1]
      have h5 : |(B.γTilde / 2) *
          ((B.TMinus : ℝ) * coordPartial B.iMinus (coordPartial B.iMinus (χ (Rseq m))) x -
            x B.iMinus * coordPartial B.iMinus (χ (Rseq m)) x +
          ((B.TPlus : ℝ) * coordPartial B.iPlus (coordPartial B.iPlus (χ (Rseq m))) x -
            x B.iPlus * coordPartial B.iPlus (χ (Rseq m)) x))| ≤
          (B.γTilde / 2) * (((B.TMinus : ℝ) + 1 + (B.TPlus : ℝ) + 1) * C) := by
        rw [abs_mul, abs_of_nonneg (show 0 ≤ B.γTilde / 2 by linarith [B.γTilde_pos])]
        exact mul_le_mul_of_nonneg_left h4 (by linarith [B.γTilde_pos])
      have hadd := abs_add_le (B.τExt 0 * coordPartial B.iPlus (χ (Rseq m)) x)
        ((B.γTilde / 2) *
          ((B.TMinus : ℝ) * coordPartial B.iMinus (coordPartial B.iMinus (χ (Rseq m))) x -
            x B.iMinus * coordPartial B.iMinus (χ (Rseq m)) x +
          ((B.TPlus : ℝ) * coordPartial B.iPlus (coordPartial B.iPlus (χ (Rseq m))) x -
            x B.iPlus * coordPartial B.iPlus (χ (Rseq m)) x)))
      dsimp only [M_B]; linarith
  have hLχ_tend : ∀ x : ι → ℝ,
      Tendsto (fun m : ℕ ↦ B.unscaledGeneratorAt 0 (χ (Rseq m)) x * G x) atTop (𝓝 0) := by
    intro x
    refine tendsto_const_nhds.congr' ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (Real.sqrt (∑ j : ι, (x j) ^ 2))
    filter_upwards [Filter.eventually_ge_atTop N] with m hm
    have hlt : ∑ j : ι, (x j) ^ 2 < (Rseq m) ^ 2 := by
      have hsq : Real.sqrt (∑ j : ι, (x j) ^ 2) < Rseq m := by
        dsimp only [Rseq]
        have : (N : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
        linarith
      have hnn : 0 ≤ ∑ j : ι, (x j) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hsq_nn : 0 ≤ Real.sqrt (∑ j : ι, (x j) ^ 2) := Real.sqrt_nonneg _
      nlinarith [Real.sq_sqrt hnn]
    have hm0 := hχ_d0 (hR_pos m) B.iMinus x hlt
    have hp0 := hχ_d0 (hR_pos m) B.iPlus x hlt
    rw [hLχ_eq m x, hm0.1, hm0.2, hp0.1, hp0.2]
    ring
  have hRHS_tend : Tendsto
      (fun m : ℕ ↦ ∫ x, B.unscaledGeneratorAt 0 (χ (Rseq m)) x * G x
        ∂(volume : Measure (ι → ℝ))) atTop (𝓝 0) := by
    have hdom : Integrable (fun x ↦ M_B * (ρ₁ x + ρ₂ x)) (volume : Measure (ι → ℝ)) :=
      (hρ₁_int.fun_add hρ₂_int).const_mul M_B
    have hMB_nn : 0 ≤ M_B :=
      mul_nonneg
        (add_nonneg (abs_nonneg _)
          (mul_nonneg (by linarith [B.γTilde_pos])
            (by
              have hm := NNReal.coe_nonneg B.TMinus
              have hp := NNReal.coe_nonneg B.TPlus
              linarith)))
        hC_nn
    have h := tendsto_integral_of_dominated_convergence (fun x ↦ M_B * (ρ₁ x + ρ₂ x))
      (fun m ↦ ((B.contDiff_unscaledGeneratorAt 0 (hχ_sm (Rseq m))).continuous.fun_mul
        hG_sm.continuous).aestronglyMeasurable)
      hdom
      (fun m ↦ ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hG_nn x)]
        exact mul_le_mul (hLχ_bd m x) (hG_le x) (hG_nn x) hMB_nn)
      (ae_of_all _ hLχ_tend)
    simpa using h
  have hLHS_tend : Tendsto
      (fun m : ℕ ↦ ∫ x, χ (Rseq m) x * B.unscaledAdjointAt0 G x ∂(volume : Measure (ι → ℝ)))
      atTop (𝓝 0) :=
    hRHS_tend.congr fun m ↦
      (integral_mul_unscaledAdjointAt0_volume B hA₀ hX (hχ_sm (Rseq m))
        (hχ_supp (hR_pos m)) hG_sm).symm
  have hχ_tend : ∀ x : ι → ℝ, Tendsto (fun m : ℕ ↦ χ (Rseq m) x) atTop (𝓝 1) := by
    intro x
    refine tendsto_const_nhds.congr' ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (Real.sqrt (∑ j : ι, (x j) ^ 2))
    filter_upwards [Filter.eventually_ge_atTop N] with m hm
    have hle : ∑ j : ι, (x j) ^ 2 ≤ (Rseq m) ^ 2 := by
      have hsq : Real.sqrt (∑ j : ι, (x j) ^ 2) ≤ Rseq m := by
        dsimp only [Rseq]
        have : (N : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
        linarith
      have hnn : 0 ≤ ∑ j : ι, (x j) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hsq_nn : 0 ≤ Real.sqrt (∑ j : ι, (x j) ^ 2) := Real.sqrt_nonneg _
      nlinarith [Real.sq_sqrt hnn]
    exact (hχ_one (hR_pos m) x hle).symm
  -- Fatou gives ∫⁻ ofReal(L₀* G) = 0, hence L₀* G ≡ 0 by continuity
  have hlin_zero : ∫⁻ x, ENNReal.ofReal (B.unscaledAdjointAt0 G x)
      ∂(volume : Measure (ι → ℝ)) = 0 := by
    have hfat := lintegral_liminf_le (μ := (volume : Measure (ι → ℝ))) (u := atTop)
      (f := fun m x ↦ ENNReal.ofReal (χ (Rseq m) x * B.unscaledAdjointAt0 G x))
      (fun m ↦ ((hχ_sm (Rseq m)).continuous.mul hLG_cont).measurable.ennreal_ofReal)
    have hpt : ∀ x,
        liminf (fun m ↦ ENNReal.ofReal (χ (Rseq m) x * B.unscaledAdjointAt0 G x)) atTop =
          ENNReal.ofReal (B.unscaledAdjointAt0 G x) := fun x ↦
      ((ENNReal.continuous_ofReal.tendsto _).comp
        (by simpa using (hχ_tend x).mul tendsto_const_nhds)).liminf_eq
    simp_rw [hpt] at hfat
    have hlin_eq : ∀ m : ℕ,
        ∫⁻ x, ENNReal.ofReal (χ (Rseq m) x * B.unscaledAdjointAt0 G x)
            ∂(volume : Measure (ι → ℝ)) =
          ENNReal.ofReal (∫ x, χ (Rseq m) x * B.unscaledAdjointAt0 G x
            ∂(volume : Measure (ι → ℝ))) := fun m ↦ by
      have hint_m : Integrable (fun x ↦ χ (Rseq m) x * B.unscaledAdjointAt0 G x)
          (volume : Measure (ι → ℝ)) :=
        ((hχ_sm (Rseq m)).continuous.mul hLG_cont).integrable_of_hasCompactSupport
          (hχ_supp (hR_pos m)).mul_right
      exact (ofReal_integral_eq_lintegral_ofReal hint_m (ae_of_all _ fun x ↦
        mul_nonneg (hχ_bnd (Rseq m) x).1 (hLG_nn x))).symm
    simp_rw [hlin_eq] at hfat
    have hlim : liminf (fun m : ℕ ↦ ENNReal.ofReal
        (∫ x, χ (Rseq m) x * B.unscaledAdjointAt0 G x ∂(volume : Measure (ι → ℝ)))) atTop =
        ENNReal.ofReal 0 :=
      ((ENNReal.continuous_ofReal.tendsto 0).comp hLHS_tend).liminf_eq
    rw [hlim, ENNReal.ofReal_zero] at hfat
    exact le_antisymm hfat bot_le
  have hLG_zero : ∀ x, B.unscaledAdjointAt0 G x = 0 := by
    have hae : ∀ᵐ x ∂(volume : Measure (ι → ℝ)),
        ENNReal.ofReal (B.unscaledAdjointAt0 G x) = 0 :=
      (lintegral_eq_zero_iff hLG_cont.measurable.ennreal_ofReal).mp hlin_zero
    intro x₀
    by_contra hne
    have hpos : 0 < B.unscaledAdjointAt0 G x₀ := lt_of_le_of_ne (hLG_nn x₀) (Ne.symm hne)
    let s : Set (ι → ℝ) := {x | 0 < B.unscaledAdjointAt0 G x}
    have hs_open : IsOpen s := isOpen_lt continuous_const hLG_cont
    have hs_pos : 0 < (volume : Measure (ι → ℝ)) s := hs_open.measure_pos _ ⟨x₀, hpos⟩
    have hs_zero : (volume : Measure (ι → ℝ)) s = 0 := by
      refine measure_mono_null (fun x hx ↦ ?_) hae
      change ENNReal.ofReal (B.unscaledAdjointAt0 G x) ≠ 0
      exact (ENNReal.ofReal_pos.mpr hx).ne'
    exact hs_pos.ne' hs_zero
  -- Extract vanishing of ∂_{iMinus} u, ∂_{iPlus} u, X_k u, and A₀ u
  have hdu_vanish : ∀ x, coordPartial B.iMinus u x = 0 ∧ coordPartial B.iPlus u x = 0 ∧
      ∀ k : κ, vecFieldAct (B.X k) u x = 0 := fun x ↦ by
    have h0 := hLG_zero x
    rw [hLG_eq x] at h0
    have hTm_pos : 0 < (B.TMinus : ℝ) :=
      NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr B.TMinus_ne_zero)
    have hTp_pos : 0 < (B.TPlus : ℝ) :=
      NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr B.TPlus_ne_zero)
    have hρΦ : 0 < ρ₁ x * phiSqrt'' (u x) := mul_pos (hρ₁_pos x) (phiSqrt''_pos (hu_pos x))
    have hS_nn : 0 ≤ ∑ k : κ, ρ₁ x * phiSqrt'' (u x) * (vecFieldAct (B.X k) u x) ^ 2 :=
      Finset.sum_nonneg fun k _ ↦ mul_nonneg hρΦ.le (sq_nonneg _)
    have hm_nn : 0 ≤ (B.TMinus : ℝ) *
        (ρ₁ x * phiSqrt'' (u x) * (coordPartial B.iMinus u x) ^ 2) :=
      mul_nonneg hTm_pos.le (mul_nonneg hρΦ.le (sq_nonneg _))
    have hp_nn : 0 ≤ (B.TPlus : ℝ) *
        (ρ₁ x * phiSqrt'' (u x) * (coordPartial B.iPlus u x) ^ 2) :=
      mul_nonneg hTp_pos.le (mul_nonneg hρΦ.le (sq_nonneg _))
    have hterm1 : (B.γ / 2) *
        ∑ k : κ, ρ₁ x * phiSqrt'' (u x) * (vecFieldAct (B.X k) u x) ^ 2 = 0 := by
      have h1 : 0 ≤ (B.γ / 2) *
          ∑ k : κ, ρ₁ x * phiSqrt'' (u x) * (vecFieldAct (B.X k) u x) ^ 2 :=
        mul_nonneg (by linarith) hS_nn
      have h2 : 0 ≤ (B.γTilde / 2) *
          ((B.TMinus : ℝ) * (ρ₁ x * phiSqrt'' (u x) * (coordPartial B.iMinus u x) ^ 2) +
            (B.TPlus : ℝ) * (ρ₁ x * phiSqrt'' (u x) * (coordPartial B.iPlus u x) ^ 2)) :=
        mul_nonneg (by linarith [B.γTilde_pos]) (add_nonneg hm_nn hp_nn)
      linarith
    have hterm2 : (B.TMinus : ℝ) *
          (ρ₁ x * phiSqrt'' (u x) * (coordPartial B.iMinus u x) ^ 2) +
        (B.TPlus : ℝ) * (ρ₁ x * phiSqrt'' (u x) * (coordPartial B.iPlus u x) ^ 2) = 0 := by
      have h2 : (B.γTilde / 2) *
          ((B.TMinus : ℝ) * (ρ₁ x * phiSqrt'' (u x) * (coordPartial B.iMinus u x) ^ 2) +
            (B.TPlus : ℝ) * (ρ₁ x * phiSqrt'' (u x) * (coordPartial B.iPlus u x) ^ 2)) = 0 := by
        linarith
      exact (mul_eq_zero.mp h2).resolve_left (by linarith [B.γTilde_pos])
    have hm0 : coordPartial B.iMinus u x = 0 := by
      have hsq0 : (B.TMinus : ℝ) *
          (ρ₁ x * phiSqrt'' (u x) * (coordPartial B.iMinus u x) ^ 2) = 0 := by linarith
      have h1 := (mul_eq_zero.mp hsq0).resolve_left hTm_pos.ne'
      have h2 := (mul_eq_zero.mp h1).resolve_left hρΦ.ne'
      exact sq_eq_zero_iff.mp h2
    have hp0 : coordPartial B.iPlus u x = 0 := by
      have hsq0 : (B.TPlus : ℝ) *
          (ρ₁ x * phiSqrt'' (u x) * (coordPartial B.iPlus u x) ^ 2) = 0 := by linarith
      have h1 := (mul_eq_zero.mp hsq0).resolve_left hTp_pos.ne'
      have h2 := (mul_eq_zero.mp h1).resolve_left hρΦ.ne'
      exact sq_eq_zero_iff.mp h2
    have hXk0 : ∀ k : κ, vecFieldAct (B.X k) u x = 0 := fun k ↦ by
      have hS0 : ∑ j : κ, ρ₁ x * phiSqrt'' (u x) * (vecFieldAct (B.X j) u x) ^ 2 = 0 :=
        (mul_eq_zero.mp hterm1).resolve_left (by linarith)
      have hk0 : ρ₁ x * phiSqrt'' (u x) * (vecFieldAct (B.X k) u x) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
          mul_nonneg hρΦ.le (sq_nonneg _)).mp hS0 k (Finset.mem_univ k)
      exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hk0).resolve_left hρΦ.ne')
    exact ⟨hm0, hp0, hXk0⟩
  have hA₀_u : ∀ x, vecFieldAct B.A₀ u x = 0 := fun x ↦ by
    have hρ₂_eq : ρ₂ = fun y ↦ ρ₁ y * u y := funext fun y ↦ by
      dsimp only [u]; exact (mul_div_cancel₀ (ρ₂ y) (hρ₁_pos y).ne').symm
    have hmul_const : ∀ (M : (ι → ℝ) → (ι → ℝ)), (∀ y, vecFieldAct M u y = 0) →
        vecFieldAct M ρ₂ = fun y ↦ vecFieldAct M ρ₁ y * u y := fun M hMu ↦ funext fun y ↦ by
      rw [hρ₂_eq, vecFieldAct_mul M (hρ₁_sm.differentiable (by simp) y)
        (hu_sm.differentiable (by simp) y), hMu y, mul_zero, add_zero]
    have hmul_const2 : ∀ {M : (ι → ℝ) → (ι → ℝ)}, ContDiff ℝ ∞ M → (∀ y, vecFieldAct M u y = 0) →
        ∀ y, vecFieldAct M (vecFieldAct M ρ₂) y = vecFieldAct M (vecFieldAct M ρ₁) y * u y :=
      fun {M} hM hMu y ↦ by
        rw [hmul_const M hMu, vecFieldAct_mul M
          ((contDiff_vecFieldAct hM hρ₁_sm).differentiable (by simp) y)
          (hu_sm.differentiable (by simp) y), hMu y, mul_zero, add_zero]
    have hm1 : coordPartial B.iMinus ρ₂ x = coordPartial B.iMinus ρ₁ x * u x :=
      congrFun (hmul_const (fun _ ↦ Pi.single B.iMinus 1) fun y ↦ (hdu_vanish y).1) x
    have hp1 : coordPartial B.iPlus ρ₂ x = coordPartial B.iPlus ρ₁ x * u x :=
      congrFun (hmul_const (fun _ ↦ Pi.single B.iPlus 1) fun y ↦ (hdu_vanish y).2.1) x
    have hm2 : coordPartial B.iMinus (coordPartial B.iMinus ρ₂) x =
        coordPartial B.iMinus (coordPartial B.iMinus ρ₁) x * u x :=
      hmul_const2 (M := fun _ ↦ Pi.single B.iMinus 1) contDiff_const (fun y ↦ (hdu_vanish y).1) x
    have hp2 : coordPartial B.iPlus (coordPartial B.iPlus ρ₂) x =
        coordPartial B.iPlus (coordPartial B.iPlus ρ₁) x * u x :=
      hmul_const2 (M := fun _ ↦ Pi.single B.iPlus 1) contDiff_const (fun y ↦ (hdu_vanish y).2.1) x
    have hXk2 : ∀ k : κ, vecFieldAct (B.X k) (vecFieldAct (B.X k) ρ₂) x =
        vecFieldAct (B.X k) (vecFieldAct (B.X k) ρ₁) x * u x := fun k ↦
      hmul_const2 (B.contDiff_X k) (fun y ↦ (hdu_vanish y).2.2 k) x
    have hdr_u : vecFieldAct (B.driftAt 0) u x = vecFieldAct B.A₀ u x := by
      rw [vecFieldAct_eq_fderiv _ (hu_sm.differentiable (by simp) x), B.driftAt_apply, map_add,
        map_smul, smul_eq_mul, ← vecFieldAct_eq_fderiv B.A₀ (hu_sm.differentiable (by simp) x),
        ← (hu_sm.differentiable (by simp) x).lineDeriv_eq_fderiv, ← coordPartial_apply,
        (hdu_vanish x).2.1, mul_zero, add_zero]
    have hdr2 : vecFieldAct (B.driftAt 0) ρ₂ x =
        vecFieldAct (B.driftAt 0) ρ₁ x * u x + ρ₁ x * vecFieldAct B.A₀ u x := by
      rw [hρ₂_eq, vecFieldAct_mul _ (hρ₁_sm.differentiable (by simp) x)
        (hu_sm.differentiable (by simp) x), hdr_u]
    have hdiff : B.unscaledAdjointAt0 ρ₂ x - u x * B.unscaledAdjointAt0 ρ₁ x = 0 := by
      rw [hpde₂ x, hpde₁ x]; ring
    rw [B.unscaledAdjointAt0_apply, B.unscaledAdjointAt0_apply, hdr2, hm1, hp1, hm2, hp2] at hdiff
    simp_rw [hXk2] at hdiff
    rw [← Finset.sum_mul, show ρ₂ x = ρ₁ x * u x from congrFun hρ₂_eq x] at hdiff
    have hprod : ρ₁ x * vecFieldAct B.A₀ u x = 0 := by linarith
    exact (mul_eq_zero.mp hprod).resolve_left (hρ₁_pos x).ne'
  -- Apply Hörmander controllability to U = {v | ∀ x, fderiv ℝ u x v = 0}
  let U : Submodule ℝ (ι → ℝ) :=
    { carrier := {v : ι → ℝ | ∀ x, fderiv ℝ u x v = 0}
      zero_mem' := fun x ↦ by simp
      add_mem' := fun {v₁ v₂} h₁ h₂ x ↦ by rw [map_add, h₁ x, h₂ x, add_zero]
      smul_mem' := fun c v hv x ↦ by rw [map_smul, hv x, smul_zero] }
  have hm_mem : Pi.single B.iMinus (1 : ℝ) ∈ U := fun x ↦ by
    rw [← (hu_sm.differentiable (by simp) x).lineDeriv_eq_fderiv, ← coordPartial_apply]
    exact (hdu_vanish x).1
  have hp_mem : Pi.single B.iPlus (1 : ℝ) ∈ U := fun x ↦ by
    rw [← (hu_sm.differentiable (by simp) x).lineDeriv_eq_fderiv, ← coordPartial_apply]
    exact (hdu_vanish x).2.1
  have hA₀_mem : ∀ v ∈ U, B.A₀ v ∈ U := fun v hv ↦
    fderiv_apply_linear_eq_zero_of_vecFieldAct_eq_zero hu_sm hA₀ hA₀_u hv
  have hX_mem : ∀ k : κ, ∀ v ∈ U, Real.sqrt B.γ • B.X k v ∈ U := fun k v hv ↦
    U.smul_mem (Real.sqrt B.γ)
      (fderiv_apply_linear_eq_zero_of_vecFieldAct_eq_zero hu_sm (hX k)
        (fun x ↦ (hdu_vanish x).2.2 k) hv)
  have hU_top : U = ⊤ := B.controllable_subspace_eq_top hA₀ hX U hm_mem hp_mem hA₀_mem hX_mem
  have hfd_zero : ∀ x, fderiv ℝ u x = 0 := fun x ↦ by
    ext v
    have hv : v ∈ U := hU_top ▸ Submodule.mem_top
    exact hv x
  have hu_const : ∀ x, u x = u 0 := fun x ↦
    is_const_of_fderiv_eq_zero (hu_sm.differentiable (by simp)) hfd_zero x 0
  have hρ₂_scale : ∀ x, ρ₂ x = u 0 * ρ₁ x := fun x ↦ by
    have hx := hu_const x
    dsimp only [u] at hx
    have hne := (hρ₁_pos x).ne'
    calc ρ₂ x = (ρ₂ x / ρ₁ x) * ρ₁ x := (div_mul_cancel₀ (ρ₂ x) hne).symm
      _ = u 0 * ρ₁ x := by rw [hx]
  have hu0_one : u 0 = 1 := by
    have h1 : ∫ x, ρ₂ x ∂(volume : Measure (ι → ℝ)) =
        u 0 * ∫ x, ρ₁ x ∂(volume : Measure (ι → ℝ)) := by
      rw [show ρ₂ = fun x ↦ u 0 * ρ₁ x from funext hρ₂_scale, integral_const_mul]
    rw [hρ₂_one, hρ₁_one, mul_one] at h1
    exact h1.symm
  have hρ_eq : ρ₁ = ρ₂ := funext fun x ↦ by rw [hρ₂_scale x, hu0_one, one_mul]
  rw [hν₁_eq, hν₂_eq, hρ_eq]

end ConvexEntropyUniqueness

section MainAssembly

/-- Complete proof under standard Lean axioms of existence and uniqueness of the smooth stationary
NESS for every
parabolic-hypoelliptic linear-bulk `BoundaryLangevinDiffusion`. -/
theorem BoundaryLangevinDiffusion.exists_unique_stationaryNESS_proof
    {ι : Type u} {κ : Type v} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (B : BoundaryLangevinDiffusion ι κ) [B.IsHypoelliptic]
    (hA₀ : IsLinearMap ℝ B.A₀) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k)) :
    ∃ (μ_ss : Measure (ι → ℝ)) (f_ss : (ι → ℝ) → ℝ),
      IsStationaryLangevinNESS B μ_ss f_ss ∧
      ∀ ν : Measure (ι → ℝ), IsGeneratorStationaryMeasure B ν → ν = μ_ss := by
  rcases eq_or_lt_of_le B.γ_nonneg with hγ0 | hγpos
  · open PaperLib.ProbabilityTheory in
    exact BoundaryLangevinDiffusion.exists_unique_stationaryNESS_of_gamma_eq_zero
      B hA₀ hX hγ0.symm
  · obtain ⟨μ_ss, hstat, hpoly⟩ := B.exists_isGeneratorStationaryMeasure hA₀ hX
    obtain ⟨ρ, hρ_sm, hρ_nn, _, hρ_one, hμ_dens, hpde⟩ :=
      B.exists_ness_sm_density_of_isGeneratorStationaryMeasur hA₀ hX hstat
    have hρ_pos : ∀ x, 0 < ρ x :=
      PaperLib.ProbabilityTheory.BoundaryLangevinDiffusion.pos_of_unscaledAdjointAt0_eq_zero
        B hA₀ hX hρ_sm hρ_nn hρ_one hpde
    have hness := (B.isStationaryLangevinNESS_of_smooth_pos_density hγpos hA₀ hX hstat
      (fun hcont hpg ↦ hpoly hcont hpg) hρ_sm hρ_pos hμ_dens).1
    exact ⟨μ_ss, fun x ↦ ρ x / gaussianRefDensity ι B.TPlus x, hness, fun ν hν ↦
      unique_isGeneratorStationaryMeasure_of_gamma_pos B hγpos hA₀ hX hν hstat⟩

end MainAssembly

end ProbabilityTheory
