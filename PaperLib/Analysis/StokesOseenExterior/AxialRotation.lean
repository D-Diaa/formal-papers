/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.StokesOseenExterior.OseenWeak

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving

/-!
# Axial Rotation Semigroup on $H_0^1(B_R)$, Weak-Laplacian Orthogonality, and Divergence

This module develops the one-parameter axial rotation group around $e_1$ on $B_R = B(0, R) \subset
\mathbb{R}^3$ and its action on $H_0^1(B_R)$ and $H_0^1(B_R)^3$ without requiring $H^2$ regularity
of rotated fields:

* `TauCeti.PDE.rotE1₁`: axial linear isometry $R_t \in \mathrm{SO}(3)$ fixing $e_1$, with
  $\frac{d}{dt} R_t x = e_1 \times R_t x$, and orthogonality $\langle \nabla \chi, e_1 \times x
  \rangle = 0$ for radial smooth functions (`inner_gradient_crossE1_eq_zero_of_radial`).
* `TauCeti.PDE.rotScalar`, `TauCeti.PDE.rotScalarDerivL`: scalar pullback $u \mapsto u \circ R_t$
  on $W^{1,2}(B_R)$, the uniform Lipschitz bound $\|u \circ R_t - u\|_{L^2(B_R)} \le |t| R
  \|\nabla u\|_{L^2(B_R)}$ on $H_0^1(B_R)$, and $L^2(B_R)$ convergence of difference quotients
  $t^{-1}(u \circ R_t - u) \to (e_1 \times x) \cdot \nabla u$.
* `TauCeti.PDE.rotVec`, `TauCeti.PDE.rotVecDriftL`: vector equivariant rotation
  $(S_t w)(x) = R_{-t} w(R_t x)$ with exact Dirichlet energy invariance, divergence equivariance
  $\mathrm{div}(S_t w) = (\mathrm{div}\, w) \circ R_t$, exact rotational orthogonality against any
  weak Laplacian on $B_R$ (`sum_inner_weakLaplacian_rotVecDrift_eq_zero`), and the exact pressure
  commutator identity (`sum_inner_rotVecDrift_grad_eq_inner_div`).
-/

namespace TauCeti.PDE

open Bornology Filter _root_.MeasureTheory Metric Set TopologicalSpace
open PaperLib.Analysis.StokesOseenExterior
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal Topology

public section AxialRotationGroup

/-! ### Section 1: Axial Rotation Linear Isometry `rotE1₁` -/

private noncomputable def rotE1Linear (t : ℝ) : Euclid3 →ₗ[ℝ] Euclid3 where
  toFun x := WithLp.toLp 2 fun j : Fin 3 ↦
    match j with
    | 0 => x 0
    | 1 => Real.cos t * x 1 - Real.sin t * x 2
    | 2 => Real.sin t * x 1 + Real.cos t * x 2
  map_add' x y := by
    ext j; fin_cases j <;> simp <;> ring
  map_smul' c x := by
    ext j; fin_cases j <;> simp <;> ring

private lemma rotE1Linear_comp (s t : ℝ) (x : Euclid3) :
    rotE1Linear s (rotE1Linear t x) = rotE1Linear (s + t) x := by
  ext j
  fin_cases j
  · simp [rotE1Linear]
  · simp only [rotE1Linear, LinearMap.coe_mk, AddHom.coe_mk, Real.cos_add, Real.sin_add]
    ring
  · simp only [rotE1Linear, LinearMap.coe_mk, AddHom.coe_mk, Real.cos_add, Real.sin_add]
    ring

private lemma rotE1Linear_zero (x : Euclid3) : rotE1Linear 0 x = x := by
  ext j; fin_cases j <;> simp [rotE1Linear]

private lemma norm_rotE1Linear (t : ℝ) (x : Euclid3) : ‖rotE1Linear t x‖ = ‖x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [rotE1Linear, LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs, sq_abs]
  have hcs : Real.cos t ^ 2 + Real.sin t ^ 2 = 1 := Real.cos_sq_add_sin_sq t
  linear_combination ((x 1) ^ 2 + (x 2) ^ 2) * hcs

/-- Axial rotation $R_t \in \mathrm{SO}(3)$ around the $e_1$-axis by angle $t \in \mathbb{R}$. -/
noncomputable def rotE1₁ (t : ℝ) : Euclid3 ≃ₗᵢ[ℝ] Euclid3 where
  toLinearEquiv := LinearEquiv.ofLinearMap (rotE1Linear t) (rotE1Linear (-t))
    (LinearMap.ext fun x ↦ by
      simp only [LinearMap.comp_apply, LinearMap.id_apply, rotE1Linear_comp, add_neg_cancel,
        rotE1Linear_zero])
    (LinearMap.ext fun x ↦ by
      simp only [LinearMap.comp_apply, LinearMap.id_apply, rotE1Linear_comp, neg_add_cancel,
        rotE1Linear_zero])
  norm_map' := norm_rotE1Linear t

/-- Zeroth coordinate of `rotE1₁ t x`. -/
@[simp] lemma rotE1_apply_zero (t : ℝ) (x : Euclid3) : rotE1₁ t x 0 = x 0 := by rfl

/-- First coordinate of `rotE1₁ t x`. -/
@[simp] lemma rotE1_apply_one (t : ℝ) (x : Euclid3) :
    rotE1₁ t x 1 = Real.cos t * x 1 - Real.sin t * x 2 := by rfl

/-- Second coordinate of `rotE1₁ t x`. -/
@[simp] lemma rotE1_apply_two (t : ℝ) (x : Euclid3) :
    rotE1₁ t x 2 = Real.sin t * x 1 + Real.cos t * x 2 := by rfl

/-- Inverse of `rotE1₁ t` is `rotE1₁ (-t)`. -/
@[simp] lemma rotE1_symm_apply (t : ℝ) (x : Euclid3) : (rotE1₁ t).symm x = rotE1₁ (-t) x := by rfl

/-- Rotation by angle `0` is the identity. -/
@[simp] lemma rotE1_zero_apply (x : Euclid3) : rotE1₁ 0 x = x := rotE1Linear_zero x

/-- Every centered open ball $B(0, R)$ is invariant under `rotE1₁ t`. -/
theorem ball_zero_eq_preimage_rotE1 (R t : ℝ) :
    ball (0 : Euclid3) R = rotE1₁ t ⁻¹' ball (0 : Euclid3) R := by
  ext x
  simp only [mem_preimage, mem_ball_zero_iff, (rotE1₁ t).norm_map]

private lemma continuous_rotE1_prod : Continuous (fun p : Euclid3 × ℝ ↦ rotE1₁ p.2 p.1) :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp (continuous_pi fun j ↦ by
    fin_cases j
    · exact (PiLp.continuous_apply 2 _ 0).comp continuous_fst
    · exact ((Real.continuous_cos.comp continuous_snd).mul
        ((PiLp.continuous_apply 2 _ 1).comp continuous_fst)).sub
        ((Real.continuous_sin.comp continuous_snd).mul
          ((PiLp.continuous_apply 2 _ 2).comp continuous_fst))
    · exact ((Real.continuous_sin.comp continuous_snd).mul
        ((PiLp.continuous_apply 2 _ 1).comp continuous_fst)).add
        ((Real.continuous_cos.comp continuous_snd).mul
          ((PiLp.continuous_apply 2 _ 2).comp continuous_fst)))

private lemma continuous_rotE1_snd (x : Euclid3) : Continuous (fun s : ℝ ↦ rotE1₁ s x) :=
  continuous_rotE1_prod.comp (continuous_const.prodMk continuous_id)

private lemma gradient_ofTestFunctionₗ_ae {Ω : Opens Euclid3} (φ : 𝓓(Ω, ℝ)) :
    (W1p.gradient (W1p.ofTestFunctionₗ volume Ω 2 φ) : Euclid3 → Euclid3) =ᵐ[volume.restrict Ω]
      ∇ (φ : Euclid3 → ℝ) := by
  rw [W1p.gradient_ofTestFunctionₗ]
  exact gradientTestFunctionLp_apply_ae 2 φ

/-- Time derivative $\frac{d}{ds} (R_s x) = e_1 \times R_s x$ at every $t \in \mathbb{R}$. -/
theorem hasDerivAt_rotE1₁ (x : Euclid3) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ rotE1₁ s x) (crossE1Euclid3 (rotE1₁ t x)) t := by
  let e := EuclideanSpace.equiv (Fin 3) ℝ
  have hpi : HasDerivAt (fun s : ℝ ↦ fun j : Fin 3 ↦ rotE1₁ s x j)
      (fun j : Fin 3 ↦ crossE1Euclid3 (rotE1₁ t x) j) t := by
    refine hasDerivAt_pi.mpr fun j ↦ ?_
    fin_cases j
    · change HasDerivAt (fun s : ℝ ↦ rotE1₁ s x 0) (crossE1Euclid3 (rotE1₁ t x) 0) t
      simp_rw [rotE1_apply_zero, crossE1Euclid3_zero]
      exact hasDerivAt_const t (x 0)
    · change HasDerivAt (fun s : ℝ ↦ rotE1₁ s x 1) (crossE1Euclid3 (rotE1₁ t x) 1) t
      have h1 := ((Real.hasDerivAt_cos t).mul_const (x 1)).sub
        ((Real.hasDerivAt_sin t).mul_const (x 2))
      have heq : -Real.sin t * x 1 - Real.cos t * x 2 = crossE1Euclid3 (rotE1₁ t x) 1 := by
        simp only [crossE1Euclid3_one, rotE1_apply_two]; ring
      simp_rw [rotE1_apply_one, ← heq]
      exact h1
    · change HasDerivAt (fun s : ℝ ↦ rotE1₁ s x 2) (crossE1Euclid3 (rotE1₁ t x) 2) t
      have h2 := ((Real.hasDerivAt_sin t).mul_const (x 1)).add
        ((Real.hasDerivAt_cos t).mul_const (x 2))
      have heq : Real.cos t * x 1 + -Real.sin t * x 2 = crossE1Euclid3 (rotE1₁ t x) 2 := by
        simp only [crossE1Euclid3_two, rotE1_apply_one]; ring
      simp_rw [rotE1_apply_two, ← heq]
      exact h2
  have hcomp := (e.symm.toContinuousLinearMap.hasFDerivAt).comp_hasDerivAt t hpi
  simpa [e, Function.comp_def] using hcomp

/-- Every differentiable radial scalar function satisfies $\langle \nabla \chi(x), e_1 \times x
\rangle = 0$ pointwise. -/
theorem inner_gradient_crossE1_eq_zero_of_radial {χ : Euclid3 → ℝ}
    (hχ : Differentiable ℝ χ) (hrad : ∀ x y : Euclid3, ‖x‖ = ‖y‖ → χ x = χ y) (x : Euclid3) :
    ⟪∇ χ x, crossE1Euclid3 x⟫_ℝ = 0 := by
  have hd1 : HasDerivAt (fun s : ℝ ↦ χ (rotE1₁ s x)) ⟪∇ χ x, crossE1Euclid3 x⟫_ℝ 0 := by
    have hc := ((hχ (rotE1₁ 0 x)).hasFDerivAt).comp_hasDerivAt 0 (hasDerivAt_rotE1₁ x 0)
    simpa only [Function.comp_def, rotE1_zero_apply, ← inner_gradient_left] using hc
  have hconst : (fun s : ℝ ↦ χ (rotE1₁ s x)) = fun _ ↦ χ x :=
    funext fun s ↦ hrad (rotE1₁ s x) x ((rotE1₁ s).norm_map x)
  have hd2 : HasDerivAt (fun s : ℝ ↦ χ (rotE1₁ s x)) 0 0 := by
    rw [hconst]; exact hasDerivAt_const 0 (χ x)
  exact hd1.unique hd2

/-! ### Section 2: Scalar Rotation Action and $L^2(B_R)$ Generator on $H_0^1(B_R)$ -/

/-- Scalar axial-rotation pullback $u \mapsto u \circ R_t$ on $W^{1,2}(B_R)$. -/
noncomputable def rotScalar (R t : ℝ) :
    W1p volume ⟨ball (0 : Euclid3) R, isOpen_ball⟩ 2 →L[ℝ]
      W1p volume ⟨ball (0 : Euclid3) R, isOpen_ball⟩ 2 :=
  W1p.compAffineIsometryEquivL (rotE1₁ t).toAffineIsometryEquiv (ball_zero_eq_preimage_rotE1 R t)

/-- Scalar rotational derivative operator $(e_1 \times x) \cdot \nabla u \in L^2(B_R)$ for
$u \in W^{1,2}(B_R)$. -/
noncomputable def rotScalarDerivL {R : ℝ} (u : W1p volume ⟨ball (0 : Euclid3) R, isOpen_ball⟩ 2) :
    Lp ℝ 2 (volume.restrict (ball (0 : Euclid3) R)) :=
  ∑ k : Fin 3,
    mulCrossE1L (D := ⟨ball (0 : Euclid3) R, isOpen_ball⟩) isBounded_ball k
      (w1pPartialDerivL (Ω := ⟨ball (0 : Euclid3) R, isOpen_ball⟩) k u)

/-- Pointwise a.e. representation of `rotScalarDerivL u` as $\langle e_1 \times x, \nabla u(x)
\rangle$. -/
theorem rotScalarDerivL_apply_ae {R : ℝ} (u : W1p volume ⟨ball (0 : Euclid3) R, isOpen_ball⟩ 2) :
    (rotScalarDerivL u : Euclid3 → ℝ) =ᵐ[volume.restrict (ball (0 : Euclid3) R)]
      fun x ↦ ⟪crossE1Euclid3 x, W1p.gradient u x⟫_ℝ := by
  let B : Opens Euclid3 := ⟨ball (0 : Euclid3) R, isOpen_ball⟩
  filter_upwards [
    Lp.coeFn_fun_finsetSum Finset.univ
      (fun k : Fin 3 ↦ mulCrossE1L (D := B) isBounded_ball k (w1pPartialDerivL (Ω := B) k u)),
    ae_all_iff.mpr fun k : Fin 3 ↦
      mulCrossE1L_apply_ae (D := B) isBounded_ball k (w1pPartialDerivL (Ω := B) k u),
    ae_all_iff.mpr fun k : Fin 3 ↦ w1pPartialDerivL_apply_ae (Ω := B) k u] with x hsum hmul hpd
  dsimp only [rotScalarDerivL]
  rw [hsum, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hmul k, hpd k]
  simp only [star_trivial, EuclideanSpace.inner_single_right, one_mul, conj_trivial, mul_comm]

/-- $L^2(B_R)$ norm bound $\|(e_1 \times x) \cdot \nabla u\|_{L^2(B_R)} \le R \|\nabla u\|$. -/
theorem norm_rotScalarDerivL_le {R : ℝ} (hR : 0 ≤ R)
    (u : W1p volume ⟨ball (0 : Euclid3) R, isOpen_ball⟩ 2) :
    ‖rotScalarDerivL u‖ ≤ R * ‖W1p.gradient u‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  have hle : eLpNorm (rotScalarDerivL u : Euclid3 → ℝ) 2 (volume.restrict (ball (0 : Euclid3) R)) ≤
      ENNReal.ofReal R * eLpNorm (W1p.gradient u : Euclid3 → Euclid3) 2
        (volume.restrict (ball (0 : Euclid3) R)) := by
    calc eLpNorm (rotScalarDerivL u : Euclid3 → ℝ) 2 (volume.restrict (ball (0 : Euclid3) R))
        ≤ eLpNorm (R • (W1p.gradient u : Euclid3 → Euclid3)) 2
            (volume.restrict (ball (0 : Euclid3) R)) := by
          refine eLpNorm_mono_ae (Lp.aestronglyMeasurable (rotScalarDerivL u)) ?_
          filter_upwards [rotScalarDerivL_apply_ae u,
            ae_restrict_mem isOpen_ball.measurableSet] with x hx hxB
          rw [hx, Real.norm_eq_abs, Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg hR]
          have hxr : ‖crossE1Euclid3 x‖ ≤ R :=
            (norm_crossE1Euclid3_le x).trans (mem_ball_zero_iff.mp hxB).le
          exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hxr (norm_nonneg _))
      _ = ENNReal.ofReal R *
            eLpNorm (W1p.gradient u : Euclid3 → Euclid3) 2
              (volume.restrict (ball (0 : Euclid3) R)) := by
          rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal hR]
  have hne : ENNReal.ofReal R *
      eLpNorm (W1p.gradient u : Euclid3 → Euclid3) 2 (volume.restrict (ball (0 : Euclid3) R)) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.memLp (W1p.gradient u)).eLpNorm_ne_top
  have hreal := ENNReal.toReal_mono hne hle
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hR] at hreal

private lemma rotScalarDerivL_sub {R : ℝ}
    (u v : W1p volume ⟨ball (0 : Euclid3) R, isOpen_ball⟩ 2) :
    rotScalarDerivL (u - v) = rotScalarDerivL u - rotScalarDerivL v := by
  simp only [rotScalarDerivL, map_sub, Finset.sum_sub_distrib]

private lemma integral_sq_Ioc_le {a b : ℝ} (hab : a < b) {h : ℝ → ℝ} (hh : Continuous h) :
    (∫ s in Ioc a b, h s) ^ 2 ≤ (b - a) * ∫ s in Ioc a b, (h s) ^ 2 := by
  let μ := volume.restrict (Ioc a b)
  have hfin : IsFiniteMeasure μ := ⟨by simp [μ, Real.volume_Ioc]⟩
  have hc1 : IntegrableOn h (Ioc a b) volume := hh.integrableOn_Ioc
  have hc2 : IntegrableOn (fun s ↦ (h s) ^ 2) (Ioc a b) volume := (hh.pow 2).integrableOn_Ioc
  set I1 : ℝ := ∫ s in Ioc a b, h s
  set I2 : ℝ := ∫ s in Ioc a b, (h s) ^ 2
  set c : ℝ := I1 / (b - a)
  have hvol : volume.real (Ioc a b) = b - a := by
    rw [Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le)]
  have hnn : 0 ≤ ∫ s in Ioc a b, (h s - c) ^ 2 :=
    setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ sq_nonneg _
  have hexp : ∫ s in Ioc a b, (h s - c) ^ 2 = I2 - 2 * c * I1 + c ^ 2 * (b - a) := by
    have hpt : (fun s ↦ (h s - c) ^ 2) = fun s ↦ ((h s) ^ 2 - (2 * c) * h s) + c ^ 2 :=
      funext fun s ↦ by ring
    have h12 : IntegrableOn (fun s ↦ (h s) ^ 2 - (2 * c) * h s) (Ioc a b) volume :=
      hc2.sub (hc1.const_mul (2 * c))
    rw [hpt, integral_add h12 (integrable_const (c ^ 2)),
      integral_sub hc2 (hc1.const_mul (2 * c)), integral_const_mul, setIntegral_const, smul_eq_mul,
      hvol]
    ring
  rw [hexp] at hnn
  have hden : 0 < b - a := sub_pos.mpr hab
  have hmul : 0 ≤ (b - a) * (I2 - 2 * c * I1 + c ^ 2 * (b - a)) :=
    mul_nonneg hden.le hnn
  have hsimp : (b - a) * (I2 - 2 * c * I1 + c ^ 2 * (b - a)) = (b - a) * I2 - I1 ^ 2 := by
    dsimp only [c]; field_simp [hden.ne']; ring
  linarith

private lemma abs_testFunc_rot_sub_le {R : ℝ}
    (φ : 𝓓(⟨ball (0 : Euclid3) R, isOpen_ball⟩, ℝ)) (t : ℝ) {x : Euclid3}
    (hx : x ∈ ball (0 : Euclid3) R) :
    |φ (rotE1₁ t x) - φ x| ≤
      R * ∫ s in Ioc (min 0 t) (max 0 t), ‖∇ (φ : Euclid3 → ℝ) (rotE1₁ s x)‖ := by
  have hd : ∀ s ∈ uIcc (0 : ℝ) t,
      HasDerivAt (fun r : ℝ ↦ (φ : Euclid3 → ℝ) (rotE1₁ r x))
        ⟪∇ (φ : Euclid3 → ℝ) (rotE1₁ s x), crossE1Euclid3 (rotE1₁ s x)⟫_ℝ s := fun s _ ↦ by
    have hc := ((φ.contDiff.differentiable (by simp) (rotE1₁ s x)).hasFDerivAt).comp_hasDerivAt s
      (hasDerivAt_rotE1₁ x s)
    simpa only [Function.comp_def, ← inner_gradient_left] using hc
  have hcont_g : Continuous (fun s : ℝ ↦ ∇ (φ : Euclid3 → ℝ) (rotE1₁ s x)) :=
    (ContDiff.continuous_gradient φ.contDiff (by simp)).comp (continuous_rotE1_snd x)
  have hcont_c : Continuous (fun s : ℝ ↦ crossE1Euclid3 (rotE1₁ s x)) :=
    continuous_crossE1Euclid3.comp (continuous_rotE1_snd x)
  have hcont : Continuous (fun s : ℝ ↦
      ⟪∇ (φ : Euclid3 → ℝ) (rotE1₁ s x), crossE1Euclid3 (rotE1₁ s x)⟫_ℝ) := hcont_g.inner hcont_c
  have hftc : (φ : Euclid3 → ℝ) (rotE1₁ t x) - (φ : Euclid3 → ℝ) x =
      ∫ s in (0 : ℝ)..t, ⟪∇ (φ : Euclid3 → ℝ) (rotE1₁ s x), crossE1Euclid3 (rotE1₁ s x)⟫_ℝ := by
    simpa only [rotE1_zero_apply] using
      (intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable 0 t)).symm
  rw [hftc, ← Real.norm_eq_abs]
  have habs_int : ‖∫ s in (0 : ℝ)..t,
      ⟪∇ (φ : Euclid3 → ℝ) (rotE1₁ s x), crossE1Euclid3 (rotE1₁ s x)⟫_ℝ‖ ≤
      ∫ s in Ioc (min 0 t) (max 0 t),
        ‖⟪∇ (φ : Euclid3 → ℝ) (rotE1₁ s x), crossE1Euclid3 (rotE1₁ s x)⟫_ℝ‖ := by
    rcases le_total 0 t with ht | ht
    · rw [intervalIntegral.integral_of_le ht, min_eq_left ht, max_eq_right ht]
      exact norm_integral_le_integral_norm _
    · rw [intervalIntegral.integral_of_ge ht, norm_neg, min_eq_right ht, max_eq_left ht]
      exact norm_integral_le_integral_norm _
  refine habs_int.trans ?_
  rw [← integral_const_mul]
  refine setIntegral_mono_on (hcont.norm.integrableOn_Ioc)
    ((hcont_g.norm.const_mul R).integrableOn_Ioc) measurableSet_Ioc fun s _ ↦ ?_
  rw [Real.norm_eq_abs]
  have hcr : ‖crossE1Euclid3 (rotE1₁ s x)‖ ≤ R := by
    calc ‖crossE1Euclid3 (rotE1₁ s x)‖ ≤ ‖rotE1₁ s x‖ := norm_crossE1Euclid3_le _
      _ = ‖x‖ := (rotE1₁ s).norm_map x
      _ ≤ R := (mem_ball_zero_iff.mp hx).le
  calc |⟪∇ (φ : Euclid3 → ℝ) (rotE1₁ s x), crossE1Euclid3 (rotE1₁ s x)⟫_ℝ|
      ≤ ‖∇ (φ : Euclid3 → ℝ) (rotE1₁ s x)‖ * ‖crossE1Euclid3 (rotE1₁ s x)‖ :=
        abs_real_inner_le_norm _ _
    _ ≤ ‖∇ (φ : Euclid3 → ℝ) (rotE1₁ s x)‖ * R :=
        mul_le_mul_of_nonneg_left hcr (norm_nonneg _)
    _ = R * ‖∇ (φ : Euclid3 → ℝ) (rotE1₁ s x)‖ := mul_comm _ _

private lemma measurePreserving_rotE1_ball (R t : ℝ) :
    MeasurePreserving (rotE1₁ t) (volume.restrict (ball (0 : Euclid3) R))
      (volume.restrict (ball (0 : Euclid3) R)) := by
  have h1 := (rotE1₁ t).measurePreserving.restrict_preimage (s := ball (0 : Euclid3) R)
    isOpen_ball.measurableSet
  simpa only [← ball_zero_eq_preimage_rotE1 R t] using h1

private lemma integral_testFunc_rot_sub_sq_le {R : ℝ} (t : ℝ) (ht : t ≠ 0)
    (φ : 𝓓(⟨ball (0 : Euclid3) R, isOpen_ball⟩, ℝ))
    (hint_lhs : Integrable (fun x ↦ |(φ : Euclid3 → ℝ) (rotE1₁ t x) - (φ : Euclid3 → ℝ) x| ^ 2)
      (volume.restrict (ball (0 : Euclid3) R))) :
    ∫ x in ball (0 : Euclid3) R, |(φ : Euclid3 → ℝ) (rotE1₁ t x) - (φ : Euclid3 → ℝ) x| ^ 2 ≤
      (|t| * R) ^ 2 * ∫ x in ball (0 : Euclid3) R, ‖∇ (φ : Euclid3 → ℝ) x‖ ^ 2 := by
  set a : ℝ := min 0 t
  set b : ℝ := max 0 t
  have hab : a < b := by
    rcases lt_or_gt_of_ne ht with hneg | hpos
    · simp [a, b, min_eq_right hneg.le, max_eq_left hneg.le, hneg]
    · simp [a, b, min_eq_left hpos.le, max_eq_right hpos.le, hpos]
  have hba : b - a = |t| := by
    dsimp only [a, b]
    rcases le_total 0 t with hpos | hneg
    · rw [max_eq_right hpos, min_eq_left hpos, sub_zero, abs_of_nonneg hpos]
    · rw [max_eq_left hneg, min_eq_right hneg, zero_sub, abs_of_nonpos hneg]
  have hcont_fn : Continuous (fun p : Euclid3 × ℝ ↦ ‖∇ (φ : Euclid3 → ℝ) (rotE1₁ p.2 p.1)‖ ^ 2) :=
    (((ContDiff.continuous_gradient φ.contDiff (by simp)).comp continuous_rotE1_prod).norm).pow 2
  obtain ⟨M, hM⟩ :=
    (ContDiff.continuous_gradient φ.contDiff (by simp)).bounded_above_of_compact_support
      (HasCompactSupport.gradient φ.hasCompactSupport)
  have hfinB : IsFiniteMeasure (volume.restrict (ball (0 : Euclid3) R)) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using
      (isBounded_ball (x := (0 : Euclid3)) (r := R)).measure_lt_top⟩
  have hfinI : IsFiniteMeasure (volume.restrict (Ioc a b)) := ⟨by simp [Real.volume_Ioc]⟩
  have hint_prod : Integrable (fun p : Euclid3 × ℝ ↦ ‖∇ (φ : Euclid3 → ℝ) (rotE1₁ p.2 p.1)‖ ^ 2)
      ((volume.restrict (ball (0 : Euclid3) R)).prod (volume.restrict (Ioc a b))) := by
    refine Integrable.of_bound hcont_fn.aestronglyMeasurable (M ^ 2)
      (Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hM _) 2
  have hpt_le : ∀ x ∈ ball (0 : Euclid3) R,
      |(φ : Euclid3 → ℝ) (rotE1₁ t x) - (φ : Euclid3 → ℝ) x| ^ 2 ≤
        R ^ 2 * (|t| * ∫ s in Ioc a b, ‖∇ (φ : Euclid3 → ℝ) (rotE1₁ s x)‖ ^ 2) := fun x hx ↦ by
    have h1 := abs_testFunc_rot_sub_le φ t hx
    have h2 : |(φ : Euclid3 → ℝ) (rotE1₁ t x) - (φ : Euclid3 → ℝ) x| ^ 2 ≤
        (R * ∫ s in Ioc a b, ‖∇ (φ : Euclid3 → ℝ) (rotE1₁ s x)‖) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [mul_pow] at h2
    have hcs := integral_sq_Ioc_le hab (h := fun s ↦ ‖∇ (φ : Euclid3 → ℝ) (rotE1₁ s x)‖)
      ((ContDiff.continuous_gradient φ.contDiff (by simp)).comp (continuous_rotE1_snd x)).norm
    rw [hba] at hcs
    exact h2.trans (mul_le_mul_of_nonneg_left hcs (sq_nonneg R))
  have hint_inner : Integrable (fun x ↦ ∫ s in Ioc a b, ‖∇ (φ : Euclid3 → ℝ) (rotE1₁ s x)‖ ^ 2)
      (volume.restrict (ball (0 : Euclid3) R)) := hint_prod.integral_prod_left
  have hswap : ∫ x in ball (0 : Euclid3) R,
        (∫ s in Ioc a b, ‖∇ (φ : Euclid3 → ℝ) (rotE1₁ s x)‖ ^ 2) =
      |t| * ∫ y in ball (0 : Euclid3) R, ‖∇ (φ : Euclid3 → ℝ) y‖ ^ 2 := by
    rw [integral_integral_swap hint_prod]
    have hrot_int : ∀ s : ℝ, ∫ x in ball (0 : Euclid3) R, ‖∇ (φ : Euclid3 → ℝ) (rotE1₁ s x)‖ ^ 2 =
        ∫ y in ball (0 : Euclid3) R, ‖∇ (φ : Euclid3 → ℝ) y‖ ^ 2 := fun s ↦
      (measurePreserving_rotE1_ball R s).integral_comp (rotE1₁ s).toHomeomorph.measurableEmbedding
        (fun y ↦ ‖∇ (φ : Euclid3 → ℝ) y‖ ^ 2)
    simp_rw [hrot_int]
    rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le), hba]
  calc ∫ x in ball (0 : Euclid3) R, |(φ : Euclid3 → ℝ) (rotE1₁ t x) - (φ : Euclid3 → ℝ) x| ^ 2
      ≤ ∫ x in ball (0 : Euclid3) R,
          R ^ 2 * (|t| * ∫ s in Ioc a b, ‖∇ (φ : Euclid3 → ℝ) (rotE1₁ s x)‖ ^ 2) :=
        setIntegral_mono_on hint_lhs ((hint_inner.const_mul |t|).const_mul (R ^ 2))
          isOpen_ball.measurableSet hpt_le
    _ = R ^ 2 * (|t| * ∫ x in ball (0 : Euclid3) R,
          ∫ s in Ioc a b, ‖∇ (φ : Euclid3 → ℝ) (rotE1₁ s x)‖ ^ 2) := by
        rw [integral_const_mul, integral_const_mul]
    _ = (|t| * R) ^ 2 * ∫ y in ball (0 : Euclid3) R, ‖∇ (φ : Euclid3 → ℝ) y‖ ^ 2 := by
        rw [hswap]; ring

private lemma norm_value_rotScalar_sub_le_test {R : ℝ} (hR : 0 < R) (t : ℝ)
    (φ : 𝓓(⟨ball (0 : Euclid3) R, isOpen_ball⟩, ℝ)) :
    ‖W1p.value (rotScalar R t (W1p.ofTestFunctionₗ volume ⟨ball (0 : Euclid3) R, isOpen_ball⟩ 2 φ) -
      W1p.ofTestFunctionₗ volume ⟨ball (0 : Euclid3) R, isOpen_ball⟩ 2 φ)‖ ≤
      |t| * R *
        ‖W1p.gradient (W1p.ofTestFunctionₗ volume ⟨ball (0 : Euclid3) R, isOpen_ball⟩ 2 φ)‖ := by
  let B : Opens Euclid3 := ⟨ball (0 : Euclid3) R, isOpen_ball⟩
  let u : W1p volume B 2 := W1p.ofTestFunctionₗ volume B 2 φ
  change ‖W1p.value (rotScalar R t u - u)‖ ≤ |t| * R * ‖W1p.gradient u‖
  by_cases ht : t = 0
  · subst ht
    have h0 : W1p.value (rotScalar R 0 u - u) = 0 := by
      apply Lp.ext
      filter_upwards [W1p.value_sub_ae (rotScalar R 0 u) u,
        W1p.value_compAffineIsometryEquivL_ae (rotE1₁ 0).toAffineIsometryEquiv
          (ball_zero_eq_preimage_rotE1 R 0) u, Lp.coeFn_zero ℝ 2 _] with x h1 h2 h3
      dsimp only [rotScalar] at h1 ⊢
      rw [h1, Pi.sub_apply, h2, h3]
      simp [rotE1_zero_apply]
    rw [h0, norm_zero]
    positivity
  have hval_diff :
      (W1p.value (rotScalar R t u - u) : Euclid3 → ℝ) =ᵐ[volume.restrict (B : Set Euclid3)]
        fun x ↦ (φ : Euclid3 → ℝ) (rotE1₁ t x) - (φ : Euclid3 → ℝ) x := by
    have hmp := measurePreserving_rotE1_ball R t
    filter_upwards [W1p.value_sub_ae (rotScalar R t u) u,
      W1p.value_compAffineIsometryEquivL_ae (rotE1₁ t).toAffineIsometryEquiv
        (ball_zero_eq_preimage_rotE1 R t) u,
      hmp.quasiMeasurePreserving.ae (W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := 2) φ),
      W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := 2) φ] with x h1 h2 h3 h4
    dsimp only [rotScalar] at h1 ⊢
    rw [h1, Pi.sub_apply, h2]
    change W1p.value u (rotE1₁ t x) - W1p.value u x = φ (rotE1₁ t x) - φ x
    rw [h3, h4]
  have hsq_lhs : ‖W1p.value (rotScalar R t u - u)‖ ^ 2 =
      ∫ x in ball (0 : Euclid3) R, |(φ : Euclid3 → ℝ) (rotE1₁ t x) - (φ : Euclid3 → ℝ) x| ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_lp_eq_setIntegral_real]
    refine integral_congr_ae (hval_diff.mono fun x hx ↦ ?_)
    dsimp only; rw [hx, sq_abs]; ring
  have hsq_rhs : ‖W1p.gradient u‖ ^ 2 =
      ∫ x in ball (0 : Euclid3) R, ‖∇ (φ : Euclid3 → ℝ) x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ((gradient_ofTestFunctionₗ_ae φ).mono fun x hx ↦ ?_)
    dsimp only; rw [hx, real_inner_self_eq_norm_sq]
  have hint_lhs : Integrable (fun x ↦ |(φ : Euclid3 → ℝ) (rotE1₁ t x) - (φ : Euclid3 → ℝ) x| ^ 2)
      (volume.restrict (ball (0 : Euclid3) R)) := by
    have h1 := (Lp.memLp (W1p.value (rotScalar R t u - u))).norm.integrable_sq
    refine h1.congr (hval_diff.mono fun x hx ↦ ?_)
    dsimp only
    rw [hx, Real.norm_eq_abs]
  have hsq_bound : ‖W1p.value (rotScalar R t u - u)‖ ^ 2 ≤ (|t| * R * ‖W1p.gradient u‖) ^ 2 := by
    rw [hsq_lhs, mul_pow, hsq_rhs]
    exact integral_testFunc_rot_sub_sq_le t ht φ hint_lhs
  exact le_of_sq_le_sq hsq_bound (by positivity)

/-- Uniform $L^2(B_R)$ Lipschitz bound for axial rotations on $H_0^1(B_R)$:
$\|u \circ R_t - u\|_{L^2(B_R)} \le |t| R \|\nabla u\|_{L^2(B_R)}$. -/
theorem norm_value_rotScalar_sub_le {R : ℝ} (hR : 0 < R) (t : ℝ)
    {u : W1p volume ⟨ball (0 : Euclid3) R, isOpen_ball⟩ 2}
    (hu : u ∈ w1p0Submodule volume ⟨ball (0 : Euclid3) R, isOpen_ball⟩ 2) :
    ‖W1p.value (rotScalar R t u - u)‖ ≤ |t| * R * ‖W1p.gradient u‖ := by
  let B : Opens Euclid3 := ⟨ball (0 : Euclid3) R, isOpen_ball⟩
  have hcl : IsClosed {w : W1p volume B 2 |
      ‖W1p.value (rotScalar R t w - w)‖ ≤ |t| * R * ‖W1p.gradient w‖} := by
    simp_rw [← W1p.valueL_apply, ← W1p.gradientL_apply]
    refine isClosed_le ?_ ?_
    · exact ((W1p.valueL (mu := volume) (Omega := B) (p := 2)).continuous.comp
        ((rotScalar R t).continuous.sub continuous_id)).norm
    · exact continuous_const.mul
        ((W1p.gradientL (mu := volume) (Omega := B) (p := 2)).continuous.norm)
  exact w1p0Submodule_subset_of_isClosed hcl (norm_value_rotScalar_sub_le_test hR t) hu

private lemma tendsto_inv_smul_rotScalar_sub_test {R : ℝ} (hR : 0 < R)
    (φ : 𝓓(⟨ball (0 : Euclid3) R, isOpen_ball⟩, ℝ)) :
    let B : Opens Euclid3 := ⟨ball (0 : Euclid3) R, isOpen_ball⟩
    let u : W1p volume B 2 := W1p.ofTestFunctionₗ volume B 2 φ
    Tendsto (fun t : ℝ ↦ t⁻¹ • (W1p.value (rotScalar R t u) - W1p.value u)) (𝓝[≠] 0)
      (𝓝 (rotScalarDerivL u)) := by
  intro B u
  have hfinB : IsFiniteMeasure (volume.restrict (B : Set Euclid3)) :=
    ⟨by simpa only [B, Opens.coe_mk, Measure.restrict_apply_univ] using
      (isBounded_ball (x := (0 : Euclid3)) (r := R)).measure_lt_top⟩
  obtain ⟨M, hM⟩ :=
    (ContDiff.continuous_gradient φ.contDiff (by simp)).bounded_above_of_compact_support
      (HasCompactSupport.gradient φ.hasCompactSupport)
  have hM_nn : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hG_ae : (rotScalarDerivL u : Euclid3 → ℝ) =ᵐ[volume.restrict (B : Set Euclid3)]
      fun x ↦ ⟪crossE1Euclid3 x, ∇ (φ : Euclid3 → ℝ) x⟫_ℝ := by
    filter_upwards [rotScalarDerivL_apply_ae u, gradient_ofTestFunctionₗ_ae φ] with x hx1 hx2
    rw [hx1, hx2]
  have hnorm_sq : ∀ t : ℝ,
      ‖t⁻¹ • (W1p.value (rotScalar R t u) - W1p.value u) - rotScalarDerivL u‖ ^ 2 =
        ∫ x in (B : Set Euclid3),
          (t⁻¹ * ((φ : Euclid3 → ℝ) (rotE1₁ t x) - (φ : Euclid3 → ℝ) x) -
            ⟪crossE1Euclid3 x, ∇ (φ : Euclid3 → ℝ) x⟫_ℝ) ^ 2 := fun t ↦ by
    have hmp := measurePreserving_rotE1_ball R t
    rw [← real_inner_self_eq_norm_sq, inner_lp_eq_setIntegral_real]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (t⁻¹ • (W1p.value (rotScalar R t u) - W1p.value u))
        (rotScalarDerivL u),
      Lp.coeFn_smul t⁻¹ (W1p.value (rotScalar R t u) - W1p.value u),
      Lp.coeFn_sub (W1p.value (rotScalar R t u)) (W1p.value u),
      W1p.value_compAffineIsometryEquivL_ae (rotE1₁ t).toAffineIsometryEquiv
        (ball_zero_eq_preimage_rotE1 R t) u,
      hmp.quasiMeasurePreserving.ae (W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := 2) φ),
      W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := 2) φ, hG_ae] with x h1 h2 h3 h4 h5 h6 h7
    rw [h1, Pi.sub_apply, h2, Pi.smul_apply, smul_eq_mul, h3, Pi.sub_apply]
    dsimp only [rotScalar]
    rw [h4]
    change (t⁻¹ * (W1p.value u (rotE1₁ t x) - W1p.value u x) - rotScalarDerivL u x) *
        (t⁻¹ * (W1p.value u (rotE1₁ t x) - W1p.value u x) - rotScalarDerivL u x) = _
    rw [h5, h6, h7]; ring
  let F : ℝ → Euclid3 → ℝ := fun t x ↦
    (t⁻¹ * ((φ : Euclid3 → ℝ) (rotE1₁ t x) - (φ : Euclid3 → ℝ) x) -
      ⟪crossE1Euclid3 x, ∇ (φ : Euclid3 → ℝ) x⟫_ℝ) ^ 2
  have hF_tend : Tendsto (fun t : ℝ ↦ ∫ x in (B : Set Euclid3), F t x) (𝓝[≠] 0) (𝓝 0) := by
    have htarget : 𝓝 (0 : ℝ) = 𝓝 (∫ x in (B : Set Euclid3), (0 : ℝ)) := by simp
    rw [htarget]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (2 * R * M) ^ 2) ?_ ?_
      (integrable_const _) ?_
    · refine Eventually.of_forall fun t ↦ ?_
      have hc : Continuous (F t) :=
        ((continuous_const.mul ((φ.continuous.comp (rotE1₁ t).continuous).sub φ.continuous)).sub
          (continuous_crossE1Euclid3.inner
            (ContDiff.continuous_gradient φ.contDiff (by simp)))).pow 2
      exact hc.aestronglyMeasurable
    · refine eventually_nhdsWithin_of_forall fun t (ht : t ≠ 0) ↦ ?_
      filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with x hxB
      have ht_pos : 0 < |t| := abs_pos.mpr ht
      have hterm1 : |t⁻¹ * (φ (rotE1₁ t x) - φ x)| ≤ R * M := by
        rw [abs_mul, abs_inv]
        have h1 := abs_testFunc_rot_sub_le φ t hxB
        have h2 : ∫ s in Ioc (min 0 t) (max 0 t), ‖∇ (φ : Euclid3 → ℝ) (rotE1₁ s x)‖ ≤ |t| * M := by
          calc ∫ s in Ioc (min 0 t) (max 0 t), ‖∇ (φ : Euclid3 → ℝ) (rotE1₁ s x)‖
              ≤ ∫ _s in Ioc (min 0 t) (max 0 t), M := by
                refine setIntegral_mono_on ?_ (integrable_const M) measurableSet_Ioc fun s _ ↦ hM _
                exact ((ContDiff.continuous_gradient φ.contDiff (by simp)).comp
                  (continuous_rotE1_snd x)).norm.integrableOn_Ioc
            _ = |t| * M := by
                rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc]
                have hdiff : max 0 t - min 0 t = |t| := by
                  rcases le_total 0 t with h | h
                  · rw [max_eq_right h, min_eq_left h, sub_zero, abs_of_nonneg h]
                  · rw [max_eq_left h, min_eq_right h, zero_sub, abs_of_nonpos h]
                rw [hdiff, ENNReal.toReal_ofReal (abs_nonneg t)]
        calc |t|⁻¹ * |φ (rotE1₁ t x) - φ x|
            ≤ |t|⁻¹ * (R * (|t| * M)) :=
              mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 hR.le))
                (inv_nonneg.mpr (abs_nonneg t))
          _ = R * M := by field_simp [ht_pos.ne']
      have hterm2 : |⟪crossE1Euclid3 x, ∇ (φ : Euclid3 → ℝ) x⟫_ℝ| ≤ R * M := by
        have hcr : ‖crossE1Euclid3 x‖ ≤ R :=
          (norm_crossE1Euclid3_le x).trans (mem_ball_zero_iff.mp hxB).le
        exact (abs_real_inner_le_norm _ _).trans (mul_le_mul hcr (hM x) (norm_nonneg _) hR.le)
      dsimp only [F]
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have hsub : |t⁻¹ * (φ (rotE1₁ t x) - φ x) - ⟪crossE1Euclid3 x, ∇ (φ : Euclid3 → ℝ) x⟫_ℝ| ≤
          2 * R * M := by
        have htri := abs_sub (t⁻¹ * (φ (rotE1₁ t x) - φ x))
          ⟪crossE1Euclid3 x, ∇ (φ : Euclid3 → ℝ) x⟫_ℝ
        linarith
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hsub 2
    · refine Eventually.of_forall fun x ↦ ?_
      have hd : HasDerivAt (fun s : ℝ ↦ (φ : Euclid3 → ℝ) (rotE1₁ s x))
          ⟪crossE1Euclid3 x, ∇ (φ : Euclid3 → ℝ) x⟫_ℝ 0 := by
        have hc := ((φ.contDiff.differentiable (by simp)
          (rotE1₁ 0 x)).hasFDerivAt).comp_hasDerivAt 0
          (hasDerivAt_rotE1₁ x 0)
        simpa only [Function.comp_def, rotE1_zero_apply, ← inner_gradient_left,
          real_inner_comm] using hc
      have hslope : Tendsto
          (fun t : ℝ ↦ t⁻¹ * ((φ : Euclid3 → ℝ) (rotE1₁ t x) - (φ : Euclid3 → ℝ) x))
          (𝓝[≠] 0) (𝓝 ⟪crossE1Euclid3 x, ∇ (φ : Euclid3 → ℝ) x⟫_ℝ) := by
        simpa only [zero_add, rotE1_zero_apply, smul_eq_mul] using hd.tendsto_slope_zero
      have hsub := hslope.sub_const ⟪crossE1Euclid3 x, ∇ (φ : Euclid3 → ℝ) x⟫_ℝ
      rw [sub_self] at hsub
      simpa only [F, zero_pow (by norm_num : 2 ≠ 0)] using hsub.pow 2
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsqrt : Tendsto (fun t : ℝ ↦
      Real.sqrt (‖t⁻¹ • (W1p.value (rotScalar R t u) - W1p.value u) - rotScalarDerivL u‖ ^ 2))
      (𝓝[≠] 0) (𝓝 (Real.sqrt 0)) := by
    refine Real.continuous_sqrt.continuousAt.tendsto.comp ?_
    simpa only [hnorm_sq] using hF_tend
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqrt

/-- $L^2(B_R)$ strong convergence of rotational difference quotients for every $u \in H_0^1(B_R)$:
$t^{-1}(u \circ R_t - u) \to (e_1 \times x) \cdot \nabla u$ in $L^2(B_R)$ as $t \to 0$. -/
theorem tendsto_inv_smul_rotScalar_sub {R : ℝ} (hR : 0 < R)
    {u : W1p volume ⟨ball (0 : Euclid3) R, isOpen_ball⟩ 2}
    (hu : u ∈ w1p0Submodule volume ⟨ball (0 : Euclid3) R, isOpen_ball⟩ 2) :
    Tendsto (fun t : ℝ ↦ t⁻¹ • (W1p.value (rotScalar R t u) - W1p.value u)) (𝓝[≠] 0)
      (𝓝 (rotScalarDerivL u)) := by
  let B : Opens Euclid3 := ⟨ball (0 : Euclid3) R, isOpen_ball⟩
  let S : Set (W1p volume B 2) := {w | w ∈ w1p0Submodule volume B 2 ∧
    Tendsto (fun t : ℝ ↦ t⁻¹ • (W1p.value (rotScalar R t w) - W1p.value w)) (𝓝[≠] 0)
      (𝓝 (rotScalarDerivL w))}
  have hS_closed : IsClosed S := by
    refine IsSeqClosed.isClosed fun seq w hseq htend ↦ ?_
    have hw0 : w ∈ w1p0Submodule volume B 2 :=
      (w1p0Submodule volume B 2).isClosed.mem_of_tendsto htend
        (Eventually.of_forall fun n ↦ (hseq n).1)
    refine ⟨hw0, Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
    obtain ⟨N, hN⟩ :=
      Filter.eventually_atTop.mp (Metric.tendsto_nhds.mp htend (ε / (3 * R)) (by positivity))
    have hdiff_mem : seq N - w ∈ w1p0Submodule volume B 2 :=
      (w1p0Submodule volume B 2).sub_mem (hseq N).1 hw0
    have hdist_N : ‖seq N - w‖ < ε / (3 * R) := by
      simpa only [dist_eq_norm] using hN N le_rfl
    have hG_diff : ‖rotScalarDerivL (seq N) - rotScalarDerivL w‖ < ε / 3 := by
      rw [← rotScalarDerivL_sub]
      calc ‖rotScalarDerivL (seq N - w)‖ ≤ R * ‖W1p.gradient (seq N - w)‖ :=
            norm_rotScalarDerivL_le hR.le _
        _ ≤ R * ‖seq N - w‖ := mul_le_mul_of_nonneg_left (W1p.norm_gradient_le _) hR.le
        _ < R * (ε / (3 * R)) := mul_lt_mul_of_pos_left hdist_N hR
        _ = ε / 3 := by field_simp [hR.ne']
    have hev_N : ∀ᶠ t in 𝓝[≠] (0 : ℝ),
        ‖t⁻¹ • (W1p.value (rotScalar R t (seq N)) - W1p.value (seq N)) -
          rotScalarDerivL (seq N)‖ < ε / 3 := by
      filter_upwards [Metric.tendsto_nhds.mp (hseq N).2 (ε / 3) (by positivity)] with t ht
      simpa only [dist_eq_norm] using ht
    filter_upwards [hev_N, self_mem_nhdsWithin] with t htN ht0
    have hD_diff :
        ‖t⁻¹ • (W1p.value (rotScalar R t w) - W1p.value w) -
          t⁻¹ • (W1p.value (rotScalar R t (seq N)) - W1p.value (seq N))‖ < ε / 3 := by
      have heq : t⁻¹ • (W1p.value (rotScalar R t w) - W1p.value w) -
          t⁻¹ • (W1p.value (rotScalar R t (seq N)) - W1p.value (seq N)) =
          -(t⁻¹ • W1p.value (rotScalar R t (seq N - w) - (seq N - w))) := by
        simp only [map_sub, ← W1p.valueL_apply, smul_sub]
        abel
      rw [heq, norm_neg, norm_smul, Real.norm_eq_abs, abs_inv]
      have ht_pos : 0 < |t| := abs_pos.mpr ht0
      calc |t|⁻¹ * ‖W1p.value (rotScalar R t (seq N - w) - (seq N - w))‖
          ≤ |t|⁻¹ * (|t| * R * ‖W1p.gradient (seq N - w)‖) :=
            mul_le_mul_of_nonneg_left (norm_value_rotScalar_sub_le hR t hdiff_mem)
              (inv_nonneg.mpr (abs_nonneg t))
        _ = R * ‖W1p.gradient (seq N - w)‖ := by field_simp [ht_pos.ne']
        _ ≤ R * ‖seq N - w‖ := mul_le_mul_of_nonneg_left (W1p.norm_gradient_le _) hR.le
        _ < R * (ε / (3 * R)) := mul_lt_mul_of_pos_left hdist_N hR
        _ = ε / 3 := by field_simp [hR.ne']
    rw [dist_eq_norm]
    have htri :
        ‖t⁻¹ • (W1p.value (rotScalar R t w) - W1p.value w) - rotScalarDerivL w‖ ≤
          ‖t⁻¹ • (W1p.value (rotScalar R t w) - W1p.value w) -
            t⁻¹ • (W1p.value (rotScalar R t (seq N)) - W1p.value (seq N))‖ +
          ‖t⁻¹ • (W1p.value (rotScalar R t (seq N)) - W1p.value (seq N)) -
            rotScalarDerivL (seq N)‖ +
          ‖rotScalarDerivL (seq N) - rotScalarDerivL w‖ := by
      calc _ = ‖(t⁻¹ • (W1p.value (rotScalar R t w) - W1p.value w) -
                t⁻¹ • (W1p.value (rotScalar R t (seq N)) - W1p.value (seq N))) +
              ((t⁻¹ • (W1p.value (rotScalar R t (seq N)) - W1p.value (seq N)) -
                rotScalarDerivL (seq N)) + (rotScalarDerivL (seq N) - rotScalarDerivL w))‖ := by
            congr 1; abel
        _ ≤ _ := ((norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))).trans_eq
            (add_assoc _ _ _).symm
    linarith
  have huS : u ∈ S := w1p0Submodule_subset_of_isClosed hS_closed
    (fun φ ↦ ⟨W1p.ofTestFunctionₗ_mem_w1p0Submodule φ, tendsto_inv_smul_rotScalar_sub_test hR φ⟩) hu
  exact huS.2

/-! ### Section 3: Vector Rotation Action, Energy Invariance, and Exact Orthogonality -/

/-- Equivariant vector axial rotation $(S_t w)(x) = R_{-t} (w(R_t x))$ on $W^{1,2}(B_R)^3$. -/
noncomputable def rotVec {R : ℝ} (t : ℝ)
    (w : Fin 3 → W1p volume ⟨ball (0 : Euclid3) R, isOpen_ball⟩ 2) :
    Fin 3 → W1p volume ⟨ball (0 : Euclid3) R, isOpen_ball⟩ 2 := fun j ↦
  match j with
  | 0 => rotScalar R t (w 0)
  | 1 => Real.cos t • rotScalar R t (w 1) + Real.sin t • rotScalar R t (w 2)
  | 2 => (-Real.sin t) • rotScalar R t (w 1) + Real.cos t • rotScalar R t (w 2)

/-- Real rotational drift generator $(T^{\mathrm{rot}} w)_j = (e_1 \times w)_j -
(e_1 \times x) \cdot \nabla w_j$ in $L^2(B_R)^3$. -/
noncomputable def rotVecDriftL {R : ℝ}
    (w : Fin 3 → W1p volume ⟨ball (0 : Euclid3) R, isOpen_ball⟩ 2) :
    Fin 3 → Lp ℝ 2 (volume.restrict (ball (0 : Euclid3) R)) := fun j ↦
  match j with
  | 0 => -rotScalarDerivL (w 0)
  | 1 => -W1p.value (w 2) - rotScalarDerivL (w 1)
  | 2 => W1p.value (w 1) - rotScalarDerivL (w 2)

/-- Pointwise a.e. component evaluation of `rotVecDriftL w` on $B_R$. -/
theorem rotVecDriftL_apply_ae {R : ℝ}
    (w : Fin 3 → W1p volume ⟨ball (0 : Euclid3) R, isOpen_ball⟩ 2) :
    ((rotVecDriftL w 0 : Euclid3 → ℝ) =ᵐ[volume.restrict (ball (0 : Euclid3) R)]
      fun x ↦ -⟪crossE1Euclid3 x, W1p.gradient (w 0) x⟫_ℝ) ∧
    ((rotVecDriftL w 1 : Euclid3 → ℝ) =ᵐ[volume.restrict (ball (0 : Euclid3) R)]
      fun x ↦ -W1p.value (w 2) x - ⟪crossE1Euclid3 x, W1p.gradient (w 1) x⟫_ℝ) ∧
    ((rotVecDriftL w 2 : Euclid3 → ℝ) =ᵐ[volume.restrict (ball (0 : Euclid3) R)]
      fun x ↦ W1p.value (w 1) x - ⟪crossE1Euclid3 x, W1p.gradient (w 2) x⟫_ℝ) := by
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [Lp.coeFn_neg (rotScalarDerivL (w 0)), rotScalarDerivL_apply_ae (w 0)]
      with x h1 h2; dsimp only [rotVecDriftL]; rw [h1, Pi.neg_apply, h2]
  · filter_upwards [Lp.coeFn_sub (-W1p.value (w 2)) (rotScalarDerivL (w 1)),
      Lp.coeFn_neg (W1p.value (w 2)), rotScalarDerivL_apply_ae (w 1)] with x h1 h2 h3
    dsimp only [rotVecDriftL]; rw [h1, Pi.sub_apply, h2, Pi.neg_apply, h3]
  · filter_upwards [Lp.coeFn_sub (W1p.value (w 1)) (rotScalarDerivL (w 2)),
      rotScalarDerivL_apply_ae (w 2)] with x h1 h2
    dsimp only [rotVecDriftL]; rw [h1, Pi.sub_apply, h2]

/-- `rotVec t` preserves $H_0^1(B_R)^3$. -/
theorem rotVec_mem_w1p0 {R : ℝ} (t : ℝ)
    {w : Fin 3 → W1p volume ⟨ball (0 : Euclid3) R, isOpen_ball⟩ 2}
    (hw : ∀ j : Fin 3, w j ∈ w1p0Submodule volume ⟨ball (0 : Euclid3) R, isOpen_ball⟩ 2) :
    ∀ j : Fin 3, rotVec t w j ∈ w1p0Submodule volume ⟨ball (0 : Euclid3) R, isOpen_ball⟩ 2 := by
  let B : Opens Euclid3 := ⟨ball (0 : Euclid3) R, isOpen_ball⟩
  have hrot : ∀ j : Fin 3, rotScalar R t (w j) ∈ w1p0Submodule volume B 2 := fun j ↦
    W1p.compAffineIsometryEquivL_mem_w1p0Submodule (rotE1₁ t).toAffineIsometryEquiv
      (ball_zero_eq_preimage_rotE1 R t) (hw j)
  intro j
  fin_cases j
  · exact hrot 0
  · exact (w1p0Submodule volume B 2).add_mem
      ((w1p0Submodule volume B 2).smul_mem _ (hrot 1))
      ((w1p0Submodule volume B 2).smul_mem _ (hrot 2))
  · exact (w1p0Submodule volume B 2).add_mem
      ((w1p0Submodule volume B 2).smul_mem _ (hrot 1))
      ((w1p0Submodule volume B 2).smul_mem _ (hrot 2))

private lemma tendsto_rotScalar_value {R : ℝ} (hR : 0 < R)
    {u : W1p volume ⟨ball (0 : Euclid3) R, isOpen_ball⟩ 2}
    (hu : u ∈ w1p0Submodule volume ⟨ball (0 : Euclid3) R, isOpen_ball⟩ 2) :
    Tendsto (fun t : ℝ ↦ W1p.value (rotScalar R t u)) (𝓝[≠] 0) (𝓝 (W1p.value u)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hbd : ∀ t : ℝ, ‖W1p.value (rotScalar R t u) - W1p.value u‖ ≤
      |t| * R * ‖W1p.gradient u‖ := fun t ↦ by
    have heq : W1p.value (rotScalar R t u) - W1p.value u = W1p.value (rotScalar R t u - u) := by
      simp only [← W1p.valueL_apply, map_sub]
    rw [heq]
    exact norm_value_rotScalar_sub_le hR t hu
  have h0 : Tendsto (fun t : ℝ ↦ |t| * R * ‖W1p.gradient u‖) (𝓝[≠] 0) (𝓝 0) := by
    have hc : Continuous (fun t : ℝ ↦ |t| * R * ‖W1p.gradient u‖) :=
      (continuous_abs.mul continuous_const).mul continuous_const
    simpa only [abs_zero, zero_mul] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  exact squeeze_zero (fun _ ↦ norm_nonneg _) hbd h0

private lemma smul_inv_rot_comb {E : Type*} [AddCommGroup E] [Module ℝ E]
    (t c s : ℝ) (a b d : E) :
    t⁻¹ • (c • a + s • d - b) =
      c • (t⁻¹ • (a - b)) + (t⁻¹ * (c - 1)) • b + (t⁻¹ * s) • d := by
  rw [smul_sub, smul_add, smul_sub, smul_sub, smul_smul, smul_smul, smul_smul, smul_smul,
    mul_comm c t⁻¹, mul_sub, mul_one, sub_smul]
  abel

private lemma tendsto_rot_pair_comb {R : ℝ} (hR : 0 < R) (s : ℝ → ℝ) (c : ℝ)
    (hs : Tendsto (fun t : ℝ ↦ t⁻¹ * s t) (𝓝[≠] (0 : ℝ)) (𝓝 c))
    {u v : W1p volume ⟨ball (0 : Euclid3) R, isOpen_ball⟩ 2}
    (hu : u ∈ w1p0Submodule volume ⟨ball (0 : Euclid3) R, isOpen_ball⟩ 2)
    (hv : v ∈ w1p0Submodule volume ⟨ball (0 : Euclid3) R, isOpen_ball⟩ 2) :
    Tendsto (fun t : ℝ ↦ t⁻¹ • (Real.cos t • W1p.value (rotScalar R t u) +
        s t • W1p.value (rotScalar R t v) - W1p.value u)) (𝓝[≠] 0)
      (𝓝 (rotScalarDerivL u + c • W1p.value v)) := by
  have hcos_t : Tendsto Real.cos (𝓝[≠] (0 : ℝ)) (𝓝 1) := by
    simpa only [Real.cos_zero] using (Real.continuous_cos.tendsto 0).mono_left nhdsWithin_le_nhds
  have hcos_sl : Tendsto (fun t : ℝ ↦ t⁻¹ * (Real.cos t - 1)) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    simpa only [zero_add, Real.cos_zero, Real.sin_zero, neg_zero, smul_eq_mul] using
      (Real.hasDerivAt_cos 0).tendsto_slope_zero
  have h1 := hcos_t.smul (tendsto_inv_smul_rotScalar_sub hR hu)
  have h2 := hcos_sl.smul_const (W1p.value u)
  have h3 := hs.smul (tendsto_rotScalar_value hR hv)
  have hlim : Tendsto (fun t : ℝ ↦
      Real.cos t • (t⁻¹ • (W1p.value (rotScalar R t u) - W1p.value u)) +
      (t⁻¹ * (Real.cos t - 1)) • W1p.value u +
      (t⁻¹ * s t) • W1p.value (rotScalar R t v)) (𝓝[≠] 0)
      (𝓝 (rotScalarDerivL u + c • W1p.value v)) := by
    simpa only [one_smul, zero_smul, add_zero] using (h1.add h2).add h3
  have hEq : (fun t : ℝ ↦ t⁻¹ • (Real.cos t • W1p.value (rotScalar R t u) +
      s t • W1p.value (rotScalar R t v) - W1p.value u)) =
      fun t : ℝ ↦ Real.cos t • (t⁻¹ • (W1p.value (rotScalar R t u) - W1p.value u)) +
        (t⁻¹ * (Real.cos t - 1)) • W1p.value u +
        (t⁻¹ * s t) • W1p.value (rotScalar R t v) :=
    funext fun t ↦ smul_inv_rot_comb t (Real.cos t) (s t) _ _ _
  rw [hEq]
  exact hlim

/-- Strong $L^2(B_R)$ derivative of `rotVec t w` at $t = 0$:
$t^{-1}(S_t w - w) \to -T^{\mathrm{rot}} w$ in $L^2(B_R)^3$. -/
theorem tendsto_inv_smul_rotVec_sub {R : ℝ} (hR : 0 < R)
    {w : Fin 3 → W1p volume ⟨ball (0 : Euclid3) R, isOpen_ball⟩ 2}
    (hw : ∀ j : Fin 3, w j ∈ w1p0Submodule volume ⟨ball (0 : Euclid3) R, isOpen_ball⟩ 2)
    (j : Fin 3) :
    Tendsto (fun t : ℝ ↦ t⁻¹ • (W1p.value (rotVec t w j) - W1p.value (w j))) (𝓝[≠] 0)
      (𝓝 (-rotVecDriftL w j)) := by
  have hsin_sl : Tendsto (fun t : ℝ ↦ t⁻¹ * Real.sin t) (𝓝[≠] (0 : ℝ)) (𝓝 1) := by
    simpa only [zero_add, Real.sin_zero, sub_zero, Real.cos_zero, smul_eq_mul] using
      (Real.hasDerivAt_sin 0).tendsto_slope_zero
  fin_cases j
  · change Tendsto (fun t : ℝ ↦ t⁻¹ • (W1p.value (rotVec t w 0) - W1p.value (w 0))) (𝓝[≠] 0)
      (𝓝 (-rotVecDriftL w 0))
    simpa only [rotVec, rotVecDriftL, neg_neg] using tendsto_inv_smul_rotScalar_sub hR (hw 0)
  · change Tendsto (fun t : ℝ ↦ t⁻¹ • (W1p.value (rotVec t w 1) - W1p.value (w 1))) (𝓝[≠] 0)
      (𝓝 (-rotVecDriftL w 1))
    have hEq : ∀ t : ℝ, W1p.value (rotVec t w 1) =
        Real.cos t • W1p.value (rotScalar R t (w 1)) +
        Real.sin t • W1p.value (rotScalar R t (w 2)) := fun t ↦ by
      simp only [rotVec, ← W1p.valueL_apply, map_add, map_smul]
    have hrhs : -rotVecDriftL w 1 = rotScalarDerivL (w 1) + (1 : ℝ) • W1p.value (w 2) := by
      simp only [rotVecDriftL, one_smul]; abel
    simp_rw [hEq, hrhs]
    exact tendsto_rot_pair_comb hR Real.sin 1 hsin_sl (hw 1) (hw 2)
  · change Tendsto (fun t : ℝ ↦ t⁻¹ • (W1p.value (rotVec t w 2) - W1p.value (w 2))) (𝓝[≠] 0)
      (𝓝 (-rotVecDriftL w 2))
    have hEq : ∀ t : ℝ, W1p.value (rotVec t w 2) =
        Real.cos t • W1p.value (rotScalar R t (w 2)) +
        (-Real.sin t) • W1p.value (rotScalar R t (w 1)) := fun t ↦ by
      simp only [rotVec, ← W1p.valueL_apply, map_add, map_smul]; abel
    have hsin_neg : Tendsto (fun t : ℝ ↦ t⁻¹ * (-Real.sin t)) (𝓝[≠] 0) (𝓝 (-1)) := by
      simpa only [mul_neg] using hsin_sl.neg
    have hrhs : -rotVecDriftL w 2 = rotScalarDerivL (w 2) + (-1 : ℝ) • W1p.value (w 1) := by
      simp only [rotVecDriftL, neg_smul, one_smul]; abel
    simp_rw [hEq, hrhs]
    exact tendsto_rot_pair_comb hR (fun t ↦ -Real.sin t) (-1) hsin_neg (hw 2) (hw 1)

private lemma rotVec_gradient_one {R : ℝ} (t : ℝ)
    (w : Fin 3 → W1p volume ⟨ball (0 : Euclid3) R, isOpen_ball⟩ 2) :
    W1p.gradient (rotVec t w 1) =
      Real.cos t • W1p.gradient (rotScalar R t (w 1)) +
      Real.sin t • W1p.gradient (rotScalar R t (w 2)) := by
  simp only [rotVec, ← W1p.gradientL_apply, map_add, map_smul]

private lemma rotVec_gradient_two {R : ℝ} (t : ℝ)
    (w : Fin 3 → W1p volume ⟨ball (0 : Euclid3) R, isOpen_ball⟩ 2) :
    W1p.gradient (rotVec t w 2) =
      (-Real.sin t) • W1p.gradient (rotScalar R t (w 1)) +
      Real.cos t • W1p.gradient (rotScalar R t (w 2)) := by
  simp only [rotVec, ← W1p.gradientL_apply, map_add, map_smul]

private lemma norm_sq_rot_vec_pointwise (t : ℝ) (g0 g1 g2 : Euclid3) :
    ‖(rotE1₁ t).symm g0‖ ^ 2 +
      ‖Real.cos t • (rotE1₁ t).symm g1 + Real.sin t • (rotE1₁ t).symm g2‖ ^ 2 +
      ‖(-Real.sin t) • (rotE1₁ t).symm g1 + Real.cos t • (rotE1₁ t).symm g2‖ ^ 2 =
      ‖g0‖ ^ 2 + ‖g1‖ ^ 2 + ‖g2‖ ^ 2 := by
  set a0 := (rotE1₁ t).symm g0
  set a1 := (rotE1₁ t).symm g1
  set a2 := (rotE1₁ t).symm g2
  have hn0 : ‖a0‖ = ‖g0‖ := (rotE1₁ t).symm.norm_map g0
  have hn1 : ‖a1‖ = ‖g1‖ := (rotE1₁ t).symm.norm_map g1
  have hn2 : ‖a2‖ = ‖g2‖ := (rotE1₁ t).symm.norm_map g2
  rw [← hn0, ← hn1, ← hn2, norm_add_sq_real, norm_add_sq_real, norm_smul, norm_smul,
    norm_smul, norm_smul, inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right]
  simp only [Real.norm_eq_abs, mul_pow, sq_abs, abs_neg, conj_trivial]
  have hcs : Real.cos t ^ 2 + Real.sin t ^ 2 = 1 := Real.cos_sq_add_sin_sq t
  linear_combination (‖a1‖ ^ 2 + ‖a2‖ ^ 2) * hcs

private lemma div_rot_vec_pointwise (t : ℝ) (g0 g1 g2 : Euclid3) :
    ⟪(rotE1₁ t).symm g0, EuclideanSpace.single 0 (1 : ℝ)⟫_ℝ +
      ⟪Real.cos t • (rotE1₁ t).symm g1 + Real.sin t • (rotE1₁ t).symm g2,
        EuclideanSpace.single 1 (1 : ℝ)⟫_ℝ +
      ⟪(-Real.sin t) • (rotE1₁ t).symm g1 + Real.cos t • (rotE1₁ t).symm g2,
        EuclideanSpace.single 2 (1 : ℝ)⟫_ℝ =
      ⟪g0, EuclideanSpace.single 0 (1 : ℝ)⟫_ℝ +
      ⟪g1, EuclideanSpace.single 1 (1 : ℝ)⟫_ℝ +
      ⟪g2, EuclideanSpace.single 2 (1 : ℝ)⟫_ℝ := by
  rw [inner_add_left, inner_smul_left, inner_smul_left,
    inner_add_left, inner_smul_left, inner_smul_left]
  simp only [conj_trivial, EuclideanSpace.inner_single_right, one_mul, rotE1_symm_apply,
    rotE1_apply_zero, rotE1_apply_one, rotE1_apply_two, Real.cos_neg, Real.sin_neg]
  have hcs : Real.cos t ^ 2 + Real.sin t ^ 2 = 1 := Real.cos_sq_add_sin_sq t
  linear_combination (g1 1 + g2 2) * hcs

private lemma rotVec_gradient_ae_one {R : ℝ} (t : ℝ)
    (w : Fin 3 → W1p volume ⟨ball (0 : Euclid3) R, isOpen_ball⟩ 2) :
    let B : Opens Euclid3 := ⟨ball (0 : Euclid3) R, isOpen_ball⟩
    (W1p.gradient (rotVec t w 1) : Euclid3 → Euclid3) =ᵐ[volume.restrict (B : Set Euclid3)]
      fun x ↦ Real.cos t • ((rotE1₁ t).symm (W1p.gradient (w 1) (rotE1₁ t x))) +
        Real.sin t • ((rotE1₁ t).symm (W1p.gradient (w 2) (rotE1₁ t x))) := by
  intro B
  rw [rotVec_gradient_one]
  filter_upwards [
    Lp.coeFn_add (Real.cos t • W1p.gradient (rotScalar R t (w 1)))
      (Real.sin t • W1p.gradient (rotScalar R t (w 2))),
    Lp.coeFn_smul (Real.cos t) (W1p.gradient (rotScalar R t (w 1))),
    Lp.coeFn_smul (Real.sin t) (W1p.gradient (rotScalar R t (w 2))),
    W1p.gradient_compAffineIsometryEquivL_ae (rotE1₁ t).toAffineIsometryEquiv
      (ball_zero_eq_preimage_rotE1 R t) (w 1),
    W1p.gradient_compAffineIsometryEquivL_ae (rotE1₁ t).toAffineIsometryEquiv
      (ball_zero_eq_preimage_rotE1 R t) (w 2)] with x ha hs1 hs2 hr1 hr2
  rw [ha, Pi.add_apply, hs1, hs2]
  change Real.cos t • W1p.gradient (rotScalar R t (w 1)) x +
      Real.sin t • W1p.gradient (rotScalar R t (w 2)) x = _
  dsimp only [rotScalar]
  rw [hr1, hr2]
  rfl

private lemma rotVec_gradient_ae_two {R : ℝ} (t : ℝ)
    (w : Fin 3 → W1p volume ⟨ball (0 : Euclid3) R, isOpen_ball⟩ 2) :
    let B : Opens Euclid3 := ⟨ball (0 : Euclid3) R, isOpen_ball⟩
    (W1p.gradient (rotVec t w 2) : Euclid3 → Euclid3) =ᵐ[volume.restrict (B : Set Euclid3)]
      fun x ↦ (-Real.sin t) • ((rotE1₁ t).symm (W1p.gradient (w 1) (rotE1₁ t x))) +
        Real.cos t • ((rotE1₁ t).symm (W1p.gradient (w 2) (rotE1₁ t x))) := by
  intro B
  rw [rotVec_gradient_two]
  filter_upwards [
    Lp.coeFn_add ((-Real.sin t) • W1p.gradient (rotScalar R t (w 1)))
      (Real.cos t • W1p.gradient (rotScalar R t (w 2))),
    Lp.coeFn_smul (-Real.sin t) (W1p.gradient (rotScalar R t (w 1))),
    Lp.coeFn_smul (Real.cos t) (W1p.gradient (rotScalar R t (w 2))),
    W1p.gradient_compAffineIsometryEquivL_ae (rotE1₁ t).toAffineIsometryEquiv
      (ball_zero_eq_preimage_rotE1 R t) (w 1),
    W1p.gradient_compAffineIsometryEquivL_ae (rotE1₁ t).toAffineIsometryEquiv
      (ball_zero_eq_preimage_rotE1 R t) (w 2)] with x ha hs1 hs2 hr1 hr2
  rw [ha, Pi.add_apply, hs1, hs2]
  change (-Real.sin t) • W1p.gradient (rotScalar R t (w 1)) x +
      Real.cos t • W1p.gradient (rotScalar R t (w 2)) x = _
  dsimp only [rotScalar]
  rw [hr1, hr2]
  rfl

/-- Exact Dirichlet energy invariance of `rotVec t`:
$\sum_j \|\nabla (S_t w)_j\|_{L^2(B_R)}^2 = \sum_j \|\nabla w_j\|_{L^2(B_R)}^2$. -/
theorem sum_norm_gradient_rotVec_sq {R : ℝ} (t : ℝ)
    (w : Fin 3 → W1p volume ⟨ball (0 : Euclid3) R, isOpen_ball⟩ 2) :
    ∑ j : Fin 3, ‖W1p.gradient (rotVec t w j)‖ ^ 2 = ∑ j : Fin 3, ‖W1p.gradient (w j)‖ ^ 2 := by
  let B : Opens Euclid3 := ⟨ball (0 : Euclid3) R, isOpen_ball⟩
  let μB := volume.restrict (B : Set Euclid3)
  have hmp : MeasurePreserving (rotE1₁ t) μB μB := measurePreserving_rotE1_ball R t
  have hsq : ∀ u : W1p volume B 2,
      ‖W1p.gradient u‖ ^ 2 = ∫ x in (B : Set Euclid3), ‖W1p.gradient u x‖ ^ 2 := fun u ↦ by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ real_inner_self_eq_norm_sq _)
  have hint_w : ∀ j : Fin 3, Integrable (fun x ↦ ‖W1p.gradient (w j) x‖ ^ 2) μB :=
    fun j ↦ (Lp.memLp (W1p.gradient (w j))).norm.integrable_sq
  have hint_r : ∀ j : Fin 3, Integrable (fun x ↦ ‖W1p.gradient (rotVec t w j) x‖ ^ 2) μB :=
    fun j ↦ (Lp.memLp (W1p.gradient (rotVec t w j))).norm.integrable_sq
  simp_rw [hsq]
  rw [← integral_finsetSum _ (fun j _ ↦ hint_r j), ← integral_finsetSum _ (fun j _ ↦ hint_w j)]
  have hae : (fun x ↦ ∑ j : Fin 3, ‖W1p.gradient (rotVec t w j) x‖ ^ 2) =ᵐ[μB]
      fun x ↦ ∑ j : Fin 3, ‖W1p.gradient (w j) (rotE1₁ t x)‖ ^ 2 := by
    filter_upwards [
      W1p.gradient_compAffineIsometryEquivL_ae (rotE1₁ t).toAffineIsometryEquiv
        (ball_zero_eq_preimage_rotE1 R t) (w 0),
      rotVec_gradient_ae_one t w, rotVec_gradient_ae_two t w] with x hr0 hr1 hr2
    rw [Fin.sum_univ_three, Fin.sum_univ_three, hr1, hr2]
    dsimp only [rotVec, rotScalar]
    rw [hr0]
    exact norm_sq_rot_vec_pointwise t _ _ _
  rw [integral_congr_ae hae]
  exact hmp.integral_comp (rotE1₁ t).toHomeomorph.measurableEmbedding
    (fun y ↦ ∑ j : Fin 3, ‖W1p.gradient (w j) y‖ ^ 2)

/-- **Exact Rotational Orthogonality for Weak Laplacians on $B_R$**: if $w \in H_0^1(B_R)^3$
satisfies $\langle \nabla w_j, \nabla \varphi \rangle_{L^2(B_R)} = -\langle f_j, \varphi
\rangle_{L^2(B_R)}$ for all $\varphi \in \mathcal{D}(B_R, \mathbb{R})$ with $f \in L^2(B_R)^3$,
then $\sum_{j=0}^2 \langle f_j, (T^{\mathrm{rot}} w)_j \rangle_{L^2(B_R)} = 0$. -/
theorem sum_inner_weakLaplacian_rotVecDrift_eq_zero {R : ℝ} (hR : 0 < R)
    {w : Fin 3 → W1p volume ⟨ball (0 : Euclid3) R, isOpen_ball⟩ 2}
    (hw : ∀ j : Fin 3, w j ∈ w1p0Submodule volume ⟨ball (0 : Euclid3) R, isOpen_ball⟩ 2)
    {f : Fin 3 → Lp ℝ 2 (volume.restrict (ball (0 : Euclid3) R))}
    (hlap : ∀ (j : Fin 3) (φ : 𝓓(⟨ball (0 : Euclid3) R, isOpen_ball⟩, ℝ)),
      ⟪W1p.gradient (w j),
        W1p.gradient (W1p.ofTestFunctionₗ volume ⟨ball (0 : Euclid3) R, isOpen_ball⟩ 2 φ)⟫_ℝ =
      -⟪f j, W1p.value (W1p.ofTestFunctionₗ volume ⟨ball (0 : Euclid3) R, isOpen_ball⟩ 2 φ)⟫_ℝ) :
    ∑ j : Fin 3, ⟪f j, rotVecDriftL w j⟫_ℝ = 0 := by
  let B : Opens Euclid3 := ⟨ball (0 : Euclid3) R, isOpen_ball⟩
  have hlap_w1p0 : ∀ (j : Fin 3) {v : W1p volume B 2}, v ∈ w1p0Submodule volume B 2 →
      ⟪W1p.gradient (w j), W1p.gradient v⟫_ℝ = -⟪f j, W1p.value v⟫_ℝ := fun j v hv ↦ by
    have hcl : IsClosed {u : W1p volume B 2 |
        ⟪W1p.gradient (w j), W1p.gradient u⟫_ℝ = -⟪f j, W1p.value u⟫_ℝ} := by
      simp_rw [← W1p.gradientL_apply, ← W1p.valueL_apply]
      exact isClosed_eq
        ((continuous_const (y := W1p.gradientL (w j))).inner
          (W1p.gradientL (mu := volume) (Omega := B) (p := 2)).continuous)
        (((continuous_const (y := f j)).inner
          (W1p.valueL (mu := volume) (Omega := B) (p := 2)).continuous).neg)
    exact w1p0Submodule_subset_of_isClosed hcl (hlap j) hv
  have hnonneg : ∀ t : ℝ, 0 ≤ ∑ j : Fin 3, ⟪f j, W1p.value (rotVec t w j) - W1p.value (w j)⟫_ℝ :=
    fun t ↦ by
      have hid : ∀ j : Fin 3, ⟪f j, W1p.value (rotVec t w j) - W1p.value (w j)⟫_ℝ =
          -⟪W1p.gradient (w j), W1p.gradient (rotVec t w j) - W1p.gradient (w j)⟫_ℝ := fun j ↦ by
        have hmem : rotVec t w j - w j ∈ w1p0Submodule volume B 2 :=
          (w1p0Submodule volume B 2).sub_mem (rotVec_mem_w1p0 t hw j) (hw j)
        have h1 := hlap_w1p0 j hmem
        have hg_sub : W1p.gradient (rotVec t w j - w j) =
            W1p.gradient (rotVec t w j) - W1p.gradient (w j) := by
          simp only [← W1p.gradientL_apply, map_sub]
        have hv_sub : W1p.value (rotVec t w j - w j) =
            W1p.value (rotVec t w j) - W1p.value (w j) := by
          simp only [← W1p.valueL_apply, map_sub]
        rw [hg_sub, hv_sub] at h1
        linarith
      simp_rw [hid]
      have hpol : ∀ j : Fin 3,
          -⟪W1p.gradient (w j), W1p.gradient (rotVec t w j) - W1p.gradient (w j)⟫_ℝ =
            (1 / 2 : ℝ) * (‖W1p.gradient (rotVec t w j) - W1p.gradient (w j)‖ ^ 2 +
              ‖W1p.gradient (w j)‖ ^ 2 - ‖W1p.gradient (rotVec t w j)‖ ^ 2) := fun j ↦ by
        rw [norm_sub_sq_real, inner_sub_right, real_inner_self_eq_norm_sq,
          real_inner_comm (W1p.gradient (rotVec t w j)) (W1p.gradient (w j))]
        ring
      simp_rw [hpol, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        sum_norm_gradient_rotVec_sq t w, add_sub_cancel_right]
      exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have htend : Tendsto (fun t : ℝ ↦
      ∑ j : Fin 3, ⟪f j, t⁻¹ • (W1p.value (rotVec t w j) - W1p.value (w j))⟫_ℝ)
      (𝓝[≠] 0) (𝓝 (-(∑ j : Fin 3, ⟪f j, rotVecDriftL w j⟫_ℝ))) := by
    have hj : ∀ j : Fin 3, Tendsto (fun t : ℝ ↦
        ⟪f j, t⁻¹ • (W1p.value (rotVec t w j) - W1p.value (w j))⟫_ℝ)
        (𝓝[≠] 0) (𝓝 (-⟪f j, rotVecDriftL w j⟫_ℝ)) := fun j ↦ by
      simpa only [inner_neg_right] using
        (tendsto_const_nhds (x := f j)).inner (tendsto_inv_smul_rotVec_sub hR hw j)
    rw [← Finset.sum_neg_distrib, Fin.sum_univ_three]
    simp_rw [Fin.sum_univ_three]
    exact ((hj 0).add (hj 1)).add (hj 2)
  have hge0 : 0 ≤ -(∑ j : Fin 3, ⟪f j, rotVecDriftL w j⟫_ℝ) := by
    refine ge_of_tendsto (htend.mono_left (nhdsGT_le_nhdsNE 0)) ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have hsm : ∑ j : Fin 3, ⟪f j, t⁻¹ • (W1p.value (rotVec t w j) - W1p.value (w j))⟫_ℝ =
        t⁻¹ * ∑ j : Fin 3, ⟪f j, W1p.value (rotVec t w j) - W1p.value (w j)⟫_ℝ := by
      simp_rw [inner_smul_right, ← Finset.mul_sum]
    rw [hsm]
    exact mul_nonneg (inv_nonneg.mpr ht.le) (hnonneg t)
  have hle0 : -(∑ j : Fin 3, ⟪f j, rotVecDriftL w j⟫_ℝ) ≤ 0 := by
    refine le_of_tendsto (htend.mono_left (nhdsLT_le_nhdsNE 0)) ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : t < 0)
    have hsm : ∑ j : Fin 3, ⟪f j, t⁻¹ • (W1p.value (rotVec t w j) - W1p.value (w j))⟫_ℝ =
        t⁻¹ * ∑ j : Fin 3, ⟪f j, W1p.value (rotVec t w j) - W1p.value (w j)⟫_ℝ := by
      simp_rw [inner_smul_right, ← Finset.mul_sum]
    rw [hsm]
    exact mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr ht.le) (hnonneg t)
  linarith

/-! ### Section 4: Divergence Equivariance and Exact Pressure Commutator Identity -/

/-- Exact divergence equivariance under `rotVec t`: if $\mathrm{div}\, w = h_{\mathrm{div}} \in
W^{1,2}(B_R)$, then $\mathrm{div}(S_t w) = h_{\mathrm{div}} \circ R_t$. -/
theorem sum_w1pPartialDerivL_rotVec {R : ℝ} (t : ℝ)
    {w : Fin 3 → W1p volume ⟨ball (0 : Euclid3) R, isOpen_ball⟩ 2}
    {hdiv : W1p volume ⟨ball (0 : Euclid3) R, isOpen_ball⟩ 2}
    (hdiv_eq : ∑ j : Fin 3, w1pPartialDerivL (Ω := ⟨ball (0 : Euclid3) R, isOpen_ball⟩) j (w j) =
      W1p.value hdiv) :
    ∑ j : Fin 3, w1pPartialDerivL (Ω := ⟨ball (0 : Euclid3) R, isOpen_ball⟩) j (rotVec t w j) =
      W1p.value (rotScalar R t hdiv) := by
  let B : Opens Euclid3 := ⟨ball (0 : Euclid3) R, isOpen_ball⟩
  let μB := volume.restrict (B : Set Euclid3)
  let e : Fin 3 → Euclid3 := fun j ↦ EuclideanSpace.single j (1 : ℝ)
  have hmp : MeasurePreserving (rotE1₁ t) μB μB := measurePreserving_rotE1_ball R t
  have hdiv_ae : (fun x ↦ ∑ j : Fin 3, ⟪W1p.gradient (w j) x, e j⟫_ℝ) =ᵐ[μB]
      (W1p.value hdiv : Euclid3 → ℝ) := by
    have h0 : ((∑ j : Fin 3, w1pPartialDerivL (Ω := B) j (w j) : Lp ℝ 2 μB) : Euclid3 → ℝ) =ᵐ[μB]
        (W1p.value hdiv : Euclid3 → ℝ) := by rw [hdiv_eq]
    filter_upwards [h0,
      Lp.coeFn_fun_finsetSum Finset.univ (fun j : Fin 3 ↦ w1pPartialDerivL (Ω := B) j (w j)),
      ae_all_iff.mpr fun j : Fin 3 ↦ w1pPartialDerivL_apply_ae (Ω := B) j (w j)] with x hx0 hsum hpd
    rw [← hx0, hsum]
    exact (Finset.sum_congr rfl fun j _ ↦ hpd j).symm
  apply Lp.ext
  filter_upwards [
    Lp.coeFn_fun_finsetSum Finset.univ
      (fun j : Fin 3 ↦ w1pPartialDerivL (Ω := B) j (rotVec t w j)),
    ae_all_iff.mpr fun j : Fin 3 ↦ w1pPartialDerivL_apply_ae (Ω := B) j (rotVec t w j),
    W1p.gradient_compAffineIsometryEquivL_ae (rotE1₁ t).toAffineIsometryEquiv
      (ball_zero_eq_preimage_rotE1 R t) (w 0),
    rotVec_gradient_ae_one t w, rotVec_gradient_ae_two t w,
    W1p.value_compAffineIsometryEquivL_ae (rotE1₁ t).toAffineIsometryEquiv
      (ball_zero_eq_preimage_rotE1 R t) hdiv,
    hmp.quasiMeasurePreserving.ae hdiv_ae] with x hsum hpd hr0 hr1 hr2 hval hdiv_rot
  dsimp only [rotScalar] at hval ⊢
  rw [hsum, hval]
  change ∑ j : Fin 3, (w1pPartialDerivL (Ω := B) j (rotVec t w j) : Euclid3 → ℝ) x =
    W1p.value hdiv (rotE1₁ t x)
  rw [← hdiv_rot, Fin.sum_univ_three, Fin.sum_univ_three, hpd 0, hpd 1, hpd 2, hr1, hr2]
  dsimp only [rotVec, rotScalar]
  rw [hr0]
  exact div_rot_vec_pointwise t _ _ _

private lemma sum_inner_rotVec_sub_grad_eq {R : ℝ}
    {w : Fin 3 → W1p volume ⟨ball (0 : Euclid3) R, isOpen_ball⟩ 2}
    (hw : ∀ j : Fin 3, w j ∈ w1p0Submodule volume ⟨ball (0 : Euclid3) R, isOpen_ball⟩ 2)
    {hdiv : W1p volume ⟨ball (0 : Euclid3) R, isOpen_ball⟩ 2}
    (hdiv_eq : ∑ j : Fin 3, w1pPartialDerivL (Ω := ⟨ball (0 : Euclid3) R, isOpen_ball⟩) j (w j) =
      W1p.value hdiv)
    (q : W1p volume ⟨ball (0 : Euclid3) R, isOpen_ball⟩ 2) (t : ℝ) :
    ∑ j : Fin 3,
        ⟪t⁻¹ • (W1p.value (rotVec t w j) - W1p.value (w j)),
          w1pPartialDerivL (Ω := ⟨ball (0 : Euclid3) R, isOpen_ball⟩) j q⟫_ℝ =
      -⟪t⁻¹ • (W1p.value (rotScalar R t hdiv) - W1p.value hdiv), W1p.value q⟫_ℝ := by
  let B : Opens Euclid3 := ⟨ball (0 : Euclid3) R, isOpen_ball⟩
  have hstep : ∀ j : Fin 3,
      ⟪t⁻¹ • (W1p.value (rotVec t w j) - W1p.value (w j)),
        w1pPartialDerivL (Ω := B) j q⟫_ℝ =
      -⟪t⁻¹ • (w1pPartialDerivL (Ω := B) j (rotVec t w j) -
        w1pPartialDerivL (Ω := B) j (w j)), W1p.value q⟫_ℝ := fun j ↦ by
    have hmem : rotVec t w j - w j ∈ w1p0Submodule volume B 2 :=
      (w1p0Submodule volume B 2).sub_mem (rotVec_mem_w1p0 t hw j) (hw j)
    have hibp := inner_value_w1pPartialDerivL_eq_neg j hmem q
    have hv_sub : W1p.value (rotVec t w j - w j) =
        W1p.value (rotVec t w j) - W1p.value (w j) := by
      simp only [← W1p.valueL_apply, map_sub]
    rw [hv_sub, map_sub] at hibp
    rw [inner_smul_left, inner_smul_left, conj_trivial, hibp]
    ring
  simp_rw [hstep, Finset.sum_neg_distrib, ← sum_inner, ← Finset.smul_sum, Finset.sum_sub_distrib,
    sum_w1pPartialDerivL_rotVec t hdiv_eq, hdiv_eq]

private lemma tendsto_sum_inner_rotVec_sub_grad {R : ℝ} (hR : 0 < R)
    {w : Fin 3 → W1p volume ⟨ball (0 : Euclid3) R, isOpen_ball⟩ 2}
    (hw : ∀ j : Fin 3, w j ∈ w1p0Submodule volume ⟨ball (0 : Euclid3) R, isOpen_ball⟩ 2)
    (q : W1p volume ⟨ball (0 : Euclid3) R, isOpen_ball⟩ 2) :
    Tendsto (fun t : ℝ ↦
        ∑ j : Fin 3,
          ⟪t⁻¹ • (W1p.value (rotVec t w j) - W1p.value (w j)),
            w1pPartialDerivL (Ω := ⟨ball (0 : Euclid3) R, isOpen_ball⟩) j q⟫_ℝ)
      (𝓝[≠] 0)
      (𝓝 (-(∑ j : Fin 3,
        ⟪rotVecDriftL w j,
          w1pPartialDerivL (Ω := ⟨ball (0 : Euclid3) R, isOpen_ball⟩) j q⟫_ℝ))) := by
  let B : Opens Euclid3 := ⟨ball (0 : Euclid3) R, isOpen_ball⟩
  have hj : ∀ j : Fin 3, Tendsto (fun t : ℝ ↦
      ⟪t⁻¹ • (W1p.value (rotVec t w j) - W1p.value (w j)),
        w1pPartialDerivL (Ω := B) j q⟫_ℝ)
      (𝓝[≠] 0) (𝓝 (-⟪rotVecDriftL w j, w1pPartialDerivL (Ω := B) j q⟫_ℝ)) := fun j ↦ by
    have ht := (tendsto_inv_smul_rotVec_sub hR hw j).inner (𝕜 := ℝ)
      (tendsto_const_nhds (x := w1pPartialDerivL (Ω := B) j q))
    rwa [inner_neg_left] at ht
  have hsum_t := ((hj 0).add (hj 1)).add (hj 2)
  have hfn : (fun t : ℝ ↦ ∑ j : Fin 3,
      ⟪t⁻¹ • (W1p.value (rotVec t w j) - W1p.value (w j)),
        w1pPartialDerivL (Ω := B) j q⟫_ℝ) = fun t : ℝ ↦
      ⟪t⁻¹ • (W1p.value (rotVec t w 0) - W1p.value (w 0)), w1pPartialDerivL (Ω := B) 0 q⟫_ℝ +
      ⟪t⁻¹ • (W1p.value (rotVec t w 1) - W1p.value (w 1)), w1pPartialDerivL (Ω := B) 1 q⟫_ℝ +
      ⟪t⁻¹ • (W1p.value (rotVec t w 2) - W1p.value (w 2)), w1pPartialDerivL (Ω := B) 2 q⟫_ℝ :=
    funext fun t ↦ Fin.sum_univ_three _
  have hval : -(∑ j : Fin 3, ⟪rotVecDriftL w j, w1pPartialDerivL (Ω := B) j q⟫_ℝ) =
      -⟪rotVecDriftL w 0, w1pPartialDerivL (Ω := B) 0 q⟫_ℝ +
      -⟪rotVecDriftL w 1, w1pPartialDerivL (Ω := B) 1 q⟫_ℝ +
      -⟪rotVecDriftL w 2, w1pPartialDerivL (Ω := B) 2 q⟫_ℝ := by
    rw [Fin.sum_univ_three]; ring
  change Tendsto _ (𝓝[≠] 0) (𝓝 (-(∑ j : Fin 3,
    ⟪rotVecDriftL w j, w1pPartialDerivL (Ω := B) j q⟫_ℝ)))
  rw [hfn, hval]
  exact hsum_t

/-- **Exact Pressure Commutator Identity on $B_R$**: for $w \in H_0^1(B_R)^3$ with
$\mathrm{div}\, w = h_{\mathrm{div}} \in H_0^1(B_R)$ and any scalar pressure $q \in W^{1,2}(B_R)$,
$\sum_{j=0}^2 \langle (T^{\mathrm{rot}} w)_j, \partial_j q \rangle_{L^2(B_R)} =
\langle (e_1 \times x) \cdot \nabla h_{\mathrm{div}}, q \rangle_{L^2(B_R)}$. -/
theorem sum_inner_rotVecDrift_grad_eq_inner_div {R : ℝ} (hR : 0 < R)
    {w : Fin 3 → W1p volume ⟨ball (0 : Euclid3) R, isOpen_ball⟩ 2}
    (hw : ∀ j : Fin 3, w j ∈ w1p0Submodule volume ⟨ball (0 : Euclid3) R, isOpen_ball⟩ 2)
    {hdiv : W1p volume ⟨ball (0 : Euclid3) R, isOpen_ball⟩ 2}
    (hhdiv0 : hdiv ∈ w1p0Submodule volume ⟨ball (0 : Euclid3) R, isOpen_ball⟩ 2)
    (hdiv_eq : ∑ j : Fin 3, w1pPartialDerivL (Ω := ⟨ball (0 : Euclid3) R, isOpen_ball⟩) j (w j) =
      W1p.value hdiv)
    (q : W1p volume ⟨ball (0 : Euclid3) R, isOpen_ball⟩ 2) :
    ∑ j : Fin 3, ⟪rotVecDriftL w j,
        w1pPartialDerivL (Ω := ⟨ball (0 : Euclid3) R, isOpen_ball⟩) j q⟫_ℝ =
      ⟪rotScalarDerivL hdiv, W1p.value q⟫_ℝ := by
  have hL := (tendsto_sum_inner_rotVec_sub_grad hR hw q).congr
    (sum_inner_rotVec_sub_grad_eq hw hdiv_eq q)
  have hR' : Tendsto (fun t : ℝ ↦
      -⟪t⁻¹ • (W1p.value (rotScalar R t hdiv) - W1p.value hdiv), W1p.value q⟫_ℝ)
      (𝓝[≠] 0) (𝓝 (-⟪rotScalarDerivL hdiv, W1p.value q⟫_ℝ)) :=
    ((tendsto_inv_smul_rotScalar_sub hR hhdiv0).inner
      (tendsto_const_nhds (x := W1p.value q))).neg
  linarith [tendsto_nhds_unique hL hR']

end AxialRotationGroup

end TauCeti.PDE
