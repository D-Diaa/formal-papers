/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.StokesOseenExterior.ResolventSpaces

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Rotating Heat Kernel, Rotations About $e_1$, and Heat Convolution

This module constructs the elementary harmonic-analysis primitives needed to derive far-field
$O(\|x\|^{-1})$ velocity decay for exterior $\lambda = 0$ rotating Stokes/Oseen solutions:

1. **Rotations about $e_1$ (`rotE1`, `rotE1C`) and 3D cross product (`crossVec3C`)**:
   linear isometries on $\mathbb{R}^3$ and $\mathbb{C}^3$, measure preservation, angular
   derivatives $\partial_\theta R(\theta) = e_1 \times R(\theta)$, bilinear transpose, and
   $SO(3)$ equivariance of `crossVec3C`.
2. **3D Heat Kernel (`heatKernel1`, `heatKernel3`, `gradHeatKernel3`)**:
   factorization into 1D Gaussians, unit mass $\int_{\mathbb{R}^3} K_t = 1$, rotation invariance,
   heat equation $\partial_t K_t = \Delta K_t$, $\|\nabla K_t\|_{L^1} \le 3 / \sqrt{\pi t}$,
   $\|\nabla K_t\|_{L^\infty} \le t^{-2}$, and elementary time-integral bounds
   $\int_0^\infty \|\nabla K_t(z)\|\,dt \le C_N \|z\|^{-2}$.
3. **Heat Convolution (`heatConv`)**:
   smoothness and derivatives of $K_t$, $\partial_t K_t = \Delta K_t$, and pointwise
   convergence $(K_t * f)(z) \to f(z)$ as $t \to 0^+$ for bounded continuous $f$.
-/

@[expose] public section

namespace TauCeti.PDE

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal

/-! ### Section 1: Rotations About $e_1$ and 3D Complex Cross Product -/

section RotationsAndCross

/-- Rotation of $\mathbb{R}^3$ about the $e_1$-axis by angle $\theta$:
$(x_0, x_1, x_2) \mapsto (x_0, \cos\theta\, x_1 - \sin\theta\, x_2,
\sin\theta\, x_1 + \cos\theta\, x_2)$. -/
noncomputable def rotE1 (θ : ℝ) : Euclid3 ≃ₗᵢ[ℝ] Euclid3 where
  toFun x := WithLp.toLp 2 fun j : Fin 3 ↦
    match j with
    | 0 => x 0
    | 1 => Real.cos θ * x 1 - Real.sin θ * x 2
    | 2 => Real.sin θ * x 1 + Real.cos θ * x 2
  map_add' x y := by ext j; fin_cases j <;> simp <;> ring
  map_smul' c x := by ext j; fin_cases j <;> simp <;> ring
  invFun x := WithLp.toLp 2 fun j : Fin 3 ↦
    match j with
    | 0 => x 0
    | 1 => Real.cos θ * x 1 + Real.sin θ * x 2
    | 2 => -Real.sin θ * x 1 + Real.cos θ * x 2
  left_inv x := by
    ext j
    have hcs := Real.sin_sq_add_cos_sq θ
    fin_cases j
    · rfl
    · change Real.cos θ * (Real.cos θ * x 1 - Real.sin θ * x 2) +
          Real.sin θ * (Real.sin θ * x 1 + Real.cos θ * x 2) = x 1
      linear_combination (x 1) * hcs
    · change -Real.sin θ * (Real.cos θ * x 1 - Real.sin θ * x 2) +
          Real.cos θ * (Real.sin θ * x 1 + Real.cos θ * x 2) = x 2
      linear_combination (x 2) * hcs
  right_inv x := by
    ext j
    have hcs := Real.sin_sq_add_cos_sq θ
    fin_cases j
    · rfl
    · change Real.cos θ * (Real.cos θ * x 1 + Real.sin θ * x 2) -
          Real.sin θ * (-Real.sin θ * x 1 + Real.cos θ * x 2) = x 1
      linear_combination (x 1) * hcs
    · change Real.sin θ * (Real.cos θ * x 1 + Real.sin θ * x 2) +
          Real.cos θ * (-Real.sin θ * x 1 + Real.cos θ * x 2) = x 2
      linear_combination (x 2) * hcs
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
    change x 0 ^ 2 + (Real.cos θ * x 1 - Real.sin θ * x 2) ^ 2 +
        (Real.sin θ * x 1 + Real.cos θ * x 2) ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2
    linear_combination (x 1 ^ 2 + x 2 ^ 2) * Real.sin_sq_add_cos_sq θ

/-- Zeroth coordinate of `rotE1 θ x`. -/
@[simp] lemma rotE1_zero (θ : ℝ) (x : Euclid3) : rotE1 θ x 0 = x 0 := rfl

/-- First coordinate of `rotE1 θ x`. -/
@[simp] lemma rotE1_one (θ : ℝ) (x : Euclid3) :
    rotE1 θ x 1 = Real.cos θ * x 1 - Real.sin θ * x 2 := rfl

/-- Second coordinate of `rotE1 θ x`. -/
@[simp] lemma rotE1_two (θ : ℝ) (x : Euclid3) :
    rotE1 θ x 2 = Real.sin θ * x 1 + Real.cos θ * x 2 := rfl

/-- Zero-angle rotation is the identity. -/
@[simp] lemma rotE1_zero_angle (x : Euclid3) : rotE1 0 x = x := by
  ext j; fin_cases j <;> simp

/-- Group composition law for `rotE1`. -/
@[simp] lemma rotE1_comp_apply (θ₁ θ₂ : ℝ) (x : Euclid3) :
    rotE1 θ₁ (rotE1 θ₂ x) = rotE1 (θ₁ + θ₂) x := by
  ext j
  fin_cases j
  · rfl
  · change Real.cos θ₁ * (Real.cos θ₂ * x 1 - Real.sin θ₂ * x 2) -
        Real.sin θ₁ * (Real.sin θ₂ * x 1 + Real.cos θ₂ * x 2) =
        Real.cos (θ₁ + θ₂) * x 1 - Real.sin (θ₁ + θ₂) * x 2
    rw [Real.cos_add, Real.sin_add]; ring
  · change Real.sin θ₁ * (Real.cos θ₂ * x 1 - Real.sin θ₂ * x 2) +
        Real.cos θ₁ * (Real.sin θ₂ * x 1 + Real.cos θ₂ * x 2) =
        Real.sin (θ₁ + θ₂) * x 1 + Real.cos (θ₁ + θ₂) * x 2
    rw [Real.cos_add, Real.sin_add]; ring

/-- Inverse of `rotE1 θ` is `rotE1 (-θ)`. -/
@[simp] lemma rotE1_symm_eq (θ : ℝ) : (rotE1 θ).symm = rotE1 (-θ) := by
  ext x j
  fin_cases j
  · rfl
  · change Real.cos θ * x 1 + Real.sin θ * x 2 = Real.cos (-θ) * x 1 - Real.sin (-θ) * x 2
    rw [Real.cos_neg, Real.sin_neg]; ring
  · change -Real.sin θ * x 1 + Real.cos θ * x 2 = Real.sin (-θ) * x 1 + Real.cos (-θ) * x 2
    rw [Real.cos_neg, Real.sin_neg]

/-- Lebesgue measure preservation of `rotE1 θ`. -/
theorem measurePreserving_rotE1 (θ : ℝ) :
    MeasurePreserving (rotE1 θ) volume volume :=
  (rotE1 θ).measurePreserving

/-- Angular derivative $\frac{d}{d\theta} R(\theta) x = e_1 \times (R(\theta) x)$. -/
theorem hasDerivAt_rotE1 (x : Euclid3) (θ : ℝ) :
    HasDerivAt (fun t ↦ rotE1 t x) (crossE1Euclid3 (rotE1 θ x)) θ := by
  let e0 : Euclid3 := EuclideanSpace.single 0 1
  let e1 : Euclid3 := EuclideanSpace.single 1 1
  let e2 : Euclid3 := EuclideanSpace.single 2 1
  have hrep (t : ℝ) : rotE1 t x =
      (x 0) • e0 + (Real.cos t * x 1 - Real.sin t * x 2) • e1 +
        (Real.sin t * x 1 + Real.cos t * x 2) • e2 := by
    ext j; fin_cases j <;> simp [e0, e1, e2]
  have hd1 : HasDerivAt (fun t : ℝ ↦ Real.cos t * x 1 - Real.sin t * x 2)
      (-Real.sin θ * x 1 - Real.cos θ * x 2) θ := by
    convert ((Real.hasDerivAt_cos θ).mul_const (x 1)).sub
      ((Real.hasDerivAt_sin θ).mul_const (x 2)) using 1
  have hd2 : HasDerivAt (fun t : ℝ ↦ Real.sin t * x 1 + Real.cos t * x 2)
      (Real.cos θ * x 1 - Real.sin θ * x 2) θ := by
    convert ((Real.hasDerivAt_sin θ).mul_const (x 1)).add
      ((Real.hasDerivAt_cos θ).mul_const (x 2)) using 1
    ring
  have hsum : HasDerivAt (fun t : ℝ ↦ (x 0) • e0 + (Real.cos t * x 1 - Real.sin t * x 2) • e1 +
      (Real.sin t * x 1 + Real.cos t * x 2) • e2)
      ((0 : Euclid3) + (-Real.sin θ * x 1 - Real.cos θ * x 2) • e1 +
        (Real.cos θ * x 1 - Real.sin θ * x 2) • e2) θ :=
    ((hasDerivAt_const θ ((x 0) • e0)).add (hd1.smul_const e1)).add (hd2.smul_const e2)
  convert hsum using 1
  · funext t; exact hrep t
  · ext j; fin_cases j <;> simp [e1, e2]; ring

/-- Commutation of `rotE1 θ` with `crossE1Euclid3`. -/
lemma rotE1_crossE1Euclid3 (θ : ℝ) (x : Euclid3) :
    rotE1 θ (crossE1Euclid3 x) = crossE1Euclid3 (rotE1 θ x) := by
  ext j; fin_cases j <;> simp <;> ring

/-- Complexified rotation of $\mathbb{C}^3$ about the $e_1$-axis by real angle $\theta$. -/
noncomputable def rotE1C (θ : ℝ) : Vec3C ≃ₗᵢ[ℂ] Vec3C where
  toFun v := WithLp.toLp 2 fun j : Fin 3 ↦
    match j with
    | 0 => v 0
    | 1 => (Real.cos θ : ℂ) * v 1 - (Real.sin θ : ℂ) * v 2
    | 2 => (Real.sin θ : ℂ) * v 1 + (Real.cos θ : ℂ) * v 2
  map_add' u v := by ext j; fin_cases j <;> simp <;> ring
  map_smul' c v := by ext j; fin_cases j <;> simp <;> ring
  invFun v := WithLp.toLp 2 fun j : Fin 3 ↦
    match j with
    | 0 => v 0
    | 1 => (Real.cos θ : ℂ) * v 1 + (Real.sin θ : ℂ) * v 2
    | 2 => -(Real.sin θ : ℂ) * v 1 + (Real.cos θ : ℂ) * v 2
  left_inv v := by
    ext j
    have hcs : ((Real.sin θ : ℂ) ^ 2 + (Real.cos θ : ℂ) ^ 2) = 1 := by
      exact_mod_cast Real.sin_sq_add_cos_sq θ
    fin_cases j
    · rfl
    · change (Real.cos θ : ℂ) * ((Real.cos θ : ℂ) * v 1 - (Real.sin θ : ℂ) * v 2) +
          (Real.sin θ : ℂ) * ((Real.sin θ : ℂ) * v 1 + (Real.cos θ : ℂ) * v 2) = v 1
      linear_combination (v 1) * hcs
    · change -(Real.sin θ : ℂ) * ((Real.cos θ : ℂ) * v 1 - (Real.sin θ : ℂ) * v 2) +
          (Real.cos θ : ℂ) * ((Real.sin θ : ℂ) * v 1 + (Real.cos θ : ℂ) * v 2) = v 2
      linear_combination (v 2) * hcs
  right_inv v := by
    ext j
    have hcs : ((Real.sin θ : ℂ) ^ 2 + (Real.cos θ : ℂ) ^ 2) = 1 := by
      exact_mod_cast Real.sin_sq_add_cos_sq θ
    fin_cases j
    · rfl
    · change (Real.cos θ : ℂ) * ((Real.cos θ : ℂ) * v 1 + (Real.sin θ : ℂ) * v 2) -
          (Real.sin θ : ℂ) * (-(Real.sin θ : ℂ) * v 1 + (Real.cos θ : ℂ) * v 2) = v 1
      linear_combination (v 1) * hcs
    · change (Real.sin θ : ℂ) * ((Real.cos θ : ℂ) * v 1 + (Real.sin θ : ℂ) * v 2) +
          (Real.cos θ : ℂ) * (-(Real.sin θ : ℂ) * v 1 + (Real.cos θ : ℂ) * v 2) = v 2
      linear_combination (v 2) * hcs
  norm_map' v := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_three]
    change ‖v 0‖ ^ 2 + ‖(Real.cos θ : ℂ) * v 1 - (Real.sin θ : ℂ) * v 2‖ ^ 2 +
        ‖(Real.sin θ : ℂ) * v 1 + (Real.cos θ : ℂ) * v 2‖ ^ 2 =
        ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 + ‖v 2‖ ^ 2
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re,
      Complex.sub_im, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
    linear_combination ((v 1).re ^ 2 + (v 1).im ^ 2 + (v 2).re ^ 2 + (v 2).im ^ 2) *
      Real.sin_sq_add_cos_sq θ

/-- Zeroth coordinate of `rotE1C θ v`. -/
@[simp] lemma rotE1C_zero (θ : ℝ) (v : Vec3C) : rotE1C θ v 0 = v 0 := rfl

/-- First coordinate of `rotE1C θ v`. -/
@[simp] lemma rotE1C_one (θ : ℝ) (v : Vec3C) :
    rotE1C θ v 1 = (Real.cos θ : ℂ) * v 1 - (Real.sin θ : ℂ) * v 2 := rfl

/-- Second coordinate of `rotE1C θ v`. -/
@[simp] lemma rotE1C_two (θ : ℝ) (v : Vec3C) :
    rotE1C θ v 2 = (Real.sin θ : ℂ) * v 1 + (Real.cos θ : ℂ) * v 2 := rfl

/-- Zero-angle complex rotation is the identity. -/
@[simp] lemma rotE1C_zero_angle (v : Vec3C) : rotE1C 0 v = v := by
  ext j; fin_cases j <;> simp

/-- Group composition law for `rotE1C`. -/
@[simp] lemma rotE1C_comp_apply (θ₁ θ₂ : ℝ) (v : Vec3C) :
    rotE1C θ₁ (rotE1C θ₂ v) = rotE1C (θ₁ + θ₂) v := by
  ext j
  fin_cases j
  · rfl
  · change (Real.cos θ₁ : ℂ) * ((Real.cos θ₂ : ℂ) * v 1 - (Real.sin θ₂ : ℂ) * v 2) -
        (Real.sin θ₁ : ℂ) * ((Real.sin θ₂ : ℂ) * v 1 + (Real.cos θ₂ : ℂ) * v 2) =
        (Real.cos (θ₁ + θ₂) : ℂ) * v 1 - (Real.sin (θ₁ + θ₂) : ℂ) * v 2
    rw [Real.cos_add, Real.sin_add]; push_cast; ring
  · change (Real.sin θ₁ : ℂ) * ((Real.cos θ₂ : ℂ) * v 1 - (Real.sin θ₂ : ℂ) * v 2) +
        (Real.cos θ₁ : ℂ) * ((Real.sin θ₂ : ℂ) * v 1 + (Real.cos θ₂ : ℂ) * v 2) =
        (Real.sin (θ₁ + θ₂) : ℂ) * v 1 + (Real.cos (θ₁ + θ₂) : ℂ) * v 2
    rw [Real.cos_add, Real.sin_add]; push_cast; ring

/-- Bilinear transpose law $\sum_j u_j (R(\theta) v)_j = \sum_j (R(-\theta) u)_j v_j$. -/
theorem sum_mul_rotE1C (θ : ℝ) (u v : Vec3C) :
    ∑ j : Fin 3, u j * rotE1C θ v j = ∑ j : Fin 3, rotE1C (-θ) u j * v j := by
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [rotE1C_zero, rotE1C_one, rotE1C_two, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
  ring

/-- Angular derivative $\frac{d}{d\theta} R_{\mathbb{C}}(\theta) v =
e_1 \times (R_{\mathbb{C}}(\theta) v)$ (as a real-variable derivative). -/
theorem hasDerivAt_rotE1C (v : Vec3C) (θ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ rotE1C t v) (crossE1Vec3C (rotE1C θ v)) θ := by
  let e0 : Vec3C := EuclideanSpace.single 0 1
  let e1 : Vec3C := EuclideanSpace.single 1 1
  let e2 : Vec3C := EuclideanSpace.single 2 1
  have hrep (t : ℝ) : rotE1C t v =
      (v 0) • e0 +
        (Real.cos t • ((v 1) • e1) - Real.sin t • ((v 2) • e1)) +
        (Real.sin t • ((v 1) • e2) + Real.cos t • ((v 2) • e2)) := by
    ext j
    fin_cases j <;> simp [e0, e1, e2, Complex.real_smul]
  have hd1 := ((Real.hasDerivAt_cos θ).smul_const ((v 1) • e1)).sub
    ((Real.hasDerivAt_sin θ).smul_const ((v 2) • e1))
  have hd2 := ((Real.hasDerivAt_sin θ).smul_const ((v 1) • e2)).add
    ((Real.hasDerivAt_cos θ).smul_const ((v 2) • e2))
  have hsum := ((hasDerivAt_const θ ((v 0) • e0)).add hd1).add hd2
  convert hsum using 1
  · funext t; exact hrep t
  · ext j; fin_cases j <;> simp [e1, e2, Complex.real_smul] <;> ring

/-- Embedding $\mathbb{R}^3 \hookrightarrow \mathbb{C}^3$ by casting each coordinate to
$\mathbb{C}$. -/
noncomputable def ofRealVec3 (x : Euclid3) : Vec3C :=
  WithLp.toLp 2 fun j : Fin 3 ↦ (x j : ℂ)

/-- Coordinate evaluation of `ofRealVec3`. -/
@[simp] lemma ofRealVec3_apply (x : Euclid3) (j : Fin 3) : ofRealVec3 x j = (x j : ℂ) := rfl

/-- `ofRealVec3` preserves Euclidean norm. -/
@[simp] lemma norm_ofRealVec3 (x : Euclid3) : ‖ofRealVec3 x‖ = ‖x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq]
  simp [ofRealVec3_apply]

/-- `ofRealVec3` intertwines `rotE1` and `rotE1C`. -/
@[simp] lemma ofRealVec3_rotE1 (θ : ℝ) (x : Euclid3) :
    ofRealVec3 (rotE1 θ x) = rotE1C θ (ofRealVec3 x) := by
  ext j; fin_cases j <;> simp

/-- `ofRealVec3` is real-linearly negated. -/
@[simp] lemma ofRealVec3_neg (x : Euclid3) : ofRealVec3 (-x) = -ofRealVec3 x := by
  ext j; simp

/-- Continuity of `ofRealVec3`. -/
theorem continuous_ofRealVec3 : Continuous ofRealVec3 :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦
    Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 _ j))

/-- Bilinear 3D cross product $a \times b \in \mathbb{C}^3$. -/
noncomputable def crossVec3C (a b : Vec3C) : Vec3C :=
  WithLp.toLp 2 fun j : Fin 3 ↦
    match j with
    | 0 => a 1 * b 2 - a 2 * b 1
    | 1 => a 2 * b 0 - a 0 * b 2
    | 2 => a 0 * b 1 - a 1 * b 0

/-- Zeroth coordinate of `crossVec3C a b`. -/
@[simp] lemma crossVec3C_zero (a b : Vec3C) : crossVec3C a b 0 = a 1 * b 2 - a 2 * b 1 := rfl

/-- First coordinate of `crossVec3C a b`. -/
@[simp] lemma crossVec3C_one (a b : Vec3C) : crossVec3C a b 1 = a 2 * b 0 - a 0 * b 2 := rfl

/-- Second coordinate of `crossVec3C a b`. -/
@[simp] lemma crossVec3C_two (a b : Vec3C) : crossVec3C a b 2 = a 0 * b 1 - a 1 * b 0 := rfl

/-- Antisymmetry of `crossVec3C`. -/
lemma crossVec3C_swap (a b : Vec3C) : crossVec3C a b = -crossVec3C b a := by
  ext j; fin_cases j <;> simp <;> ring

/-- Negation on the left of `crossVec3C`. -/
@[simp] lemma crossVec3C_neg_left (a b : Vec3C) : crossVec3C (-a) b = -crossVec3C a b := by
  ext j; fin_cases j <;> simp <;> ring

/-- Bilinear norm bound $\|a \times b\| \le 2 \|a\|\,\|b\|$. -/
theorem norm_crossVec3C_le (a b : Vec3C) : ‖crossVec3C a b‖ ≤ 2 * ‖a‖ * ‖b‖ := by
  have hsq : ‖crossVec3C a b‖ ^ 2 ≤ (2 * ‖a‖ * ‖b‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    have h0 : ‖crossVec3C a b 0‖ ^ 2 ≤ 2 * (‖a 1‖ ^ 2 * ‖b 2‖ ^ 2 + ‖a 2‖ ^ 2 * ‖b 1‖ ^ 2) := by
      have h1 : ‖a 1 * b 2 - a 2 * b 1‖ ≤ ‖a 1‖ * ‖b 2‖ + ‖a 2‖ * ‖b 1‖ := by
        simpa [norm_mul] using norm_sub_le (a 1 * b 2) (a 2 * b 1)
      have h2 : (‖a 1‖ * ‖b 2‖ + ‖a 2‖ * ‖b 1‖) ^ 2 ≤
          2 * (‖a 1‖ ^ 2 * ‖b 2‖ ^ 2 + ‖a 2‖ ^ 2 * ‖b 1‖ ^ 2) := by
        nlinarith [sq_nonneg (‖a 1‖ * ‖b 2‖ - ‖a 2‖ * ‖b 1‖)]
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity) |>.2 h1).trans h2
    have h1 : ‖crossVec3C a b 1‖ ^ 2 ≤ 2 * (‖a 2‖ ^ 2 * ‖b 0‖ ^ 2 + ‖a 0‖ ^ 2 * ‖b 2‖ ^ 2) := by
      have ha : ‖a 2 * b 0 - a 0 * b 2‖ ≤ ‖a 2‖ * ‖b 0‖ + ‖a 0‖ * ‖b 2‖ := by
        simpa [norm_mul] using norm_sub_le (a 2 * b 0) (a 0 * b 2)
      have hb : (‖a 2‖ * ‖b 0‖ + ‖a 0‖ * ‖b 2‖) ^ 2 ≤
          2 * (‖a 2‖ ^ 2 * ‖b 0‖ ^ 2 + ‖a 0‖ ^ 2 * ‖b 2‖ ^ 2) := by
        nlinarith [sq_nonneg (‖a 2‖ * ‖b 0‖ - ‖a 0‖ * ‖b 2‖)]
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity) |>.2 ha).trans hb
    have h2 : ‖crossVec3C a b 2‖ ^ 2 ≤ 2 * (‖a 0‖ ^ 2 * ‖b 1‖ ^ 2 + ‖a 1‖ ^ 2 * ‖b 0‖ ^ 2) := by
      have ha : ‖a 0 * b 1 - a 1 * b 0‖ ≤ ‖a 0‖ * ‖b 1‖ + ‖a 1‖ * ‖b 0‖ := by
        simpa [norm_mul] using norm_sub_le (a 0 * b 1) (a 1 * b 0)
      have hb : (‖a 0‖ * ‖b 1‖ + ‖a 1‖ * ‖b 0‖) ^ 2 ≤
          2 * (‖a 0‖ ^ 2 * ‖b 1‖ ^ 2 + ‖a 1‖ ^ 2 * ‖b 0‖ ^ 2) := by
        nlinarith [sq_nonneg (‖a 0‖ * ‖b 1‖ - ‖a 1‖ * ‖b 0‖)]
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity) |>.2 ha).trans hb
    have hna : ‖a‖ ^ 2 = ‖a 0‖ ^ 2 + ‖a 1‖ ^ 2 + ‖a 2‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    have hnb : ‖b‖ ^ 2 = ‖b 0‖ ^ 2 + ‖b 1‖ ^ 2 + ‖b 2‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    nlinarith [sq_nonneg (‖a 0‖ * ‖b 0‖), sq_nonneg (‖a 1‖ * ‖b 1‖), sq_nonneg (‖a 2‖ * ‖b 2‖),
      sq_nonneg ‖a‖, sq_nonneg ‖b‖]
  nlinarith [norm_nonneg (crossVec3C a b), mul_nonneg (norm_nonneg a) (norm_nonneg b)]

/-- Joint continuity of `crossVec3C`. -/
theorem continuous_crossVec3C : Continuous (fun p : Vec3C × Vec3C ↦ crossVec3C p.1 p.2) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ by
    fin_cases j
    · exact ((PiLp.continuous_apply 2 _ 1).comp continuous_fst |>.mul
        ((PiLp.continuous_apply 2 _ 2).comp continuous_snd)).sub
        ((PiLp.continuous_apply 2 _ 2).comp continuous_fst |>.mul
          ((PiLp.continuous_apply 2 _ 1).comp continuous_snd))
    · exact ((PiLp.continuous_apply 2 _ 2).comp continuous_fst |>.mul
        ((PiLp.continuous_apply 2 _ 0).comp continuous_snd)).sub
        ((PiLp.continuous_apply 2 _ 0).comp continuous_fst |>.mul
          ((PiLp.continuous_apply 2 _ 2).comp continuous_snd))
    · exact ((PiLp.continuous_apply 2 _ 0).comp continuous_fst |>.mul
        ((PiLp.continuous_apply 2 _ 1).comp continuous_snd)).sub
        ((PiLp.continuous_apply 2 _ 1).comp continuous_fst |>.mul
          ((PiLp.continuous_apply 2 _ 0).comp continuous_snd)))

/-- $SO(3)$-equivariance of `crossVec3C` under `rotE1C`. -/
theorem rotE1C_crossVec3C (θ : ℝ) (a b : Vec3C) :
    rotE1C θ (crossVec3C a b) = crossVec3C (rotE1C θ a) (rotE1C θ b) := by
  have hcs : ((Real.sin θ : ℂ) ^ 2 + (Real.cos θ : ℂ) ^ 2) = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq θ
  ext j
  fin_cases j
  · change a 1 * b 2 - a 2 * b 1 =
        ((Real.cos θ : ℂ) * a 1 - (Real.sin θ : ℂ) * a 2) *
          ((Real.sin θ : ℂ) * b 1 + (Real.cos θ : ℂ) * b 2) -
        ((Real.sin θ : ℂ) * a 1 + (Real.cos θ : ℂ) * a 2) *
          ((Real.cos θ : ℂ) * b 1 - (Real.sin θ : ℂ) * b 2)
    linear_combination (a 2 * b 1 - a 1 * b 2) * hcs
  · change (Real.cos θ : ℂ) * (a 2 * b 0 - a 0 * b 2) -
        (Real.sin θ : ℂ) * (a 0 * b 1 - a 1 * b 0) =
        ((Real.sin θ : ℂ) * a 1 + (Real.cos θ : ℂ) * a 2) * b 0 -
        a 0 * ((Real.sin θ : ℂ) * b 1 + (Real.cos θ : ℂ) * b 2)
    ring
  · change (Real.sin θ : ℂ) * (a 2 * b 0 - a 0 * b 2) +
        (Real.cos θ : ℂ) * (a 0 * b 1 - a 1 * b 0) =
        a 0 * ((Real.cos θ : ℂ) * b 1 - (Real.sin θ : ℂ) * b 2) -
        ((Real.cos θ : ℂ) * a 1 - (Real.sin θ : ℂ) * a 2) * b 0
    ring

/-- Bilinear cyclic scalar triple product
$\sum_j a_j (b \times c)_j = \sum_j (a \times b)_j c_j$. -/
theorem sum_mul_crossVec3C (a b c : Vec3C) :
    ∑ j : Fin 3, a j * crossVec3C b c j = ∑ j : Fin 3, crossVec3C a b j * c j := by
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [crossVec3C_zero, crossVec3C_one, crossVec3C_two]; ring

/-- Continuous linear map $b \mapsto a \times b$ on `Vec3C`. -/
noncomputable def crossVec3CLeftCLM (a : Vec3C) : Vec3C →L[ℂ] Vec3C :=
  LinearMap.toContinuousLinearMap
    { toFun := crossVec3C a
      map_add' := fun x y ↦ by ext j; fin_cases j <;> simp <;> ring
      map_smul' := fun c x ↦ by ext j; fin_cases j <;> simp <;> ring }

/-- Evaluation of `crossVec3CLeftCLM`. -/
@[simp] lemma crossVec3CLeftCLM_apply (a b : Vec3C) : crossVec3CLeftCLM a b = crossVec3C a b := rfl

end RotationsAndCross

/-! ### Section 2: 3D Heat Kernel and Elementary Integral Bounds -/

section HeatKernel3D

/-- 1D heat kernel $K_{1D}(t, s) = (4\pi t)^{-1/2} \exp(-s^2 / (4 t))$ for $t > 0$. -/
noncomputable def heatKernel1 (t s : ℝ) : ℝ :=
  (Real.sqrt (4 * Real.pi * t))⁻¹ * Real.exp (-(s ^ 2) / (4 * t))

/-- 3D heat kernel $K_t(z) = \prod_{k=0}^2 K_{1D}(t, z_k) =
(4\pi t)^{-3/2} \exp(-\|z\|^2 / (4 t))$. -/
noncomputable def heatKernel3 (t : ℝ) (z : Euclid3) : ℝ :=
  ((4 * Real.pi * t) * Real.sqrt (4 * Real.pi * t))⁻¹ * Real.exp (-(‖z‖ ^ 2) / (4 * t))

/-- Spatial gradient $\nabla_z K_t(z) = -(2 t)^{-1} K_t(z) z \in \mathbb{R}^3$. -/
noncomputable def gradHeatKernel3 (t : ℝ) (z : Euclid3) : Euclid3 :=
  (-(1 / (2 * t)) * heatKernel3 t z) • z

/-- Positivity of `heatKernel1 t s` for $t > 0$. -/
lemma heatKernel1_pos {t : ℝ} (ht : 0 < t) (s : ℝ) : 0 < heatKernel1 t s := by
  unfold heatKernel1; positivity

/-- Positivity of `heatKernel3 t z` for $t > 0$. -/
lemma heatKernel3_pos {t : ℝ} (ht : 0 < t) (z : Euclid3) : 0 < heatKernel3 t z := by
  unfold heatKernel3; positivity

/-- Nonnegativity of `heatKernel3 t z` for $t > 0$. -/
lemma heatKernel3_nonneg {t : ℝ} (ht : 0 < t) (z : Euclid3) : 0 ≤ heatKernel3 t z :=
  (heatKernel3_pos ht z).le

/-- Factorization of `heatKernel3` into the product of three 1D heat kernels. -/
lemma heatKernel3_eq_prod {t : ℝ} (ht : 0 < t) (z : Euclid3) :
    heatKernel3 t z = ∏ k : Fin 3, heatKernel1 t (z k) := by
  rw [Fin.prod_univ_three]
  unfold heatKernel3 heatKernel1
  have hnz : ‖z‖ ^ 2 = z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [Real.norm_eq_abs, sq_abs]
  rw [hnz]
  have hexp : Real.exp (-(z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2) / (4 * t)) =
      Real.exp (-(z 0 ^ 2) / (4 * t)) * Real.exp (-(z 1 ^ 2) / (4 * t)) *
        Real.exp (-(z 2 ^ 2) / (4 * t)) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hfac : ((4 * Real.pi * t) * Real.sqrt (4 * Real.pi * t))⁻¹ =
      (Real.sqrt (4 * Real.pi * t))⁻¹ * (Real.sqrt (4 * Real.pi * t))⁻¹ *
        (Real.sqrt (4 * Real.pi * t))⁻¹ := by
    have hs : Real.sqrt (4 * Real.pi * t) ≠ 0 := by positivity
    have hsq : Real.sqrt (4 * Real.pi * t) ^ 2 = 4 * Real.pi * t := Real.sq_sqrt (by positivity)
    field_simp [hs]
    linear_combination hsq
  rw [hexp, hfac]; ring

/-- Rotation invariance of `heatKernel3`. -/
@[simp] lemma heatKernel3_rotE1 (t θ : ℝ) (z : Euclid3) :
    heatKernel3 t (rotE1 θ z) = heatKernel3 t z := by
  simp [heatKernel3]

/-- Even symmetry of `heatKernel3`. -/
@[simp] lemma heatKernel3_neg (t : ℝ) (z : Euclid3) :
    heatKernel3 t (-z) = heatKernel3 t z := by
  simp [heatKernel3]

/-- Odd symmetry of `gradHeatKernel3`. -/
@[simp] lemma gradHeatKernel3_neg (t : ℝ) (z : Euclid3) :
    gradHeatKernel3 t (-z) = -gradHeatKernel3 t z := by
  simp [gradHeatKernel3]

/-- Rotation equivariance of `gradHeatKernel3`. -/
@[simp] lemma gradHeatKernel3_rotE1 (t θ : ℝ) (z : Euclid3) :
    gradHeatKernel3 t (rotE1 θ z) = rotE1 θ (gradHeatKernel3 t z) := by
  simp [gradHeatKernel3]

/-- Norm formula for `gradHeatKernel3`. -/
lemma norm_gradHeatKernel3 {t : ℝ} (ht : 0 < t) (z : Euclid3) :
    ‖gradHeatKernel3 t z‖ = (1 / (2 * t)) * heatKernel3 t z * ‖z‖ := by
  rw [gradHeatKernel3, norm_smul, Real.norm_eq_abs, neg_mul, abs_neg,
    abs_of_pos (mul_pos (by positivity) (heatKernel3_pos ht z))]

/-- Unit integral of the 1D heat kernel. -/
theorem integral_heatKernel1 {t : ℝ} (ht : 0 < t) : ∫ s : ℝ, heatKernel1 t s = 1 := by
  unfold heatKernel1
  rw [integral_const_mul]
  have h1 : (fun s : ℝ ↦ Real.exp (-(s ^ 2) / (4 * t))) =
      fun s : ℝ ↦ Real.exp (-(1 / (4 * t)) * s ^ 2) := by
    ext s; congr 1; ring
  rw [h1, integral_gaussian (1 / (4 * t))]
  have h2 : Real.pi / (1 / (4 * t)) = 4 * Real.pi * t := by field_simp
  rw [h2, inv_mul_cancel₀ (by positivity)]

/-- Integrability of the 1D heat kernel. -/
theorem integrable_heatKernel1 {t : ℝ} (ht : 0 < t) : Integrable (heatKernel1 t) := by
  have h1 : heatKernel1 t =
      fun s : ℝ ↦ (Real.sqrt (4 * Real.pi * t))⁻¹ * Real.exp (-(1 / (4 * t)) * s ^ 2) := by
    ext s; unfold heatKernel1; congr 2; ring
  rw [h1]
  exact (integrable_exp_neg_mul_sq (by positivity)).const_mul _

/-- Helper to evaluate product integrals on `Euclid3`. -/
theorem integral_euclid3_prod (f : Fin 3 → ℝ → ℝ) :
    ∫ z : Euclid3, ∏ k : Fin 3, f k (z k) = ∏ k : Fin 3, ∫ s : ℝ, f k s := by
  have hmp := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).symm
  have h := hmp.integral_comp' (g := fun z : Euclid3 ↦ ∏ k : Fin 3, f k (z k))
  rw [← h]
  have hvol : (volume : Measure (Fin 3 → ℝ)) = Measure.pi fun _ : Fin 3 ↦ (volume : Measure ℝ) :=
    MeasureTheory.volume_pi
  rw [hvol]
  simpa using integral_fintype_prod_eq_prod f

/-- Helper for integrability of product functions on `Euclid3`. -/
theorem integrable_euclid3_prod {f : Fin 3 → ℝ → ℝ} (hf : ∀ k : Fin 3, Integrable (f k)) :
    Integrable (fun z : Euclid3 ↦ ∏ k : Fin 3, f k (z k)) := by
  have hmp := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).symm
  have hiff := hmp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)
    (g := fun z : Euclid3 ↦ ∏ k : Fin 3, f k (z k))
  refine hiff.1 ?_
  have hvol : (volume : Measure (Fin 3 → ℝ)) = Measure.pi fun _ : Fin 3 ↦ (volume : Measure ℝ) :=
    MeasureTheory.volume_pi
  rw [hvol]
  have hpi : Integrable (fun x : Fin 3 → ℝ ↦ ∏ k : Fin 3, f k (x k))
      (Measure.pi fun _ : Fin 3 ↦ (volume : Measure ℝ)) :=
    Integrable.fintype_prod hf
  exact hpi

/-- Integrability of `heatKernel3 t` on $\mathbb{R}^3$. -/
theorem integrable_heatKernel3 {t : ℝ} (ht : 0 < t) : Integrable (heatKernel3 t) := by
  have heq : heatKernel3 t = fun z : Euclid3 ↦ ∏ k : Fin 3, heatKernel1 t (z k) :=
    funext (heatKernel3_eq_prod ht)
  rw [heq]
  exact integrable_euclid3_prod fun _ ↦ integrable_heatKernel1 ht

/-- Unit mass $\int_{\mathbb{R}^3} K_t(z)\,dz = 1$ for $t > 0$. -/
theorem integral_heatKernel3 {t : ℝ} (ht : 0 < t) : ∫ z : Euclid3, heatKernel3 t z = 1 := by
  simp_rw [heatKernel3_eq_prod ht]
  rw [integral_euclid3_prod]
  simp [integral_heatKernel1 ht]

/-- Pointwise $L^\infty$ bound for `heatKernel3`. -/
lemma heatKernel3_le {t : ℝ} (ht : 0 < t) (z : Euclid3) :
    heatKernel3 t z ≤ ((4 * Real.pi * t) * Real.sqrt (4 * Real.pi * t))⁻¹ := by
  unfold heatKernel3
  have hexp : Real.exp (-(‖z‖ ^ 2) / (4 * t)) ≤ 1 :=
    Real.exp_le_one_iff.2
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg _)) (by positivity))
  exact mul_le_of_le_one_right (by positivity) hexp

/-- Elementary exponential decay $e^{-a} \le 6 / a^3$ for $a > 0$. -/
lemma exp_neg_le_six_div_cube {a : ℝ} (ha : 0 < a) :
    Real.exp (-a) ≤ 6 / a ^ 3 := by
  have h1 : a ^ 3 / 6 ≤ Real.exp a := by
    have h := Real.sum_le_exp_of_nonneg ha.le 4
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial, pow_zero, Nat.cast_one, div_one, pow_one] at h
    norm_num at h
    nlinarith [sq_nonneg a]
  rw [Real.exp_neg, le_div_iff₀ (pow_pos ha 3), inv_mul_eq_div, div_le_iff₀ (Real.exp_pos a)]
  linarith

/-- Elementary exponential decay $u e^{-u} \le 1$ for $u \in \mathbb{R}$. -/
lemma mul_exp_neg_le_one (u : ℝ) : u * Real.exp (-u) ≤ 1 := by
  rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos u), one_mul]
  linarith [Real.add_one_le_exp u]

/-- Elementary exponential decay $a^n / n! \le e^a$ specialized to $n = 4$:
$e^{-a} \le 24 / a^4$ for $a > 0$. -/
lemma exp_neg_le_24_div_pow4 {a : ℝ} (ha : 0 < a) :
    Real.exp (-a) ≤ 24 / a ^ 4 := by
  have h1 : a ^ 4 / 24 ≤ Real.exp a := by
    have h := Real.sum_le_exp_of_nonneg ha.le 5
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial, pow_zero, Nat.cast_one, div_one, pow_one] at h
    norm_num at h
    nlinarith [sq_nonneg a, pow_nonneg ha.le 3]
  rw [Real.exp_neg, le_div_iff₀ (pow_pos ha 4), inv_mul_eq_div, div_le_iff₀ (Real.exp_pos a)]
  linarith

/-- Integrability of $s \mapsto |s| K_{1D}(t, s)$ and explicit bound
$\int_{\mathbb{R}} |s| K_{1D}(t, s)\,ds = 2 \sqrt{t / \pi}$. -/
theorem integral_abs_mul_heatKernel1 {t : ℝ} (ht : 0 < t) :
    Integrable (fun s : ℝ ↦ |s| * heatKernel1 t s) ∧
      ∫ s : ℝ, |s| * heatKernel1 t s = 2 * Real.sqrt t / Real.sqrt Real.pi := by
  have hd (s : ℝ) : HasDerivAt (fun u : ℝ ↦ -(2 * t) * Real.exp (-(u ^ 2) / (4 * t)))
      (s * Real.exp (-(s ^ 2) / (4 * t))) s := by
    have h1 : HasDerivAt (fun u : ℝ ↦ -(u ^ 2) / (4 * t)) (-(2 * s) / (4 * t)) s := by
      convert ((hasDerivAt_pow 2 s).neg).div_const (4 * t) using 1
      simp
    convert (h1.exp).const_mul (-(2 * t)) using 1
    field_simp [ht.ne']; ring
  have htend : Tendsto (fun u : ℝ ↦ -(2 * t) * Real.exp (-(u ^ 2) / (4 * t))) atTop (𝓝 0) := by
    have harg : Tendsto (fun u : ℝ ↦ -(u ^ 2) / (4 * t)) atTop atBot := by
      have hsq : Tendsto (fun u : ℝ ↦ u ^ 2) atTop atTop :=
        tendsto_pow_atTop (by norm_num : 2 ≠ 0)
      have hneg : Tendsto (fun u : ℝ ↦ -(u ^ 2)) atTop atBot :=
        tendsto_neg_atTop_atBot.comp hsq
      simpa only [div_eq_mul_inv] using hneg.atBot_mul_const (by positivity : (0 : ℝ) < (4 * t)⁻¹)
    simpa using (Real.tendsto_exp_atBot.comp harg).const_mul (-(2 * t))
  have hint_pos : IntegrableOn (fun s : ℝ ↦ s * Real.exp (-(s ^ 2) / (4 * t))) (Ioi 0) := by
    refine integrableOn_Ioi_deriv_of_nonneg' (fun s _ ↦ hd s)
      (fun s hs ↦ mul_nonneg (le_of_lt hs) (Real.exp_pos _).le) htend
  have heval_pos : ∫ s in Ioi (0 : ℝ), s * Real.exp (-(s ^ 2) / (4 * t)) = 2 * t := by
    have h := integral_Ioi_of_hasDerivAt_of_tendsto' (fun s _ ↦ hd s) hint_pos htend
    simpa using h
  have hint_abs : Integrable (fun s : ℝ ↦ |s| * Real.exp (-(s ^ 2) / (4 * t))) := by
    have h1 : IntegrableOn (fun s : ℝ ↦ |s| * Real.exp (-(s ^ 2) / (4 * t))) (Ioi 0) :=
      hint_pos.congr_fun (fun s hs ↦ by rw [abs_of_pos hs]) measurableSet_Ioi
    have h2 : IntegrableOn (fun s : ℝ ↦ |s| * Real.exp (-(s ^ 2) / (4 * t))) (Iic 0) := by
      have hneg := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
        (f := fun s : ℝ ↦ |s| * Real.exp (-(s ^ 2) / (4 * t)))
        (MeasurableEquiv.neg ℝ).measurableEmbedding (s := Ioi 0)
      have hpre : (Neg.neg ⁻¹' Ioi (0 : ℝ)) = Iio 0 := by ext s; simp
      rw [hpre] at hneg
      have hIio : IntegrableOn (fun s : ℝ ↦ |s| * Real.exp (-(s ^ 2) / (4 * t))) (Iio 0) :=
        (hneg.mpr h1).congr_fun (fun s _ ↦ by simp) measurableSet_Iio
      exact hIio.congr_set_ae Iio_ae_eq_Iic.symm
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
    exact h2.union h1
  have heval_abs : ∫ s : ℝ, |s| * Real.exp (-(s ^ 2) / (4 * t)) = 4 * t := by
    rw [← setIntegral_univ, ← Iic_union_Ioi (a := (0 : ℝ)),
      setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        hint_abs.integrableOn hint_abs.integrableOn]
    have hpos : ∫ s in Ioi (0 : ℝ), |s| * Real.exp (-(s ^ 2) / (4 * t)) = 2 * t := by
      rw [setIntegral_congr_fun measurableSet_Ioi (fun s hs ↦ by rw [abs_of_pos hs]), heval_pos]
    have hneg : ∫ s in Iic (0 : ℝ), |s| * Real.exp (-(s ^ 2) / (4 * t)) = 2 * t := by
      rw [← setIntegral_congr_set Iio_ae_eq_Iic]
      have hchg : ∫ s in Iio (0 : ℝ), |s| * Real.exp (-(s ^ 2) / (4 * t)) =
          ∫ s in Ioi (0 : ℝ), |s| * Real.exp (-(s ^ 2) / (4 * t)) := by
        have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
        have hpre : (Neg.neg ⁻¹' Ioi (0 : ℝ)) = Iio 0 := by ext s; simp
        have hcomp := hmp.setIntegral_preimage_emb (MeasurableEquiv.neg ℝ).measurableEmbedding
          (fun s : ℝ ↦ |s| * Real.exp (-(s ^ 2) / (4 * t))) (Ioi 0)
        rw [hpre] at hcomp
        simpa using hcomp
      rw [hchg, hpos]
    linarith
  refine ⟨?_, ?_⟩
  · have heq : (fun s : ℝ ↦ |s| * heatKernel1 t s) =
        fun s : ℝ ↦ (Real.sqrt (4 * Real.pi * t))⁻¹ * (|s| * Real.exp (-(s ^ 2) / (4 * t))) := by
      ext s; unfold heatKernel1; ring
    rw [heq]
    exact hint_abs.const_mul _
  · have heq : (fun s : ℝ ↦ |s| * heatKernel1 t s) =
        fun s : ℝ ↦ (Real.sqrt (4 * Real.pi * t))⁻¹ * (|s| * Real.exp (-(s ^ 2) / (4 * t))) := by
      ext s; unfold heatKernel1; ring
    rw [heq, integral_const_mul, heval_abs]
    have h4 : Real.sqrt (4 * Real.pi * t) = 2 * Real.sqrt Real.pi * Real.sqrt t := by
      rw [show 4 * Real.pi * t = 2 ^ 2 * Real.pi * t by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
        Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    rw [h4]
    have hsqt : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
    have hst : Real.sqrt t ≠ 0 := by positivity
    have hsp : Real.sqrt Real.pi ≠ 0 := by positivity
    field_simp [hst, hsp]
    nlinarith [hsqt]

/-- $L^1$ integrability and bound $\|\nabla K_t\|_{L^1} \le 3 / \sqrt{\pi t}$ for $t > 0$. -/
theorem integrable_gradHeatKernel3 {t : ℝ} (ht : 0 < t) :
    Integrable (gradHeatKernel3 t) ∧
      ∫ z : Euclid3, ‖gradHeatKernel3 t z‖ ≤ 3 / Real.sqrt (Real.pi * t) := by
  have h1 := integral_abs_mul_heatKernel1 ht
  have hk := integrable_heatKernel1 ht
  have hint_j (j : Fin 3) :
      Integrable (fun z : Euclid3 ↦ |z j| * heatKernel3 t z) ∧
        ∫ z : Euclid3, |z j| * heatKernel3 t z = 2 * Real.sqrt t / Real.sqrt Real.pi := by
    let g : Fin 3 → ℝ → ℝ := fun k s ↦ if k = j then |s| * heatKernel1 t s else heatKernel1 t s
    have hprod (z : Euclid3) : |z j| * heatKernel3 t z = ∏ k : Fin 3, g k (z k) := by
      rw [heatKernel3_eq_prod ht, Fin.prod_univ_three, Fin.prod_univ_three]
      fin_cases j <;> simp [g] <;> ring
    have hg_int (k : Fin 3) : Integrable (g k) := by
      by_cases hkj : k = j
      · subst hkj; simpa [g] using h1.1
      · simpa [g, hkj] using hk
    refine ⟨(integrable_euclid3_prod hg_int).congr (ae_of_all _ fun z ↦ (hprod z).symm), ?_⟩
    simp_rw [hprod]
    rw [integral_euclid3_prod, Fin.prod_univ_three]
    fin_cases j <;> simp [g, h1.2, integral_heatKernel1 ht]
  have hsum_int : Integrable (fun z : Euclid3 ↦
      (1 / (2 * t)) * ∑ j : Fin 3, |z j| * heatKernel3 t z) :=
    (integrable_finsetSum Finset.univ fun j _ ↦ (hint_j j).1).const_mul _
  have hpt (z : Euclid3) :
      ‖gradHeatKernel3 t z‖ ≤ (1 / (2 * t)) * ∑ j : Fin 3, |z j| * heatKernel3 t z := by
    have hnorm : ‖z‖ ≤ ∑ j : Fin 3, |z j| := by
      have hsq : ‖z‖ ^ 2 ≤ (∑ j : Fin 3, |z j|) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_three]
        simp only [Real.norm_eq_abs]
        nlinarith [abs_nonneg (z 0), abs_nonneg (z 1), abs_nonneg (z 2)]
      nlinarith [norm_nonneg z, Finset.sum_nonneg (s := Finset.univ) fun j _ ↦ abs_nonneg (z j)]
    have hk_nn : 0 ≤ (1 / (2 * t)) * heatKernel3 t z :=
      mul_nonneg (by positivity) (heatKernel3_nonneg ht z)
    calc ‖gradHeatKernel3 t z‖
        = (1 / (2 * t)) * heatKernel3 t z * ‖z‖ := norm_gradHeatKernel3 ht z
      _ ≤ (1 / (2 * t)) * heatKernel3 t z * ∑ j : Fin 3, |z j| :=
          mul_le_mul_of_nonneg_left hnorm hk_nn
      _ = (1 / (2 * t)) * ((∑ j : Fin 3, |z j|) * heatKernel3 t z) := by ring
      _ = (1 / (2 * t)) * ∑ j : Fin 3, |z j| * heatKernel3 t z := by rw [Finset.sum_mul]
  have hcont : Continuous (gradHeatKernel3 t) := by
    unfold gradHeatKernel3 heatKernel3
    exact ((continuous_const.mul (continuous_const.mul
      (Real.continuous_exp.comp (((continuous_norm.pow 2).neg).div_const _)))).smul continuous_id)
  have hint_g : Integrable (gradHeatKernel3 t) :=
    hsum_int.mono' hcont.aestronglyMeasurable (ae_of_all _ hpt)
  refine ⟨hint_g, ?_⟩
  calc ∫ z : Euclid3, ‖gradHeatKernel3 t z‖
      ≤ ∫ z : Euclid3, (1 / (2 * t)) * ∑ j : Fin 3, |z j| * heatKernel3 t z :=
        integral_mono hint_g.norm hsum_int hpt
    _ = (1 / (2 * t)) * ∑ j : Fin 3, ∫ z : Euclid3, |z j| * heatKernel3 t z := by
        rw [integral_const_mul, integral_finsetSum Finset.univ fun j _ ↦ (hint_j j).1]
    _ = (1 / (2 * t)) * (3 * (2 * Real.sqrt t / Real.sqrt Real.pi)) := by
        simp_rw [(hint_j _).2]; simp
    _ = 3 / Real.sqrt (Real.pi * t) := by
        rw [Real.sqrt_mul Real.pi_pos.le]
        have hsqt : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
        have hst : Real.sqrt t ≠ 0 := by positivity
        have hsp : Real.sqrt Real.pi ≠ 0 := by positivity
        field_simp [hst, hsp]
        nlinarith [hsqt]

/-- Pointwise $L^\infty$ bound $\|\nabla K_t(z)\| \le t^{-2}$ for $t > 0$, $z \in \mathbb{R}^3$. -/
theorem norm_gradHeatKernel3_le_inv_sq {t : ℝ} (ht : 0 < t) (z : Euclid3) :
    ‖gradHeatKernel3 t z‖ ≤ t⁻¹ ^ 2 := by
  rw [norm_gradHeatKernel3 ht, heatKernel3]
  have hu : ‖z‖ / (2 * Real.sqrt t) * Real.exp (-(‖z‖ ^ 2) / (4 * t)) ≤ 1 := by
    have hsq : (‖z‖ / (2 * Real.sqrt t)) ^ 2 = ‖z‖ ^ 2 / (4 * t) := by
      rw [div_pow, mul_pow, Real.sq_sqrt ht.le]; ring
    have h1 : ‖z‖ / (2 * Real.sqrt t) ≤ Real.exp (‖z‖ ^ 2 / (4 * t)) := by
      have h2 : 1 + ‖z‖ ^ 2 / (4 * t) ≤ Real.exp (‖z‖ ^ 2 / (4 * t)) := by
        linarith [Real.add_one_le_exp (‖z‖ ^ 2 / (4 * t))]
      have h3 : ‖z‖ / (2 * Real.sqrt t) ≤ 1 + (‖z‖ / (2 * Real.sqrt t)) ^ 2 := by
        nlinarith [sq_nonneg (‖z‖ / (2 * Real.sqrt t) - 1)]
      linarith [hsq]
    rw [neg_div, Real.exp_neg, ← div_eq_mul_inv]
    exact (div_le_one (Real.exp_pos _)).2 h1
  have hpi : (1 : ℝ) ≤ 4 * Real.pi := by linarith [Real.pi_gt_three]
  have hsqrt4pi : (1 : ℝ) ≤ Real.sqrt (4 * Real.pi) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hpi
  have h1 : 1 / (2 * t) * ((4 * Real.pi * t * Real.sqrt (4 * Real.pi * t))⁻¹ *
      Real.exp (-(‖z‖ ^ 2) / (4 * t))) * ‖z‖ =
      ((4 * Real.pi * Real.sqrt (4 * Real.pi))⁻¹ * t⁻¹ ^ 2) *
        (‖z‖ / (2 * Real.sqrt t) * Real.exp (-(‖z‖ ^ 2) / (4 * t))) := by
    rw [show 4 * Real.pi * t = (4 * Real.pi) * t by ring,
      Real.sqrt_mul (by positivity)]
    have h1n : Real.sqrt t ≠ 0 := by positivity
    have h2n : Real.sqrt (4 * Real.pi) ≠ 0 := by positivity
    have h3n : (4 * Real.pi : ℝ) ≠ 0 := by positivity
    field_simp [h1n, h2n, h3n, ht.ne']
  rw [h1]
  have hc : (4 * Real.pi * Real.sqrt (4 * Real.pi))⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by nlinarith)
  calc ((4 * Real.pi * Real.sqrt (4 * Real.pi))⁻¹ * t⁻¹ ^ 2) *
        (‖z‖ / (2 * Real.sqrt t) * Real.exp (-(‖z‖ ^ 2) / (4 * t)))
      ≤ ((4 * Real.pi * Real.sqrt (4 * Real.pi))⁻¹ * t⁻¹ ^ 2) * 1 :=
        mul_le_mul_of_nonneg_left hu (by positivity)
    _ ≤ 1 * t⁻¹ ^ 2 := by
        rw [mul_one]
        exact mul_le_mul_of_nonneg_right hc (by positivity)
    _ = t⁻¹ ^ 2 := one_mul _

/-- Elementary split-interval bound for time integrals of the heat-kernel gradient:
for any $r > 0$ and $c > 0$,
$\int_0^\infty r \cdot t^{-5/2} \exp(-c r^2 / t)\,dt \le (6 / c^3 + 2 / 3) r^{-2}$. -/
theorem integrableOn_and_integral_heatGrad_time {r c : ℝ} (hr : 0 < r) (hc : 0 < c) :
    IntegrableOn (fun t : ℝ ↦ r * (t ^ 2 * Real.sqrt t)⁻¹ * Real.exp (-(c * r ^ 2 / t))) (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), r * (t ^ 2 * Real.sqrt t)⁻¹ * Real.exp (-(c * r ^ 2 / t)) ≤
        (6 / c ^ 3 + 2 / 3) * r ^ (-2 : ℤ) := by
  let f : ℝ → ℝ := fun t ↦ r * (t ^ 2 * Real.sqrt t)⁻¹ * Real.exp (-(c * r ^ 2 / t))
  have hf_nn : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ f t := fun t ht ↦ by
    have ht0 : 0 < t := ht
    dsimp only [f]; positivity
  have hf_cont : ContinuousOn f (Ioi 0) := by
    refine ContinuousOn.mul (continuousOn_const.mul ?_) ?_
    · refine ContinuousOn.inv₀ ((continuousOn_pow 2).mul Real.continuous_sqrt.continuousOn) ?_
      intro t ht; have ht0 : 0 < t := ht; positivity
    · exact Real.continuous_exp.comp_continuousOn
        ((continuousOn_const.div continuousOn_id fun t ht ↦ ne_of_gt ht).neg)
  -- Region 1: `t ∈ Ioc 0 (r ^ 2)` where `f t ≤ (6 / c^3) * r^{-5} * √t`.
  have hbd1 : ∀ t ∈ Ioc (0 : ℝ) (r ^ 2), f t ≤ (6 / c ^ 3) * r ^ (-5 : ℤ) * Real.sqrt t := by
    intro t ht
    have ht0 : 0 < t := ht.1
    have hexp := exp_neg_le_six_div_cube (a := c * r ^ 2 / t) (by positivity)
    have hcalc : r * (t ^ 2 * Real.sqrt t)⁻¹ * (6 / (c * r ^ 2 / t) ^ 3) =
        (6 / c ^ 3) * r ^ (-5 : ℤ) * Real.sqrt t := by
      rw [zpow_neg, show (5 : ℤ) = ((5 : ℕ) : ℤ) from rfl, zpow_natCast]
      have hst : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht0.le
      have h1 : Real.sqrt t ≠ 0 := by positivity
      field_simp [ht0.ne', hr.ne', hc.ne', h1]
      nlinarith [hst]
    exact (mul_le_mul_of_nonneg_left hexp (by positivity)).trans_eq hcalc
  have hint1 : IntegrableOn f (Ioc 0 (r ^ 2)) := by
    have hdom : IntegrableOn (fun t : ℝ ↦ (6 / c ^ 3) * r ^ (-5 : ℤ) * Real.sqrt t)
        (Ioc 0 (r ^ 2)) :=
      ((Real.continuous_sqrt.continuousOn.integrableOn_compact isCompact_Icc).mono_set
        Ioc_subset_Icc_self).const_mul _
    exact hdom.mono'
      ((hf_cont.mono (fun _ (ht : _ ∈ Ioc (0 : ℝ) (r ^ 2)) ↦ ht.1)).aestronglyMeasurable
        measurableSet_Ioc)
      ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun t ht ↦ by
        rw [Real.norm_of_nonneg (hf_nn t ht.1)]; exact hbd1 t ht))
  have hle1 : ∫ t in Ioc (0 : ℝ) (r ^ 2), f t ≤ (6 / c ^ 3) * r ^ (-2 : ℤ) := by
    have hdom_const : IntegrableOn (fun _ : ℝ ↦ (6 / c ^ 3) * r ^ (-5 : ℤ) * r) (Ioc 0 (r ^ 2)) :=
      integrableOn_const (by simp)
    have h1 : ∫ t in Ioc (0 : ℝ) (r ^ 2), f t ≤
        ∫ _ in Ioc (0 : ℝ) (r ^ 2), (6 / c ^ 3) * r ^ (-5 : ℤ) * r := by
      refine setIntegral_mono_on hint1 hdom_const measurableSet_Ioc fun t ht ↦ ?_
      refine (hbd1 t ht).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      calc Real.sqrt t ≤ Real.sqrt (r ^ 2) := Real.sqrt_le_sqrt ht.2
        _ = r := Real.sqrt_sq hr.le
    refine h1.trans_eq ?_
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (sq_nonneg r), sub_zero]
    rw [zpow_neg, zpow_neg, show (5 : ℤ) = ((5 : ℕ) : ℤ) from rfl,
      show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, zpow_natCast]
    field_simp [hr.ne', hc.ne']
  -- Region 2: `t ∈ Ioi (r ^ 2)` where `f t ≤ r * t ^ (-5 / 2 : ℝ)`.
  have hbd2 : ∀ t ∈ Ioi (r ^ 2), f t ≤ r * t ^ (-(5 / 2 : ℝ)) := by
    intro t ht
    have ht0 : 0 < t := lt_trans (sq_pos_of_pos hr) ht
    have hexp : Real.exp (-(c * r ^ 2 / t)) ≤ 1 :=
      Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
    have hpow : (t ^ 2 * Real.sqrt t)⁻¹ = t ^ (-(5 / 2 : ℝ)) := by
      rw [Real.rpow_neg ht0.le, Real.sqrt_eq_rpow,
        show (5 / 2 : ℝ) = (2 : ℕ) + (1 / 2 : ℝ) by norm_num,
        Real.rpow_add ht0, Real.rpow_natCast]
    rw [← hpow]
    exact mul_le_of_le_one_right (by positivity) hexp
  have hrpow_int : IntegrableOn (fun t : ℝ ↦ r * t ^ (-(5 / 2 : ℝ))) (Ioi (r ^ 2)) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-(5 / 2 : ℝ)) < -1) (sq_pos_of_pos hr)).const_mul r
  have hint2 : IntegrableOn f (Ioi (r ^ 2)) :=
    hrpow_int.mono'
      (hf_cont.mono (fun _ ht ↦ lt_trans (sq_pos_of_pos hr) ht) |>.aestronglyMeasurable
        measurableSet_Ioi)
      ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t ht ↦ by
        rw [Real.norm_of_nonneg (hf_nn t (lt_trans (sq_pos_of_pos hr) ht))]; exact hbd2 t ht))
  have hle2 : ∫ t in Ioi (r ^ 2), f t ≤ (2 / 3 : ℝ) * r ^ (-2 : ℤ) := by
    have h1 : ∫ t in Ioi (r ^ 2), f t ≤ ∫ t in Ioi (r ^ 2), r * t ^ (-(5 / 2 : ℝ)) :=
      setIntegral_mono_on hint2 hrpow_int measurableSet_Ioi hbd2
    refine h1.trans_eq ?_
    rw [integral_const_mul,
      integral_Ioi_rpow_of_lt (by norm_num : (-(5 / 2 : ℝ)) < -1) (sq_pos_of_pos hr)]
    have hpow : (r ^ 2) ^ (-(5 / 2 : ℝ) + 1) = r ^ (-3 : ℤ) := by
      rw [show (-(5 / 2 : ℝ) + 1) = -(3 / 2 : ℝ) by norm_num,
        ← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le]
      norm_num
    rw [hpow, zpow_neg, zpow_neg, show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl,
      show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, zpow_natCast]
    field_simp [hr.ne']
    norm_num
  have hunion : Ioi (0 : ℝ) = Ioc 0 (r ^ 2) ∪ Ioi (r ^ 2) :=
    (Ioc_union_Ioi_eq_Ioi (sq_nonneg r)).symm
  have hint : IntegrableOn f (Ioi 0) := by
    rw [hunion]; exact hint1.union hint2
  refine ⟨hint, ?_⟩
  rw [hunion, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hint1 hint2]
  linarith

/-- Universal constant $C_N$ for the Biot–Savart kernel bound $\|N(z)\| \le C_N \|z\|^{-2}$. -/
noncomputable def biotSavartConst : ℝ := 400

/-- Time integrability and $\|z\|^{-2}$ bound for $\int_0^\infty \|\nabla K_t(z)\|\,dt$
($z \ne 0$). -/
theorem integrableOn_and_integral_norm_gradHeatKernel3 {z : Euclid3} (hz : z ≠ 0) :
    IntegrableOn (fun t : ℝ ↦ gradHeatKernel3 t z) (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), ‖gradHeatKernel3 t z‖ ≤ biotSavartConst * ‖z‖ ^ (-2 : ℤ) := by
  have hr : 0 < ‖z‖ := norm_pos_iff.2 hz
  obtain ⟨hint_dom, hle_dom⟩ :=
    integrableOn_and_integral_heatGrad_time hr (c := 1 / 4) (by norm_num)
  have hpt : ∀ t ∈ Ioi (0 : ℝ),
      ‖gradHeatKernel3 t z‖ ≤
        ‖z‖ * (t ^ 2 * Real.sqrt t)⁻¹ * Real.exp (-((1 / 4 : ℝ) * ‖z‖ ^ 2 / t)) := by
    intro t ht
    have ht0 : 0 < t := ht
    rw [norm_gradHeatKernel3 ht0, heatKernel3]
    have h4pi : (1 : ℝ) ≤ 4 * Real.pi := by linarith [Real.pi_gt_three]
    have hs4pi : (1 : ℝ) ≤ Real.sqrt (4 * Real.pi) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt h4pi
    have hexp_eq : -(‖z‖ ^ 2) / (4 * t) = -((1 / 4 : ℝ) * ‖z‖ ^ 2 / t) := by ring
    rw [hexp_eq]
    have hfac : 1 / (2 * t) * (4 * Real.pi * t * Real.sqrt (4 * Real.pi * t))⁻¹ ≤
        (t ^ 2 * Real.sqrt t)⁻¹ := by
      rw [show 4 * Real.pi * t = (4 * Real.pi) * t by ring,
        Real.sqrt_mul (by positivity)]
      have h1 : 1 / (2 * t) * (4 * Real.pi * t * (Real.sqrt (4 * Real.pi) * Real.sqrt t))⁻¹ =
          (2 * (4 * Real.pi) * Real.sqrt (4 * Real.pi))⁻¹ * (t ^ 2 * Real.sqrt t)⁻¹ := by
        have hst : Real.sqrt t ≠ 0 := by positivity
        have hsp : Real.sqrt (4 * Real.pi) ≠ 0 := by positivity
        have h4p : (4 * Real.pi : ℝ) ≠ 0 := by positivity
        field_simp [ht0.ne', hst, hsp, h4p]
      rw [h1]
      have hc : (2 * (4 * Real.pi) * Real.sqrt (4 * Real.pi))⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (by nlinarith)
      simpa using mul_le_mul_of_nonneg_right hc (by positivity : (0 : ℝ) ≤ (t ^ 2 * Real.sqrt t)⁻¹)
    calc 1 / (2 * t) * ((4 * Real.pi * t * Real.sqrt (4 * Real.pi * t))⁻¹ *
          Real.exp (-((1 / 4 : ℝ) * ‖z‖ ^ 2 / t))) * ‖z‖
        = ‖z‖ * (1 / (2 * t) * (4 * Real.pi * t * Real.sqrt (4 * Real.pi * t))⁻¹) *
            Real.exp (-((1 / 4 : ℝ) * ‖z‖ ^ 2 / t)) := by ring
      _ ≤ ‖z‖ * (t ^ 2 * Real.sqrt t)⁻¹ * Real.exp (-((1 / 4 : ℝ) * ‖z‖ ^ 2 / t)) := by
          gcongr
  have hcont : ContinuousOn (fun t : ℝ ↦ gradHeatKernel3 t z) (Ioi 0) := by
    have hc1 : ContinuousOn (fun t : ℝ ↦ -(1 / (2 * t))) (Ioi 0) :=
      (continuousOn_const.div (continuousOn_const.mul continuousOn_id)
        fun t ht ↦ mul_ne_zero two_ne_zero (ne_of_gt ht)).neg
    have hc2 : ContinuousOn (fun t : ℝ ↦ ((4 * Real.pi * t) * Real.sqrt (4 * Real.pi * t))⁻¹)
        (Ioi 0) := by
      refine ContinuousOn.inv₀ ((continuousOn_const.mul continuousOn_id).mul
        (Real.continuous_sqrt.comp_continuousOn (continuousOn_const.mul continuousOn_id))) ?_
      intro t ht
      have ht0 : 0 < t := ht
      exact mul_ne_zero (by positivity) (Real.sqrt_ne_zero'.2 (by positivity))
    have hc3 : ContinuousOn (fun t : ℝ ↦ Real.exp (-(‖z‖ ^ 2) / (4 * t))) (Ioi 0) :=
      Real.continuous_exp.comp_continuousOn
        (continuousOn_const.div (continuousOn_const.mul continuousOn_id)
          fun t ht ↦ mul_ne_zero (by norm_num) (ne_of_gt ht))
    exact (hc1.mul (hc2.mul hc3)).smul continuousOn_const
  have hint_g : IntegrableOn (fun t : ℝ ↦ gradHeatKernel3 t z) (Ioi 0) :=
    hint_dom.mono' (hcont.aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ hpt))
  refine ⟨hint_g, ?_⟩
  calc ∫ t in Ioi (0 : ℝ), ‖gradHeatKernel3 t z‖
      ≤ ∫ t in Ioi (0 : ℝ),
          ‖z‖ * (t ^ 2 * Real.sqrt t)⁻¹ * Real.exp (-((1 / 4 : ℝ) * ‖z‖ ^ 2 / t)) :=
        setIntegral_mono_on hint_g.norm hint_dom measurableSet_Ioi hpt
    _ ≤ (6 / (1 / 4 : ℝ) ^ 3 + 2 / 3) * ‖z‖ ^ (-2 : ℤ) := hle_dom
    _ ≤ biotSavartConst * ‖z‖ ^ (-2 : ℤ) := by
        unfold biotSavartConst; gcongr; norm_num

/-- Uniform far-field bound for $\int_0^\infty \|\nabla K_t(R(\omega t) y - x)\|\,dt$ when
$\|x\| \le \|y\| / 2$ ($y \ne 0$). -/
theorem integral_norm_gradHeatKernel3_rot_far {y x : Euclid3} (hy : y ≠ 0)
    (hxy : ‖x‖ ≤ ‖y‖ / 2) (om : ℝ) :
    IntegrableOn (fun t : ℝ ↦ ‖gradHeatKernel3 t (rotE1 (om * t) y - x)‖) (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), ‖gradHeatKernel3 t (rotE1 (om * t) y - x)‖ ≤
        40000 * ‖y‖ ^ (-2 : ℤ) := by
  have hr : 0 < ‖y‖ := norm_pos_iff.2 hy
  obtain ⟨hint_dom, hle_dom⟩ :=
    integrableOn_and_integral_heatGrad_time hr (c := 1 / 16) (by norm_num)
  have hpt : ∀ t ∈ Ioi (0 : ℝ),
      ‖gradHeatKernel3 t (rotE1 (om * t) y - x)‖ ≤
        (3 / 2 : ℝ) * (‖y‖ * (t ^ 2 * Real.sqrt t)⁻¹ *
          Real.exp (-((1 / 16 : ℝ) * ‖y‖ ^ 2 / t))) := by
    intro t ht
    have ht0 : 0 < t := ht
    set w := rotE1 (om * t) y - x
    have hw_lo : ‖y‖ / 2 ≤ ‖w‖ := by
      have h1 : ‖rotE1 (om * t) y‖ - ‖x‖ ≤ ‖w‖ := norm_sub_norm_le _ _
      simp only [LinearIsometryEquiv.norm_map] at h1
      linarith
    have hw_hi : ‖w‖ ≤ 3 / 2 * ‖y‖ := by
      calc ‖w‖ ≤ ‖rotE1 (om * t) y‖ + ‖x‖ := norm_sub_le _ _
        _ = ‖y‖ + ‖x‖ := by simp
        _ ≤ 3 / 2 * ‖y‖ := by linarith
    rw [norm_gradHeatKernel3 ht0, heatKernel3]
    have hexp_le : Real.exp (-(‖w‖ ^ 2) / (4 * t)) ≤ Real.exp (-((1 / 16 : ℝ) * ‖y‖ ^ 2 / t)) := by
      apply Real.exp_le_exp.2
      have hsq : (‖y‖ / 2) ^ 2 ≤ ‖w‖ ^ 2 := pow_le_pow_left₀ (by positivity) hw_lo 2
      have hdiv : (1 / 16 : ℝ) * ‖y‖ ^ 2 / t ≤ ‖w‖ ^ 2 / (4 * t) := by
        rw [div_le_div_iff₀ ht0 (by positivity)]
        nlinarith
      rw [neg_div]
      linarith
    have h4pi : (1 : ℝ) ≤ 4 * Real.pi := by linarith [Real.pi_gt_three]
    have hs4pi : (1 : ℝ) ≤ Real.sqrt (4 * Real.pi) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt h4pi
    have hfac : 1 / (2 * t) * (4 * Real.pi * t * Real.sqrt (4 * Real.pi * t))⁻¹ ≤
        (t ^ 2 * Real.sqrt t)⁻¹ := by
      rw [show 4 * Real.pi * t = (4 * Real.pi) * t by ring,
        Real.sqrt_mul (by positivity)]
      have h1 : 1 / (2 * t) * (4 * Real.pi * t * (Real.sqrt (4 * Real.pi) * Real.sqrt t))⁻¹ =
          (2 * (4 * Real.pi) * Real.sqrt (4 * Real.pi))⁻¹ * (t ^ 2 * Real.sqrt t)⁻¹ := by
        have hst : Real.sqrt t ≠ 0 := by positivity
        have hsp : Real.sqrt (4 * Real.pi) ≠ 0 := by positivity
        have h4p : (4 * Real.pi : ℝ) ≠ 0 := by positivity
        field_simp [ht0.ne', hst, hsp, h4p]
      rw [h1]
      have hc : (2 * (4 * Real.pi) * Real.sqrt (4 * Real.pi))⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (by nlinarith)
      simpa using mul_le_mul_of_nonneg_right hc (by positivity : (0 : ℝ) ≤ (t ^ 2 * Real.sqrt t)⁻¹)
    calc 1 / (2 * t) * ((4 * Real.pi * t * Real.sqrt (4 * Real.pi * t))⁻¹ *
          Real.exp (-(‖w‖ ^ 2) / (4 * t))) * ‖w‖
        = ‖w‖ * (1 / (2 * t) * (4 * Real.pi * t * Real.sqrt (4 * Real.pi * t))⁻¹) *
            Real.exp (-(‖w‖ ^ 2) / (4 * t)) := by ring
      _ ≤ (3 / 2 * ‖y‖) * (t ^ 2 * Real.sqrt t)⁻¹ *
            Real.exp (-((1 / 16 : ℝ) * ‖y‖ ^ 2 / t)) := by
          gcongr
      _ = (3 / 2 : ℝ) * (‖y‖ * (t ^ 2 * Real.sqrt t)⁻¹ *
            Real.exp (-((1 / 16 : ℝ) * ‖y‖ ^ 2 / t))) := by ring
  have hcont_rot : Continuous (fun t : ℝ ↦ rotE1 (om * t) y - x) := by
    have h1 : Continuous (fun t : ℝ ↦ rotE1 (om * t) y) := by
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ ?_)
      fin_cases j
      · exact continuous_const
      · exact ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul
          continuous_const).sub ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).mul
          continuous_const)
      · exact ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).mul
          continuous_const).add ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul
          continuous_const)
    exact h1.sub continuous_const
  have hcont : ContinuousOn (fun t : ℝ ↦ ‖gradHeatKernel3 t (rotE1 (om * t) y - x)‖) (Ioi 0) := by
    refine ContinuousOn.norm ?_
    have hc1 : ContinuousOn (fun t : ℝ ↦ -(1 / (2 * t))) (Ioi 0) :=
      (continuousOn_const.div (continuousOn_const.mul continuousOn_id)
        fun t ht ↦ mul_ne_zero two_ne_zero (ne_of_gt ht)).neg
    have hc2 : ContinuousOn (fun t : ℝ ↦ ((4 * Real.pi * t) * Real.sqrt (4 * Real.pi * t))⁻¹)
        (Ioi 0) := by
      refine ContinuousOn.inv₀ ((continuousOn_const.mul continuousOn_id).mul
        (Real.continuous_sqrt.comp_continuousOn (continuousOn_const.mul continuousOn_id))) ?_
      intro t ht
      have ht0 : 0 < t := ht
      exact mul_ne_zero (by positivity) (Real.sqrt_ne_zero'.2 (by positivity))
    have hc3 : ContinuousOn
        (fun t : ℝ ↦ Real.exp (-(‖rotE1 (om * t) y - x‖ ^ 2) / (4 * t))) (Ioi 0) :=
      Real.continuous_exp.comp_continuousOn
        (((hcont_rot.continuousOn.norm.pow 2).neg).div
          (continuousOn_const.mul continuousOn_id)
          fun t ht ↦ mul_ne_zero (by norm_num) (ne_of_gt ht))
    exact (hc1.mul (hc2.mul hc3)).smul hcont_rot.continuousOn
  have hint_g : IntegrableOn (fun t : ℝ ↦ ‖gradHeatKernel3 t (rotE1 (om * t) y - x)‖) (Ioi 0) :=
    (hint_dom.const_mul (3 / 2 : ℝ)).mono' (hcont.aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t ht ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hpt t ht))
  refine ⟨hint_g, ?_⟩
  calc ∫ t in Ioi (0 : ℝ), ‖gradHeatKernel3 t (rotE1 (om * t) y - x)‖
      ≤ ∫ t in Ioi (0 : ℝ), (3 / 2 : ℝ) * (‖y‖ * (t ^ 2 * Real.sqrt t)⁻¹ *
          Real.exp (-((1 / 16 : ℝ) * ‖y‖ ^ 2 / t))) :=
        setIntegral_mono_on hint_g (hint_dom.const_mul _) measurableSet_Ioi hpt
    _ = (3 / 2 : ℝ) * ∫ t in Ioi (0 : ℝ), ‖y‖ * (t ^ 2 * Real.sqrt t)⁻¹ *
          Real.exp (-((1 / 16 : ℝ) * ‖y‖ ^ 2 / t)) := integral_const_mul _ _
    _ ≤ (3 / 2 : ℝ) * ((6 / (1 / 16 : ℝ) ^ 3 + 2 / 3) * ‖y‖ ^ (-2 : ℤ)) :=
        mul_le_mul_of_nonneg_left hle_dom (by norm_num)
    _ ≤ 40000 * ‖y‖ ^ (-2 : ℤ) := by
        rw [← mul_assoc]; gcongr; norm_num

/-- Global integrability of the decaying weight $x \mapsto (1 + \|x\|^2)^{-3}$ on $\mathbb{R}^3$. -/
theorem integrable_inv_one_add_norm_sq_cube :
    Integrable (fun x : Euclid3 ↦ ((1 + ‖x‖ ^ 2) ^ 3)⁻¹) := by
  have h1d : Integrable (fun s : ℝ ↦ (1 + s ^ 2)⁻¹) := integrable_inv_one_add_sq
  have hprod : Integrable (fun x : Euclid3 ↦ ∏ k : Fin 3, (1 + x k ^ 2)⁻¹) :=
    integrable_euclid3_prod fun _ ↦ h1d
  have hcont : Continuous (fun x : Euclid3 ↦ ((1 + ‖x‖ ^ 2) ^ 3)⁻¹) :=
    Continuous.inv₀ ((continuous_const.add (continuous_norm.pow 2)).pow 3) (fun x ↦ by positivity)
  refine hprod.mono' hcont.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity), Fin.prod_univ_three, ← mul_inv, ← mul_inv]
  refine inv_anti₀ (by positivity) ?_
  have hsq : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [Real.norm_eq_abs, sq_abs]
  rw [hsq, pow_three]
  have h0 : 1 + x 0 ^ 2 ≤ 1 + (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) := by
    nlinarith [sq_nonneg (x 1), sq_nonneg (x 2)]
  have h1 : 1 + x 1 ^ 2 ≤ 1 + (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) := by
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 2)]
  have h2 : 1 + x 2 ^ 2 ≤ 1 + (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) := by
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  calc (1 + x 0 ^ 2) * (1 + x 1 ^ 2) * (1 + x 2 ^ 2)
      ≤ (1 + (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2)) * (1 + (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2)) *
          (1 + (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2)) := by
        gcongr
    _ = (1 + (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2)) *
          ((1 + (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2)) * (1 + (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2))) := by
        ring

end HeatKernel3D

/-! ### Section 3: Heat-Kernel Calculus, Heat Convolution, and Biot–Savart Kernel -/

section HeatCalculusAndBiotSavart

/-- Smoothness of $z \mapsto K_t(z)$ for fixed $t \in \mathbb{R}$. -/
theorem contDiff_heatKernel3 (t : ℝ) : ContDiff ℝ ∞ (heatKernel3 t) := by
  have hnsq_eq : (fun z : Euclid3 ↦ ‖z‖ ^ 2) = fun z ↦ z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 := by
    ext z; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [Real.norm_eq_abs, sq_abs]
  have hnsq : ContDiff ℝ ∞ (fun z : Euclid3 ↦ ‖z‖ ^ 2) := by
    rw [hnsq_eq]
    have hp (k : Fin 3) : ContDiff ℝ ∞ (fun z : Euclid3 ↦ z k ^ 2) :=
      ((EuclideanSpace.proj k : Euclid3 →L[ℝ] ℝ).contDiff).pow 2
    exact ((hp 0).add (hp 1)).add (hp 2)
  have harg : ContDiff ℝ ∞ (fun z : Euclid3 ↦ -(‖z‖ ^ 2) / (4 * t)) := by
    have : (fun z : Euclid3 ↦ -(‖z‖ ^ 2) / (4 * t)) = fun z ↦ (-(4 * t)⁻¹) * (‖z‖ ^ 2) := by
      ext z; ring
    rw [this]; exact contDiff_const.mul hnsq
  unfold heatKernel3
  exact contDiff_const.mul (Real.contDiff_exp.comp harg)

/-- First partial derivative $\partial_k K_t(z) = (\nabla K_t(z))_k$ for $t > 0$. -/
theorem partialDerivReal_heatKernel3 {t : ℝ} (ht : 0 < t) (k : Fin 3) (z : Euclid3) :
    partialDerivReal k (heatKernel3 t) z = gradHeatKernel3 t z k := by
  have hp_fd (j : Fin 3) : HasFDerivAt (fun x : Euclid3 ↦ x j ^ 2)
      ((2 * z j) • (EuclideanSpace.proj j : Euclid3 →L[ℝ] ℝ)) z := by
    have h := ((EuclideanSpace.proj j : Euclid3 →L[ℝ] ℝ).hasFDerivAt (x := z)).pow 2
    simpa [mul_comm] using h
  have hnsq_eq : (fun x : Euclid3 ↦ ‖x‖ ^ 2) = fun x ↦ x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
    ext x; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [Real.norm_eq_abs, sq_abs]
  let L : Euclid3 →L[ℝ] ℝ :=
    (2 * z 0) • (EuclideanSpace.proj 0 : Euclid3 →L[ℝ] ℝ) +
    (2 * z 1) • (EuclideanSpace.proj 1 : Euclid3 →L[ℝ] ℝ) +
    (2 * z 2) • (EuclideanSpace.proj 2 : Euclid3 →L[ℝ] ℝ)
  have hd_nsq : HasFDerivAt (fun x : Euclid3 ↦ ‖x‖ ^ 2) L z := by
    rw [hnsq_eq]; exact ((hp_fd 0).add (hp_fd 1)).add (hp_fd 2)
  have hd_arg : HasFDerivAt (fun x : Euclid3 ↦ -(‖x‖ ^ 2) / (4 * t)) ((-(4 * t)⁻¹) • L) z := by
    have h := hd_nsq.const_mul (-(4 * t)⁻¹)
    convert h using 1
    funext x; ring
  have hd_k : HasFDerivAt (heatKernel3 t)
      (((4 * Real.pi * t * Real.sqrt (4 * Real.pi * t))⁻¹ *
        Real.exp (-(‖z‖ ^ 2) / (4 * t)) * (-(4 * t)⁻¹)) • L) z := by
    unfold heatKernel3
    have h := (hd_arg.exp).const_mul ((4 * Real.pi * t * Real.sqrt (4 * Real.pi * t))⁻¹)
    convert h using 1
    ext v
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    ring
  rw [partialDerivReal_apply, hd_k.fderiv]
  have hL_eval : L (EuclideanSpace.single k 1) = 2 * z k := by
    dsimp only [L]
    fin_cases k <;> simp [EuclideanSpace.proj, EuclideanSpace.single]
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hL_eval,
    gradHeatKernel3, PiLp.smul_apply, heatKernel3]
  field_simp [ht.ne']
  ring

/-- Second partial derivative $\partial_m \partial_k K_t(z)$ for $t > 0$. -/
theorem partialDerivReal_gradHeatKernel3 {t : ℝ} (ht : 0 < t) (m k : Fin 3) (z : Euclid3) :
    partialDerivReal m (fun x ↦ gradHeatKernel3 t x k) z =
      ((z m * z k) / (4 * t ^ 2) - (if m = k then 1 / (2 * t) else 0)) * heatKernel3 t z := by
  have heq : (fun x : Euclid3 ↦ gradHeatKernel3 t x k) =
      fun x ↦ (-(1 / (2 * t))) * (heatKernel3 t x * x k) := by
    ext x; simp [gradHeatKernel3]; ring
  rw [heq]
  have hd1 : DifferentiableAt ℝ (heatKernel3 t) z :=
    (contDiff_heatKernel3 t).differentiable (by simp) z
  have hd2 : HasFDerivAt (fun x : Euclid3 ↦ x k) (EuclideanSpace.proj k : Euclid3 →L[ℝ] ℝ) z :=
    (EuclideanSpace.proj k : Euclid3 →L[ℝ] ℝ).hasFDerivAt
  have hd_prod : HasFDerivAt (fun x : Euclid3 ↦ -(1 / (2 * t)) * (heatKernel3 t x * x k))
      ((-(1 / (2 * t))) • ((heatKernel3 t z) • (EuclideanSpace.proj k : Euclid3 →L[ℝ] ℝ) +
        (z k) • fderiv ℝ (heatKernel3 t) z)) z :=
    (hd1.hasFDerivAt.mul hd2).const_mul (-(1 / (2 * t)))
  rw [partialDerivReal_apply, hd_prod.fderiv]
  have hp1 : fderiv ℝ (heatKernel3 t) z (EuclideanSpace.single m 1) = gradHeatKernel3 t z m :=
    partialDerivReal_heatKernel3 ht m z
  have hp2 : (EuclideanSpace.proj k : Euclid3 →L[ℝ] ℝ) (EuclideanSpace.single m 1) =
      if m = k then 1 else 0 := by
    fin_cases m <;> fin_cases k <;> simp [EuclideanSpace.proj, EuclideanSpace.single]
  simp only [FunLike.coe_smul, add_apply, Pi.smul_apply, smul_eq_mul, hp1, hp2]
  simp only [gradHeatKernel3, PiLp.smul_apply, smul_eq_mul]
  split_ifs <;> field_simp [ht.ne'] <;> ring

/-- Time derivative of `heatKernel3`: $\partial_t K_t(z) = \Delta_z K_t(z)$ for $t > 0$. -/
theorem hasDerivAt_heatKernel3_time {t : ℝ} (ht : 0 < t) (z : Euclid3) :
    HasDerivAt (fun τ ↦ heatKernel3 τ z)
      ((‖z‖ ^ 2 / (4 * t ^ 2) - 3 / (2 * t)) * heatKernel3 t z) t := by
  have h1 : HasDerivAt (fun τ ↦ 4 * Real.pi * τ) (4 * Real.pi) t := by
    simpa using (hasDerivAt_id t).const_mul (4 * Real.pi)
  have hsq : HasDerivAt (fun τ ↦ Real.sqrt (4 * Real.pi * τ))
      (4 * Real.pi / (2 * Real.sqrt (4 * Real.pi * t))) t := by
    have hrp := h1.rpow_const (p := (1 / 2 : ℝ)) (Or.inl (by positivity : 4 * Real.pi * t ≠ 0))
    convert hrp using 1
    · funext τ; exact Real.sqrt_eq_rpow _
    · rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num,
        Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow]
      ring
  have hprod : HasDerivAt (fun τ ↦ (4 * Real.pi * τ) * Real.sqrt (4 * Real.pi * τ))
      (6 * Real.pi * Real.sqrt (4 * Real.pi * t)) t := by
    convert h1.mul hsq using 1
    have h4 : Real.sqrt (4 * Real.pi * t) ^ 2 = 4 * Real.pi * t := Real.sq_sqrt (by positivity)
    have hs : Real.sqrt (4 * Real.pi * t) ≠ 0 := by positivity
    field_simp [hs]
    rw [show Real.pi * 4 * t = 4 * Real.pi * t by ring]
    linear_combination 4 * h4
  have hinv : HasDerivAt (fun τ ↦ ((4 * Real.pi * τ) * Real.sqrt (4 * Real.pi * τ))⁻¹)
      (-(3 / (2 * t)) * ((4 * Real.pi * t) * Real.sqrt (4 * Real.pi * t))⁻¹) t := by
    convert hprod.inv (by positivity) using 1
    have hs : Real.sqrt (4 * Real.pi * t) ≠ 0 := by positivity
    have hp : (4 * Real.pi * t) ≠ 0 := by positivity
    field_simp [ht.ne', hs, hp]
    norm_num
  have harg : HasDerivAt (fun τ ↦ -(‖z‖ ^ 2) / (4 * τ)) (‖z‖ ^ 2 / (4 * t ^ 2)) t := by
    have hden : HasDerivAt (fun τ ↦ 4 * τ) 4 t := by simpa using (hasDerivAt_id t).const_mul 4
    convert (hasDerivAt_const t (-(‖z‖ ^ 2))).div hden (by positivity) using 1
    field_simp [ht.ne']; ring
  have hexp : HasDerivAt (fun τ ↦ Real.exp (-(‖z‖ ^ 2) / (4 * τ)))
      ((‖z‖ ^ 2 / (4 * t ^ 2)) * Real.exp (-(‖z‖ ^ 2) / (4 * t))) t := by
    simpa [mul_comm] using harg.exp
  unfold heatKernel3
  convert hinv.mul hexp using 1
  ring

/-- Spatial Laplacian equals the time derivative of `heatKernel3` for $t > 0$. -/
theorem sum_partialDerivReal_gradHeatKernel3 {t : ℝ} (ht : 0 < t) (z : Euclid3) :
    ∑ m : Fin 3, partialDerivReal m (fun x ↦ gradHeatKernel3 t x m) z =
      (‖z‖ ^ 2 / (4 * t ^ 2) - 3 / (2 * t)) * heatKernel3 t z := by
  simp_rw [partialDerivReal_gradHeatKernel3 ht]
  rw [Fin.sum_univ_three]
  have hnsq : ‖z‖ ^ 2 = z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [Real.norm_eq_abs, sq_abs]
  rw [hnsq]; simp only [ite_true]; ring

/-- Heat convolution $(K_t * f)(z) = \int_{\mathbb{R}^3} K_t(z - y) f(y)\,dy$ for complex-valued
functions (or vector-valued functions). -/
noncomputable def heatConv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (t : ℝ) (f : Euclid3 → E) (z : Euclid3) : E :=
  ∫ y : Euclid3, heatKernel3 t (z - y) • f y

/-- Alternative translation form $(K_t * f)(z) = \int_{\mathbb{R}^3} K_t(w) f(z - w)\,dw$. -/
theorem heatConv_eq_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (t : ℝ) (f : Euclid3 → E) (z : Euclid3) :
    heatConv t f z = ∫ w : Euclid3, heatKernel3 t w • f (z - w) := by
  unfold heatConv
  simpa [sub_sub_cancel] using
    (integral_sub_left_eq_self (fun y ↦ heatKernel3 t (z - y) • f y) volume z).symm

/-- Pointwise convergence $(K_t * f)(z) \to f(z)$ as $t \to 0^+$ for bounded continuous $f$. -/
theorem tendsto_heatConv_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E]
    {f : Euclid3 → E} (hf_cont : Continuous f) {M : ℝ} (hM : ∀ y, ‖f y‖ ≤ M) (z : Euclid3) :
    Tendsto (fun t : ℝ ↦ heatConv t f z) (𝓝[>] 0) (𝓝 (f z)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.continuousAt_iff.1 (hf_cont.continuousAt (x := z)) (ε / 2) (half_pos hε)
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM 0)
  let c₀ : ℝ := 32 * Real.sqrt 2 * M / δ ^ 2 + 1
  have hc₀ : 0 < c₀ := by dsimp only [c₀]; positivity
  have hmem : Ioo (0 : ℝ) (ε / (2 * c₀)) ∈ 𝓝[>] (0 : ℝ) :=
    Ioo_mem_nhdsGT (div_pos hε (by positivity))
  filter_upwards [hmem] with t ht_mem
  have ht : 0 < t := ht_mem.1
  have ht_lt : t < ε / (2 * c₀) := ht_mem.2
  rw [dist_eq_norm, heatConv_eq_sub]
  have hfz : f z = ∫ w : Euclid3, heatKernel3 t w • f z := by
    rw [integral_smul_const, integral_heatKernel3 ht, one_smul]
  have hint_sub : Integrable (fun w : Euclid3 ↦ heatKernel3 t w • (f (z - w) - f z)) := by
    refine ((integrable_heatKernel3 ht).const_mul (2 * M)).mono' ?_ (ae_of_all _ fun w ↦ ?_)
    · have hcont_sub : Continuous (fun w : Euclid3 ↦ f (z - w) - f z) :=
        (hf_cont.comp (continuous_const.sub continuous_id)).sub continuous_const
      exact ((contDiff_heatKernel3 t).continuous.smul hcont_sub).aestronglyMeasurable
    · rw [norm_smul, Real.norm_of_nonneg (heatKernel3_nonneg ht w)]
      have hdiff : ‖f (z - w) - f z‖ ≤ 2 * M :=
        (norm_sub_le _ _).trans (by linarith [hM (z - w), hM z])
      nlinarith [heatKernel3_nonneg ht w]
  have hint1 : Integrable (fun w : Euclid3 ↦ heatKernel3 t w • f (z - w)) :=
    ((integrable_heatKernel3 ht).const_mul M).mono'
      ((contDiff_heatKernel3 t).continuous.smul
        (hf_cont.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
      (ae_of_all _ fun w ↦ by
        rw [norm_smul, Real.norm_of_nonneg (heatKernel3_nonneg ht w), mul_comm]
        exact mul_le_mul_of_nonneg_right (hM _) (heatKernel3_nonneg ht w))
  have hint2 : Integrable (fun w : Euclid3 ↦ heatKernel3 t w • f z) :=
    (integrable_heatKernel3 ht).smul_const (f z)
  have hrew : (∫ w : Euclid3, heatKernel3 t w • f (z - w)) - f z =
      ∫ w : Euclid3, heatKernel3 t w • (f (z - w) - f z) := by
    conv_lhs => rw [hfz]
    rw [← integral_sub hint1 hint2]
    congr 1; ext w; rw [smul_sub]
  rw [hrew]
  have hsq_bd (w : Euclid3) :
      ‖w‖ ^ 2 * heatKernel3 t w ≤
        (16 * Real.sqrt 2 * t) * heatKernel3 (2 * t) w := by
    unfold heatKernel3
    have hu : (‖w‖ ^ 2 / (8 * t)) * Real.exp (-(‖w‖ ^ 2) / (8 * t)) ≤ 1 := by
      have := mul_exp_neg_le_one (‖w‖ ^ 2 / (8 * t))
      simpa [neg_div] using this
    have hexp_split : Real.exp (-(‖w‖ ^ 2) / (4 * t)) =
        Real.exp (-(‖w‖ ^ 2) / (8 * t)) * Real.exp (-(‖w‖ ^ 2) / (4 * (2 * t))) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp_split]
    have hconst : (4 * Real.pi * t * Real.sqrt (4 * Real.pi * t))⁻¹ =
        (2 * Real.sqrt 2) * (4 * Real.pi * (2 * t) * Real.sqrt (4 * Real.pi * (2 * t)))⁻¹ := by
      rw [show 4 * Real.pi * (2 * t) = 2 * (4 * Real.pi * t) by ring,
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have h1 : Real.sqrt (4 * Real.pi * t) ≠ 0 := by positivity
      have h2 : Real.sqrt 2 ≠ 0 := by positivity
      have h3 : (4 * Real.pi * t) ≠ 0 := by positivity
      field_simp [h1, h2, h3]
    rw [hconst]
    have hstep : ‖w‖ ^ 2 * Real.exp (-(‖w‖ ^ 2) / (8 * t)) ≤ 8 * t := by
      have := mul_le_mul_of_nonneg_left hu (by positivity : (0 : ℝ) ≤ 8 * t)
      have hl : 8 * t * (‖w‖ ^ 2 / (8 * t) * Real.exp (-(‖w‖ ^ 2) / (8 * t))) =
          ‖w‖ ^ 2 * Real.exp (-(‖w‖ ^ 2) / (8 * t)) := by
        field_simp [ht.ne']
      linarith
    calc ‖w‖ ^ 2 * (2 * Real.sqrt 2 * (4 * Real.pi * (2 * t) *
          Real.sqrt (4 * Real.pi * (2 * t)))⁻¹ *
          (Real.exp (-(‖w‖ ^ 2) / (8 * t)) * Real.exp (-(‖w‖ ^ 2) / (4 * (2 * t)))))
        = (‖w‖ ^ 2 * Real.exp (-(‖w‖ ^ 2) / (8 * t))) *
            (2 * Real.sqrt 2 * ((4 * Real.pi * (2 * t) * Real.sqrt (4 * Real.pi * (2 * t)))⁻¹ *
              Real.exp (-(‖w‖ ^ 2) / (4 * (2 * t))))) := by ring
      _ ≤ (8 * t) * (2 * Real.sqrt 2 * ((4 * Real.pi * (2 * t) *
            Real.sqrt (4 * Real.pi * (2 * t)))⁻¹ *
            Real.exp (-(‖w‖ ^ 2) / (4 * (2 * t))))) :=
          mul_le_mul_of_nonneg_right hstep (by positivity)
      _ = 16 * Real.sqrt 2 * t * ((4 * Real.pi * (2 * t) *
            Real.sqrt (4 * Real.pi * (2 * t)))⁻¹ *
            Real.exp (-(‖w‖ ^ 2) / (4 * (2 * t)))) := by ring
  have hpt_bd (w : Euclid3) :
      ‖heatKernel3 t w • (f (z - w) - f z)‖ ≤
        (ε / 2) * heatKernel3 t w +
          (32 * Real.sqrt 2 * M / δ ^ 2 * t) * heatKernel3 (2 * t) w := by
    rw [norm_smul, Real.norm_of_nonneg (heatKernel3_nonneg ht w)]
    by_cases hw : ‖w‖ < δ
    · have hfd : ‖f (z - w) - f z‖ < ε / 2 := by
        simpa [dist_eq_norm] using hδ (show dist (z - w) z < δ by simpa [dist_eq_norm])
      have h1 : heatKernel3 t w * ‖f (z - w) - f z‖ ≤ (ε / 2) * heatKernel3 t w := by
        nlinarith [heatKernel3_nonneg ht w]
      have h2 : 0 ≤ (32 * Real.sqrt 2 * M / δ ^ 2 * t) * heatKernel3 (2 * t) w := by
        have := heatKernel3_nonneg (by positivity : 0 < 2 * t) w; positivity
      linarith
    · push Not at hw
      have hdiff : ‖f (z - w) - f z‖ ≤ 2 * M :=
        (norm_sub_le _ _).trans (by linarith [hM (z - w), hM z])
      have hrat : 1 ≤ ‖w‖ ^ 2 / δ ^ 2 := by
        rw [one_le_div (sq_pos_of_pos hδ_pos)]
        exact pow_le_pow_left₀ hδ_pos.le hw 2
      have h1 : heatKernel3 t w * ‖f (z - w) - f z‖ ≤
          (32 * Real.sqrt 2 * M / δ ^ 2 * t) * heatKernel3 (2 * t) w := by
        have hstep : 2 * M * heatKernel3 t w ≤ (2 * M * (‖w‖ ^ 2 / δ ^ 2)) * heatKernel3 t w :=
          mul_le_mul_of_nonneg_right
            (le_mul_of_one_le_right (by positivity) hrat) (heatKernel3_nonneg ht w)
        calc heatKernel3 t w * ‖f (z - w) - f z‖
            ≤ heatKernel3 t w * (2 * M) :=
              mul_le_mul_of_nonneg_left hdiff (heatKernel3_nonneg ht w)
          _ = 2 * M * heatKernel3 t w := mul_comm _ _
          _ ≤ (2 * M * (‖w‖ ^ 2 / δ ^ 2)) * heatKernel3 t w := hstep
          _ = (2 * M / δ ^ 2) * (‖w‖ ^ 2 * heatKernel3 t w) := by ring
          _ ≤ (2 * M / δ ^ 2) * ((16 * Real.sqrt 2 * t) * heatKernel3 (2 * t) w) :=
              mul_le_mul_of_nonneg_left (hsq_bd w) (by positivity)
          _ = (32 * Real.sqrt 2 * M / δ ^ 2 * t) * heatKernel3 (2 * t) w := by ring
      have h2 : 0 ≤ (ε / 2) * heatKernel3 t w := by
        have := heatKernel3_nonneg ht w; positivity
      linarith
  have hdom_int : Integrable (fun w : Euclid3 ↦
      (ε / 2) * heatKernel3 t w +
        (32 * Real.sqrt 2 * M / δ ^ 2 * t) * heatKernel3 (2 * t) w) :=
    ((integrable_heatKernel3 ht).const_mul _).add
      ((integrable_heatKernel3 (by positivity : 0 < 2 * t)).const_mul _)
  have hbound : ‖∫ w : Euclid3, heatKernel3 t w • (f (z - w) - f z)‖ ≤
      ε / 2 + 32 * Real.sqrt 2 * M / δ ^ 2 * t := by
    calc ‖∫ w : Euclid3, heatKernel3 t w • (f (z - w) - f z)‖
        ≤ ∫ w : Euclid3, ‖heatKernel3 t w • (f (z - w) - f z)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ w : Euclid3, ((ε / 2) * heatKernel3 t w +
            (32 * Real.sqrt 2 * M / δ ^ 2 * t) * heatKernel3 (2 * t) w) :=
          integral_mono hint_sub.norm hdom_int hpt_bd
      _ = (ε / 2) * (∫ w : Euclid3, heatKernel3 t w) +
            (32 * Real.sqrt 2 * M / δ ^ 2 * t) * (∫ w : Euclid3, heatKernel3 (2 * t) w) := by
          rw [integral_add ((integrable_heatKernel3 ht).const_mul _)
            ((integrable_heatKernel3 (by positivity : 0 < 2 * t)).const_mul _),
            integral_const_mul, integral_const_mul]
      _ = ε / 2 + 32 * Real.sqrt 2 * M / δ ^ 2 * t := by
          rw [integral_heatKernel3 ht, integral_heatKernel3 (by positivity : 0 < 2 * t),
            mul_one, mul_one]
  have hlt : 32 * Real.sqrt 2 * M / δ ^ 2 * t < ε / 2 := by
    have h1 : c₀ * t < ε / 2 := by
      have := (lt_div_iff₀ (by positivity : 0 < 2 * c₀)).1 ht_lt
      linarith
    have h2 : 32 * Real.sqrt 2 * M / δ ^ 2 * t < c₀ * t := by
      dsimp only [c₀]; nlinarith
    linarith
  linarith

end HeatCalculusAndBiotSavart

end TauCeti.PDE
