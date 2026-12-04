/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.StokesOseenExterior.BiotSavart

import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Real Curl, Axial Rotations, and the Rotating Heat Semigroup

This module develops the real 3D vector-calculus and rotating-heat-semigroup primitives on
$\mathbb{R}^3$:

1. **Real 3D cross product and curl (`crossVec3Real`, `curlReal`)**:
   coordinate formulas, algebraic identities (antisymmetry, Lagrange identity, orthogonality,
   BAC–CAB), divergence-freeness $\mathrm{div}(\nabla \times \varphi) = 0$, and the vector Laplacian
   identity $\Delta \Phi = \nabla(\mathrm{div}\,\Phi) - \nabla \times (\nabla \times \Phi)$ on
   `Euclid3 → Euclid3`.
2. **Rodrigues axial rotation (`rotAxis`) and $SO(3)$ alignment (`alignE1`)**:
   rotation $R_a(\theta) \in SO(3)$ about an arbitrary unit axis $a \in \mathbb{R}^3$ ($\|a\| = 1$),
   group law, angular derivative, cross-product equivariance, and $SO(3)$ conjugation to $e_1$.
3. **Rotating heat semigroup (`rotHeatReal`, `rotHeatAxis`)**:
   $V_a(t, x) = R_a(\omega t)(K_t * \Phi)(R_a(-\omega t) x)$, smoothness, divergence-freeness on
   curls, the exact adjoint rotating-Oseen PDE
   $\partial_t V_a = \omega(a \times V_a) - \omega((a \times x) \cdot \nabla) V_a + \Delta V_a$,
   real curl integration-by-parts representation
   $V_a(t, x) = R_a(\omega t) \int_{\mathbb{R}^3} \nabla K_t(R_a(-\omega t) x - y) \times
   \varphi(y)\,dy$, convergence $V_a(t, x) \to \Phi(x)$ as $t \to 0^+$, uniform
   $(1 + \|x\|^2)^{-3}$ decay bounds on $(0, T]$, and $L^1$/$L^\infty$ decay bounds for $t > 0$.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff Convolution ENNReal InnerProductSpace

namespace PaperLib.Analysis.StokesOseenExterior

open TauCeti TauCeti.PDE

private lemma fin3_eq (j : Fin 3) : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp

private lemma euclid3_norm_le_sum (v : Euclid3) : ‖v‖ ≤ ∑ i : Fin 3, ‖v i‖ := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_iff]
  refine ⟨Finset.sum_nonneg fun i _ ↦ norm_nonneg _, ?_⟩
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  nlinarith [norm_nonneg (v 0), norm_nonneg (v 1), norm_nonneg (v 2)]

private lemma euclid3_inner_eq (x y : Euclid3) :
    ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [RCLike.inner_apply, mul_comm]

private lemma euclid3_norm_sq_eq (x : Euclid3) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [Real.norm_eq_abs, sq_abs]

private lemma euclid3_eq_sum_single (v : Euclid3) :
    v = ∑ k : Fin 3, v k • EuclideanSpace.single k (1 : ℝ) := by
  ext j; rw [Fin.sum_univ_three]; fin_cases j <;> simp

private lemma heatConv_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (t : ℝ) (f : Euclid3 → E) (z : Euclid3) :
    heatConv t f z = ∫ y : Euclid3, heatKernel3 t (z - y) • f y := rfl

private lemma heatKernel3_apply (t : ℝ) (z : Euclid3) :
    heatKernel3 t z =
      ((4 * Real.pi * t) * Real.sqrt (4 * Real.pi * t))⁻¹ * Real.exp (-(‖z‖ ^ 2) / (4 * t)) := rfl

private lemma gradHeatKernel3_apply (t : ℝ) (z : Euclid3) :
    gradHeatKernel3 t z = (-(1 / (2 * t)) * heatKernel3 t z) • z := rfl

private lemma partialDerivReal_lin_add (m : Fin 3) (a b : ℝ) {u v : Euclid3 → ℝ}
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (x : Euclid3) :
    partialDerivReal m (fun y ↦ a * u y + b * v y) x =
      a * partialDerivReal m u x + b * partialDerivReal m v x := by
  have hfd := ((hu.differentiable (by simp) x).hasFDerivAt.const_mul a).fun_add
    ((hv.differentiable (by simp) x).hasFDerivAt.const_mul b)
  simp only [partialDerivReal_apply, hfd.fderiv]; simp

private lemma partialDerivReal_sub (a : Fin 3) {f g : Euclid3 → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x : Euclid3) :
    partialDerivReal a (fun y ↦ f y - g y) x = partialDerivReal a f x - partialDerivReal a g x := by
  have hfd := (hf.differentiable (by simp) x).hasFDerivAt.fun_sub
    (hg.differentiable (by simp) x).hasFDerivAt
  rw [partialDerivReal_apply, hfd.fderiv]; rfl

private lemma partialDerivReal_finsetSum_mul (m : Fin 3) (c : Fin 3 → ℝ)
    {f : Fin 3 → Euclid3 → ℝ} (hf : ∀ i : Fin 3, ContDiff ℝ ∞ (f i)) (x : Euclid3) :
    partialDerivReal m (fun y ↦ ∑ i : Fin 3, c i * f i y) x =
      ∑ i : Fin 3, c i * partialDerivReal m (f i) x := by
  have hfd : HasFDerivAt (fun y ↦ ∑ i : Fin 3, c i * f i y)
      (∑ i : Fin 3, c i • fderiv ℝ (f i) x) x :=
    HasFDerivAt.fun_sum fun i _ ↦
      ((hf i).differentiable (by simp) x).hasFDerivAt.const_mul (c i)
  rw [partialDerivReal_apply, hfd.fderiv, sum_apply]; simp [partialDerivReal_apply]

private lemma sum_mul_partialDerivReal_eq_fderiv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {V : Euclid3 → E} (hV : ContDiff ℝ ∞ V) (v x : Euclid3) (L : E →L[ℝ] ℝ) :
    ∑ k : Fin 3, v k * partialDerivReal k (fun y ↦ L (V y)) x = L (fderiv ℝ V x v) := by
  have hL : HasFDerivAt (fun y ↦ L (V y)) (L.comp (fderiv ℝ V x)) x :=
    L.hasFDerivAt.comp x (hV.differentiable (by simp) x).hasFDerivAt
  simp_rw [partialDerivReal_apply, hL.fderiv, ContinuousLinearMap.comp_apply,
    ← smul_eq_mul, ← map_smul L]
  rw [← map_sum]
  have hsum : ∑ k : Fin 3, v k • fderiv ℝ V x (EuclideanSpace.single k 1) =
      fderiv ℝ V x (∑ k : Fin 3, v k • EuclideanSpace.single k 1) := by
    rw [map_sum]; exact Finset.sum_congr rfl fun k _ ↦ (map_smul _ _ _).symm
  rw [hsum, ← euclid3_eq_sum_single v]

private lemma isometry_col_ortho (R : Euclid3 ≃ₗᵢ[ℝ] Euclid3) (i l : Fin 3) :
    ∑ m : Fin 3, R (EuclideanSpace.single m (1 : ℝ)) i *
      R (EuclideanSpace.single m (1 : ℝ)) l = if i = l then 1 else 0 := by
  have hinner : ∀ u v : Euclid3,
      ∑ m : Fin 3, ⟪R (EuclideanSpace.single m 1), u⟫_ℝ *
        ⟪R (EuclideanSpace.single m 1), v⟫_ℝ = ⟪u, v⟫_ℝ := fun u v ↦ by
    have hrw : ∀ m : Fin 3,
        ⟪R (EuclideanSpace.single m 1), u⟫_ℝ * ⟪R (EuclideanSpace.single m 1), v⟫_ℝ =
          (R.symm u m) * (R.symm v m) := fun m ↦ by
      have ha : ⟪R (EuclideanSpace.single m 1), u⟫_ℝ =
          ⟪EuclideanSpace.single m (1 : ℝ), R.symm u⟫_ℝ := by
        simpa using R.inner_map_map (EuclideanSpace.single m 1) (R.symm u)
      have hb : ⟪R (EuclideanSpace.single m 1), v⟫_ℝ =
          ⟪EuclideanSpace.single m (1 : ℝ), R.symm v⟫_ℝ := by
        simpa using R.inner_map_map (EuclideanSpace.single m 1) (R.symm v)
      rw [ha, hb]; fin_cases m <;> simp [euclid3_inner_eq]
    simp_rw [hrw]; rw [← R.symm.inner_map_map u v, PiLp.inner_apply]
    exact Finset.sum_congr rfl fun m _ ↦ by simp [RCLike.inner_apply, mul_comm]
  have hsp := hinner (EuclideanSpace.single i 1) (EuclideanSpace.single l 1)
  have hlhs : ∑ m : Fin 3, ⟪R (EuclideanSpace.single m 1), EuclideanSpace.single i (1 : ℝ)⟫_ℝ *
      ⟪R (EuclideanSpace.single m 1), EuclideanSpace.single l (1 : ℝ)⟫_ℝ =
      ∑ m : Fin 3, R (EuclideanSpace.single m 1) i * R (EuclideanSpace.single m 1) l :=
    Finset.sum_congr rfl fun m _ ↦ by
      congr 1 <;> [fin_cases i; fin_cases l] <;> simp [euclid3_inner_eq]
  rw [hlhs] at hsp; rw [hsp]; fin_cases i <;> fin_cases l <;> simp [euclid3_inner_eq]

private lemma sum_isometry_bilin (R : Euclid3 ≃ₗᵢ[ℝ] Euclid3) (B : Fin 3 → Fin 3 → ℝ) :
    ∑ m : Fin 3, ∑ i : Fin 3, ∑ l : Fin 3,
      (R (EuclideanSpace.single m (1 : ℝ)) i * R (EuclideanSpace.single m (1 : ℝ)) l) *
        B i l = ∑ i : Fin 3, B i i := by
  calc _ = ∑ i : Fin 3, ∑ l : Fin 3,
          (∑ m : Fin 3, R (EuclideanSpace.single m 1) i * R (EuclideanSpace.single m 1) l) *
            B i l := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun l _ ↦ (Finset.sum_mul _ _ _).symm
    _ = ∑ i : Fin 3, ∑ l : Fin 3, (if i = l then (1 : ℝ) else 0) * B i l :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun l _ ↦ by
            rw [isometry_col_ortho R i l]
    _ = ∑ i : Fin 3, B i i := Finset.sum_congr rfl fun i _ ↦ by simp

private lemma partialDerivReal_comp_isometry (R : Euclid3 ≃ₗᵢ[ℝ] Euclid3) {g : Euclid3 → ℝ}
    (hg : ContDiff ℝ ∞ g) (m : Fin 3) (x : Euclid3) :
    partialDerivReal m (fun y ↦ g (R y)) x =
      ∑ l : Fin 3, R (EuclideanSpace.single m (1 : ℝ)) l * partialDerivReal l g (R x) := by
  let RL : Euclid3 →L[ℝ] Euclid3 := R.toContinuousLinearEquiv.toContinuousLinearMap
  have hfd : HasFDerivAt (fun y ↦ g (R y)) ((fderiv ℝ g (R x)).comp RL) x :=
    (hg.differentiable (by simp) (R x)).hasFDerivAt.comp x RL.hasFDerivAt
  rw [partialDerivReal_apply, hfd.fderiv, ContinuousLinearMap.comp_apply]
  change fderiv ℝ g (R x) (R (EuclideanSpace.single m 1)) = _
  conv_lhs => rw [euclid3_eq_sum_single (R (EuclideanSpace.single m 1))]
  rw [map_sum]
  exact Finset.sum_congr rfl fun l _ ↦ by rw [map_smul, smul_eq_mul, partialDerivReal_apply]

private lemma sum_partialDerivReal_twice_comp_isometry (R : Euclid3 ≃ₗᵢ[ℝ] Euclid3)
    {g : Euclid3 → ℝ} (hg : ContDiff ℝ ∞ g) (x : Euclid3) :
    ∑ m : Fin 3, partialDerivReal m (partialDerivReal m (fun y ↦ g (R y))) x =
      ∑ m : Fin 3, partialDerivReal m (partialDerivReal m g) (R x) := by
  let RL : Euclid3 →L[ℝ] Euclid3 := R.toContinuousLinearEquiv.toContinuousLinearMap
  have h1 : ∀ m : Fin 3, partialDerivReal m (fun y ↦ g (R y)) =
      fun y ↦ ∑ l : Fin 3, R (EuclideanSpace.single m 1) l * partialDerivReal l g (R y) :=
    fun m ↦ funext fun y ↦ partialDerivReal_comp_isometry R hg m y
  have h2 : ∀ m : Fin 3, partialDerivReal m (partialDerivReal m (fun y ↦ g (R y))) x =
      ∑ i : Fin 3, ∑ l : Fin 3,
        (R (EuclideanSpace.single m 1) i * R (EuclideanSpace.single m 1) l) *
          partialDerivReal i (partialDerivReal l g) (R x) := fun m ↦ by
    have hfl : ∀ l : Fin 3, ContDiff ℝ ∞ (fun y ↦ partialDerivReal l g (R y)) :=
      fun l ↦ (contDiff_partialDerivReal l hg).comp RL.contDiff
    rw [h1 m, partialDerivReal_finsetSum_mul m _ hfl]
    have hterm : ∀ l : Fin 3, R (EuclideanSpace.single m 1) l *
        partialDerivReal m (fun y ↦ partialDerivReal l g (R y)) x =
        ∑ i : Fin 3, (R (EuclideanSpace.single m 1) i * R (EuclideanSpace.single m 1) l) *
          partialDerivReal i (partialDerivReal l g) (R x) := fun l ↦ by
      rw [partialDerivReal_comp_isometry R (contDiff_partialDerivReal l hg) m x, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    simp_rw [hterm]; rw [Finset.sum_comm]
  simp_rw [h2]
  exact sum_isometry_bilin R (fun i l ↦ partialDerivReal i (partialDerivReal l g) (R x))

/-! ### Real 3D Cross Product and Curl -/

section RealCrossAndCurl

/-- Real 3D cross product $a \times b \in \mathbb{R}^3$. -/
@[expose] def crossVec3Real (a b : Euclid3) : Euclid3 :=
  WithLp.toLp 2 fun j : Fin 3 ↦
    match j with
    | ⟨0, _⟩ => a 1 * b 2 - a 2 * b 1
    | ⟨1, _⟩ => a 2 * b 0 - a 0 * b 2
    | ⟨2, _⟩ => a 0 * b 1 - a 1 * b 0

/-- Component $0$ of `crossVec3Real`. -/
@[simp] lemma crossVec3Real_zero (a b : Euclid3) : crossVec3Real a b 0 = a 1 * b 2 - a 2 * b 1 :=
  rfl
/-- Component $1$ of `crossVec3Real`. -/
@[simp] lemma crossVec3Real_one (a b : Euclid3) : crossVec3Real a b 1 = a 2 * b 0 - a 0 * b 2 :=
  rfl
/-- Component $2$ of `crossVec3Real`. -/
@[simp] lemma crossVec3Real_two (a b : Euclid3) : crossVec3Real a b 2 = a 0 * b 1 - a 1 * b 0 :=
  rfl
/-- Antisymmetry of `crossVec3Real`. -/
lemma crossVec3Real_swap (a b : Euclid3) : crossVec3Real a b = -crossVec3Real b a := by
  ext j; fin_cases j <;> simp <;> ring
/-- Self-cross product vanishes: $a \times a = 0$. -/
@[simp] lemma crossVec3Real_self (a : Euclid3) : crossVec3Real a a = 0 := by
  ext j; fin_cases j <;> simp <;> ring
/-- Left zero for `crossVec3Real`. -/
@[simp] lemma crossVec3Real_zero_left (b : Euclid3) : crossVec3Real 0 b = 0 := by
  ext j; fin_cases j <;> simp
/-- Right zero for `crossVec3Real`. -/
@[simp] lemma crossVec3Real_zero_right (a : Euclid3) : crossVec3Real a 0 = 0 := by
  ext j; fin_cases j <;> simp
/-- Left negation for `crossVec3Real`. -/
@[simp] lemma crossVec3Real_neg_left (a b : Euclid3) :
    crossVec3Real (-a) b = -crossVec3Real a b := by ext j; fin_cases j <;> simp <;> ring
/-- Right negation for `crossVec3Real`. -/
@[simp] lemma crossVec3Real_neg_right (a b : Euclid3) :
    crossVec3Real a (-b) = -crossVec3Real a b := by ext j; fin_cases j <;> simp <;> ring
/-- Left additivity for `crossVec3Real`. -/
lemma crossVec3Real_add_left (a b c : Euclid3) :
    crossVec3Real (a + b) c = crossVec3Real a c + crossVec3Real b c := by
  ext j; fin_cases j <;> simp <;> ring
/-- Right additivity for `crossVec3Real`. -/
lemma crossVec3Real_add_right (a b c : Euclid3) :
    crossVec3Real a (b + c) = crossVec3Real a b + crossVec3Real a c := by
  ext j; fin_cases j <;> simp <;> ring
/-- Left scalar multiplication for `crossVec3Real`. -/
lemma crossVec3Real_smul_left (c : ℝ) (a b : Euclid3) :
    crossVec3Real (c • a) b = c • crossVec3Real a b := by ext j; fin_cases j <;> simp <;> ring
/-- Right scalar multiplication for `crossVec3Real`. -/
lemma crossVec3Real_smul_right (c : ℝ) (a b : Euclid3) :
    crossVec3Real a (c • b) = c • crossVec3Real a b := by ext j; fin_cases j <;> simp <;> ring
/-- Cross product with $e_1$ agrees with `crossE1Euclid3`. -/
@[simp] lemma crossVec3Real_e1_eq (x : Euclid3) :
    crossVec3Real (EuclideanSpace.single 0 (1 : ℝ)) x = crossE1Euclid3 x := by
  ext j; fin_cases j <;> simp

/-- Lagrange's identity $\|a \times b\|^2 + \langle a, b\rangle^2 = \|a\|^2 \|b\|^2$. -/
theorem norm_crossVec3Real_sq (a b : Euclid3) :
    ‖crossVec3Real a b‖ ^ 2 + ⟪a, b⟫_ℝ ^ 2 = ‖a‖ ^ 2 * ‖b‖ ^ 2 := by
  rw [euclid3_norm_sq_eq, euclid3_norm_sq_eq, euclid3_norm_sq_eq, euclid3_inner_eq]
  simp only [crossVec3Real_zero, crossVec3Real_one, crossVec3Real_two]; ring

/-- Norm bound $\|a \times b\| \le \|a\| \|b\|$. -/
theorem norm_crossVec3Real_le (a b : Euclid3) : ‖crossVec3Real a b‖ ≤ ‖a‖ * ‖b‖ := by
  have hsq : ‖crossVec3Real a b‖ ^ 2 ≤ (‖a‖ * ‖b‖) ^ 2 := by
    have hlag := norm_crossVec3Real_sq a b; nlinarith [sq_nonneg ⟪a, b⟫_ℝ]
  nlinarith [norm_nonneg (crossVec3Real a b), mul_nonneg (norm_nonneg a) (norm_nonneg b)]

/-- Orthogonality $\langle a \times b, a \rangle = 0$. -/
theorem inner_crossVec3Real_left (a b : Euclid3) : ⟪crossVec3Real a b, a⟫_ℝ = 0 := by
  rw [euclid3_inner_eq]; simp only [crossVec3Real_zero, crossVec3Real_one, crossVec3Real_two]; ring

/-- Orthogonality $\langle a \times b, b \rangle = 0$. -/
theorem inner_crossVec3Real_right (a b : Euclid3) : ⟪crossVec3Real a b, b⟫_ℝ = 0 := by
  rw [euclid3_inner_eq]; simp only [crossVec3Real_zero, crossVec3Real_one, crossVec3Real_two]; ring

/-- Vector triple product (BAC–CAB) identity
$a \times (b \times c) = \langle a, c \rangle b - \langle a, b \rangle c$. -/
theorem crossVec3Real_crossVec3Real_left (a b c : Euclid3) :
    crossVec3Real a (crossVec3Real b c) = ⟪a, c⟫_ℝ • b - ⟪a, b⟫_ℝ • c := by
  ext j; fin_cases j <;> simp [euclid3_inner_eq] <;> ring

/-- Joint continuity of `crossVec3Real`. -/
theorem continuous_crossVec3Real :
    Continuous (fun p : Euclid3 × Euclid3 ↦ crossVec3Real p.1 p.2) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ ?_)
  have hc : ∀ k : Fin 3, Continuous (fun p : Euclid3 × Euclid3 ↦ p.1 k) :=
    fun k ↦ (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp continuous_fst
  have hd : ∀ k : Fin 3, Continuous (fun p : Euclid3 × Euclid3 ↦ p.2 k) :=
    fun k ↦ (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp continuous_snd
  fin_cases j
  · exact ((hc 1).mul (hd 2)).sub ((hc 2).mul (hd 1))
  · exact ((hc 2).mul (hd 0)).sub ((hc 0).mul (hd 2))
  · exact ((hc 0).mul (hd 1)).sub ((hc 1).mul (hd 0))

/-- $SO(3)$-equivariance of `crossVec3Real` under `rotE1`. -/
theorem rotE1_crossVec3Real (θ : ℝ) (a b : Euclid3) :
    rotE1 θ (crossVec3Real a b) = crossVec3Real (rotE1 θ a) (rotE1 θ b) := by
  ext j; fin_cases j
  · simp; linear_combination -(a 1 * b 2 - a 2 * b 1) * Real.sin_sq_add_cos_sq θ
  · simp; ring
  · simp; ring

/-- Real 3D curl $(\nabla \times \varphi)(x)$ of a vector field
$\varphi : \mathbb{R}^3 \to \mathbb{R}^3$. -/
@[expose] def curlReal (φ : Euclid3 → Euclid3) (x : Euclid3) : Euclid3 :=
  WithLp.toLp 2 fun j : Fin 3 ↦
    match j with
    | ⟨0, _⟩ => partialDerivReal 1 (fun y ↦ φ y 2) x - partialDerivReal 2 (fun y ↦ φ y 1) x
    | ⟨1, _⟩ => partialDerivReal 2 (fun y ↦ φ y 0) x - partialDerivReal 0 (fun y ↦ φ y 2) x
    | ⟨2, _⟩ => partialDerivReal 0 (fun y ↦ φ y 1) x - partialDerivReal 1 (fun y ↦ φ y 0) x

/-- Component $0$ of `curlReal`. -/
@[simp] lemma curlReal_zero (φ : Euclid3 → Euclid3) (x : Euclid3) :
    curlReal φ x 0 =
      partialDerivReal 1 (fun y ↦ φ y 2) x - partialDerivReal 2 (fun y ↦ φ y 1) x := rfl
/-- Component $1$ of `curlReal`. -/
@[simp] lemma curlReal_one (φ : Euclid3 → Euclid3) (x : Euclid3) :
    curlReal φ x 1 =
      partialDerivReal 2 (fun y ↦ φ y 0) x - partialDerivReal 0 (fun y ↦ φ y 2) x := rfl
/-- Component $2$ of `curlReal`. -/
@[simp] lemma curlReal_two (φ : Euclid3 → Euclid3) (x : Euclid3) :
    curlReal φ x 2 =
      partialDerivReal 0 (fun y ↦ φ y 1) x - partialDerivReal 1 (fun y ↦ φ y 0) x := rfl

/-- `curlReal` preserves smooth compact support on $\mathbb{R}^3$ componentwise. -/
theorem isSmoothCompactSupportedOn_curlReal {φ : Euclid3 → Euclid3}
    (hφ : ∀ j : Fin 3, IsSmoothCompactSupportedOn (Set.univ : Set Euclid3) (fun y ↦ φ y j))
    (j : Fin 3) :
    IsSmoothCompactSupportedOn (Set.univ : Set Euclid3) (fun y ↦ curlReal φ y j) := by
  fin_cases j
  · have h1 := (hφ 2).partialDerivReal 1; have h2 := (hφ 1).partialDerivReal 2
    exact ⟨h1.1.sub h2.1, h1.2.1.sub h2.2.1, subset_univ _⟩
  · have h1 := (hφ 0).partialDerivReal 2; have h2 := (hφ 2).partialDerivReal 0
    exact ⟨h1.1.sub h2.1, h1.2.1.sub h2.2.1, subset_univ _⟩
  · have h1 := (hφ 1).partialDerivReal 0; have h2 := (hφ 0).partialDerivReal 1
    exact ⟨h1.1.sub h2.1, h1.2.1.sub h2.2.1, subset_univ _⟩

/-- Smoothness of `curlReal φ` for smooth $\varphi : \mathbb{R}^3 \to \mathbb{R}^3$. -/
theorem contDiff_curlReal {φ : Euclid3 → Euclid3} (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (curlReal φ) := by
  have hφc : ∀ j : Fin 3, ContDiff ℝ ∞ (fun y ↦ φ y j) :=
    fun j ↦ (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp hφ
  refine (contDiff_piLp 2).2 fun j ↦ ?_
  fin_cases j
  · exact (contDiff_partialDerivReal 1 (hφc 2)).sub (contDiff_partialDerivReal 2 (hφc 1))
  · exact (contDiff_partialDerivReal 2 (hφc 0)).sub (contDiff_partialDerivReal 0 (hφc 2))
  · exact (contDiff_partialDerivReal 0 (hφc 1)).sub (contDiff_partialDerivReal 1 (hφc 0))

/-- Compact support of `curlReal φ` for compactly supported $\varphi$. -/
theorem hasCompactSupport_curlReal {φ : Euclid3 → Euclid3} (hcs : HasCompactSupport φ) :
    HasCompactSupport (curlReal φ) := by
  have hsub : tsupport (curlReal φ) ⊆ tsupport φ := by
    refine closure_minimal (fun y hy ↦ ?_) (isClosed_tsupport φ)
    by_contra hmem
    have hzero : φ =ᶠ[𝓝 y] 0 := by
      filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hmem] with z hz
      exact image_eq_zero_of_notMem_tsupport hz
    have hpd_zero : ∀ m k : Fin 3, partialDerivReal m (fun z ↦ φ z k) y = 0 := fun m k ↦ by
      have hk : (fun z ↦ φ z k) =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) := by
        filter_upwards [hzero] with z hz; simp [hz]
      rw [partialDerivReal_apply, hk.fderiv_eq, fderiv_const_apply]; simp
    apply hy; ext j
    rcases fin3_eq j with rfl | rfl | rfl <;>
      simp only [curlReal_zero, curlReal_one, curlReal_two, PiLp.zero_apply, hpd_zero, sub_self]
  exact hcs.of_isClosed_subset (isClosed_tsupport _) hsub

/-- Smoothness and compact support of `curlReal φ` as a `Euclid3`-valued function. -/
theorem contDiff_and_hasCompactSupport_curlReal {φ : Euclid3 → Euclid3}
    (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) :
    ContDiff ℝ ∞ (curlReal φ) ∧ HasCompactSupport (curlReal φ) :=
  ⟨contDiff_curlReal hφ, hasCompactSupport_curlReal hcs⟩

/-- Divergence of a smooth curl vanishes identically: $\mathrm{div}(\nabla \times \varphi) = 0$. -/
theorem div_curlReal_eq_zero {φ : Euclid3 → Euclid3} (hφ : ContDiff ℝ ∞ φ) (x : Euclid3) :
    ∑ k : Fin 3, partialDerivReal k (fun y ↦ curlReal φ y k) x = 0 := by
  have hφc : ∀ j : Fin 3, ContDiff ℝ ∞ (fun y ↦ φ y j) :=
    fun j ↦ (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp hφ
  rw [Fin.sum_univ_three]; simp only [curlReal_zero, curlReal_one, curlReal_two]
  rw [partialDerivReal_sub 0 (contDiff_partialDerivReal 1 (hφc 2))
      (contDiff_partialDerivReal 2 (hφc 1)) x,
    partialDerivReal_sub 1 (contDiff_partialDerivReal 2 (hφc 0))
      (contDiff_partialDerivReal 0 (hφc 2)) x,
    partialDerivReal_sub 2 (contDiff_partialDerivReal 0 (hφc 1))
      (contDiff_partialDerivReal 1 (hφc 0)) x,
    partialDerivReal_comm 0 1 (hφc 2) x, partialDerivReal_comm 0 2 (hφc 1) x,
    partialDerivReal_comm 1 2 (hφc 0) x]; ring

/-- Vector Laplacian identity
$\Delta \Phi = \nabla(\mathrm{div}\,\Phi) - \nabla \times (\nabla \times \Phi)$. -/
theorem laplacian_eq_grad_div_sub_curl_curl {Φ : Euclid3 → Euclid3} (hΦ : ContDiff ℝ ∞ Φ)
    (j : Fin 3) (x : Euclid3) :
    ∑ m : Fin 3, partialDerivReal m (partialDerivReal m (fun y ↦ Φ y j)) x =
      partialDerivReal j (fun y ↦ ∑ k : Fin 3, partialDerivReal k (fun z ↦ Φ z k) y) x -
        curlReal (curlReal Φ) x j := by
  have hΦc : ∀ i : Fin 3, ContDiff ℝ ∞ (fun y ↦ Φ y i) :=
    fun i ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hΦ
  have hdiv : partialDerivReal j (fun y ↦ ∑ k : Fin 3, partialDerivReal k (fun z ↦ Φ z k) y) x =
      ∑ k : Fin 3, partialDerivReal j (partialDerivReal k (fun z ↦ Φ z k)) x := by
    have h := partialDerivReal_finsetSum_mul j (fun _ ↦ (1 : ℝ))
      (fun k ↦ contDiff_partialDerivReal k (hΦc k)) x
    simpa only [one_mul] using h
  rw [hdiv]; simp_rw [Fin.sum_univ_three]
  rcases fin3_eq j with rfl | rfl | rfl
  · simp only [curlReal_zero, curlReal_one, curlReal_two]
    rw [partialDerivReal_sub 1 (contDiff_partialDerivReal 0 (hΦc 1))
        (contDiff_partialDerivReal 1 (hΦc 0)) x,
      partialDerivReal_sub 2 (contDiff_partialDerivReal 2 (hΦc 0))
        (contDiff_partialDerivReal 0 (hΦc 2)) x,
      partialDerivReal_comm 0 1 (hΦc 1) x, partialDerivReal_comm 0 2 (hΦc 2) x]; ring
  · simp only [curlReal_zero, curlReal_one, curlReal_two]
    rw [partialDerivReal_sub 2 (contDiff_partialDerivReal 1 (hΦc 2))
        (contDiff_partialDerivReal 2 (hΦc 1)) x,
      partialDerivReal_sub 0 (contDiff_partialDerivReal 0 (hΦc 1))
        (contDiff_partialDerivReal 1 (hΦc 0)) x,
      partialDerivReal_comm 1 0 (hΦc 0) x, partialDerivReal_comm 1 2 (hΦc 2) x]; ring
  · simp only [curlReal_zero, curlReal_one, curlReal_two]
    rw [partialDerivReal_sub 0 (contDiff_partialDerivReal 2 (hΦc 0))
        (contDiff_partialDerivReal 0 (hΦc 2)) x,
      partialDerivReal_sub 1 (contDiff_partialDerivReal 1 (hΦc 2))
        (contDiff_partialDerivReal 2 (hΦc 1)) x,
      partialDerivReal_comm 2 0 (hΦc 0) x, partialDerivReal_comm 2 1 (hΦc 1) x]; ring

end RealCrossAndCurl

/-! ### Rodrigues Axial Rotation and $SO(3)$ Alignment -/

section AxialRotation

private def rotAxisFun (a : Euclid3) (θ : ℝ) (x : Euclid3) : Euclid3 :=
  ⟪x, a⟫_ℝ • a + Real.cos θ • (x - ⟪x, a⟫_ℝ • a) + Real.sin θ • crossVec3Real a x

private lemma rotAxisFun_add (a : Euclid3) (θ : ℝ) (x y : Euclid3) :
    rotAxisFun a θ (x + y) = rotAxisFun a θ x + rotAxisFun a θ y := by
  ext j; simp only [rotAxisFun, inner_add_left, crossVec3Real_add_right,
    PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring

private lemma rotAxisFun_smul (a : Euclid3) (θ c : ℝ) (x : Euclid3) :
    rotAxisFun a θ (c • x) = c • rotAxisFun a θ x := by
  ext j; simp only [rotAxisFun, real_inner_smul_left, crossVec3Real_smul_right,
    PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring

private lemma rotAxisFun_comp {a : Euclid3} (ha : ‖a‖ = 1) (θ₁ θ₂ : ℝ) (x : Euclid3) :
    rotAxisFun a θ₁ (rotAxisFun a θ₂ x) = rotAxisFun a (θ₁ + θ₂) x := by
  have haa : ⟪a, a⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, ha, one_pow]
  let p : Euclid3 := ⟪x, a⟫_ℝ • a; let q : Euclid3 := x - p; let r : Euclid3 := crossVec3Real a x
  have hqa : ⟪q, a⟫_ℝ = 0 := by
    dsimp [q, p]; rw [inner_sub_left, real_inner_smul_left, haa, mul_one, sub_self]
  have hra : ⟪r, a⟫_ℝ = 0 := inner_crossVec3Real_left a x
  have hr_eq : r = crossVec3Real a q := by
    dsimp [r, q, p]
    rw [sub_eq_add_neg, crossVec3Real_add_right, crossVec3Real_neg_right,
      crossVec3Real_smul_right, crossVec3Real_self, smul_zero, neg_zero, add_zero]
  have hcr : crossVec3Real a r = -q := by
    rw [hr_eq, crossVec3Real_crossVec3Real_left, real_inner_comm, hqa, zero_smul, haa,
      one_smul, zero_sub]
  let y : Euclid3 := rotAxisFun a θ₂ x
  have hy_def : y = p + Real.cos θ₂ • q + Real.sin θ₂ • r := rfl
  have hy_inner : ⟪y, a⟫_ℝ = ⟪x, a⟫_ℝ := by
    rw [hy_def, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left, haa, hqa, hra]; ring
  have hy_perp : y - ⟪y, a⟫_ℝ • a = Real.cos θ₂ • q + Real.sin θ₂ • r := by
    rw [hy_inner, hy_def]; dsimp [p]; abel
  have hy_cross : crossVec3Real a y = Real.cos θ₂ • r - Real.sin θ₂ • q := by
    rw [hy_def, crossVec3Real_add_right, crossVec3Real_add_right, crossVec3Real_smul_right,
      crossVec3Real_smul_right, crossVec3Real_smul_right, crossVec3Real_self, smul_zero, zero_add,
      ← hr_eq, hcr, smul_neg, sub_eq_add_neg]
  change ⟪y, a⟫_ℝ • a + Real.cos θ₁ • (y - ⟪y, a⟫_ℝ • a) + Real.sin θ₁ • crossVec3Real a y =
    p + Real.cos (θ₁ + θ₂) • q + Real.sin (θ₁ + θ₂) • r
  rw [hy_perp, hy_inner, hy_cross]
  ext j
  simp only [p, q, r, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    Real.cos_add, Real.sin_add]; ring

private lemma rotAxisFun_zero {a : Euclid3} (x : Euclid3) : rotAxisFun a 0 x = x := by
  dsimp only [rotAxisFun]; simp only [Real.cos_zero, Real.sin_zero, one_smul, zero_smul, add_zero]
  abel

private lemma norm_rotAxisFun {a : Euclid3} (ha : ‖a‖ = 1) (θ : ℝ) (x : Euclid3) :
    ‖rotAxisFun a θ x‖ = ‖x‖ := by
  have haa : ⟪a, a⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, ha, one_pow]
  let p : Euclid3 := ⟪x, a⟫_ℝ • a; let q : Euclid3 := x - p; let r : Euclid3 := crossVec3Real a x
  have hqa : ⟪q, a⟫_ℝ = 0 := by
    dsimp [q, p]; rw [inner_sub_left, real_inner_smul_left, haa, mul_one, sub_self]
  have hpq : ⟪p, q⟫_ℝ = 0 := by
    rw [show ⟪p, q⟫_ℝ = ⟪x, a⟫_ℝ * ⟪a, q⟫_ℝ from real_inner_smul_left _ _ _, real_inner_comm q a,
      hqa, mul_zero]
  have hpr : ⟪p, r⟫_ℝ = 0 := by
    rw [show ⟪p, r⟫_ℝ = ⟪x, a⟫_ℝ * ⟪a, r⟫_ℝ from real_inner_smul_left _ _ _, real_inner_comm r a,
      show ⟪r, a⟫_ℝ = 0 from inner_crossVec3Real_left a x, mul_zero]
  have hqr : ⟪q, r⟫_ℝ = 0 := by
    rw [show q = x - p from rfl, inner_sub_left, real_inner_comm r x,
      show ⟪r, x⟫_ℝ = 0 from inner_crossVec3Real_right a x, hpr, sub_self]
  have hr_eq : r = crossVec3Real a q := by
    dsimp [r, q, p]
    rw [sub_eq_add_neg, crossVec3Real_add_right, crossVec3Real_neg_right,
      crossVec3Real_smul_right, crossVec3Real_self, smul_zero, neg_zero, add_zero]
  have hr_norm : ‖r‖ ^ 2 = ‖q‖ ^ 2 := by
    have hlag := norm_crossVec3Real_sq a q
    rw [← hr_eq, real_inner_comm, hqa, zero_pow two_ne_zero, add_zero, ha, one_pow, one_mul] at hlag
    exact hlag
  have hsq : ‖rotAxisFun a θ x‖ ^ 2 = ‖x‖ ^ 2 := by
    have h01 : ⟪p + Real.cos θ • q, Real.sin θ • r⟫_ℝ = 0 := by
      rw [inner_add_left, real_inner_smul_right, real_inner_smul_right, hpr, real_inner_smul_left,
        hqr]; ring
    have h02 : ⟪p, Real.cos θ • q⟫_ℝ = 0 := by rw [real_inner_smul_right, hpq, mul_zero]
    have h1 : ‖p + Real.cos θ • q + Real.sin θ • r‖ ^ 2 =
        ‖p‖ ^ 2 + (Real.cos θ ^ 2 + Real.sin θ ^ 2) * ‖q‖ ^ 2 := by
      rw [norm_add_sq_real, norm_add_sq_real, h01, h02, norm_smul (Real.cos θ) q,
        norm_smul (Real.sin θ) r, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow,
        sq_abs, sq_abs, hr_norm]; ring
    have h2 : ‖x‖ ^ 2 = ‖p‖ ^ 2 + ‖q‖ ^ 2 := by
      conv_lhs => rw [show x = p + q by dsimp [q]; abel, norm_add_sq_real, hpq]
      ring
    change ‖p + Real.cos θ • q + Real.sin θ • r‖ ^ 2 = ‖x‖ ^ 2
    rw [h1, h2, Real.cos_sq_add_sin_sq, one_mul]
  nlinarith [norm_nonneg (rotAxisFun a θ x), norm_nonneg x]

/-- Rotation of $\mathbb{R}^3$ about an arbitrary unit axis $a \in \mathbb{R}^3$ ($\|a\| = 1$)
by angle $\theta$, given by Rodrigues' formula
$R_a(\theta) x = \langle x, a \rangle a + \cos\theta (x - \langle x, a \rangle a) +
\sin\theta (a \times x)$. -/
def rotAxis (a : Euclid3) (ha : ‖a‖ = 1) (θ : ℝ) : Euclid3 ≃ₗᵢ[ℝ] Euclid3 where
  toFun := rotAxisFun a θ
  map_add' := rotAxisFun_add a θ
  map_smul' := rotAxisFun_smul a θ
  invFun := rotAxisFun a (-θ)
  left_inv x := by rw [rotAxisFun_comp ha, neg_add_cancel, rotAxisFun_zero]
  right_inv x := by rw [rotAxisFun_comp ha, add_neg_cancel, rotAxisFun_zero]
  norm_map' := norm_rotAxisFun ha θ

/-- Rodrigues formula expansion of `rotAxis a ha θ x`. -/
lemma rotAxis_apply {a : Euclid3} (ha : ‖a‖ = 1) (θ : ℝ) (x : Euclid3) :
    rotAxis a ha θ x =
      ⟪x, a⟫_ℝ • a + Real.cos θ • (x - ⟪x, a⟫_ℝ • a) + Real.sin θ • crossVec3Real a x := by rfl

/-- Zero-angle rotation about $a$ is the identity. -/
@[simp] lemma rotAxis_zero_angle {a : Euclid3} (ha : ‖a‖ = 1) (x : Euclid3) :
    rotAxis a ha 0 x = x := rotAxisFun_zero x

/-- Group composition law for `rotAxis`. -/
@[simp] lemma rotAxis_comp_apply {a : Euclid3} (ha : ‖a‖ = 1) (θ₁ θ₂ : ℝ) (x : Euclid3) :
    rotAxis a ha θ₁ (rotAxis a ha θ₂ x) = rotAxis a ha (θ₁ + θ₂) x := rotAxisFun_comp ha θ₁ θ₂ x
/-- Inverse of `rotAxis a ha θ` is `rotAxis a ha (-θ)`. -/
@[simp] lemma rotAxis_symm_eq {a : Euclid3} (ha : ‖a‖ = 1) (θ : ℝ) :
    (rotAxis a ha θ).symm = rotAxis a ha (-θ) := by ext x; rfl
/-- Lebesgue measure preservation of `rotAxis a ha θ`. -/
theorem measurePreserving_rotAxis {a : Euclid3} (ha : ‖a‖ = 1) (θ : ℝ) :
    MeasurePreserving (rotAxis a ha θ) volume volume := (rotAxis a ha θ).measurePreserving

/-- Angular derivative $\frac{d}{d\theta} R_a(\theta) x = a \times R_a(\theta) x$. -/
theorem hasDerivAt_rotAxis {a : Euclid3} (ha : ‖a‖ = 1) (x : Euclid3) (θ : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ rotAxis a ha τ x) (crossVec3Real a (rotAxis a ha θ x)) θ := by
  have hcos := (Real.hasDerivAt_cos θ).smul_const (x - ⟪x, a⟫_ℝ • a)
  have hsin := (Real.hasDerivAt_sin θ).smul_const (crossVec3Real a x)
  refine (((hasDerivAt_const θ (⟪x, a⟫_ℝ • a)).fun_add hcos).fun_add hsin).congr_deriv ?_
  have hc1 : crossVec3Real a (x - ⟪x, a⟫_ℝ • a) = crossVec3Real a x := by
    rw [sub_eq_add_neg, crossVec3Real_add_right, crossVec3Real_neg_right,
      crossVec3Real_smul_right, crossVec3Real_self, smul_zero, neg_zero, add_zero]
  have hc2 : crossVec3Real a (crossVec3Real a x) = -(x - ⟪x, a⟫_ℝ • a) := by
    rw [crossVec3Real_crossVec3Real_left, real_inner_self_eq_norm_sq, ha, one_pow, one_smul,
      real_inner_comm]; abel
  rw [rotAxis_apply, crossVec3Real_add_right, crossVec3Real_add_right, crossVec3Real_smul_right,
    crossVec3Real_self, smul_zero, zero_add, crossVec3Real_smul_right, crossVec3Real_smul_right,
    hc1, hc2, smul_neg, neg_smul, zero_add, add_comm]

/-- Specialization of `rotAxis` to the first coordinate axis $e_1$. -/
@[simp] lemma rotAxis_e1 (θ : ℝ) :
    rotAxis (EuclideanSpace.single 0 (1 : ℝ)) (by simp) θ = rotE1 θ := by
  ext x j
  have hinner : ⟪x, EuclideanSpace.single 0 (1 : ℝ)⟫_ℝ = x 0 := by simp [euclid3_inner_eq]
  fin_cases j
  · simp [rotAxis_apply, hinner]
  · simp [rotAxis_apply, hinner]; ring
  · simp [rotAxis_apply, hinner]; ring

private lemma rotAxis_pi_apply {u : Euclid3} (hu : ‖u‖ = 1) (x : Euclid3) :
    rotAxis u hu Real.pi x = (2 * ⟪x, u⟫_ℝ) • u - x := by
  rw [rotAxis_apply, Real.cos_pi, Real.sin_pi, zero_smul, add_zero]; ext j; simp; ring

private lemma rotAxis_pi_crossVec3Real {u : Euclid3} (hu : ‖u‖ = 1) (x y : Euclid3) :
    rotAxis u hu Real.pi (crossVec3Real x y) =
      crossVec3Real (rotAxis u hu Real.pi x) (rotAxis u hu Real.pi y) := by
  have hu2 : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 := by rw [← euclid3_norm_sq_eq, hu, one_pow]
  rw [rotAxis_pi_apply, rotAxis_pi_apply, rotAxis_pi_apply]
  ext j; fin_cases j <;> simp [euclid3_inner_eq]
  · linear_combination 2 * (x 1 * y 2 - x 2 * y 1) * hu2
  · linear_combination 2 * (x 2 * y 0 - x 0 * y 2) * hu2
  · linear_combination 2 * (x 0 * y 1 - x 1 * y 0) * hu2

private def alignE1Axis (a : Euclid3) : Euclid3 :=
  if 1 + a 0 = 0 then EuclideanSpace.single 1 (1 : ℝ)
  else ‖a + EuclideanSpace.single 0 (1 : ℝ)‖⁻¹ • (a + EuclideanSpace.single 0 (1 : ℝ))

private lemma norm_alignE1Axis {a : Euclid3} (ha : ‖a‖ = 1) : ‖alignE1Axis a‖ = 1 := by
  unfold alignE1Axis; split_ifs with hc
  · simp
  · have ha2 : a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 = 1 := by rw [← euclid3_norm_sq_eq, ha, one_pow]
    have hpos : 0 < 1 + a 0 :=
      lt_of_le_of_ne (by nlinarith [sq_nonneg (a 1), sq_nonneg (a 2)]) (Ne.symm hc)
    have hwnorm_sq : ‖a + EuclideanSpace.single 0 (1 : ℝ)‖ ^ 2 = 2 * (1 + a 0) := by
      rw [euclid3_norm_sq_eq]; simp; linarith
    have hwne : ‖a + EuclideanSpace.single 0 (1 : ℝ)‖ ≠ 0 := fun h0 ↦ by
      rw [h0] at hwnorm_sq; linarith
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (norm_nonneg _), inv_mul_cancel₀ hwne]

/-- Explicit $SO(3)$ linear isometry aligning the first coordinate vector $e_1$ with an arbitrary
unit vector $a \in \mathbb{R}^3$ ($\|a\| = 1$), constructed as a half-turn about the bisector of
$e_1$ and $a$ (or about $e_2$ when $a = -e_1$). -/
def alignE1 (a : Euclid3) (ha : ‖a‖ = 1) : Euclid3 ≃ₗᵢ[ℝ] Euclid3 :=
  rotAxis (alignE1Axis a) (norm_alignE1Axis ha) Real.pi

/-- `alignE1 a ha` maps $e_1$ to $a$. -/
@[simp] lemma alignE1_e1 {a : Euclid3} (ha : ‖a‖ = 1) :
    alignE1 a ha (EuclideanSpace.single 0 (1 : ℝ)) = a := by
  have ha2 : a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 = 1 := by rw [← euclid3_norm_sq_eq, ha, one_pow]
  rw [alignE1, rotAxis_pi_apply]; by_cases hc : 1 + a 0 = 0
  · have ha0 : a 0 = -1 := by linarith
    have ha1 : a 1 = 0 := by nlinarith [sq_nonneg (a 2)]
    have ha2' : a 2 = 0 := by nlinarith [sq_nonneg (a 1)]
    rw [show alignE1Axis a = EuclideanSpace.single 1 (1 : ℝ) by simp [alignE1Axis, hc]]
    ext j; fin_cases j <;> simp [euclid3_inner_eq, ha0, ha1, ha2']
  · let w : Euclid3 := a + EuclideanSpace.single 0 (1 : ℝ)
    have hw_sq : ‖w‖ ^ 2 = 2 * (1 + a 0) := by rw [euclid3_norm_sq_eq]; simp [w]; linarith
    have hwne : ‖w‖ ≠ 0 := by
      have hpos : 0 < 1 + a 0 :=
        lt_of_le_of_ne (by nlinarith [sq_nonneg (a 1), sq_nonneg (a 2)]) (Ne.symm hc)
      intro h0; rw [h0] at hw_sq; linarith
    rw [show alignE1Axis a = ‖w‖⁻¹ • w by simp [alignE1Axis, hc, w], inner_smul_right,
      show ⟪EuclideanSpace.single 0 (1 : ℝ), w⟫_ℝ = 1 + a 0 by simp [euclid3_inner_eq, w]; ring,
      smul_smul, show 2 * (‖w‖⁻¹ * (1 + a 0)) * ‖w‖⁻¹ = 1 by field_simp [hwne]; linarith, one_smul]
    dsimp [w]; abel

/-- `alignE1 a ha` is $SO(3)$-equivariant for the real 3D cross product. -/
theorem alignE1_crossVec3Real {a : Euclid3} (ha : ‖a‖ = 1) (u v : Euclid3) :
    alignE1 a ha (crossVec3Real u v) = crossVec3Real (alignE1 a ha u) (alignE1 a ha v) :=
  rotAxis_pi_crossVec3Real (norm_alignE1Axis ha) u v

/-- Conjugating `rotE1 θ` by `alignE1 a ha` yields `rotAxis a ha θ`. -/
theorem alignE1_rotE1_conj {a : Euclid3} (ha : ‖a‖ = 1) (θ : ℝ) (x : Euclid3) :
    alignE1 a ha (rotE1 θ ((alignE1 a ha).symm x)) = rotAxis a ha θ x := by
  let Q := alignE1 a ha; let y : Euclid3 := Q.symm x
  have hy_rot : rotE1 θ y = y 0 • EuclideanSpace.single 0 (1 : ℝ) +
      Real.cos θ • (y - y 0 • EuclideanSpace.single 0 (1 : ℝ)) +
      Real.sin θ • crossVec3Real (EuclideanSpace.single 0 (1 : ℝ)) y := by
    ext j; fin_cases j <;> simp <;> ring
  have hinner : ⟪Q y, a⟫_ℝ = y 0 := by
    rw [← alignE1_e1 ha]; change ⟪Q y, Q (EuclideanSpace.single 0 (1 : ℝ))⟫_ℝ = y 0
    rw [Q.inner_map_map]; simp [euclid3_inner_eq]
  have hcross : crossVec3Real a (Q y) = Q (crossVec3Real (EuclideanSpace.single 0 (1 : ℝ)) y) := by
    rw [← alignE1_e1 ha, ← alignE1_crossVec3Real ha]
  conv_rhs => rw [(Q.apply_symm_apply x).symm]
  change Q (rotE1 θ y) = rotAxis a ha θ (Q y)
  rw [hy_rot, map_add, map_add, map_smul, map_smul, map_sub, map_smul, map_smul,
    alignE1_e1 ha, ← hcross, ← hinner]; rfl

/-- $SO(3)$-equivariance of `crossVec3Real` under `rotAxis a ha θ`. -/
theorem rotAxis_crossVec3Real {a : Euclid3} (ha : ‖a‖ = 1) (θ : ℝ) (u v : Euclid3) :
    rotAxis a ha θ (crossVec3Real u v) =
      crossVec3Real (rotAxis a ha θ u) (rotAxis a ha θ v) := by
  let Q := alignE1 a ha
  have hsymm : ∀ w₁ w₂ : Euclid3, Q.symm (crossVec3Real w₁ w₂) =
      crossVec3Real (Q.symm w₁) (Q.symm w₂) := fun w₁ w₂ ↦ Q.injective <| by
    rw [Q.apply_symm_apply, alignE1_crossVec3Real ha, Q.apply_symm_apply, Q.apply_symm_apply]
  rw [← alignE1_rotE1_conj ha θ, ← alignE1_rotE1_conj ha θ, ← alignE1_rotE1_conj ha θ,
    hsymm, rotE1_crossVec3Real, ← alignE1_crossVec3Real ha]

end AxialRotation

/-! ### Rotating Heat Semigroup about $e_1$ and General Unit Axes -/

section RotHeatSemigroup

/-- Rotating heat semigroup about the $e_1$-axis:
$V(t, x) = R(\omega t)(K_t * \Phi)(R(-\omega t) x)$. -/
@[expose] def rotHeatReal (om t : ℝ) (Φ : Euclid3 → Euclid3) (x : Euclid3) : Euclid3 :=
  rotE1 (om * t) (heatConv t Φ (rotE1 (-om * t) x))

/-- Rotating heat semigroup about an arbitrary unit axis $a \in \mathbb{R}^3$ ($\|a\| = 1$):
$V_a(t, x) = R_a(\omega t)(K_t * \Phi)(R_a(-\omega t) x)$. -/
@[expose] def rotHeatAxis (a : Euclid3) (ha : ‖a‖ = 1) (om t : ℝ)
    (Φ : Euclid3 → Euclid3) (x : Euclid3) : Euclid3 :=
  rotAxis a ha (om * t) (heatConv t Φ (rotAxis a ha (-om * t) x))

/-- Value of `rotHeatReal` at `om = 0`. -/
@[simp] lemma rotHeatReal_zero_om (t : ℝ) (Φ : Euclid3 → Euclid3) (x : Euclid3) :
    rotHeatReal 0 t Φ x = heatConv t Φ x := by simp [rotHeatReal]
/-- Value of `rotHeatAxis` at `om = 0`. -/
@[simp] lemma rotHeatAxis_zero_om {a : Euclid3} (ha : ‖a‖ = 1) (t : ℝ)
    (Φ : Euclid3 → Euclid3) (x : Euclid3) :
    rotHeatAxis a ha 0 t Φ x = heatConv t Φ x := by simp [rotHeatAxis]
/-- Specialization of `rotHeatAxis` to $e_1$ recovers `rotHeatReal`. -/
@[simp] lemma rotHeatAxis_e1 (om t : ℝ) (Φ : Euclid3 → Euclid3) (x : Euclid3) :
    rotHeatAxis (EuclideanSpace.single 0 (1 : ℝ)) (by simp) om t Φ x =
      rotHeatReal om t Φ x := by simp [rotHeatAxis, rotHeatReal]

/-- Smoothness of `rotHeatAxis a ha om t Φ` for smooth compactly supported $\Phi$. -/
theorem contDiff_rotHeatAxis {a : Euclid3} (ha : ‖a‖ = 1) (om t : ℝ) {Φ : Euclid3 → Euclid3}
    (hΦ : ContDiff ℝ ∞ Φ) (hcs : HasCompactSupport Φ) :
    ContDiff ℝ ∞ (rotHeatAxis a ha om t Φ) :=
  ((rotAxis a ha (om * t)).toContinuousLinearEquiv.toContinuousLinearMap.contDiff).comp
    ((contDiff_heatConv t hΦ hcs).comp
      (rotAxis a ha (-om * t)).toContinuousLinearEquiv.toContinuousLinearMap.contDiff)

/-- Smoothness of `rotHeatReal om t Φ` for smooth compactly supported $\Phi$. -/
theorem contDiff_rotHeatReal (om t : ℝ) {Φ : Euclid3 → Euclid3}
    (hΦ : ContDiff ℝ ∞ Φ) (hcs : HasCompactSupport Φ) :
    ContDiff ℝ ∞ (rotHeatReal om t Φ) := by
  rw [show rotHeatReal om t Φ = rotHeatAxis (EuclideanSpace.single 0 (1 : ℝ)) (by simp) om t Φ from
    funext fun x ↦ (rotHeatAxis_e1 om t Φ x).symm]
  exact contDiff_rotHeatAxis (a := EuclideanSpace.single 0 (1 : ℝ)) (by simp) om t hΦ hcs

private lemma heatConv_comp_isometry (Q : Euclid3 ≃ₗᵢ[ℝ] Euclid3) (t : ℝ)
    {Φ : Euclid3 → Euclid3} (hΦ : Continuous Φ) (hcs : HasCompactSupport Φ) (z : Euclid3) :
    heatConv t Φ (Q z) = Q (heatConv t (fun y ↦ Q.symm (Φ (Q y))) z) := by
  let Ψ : Euclid3 → Euclid3 := fun y ↦ Q.symm (Φ (Q y))
  have hint_Ψ : Integrable (fun y : Euclid3 ↦ heatKernel3 t (z - y) • Ψ y) :=
    (((contDiff_heatKernel3 t).continuous.comp (continuous_const.sub continuous_id)).smul
      (Q.symm.continuous.comp (hΦ.comp Q.continuous))).integrable_of_hasCompactSupport
      ((hcs.comp_homeomorph Q.toHomeomorph).comp_left (map_zero Q.symm)).smul_left
  have hQ_comm : Q (∫ y : Euclid3, heatKernel3 t (z - y) • Ψ y) =
      ∫ y : Euclid3, Q (heatKernel3 t (z - y) • Ψ y) :=
    (Q.toContinuousLinearEquiv.toContinuousLinearMap.integral_comp_comm hint_Ψ).symm
  change heatConv t Φ (Q z) = Q (heatConv t Ψ z)
  rw [heatConv_apply, heatConv_apply, hQ_comm,
    show (fun y : Euclid3 ↦ Q (heatKernel3 t (z - y) • Ψ y)) =
        fun y ↦ heatKernel3 t (Q z - Q y) • Φ (Q y) from funext fun y ↦ by
      rw [map_smul, Q.apply_symm_apply, ← map_sub, heatKernel3_apply, heatKernel3_apply,
        Q.norm_map]]
  exact ((Q.measurePreserving).integral_comp Q.toHomeomorph.measurableEmbedding
    (fun w ↦ heatKernel3 t (Q z - w) • Φ w)).symm

/-- Conjugation identity reducing `rotHeatAxis` to `rotHeatReal` via `alignE1`. -/
theorem rotHeatAxis_eq_alignE1 {a : Euclid3} (ha : ‖a‖ = 1) (om t : ℝ)
    {Φ : Euclid3 → Euclid3} (hΦ : Continuous Φ) (hcs : HasCompactSupport Φ) (x : Euclid3) :
    rotHeatAxis a ha om t Φ x =
      alignE1 a ha (rotHeatReal om t (fun y ↦ (alignE1 a ha).symm (Φ (alignE1 a ha y)))
        ((alignE1 a ha).symm x)) := by
  let Q := alignE1 a ha; dsimp only [rotHeatAxis, rotHeatReal]
  rw [(alignE1_rotE1_conj ha (-om * t) x).symm, heatConv_comp_isometry Q t hΦ hcs,
    ← alignE1_rotE1_conj ha (om * t)]; simp [Q]

/-- Divergence-freeness of `rotHeatAxis a ha om t (curlReal φ)`. -/
theorem div_rotHeatAxis_curlReal {a : Euclid3} (ha : ‖a‖ = 1) (om t : ℝ) {φ : Euclid3 → Euclid3}
    (hφ : ContDiff ℝ ∞ φ) (hcs_φ : HasCompactSupport φ) (x : Euclid3) :
    ∑ k : Fin 3, partialDerivReal k (fun y ↦ rotHeatAxis a ha om t (curlReal φ) y k) x = 0 := by
  obtain ⟨hcd_curl, hcs_curl⟩ := contDiff_and_hasCompactSupport_curlReal hφ hcs_φ
  let R := rotAxis a ha (om * t); let g : Euclid3 → Euclid3 := heatConv t (curlReal φ)
  have hg_cd : ContDiff ℝ ∞ g := contDiff_heatConv t hcd_curl hcs_curl
  have hdiv_conj : ∑ k : Fin 3, partialDerivReal k (fun y ↦ R (g (R.symm y)) k) x =
      ∑ k : Fin 3, partialDerivReal k (fun y ↦ g y k) (R.symm x) := by
    let RL : Euclid3 →L[ℝ] Euclid3 := R.toContinuousLinearEquiv.toContinuousLinearMap
    let Rinv : Euclid3 →L[ℝ] Euclid3 := R.symm.toContinuousLinearEquiv.toContinuousLinearMap
    have hterm : ∀ k : Fin 3,
        partialDerivReal k (fun y ↦ R (g (R.symm y)) k) x =
          ⟪fderiv ℝ g (R.symm x) (R.symm (EuclideanSpace.single k 1)),
            R.symm (EuclideanSpace.single k (1 : ℝ))⟫_ℝ := fun k ↦ by
      have hproj : HasFDerivAt (fun y ↦ R (g (R.symm y)) k)
          ((EuclideanSpace.proj (𝕜 := ℝ) k).comp
            (RL.comp ((fderiv ℝ g (R.symm x)).comp Rinv))) x :=
        (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp x (RL.hasFDerivAt.comp x
          ((hg_cd.differentiable (by simp) (R.symm x)).hasFDerivAt.comp x Rinv.hasFDerivAt))
      rw [partialDerivReal_apply, hproj.fderiv, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        show (EuclideanSpace.proj (𝕜 := ℝ) k)
            (RL (fderiv ℝ g (R.symm x) (Rinv (EuclideanSpace.single k 1)))) =
            ⟪R (fderiv ℝ g (R.symm x) (R.symm (EuclideanSpace.single k 1))),
              EuclideanSpace.single k (1 : ℝ)⟫_ℝ by
          fin_cases k <;> simp [euclid3_inner_eq, RL, Rinv]]
      simpa using R.inner_map_map (fderiv ℝ g (R.symm x) (R.symm (EuclideanSpace.single k 1)))
        (R.symm (EuclideanSpace.single k (1 : ℝ)))
    simp_rw [hterm]
    let A : Euclid3 →L[ℝ] Euclid3 := fderiv ℝ g (R.symm x)
    have hterm2 : ∀ k : Fin 3, ⟪A (R.symm (EuclideanSpace.single k 1)),
        R.symm (EuclideanSpace.single k 1)⟫_ℝ =
        ∑ i : Fin 3, ∑ l : Fin 3,
          (R.symm (EuclideanSpace.single k 1) i * R.symm (EuclideanSpace.single k 1) l) *
            ⟪A (EuclideanSpace.single i 1), EuclideanSpace.single l 1⟫_ℝ := fun k ↦ by
      conv_lhs => rw [euclid3_eq_sum_single (R.symm (EuclideanSpace.single k 1))]
      rw [map_sum, sum_inner]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, inner_smul_left, RCLike.conj_to_real, inner_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ ↦ by rw [inner_smul_right]; ring
    change ∑ k : Fin 3, ⟪A (R.symm (EuclideanSpace.single k 1)),
      R.symm (EuclideanSpace.single k 1)⟫_ℝ = _
    simp_rw [hterm2]
    rw [sum_isometry_bilin R.symm
      (fun i l ↦ ⟪A (EuclideanSpace.single i 1), EuclideanSpace.single l 1⟫_ℝ)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hfd_k : HasFDerivAt (fun y ↦ g y k)
        ((EuclideanSpace.proj (𝕜 := ℝ) k).comp (fderiv ℝ g (R.symm x))) (R.symm x) :=
      (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp (R.symm x)
        (hg_cd.differentiable (by simp) (R.symm x)).hasFDerivAt
    rw [partialDerivReal_apply, hfd_k.fderiv]; fin_cases k <;> simp [A, euclid3_inner_eq]
  simp_rw [show ∀ y : Euclid3, rotHeatAxis a ha om t (curlReal φ) y = R (g (R.symm y)) from
    fun y ↦ by simp [rotHeatAxis, R, g, neg_mul]]
  rw [hdiv_conj]
  have hscs_curl : ∀ k : Fin 3,
      IsSmoothCompactSupportedOn (Set.univ : Set Euclid3) (fun y ↦ curlReal φ y k) :=
    isSmoothCompactSupportedOn_curlReal fun j ↦
      ⟨hcs_φ.comp_left (map_zero (EuclideanSpace.proj (𝕜 := ℝ) j)),
        (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp hφ, subset_univ _⟩
  have hterm : ∀ k : Fin 3, partialDerivReal k (fun y ↦ g y k) (R.symm x) =
      heatConv t (partialDerivReal k (fun y ↦ curlReal φ y k)) (R.symm x) := fun k ↦ by
    have hk := hscs_curl k
    rw [show (fun y ↦ g y k) = heatConv t (fun y ↦ curlReal φ y k) from
      funext fun y ↦ heatConv_euclid3_apply t hcd_curl.continuous hcs_curl y k]
    exact partialDerivReal_heatConv t hk.2.1 hk.1 k _
  simp_rw [hterm, heatConv_apply, smul_eq_mul]
  rw [← integral_finsetSum]
  · refine integral_eq_zero_of_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only; rw [← Finset.mul_sum, div_curlReal_eq_zero hφ y, mul_zero]; rfl
  · intro k _; have hk := (hscs_curl k).partialDerivReal k
    exact (((contDiff_heatKernel3 t).continuous.comp (continuous_const.sub continuous_id)).mul
      hk.2.1.continuous).integrable_of_hasCompactSupport hk.1.mul_left

/-- Divergence-freeness of `rotHeatReal om t (curlReal φ)`. -/
theorem div_rotHeatReal_curlReal (om t : ℝ) {φ : Euclid3 → Euclid3}
    (hφ : ContDiff ℝ ∞ φ) (hcs_φ : HasCompactSupport φ) (x : Euclid3) :
    ∑ k : Fin 3, partialDerivReal k (fun y ↦ rotHeatReal om t (curlReal φ) y k) x = 0 := by
  simpa only [← rotHeatAxis_e1] using
    div_rotHeatAxis_curlReal (a := EuclideanSpace.single 0 (1 : ℝ)) (by simp) om t hφ hcs_φ x

private lemma partialDerivReal_comp_rotE1_neg (θ : ℝ) {g : Euclid3 → ℝ} (hg : ContDiff ℝ ∞ g)
    (k : Fin 3) (x : Euclid3) :
    partialDerivReal k (fun y ↦ g (rotE1 (-θ) y)) x =
      match k with
      | ⟨0, _⟩ => partialDerivReal 0 g (rotE1 (-θ) x)
      | ⟨1, _⟩ => Real.cos θ * partialDerivReal 1 g (rotE1 (-θ) x) -
          Real.sin θ * partialDerivReal 2 g (rotE1 (-θ) x)
      | ⟨2, _⟩ => Real.sin θ * partialDerivReal 1 g (rotE1 (-θ) x) +
          Real.cos θ * partialDerivReal 2 g (rotE1 (-θ) x) := by
  rw [partialDerivReal_comp_isometry (rotE1 (-θ)) hg k x, Fin.sum_univ_three]
  fin_cases k
  · simp
  · simp [Real.cos_neg, Real.sin_neg]; ring
  · simp [Real.cos_neg, Real.sin_neg]

private lemma rotDrift_comp_rotE1_neg (θ : ℝ) {g : Euclid3 → ℝ} (hg : ContDiff ℝ ∞ g)
    (x : Euclid3) :
    ∑ k : Fin 3, crossE1Euclid3 x k * partialDerivReal k (fun y ↦ g (rotE1 (-θ) y)) x =
      ∑ k : Fin 3, crossE1Euclid3 (rotE1 (-θ) x) k * partialDerivReal k g (rotE1 (-θ) x) := by
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [crossE1Euclid3_zero, crossE1Euclid3_one, crossE1Euclid3_two, zero_mul, zero_add]
  rw [partialDerivReal_comp_rotE1_neg θ hg 1 x, partialDerivReal_comp_rotE1_neg θ hg 2 x]
  simp only [rotE1_one, rotE1_two, Real.cos_neg, Real.sin_neg]; ring

private lemma rotDrift_laplacian_comb (θ α β : ℝ) {g₁ g₂ : Euclid3 → ℝ}
    (hg₁ : ContDiff ℝ ∞ g₁) (hg₂ : ContDiff ℝ ∞ g₂) (x : Euclid3) :
    (∑ k : Fin 3, crossE1Euclid3 x k * partialDerivReal k
        (fun y ↦ α * g₁ (rotE1 (-θ) y) + β * g₂ (rotE1 (-θ) y)) x =
      α * (∑ k : Fin 3, crossE1Euclid3 (rotE1 (-θ) x) k * partialDerivReal k g₁ (rotE1 (-θ) x)) +
      β * (∑ k : Fin 3, crossE1Euclid3 (rotE1 (-θ) x) k *
        partialDerivReal k g₂ (rotE1 (-θ) x))) ∧
    (∑ m : Fin 3, partialDerivReal m (partialDerivReal m
        (fun y ↦ α * g₁ (rotE1 (-θ) y) + β * g₂ (rotE1 (-θ) y))) x =
      α * (∑ m : Fin 3, partialDerivReal m (partialDerivReal m g₁) (rotE1 (-θ) x)) +
      β * (∑ m : Fin 3, partialDerivReal m (partialDerivReal m g₂) (rotE1 (-θ) x))) := by
  have h1 : ContDiff ℝ ∞ (fun y ↦ g₁ (rotE1 (-θ) y)) :=
    hg₁.comp (rotE1 (-θ)).toContinuousLinearEquiv.toContinuousLinearMap.contDiff
  have h2 : ContDiff ℝ ∞ (fun y ↦ g₂ (rotE1 (-θ) y)) :=
    hg₂.comp (rotE1 (-θ)).toContinuousLinearEquiv.toContinuousLinearMap.contDiff
  refine ⟨?_, ?_⟩
  · have hterm : ∀ k : Fin 3, crossE1Euclid3 x k * partialDerivReal k
        (fun y ↦ α * g₁ (rotE1 (-θ) y) + β * g₂ (rotE1 (-θ) y)) x =
        α * (crossE1Euclid3 x k * partialDerivReal k (fun y ↦ g₁ (rotE1 (-θ) y)) x) +
        β * (crossE1Euclid3 x k * partialDerivReal k (fun y ↦ g₂ (rotE1 (-θ) y)) x) := fun k ↦ by
      rw [partialDerivReal_lin_add k _ _ h1 h2 x]; ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum,
      rotDrift_comp_rotE1_neg θ hg₁ x, rotDrift_comp_rotE1_neg θ hg₂ x]
  · have hterm : ∀ m : Fin 3, partialDerivReal m (partialDerivReal m
        (fun y ↦ α * g₁ (rotE1 (-θ) y) + β * g₂ (rotE1 (-θ) y))) x =
        α * partialDerivReal m (partialDerivReal m (fun y ↦ g₁ (rotE1 (-θ) y))) x +
        β * partialDerivReal m (partialDerivReal m (fun y ↦ g₂ (rotE1 (-θ) y))) x := fun m ↦ by
      have hinner : partialDerivReal m (fun y ↦ α * g₁ (rotE1 (-θ) y) + β * g₂ (rotE1 (-θ) y)) =
          fun y ↦ α * partialDerivReal m (fun z ↦ g₁ (rotE1 (-θ) z)) y +
            β * partialDerivReal m (fun z ↦ g₂ (rotE1 (-θ) z)) y :=
        funext fun y ↦ partialDerivReal_lin_add m _ _ h1 h2 y
      rw [hinner, partialDerivReal_lin_add m _ _ (contDiff_partialDerivReal m h1)
        (contDiff_partialDerivReal m h2) x]
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum,
      sum_partialDerivReal_twice_comp_isometry (rotE1 (-θ)) hg₁ x,
      sum_partialDerivReal_twice_comp_isometry (rotE1 (-θ)) hg₂ x]

/-- Exact adjoint rotating-Oseen PDE satisfied by `rotHeatReal`:
$\partial_t V = \omega(e_1 \times V) - \omega((e_1 \times x) \cdot \nabla) V + \Delta V$. -/
theorem hasDerivAt_rotHeatReal {t : ℝ} (ht : 0 < t) (om : ℝ) {Φ : Euclid3 → Euclid3}
    (hΦ : ContDiff ℝ ∞ Φ) (hcs : HasCompactSupport Φ) (j : Fin 3) (x : Euclid3) :
    HasDerivAt (fun τ : ℝ ↦ rotHeatReal om τ Φ x j)
      (om * crossE1Euclid3 (rotHeatReal om t Φ x) j -
        om * ∑ k : Fin 3, crossE1Euclid3 x k *
          partialDerivReal k (fun y ↦ rotHeatReal om t Φ y j) x +
        ∑ m : Fin 3, partialDerivReal m
          (partialDerivReal m (fun y ↦ rotHeatReal om t Φ y j)) x) t := by
  have hΦc : ∀ i : Fin 3, ContDiff ℝ ∞ (fun y ↦ Φ y i) :=
    fun i ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hΦ
  have hcsc : ∀ i : Fin 3, HasCompactSupport (fun y ↦ Φ y i) :=
    fun i ↦ hcs.comp_left (map_zero (EuclideanSpace.proj (𝕜 := ℝ) i))
  let g : Fin 3 → Euclid3 → ℝ := fun i ↦ heatConv t (fun y ↦ Φ y i)
  have hgc : ∀ i : Fin 3, ContDiff ℝ ∞ (g i) := fun i ↦ contDiff_heatConv t (hΦc i) (hcsc i)
  let r : Euclid3 := rotE1 (-om * t) x
  have hcomp_t : ∀ i : Fin 3, ∀ τ : ℝ,
      heatConv τ Φ (rotE1 (-om * τ) x) i = heatConv τ (fun y ↦ Φ y i) (rotE1 (-om * τ) x) :=
    fun i τ ↦ heatConv_euclid3_apply τ hΦ.continuous hcs _ i
  have hdw : ∀ i : Fin 3, HasDerivAt (fun τ ↦ heatConv τ Φ (rotE1 (-om * τ) x) i)
      ((∑ m : Fin 3, partialDerivReal m (partialDerivReal m (g i)) r) -
        om * ∑ k : Fin 3, crossE1Euclid3 r k * partialDerivReal k (g i) r) t := fun i ↦ by
    simpa only [hcomp_t i] using hasDerivAt_heatConv_rot_time ht om (hΦc i) (hcsc i) x
  have hneg_om : -om * t = -(om * t) := by ring
  have hlin : HasDerivAt (fun τ : ℝ ↦ om * τ) om t := by simpa using (hasDerivAt_id t).const_mul om
  have hcos : HasDerivAt (fun τ : ℝ ↦ Real.cos (om * τ)) (-Real.sin (om * t) * om) t :=
    (Real.hasDerivAt_cos (om * t)).comp t hlin
  have hsin : HasDerivAt (fun τ : ℝ ↦ Real.sin (om * τ)) (Real.cos (om * t) * om) t :=
    (Real.hasDerivAt_sin (om * t)).comp t hlin
  have hV_comp : ∀ y : Euclid3, ∀ i : Fin 3,
      heatConv t Φ (rotE1 (-om * t) y) i = g i (rotE1 (-(om * t)) y) := fun y i ↦ by
    rw [heatConv_euclid3_apply t hΦ.continuous hcs _ i, hneg_om]
  rcases fin3_eq j with rfl | rfl | rfl
  · rw [show (fun τ ↦ rotHeatReal om τ Φ x 0) = fun τ ↦ heatConv τ Φ (rotE1 (-om * τ) x) 0 from
      funext fun τ ↦ by simp [rotHeatReal]]
    refine (hdw 0).congr_deriv ?_
    rw [show (fun y ↦ rotHeatReal om t Φ y 0) = fun y ↦ g 0 (rotE1 (-(om * t)) y) from
        funext fun y ↦ by rw [rotHeatReal, rotE1_zero, hV_comp y 0],
      rotDrift_comp_rotE1_neg (om * t) (hgc 0) x,
      sum_partialDerivReal_twice_comp_isometry (rotE1 (-(om * t))) (hgc 0) x]
    simp [r, hneg_om, crossE1Euclid3_zero]; ring
  · rw [show (fun τ ↦ rotHeatReal om τ Φ x 1) = fun τ ↦
        Real.cos (om * τ) * heatConv τ Φ (rotE1 (-om * τ) x) 1 -
          Real.sin (om * τ) * heatConv τ Φ (rotE1 (-om * τ) x) 2 from
      funext fun τ ↦ by simp [rotHeatReal]]
    refine ((hcos.fun_mul (hdw 1)).fun_sub (hsin.fun_mul (hdw 2))).congr_deriv ?_
    obtain ⟨hdrift1, hlap1⟩ := rotDrift_laplacian_comb (om * t)
      (Real.cos (om * t)) (-Real.sin (om * t)) (hgc 1) (hgc 2) x
    rw [show (fun y ↦ rotHeatReal om t Φ y 1) = fun y ↦
        Real.cos (om * t) * g 1 (rotE1 (-(om * t)) y) +
          (-Real.sin (om * t)) * g 2 (rotE1 (-(om * t)) y) from
        funext fun y ↦ by rw [rotHeatReal, rotE1_one, hV_comp y 1, hV_comp y 2]; ring,
      hdrift1, hlap1]
    simp [r, hneg_om, crossE1Euclid3_one, rotHeatReal]; ring
  · rw [show (fun τ ↦ rotHeatReal om τ Φ x 2) = fun τ ↦
        Real.sin (om * τ) * heatConv τ Φ (rotE1 (-om * τ) x) 1 +
          Real.cos (om * τ) * heatConv τ Φ (rotE1 (-om * τ) x) 2 from
      funext fun τ ↦ by simp [rotHeatReal]]
    refine ((hsin.fun_mul (hdw 1)).fun_add (hcos.fun_mul (hdw 2))).congr_deriv ?_
    obtain ⟨hdrift2, hlap2⟩ := rotDrift_laplacian_comb (om * t)
      (Real.sin (om * t)) (Real.cos (om * t)) (hgc 1) (hgc 2) x
    rw [show (fun y ↦ rotHeatReal om t Φ y 2) = fun y ↦
        Real.sin (om * t) * g 1 (rotE1 (-(om * t)) y) +
          Real.cos (om * t) * g 2 (rotE1 (-(om * t)) y) from
        funext fun y ↦ by rw [rotHeatReal, rotE1_two, hV_comp y 1, hV_comp y 2],
      hdrift2, hlap2]
    simp [r, hneg_om, crossE1Euclid3_two, rotHeatReal]; ring

/-- Exact adjoint rotating-Oseen PDE satisfied by `rotHeatAxis`:
$\partial_t V_a = \omega(a \times V_a) - \omega((a \times x) \cdot \nabla) V_a + \Delta V_a$. -/
theorem hasDerivAt_rotHeatAxis {a : Euclid3} (ha : ‖a‖ = 1) {t : ℝ} (ht : 0 < t) (om : ℝ)
    {Φ : Euclid3 → Euclid3} (hΦ : ContDiff ℝ ∞ Φ) (hcs : HasCompactSupport Φ)
    (j : Fin 3) (x : Euclid3) :
    HasDerivAt (fun τ : ℝ ↦ rotHeatAxis a ha om τ Φ x j)
      (om * crossVec3Real a (rotHeatAxis a ha om t Φ x) j -
        om * ∑ k : Fin 3, crossVec3Real a x k *
          partialDerivReal k (fun y ↦ rotHeatAxis a ha om t Φ y j) x +
        ∑ m : Fin 3, partialDerivReal m
          (partialDerivReal m (fun y ↦ rotHeatAxis a ha om t Φ y j)) x) t := by
  let Q := alignE1 a ha
  let QL : Euclid3 →L[ℝ] Euclid3 := Q.toContinuousLinearEquiv.toContinuousLinearMap
  let QinvL : Euclid3 →L[ℝ] Euclid3 := Q.symm.toContinuousLinearEquiv.toContinuousLinearMap
  let Ψ : Euclid3 → Euclid3 := fun y ↦ Q.symm (Φ (Q y))
  have hΨ_cd : ContDiff ℝ ∞ Ψ := QinvL.contDiff.comp (hΦ.comp QL.contDiff)
  have hΨ_cs : HasCompactSupport Ψ :=
    (hcs.comp_homeomorph Q.toHomeomorph).comp_left (map_zero Q.symm)
  let W : Euclid3 → Euclid3 := rotHeatReal om t Ψ
  have hW_cd : ContDiff ℝ ∞ W := contDiff_rotHeatReal om t hΨ_cd hΨ_cs
  let z : Euclid3 := Q.symm x
  let dvec : Fin 3 → ℝ := fun i ↦
    om * crossE1Euclid3 (W z) i -
      om * ∑ k : Fin 3, crossE1Euclid3 z k * partialDerivReal k (fun y ↦ W y i) z +
      ∑ m : Fin 3, partialDerivReal m (partialDerivReal m (fun y ↦ W y i)) z
  have hcomp_deriv : ∀ i : Fin 3, HasDerivAt (fun τ : ℝ ↦ rotHeatReal om τ Ψ z i) (dvec i) t :=
    fun i ↦ hasDerivAt_rotHeatReal ht om hΨ_cd hΨ_cs i z
  have hV_deriv : HasDerivAt (fun τ : ℝ ↦ Q (rotHeatReal om τ Ψ z))
      (Q (WithLp.toLp 2 dvec)) t := by
    have hsum_deriv : HasDerivAt
        (fun τ : ℝ ↦ ∑ i : Fin 3, rotHeatReal om τ Ψ z i • EuclideanSpace.single i (1 : ℝ))
        (∑ i : Fin 3, dvec i • EuclideanSpace.single i (1 : ℝ)) t :=
      HasDerivAt.fun_sum fun i _ ↦ (hcomp_deriv i).smul_const (EuclideanSpace.single i (1 : ℝ))
    rw [show (fun τ : ℝ ↦ ∑ i : Fin 3, rotHeatReal om τ Ψ z i • EuclideanSpace.single i (1 : ℝ)) =
        fun τ ↦ rotHeatReal om τ Ψ z from
      funext fun τ ↦ (euclid3_eq_sum_single _).symm] at hsum_deriv
    exact QL.hasFDerivAt.comp_hasDerivAt t
      (hsum_deriv.congr_deriv (euclid3_eq_sum_single (WithLp.toLp 2 dvec)).symm)
  have hproj_deriv := (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt t hV_deriv
  rw [show (fun τ : ℝ ↦ rotHeatAxis a ha om τ Φ x j) = fun τ ↦ (Q (rotHeatReal om τ Ψ z)) j from
    funext fun τ ↦ by rw [rotHeatAxis_eq_alignE1 ha om τ hΦ.continuous hcs x]]
  refine hproj_deriv.congr_deriv ?_
  have hEq_y : ∀ y : Euclid3, rotHeatAxis a ha om t Φ y = Q (W (Q.symm y)) :=
    fun y ↦ rotHeatAxis_eq_alignE1 ha om t hΦ.continuous hcs y
  let d1 : Euclid3 := WithLp.toLp 2 fun i : Fin 3 ↦ om * crossE1Euclid3 (W z) i
  let d2 : Euclid3 := WithLp.toLp 2 fun i : Fin 3 ↦
    om * ∑ k : Fin 3, crossE1Euclid3 z k * partialDerivReal k (fun y ↦ W y i) z
  let d3 : Euclid3 := WithLp.toLp 2 fun i : Fin 3 ↦
    ∑ m : Fin 3, partialDerivReal m (partialDerivReal m (fun y ↦ W y i)) z
  rw [show (EuclideanSpace.proj (𝕜 := ℝ) j) (Q _) = Q _ j from rfl,
    show WithLp.toLp 2 dvec = d1 - d2 + d3 by ext i; rfl, map_add, map_sub]
  simp only [PiLp.add_apply, PiLp.sub_apply]
  have h1 : Q d1 j = om * crossVec3Real a (rotHeatAxis a ha om t Φ x) j := by
    rw [show d1 = om • crossVec3Real (EuclideanSpace.single 0 1) (W z) by ext i; simp [d1],
      map_smul, alignE1_crossVec3Real ha, alignE1_e1 ha,
      ← rotHeatAxis_eq_alignE1 ha om t hΦ.continuous hcs x]; rfl
  have h2 : Q d2 j = om * ∑ k : Fin 3, crossVec3Real a x k *
      partialDerivReal k (fun y ↦ rotHeatAxis a ha om t Φ y j) x := by
    have hz_cross : crossE1Euclid3 z = Q.symm (crossVec3Real a x) := by
      apply Q.injective
      rw [Q.apply_symm_apply, ← crossVec3Real_e1_eq z, alignE1_crossVec3Real ha, alignE1_e1 ha,
        Q.apply_symm_apply]
    have hd2_eq : d2 = om • fderiv ℝ W z (crossE1Euclid3 z) := by
      ext i; simp only [d2, PiLp.smul_apply, smul_eq_mul]; congr 1
      exact sum_mul_partialDerivReal_eq_fderiv hW_cd (crossE1Euclid3 z) z
        (EuclideanSpace.proj (𝕜 := ℝ) i)
    have hV_fderiv : fderiv ℝ (fun y ↦ rotHeatAxis a ha om t Φ y) x (crossVec3Real a x) =
        Q (fderiv ℝ W z (crossE1Euclid3 z)) := by
      rw [show (fun y ↦ rotHeatAxis a ha om t Φ y) = fun y ↦ Q (W (Q.symm y)) from funext hEq_y]
      have hW_fd : HasFDerivAt W (fderiv ℝ W z) (QinvL x) :=
        (hW_cd.differentiable (by simp) z).hasFDerivAt
      have hWQ_fd : HasFDerivAt (W ∘ QinvL) ((fderiv ℝ W z).comp QinvL) x :=
        HasFDerivAt.comp x hW_fd QinvL.hasFDerivAt
      have hfd : HasFDerivAt (fun y ↦ Q (W (Q.symm y))) (QL.comp ((fderiv ℝ W z).comp QinvL)) x :=
        QL.hasFDerivAt.comp x hWQ_fd
      rw [hfd.fderiv]; simp [QL, QinvL, hz_cross]
    rw [hd2_eq, map_smul, PiLp.smul_apply, smul_eq_mul, ← hV_fderiv]
    congr 1
    exact (sum_mul_partialDerivReal_eq_fderiv (contDiff_rotHeatAxis ha om t hΦ hcs)
      (crossVec3Real a x) x (EuclideanSpace.proj (𝕜 := ℝ) j)).symm
  have h3 : Q d3 j = ∑ m : Fin 3, partialDerivReal m
      (partialDerivReal m (fun y ↦ rotHeatAxis a ha om t Φ y j)) x := by
    have hQW_cd : ContDiff ℝ ∞ (fun w ↦ (Q (W w)) j) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp QL.contDiff).comp hW_cd
    have hEq_j : (fun y ↦ rotHeatAxis a ha om t Φ y j) =
        fun y ↦ (fun w ↦ (Q (W w)) j) (Q.symm y) := funext fun y ↦ by rw [hEq_y]
    rw [hEq_j, sum_partialDerivReal_twice_comp_isometry Q.symm hQW_cd x]
    have hQ_lin : (fun w ↦ (Q (W w)) j) =
        fun w ↦ ∑ i : Fin 3, (Q (EuclideanSpace.single i 1) j) * W w i := funext fun w ↦ by
      change (EuclideanSpace.proj (𝕜 := ℝ) j) (Q (W w)) = _
      conv_lhs => rw [euclid3_eq_sum_single (W w), map_sum, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, map_smul, smul_eq_mul, mul_comm]; rfl
    have hWc : ∀ i : Fin 3, ContDiff ℝ ∞ (fun w ↦ W w i) :=
      fun i ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hW_cd
    have hterm_lap : ∀ m : Fin 3,
        partialDerivReal m (partialDerivReal m (fun w ↦ (Q (W w)) j)) (Q.symm x) =
          ∑ i : Fin 3, (Q (EuclideanSpace.single i 1) j) *
            partialDerivReal m (partialDerivReal m (fun w ↦ W w i)) (Q.symm x) := fun m ↦ by
      have h1_eq : partialDerivReal m (fun w ↦ (Q (W w)) j) =
          fun w ↦ ∑ i : Fin 3, (Q (EuclideanSpace.single i 1) j) *
            partialDerivReal m (fun u ↦ W u i) w :=
        funext fun w ↦ by rw [hQ_lin]; exact partialDerivReal_finsetSum_mul m _ hWc w
      rw [h1_eq]
      exact partialDerivReal_finsetSum_mul m _ (fun i ↦ contDiff_partialDerivReal m (hWc i)) _
    simp_rw [hterm_lap]
    rw [Finset.sum_comm]
    change (EuclideanSpace.proj (𝕜 := ℝ) j) (Q d3) = _
    conv_lhs => rw [euclid3_eq_sum_single d3, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, map_smul, smul_eq_mul, mul_comm]
    change (Q (EuclideanSpace.single i 1) j) *
        (∑ m : Fin 3, partialDerivReal m (partialDerivReal m (fun w ↦ W w i)) (Q.symm x)) = _
    rw [Finset.mul_sum]
  rw [h1, h2, h3]

/-- Heat-convolution curl integration-by-parts identity on $\mathbb{R}^3$:
$(K_t * (\nabla \times \varphi))(z) = \int_{\mathbb{R}^3} \nabla K_t(z - y) \times \varphi(y)\,dy$.
-/
theorem heatConv_curlReal_eq {t : ℝ} (ht : 0 < t) {φ : Euclid3 → Euclid3}
    (hφ : ContDiff ℝ ∞ φ) (hcs_φ : HasCompactSupport φ) (z : Euclid3) :
    heatConv t (curlReal φ) z =
      ∫ y : Euclid3, crossVec3Real (gradHeatKernel3 t (z - y)) (φ y) := by
  obtain ⟨hcd, hcs⟩ := contDiff_and_hasCompactSupport_curlReal hφ hcs_φ
  have hφc : ∀ j : Fin 3, ContDiff ℝ ∞ (fun y ↦ φ y j) :=
    fun j ↦ (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp hφ
  have hcsc : ∀ j : Fin 3, HasCompactSupport (fun y ↦ φ y j) :=
    fun j ↦ hcs_φ.comp_left (map_zero (EuclideanSpace.proj (𝕜 := ℝ) j))
  have hK : Continuous (fun y : Euclid3 ↦ heatKernel3 t (z - y)) :=
    (contDiff_heatKernel3 t).continuous.comp (continuous_const.sub continuous_id)
  have hG : Continuous (fun y : Euclid3 ↦ gradHeatKernel3 t (z - y)) := by
    rw [show (fun y : Euclid3 ↦ gradHeatKernel3 t (z - y)) =
        fun y ↦ (-(1 / (2 * t)) * heatKernel3 t (z - y)) • (z - y) from
      funext fun y ↦ gradHeatKernel3_apply t (z - y)]
    exact (continuous_const.mul hK).smul (continuous_const.sub continuous_id)
  have hint_r : Integrable (fun y : Euclid3 ↦
      crossVec3Real (gradHeatKernel3 t (z - y)) (φ y)) := by
    have hcs_cross : HasCompactSupport (fun y : Euclid3 ↦
        crossVec3Real (gradHeatKernel3 t (z - y)) (φ y)) := by
      refine hcs_φ.of_isClosed_subset (isClosed_tsupport _) (closure_minimal (fun y hy ↦ ?_)
        (isClosed_tsupport _))
      by_contra hmem; apply hy
      dsimp only; rw [image_eq_zero_of_notMem_tsupport hmem, crossVec3Real_zero_right]
    exact (continuous_crossVec3Real.comp (hG.prodMk hφ.continuous)).integrable_of_hasCompactSupport
      hcs_cross
  have hproj : ∀ j : Fin 3,
      (∫ y : Euclid3, crossVec3Real (gradHeatKernel3 t (z - y)) (φ y)) j =
      ∫ y : Euclid3, crossVec3Real (gradHeatKernel3 t (z - y)) (φ y) j := fun j ↦
    ((EuclideanSpace.proj (𝕜 := ℝ) j : Euclid3 →L[ℝ] ℝ).integral_comp_comm hint_r).symm
  have hint_prod : ∀ a b : Fin 3,
      Integrable (fun y : Euclid3 ↦ gradHeatKernel3 t (z - y) a * φ y b) := fun a b ↦
    (((EuclideanSpace.proj (𝕜 := ℝ) a).continuous.comp hG).mul
      (hφc b).continuous).integrable_of_hasCompactSupport (hcsc b).mul_left
  have hsub_hc : ∀ (a b c d : Fin 3),
      heatConv t (fun y ↦ partialDerivReal a (fun w ↦ φ w b) y -
          partialDerivReal c (fun w ↦ φ w d) y) z =
        heatConv t (partialDerivReal a (fun w ↦ φ w b)) z -
          heatConv t (partialDerivReal c (fun w ↦ φ w d)) z := fun a b c d ↦ by
    simp only [heatConv_apply, smul_eq_mul, mul_sub]
    exact integral_sub
      ((hK.mul (contDiff_partialDerivReal a (hφc b)).continuous).integrable_of_hasCompactSupport
        ((hasCompactSupport_partialDerivReal a (hcsc b)).mul_left))
      ((hK.mul (contDiff_partialDerivReal c (hφc d)).continuous).integrable_of_hasCompactSupport
        ((hasCompactSupport_partialDerivReal c (hcsc d)).mul_left))
  ext j
  rw [heatConv_euclid3_apply t hcd.continuous hcs z j, hproj j]
  rcases fin3_eq j with rfl | rfl | rfl
  · simp only [curlReal_zero, crossVec3Real_zero]
    rw [hsub_hc 1 2 2 1, heatConv_partialDerivReal_eq_gradHeatKernel3 ht (hφc 2) (hcsc 2) 1 z,
      heatConv_partialDerivReal_eq_gradHeatKernel3 ht (hφc 1) (hcsc 1) 2 z,
      ← integral_sub (hint_prod 1 2) (hint_prod 2 1)]
  · simp only [curlReal_one, crossVec3Real_one]
    rw [hsub_hc 2 0 0 2, heatConv_partialDerivReal_eq_gradHeatKernel3 ht (hφc 0) (hcsc 0) 2 z,
      heatConv_partialDerivReal_eq_gradHeatKernel3 ht (hφc 2) (hcsc 2) 0 z,
      ← integral_sub (hint_prod 2 0) (hint_prod 0 2)]
  · simp only [curlReal_two, crossVec3Real_two]
    rw [hsub_hc 0 1 1 0, heatConv_partialDerivReal_eq_gradHeatKernel3 ht (hφc 1) (hcsc 1) 0 z,
      heatConv_partialDerivReal_eq_gradHeatKernel3 ht (hφc 0) (hcsc 0) 1 z,
      ← integral_sub (hint_prod 0 1) (hint_prod 1 0)]

/-- Curl integration-by-parts representation of `rotHeatReal om t (curlReal φ)` directly over
real `Euclid3`:
$V(t, x) = R(\omega t) \int_{\mathbb{R}^3} \nabla K_t(R(-\omega t) x - y) \times \varphi(y)\,dy$. -/
theorem rotHeatReal_curlReal_eq {t : ℝ} (ht : 0 < t) (om : ℝ) {φ : Euclid3 → Euclid3}
    (hφ : ContDiff ℝ ∞ φ) (hcs_φ : HasCompactSupport φ) (x : Euclid3) :
    rotHeatReal om t (curlReal φ) x =
      rotE1 (om * t) (∫ y : Euclid3,
        crossVec3Real (gradHeatKernel3 t (rotE1 (-om * t) x - y)) (φ y)) := by
  rw [rotHeatReal, heatConv_curlReal_eq ht hφ hcs_φ]

/-- Curl integration-by-parts representation of `rotHeatAxis a ha om t (curlReal φ)` directly over
real `Euclid3`:
$V_a(t, x) = R_a(\omega t) \int_{\mathbb{R}^3} \nabla K_t(R_a(-\omega t) x - y) \times
\varphi(y)\,dy$. -/
theorem rotHeatAxis_curlReal_eq {a : Euclid3} (ha : ‖a‖ = 1) {t : ℝ} (ht : 0 < t) (om : ℝ)
    {φ : Euclid3 → Euclid3} (hφ : ContDiff ℝ ∞ φ) (hcs_φ : HasCompactSupport φ) (x : Euclid3) :
    rotHeatAxis a ha om t (curlReal φ) x =
      rotAxis a ha (om * t) (∫ y : Euclid3,
        crossVec3Real (gradHeatKernel3 t (rotAxis a ha (-om * t) x - y)) (φ y)) := by
  rw [rotHeatAxis, heatConv_curlReal_eq ht hφ hcs_φ]

private lemma continuous_rotAxis_pair {a : Euclid3} (ha : ‖a‖ = 1) (c : ℝ) :
    Continuous (fun p : ℝ × Euclid3 ↦ rotAxis a ha (c * p.1) p.2) := by
  rw [show (fun p : ℝ × Euclid3 ↦ rotAxis a ha (c * p.1) p.2) = fun p ↦
      ⟪p.2, a⟫_ℝ • a + Real.cos (c * p.1) • (p.2 - ⟪p.2, a⟫_ℝ • a) +
        Real.sin (c * p.1) • crossVec3Real a p.2 from funext fun p ↦ rotAxis_apply ha _ _]
  have hinn : Continuous (fun p : ℝ × Euclid3 ↦ ⟪p.2, a⟫_ℝ) := continuous_snd.inner continuous_const
  exact ((hinn.smul continuous_const).add
    ((Real.continuous_cos.comp (continuous_const.mul continuous_fst)).smul
      (continuous_snd.sub (hinn.smul continuous_const)))).add
    ((Real.continuous_sin.comp (continuous_const.mul continuous_fst)).smul
      (continuous_crossVec3Real.comp (continuous_const.prodMk continuous_snd)))

/-- Pointwise convergence `rotHeatAxis a ha om t Φ x → Φ x` as $t \to 0^+$. -/
theorem tendsto_rotHeatAxis_zero {a : Euclid3} (ha : ‖a‖ = 1) (om : ℝ)
    {Φ : Euclid3 → Euclid3} (hΦ : Continuous Φ) (hcs : HasCompactSupport Φ) (x : Euclid3) :
    Tendsto (fun t : ℝ ↦ rotHeatAxis a ha om t Φ x) (𝓝[>] 0) (𝓝 (Φ x)) := by
  obtain ⟨_, M, _, _, _, hM⟩ := exists_support_radius_and_bound hΦ hcs
  have huc : UniformContinuous Φ := hcs.uniformContinuous_of_continuous hΦ
  have hrot_neg : Tendsto (fun t : ℝ ↦ rotAxis a ha (-om * t) x) (𝓝[>] 0) (𝓝 x) := by
    have hlin : HasDerivAt (fun t : ℝ ↦ -om * t) (-om) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-om)
    have h0 : Tendsto (fun t : ℝ ↦ rotAxis a ha (-om * t) x) (𝓝[>] 0)
        (𝓝 (rotAxis a ha (-om * 0) x)) :=
      (HasDerivAt.scomp 0 (hasDerivAt_rotAxis ha x (-om * 0)) hlin).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds
    rwa [mul_zero, rotAxis_zero_angle] at h0
  have hinner : Tendsto (fun t : ℝ ↦ heatConv t Φ (rotAxis a ha (-om * t) x))
      (𝓝[>] 0) (𝓝 (Φ x)) := by
    have h0 := tendsto_heatConv_zero hΦ hM x
    rw [Metric.tendsto_nhds] at h0 ⊢
    intro ε hε
    obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuous_iff.mp huc (ε / 2) (half_pos hε)
    filter_upwards [self_mem_nhdsWithin, (Metric.tendsto_nhds.mp hrot_neg) δ hδ,
      h0 (ε / 2) (half_pos hε)] with t ht hr h0t
    have ht0 : 0 < t := ht
    have hdiff : dist (heatConv t Φ (rotAxis a ha (-om * t) x)) (heatConv t Φ x) ≤ ε / 2 := by
      rw [dist_eq_norm, heatConv_eq_sub, heatConv_eq_sub]
      have hint_z : ∀ z : Euclid3, Integrable (fun w : Euclid3 ↦ heatKernel3 t w • Φ (z - w)) :=
        fun z ↦ (((contDiff_heatKernel3 t).continuous.smul
          (hΦ.comp (continuous_const.sub continuous_id)))).integrable_of_hasCompactSupport
          ((hcs.comp_homeomorph (Homeomorph.subLeft z)).smul_left)
      rw [← integral_sub (hint_z _) (hint_z _),
        show (fun w : Euclid3 ↦ heatKernel3 t w • Φ (rotAxis a ha (-om * t) x - w) -
            heatKernel3 t w • Φ (x - w)) = fun w ↦ heatKernel3 t w •
            (Φ (rotAxis a ha (-om * t) x - w) - Φ (x - w)) from
          funext fun w ↦ (smul_sub _ _ _).symm]
      calc ‖∫ w : Euclid3, heatKernel3 t w • (Φ (rotAxis a ha (-om * t) x - w) - Φ (x - w))‖
          ≤ ∫ w : Euclid3, ‖heatKernel3 t w • (Φ (rotAxis a ha (-om * t) x - w) - Φ (x - w))‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ w : Euclid3, heatKernel3 t w * (ε / 2) :=
            integral_mono ((hint_z _).sub (hint_z _) |>.congr
              (Eventually.of_forall fun w ↦ (smul_sub _ _ _).symm)).norm
              ((integrable_heatKernel3 ht0).mul_const _) fun w ↦ by
              rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (heatKernel3_nonneg ht0 _)]
              refine mul_le_mul_of_nonneg_left ?_ (heatKernel3_nonneg ht0 _)
              rw [← dist_eq_norm]
              exact le_of_lt (hδ' (by simpa [dist_eq_norm, sub_sub_sub_cancel_right] using hr))
        _ = ε / 2 := by rw [integral_mul_const, integral_heatKernel3 ht0, one_mul]
    exact (dist_triangle _ (heatConv t Φ x) _).trans_lt (by linarith)
  have hlim := ((continuous_rotAxis_pair ha om).continuousAt (x := (0, Φ x))).tendsto.comp
    ((tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds hinner)
  change Tendsto (fun t : ℝ ↦ rotAxis a ha (om * t) (heatConv t Φ (rotAxis a ha (-om * t) x)))
    (𝓝[>] 0) (𝓝 (rotAxis a ha (om * 0) (Φ x))) at hlim
  rwa [mul_zero, rotAxis_zero_angle] at hlim

/-- Pointwise convergence `rotHeatReal om t Φ x → Φ x` as $t \to 0^+$. -/
theorem tendsto_rotHeatReal_zero (om : ℝ) {Φ : Euclid3 → Euclid3}
    (hΦ : Continuous Φ) (hcs : HasCompactSupport Φ) (x : Euclid3) :
    Tendsto (fun t : ℝ ↦ rotHeatReal om t Φ x) (𝓝[>] 0) (𝓝 (Φ x)) := by
  simpa only [← rotHeatAxis_e1] using
    tendsto_rotHeatAxis_zero (a := EuclideanSpace.single 0 (1 : ℝ)) (by simp) om hΦ hcs x

/-- Uniform $O((1 + \|x\|^2)^{-3})$ bounds on `rotHeatAxis a ha om t Φ`, its first and second
spatial derivatives, and `‖x‖`-weighted first derivatives on $(0, T]$. -/
theorem exists_uniform_bounds_rotHeatAxis {a : Euclid3} (ha : ‖a‖ = 1) (om : ℝ)
    {Φ : Euclid3 → Euclid3} (hΦ : ContDiff ℝ ∞ Φ) (hcs : HasCompactSupport Φ)
    {T : ℝ} (hT : 0 < T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ioc (0 : ℝ) T, ∀ x : Euclid3,
      ‖rotHeatAxis a ha om t Φ x‖ ≤ C * ((1 + ‖x‖ ^ 2) ^ 3)⁻¹ ∧
      (∀ j k : Fin 3,
        |partialDerivReal k (fun y ↦ rotHeatAxis a ha om t Φ y j) x| ≤
          C * ((1 + ‖x‖ ^ 2) ^ 4)⁻¹ ∧
        ‖x‖ * |partialDerivReal k (fun y ↦ rotHeatAxis a ha om t Φ y j) x| ≤
          C * ((1 + ‖x‖ ^ 2) ^ 3)⁻¹) ∧
      (∀ j l m : Fin 3,
        |partialDerivReal l (partialDerivReal m (fun y ↦ rotHeatAxis a ha om t Φ y j)) x| ≤
          C * ((1 + ‖x‖ ^ 2) ^ 3)⁻¹) := by
  have hΦc : ∀ i : Fin 3, IsSmoothCompactSupportedOn (Set.univ : Set Euclid3) (fun y ↦ Φ y i) :=
    fun i ↦ ⟨hcs.comp_left (map_zero (EuclideanSpace.proj (𝕜 := ℝ) i)),
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hΦ, subset_univ _⟩
  choose C0 hC0_nn hC0 using fun i : Fin 3 ↦
    exists_bound_heatConv_Ioc_pow4 (hΦc i).2.1.continuous (hΦc i).1 hT
  choose C1 hC1_nn hC1 using fun i u : Fin 3 ↦
    exists_bound_heatConv_Ioc_pow4 ((hΦc i).partialDerivReal u).2.1.continuous
      ((hΦc i).partialDerivReal u).1 hT
  choose C2 hC2_nn hC2 using fun i v u : Fin 3 ↦
    exists_bound_heatConv_Ioc_pow4 (((hΦc i).partialDerivReal u).partialDerivReal v).2.1.continuous
      (((hΦc i).partialDerivReal u).partialDerivReal v).1 hT
  let K0 : ℝ := ∑ i : Fin 3, C0 i
  let K1 : ℝ := ∑ i : Fin 3, ∑ u : Fin 3, C1 i u
  let K2 : ℝ := ∑ i : Fin 3, ∑ v : Fin 3, ∑ u : Fin 3, C2 i v u
  let C : ℝ := 27 * (K0 + K1 + K2)
  have hK0_nn : 0 ≤ K0 := Finset.sum_nonneg fun i _ ↦ hC0_nn i
  have hK1_nn : 0 ≤ K1 := Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun u _ ↦ hC1_nn i u
  have hK2_nn : 0 ≤ K2 := Finset.sum_nonneg fun i _ ↦
    Finset.sum_nonneg fun v _ ↦ Finset.sum_nonneg fun u _ ↦ hC2_nn i v u
  have hC0_le : ∀ i : Fin 3, C0 i ≤ K0 := fun i ↦
    Finset.single_le_sum (fun a _ ↦ hC0_nn a) (Finset.mem_univ i)
  have hC1_le : ∀ i u : Fin 3, C1 i u ≤ K1 := fun i u ↦
    (Finset.single_le_sum (fun b _ ↦ hC1_nn i b) (Finset.mem_univ u)).trans
      (Finset.single_le_sum (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ hC1_nn a b) (Finset.mem_univ i))
  have hC2_le : ∀ i v u : Fin 3, C2 i v u ≤ K2 := fun i v u ↦
    (Finset.single_le_sum (fun c _ ↦ hC2_nn i v c) (Finset.mem_univ u)).trans
      ((Finset.single_le_sum (fun b _ ↦ Finset.sum_nonneg fun c _ ↦ hC2_nn i b c)
        (Finset.mem_univ v)).trans (Finset.single_le_sum (fun a _ ↦
          Finset.sum_nonneg fun b _ ↦ Finset.sum_nonneg fun c _ ↦ hC2_nn a b c)
          (Finset.mem_univ i)))
  have hR_coeff : ∀ (R : Euclid3 ≃ₗᵢ[ℝ] Euclid3) (i j : Fin 3),
      |R (EuclideanSpace.single i (1 : ℝ)) j| ≤ 1 := fun R i j ↦ by
    have h1 := PiLp.norm_apply_le (R (EuclideanSpace.single i (1 : ℝ))) j
    rw [Real.norm_eq_abs, R.norm_map] at h1
    have hsq : ‖EuclideanSpace.single i (1 : ℝ)‖ ^ 2 ≤ 1 ^ 2 := by
      rw [euclid3_norm_sq_eq]; fin_cases i <;> simp
    exact h1.trans (by nlinarith [norm_nonneg (EuclideanSpace.single i (1 : ℝ))])
  refine ⟨C, by positivity, fun t ht x ↦ ?_⟩
  let R₁ := rotAxis a ha (om * t)
  let R₂ := rotAxis a ha (-om * t)
  let R₂L : Euclid3 →L[ℝ] Euclid3 := R₂.toContinuousLinearEquiv.toContinuousLinearMap
  let z : Euclid3 := R₂ x
  have hz_norm : ‖z‖ = ‖x‖ := R₂.norm_map x
  let g : Fin 3 → Euclid3 → ℝ := fun i ↦ heatConv t (fun y ↦ Φ y i)
  have hgc : ∀ i : Fin 3, ContDiff ℝ ∞ (g i) := fun i ↦ contDiff_heatConv t (hΦc i).2.1 (hΦc i).1
  have hpow4_le3 : ((1 + ‖x‖ ^ 2) ^ 4)⁻¹ ≤ ((1 + ‖x‖ ^ 2) ^ 3)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ (by nlinarith [norm_nonneg x]) (by norm_num))
  have hnx_pow4 : ‖x‖ * ((1 + ‖x‖ ^ 2) ^ 4)⁻¹ ≤ ((1 + ‖x‖ ^ 2) ^ 3)⁻¹ := by
    calc ‖x‖ * ((1 + ‖x‖ ^ 2) ^ 4)⁻¹ ≤ (1 + ‖x‖ ^ 2) * ((1 + ‖x‖ ^ 2) ^ 4)⁻¹ :=
          mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (‖x‖ - 1)]) (by positivity)
      _ = ((1 + ‖x‖ ^ 2) ^ 3)⁻¹ := by field_simp [ne_of_gt (by positivity : 0 < 1 + ‖x‖ ^ 2)]
  have hg_bound : ∀ i : Fin 3, |g i z| ≤ K0 * ((1 + ‖x‖ ^ 2) ^ 4)⁻¹ := fun i ↦ by
    rw [← hz_norm]; exact (hC0 i t ht z).trans (by gcongr; exact hC0_le i)
  have hg1_bound : ∀ i u : Fin 3, |partialDerivReal u (g i) z| ≤ K1 * ((1 + ‖x‖ ^ 2) ^ 4)⁻¹ :=
    fun i u ↦ by
      rw [partialDerivReal_heatConv t (hΦc i).2.1 (hΦc i).1 u z, ← hz_norm]
      exact (hC1 i u t ht z).trans (by gcongr; exact hC1_le i u)
  have hg2_bound : ∀ i v u : Fin 3,
      |partialDerivReal v (partialDerivReal u (g i)) z| ≤ K2 * ((1 + ‖x‖ ^ 2) ^ 4)⁻¹ :=
    fun i v u ↦ by
      rw [show partialDerivReal u (g i) = heatConv t (partialDerivReal u (fun y ↦ Φ y i)) from
          funext fun w ↦ partialDerivReal_heatConv t (hΦc i).2.1 (hΦc i).1 u w,
        partialDerivReal_heatConv t ((hΦc i).partialDerivReal u).2.1
          ((hΦc i).partialDerivReal u).1 v z, ← hz_norm]
      exact (hC2 i v u t ht z).trans (by gcongr; exact hC2_le i v u)
  have hV_lin : ∀ (j : Fin 3) (y : Euclid3),
      rotHeatAxis a ha om t Φ y j =
        ∑ i : Fin 3, R₁ (EuclideanSpace.single i (1 : ℝ)) j * g i (R₂ y) := fun j y ↦ by
    change (EuclideanSpace.proj (𝕜 := ℝ) j) (R₁ (heatConv t Φ (R₂ y))) = _
    conv_lhs => rw [euclid3_eq_sum_single (heatConv t Φ (R₂ y)), map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, map_smul, smul_eq_mul, heatConv_euclid3_apply t hΦ.continuous hcs (R₂ y) i,
      mul_comm]; rfl
  have hpd1_eq : ∀ j k : Fin 3, ∀ y : Euclid3,
      partialDerivReal k (fun u ↦ rotHeatAxis a ha om t Φ u j) y =
        ∑ i : Fin 3, ∑ u : Fin 3,
          (R₁ (EuclideanSpace.single i 1) j * R₂ (EuclideanSpace.single k 1) u) *
            partialDerivReal u (g i) (R₂ y) := fun j k y ↦ by
    have hf_cd : ∀ i : Fin 3, ContDiff ℝ ∞ (fun w ↦ g i (R₂ w)) :=
      fun i ↦ (hgc i).comp R₂L.contDiff
    rw [show (fun u ↦ rotHeatAxis a ha om t Φ u j) =
        fun u ↦ ∑ i : Fin 3, R₁ (EuclideanSpace.single i 1) j * g i (R₂ u) from funext (hV_lin j),
      partialDerivReal_finsetSum_mul k _ hf_cd y]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [partialDerivReal_comp_isometry R₂ (hgc i) k y, Finset.mul_sum]
    exact Finset.sum_congr rfl fun u _ ↦ by ring
  refine ⟨?_, fun j k ↦ ?_, fun j l m ↦ ?_⟩
  · rw [rotHeatAxis, (rotAxis a ha (om * t)).norm_map]
    calc ‖heatConv t Φ z‖ ≤ ∑ i : Fin 3, ‖heatConv t Φ z i‖ := euclid3_norm_le_sum _
      _ = ∑ i : Fin 3, |g i z| := Finset.sum_congr rfl fun i _ ↦ by
          rw [Real.norm_eq_abs, heatConv_euclid3_apply t hΦ.continuous hcs z i]
      _ ≤ ∑ _i : Fin 3, K0 * ((1 + ‖x‖ ^ 2) ^ 4)⁻¹ := Finset.sum_le_sum fun i _ ↦ hg_bound i
      _ = 3 * K0 * ((1 + ‖x‖ ^ 2) ^ 4)⁻¹ := by simp [Finset.sum_const]; ring
      _ ≤ C * ((1 + ‖x‖ ^ 2) ^ 3)⁻¹ :=
          (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (by positivity)).trans
            (mul_le_mul_of_nonneg_left hpow4_le3 (by positivity))
  · have h1 : |partialDerivReal k (fun y ↦ rotHeatAxis a ha om t Φ y j) x| ≤
        C * ((1 + ‖x‖ ^ 2) ^ 4)⁻¹ := by
      rw [hpd1_eq j k x]
      calc _ ≤ ∑ i : Fin 3, ∑ u : Fin 3,
              |(R₁ (EuclideanSpace.single i 1) j * R₂ (EuclideanSpace.single k 1) u) *
                partialDerivReal u (g i) z| :=
            (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ∑ _i : Fin 3, ∑ _u : Fin 3, K1 * ((1 + ‖x‖ ^ 2) ^ 4)⁻¹ :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun u _ ↦ by
              rw [abs_mul, abs_mul]
              have hb : |R₁ (EuclideanSpace.single i 1) j| * |R₂ (EuclideanSpace.single k 1) u| *
                  |partialDerivReal u (g i) z| ≤ 1 * 1 * (K1 * ((1 + ‖x‖ ^ 2) ^ 4)⁻¹) := by
                gcongr; exacts [hR_coeff R₁ i j, hR_coeff R₂ k u, hg1_bound i u]
              linarith
        _ = 9 * K1 * ((1 + ‖x‖ ^ 2) ^ 4)⁻¹ := by simp [Finset.sum_const]; ring
        _ ≤ C * ((1 + ‖x‖ ^ 2) ^ 4)⁻¹ :=
            mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (by positivity)
    exact ⟨h1, (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)).trans <| by
      rw [← mul_assoc, mul_comm ‖x‖ C, mul_assoc]
      exact mul_le_mul_of_nonneg_left hnx_pow4 (by positivity)⟩
  · have hpd2_eq : partialDerivReal l (partialDerivReal m
        (fun y ↦ rotHeatAxis a ha om t Φ y j)) x =
        ∑ i : Fin 3, ∑ u : Fin 3, ∑ v : Fin 3,
          (R₁ (EuclideanSpace.single i 1) j * R₂ (EuclideanSpace.single m 1) u *
            R₂ (EuclideanSpace.single l 1) v) *
            partialDerivReal v (partialDerivReal u (g i)) z := by
      let H : Fin 3 → Euclid3 → ℝ := fun i y ↦ ∑ u : Fin 3,
        (R₁ (EuclideanSpace.single i 1) j * R₂ (EuclideanSpace.single m 1) u) *
          partialDerivReal u (g i) (R₂ y)
      have hH_cd : ∀ i : Fin 3, ContDiff ℝ ∞ (H i) := fun i ↦ ContDiff.sum fun u _ ↦
        ContDiff.mul contDiff_const ((contDiff_partialDerivReal u (hgc i)).comp R₂L.contDiff)
      rw [show partialDerivReal m (fun y ↦ rotHeatAxis a ha om t Φ y j) =
          fun y ↦ ∑ i : Fin 3, (1 : ℝ) * H i y from funext fun y ↦ by rw [hpd1_eq j m y]; simp [H],
        partialDerivReal_finsetSum_mul l _ hH_cd x]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hf_i : ∀ u : Fin 3, ContDiff ℝ ∞ (fun w ↦ partialDerivReal u (g i) (R₂ w)) :=
        fun u ↦ (contDiff_partialDerivReal u (hgc i)).comp R₂L.contDiff
      rw [one_mul, partialDerivReal_finsetSum_mul l _ hf_i x]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [partialDerivReal_comp_isometry R₂ (contDiff_partialDerivReal u (hgc i)) l x,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun v _ ↦ by ring
    rw [hpd2_eq]
    calc _ ≤ ∑ i : Fin 3, ∑ u : Fin 3, ∑ v : Fin 3,
            |(R₁ (EuclideanSpace.single i 1) j * R₂ (EuclideanSpace.single m 1) u *
              R₂ (EuclideanSpace.single l 1) v) *
              partialDerivReal v (partialDerivReal u (g i)) z| :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u _ ↦
              Finset.abs_sum_le_sum_abs _ _))
      _ ≤ ∑ _i : Fin 3, ∑ _u : Fin 3, ∑ _v : Fin 3, K2 * ((1 + ‖x‖ ^ 2) ^ 4)⁻¹ :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ by
            rw [abs_mul, abs_mul, abs_mul]
            have hb : |R₁ (EuclideanSpace.single i 1) j| * |R₂ (EuclideanSpace.single m 1) u| *
                |R₂ (EuclideanSpace.single l 1) v| *
                |partialDerivReal v (partialDerivReal u (g i)) z|
                ≤ 1 * 1 * 1 * (K2 * ((1 + ‖x‖ ^ 2) ^ 4)⁻¹) := by
              gcongr; exacts [hR_coeff R₁ i j, hR_coeff R₂ m u, hR_coeff R₂ l v, hg2_bound i v u]
            linarith
      _ = 27 * K2 * ((1 + ‖x‖ ^ 2) ^ 4)⁻¹ := by simp [Finset.sum_const]; ring
      _ ≤ C * ((1 + ‖x‖ ^ 2) ^ 3)⁻¹ :=
          (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (by positivity)).trans
            (mul_le_mul_of_nonneg_left hpow4_le3 (by positivity))

/-- Uniform $O((1 + \|x\|^2)^{-3})$ bounds on `rotHeatReal om t Φ`, its first and second spatial
derivatives, and `‖x‖`-weighted first derivatives on $(0, T]$. -/
theorem exists_uniform_bounds_rotHeatReal (om : ℝ) {Φ : Euclid3 → Euclid3}
    (hΦ : ContDiff ℝ ∞ Φ) (hcs : HasCompactSupport Φ) {T : ℝ} (hT : 0 < T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ioc (0 : ℝ) T, ∀ x : Euclid3,
      ‖rotHeatReal om t Φ x‖ ≤ C * ((1 + ‖x‖ ^ 2) ^ 3)⁻¹ ∧
      (∀ j k : Fin 3,
        |partialDerivReal k (fun y ↦ rotHeatReal om t Φ y j) x| ≤
          C * ((1 + ‖x‖ ^ 2) ^ 4)⁻¹ ∧
        ‖x‖ * |partialDerivReal k (fun y ↦ rotHeatReal om t Φ y j) x| ≤
          C * ((1 + ‖x‖ ^ 2) ^ 3)⁻¹) ∧
      (∀ j m : Fin 3,
        |partialDerivReal m (partialDerivReal m (fun y ↦ rotHeatReal om t Φ y j)) x| ≤
          C * ((1 + ‖x‖ ^ 2) ^ 3)⁻¹) := by
  obtain ⟨C, hC0, hC⟩ :=
    exists_uniform_bounds_rotHeatAxis (a := EuclideanSpace.single 0 (1 : ℝ)) (by simp) om hΦ hcs hT
  refine ⟨C, hC0, fun t ht x ↦ ?_⟩
  have h := hC t ht x; simp only [rotHeatAxis_e1] at h
  exact ⟨h.1, h.2.1, fun j m ↦ h.2.2 j m m⟩

private lemma norm_and_l1_isometry_heatConv (R₁ R₂ : Euclid3 ≃ₗᵢ[ℝ] Euclid3)
    {t : ℝ} (ht : 0 < t) {Φ : Euclid3 → Euclid3} (hΦ : Continuous Φ) (hcs : HasCompactSupport Φ) :
    (∀ x : Euclid3, ‖R₁ (heatConv t Φ (R₂ x))‖ ≤
      ((4 * Real.pi * t) * Real.sqrt (4 * Real.pi * t))⁻¹ *
        ∑ i : Fin 3, ∫ y : Euclid3, |Φ y i|) ∧
    Integrable (fun x : Euclid3 ↦ R₁ (heatConv t Φ (R₂ x))) ∧
    ∫ x : Euclid3, ‖R₁ (heatConv t Φ (R₂ x))‖ ≤ ∑ i : Fin 3, ∫ y : Euclid3, |Φ y i| := by
  have hint_c : ∀ i : Fin 3, Integrable (fun y : Euclid3 ↦ Φ y i) := fun i ↦
    ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hΦ).integrable_of_hasCompactSupport
      (hcs.comp_left (map_zero (EuclideanSpace.proj (𝕜 := ℝ) i)))
  have hl1_c : ∀ i : Fin 3, Integrable (heatConv t (fun y ↦ Φ y i)) ∧
      ∫ z : Euclid3, |heatConv t (fun y ↦ Φ y i) z| ≤ ∫ y : Euclid3, |Φ y i| :=
    fun i ↦ integrable_and_integral_norm_heatConv_le ht (hint_c i)
  have hnorm_le_sum : ∀ x : Euclid3, ‖R₁ (heatConv t Φ (R₂ x))‖ ≤
      ∑ i : Fin 3, |heatConv t (fun y ↦ Φ y i) (R₂ x)| := fun x ↦ by
    rw [R₁.norm_map]
    exact (euclid3_norm_le_sum _).trans_eq (Finset.sum_congr rfl fun i _ ↦ by
      rw [Real.norm_eq_abs, heatConv_euclid3_apply t hΦ hcs _ i])
  have hsum_int : Integrable (fun x : Euclid3 ↦ ∑ i : Fin 3, |heatConv t (fun y ↦ Φ y i) (R₂ x)|) :=
    integrable_finsetSum _ fun i _ ↦ (R₂.measurePreserving.integrable_comp_emb
      R₂.toHomeomorph.measurableEmbedding).mpr (hl1_c i).1.abs
  have hcont_V : Continuous (fun x : Euclid3 ↦ R₁ (heatConv t Φ (R₂ x))) := by
    have hcont_hc : Continuous (heatConv t Φ) := by
      rw [show heatConv t Φ = (heatKernel3 t ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Φ) from
        funext fun z ↦ by rw [heatConv_eq_sub]; rfl]
      exact hcs.continuous_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ)
        ((contDiff_heatKernel3 t).continuous.locallyIntegrable (μ := volume)) hΦ
    exact R₁.continuous.comp (hcont_hc.comp R₂.continuous)
  have hint_V : Integrable (fun x : Euclid3 ↦ R₁ (heatConv t Φ (R₂ x))) :=
    hsum_int.mono' hcont_V.aestronglyMeasurable (Eventually.of_forall hnorm_le_sum)
  refine ⟨fun x ↦ (by
    rw [Finset.mul_sum]
    exact (hnorm_le_sum x).trans
      (Finset.sum_le_sum fun i _ ↦ norm_heatConv_le_inv_rpow ht (hint_c i) _)), hint_V, ?_⟩
  calc ∫ x : Euclid3, ‖R₁ (heatConv t Φ (R₂ x))‖
      ≤ ∫ x : Euclid3, ∑ i : Fin 3, |heatConv t (fun y ↦ Φ y i) (R₂ x)| :=
        integral_mono hint_V.norm hsum_int hnorm_le_sum
    _ = ∑ i : Fin 3, ∫ x : Euclid3, |heatConv t (fun y ↦ Φ y i) (R₂ x)| :=
        integral_finsetSum _ fun i _ ↦ (R₂.measurePreserving.integrable_comp_emb
          R₂.toHomeomorph.measurableEmbedding).mpr (hl1_c i).1.abs
    _ = ∑ i : Fin 3, ∫ z : Euclid3, |heatConv t (fun y ↦ Φ y i) z| :=
        Finset.sum_congr rfl fun i _ ↦ R₂.measurePreserving.integral_comp
          R₂.toHomeomorph.measurableEmbedding (fun z ↦ |heatConv t (fun y ↦ Φ y i) z|)
    _ ≤ ∑ i : Fin 3, ∫ y : Euclid3, |Φ y i| := Finset.sum_le_sum fun i _ ↦ (hl1_c i).2

/-- $L^\infty$ decay $O(t^{-3/2})$ and uniform $L^1$ bound for `rotHeatReal om t Φ`. -/
theorem norm_and_l1_rotHeatReal {t : ℝ} (ht : 0 < t) (om : ℝ) {Φ : Euclid3 → Euclid3}
    (hΦ : Continuous Φ) (hcs : HasCompactSupport Φ) :
    (∀ x : Euclid3, ‖rotHeatReal om t Φ x‖ ≤
      ((4 * Real.pi * t) * Real.sqrt (4 * Real.pi * t))⁻¹ *
        ∑ i : Fin 3, ∫ y : Euclid3, |Φ y i|) ∧
    Integrable (rotHeatReal om t Φ) ∧
    ∫ x : Euclid3, ‖rotHeatReal om t Φ x‖ ≤ ∑ i : Fin 3, ∫ y : Euclid3, |Φ y i| :=
  norm_and_l1_isometry_heatConv (rotE1 (om * t)) (rotE1 (-om * t)) ht hΦ hcs

/-- $L^\infty$ decay $O(t^{-3/2})$ and uniform $L^1$ bound for `rotHeatAxis a ha om t Φ`. -/
theorem norm_and_l1_rotHeatAxis {a : Euclid3} (ha : ‖a‖ = 1) {t : ℝ} (ht : 0 < t) (om : ℝ)
    {Φ : Euclid3 → Euclid3} (hΦ : Continuous Φ) (hcs : HasCompactSupport Φ) :
    (∀ x : Euclid3, ‖rotHeatAxis a ha om t Φ x‖ ≤
      3 * ((4 * Real.pi * t) * Real.sqrt (4 * Real.pi * t))⁻¹ * ∫ y : Euclid3, ‖Φ y‖) ∧
    Integrable (rotHeatAxis a ha om t Φ) ∧
    ∫ x : Euclid3, ‖rotHeatAxis a ha om t Φ x‖ ≤ 3 * ∫ y : Euclid3, ‖Φ y‖ := by
  obtain ⟨hlinf, hint, hl1⟩ :=
    norm_and_l1_isometry_heatConv (rotAxis a ha (om * t)) (rotAxis a ha (-om * t)) ht hΦ hcs
  have hsum_le : ∑ i : Fin 3, ∫ y : Euclid3, |Φ y i| ≤ 3 * ∫ y : Euclid3, ‖Φ y‖ := by
    have hcomp_int : ∀ i : Fin 3, Integrable (fun y : Euclid3 ↦ |Φ y i|) := fun i ↦
      ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hΦ).norm.integrable_of_hasCompactSupport
        (hcs.comp_left (map_zero (EuclideanSpace.proj (𝕜 := ℝ) i))).norm
    exact (Finset.sum_le_sum fun i _ ↦ integral_mono (hcomp_int i)
      (hΦ.norm.integrable_of_hasCompactSupport hcs.norm) fun y ↦ by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (Φ y) i).trans_eq
      (by simp [Finset.sum_const])
  exact ⟨fun x ↦ (hlinf x).trans <| (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq
    (by ring), hint, hl1.trans hsum_le⟩

end RotHeatSemigroup
end PaperLib.Analysis.StokesOseenExterior
