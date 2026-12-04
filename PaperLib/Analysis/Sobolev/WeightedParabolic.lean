/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weighted Parabolic Sobolev and Matrix Frobenius Norms

This module develops exponentially time-weighted spatial `L²` parabolic norms, Frobenius-weighted
matrix parabolic `L²` norms, and weighted mixed second-order parabolic norms with independent
nonnegative component weights over a measure space `E`.

## Main Definitions

- `PaperLib.Analysis.Sobolev.weightedL2Sq`: weighted spatial squared `L²` integral
  `∫ x, ‖v x‖ ^ 2 * p x`.
- `PaperLib.Analysis.Sobolev.parabolicWeightedL2Sq`,
  `PaperLib.Analysis.Sobolev.parabolicWeightedL2`,
  `PaperLib.Analysis.Sobolev.ParabolicWeightedL2Integrable`: exponentially time-weighted
  parabolic `L²` functional, norm, and integrability predicate on `[0, T] × E`.
- `PaperLib.Analysis.Sobolev.matrixFrobSq`,
  `PaperLib.Analysis.Sobolev.parabolicWeightedMatrixL2Sq`,
  `PaperLib.Analysis.Sobolev.parabolicWeightedMatrixL2`,
  `PaperLib.Analysis.Sobolev.ParabolicWeightedMatrixL2Integrable`: squared Frobenius norm on
  `Matrix m n α` and the corresponding time-weighted parabolic `L²` functional, norm, and
  integrability predicate.
- `PaperLib.Analysis.Sobolev.parabolicMixedSq`,
  `PaperLib.Analysis.Sobolev.parabolicMixedNorm`,
  `PaperLib.Analysis.Sobolev.ParabolicMixedIntegrable`: mixed second-order parabolic weighted norm
  with independent component weights `(w₀, w₁, w₂)`.

## Main Results

- Nonnegativity, vanishing, negation invariance, quadratic/positive scalar homogeneity, pointwise
  norm monotonicity, exponential-rate monotonicity (`β₁ ≤ β₂`), squared AM-GM bounds, Minkowski
  triangle inequalities, and metric triangle inequalities for `parabolicWeightedL2`,
  `parabolicWeightedMatrixL2`, and `parabolicMixedNorm`.
- `PaperLib.Analysis.Sobolev.matrixFrobSq_eq_sq_frobenius_norm`: identification of `matrixFrobSq`
  with the square of Mathlib's `Matrix.Norms.Frobenius` norm.

## References

- N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, Grad. Stud. Math.
  **96**, AMS, 2008, doi:10.1090/gsm/096.
- J. L. Lions and E. Magenes, *Non-Homogeneous Boundary Value Problems and Applications*, Vol. II,
  Springer, 1973, doi:10.1007/978-3-642-65393-3.
- M. Meyries and R. Schnaubelt, *Interpolation, embeddings and traces of anisotropic fractional
  Sobolev spaces with temporal weights*, J. Funct. Anal. **262** (2011), no. 3, 1200–1229,
  doi:10.1016/j.jfa.2011.11.001.

All results are proved under standard Lean axioms.
-/

namespace PaperLib.Analysis.Sobolev

open MeasureTheory
open scoped Matrix

/-! ### Private Algebraic Helpers -/

private lemma young_sq_add {a b r : ℝ} (hr : 0 < r) :
    (a + b) ^ 2 ≤ (1 + r) * a ^ 2 + (1 + r⁻¹) * b ^ 2 := by
  have h1 : 0 ≤ (r * a - b) ^ 2 := sq_nonneg _
  have h2 : (1 + r) * a ^ 2 + (1 + r⁻¹) * b ^ 2 - (a + b) ^ 2 = r⁻¹ * (r * a - b) ^ 2 := by
    field_simp
    ring
  nlinarith [inv_pos.mpr hr]

private lemma sqrt_le_sqrt_add_sqrt_of_young {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ r : ℝ, 0 < r → c ≤ (1 + r) * a + (1 + r⁻¹) * b) :
    Real.sqrt c ≤ Real.sqrt a + Real.sqrt b := by
  by_cases ha0 : a = 0
  · subst ha0
    have hcb : c ≤ b := by
      by_contra hlt
      push Not at hlt
      have hbpos : 0 < b := by
        by_contra hb0
        have hb' : b = 0 := le_antisymm (not_lt.mp hb0) hb
        subst hb'
        have := h 1 zero_lt_one
        linarith
      set r := b / ((c - b) / 2)
      have hr : 0 < r := div_pos hbpos (by linarith)
      have h1 := h r hr
      have hr_inv : r⁻¹ * b = (c - b) / 2 := by
        dsimp [r]
        field_simp
      linarith
    simpa using Real.sqrt_le_sqrt hcb
  · by_cases hb0 : b = 0
    · subst hb0
      have hca : c ≤ a := by
        by_contra hlt
        push Not at hlt
        have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        set r := (c - a) / (2 * a)
        have hr : 0 < r := div_pos (by linarith) (by linarith)
        have h1 := h r hr
        have hmul : r * a = (c - a) / 2 := by
          dsimp [r]
          field_simp
        linarith
      simpa using Real.sqrt_le_sqrt hca
    · have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      have hbpos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
      have hsqa : 0 < Real.sqrt a := Real.sqrt_pos.mpr hapos
      have hsqb : 0 < Real.sqrt b := Real.sqrt_pos.mpr hbpos
      set r := Real.sqrt b / Real.sqrt a
      have hr : 0 < r := div_pos hsqb hsqa
      have h1 := h r hr
      have hEq : (1 + r) * a + (1 + r⁻¹) * b = (Real.sqrt a + Real.sqrt b) ^ 2 := by
        dsimp [r]
        have ha2 : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha
        have hb2 : Real.sqrt b ^ 2 = b := Real.sq_sqrt hb
        field_simp
        nlinarith [ha2, hb2]
      rw [hEq] at h1
      calc
        Real.sqrt c ≤ Real.sqrt ((Real.sqrt a + Real.sqrt b) ^ 2) := Real.sqrt_le_sqrt h1
        _ = Real.sqrt a + Real.sqrt b := Real.sqrt_sq (by positivity)

/-! ### Section 1: Weighted Spatial and Parabolic `L²` Norms -/

/-- Weighted spatial squared `L²` integral `∫ x, ‖v x‖ ^ 2 * p x`. -/
@[expose] public noncomputable def weightedL2Sq {E : Type*} [MeasureSpace E]
    {F : Type*} [SeminormedAddCommGroup F] (p : E → ℝ) (v : E → F) : ℝ :=
  ∫ x, ‖v x‖ ^ 2 * p x

/-- Exponentially time-weighted parabolic squared `L²` integral on `[0, T]`. -/
@[expose] public noncomputable def parabolicWeightedL2Sq {E : Type*} [MeasureSpace E]
    {F : Type*} [SeminormedAddCommGroup F] (T β : ℝ) (p : ℝ → E → ℝ) (v : ℝ → E → F) : ℝ :=
  ∫ t in (0 : ℝ)..T, Real.exp (β * t) * weightedL2Sq (p t) (v t)

/-- Exponentially time-weighted parabolic `L²` norm `‖v‖_β`. -/
@[expose] public noncomputable def parabolicWeightedL2 {E : Type*} [MeasureSpace E]
    {F : Type*} [SeminormedAddCommGroup F] (T β : ℝ) (p : ℝ → E → ℝ) (v : ℝ → E → F) : ℝ :=
  Real.sqrt (parabolicWeightedL2Sq T β p v)

/-- Integrability of a seminormed-group-valued field with respect to `e^{β t} p(t, x)` on
`[0, T] × E`. -/
@[expose] public def ParabolicWeightedL2Integrable {E : Type*} [MeasureSpace E]
    {F : Type*} [SeminormedAddCommGroup F] (T β : ℝ) (p : ℝ → E → ℝ) (v : ℝ → E → F) : Prop :=
  (∀ t ∈ Set.Icc 0 T, Integrable (fun x ↦ ‖v t x‖ ^ 2 * p t x)) ∧
  IntervalIntegrable (fun t ↦ Real.exp (β * t) * weightedL2Sq (p t) (v t)) volume 0 T

/-- Characterization of `ParabolicWeightedL2Integrable`. -/
public theorem parabolicWeightedL2Integrable_iff {E : Type*} [MeasureSpace E]
    {F : Type*} [SeminormedAddCommGroup F]
    {T β : ℝ} {p : ℝ → E → ℝ} {v : ℝ → E → F} :
    ParabolicWeightedL2Integrable T β p v ↔
      (∀ t ∈ Set.Icc 0 T, Integrable (fun x ↦ ‖v t x‖ ^ 2 * p t x)) ∧
      IntervalIntegrable (fun t ↦ Real.exp (β * t) * weightedL2Sq (p t) (v t)) volume 0 T :=
  Iff.rfl

/-- `weightedL2Sq` is nonnegative when the density `p` is nonnegative. -/
public theorem weightedL2Sq_nonneg {E : Type*} [MeasureSpace E]
    {F : Type*} [SeminormedAddCommGroup F]
    {p : E → ℝ} (hp : ∀ x, 0 ≤ p x) (v : E → F) :
    0 ≤ weightedL2Sq p v := by
  unfold weightedL2Sq
  exact integral_nonneg fun x ↦ mul_nonneg (sq_nonneg _) (hp x)

/-- `weightedL2Sq` vanishes on the zero function. -/
@[simp]
public theorem weightedL2Sq_zero {E : Type*} [MeasureSpace E]
    {F : Type*} [SeminormedAddCommGroup F] (p : E → ℝ) :
    weightedL2Sq p (0 : E → F) = 0 := by
  simp [weightedL2Sq]

/-- `weightedL2Sq` is invariant under negation. -/
@[simp]
public theorem weightedL2Sq_neg {E : Type*} [MeasureSpace E]
    {F : Type*} [SeminormedAddCommGroup F] (p : E → ℝ) (v : E → F) :
    weightedL2Sq p (-v) = weightedL2Sq p v := by
  simp [weightedL2Sq]

/-- `weightedL2Sq` scales quadratically under scalar multiplication. -/
@[simp]
public theorem weightedL2Sq_smul {E : Type*} [MeasureSpace E]
    {F : Type*} [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    (p : E → ℝ) (c : ℝ) (v : E → F) :
    weightedL2Sq p (c • v) = c ^ 2 * weightedL2Sq p v := by
  rw [weightedL2Sq, weightedL2Sq, ← integral_const_mul]
  congr 1
  ext x
  simp only [Pi.smul_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

/-- Pointwise norm monotonicity for `weightedL2Sq`. -/
public theorem weightedL2Sq_mono {E : Type*} [MeasureSpace E]
    {F G : Type*} [SeminormedAddCommGroup F] [SeminormedAddCommGroup G]
    {p : E → ℝ} (hp : ∀ x, 0 ≤ p x) {u : E → F} {v : E → G}
    (hu : Integrable (fun x ↦ ‖u x‖ ^ 2 * p x))
    (hv : Integrable (fun x ↦ ‖v x‖ ^ 2 * p x))
    (huv : ∀ x, ‖u x‖ ≤ ‖v x‖) :
    weightedL2Sq p u ≤ weightedL2Sq p v := by
  unfold weightedL2Sq
  exact integral_mono hu hv fun x ↦
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (huv x) 2) (hp x)

/-- `parabolicWeightedL2Sq` is nonnegative for `0 ≤ T` and nonnegative density `p`. -/
public theorem parabolicWeightedL2Sq_nonneg {E : Type*} [MeasureSpace E]
    {F : Type*} [SeminormedAddCommGroup F]
    {T β : ℝ} (hT : 0 ≤ T) {p : ℝ → E → ℝ}
    (hp : ∀ t ∈ Set.Icc 0 T, ∀ x, 0 ≤ p t x) (v : ℝ → E → F) :
    0 ≤ parabolicWeightedL2Sq T β p v := by
  unfold parabolicWeightedL2Sq
  exact intervalIntegral.integral_nonneg hT fun t ht ↦
    mul_nonneg (Real.exp_nonneg _) (weightedL2Sq_nonneg (hp t ht) (v t))

/-- `parabolicWeightedL2` is always nonnegative. -/
public theorem parabolicWeightedL2_nonneg {E : Type*} [MeasureSpace E]
    {F : Type*} [SeminormedAddCommGroup F]
    (T β : ℝ) (p : ℝ → E → ℝ) (v : ℝ → E → F) :
    0 ≤ parabolicWeightedL2 T β p v :=
  Real.sqrt_nonneg _

/-- `parabolicWeightedL2Sq` vanishes on the zero field. -/
@[simp]
public theorem parabolicWeightedL2Sq_zero {E : Type*} [MeasureSpace E]
    {F : Type*} [SeminormedAddCommGroup F] (T β : ℝ) (p : ℝ → E → ℝ) :
    parabolicWeightedL2Sq T β p (0 : ℝ → E → F) = 0 := by
  simp [parabolicWeightedL2Sq]

/-- `parabolicWeightedL2` vanishes on the zero field. -/
@[simp]
public theorem parabolicWeightedL2_zero {E : Type*} [MeasureSpace E]
    {F : Type*} [SeminormedAddCommGroup F] (T β : ℝ) (p : ℝ → E → ℝ) :
    parabolicWeightedL2 T β p (0 : ℝ → E → F) = 0 := by
  simp [parabolicWeightedL2]

/-- `parabolicWeightedL2Sq` is invariant under negation. -/
@[simp]
public theorem parabolicWeightedL2Sq_neg {E : Type*} [MeasureSpace E]
    {F : Type*} [SeminormedAddCommGroup F]
    (T β : ℝ) (p : ℝ → E → ℝ) (v : ℝ → E → F) :
    parabolicWeightedL2Sq T β p (-v) = parabolicWeightedL2Sq T β p v := by
  simp [parabolicWeightedL2Sq]

/-- `parabolicWeightedL2` is invariant under negation. -/
@[simp]
public theorem parabolicWeightedL2_neg {E : Type*} [MeasureSpace E]
    {F : Type*} [SeminormedAddCommGroup F]
    (T β : ℝ) (p : ℝ → E → ℝ) (v : ℝ → E → F) :
    parabolicWeightedL2 T β p (-v) = parabolicWeightedL2 T β p v := by
  simp [parabolicWeightedL2]

/-- `parabolicWeightedL2Sq` scales quadratically under scalar multiplication. -/
@[simp]
public theorem parabolicWeightedL2Sq_smul {E : Type*} [MeasureSpace E]
    {F : Type*} [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    (T β : ℝ) (p : ℝ → E → ℝ) (c : ℝ) (v : ℝ → E → F) :
    parabolicWeightedL2Sq T β p (c • v) = c ^ 2 * parabolicWeightedL2Sq T β p v := by
  rw [parabolicWeightedL2Sq, parabolicWeightedL2Sq, ← intervalIntegral.integral_const_mul]
  congr 1
  ext t
  change Real.exp (β * t) * weightedL2Sq (p t) (c • v t) =
    c ^ 2 * (Real.exp (β * t) * weightedL2Sq (p t) (v t))
  rw [weightedL2Sq_smul]
  ring

/-- `parabolicWeightedL2` is positively homogeneous of degree `1`. -/
@[simp]
public theorem parabolicWeightedL2_smul {E : Type*} [MeasureSpace E]
    {F : Type*} [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    (T β : ℝ) (p : ℝ → E → ℝ) (c : ℝ) (v : ℝ → E → F) :
    parabolicWeightedL2 T β p (c • v) = |c| * parabolicWeightedL2 T β p v := by
  rw [parabolicWeightedL2, parabolicWeightedL2, parabolicWeightedL2Sq_smul,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

/-- Pointwise norm monotonicity for `parabolicWeightedL2Sq`. -/
public theorem parabolicWeightedL2Sq_mono {E : Type*} [MeasureSpace E]
    {F G : Type*} [SeminormedAddCommGroup F] [SeminormedAddCommGroup G]
    {T β : ℝ} (hT : 0 ≤ T) {p : ℝ → E → ℝ}
    (hp : ∀ t ∈ Set.Icc 0 T, ∀ x, 0 ≤ p t x)
    {u : ℝ → E → F} {v : ℝ → E → G}
    (hu : ParabolicWeightedL2Integrable T β p u)
    (hv : ParabolicWeightedL2Integrable T β p v)
    (huv : ∀ t ∈ Set.Icc 0 T, ∀ x, ‖u t x‖ ≤ ‖v t x‖) :
    parabolicWeightedL2Sq T β p u ≤ parabolicWeightedL2Sq T β p v := by
  unfold parabolicWeightedL2Sq
  exact intervalIntegral.integral_mono_on hT hu.2 hv.2 fun t ht ↦
    mul_le_mul_of_nonneg_left
      (weightedL2Sq_mono (hp t ht) (hu.1 t ht) (hv.1 t ht) (huv t ht)) (Real.exp_nonneg _)

/-- Pointwise norm monotonicity for `parabolicWeightedL2`. -/
public theorem parabolicWeightedL2_mono {E : Type*} [MeasureSpace E]
    {F G : Type*} [SeminormedAddCommGroup F] [SeminormedAddCommGroup G]
    {T β : ℝ} (hT : 0 ≤ T) {p : ℝ → E → ℝ}
    (hp : ∀ t ∈ Set.Icc 0 T, ∀ x, 0 ≤ p t x)
    {u : ℝ → E → F} {v : ℝ → E → G}
    (hu : ParabolicWeightedL2Integrable T β p u)
    (hv : ParabolicWeightedL2Integrable T β p v)
    (huv : ∀ t ∈ Set.Icc 0 T, ∀ x, ‖u t x‖ ≤ ‖v t x‖) :
    parabolicWeightedL2 T β p u ≤ parabolicWeightedL2 T β p v :=
  Real.sqrt_le_sqrt (parabolicWeightedL2Sq_mono hT hp hu hv huv)

/-- Exponential-rate monotonicity for `parabolicWeightedL2Sq`: if `β₁ ≤ β₂` on `[0, T]` (`T ≥ 0`)
and `p ≥ 0`, then `‖v‖_{β₁}² ≤ ‖v‖_{β₂}²`. -/
public theorem parabolicWeightedL2Sq_mono_beta {E : Type*} [MeasureSpace E]
    {F : Type*} [SeminormedAddCommGroup F]
    {T β₁ β₂ : ℝ} (hT : 0 ≤ T) (hβ : β₁ ≤ β₂) {p : ℝ → E → ℝ}
    (hp : ∀ t ∈ Set.Icc 0 T, ∀ x, 0 ≤ p t x) {v : ℝ → E → F}
    (hv₁ : ParabolicWeightedL2Integrable T β₁ p v)
    (hv₂ : ParabolicWeightedL2Integrable T β₂ p v) :
    parabolicWeightedL2Sq T β₁ p v ≤ parabolicWeightedL2Sq T β₂ p v := by
  unfold parabolicWeightedL2Sq
  refine intervalIntegral.integral_mono_on hT hv₁.2 hv₂.2 fun t ht ↦ ?_
  exact mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hβ ht.1))
    (weightedL2Sq_nonneg (hp t ht) (v t))

/-- Exponential-rate monotonicity for `parabolicWeightedL2`. -/
public theorem parabolicWeightedL2_mono_beta {E : Type*} [MeasureSpace E]
    {F : Type*} [SeminormedAddCommGroup F]
    {T β₁ β₂ : ℝ} (hT : 0 ≤ T) (hβ : β₁ ≤ β₂) {p : ℝ → E → ℝ}
    (hp : ∀ t ∈ Set.Icc 0 T, ∀ x, 0 ≤ p t x) {v : ℝ → E → F}
    (hv₁ : ParabolicWeightedL2Integrable T β₁ p v)
    (hv₂ : ParabolicWeightedL2Integrable T β₂ p v) :
    parabolicWeightedL2 T β₁ p v ≤ parabolicWeightedL2 T β₂ p v :=
  Real.sqrt_le_sqrt (parabolicWeightedL2Sq_mono_beta hT hβ hp hv₁ hv₂)

private lemma parabolicWeightedL2Sq_add_young {E : Type*} [MeasureSpace E]
    {F : Type*} [SeminormedAddCommGroup F]
    {T β : ℝ} (hT : 0 ≤ T) {p : ℝ → E → ℝ}
    (hp : ∀ t ∈ Set.Icc 0 T, ∀ x, 0 ≤ p t x)
    {u v : ℝ → E → F}
    (hu : ParabolicWeightedL2Integrable T β p u)
    (hv : ParabolicWeightedL2Integrable T β p v)
    (huv : ParabolicWeightedL2Integrable T β p (u + v))
    {r : ℝ} (hr : 0 < r) :
    parabolicWeightedL2Sq T β p (u + v) ≤
      (1 + r) * parabolicWeightedL2Sq T β p u + (1 + r⁻¹) * parabolicWeightedL2Sq T β p v := by
  have hspatial : ∀ t ∈ Set.Icc 0 T,
      weightedL2Sq (p t) ((u + v) t) ≤
        (1 + r) * weightedL2Sq (p t) (u t) + (1 + r⁻¹) * weightedL2Sq (p t) (v t) := by
    intro t ht
    have hpt : ∀ x, ‖(u + v) t x‖ ^ 2 * p t x ≤
        (1 + r) * (‖u t x‖ ^ 2 * p t x) + (1 + r⁻¹) * (‖v t x‖ ^ 2 * p t x) := by
      intro x
      have h1 : ‖(u + v) t x‖ ≤ ‖u t x‖ + ‖v t x‖ := norm_add_le _ _
      have h2 : ‖(u + v) t x‖ ^ 2 ≤ (‖u t x‖ + ‖v t x‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
      have h3 := young_sq_add (a := ‖u t x‖) (b := ‖v t x‖) hr
      have h4 : ‖(u + v) t x‖ ^ 2 ≤ (1 + r) * ‖u t x‖ ^ 2 + (1 + r⁻¹) * ‖v t x‖ ^ 2 :=
        h2.trans h3
      have h5 := mul_le_mul_of_nonneg_right h4 (hp t ht x)
      linarith
    have hrhs_int : Integrable
        (fun x ↦ (1 + r) * (‖u t x‖ ^ 2 * p t x) + (1 + r⁻¹) * (‖v t x‖ ^ 2 * p t x)) :=
      ((hu.1 t ht).const_mul (1 + r)).add ((hv.1 t ht).const_mul (1 + r⁻¹))
    calc
      weightedL2Sq (p t) ((u + v) t)
          ≤ ∫ x, ((1 + r) * (‖u t x‖ ^ 2 * p t x) + (1 + r⁻¹) * (‖v t x‖ ^ 2 * p t x)) :=
        integral_mono (huv.1 t ht) hrhs_int hpt
      _ = (1 + r) * weightedL2Sq (p t) (u t) + (1 + r⁻¹) * weightedL2Sq (p t) (v t) := by
        rw [integral_add ((hu.1 t ht).const_mul (1 + r)) ((hv.1 t ht).const_mul (1 + r⁻¹)),
          integral_const_mul, integral_const_mul]
        rfl
  have htime_int : IntervalIntegrable
      (fun t ↦ (1 + r) * (Real.exp (β * t) * weightedL2Sq (p t) (u t)) +
        (1 + r⁻¹) * (Real.exp (β * t) * weightedL2Sq (p t) (v t))) volume 0 T :=
    (hu.2.const_mul (1 + r)).add (hv.2.const_mul (1 + r⁻¹))
  calc
    parabolicWeightedL2Sq T β p (u + v)
        ≤ ∫ t in (0 : ℝ)..T,
            ((1 + r) * (Real.exp (β * t) * weightedL2Sq (p t) (u t)) +
              (1 + r⁻¹) * (Real.exp (β * t) * weightedL2Sq (p t) (v t))) := by
      rw [parabolicWeightedL2Sq]
      refine intervalIntegral.integral_mono_on hT huv.2 htime_int fun t ht ↦ ?_
      have hmul := mul_le_mul_of_nonneg_left (hspatial t ht) (Real.exp_nonneg (β * t))
      linarith
    _ = (1 + r) * parabolicWeightedL2Sq T β p u + (1 + r⁻¹) * parabolicWeightedL2Sq T β p v := by
      rw [intervalIntegral.integral_add (hu.2.const_mul (1 + r)) (hv.2.const_mul (1 + r⁻¹)),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      rfl

/-- Squared AM-GM inequality for `parabolicWeightedL2Sq`. -/
public theorem parabolicWeightedL2Sq_add_le {E : Type*} [MeasureSpace E]
    {F : Type*} [SeminormedAddCommGroup F]
    {T β : ℝ} (hT : 0 ≤ T) {p : ℝ → E → ℝ}
    (hp : ∀ t ∈ Set.Icc 0 T, ∀ x, 0 ≤ p t x)
    {u v : ℝ → E → F}
    (hu : ParabolicWeightedL2Integrable T β p u)
    (hv : ParabolicWeightedL2Integrable T β p v)
    (huv : ParabolicWeightedL2Integrable T β p (u + v)) :
    parabolicWeightedL2Sq T β p (u + v) ≤
      2 * parabolicWeightedL2Sq T β p u + 2 * parabolicWeightedL2Sq T β p v := by
  have h := parabolicWeightedL2Sq_add_young hT hp hu hv huv (r := 1) zero_lt_one
  norm_num at h
  exact h

/-- Minkowski triangle inequality for `parabolicWeightedL2`. -/
public theorem parabolicWeightedL2_add_le {E : Type*} [MeasureSpace E]
    {F : Type*} [SeminormedAddCommGroup F]
    {T β : ℝ} (hT : 0 ≤ T) {p : ℝ → E → ℝ}
    (hp : ∀ t ∈ Set.Icc 0 T, ∀ x, 0 ≤ p t x)
    {u v : ℝ → E → F}
    (hu : ParabolicWeightedL2Integrable T β p u)
    (hv : ParabolicWeightedL2Integrable T β p v)
    (huv : ParabolicWeightedL2Integrable T β p (u + v)) :
    parabolicWeightedL2 T β p (u + v) ≤
      parabolicWeightedL2 T β p u + parabolicWeightedL2 T β p v := by
  rw [parabolicWeightedL2, parabolicWeightedL2, parabolicWeightedL2]
  exact sqrt_le_sqrt_add_sqrt_of_young
    (parabolicWeightedL2Sq_nonneg hT hp u) (parabolicWeightedL2Sq_nonneg hT hp v)
    fun _ hr ↦ parabolicWeightedL2Sq_add_young hT hp hu hv huv hr

/-- Metric triangle inequality for `parabolicWeightedL2`. -/
public theorem parabolicWeightedL2_sub_le {E : Type*} [MeasureSpace E]
    {F : Type*} [SeminormedAddCommGroup F]
    {T β : ℝ} (hT : 0 ≤ T) {p : ℝ → E → ℝ}
    (hp : ∀ t ∈ Set.Icc 0 T, ∀ x, 0 ≤ p t x)
    {u v w : ℝ → E → F}
    (huv : ParabolicWeightedL2Integrable T β p (u - v))
    (hvw : ParabolicWeightedL2Integrable T β p (v - w))
    (huw : ParabolicWeightedL2Integrable T β p (u - w)) :
    parabolicWeightedL2 T β p (u - w) ≤
      parabolicWeightedL2 T β p (u - v) + parabolicWeightedL2 T β p (v - w) := by
  have hEq : u - w = (u - v) + (v - w) := by abel
  rw [hEq]
  exact parabolicWeightedL2_add_le hT hp huv hvw (hEq ▸ huw)

/-- Distance symmetry `‖u - w‖_β = ‖w - u‖_β` for `parabolicWeightedL2`. -/
public theorem parabolicWeightedL2_sub_comm {E : Type*} [MeasureSpace E]
    {F : Type*} [SeminormedAddCommGroup F]
    (T β : ℝ) (p : ℝ → E → ℝ) (u w : ℝ → E → F) :
    parabolicWeightedL2 T β p (u - w) = parabolicWeightedL2 T β p (w - u) := by
  rw [← neg_sub w u, parabolicWeightedL2_neg]

/-! ### Section 2: Frobenius Matrix Parabolic `L²` Norms -/

/-- Squared Frobenius norm of an `m × n` matrix over a seminormed additive group `α`. -/
@[expose] public def matrixFrobSq {m n α : Type*} [Fintype m] [Fintype n]
    [SeminormedAddCommGroup α] (M : Matrix m n α) : ℝ :=
  ∑ i : m, ∑ j : n, ‖M i j‖ ^ 2

/-- Identification of `matrixFrobSq` with the square of Mathlib's `Matrix.Norms.Frobenius` norm. -/
public theorem matrixFrobSq_eq_sq_frobenius_norm {m n α : Type*} [Fintype m] [Fintype n]
    [SeminormedAddCommGroup α] (M : Matrix m n α) :
    matrixFrobSq M =
      (@norm (Matrix m n α) Matrix.frobeniusSeminormedAddCommGroup.toNorm M) ^ 2 := by
  open scoped Matrix.Norms.Frobenius in
  change matrixFrobSq M = ‖M‖ ^ 2
  open scoped Matrix.Norms.Frobenius in
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  simp_rw [Real.rpow_two]
  rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  rfl

/-- Real-entry expansion `matrixFrobSq M = ∑ i, ∑ j, (M i j) ^ 2`. -/
public theorem matrixFrobSq_real_eq {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) :
    matrixFrobSq M = ∑ i : m, ∑ j : n, (M i j) ^ 2 := by
  simp [matrixFrobSq]

/-- Exponentially time-weighted Frobenius squared `L²` integral for matrix-valued fields. -/
@[expose] public noncomputable def parabolicWeightedMatrixL2Sq {E : Type*} [MeasureSpace E]
    {m n α : Type*} [Fintype m] [Fintype n] [SeminormedAddCommGroup α]
    (T β : ℝ) (p : ℝ → E → ℝ) (H : ℝ → E → Matrix m n α) : ℝ :=
  ∫ t in (0 : ℝ)..T, Real.exp (β * t) * ∫ x, matrixFrobSq (H t x) * p t x

/-- Exponentially time-weighted Frobenius `L²` norm for matrix-valued fields. -/
@[expose] public noncomputable def parabolicWeightedMatrixL2 {E : Type*} [MeasureSpace E]
    {m n α : Type*} [Fintype m] [Fintype n] [SeminormedAddCommGroup α]
    (T β : ℝ) (p : ℝ → E → ℝ) (H : ℝ → E → Matrix m n α) : ℝ :=
  Real.sqrt (parabolicWeightedMatrixL2Sq T β p H)

/-- Integrability of a matrix-valued field with respect to `e^{β t} p(t, x)` on `[0, T] × E`. -/
@[expose] public def ParabolicWeightedMatrixL2Integrable {E : Type*} [MeasureSpace E]
    {m n α : Type*} [Fintype m] [Fintype n] [SeminormedAddCommGroup α]
    (T β : ℝ) (p : ℝ → E → ℝ) (H : ℝ → E → Matrix m n α) : Prop :=
  (∀ t ∈ Set.Icc 0 T, Integrable (fun x ↦ matrixFrobSq (H t x) * p t x)) ∧
  IntervalIntegrable (fun t ↦ Real.exp (β * t) * ∫ x, matrixFrobSq (H t x) * p t x) volume 0 T

/-- Characterization of `ParabolicWeightedMatrixL2Integrable`. -/
public theorem parabolicWeightedMatrixL2Integrable_iff {E : Type*} [MeasureSpace E]
    {m n α : Type*} [Fintype m] [Fintype n] [SeminormedAddCommGroup α]
    {T β : ℝ} {p : ℝ → E → ℝ} {H : ℝ → E → Matrix m n α} :
    ParabolicWeightedMatrixL2Integrable T β p H ↔
      (∀ t ∈ Set.Icc 0 T, Integrable (fun x ↦ matrixFrobSq (H t x) * p t x)) ∧
      IntervalIntegrable
        (fun t ↦ Real.exp (β * t) * ∫ x, matrixFrobSq (H t x) * p t x) volume 0 T :=
  Iff.rfl

private lemma parabolicWeightedMatrixL2Sq_eq_l2Sq {E : Type*} [MeasureSpace E]
    {m n α : Type*} [Fintype m] [Fintype n] [SeminormedAddCommGroup α]
    (T β : ℝ) (p : ℝ → E → ℝ) (H : ℝ → E → Matrix m n α) :
    open scoped Matrix.Norms.Frobenius in
    parabolicWeightedMatrixL2Sq T β p H = parabolicWeightedL2Sq T β p H := by
  open scoped Matrix.Norms.Frobenius in
  simp [parabolicWeightedMatrixL2Sq, parabolicWeightedL2Sq, weightedL2Sq,
    matrixFrobSq_eq_sq_frobenius_norm]

private lemma parabolicWeightedMatrixL2Integrable_iff_l2 {E : Type*} [MeasureSpace E]
    {m n α : Type*} [Fintype m] [Fintype n] [SeminormedAddCommGroup α]
    {T β : ℝ} {p : ℝ → E → ℝ} {H : ℝ → E → Matrix m n α} :
    open scoped Matrix.Norms.Frobenius in
    ParabolicWeightedMatrixL2Integrable T β p H ↔ ParabolicWeightedL2Integrable T β p H := by
  open scoped Matrix.Norms.Frobenius in
  simp [ParabolicWeightedMatrixL2Integrable, ParabolicWeightedL2Integrable, weightedL2Sq,
    matrixFrobSq_eq_sq_frobenius_norm]

/-! #### Basic Properties of `matrixFrobSq` -/

/-- `matrixFrobSq M` is nonnegative. -/
public theorem matrixFrobSq_nonneg {m n α : Type*} [Fintype m] [Fintype n]
    [SeminormedAddCommGroup α] (M : Matrix m n α) : 0 ≤ matrixFrobSq M :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- `matrixFrobSq` vanishes on the zero matrix. -/
@[simp]
public theorem matrixFrobSq_zero (m n α : Type*) [Fintype m] [Fintype n]
    [SeminormedAddCommGroup α] :
    matrixFrobSq (0 : Matrix m n α) = 0 := by
  simp [matrixFrobSq]

/-- `matrixFrobSq` is invariant under negation. -/
@[simp]
public theorem matrixFrobSq_neg {m n α : Type*} [Fintype m] [Fintype n]
    [SeminormedAddCommGroup α] (M : Matrix m n α) :
    matrixFrobSq (-M) = matrixFrobSq M := by
  simp [matrixFrobSq]

/-- `matrixFrobSq` scales quadratically under real scalar multiplication. -/
@[simp]
public theorem matrixFrobSq_smul {m n α : Type*} [Fintype m] [Fintype n]
    [SeminormedAddCommGroup α] [NormedSpace ℝ α] (c : ℝ) (M : Matrix m n α) :
    matrixFrobSq (c • M) = c ^ 2 * matrixFrobSq M := by
  simp [matrixFrobSq, norm_smul, mul_pow, Finset.mul_sum]

/-- `matrixFrobSq` is invariant under matrix transposition. -/
@[simp]
public theorem matrixFrobSq_transpose {m n α : Type*} [Fintype m] [Fintype n]
    [SeminormedAddCommGroup α] (M : Matrix m n α) :
    matrixFrobSq Mᵀ = matrixFrobSq M := by
  unfold matrixFrobSq
  rw [Finset.sum_comm]
  rfl

/-- `matrixFrobSq` of the identity matrix equals `Fintype.card m`. -/
@[simp]
public theorem matrixFrobSq_one (m α : Type*) [Fintype m] [DecidableEq m]
    [SeminormedAddCommGroup α] [One α] [NormOneClass α] :
    matrixFrobSq (1 : Matrix m m α) = (Fintype.card m : ℝ) := by
  unfold matrixFrobSq
  have hrow : ∀ i : m, ∑ j : m, ‖(1 : Matrix m m α) i j‖ ^ 2 = 1 := by
    intro i
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [Matrix.one_apply_ne (Ne.symm hji)]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  simp [hrow]

/-- Squared AM-GM inequality for `matrixFrobSq`. -/
public theorem matrixFrobSq_add_le {m n α : Type*} [Fintype m] [Fintype n]
    [SeminormedAddCommGroup α] (A B : Matrix m n α) :
    matrixFrobSq (A + B) ≤ 2 * matrixFrobSq A + 2 * matrixFrobSq B := by
  open scoped Matrix.Norms.Frobenius in
  rw [matrixFrobSq_eq_sq_frobenius_norm, matrixFrobSq_eq_sq_frobenius_norm,
    matrixFrobSq_eq_sq_frobenius_norm]
  open scoped Matrix.Norms.Frobenius in
  have h1 : ‖A + B‖ ≤ ‖A‖ + ‖B‖ := norm_add_le A B
  open scoped Matrix.Norms.Frobenius in
  have h2 : ‖A + B‖ ^ 2 ≤ (‖A‖ + ‖B‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  open scoped Matrix.Norms.Frobenius in
  nlinarith [sq_nonneg (‖A‖ - ‖B‖)]

/-! #### Properties of `parabolicWeightedMatrixL2Sq` and `parabolicWeightedMatrixL2` -/

/-- `parabolicWeightedMatrixL2Sq` is nonnegative for `0 ≤ T` and nonnegative `p`. -/
public theorem parabolicWeightedMatrixL2Sq_nonneg {E : Type*} [MeasureSpace E]
    {m n α : Type*} [Fintype m] [Fintype n] [SeminormedAddCommGroup α]
    {T β : ℝ} (hT : 0 ≤ T) {p : ℝ → E → ℝ}
    (hp : ∀ t ∈ Set.Icc 0 T, ∀ x, 0 ≤ p t x) (H : ℝ → E → Matrix m n α) :
    0 ≤ parabolicWeightedMatrixL2Sq T β p H := by
  open scoped Matrix.Norms.Frobenius in
  rw [parabolicWeightedMatrixL2Sq_eq_l2Sq]
  open scoped Matrix.Norms.Frobenius in
  exact parabolicWeightedL2Sq_nonneg hT hp H

/-- `parabolicWeightedMatrixL2` is always nonnegative. -/
public theorem parabolicWeightedMatrixL2_nonneg {E : Type*} [MeasureSpace E]
    {m n α : Type*} [Fintype m] [Fintype n] [SeminormedAddCommGroup α]
    (T β : ℝ) (p : ℝ → E → ℝ) (H : ℝ → E → Matrix m n α) :
    0 ≤ parabolicWeightedMatrixL2 T β p H :=
  Real.sqrt_nonneg _

/-- `parabolicWeightedMatrixL2Sq` vanishes on the zero matrix field. -/
@[simp]
public theorem parabolicWeightedMatrixL2Sq_zero {E : Type*} [MeasureSpace E]
    {m n α : Type*} [Fintype m] [Fintype n] [SeminormedAddCommGroup α]
    (T β : ℝ) (p : ℝ → E → ℝ) :
    parabolicWeightedMatrixL2Sq T β p (0 : ℝ → E → Matrix m n α) = 0 := by
  simp [parabolicWeightedMatrixL2Sq]

/-- `parabolicWeightedMatrixL2` vanishes on the zero matrix field. -/
@[simp]
public theorem parabolicWeightedMatrixL2_zero {E : Type*} [MeasureSpace E]
    {m n α : Type*} [Fintype m] [Fintype n] [SeminormedAddCommGroup α]
    (T β : ℝ) (p : ℝ → E → ℝ) :
    parabolicWeightedMatrixL2 T β p (0 : ℝ → E → Matrix m n α) = 0 := by
  simp [parabolicWeightedMatrixL2]

/-- `parabolicWeightedMatrixL2Sq` is invariant under negation. -/
@[simp]
public theorem parabolicWeightedMatrixL2Sq_neg {E : Type*} [MeasureSpace E]
    {m n α : Type*} [Fintype m] [Fintype n] [SeminormedAddCommGroup α]
    (T β : ℝ) (p : ℝ → E → ℝ) (H : ℝ → E → Matrix m n α) :
    parabolicWeightedMatrixL2Sq T β p (-H) = parabolicWeightedMatrixL2Sq T β p H := by
  simp [parabolicWeightedMatrixL2Sq]

/-- `parabolicWeightedMatrixL2` is invariant under negation. -/
@[simp]
public theorem parabolicWeightedMatrixL2_neg {E : Type*} [MeasureSpace E]
    {m n α : Type*} [Fintype m] [Fintype n] [SeminormedAddCommGroup α]
    (T β : ℝ) (p : ℝ → E → ℝ) (H : ℝ → E → Matrix m n α) :
    parabolicWeightedMatrixL2 T β p (-H) = parabolicWeightedMatrixL2 T β p H := by
  simp [parabolicWeightedMatrixL2]

/-- `parabolicWeightedMatrixL2Sq` scales quadratically under scalar multiplication. -/
@[simp]
public theorem parabolicWeightedMatrixL2Sq_smul {E : Type*} [MeasureSpace E]
    {m n α : Type*} [Fintype m] [Fintype n] [SeminormedAddCommGroup α] [NormedSpace ℝ α]
    (T β : ℝ) (p : ℝ → E → ℝ) (c : ℝ) (H : ℝ → E → Matrix m n α) :
    parabolicWeightedMatrixL2Sq T β p (c • H) = c ^ 2 * parabolicWeightedMatrixL2Sq T β p H := by
  rw [parabolicWeightedMatrixL2Sq, parabolicWeightedMatrixL2Sq,
    ← intervalIntegral.integral_const_mul]
  congr 1
  ext t
  have hspatial : (∫ x, matrixFrobSq ((c • H) t x) * p t x) =
      c ^ 2 * ∫ x, matrixFrobSq (H t x) * p t x := by
    rw [← integral_const_mul]
    congr 1
    ext x
    change matrixFrobSq (c • H t x) * p t x = c ^ 2 * (matrixFrobSq (H t x) * p t x)
    rw [matrixFrobSq_smul]
    ring
  rw [hspatial]
  ring

/-- `parabolicWeightedMatrixL2` is positively homogeneous of degree `1`. -/
@[simp]
public theorem parabolicWeightedMatrixL2_smul {E : Type*} [MeasureSpace E]
    {m n α : Type*} [Fintype m] [Fintype n] [SeminormedAddCommGroup α] [NormedSpace ℝ α]
    (T β : ℝ) (p : ℝ → E → ℝ) (c : ℝ) (H : ℝ → E → Matrix m n α) :
    parabolicWeightedMatrixL2 T β p (c • H) = |c| * parabolicWeightedMatrixL2 T β p H := by
  rw [parabolicWeightedMatrixL2, parabolicWeightedMatrixL2,
    parabolicWeightedMatrixL2Sq_smul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

/-- Pointwise Frobenius monotonicity for `parabolicWeightedMatrixL2Sq`. -/
public theorem parabolicWeightedMatrixL2Sq_mono {E : Type*} [MeasureSpace E]
    {m₁ n₁ α₁ m₂ n₂ α₂ : Type*}
    [Fintype m₁] [Fintype n₁] [SeminormedAddCommGroup α₁]
    [Fintype m₂] [Fintype n₂] [SeminormedAddCommGroup α₂]
    {T β : ℝ} (hT : 0 ≤ T) {p : ℝ → E → ℝ}
    (hp : ∀ t ∈ Set.Icc 0 T, ∀ x, 0 ≤ p t x)
    {A : ℝ → E → Matrix m₁ n₁ α₁} {B : ℝ → E → Matrix m₂ n₂ α₂}
    (hA : ParabolicWeightedMatrixL2Integrable T β p A)
    (hB : ParabolicWeightedMatrixL2Integrable T β p B)
    (hAB : ∀ t ∈ Set.Icc 0 T, ∀ x, matrixFrobSq (A t x) ≤ matrixFrobSq (B t x)) :
    parabolicWeightedMatrixL2Sq T β p A ≤ parabolicWeightedMatrixL2Sq T β p B := by
  unfold parabolicWeightedMatrixL2Sq
  refine intervalIntegral.integral_mono_on hT hA.2 hB.2 fun t ht ↦ ?_
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
  exact integral_mono (hA.1 t ht) (hB.1 t ht) fun x ↦
    mul_le_mul_of_nonneg_right (hAB t ht x) (hp t ht x)

/-- Pointwise Frobenius monotonicity for `parabolicWeightedMatrixL2`. -/
public theorem parabolicWeightedMatrixL2_mono {E : Type*} [MeasureSpace E]
    {m₁ n₁ α₁ m₂ n₂ α₂ : Type*}
    [Fintype m₁] [Fintype n₁] [SeminormedAddCommGroup α₁]
    [Fintype m₂] [Fintype n₂] [SeminormedAddCommGroup α₂]
    {T β : ℝ} (hT : 0 ≤ T) {p : ℝ → E → ℝ}
    (hp : ∀ t ∈ Set.Icc 0 T, ∀ x, 0 ≤ p t x)
    {A : ℝ → E → Matrix m₁ n₁ α₁} {B : ℝ → E → Matrix m₂ n₂ α₂}
    (hA : ParabolicWeightedMatrixL2Integrable T β p A)
    (hB : ParabolicWeightedMatrixL2Integrable T β p B)
    (hAB : ∀ t ∈ Set.Icc 0 T, ∀ x, matrixFrobSq (A t x) ≤ matrixFrobSq (B t x)) :
    parabolicWeightedMatrixL2 T β p A ≤ parabolicWeightedMatrixL2 T β p B :=
  Real.sqrt_le_sqrt (parabolicWeightedMatrixL2Sq_mono hT hp hA hB hAB)

/-- Exponential-rate monotonicity for `parabolicWeightedMatrixL2Sq`. -/
public theorem parabolicWeightedMatrixL2Sq_mono_beta {E : Type*} [MeasureSpace E]
    {m n α : Type*} [Fintype m] [Fintype n] [SeminormedAddCommGroup α]
    {T β₁ β₂ : ℝ} (hT : 0 ≤ T) (hβ : β₁ ≤ β₂) {p : ℝ → E → ℝ}
    (hp : ∀ t ∈ Set.Icc 0 T, ∀ x, 0 ≤ p t x) {H : ℝ → E → Matrix m n α}
    (hH₁ : ParabolicWeightedMatrixL2Integrable T β₁ p H)
    (hH₂ : ParabolicWeightedMatrixL2Integrable T β₂ p H) :
    parabolicWeightedMatrixL2Sq T β₁ p H ≤ parabolicWeightedMatrixL2Sq T β₂ p H := by
  open scoped Matrix.Norms.Frobenius in
  rw [parabolicWeightedMatrixL2Sq_eq_l2Sq, parabolicWeightedMatrixL2Sq_eq_l2Sq]
  open scoped Matrix.Norms.Frobenius in
  exact parabolicWeightedL2Sq_mono_beta hT hβ hp
    (parabolicWeightedMatrixL2Integrable_iff_l2.mp hH₁)
    (parabolicWeightedMatrixL2Integrable_iff_l2.mp hH₂)

/-- Exponential-rate monotonicity for `parabolicWeightedMatrixL2`. -/
public theorem parabolicWeightedMatrixL2_mono_beta {E : Type*} [MeasureSpace E]
    {m n α : Type*} [Fintype m] [Fintype n] [SeminormedAddCommGroup α]
    {T β₁ β₂ : ℝ} (hT : 0 ≤ T) (hβ : β₁ ≤ β₂) {p : ℝ → E → ℝ}
    (hp : ∀ t ∈ Set.Icc 0 T, ∀ x, 0 ≤ p t x) {H : ℝ → E → Matrix m n α}
    (hH₁ : ParabolicWeightedMatrixL2Integrable T β₁ p H)
    (hH₂ : ParabolicWeightedMatrixL2Integrable T β₂ p H) :
    parabolicWeightedMatrixL2 T β₁ p H ≤ parabolicWeightedMatrixL2 T β₂ p H :=
  Real.sqrt_le_sqrt (parabolicWeightedMatrixL2Sq_mono_beta hT hβ hp hH₁ hH₂)

private lemma parabolicWeightedMatrixL2Sq_add_young {E : Type*} [MeasureSpace E]
    {m n α : Type*} [Fintype m] [Fintype n] [SeminormedAddCommGroup α]
    {T β : ℝ} (hT : 0 ≤ T) {p : ℝ → E → ℝ}
    (hp : ∀ t ∈ Set.Icc 0 T, ∀ x, 0 ≤ p t x)
    {A B : ℝ → E → Matrix m n α}
    (hA : ParabolicWeightedMatrixL2Integrable T β p A)
    (hB : ParabolicWeightedMatrixL2Integrable T β p B)
    (hAB : ParabolicWeightedMatrixL2Integrable T β p (A + B))
    {r : ℝ} (hr : 0 < r) :
    parabolicWeightedMatrixL2Sq T β p (A + B) ≤
      (1 + r) * parabolicWeightedMatrixL2Sq T β p A +
        (1 + r⁻¹) * parabolicWeightedMatrixL2Sq T β p B := by
  open scoped Matrix.Norms.Frobenius in
  rw [parabolicWeightedMatrixL2Sq_eq_l2Sq, parabolicWeightedMatrixL2Sq_eq_l2Sq,
    parabolicWeightedMatrixL2Sq_eq_l2Sq]
  open scoped Matrix.Norms.Frobenius in
  exact parabolicWeightedL2Sq_add_young hT hp
    (parabolicWeightedMatrixL2Integrable_iff_l2.mp hA)
    (parabolicWeightedMatrixL2Integrable_iff_l2.mp hB)
    (parabolicWeightedMatrixL2Integrable_iff_l2.mp hAB) hr

/-- Squared AM-GM inequality for `parabolicWeightedMatrixL2Sq`. -/
public theorem parabolicWeightedMatrixL2Sq_add_le {E : Type*} [MeasureSpace E]
    {m n α : Type*} [Fintype m] [Fintype n] [SeminormedAddCommGroup α]
    {T β : ℝ} (hT : 0 ≤ T) {p : ℝ → E → ℝ}
    (hp : ∀ t ∈ Set.Icc 0 T, ∀ x, 0 ≤ p t x)
    {A B : ℝ → E → Matrix m n α}
    (hA : ParabolicWeightedMatrixL2Integrable T β p A)
    (hB : ParabolicWeightedMatrixL2Integrable T β p B)
    (hAB : ParabolicWeightedMatrixL2Integrable T β p (A + B)) :
    parabolicWeightedMatrixL2Sq T β p (A + B) ≤
      2 * parabolicWeightedMatrixL2Sq T β p A + 2 * parabolicWeightedMatrixL2Sq T β p B := by
  have h := parabolicWeightedMatrixL2Sq_add_young hT hp hA hB hAB (r := 1) zero_lt_one
  norm_num at h
  exact h

/-- Minkowski triangle inequality for `parabolicWeightedMatrixL2`. -/
public theorem parabolicWeightedMatrixL2_add_le {E : Type*} [MeasureSpace E]
    {m n α : Type*} [Fintype m] [Fintype n] [SeminormedAddCommGroup α]
    {T β : ℝ} (hT : 0 ≤ T) {p : ℝ → E → ℝ}
    (hp : ∀ t ∈ Set.Icc 0 T, ∀ x, 0 ≤ p t x)
    {A B : ℝ → E → Matrix m n α}
    (hA : ParabolicWeightedMatrixL2Integrable T β p A)
    (hB : ParabolicWeightedMatrixL2Integrable T β p B)
    (hAB : ParabolicWeightedMatrixL2Integrable T β p (A + B)) :
    parabolicWeightedMatrixL2 T β p (A + B) ≤
      parabolicWeightedMatrixL2 T β p A + parabolicWeightedMatrixL2 T β p B := by
  rw [parabolicWeightedMatrixL2, parabolicWeightedMatrixL2, parabolicWeightedMatrixL2]
  exact sqrt_le_sqrt_add_sqrt_of_young
    (parabolicWeightedMatrixL2Sq_nonneg hT hp A) (parabolicWeightedMatrixL2Sq_nonneg hT hp B)
    fun _ hr ↦ parabolicWeightedMatrixL2Sq_add_young hT hp hA hB hAB hr

/-- Metric triangle inequality for `parabolicWeightedMatrixL2`. -/
public theorem parabolicWeightedMatrixL2_sub_le {E : Type*} [MeasureSpace E]
    {m n α : Type*} [Fintype m] [Fintype n] [SeminormedAddCommGroup α]
    {T β : ℝ} (hT : 0 ≤ T) {p : ℝ → E → ℝ}
    (hp : ∀ t ∈ Set.Icc 0 T, ∀ x, 0 ≤ p t x)
    {A B C : ℝ → E → Matrix m n α}
    (hAB : ParabolicWeightedMatrixL2Integrable T β p (A - B))
    (hBC : ParabolicWeightedMatrixL2Integrable T β p (B - C))
    (hAC : ParabolicWeightedMatrixL2Integrable T β p (A - C)) :
    parabolicWeightedMatrixL2 T β p (A - C) ≤
      parabolicWeightedMatrixL2 T β p (A - B) + parabolicWeightedMatrixL2 T β p (B - C) := by
  have hEq : A - C = (A - B) + (B - C) := by abel
  rw [hEq]
  exact parabolicWeightedMatrixL2_add_le hT hp hAB hBC (hEq ▸ hAC)

/-- Distance symmetry `‖A - B‖_{β,F} = ‖B - A‖_{β,F}` for `parabolicWeightedMatrixL2`. -/
public theorem parabolicWeightedMatrixL2_sub_comm {E : Type*} [MeasureSpace E]
    {m n α : Type*} [Fintype m] [Fintype n] [SeminormedAddCommGroup α]
    (T β : ℝ) (p : ℝ → E → ℝ) (A B : ℝ → E → Matrix m n α) :
    parabolicWeightedMatrixL2 T β p (A - B) = parabolicWeightedMatrixL2 T β p (B - A) := by
  rw [← neg_sub B A, parabolicWeightedMatrixL2_neg]

/-! ### Section 3: Weighted Mixed Second-Order Parabolic Norms -/

/-- Weighted mixed squared parabolic Sobolev functional with independent nonnegative weights
`(w₀, w₁, w₂)` on the zero-, first-, and second-order components `(u, g, H)`. -/
@[expose] public noncomputable def parabolicMixedSq {E : Type*} [MeasureSpace E]
    {F₀ F₁ : Type*} [SeminormedAddCommGroup F₀] [SeminormedAddCommGroup F₁]
    {m n α : Type*} [Fintype m] [Fintype n] [SeminormedAddCommGroup α]
    (T β w₀ w₁ w₂ : ℝ) (p : ℝ → E → ℝ)
    (u : ℝ → E → F₀) (g : ℝ → E → F₁) (H : ℝ → E → Matrix m n α) : ℝ :=
  w₀ * parabolicWeightedL2Sq T β p u +
    w₁ * parabolicWeightedL2Sq T β p g +
    w₂ * parabolicWeightedMatrixL2Sq T β p H

/-- Weighted mixed parabolic Sobolev norm `√(parabolicMixedSq T β w₀ w₁ w₂ p u g H)`. -/
@[expose] public noncomputable def parabolicMixedNorm {E : Type*} [MeasureSpace E]
    {F₀ F₁ : Type*} [SeminormedAddCommGroup F₀] [SeminormedAddCommGroup F₁]
    {m n α : Type*} [Fintype m] [Fintype n] [SeminormedAddCommGroup α]
    (T β w₀ w₁ w₂ : ℝ) (p : ℝ → E → ℝ)
    (u : ℝ → E → F₀) (g : ℝ → E → F₁) (H : ℝ → E → Matrix m n α) : ℝ :=
  Real.sqrt (parabolicMixedSq T β w₀ w₁ w₂ p u g H)

/-- Componentwise integrability of `(u, g, H)` for the mixed parabolic norm. -/
@[expose] public def ParabolicMixedIntegrable {E : Type*} [MeasureSpace E]
    {F₀ F₁ : Type*} [SeminormedAddCommGroup F₀] [SeminormedAddCommGroup F₁]
    {m n α : Type*} [Fintype m] [Fintype n] [SeminormedAddCommGroup α]
    (T β : ℝ) (p : ℝ → E → ℝ)
    (u : ℝ → E → F₀) (g : ℝ → E → F₁) (H : ℝ → E → Matrix m n α) : Prop :=
  ParabolicWeightedL2Integrable T β p u ∧
  ParabolicWeightedL2Integrable T β p g ∧
  ParabolicWeightedMatrixL2Integrable T β p H

/-- Characterization of `ParabolicMixedIntegrable`. -/
public theorem parabolicMixedIntegrable_iff {E : Type*} [MeasureSpace E]
    {F₀ F₁ : Type*} [SeminormedAddCommGroup F₀] [SeminormedAddCommGroup F₁]
    {m n α : Type*} [Fintype m] [Fintype n] [SeminormedAddCommGroup α]
    {T β : ℝ} {p : ℝ → E → ℝ}
    {u : ℝ → E → F₀} {g : ℝ → E → F₁} {H : ℝ → E → Matrix m n α} :
    ParabolicMixedIntegrable T β p u g H ↔
      ParabolicWeightedL2Integrable T β p u ∧
      ParabolicWeightedL2Integrable T β p g ∧
      ParabolicWeightedMatrixL2Integrable T β p H :=
  Iff.rfl

/-- `parabolicMixedSq` is nonnegative for `0 ≤ T`, `0 ≤ w₀`, `0 ≤ w₁`, `0 ≤ w₂`, and nonnegative
`p`, regardless of the sign of `β`. -/
public theorem parabolicMixedSq_nonneg {E : Type*} [MeasureSpace E]
    {F₀ F₁ : Type*} [SeminormedAddCommGroup F₀] [SeminormedAddCommGroup F₁]
    {m n α : Type*} [Fintype m] [Fintype n] [SeminormedAddCommGroup α]
    {T β w₀ w₁ w₂ : ℝ} (hT : 0 ≤ T) (hw₀ : 0 ≤ w₀) (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂)
    {p : ℝ → E → ℝ} (hp : ∀ t ∈ Set.Icc 0 T, ∀ x, 0 ≤ p t x)
    (u : ℝ → E → F₀) (g : ℝ → E → F₁) (H : ℝ → E → Matrix m n α) :
    0 ≤ parabolicMixedSq T β w₀ w₁ w₂ p u g H := by
  unfold parabolicMixedSq
  have h1 := parabolicWeightedL2Sq_nonneg (β := β) hT hp u
  have h2 := parabolicWeightedL2Sq_nonneg (β := β) hT hp g
  have h3 := parabolicWeightedMatrixL2Sq_nonneg (β := β) hT hp H
  positivity

/-- `parabolicMixedNorm` is always nonnegative. -/
public theorem parabolicMixedNorm_nonneg {E : Type*} [MeasureSpace E]
    {F₀ F₁ : Type*} [SeminormedAddCommGroup F₀] [SeminormedAddCommGroup F₁]
    {m n α : Type*} [Fintype m] [Fintype n] [SeminormedAddCommGroup α]
    (T β w₀ w₁ w₂ : ℝ) (p : ℝ → E → ℝ)
    (u : ℝ → E → F₀) (g : ℝ → E → F₁) (H : ℝ → E → Matrix m n α) :
    0 ≤ parabolicMixedNorm T β w₀ w₁ w₂ p u g H :=
  Real.sqrt_nonneg _

/-- `parabolicMixedSq` vanishes on `(0, 0, 0)`. -/
@[simp]
public theorem parabolicMixedSq_zero {E : Type*} [MeasureSpace E]
    (F₀ F₁ : Type*) [SeminormedAddCommGroup F₀] [SeminormedAddCommGroup F₁]
    (m n α : Type*) [Fintype m] [Fintype n] [SeminormedAddCommGroup α]
    (T β w₀ w₁ w₂ : ℝ) (p : ℝ → E → ℝ) :
    parabolicMixedSq T β w₀ w₁ w₂ p
      (0 : ℝ → E → F₀) (0 : ℝ → E → F₁) (0 : ℝ → E → Matrix m n α) = 0 := by
  simp [parabolicMixedSq]

/-- `parabolicMixedNorm` vanishes on `(0, 0, 0)`. -/
@[simp]
public theorem parabolicMixedNorm_zero {E : Type*} [MeasureSpace E]
    (F₀ F₁ : Type*) [SeminormedAddCommGroup F₀] [SeminormedAddCommGroup F₁]
    (m n α : Type*) [Fintype m] [Fintype n] [SeminormedAddCommGroup α]
    (T β w₀ w₁ w₂ : ℝ) (p : ℝ → E → ℝ) :
    parabolicMixedNorm T β w₀ w₁ w₂ p
      (0 : ℝ → E → F₀) (0 : ℝ → E → F₁) (0 : ℝ → E → Matrix m n α) = 0 := by
  simp [parabolicMixedNorm]

/-- `parabolicMixedSq` is invariant under negation. -/
@[simp]
public theorem parabolicMixedSq_neg {E : Type*} [MeasureSpace E]
    {F₀ F₁ : Type*} [SeminormedAddCommGroup F₀] [SeminormedAddCommGroup F₁]
    {m n α : Type*} [Fintype m] [Fintype n] [SeminormedAddCommGroup α]
    (T β w₀ w₁ w₂ : ℝ) (p : ℝ → E → ℝ)
    (u : ℝ → E → F₀) (g : ℝ → E → F₁) (H : ℝ → E → Matrix m n α) :
    parabolicMixedSq T β w₀ w₁ w₂ p (-u) (-g) (-H) =
      parabolicMixedSq T β w₀ w₁ w₂ p u g H := by
  simp [parabolicMixedSq]

/-- `parabolicMixedNorm` is invariant under negation. -/
@[simp]
public theorem parabolicMixedNorm_neg {E : Type*} [MeasureSpace E]
    {F₀ F₁ : Type*} [SeminormedAddCommGroup F₀] [SeminormedAddCommGroup F₁]
    {m n α : Type*} [Fintype m] [Fintype n] [SeminormedAddCommGroup α]
    (T β w₀ w₁ w₂ : ℝ) (p : ℝ → E → ℝ)
    (u : ℝ → E → F₀) (g : ℝ → E → F₁) (H : ℝ → E → Matrix m n α) :
    parabolicMixedNorm T β w₀ w₁ w₂ p (-u) (-g) (-H) =
      parabolicMixedNorm T β w₀ w₁ w₂ p u g H := by
  simp [parabolicMixedNorm]

/-- `parabolicMixedSq` scales quadratically under scalar multiplication. -/
@[simp]
public theorem parabolicMixedSq_smul {E : Type*} [MeasureSpace E]
    {F₀ F₁ : Type*} [SeminormedAddCommGroup F₀] [NormedSpace ℝ F₀]
    [SeminormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    {m n α : Type*} [Fintype m] [Fintype n] [SeminormedAddCommGroup α] [NormedSpace ℝ α]
    (T β w₀ w₁ w₂ : ℝ) (p : ℝ → E → ℝ) (c : ℝ)
    (u : ℝ → E → F₀) (g : ℝ → E → F₁) (H : ℝ → E → Matrix m n α) :
    parabolicMixedSq T β w₀ w₁ w₂ p (c • u) (c • g) (c • H) =
      c ^ 2 * parabolicMixedSq T β w₀ w₁ w₂ p u g H := by
  simp only [parabolicMixedSq, parabolicWeightedL2Sq_smul, parabolicWeightedMatrixL2Sq_smul]
  ring

/-- `parabolicMixedNorm` is positively homogeneous of degree `1`. -/
@[simp]
public theorem parabolicMixedNorm_smul {E : Type*} [MeasureSpace E]
    {F₀ F₁ : Type*} [SeminormedAddCommGroup F₀] [NormedSpace ℝ F₀]
    [SeminormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    {m n α : Type*} [Fintype m] [Fintype n] [SeminormedAddCommGroup α] [NormedSpace ℝ α]
    (T β w₀ w₁ w₂ : ℝ) (p : ℝ → E → ℝ) (c : ℝ)
    (u : ℝ → E → F₀) (g : ℝ → E → F₁) (H : ℝ → E → Matrix m n α) :
    parabolicMixedNorm T β w₀ w₁ w₂ p (c • u) (c • g) (c • H) =
      |c| * parabolicMixedNorm T β w₀ w₁ w₂ p u g H := by
  rw [parabolicMixedNorm, parabolicMixedNorm, parabolicMixedSq_smul,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

/-- Pointwise component monotonicity for `parabolicMixedSq`. -/
public theorem parabolicMixedSq_mono {E : Type*} [MeasureSpace E]
    {F₀ F₁ G₀ G₁ : Type*}
    [SeminormedAddCommGroup F₀] [SeminormedAddCommGroup F₁]
    [SeminormedAddCommGroup G₀] [SeminormedAddCommGroup G₁]
    {m₁ n₁ α₁ m₂ n₂ α₂ : Type*}
    [Fintype m₁] [Fintype n₁] [SeminormedAddCommGroup α₁]
    [Fintype m₂] [Fintype n₂] [SeminormedAddCommGroup α₂]
    {T β w₀ w₁ w₂ : ℝ} (hT : 0 ≤ T) (hw₀ : 0 ≤ w₀) (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂)
    {p : ℝ → E → ℝ} (hp : ∀ t ∈ Set.Icc 0 T, ∀ x, 0 ≤ p t x)
    {u₁ : ℝ → E → F₀} {g₁ : ℝ → E → F₁} {H₁ : ℝ → E → Matrix m₁ n₁ α₁}
    {u₂ : ℝ → E → G₀} {g₂ : ℝ → E → G₁} {H₂ : ℝ → E → Matrix m₂ n₂ α₂}
    (h₁ : ParabolicMixedIntegrable T β p u₁ g₁ H₁)
    (h₂ : ParabolicMixedIntegrable T β p u₂ g₂ H₂)
    (hval : ∀ t ∈ Set.Icc 0 T, ∀ x, ‖u₁ t x‖ ≤ ‖u₂ t x‖)
    (hgrad : ∀ t ∈ Set.Icc 0 T, ∀ x, ‖g₁ t x‖ ≤ ‖g₂ t x‖)
    (hhess : ∀ t ∈ Set.Icc 0 T, ∀ x, matrixFrobSq (H₁ t x) ≤ matrixFrobSq (H₂ t x)) :
    parabolicMixedSq T β w₀ w₁ w₂ p u₁ g₁ H₁ ≤
      parabolicMixedSq T β w₀ w₁ w₂ p u₂ g₂ H₂ := by
  unfold parabolicMixedSq
  have hU := parabolicWeightedL2Sq_mono hT hp h₁.1 h₂.1 hval
  have hG := parabolicWeightedL2Sq_mono hT hp h₁.2.1 h₂.2.1 hgrad
  have hH := parabolicWeightedMatrixL2Sq_mono hT hp h₁.2.2 h₂.2.2 hhess
  gcongr

/-- Pointwise component monotonicity for `parabolicMixedNorm`. -/
public theorem parabolicMixedNorm_mono {E : Type*} [MeasureSpace E]
    {F₀ F₁ G₀ G₁ : Type*}
    [SeminormedAddCommGroup F₀] [SeminormedAddCommGroup F₁]
    [SeminormedAddCommGroup G₀] [SeminormedAddCommGroup G₁]
    {m₁ n₁ α₁ m₂ n₂ α₂ : Type*}
    [Fintype m₁] [Fintype n₁] [SeminormedAddCommGroup α₁]
    [Fintype m₂] [Fintype n₂] [SeminormedAddCommGroup α₂]
    {T β w₀ w₁ w₂ : ℝ} (hT : 0 ≤ T) (hw₀ : 0 ≤ w₀) (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂)
    {p : ℝ → E → ℝ} (hp : ∀ t ∈ Set.Icc 0 T, ∀ x, 0 ≤ p t x)
    {u₁ : ℝ → E → F₀} {g₁ : ℝ → E → F₁} {H₁ : ℝ → E → Matrix m₁ n₁ α₁}
    {u₂ : ℝ → E → G₀} {g₂ : ℝ → E → G₁} {H₂ : ℝ → E → Matrix m₂ n₂ α₂}
    (h₁ : ParabolicMixedIntegrable T β p u₁ g₁ H₁)
    (h₂ : ParabolicMixedIntegrable T β p u₂ g₂ H₂)
    (hval : ∀ t ∈ Set.Icc 0 T, ∀ x, ‖u₁ t x‖ ≤ ‖u₂ t x‖)
    (hgrad : ∀ t ∈ Set.Icc 0 T, ∀ x, ‖g₁ t x‖ ≤ ‖g₂ t x‖)
    (hhess : ∀ t ∈ Set.Icc 0 T, ∀ x, matrixFrobSq (H₁ t x) ≤ matrixFrobSq (H₂ t x)) :
    parabolicMixedNorm T β w₀ w₁ w₂ p u₁ g₁ H₁ ≤
      parabolicMixedNorm T β w₀ w₁ w₂ p u₂ g₂ H₂ :=
  Real.sqrt_le_sqrt (parabolicMixedSq_mono hT hw₀ hw₁ hw₂ hp h₁ h₂ hval hgrad hhess)

/-- Exponential-rate monotonicity for `parabolicMixedSq`. -/
public theorem parabolicMixedSq_mono_beta {E : Type*} [MeasureSpace E]
    {F₀ F₁ : Type*} [SeminormedAddCommGroup F₀] [SeminormedAddCommGroup F₁]
    {m n α : Type*} [Fintype m] [Fintype n] [SeminormedAddCommGroup α]
    {T β₁ β₂ w₀ w₁ w₂ : ℝ} (hT : 0 ≤ T) (hβ : β₁ ≤ β₂)
    (hw₀ : 0 ≤ w₀) (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂)
    {p : ℝ → E → ℝ} (hp : ∀ t ∈ Set.Icc 0 T, ∀ x, 0 ≤ p t x)
    {u : ℝ → E → F₀} {g : ℝ → E → F₁} {H : ℝ → E → Matrix m n α}
    (h₁ : ParabolicMixedIntegrable T β₁ p u g H)
    (h₂ : ParabolicMixedIntegrable T β₂ p u g H) :
    parabolicMixedSq T β₁ w₀ w₁ w₂ p u g H ≤
      parabolicMixedSq T β₂ w₀ w₁ w₂ p u g H := by
  unfold parabolicMixedSq
  have hU := parabolicWeightedL2Sq_mono_beta hT hβ hp h₁.1 h₂.1
  have hG := parabolicWeightedL2Sq_mono_beta hT hβ hp h₁.2.1 h₂.2.1
  have hH := parabolicWeightedMatrixL2Sq_mono_beta hT hβ hp h₁.2.2 h₂.2.2
  gcongr

/-- Exponential-rate monotonicity for `parabolicMixedNorm`. -/
public theorem parabolicMixedNorm_mono_beta {E : Type*} [MeasureSpace E]
    {F₀ F₁ : Type*} [SeminormedAddCommGroup F₀] [SeminormedAddCommGroup F₁]
    {m n α : Type*} [Fintype m] [Fintype n] [SeminormedAddCommGroup α]
    {T β₁ β₂ w₀ w₁ w₂ : ℝ} (hT : 0 ≤ T) (hβ : β₁ ≤ β₂)
    (hw₀ : 0 ≤ w₀) (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂)
    {p : ℝ → E → ℝ} (hp : ∀ t ∈ Set.Icc 0 T, ∀ x, 0 ≤ p t x)
    {u : ℝ → E → F₀} {g : ℝ → E → F₁} {H : ℝ → E → Matrix m n α}
    (h₁ : ParabolicMixedIntegrable T β₁ p u g H)
    (h₂ : ParabolicMixedIntegrable T β₂ p u g H) :
    parabolicMixedNorm T β₁ w₀ w₁ w₂ p u g H ≤
      parabolicMixedNorm T β₂ w₀ w₁ w₂ p u g H :=
  Real.sqrt_le_sqrt (parabolicMixedSq_mono_beta hT hβ hw₀ hw₁ hw₂ hp h₁ h₂)

private lemma parabolicMixedSq_add_young {E : Type*} [MeasureSpace E]
    {F₀ F₁ : Type*} [SeminormedAddCommGroup F₀] [SeminormedAddCommGroup F₁]
    {m n α : Type*} [Fintype m] [Fintype n] [SeminormedAddCommGroup α]
    {T β w₀ w₁ w₂ : ℝ} (hT : 0 ≤ T) (hw₀ : 0 ≤ w₀) (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂)
    {p : ℝ → E → ℝ} (hp : ∀ t ∈ Set.Icc 0 T, ∀ x, 0 ≤ p t x)
    {u₁ u₂ : ℝ → E → F₀} {g₁ g₂ : ℝ → E → F₁} {H₁ H₂ : ℝ → E → Matrix m n α}
    (h₁ : ParabolicMixedIntegrable T β p u₁ g₁ H₁)
    (h₂ : ParabolicMixedIntegrable T β p u₂ g₂ H₂)
    (h₁₂ : ParabolicMixedIntegrable T β p (u₁ + u₂) (g₁ + g₂) (H₁ + H₂))
    {r : ℝ} (hr : 0 < r) :
    parabolicMixedSq T β w₀ w₁ w₂ p (u₁ + u₂) (g₁ + g₂) (H₁ + H₂) ≤
      (1 + r) * parabolicMixedSq T β w₀ w₁ w₂ p u₁ g₁ H₁ +
        (1 + r⁻¹) * parabolicMixedSq T β w₀ w₁ w₂ p u₂ g₂ H₂ := by
  have hU := parabolicWeightedL2Sq_add_young hT hp h₁.1 h₂.1 h₁₂.1 hr
  have hG := parabolicWeightedL2Sq_add_young hT hp h₁.2.1 h₂.2.1 h₁₂.2.1 hr
  have hH := parabolicWeightedMatrixL2Sq_add_young hT hp h₁.2.2 h₂.2.2 h₁₂.2.2 hr
  unfold parabolicMixedSq
  nlinarith

/-- Squared AM-GM inequality for `parabolicMixedSq`. -/
public theorem parabolicMixedSq_add_le {E : Type*} [MeasureSpace E]
    {F₀ F₁ : Type*} [SeminormedAddCommGroup F₀] [SeminormedAddCommGroup F₁]
    {m n α : Type*} [Fintype m] [Fintype n] [SeminormedAddCommGroup α]
    {T β w₀ w₁ w₂ : ℝ} (hT : 0 ≤ T) (hw₀ : 0 ≤ w₀) (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂)
    {p : ℝ → E → ℝ} (hp : ∀ t ∈ Set.Icc 0 T, ∀ x, 0 ≤ p t x)
    {u₁ u₂ : ℝ → E → F₀} {g₁ g₂ : ℝ → E → F₁} {H₁ H₂ : ℝ → E → Matrix m n α}
    (h₁ : ParabolicMixedIntegrable T β p u₁ g₁ H₁)
    (h₂ : ParabolicMixedIntegrable T β p u₂ g₂ H₂)
    (h₁₂ : ParabolicMixedIntegrable T β p (u₁ + u₂) (g₁ + g₂) (H₁ + H₂)) :
    parabolicMixedSq T β w₀ w₁ w₂ p (u₁ + u₂) (g₁ + g₂) (H₁ + H₂) ≤
      2 * parabolicMixedSq T β w₀ w₁ w₂ p u₁ g₁ H₁ +
        2 * parabolicMixedSq T β w₀ w₁ w₂ p u₂ g₂ H₂ := by
  have h := parabolicMixedSq_add_young hT hw₀ hw₁ hw₂ hp h₁ h₂ h₁₂ (r := 1) zero_lt_one
  norm_num at h
  exact h

/-- Minkowski triangle inequality for `parabolicMixedNorm`. -/
public theorem parabolicMixedNorm_add_le {E : Type*} [MeasureSpace E]
    {F₀ F₁ : Type*} [SeminormedAddCommGroup F₀] [SeminormedAddCommGroup F₁]
    {m n α : Type*} [Fintype m] [Fintype n] [SeminormedAddCommGroup α]
    {T β w₀ w₁ w₂ : ℝ} (hT : 0 ≤ T) (hw₀ : 0 ≤ w₀) (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂)
    {p : ℝ → E → ℝ} (hp : ∀ t ∈ Set.Icc 0 T, ∀ x, 0 ≤ p t x)
    {u₁ u₂ : ℝ → E → F₀} {g₁ g₂ : ℝ → E → F₁} {H₁ H₂ : ℝ → E → Matrix m n α}
    (h₁ : ParabolicMixedIntegrable T β p u₁ g₁ H₁)
    (h₂ : ParabolicMixedIntegrable T β p u₂ g₂ H₂)
    (h₁₂ : ParabolicMixedIntegrable T β p (u₁ + u₂) (g₁ + g₂) (H₁ + H₂)) :
    parabolicMixedNorm T β w₀ w₁ w₂ p (u₁ + u₂) (g₁ + g₂) (H₁ + H₂) ≤
      parabolicMixedNorm T β w₀ w₁ w₂ p u₁ g₁ H₁ +
        parabolicMixedNorm T β w₀ w₁ w₂ p u₂ g₂ H₂ := by
  rw [parabolicMixedNorm, parabolicMixedNorm, parabolicMixedNorm]
  exact sqrt_le_sqrt_add_sqrt_of_young
    (parabolicMixedSq_nonneg hT hw₀ hw₁ hw₂ hp u₁ g₁ H₁)
    (parabolicMixedSq_nonneg hT hw₀ hw₁ hw₂ hp u₂ g₂ H₂)
    fun _ hr ↦ parabolicMixedSq_add_young hT hw₀ hw₁ hw₂ hp h₁ h₂ h₁₂ hr

/-- Metric triangle inequality for `parabolicMixedNorm`. -/
public theorem parabolicMixedNorm_sub_le {E : Type*} [MeasureSpace E]
    {F₀ F₁ : Type*} [SeminormedAddCommGroup F₀] [SeminormedAddCommGroup F₁]
    {m n α : Type*} [Fintype m] [Fintype n] [SeminormedAddCommGroup α]
    {T β w₀ w₁ w₂ : ℝ} (hT : 0 ≤ T) (hw₀ : 0 ≤ w₀) (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂)
    {p : ℝ → E → ℝ} (hp : ∀ t ∈ Set.Icc 0 T, ∀ x, 0 ≤ p t x)
    {u₁ u₂ u₃ : ℝ → E → F₀} {g₁ g₂ g₃ : ℝ → E → F₁} {H₁ H₂ H₃ : ℝ → E → Matrix m n α}
    (h₁₂ : ParabolicMixedIntegrable T β p (u₁ - u₂) (g₁ - g₂) (H₁ - H₂))
    (h₂₃ : ParabolicMixedIntegrable T β p (u₂ - u₃) (g₂ - g₃) (H₂ - H₃))
    (h₁₃ : ParabolicMixedIntegrable T β p (u₁ - u₃) (g₁ - g₃) (H₁ - H₃)) :
    parabolicMixedNorm T β w₀ w₁ w₂ p (u₁ - u₃) (g₁ - g₃) (H₁ - H₃) ≤
      parabolicMixedNorm T β w₀ w₁ w₂ p (u₁ - u₂) (g₁ - g₂) (H₁ - H₂) +
        parabolicMixedNorm T β w₀ w₁ w₂ p (u₂ - u₃) (g₂ - g₃) (H₂ - H₃) := by
  have hu : u₁ - u₃ = (u₁ - u₂) + (u₂ - u₃) := by abel
  have hg : g₁ - g₃ = (g₁ - g₂) + (g₂ - g₃) := by abel
  have hH : H₁ - H₃ = (H₁ - H₂) + (H₂ - H₃) := by abel
  rw [hu, hg, hH]
  exact parabolicMixedNorm_add_le hT hw₀ hw₁ hw₂ hp h₁₂ h₂₃ (hu ▸ hg ▸ hH ▸ h₁₃)

/-- Distance symmetry for `parabolicMixedNorm`. -/
public theorem parabolicMixedNorm_sub_comm {E : Type*} [MeasureSpace E]
    {F₀ F₁ : Type*} [SeminormedAddCommGroup F₀] [SeminormedAddCommGroup F₁]
    {m n α : Type*} [Fintype m] [Fintype n] [SeminormedAddCommGroup α]
    (T β w₀ w₁ w₂ : ℝ) (p : ℝ → E → ℝ)
    (u₁ u₂ : ℝ → E → F₀) (g₁ g₂ : ℝ → E → F₁) (H₁ H₂ : ℝ → E → Matrix m n α) :
    parabolicMixedNorm T β w₀ w₁ w₂ p (u₁ - u₂) (g₁ - g₂) (H₁ - H₂) =
      parabolicMixedNorm T β w₀ w₁ w₂ p (u₂ - u₁) (g₂ - g₁) (H₂ - H₁) := by
  rw [← neg_sub u₂ u₁, ← neg_sub g₂ g₁, ← neg_sub H₂ H₁, parabolicMixedNorm_neg]

/-! ### Joint-Hypothesis Sanity Check -/

example :
    let p : ℝ → ℝ → ℝ := fun _ x ↦ Set.indicator (Set.Icc 0 1) (fun _ ↦ (1 : ℝ)) x
    let u : ℝ → ℝ → ℝ := fun _ _ ↦ 1
    let g : ℝ → ℝ → ℝ := fun _ _ ↦ 2
    let H : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ _ ↦ 1
    ParabolicMixedIntegrable 2 (-1) p u g H ∧
      0 < parabolicMixedNorm 2 (-1) 1 2 3 p u g H := by
  intro p u g H
  have hIcc : ∫ x : ℝ, p 0 x = 1 := by
    simp [p, integral_indicator measurableSet_Icc]
  have hp_int : Integrable (fun x : ℝ ↦ p 0 x) := by
    have : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Icc 0 1) volume :=
      integrableOn_const (hs := measure_Icc_lt_top.ne)
    simpa [p] using (integrable_indicator_iff measurableSet_Icc).mpr this
  have hwu : ∀ t : ℝ, weightedL2Sq (p t) (u t) = 1 := fun _ ↦ by
    simp [weightedL2Sq, u, p, integral_indicator measurableSet_Icc]
  have hwg : ∀ t : ℝ, weightedL2Sq (p t) (g t) = 4 := fun _ ↦ by
    have : (fun x : ℝ ↦ ‖g 0 x‖ ^ 2 * p 0 x) = fun x ↦ 4 * p 0 x := by
      ext x; norm_num [g]
    change ∫ x : ℝ, ‖g 0 x‖ ^ 2 * p 0 x = 4
    rw [this, integral_const_mul, hIcc, mul_one]
  have hwH : ∀ t : ℝ, (∫ x : ℝ, matrixFrobSq (H t x) * p t x) = 2 := fun _ ↦ by
    have : (fun x : ℝ ↦ matrixFrobSq (H 0 x) * p 0 x) = fun x ↦ 2 * p 0 x := by
      ext x; simp [H, matrixFrobSq_one]
    change ∫ x : ℝ, matrixFrobSq (H 0 x) * p 0 x = 2
    rw [this, integral_const_mul, hIcc, mul_one]
  have hi_u : ParabolicWeightedL2Integrable 2 (-1) p u :=
    ⟨fun _ _ ↦ by simpa [u, p] using hp_int, by
      simpa [hwu] using (Continuous.intervalIntegrable (by fun_prop) 0 2)⟩
  have hi_g : ParabolicWeightedL2Integrable 2 (-1) p g :=
    ⟨fun _ _ ↦ by
        have hg_fn : (fun x : ℝ ↦ ‖g 0 x‖ ^ 2 * p 0 x) = fun x ↦ 4 * p 0 x := by
          ext x; norm_num [g]
        change Integrable (fun x : ℝ ↦ ‖g 0 x‖ ^ 2 * p 0 x)
        rw [hg_fn]
        exact hp_int.const_mul 4,
      by simpa [hwg] using (Continuous.intervalIntegrable (by fun_prop) 0 2)⟩
  have hi_H : ParabolicWeightedMatrixL2Integrable 2 (-1) p H :=
    ⟨fun _ _ ↦ by simpa [H, p, matrixFrobSq_one] using hp_int.const_mul 2, by
      simpa [hwH] using (Continuous.intervalIntegrable (by fun_prop) 0 2)⟩
  refine ⟨⟨hi_u, hi_g, hi_H⟩, Real.sqrt_pos.mpr ?_⟩
  have hpos : 0 < ∫ t in (0 : ℝ)..2, Real.exp (-1 * t) :=
    intervalIntegral.integral_pos (by norm_num) (Continuous.continuousOn (by fun_prop))
      (fun _ _ ↦ (Real.exp_pos _).le) ⟨0, Set.mem_Icc.mpr ⟨le_rfl, by norm_num⟩,
        by simp⟩
  have hu_eq : parabolicWeightedL2Sq 2 (-1) p u = ∫ t in (0 : ℝ)..2, Real.exp (-1 * t) := by
    simp [parabolicWeightedL2Sq, hwu]
  have hg_eq : parabolicWeightedL2Sq 2 (-1) p g =
      4 * ∫ t in (0 : ℝ)..2, Real.exp (-1 * t) := by
    simp [parabolicWeightedL2Sq, hwg, mul_comm]
  have hH_eq : parabolicWeightedMatrixL2Sq 2 (-1) p H =
      2 * ∫ t in (0 : ℝ)..2, Real.exp (-1 * t) := by
    simp [parabolicWeightedMatrixL2Sq, hwH, mul_comm]
  rw [parabolicMixedSq, hu_eq, hg_eq, hH_eq]
  linarith

end PaperLib.Analysis.Sobolev
