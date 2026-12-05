module

public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Algebra.RingQuot
public import Mathlib.FieldTheory.RatFunc.AsPolynomial

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.Algebra.RingQuot

/-!
# Quantum Toroidal Algebra $U_{q_1, q_2, q_3}(\ddot{\mathfrak{gl}}_1)$

This module formalizes the structure functions, cleared Drinfeld mode presentation, universal
lifting property, and basic central/degree-one commutator relations of the quantum toroidal algebra
$U_{q_1, q_2, q_3}(\ddot{\mathfrak{gl}}_1)$ over a commutative ring $R$ with invertible parameters
$q_1, q_2, q_3 \in R^\times$ satisfying $q_1 q_2 q_3 = 1$. Its internal $\mathbb{Z}^2$-grading is
constructed in `PaperLib.Algebra.QuantumGroup.QuantumToroidalGrading`.

## Main declarations

- `QuantumToroidalGl1.elemSymOne`, `QuantumToroidalGl1.elemSymTwo`,
  `QuantumToroidalGl1.structPolyNum`, `QuantumToroidalGl1.structPolyDen`,
  `QuantumToroidalGl1.structFactorPos`, `QuantumToroidalGl1.structFactorNeg`,
  `QuantumToroidalGl1.polyCoeffPos`, `QuantumToroidalGl1.polyCoeffNeg`,
  `QuantumToroidalGl1.structRatFunc`, `QuantumToroidalGl1.structFunEval`,
  `QuantumToroidalGl1.kappa`, `QuantumToroidalGl1.kappaZ`: structure functions and parameter
  identities.
- `QuantumToroidalGl1.Gen`, `QuantumToroidalGl1.zPowPair`, `QuantumToroidalGl1.modeExt`,
  `QuantumToroidalGl1.serreSum`, `QuantumToroidalGl1.eFBracketVal`,
  `QuantumToroidalGl1.IsRealization`, `QuantumToroidalGl1.Rel`,
  `QuantumToroidalGl1.ToroidalAlgebra`: Drinfeld mode presentation and universal quotient.
- `QuantumToroidalGl1.mkAlgHom`, `QuantumToroidalGl1.eGen`, `QuantumToroidalGl1.fGen`,
  `QuantumToroidalGl1.kPosGen`, `QuantumToroidalGl1.kNegGen`, `QuantumToroidalGl1.cGen`,
  `QuantumToroidalGl1.cInvGen`, `QuantumToroidalGl1.cZPow`,
  `QuantumToroidalGl1.isRealization_generators`, `QuantumToroidalGl1.lift`,
  `QuantumToroidalGl1.algHom_ext`, `QuantumToroidalGl1.lift_unique`,
  `QuantumToroidalGl1.cGen_mem_center`, `QuantumToroidalGl1.kPlusGen_mem_center`: generators,
  universal property, centrality, and degree-one commutators.
-/

public section

namespace QuantumToroidalGl1

universe u

/-! ### 1. Structure Functions and Parameter Algebra -/

section StructureFunctions

variable {R : Type*} [CommRing R]

/-- First elementary symmetric polynomial $e_1 = q_1 + q_2 + q_3 \in R$. -/
def elemSymOne (q₁ q₂ q₃ : Rˣ) : R := (q₁ : R) + (q₂ : R) + (q₃ : R)

/-- Definitional equality for `QuantumToroidalGl1.elemSymOne`. -/
lemma elemSymOne_def (q₁ q₂ q₃ : Rˣ) :
    elemSymOne q₁ q₂ q₃ = (q₁ : R) + (q₂ : R) + (q₃ : R) := by rfl

/-- Second elementary symmetric polynomial $e_2 = q_1^{-1} + q_2^{-1} + q_3^{-1} \in R$. -/
def elemSymTwo (q₁ q₂ q₃ : Rˣ) : R :=
  ((q₁⁻¹ : Rˣ) : R) + ((q₂⁻¹ : Rˣ) : R) + ((q₃⁻¹ : Rˣ) : R)

/-- Definitional equality for `QuantumToroidalGl1.elemSymTwo`. -/
lemma elemSymTwo_def (q₁ q₂ q₃ : Rˣ) :
    elemSymTwo q₁ q₂ q₃ = ((q₁⁻¹ : Rˣ) : R) + ((q₂⁻¹ : Rˣ) : R) + ((q₃⁻¹ : Rˣ) : R) := by rfl

/-- When $q_1 q_2 q_3 = 1$, $e_2 = q_1 q_2 + q_1 q_3 + q_2 q_3$. -/
theorem elemSymTwo_eq_pair_sum {q₁ q₂ q₃ : Rˣ} (hq : q₁ * q₂ * q₃ = 1) :
    elemSymTwo q₁ q₂ q₃ =
      (q₁ : R) * (q₂ : R) + (q₁ : R) * (q₃ : R) + (q₂ : R) * (q₃ : R) := by
  have h1 : q₁⁻¹ = q₂ * q₃ := inv_eq_of_mul_eq_one_right <| by
    calc q₁ * (q₂ * q₃) = q₁ * q₂ * q₃ := (mul_assoc _ _ _).symm
      _ = 1 := hq
  have h2 : q₂⁻¹ = q₁ * q₃ := inv_eq_of_mul_eq_one_right <| by
    calc q₂ * (q₁ * q₃) = q₁ * q₂ * q₃ := by ac_rfl
      _ = 1 := hq
  have h3 : q₃⁻¹ = q₁ * q₂ := inv_eq_of_mul_eq_one_right <| by
    calc q₃ * (q₁ * q₂) = q₁ * q₂ * q₃ := by ac_rfl
      _ = 1 := hq
  rw [elemSymTwo_def, h1, h2, h3]
  simp only [Units.val_mul]
  ring

/-- Cleared numerator structure polynomial $\prod_{c=1}^3 (X - q_c) \in R[X]$. -/
noncomputable def structPolyNum (q₁ q₂ q₃ : Rˣ) : Polynomial R :=
  (Polynomial.X - Polynomial.C (q₁ : R)) * (Polynomial.X - Polynomial.C (q₂ : R)) *
    (Polynomial.X - Polynomial.C (q₃ : R))

/-- Definitional equality for `QuantumToroidalGl1.structPolyNum`. -/
lemma structPolyNum_def (q₁ q₂ q₃ : Rˣ) :
    structPolyNum q₁ q₂ q₃ =
      (Polynomial.X - Polynomial.C (q₁ : R)) * (Polynomial.X - Polynomial.C (q₂ : R)) *
        (Polynomial.X - Polynomial.C (q₃ : R)) := by rfl

/-- Cleared denominator structure polynomial $\prod_{c=1}^3 (X - q_c^{-1}) \in R[X]$. -/
noncomputable def structPolyDen (q₁ q₂ q₃ : Rˣ) : Polynomial R :=
  (Polynomial.X - Polynomial.C ((q₁⁻¹ : Rˣ) : R)) *
    (Polynomial.X - Polynomial.C ((q₂⁻¹ : Rˣ) : R)) *
    (Polynomial.X - Polynomial.C ((q₃⁻¹ : Rˣ) : R))

/-- Definitional equality for `QuantumToroidalGl1.structPolyDen`. -/
lemma structPolyDen_def (q₁ q₂ q₃ : Rˣ) :
    structPolyDen q₁ q₂ q₃ =
      (Polynomial.X - Polynomial.C ((q₁⁻¹ : Rˣ) : R)) *
        (Polynomial.X - Polynomial.C ((q₂⁻¹ : Rˣ) : R)) *
        (Polynomial.X - Polynomial.C ((q₃⁻¹ : Rˣ) : R)) := by rfl

/-- Cubic expansion $X^3 - e_1 X^2 + e_2 X - 1$ of `structPolyNum` when $q_1 q_2 q_3 = 1$. -/
theorem structPolyNum_eq_expand {q₁ q₂ q₃ : Rˣ} (hq : q₁ * q₂ * q₃ = 1) :
    structPolyNum q₁ q₂ q₃ =
      Polynomial.X ^ 3 - Polynomial.C (elemSymOne q₁ q₂ q₃) * Polynomial.X ^ 2 +
        Polynomial.C (elemSymTwo q₁ q₂ q₃) * Polynomial.X - 1 := by
  have hprod : (q₁ : R) * (q₂ : R) * (q₃ : R) = 1 := by
    simpa [Units.val_mul] using congrArg Units.val hq
  have hC : Polynomial.C (q₁ : R) * Polynomial.C (q₂ : R) * Polynomial.C (q₃ : R) = 1 := by
    rw [← map_mul, ← map_mul, hprod, map_one]
  rw [structPolyNum_def, elemSymOne_def, elemSymTwo_eq_pair_sum hq]
  simp only [map_add, map_mul]
  linear_combination -(1 : Polynomial R) * hC

/-- Cubic expansion $X^3 - e_2 X^2 + e_1 X - 1$ of `structPolyDen` when $q_1 q_2 q_3 = 1$. -/
theorem structPolyDen_eq_expand {q₁ q₂ q₃ : Rˣ} (hq : q₁ * q₂ * q₃ = 1) :
    structPolyDen q₁ q₂ q₃ =
      Polynomial.X ^ 3 - Polynomial.C (elemSymTwo q₁ q₂ q₃) * Polynomial.X ^ 2 +
        Polynomial.C (elemSymOne q₁ q₂ q₃) * Polynomial.X - 1 := by
  have hinv : q₁⁻¹ * q₂⁻¹ * q₃⁻¹ = 1 := by
    calc q₁⁻¹ * q₂⁻¹ * q₃⁻¹ = (q₃ * (q₂ * q₁))⁻¹ := by simp [mul_inv_rev, mul_assoc]
      _ = (q₁ * q₂ * q₃)⁻¹ := by congr 1; ac_rfl
      _ = 1 := by rw [hq, inv_one]
  rw [structPolyDen_def, ← structPolyNum_def, structPolyNum_eq_expand hinv, elemSymOne_def,
    elemSymTwo_def, elemSymOne_def, elemSymTwo_def]
  simp only [inv_inv]

/-- Two-variable cleared numerator polynomial $P(w, z) = \prod_{c=1}^3 (w - q_c z)$. -/
def structFactorPos (q₁ q₂ q₃ : Rˣ) (w z : R) : R :=
  (w - (q₁ : R) * z) * (w - (q₂ : R) * z) * (w - (q₃ : R) * z)

/-- Evaluation of `QuantumToroidalGl1.structFactorPos`. -/
@[simp] lemma structFactorPos_apply (q₁ q₂ q₃ : Rˣ) (w z : R) :
    structFactorPos q₁ q₂ q₃ w z =
      (w - (q₁ : R) * z) * (w - (q₂ : R) * z) * (w - (q₃ : R) * z) := by rfl

/-- Two-variable cleared denominator polynomial $Q(w, z) = \prod_{c=1}^3 (w - q_c^{-1} z)$. -/
def structFactorNeg (q₁ q₂ q₃ : Rˣ) (w z : R) : R :=
  (w - ((q₁⁻¹ : Rˣ) : R) * z) * (w - ((q₂⁻¹ : Rˣ) : R) * z) *
    (w - ((q₃⁻¹ : Rˣ) : R) * z)

/-- Evaluation of `QuantumToroidalGl1.structFactorNeg`. -/
@[simp] lemma structFactorNeg_apply (q₁ q₂ q₃ : Rˣ) (w z : R) :
    structFactorNeg q₁ q₂ q₃ w z =
      (w - ((q₁⁻¹ : Rˣ) : R) * z) * (w - ((q₂⁻¹ : Rˣ) : R) * z) *
        (w - ((q₃⁻¹ : Rˣ) : R) * z) := by rfl

/-- Antisymmetric reflection $P(z, w) = -Q(w, z)$ when $q_1 q_2 q_3 = 1$. -/
theorem structFactorPos_antisymm {q₁ q₂ q₃ : Rˣ} (hq : q₁ * q₂ * q₃ = 1) (z w : R) :
    structFactorPos q₁ q₂ q₃ z w = -structFactorNeg q₁ q₂ q₃ w z := by
  have h1 : (q₁ : R) * ((q₁⁻¹ : Rˣ) : R) = 1 := Units.mul_inv q₁
  have h2 : (q₂ : R) * ((q₂⁻¹ : Rˣ) : R) = 1 := Units.mul_inv q₂
  have h3 : (q₃ : R) * ((q₃⁻¹ : Rˣ) : R) = 1 := Units.mul_inv q₃
  have hprod : (q₁ : R) * (q₂ : R) * (q₃ : R) = 1 := by
    simpa [Units.val_mul] using congrArg Units.val hq
  rw [structFactorPos_apply, structFactorNeg_apply]
  have e1 : z - (q₁ : R) * w = -(q₁ : R) * (w - ((q₁⁻¹ : Rˣ) : R) * z) := by
    linear_combination -z * h1
  have e2 : z - (q₂ : R) * w = -(q₂ : R) * (w - ((q₂⁻¹ : Rˣ) : R) * z) := by
    linear_combination -z * h2
  have e3 : z - (q₃ : R) * w = -(q₃ : R) * (w - ((q₃⁻¹ : Rˣ) : R) * z) := by
    linear_combination -z * h3
  rw [e1, e2, e3]
  linear_combination -((w - ((q₁⁻¹ : Rˣ) : R) * z) * (w - ((q₂⁻¹ : Rˣ) : R) * z) *
    (w - ((q₃⁻¹ : Rˣ) : R) * z)) * hprod

/-- Expansion $P(w, z) = w^3 - e_1 w^2 z + e_2 w z^2 - z^3$ when $q_1 q_2 q_3 = 1$. -/
theorem structFactorPos_eq_expand {q₁ q₂ q₃ : Rˣ} (hq : q₁ * q₂ * q₃ = 1) (w z : R) :
    structFactorPos q₁ q₂ q₃ w z =
      w ^ 3 - elemSymOne q₁ q₂ q₃ * w ^ 2 * z + elemSymTwo q₁ q₂ q₃ * w * z ^ 2 - z ^ 3 := by
  have hprod : (q₁ : R) * (q₂ : R) * (q₃ : R) = 1 := by
    simpa [Units.val_mul] using congrArg Units.val hq
  rw [structFactorPos_apply, elemSymOne_def, elemSymTwo_eq_pair_sum hq]
  linear_combination -(z ^ 3) * hprod

/-- Expansion $Q(w, z) = w^3 - e_2 w^2 z + e_1 w z^2 - z^3$ when $q_1 q_2 q_3 = 1$. -/
theorem structFactorNeg_eq_expand {q₁ q₂ q₃ : Rˣ} (hq : q₁ * q₂ * q₃ = 1) (w z : R) :
    structFactorNeg q₁ q₂ q₃ w z =
      w ^ 3 - elemSymTwo q₁ q₂ q₃ * w ^ 2 * z + elemSymOne q₁ q₂ q₃ * w * z ^ 2 - z ^ 3 := by
  have hinv : q₁⁻¹ * q₂⁻¹ * q₃⁻¹ = 1 := by
    calc q₁⁻¹ * q₂⁻¹ * q₃⁻¹ = (q₃ * (q₂ * q₁))⁻¹ := by simp [mul_inv_rev, mul_assoc]
      _ = (q₁ * q₂ * q₃)⁻¹ := by congr 1; ac_rfl
      _ = 1 := by rw [hq, inv_one]
  simpa [structFactorNeg_apply, elemSymOne_def, elemSymTwo_def] using
    structFactorPos_eq_expand hinv w z

/-- Monomial coefficients $c_+(a)$ of
$P(z, w) = z^3 - e_1 z^2 w + e_2 z w^2 - w^3 = \sum_{a=0}^3 c_+(a) z^a w^{3-a}$. -/
def polyCoeffPos (q₁ q₂ q₃ : Rˣ) : Fin 4 → R
  | 0 => -1
  | 1 => elemSymTwo q₁ q₂ q₃
  | 2 => -elemSymOne q₁ q₂ q₃
  | 3 => 1

@[simp] lemma polyCoeffPos_zero (q₁ q₂ q₃ : Rˣ) : polyCoeffPos q₁ q₂ q₃ 0 = -1 := by rfl

@[simp] lemma polyCoeffPos_one (q₁ q₂ q₃ : Rˣ) :
    polyCoeffPos q₁ q₂ q₃ 1 = elemSymTwo q₁ q₂ q₃ := by rfl

@[simp] lemma polyCoeffPos_two (q₁ q₂ q₃ : Rˣ) :
    polyCoeffPos q₁ q₂ q₃ 2 = -elemSymOne q₁ q₂ q₃ := by rfl

@[simp] lemma polyCoeffPos_three (q₁ q₂ q₃ : Rˣ) : polyCoeffPos q₁ q₂ q₃ 3 = 1 := by rfl

/-- Monomial coefficients $c_-(a)$ of
$Q(z, w) = z^3 - e_2 z^2 w + e_1 z w^2 - w^3 = \sum_{a=0}^3 c_-(a) z^a w^{3-a}$. -/
def polyCoeffNeg (q₁ q₂ q₃ : Rˣ) : Fin 4 → R
  | 0 => -1
  | 1 => elemSymOne q₁ q₂ q₃
  | 2 => -elemSymTwo q₁ q₂ q₃
  | 3 => 1

@[simp] lemma polyCoeffNeg_zero (q₁ q₂ q₃ : Rˣ) : polyCoeffNeg q₁ q₂ q₃ 0 = -1 := by rfl

@[simp] lemma polyCoeffNeg_one (q₁ q₂ q₃ : Rˣ) :
    polyCoeffNeg q₁ q₂ q₃ 1 = elemSymOne q₁ q₂ q₃ := by rfl

@[simp] lemma polyCoeffNeg_two (q₁ q₂ q₃ : Rˣ) :
    polyCoeffNeg q₁ q₂ q₃ 2 = -elemSymTwo q₁ q₂ q₃ := by rfl

@[simp] lemma polyCoeffNeg_three (q₁ q₂ q₃ : Rˣ) : polyCoeffNeg q₁ q₂ q₃ 3 = 1 := by rfl

/-- Expanding $\sum_{a=0}^3 c_+(a) z^a w^{3-a}$ recovers `structFactorPos q₁ q₂ q₃ z w`. -/
theorem sum_polyCoeffPos_eq_structFactorPos {q₁ q₂ q₃ : Rˣ} (hq : q₁ * q₂ * q₃ = 1) (z w : R) :
    ∑ a : Fin 4, polyCoeffPos q₁ q₂ q₃ a * z ^ (a : ℕ) * w ^ (3 - (a : ℕ)) =
      structFactorPos q₁ q₂ q₃ z w := by
  rw [Fin.sum_univ_four, structFactorPos_eq_expand hq]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue, polyCoeffPos_zero,
    polyCoeffPos_one, polyCoeffPos_two, polyCoeffPos_three]
  norm_num
  ring

/-- Expanding $\sum_{a=0}^3 c_-(a) z^a w^{3-a}$ recovers `structFactorNeg q₁ q₂ q₃ z w`. -/
theorem sum_polyCoeffNeg_eq_structFactorNeg {q₁ q₂ q₃ : Rˣ} (hq : q₁ * q₂ * q₃ = 1) (z w : R) :
    ∑ a : Fin 4, polyCoeffNeg q₁ q₂ q₃ a * z ^ (a : ℕ) * w ^ (3 - (a : ℕ)) =
      structFactorNeg q₁ q₂ q₃ z w := by
  rw [Fin.sum_univ_four, structFactorNeg_eq_expand hq]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue, polyCoeffNeg_zero,
    polyCoeffNeg_one, polyCoeffNeg_two, polyCoeffNeg_three]
  norm_num
  ring

/-- Vanishing of $\sum_{a=0}^3 c_+(a) q_1^a$ when $q_1 q_2 q_3 = 1$. -/
theorem sum_polyCoeffPos_mul_pow_q₁ {q₁ q₂ q₃ : Rˣ} (hq : q₁ * q₂ * q₃ = 1) :
    ∑ a : Fin 4, polyCoeffPos q₁ q₂ q₃ a * (q₁ : R) ^ (a : ℕ) = 0 := by
  have h := sum_polyCoeffPos_eq_structFactorPos hq (q₁ : R) 1
  simp only [one_pow, mul_one, structFactorPos_apply, sub_self, zero_mul] at h
  exact h

/-- Vanishing of $\sum_{a=0}^3 c_-(a) q_1^{-a}$ when $q_1 q_2 q_3 = 1$. -/
theorem sum_polyCoeffNeg_mul_pow_q₁_inv {q₁ q₂ q₃ : Rˣ} (hq : q₁ * q₂ * q₃ = 1) :
    ∑ a : Fin 4, polyCoeffNeg q₁ q₂ q₃ a * ((q₁⁻¹ : Rˣ) : R) ^ (a : ℕ) = 0 := by
  have h := sum_polyCoeffNeg_eq_structFactorNeg hq ((q₁⁻¹ : Rˣ) : R) 1
  simp only [one_pow, mul_one, structFactorNeg_apply, sub_self, zero_mul] at h
  exact h

/-- Rational structure function $g(X) = \frac{\prod_{c=1}^3 (1 - q_c X)}{\prod_{c=1}^3
(1 - q_c^{-1} X)}$ in `RatFunc K`. -/
noncomputable def structRatFunc {K : Type*} [Field K] (q₁ q₂ q₃ : Kˣ) : RatFunc K :=
  (algebraMap (Polynomial K) (RatFunc K)
    ((1 - Polynomial.C (q₁ : K) * Polynomial.X) *
      (1 - Polynomial.C (q₂ : K) * Polynomial.X) *
      (1 - Polynomial.C (q₃ : K) * Polynomial.X))) /
  (algebraMap (Polynomial K) (RatFunc K)
    ((1 - Polynomial.C ((q₁⁻¹ : Kˣ) : K) * Polynomial.X) *
      (1 - Polynomial.C ((q₂⁻¹ : Kˣ) : K) * Polynomial.X) *
      (1 - Polynomial.C ((q₃⁻¹ : Kˣ) : K) * Polynomial.X)))

/-- Definitional equality for `QuantumToroidalGl1.structRatFunc`. -/
lemma structRatFunc_def {K : Type*} [Field K] (q₁ q₂ q₃ : Kˣ) :
    structRatFunc q₁ q₂ q₃ =
      (algebraMap (Polynomial K) (RatFunc K)
        ((1 - Polynomial.C (q₁ : K) * Polynomial.X) *
          (1 - Polynomial.C (q₂ : K) * Polynomial.X) *
          (1 - Polynomial.C (q₃ : K) * Polynomial.X))) /
      (algebraMap (Polynomial K) (RatFunc K)
        ((1 - Polynomial.C ((q₁⁻¹ : Kˣ) : K) * Polynomial.X) *
          (1 - Polynomial.C ((q₂⁻¹ : Kˣ) : K) * Polynomial.X) *
          (1 - Polynomial.C ((q₃⁻¹ : Kˣ) : K) * Polynomial.X))) := by rfl

/-- Pointwise evaluation $g(z) = \frac{\prod_{c=1}^3 (1 - q_c z)}{\prod_{c=1}^3
(1 - q_c^{-1} z)}$ in a field $K$. -/
def structFunEval {K : Type*} [Field K] (q₁ q₂ q₃ : Kˣ) (z : K) : K :=
  ((1 - (q₁ : K) * z) * (1 - (q₂ : K) * z) * (1 - (q₃ : K) * z)) /
    ((1 - ((q₁⁻¹ : Kˣ) : K) * z) * (1 - ((q₂⁻¹ : Kˣ) : K) * z) *
      (1 - ((q₃⁻¹ : Kˣ) : K) * z))

/-- Pointwise evaluation lemma for `QuantumToroidalGl1.structFunEval`. -/
@[simp] lemma structFunEval_apply {K : Type*} [Field K] (q₁ q₂ q₃ : Kˣ) (z : K) :
    structFunEval q₁ q₂ q₃ z =
      ((1 - (q₁ : K) * z) * (1 - (q₂ : K) * z) * (1 - (q₃ : K) * z)) /
        ((1 - ((q₁⁻¹ : Kˣ) : K) * z) * (1 - ((q₂⁻¹ : Kˣ) : K) * z) *
          (1 - ((q₃⁻¹ : Kˣ) : K) * z)) := by rfl

/-- Reflection symmetry $g(z) g(z^{-1}) = 1$ away from $z = 0$ and the poles of $g(z)$ and
$g(z^{-1})$ when $q_1 q_2 q_3 = 1$. -/
theorem structFunEval_mul_inv {K : Type*} [Field K] {q₁ q₂ q₃ : Kˣ} (hq : q₁ * q₂ * q₃ = 1)
    {z : K} (hz : z ≠ 0)
    (hnum : (1 - (q₁ : K) * z) * (1 - (q₂ : K) * z) * (1 - (q₃ : K) * z) ≠ 0)
    (hden : (1 - ((q₁⁻¹ : Kˣ) : K) * z) * (1 - ((q₂⁻¹ : Kˣ) : K) * z) *
      (1 - ((q₃⁻¹ : Kˣ) : K) * z) ≠ 0) :
    structFunEval q₁ q₂ q₃ z * structFunEval q₁ q₂ q₃ z⁻¹ = 1 := by
  have lin (q : Kˣ) : 1 - (q : K) * z⁻¹ = -(q : K) * z⁻¹ * (1 - ((q⁻¹ : Kˣ) : K) * z) := by
    rw [Units.val_inv_eq_inv_val]; field_simp [hz, Units.ne_zero q]; ring
  have linv (q : Kˣ) : 1 - ((q⁻¹ : Kˣ) : K) * z⁻¹ = -((q⁻¹ : Kˣ) : K) * z⁻¹ * (1 - (q : K) * z) :=
    by rw [Units.val_inv_eq_inv_val]; field_simp [hz, Units.ne_zero q]; ring
  have hprod : (q₁ : K) * (q₂ : K) * (q₃ : K) = 1 := by
    simpa [Units.val_mul] using congrArg Units.val hq
  have hprodInv : ((q₁⁻¹ : Kˣ) : K) * ((q₂⁻¹ : Kˣ) : K) * ((q₃⁻¹ : Kˣ) : K) = 1 := by
    have hinv : q₁⁻¹ * q₂⁻¹ * q₃⁻¹ = 1 := by
      calc q₁⁻¹ * q₂⁻¹ * q₃⁻¹ = (q₃ * (q₂ * q₁))⁻¹ := by simp [mul_inv_rev, mul_assoc]
        _ = (q₁ * q₂ * q₃)⁻¹ := by congr 1; ac_rfl
        _ = 1 := by rw [hq, inv_one]
    simpa [Units.val_mul] using congrArg Units.val hinv
  rw [structFunEval_apply, structFunEval_apply, lin q₁, lin q₂, lin q₃, linv q₁, linv q₂, linv q₃]
  have hnum_inv : (-(q₁ : K) * z⁻¹ * (1 - ((q₁⁻¹ : Kˣ) : K) * z)) *
      (-(q₂ : K) * z⁻¹ * (1 - ((q₂⁻¹ : Kˣ) : K) * z)) *
      (-(q₃ : K) * z⁻¹ * (1 - ((q₃⁻¹ : Kˣ) : K) * z)) =
      -(z⁻¹ ^ 3) * ((1 - ((q₁⁻¹ : Kˣ) : K) * z) * (1 - ((q₂⁻¹ : Kˣ) : K) * z) *
        (1 - ((q₃⁻¹ : Kˣ) : K) * z)) := by
    linear_combination -(z⁻¹ ^ 3) * ((1 - ((q₁⁻¹ : Kˣ) : K) * z) *
      (1 - ((q₂⁻¹ : Kˣ) : K) * z) * (1 - ((q₃⁻¹ : Kˣ) : K) * z)) * hprod
  have hden_inv : (-((q₁⁻¹ : Kˣ) : K) * z⁻¹ * (1 - (q₁ : K) * z)) *
      (-((q₂⁻¹ : Kˣ) : K) * z⁻¹ * (1 - (q₂ : K) * z)) *
      (-((q₃⁻¹ : Kˣ) : K) * z⁻¹ * (1 - (q₃ : K) * z)) =
      -(z⁻¹ ^ 3) * ((1 - (q₁ : K) * z) * (1 - (q₂ : K) * z) * (1 - (q₃ : K) * z)) := by
    linear_combination -(z⁻¹ ^ 3) * ((1 - (q₁ : K) * z) * (1 - (q₂ : K) * z) *
      (1 - (q₃ : K) * z)) * hprodInv
  rw [hnum_inv, hden_inv, div_mul_div_comm]
  have hz3 : -(z⁻¹ ^ 3) ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 3 (inv_ne_zero hz))
  rw [show ((1 - (q₁ : K) * z) * (1 - (q₂ : K) * z) * (1 - (q₃ : K) * z)) *
        (-(z⁻¹ ^ 3) * ((1 - ((q₁⁻¹ : Kˣ) : K) * z) * (1 - ((q₂⁻¹ : Kˣ) : K) * z) *
          (1 - ((q₃⁻¹ : Kˣ) : K) * z))) =
      ((1 - ((q₁⁻¹ : Kˣ) : K) * z) * (1 - ((q₂⁻¹ : Kˣ) : K) * z) *
          (1 - ((q₃⁻¹ : Kˣ) : K) * z)) *
        (-(z⁻¹ ^ 3) * ((1 - (q₁ : K) * z) * (1 - (q₂ : K) * z) * (1 - (q₃ : K) * z))) by ring]
  exact div_self (mul_ne_zero hden (mul_ne_zero hz3 hnum))

/-- Mode scalar $\kappa_r = \sum_{c=1}^3 (q_c^r - q_c^{-r}) \in R$ for $r \in \mathbb{N}$.
When $q_1 q_2 q_3 = 1$, this equals $-\prod_{c=1}^3 (1 - q_c^r)$. -/
def kappa (q₁ q₂ q₃ : Rˣ) (r : ℕ) : R :=
  ((q₁ : R) ^ r - ((q₁⁻¹ : Rˣ) : R) ^ r) + ((q₂ : R) ^ r - ((q₂⁻¹ : Rˣ) : R) ^ r) +
    ((q₃ : R) ^ r - ((q₃⁻¹ : Rˣ) : R) ^ r)

/-- Definitional equality for `QuantumToroidalGl1.kappa`. -/
lemma kappa_def (q₁ q₂ q₃ : Rˣ) (r : ℕ) :
    kappa q₁ q₂ q₃ r =
      ((q₁ : R) ^ r - ((q₁⁻¹ : Rˣ) : R) ^ r) + ((q₂ : R) ^ r - ((q₂⁻¹ : Rˣ) : R) ^ r) +
        ((q₃ : R) ^ r - ((q₃⁻¹ : Rˣ) : R) ^ r) := by rfl

/-- Signed mode scalar $\kappa_k = \sum_{c=1}^3 (q_c^k - q_c^{-k}) \in R$ for $k \in \mathbb{Z}$.
-/
def kappaZ (q₁ q₂ q₃ : Rˣ) (k : ℤ) : R :=
  (((q₁ ^ k : Rˣ) : R) - ((q₁ ^ (-k) : Rˣ) : R)) +
    (((q₂ ^ k : Rˣ) : R) - ((q₂ ^ (-k) : Rˣ) : R)) +
    (((q₃ ^ k : Rˣ) : R) - ((q₃ ^ (-k) : Rˣ) : R))

/-- Definitional equality for `QuantumToroidalGl1.kappaZ`. -/
lemma kappaZ_def (q₁ q₂ q₃ : Rˣ) (k : ℤ) :
    kappaZ q₁ q₂ q₃ k =
      (((q₁ ^ k : Rˣ) : R) - ((q₁ ^ (-k) : Rˣ) : R)) +
        (((q₂ ^ k : Rˣ) : R) - ((q₂ ^ (-k) : Rˣ) : R)) +
        (((q₃ ^ k : Rˣ) : R) - ((q₃ ^ (-k) : Rˣ) : R)) := by rfl

/-- At $r = 0$, $\kappa_0 = 0$. -/
@[simp] lemma kappa_zero (q₁ q₂ q₃ : Rˣ) : kappa q₁ q₂ q₃ 0 = 0 := by simp [kappa_def]

/-- At $r = 1$, $\kappa_1 = e_1 - e_2$. -/
lemma kappa_one (q₁ q₂ q₃ : Rˣ) :
    kappa q₁ q₂ q₃ 1 = elemSymOne q₁ q₂ q₃ - elemSymTwo q₁ q₂ q₃ := by
  rw [kappa_def, elemSymOne_def, elemSymTwo_def]; simp only [pow_one]; ring

/-- At $k = 0$, $\kappa_0 = 0$. -/
@[simp] lemma kappaZ_zero (q₁ q₂ q₃ : Rˣ) : kappaZ q₁ q₂ q₃ 0 = 0 := by simp [kappaZ_def]

/-- Antisymmetry $\kappa_{-k} = -\kappa_k$ for all $k \in \mathbb{Z}$. -/
@[simp] lemma kappaZ_neg (q₁ q₂ q₃ : Rˣ) (k : ℤ) :
    kappaZ q₁ q₂ q₃ (-k) = -kappaZ q₁ q₂ q₃ k := by
  simp only [kappaZ_def, neg_neg]; ring

/-- Restriction of `kappaZ` to natural exponents. -/
@[simp] lemma kappaZ_natCast (q₁ q₂ q₃ : Rˣ) (r : ℕ) :
    kappaZ q₁ q₂ q₃ (r : ℤ) = kappa q₁ q₂ q₃ r := by
  simp [kappaZ_def, kappa_def, zpow_neg, Units.val_pow_eq_pow_val]

private lemma inv_pow_of_prod (a b c : Rˣ) (h : a * b * c = 1) (r : ℕ) :
    ((a⁻¹ : Rˣ) : R) ^ r = (b : R) ^ r * (c : R) ^ r := by
  have hr : (a ^ r)⁻¹ = b ^ r * c ^ r := inv_eq_of_mul_eq_one_right (by
    calc a ^ r * (b ^ r * c ^ r) = (a * b * c) ^ r := by simp [mul_pow, mul_assoc]
      _ = 1 := by rw [h, one_pow])
  simpa [Units.val_pow_eq_pow_val] using congrArg Units.val hr

/-- When $q_1 q_2 q_3 = 1$, $\kappa_r = -(1 - q_1^r)(1 - q_2^r)(1 - q_3^r)$. -/
theorem kappa_eq_neg_prod_one_sub {q₁ q₂ q₃ : Rˣ} (hq : q₁ * q₂ * q₃ = 1) (r : ℕ) :
    kappa q₁ q₂ q₃ r = -((1 - (q₁ : R) ^ r) * (1 - (q₂ : R) ^ r) * (1 - (q₃ : R) ^ r)) := by
  have hprod : (q₁ : R) ^ r * (q₂ : R) ^ r * (q₃ : R) ^ r = 1 := by
    simpa [Units.val_pow_eq_pow_val, Units.val_mul, mul_pow] using
      congrArg Units.val (congrArg (· ^ r) hq)
  rw [kappa_def, inv_pow_of_prod q₁ q₂ q₃ hq r,
    inv_pow_of_prod q₂ q₁ q₃ (by rw [← hq]; ac_rfl) r,
    inv_pow_of_prod q₃ q₁ q₂ (by rw [← hq]; ac_rfl) r]
  linear_combination -hprod

/-- When $q_1 q_2 q_3 = 1$, $\kappa_k = -(1 - q_1^k)(1 - q_2^k)(1 - q_3^k)$ for all
$k \in \mathbb{Z}$. -/
theorem kappaZ_eq_neg_prod_one_sub {q₁ q₂ q₃ : Rˣ} (hq : q₁ * q₂ * q₃ = 1) (k : ℤ) :
    kappaZ q₁ q₂ q₃ k =
      -((1 - ((q₁ ^ k : Rˣ) : R)) * (1 - ((q₂ ^ k : Rˣ) : R)) *
        (1 - ((q₃ ^ k : Rˣ) : R))) := by
  have hqk : q₁ ^ k * q₂ ^ k * q₃ ^ k = 1 := by rw [← mul_zpow, ← mul_zpow, hq, one_zpow]
  simpa [kappa_def, kappaZ_def, zpow_neg] using kappa_eq_neg_prod_one_sub hqk 1

/-- Quantum-integer product identity $\prod_{c=1}^3 (u_c^r - u_c^{-r}) = \kappa_r$ for
square-root units $u_c^2 = q_c$ with $u_1 u_2 u_3 = 1$. -/
theorem prod_sqrt_sub_inv_eq_kappa {u₁ u₂ u₃ q₁ q₂ q₃ : Rˣ}
    (hu : u₁ * u₂ * u₃ = 1) (hu1 : u₁ ^ 2 = q₁) (hu2 : u₂ ^ 2 = q₂) (hu3 : u₃ ^ 2 = q₃)
    (r : ℕ) :
    (((u₁ : R) ^ r - ((u₁⁻¹ : Rˣ) : R) ^ r) * ((u₂ : R) ^ r - ((u₂⁻¹ : Rˣ) : R) ^ r) *
      ((u₃ : R) ^ r - ((u₃⁻¹ : Rˣ) : R) ^ r)) = kappa q₁ q₂ q₃ r := by
  have sq (u q : Rˣ) (h : u ^ 2 = q) : (q : R) ^ r = (u : R) ^ r * (u : R) ^ r := by
    rw [← h, Units.val_pow_eq_pow_val, ← pow_mul, mul_comm 2 r, pow_mul, pow_two]
  have isq (u q : Rˣ) (h : u ^ 2 = q) :
      ((q⁻¹ : Rˣ) : R) ^ r = ((u⁻¹ : Rˣ) : R) ^ r * ((u⁻¹ : Rˣ) : R) ^ r := by
    have hi : q⁻¹ = u⁻¹ ^ 2 := by rw [← h, inv_pow]
    rw [hi, Units.val_pow_eq_pow_val, ← pow_mul, mul_comm 2 r, pow_mul, pow_two]
  have hprod : (u₁ : R) ^ r * (u₂ : R) ^ r * (u₃ : R) ^ r = 1 := by
    simpa [Units.val_pow_eq_pow_val, Units.val_mul, mul_pow] using
      congrArg Units.val (congrArg (· ^ r) hu)
  rw [kappa_def, sq u₁ q₁ hu1, sq u₂ q₂ hu2, sq u₃ q₃ hu3, isq u₁ q₁ hu1, isq u₂ q₂ hu2,
    isq u₃ q₃ hu3, inv_pow_of_prod u₁ u₂ u₃ hu r,
    inv_pow_of_prod u₂ u₁ u₃ (by rw [← hu]; ac_rfl) r,
    inv_pow_of_prod u₃ u₁ u₂ (by rw [← hu]; ac_rfl) r]
  linear_combination (((u₁ : R) ^ r) ^ 2 + ((u₂ : R) ^ r) ^ 2 + ((u₃ : R) ^ r) ^ 2 -
    (u₁ : R) ^ r * (u₂ : R) ^ r * (u₃ : R) ^ r) * hprod

end StructureFunctions

/-! ### 2. Drinfeld Mode Presentation and Universal Property -/

section Presentation

/-- Generator index set of $U_{q_1, q_2, q_3}(\ddot{\mathfrak{gl}}_1)$: Drinfeld current
modes $\mathsf{E}_m, \mathsf{F}_n$ ($m, n \in \mathbb{Z}$), Cartan modes
$\mathsf{K}^+_r, \mathsf{K}^-_r$ ($r \in \mathbb{N}$ with $\mathsf{K}^\pm_0 = K^\pm$), and
central charges $C, C^{-1}$. -/
inductive Gen : Type
  | E : ℤ → Gen
  | F : ℤ → Gen
  | KPos : ℕ → Gen
  | KNeg : ℕ → Gen
  | C : Gen
  | CInv : Gen
  deriving DecidableEq

/-- Integer powers constructed from `(c, cInv)` in a monoid `A`. -/
def zPowPair {A : Type*} [Monoid A] (c cInv : A) (m : ℤ) : A :=
  if 0 ≤ m then c ^ m.natAbs else cInv ^ (-m).natAbs

/-- Definitional equality for `QuantumToroidalGl1.zPowPair`. -/
lemma zPowPair_def {A : Type*} [Monoid A] (c cInv : A) (m : ℤ) :
    zPowPair c cInv m = if 0 ≤ m then c ^ m.natAbs else cInv ^ (-m).natAbs := by rfl

@[simp] lemma zPowPair_zero {A : Type*} [Monoid A] (c cInv : A) : zPowPair c cInv 0 = 1 := by
  simp [zPowPair_def]

@[simp] lemma zPowPair_one {A : Type*} [Monoid A] (c cInv : A) : zPowPair c cInv 1 = c := by
  simp [zPowPair_def]

@[simp] lemma zPowPair_neg_one {A : Type*} [Monoid A] (c cInv : A) :
    zPowPair c cInv (-1) = cInv := by simp [zPowPair_def]

@[simp] lemma zPowPair_natCast {A : Type*} [Monoid A] (c cInv : A) (n : ℕ) :
    zPowPair c cInv (n : ℤ) = c ^ n := by simp [zPowPair_def]

lemma zPowPair_neg_succ {A : Type*} [Monoid A] (c cInv : A) (n : ℕ) :
    zPowPair c cInv (-((n + 1 : ℕ) : ℤ)) = cInv ^ (n + 1) := by
  rw [zPowPair_def]; split_ifs with h
  · omega
  · congr 1

/-- Unit power characterization of `zPowPair` for two-sided inverses `(c, cInv)`. -/
lemma zPowPair_eq_units_zpow {A : Type*} [Monoid A] {c cInv : A}
    (hc1 : c * cInv = 1) (hc2 : cInv * c = 1) (m : ℤ) :
    zPowPair c cInv m = ((⟨c, cInv, hc1, hc2⟩ ^ m : Aˣ) : A) := by
  let u : Aˣ := ⟨c, cInv, hc1, hc2⟩
  rcases Int.eq_nat_or_neg m with ⟨k, rfl | rfl⟩
  · simp [zPowPair_def, Units.val_pow_eq_pow_val]
  · cases k with
    | zero => simp [zPowPair_def]
    | succ n =>
      rw [zPowPair_neg_succ]
      change cInv ^ (n + 1) = ((u ^ (-((n + 1 : ℕ) : ℤ)) : Aˣ) : A)
      rw [zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val]; rfl

/-- Exponent-addition law `zPowPair c cInv (m + n) = zPowPair c cInv m * zPowPair c cInv n`. -/
lemma zPowPair_add {A : Type*} [Monoid A] {c cInv : A}
    (hc1 : c * cInv = 1) (hc2 : cInv * c = 1) (m n : ℤ) :
    zPowPair c cInv (m + n) = zPowPair c cInv m * zPowPair c cInv n := by
  rw [zPowPair_eq_units_zpow hc1 hc2 (m + n), zPowPair_eq_units_zpow hc1 hc2 m,
    zPowPair_eq_units_zpow hc1 hc2 n, zpow_add, Units.val_mul]

/-- Functoriality of `zPowPair` under monoid homomorphisms. -/
lemma map_zPowPair {A B F : Type*} [Monoid A] [Monoid B] [FunLike F A B] [MonoidHomClass F A B]
    (f : F) (c cInv : A) (m : ℤ) : f (zPowPair c cInv m) = zPowPair (f c) (f cInv) m := by
  rw [zPowPair_def, zPowPair_def]; split_ifs <;> simp

/-- Zero-extended Cartan mode sequence on `ℤ`: `k m.natAbs` for `0 ≤ m` and `0` for `m < 0`. -/
def modeExt {A : Type*} [Zero A] (k : ℕ → A) (m : ℤ) : A :=
  if 0 ≤ m then k m.natAbs else 0

lemma modeExt_def {A : Type*} [Zero A] (k : ℕ → A) (m : ℤ) :
    modeExt k m = if 0 ≤ m then k m.natAbs else 0 := by rfl

@[simp] lemma modeExt_natCast {A : Type*} [Zero A] (k : ℕ → A) (r : ℕ) :
    modeExt k (r : ℤ) = k r := by simp [modeExt_def]

@[simp] lemma modeExt_zero {A : Type*} [Zero A] (k : ℕ → A) : modeExt k 0 = k 0 := by
  simp [modeExt_def]

@[simp] lemma modeExt_one {A : Type*} [Zero A] (k : ℕ → A) : modeExt k 1 = k 1 :=
  modeExt_natCast k 1

@[simp] lemma modeExt_of_neg {A : Type*} [Zero A] (k : ℕ → A) {m : ℤ} (hm : m < 0) :
    modeExt k m = 0 := by simp [modeExt_def, show ¬ (0 : ℤ) ≤ m by omega]

lemma map_modeExt {A B F : Type*} [Ring A] [Ring B] [FunLike F A B] [RingHomClass F A B]
    (f : F) (k : ℕ → A) (m : ℤ) : f (modeExt k m) = modeExt (f ∘ k) m := by
  rw [modeExt_def, modeExt_def]; split_ifs <;> simp

/-- Six-term symmetric cubic Serre expression
$\sum_{\sigma \in S_3} [x_{m_{\sigma(1)}}, [x_{m_{\sigma(2)}+1}, x_{m_{\sigma(3)}-1}]]$. -/
def serreSum {A : Type*} [Ring A] (x : ℤ → A) (m₁ m₂ m₃ : ℤ) : A :=
  ⁅x m₁, ⁅x (m₂ + 1), x (m₃ - 1)⁆⁆ + ⁅x m₁, ⁅x (m₃ + 1), x (m₂ - 1)⁆⁆ +
  ⁅x m₂, ⁅x (m₁ + 1), x (m₃ - 1)⁆⁆ + ⁅x m₂, ⁅x (m₃ + 1), x (m₁ - 1)⁆⁆ +
  ⁅x m₃, ⁅x (m₁ + 1), x (m₂ - 1)⁆⁆ + ⁅x m₃, ⁅x (m₂ + 1), x (m₁ - 1)⁆⁆

lemma serreSum_def {A : Type*} [Ring A] (x : ℤ → A) (m₁ m₂ m₃ : ℤ) :
    serreSum x m₁ m₂ m₃ =
      ⁅x m₁, ⁅x (m₂ + 1), x (m₃ - 1)⁆⁆ + ⁅x m₁, ⁅x (m₃ + 1), x (m₂ - 1)⁆⁆ +
      ⁅x m₂, ⁅x (m₁ + 1), x (m₃ - 1)⁆⁆ + ⁅x m₂, ⁅x (m₃ + 1), x (m₁ - 1)⁆⁆ +
      ⁅x m₃, ⁅x (m₁ + 1), x (m₂ - 1)⁆⁆ + ⁅x m₃, ⁅x (m₂ + 1), x (m₁ - 1)⁆⁆ := by rfl

lemma map_serreSum {A B F : Type*} [Ring A] [Ring B] [FunLike F A B] [RingHomClass F A B]
    (f : F) (x : ℤ → A) (m₁ m₂ m₃ : ℤ) :
    f (serreSum x m₁ m₂ m₃) = serreSum (f ∘ x) m₁ m₂ m₃ := by
  simp only [serreSum_def, Ring.lie_def, map_add, map_sub, map_mul, Function.comp_apply]

lemma serreSum_diag {A : Type*} [Ring A] (x : ℤ → A) (k : ℤ) :
    serreSum x k k k = (6 : ℕ) • ⁅x k, ⁅x (k + 1), x (k - 1)⁆⁆ := by
  rw [serreSum_def, show (6 : ℕ) = 1 + 1 + 1 + 1 + 1 + 1 by rfl]
  simp only [add_nsmul, one_nsmul]

/-- Right-hand side of the mixed Drinfeld commutator $[\mathsf{E}_m, \mathsf{F}_n]$. -/
def eFBracketVal {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (gTilde : R) (c cInv : A) (kPos kNeg : ℕ → A) (m n : ℤ) : A :=
  gTilde •
    if 0 < m + n then zPowPair c cInv (-n) * kPos (m + n).natAbs
    else if m + n = 0 then zPowPair c cInv (-n) * kPos 0 - zPowPair c cInv (-m) * kNeg 0
    else -(zPowPair c cInv (-m) * kNeg (-(m + n)).natAbs)

lemma eFBracketVal_def {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (gTilde : R) (c cInv : A) (kPos kNeg : ℕ → A) (m n : ℤ) :
    eFBracketVal gTilde c cInv kPos kNeg m n =
      gTilde •
        if 0 < m + n then zPowPair c cInv (-n) * kPos (m + n).natAbs
        else if m + n = 0 then zPowPair c cInv (-n) * kPos 0 - zPowPair c cInv (-m) * kNeg 0
        else -(zPowPair c cInv (-m) * kNeg (-(m + n)).natAbs) := by rfl

lemma map_eFBracketVal {R A B : Type*} [CommRing R] [Ring A] [Algebra R A] [Ring B] [Algebra R B]
    (f : A →ₐ[R] B) (gTilde : R) (c cInv : A) (kPos kNeg : ℕ → A) (m n : ℤ) :
    f (eFBracketVal gTilde c cInv kPos kNeg m n) =
      eFBracketVal gTilde (f c) (f cInv) (f ∘ kPos) (f ∘ kNeg) m n := by
  have hz (k : ℤ) : f (zPowPair c cInv k) = zPowPair (f c) (f cInv) k :=
    map_zPowPair f.toMonoidHom c cInv k
  rw [eFBracketVal_def, eFBracketVal_def, map_smul]; congr 1
  split_ifs <;> simp only [map_sub, map_neg, map_mul, hz, Function.comp_apply]

/-- Predicate asserting that `(e, f, kPos, kNeg, c, cInv)` in an `R`-algebra `A` satisfies all
defining cleared Drinfeld mode relations of $U_{q_1, q_2, q_3}(\ddot{\mathfrak{gl}}_1)$. -/
structure IsRealization {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (q₁ q₂ q₃ : Rˣ) (gTilde : R) (e f : ℤ → A) (kPos kNeg : ℕ → A) (c cInv : A) : Prop where
  c_mul_cInv : c * cInv = 1
  cInv_mul_c : cInv * c = 1
  c_comm_e : ∀ m : ℤ, c * e m = e m * c
  c_comm_f : ∀ m : ℤ, c * f m = f m * c
  c_comm_kPos : ∀ r : ℕ, c * kPos r = kPos r * c
  c_comm_kNeg : ∀ r : ℕ, c * kNeg r = kNeg r * c
  kPlus_mul_kMinus : kPos 0 * kNeg 0 = 1
  kMinus_mul_kPlus : kNeg 0 * kPos 0 = 1
  kPlus_comm_e : ∀ m : ℤ, kPos 0 * e m = e m * kPos 0
  kPlus_comm_f : ∀ m : ℤ, kPos 0 * f m = f m * kPos 0
  kPlus_comm_kPos : ∀ r : ℕ, kPos 0 * kPos r = kPos r * kPos 0
  kPlus_comm_kNeg : ∀ r : ℕ, kPos 0 * kNeg r = kNeg r * kPos 0
  kPos_comm : ∀ r s : ℕ, kPos r * kPos s = kPos s * kPos r
  kNeg_comm : ∀ r s : ℕ, kNeg r * kNeg s = kNeg s * kNeg r
  e_e : ∀ m n : ℤ,
    ∑ a : Fin 4, polyCoeffPos q₁ q₂ q₃ a • (e (m + a) * e (n + 3 - a)) =
      ∑ a : Fin 4, polyCoeffNeg q₁ q₂ q₃ a • (e (n + 3 - a) * e (m + a))
  f_f : ∀ m n : ℤ,
    ∑ a : Fin 4, polyCoeffNeg q₁ q₂ q₃ a • (f (m + a) * f (n + 3 - a)) =
      ∑ a : Fin 4, polyCoeffPos q₁ q₂ q₃ a • (f (n + 3 - a) * f (m + a))
  kNeg_kPos : ∀ r s : ℤ,
    ∑ p : Fin 4 × Fin 4,
      (polyCoeffPos q₁ q₂ q₃ p.1 * polyCoeffNeg q₁ q₂ q₃ p.2) •
        (zPowPair c cInv ((p.2 : ℤ) - p.1) *
          modeExt kNeg (r - p.1 - p.2) * modeExt kPos (s + 6 - p.1 - p.2)) =
    ∑ p : Fin 4 × Fin 4,
      (polyCoeffNeg q₁ q₂ q₃ p.1 * polyCoeffPos q₁ q₂ q₃ p.2) •
        (zPowPair c cInv ((p.2 : ℤ) - p.1) *
          modeExt kPos (s + 6 - p.1 - p.2) * modeExt kNeg (r - p.1 - p.2))
  kPos_e : ∀ m n : ℤ,
    ∑ a : Fin 4, polyCoeffPos q₁ q₂ q₃ a • (modeExt kPos (m + a) * e (n + 3 - a)) =
      ∑ a : Fin 4, polyCoeffNeg q₁ q₂ q₃ a • (e (n + 3 - a) * modeExt kPos (m + a))
  kNeg_e : ∀ r n : ℤ,
    ∑ a : Fin 4, polyCoeffPos q₁ q₂ q₃ a •
      ((zPowPair c cInv (r - a) * modeExt kNeg (r - a)) * e (n + 3 - a)) =
    ∑ a : Fin 4, polyCoeffNeg q₁ q₂ q₃ a •
      (e (n + 3 - a) * (zPowPair c cInv (r - a) * modeExt kNeg (r - a)))
  kPos_f : ∀ m n : ℤ,
    ∑ a : Fin 4, polyCoeffNeg q₁ q₂ q₃ a •
      ((zPowPair c cInv (-(m + a)) * modeExt kPos (m + a)) * f (n + 3 - a)) =
    ∑ a : Fin 4, polyCoeffPos q₁ q₂ q₃ a •
      (f (n + 3 - a) * (zPowPair c cInv (-(m + a)) * modeExt kPos (m + a)))
  kNeg_f : ∀ r n : ℤ,
    ∑ a : Fin 4, polyCoeffNeg q₁ q₂ q₃ a • (modeExt kNeg (r - a) * f (n + 3 - a)) =
      ∑ a : Fin 4, polyCoeffPos q₁ q₂ q₃ a • (f (n + 3 - a) * modeExt kNeg (r - a))
  e_f : ∀ m n : ℤ, ⁅e m, f n⁆ = eFBracketVal gTilde c cInv kPos kNeg m n
  serre_e : ∀ m₁ m₂ m₃ : ℤ, serreSum e m₁ m₂ m₃ = 0
  serre_f : ∀ m₁ m₂ m₃ : ℤ, serreSum f m₁ m₂ m₃ = 0

namespace IsRealization

variable {R A B : Type*} [CommRing R] [Ring A] [Algebra R A] [Ring B] [Algebra R B]
variable {q₁ q₂ q₃ : Rˣ} {gTilde : R} {e f : ℤ → A} {kPos kNeg : ℕ → A} {c cInv : A}

private lemma inv_comm {u uInv x : A} (h1 : u * uInv = 1) (h2 : uInv * u = 1)
    (hc : u * x = x * u) : uInv * x = x * uInv := by
  calc uInv * x = uInv * (x * (u * uInv)) := by rw [h1, mul_one]
    _ = uInv * ((u * x) * uInv) := by rw [← mul_assoc x u uInv, ← hc, mul_assoc]
    _ = x * uInv := by simp only [← mul_assoc, h2, one_mul]

lemma cInv_comm_e (h : IsRealization q₁ q₂ q₃ gTilde e f kPos kNeg c cInv) (m : ℤ) :
    cInv * e m = e m * cInv := inv_comm h.c_mul_cInv h.cInv_mul_c (h.c_comm_e m)

lemma cInv_comm_f (h : IsRealization q₁ q₂ q₃ gTilde e f kPos kNeg c cInv) (m : ℤ) :
    cInv * f m = f m * cInv := inv_comm h.c_mul_cInv h.cInv_mul_c (h.c_comm_f m)

lemma cInv_comm_kPos (h : IsRealization q₁ q₂ q₃ gTilde e f kPos kNeg c cInv) (r : ℕ) :
    cInv * kPos r = kPos r * cInv := inv_comm h.c_mul_cInv h.cInv_mul_c (h.c_comm_kPos r)

lemma cInv_comm_kNeg (h : IsRealization q₁ q₂ q₃ gTilde e f kPos kNeg c cInv) (r : ℕ) :
    cInv * kNeg r = kNeg r * cInv := inv_comm h.c_mul_cInv h.cInv_mul_c (h.c_comm_kNeg r)

lemma zPowPair_comm_e (h : IsRealization q₁ q₂ q₃ gTilde e f kPos kNeg c cInv) (k m : ℤ) :
    zPowPair c cInv k * e m = e m * zPowPair c cInv k := by
  rw [zPowPair_def]; split_ifs
  · exact Commute.pow_left (h.c_comm_e m) _
  · exact Commute.pow_left (h.cInv_comm_e m) _

lemma zPowPair_comm_f (h : IsRealization q₁ q₂ q₃ gTilde e f kPos kNeg c cInv) (k m : ℤ) :
    zPowPair c cInv k * f m = f m * zPowPair c cInv k := by
  rw [zPowPair_def]; split_ifs
  · exact Commute.pow_left (h.c_comm_f m) _
  · exact Commute.pow_left (h.cInv_comm_f m) _

lemma zPowPair_comm_kPos (h : IsRealization q₁ q₂ q₃ gTilde e f kPos kNeg c cInv) (k : ℤ)
    (r : ℕ) : zPowPair c cInv k * kPos r = kPos r * zPowPair c cInv k := by
  rw [zPowPair_def]; split_ifs
  · exact Commute.pow_left (h.c_comm_kPos r) _
  · exact Commute.pow_left (h.cInv_comm_kPos r) _

lemma zPowPair_comm_kNeg (h : IsRealization q₁ q₂ q₃ gTilde e f kPos kNeg c cInv) (k : ℤ)
    (r : ℕ) : zPowPair c cInv k * kNeg r = kNeg r * zPowPair c cInv k := by
  rw [zPowPair_def]; split_ifs
  · exact Commute.pow_left (h.c_comm_kNeg r) _
  · exact Commute.pow_left (h.cInv_comm_kNeg r) _

lemma kMinus_comm_e (h : IsRealization q₁ q₂ q₃ gTilde e f kPos kNeg c cInv) (m : ℤ) :
    kNeg 0 * e m = e m * kNeg 0 := inv_comm h.kPlus_mul_kMinus h.kMinus_mul_kPlus (h.kPlus_comm_e m)

lemma kMinus_comm_f (h : IsRealization q₁ q₂ q₃ gTilde e f kPos kNeg c cInv) (m : ℤ) :
    kNeg 0 * f m = f m * kNeg 0 := inv_comm h.kPlus_mul_kMinus h.kMinus_mul_kPlus (h.kPlus_comm_f m)

lemma kMinus_comm_kPos (h : IsRealization q₁ q₂ q₃ gTilde e f kPos kNeg c cInv) (r : ℕ) :
    kNeg 0 * kPos r = kPos r * kNeg 0 :=
  inv_comm h.kPlus_mul_kMinus h.kMinus_mul_kPlus (h.kPlus_comm_kPos r)

lemma kMinus_comm_kNeg (h : IsRealization q₁ q₂ q₃ gTilde e f kPos kNeg c cInv) (r : ℕ) :
    kNeg 0 * kNeg r = kNeg r * kNeg 0 :=
  inv_comm h.kPlus_mul_kMinus h.kMinus_mul_kPlus (h.kPlus_comm_kNeg r)

/-- Any `R`-algebra homomorphism preserves `IsRealization`. -/
theorem map (h : IsRealization q₁ q₂ q₃ gTilde e f kPos kNeg c cInv) (φ : A →ₐ[R] B) :
    IsRealization q₁ q₂ q₃ gTilde (φ ∘ e) (φ ∘ f) (φ ∘ kPos) (φ ∘ kNeg) (φ c) (φ cInv) where
  c_mul_cInv := by rw [← map_mul, h.c_mul_cInv, map_one]
  cInv_mul_c := by rw [← map_mul, h.cInv_mul_c, map_one]
  c_comm_e m := by simp [← map_mul, h.c_comm_e m]
  c_comm_f m := by simp [← map_mul, h.c_comm_f m]
  c_comm_kPos r := by simp [← map_mul, h.c_comm_kPos r]
  c_comm_kNeg r := by simp [← map_mul, h.c_comm_kNeg r]
  kPlus_mul_kMinus := by simp only [Function.comp_apply, ← map_mul, h.kPlus_mul_kMinus, map_one]
  kMinus_mul_kPlus := by simp only [Function.comp_apply, ← map_mul, h.kMinus_mul_kPlus, map_one]
  kPlus_comm_e m := by simp [← map_mul, h.kPlus_comm_e m]
  kPlus_comm_f m := by simp [← map_mul, h.kPlus_comm_f m]
  kPlus_comm_kPos r := by simp [← map_mul, h.kPlus_comm_kPos r]
  kPlus_comm_kNeg r := by simp [← map_mul, h.kPlus_comm_kNeg r]
  kPos_comm r s := by simp [← map_mul, h.kPos_comm r s]
  kNeg_comm r s := by simp [← map_mul, h.kNeg_comm r s]
  e_e m n := by
    simpa only [map_sum, map_smul, map_mul, Function.comp_apply] using congrArg φ (h.e_e m n)
  f_f m n := by
    simpa only [map_sum, map_smul, map_mul, Function.comp_apply] using congrArg φ (h.f_f m n)
  kNeg_kPos r s := by
    simpa only [map_sum, map_smul, map_mul, map_zPowPair, map_modeExt, Function.comp_apply] using
      congrArg φ (h.kNeg_kPos r s)
  kPos_e m n := by
    simpa only [map_sum, map_smul, map_mul, map_modeExt, Function.comp_apply] using
      congrArg φ (h.kPos_e m n)
  kNeg_e r n := by
    simpa only [map_sum, map_smul, map_mul, map_zPowPair, map_modeExt, Function.comp_apply] using
      congrArg φ (h.kNeg_e r n)
  kPos_f m n := by
    simpa only [map_sum, map_smul, map_mul, map_zPowPair, map_modeExt, Function.comp_apply] using
      congrArg φ (h.kPos_f m n)
  kNeg_f r n := by
    simpa only [map_sum, map_smul, map_mul, map_modeExt, Function.comp_apply] using
      congrArg φ (h.kNeg_f r n)
  e_f m n := by
    simpa only [Ring.lie_def, map_sub, map_mul, map_eFBracketVal, Function.comp_apply] using
      congrArg φ (h.e_f m n)
  serre_e m₁ m₂ m₃ := by
    simpa only [map_serreSum, map_zero] using congrArg φ (h.serre_e m₁ m₂ m₃)
  serre_f m₁ m₂ m₃ := by
    simpa only [map_serreSum, map_zero] using congrArg φ (h.serre_f m₁ m₂ m₃)

/-- Degree-one Cartan commutator $[\mathsf{K}^+_1, \mathsf{K}^-_1] = -\kappa_1 (C - C^{-1})$. -/
theorem kPos_one_kNeg_one (h : IsRealization q₁ q₂ q₃ gTilde e f kPos kNeg c cInv) :
    ⁅kPos 1, kNeg 1⁆ = -kappa q₁ q₂ q₃ 1 • (c - cInv) := by
  have rel : kNeg 1 * kPos 1 + (-elemSymOne q₁ q₂ q₃) • c + (-elemSymTwo q₁ q₂ q₃) • cInv =
      kPos 1 * kNeg 1 + (-elemSymTwo q₁ q₂ q₃) • c + (-elemSymOne q₁ q₂ q₃) • cInv := by
    simpa [Fintype.sum_prod_type, Fin.sum_univ_four, modeExt_def, zPowPair_def, mul_assoc,
      h.kMinus_mul_kPlus, h.kPlus_mul_kMinus] using h.kNeg_kPos 1 (-5)
  have hd := sub_eq_zero.mpr rel
  rw [Ring.lie_def, kappa_one, ← sub_eq_zero, ← neg_eq_zero, ← hd]
  simp only [sub_smul, neg_smul, smul_sub]; abel

/-- Degree-one commutator $[\mathsf{K}^+_1, \mathsf{E}_n] = \kappa_1 K^+ \mathsf{E}_{n+1}$. -/
theorem kPos_one_e (h : IsRealization q₁ q₂ q₃ gTilde e f kPos kNeg c cInv) (n : ℤ) :
    ⁅kPos 1, e n⁆ = kappa q₁ q₂ q₃ 1 • (kPos 0 * e (n + 1)) := by
  have rel : -(elemSymOne q₁ q₂ q₃ • (kPos 0 * e (n + 1))) + kPos 1 * e n =
      -(elemSymTwo q₁ q₂ q₃ • (e (n + 1) * kPos 0)) + e n * kPos 1 := by
    simpa [Fin.sum_univ_four, modeExt_def, show n + 3 - (2 : ℤ) = n + 1 by ring] using
      h.kPos_e (-2) n
  rw [← h.kPlus_comm_e (n + 1)] at rel
  have hd := sub_eq_zero.mpr rel
  rw [Ring.lie_def, kappa_one, sub_smul, ← sub_eq_zero, ← hd]; abel

/-- Degree-one commutator
$[\mathsf{K}^-_1, \mathsf{E}_n] = -\kappa_1 C^{-1} K^- \mathsf{E}_{n-1}$. -/
theorem kNeg_one_e (h : IsRealization q₁ q₂ q₃ gTilde e f kPos kNeg c cInv) (n : ℤ) :
    ⁅kNeg 1, e n⁆ = -kappa q₁ q₂ q₃ 1 • (cInv * kNeg 0 * e (n - 1)) := by
  have rel : -(c * kNeg 1 * e n) + elemSymTwo q₁ q₂ q₃ • (kNeg 0 * e (n - 1)) =
      -(e n * (c * kNeg 1)) + elemSymOne q₁ q₂ q₃ • (e (n - 1) * kNeg 0) := by
    simpa [Fin.sum_univ_four, modeExt_def, zPowPair_def] using h.kNeg_e 1 (n - 3)
  rw [← mul_assoc (e n) c (kNeg 1), ← h.c_comm_e n, mul_assoc c (e n) (kNeg 1),
    ← mul_assoc c (e n) (kNeg 1), ← h.kMinus_comm_e (n - 1)] at rel
  have hd : (-(c * kNeg 1 * e n) + elemSymTwo q₁ q₂ q₃ • (kNeg 0 * e (n - 1))) -
      (-(c * e n * kNeg 1) + elemSymOne q₁ q₂ q₃ • (kNeg 0 * e (n - 1))) = 0 :=
    sub_eq_zero.mpr rel
  have hmul : c * ⁅kNeg 1, e n⁆ = -kappa q₁ q₂ q₃ 1 • (kNeg 0 * e (n - 1)) := by
    rw [Ring.lie_def, mul_sub, ← mul_assoc, ← mul_assoc, kappa_one, neg_smul, sub_smul]
    calc c * kNeg 1 * e n - c * e n * kNeg 1
        = -((-(c * kNeg 1 * e n) + elemSymTwo q₁ q₂ q₃ • (kNeg 0 * e (n - 1))) -
            (-(c * e n * kNeg 1) + elemSymOne q₁ q₂ q₃ • (kNeg 0 * e (n - 1)))) -
            (elemSymOne q₁ q₂ q₃ • (kNeg 0 * e (n - 1)) -
              elemSymTwo q₁ q₂ q₃ • (kNeg 0 * e (n - 1))) := by
          rw [mul_assoc c (e n)]; abel
      _ = -(elemSymOne q₁ q₂ q₃ • (kNeg 0 * e (n - 1)) -
              elemSymTwo q₁ q₂ q₃ • (kNeg 0 * e (n - 1))) := by rw [hd, neg_zero, zero_sub]
  calc ⁅kNeg 1, e n⁆ = cInv * (c * ⁅kNeg 1, e n⁆) := by rw [← mul_assoc, h.cInv_mul_c, one_mul]
    _ = -kappa q₁ q₂ q₃ 1 • (cInv * kNeg 0 * e (n - 1)) := by
        rw [hmul, neg_smul, mul_neg, mul_smul_comm, ← neg_smul, mul_assoc]

/-- Degree-one commutator
$[\mathsf{K}^+_1, \mathsf{F}_n] = -\kappa_1 C K^+ \mathsf{F}_{n+1}$. -/
theorem kPos_one_f (h : IsRealization q₁ q₂ q₃ gTilde e f kPos kNeg c cInv) (n : ℤ) :
    ⁅kPos 1, f n⁆ = -kappa q₁ q₂ q₃ 1 • (c * kPos 0 * f (n + 1)) := by
  have rel : -(elemSymTwo q₁ q₂ q₃ • (kPos 0 * f (n + 1))) + cInv * kPos 1 * f n =
      -(elemSymOne q₁ q₂ q₃ • (f (n + 1) * kPos 0)) + f n * (cInv * kPos 1) := by
    simpa [Fin.sum_univ_four, modeExt_def, zPowPair_def,
      show n + 3 - (2 : ℤ) = n + 1 by ring] using h.kPos_f (-2) n
  rw [← mul_assoc (f n) cInv (kPos 1), ← h.cInv_comm_f n, mul_assoc cInv (f n) (kPos 1),
    ← mul_assoc cInv (f n) (kPos 1), ← h.kPlus_comm_f (n + 1)] at rel
  have hd : (-(elemSymTwo q₁ q₂ q₃ • (kPos 0 * f (n + 1))) + cInv * kPos 1 * f n) -
      (-(elemSymOne q₁ q₂ q₃ • (kPos 0 * f (n + 1))) + cInv * f n * kPos 1) = 0 :=
    sub_eq_zero.mpr rel
  have hmul : cInv * ⁅kPos 1, f n⁆ = -kappa q₁ q₂ q₃ 1 • (kPos 0 * f (n + 1)) := by
    rw [Ring.lie_def, mul_sub, ← mul_assoc, ← mul_assoc, kappa_one, neg_smul, sub_smul]
    calc cInv * kPos 1 * f n - cInv * f n * kPos 1
        = (-(elemSymTwo q₁ q₂ q₃ • (kPos 0 * f (n + 1))) + cInv * kPos 1 * f n -
            (-(elemSymOne q₁ q₂ q₃ • (kPos 0 * f (n + 1))) + cInv * f n * kPos 1)) -
            (elemSymOne q₁ q₂ q₃ • (kPos 0 * f (n + 1)) -
              elemSymTwo q₁ q₂ q₃ • (kPos 0 * f (n + 1))) := by
          rw [mul_assoc cInv (f n)]; abel
      _ = -(elemSymOne q₁ q₂ q₃ • (kPos 0 * f (n + 1)) -
              elemSymTwo q₁ q₂ q₃ • (kPos 0 * f (n + 1))) := by rw [hd, zero_sub]
  calc ⁅kPos 1, f n⁆ = c * (cInv * ⁅kPos 1, f n⁆) := by rw [← mul_assoc, h.c_mul_cInv, one_mul]
    _ = -kappa q₁ q₂ q₃ 1 • (c * kPos 0 * f (n + 1)) := by
        rw [hmul, neg_smul, mul_neg, mul_smul_comm, ← neg_smul, mul_assoc]

/-- Degree-one commutator $[\mathsf{K}^-_1, \mathsf{F}_n] = \kappa_1 K^- \mathsf{F}_{n-1}$. -/
theorem kNeg_one_f (h : IsRealization q₁ q₂ q₃ gTilde e f kPos kNeg c cInv) (n : ℤ) :
    ⁅kNeg 1, f n⁆ = kappa q₁ q₂ q₃ 1 • (kNeg 0 * f (n - 1)) := by
  have rel : -(kNeg 1 * f n) + elemSymOne q₁ q₂ q₃ • (kNeg 0 * f (n - 1)) =
      -(f n * kNeg 1) + elemSymTwo q₁ q₂ q₃ • (f (n - 1) * kNeg 0) := by
    simpa [Fin.sum_univ_four, modeExt_def] using h.kNeg_f 1 (n - 3)
  rw [← h.kMinus_comm_f (n - 1)] at rel
  have hd : (-(kNeg 1 * f n) + elemSymOne q₁ q₂ q₃ • (kNeg 0 * f (n - 1))) -
      (-(f n * kNeg 1) + elemSymTwo q₁ q₂ q₃ • (kNeg 0 * f (n - 1))) = 0 :=
    sub_eq_zero.mpr rel
  rw [Ring.lie_def, kappa_one, sub_smul]
  calc kNeg 1 * f n - f n * kNeg 1
      = -((-(kNeg 1 * f n) + elemSymOne q₁ q₂ q₃ • (kNeg 0 * f (n - 1))) -
          (-(f n * kNeg 1) + elemSymTwo q₁ q₂ q₃ • (kNeg 0 * f (n - 1)))) +
          (elemSymOne q₁ q₂ q₃ • (kNeg 0 * f (n - 1)) -
            elemSymTwo q₁ q₂ q₃ • (kNeg 0 * f (n - 1))) := by abel
    _ = elemSymOne q₁ q₂ q₃ • (kNeg 0 * f (n - 1)) -
          elemSymTwo q₁ q₂ q₃ • (kNeg 0 * f (n - 1)) := by rw [hd, neg_zero, zero_add]

end IsRealization

section RingQuotPresentation

/-- Defining cleared Drinfeld mode relations on `FreeAlgebra R Gen`. -/
inductive Rel (R : Type u) [CommRing R] (q₁ q₂ q₃ : Rˣ) (gTilde : R) :
    FreeAlgebra R Gen → FreeAlgebra R Gen → Prop
  | c_mul_cInv : Rel R q₁ q₂ q₃ gTilde (FreeAlgebra.ι R Gen.C * FreeAlgebra.ι R Gen.CInv) 1
  | cInv_mul_c : Rel R q₁ q₂ q₃ gTilde (FreeAlgebra.ι R Gen.CInv * FreeAlgebra.ι R Gen.C) 1
  | c_comm (g : Gen) : Rel R q₁ q₂ q₃ gTilde
      (FreeAlgebra.ι R Gen.C * FreeAlgebra.ι R g) (FreeAlgebra.ι R g * FreeAlgebra.ι R Gen.C)
  | kPlus_mul_kMinus : Rel R q₁ q₂ q₃ gTilde
      (FreeAlgebra.ι R (Gen.KPos 0) * FreeAlgebra.ι R (Gen.KNeg 0)) 1
  | kMinus_mul_kPlus : Rel R q₁ q₂ q₃ gTilde
      (FreeAlgebra.ι R (Gen.KNeg 0) * FreeAlgebra.ι R (Gen.KPos 0)) 1
  | kPlus_comm (g : Gen) : Rel R q₁ q₂ q₃ gTilde
      (FreeAlgebra.ι R (Gen.KPos 0) * FreeAlgebra.ι R g)
      (FreeAlgebra.ι R g * FreeAlgebra.ι R (Gen.KPos 0))
  | kPos_comm (r s : ℕ) : Rel R q₁ q₂ q₃ gTilde
      (FreeAlgebra.ι R (Gen.KPos r) * FreeAlgebra.ι R (Gen.KPos s))
      (FreeAlgebra.ι R (Gen.KPos s) * FreeAlgebra.ι R (Gen.KPos r))
  | kNeg_comm (r s : ℕ) : Rel R q₁ q₂ q₃ gTilde
      (FreeAlgebra.ι R (Gen.KNeg r) * FreeAlgebra.ι R (Gen.KNeg s))
      (FreeAlgebra.ι R (Gen.KNeg s) * FreeAlgebra.ι R (Gen.KNeg r))
  | e_e (m n : ℤ) : Rel R q₁ q₂ q₃ gTilde
      (∑ a : Fin 4, polyCoeffPos q₁ q₂ q₃ a •
        (FreeAlgebra.ι R (Gen.E (m + a)) * FreeAlgebra.ι R (Gen.E (n + 3 - a))))
      (∑ a : Fin 4, polyCoeffNeg q₁ q₂ q₃ a •
        (FreeAlgebra.ι R (Gen.E (n + 3 - a)) * FreeAlgebra.ι R (Gen.E (m + a))))
  | f_f (m n : ℤ) : Rel R q₁ q₂ q₃ gTilde
      (∑ a : Fin 4, polyCoeffNeg q₁ q₂ q₃ a •
        (FreeAlgebra.ι R (Gen.F (m + a)) * FreeAlgebra.ι R (Gen.F (n + 3 - a))))
      (∑ a : Fin 4, polyCoeffPos q₁ q₂ q₃ a •
        (FreeAlgebra.ι R (Gen.F (n + 3 - a)) * FreeAlgebra.ι R (Gen.F (m + a))))
  | kNeg_kPos (r s : ℤ) : Rel R q₁ q₂ q₃ gTilde
      (∑ p : Fin 4 × Fin 4, (polyCoeffPos q₁ q₂ q₃ p.1 * polyCoeffNeg q₁ q₂ q₃ p.2) •
        (zPowPair (FreeAlgebra.ι R Gen.C) (FreeAlgebra.ι R Gen.CInv) ((p.2 : ℤ) - p.1) *
          modeExt (FreeAlgebra.ι R ∘ Gen.KNeg) (r - p.1 - p.2) *
          modeExt (FreeAlgebra.ι R ∘ Gen.KPos) (s + 6 - p.1 - p.2)))
      (∑ p : Fin 4 × Fin 4, (polyCoeffNeg q₁ q₂ q₃ p.1 * polyCoeffPos q₁ q₂ q₃ p.2) •
        (zPowPair (FreeAlgebra.ι R Gen.C) (FreeAlgebra.ι R Gen.CInv) ((p.2 : ℤ) - p.1) *
          modeExt (FreeAlgebra.ι R ∘ Gen.KPos) (s + 6 - p.1 - p.2) *
          modeExt (FreeAlgebra.ι R ∘ Gen.KNeg) (r - p.1 - p.2)))
  | kPos_e (m n : ℤ) : Rel R q₁ q₂ q₃ gTilde
      (∑ a : Fin 4, polyCoeffPos q₁ q₂ q₃ a •
        (modeExt (FreeAlgebra.ι R ∘ Gen.KPos) (m + a) * FreeAlgebra.ι R (Gen.E (n + 3 - a))))
      (∑ a : Fin 4, polyCoeffNeg q₁ q₂ q₃ a •
        (FreeAlgebra.ι R (Gen.E (n + 3 - a)) * modeExt (FreeAlgebra.ι R ∘ Gen.KPos) (m + a)))
  | kNeg_e (r n : ℤ) : Rel R q₁ q₂ q₃ gTilde
      (∑ a : Fin 4, polyCoeffPos q₁ q₂ q₃ a •
        ((zPowPair (FreeAlgebra.ι R Gen.C) (FreeAlgebra.ι R Gen.CInv) (r - a) *
          modeExt (FreeAlgebra.ι R ∘ Gen.KNeg) (r - a)) * FreeAlgebra.ι R (Gen.E (n + 3 - a))))
      (∑ a : Fin 4, polyCoeffNeg q₁ q₂ q₃ a •
        (FreeAlgebra.ι R (Gen.E (n + 3 - a)) *
          (zPowPair (FreeAlgebra.ι R Gen.C) (FreeAlgebra.ι R Gen.CInv) (r - a) *
            modeExt (FreeAlgebra.ι R ∘ Gen.KNeg) (r - a))))
  | kPos_f (m n : ℤ) : Rel R q₁ q₂ q₃ gTilde
      (∑ a : Fin 4, polyCoeffNeg q₁ q₂ q₃ a •
        ((zPowPair (FreeAlgebra.ι R Gen.C) (FreeAlgebra.ι R Gen.CInv) (-(m + a)) *
          modeExt (FreeAlgebra.ι R ∘ Gen.KPos) (m + a)) * FreeAlgebra.ι R (Gen.F (n + 3 - a))))
      (∑ a : Fin 4, polyCoeffPos q₁ q₂ q₃ a •
        (FreeAlgebra.ι R (Gen.F (n + 3 - a)) *
          (zPowPair (FreeAlgebra.ι R Gen.C) (FreeAlgebra.ι R Gen.CInv) (-(m + a)) *
            modeExt (FreeAlgebra.ι R ∘ Gen.KPos) (m + a))))
  | kNeg_f (r n : ℤ) : Rel R q₁ q₂ q₃ gTilde
      (∑ a : Fin 4, polyCoeffNeg q₁ q₂ q₃ a •
        (modeExt (FreeAlgebra.ι R ∘ Gen.KNeg) (r - a) * FreeAlgebra.ι R (Gen.F (n + 3 - a))))
      (∑ a : Fin 4, polyCoeffPos q₁ q₂ q₃ a •
        (FreeAlgebra.ι R (Gen.F (n + 3 - a)) * modeExt (FreeAlgebra.ι R ∘ Gen.KNeg) (r - a)))
  | e_f (m n : ℤ) : Rel R q₁ q₂ q₃ gTilde ⁅FreeAlgebra.ι R (Gen.E m), FreeAlgebra.ι R (Gen.F n)⁆
      (eFBracketVal gTilde (FreeAlgebra.ι R Gen.C) (FreeAlgebra.ι R Gen.CInv)
        (FreeAlgebra.ι R ∘ Gen.KPos) (FreeAlgebra.ι R ∘ Gen.KNeg) m n)
  | serre_e (m₁ m₂ m₃ : ℤ) : Rel R q₁ q₂ q₃ gTilde (serreSum (FreeAlgebra.ι R ∘ Gen.E) m₁ m₂ m₃) 0
  | serre_f (m₁ m₂ m₃ : ℤ) :
      Rel R q₁ q₂ q₃ gTilde (serreSum (FreeAlgebra.ι R ∘ Gen.F) m₁ m₂ m₃) 0

/-- The universal quantum toroidal algebra $U_{q_1, q_2, q_3}(\ddot{\mathfrak{gl}}_1)$ over a
commutative ring `R` with invertible parameters `q₁, q₂, q₃ : Rˣ` and normalization `gTilde`. -/
@[expose] def ToroidalAlgebra (R : Type u) [CommRing R] (q₁ q₂ q₃ : Rˣ) (gTilde : R) : Type u :=
  RingQuot (Rel R q₁ q₂ q₃ gTilde)

section AlgebraAPI

variable {R : Type u} [CommRing R] {q₁ q₂ q₃ : Rˣ} {gTilde : R}

instance instRing : Ring (ToroidalAlgebra R q₁ q₂ q₃ gTilde) :=
  inferInstanceAs (Ring (RingQuot (Rel R q₁ q₂ q₃ gTilde)))

instance instAlgebra : Algebra R (ToroidalAlgebra R q₁ q₂ q₃ gTilde) :=
  inferInstanceAs (Algebra R (RingQuot (Rel R q₁ q₂ q₃ gTilde)))

variable (R q₁ q₂ q₃ gTilde) in
/-- Canonical quotient `R`-algebra homomorphism from `FreeAlgebra R Gen` onto `ToroidalAlgebra`. -/
def mkAlgHom : FreeAlgebra R Gen →ₐ[R] ToroidalAlgebra R q₁ q₂ q₃ gTilde :=
  RingQuot.mkAlgHom R (Rel R q₁ q₂ q₃ gTilde)

variable (R q₁ q₂ q₃ gTilde) in
lemma mkAlgHom_def :
    mkAlgHom R q₁ q₂ q₃ gTilde = RingQuot.mkAlgHom R (Rel R q₁ q₂ q₃ gTilde) := by rfl

variable (R q₁ q₂ q₃ gTilde) in
/-- Canonical generator image `genElem g` in `ToroidalAlgebra R q₁ q₂ q₃ gTilde`. -/
def genElem (g : Gen) : ToroidalAlgebra R q₁ q₂ q₃ gTilde :=
  mkAlgHom R q₁ q₂ q₃ gTilde (FreeAlgebra.ι R g)

/-- Drinfeld current mode $\mathsf{E}_m$ in `ToroidalAlgebra`. -/
def eGen (m : ℤ) : ToroidalAlgebra R q₁ q₂ q₃ gTilde := genElem R q₁ q₂ q₃ gTilde (Gen.E m)

/-- Drinfeld current mode $\mathsf{F}_n$ in `ToroidalAlgebra`. -/
def fGen (n : ℤ) : ToroidalAlgebra R q₁ q₂ q₃ gTilde := genElem R q₁ q₂ q₃ gTilde (Gen.F n)

/-- Positive Cartan mode $\mathsf{K}^+_r$ ($r \in \mathbb{N}$) in `ToroidalAlgebra`. -/
def kPosGen (r : ℕ) : ToroidalAlgebra R q₁ q₂ q₃ gTilde :=
  genElem R q₁ q₂ q₃ gTilde (Gen.KPos r)

/-- Negative Cartan mode $\mathsf{K}^-_r$ ($r \in \mathbb{N}$) in `ToroidalAlgebra`. -/
def kNegGen (r : ℕ) : ToroidalAlgebra R q₁ q₂ q₃ gTilde :=
  genElem R q₁ q₂ q₃ gTilde (Gen.KNeg r)

/-- Central charge $C$ in `ToroidalAlgebra`. -/
def cGen : ToroidalAlgebra R q₁ q₂ q₃ gTilde := genElem R q₁ q₂ q₃ gTilde Gen.C

/-- Inverse central charge $C^{-1}$ in `ToroidalAlgebra`. -/
def cInvGen : ToroidalAlgebra R q₁ q₂ q₃ gTilde := genElem R q₁ q₂ q₃ gTilde Gen.CInv

/-- Zero-mode central element $K^+ = \mathsf{K}^+_0$ in `ToroidalAlgebra`. -/
abbrev kPlusGen : ToroidalAlgebra R q₁ q₂ q₃ gTilde :=
  kPosGen (R := R) (q₁ := q₁) (q₂ := q₂) (q₃ := q₃) (gTilde := gTilde) 0

/-- Zero-mode central element $K^- = \mathsf{K}^-_0$ in `ToroidalAlgebra`. -/
abbrev kMinusGen : ToroidalAlgebra R q₁ q₂ q₃ gTilde :=
  kNegGen (R := R) (q₁ := q₁) (q₂ := q₂) (q₃ := q₃) (gTilde := gTilde) 0

/-- Integer powers $C^k$ ($k \in \mathbb{Z}$) in `ToroidalAlgebra`. -/
def cZPow (k : ℤ) : ToroidalAlgebra R q₁ q₂ q₃ gTilde :=
  zPowPair (cGen (R := R) (q₁ := q₁) (q₂ := q₂) (q₃ := q₃) (gTilde := gTilde))
    (cInvGen (R := R) (q₁ := q₁) (q₂ := q₂) (q₃ := q₃) (gTilde := gTilde)) k

lemma cZPow_def (k : ℤ) :
    (cZPow k : ToroidalAlgebra R q₁ q₂ q₃ gTilde) = zPowPair cGen cInvGen k := by rfl

/-- Surjectivity of `QuantumToroidalGl1.mkAlgHom`. -/
theorem mkAlgHom_surjective :
    Function.Surjective (mkAlgHom R q₁ q₂ q₃ gTilde) :=
  RingQuot.mkAlgHom_surjective R (Rel R q₁ q₂ q₃ gTilde)

@[simp] theorem mkAlgHom_e (m : ℤ) :
    mkAlgHom R q₁ q₂ q₃ gTilde (FreeAlgebra.ι R (Gen.E m)) = eGen m := by rfl

@[simp] theorem mkAlgHom_f (n : ℤ) :
    mkAlgHom R q₁ q₂ q₃ gTilde (FreeAlgebra.ι R (Gen.F n)) = fGen n := by rfl

@[simp] theorem mkAlgHom_kPos (r : ℕ) :
    mkAlgHom R q₁ q₂ q₃ gTilde (FreeAlgebra.ι R (Gen.KPos r)) = kPosGen r := by rfl

@[simp] theorem mkAlgHom_kNeg (r : ℕ) :
    mkAlgHom R q₁ q₂ q₃ gTilde (FreeAlgebra.ι R (Gen.KNeg r)) = kNegGen r := by rfl

@[simp] theorem mkAlgHom_c :
    mkAlgHom R q₁ q₂ q₃ gTilde (FreeAlgebra.ι R Gen.C) = cGen := by rfl

@[simp] theorem mkAlgHom_cInv :
    mkAlgHom R q₁ q₂ q₃ gTilde (FreeAlgebra.ι R Gen.CInv) = cInvGen := by rfl

/-- Quotient compatibility of `QuantumToroidalGl1.mkAlgHom` with `Rel`. -/
theorem mkAlgHom_rel {x y : FreeAlgebra R Gen} (h : Rel R q₁ q₂ q₃ gTilde x y) :
    mkAlgHom R q₁ q₂ q₃ gTilde x = mkAlgHom R q₁ q₂ q₃ gTilde y :=
  RingQuot.mkAlgHom_rel R h

/-- The canonical generators of `ToroidalAlgebra R q₁ q₂ q₃ gTilde` form a realization. -/
theorem isRealization_generators :
    IsRealization q₁ q₂ q₃ gTilde
      (eGen (R := R) (q₁ := q₁) (q₂ := q₂) (q₃ := q₃) (gTilde := gTilde))
      fGen kPosGen kNegGen cGen cInvGen :=
  let rel : ∀ {x y}, Rel R q₁ q₂ q₃ gTilde x y →
      mkAlgHom R q₁ q₂ q₃ gTilde x = mkAlgHom R q₁ q₂ q₃ gTilde y := mkAlgHom_rel
  { c_mul_cInv := by simpa [mkAlgHom_c, mkAlgHom_cInv] using rel .c_mul_cInv
    cInv_mul_c := by simpa [mkAlgHom_c, mkAlgHom_cInv] using rel .cInv_mul_c
    c_comm_e m := by simpa [mkAlgHom_c, mkAlgHom_e] using rel (.c_comm (.E m))
    c_comm_f m := by simpa [mkAlgHom_c, mkAlgHom_f] using rel (.c_comm (.F m))
    c_comm_kPos r := by simpa [mkAlgHom_c, mkAlgHom_kPos] using rel (.c_comm (.KPos r))
    c_comm_kNeg r := by simpa [mkAlgHom_c, mkAlgHom_kNeg] using rel (.c_comm (.KNeg r))
    kPlus_mul_kMinus := by simpa [mkAlgHom_kPos, mkAlgHom_kNeg] using rel .kPlus_mul_kMinus
    kMinus_mul_kPlus := by simpa [mkAlgHom_kPos, mkAlgHom_kNeg] using rel .kMinus_mul_kPlus
    kPlus_comm_e m := by simpa [mkAlgHom_kPos, mkAlgHom_e] using rel (.kPlus_comm (.E m))
    kPlus_comm_f m := by simpa [mkAlgHom_kPos, mkAlgHom_f] using rel (.kPlus_comm (.F m))
    kPlus_comm_kPos r := by simpa [mkAlgHom_kPos] using rel (.kPlus_comm (.KPos r))
    kPlus_comm_kNeg r := by simpa [mkAlgHom_kPos, mkAlgHom_kNeg] using rel (.kPlus_comm (.KNeg r))
    kPos_comm r s := by simpa [mkAlgHom_kPos] using rel (.kPos_comm r s)
    kNeg_comm r s := by simpa [mkAlgHom_kNeg] using rel (.kNeg_comm r s)
    e_e m n := by simpa [mkAlgHom_e] using rel (.e_e m n)
    f_f m n := by simpa [mkAlgHom_f] using rel (.f_f m n)
    kNeg_kPos r s := by
      simpa [map_zPowPair, map_modeExt, mkAlgHom_c, mkAlgHom_cInv, mkAlgHom_kPos, mkAlgHom_kNeg,
        Function.comp_def] using rel (.kNeg_kPos r s)
    kPos_e m n := by
      simpa [map_modeExt, mkAlgHom_kPos, mkAlgHom_e, Function.comp_def] using rel (.kPos_e m n)
    kNeg_e r n := by
      simpa [map_zPowPair, map_modeExt, mkAlgHom_c, mkAlgHom_cInv, mkAlgHom_kNeg, mkAlgHom_e,
        Function.comp_def] using rel (.kNeg_e r n)
    kPos_f m n := by
      simpa [map_zPowPair, map_modeExt, mkAlgHom_c, mkAlgHom_cInv, mkAlgHom_kPos, mkAlgHom_f,
        Function.comp_def] using rel (.kPos_f m n)
    kNeg_f r n := by
      simpa [map_modeExt, mkAlgHom_kNeg, mkAlgHom_f, Function.comp_def] using rel (.kNeg_f r n)
    e_f m n := by
      simpa [Ring.lie_def, map_eFBracketVal, mkAlgHom_c, mkAlgHom_cInv, mkAlgHom_kPos,
        mkAlgHom_kNeg, mkAlgHom_e, mkAlgHom_f, Function.comp_def] using rel (.e_f m n)
    serre_e m₁ m₂ m₃ := by
      simpa [map_serreSum, mkAlgHom_e, Function.comp_def] using rel (.serre_e m₁ m₂ m₃)
    serre_f m₁ m₂ m₃ := by
      simpa [map_serreSum, mkAlgHom_f, Function.comp_def] using rel (.serre_f m₁ m₂ m₃) }

private def genMap {A : Type*} (e f : ℤ → A) (kPos kNeg : ℕ → A) (c cInv : A) : Gen → A
  | Gen.E m => e m
  | Gen.F n => f n
  | Gen.KPos r => kPos r
  | Gen.KNeg r => kNeg r
  | Gen.C => c
  | Gen.CInv => cInv

/-- Universal `R`-algebra lift from `ToroidalAlgebra R q₁ q₂ q₃ gTilde`. -/
def lift {A : Type*} [Ring A] [Algebra R A] {e f : ℤ → A} {kPos kNeg : ℕ → A} {c cInv : A}
    (h : IsRealization q₁ q₂ q₃ gTilde e f kPos kNeg c cInv) :
    ToroidalAlgebra R q₁ q₂ q₃ gTilde →ₐ[R] A :=
  RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R (genMap e f kPos kNeg c cInv), by
    rintro _ _ (⟨⟩ | ⟨⟩ | ⟨g⟩ | ⟨⟩ | ⟨⟩ | ⟨g⟩ | ⟨r, s⟩ | ⟨r, s⟩ | ⟨m, n⟩ | ⟨m, n⟩ |
      ⟨r, s⟩ | ⟨m, n⟩ | ⟨r, n⟩ | ⟨m, n⟩ | ⟨r, n⟩ | ⟨m, n⟩ | ⟨m₁, m₂, m₃⟩ | ⟨m₁, m₂, m₃⟩)
    · simpa [genMap] using h.c_mul_cInv
    · simpa [genMap] using h.cInv_mul_c
    · cases g with
      | E m => simpa [genMap] using h.c_comm_e m
      | F m => simpa [genMap] using h.c_comm_f m
      | KPos r => simpa [genMap] using h.c_comm_kPos r
      | KNeg r => simpa [genMap] using h.c_comm_kNeg r
      | C => rfl
      | CInv => simpa [genMap] using h.c_mul_cInv.trans h.cInv_mul_c.symm
    · simpa [genMap] using h.kPlus_mul_kMinus
    · simpa [genMap] using h.kMinus_mul_kPlus
    · cases g with
      | E m => simpa [genMap] using h.kPlus_comm_e m
      | F m => simpa [genMap] using h.kPlus_comm_f m
      | KPos r => simpa [genMap] using h.kPlus_comm_kPos r
      | KNeg r => simpa [genMap] using h.kPlus_comm_kNeg r
      | C => simpa [genMap] using (h.c_comm_kPos 0).symm
      | CInv => simpa [genMap] using (h.cInv_comm_kPos 0).symm
    · simpa [genMap] using h.kPos_comm r s
    · simpa [genMap] using h.kNeg_comm r s
    · simpa [genMap] using h.e_e m n
    · simpa [genMap] using h.f_f m n
    · simpa [genMap, map_zPowPair (FreeAlgebra.lift R (genMap e f kPos kNeg c cInv)),
        map_modeExt (FreeAlgebra.lift R (genMap e f kPos kNeg c cInv)),
        Function.comp_def] using h.kNeg_kPos r s
    · simpa [genMap, map_modeExt (FreeAlgebra.lift R (genMap e f kPos kNeg c cInv)),
        Function.comp_def] using h.kPos_e m n
    · simpa [genMap, map_zPowPair (FreeAlgebra.lift R (genMap e f kPos kNeg c cInv)),
        map_modeExt (FreeAlgebra.lift R (genMap e f kPos kNeg c cInv)),
        Function.comp_def] using h.kNeg_e r n
    · simpa [genMap, map_zPowPair (FreeAlgebra.lift R (genMap e f kPos kNeg c cInv)),
        map_modeExt (FreeAlgebra.lift R (genMap e f kPos kNeg c cInv)),
        Function.comp_def] using h.kPos_f m n
    · simpa [genMap, map_modeExt (FreeAlgebra.lift R (genMap e f kPos kNeg c cInv)),
        Function.comp_def] using h.kNeg_f r n
    · simpa [genMap, Ring.lie_def,
        map_eFBracketVal (FreeAlgebra.lift R (genMap e f kPos kNeg c cInv)),
        Function.comp_def] using h.e_f m n
    · simpa [genMap, map_serreSum (FreeAlgebra.lift R (genMap e f kPos kNeg c cInv)),
        Function.comp_def] using h.serre_e m₁ m₂ m₃
    · simpa [genMap, map_serreSum (FreeAlgebra.lift R (genMap e f kPos kNeg c cInv)),
        Function.comp_def] using h.serre_f m₁ m₂ m₃⟩

section LiftSimp

variable {A : Type*} [Ring A] [Algebra R A] {e f : ℤ → A} {kPos kNeg : ℕ → A} {c cInv : A}
variable (h : IsRealization q₁ q₂ q₃ gTilde e f kPos kNeg c cInv)

private lemma lift_genElem (g : Gen) :
    lift h (genElem R q₁ q₂ q₃ gTilde g) = genMap e f kPos kNeg c cInv g :=
  (RingQuot.liftAlgHom_mkAlgHom_apply R _ _ _).trans (FreeAlgebra.lift_ι_apply _ g)

@[simp] lemma lift_eGen (m : ℤ) : lift h (eGen m) = e m := lift_genElem h (Gen.E m)

@[simp] lemma lift_fGen (n : ℤ) : lift h (fGen n) = f n := lift_genElem h (Gen.F n)

@[simp] lemma lift_kPosGen (r : ℕ) : lift h (kPosGen r) = kPos r := lift_genElem h (Gen.KPos r)

@[simp] lemma lift_kNegGen (r : ℕ) : lift h (kNegGen r) = kNeg r := lift_genElem h (Gen.KNeg r)

@[simp] lemma lift_cGen : lift h cGen = c := lift_genElem h Gen.C

@[simp] lemma lift_cInvGen : lift h cInvGen = cInv := lift_genElem h Gen.CInv

@[simp] lemma lift_cZPow (k : ℤ) : lift h (cZPow k) = zPowPair c cInv k := by
  rw [cZPow_def, map_zPowPair (lift h), lift_cGen, lift_cInvGen]

end LiftSimp

/-- The generators `genElem g` generate `ToroidalAlgebra R q₁ q₂ q₃ gTilde` as an `R`-algebra. -/
theorem adjoin_generators_eq_top :
    Algebra.adjoin R (Set.range (genElem R q₁ q₂ q₃ gTilde)) = ⊤ := by
  rw [eq_top_iff]; rintro x -
  rcases mkAlgHom_surjective (R := R) (q₁ := q₁) (q₂ := q₂) (q₃ := q₃) (gTilde := gTilde) x with
    ⟨y, rfl⟩
  let S := Algebra.adjoin R (Set.range (genElem R q₁ q₂ q₃ gTilde))
  induction y using FreeAlgebra.induction with
  | grade0 r => rw [AlgHom.commutes]; exact S.algebraMap_mem r
  | grade1 g => exact Algebra.subset_adjoin ⟨g, rfl⟩
  | add _ _ ha hb => rw [map_add]; exact S.add_mem ha hb
  | mul _ _ ha hb => rw [map_mul]; exact S.mul_mem ha hb

/-- Two `R`-algebra homomorphisms out of `ToroidalAlgebra` agree iff they agree on all
generators `E, F, KPos, KNeg, C, CInv`. -/
@[ext] theorem algHom_ext {A : Type*} [Ring A] [Algebra R A]
    {φ ψ : ToroidalAlgebra R q₁ q₂ q₃ gTilde →ₐ[R] A}
    (he : ∀ m : ℤ, φ (eGen m) = ψ (eGen m)) (hf : ∀ n : ℤ, φ (fGen n) = ψ (fGen n))
    (hkPos : ∀ r : ℕ, φ (kPosGen r) = ψ (kPosGen r))
    (hkNeg : ∀ r : ℕ, φ (kNegGen r) = ψ (kNegGen r))
    (hc : φ cGen = ψ cGen) (hcInv : φ cInvGen = ψ cInvGen) : φ = ψ := by
  apply AlgHom.ext_of_adjoin_eq_top adjoin_generators_eq_top
  rintro _ ⟨g, rfl⟩
  cases g with
  | E m => exact he m
  | F n => exact hf n
  | KPos r => exact hkPos r
  | KNeg r => exact hkNeg r
  | C => exact hc
  | CInv => exact hcInv

/-- Uniqueness of `ToroidalAlgebra.lift`. -/
theorem lift_unique {A : Type*} [Ring A] [Algebra R A] {e f : ℤ → A} {kPos kNeg : ℕ → A}
    {c cInv : A} (h : IsRealization q₁ q₂ q₃ gTilde e f kPos kNeg c cInv)
    {φ : ToroidalAlgebra R q₁ q₂ q₃ gTilde →ₐ[R] A}
    (he : ∀ m : ℤ, φ (eGen m) = e m) (hf : ∀ n : ℤ, φ (fGen n) = f n)
    (hkPos : ∀ r : ℕ, φ (kPosGen r) = kPos r) (hkNeg : ∀ r : ℕ, φ (kNegGen r) = kNeg r)
    (hc : φ cGen = c) (hcInv : φ cInvGen = cInv) : φ = lift h :=
  algHom_ext (fun m ↦ (he m).trans (lift_eGen h m).symm)
    (fun n ↦ (hf n).trans (lift_fGen h n).symm) (fun r ↦ (hkPos r).trans (lift_kPosGen h r).symm)
    (fun r ↦ (hkNeg r).trans (lift_kNegGen h r).symm)
    (hc.trans (lift_cGen h).symm) (hcInv.trans (lift_cInvGen h).symm)

private lemma mem_center_of_comm_gen (z : ToroidalAlgebra R q₁ q₂ q₃ gTilde)
    (hz : ∀ g : Gen, genElem R q₁ q₂ q₃ gTilde g * z = z * genElem R q₁ q₂ q₃ gTilde g) :
    z ∈ Subalgebra.center R _ := by
  rw [Subalgebra.mem_center_iff]; intro x
  rcases mkAlgHom_surjective (R := R) (q₁ := q₁) (q₂ := q₂) (q₃ := q₃) (gTilde := gTilde) x with
    ⟨y, rfl⟩
  induction y using FreeAlgebra.induction with
  | grade0 r => rw [AlgHom.commutes]; exact Algebra.commutes r z
  | grade1 g => exact hz g
  | add _ _ ha hb => rw [map_add, mul_add, add_mul, ha, hb]
  | mul _ _ ha hb => rw [map_mul, mul_assoc, hb, ← mul_assoc, ha, mul_assoc]

theorem cGen_mem_center :
    (cGen : ToroidalAlgebra R q₁ q₂ q₃ gTilde) ∈ Subalgebra.center R _ := by
  let h := isRealization_generators (R := R) (q₁ := q₁) (q₂ := q₂) (q₃ := q₃) (gTilde := gTilde)
  refine mem_center_of_comm_gen cGen (fun g ↦ match g with
    | .E m => (h.c_comm_e m).symm
    | .F n => (h.c_comm_f n).symm
    | .KPos r => (h.c_comm_kPos r).symm
    | .KNeg r => (h.c_comm_kNeg r).symm
    | .C => rfl
    | .CInv => h.cInv_mul_c.trans h.c_mul_cInv.symm)

theorem cInvGen_mem_center :
    (cInvGen : ToroidalAlgebra R q₁ q₂ q₃ gTilde) ∈ Subalgebra.center R _ := by
  rw [Subalgebra.mem_center_iff]; intro x
  have hc := (Subalgebra.mem_center_iff.mp
    (cGen_mem_center (R := R) (q₁ := q₁) (q₂ := q₂) (q₃ := q₃) (gTilde := gTilde))) x
  let h := isRealization_generators (R := R) (q₁ := q₁) (q₂ := q₂) (q₃ := q₃) (gTilde := gTilde)
  exact (IsRealization.inv_comm h.c_mul_cInv h.cInv_mul_c hc.symm).symm

theorem cZPow_mem_center (k : ℤ) :
    (cZPow k : ToroidalAlgebra R q₁ q₂ q₃ gTilde) ∈ Subalgebra.center R _ := by
  rw [cZPow_def, zPowPair_def]; split_ifs
  · exact Subalgebra.pow_mem _ cGen_mem_center _
  · exact Subalgebra.pow_mem _ cInvGen_mem_center _

theorem kPlusGen_mem_center :
    (kPlusGen : ToroidalAlgebra R q₁ q₂ q₃ gTilde) ∈ Subalgebra.center R _ := by
  let h := isRealization_generators (R := R) (q₁ := q₁) (q₂ := q₂) (q₃ := q₃) (gTilde := gTilde)
  refine mem_center_of_comm_gen kPlusGen (fun g ↦ match g with
    | .E m => (h.kPlus_comm_e m).symm
    | .F n => (h.kPlus_comm_f n).symm
    | .KPos r => (h.kPlus_comm_kPos r).symm
    | .KNeg r => (h.kPlus_comm_kNeg r).symm
    | .C => h.c_comm_kPos 0
    | .CInv => h.cInv_comm_kPos 0)

theorem kMinusGen_mem_center :
    (kMinusGen : ToroidalAlgebra R q₁ q₂ q₃ gTilde) ∈ Subalgebra.center R _ := by
  rw [Subalgebra.mem_center_iff]; intro x
  have hk := (Subalgebra.mem_center_iff.mp
    (kPlusGen_mem_center (R := R) (q₁ := q₁) (q₂ := q₂) (q₃ := q₃) (gTilde := gTilde))) x
  let h := isRealization_generators (R := R) (q₁ := q₁) (q₂ := q₂) (q₃ := q₃) (gTilde := gTilde)
  exact (IsRealization.inv_comm h.kPlus_mul_kMinus h.kMinus_mul_kPlus hk.symm).symm

@[simp] lemma cZPow_add (m n : ℤ) :
    (cZPow (m + n) : ToroidalAlgebra R q₁ q₂ q₃ gTilde) = cZPow m * cZPow n :=
  let h := isRealization_generators (R := R) (q₁ := q₁) (q₂ := q₂) (q₃ := q₃) (gTilde := gTilde)
  zPowPair_add h.c_mul_cInv h.cInv_mul_c m n

theorem kPosGen_one_kNegGen_one :
    ⁅(kPosGen 1 : ToroidalAlgebra R q₁ q₂ q₃ gTilde), kNegGen 1⁆ =
      -kappa q₁ q₂ q₃ 1 • ((cGen : ToroidalAlgebra R q₁ q₂ q₃ gTilde) - cInvGen) :=
  (isRealization_generators (R := R) (q₁ := q₁) (q₂ := q₂) (q₃ := q₃)
    (gTilde := gTilde)).kPos_one_kNeg_one

theorem kPosGen_one_eGen (n : ℤ) :
    ⁅(kPosGen 1 : ToroidalAlgebra R q₁ q₂ q₃ gTilde), eGen n⁆ =
      kappa q₁ q₂ q₃ 1 • ((kPlusGen : ToroidalAlgebra R q₁ q₂ q₃ gTilde) * eGen (n + 1)) :=
  (isRealization_generators (R := R) (q₁ := q₁) (q₂ := q₂) (q₃ := q₃)
    (gTilde := gTilde)).kPos_one_e n

theorem kNegGen_one_eGen (n : ℤ) :
    ⁅(kNegGen 1 : ToroidalAlgebra R q₁ q₂ q₃ gTilde), eGen n⁆ =
      -kappa q₁ q₂ q₃ 1 •
        ((cInvGen : ToroidalAlgebra R q₁ q₂ q₃ gTilde) * kMinusGen * eGen (n - 1)) :=
  (isRealization_generators (R := R) (q₁ := q₁) (q₂ := q₂) (q₃ := q₃)
    (gTilde := gTilde)).kNeg_one_e n

theorem kPosGen_one_fGen (n : ℤ) :
    ⁅(kPosGen 1 : ToroidalAlgebra R q₁ q₂ q₃ gTilde), fGen n⁆ =
      -kappa q₁ q₂ q₃ 1 •
        ((cGen : ToroidalAlgebra R q₁ q₂ q₃ gTilde) * kPlusGen * fGen (n + 1)) :=
  (isRealization_generators (R := R) (q₁ := q₁) (q₂ := q₂) (q₃ := q₃)
    (gTilde := gTilde)).kPos_one_f n

theorem kNegGen_one_fGen (n : ℤ) :
    ⁅(kNegGen 1 : ToroidalAlgebra R q₁ q₂ q₃ gTilde), fGen n⁆ =
      kappa q₁ q₂ q₃ 1 • ((kMinusGen : ToroidalAlgebra R q₁ q₂ q₃ gTilde) * fGen (n - 1)) :=
  (isRealization_generators (R := R) (q₁ := q₁) (q₂ := q₂) (q₃ := q₃)
    (gTilde := gTilde)).kNeg_one_f n

end AlgebraAPI

end RingQuotPresentation

end Presentation

end QuantumToroidalGl1

