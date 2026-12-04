module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose

import Mathlib.Tactic

/-!
# Unit Quaternions, `SU(2)` Matrix Isomorphism, `SO(3)` Action, and Balanced Commutator

This module formalizes the unit-quaternion group `PaperLib.Quantum.UnitQuat` (`S³ ⊂ ℝ⁴`), its
bi-invariant Euclidean metric `qdist`, its isometric isomorphism `toMat` onto `2 × 2` complex
unitary matrices of determinant `1` (`SU(2)`), its double-cover `SO(3)` action `conjVec` on `ℝ³`,
exact `Z-X-Z` Euler factorization, and the exact balanced group-commutator factorization
`u = v * w * v⁻¹ * w⁻¹` for `u` near `1`, under standard Lean axioms.

## Main definitions

* `PaperLib.Quantum.UnitQuat`: unit quaternions `(x0, x1, x2, x3)` with
  `x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2 = 1`.
* `PaperLib.Quantum.UnitQuat.qdist`, `PaperLib.Quantum.UnitQuat.qdistSq`: bi-invariant Euclidean
  distance and squared distance on `UnitQuat`.
* `PaperLib.Quantum.UnitQuat.toMat`: `2 × 2` complex matrix representation
  `[[x0 + i x3, x2 + i x1], [-x2 + i x1, x0 - i x3]]`.
* `PaperLib.Quantum.UnitQuat.rotAxis`, `PaperLib.Quantum.UnitQuat.conjVec`: axis-angle `SU(2)`
  rotations and adjoint `SO(3)` action on `ℝ × ℝ × ℝ`.

## Main results

* `PaperLib.Quantum.UnitQuat.exists_of_unitary_det_one`: every `2 × 2` unitary matrix of
  determinant `1` arises from a `UnitQuat`.
* `PaperLib.Quantum.UnitQuat.norm_sq_sub_toMat_mulVec`: `toMat` is an exact operator-norm isometry
  with respect to `qdist`.
* `PaperLib.Quantum.UnitQuat.exists_conjVec_ortho_pair`: `SO(3)` frame transitivity on pairs of
  orthogonal unit vectors in `ℝ³`.
* `PaperLib.Quantum.UnitQuat.exists_euler_zxz`: exact `Z-X-Z` Euler factorization in `UnitQuat`.
* `PaperLib.Quantum.UnitQuat.exists_commutator`: exact balanced group-commutator factorization
  `u = v * w * v⁻¹ * w⁻¹` for `qdist u 1 ≤ 1` with `qdist v 1, qdist w 1 ≤ √(qdist u 1)`.

## References

* C. M. Dawson and M. A. Nielsen, *The Solovay–Kitaev algorithm*, Quantum Information & Computation
  6(1) (2006), 81–95, doi:10.26421/QIC6.1-6.
* M. A. Nielsen and I. L. Chuang, *Quantum Computation and Quantum Information*, Cambridge
  University Press, 2010, ISBN 978-1-107-00217-3.
-/

public section

namespace PaperLib.Quantum

/-- A **unit quaternion** `(x0, x1, x2, x3) ∈ S³ ⊂ ℝ⁴`, parameterizing `SU(2)`. -/
@[ext]
structure UnitQuat where
  /-- Real scalar component. -/
  x0 : ℝ
  /-- First imaginary component (`i σ₁`). -/
  x1 : ℝ
  /-- Second imaginary component (`i σ₂`). -/
  x2 : ℝ
  /-- Third imaginary component (`i σ₃`). -/
  x3 : ℝ
  /-- Unit Euclidean norm `x0² + x1² + x2² + x3² = 1`. -/
  norm_sq : x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2 = 1

namespace UnitQuat

/-- Identity unit quaternion `(1, 0, 0, 0)`. -/
def one : UnitQuat where
  x0 := 1
  x1 := 0
  x2 := 0
  x3 := 0
  norm_sq := by norm_num

instance : One UnitQuat := ⟨one⟩

/-- `x0` coordinate of `(1 : UnitQuat)`. -/
@[simp]
theorem one_x0 : (1 : UnitQuat).x0 = 1 := by
  change one.x0 = 1
  unfold one
  rfl

/-- `x1` coordinate of `(1 : UnitQuat)`. -/
@[simp]
theorem one_x1 : (1 : UnitQuat).x1 = 0 := by
  change one.x1 = 0
  unfold one
  rfl

/-- `x2` coordinate of `(1 : UnitQuat)`. -/
@[simp]
theorem one_x2 : (1 : UnitQuat).x2 = 0 := by
  change one.x2 = 0
  unfold one
  rfl

/-- `x3` coordinate of `(1 : UnitQuat)`. -/
@[simp]
theorem one_x3 : (1 : UnitQuat).x3 = 0 := by
  change one.x3 = 0
  unfold one
  rfl

/-- Coordinates of `(1 : UnitQuat)`. -/
theorem one_coords :
    (1 : UnitQuat).x0 = 1 ∧ (1 : UnitQuat).x1 = 0 ∧
      (1 : UnitQuat).x2 = 0 ∧ (1 : UnitQuat).x3 = 0 :=
  ⟨one_x0, one_x1, one_x2, one_x3⟩

/-- Inverse (conjugate) unit quaternion `(x0, -x1, -x2, -x3)`. -/
def inv (q : UnitQuat) : UnitQuat where
  x0 := q.x0
  x1 := -q.x1
  x2 := -q.x2
  x3 := -q.x3
  norm_sq := by linear_combination q.norm_sq

instance : Inv UnitQuat := ⟨inv⟩

/-- `x0` coordinate of `q⁻¹`. -/
@[simp]
theorem inv_x0 (q : UnitQuat) : (q⁻¹).x0 = q.x0 := by
  change (inv q).x0 = q.x0
  unfold inv
  rfl

/-- `x1` coordinate of `q⁻¹`. -/
@[simp]
theorem inv_x1 (q : UnitQuat) : (q⁻¹).x1 = -q.x1 := by
  change (inv q).x1 = -q.x1
  unfold inv
  rfl

/-- `x2` coordinate of `q⁻¹`. -/
@[simp]
theorem inv_x2 (q : UnitQuat) : (q⁻¹).x2 = -q.x2 := by
  change (inv q).x2 = -q.x2
  unfold inv
  rfl

/-- `x3` coordinate of `q⁻¹`. -/
@[simp]
theorem inv_x3 (q : UnitQuat) : (q⁻¹).x3 = -q.x3 := by
  change (inv q).x3 = -q.x3
  unfold inv
  rfl

/-- Product of two unit quaternions, matching `SU(2)` matrix multiplication under `toMat`. -/
def mul (p q : UnitQuat) : UnitQuat where
  x0 := p.x0 * q.x0 - (p.x1 * q.x1 + p.x2 * q.x2 + p.x3 * q.x3)
  x1 := p.x0 * q.x1 + q.x0 * p.x1 - (p.x2 * q.x3 - p.x3 * q.x2)
  x2 := p.x0 * q.x2 + q.x0 * p.x2 - (p.x3 * q.x1 - p.x1 * q.x3)
  x3 := p.x0 * q.x3 + q.x0 * p.x3 - (p.x1 * q.x2 - p.x2 * q.x1)
  norm_sq := by
    calc (p.x0 * q.x0 - (p.x1 * q.x1 + p.x2 * q.x2 + p.x3 * q.x3)) ^ 2 +
          (p.x0 * q.x1 + q.x0 * p.x1 - (p.x2 * q.x3 - p.x3 * q.x2)) ^ 2 +
          (p.x0 * q.x2 + q.x0 * p.x2 - (p.x3 * q.x1 - p.x1 * q.x3)) ^ 2 +
          (p.x0 * q.x3 + q.x0 * p.x3 - (p.x1 * q.x2 - p.x2 * q.x1)) ^ 2
        = (p.x0 ^ 2 + p.x1 ^ 2 + p.x2 ^ 2 + p.x3 ^ 2) *
            (q.x0 ^ 2 + q.x1 ^ 2 + q.x2 ^ 2 + q.x3 ^ 2) := by ring
      _ = 1 := by rw [p.norm_sq, q.norm_sq, mul_one]

instance : Mul UnitQuat := ⟨mul⟩

/-- `x0` coordinate of `p * q`. -/
@[simp]
theorem mul_x0 (p q : UnitQuat) :
    (p * q).x0 = p.x0 * q.x0 - (p.x1 * q.x1 + p.x2 * q.x2 + p.x3 * q.x3) := by
  change (mul p q).x0 = _
  unfold mul
  rfl

/-- `x1` coordinate of `p * q`. -/
@[simp]
theorem mul_x1 (p q : UnitQuat) :
    (p * q).x1 = p.x0 * q.x1 + q.x0 * p.x1 - (p.x2 * q.x3 - p.x3 * q.x2) := by
  change (mul p q).x1 = _
  unfold mul
  rfl

/-- `x2` coordinate of `p * q`. -/
@[simp]
theorem mul_x2 (p q : UnitQuat) :
    (p * q).x2 = p.x0 * q.x2 + q.x0 * p.x2 - (p.x3 * q.x1 - p.x1 * q.x3) := by
  change (mul p q).x2 = _
  unfold mul
  rfl

/-- `x3` coordinate of `p * q`. -/
@[simp]
theorem mul_x3 (p q : UnitQuat) :
    (p * q).x3 = p.x0 * q.x3 + q.x0 * p.x3 - (p.x1 * q.x2 - p.x2 * q.x1) := by
  change (mul p q).x3 = _
  unfold mul
  rfl

/-- Coordinates of `p * q`. -/
theorem mul_coords (p q : UnitQuat) :
    (p * q).x0 = p.x0 * q.x0 - (p.x1 * q.x1 + p.x2 * q.x2 + p.x3 * q.x3) ∧
    (p * q).x1 = p.x0 * q.x1 + q.x0 * p.x1 - (p.x2 * q.x3 - p.x3 * q.x2) ∧
    (p * q).x2 = p.x0 * q.x2 + q.x0 * p.x2 - (p.x3 * q.x1 - p.x1 * q.x3) ∧
    (p * q).x3 = p.x0 * q.x3 + q.x0 * p.x3 - (p.x1 * q.x2 - p.x2 * q.x1) :=
  ⟨mul_x0 p q, mul_x1 p q, mul_x2 p q, mul_x3 p q⟩

instance : Group UnitQuat where
  mul_assoc a b c := by
    ext <;> simp only [mul_x0, mul_x1, mul_x2, mul_x3] <;> ring
  one_mul a := by
    ext <;> simp only [mul_x0, mul_x1, mul_x2, mul_x3, one_x0, one_x1, one_x2, one_x3] <;> ring
  mul_one a := by
    ext <;> simp only [mul_x0, mul_x1, mul_x2, mul_x3, one_x0, one_x1, one_x2, one_x3] <;> ring
  inv_mul_cancel a := by
    ext <;> simp only [mul_x0, mul_x1, mul_x2, mul_x3, inv_x0, inv_x1, inv_x2, inv_x3,
      one_x0, one_x1, one_x2, one_x3]
    · linear_combination a.norm_sq
    · ring
    · ring
    · ring

/-- Coordinate bounds `|q.x_i| ≤ 1` for every `q : UnitQuat`. -/
theorem abs_coords_le_one (q : UnitQuat) :
    |q.x0| ≤ 1 ∧ |q.x1| ≤ 1 ∧ |q.x2| ≤ 1 ∧ |q.x3| ≤ 1 := by
  have h := q.norm_sq
  refine ⟨abs_le.mpr ⟨by nlinarith [sq_nonneg q.x1, sq_nonneg q.x2, sq_nonneg q.x3],
      by nlinarith [sq_nonneg q.x1, sq_nonneg q.x2, sq_nonneg q.x3]⟩,
    abs_le.mpr ⟨by nlinarith [sq_nonneg q.x0, sq_nonneg q.x2, sq_nonneg q.x3],
      by nlinarith [sq_nonneg q.x0, sq_nonneg q.x2, sq_nonneg q.x3]⟩,
    abs_le.mpr ⟨by nlinarith [sq_nonneg q.x0, sq_nonneg q.x1, sq_nonneg q.x3],
      by nlinarith [sq_nonneg q.x0, sq_nonneg q.x1, sq_nonneg q.x3]⟩,
    abs_le.mpr ⟨by nlinarith [sq_nonneg q.x0, sq_nonneg q.x1, sq_nonneg q.x2],
      by nlinarith [sq_nonneg q.x0, sq_nonneg q.x1, sq_nonneg q.x2]⟩⟩

/-- Squared Euclidean distance on `UnitQuat`. -/
def qdistSq (p q : UnitQuat) : ℝ :=
  (p.x0 - q.x0) ^ 2 + (p.x1 - q.x1) ^ 2 + (p.x2 - q.x2) ^ 2 + (p.x3 - q.x3) ^ 2

/-- Bi-invariant Euclidean distance on `UnitQuat`. -/
noncomputable def qdist (p q : UnitQuat) : ℝ :=
  Real.sqrt (qdistSq p q)

/-- Explicit coordinate formula for `qdist p q`. -/
theorem qdist_eq_sqrt (p q : UnitQuat) :
    p.qdist q = Real.sqrt
      ((p.x0 - q.x0) ^ 2 + (p.x1 - q.x1) ^ 2 + (p.x2 - q.x2) ^ 2 + (p.x3 - q.x3) ^ 2) := by
  unfold qdist qdistSq
  rfl

/-- `qdist` is nonnegative. -/
theorem qdist_nonneg (p q : UnitQuat) : 0 ≤ qdist p q :=
  Real.sqrt_nonneg _

/-- `qdist p p = 0`. -/
@[simp]
theorem qdist_self (p : UnitQuat) : qdist p p = 0 := by
  simp [qdist, qdistSq]

/-- Symmetry of `qdist`. -/
theorem qdist_comm (p q : UnitQuat) : qdist p q = qdist q p := by
  unfold qdist qdistSq
  congr 1
  ring

/-- Formula `qdistSq p q = 2 * (1 - (p · q))`. -/
theorem qdistSq_eq (p q : UnitQuat) :
    qdistSq p q = 2 * (1 - (p.x0 * q.x0 + p.x1 * q.x1 + p.x2 * q.x2 + p.x3 * q.x3)) := by
  unfold qdistSq
  linear_combination p.norm_sq + q.norm_sq

/-- Formula `qdistSq p 1 = 2 * (1 - p.x0)`. -/
theorem qdistSq_one (p : UnitQuat) : qdistSq p 1 = 2 * (1 - p.x0) := by
  rw [qdistSq_eq]
  change 2 * (1 - (p.x0 * 1 + p.x1 * 0 + p.x2 * 0 + p.x3 * 0)) = _
  ring

/-- Left invariance of `qdist`. -/
theorem qdist_mul_left (r p q : UnitQuat) : qdist (r * p) (r * q) = qdist p q := by
  unfold qdist
  congr 1
  unfold qdistSq
  simp only [mul_x0, mul_x1, mul_x2, mul_x3]
  calc _ = (r.x0 ^ 2 + r.x1 ^ 2 + r.x2 ^ 2 + r.x3 ^ 2) *
          ((p.x0 - q.x0) ^ 2 + (p.x1 - q.x1) ^ 2 + (p.x2 - q.x2) ^ 2 + (p.x3 - q.x3) ^ 2) := by
        ring
    _ = (p.x0 - q.x0) ^ 2 + (p.x1 - q.x1) ^ 2 + (p.x2 - q.x2) ^ 2 + (p.x3 - q.x3) ^ 2 := by
        rw [r.norm_sq, one_mul]

/-- Right invariance of `qdist`. -/
theorem qdist_mul_right (p q r : UnitQuat) : qdist (p * r) (q * r) = qdist p q := by
  unfold qdist
  congr 1
  unfold qdistSq
  simp only [mul_x0, mul_x1, mul_x2, mul_x3]
  calc _ = (r.x0 ^ 2 + r.x1 ^ 2 + r.x2 ^ 2 + r.x3 ^ 2) *
          ((p.x0 - q.x0) ^ 2 + (p.x1 - q.x1) ^ 2 + (p.x2 - q.x2) ^ 2 + (p.x3 - q.x3) ^ 2) := by
        ring
    _ = (p.x0 - q.x0) ^ 2 + (p.x1 - q.x1) ^ 2 + (p.x2 - q.x2) ^ 2 + (p.x3 - q.x3) ^ 2 := by
        rw [r.norm_sq, one_mul]

/-- Inversion preserves `qdist`. -/
theorem qdist_inv (p q : UnitQuat) : qdist p⁻¹ q⁻¹ = qdist p q := by
  have h1 := qdist_mul_left p p⁻¹ q⁻¹
  rw [mul_inv_cancel] at h1
  have h2 := qdist_mul_right 1 (p * q⁻¹) q
  simp only [one_mul, mul_assoc, inv_mul_cancel, mul_one] at h2
  rw [← h1, ← h2, qdist_comm]

/-- Triangle inequality for `qdist`. -/
theorem qdist_triangle (p q r : UnitQuat) : qdist p r ≤ qdist p q + qdist q r := by
  have hnn : 0 ≤ qdist p q + qdist q r := add_nonneg (qdist_nonneg p q) (qdist_nonneg q r)
  rw [← Real.sqrt_sq hnn]
  refine Real.sqrt_le_sqrt ?_
  have ha0 : 0 ≤ qdistSq p q := by unfold qdistSq; positivity
  have hb0 : 0 ≤ qdistSq q r := by unfold qdistSq; positivity
  rw [add_sq, qdist, qdist, Real.sq_sqrt ha0, Real.sq_sqrt hb0]
  set a0 := p.x0 - q.x0; set a1 := p.x1 - q.x1; set a2 := p.x2 - q.x2; set a3 := p.x3 - q.x3
  set b0 := q.x0 - r.x0; set b1 := q.x1 - r.x1; set b2 := q.x2 - r.x2; set b3 := q.x3 - r.x3
  have hexp : qdistSq p r =
      qdistSq p q + qdistSq q r + 2 * (a0 * b0 + a1 * b1 + a2 * b2 + a3 * b3) := by
    unfold qdistSq; dsimp [a0, a1, a2, a3, b0, b1, b2, b3]; ring
  rw [hexp]
  have hcs : a0 * b0 + a1 * b1 + a2 * b2 + a3 * b3 ≤
      Real.sqrt (qdistSq p q) * Real.sqrt (qdistSq q r) := by
    by_cases hneg : a0 * b0 + a1 * b1 + a2 * b2 + a3 * b3 ≤ 0
    · exact hneg.trans (by positivity)
    · push Not at hneg
      rw [← Real.sqrt_sq hneg.le, ← Real.sqrt_mul ha0]
      refine Real.sqrt_le_sqrt ?_
      have hlag : qdistSq p q * qdistSq q r - (a0 * b0 + a1 * b1 + a2 * b2 + a3 * b3) ^ 2 =
          (a0 * b1 - a1 * b0) ^ 2 + (a0 * b2 - a2 * b0) ^ 2 + (a0 * b3 - a3 * b0) ^ 2 +
          (a1 * b2 - a2 * b1) ^ 2 + (a1 * b3 - a3 * b1) ^ 2 + (a2 * b3 - a3 * b2) ^ 2 := by
        unfold qdistSq; ring
      linarith [sq_nonneg (a0 * b1 - a1 * b0), sq_nonneg (a0 * b2 - a2 * b0),
        sq_nonneg (a0 * b3 - a3 * b0), sq_nonneg (a1 * b2 - a2 * b1),
        sq_nonneg (a1 * b3 - a3 * b1), sq_nonneg (a2 * b3 - a3 * b2)]
  linarith

/-- Product distance bound `qdist (p₁ * p₂) (q₁ * q₂) ≤ qdist p₁ q₁ + qdist p₂ q₂`. -/
theorem qdist_mul_le (p₁ p₂ q₁ q₂ : UnitQuat) :
    qdist (p₁ * p₂) (q₁ * q₂) ≤ qdist p₁ q₁ + qdist p₂ q₂ := by
  calc qdist (p₁ * p₂) (q₁ * q₂)
      ≤ qdist (p₁ * p₂) (q₁ * p₂) + qdist (q₁ * p₂) (q₁ * q₂) := qdist_triangle _ _ _
    _ = qdist p₁ q₁ + qdist p₂ q₂ := by rw [qdist_mul_right, qdist_mul_left]

/-- `2 × 2` complex matrix representation of `q : UnitQuat` in `SU(2)`. -/
def toMat (q : UnitQuat) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(q.x0 : ℂ) + (q.x3 : ℂ) * Complex.I, (q.x2 : ℂ) + (q.x1 : ℂ) * Complex.I;
     -(q.x2 : ℂ) + (q.x1 : ℂ) * Complex.I, (q.x0 : ℂ) - (q.x3 : ℂ) * Complex.I]

/-- Explicit matrix entries of `q.toMat`. -/
theorem toMat_entries (q : UnitQuat) :
    q.toMat 0 0 = (q.x0 : ℂ) + (q.x3 : ℂ) * Complex.I ∧
      q.toMat 0 1 = (q.x2 : ℂ) + (q.x1 : ℂ) * Complex.I ∧
      q.toMat 1 0 = -(q.x2 : ℂ) + (q.x1 : ℂ) * Complex.I ∧
      q.toMat 1 1 = (q.x0 : ℂ) - (q.x3 : ℂ) * Complex.I :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- `toMat 1 = 1`. -/
@[simp]
theorem toMat_one : (1 : UnitQuat).toMat = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [toMat]

/-- `toMat (p * q) = p.toMat * q.toMat`. -/
theorem toMat_mul (p q : UnitQuat) : (p * q).toMat = p.toMat * q.toMat := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [toMat, Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring

/-- `toMat (q⁻¹) = q.toMatᴴ` (conjugate transpose). -/
theorem toMat_inv (q : UnitQuat) : (q⁻¹).toMat = q.toMat.conjTranspose := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [toMat, Matrix.conjTranspose_apply]

/-- `q.toMat` is unitary (`q.toMatᴴ * q.toMat = 1`). -/
theorem conjTranspose_mul_toMat (q : UnitQuat) : q.toMat.conjTranspose * q.toMat = 1 := by
  rw [← toMat_inv, ← toMat_mul, inv_mul_cancel, toMat_one]

/-- Determinant of `q.toMat` equals `1`. -/
theorem det_toMat_eq_one (q : UnitQuat) :
    q.toMat 0 0 * q.toMat 1 1 - q.toMat 0 1 * q.toMat 1 0 = 1 := by
  simp only [toMat, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
  have h : ((q.x0 : ℂ) ^ 2 + (q.x1 : ℂ) ^ 2 + (q.x2 : ℂ) ^ 2 + (q.x3 : ℂ) ^ 2) = 1 := by
    exact_mod_cast q.norm_sq
  calc ((q.x0 : ℂ) + (q.x3 : ℂ) * Complex.I) * ((q.x0 : ℂ) - (q.x3 : ℂ) * Complex.I) -
        ((q.x2 : ℂ) + (q.x1 : ℂ) * Complex.I) * (-(q.x2 : ℂ) + (q.x1 : ℂ) * Complex.I)
      = (q.x0 : ℂ) ^ 2 + (q.x1 : ℂ) ^ 2 + (q.x2 : ℂ) ^ 2 + (q.x3 : ℂ) ^ 2 := by
        ring_nf; simp [Complex.I_sq]; ring
    _ = 1 := h

/-- Exact norm identity for `(p.toMat - q.toMat)` acting on `(v₀, v₁) ∈ ℂ²`:
`‖((p.toMat - q.toMat) v)₀‖² + ‖((p.toMat - q.toMat) v)₁‖² = qdist p q ^ 2 * (‖v₀‖² + ‖v₁‖²)`. -/
theorem norm_sq_sub_toMat_mulVec (p q : UnitQuat) (v₀ v₁ : ℂ) :
    ‖((p.toMat 0 0 - q.toMat 0 0) * v₀ + (p.toMat 0 1 - q.toMat 0 1) * v₁)‖ ^ 2 +
      ‖((p.toMat 1 0 - q.toMat 1 0) * v₀ + (p.toMat 1 1 - q.toMat 1 1) * v₁)‖ ^ 2 =
      qdist p q ^ 2 * (‖v₀‖ ^ 2 + ‖v₁‖ ^ 2) := by
  have ha0 : 0 ≤ qdistSq p q := by unfold qdistSq; positivity
  rw [qdist, Real.sq_sqrt ha0]
  simp only [Complex.sq_norm, Complex.normSq_apply, toMat, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one]
  simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.neg_re, Complex.neg_im, qdistSq]
  ring

/-- Every `2 × 2` complex matrix `M` satisfying `Mᴴ * M = 1` and `M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1`
equals `q.toMat` for some `q : UnitQuat`. -/
theorem exists_of_unitary_det_one (M : Matrix (Fin 2) (Fin 2) ℂ)
    (hunit : M.conjTranspose * M = 1)
    (hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1) :
    ∃ q : UnitQuat, q.toMat = M := by
  have h00 : star (M 0 0) * M 0 0 + star (M 1 0) * M 1 0 = 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hunit 0) 0
  have h01 : star (M 0 0) * M 0 1 + star (M 1 0) * M 1 1 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hunit 0) 1
  have h11_u : star (M 0 1) * M 0 1 + star (M 1 1) * M 1 1 = 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hunit 1) 1
  have h11_eq : M 1 1 = star (M 0 0) := by
    calc M 1 1 = M 1 1 * (star (M 0 0) * M 0 0 + star (M 1 0) * M 1 0) := by rw [h00, mul_one]
      _ = star (M 0 0) * (M 0 0 * M 1 1 - M 0 1 * M 1 0) +
            M 1 0 * (star (M 0 0) * M 0 1 + star (M 1 0) * M 1 1) := by ring
      _ = star (M 0 0) := by rw [hdet, h01]; ring
  have h10_eq : M 1 0 = -star (M 0 1) := by
    by_cases hM00 : M 0 0 = 0
    · have hM11 : M 1 1 = 0 := by rw [h11_eq, hM00, star_zero]
      rw [hM00, hM11, mul_zero, zero_sub] at hdet
      have hdet' : -M 0 1 * M 1 0 = 1 := by linear_combination hdet
      rw [hM11, star_zero, zero_mul, add_zero] at h11_u
      calc M 1 0 = (star (M 0 1) * M 0 1) * M 1 0 := by rw [h11_u, one_mul]
        _ = -star (M 0 1) * (-M 0 1 * M 1 0) := by ring
        _ = -star (M 0 1) := by rw [hdet', mul_one]
    · have hconj : M 0 0 * (star (M 0 1) + M 1 0) = 0 := by
        have hc : star (star (M 0 0) * M 0 1 + star (M 1 0) * M 1 1) = 0 := by rw [h01, star_zero]
        simp only [star_add, star_mul', h11_eq, star_star] at hc
        linear_combination hc
      have hsum := (mul_eq_zero.mp hconj).resolve_left hM00
      linear_combination hsum
  have hnorm : (M 0 0).re ^ 2 + (M 0 1).im ^ 2 + (M 0 1).re ^ 2 + (M 0 0).im ^ 2 = 1 := by
    have hre := congrArg Complex.re h00
    rw [h10_eq] at hre
    simp only [RCLike.star_def, Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im,
      Complex.neg_re, Complex.neg_im, Complex.one_re] at hre
    nlinarith
  refine ⟨⟨(M 0 0).re, (M 0 1).im, (M 0 1).re, (M 0 0).im, hnorm⟩, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j
  · simp [toMat, Complex.re_add_im]
  · simp [toMat, add_comm, Complex.re_add_im]
  · rw [Fin.zero_eta, Fin.mk_one, h10_eq]
    apply Complex.ext <;> simp [toMat]
  · rw [Fin.mk_one, h11_eq]
    apply Complex.ext <;> simp [toMat]

/-! ### `SO(3)` Conjugation, Exact Euler Factorization, and Balanced Commutator -/

/-- Standard Euclidean dot product on `ℝ × ℝ × ℝ`. -/
@[expose]
def dot3 (u v : ℝ × ℝ × ℝ) : ℝ :=
  u.1 * v.1 + u.2.1 * v.2.1 + u.2.2 * v.2.2

/-- Squared Euclidean norm on `ℝ × ℝ × ℝ`. -/
@[expose]
def normSq3 (u : ℝ × ℝ × ℝ) : ℝ :=
  u.1 ^ 2 + u.2.1 ^ 2 + u.2.2 ^ 2

private def cross3 (u v : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (u.2.1 * v.2.2 - u.2.2 * v.2.1,
   u.2.2 * v.1 - u.1 * v.2.2,
   u.1 * v.2.1 - u.2.1 * v.1)

/-- Axis-angle `UnitQuat` `(a, b • n)` for unit vector `n` (`normSq3 n = 1`) and `a² + b² = 1`. -/
def rotAxis (n : ℝ × ℝ × ℝ) (hn : normSq3 n = 1) (a b : ℝ)
    (hab : a ^ 2 + b ^ 2 = 1) : UnitQuat where
  x0 := a
  x1 := b * n.1
  x2 := b * n.2.1
  x3 := b * n.2.2
  norm_sq := by
    unfold normSq3 at hn
    calc a ^ 2 + (b * n.1) ^ 2 + (b * n.2.1) ^ 2 + (b * n.2.2) ^ 2
        = a ^ 2 + b ^ 2 * (n.1 ^ 2 + n.2.1 ^ 2 + n.2.2 ^ 2) := by ring
      _ = 1 := by rw [hn, mul_one, hab]

/-- `x0` coordinate of `rotAxis`. -/
@[simp]
theorem rotAxis_x0 (n : ℝ × ℝ × ℝ) (hn : normSq3 n = 1) (a b : ℝ) (hab : a ^ 2 + b ^ 2 = 1) :
    (rotAxis n hn a b hab).x0 = a := by
  unfold rotAxis
  rfl

/-- `x1` coordinate of `rotAxis`. -/
@[simp]
theorem rotAxis_x1 (n : ℝ × ℝ × ℝ) (hn : normSq3 n = 1) (a b : ℝ) (hab : a ^ 2 + b ^ 2 = 1) :
    (rotAxis n hn a b hab).x1 = b * n.1 := by
  unfold rotAxis
  rfl

/-- `x2` coordinate of `rotAxis`. -/
@[simp]
theorem rotAxis_x2 (n : ℝ × ℝ × ℝ) (hn : normSq3 n = 1) (a b : ℝ) (hab : a ^ 2 + b ^ 2 = 1) :
    (rotAxis n hn a b hab).x2 = b * n.2.1 := by
  unfold rotAxis
  rfl

/-- `x3` coordinate of `rotAxis`. -/
@[simp]
theorem rotAxis_x3 (n : ℝ × ℝ × ℝ) (hn : normSq3 n = 1) (a b : ℝ) (hab : a ^ 2 + b ^ 2 = 1) :
    (rotAxis n hn a b hab).x3 = b * n.2.2 := by
  unfold rotAxis
  rfl

/-- Multiplication of two `rotAxis` unit quaternions along the same axis `n`. -/
theorem rotAxis_mul (n : ℝ × ℝ × ℝ) (hn : normSq3 n = 1) {a₁ b₁ a₂ b₂ : ℝ}
    (h₁ : a₁ ^ 2 + b₁ ^ 2 = 1) (h₂ : a₂ ^ 2 + b₂ ^ 2 = 1) :
    rotAxis n hn a₁ b₁ h₁ * rotAxis n hn a₂ b₂ h₂ =
      rotAxis n hn (a₁ * a₂ - b₁ * b₂) (a₁ * b₂ + b₁ * a₂)
        (by linear_combination (a₁ ^ 2 + b₁ ^ 2) * h₂ + h₁) := by
  ext <;> simp only [mul_x0, mul_x1, mul_x2, mul_x3, rotAxis_x0, rotAxis_x1, rotAxis_x2, rotAxis_x3]
  · unfold normSq3 at hn
    linear_combination -b₁ * b₂ * hn
  · ring
  · ring
  · ring

/-- Distance between two `rotAxis` unit quaternions along the same axis `n`. -/
theorem qdist_rotAxis (n : ℝ × ℝ × ℝ) (hn : normSq3 n = 1) {a₁ b₁ a₂ b₂ : ℝ}
    (h₁ : a₁ ^ 2 + b₁ ^ 2 = 1) (h₂ : a₂ ^ 2 + b₂ ^ 2 = 1) :
    qdist (rotAxis n hn a₁ b₁ h₁) (rotAxis n hn a₂ b₂ h₂) =
      Real.sqrt ((a₁ - a₂) ^ 2 + (b₁ - b₂) ^ 2) := by
  unfold qdist qdistSq
  congr 1
  simp only [rotAxis_x0, rotAxis_x1, rotAxis_x2, rotAxis_x3]
  unfold normSq3 at hn
  calc (a₁ - a₂) ^ 2 + (b₁ * n.1 - b₂ * n.1) ^ 2 +
        (b₁ * n.2.1 - b₂ * n.2.1) ^ 2 + (b₁ * n.2.2 - b₂ * n.2.2) ^ 2
      = (a₁ - a₂) ^ 2 + (b₁ - b₂) ^ 2 * (n.1 ^ 2 + n.2.1 ^ 2 + n.2.2 ^ 2) := by ring
    _ = (a₁ - a₂) ^ 2 + (b₁ - b₂) ^ 2 := by rw [hn, mul_one]

/-- Adjoint `SO(3)` action `q * (0, v) * q⁻¹` of `UnitQuat` on `ℝ × ℝ × ℝ`. -/
@[expose]
def conjVec (q : UnitQuat) (v : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  ((q.x0 ^ 2 + q.x1 ^ 2 - q.x2 ^ 2 - q.x3 ^ 2) * v.1 +
     2 * (q.x1 * q.x2 + q.x0 * q.x3) * v.2.1 +
     2 * (q.x1 * q.x3 - q.x0 * q.x2) * v.2.2,
   2 * (q.x1 * q.x2 - q.x0 * q.x3) * v.1 +
     (q.x0 ^ 2 - q.x1 ^ 2 + q.x2 ^ 2 - q.x3 ^ 2) * v.2.1 +
     2 * (q.x2 * q.x3 + q.x0 * q.x1) * v.2.2,
   2 * (q.x1 * q.x3 + q.x0 * q.x2) * v.1 +
     2 * (q.x2 * q.x3 - q.x0 * q.x1) * v.2.1 +
     (q.x0 ^ 2 - q.x1 ^ 2 - q.x2 ^ 2 + q.x3 ^ 2) * v.2.2)

/-- Explicit formula for `dot3 (conjVec q u) v` when `q = rotAxis n hn a b hab`. -/
theorem dot3_axis_conjVec (n u v : ℝ × ℝ × ℝ) (hn : normSq3 n = 1) (a b : ℝ)
    (hab : a ^ 2 + b ^ 2 = 1) :
    dot3 u (conjVec (rotAxis n hn a b hab) v) =
      (a ^ 2 - b ^ 2) * dot3 u v + 2 * b ^ 2 * dot3 n u * dot3 n v +
        2 * a * b * (u.1 * (n.2.2 * v.2.1 - n.2.1 * v.2.2) +
          u.2.1 * (n.1 * v.2.2 - n.2.2 * v.1) +
          u.2.2 * (n.2.1 * v.1 - n.1 * v.2.1)) := by
  unfold dot3 conjVec rotAxis
  unfold normSq3 at hn
  dsimp
  linear_combination -(u.1 * v.1 + u.2.1 * v.2.1 + u.2.2 * v.2.2) * b ^ 2 * hn

/-- `conjVec` preserves `dot3`. -/
theorem dot3_conjVec (q : UnitQuat) (u v : ℝ × ℝ × ℝ) :
    dot3 (conjVec q u) (conjVec q v) = dot3 u v := by
  unfold dot3 conjVec
  dsimp
  calc _ = (q.x0 ^ 2 + q.x1 ^ 2 + q.x2 ^ 2 + q.x3 ^ 2) ^ 2 *
      (u.1 * v.1 + u.2.1 * v.2.1 + u.2.2 * v.2.2) := by ring
    _ = u.1 * v.1 + u.2.1 * v.2.1 + u.2.2 * v.2.2 := by rw [q.norm_sq]; ring

/-- `conjVec` preserves `normSq3`. -/
theorem normSq3_conjVec (q : UnitQuat) (v : ℝ × ℝ × ℝ) :
    normSq3 (conjVec q v) = normSq3 v := by
  have h := dot3_conjVec q v v
  unfold dot3 at h
  unfold normSq3
  linarith

/-- `conjVec` is a group action (`conjVec (p * q) v = conjVec p (conjVec q v)`). -/
theorem conjVec_mul (p q : UnitQuat) (v : ℝ × ℝ × ℝ) :
    conjVec (p * q) v = conjVec p (conjVec q v) := by
  ext <;> simp only [conjVec, mul_x0, mul_x1, mul_x2, mul_x3] <;> ring

/-- Conjugating `rotAxis n` by `q` rotates the axis `n` by `conjVec q`. -/
theorem conj_rotAxis (q : UnitQuat) (n : ℝ × ℝ × ℝ) (hn : normSq3 n = 1) (a b : ℝ)
    (hab : a ^ 2 + b ^ 2 = 1) :
    q * rotAxis n hn a b hab * q⁻¹ =
      rotAxis (conjVec q n) (by rw [normSq3_conjVec, hn]) a b hab := by
  ext <;> simp only [conjVec, mul_x0, mul_x1, mul_x2, mul_x3, inv_x0, inv_x1, inv_x2, inv_x3,
    rotAxis_x0, rotAxis_x1, rotAxis_x2, rotAxis_x3]
  · linear_combination a * q.norm_sq
  · ring
  · ring
  · ring

private lemma conj_eq_of_conjVec {q u v : UnitQuat} (hx0 : u.x0 = v.x0)
    (hvec : conjVec q (u.x1, u.x2, u.x3) = (v.x1, v.x2, v.x3)) :
    q * u * q⁻¹ = v := by
  have h1 := congrArg Prod.fst hvec
  have h2 := congrArg (Prod.fst ∘ Prod.snd) hvec
  have h3 := congrArg (Prod.snd ∘ Prod.snd) hvec
  dsimp [conjVec] at h1 h2 h3
  ext <;> simp only [mul_x0, mul_x1, mul_x2, mul_x3, inv_x0, inv_x1, inv_x2, inv_x3]
  · linear_combination u.x0 * q.norm_sq + hx0
  · linear_combination h1
  · linear_combination h2
  · linear_combination h3

private lemma exists_conjVec_eq {u v : ℝ × ℝ × ℝ} (hu : normSq3 u = 1) (hv : normSq3 v = 1) :
    ∃ q : UnitQuat, conjVec q u = v := by
  let s : ℝ × ℝ × ℝ := (u.1 + v.1, u.2.1 + v.2.1, u.2.2 + v.2.2)
  by_cases hs : 0 < normSq3 s
  · let r := Real.sqrt (normSq3 s)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hs
    have hr_sq : r ^ 2 = normSq3 s := Real.sq_sqrt hs.le
    let n : ℝ × ℝ × ℝ := (s.1 / r, s.2.1 / r, s.2.2 / r)
    have hn : normSq3 n = 1 := by
      unfold normSq3; dsimp [n]
      rw [div_pow, div_pow, div_pow, ← add_div, ← add_div, hr_sq]
      exact div_self hs.ne'
    refine ⟨rotAxis n hn 0 1 (by norm_num), ?_⟩
    have hdot : 2 * (n.1 * u.1 + n.2.1 * u.2.1 + n.2.2 * u.2.2) = r := by
      dsimp [n, s]
      have hnum : 2 * (s.1 * u.1 + s.2.1 * u.2.1 + s.2.2 * u.2.2) = normSq3 s := by
        unfold normSq3 at hu hv ⊢; dsimp [s]; linear_combination hu - hv
      calc 2 * (s.1 / r * u.1 + s.2.1 / r * u.2.1 + s.2.2 / r * u.2.2)
          = 2 * (s.1 * u.1 + s.2.1 * u.2.1 + s.2.2 * u.2.2) / r := by ring
        _ = r ^ 2 / r := by rw [hnum, hr_sq]
        _ = r := by field_simp [hr_pos.ne']
    ext <;> simp only [conjVec, rotAxis_x0, rotAxis_x1, rotAxis_x2, rotAxis_x3]
    · calc _ = 2 * (n.1 * u.1 + n.2.1 * u.2.1 + n.2.2 * u.2.2) * n.1 -
              (n.1 ^ 2 + n.2.1 ^ 2 + n.2.2 ^ 2) * u.1 := by ring
        _ = r * (s.1 / r) - 1 * u.1 := by
            rw [hdot, show n.1 ^ 2 + n.2.1 ^ 2 + n.2.2 ^ 2 = 1 from hn]
        _ = v.1 := by field_simp [hr_pos.ne']; dsimp [s]; ring
    · calc _ = 2 * (n.1 * u.1 + n.2.1 * u.2.1 + n.2.2 * u.2.2) * n.2.1 -
              (n.1 ^ 2 + n.2.1 ^ 2 + n.2.2 ^ 2) * u.2.1 := by ring
        _ = r * (s.2.1 / r) - 1 * u.2.1 := by
            rw [hdot, show n.1 ^ 2 + n.2.1 ^ 2 + n.2.2 ^ 2 = 1 from hn]
        _ = v.2.1 := by field_simp [hr_pos.ne']; dsimp [s]; ring
    · calc _ = 2 * (n.1 * u.1 + n.2.1 * u.2.1 + n.2.2 * u.2.2) * n.2.2 -
              (n.1 ^ 2 + n.2.1 ^ 2 + n.2.2 ^ 2) * u.2.2 := by ring
        _ = r * (s.2.2 / r) - 1 * u.2.2 := by
            rw [hdot, show n.1 ^ 2 + n.2.1 ^ 2 + n.2.2 ^ 2 = 1 from hn]
        _ = v.2.2 := by field_simp [hr_pos.ne']; dsimp [s]; ring
  · have hs0 : normSq3 s = 0 := le_antisymm (not_lt.mp hs) (by unfold normSq3; positivity)
    have hv1 : v.1 = -u.1 := by
      unfold normSq3 at hs0; dsimp [s] at hs0
      nlinarith [sq_nonneg (u.1 + v.1), sq_nonneg (u.2.1 + v.2.1), sq_nonneg (u.2.2 + v.2.2)]
    have hv2 : v.2.1 = -u.2.1 := by
      unfold normSq3 at hs0; dsimp [s] at hs0
      nlinarith [sq_nonneg (u.1 + v.1), sq_nonneg (u.2.1 + v.2.1), sq_nonneg (u.2.2 + v.2.2)]
    have hv3 : v.2.2 = -u.2.2 := by
      unfold normSq3 at hs0; dsimp [s] at hs0
      nlinarith [sq_nonneg (u.1 + v.1), sq_nonneg (u.2.1 + v.2.1), sq_nonneg (u.2.2 + v.2.2)]
    by_cases hxy : 0 < u.1 ^ 2 + u.2.1 ^ 2
    · let r := Real.sqrt (u.1 ^ 2 + u.2.1 ^ 2)
      have hr_pos : 0 < r := Real.sqrt_pos.mpr hxy
      have hr_sq : r ^ 2 = u.1 ^ 2 + u.2.1 ^ 2 := Real.sq_sqrt hxy.le
      let n : ℝ × ℝ × ℝ := (-u.2.1 / r, u.1 / r, 0)
      have hn : normSq3 n = 1 := by
        unfold normSq3; dsimp [n]
        rw [div_pow, div_pow, neg_sq, zero_pow (by norm_num), add_zero, ← add_div, add_comm, hr_sq]
        exact div_self hxy.ne'
      refine ⟨rotAxis n hn 0 1 (by norm_num), ?_⟩
      ext <;> simp only [conjVec, rotAxis_x0, rotAxis_x1, rotAxis_x2, rotAxis_x3, n]
      · rw [hv1]; field_simp [hr_pos.ne']; rw [hr_sq]; ring
      · rw [hv2]; field_simp [hr_pos.ne']; rw [hr_sq]; ring
      · rw [hv3]
        have h1 : (-u.2.1 / r) ^ 2 + (u.1 / r) ^ 2 = 1 := by simpa [normSq3, n] using hn
        linear_combination -u.2.2 * h1
    · have hu1 : u.1 = 0 := by nlinarith [sq_nonneg u.1, sq_nonneg u.2.1]
      have hu2 : u.2.1 = 0 := by nlinarith [sq_nonneg u.1, sq_nonneg u.2.1]
      refine ⟨rotAxis (1, 0, 0) (by unfold normSq3; norm_num) 0 1 (by norm_num), ?_⟩
      ext <;> simp [conjVec, hv1, hv2, hv3, hu1, hu2]

private lemma exists_circle_sqrt {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) :
    ∃ c s : ℝ, c ^ 2 + s ^ 2 = 1 ∧ c ^ 2 - s ^ 2 = a ∧ 2 * c * s = b := by
  by_cases ha : a = -1
  · subst ha
    have hb : b = 0 := by nlinarith [sq_nonneg b]
    subst hb
    exact ⟨0, 1, by norm_num, by norm_num, by norm_num⟩
  · have ha_gt : -1 < a := lt_of_le_of_ne (by nlinarith [sq_nonneg b]) (Ne.symm ha)
    have hpos : 0 < 2 * (1 + a) := by linarith
    let r := Real.sqrt (2 * (1 + a))
    have hr0 : r ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    have hr_sq : r ^ 2 = 2 * (1 + a) := Real.sq_sqrt hpos.le
    refine ⟨(1 + a) / r, b / r, ?_, ?_, ?_⟩
    · field_simp [hr0]; rw [hr_sq]; linear_combination hab
    · field_simp [hr0]; rw [hr_sq]; linear_combination -hab
    · field_simp [hr0]; rw [hr_sq]

/-- Orthonormal frame `SO(3)` transitivity: any pair of orthogonal unit vectors `(d₁, d₂)` is the
image under `conjVec Q` of `((0, 0, 1), (1, 0, 0))`. -/
theorem exists_conjVec_ortho_pair {d₁ d₂ : ℝ × ℝ × ℝ}
    (hd₁ : normSq3 d₁ = 1) (hd₂ : normSq3 d₂ = 1) (horth : dot3 d₁ d₂ = 0) :
    ∃ Q : UnitQuat, conjVec Q (0, 0, 1) = d₁ ∧ conjVec Q (1, 0, 0) = d₂ := by
  obtain ⟨q₁, hq₁⟩ := exists_conjVec_eq (u := (0, 0, 1)) (by unfold normSq3; norm_num) hd₁
  let w := conjVec q₁ (1, 0, 0)
  have hw_norm : normSq3 w = 1 := by
    dsimp [w]; rw [normSq3_conjVec]; unfold normSq3; norm_num
  have hdw : dot3 d₁ w = 0 := by
    rw [← hq₁, dot3_conjVec]; unfold dot3; norm_num
  let a := dot3 w d₂
  let b := dot3 (cross3 d₁ w) d₂
  have hab : a ^ 2 + b ^ 2 = 1 := by
    dsimp [a, b]
    unfold dot3 at hdw horth ⊢
    unfold cross3
    unfold normSq3 at hd₁ hd₂ hw_norm
    calc (w.1 * d₂.1 + w.2.1 * d₂.2.1 + w.2.2 * d₂.2.2) ^ 2 +
          ((d₁.2.1 * w.2.2 - d₁.2.2 * w.2.1) * d₂.1 +
           (d₁.2.2 * w.1 - d₁.1 * w.2.2) * d₂.2.1 +
           (d₁.1 * w.2.1 - d₁.2.1 * w.1) * d₂.2.2) ^ 2
        = (d₁.1 ^ 2 + d₁.2.1 ^ 2 + d₁.2.2 ^ 2) *
            (w.1 * d₂.1 + w.2.1 * d₂.2.1 + w.2.2 * d₂.2.2) ^ 2 +
          ((d₁.2.1 * w.2.2 - d₁.2.2 * w.2.1) * d₂.1 +
           (d₁.2.2 * w.1 - d₁.1 * w.2.2) * d₂.2.1 +
           (d₁.1 * w.2.1 - d₁.2.1 * w.1) * d₂.2.2) ^ 2 := by rw [hd₁, one_mul]
      _ = (d₁.1 ^ 2 + d₁.2.1 ^ 2 + d₁.2.2 ^ 2) * (w.1 ^ 2 + w.2.1 ^ 2 + w.2.2 ^ 2) *
            (d₂.1 ^ 2 + d₂.2.1 ^ 2 + d₂.2.2 ^ 2) -
          (w.1 ^ 2 + w.2.1 ^ 2 + w.2.2 ^ 2) *
            (d₁.1 * d₂.1 + d₁.2.1 * d₂.2.1 + d₁.2.2 * d₂.2.2) ^ 2 -
          (d₂.1 ^ 2 + d₂.2.1 ^ 2 + d₂.2.2 ^ 2) *
            (d₁.1 * w.1 + d₁.2.1 * w.2.1 + d₁.2.2 * w.2.2) ^ 2 +
          2 * (d₁.1 * w.1 + d₁.2.1 * w.2.1 + d₁.2.2 * w.2.2) *
            (w.1 * d₂.1 + w.2.1 * d₂.2.1 + w.2.2 * d₂.2.2) *
            (d₁.1 * d₂.1 + d₁.2.1 * d₂.2.1 + d₁.2.2 * d₂.2.2) := by ring
      _ = 1 := by rw [hd₁, hw_norm, hd₂, horth, hdw]; ring
  obtain ⟨c, s, hcs, hca, hsb⟩ := exists_circle_sqrt (a := a) (b := -b) (by simpa using hab)
  let q₂ := rotAxis d₁ hd₁ c s hcs
  refine ⟨q₂ * q₁, ?_, ?_⟩
  · rw [conjVec_mul, hq₁]
    ext <;> simp only [conjVec, q₂, rotAxis_x0, rotAxis_x1, rotAxis_x2, rotAxis_x3] <;>
      unfold normSq3 at hd₁
    · linear_combination d₁.1 * hcs + d₁.1 * s ^ 2 * hd₁
    · linear_combination d₁.2.1 * hcs + d₁.2.1 * s ^ 2 * hd₁
    · linear_combination d₁.2.2 * hcs + d₁.2.2 * s ^ 2 * hd₁
  · rw [conjVec_mul]
    change conjVec q₂ w = d₂
    have hsb' : -2 * c * s = b := by linarith
    have hexp_d₂ : d₂ = (a * w.1 + b * (cross3 d₁ w).1,
        a * w.2.1 + b * (cross3 d₁ w).2.1, a * w.2.2 + b * (cross3 d₁ w).2.2) := by
      dsimp [a, b]
      unfold dot3 at hdw horth ⊢
      unfold cross3
      unfold normSq3 at hd₁ hw_norm
      ext <;> dsimp
      · calc d₂.1 = (d₁.1 ^ 2 + d₁.2.1 ^ 2 + d₁.2.2 ^ 2) *
              (w.1 ^ 2 + w.2.1 ^ 2 + w.2.2 ^ 2) * d₂.1 := by rw [hd₁, hw_norm]; ring
          _ = (w.1 * d₂.1 + w.2.1 * d₂.2.1 + w.2.2 * d₂.2.2) * w.1 *
                (d₁.1 ^ 2 + d₁.2.1 ^ 2 + d₁.2.2 ^ 2) +
              ((d₁.2.1 * w.2.2 - d₁.2.2 * w.2.1) * d₂.1 +
                (d₁.2.2 * w.1 - d₁.1 * w.2.2) * d₂.2.1 +
                (d₁.1 * w.2.1 - d₁.2.1 * w.1) * d₂.2.2) * (d₁.2.1 * w.2.2 - d₁.2.2 * w.2.1) +
              (d₁.1 * d₂.1 + d₁.2.1 * d₂.2.1 + d₁.2.2 * d₂.2.2) *
                ((w.1 ^ 2 + w.2.1 ^ 2 + w.2.2 ^ 2) * d₁.1 -
                  (d₁.1 * w.1 + d₁.2.1 * w.2.1 + d₁.2.2 * w.2.2) * w.1) +
              (d₁.1 * w.1 + d₁.2.1 * w.2.1 + d₁.2.2 * w.2.2) *
                ((d₁.1 * w.1 + d₁.2.1 * w.2.1 + d₁.2.2 * w.2.2) * d₂.1 -
                  (w.1 * d₂.1 + w.2.1 * d₂.2.1 + w.2.2 * d₂.2.2) * d₁.1) := by ring
          _ = _ := by rw [hd₁, horth, hdw]; ring
      · calc d₂.2.1 = (d₁.1 ^ 2 + d₁.2.1 ^ 2 + d₁.2.2 ^ 2) *
              (w.1 ^ 2 + w.2.1 ^ 2 + w.2.2 ^ 2) * d₂.2.1 := by rw [hd₁, hw_norm]; ring
          _ = (w.1 * d₂.1 + w.2.1 * d₂.2.1 + w.2.2 * d₂.2.2) * w.2.1 *
                (d₁.1 ^ 2 + d₁.2.1 ^ 2 + d₁.2.2 ^ 2) +
              ((d₁.2.1 * w.2.2 - d₁.2.2 * w.2.1) * d₂.1 +
                (d₁.2.2 * w.1 - d₁.1 * w.2.2) * d₂.2.1 +
                (d₁.1 * w.2.1 - d₁.2.1 * w.1) * d₂.2.2) * (d₁.2.2 * w.1 - d₁.1 * w.2.2) +
              (d₁.1 * d₂.1 + d₁.2.1 * d₂.2.1 + d₁.2.2 * d₂.2.2) *
                ((w.1 ^ 2 + w.2.1 ^ 2 + w.2.2 ^ 2) * d₁.2.1 -
                  (d₁.1 * w.1 + d₁.2.1 * w.2.1 + d₁.2.2 * w.2.2) * w.2.1) +
              (d₁.1 * w.1 + d₁.2.1 * w.2.1 + d₁.2.2 * w.2.2) *
                ((d₁.1 * w.1 + d₁.2.1 * w.2.1 + d₁.2.2 * w.2.2) * d₂.2.1 -
                  (w.1 * d₂.1 + w.2.1 * d₂.2.1 + w.2.2 * d₂.2.2) * d₁.2.1) := by ring
          _ = _ := by rw [hd₁, horth, hdw]; ring
      · calc d₂.2.2 = (d₁.1 ^ 2 + d₁.2.1 ^ 2 + d₁.2.2 ^ 2) *
              (w.1 ^ 2 + w.2.1 ^ 2 + w.2.2 ^ 2) * d₂.2.2 := by rw [hd₁, hw_norm]; ring
          _ = (w.1 * d₂.1 + w.2.1 * d₂.2.1 + w.2.2 * d₂.2.2) * w.2.2 *
                (d₁.1 ^ 2 + d₁.2.1 ^ 2 + d₁.2.2 ^ 2) +
              ((d₁.2.1 * w.2.2 - d₁.2.2 * w.2.1) * d₂.1 +
                (d₁.2.2 * w.1 - d₁.1 * w.2.2) * d₂.2.1 +
                (d₁.1 * w.2.1 - d₁.2.1 * w.1) * d₂.2.2) * (d₁.1 * w.2.1 - d₁.2.1 * w.1) +
              (d₁.1 * d₂.1 + d₁.2.1 * d₂.2.1 + d₁.2.2 * d₂.2.2) *
                ((w.1 ^ 2 + w.2.1 ^ 2 + w.2.2 ^ 2) * d₁.2.2 -
                  (d₁.1 * w.1 + d₁.2.1 * w.2.1 + d₁.2.2 * w.2.2) * w.2.2) +
              (d₁.1 * w.1 + d₁.2.1 * w.2.1 + d₁.2.2 * w.2.2) *
                ((d₁.1 * w.1 + d₁.2.1 * w.2.1 + d₁.2.2 * w.2.2) * d₂.2.2 -
                  (w.1 * d₂.1 + w.2.1 * d₂.2.1 + w.2.2 * d₂.2.2) * d₁.2.2) := by ring
          _ = _ := by rw [hd₁, horth, hdw]; ring
    rw [hexp_d₂, ← hca, ← hsb']
    ext <;> simp only [conjVec, q₂, rotAxis_x0, rotAxis_x1, rotAxis_x2, rotAxis_x3, cross3] <;>
      unfold dot3 at hdw <;> unfold normSq3 at hd₁
    · linear_combination 2 * s ^ 2 * d₁.1 * hdw - w.1 * s ^ 2 * hd₁
    · linear_combination 2 * s ^ 2 * d₁.2.1 * hdw - w.2.1 * s ^ 2 * hd₁
    · linear_combination 2 * s ^ 2 * d₁.2.2 * hdw - w.2.2 * s ^ 2 * hd₁

/-- Standard `Z-X-Z` Euler factorization in `UnitQuat`: every `u : UnitQuat` factors as a rotation
around `(0, 0, 1)`, a rotation around `(1, 0, 0)`, and a rotation around `(0, 0, 1)`. -/
theorem exists_euler_zxz (u : UnitQuat) :
    ∃ (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ) (h₁ : a₁ ^ 2 + b₁ ^ 2 = 1)
      (h₂ : a₂ ^ 2 + b₂ ^ 2 = 1) (h₃ : a₃ ^ 2 + b₃ ^ 2 = 1),
      u = rotAxis (0, 0, 1) (by unfold normSq3; norm_num) a₁ b₁ h₁ *
          rotAxis (1, 0, 0) (by unfold normSq3; norm_num) a₂ b₂ h₂ *
          rotAxis (0, 0, 1) (by unfold normSq3; norm_num) a₃ b₃ h₃ := by
  let r := Real.sqrt (u.x0 ^ 2 + u.x3 ^ 2)
  let t := Real.sqrt (u.x1 ^ 2 + u.x2 ^ 2)
  have hr_sq : r ^ 2 = u.x0 ^ 2 + u.x3 ^ 2 := Real.sq_sqrt (by positivity)
  have ht_sq : t ^ 2 = u.x1 ^ 2 + u.x2 ^ 2 := Real.sq_sqrt (by positivity)
  have hrt : r ^ 2 + t ^ 2 = 1 := by rw [hr_sq, ht_sq]; linear_combination u.norm_sq
  let p₀ : ℝ := if r = 0 then 1 else u.x0 / r
  let p₃ : ℝ := if r = 0 then 0 else u.x3 / r
  have hp : p₀ ^ 2 + p₃ ^ 2 = 1 := by
    by_cases hr : r = 0
    · simp [p₀, p₃, hr]
    · simp only [p₀, p₃, hr, ↓reduceIte, div_pow, ← add_div, ← hr_sq, div_self (pow_ne_zero 2 hr)]
  have hp_r : r * p₀ = u.x0 ∧ r * p₃ = u.x3 := by
    by_cases hr : r = 0
    · have h0 : u.x0 ^ 2 + u.x3 ^ 2 = 0 := by rw [← hr_sq, hr]; norm_num
      exact ⟨by simp [hr]; nlinarith [sq_nonneg u.x0, sq_nonneg u.x3],
             by simp [hr]; nlinarith [sq_nonneg u.x0, sq_nonneg u.x3]⟩
    · simp [p₀, p₃, hr, mul_div_cancel₀ _ hr]
  let q₁ : ℝ := if t = 0 then 1 else u.x1 / t
  let q₂ : ℝ := if t = 0 then 0 else -u.x2 / t
  have hq : q₁ ^ 2 + q₂ ^ 2 = 1 := by
    by_cases ht : t = 0
    · simp [q₁, q₂, ht]
    · simp only [q₁, q₂, ht, ↓reduceIte, div_pow, neg_sq, ← add_div, ← ht_sq,
        div_self (pow_ne_zero 2 ht)]
  have hq_t : t * q₁ = u.x1 ∧ t * (-q₂) = u.x2 := by
    by_cases ht : t = 0
    · have h0 : u.x1 ^ 2 + u.x2 ^ 2 = 0 := by rw [← ht_sq, ht]; norm_num
      exact ⟨by simp [ht]; nlinarith [sq_nonneg u.x1, sq_nonneg u.x2],
             by simp [ht]; nlinarith [sq_nonneg u.x1, sq_nonneg u.x2]⟩
    · simp [q₁, q₂, ht, mul_div_cancel₀ _ ht]
  obtain ⟨a₁, b₁, h₁, ha₁_re, ha₁_im⟩ := exists_circle_sqrt
    (a := p₀ * q₁ - p₃ * q₂) (b := p₀ * q₂ + p₃ * q₁)
    (by linear_combination (p₀ ^ 2 + p₃ ^ 2) * hq + hp)
  let a₃ := a₁ * p₀ + b₁ * p₃
  let b₃ := a₁ * p₃ - b₁ * p₀
  have h₃ : a₃ ^ 2 + b₃ ^ 2 = 1 := by
    dsimp [a₃, b₃]; linear_combination (a₁ ^ 2 + b₁ ^ 2) * hp + h₁
  refine ⟨a₁, b₁, r, t, a₃, b₃, h₁, hrt, h₃, ?_⟩
  have hprod_p0 : a₁ * a₃ - b₁ * b₃ = p₀ := by
    dsimp [a₃, b₃]; linear_combination p₀ * h₁
  have hprod_p3 : a₁ * b₃ + b₁ * a₃ = p₃ := by
    dsimp [a₃, b₃]; linear_combination p₃ * h₁
  have hdiff_q1 : a₁ * a₃ + b₁ * b₃ = q₁ := by
    dsimp [a₃, b₃]
    calc a₁ * (a₁ * p₀ + b₁ * p₃) + b₁ * (a₁ * p₃ - b₁ * p₀)
        = (a₁ ^ 2 - b₁ ^ 2) * p₀ + (2 * a₁ * b₁) * p₃ := by ring
      _ = (p₀ * q₁ - p₃ * q₂) * p₀ + (p₀ * q₂ + p₃ * q₁) * p₃ := by rw [ha₁_re, ha₁_im]
      _ = q₁ * (p₀ ^ 2 + p₃ ^ 2) := by ring
      _ = q₁ := by rw [hp, mul_one]
  have hdiff_q2 : a₁ * b₃ - b₁ * a₃ = -q₂ := by
    dsimp [a₃, b₃]
    calc a₁ * (a₁ * p₃ - b₁ * p₀) - b₁ * (a₁ * p₀ + b₁ * p₃)
        = (a₁ ^ 2 - b₁ ^ 2) * p₃ - (2 * a₁ * b₁) * p₀ := by ring
      _ = (p₀ * q₁ - p₃ * q₂) * p₃ - (p₀ * q₂ + p₃ * q₁) * p₀ := by rw [ha₁_re, ha₁_im]
      _ = -q₂ * (p₀ ^ 2 + p₃ ^ 2) := by ring
      _ = -q₂ := by rw [hp, mul_one]
  ext <;> simp only [mul_x0, mul_x1, mul_x2, mul_x3, rotAxis_x0, rotAxis_x1, rotAxis_x2, rotAxis_x3]
  · simp only [← hp_r.1, ← hprod_p0]; ring
  · simp only [← hq_t.1, ← hdiff_q1]; ring
  · rw [← hq_t.2, ← hdiff_q2]; ring
  · simp only [← hp_r.2, ← hprod_p3]; ring

/-- **Exact Balanced Group Commutator Factorization** on `UnitQuat`: every `u : UnitQuat` with
`qdist u 1 ≤ 1` factors as `u = v * w * v⁻¹ * w⁻¹` for `v, w : UnitQuat` satisfying
`qdist v 1 ≤ √(qdist u 1)` and `qdist w 1 ≤ √(qdist u 1)`. -/
theorem exists_commutator (u : UnitQuat) (hu : u.qdist 1 ≤ 1) :
    ∃ v w : UnitQuat, u = v * w * v⁻¹ * w⁻¹ ∧
      v.qdist 1 ≤ Real.sqrt (u.qdist 1) ∧ w.qdist 1 ≤ Real.sqrt (u.qdist 1) := by
  set δ := u.qdist 1
  have hδ_nn : 0 ≤ δ := qdist_nonneg u 1
  by_cases hδ0 : δ = 0
  · have hsq0 : u.qdistSq 1 = 0 := by
      have h := congrArg (· ^ 2) hδ0
      dsimp only [δ, qdist] at h
      rwa [Real.sq_sqrt (by unfold qdistSq; positivity), zero_pow (by norm_num)] at h
    have hu1 : u = 1 := by
      unfold qdistSq at hsq0
      simp only [one_x0, one_x1, one_x2, one_x3] at hsq0
      ext
      · simp only [one_x0]
        nlinarith [sq_nonneg (u.x0 - 1), sq_nonneg u.x1, sq_nonneg u.x2, sq_nonneg u.x3]
      · simp only [one_x1]
        nlinarith [sq_nonneg (u.x0 - 1), sq_nonneg u.x1, sq_nonneg u.x2, sq_nonneg u.x3]
      · simp only [one_x2]
        nlinarith [sq_nonneg (u.x0 - 1), sq_nonneg u.x1, sq_nonneg u.x2, sq_nonneg u.x3]
      · simp only [one_x3]
        nlinarith [sq_nonneg (u.x0 - 1), sq_nonneg u.x1, sq_nonneg u.x2, sq_nonneg u.x3]
    exact ⟨1, 1, by simp [hu1], by simp, by simp⟩
  · have hδ_pos : 0 < δ := lt_of_le_of_ne hδ_nn (Ne.symm hδ0)
    have hδ_sq : δ ^ 2 = 2 * (1 - u.x0) := by
      dsimp [δ, qdist]
      rw [Real.sq_sqrt (by unfold qdistSq; positivity), qdistSq_one]
    let s := Real.sqrt (δ / 2)
    have hs_sq : s ^ 2 = δ / 2 := Real.sq_sqrt (by positivity)
    have hs_le : s ^ 2 ≤ 1 / 2 := by linarith
    let c := Real.sqrt (1 - s ^ 2)
    have hc_nn : 0 ≤ c := Real.sqrt_nonneg _
    have hc_sq : c ^ 2 = 1 - s ^ 2 := Real.sq_sqrt (by linarith)
    have hcs : c ^ 2 + s ^ 2 = 1 := by linarith
    let v₀ := rotAxis (1, 0, 0) (by unfold normSq3; norm_num) c s hcs
    let w₀ := rotAxis (0, 1, 0) (by unfold normSq3; norm_num) c s hcs
    let k₀ := v₀ * w₀ * v₀⁻¹ * w₀⁻¹
    have hk₀_x0 : k₀.x0 = u.x0 := by
      have hx0_calc : k₀.x0 = 1 - 2 * (s ^ 2) ^ 2 := by
        simp only [k₀, v₀, w₀, mul_x0, mul_x1, mul_x2, mul_x3, inv_x0, inv_x1, inv_x2, inv_x3,
          rotAxis_x0, rotAxis_x1, rotAxis_x2, rotAxis_x3]
        linear_combination (c ^ 2 + s ^ 2 + 1) * hcs
      rw [hx0_calc, hs_sq]
      linarith
    have hr_pos : 0 < 1 - u.x0 ^ 2 := by
      have hδ_le1 : δ ^ 2 ≤ 1 := by nlinarith
      have hx0_ge : 1 / 2 ≤ u.x0 := by linarith
      have hx0_lt : u.x0 < 1 := by nlinarith [pow_pos hδ_pos 2]
      nlinarith
    let r := Real.sqrt (1 - u.x0 ^ 2)
    have hr0 : r ≠ 0 := (Real.sqrt_pos.mpr hr_pos).ne'
    have hr_sq : r ^ 2 = 1 - u.x0 ^ 2 := Real.sq_sqrt hr_pos.le
    let n_k : ℝ × ℝ × ℝ := (k₀.x1 / r, k₀.x2 / r, k₀.x3 / r)
    let n_u : ℝ × ℝ × ℝ := (u.x1 / r, u.x2 / r, u.x3 / r)
    have hn_k : normSq3 n_k = 1 := by
      unfold normSq3; dsimp [n_k]
      rw [div_pow, div_pow, div_pow, ← add_div, ← add_div]
      have hnum : k₀.x1 ^ 2 + k₀.x2 ^ 2 + k₀.x3 ^ 2 = r ^ 2 := by
        rw [hr_sq, ← hk₀_x0]; linear_combination k₀.norm_sq
      rw [hnum, div_self (pow_ne_zero 2 hr0)]
    have hn_u : normSq3 n_u = 1 := by
      unfold normSq3; dsimp [n_u]
      rw [div_pow, div_pow, div_pow, ← add_div, ← add_div]
      have hnum : u.x1 ^ 2 + u.x2 ^ 2 + u.x3 ^ 2 = r ^ 2 := by
        rw [hr_sq]; linear_combination u.norm_sq
      rw [hnum, div_self (pow_ne_zero 2 hr0)]
    obtain ⟨Q, hQ⟩ := exists_conjVec_eq hn_k hn_u
    have hQ_vec : conjVec Q (k₀.x1, k₀.x2, k₀.x3) = (u.x1, u.x2, u.x3) := by
      have h1 := congrArg Prod.fst hQ
      have h2 := congrArg (Prod.fst ∘ Prod.snd) hQ
      have h3 := congrArg (Prod.snd ∘ Prod.snd) hQ
      dsimp [conjVec, n_k, n_u] at h1 h2 h3
      ext <;> dsimp [conjVec]
      · exact mul_right_cancel₀ (inv_ne_zero hr0) (by simpa [div_eq_mul_inv] using
          (show _ / r = u.x1 / r by convert h1 using 1; ring))
      · exact mul_right_cancel₀ (inv_ne_zero hr0) (by simpa [div_eq_mul_inv] using
          (show _ / r = u.x2 / r by convert h2 using 1; ring))
      · exact mul_right_cancel₀ (inv_ne_zero hr0) (by simpa [div_eq_mul_inv] using
          (show _ / r = u.x3 / r by convert h3 using 1; ring))
    have hQk : Q * k₀ * Q⁻¹ = u := conj_eq_of_conjVec hk₀_x0 hQ_vec
    let v := Q * v₀ * Q⁻¹
    let w := Q * w₀ * Q⁻¹
    have hcomm : v * w * v⁻¹ * w⁻¹ = u := by
      dsimp [v, w, k₀] at hQk ⊢
      rw [mul_inv_rev, mul_inv_rev, inv_inv, mul_inv_rev, mul_inv_rev, inv_inv]
      simpa [mul_assoc] using hQk
    have hc_ge : 1 - s ^ 2 ≤ c := by
      have h1 : (1 - s ^ 2) ^ 2 ≤ c ^ 2 := by rw [hc_sq]; nlinarith [hs_le, sq_nonneg s]
      exact le_of_sq_le_sq h1 hc_nn
    have hv_dist : v.qdist 1 ≤ Real.sqrt δ := by
      have hv_eq : v.qdist 1 = v₀.qdist 1 := by
        dsimp [v]
        calc (Q * v₀ * Q⁻¹).qdist 1 = (Q * v₀ * Q⁻¹).qdist (Q * 1 * Q⁻¹) := by simp
          _ = v₀.qdist 1 := by rw [qdist_mul_right, qdist_mul_left]
      rw [hv_eq]
      refine Real.sqrt_le_sqrt ?_
      rw [qdistSq_one]
      change 2 * (1 - c) ≤ δ
      linarith
    have hw_dist : w.qdist 1 ≤ Real.sqrt δ := by
      have hw_eq : w.qdist 1 = w₀.qdist 1 := by
        dsimp [w]
        calc (Q * w₀ * Q⁻¹).qdist 1 = (Q * w₀ * Q⁻¹).qdist (Q * 1 * Q⁻¹) := by simp
          _ = w₀.qdist 1 := by rw [qdist_mul_right, qdist_mul_left]
      rw [hw_eq]
      refine Real.sqrt_le_sqrt ?_
      rw [qdistSq_one]
      change 2 * (1 - c) ≤ δ
      linarith
    exact ⟨v, w, hcomm.symm, hv_dist, hw_dist⟩

private theorem exists_commutator_nonid_witness :
    ∃ u v w : UnitQuat, u ≠ 1 ∧ u = v * w * v⁻¹ * w⁻¹ := by
  let u : UnitQuat := ⟨7 / 8, Real.sqrt 15 / 8, 0, 0, by
    have h15 : Real.sqrt 15 ^ 2 = 15 := Real.sq_sqrt (by norm_num)
    nlinarith⟩
  have hu_ne : u ≠ 1 := fun h ↦ by
    have := congrArg UnitQuat.x0 h
    simp [u] at this
    norm_num at this
  have hu_le : u.qdist 1 ≤ 1 := by
    rw [← Real.sqrt_one]
    refine Real.sqrt_le_sqrt ?_
    rw [qdistSq_one]
    norm_num [u]
  obtain ⟨v, w, hvw, _, _⟩ := exists_commutator u hu_le
  exact ⟨u, v, w, hu_ne, hvw⟩

end UnitQuat

end PaperLib.Quantum
