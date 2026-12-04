module

public import PaperLib.Geometry.Euclidean.SmoothBoundary
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Planar Dihedral Symmetry for Sets, Functions, and Bounded Continuous Subspaces

Euclidean planar rotation matrices, linear isometry equivalences `rot2Dₗᵢ` on
`EuclideanSpace ℝ (Fin 2)`, $m$-fold dihedral symmetry predicates for sets and functions generated
by the coordinate reflection `reflectAxis1` and rotation by $2\pi / m$, and closed complete real
submodules of dihedral-symmetric functions.

## Main declarations

- Planar rotations: `EuclideanGeometry.rot2DMat`, `EuclideanGeometry.rot2Dₗᵢ`,
  `EuclideanGeometry.rot2Dₗᵢ_def`, `EuclideanGeometry.rot2Dₗᵢ_apply`,
  `EuclideanGeometry.rot2Dₗᵢ_zero_apply`, `EuclideanGeometry.rot2Dₗᵢ_add`,
  `EuclideanGeometry.rot2Dₗᵢ_symm`, `EuclideanGeometry.reflectAxis1_rot2Dₗᵢ`,
  `EuclideanGeometry.rot2Dₗᵢ_measurePreserving`.
- Dihedral symmetry of planar sets: `EuclideanGeometry.HasDihedralSymmetry`,
  `EuclideanGeometry.HasDihedralSymmetry.rot_nat_mul_mem_iff`,
  `EuclideanGeometry.HasDihedralSymmetry.closure`,
  `EuclideanGeometry.HasDihedralSymmetry.interior`,
  `EuclideanGeometry.HasDihedralSymmetry.frontier`,
  `EuclideanGeometry.hasDihedralSymmetry_ball_zero`,
  `EuclideanGeometry.hasDihedralSymmetry_openEllipse_two`,
  `EuclideanGeometry.not_hasDihedralSymmetry_openEllipse_three`.
- Dihedral symmetry of functions and subspaces: `EuclideanGeometry.IsDihedralSymmetricFun`,
  `EuclideanGeometry.IsDihedralSymmetricFunOn`,
  `EuclideanGeometry.isDihedralSymmetricFun_of_norm_eq`,
  `EuclideanGeometry.dihedralSymmetricFunSubmodule`,
  `EuclideanGeometry.dihedralSymmetricBoundedSubmodule`,
  `EuclideanGeometry.isClosed_dihedralSymmetricBoundedSubmodule`,
  `EuclideanGeometry.isClosed_setOf_isDihedralSymmetricFunOn`,
  `EuclideanGeometry.instCompleteSpaceDihedralSymmetricBoundedSubmodule`.
-/

public section

open Filter InnerProductSpace MeasureTheory Metric Set
open scoped BoundedContinuousFunction Matrix RealInnerProductSpace Topology

universe u v

namespace EuclideanGeometry

/-! ### 1. Planar Rotation Matrices and Linear Isometry Equivalences -/

section PlanarRotation

/-- Counterclockwise $2 \times 2$ planar rotation matrix by angle $s \in \mathbb{R}$. -/
noncomputable def rot2DMat (s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![Real.cos s, -Real.sin s], ![Real.sin s, Real.cos s]]

/-- Definitional unfolding of `EuclideanGeometry.rot2DMat`. -/
theorem rot2DMat_def (s : ℝ) :
    rot2DMat s = Matrix.of ![![Real.cos s, -Real.sin s], ![Real.sin s, Real.cos s]] := by rfl

/-- The `(0, 0)` entry of `rot2DMat s` is `Real.cos s`. -/
@[simp, grind =] theorem rot2DMat_apply_zero_zero (s : ℝ) :
    rot2DMat s 0 0 = Real.cos s := by rfl

/-- The `(0, 1)` entry of `rot2DMat s` is `-Real.sin s`. -/
@[simp, grind =] theorem rot2DMat_apply_zero_one (s : ℝ) :
    rot2DMat s 0 1 = -Real.sin s := by rfl

/-- The `(1, 0)` entry of `rot2DMat s` is `Real.sin s`. -/
@[simp, grind =] theorem rot2DMat_apply_one_zero (s : ℝ) :
    rot2DMat s 1 0 = Real.sin s := by rfl

/-- The `(1, 1)` entry of `rot2DMat s` is `Real.cos s`. -/
@[simp, grind =] theorem rot2DMat_apply_one_one (s : ℝ) :
    rot2DMat s 1 1 = Real.cos s := by rfl

/-- Rotation by $0$ yields the $2 \times 2$ identity matrix. -/
@[simp] theorem rot2DMat_zero : rot2DMat 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Product of planar rotation matrices adds angles. -/
@[simp] theorem rot2DMat_mul (s t : ℝ) : rot2DMat s * rot2DMat t = rot2DMat (s + t) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Real.cos_add, Real.sin_add] <;> ring

/-- Rotation matrix of a sum of angles equals the product of the rotation matrices. -/
theorem rot2DMat_add (s t : ℝ) : rot2DMat (s + t) = rot2DMat s * rot2DMat t :=
  (rot2DMat_mul s t).symm

/-- Transpose of `rot2DMat s` is `rot2DMat (-s)`. -/
@[simp] theorem rot2DMat_transpose (s : ℝ) : (rot2DMat s)ᵀ = rot2DMat (-s) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Real.cos_neg, Real.sin_neg]

/-- Every rotation matrix `rot2DMat s` has determinant $1$. -/
@[simp] theorem det_rot2DMat (s : ℝ) : (rot2DMat s).det = 1 := by
  rw [Matrix.det_fin_two]
  simp only [rot2DMat_apply_zero_zero, rot2DMat_apply_zero_one, rot2DMat_apply_one_zero,
    rot2DMat_apply_one_one]
  linear_combination Real.cos_sq_add_sin_sq s

/-- Orthogonality relation `rot2DMat s * (rot2DMat s)ᵀ = 1`. -/
theorem rot2DMat_mul_transpose_self (s : ℝ) : rot2DMat s * (rot2DMat s)ᵀ = 1 := by
  rw [rot2DMat_transpose, rot2DMat_mul, add_neg_cancel, rot2DMat_zero]

/-- Orthogonality relation `(rot2DMat s)ᵀ * rot2DMat s = 1`. -/
theorem rot2DMat_transpose_mul_self (s : ℝ) : (rot2DMat s)ᵀ * rot2DMat s = 1 := by
  rw [rot2DMat_transpose, rot2DMat_mul, neg_add_cancel, rot2DMat_zero]

private lemma norm_sq_fin_two_aux (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

/-- Counterclockwise planar rotation by angle $s \in \mathbb{R}$ as a linear isometry equivalence
on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def rot2Dₗᵢ (s : ℝ) :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun x := WithLp.toLp 2
    ![Real.cos s * x 0 - Real.sin s * x 1, Real.sin s * x 0 + Real.cos s * x 1]
  invFun x := WithLp.toLp 2
    ![Real.cos s * x 0 + Real.sin s * x 1, -Real.sin s * x 0 + Real.cos s * x 1]
  left_inv x := by
    ext i; fin_cases i
    · change Real.cos s * (Real.cos s * x 0 - Real.sin s * x 1) +
        Real.sin s * (Real.sin s * x 0 + Real.cos s * x 1) = x 0
      linear_combination x 0 * Real.cos_sq_add_sin_sq s
    · change -Real.sin s * (Real.cos s * x 0 - Real.sin s * x 1) +
        Real.cos s * (Real.sin s * x 0 + Real.cos s * x 1) = x 1
      linear_combination x 1 * Real.cos_sq_add_sin_sq s
  right_inv x := by
    ext i; fin_cases i
    · change Real.cos s * (Real.cos s * x 0 + Real.sin s * x 1) -
        Real.sin s * (-Real.sin s * x 0 + Real.cos s * x 1) = x 0
      linear_combination x 0 * Real.cos_sq_add_sin_sq s
    · change Real.sin s * (Real.cos s * x 0 + Real.sin s * x 1) +
        Real.cos s * (-Real.sin s * x 0 + Real.cos s * x 1) = x 1
      linear_combination x 1 * Real.cos_sq_add_sin_sq s
  map_add' x y := by
    ext i; fin_cases i <;> simp <;> ring
  map_smul' r x := by
    ext i; fin_cases i <;> simp <;> ring
  norm_map' x := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
    rw [norm_sq_fin_two_aux, norm_sq_fin_two_aux]
    change (Real.cos s * x 0 - Real.sin s * x 1) ^ 2 +
      (Real.sin s * x 0 + Real.cos s * x 1) ^ 2 = x 0 ^ 2 + x 1 ^ 2
    linear_combination (x 0 ^ 2 + x 1 ^ 2) * Real.cos_sq_add_sin_sq s)

/-- Definitional function equality for `EuclideanGeometry.rot2Dₗᵢ`. -/
theorem rot2Dₗᵢ_def (s : ℝ) :
    (rot2Dₗᵢ s : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) = fun x ↦ WithLp.toLp 2
      ![Real.cos s * x 0 - Real.sin s * x 1, Real.sin s * x 0 + Real.cos s * x 1] := by rfl

/-- Coordinate-vector formula for `EuclideanGeometry.rot2Dₗᵢ s x`. -/
theorem rot2Dₗᵢ_apply (s : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    rot2Dₗᵢ s x = WithLp.toLp 2
      ![Real.cos s * x 0 - Real.sin s * x 1, Real.sin s * x 0 + Real.cos s * x 1] := by rfl

/-- The `0`-th coordinate of `rot2Dₗᵢ s x`. -/
@[simp, grind =] theorem rot2Dₗᵢ_apply_zero (s : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    rot2Dₗᵢ s x 0 = Real.cos s * x 0 - Real.sin s * x 1 := by rfl

/-- The `1`-st coordinate of `rot2Dₗᵢ s x`. -/
@[simp, grind =] theorem rot2Dₗᵢ_apply_one (s : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    rot2Dₗᵢ s x 1 = Real.sin s * x 0 + Real.cos s * x 1 := by rfl

/-- Rotation by $0$ is the identity linear isometry equivalence. -/
@[simp] theorem rot2Dₗᵢ_zero : rot2Dₗᵢ 0 = 1 := by
  ext x i; fin_cases i <;> simp

/-- Pointwise evaluation of `rot2Dₗᵢ 0`. -/
theorem rot2Dₗᵢ_zero_apply (x : EuclideanSpace ℝ (Fin 2)) : rot2Dₗᵢ 0 x = x := by
  simp

/-- Composition of two rotations adds their angles pointwise. -/
@[simp] theorem rot2Dₗᵢ_add (s t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    rot2Dₗᵢ s (rot2Dₗᵢ t x) = rot2Dₗᵢ (s + t) x := by
  ext i; fin_cases i <;> simp [Real.cos_add, Real.sin_add] <;> ring

/-- Group multiplication of rotations adds their angles. -/
@[simp] theorem rot2Dₗᵢ_mul (s t : ℝ) : rot2Dₗᵢ s * rot2Dₗᵢ t = rot2Dₗᵢ (s + t) :=
  LinearIsometryEquiv.ext fun x ↦ rot2Dₗᵢ_add s t x

/-- Coordinate-vector formula for `rot2Dₗᵢ (-s) x`. -/
theorem rot2Dₗᵢ_neg_apply (s : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    rot2Dₗᵢ (-s) x = WithLp.toLp 2
      ![Real.cos s * x 0 + Real.sin s * x 1, -Real.sin s * x 0 + Real.cos s * x 1] := by
  ext i; fin_cases i <;> simp [Real.cos_neg, Real.sin_neg]

/-- The equivalence inverse of `rot2Dₗᵢ s` is `rot2Dₗᵢ (-s)`. -/
@[simp] theorem rot2Dₗᵢ_symm (s : ℝ) : (rot2Dₗᵢ s).symm = rot2Dₗᵢ (-s) := by
  refine LinearIsometryEquiv.ext fun x ↦ (rot2Dₗᵢ s).injective ?_
  rw [LinearIsometryEquiv.apply_symm_apply, rot2Dₗᵢ_add, add_neg_cancel, rot2Dₗᵢ_zero_apply]

/-- The group inverse of `rot2Dₗᵢ s` is `rot2Dₗᵢ (-s)`. -/
@[simp] theorem rot2Dₗᵢ_inv (s : ℝ) : (rot2Dₗᵢ s)⁻¹ = rot2Dₗᵢ (-s) :=
  rot2Dₗᵢ_symm s

/-- Natural-number powers of `rot2Dₗᵢ s` multiply the angle by $k$. -/
@[simp] theorem rot2Dₗᵢ_pow (s : ℝ) (k : ℕ) : rot2Dₗᵢ s ^ k = rot2Dₗᵢ (k * s) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, rot2Dₗᵢ_mul]
    congr 1
    push_cast
    ring

/-- Integer powers of `rot2Dₗᵢ s` multiply the angle by $k$. -/
@[simp] theorem rot2Dₗᵢ_zpow (s : ℝ) (k : ℤ) : rot2Dₗᵢ s ^ k = rot2Dₗᵢ (k * s) := by
  cases k with
  | ofNat n => simp
  | negSucc n =>
    rw [zpow_negSucc, rot2Dₗᵢ_pow, rot2Dₗᵢ_inv]
    congr 1
    push_cast
    ring

/-- Rotation by $\pi$ is negation $-x$. -/
@[simp] theorem rot2Dₗᵢ_pi (x : EuclideanSpace ℝ (Fin 2)) : rot2Dₗᵢ Real.pi x = -x := by
  ext i; fin_cases i <;> simp

/-- Rotation by $2\pi$ is the identity linear isometry equivalence. -/
@[simp] theorem rot2Dₗᵢ_two_pi : rot2Dₗᵢ (2 * Real.pi) = 1 := by
  ext x i; fin_cases i <;> simp

/-- Rotation by $\pi / 2$ is the counterclockwise quarter-turn $(x_0, x_1) \mapsto (-x_1, x_0)$. -/
theorem rot2Dₗᵢ_pi_div_two (x : EuclideanSpace ℝ (Fin 2)) :
    rot2Dₗᵢ (Real.pi / 2) x = WithLp.toLp 2 ![-x 1, x 0] := by
  ext i; fin_cases i <;> simp

/-- Action of `rot2Dₗᵢ s` agrees with matrix-vector multiplication by `rot2DMat s`. -/
theorem rot2Dₗᵢ_mulVec_eq (s : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    rot2Dₗᵢ s x = WithLp.toLp 2 ((rot2DMat s).mulVec (WithLp.ofLp x)) := by
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, sub_eq_add_neg]

/-- Dihedral conjugation relation `reflectAxis1 (rot2Dₗᵢ s x) = rot2Dₗᵢ (-s) (reflectAxis1 x)`. -/
theorem reflectAxis1_rot2Dₗᵢ (s : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    reflectAxis1 (rot2Dₗᵢ s x) = rot2Dₗᵢ (-s) (reflectAxis1 x) := by
  ext i; fin_cases i <;> simp [Real.cos_neg, Real.sin_neg, add_comm]

/-- Dihedral conjugation relation `rot2Dₗᵢ s (reflectAxis1 x) = reflectAxis1 (rot2Dₗᵢ (-s) x)`. -/
theorem rot2Dₗᵢ_reflectAxis1 (s : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    rot2Dₗᵢ s (reflectAxis1 x) = reflectAxis1 (rot2Dₗᵢ (-s) x) := by
  ext i; fin_cases i <;> simp [Real.cos_neg, Real.sin_neg, add_comm]

/-- Every planar rotation preserves the standard Euclidean inner product. -/
theorem inner_rot2Dₗᵢ (s : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    ⟪rot2Dₗᵢ s x, rot2Dₗᵢ s y⟫_ℝ = ⟪x, y⟫_ℝ :=
  (rot2Dₗᵢ s).inner_map_map x y

/-- Every planar rotation preserves the Euclidean norm. -/
theorem norm_rot2Dₗᵢ (s : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ‖rot2Dₗᵢ s x‖ = ‖x‖ :=
  (rot2Dₗᵢ s).norm_map x

/-- Every planar rotation preserves planar Lebesgue measure `volume`. -/
theorem rot2Dₗᵢ_measurePreserving (s : ℝ) :
    MeasureTheory.MeasurePreserving (rot2Dₗᵢ s) MeasureTheory.volume MeasureTheory.volume :=
  (rot2Dₗᵢ s).measurePreserving

end PlanarRotation

/-! ### 2. Dihedral Symmetry of Planar Sets -/

section PlanarSetSymmetry

/-- A planar set $E \subseteq \mathbb{R}^2$ has $m$-fold dihedral symmetry if it is invariant
under the axis reflection `reflectAxis1` and the planar rotation by $2\pi / m$. -/
def HasDihedralSymmetry (m : ℕ) (E : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  (∀ x, reflectAxis1 x ∈ E ↔ x ∈ E) ∧ (∀ x, rot2Dₗᵢ (2 * Real.pi / m) x ∈ E ↔ x ∈ E)

/-- Definitional unfolding of `EuclideanGeometry.HasDihedralSymmetry`. -/
theorem hasDihedralSymmetry_def (m : ℕ) (E : Set (EuclideanSpace ℝ (Fin 2))) :
    HasDihedralSymmetry m E =
      ((∀ x, reflectAxis1 x ∈ E ↔ x ∈ E) ∧
        (∀ x, rot2Dₗᵢ (2 * Real.pi / m) x ∈ E ↔ x ∈ E)) := by rfl

/-- Equivalence characterization of `EuclideanGeometry.HasDihedralSymmetry`. -/
@[simp, grind =] theorem hasDihedralSymmetry_iff {m : ℕ} {E : Set (EuclideanSpace ℝ (Fin 2))} :
    HasDihedralSymmetry m E ↔
      (∀ x, reflectAxis1 x ∈ E ↔ x ∈ E) ∧
        (∀ x, rot2Dₗᵢ (2 * Real.pi / m) x ∈ E ↔ x ∈ E) := by rfl

/-- Reflection invariance deduced from `HasDihedralSymmetry`. -/
theorem HasDihedralSymmetry.reflectAxis1_mem_iff {m : ℕ} {E : Set (EuclideanSpace ℝ (Fin 2))}
    (hE : HasDihedralSymmetry m E) (x : EuclideanSpace ℝ (Fin 2)) :
    reflectAxis1 x ∈ E ↔ x ∈ E :=
  hE.1 x

/-- Elementary rotation invariance deduced from `HasDihedralSymmetry`. -/
theorem HasDihedralSymmetry.rot_mem_iff {m : ℕ} {E : Set (EuclideanSpace ℝ (Fin 2))}
    (hE : HasDihedralSymmetry m E) (x : EuclideanSpace ℝ (Fin 2)) :
    rot2Dₗᵢ (2 * Real.pi / m) x ∈ E ↔ x ∈ E :=
  hE.2 x

/-- Invariance under arbitrary natural powers of the generating rotation. -/
theorem HasDihedralSymmetry.rot_pow_mem_iff {m : ℕ} {E : Set (EuclideanSpace ℝ (Fin 2))}
    (hE : HasDihedralSymmetry m E) (k : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    (rot2Dₗᵢ (2 * Real.pi / m) ^ k) x ∈ E ↔ x ∈ E := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, LinearIsometryEquiv.coe_mul, Function.comp_apply, ih]
    exact hE.rot_mem_iff x

/-- Invariance under integer-multiple rotations by angle $2\pi k / m$ ($k \in \mathbb{N}$). -/
theorem HasDihedralSymmetry.rot_nat_mul_mem_iff {m : ℕ} {E : Set (EuclideanSpace ℝ (Fin 2))}
    (hE : HasDihedralSymmetry m E) (k : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    rot2Dₗᵢ (2 * Real.pi * k / m) x ∈ E ↔ x ∈ E := by
  have h : rot2Dₗᵢ (2 * Real.pi * k / m) = rot2Dₗᵢ (2 * Real.pi / m) ^ k := by
    rw [rot2Dₗᵢ_pow]; congr 1; ring
  rw [h]
  exact hE.rot_pow_mem_iff k x

/-- Invariance under integer-multiple rotations by angle $2\pi k / m$ ($k \in \mathbb{Z}$). -/
theorem HasDihedralSymmetry.rot_int_mul_mem_iff {m : ℕ} {E : Set (EuclideanSpace ℝ (Fin 2))}
    (hE : HasDihedralSymmetry m E) (k : ℤ) (x : EuclideanSpace ℝ (Fin 2)) :
    rot2Dₗᵢ (2 * Real.pi * k / m) x ∈ E ↔ x ∈ E := by
  have hinv : ∀ y : EuclideanSpace ℝ (Fin 2),
      rot2Dₗᵢ (-(2 * Real.pi / m)) y ∈ E ↔ y ∈ E := fun y ↦ by
    have h := hE.rot_mem_iff (rot2Dₗᵢ (-(2 * Real.pi / m)) y)
    rw [rot2Dₗᵢ_add, add_neg_cancel, rot2Dₗᵢ_zero_apply] at h
    exact h.symm
  cases k with
  | ofNat n =>
    simpa [Int.cast_natCast] using hE.rot_nat_mul_mem_iff n x
  | negSucc n =>
    have h : rot2Dₗᵢ (2 * Real.pi * (Int.negSucc n : ℤ) / m) =
        rot2Dₗᵢ (-(2 * Real.pi / m)) ^ (n + 1) := by
      rw [rot2Dₗᵢ_pow]; congr 1; push_cast; ring
    rw [h]; clear h
    induction (n + 1) generalizing x with
    | zero => simp
    | succ j ih =>
      rw [pow_succ, LinearIsometryEquiv.coe_mul, Function.comp_apply]
      exact (ih _).trans (hinv x)

/-- $2$-fold dihedral symmetry implies reflection symmetry across the vertical coordinate axis. -/
theorem HasDihedralSymmetry.reflectAxis0_mem_iff_two {E : Set (EuclideanSpace ℝ (Fin 2))}
    (hE : HasDihedralSymmetry 2 E) (x : EuclideanSpace ℝ (Fin 2)) :
    reflectAxis0 x ∈ E ↔ x ∈ E := by
  have hpi : rot2Dₗᵢ (2 * Real.pi / ((2 : ℕ) : ℝ)) (reflectAxis1 x) = reflectAxis0 x := by
    rw [Nat.cast_ofNat, mul_div_cancel_left₀ _ two_ne_zero, rot2Dₗᵢ_pi]
    ext i; fin_cases i <;> simp
  rw [← hpi, hE.rot_mem_iff, hE.reflectAxis1_mem_iff]

/-- Preimage invariance under `reflectAxis1`. -/
theorem HasDihedralSymmetry.preimage_reflectAxis1 {m : ℕ} {E : Set (EuclideanSpace ℝ (Fin 2))}
    (hE : HasDihedralSymmetry m E) : reflectAxis1 ⁻¹' E = E := by
  ext x; exact hE.reflectAxis1_mem_iff x

/-- Preimage invariance under `rot2Dₗᵢ (2 * Real.pi / m)`. -/
theorem HasDihedralSymmetry.preimage_rot {m : ℕ} {E : Set (EuclideanSpace ℝ (Fin 2))}
    (hE : HasDihedralSymmetry m E) : rot2Dₗᵢ (2 * Real.pi / m) ⁻¹' E = E := by
  ext x; exact hE.rot_mem_iff x

/-- Image invariance under `reflectAxis1`. -/
theorem HasDihedralSymmetry.image_reflectAxis1 {m : ℕ} {E : Set (EuclideanSpace ℝ (Fin 2))}
    (hE : HasDihedralSymmetry m E) : reflectAxis1 '' E = E := by
  rw [reflectAxis1.image_eq_preimage_symm, reflectAxis1_symm]
  exact hE.preimage_reflectAxis1

/-- Image invariance under `rot2Dₗᵢ (2 * Real.pi / m)`. -/
theorem HasDihedralSymmetry.image_rot {m : ℕ} {E : Set (EuclideanSpace ℝ (Fin 2))}
    (hE : HasDihedralSymmetry m E) : rot2Dₗᵢ (2 * Real.pi / m) '' E = E := by
  rw [(rot2Dₗᵢ (2 * Real.pi / m)).image_eq_preimage_symm, rot2Dₗᵢ_symm]
  ext x
  have h := hE.rot_int_mul_mem_iff (-1) x
  simpa [neg_div] using h

/-- The empty set is $m$-fold dihedral symmetric for every $m$. -/
theorem hasDihedralSymmetry_empty (m : ℕ) : HasDihedralSymmetry m ∅ := by
  simp

/-- The whole plane `Set.univ` is $m$-fold dihedral symmetric for every $m$. -/
theorem hasDihedralSymmetry_univ (m : ℕ) : HasDihedralSymmetry m Set.univ := by
  simp

/-- Complements preserve $m$-fold dihedral symmetry. -/
theorem HasDihedralSymmetry.compl {m : ℕ} {E : Set (EuclideanSpace ℝ (Fin 2))}
    (hE : HasDihedralSymmetry m E) : HasDihedralSymmetry m Eᶜ :=
  ⟨fun x ↦ (hE.reflectAxis1_mem_iff x).not, fun x ↦ (hE.rot_mem_iff x).not⟩

/-- Intersections preserve $m$-fold dihedral symmetry. -/
theorem HasDihedralSymmetry.inter {m : ℕ} {E F : Set (EuclideanSpace ℝ (Fin 2))}
    (hE : HasDihedralSymmetry m E) (hF : HasDihedralSymmetry m F) :
    HasDihedralSymmetry m (E ∩ F) :=
  ⟨fun x ↦ and_congr (hE.reflectAxis1_mem_iff x) (hF.reflectAxis1_mem_iff x),
   fun x ↦ and_congr (hE.rot_mem_iff x) (hF.rot_mem_iff x)⟩

/-- Unions preserve $m$-fold dihedral symmetry. -/
theorem HasDihedralSymmetry.union {m : ℕ} {E F : Set (EuclideanSpace ℝ (Fin 2))}
    (hE : HasDihedralSymmetry m E) (hF : HasDihedralSymmetry m F) :
    HasDihedralSymmetry m (E ∪ F) :=
  ⟨fun x ↦ or_congr (hE.reflectAxis1_mem_iff x) (hF.reflectAxis1_mem_iff x),
   fun x ↦ or_congr (hE.rot_mem_iff x) (hF.rot_mem_iff x)⟩

/-- Set differences preserve $m$-fold dihedral symmetry. -/
theorem HasDihedralSymmetry.sdiff {m : ℕ} {E F : Set (EuclideanSpace ℝ (Fin 2))}
    (hE : HasDihedralSymmetry m E) (hF : HasDihedralSymmetry m F) :
    HasDihedralSymmetry m (E \ F) :=
  hE.inter hF.compl

/-- Arbitrary intersections preserve $m$-fold dihedral symmetry. -/
theorem HasDihedralSymmetry.iInter {m : ℕ} {ι : Type*}
    {E : ι → Set (EuclideanSpace ℝ (Fin 2))}
    (hE : ∀ i, HasDihedralSymmetry m (E i)) : HasDihedralSymmetry m (⋂ i, E i) :=
  ⟨fun x ↦ by simp only [Set.mem_iInter]; exact forall_congr' fun i ↦ (hE i).reflectAxis1_mem_iff x,
   fun x ↦ by simp only [Set.mem_iInter]; exact forall_congr' fun i ↦ (hE i).rot_mem_iff x⟩

/-- Arbitrary unions preserve $m$-fold dihedral symmetry. -/
theorem HasDihedralSymmetry.iUnion {m : ℕ} {ι : Type*}
    {E : ι → Set (EuclideanSpace ℝ (Fin 2))}
    (hE : ∀ i, HasDihedralSymmetry m (E i)) : HasDihedralSymmetry m (⋃ i, E i) :=
  ⟨fun x ↦ by simp only [Set.mem_iUnion]; exact exists_congr fun i ↦ (hE i).reflectAxis1_mem_iff x,
   fun x ↦ by simp only [Set.mem_iUnion]; exact exists_congr fun i ↦ (hE i).rot_mem_iff x⟩

/-- Topological closures preserve $m$-fold dihedral symmetry. -/
theorem HasDihedralSymmetry.closure {m : ℕ} {E : Set (EuclideanSpace ℝ (Fin 2))}
    (hE : HasDihedralSymmetry m E) : HasDihedralSymmetry m (_root_.closure E) := by
  refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
  · have h : reflectAxis1.toHomeomorph ⁻¹' _root_.closure E = _root_.closure E := by
      rw [Homeomorph.preimage_closure]
      exact congrArg _root_.closure hE.preimage_reflectAxis1
    exact Set.ext_iff.mp h x
  · have h : (rot2Dₗᵢ (2 * Real.pi / m)).toHomeomorph ⁻¹' _root_.closure E =
        _root_.closure E := by
      rw [Homeomorph.preimage_closure]
      exact congrArg _root_.closure hE.preimage_rot
    exact Set.ext_iff.mp h x

/-- Topological interiors preserve $m$-fold dihedral symmetry. -/
theorem HasDihedralSymmetry.interior {m : ℕ} {E : Set (EuclideanSpace ℝ (Fin 2))}
    (hE : HasDihedralSymmetry m E) : HasDihedralSymmetry m (_root_.interior E) := by
  refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
  · have h : reflectAxis1.toHomeomorph ⁻¹' _root_.interior E = _root_.interior E := by
      rw [Homeomorph.preimage_interior]
      exact congrArg _root_.interior hE.preimage_reflectAxis1
    exact Set.ext_iff.mp h x
  · have h : (rot2Dₗᵢ (2 * Real.pi / m)).toHomeomorph ⁻¹' _root_.interior E =
        _root_.interior E := by
      rw [Homeomorph.preimage_interior]
      exact congrArg _root_.interior hE.preimage_rot
    exact Set.ext_iff.mp h x

/-- Topological frontiers preserve $m$-fold dihedral symmetry. -/
theorem HasDihedralSymmetry.frontier {m : ℕ} {E : Set (EuclideanSpace ℝ (Fin 2))}
    (hE : HasDihedralSymmetry m E) : HasDihedralSymmetry m (_root_.frontier E) :=
  hE.closure.sdiff hE.interior

/-- Every open ball centered at the origin is $m$-fold dihedral symmetric for all
$m \in \mathbb{N}$. -/
theorem hasDihedralSymmetry_ball_zero (m : ℕ) (r : ℝ) :
    HasDihedralSymmetry m (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r) := by
  simp [dist_zero_right]

/-- Every closed ball centered at the origin is $m$-fold dihedral symmetric for all $m$. -/
theorem hasDihedralSymmetry_closedBall_zero (m : ℕ) (r : ℝ) :
    HasDihedralSymmetry m (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r) := by
  simp [dist_zero_right]

/-- Every sphere centered at the origin is $m$-fold dihedral symmetric for all
$m \in \mathbb{N}$. -/
theorem hasDihedralSymmetry_sphere_zero (m : ℕ) (r : ℝ) :
    HasDihedralSymmetry m (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) r) := by
  simp

/-- Every axis-aligned open ellipse `openEllipse a b` has $2$-fold dihedral symmetry. -/
theorem hasDihedralSymmetry_openEllipse_two (a b : ℝ) :
    HasDihedralSymmetry 2 (openEllipse a b) := by
  refine ⟨fun x ↦ reflectAxis1_mem_openEllipse_iff a b x, fun x ↦ ?_⟩
  rw [Nat.cast_ofNat, mul_div_cancel_left₀ _ two_ne_zero, rot2Dₗᵢ_pi]
  simp [mem_openEllipse_iff, neg_div]

/-- Non-vacuity negative witness: `openEllipse 1 2` does not have $3$-fold dihedral symmetry. -/
theorem not_hasDihedralSymmetry_openEllipse_three :
    ¬ HasDihedralSymmetry 3 (openEllipse 1 2) := by
  intro h3
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, (3 / 2 : ℝ)]
  have hx : x ∈ openEllipse 1 2 := by
    rw [mem_openEllipse_iff]
    change ((0 : ℝ) / 1) ^ 2 + ((3 / 2 : ℝ) / 2) ^ 2 < 1
    norm_num
  have hrot := (h3.rot_mem_iff x).mpr hx
  rw [mem_openEllipse_iff] at hrot
  have h2pi3 : (2 * Real.pi / ((3 : ℕ) : ℝ)) = Real.pi - Real.pi / 3 := by
    push_cast; ring
  have hsin : Real.sin (2 * Real.pi / ((3 : ℕ) : ℝ)) = Real.sqrt 3 / 2 := by
    rw [h2pi3, Real.sin_pi_sub, Real.sin_pi_div_three]
  have hcos : Real.cos (2 * Real.pi / ((3 : ℕ) : ℝ)) = -(1 / 2 : ℝ) := by
    rw [h2pi3, Real.cos_pi_sub, Real.cos_pi_div_three]
  simp only [rot2Dₗᵢ_apply_zero, rot2Dₗᵢ_apply_one, hsin, hcos] at hrot
  have hx0 : x 0 = 0 := rfl
  have hx1 : x 1 = 3 / 2 := rfl
  rw [hx0, hx1] at hrot
  norm_num [mul_pow] at hrot
  rw [div_pow, Real.sq_sqrt (by norm_num)] at hrot
  norm_num at hrot

end PlanarSetSymmetry

/-! ### 3. Dihedral Symmetry of Functions and Closed Symmetric Subspaces -/

section DihedralSymmetricFun

/-- Global $m$-fold dihedral symmetry of a function $f \colon \mathbb{R}^2 \to \alpha$. -/
def IsDihedralSymmetricFun (m : ℕ) {α : Type u} (f : EuclideanSpace ℝ (Fin 2) → α) : Prop :=
  (∀ x, f (reflectAxis1 x) = f x) ∧ (∀ x, f (rot2Dₗᵢ (2 * Real.pi / m) x) = f x)

/-- Definitional unfolding of `EuclideanGeometry.IsDihedralSymmetricFun`. -/
theorem isDihedralSymmetricFun_def (m : ℕ) {α : Type u} (f : EuclideanSpace ℝ (Fin 2) → α) :
    IsDihedralSymmetricFun m f =
      ((∀ x, f (reflectAxis1 x) = f x) ∧
        (∀ x, f (rot2Dₗᵢ (2 * Real.pi / m) x) = f x)) := by rfl

/-- Equivalence characterization of `EuclideanGeometry.IsDihedralSymmetricFun`. -/
@[simp, grind =] theorem isDihedralSymmetricFun_iff {m : ℕ} {α : Type u}
    {f : EuclideanSpace ℝ (Fin 2) → α} :
    IsDihedralSymmetricFun m f ↔
      (∀ x, f (reflectAxis1 x) = f x) ∧
        (∀ x, f (rot2Dₗᵢ (2 * Real.pi / m) x) = f x) := by rfl

/-- Restricted $m$-fold dihedral symmetry of a function on a subset $S \subseteq \mathbb{R}^2$. -/
def IsDihedralSymmetricFunOn (m : ℕ) {α : Type u} (S : Set (EuclideanSpace ℝ (Fin 2)))
    (f : EuclideanSpace ℝ (Fin 2) → α) : Prop :=
  ∀ x ∈ S, f (reflectAxis1 x) = f x ∧ f (rot2Dₗᵢ (2 * Real.pi / m) x) = f x

/-- Definitional unfolding of `EuclideanGeometry.IsDihedralSymmetricFunOn`. -/
theorem isDihedralSymmetricFunOn_def (m : ℕ) {α : Type u} (S : Set (EuclideanSpace ℝ (Fin 2)))
    (f : EuclideanSpace ℝ (Fin 2) → α) :
    IsDihedralSymmetricFunOn m S f =
      ∀ x ∈ S, f (reflectAxis1 x) = f x ∧ f (rot2Dₗᵢ (2 * Real.pi / m) x) = f x := by rfl

/-- Equivalence characterization of `EuclideanGeometry.IsDihedralSymmetricFunOn`. -/
@[simp, grind =] theorem isDihedralSymmetricFunOn_iff {m : ℕ} {α : Type u}
    {S : Set (EuclideanSpace ℝ (Fin 2))} {f : EuclideanSpace ℝ (Fin 2) → α} :
    IsDihedralSymmetricFunOn m S f ↔
      ∀ x ∈ S, f (reflectAxis1 x) = f x ∧ f (rot2Dₗᵢ (2 * Real.pi / m) x) = f x := by rfl

/-- Symmetry on `Set.univ` coincides with global dihedral symmetry. -/
theorem isDihedralSymmetricFunOn_univ_iff {m : ℕ} {α : Type u}
    {f : EuclideanSpace ℝ (Fin 2) → α} :
    IsDihedralSymmetricFunOn m Set.univ f ↔ IsDihedralSymmetricFun m f := by
  simp [forall_and]

/-- Reflection invariance deduced from `IsDihedralSymmetricFun`. -/
theorem IsDihedralSymmetricFun.reflectAxis1_eq {m : ℕ} {α : Type u}
    {f : EuclideanSpace ℝ (Fin 2) → α} (hf : IsDihedralSymmetricFun m f)
    (x : EuclideanSpace ℝ (Fin 2)) : f (reflectAxis1 x) = f x :=
  hf.1 x

/-- Elementary rotation invariance deduced from `IsDihedralSymmetricFun`. -/
theorem IsDihedralSymmetricFun.rot_eq {m : ℕ} {α : Type u}
    {f : EuclideanSpace ℝ (Fin 2) → α} (hf : IsDihedralSymmetricFun m f)
    (x : EuclideanSpace ℝ (Fin 2)) : f (rot2Dₗᵢ (2 * Real.pi / m) x) = f x :=
  hf.2 x

/-- Power-rotation invariance deduced from `IsDihedralSymmetricFun`. -/
theorem IsDihedralSymmetricFun.rot_pow_eq {m : ℕ} {α : Type u}
    {f : EuclideanSpace ℝ (Fin 2) → α} (hf : IsDihedralSymmetricFun m f) (k : ℕ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    f ((rot2Dₗᵢ (2 * Real.pi / m) ^ k) x) = f x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, LinearIsometryEquiv.coe_mul, Function.comp_apply, ih, hf.rot_eq]

/-- Integer-multiple rotation invariance ($k \in \mathbb{N}$) for `IsDihedralSymmetricFun`. -/
theorem IsDihedralSymmetricFun.rot_nat_mul_eq {m : ℕ} {α : Type u}
    {f : EuclideanSpace ℝ (Fin 2) → α} (hf : IsDihedralSymmetricFun m f) (k : ℕ)
    (x : EuclideanSpace ℝ (Fin 2)) : f (rot2Dₗᵢ (2 * Real.pi * k / m) x) = f x := by
  have h : rot2Dₗᵢ (2 * Real.pi * k / m) = rot2Dₗᵢ (2 * Real.pi / m) ^ k := by
    rw [rot2Dₗᵢ_pow]; congr 1; ring
  rw [h]
  exact hf.rot_pow_eq k x

/-- Integer-multiple rotation invariance ($k \in \mathbb{Z}$) for `IsDihedralSymmetricFun`. -/
theorem IsDihedralSymmetricFun.rot_int_mul_eq {m : ℕ} {α : Type u}
    {f : EuclideanSpace ℝ (Fin 2) → α} (hf : IsDihedralSymmetricFun m f) (k : ℤ)
    (x : EuclideanSpace ℝ (Fin 2)) : f (rot2Dₗᵢ (2 * Real.pi * k / m) x) = f x := by
  have hinv : ∀ y : EuclideanSpace ℝ (Fin 2),
      f (rot2Dₗᵢ (-(2 * Real.pi / m)) y) = f y := fun y ↦ by
    have h := hf.rot_eq (rot2Dₗᵢ (-(2 * Real.pi / m)) y)
    rw [rot2Dₗᵢ_add, add_neg_cancel, rot2Dₗᵢ_zero_apply] at h
    exact h.symm
  cases k with
  | ofNat n => simpa [Int.cast_natCast] using hf.rot_nat_mul_eq n x
  | negSucc n =>
    have h : rot2Dₗᵢ (2 * Real.pi * (Int.negSucc n : ℤ) / m) =
        rot2Dₗᵢ (-(2 * Real.pi / m)) ^ (n + 1) := by
      rw [rot2Dₗᵢ_pow]; congr 1; push_cast; ring
    rw [h]
    induction (n + 1) generalizing x with
    | zero => simp
    | succ j ih =>
      rw [pow_succ, LinearIsometryEquiv.coe_mul, Function.comp_apply, ih, hinv]

/-- Global dihedral symmetry is preserved by post-composition. -/
theorem IsDihedralSymmetricFun.comp {m : ℕ} {α : Type u} {β : Type*}
    {f : EuclideanSpace ℝ (Fin 2) → α} (hf : IsDihedralSymmetricFun m f) (g : α → β) :
    IsDihedralSymmetricFun m (g ∘ f) :=
  ⟨fun x ↦ congrArg g (hf.reflectAxis1_eq x), fun x ↦ congrArg g (hf.rot_eq x)⟩

/-- Global dihedral symmetry restricts to `IsDihedralSymmetricFunOn` on any set $S$. -/
theorem IsDihedralSymmetricFun.isDihedralSymmetricFunOn {m : ℕ} {α : Type u}
    {f : EuclideanSpace ℝ (Fin 2) → α} (hf : IsDihedralSymmetricFun m f)
    (S : Set (EuclideanSpace ℝ (Fin 2))) : IsDihedralSymmetricFunOn m S f :=
  fun x _ ↦ ⟨hf.reflectAxis1_eq x, hf.rot_eq x⟩

/-- Monotonicity of `IsDihedralSymmetricFunOn` under set inclusion. -/
theorem IsDihedralSymmetricFunOn.mono {m : ℕ} {α : Type u}
    {S₁ S₂ : Set (EuclideanSpace ℝ (Fin 2))} {f : EuclideanSpace ℝ (Fin 2) → α}
    (hsub : S₁ ⊆ S₂) (hf : IsDihedralSymmetricFunOn m S₂ f) :
    IsDihedralSymmetricFunOn m S₁ f :=
  fun x hx ↦ hf x (hsub hx)

/-- Restricted dihedral symmetry is preserved by post-composition. -/
theorem IsDihedralSymmetricFunOn.comp {m : ℕ} {α : Type u} {β : Type*}
    {S : Set (EuclideanSpace ℝ (Fin 2))} {f : EuclideanSpace ℝ (Fin 2) → α}
    (hf : IsDihedralSymmetricFunOn m S f) (g : α → β) :
    IsDihedralSymmetricFunOn m S (g ∘ f) :=
  fun x hx ↦ ⟨congrArg g (hf x hx).1, congrArg g (hf x hx).2⟩

/-- On an $m$-fold dihedral-symmetric set $S$, restricted symmetry propagates to all multiples of
$2\pi / m$. -/
theorem IsDihedralSymmetricFunOn.rot_nat_mul_eq {m : ℕ} {α : Type u}
    {S : Set (EuclideanSpace ℝ (Fin 2))} (hS : HasDihedralSymmetry m S)
    {f : EuclideanSpace ℝ (Fin 2) → α} (hf : IsDihedralSymmetricFunOn m S f) (k : ℕ)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ S) :
    f (rot2Dₗᵢ (2 * Real.pi * k / m) x) = f x := by
  have h : rot2Dₗᵢ (2 * Real.pi * k / m) = rot2Dₗᵢ (2 * Real.pi / m) ^ k := by
    rw [rot2Dₗᵢ_pow]; congr 1; ring
  rw [h]; clear h
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, LinearIsometryEquiv.coe_mul, Function.comp_apply]
    have hrx : rot2Dₗᵢ (2 * Real.pi / m) x ∈ S := (hS.rot_mem_iff x).mpr hx
    rw [ih hrx, (hf x hx).2]

/-- Preimages (in particular level sets and sublevel sets) of any $m$-fold dihedral symmetric
function have $m$-fold dihedral symmetry. -/
theorem IsDihedralSymmetricFun.hasDihedralSymmetry_preimage {m : ℕ} {α : Type u}
    {f : EuclideanSpace ℝ (Fin 2) → α} (hf : IsDihedralSymmetricFun m f) (t : Set α) :
    HasDihedralSymmetry m (f ⁻¹' t) :=
  ⟨fun x ↦ by simp [hf.reflectAxis1_eq x], fun x ↦ by simp [hf.rot_eq x]⟩

/-- Any radial function (depending only on `‖x‖`) is $m$-fold dihedral symmetric for all $m$. -/
theorem isDihedralSymmetricFun_of_norm_eq {α : Type u} {f : EuclideanSpace ℝ (Fin 2) → α}
    (hf : ∀ x y, ‖x‖ = ‖y‖ → f x = f y) (m : ℕ) : IsDihedralSymmetricFun m f :=
  ⟨fun x ↦ hf _ _ (reflectAxis1.norm_map x), fun x ↦ hf _ _ ((rot2Dₗᵢ _).norm_map x)⟩

/-- Positive witness: the Euclidean norm $x \mapsto \|x\|$ is $m$-fold dihedral symmetric. -/
theorem isDihedralSymmetricFun_norm (m : ℕ) :
    IsDihedralSymmetricFun m (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖) :=
  isDihedralSymmetricFun_of_norm_eq (fun _ _ h ↦ h) m

/-- Negative witness: the first coordinate projection fails $m$-fold dihedral symmetry for all
$m \ge 2$. -/
theorem not_isDihedralSymmetricFun_proj_zero {m : ℕ} (hm : 2 ≤ m) :
    ¬ IsDihedralSymmetricFun m (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) := by
  intro hf
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have h := hf.rot_eq e₀
  have he₀0 : e₀ 0 = 1 := rfl
  have he₀1 : e₀ 1 = 0 := rfl
  rw [rot2Dₗᵢ_apply_zero, he₀0, he₀1, mul_one, mul_zero, sub_zero] at h
  have hm_pos : (0 : ℝ) < m := by positivity
  have hm_ge : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hpos : 0 < 2 * Real.pi / (m : ℝ) := div_pos (by positivity) hm_pos
  have hle : 2 * Real.pi / (m : ℝ) ≤ Real.pi := by
    rw [div_le_iff₀ hm_pos]
    nlinarith [Real.pi_pos]
  have hlt : Real.cos (2 * Real.pi / (m : ℝ)) < 1 := by
    rw [← Real.cos_zero]
    exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hpos.le, hle⟩ hpos
  linarith

end DihedralSymmetricFun

/-! ### 4. Submodules and Topological Completeness -/

section Submodules

/-- The real vector subspace of globally $m$-fold dihedral symmetric functions
$\mathbb{R}^2 \to F$. -/
def dihedralSymmetricFunSubmodule (m : ℕ) (F : Type v) [AddCommGroup F] [Module ℝ F] :
    Submodule ℝ (EuclideanSpace ℝ (Fin 2) → F) where
  carrier := {f | IsDihedralSymmetricFun m f}
  zero_mem' := ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
  add_mem' {f g} hf hg :=
    ⟨fun x ↦ by simp [hf.reflectAxis1_eq x, hg.reflectAxis1_eq x],
     fun x ↦ by simp [hf.rot_eq x, hg.rot_eq x]⟩
  smul_mem' c {f} hf :=
    ⟨fun x ↦ by simp [hf.reflectAxis1_eq x], fun x ↦ by simp [hf.rot_eq x]⟩

/-- Set-level unfolding of `EuclideanGeometry.dihedralSymmetricFunSubmodule`. -/
theorem dihedralSymmetricFunSubmodule_def (m : ℕ) (F : Type v) [AddCommGroup F] [Module ℝ F] :
    (dihedralSymmetricFunSubmodule m F : Set (EuclideanSpace ℝ (Fin 2) → F)) =
      {f | IsDihedralSymmetricFun m f} := by rfl

/-- Membership characterization of `EuclideanGeometry.dihedralSymmetricFunSubmodule`. -/
@[simp, grind =] theorem mem_dihedralSymmetricFunSubmodule_iff {m : ℕ} {F : Type v}
    [AddCommGroup F] [Module ℝ F] {f : EuclideanSpace ℝ (Fin 2) → F} :
    f ∈ dihedralSymmetricFunSubmodule m F ↔ IsDihedralSymmetricFun m f := by rfl

/-- The real vector subspace of functions $\mathbb{R}^2 \to F$ that are $m$-fold dihedral
symmetric on $S \subseteq \mathbb{R}^2$. -/
def dihedralSymmetricFunOnSubmodule (m : ℕ) (S : Set (EuclideanSpace ℝ (Fin 2))) (F : Type v)
    [AddCommGroup F] [Module ℝ F] : Submodule ℝ (EuclideanSpace ℝ (Fin 2) → F) where
  carrier := {f | IsDihedralSymmetricFunOn m S f}
  zero_mem' _ _ := ⟨rfl, rfl⟩
  add_mem' {f g} hf hg x hx :=
    ⟨by simp [(hf x hx).1, (hg x hx).1], by simp [(hf x hx).2, (hg x hx).2]⟩
  smul_mem' c {f} hf x hx :=
    ⟨by simp [(hf x hx).1], by simp [(hf x hx).2]⟩

/-- Set-level unfolding of `EuclideanGeometry.dihedralSymmetricFunOnSubmodule`. -/
theorem dihedralSymmetricFunOnSubmodule_def (m : ℕ) (S : Set (EuclideanSpace ℝ (Fin 2)))
    (F : Type v) [AddCommGroup F] [Module ℝ F] :
    (dihedralSymmetricFunOnSubmodule m S F : Set (EuclideanSpace ℝ (Fin 2) → F)) =
      {f | IsDihedralSymmetricFunOn m S f} := by rfl

/-- Membership characterization of `EuclideanGeometry.dihedralSymmetricFunOnSubmodule`. -/
@[simp, grind =] theorem mem_dihedralSymmetricFunOnSubmodule_iff {m : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin 2))} {F : Type v} [AddCommGroup F] [Module ℝ F]
    {f : EuclideanSpace ℝ (Fin 2) → F} :
    f ∈ dihedralSymmetricFunOnSubmodule m S F ↔ IsDihedralSymmetricFunOn m S f := by rfl

/-- The real subspace of $m$-fold dihedral symmetric bounded continuous functions $S \to^b F$
on an $m$-fold dihedral-symmetric set $S \subseteq \mathbb{R}^2$. -/
noncomputable def dihedralSymmetricBoundedSubmodule (m : ℕ)
    (S : Set (EuclideanSpace ℝ (Fin 2))) (hS : HasDihedralSymmetry m S) (F : Type v)
    [NormedAddCommGroup F] [NormedSpace ℝ F] : Submodule ℝ (S →ᵇ F) where
  carrier :=
    {f : S →ᵇ F | ∀ x : S,
      f ⟨reflectAxis1 (x : EuclideanSpace ℝ (Fin 2)), (hS.reflectAxis1_mem_iff x).mpr x.2⟩ =
          f x ∧
        f ⟨rot2Dₗᵢ (2 * Real.pi / m) (x : EuclideanSpace ℝ (Fin 2)),
            (hS.rot_mem_iff x).mpr x.2⟩ =
          f x}
  zero_mem' _ := ⟨rfl, rfl⟩
  add_mem' {f g} hf hg x :=
    ⟨by simp [(hf x).1, (hg x).1], by simp [(hf x).2, (hg x).2]⟩
  smul_mem' c {f} hf x :=
    ⟨by simp [(hf x).1], by simp [(hf x).2]⟩

/-- Set-level unfolding of `EuclideanGeometry.dihedralSymmetricBoundedSubmodule`. -/
theorem dihedralSymmetricBoundedSubmodule_def (m : ℕ) (S : Set (EuclideanSpace ℝ (Fin 2)))
    (hS : HasDihedralSymmetry m S) (F : Type v) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    (dihedralSymmetricBoundedSubmodule m S hS F : Set (S →ᵇ F)) =
      {f : S →ᵇ F | ∀ x : S,
        f ⟨reflectAxis1 (x : EuclideanSpace ℝ (Fin 2)), (hS.reflectAxis1_mem_iff x).mpr x.2⟩ =
            f x ∧
          f ⟨rot2Dₗᵢ (2 * Real.pi / m) (x : EuclideanSpace ℝ (Fin 2)),
              (hS.rot_mem_iff x).mpr x.2⟩ =
            f x} := by rfl

/-- Membership characterization of `EuclideanGeometry.dihedralSymmetricBoundedSubmodule`. -/
@[simp, grind =] theorem mem_dihedralSymmetricBoundedSubmodule_iff {m : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin 2))} {hS : HasDihedralSymmetry m S} {F : Type v}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : S →ᵇ F} :
    f ∈ dihedralSymmetricBoundedSubmodule m S hS F ↔
      ∀ x : S,
        f ⟨reflectAxis1 (x : EuclideanSpace ℝ (Fin 2)), (hS.reflectAxis1_mem_iff x).mpr x.2⟩ =
            f x ∧
          f ⟨rot2Dₗᵢ (2 * Real.pi / m) (x : EuclideanSpace ℝ (Fin 2)),
              (hS.rot_mem_iff x).mpr x.2⟩ =
            f x := by rfl

/-- Closedness of `{f : X | IsDihedralSymmetricFunOn m S f}` in any `FunLike` topological
function space with continuous pointwise evaluation into a Hausdorff codomain. -/
theorem isClosed_setOf_isDihedralSymmetricFunOn (m : ℕ) (S : Set (EuclideanSpace ℝ (Fin 2)))
    {X : Type*} {F : Type*} [TopologicalSpace X] [TopologicalSpace F] [T2Space F]
    [FunLike X (EuclideanSpace ℝ (Fin 2)) F] [ContinuousEvalConst X (EuclideanSpace ℝ (Fin 2)) F] :
    IsClosed {f : X | IsDihedralSymmetricFunOn m S f} := by
  have heq : {f : X | IsDihedralSymmetricFunOn m S f} =
      ⋂ x ∈ S,
        ({f : X | f (reflectAxis1 x) = f x} ∩
          {f : X | f (rot2Dₗᵢ (2 * Real.pi / m) x) = f x}) := by
    ext f; simp
  rw [heq]
  refine isClosed_biInter fun x _ ↦ IsClosed.inter ?_ ?_
  · exact isClosed_eq (continuous_eval_const (reflectAxis1 x)) (continuous_eval_const x)
  · exact isClosed_eq (continuous_eval_const (rot2Dₗᵢ (2 * Real.pi / m) x))
      (continuous_eval_const x)

/-- Closedness of `{f : X | IsDihedralSymmetricFun m f}` in any `FunLike` topological
function space with continuous pointwise evaluation into a Hausdorff codomain. -/
theorem isClosed_setOf_isDihedralSymmetricFun (m : ℕ)
    {X : Type*} {F : Type*} [TopologicalSpace X] [TopologicalSpace F] [T2Space F]
    [FunLike X (EuclideanSpace ℝ (Fin 2)) F] [ContinuousEvalConst X (EuclideanSpace ℝ (Fin 2)) F] :
    IsClosed {f : X | IsDihedralSymmetricFun m f} := by
  have heq : {f : X | IsDihedralSymmetricFun m f} =
      {f : X | IsDihedralSymmetricFunOn m Set.univ f} := by
    ext f; exact isDihedralSymmetricFunOn_univ_iff.symm
  rw [heq]
  exact isClosed_setOf_isDihedralSymmetricFunOn m Set.univ

/-- Closedness of `dihedralSymmetricFunSubmodule m F` in the product topology. -/
theorem isClosed_dihedralSymmetricFunSubmodule (m : ℕ) (F : Type v) [AddCommGroup F]
    [Module ℝ F] [TopologicalSpace F] [T2Space F] :
    IsClosed (dihedralSymmetricFunSubmodule m F : Set (EuclideanSpace ℝ (Fin 2) → F)) := by
  have heq : (dihedralSymmetricFunSubmodule m F : Set (EuclideanSpace ℝ (Fin 2) → F)) =
      (⋂ x : EuclideanSpace ℝ (Fin 2), {f | f (reflectAxis1 x) = f x}) ∩
        (⋂ x : EuclideanSpace ℝ (Fin 2), {f | f (rot2Dₗᵢ (2 * Real.pi / m) x) = f x}) := by
    ext f; simp
  rw [heq]
  exact IsClosed.inter
    (isClosed_iInter fun x ↦ isClosed_eq (continuous_apply (reflectAxis1 x)) (continuous_apply x))
    (isClosed_iInter fun x ↦ isClosed_eq
      (continuous_apply (rot2Dₗᵢ (2 * Real.pi / m) x)) (continuous_apply x))

/-- Closedness of `dihedralSymmetricFunOnSubmodule m S F` in the product topology. -/
theorem isClosed_dihedralSymmetricFunOnSubmodule (m : ℕ) (S : Set (EuclideanSpace ℝ (Fin 2)))
    (F : Type v) [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [T2Space F] :
    IsClosed (dihedralSymmetricFunOnSubmodule m S F : Set (EuclideanSpace ℝ (Fin 2) → F)) := by
  have heq : (dihedralSymmetricFunOnSubmodule m S F : Set (EuclideanSpace ℝ (Fin 2) → F)) =
      ⋂ x ∈ S,
        ({f | f (reflectAxis1 x) = f x} ∩ {f | f (rot2Dₗᵢ (2 * Real.pi / m) x) = f x}) := by
    ext f; simp
  rw [heq]
  refine isClosed_biInter fun x _ ↦ IsClosed.inter ?_ ?_
  · exact isClosed_eq (continuous_apply (reflectAxis1 x)) (continuous_apply x)
  · exact isClosed_eq (continuous_apply (rot2Dₗᵢ (2 * Real.pi / m) x)) (continuous_apply x)

/-- Closedness of the dihedral-symmetric subtype predicate in any `FunLike` space over $S$ with
continuous pointwise evaluation into a Hausdorff space $F$ (covering `C(S, F)` and `S →ᵇ F`). -/
theorem isClosed_setOf_dihedralSymmetricSubtype (m : ℕ) {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hS : HasDihedralSymmetry m S) {X : Type*} {F : Type*} [TopologicalSpace X]
    [TopologicalSpace F] [T2Space F] [FunLike X S F] [ContinuousEvalConst X S F] :
    IsClosed {f : X | ∀ x : S,
      f ⟨reflectAxis1 (x : EuclideanSpace ℝ (Fin 2)), (hS.reflectAxis1_mem_iff x).mpr x.2⟩ =
          f x ∧
        f ⟨rot2Dₗᵢ (2 * Real.pi / m) (x : EuclideanSpace ℝ (Fin 2)),
            (hS.rot_mem_iff x).mpr x.2⟩ =
          f x} := by
  have heq : {f : X | ∀ x : S,
      f ⟨reflectAxis1 (x : EuclideanSpace ℝ (Fin 2)), (hS.reflectAxis1_mem_iff x).mpr x.2⟩ =
          f x ∧
        f ⟨rot2Dₗᵢ (2 * Real.pi / m) (x : EuclideanSpace ℝ (Fin 2)),
            (hS.rot_mem_iff x).mpr x.2⟩ =
          f x} =
      ⋂ x : S,
        ({f : X | f ⟨reflectAxis1 (x : EuclideanSpace ℝ (Fin 2)),
            (hS.reflectAxis1_mem_iff x).mpr x.2⟩ = f x} ∩
          {f : X | f ⟨rot2Dₗᵢ (2 * Real.pi / m) (x : EuclideanSpace ℝ (Fin 2)),
            (hS.rot_mem_iff x).mpr x.2⟩ = f x}) := by
    ext f; simp
  rw [heq]
  refine isClosed_iInter fun x ↦ IsClosed.inter ?_ ?_
  · exact isClosed_eq (continuous_eval_const _) (continuous_eval_const x)
  · exact isClosed_eq (continuous_eval_const _) (continuous_eval_const x)

/-- The subspace `dihedralSymmetricBoundedSubmodule m S hS F` is closed in `S →ᵇ F`. -/
theorem isClosed_dihedralSymmetricBoundedSubmodule (m : ℕ) (S : Set (EuclideanSpace ℝ (Fin 2)))
    (hS : HasDihedralSymmetry m S) (F : Type v) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    IsClosed (dihedralSymmetricBoundedSubmodule m S hS F : Set (S →ᵇ F)) :=
  isClosed_setOf_dihedralSymmetricSubtype m hS (X := S →ᵇ F) (F := F)

/-- When $F$ is complete, `dihedralSymmetricBoundedSubmodule m S hS F` is a complete subset of
`S →ᵇ F`. -/
theorem isComplete_dihedralSymmetricBoundedSubmodule (m : ℕ)
    (S : Set (EuclideanSpace ℝ (Fin 2))) (hS : HasDihedralSymmetry m S) (F : Type v)
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] :
    IsComplete (dihedralSymmetricBoundedSubmodule m S hS F : Set (S →ᵇ F)) :=
  (isClosed_dihedralSymmetricBoundedSubmodule m S hS F).isComplete

/-- When $F$ is a Banach space, the closed subspace `dihedralSymmetricBoundedSubmodule m S hS F`
is a complete metric space (hence Banach). -/
instance instCompleteSpaceDihedralSymmetricBoundedSubmodule (m : ℕ)
    (S : Set (EuclideanSpace ℝ (Fin 2))) (hS : HasDihedralSymmetry m S) (F : Type v)
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] :
    CompleteSpace (dihedralSymmetricBoundedSubmodule m S hS F) :=
  IsClosed.completeSpace_coe (hs := isClosed_dihedralSymmetricBoundedSubmodule m S hS F)

end Submodules

end EuclideanGeometry
