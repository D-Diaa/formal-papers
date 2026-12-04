module

public import Mathlib.Data.ZMod.Defs
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RingTheory.PrincipalIdealDomain
public import PaperLib.RingTheory.Artinian.PrincipalIdeal

import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import PaperLib.RingTheory.Artinian.QuasiFrobenius

/-!
# Two-by-Two Smith Normal Form over Artinian Local Principal Ideal Rings

This module constructs explicit elementary `2 × 2` matrices in
`Matrix.GeneralLinearGroup (Fin 2) R` and develops the `2 × 2` Smith Normal Form,
determinant-valuation identity, kernel parametrization, and kernel wedge-vanishing theorem over
commutative Artinian local principal ideal rings, together with concrete `ZMod` evaluations and
sharpness witnesses.

## Main declarations

- `PaperLib.Matrix.swapGL`, `PaperLib.Matrix.swapGL_val`, `PaperLib.Matrix.swapGL_inv`,
  `PaperLib.Matrix.det_swapGL`, `PaperLib.Matrix.GeneralLinearGroup.det_swapGL`,
  `PaperLib.Matrix.diagUnitGL`, `PaperLib.Matrix.diagUnitGL_val`, `PaperLib.Matrix.diagUnitGL_inv`,
  `PaperLib.Matrix.diagUnitGL_one`, `PaperLib.Matrix.diagUnitGL_mul`,
  `PaperLib.Matrix.det_diagUnitGL`, `PaperLib.Matrix.GeneralLinearGroup.det_diagUnitGL`,
  `PaperLib.Matrix.transvection01GL`, `PaperLib.Matrix.transvection01GL_val`,
  `PaperLib.Matrix.transvection01GL_inv`, `PaperLib.Matrix.transvection01GL_zero`,
  `PaperLib.Matrix.transvection01GL_add`, `PaperLib.Matrix.det_transvection01GL`,
  `PaperLib.Matrix.GeneralLinearGroup.det_transvection01GL`, `PaperLib.Matrix.transvection10GL`,
  `PaperLib.Matrix.transvection10GL_val`, `PaperLib.Matrix.transvection10GL_inv`,
  `PaperLib.Matrix.transvection10GL_zero`, `PaperLib.Matrix.transvection10GL_add`,
  `PaperLib.Matrix.det_transvection10GL`,
  `PaperLib.Matrix.GeneralLinearGroup.det_transvection10GL`,
  `PaperLib.Matrix.fin_two_mulVec_wedge`: explicit elementary `2 × 2` general
  linear matrices and `2 × 2` wedge identity over a commutative ring `R`.
- `PaperLib.Matrix.exists_smithNormalForm_fin_two_of_isLocalRing`,
  `PaperLib.Matrix.smithNormalForm_fin_two_det`,
  `PaperLib.Matrix.mulVec_eq_zero_iff_of_smithNormalForm`,
  `PaperLib.Matrix.fin_two_mulVec_det_eq_zero_of_det_ne_zero`: `2 × 2` Smith Normal Form over a
  commutative Artinian local principal ideal ring `(R, (π))`, determinant-valuation
  characterization, explicit kernel parametrization, and vanishing of the `2 × 2` wedge product on
  `ker M` when `M.det ≠ 0`.
- `PaperLib.ZMod.exists_smithNormalForm_nonDiag_eight`,
  `PaperLib.ZMod.fin_two_mulVec_eq_zero_of_det_ne_zero_two`,
  `PaperLib.ZMod.exists_fin_two_mulVec_det_ne_zero_four`,
  `PaperLib.ZMod.exists_fin_two_mulVec_det_ne_zero_six`: concrete `ZMod 8` SNF and wedge evaluation,
  `ZMod 2` field base case, and `ZMod 4` / `ZMod 6` sharpness counterexamples.
-/

public section

namespace PaperLib

open scoped _root_.Matrix

namespace Matrix

section ElementaryGLTwo

variable (R : Type*) [CommRing R]

/-- The `2 × 2` swap matrix `[[0, 1], [1, 0]]` as an element of
`Matrix.GeneralLinearGroup (Fin 2) R`. -/
@[expose] def swapGL : _root_.Matrix.GeneralLinearGroup (Fin 2) R where
  val := _root_.Matrix.of fun i j : Fin 2 ↦ if i.1 = j.1 then (0 : R) else 1
  inv := _root_.Matrix.of fun i j : Fin 2 ↦ if i.1 = j.1 then (0 : R) else 1
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [_root_.Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [_root_.Matrix.mul_apply, Fin.sum_univ_two]

/-- Matrix coercion of `PaperLib.Matrix.swapGL R`. -/
@[simp, grind =]
theorem swapGL_val :
    (swapGL R).1 = _root_.Matrix.of fun i j : Fin 2 ↦ if i.1 = j.1 then (0 : R) else 1 :=
  rfl

/-- `PaperLib.Matrix.swapGL R` is involutive, so its inverse equals itself. -/
@[simp, grind =]
theorem swapGL_inv : (swapGL R)⁻¹ = swapGL R :=
  Units.ext rfl

/-- The matrix determinant of `PaperLib.Matrix.swapGL R` is `-1`. -/
@[grind =]
theorem det_swapGL : (swapGL R).1.det = -1 := by
  rw [swapGL_val, _root_.Matrix.det_fin_two]
  simp

/-- The unit determinant of `PaperLib.Matrix.swapGL R` in `Rˣ` is `-1`. -/
@[simp, grind =]
theorem GeneralLinearGroup.det_swapGL :
    _root_.Matrix.GeneralLinearGroup.det (swapGL R) = -1 := by
  ext
  rw [_root_.Matrix.GeneralLinearGroup.val_det_apply, PaperLib.Matrix.det_swapGL]
  simp

variable {R}

/-- The `2 × 2` diagonal unit matrix `Matrix.diagonal ![u₀, u₁]` as an element of
`Matrix.GeneralLinearGroup (Fin 2) R`. -/
@[expose] def diagUnitGL (u₀ u₁ : Rˣ) : _root_.Matrix.GeneralLinearGroup (Fin 2) R where
  val := _root_.Matrix.diagonal ![(u₀ : R), (u₁ : R)]
  inv := _root_.Matrix.diagonal ![(↑u₀⁻¹ : R), (↑u₁⁻¹ : R)]
  val_inv := by
    rw [_root_.Matrix.diagonal_mul_diagonal, ← _root_.Matrix.diagonal_one]
    congr 1
    ext i
    fin_cases i <;> simp
  inv_val := by
    rw [_root_.Matrix.diagonal_mul_diagonal, ← _root_.Matrix.diagonal_one]
    congr 1
    ext i
    fin_cases i <;> simp

/-- Matrix coercion of `PaperLib.Matrix.diagUnitGL u₀ u₁`. -/
@[simp, grind =]
theorem diagUnitGL_val (u₀ u₁ : Rˣ) :
    (diagUnitGL u₀ u₁).1 = _root_.Matrix.diagonal ![(u₀ : R), (u₁ : R)] :=
  rfl

/-- Inverse of `PaperLib.Matrix.diagUnitGL u₀ u₁`. -/
@[simp, grind =]
theorem diagUnitGL_inv (u₀ u₁ : Rˣ) :
    (diagUnitGL u₀ u₁)⁻¹ = diagUnitGL u₀⁻¹ u₁⁻¹ :=
  Units.ext rfl

/-- `PaperLib.Matrix.diagUnitGL 1 1` is the identity in
`Matrix.GeneralLinearGroup (Fin 2) R`. -/
@[simp, grind =]
theorem diagUnitGL_one : diagUnitGL (1 : Rˣ) 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Multiplicativity of `PaperLib.Matrix.diagUnitGL`. -/
@[simp, grind =]
theorem diagUnitGL_mul (u₀ u₁ v₀ v₁ : Rˣ) :
    diagUnitGL u₀ u₁ * diagUnitGL v₀ v₁ = diagUnitGL (u₀ * v₀) (u₁ * v₁) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [_root_.Matrix.mul_apply, Fin.sum_univ_two]

/-- The matrix determinant of `PaperLib.Matrix.diagUnitGL u₀ u₁` is
`(u₀ : R) * (u₁ : R)`. -/
@[grind =]
theorem det_diagUnitGL (u₀ u₁ : Rˣ) : (diagUnitGL u₀ u₁).1.det = (u₀ : R) * (u₁ : R) := by
  simp [Fin.prod_univ_two]

/-- The unit determinant of `PaperLib.Matrix.diagUnitGL u₀ u₁` in `Rˣ` is `u₀ * u₁`. -/
@[simp, grind =]
theorem GeneralLinearGroup.det_diagUnitGL (u₀ u₁ : Rˣ) :
    _root_.Matrix.GeneralLinearGroup.det (diagUnitGL u₀ u₁) = u₀ * u₁ := by
  ext
  rw [_root_.Matrix.GeneralLinearGroup.val_det_apply, PaperLib.Matrix.det_diagUnitGL,
    Units.val_mul]

/-- The `2 × 2` upper-triangular shear `[[1, c], [0, 1]]` as an element of
`Matrix.GeneralLinearGroup (Fin 2) R`. -/
@[expose] def transvection01GL (c : R) : _root_.Matrix.GeneralLinearGroup (Fin 2) R where
  val := _root_.Matrix.of fun i j : Fin 2 ↦
    if i.1 = 0 ∧ j.1 = 1 then c else if i.1 = j.1 then 1 else 0
  inv := _root_.Matrix.of fun i j : Fin 2 ↦
    if i.1 = 0 ∧ j.1 = 1 then -c else if i.1 = j.1 then 1 else 0
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [_root_.Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [_root_.Matrix.mul_apply, Fin.sum_univ_two]

/-- Matrix coercion of `PaperLib.Matrix.transvection01GL c`. -/
@[simp, grind =]
theorem transvection01GL_val (c : R) :
    (transvection01GL c).1 =
      _root_.Matrix.of fun i j : Fin 2 ↦
        if i.1 = 0 ∧ j.1 = 1 then c else if i.1 = j.1 then 1 else 0 :=
  rfl

/-- Inverse of `PaperLib.Matrix.transvection01GL c`. -/
@[simp, grind =]
theorem transvection01GL_inv (c : R) : (transvection01GL c)⁻¹ = transvection01GL (-c) :=
  Units.ext rfl

/-- `PaperLib.Matrix.transvection01GL 0` is the identity in
`Matrix.GeneralLinearGroup (Fin 2) R`. -/
@[simp, grind =]
theorem transvection01GL_zero : transvection01GL (0 : R) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Additivity of `PaperLib.Matrix.transvection01GL`. -/
@[simp, grind =]
theorem transvection01GL_add (c d : R) :
    transvection01GL c * transvection01GL d = transvection01GL (c + d) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [_root_.Matrix.mul_apply, Fin.sum_univ_two, add_comm]

/-- The matrix determinant of `PaperLib.Matrix.transvection01GL c` is `1`. -/
@[grind =]
theorem det_transvection01GL (c : R) : (transvection01GL c).1.det = 1 := by
  rw [transvection01GL_val, _root_.Matrix.det_fin_two]
  simp

/-- The unit determinant of `PaperLib.Matrix.transvection01GL c` in `Rˣ` is `1`. -/
@[simp, grind =]
theorem GeneralLinearGroup.det_transvection01GL (c : R) :
    _root_.Matrix.GeneralLinearGroup.det (transvection01GL c) = 1 := by
  ext
  rw [_root_.Matrix.GeneralLinearGroup.val_det_apply, PaperLib.Matrix.det_transvection01GL,
    Units.val_one]

/-- The `2 × 2` lower-triangular shear `[[1, 0], [c, 1]]` as an element of
`Matrix.GeneralLinearGroup (Fin 2) R`. -/
@[expose] def transvection10GL (c : R) : _root_.Matrix.GeneralLinearGroup (Fin 2) R where
  val := _root_.Matrix.of fun i j : Fin 2 ↦
    if i.1 = 1 ∧ j.1 = 0 then c else if i.1 = j.1 then 1 else 0
  inv := _root_.Matrix.of fun i j : Fin 2 ↦
    if i.1 = 1 ∧ j.1 = 0 then -c else if i.1 = j.1 then 1 else 0
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [_root_.Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [_root_.Matrix.mul_apply, Fin.sum_univ_two]

/-- Matrix coercion of `PaperLib.Matrix.transvection10GL c`. -/
@[simp, grind =]
theorem transvection10GL_val (c : R) :
    (transvection10GL c).1 =
      _root_.Matrix.of fun i j : Fin 2 ↦
        if i.1 = 1 ∧ j.1 = 0 then c else if i.1 = j.1 then 1 else 0 :=
  rfl

/-- Inverse of `PaperLib.Matrix.transvection10GL c`. -/
@[simp, grind =]
theorem transvection10GL_inv (c : R) : (transvection10GL c)⁻¹ = transvection10GL (-c) :=
  Units.ext rfl

/-- `PaperLib.Matrix.transvection10GL 0` is the identity in
`Matrix.GeneralLinearGroup (Fin 2) R`. -/
@[simp, grind =]
theorem transvection10GL_zero : transvection10GL (0 : R) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Additivity of `PaperLib.Matrix.transvection10GL`. -/
@[simp, grind =]
theorem transvection10GL_add (c d : R) :
    transvection10GL c * transvection10GL d = transvection10GL (c + d) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [_root_.Matrix.mul_apply, Fin.sum_univ_two]

/-- The matrix determinant of `PaperLib.Matrix.transvection10GL c` is `1`. -/
@[grind =]
theorem det_transvection10GL (c : R) : (transvection10GL c).1.det = 1 := by
  rw [transvection10GL_val, _root_.Matrix.det_fin_two]
  simp

/-- The unit determinant of `PaperLib.Matrix.transvection10GL c` in `Rˣ` is `1`. -/
@[simp, grind =]
theorem GeneralLinearGroup.det_transvection10GL (c : R) :
    _root_.Matrix.GeneralLinearGroup.det (transvection10GL c) = 1 := by
  ext
  rw [_root_.Matrix.GeneralLinearGroup.val_det_apply, PaperLib.Matrix.det_transvection10GL,
    Units.val_one]

private lemma swapGL_mul_entries (M : _root_.Matrix (Fin 2) (Fin 2) R) :
    ((swapGL R).1 * M) 0 0 = M 1 0 ∧ ((swapGL R).1 * M) 0 1 = M 1 1 ∧
      ((swapGL R).1 * M) 1 0 = M 0 0 ∧ ((swapGL R).1 * M) 1 1 = M 0 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [_root_.Matrix.mul_apply, Fin.sum_univ_two]

private lemma mul_swapGL_entries (M : _root_.Matrix (Fin 2) (Fin 2) R) :
    (M * (swapGL R).1) 0 0 = M 0 1 ∧ (M * (swapGL R).1) 0 1 = M 0 0 ∧
      (M * (swapGL R).1) 1 0 = M 1 1 ∧ (M * (swapGL R).1) 1 1 = M 1 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [_root_.Matrix.mul_apply, Fin.sum_univ_two]

private lemma transvection10_mul_mul_transvection01_entries
    (M : _root_.Matrix (Fin 2) (Fin 2) R) (a b : R) :
    let N := (transvection10GL a).1 * M * (transvection01GL b).1
    N 0 0 = M 0 0 ∧ N 0 1 = M 0 1 + b * M 0 0 ∧
      N 1 0 = M 1 0 + a * M 0 0 ∧
      N 1 1 = M 1 1 + a * M 0 1 + b * (M 1 0 + a * M 0 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · simp only [_root_.Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, transvection10GL_val,
        transvection01GL_val, _root_.Matrix.of_apply, Fin.val_zero, Fin.val_one, one_ne_zero,
        zero_ne_one, and_false, false_and, and_self, ↓reduceIte, one_mul, zero_mul, add_zero]
      ring

private lemma diagUnitGL_mul_diagonal (u₀ u₁ : Rˣ) (d₀ d₁ : R) :
    (diagUnitGL u₀ u₁).1 * _root_.Matrix.diagonal ![d₀, d₁] =
      _root_.Matrix.diagonal ![(u₀ : R) * d₀, (u₁ : R) * d₁] := by
  rw [diagUnitGL_val, _root_.Matrix.diagonal_mul_diagonal]
  congr 1
  ext i
  fin_cases i <;> simp

/-- Exterior `2 × 2` wedge identity: for `A : Matrix (Fin 2) (Fin 2) R` and `y, y' : Fin 2 → R`,
`(A *ᵥ y) 0 * (A *ᵥ y') 1 - (A *ᵥ y') 0 * (A *ᵥ y) 1 = A.det * (y 0 * y' 1 - y' 0 * y 1)`. -/
theorem fin_two_mulVec_wedge (A : _root_.Matrix (Fin 2) (Fin 2) R) (y y' : Fin 2 → R) :
    (A *ᵥ y) 0 * (A *ᵥ y') 1 - (A *ᵥ y') 0 * (A *ᵥ y) 1 =
      A.det * (y 0 * y' 1 - y' 0 * y 1) := by
  simp [_root_.Matrix.mulVec, dotProduct, Fin.sum_univ_two, _root_.Matrix.det_fin_two]
  ring

end ElementaryGLTwo

section SmithNormalForm

variable {R : Type*} [CommRing R] [_root_.IsLocalRing R] [_root_.IsArtinianRing R]

private lemma exists_unit_mul_pow_localVal_of_any {π : R}
    (hπ : _root_.IsLocalRing.maximalIdeal R = _root_.Ideal.span {π}) (x : R) :
    ∃ u : Rˣ, x = (u : R) * π ^ PaperLib.IsLocalRing.localVal R x := by
  rcases eq_or_ne x 0 with rfl | hx
  · refine ⟨1, ?_⟩
    rw [Units.val_one, one_mul, PaperLib.IsLocalRing.localVal_zero,
      PaperLib.IsLocalRing.pow_nilpotencyIndex_eq_zero hπ]
  · exact PaperLib.IsLocalRing.exists_unit_mul_pow_localVal hπ hx

private lemma exists_swap_min_localVal (M : _root_.Matrix (Fin 2) (Fin 2) R) :
    ∃ U V : _root_.Matrix.GeneralLinearGroup (Fin 2) R,
      PaperLib.IsLocalRing.localVal R ((U.1 * M * V.1) 0 0) ≤
          PaperLib.IsLocalRing.localVal R ((U.1 * M * V.1) 0 1) ∧
        PaperLib.IsLocalRing.localVal R ((U.1 * M * V.1) 0 0) ≤
          PaperLib.IsLocalRing.localVal R ((U.1 * M * V.1) 1 0) ∧
        PaperLib.IsLocalRing.localVal R ((U.1 * M * V.1) 0 0) ≤
          PaperLib.IsLocalRing.localVal R ((U.1 * M * V.1) 1 1) := by
  let v₀ : ℕ :=
    min (PaperLib.IsLocalRing.localVal R (M 0 0)) (PaperLib.IsLocalRing.localVal R (M 0 1))
  let v₁ : ℕ :=
    min (PaperLib.IsLocalRing.localVal R (M 1 0)) (PaperLib.IsLocalRing.localVal R (M 1 1))
  have hrow : ∃ U : _root_.Matrix.GeneralLinearGroup (Fin 2) R,
      min (PaperLib.IsLocalRing.localVal R ((U.1 * M) 0 0))
          (PaperLib.IsLocalRing.localVal R ((U.1 * M) 0 1)) ≤
          PaperLib.IsLocalRing.localVal R ((U.1 * M) 1 0) ∧
        min (PaperLib.IsLocalRing.localVal R ((U.1 * M) 0 0))
          (PaperLib.IsLocalRing.localVal R ((U.1 * M) 0 1)) ≤
          PaperLib.IsLocalRing.localVal R ((U.1 * M) 1 1) := by
    by_cases hle : v₀ ≤ v₁
    · refine ⟨1, ?_, ?_⟩
      · simpa only [Units.val_one, _root_.Matrix.one_mul] using le_trans hle (min_le_left _ _)
      · simpa only [Units.val_one, _root_.Matrix.one_mul] using le_trans hle (min_le_right _ _)
    · refine ⟨swapGL R, ?_, ?_⟩
      · have hle' : v₁ ≤ v₀ := le_of_not_ge hle
        rw [(swapGL_mul_entries M).1, (swapGL_mul_entries M).2.1,
          (swapGL_mul_entries M).2.2.1]
        exact le_trans hle' (min_le_left _ _)
      · have hle' : v₁ ≤ v₀ := le_of_not_ge hle
        rw [(swapGL_mul_entries M).1, (swapGL_mul_entries M).2.1,
          (swapGL_mul_entries M).2.2.2]
        exact le_trans hle' (min_le_right _ _)
  rcases hrow with ⟨U, hr₀, hr₁⟩
  let A : _root_.Matrix (Fin 2) (Fin 2) R := U.1 * M
  by_cases hc :
      PaperLib.IsLocalRing.localVal R (A 0 0) ≤ PaperLib.IsLocalRing.localVal R (A 0 1)
  · have hmin :
        min (PaperLib.IsLocalRing.localVal R (A 0 0))
            (PaperLib.IsLocalRing.localVal R (A 0 1)) =
          PaperLib.IsLocalRing.localVal R (A 0 0) :=
      min_eq_left hc
    refine ⟨U, 1, ?_, ?_, ?_⟩ <;> simp only [Units.val_one, _root_.Matrix.mul_one]
    · exact hc
    · rw [← hmin]; exact hr₀
    · rw [← hmin]; exact hr₁
  · have hc' :
        PaperLib.IsLocalRing.localVal R (A 0 1) ≤ PaperLib.IsLocalRing.localVal R (A 0 0) :=
      le_of_not_ge hc
    have hmin :
        min (PaperLib.IsLocalRing.localVal R (A 0 0))
            (PaperLib.IsLocalRing.localVal R (A 0 1)) =
          PaperLib.IsLocalRing.localVal R (A 0 1) :=
      min_eq_right hc'
    refine ⟨U, swapGL R, ?_, ?_, ?_⟩
    · rw [(mul_swapGL_entries A).1, (mul_swapGL_entries A).2.1]
      exact hc'
    · rw [(mul_swapGL_entries A).1, (mul_swapGL_entries A).2.2.1, ← hmin]
      exact hr₁
    · rw [(mul_swapGL_entries A).1, (mul_swapGL_entries A).2.2.2, ← hmin]
      exact hr₀

/-- Every `2 × 2` matrix `M` over a commutative Artinian local principal ideal ring `(R, (π))`
admits a Smith Normal Form: there exist `U, V ∈ Matrix.GeneralLinearGroup (Fin 2) R` and
exponents `α ≤ β ≤ PaperLib.IsLocalRing.nilpotencyIndex R` with
`U.1 * M * V.1 = Matrix.diagonal ![π ^ α, π ^ β]`. -/
theorem exists_smithNormalForm_fin_two_of_isLocalRing [IsPrincipalIdealRing R]
    (M : _root_.Matrix (Fin 2) (Fin 2) R) {π : R}
    (hπ : _root_.IsLocalRing.maximalIdeal R = _root_.Ideal.span {π}) :
    ∃ (U V : _root_.Matrix.GeneralLinearGroup (Fin 2) R) (α β : ℕ),
      α ≤ β ∧ β ≤ PaperLib.IsLocalRing.nilpotencyIndex R ∧
        U.1 * M * V.1 = _root_.Matrix.diagonal ![π ^ α, π ^ β] := by
  obtain ⟨U₁, V₁, h01, h10, h11⟩ := exists_swap_min_localVal M
  let M₁ : _root_.Matrix (Fin 2) (Fin 2) R := U₁.1 * M * V₁.1
  obtain ⟨r, hr⟩ : M₁ 0 0 ∣ M₁ 0 1 := PaperLib.IsLocalRing.dvd_iff_localVal_le.mpr h01
  obtain ⟨q, hq⟩ : M₁ 0 0 ∣ M₁ 1 0 := PaperLib.IsLocalRing.dvd_iff_localVal_le.mpr h10
  have hdvd11 : M₁ 0 0 ∣ M₁ 1 1 := PaperLib.IsLocalRing.dvd_iff_localVal_le.mpr h11
  let L : _root_.Matrix.GeneralLinearGroup (Fin 2) R := transvection10GL (-q)
  let R' : _root_.Matrix.GeneralLinearGroup (Fin 2) R := transvection01GL (-r)
  let M₂ : _root_.Matrix (Fin 2) (Fin 2) R := L.1 * M₁ * R'.1
  have hent := transvection10_mul_mul_transvection01_entries M₁ (-q) (-r)
  have hM₂_00 : M₂ 0 0 = M₁ 0 0 := hent.1
  have hM₂_01 : M₂ 0 1 = 0 := by
    rw [show M₂ = L.1 * M₁ * R'.1 from rfl, hent.2.1, hr]
    ring
  have hM₂_10 : M₂ 1 0 = 0 := by
    rw [show M₂ = L.1 * M₁ * R'.1 from rfl, hent.2.2.1, hq]
    ring
  have hM₂_11 : M₂ 1 1 = M₁ 1 1 - q * M₁ 0 1 := by
    rw [show M₂ = L.1 * M₁ * R'.1 from rfl, hent.2.2.2, hq]
    ring
  have h00_dvd_11 : M₂ 0 0 ∣ M₂ 1 1 := by
    rw [hM₂_00, hM₂_11]
    exact dvd_sub hdvd11 (dvd_mul_of_dvd_right ⟨r, hr⟩ q)
  let α : ℕ := PaperLib.IsLocalRing.localVal R (M₂ 0 0)
  let β : ℕ := PaperLib.IsLocalRing.localVal R (M₂ 1 1)
  have hαβ : α ≤ β := PaperLib.IsLocalRing.dvd_iff_localVal_le.mp h00_dvd_11
  have hβ : β ≤ PaperLib.IsLocalRing.nilpotencyIndex R :=
    PaperLib.IsLocalRing.localVal_le_nilpotencyIndex _
  obtain ⟨u₀, hu₀⟩ := exists_unit_mul_pow_localVal_of_any hπ (M₂ 0 0)
  obtain ⟨u₁, hu₁⟩ := exists_unit_mul_pow_localVal_of_any hπ (M₂ 1 1)
  refine ⟨diagUnitGL u₀⁻¹ u₁⁻¹ * L * U₁, V₁ * R', α, β, hαβ, hβ, ?_⟩
  have hM₂_diag : M₂ = _root_.Matrix.diagonal ![M₂ 0 0, M₂ 1 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hM₂_01, hM₂_10]
  have hprod : (diagUnitGL u₀⁻¹ u₁⁻¹ * L * U₁).1 * M * (V₁ * R').1 =
      (diagUnitGL u₀⁻¹ u₁⁻¹).1 * _root_.Matrix.diagonal ![M₂ 0 0, M₂ 1 1] := by
    rw [← hM₂_diag]
    simp only [M₂, M₁, _root_.Matrix.GeneralLinearGroup.coe_mul, _root_.Matrix.mul_assoc]
  rw [hprod, diagUnitGL_mul_diagonal]
  congr 1
  ext i
  fin_cases i
  · change (↑u₀⁻¹ : R) * M₂ 0 0 = π ^ α
    rw [hu₀, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
  · change (↑u₁⁻¹ : R) * M₂ 1 1 = π ^ β
    rw [hu₁, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]

/-- Determinant-valuation theorem for `2 × 2` Smith Normal Form over `(R, (π))`: if
`U.1 * M * V.1 = Matrix.diagonal ![π ^ α, π ^ β]` and `M.det ≠ 0`, then
`α + β < PaperLib.IsLocalRing.nilpotencyIndex R`,
`PaperLib.IsLocalRing.localVal R M.det = α + β`, and `M.det = (w : R) * π ^ (α + β)` for some
unit `w : Rˣ`. -/
theorem smithNormalForm_fin_two_det
    {π : R} (hπ : _root_.IsLocalRing.maximalIdeal R = _root_.Ideal.span {π})
    {M : _root_.Matrix (Fin 2) (Fin 2) R}
    {U V : _root_.Matrix.GeneralLinearGroup (Fin 2) R} {α β : ℕ}
    (hSNF : U.1 * M * V.1 = _root_.Matrix.diagonal ![π ^ α, π ^ β])
    (hdet : M.det ≠ 0) :
    α + β < PaperLib.IsLocalRing.nilpotencyIndex R ∧
      PaperLib.IsLocalRing.localVal R M.det = α + β ∧
      ∃ w : Rˣ, M.det = (w : R) * π ^ (α + β) := by
  have hdet_eq : (U.1.det * V.1.det) * M.det = π ^ (α + β) := by
    have hd := congrArg _root_.Matrix.det hSNF
    rw [_root_.Matrix.det_mul, _root_.Matrix.det_mul, _root_.Matrix.det_diagonal,
      Fin.prod_univ_two] at hd
    simpa [pow_add, mul_comm, mul_left_comm, mul_assoc] using hd
  let u : Rˣ :=
    _root_.Matrix.GeneralLinearGroup.det U * _root_.Matrix.GeneralLinearGroup.det V
  let w : Rˣ := u⁻¹
  have hw : M.det = (w : R) * π ^ (α + β) := by
    have hu : (u : R) * M.det = π ^ (α + β) := by
      simpa [u, _root_.Matrix.GeneralLinearGroup.val_det_apply] using hdet_eq
    calc
      M.det = ((w * u : Rˣ) : R) * M.det := by simp [w]
      _ = (w : R) * ((u : R) * M.det) := by rw [Units.val_mul, mul_assoc]
      _ = (w : R) * π ^ (α + β) := by rw [hu]
  have hpow_ne : π ^ (α + β) ≠ 0 := by
    intro h0
    apply hdet
    rw [hw, h0, mul_zero]
  have hlt : α + β < PaperLib.IsLocalRing.nilpotencyIndex R := by
    by_contra hge
    exact hpow_ne ((PaperLib.IsLocalRing.pow_eq_zero_iff_nilpotencyIndex_le hπ).mpr
      (Nat.le_of_not_lt hge))
  refine ⟨hlt, ?_, ⟨w, hw⟩⟩
  rw [hw, PaperLib.IsLocalRing.localVal_unit_mul_pow hπ w hlt.le]

private lemma pow_mul_eq_zero_iff_exists_pow_sub_mul
    {π : R} (hπ : _root_.IsLocalRing.maximalIdeal R = _root_.Ideal.span {π}) (k : ℕ) (z : R) :
    π ^ k * z = 0 ↔ ∃ r : R, z = π ^ (PaperLib.IsLocalRing.nilpotencyIndex R - k) * r := by
  let n : ℕ := PaperLib.IsLocalRing.nilpotencyIndex R
  by_cases hk : n ≤ k
  · have hpk : π ^ k = 0 :=
      (PaperLib.IsLocalRing.pow_eq_zero_iff_nilpotencyIndex_le hπ).mpr hk
    have hsub : PaperLib.IsLocalRing.nilpotencyIndex R - k = 0 := Nat.sub_eq_zero_of_le hk
    simp [hpk, hsub]
  · have hk_lt : k < n := Nat.lt_of_not_ge hk
    constructor
    · intro hmul
      rcases eq_or_ne z 0 with rfl | hz
      · exact ⟨0, by simp⟩
      · obtain ⟨u, hu⟩ := PaperLib.IsLocalRing.exists_unit_mul_pow_localVal hπ hz
        have hpow_eq : (u : R) * π ^ (k + PaperLib.IsLocalRing.localVal R z) = 0 := by
          calc
            (u : R) * π ^ (k + PaperLib.IsLocalRing.localVal R z) =
                π ^ k * ((u : R) * π ^ PaperLib.IsLocalRing.localVal R z) := by
                  rw [pow_add]; ring
            _ = π ^ k * z := by rw [← hu]
            _ = 0 := hmul
        have hzero : π ^ (k + PaperLib.IsLocalRing.localVal R z) = 0 :=
          u.isUnit.mul_right_eq_zero.mp hpow_eq
        have hle_sum : n ≤ k + PaperLib.IsLocalRing.localVal R z :=
          (PaperLib.IsLocalRing.pow_eq_zero_iff_nilpotencyIndex_le hπ).mp hzero
        have hle_sub : n - k ≤ PaperLib.IsLocalRing.localVal R z :=
          Nat.sub_le_iff_le_add'.mpr hle_sum
        obtain ⟨r, hr⟩ :=
          (PaperLib.IsLocalRing.pow_dvd_iff_le_localVal hπ (Nat.sub_le n k)).mpr hle_sub
        exact ⟨r, hr⟩
    · rintro ⟨r, rfl⟩
      rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hk_lt.le,
        PaperLib.IsLocalRing.pow_nilpotencyIndex_eq_zero hπ, zero_mul]

/-- Kernel characterization in Smith Normal Form: if
`U.1 * M * V.1 = Matrix.diagonal ![π ^ α, π ^ β]`, then `M *ᵥ x = 0` if and only if `x` is a
`V.1`-image of `![π ^ (nilpotencyIndex R - α) * r, π ^ (nilpotencyIndex R - β) * s]`. -/
theorem mulVec_eq_zero_iff_of_smithNormalForm
    {π : R} (hπ : _root_.IsLocalRing.maximalIdeal R = _root_.Ideal.span {π})
    {M : _root_.Matrix (Fin 2) (Fin 2) R}
    {U V : _root_.Matrix.GeneralLinearGroup (Fin 2) R} {α β : ℕ}
    (hSNF : U.1 * M * V.1 = _root_.Matrix.diagonal ![π ^ α, π ^ β])
    (x : Fin 2 → R) :
    M *ᵥ x = 0 ↔
      ∃ r s : R,
        x = V.1 *ᵥ
          ![π ^ (PaperLib.IsLocalRing.nilpotencyIndex R - α) * r,
            π ^ (PaperLib.IsLocalRing.nilpotencyIndex R - β) * s] := by
  let y : Fin 2 → R := V⁻¹.1 *ᵥ x
  have hxy : x = V.1 *ᵥ y := by
    simp [y, _root_.Matrix.mulVec_mulVec]
  have hmul_iff : M *ᵥ x = 0 ↔ _root_.Matrix.diagonal ![π ^ α, π ^ β] *ᵥ y = 0 := by
    rw [← hSNF, _root_.Matrix.mul_assoc, ← _root_.Matrix.mulVec_mulVec,
      ← _root_.Matrix.mulVec_mulVec, ← hxy]
    constructor
    · intro hx
      rw [hx, _root_.Matrix.mulVec_zero]
    · intro hux
      have h := congrArg (fun v ↦ U⁻¹.1 *ᵥ v) hux
      simpa [_root_.Matrix.mulVec_mulVec] using h
  rw [hmul_iff]
  have hdiag_iff : _root_.Matrix.diagonal ![π ^ α, π ^ β] *ᵥ y = 0 ↔
      π ^ α * y 0 = 0 ∧ π ^ β * y 1 = 0 := by
    constructor
    · intro hy
      refine ⟨?_, ?_⟩
      · have h0 := congrFun hy 0
        simpa [_root_.Matrix.mulVec_diagonal] using h0
      · have h1 := congrFun hy 1
        simpa [_root_.Matrix.mulVec_diagonal] using h1
    · rintro ⟨h0, h1⟩
      ext i
      fin_cases i
      · simpa [_root_.Matrix.mulVec_diagonal] using h0
      · simpa [_root_.Matrix.mulVec_diagonal] using h1
  rw [hdiag_iff, pow_mul_eq_zero_iff_exists_pow_sub_mul hπ α (y 0),
    pow_mul_eq_zero_iff_exists_pow_sub_mul hπ β (y 1)]
  constructor
  · rintro ⟨⟨r, hr⟩, ⟨s, hs⟩⟩
    refine ⟨r, s, ?_⟩
    rw [hxy]
    congr 1
    ext i
    fin_cases i <;> simp [hr, hs]
  · rintro ⟨r, s, hx⟩
    have hy_eq : y = ![π ^ (PaperLib.IsLocalRing.nilpotencyIndex R - α) * r,
        π ^ (PaperLib.IsLocalRing.nilpotencyIndex R - β) * s] := by
      dsimp [y]
      rw [hx, _root_.Matrix.mulVec_mulVec]
      simp
    exact ⟨⟨r, by simpa using congrFun hy_eq 0⟩, ⟨s, by simpa using congrFun hy_eq 1⟩⟩

/-- Over a commutative Artinian local principal ideal ring `R`, if `M : Matrix (Fin 2) (Fin 2) R`
has nonzero determinant `M.det ≠ 0`, then any two kernel vectors `x, x'` (`M *ᵥ x = 0` and
`M *ᵥ x' = 0`) have vanishing `2 × 2` wedge determinant: `x 0 * x' 1 = x' 0 * x 1`. -/
theorem fin_two_mulVec_det_eq_zero_of_det_ne_zero [IsPrincipalIdealRing R]
    {M : _root_.Matrix (Fin 2) (Fin 2) R} {x x' : Fin 2 → R}
    (hdet : M.det ≠ 0) (hx : M *ᵥ x = 0) (hx' : M *ᵥ x' = 0) :
    x 0 * x' 1 = x' 0 * x 1 := by
  let π : R := Submodule.IsPrincipal.generator (_root_.IsLocalRing.maximalIdeal R)
  have hπ : _root_.IsLocalRing.maximalIdeal R = _root_.Ideal.span {π} :=
    (Submodule.IsPrincipal.span_singleton_generator (_root_.IsLocalRing.maximalIdeal R)).symm
  obtain ⟨U, V, α, β, -, -, hSNF⟩ := exists_smithNormalForm_fin_two_of_isLocalRing M hπ
  obtain ⟨hsum, -, -⟩ := smithNormalForm_fin_two_det hπ hSNF hdet
  obtain ⟨r, s, rfl⟩ := (mulVec_eq_zero_iff_of_smithNormalForm hπ hSNF x).mp hx
  obtain ⟨r', s', rfl⟩ := (mulVec_eq_zero_iff_of_smithNormalForm hπ hSNF x').mp hx'
  set n : ℕ := PaperLib.IsLocalRing.nilpotencyIndex R
  have hge : n ≤ (n - α) + (n - β) := by omega
  have hpow : π ^ ((n - α) + (n - β)) = 0 :=
    (PaperLib.IsLocalRing.pow_eq_zero_iff_nilpotencyIndex_le hπ).mpr hge
  have hy01 :
      ![π ^ (n - α) * r, π ^ (n - β) * s] 0 *
        ![π ^ (n - α) * r', π ^ (n - β) * s'] 1 = 0 := by
    calc
      ![π ^ (n - α) * r, π ^ (n - β) * s] 0 *
          ![π ^ (n - α) * r', π ^ (n - β) * s'] 1
          = (π ^ (n - α) * r) * (π ^ (n - β) * s') := rfl
      _ = π ^ ((n - α) + (n - β)) * (r * s') := by rw [pow_add]; ring
      _ = 0 := by rw [hpow, zero_mul]
  have hy10 :
      ![π ^ (n - α) * r', π ^ (n - β) * s'] 0 *
        ![π ^ (n - α) * r, π ^ (n - β) * s] 1 = 0 := by
    calc
      ![π ^ (n - α) * r', π ^ (n - β) * s'] 0 *
          ![π ^ (n - α) * r, π ^ (n - β) * s] 1
          = (π ^ (n - α) * r') * (π ^ (n - β) * s) := rfl
      _ = π ^ ((n - α) + (n - β)) * (r' * s) := by rw [pow_add]; ring
      _ = 0 := by rw [hpow, zero_mul]
  have hw := fin_two_mulVec_wedge V.1
    ![π ^ (n - α) * r, π ^ (n - β) * s] ![π ^ (n - α) * r', π ^ (n - β) * s']
  rw [hy01, hy10, sub_zero, mul_zero, sub_eq_zero] at hw
  exact hw

end SmithNormalForm

end Matrix

section ConcreteWitnesses

namespace ZMod

attribute [local instance] PaperLib.ZMod.isArtinianRing_of_neZero
attribute [local instance] PaperLib.ZMod.isLocalRing_eight

/-- Explicit `2 × 2` Smith Normal Form, `localVal`, and nonzero kernel wedge evaluation over
`ZMod 8` for the non-diagonal matrix `[[1, 1], [1, 5]]` of determinant `4`. -/
theorem exists_smithNormalForm_nonDiag_eight :
    let M : _root_.Matrix (Fin 2) (Fin 2) (_root_.ZMod 8) :=
      _root_.Matrix.of fun i j : Fin 2 ↦
        if i.1 = 1 ∧ j.1 = 1 then 5 else 1
    let U : _root_.Matrix.GeneralLinearGroup (Fin 2) (_root_.ZMod 8) :=
      PaperLib.Matrix.transvection10GL (-1)
    let V : _root_.Matrix.GeneralLinearGroup (Fin 2) (_root_.ZMod 8) :=
      PaperLib.Matrix.transvection01GL (-1)
    let x : Fin 2 → _root_.ZMod 8 := ![6, 2]
    let x' : Fin 2 → _root_.ZMod 8 := ![2, 6]
    M 0 1 ≠ 0 ∧ M 1 0 ≠ 0 ∧ M.det = 4 ∧ M.det ≠ 0 ∧
      PaperLib.IsLocalRing.localVal (_root_.ZMod 8) M.det = 2 ∧
      U.1 * M * V.1 =
        _root_.Matrix.diagonal ![(2 : _root_.ZMod 8) ^ 0, (2 : _root_.ZMod 8) ^ 2] ∧
      M *ᵥ x = 0 ∧ M *ᵥ x' = 0 ∧
      x 0 * x' 1 = 4 ∧ x' 0 * x 1 = 4 ∧ x 0 * x' 1 = x' 0 * x 1 := by
  dsimp only
  let M : _root_.Matrix (Fin 2) (Fin 2) (_root_.ZMod 8) :=
    _root_.Matrix.of fun i j : Fin 2 ↦ if i.1 = 1 ∧ j.1 = 1 then 5 else 1
  let U : _root_.Matrix.GeneralLinearGroup (Fin 2) (_root_.ZMod 8) :=
    PaperLib.Matrix.transvection10GL (-1)
  let V : _root_.Matrix.GeneralLinearGroup (Fin 2) (_root_.ZMod 8) :=
    PaperLib.Matrix.transvection01GL (-1)
  let x : Fin 2 → _root_.ZMod 8 := ![6, 2]
  let x' : Fin 2 → _root_.ZMod 8 := ![2, 6]
  have hdet : M.det = 4 := by
    rw [_root_.Matrix.det_fin_two]
    decide
  have hdet_ne : M.det ≠ 0 := by
    rw [hdet]
    decide
  have hval : PaperLib.IsLocalRing.localVal (_root_.ZMod 8) M.det = 2 := by
    rw [hdet]
    exact PaperLib.ZMod.localVal_eight_four
  have hsnf :
      U.1 * M * V.1 =
        _root_.Matrix.diagonal ![(2 : _root_.ZMod 8) ^ 0, (2 : _root_.ZMod 8) ^ 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  have hx : M *ᵥ x = 0 := by
    ext i
    fin_cases i <;> decide
  have hx' : M *ᵥ x' = 0 := by
    ext i
    fin_cases i <;> decide
  have hwedge : x 0 * x' 1 = x' 0 * x 1 :=
    PaperLib.Matrix.fin_two_mulVec_det_eq_zero_of_det_ne_zero hdet_ne hx hx'
  refine ⟨by decide, by decide, hdet, hdet_ne, hval, hsnf, hx, hx', by decide, by decide, hwedge⟩

/-- Field base case over `ZMod 2`: every `2 × 2` matrix with nonzero determinant has trivial
kernel. -/
theorem fin_two_mulVec_eq_zero_of_det_ne_zero_two
    (M : _root_.Matrix (Fin 2) (Fin 2) (_root_.ZMod 2)) (x : Fin 2 → _root_.ZMod 2)
    (hdet : M.det ≠ 0) (hx : M *ᵥ x = 0) : x = 0 := by
  have hmul : M.adjugate *ᵥ (M *ᵥ x) = M.det • x := by
    rw [_root_.Matrix.mulVec_mulVec, _root_.Matrix.adjugate_mul, _root_.Matrix.smul_mulVec,
      _root_.Matrix.one_mulVec]
  rw [hx, _root_.Matrix.mulVec_zero] at hmul
  have hunit : IsUnit M.det := Ne.isUnit hdet
  rcases hunit with ⟨u, hu⟩
  have hux : (u : _root_.ZMod 2) • x = 0 := by
    rw [hu]
    exact hmul.symm
  have h1 : (↑u⁻¹ : _root_.ZMod 2) • ((u : _root_.ZMod 2) • x) = 0 := by
    rw [hux, smul_zero]
  rw [smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul] at h1
  exact h1

private theorem isLocalRing_four : _root_.IsLocalRing (_root_.ZMod 4) :=
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  inferInstanceAs (_root_.IsLocalRing (_root_.ZMod (2 ^ 2)))

attribute [local instance] isLocalRing_four

/-- Sharpness of `M.det ≠ 0` over `ZMod 4`: the Artinian local PIR `ZMod 4` admits a singular
diagonal matrix `Matrix.diagonal ![2, 0]` (`M.det = 0`) with kernel vectors `x, x'` satisfying
`x 0 * x' 1 ≠ x' 0 * x 1`. -/
theorem exists_fin_two_mulVec_det_ne_zero_four :
    _root_.IsLocalRing (_root_.ZMod 4) ∧ _root_.IsArtinianRing (_root_.ZMod 4) ∧
      IsPrincipalIdealRing (_root_.ZMod 4) ∧
      let M : _root_.Matrix (Fin 2) (Fin 2) (_root_.ZMod 4) := _root_.Matrix.diagonal ![2, 0]
      M.det = 0 ∧
        ∃ x x' : Fin 2 → _root_.ZMod 4,
          M *ᵥ x = 0 ∧ M *ᵥ x' = 0 ∧ x 0 * x' 1 ≠ x' 0 * x 1 := by
  refine ⟨inferInstance, inferInstance, inferInstance, ?_, ?_⟩
  · simp [_root_.Matrix.det_diagonal, Fin.prod_univ_two]
  · refine ⟨![2, 0], ![0, 1], ?_, ?_, by decide⟩
    · ext i
      fin_cases i <;> decide
    · ext i
      fin_cases i <;> simp [_root_.Matrix.mulVec_diagonal]

/-- Sharpness of locality over `ZMod 6`: the non-local Artinian PIR `ZMod 6` admits a matrix
`M = Matrix.diagonal ![3, 3]` with `M.det ≠ 0` and kernel vectors `x, x'` satisfying
`x 0 * x' 1 ≠ x' 0 * x 1`. -/
theorem exists_fin_two_mulVec_det_ne_zero_six :
    _root_.IsArtinianRing (_root_.ZMod 6) ∧ IsPrincipalIdealRing (_root_.ZMod 6) ∧
      ¬ _root_.IsLocalRing (_root_.ZMod 6) ∧
      ∃ (M : _root_.Matrix (Fin 2) (Fin 2) (_root_.ZMod 6)) (x x' : Fin 2 → _root_.ZMod 6),
        M.det ≠ 0 ∧ M *ᵥ x = 0 ∧ M *ᵥ x' = 0 ∧ x 0 * x' 1 ≠ x' 0 * x 1 := by
  refine ⟨inferInstance, inferInstance, fun hloc ↦ ?_, ?_⟩
  · have hsum : (3 : _root_.ZMod 6) + 4 = 1 := by decide
    rcases hloc.isUnit_or_isUnit_of_add_one hsum with h3 | h4
    · rcases h3 with ⟨u, hu⟩
      have hmul : (u : _root_.ZMod 6) * (↑u⁻¹ : _root_.ZMod 6) = 1 := u.mul_inv
      rw [hu] at hmul
      have h2 :
          (2 : _root_.ZMod 6) * ((3 : _root_.ZMod 6) * (↑u⁻¹ : _root_.ZMod 6)) =
            (2 : _root_.ZMod 6) * 1 :=
        congrArg (2 * ·) hmul
      rw [← mul_assoc, show (2 : _root_.ZMod 6) * 3 = 0 from by decide, zero_mul, mul_one] at h2
      exact (by decide : (0 : _root_.ZMod 6) ≠ 2) h2
    · rcases h4 with ⟨u, hu⟩
      have hmul : (u : _root_.ZMod 6) * (↑u⁻¹ : _root_.ZMod 6) = 1 := u.mul_inv
      rw [hu] at hmul
      have h3 :
          (3 : _root_.ZMod 6) * ((4 : _root_.ZMod 6) * (↑u⁻¹ : _root_.ZMod 6)) =
            (3 : _root_.ZMod 6) * 1 :=
        congrArg (3 * ·) hmul
      rw [← mul_assoc, show (3 : _root_.ZMod 6) * 4 = 0 from by decide, zero_mul, mul_one] at h3
      exact (by decide : (0 : _root_.ZMod 6) ≠ 3) h3
  · refine ⟨_root_.Matrix.diagonal ![3, 3], ![2, 0], ![0, 2], ?_, ?_, ?_, by decide⟩
    · rw [_root_.Matrix.det_diagonal, Fin.prod_univ_two]
      decide
    · ext i
      fin_cases i <;> decide
    · ext i
      fin_cases i <;> decide

end ZMod

end ConcreteWitnesses

end PaperLib
