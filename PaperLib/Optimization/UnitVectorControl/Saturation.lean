module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Componentwise Actuator Saturation, Deadzone Sector Bounds, and Polytopic Matrix Hulls

Symmetric componentwise actuator saturation, deadzone nonlinearities, sector inequalities for
linear feedback differences, standard simplices, polytopic convex hulls of matrices, and positive
(semi)definite convex combination stability for Linear Matrix Inequality (LMI) synthesis.

## Main declarations

- **Scalar saturation and deadzone**: `Dynamics.satScalar`, `Dynamics.deadzoneScalar`,
  `Dynamics.satScalar_def`, `Dynamics.deadzoneScalar_def`, `Dynamics.satScalar_add_deadzoneScalar`,
  `Dynamics.deadzoneScalar_add_satScalar`, `Dynamics.satScalar_zero_left`,
  `Dynamics.deadzoneScalar_zero_left`, `Dynamics.abs_satScalar_le`, `Dynamics.satScalar_mem_Icc`,
  `Dynamics.satScalar_eq_self_of_abs_le`, `Dynamics.satScalar_eq_of_le`,
  `Dynamics.satScalar_eq_neg_of_le_neg`, `Dynamics.deadzoneScalar_eq_zero_of_abs_le`,
  `Dynamics.deadzoneScalar_eq_sub_of_le`, `Dynamics.deadzoneScalar_eq_add_of_le_neg`,
  `Dynamics.satScalar_neg`, `Dynamics.deadzoneScalar_neg`, `Dynamics.deadzoneScalar_eq_zero_iff`,
  `Dynamics.deadzoneScalar_mul_sub_nonpos`, `Dynamics.deadzoneScalar_mul_sub_neg_of_lt`,
  `Dynamics.deadzoneScalar_mul_sub_neg_of_lt_neg`.
- **Vector saturation and deadzone**: `Dynamics.satVec`, `Dynamics.deadzoneVec`,
  `Dynamics.satVec_def`, `Dynamics.deadzoneVec_def`, `Dynamics.satVec_apply`,
  `Dynamics.deadzoneVec_apply`, `Dynamics.satVec_add_deadzoneVec`,
  `Dynamics.deadzoneVec_add_satVec`, `Dynamics.abs_satVec_le`,
  `Dynamics.deadzoneVec_eq_zero_of_forall_abs_le`, `Dynamics.deadzoneVec_eq_zero_iff`,
  `Dynamics.deadzoneVec_sum_mul_sub_nonpos`, `Dynamics.deadzoneVec_sector_sum_nonpos`,
  `Dynamics.deadzoneVec_sector_sum_nonpos_sub`, `Dynamics.dotProduct_diagonal_mulVec_eq_sum`,
  `Dynamics.deadzoneVec_sector_dotProduct_nonpos`,
  `Dynamics.deadzoneVec_sector_dotProduct_nonpos_sub`,
  `Dynamics.deadzoneVec_dotProduct_diagonal_le`.
- **Polytopic matrix hulls and LMI convexity**: `Dynamics.unitSimplex`,
  `Dynamics.unitSimplex_def`, `Dynamics.mem_unitSimplex_iff`, `Dynamics.unitSimplex_zero_eq_empty`,
  `Dynamics.exists_pos_of_mem_unitSimplex`, `Dynamics.single_mem_unitSimplex`,
  `Dynamics.unitSimplex_nonempty_iff`, `Dynamics.convex_unitSimplex`, `Dynamics.polytopeHull`,
  `Dynamics.polytopeHull_def`, `Dynamics.mem_polytopeHull_iff`, `Dynamics.vertex_mem_polytopeHull`,
  `Dynamics.convex_polytopeHull`, `Dynamics.posSemidef_convex_sum`, `Dynamics.posDef_convex_sum`,
  `Dynamics.negPosDef_convex_sum`, `Dynamics.negPosSemidef_convex_sum`,
  `Dynamics.posSemidef_of_mem_polytopeHull`, `Dynamics.posDef_of_mem_polytopeHull`,
  `Dynamics.negPosDef_of_mem_polytopeHull`, `Dynamics.negPosSemidef_of_mem_polytopeHull`.
- **Benchmark and sharpness witnesses**: `Dynamics.deadzoneScalar_active_saturation_witness`,
  `Dynamics.deadzoneScalar_sector_sharpness_witness`, `Dynamics.deadzoneVec_sector_witness`,
  `Dynamics.polytopeHull_negPosDef_witness`.
-/

@[expose] public section

open Matrix

namespace Dynamics

/-! ### 1. Scalar Saturation and Deadzone Sector Inequalities -/

section ScalarSaturation

/-- Symmetric scalar saturation of `u` at level `uBar`, defined as `max (-uBar) (min uBar u)`. -/
def satScalar (uBar u : ℝ) : ℝ := max (-uBar) (min uBar u)

/-- Symmetric scalar deadzone nonlinearity `u - satScalar uBar u`. -/
def deadzoneScalar (uBar u : ℝ) : ℝ := u - satScalar uBar u

/-- Definitional unfolding of `satScalar`. -/
theorem satScalar_def (uBar u : ℝ) : satScalar uBar u = max (-uBar) (min uBar u) := rfl

/-- Definitional unfolding of `deadzoneScalar`. -/
theorem deadzoneScalar_def (uBar u : ℝ) : deadzoneScalar uBar u = u - satScalar uBar u := rfl

/-- Decomposition `satScalar uBar u + deadzoneScalar uBar u = u`. -/
@[simp, grind =]
theorem satScalar_add_deadzoneScalar (uBar u : ℝ) :
    satScalar uBar u + deadzoneScalar uBar u = u := add_sub_cancel _ _

/-- Decomposition `deadzoneScalar uBar u + satScalar uBar u = u`. -/
@[simp, grind =]
theorem deadzoneScalar_add_satScalar (uBar u : ℝ) :
    deadzoneScalar uBar u + satScalar uBar u = u := sub_add_cancel _ _

/-- Zero-threshold saturation collapses identically to `0`. -/
@[simp]
theorem satScalar_zero_left (u : ℝ) : satScalar 0 u = 0 := by simp [satScalar_def]

/-- Zero-threshold deadzone equals the identity. -/
@[simp]
theorem deadzoneScalar_zero_left (u : ℝ) : deadzoneScalar 0 u = u := by simp [deadzoneScalar_def]

/-- For `0 ≤ uBar`, the saturated output satisfies `|satScalar uBar u| ≤ uBar`. -/
theorem abs_satScalar_le {uBar : ℝ} (huBar : 0 ≤ uBar) (u : ℝ) : |satScalar uBar u| ≤ uBar := by
  rw [satScalar_def, abs_le]
  exact ⟨le_max_left _ _, max_le (neg_le_self huBar) (min_le_left _ _)⟩

/-- For `0 ≤ uBar`, the saturated output lies in `Set.Icc (-uBar) uBar`. -/
theorem satScalar_mem_Icc {uBar : ℝ} (huBar : 0 ≤ uBar) (u : ℝ) :
    satScalar uBar u ∈ Set.Icc (-uBar) uBar := abs_le.mp (abs_satScalar_le huBar u)

/-- Inside the linear region `|u| ≤ uBar`, saturation acts as the identity. -/
theorem satScalar_eq_self_of_abs_le {uBar u : ℝ} (h : |u| ≤ uBar) : satScalar uBar u = u := by
  obtain ⟨hlo, hhi⟩ := abs_le.mp h
  rw [satScalar_def, min_eq_right hhi, max_eq_right hlo]

/-- Above the upper threshold `uBar ≤ u` with `0 ≤ uBar`, saturation clamps to `uBar`. -/
theorem satScalar_eq_of_le {uBar u : ℝ} (huBar : 0 ≤ uBar) (hu : uBar ≤ u) :
    satScalar uBar u = uBar := by
  rw [satScalar_def, min_eq_left hu, max_eq_right (neg_le_self huBar)]

/-- Below the lower threshold `u ≤ -uBar` with `0 ≤ uBar`, saturation clamps to `-uBar`. -/
theorem satScalar_eq_neg_of_le_neg {uBar u : ℝ} (huBar : 0 ≤ uBar) (hu : u ≤ -uBar) :
    satScalar uBar u = -uBar := by
  rw [satScalar_def, min_eq_right (hu.trans (neg_le_self huBar)), max_eq_left hu]

/-- Inside the linear region `|u| ≤ uBar`, the deadzone vanishes. -/
theorem deadzoneScalar_eq_zero_of_abs_le {uBar u : ℝ} (h : |u| ≤ uBar) :
    deadzoneScalar uBar u = 0 := by
  rw [deadzoneScalar_def, satScalar_eq_self_of_abs_le h, sub_self]

/-- Above `uBar ≤ u` with `0 ≤ uBar`, `deadzoneScalar uBar u = u - uBar`. -/
theorem deadzoneScalar_eq_sub_of_le {uBar u : ℝ} (huBar : 0 ≤ uBar) (hu : uBar ≤ u) :
    deadzoneScalar uBar u = u - uBar := by
  rw [deadzoneScalar_def, satScalar_eq_of_le huBar hu]

/-- Below `u ≤ -uBar` with `0 ≤ uBar`, `deadzoneScalar uBar u = u + uBar`. -/
theorem deadzoneScalar_eq_add_of_le_neg {uBar u : ℝ} (huBar : 0 ≤ uBar) (hu : u ≤ -uBar) :
    deadzoneScalar uBar u = u + uBar := by
  rw [deadzoneScalar_def, satScalar_eq_neg_of_le_neg huBar hu, sub_neg_eq_add]

/-- Odd symmetry of symmetric scalar saturation for `0 ≤ uBar`. -/
theorem satScalar_neg {uBar : ℝ} (huBar : 0 ≤ uBar) (u : ℝ) :
    satScalar uBar (-u) = -satScalar uBar u := by
  rcases le_total uBar u with hu_ge | hu_le
  · rw [satScalar_eq_neg_of_le_neg huBar (neg_le_neg hu_ge), satScalar_eq_of_le huBar hu_ge]
  · rcases le_total u (-uBar) with hu_neg | hu_pos
    · rw [satScalar_eq_of_le huBar (le_neg.mpr hu_neg), satScalar_eq_neg_of_le_neg huBar hu_neg,
        neg_neg]
    · have habs : |u| ≤ uBar := abs_le.mpr ⟨hu_pos, hu_le⟩
      rw [satScalar_eq_self_of_abs_le (by simpa [abs_neg] using habs),
        satScalar_eq_self_of_abs_le habs]

/-- Odd symmetry of symmetric scalar deadzone for `0 ≤ uBar`. -/
theorem deadzoneScalar_neg {uBar : ℝ} (huBar : 0 ≤ uBar) (u : ℝ) :
    deadzoneScalar uBar (-u) = -deadzoneScalar uBar u := by
  rw [deadzoneScalar_def, deadzoneScalar_def, satScalar_neg huBar]
  ring

/-- For `0 ≤ uBar`, the deadzone vanishes if and only if `|u| ≤ uBar`. -/
theorem deadzoneScalar_eq_zero_iff {uBar : ℝ} (huBar : 0 ≤ uBar) (u : ℝ) :
    deadzoneScalar uBar u = 0 ↔ |u| ≤ uBar := by
  refine ⟨fun h ↦ ?_, deadzoneScalar_eq_zero_of_abs_le⟩
  have hsum := satScalar_add_deadzoneScalar uBar u
  rw [h, add_zero] at hsum
  rw [← hsum]
  exact abs_satScalar_le huBar u

/-- Scalar deadzone sector inequality: if `0 ≤ uBar` and `|u - w| ≤ uBar`, then
`deadzoneScalar uBar u * (deadzoneScalar uBar u - w) ≤ 0`. -/
theorem deadzoneScalar_mul_sub_nonpos {uBar u w : ℝ} (huBar : 0 ≤ uBar)
    (huw : |u - w| ≤ uBar) : deadzoneScalar uBar u * (deadzoneScalar uBar u - w) ≤ 0 := by
  obtain ⟨hlo, hhi⟩ := abs_le.mp huw
  rcases le_total uBar u with hu_ge | hu_le
  · rw [deadzoneScalar_eq_sub_of_le huBar hu_ge]
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hu_ge) (by linarith)
  · rcases le_total u (-uBar) with hu_neg | hu_pos
    · rw [deadzoneScalar_eq_add_of_le_neg huBar hu_neg]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    · rw [deadzoneScalar_eq_zero_of_abs_le (abs_le.mpr ⟨hu_pos, hu_le⟩), zero_mul]

/-- Strict scalar deadzone sector inequality under upper saturation (`uBar < u`, `u - w < uBar`). -/
theorem deadzoneScalar_mul_sub_neg_of_lt {uBar u w : ℝ} (huBar : 0 ≤ uBar)
    (hu : uBar < u) (huw : u - w < uBar) :
    deadzoneScalar uBar u * (deadzoneScalar uBar u - w) < 0 := by
  rw [deadzoneScalar_eq_sub_of_le huBar hu.le]
  exact mul_neg_of_pos_of_neg (sub_pos.mpr hu) (by linarith)

/-- Strict scalar deadzone sector inequality under lower saturation (`u < -uBar`,
`-uBar < u - w`). -/
theorem deadzoneScalar_mul_sub_neg_of_lt_neg {uBar u w : ℝ} (huBar : 0 ≤ uBar)
    (hu : u < -uBar) (huw : -uBar < u - w) :
    deadzoneScalar uBar u * (deadzoneScalar uBar u - w) < 0 := by
  rw [deadzoneScalar_eq_add_of_le_neg huBar hu.le]
  exact mul_neg_of_neg_of_pos (by linarith) (by linarith)

end ScalarSaturation

/-! ### 2. Componentwise Vector Saturation, Deadzone, and Matrix Sector Bounds -/

section VectorSaturation

/-- Componentwise saturation of a vector `u : m → ℝ` at componentwise bounds `uBar : m → ℝ`. -/
def satVec {m : Type*} (uBar u : m → ℝ) : m → ℝ := fun i ↦ satScalar (uBar i) (u i)

/-- Componentwise deadzone nonlinearity `u - satVec uBar u`. -/
def deadzoneVec {m : Type*} (uBar u : m → ℝ) : m → ℝ := u - satVec uBar u

/-- Definitional unfolding of `satVec`. -/
theorem satVec_def {m : Type*} (uBar u : m → ℝ) :
    satVec uBar u = fun i ↦ satScalar (uBar i) (u i) := rfl

/-- Definitional unfolding of `deadzoneVec`. -/
theorem deadzoneVec_def {m : Type*} (uBar u : m → ℝ) :
    deadzoneVec uBar u = u - satVec uBar u := rfl

/-- Entrywise evaluation of `satVec`. -/
@[simp, grind =]
theorem satVec_apply {m : Type*} (uBar u : m → ℝ) (i : m) :
    satVec uBar u i = satScalar (uBar i) (u i) := rfl

/-- Entrywise evaluation of `deadzoneVec`. -/
@[simp, grind =]
theorem deadzoneVec_apply {m : Type*} (uBar u : m → ℝ) (i : m) :
    deadzoneVec uBar u i = deadzoneScalar (uBar i) (u i) := rfl

/-- Vector decomposition `satVec uBar u + deadzoneVec uBar u = u`. -/
@[simp, grind =]
theorem satVec_add_deadzoneVec {m : Type*} (uBar u : m → ℝ) :
    satVec uBar u + deadzoneVec uBar u = u := add_sub_cancel _ _

/-- Vector decomposition `deadzoneVec uBar u + satVec uBar u = u`. -/
@[simp, grind =]
theorem deadzoneVec_add_satVec {m : Type*} (uBar u : m → ℝ) :
    deadzoneVec uBar u + satVec uBar u = u := sub_add_cancel _ _

/-- Componentwise amplitude bound `|satVec uBar u i| ≤ uBar i` when `∀ i, 0 ≤ uBar i`. -/
theorem abs_satVec_le {m : Type*} {uBar : m → ℝ} (huBar : ∀ i, 0 ≤ uBar i)
    (u : m → ℝ) (i : m) : |satVec uBar u i| ≤ uBar i := abs_satScalar_le (huBar i) (u i)

/-- If every component satisfies `|u i| ≤ uBar i`, then `deadzoneVec uBar u = 0`. -/
theorem deadzoneVec_eq_zero_of_forall_abs_le {m : Type*} {uBar u : m → ℝ}
    (h : ∀ i, |u i| ≤ uBar i) : deadzoneVec uBar u = 0 :=
  funext fun i ↦ deadzoneScalar_eq_zero_of_abs_le (h i)

/-- For `∀ i, 0 ≤ uBar i`, `deadzoneVec uBar u = 0` iff `∀ i, |u i| ≤ uBar i`. -/
theorem deadzoneVec_eq_zero_iff {m : Type*} {uBar : m → ℝ} (huBar : ∀ i, 0 ≤ uBar i)
    (u : m → ℝ) : deadzoneVec uBar u = 0 ↔ ∀ i, |u i| ≤ uBar i := by
  simp only [funext_iff, Pi.zero_apply, deadzoneVec_apply]
  exact forall_congr' fun i ↦ deadzoneScalar_eq_zero_iff (huBar i) (u i)

/-- Weighted finite-sum vector deadzone sector inequality for nonnegative weights `U`. -/
theorem deadzoneVec_sum_mul_sub_nonpos {m : Type*} [Fintype m] {uBar U u w : m → ℝ}
    (huBar : ∀ i, 0 ≤ uBar i) (hU : ∀ i, 0 ≤ U i) (huw : ∀ i, |u i - w i| ≤ uBar i) :
    ∑ i, U i * deadzoneVec uBar u i * (deadzoneVec uBar u i - w i) ≤ 0 := by
  refine Finset.sum_nonpos fun i _ ↦ ?_
  rw [mul_assoc, deadzoneVec_apply]
  exact mul_nonpos_of_nonneg_of_nonpos (hU i) (deadzoneScalar_mul_sub_nonpos (huBar i) (huw i))

/-- Weighted finite-sum matrix deadzone sector inequality under
`∀ i, |(K *ᵥ z - L *ᵥ z) i| ≤ uBar i`. -/
theorem deadzoneVec_sector_sum_nonpos {m n : Type*} [Fintype m] [Fintype n]
    (K L : Matrix m n ℝ) {uBar U : m → ℝ} (huBar : ∀ i, 0 ≤ uBar i) (hU : ∀ i, 0 ≤ U i)
    (z : n → ℝ) (hKL : ∀ i, |(K *ᵥ z - L *ᵥ z) i| ≤ uBar i) :
    ∑ i, U i * deadzoneVec uBar (K *ᵥ z) i * (deadzoneVec uBar (K *ᵥ z) i - (L *ᵥ z) i) ≤ 0 :=
  deadzoneVec_sum_mul_sub_nonpos huBar hU hKL

/-- Equivalent matrix-difference form of `deadzoneVec_sector_sum_nonpos` under
`∀ i, |((K - L) *ᵥ z) i| ≤ uBar i`. -/
theorem deadzoneVec_sector_sum_nonpos_sub {m n : Type*} [Fintype m] [Fintype n]
    (K L : Matrix m n ℝ) {uBar U : m → ℝ} (huBar : ∀ i, 0 ≤ uBar i) (hU : ∀ i, 0 ≤ U i)
    (z : n → ℝ) (hKL : ∀ i, |((K - L) *ᵥ z) i| ≤ uBar i) :
    ∑ i, U i * deadzoneVec uBar (K *ᵥ z) i * (deadzoneVec uBar (K *ᵥ z) i - (L *ᵥ z) i) ≤ 0 :=
  deadzoneVec_sector_sum_nonpos K L huBar hU z (by simpa only [Matrix.sub_mulVec] using hKL)

/-- Bilinear diagonal quadratic form identity `x ⬝ᵥ (diagonal U *ᵥ y) = ∑ i, U i * x i * y i`. -/
theorem dotProduct_diagonal_mulVec_eq_sum {m : Type*} [Fintype m] [DecidableEq m]
    (U x y : m → ℝ) : x ⬝ᵥ (Matrix.diagonal U *ᵥ y) = ∑ i, U i * x i * y i := by
  simp only [dotProduct, Matrix.mulVec_diagonal]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Matrix `dotProduct` deadzone sector inequality under `∀ i, |(K *ᵥ z - L *ᵥ z) i| ≤ uBar i`. -/
theorem deadzoneVec_sector_dotProduct_nonpos {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] (K L : Matrix m n ℝ) {uBar U : m → ℝ} (huBar : ∀ i, 0 ≤ uBar i)
    (hU : ∀ i, 0 ≤ U i) (z : n → ℝ) (hKL : ∀ i, |(K *ᵥ z - L *ᵥ z) i| ≤ uBar i) :
    deadzoneVec uBar (K *ᵥ z) ⬝ᵥ
      (Matrix.diagonal U *ᵥ (deadzoneVec uBar (K *ᵥ z) - L *ᵥ z)) ≤ 0 := by
  rw [dotProduct_diagonal_mulVec_eq_sum]
  exact deadzoneVec_sector_sum_nonpos K L huBar hU z hKL

/-- Equivalent matrix-difference form of `deadzoneVec_sector_dotProduct_nonpos` under
`∀ i, |((K - L) *ᵥ z) i| ≤ uBar i`. -/
theorem deadzoneVec_sector_dotProduct_nonpos_sub {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] (K L : Matrix m n ℝ) {uBar U : m → ℝ} (huBar : ∀ i, 0 ≤ uBar i)
    (hU : ∀ i, 0 ≤ U i) (z : n → ℝ) (hKL : ∀ i, |((K - L) *ᵥ z) i| ≤ uBar i) :
    deadzoneVec uBar (K *ᵥ z) ⬝ᵥ
      (Matrix.diagonal U *ᵥ (deadzoneVec uBar (K *ᵥ z) - L *ᵥ z)) ≤ 0 :=
  deadzoneVec_sector_dotProduct_nonpos K L huBar hU z
    (by simpa only [Matrix.sub_mulVec] using hKL)

/-- Quadratic comparison form of the deadzone sector bound. -/
theorem deadzoneVec_dotProduct_diagonal_le {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] (K L : Matrix m n ℝ) {uBar U : m → ℝ} (huBar : ∀ i, 0 ≤ uBar i)
    (hU : ∀ i, 0 ≤ U i) (z : n → ℝ) (hKL : ∀ i, |(K *ᵥ z - L *ᵥ z) i| ≤ uBar i) :
    deadzoneVec uBar (K *ᵥ z) ⬝ᵥ (Matrix.diagonal U *ᵥ deadzoneVec uBar (K *ᵥ z)) ≤
      deadzoneVec uBar (K *ᵥ z) ⬝ᵥ (Matrix.diagonal U *ᵥ (L *ᵥ z)) := by
  have h := deadzoneVec_sector_dotProduct_nonpos K L huBar hU z hKL
  rw [Matrix.mulVec_sub, dotProduct_sub, sub_nonpos] at h
  exact h

end VectorSaturation

/-! ### 3. Standard Simplex, Polytopic Matrix Hulls, and LMI Convexity -/

section PolytopicHulls

/-- Standard `(N - 1)`-simplex in `Fin N → ℝ`: nonnegative weights summing to `1`. -/
def unitSimplex (N : ℕ) : Set (Fin N → ℝ) := {α | (∀ i, 0 ≤ α i) ∧ ∑ i, α i = 1}

/-- Definitional unfolding of `unitSimplex`. -/
theorem unitSimplex_def (N : ℕ) :
    unitSimplex N = {α | (∀ i, 0 ≤ α i) ∧ ∑ i, α i = 1} := rfl

/-- Membership characterization of `unitSimplex`. -/
@[simp, grind =]
theorem mem_unitSimplex_iff {N : ℕ} {α : Fin N → ℝ} :
    α ∈ unitSimplex N ↔ (∀ i, 0 ≤ α i) ∧ ∑ i, α i = 1 := Iff.rfl

/-- The `0`-index simplex `unitSimplex 0` is empty since the empty sum is `0 ≠ 1`. -/
theorem unitSimplex_zero_eq_empty : unitSimplex 0 = ∅ := by ext α; simp

/-- Every weight vector `α ∈ unitSimplex N` has at least one strictly positive coordinate. -/
theorem exists_pos_of_mem_unitSimplex {N : ℕ} {α : Fin N → ℝ} (hα : α ∈ unitSimplex N) :
    ∃ i, 0 < α i := by
  by_contra h
  push Not at h
  have hsum : ∑ i, α i ≤ 0 := by simpa using Finset.sum_le_sum fun i _ ↦ h i
  linarith [hα.2]

/-- Standard basis vertex `Pi.single i 1` belongs to `unitSimplex N`. -/
theorem single_mem_unitSimplex {N : ℕ} (i : Fin N) :
    (Pi.single i (1 : ℝ) : Fin N → ℝ) ∈ unitSimplex N := by
  refine ⟨fun j ↦ ?_, by simp⟩
  rw [Pi.single_apply]
  split_ifs <;> norm_num

/-- `unitSimplex N` is nonempty if and only if `0 < N`. -/
theorem unitSimplex_nonempty_iff (N : ℕ) : (unitSimplex N).Nonempty ↔ 0 < N := by
  refine ⟨fun ⟨α, hα⟩ ↦ ?_, fun hN ↦ ⟨Pi.single ⟨0, hN⟩ 1, single_mem_unitSimplex ⟨0, hN⟩⟩⟩
  obtain ⟨i, _⟩ := exists_pos_of_mem_unitSimplex hα
  exact Fin.pos i

/-- Convexity of `unitSimplex N` in `Fin N → ℝ`. -/
theorem convex_unitSimplex (N : ℕ) : Convex ℝ (unitSimplex N) := by
  intro α hα β hβ a b ha hb hab
  refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hα.1 i)) (mul_nonneg hb (hβ.1 i)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    hα.2, hβ.2, mul_one, hab]

/-- Polytopic convex hull of `N` matrices `B : Fin N → Matrix m n ℝ`. -/
def polytopeHull {m n : Type*} (N : ℕ) (B : Fin N → Matrix m n ℝ) : Set (Matrix m n ℝ) :=
  {M | ∃ α ∈ unitSimplex N, M = ∑ i, α i • B i}

/-- Definitional unfolding of `polytopeHull`. -/
theorem polytopeHull_def {m n : Type*} (N : ℕ) (B : Fin N → Matrix m n ℝ) :
    polytopeHull N B = {M | ∃ α ∈ unitSimplex N, M = ∑ i, α i • B i} := rfl

/-- Membership characterization of `polytopeHull`. -/
@[simp, grind =]
theorem mem_polytopeHull_iff {m n : Type*} {N : ℕ} {B : Fin N → Matrix m n ℝ}
    {M : Matrix m n ℝ} :
    M ∈ polytopeHull N B ↔ ∃ α ∈ unitSimplex N, M = ∑ i, α i • B i := Iff.rfl

/-- Every vertex matrix `B i` lies in `polytopeHull N B`. -/
theorem vertex_mem_polytopeHull {m n : Type*} {N : ℕ} (B : Fin N → Matrix m n ℝ)
    (i : Fin N) : B i ∈ polytopeHull N B :=
  ⟨Pi.single i (1 : ℝ), single_mem_unitSimplex i, by simp [Pi.single_apply]⟩

/-- Convexity of `polytopeHull N B` in `Matrix m n ℝ`. -/
theorem convex_polytopeHull {m n : Type*} (N : ℕ) (B : Fin N → Matrix m n ℝ) :
    Convex ℝ (polytopeHull N B) := by
  rintro M₁ ⟨α, hα, rfl⟩ M₂ ⟨β, hβ, rfl⟩ a b ha hb hab
  refine ⟨a • α + b • β, convex_unitSimplex N hα hβ ha hb hab, ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, mul_smul,
    Finset.sum_add_distrib, ← Finset.smul_sum]

/-- A convex combination of positive semidefinite matrices over `unitSimplex N` is
positive semidefinite. -/
theorem posSemidef_convex_sum {n : Type*} {N : ℕ} {α : Fin N → ℝ}
    (hα : α ∈ unitSimplex N) {M : Fin N → Matrix n n ℝ} (hM : ∀ i, (M i).PosSemidef) :
    (∑ i, α i • M i).PosSemidef :=
  Matrix.posSemidef_sum Finset.univ fun i _ ↦ (hM i).smul (hα.1 i)

/-- A convex combination of positive definite matrices over `unitSimplex N` is
positive definite. -/
theorem posDef_convex_sum {n : Type*} {N : ℕ} {α : Fin N → ℝ}
    (hα : α ∈ unitSimplex N) {M : Fin N → Matrix n n ℝ} (hM : ∀ i, (M i).PosDef) :
    (∑ i, α i • M i).PosDef := by
  obtain ⟨i₀, hi₀⟩ := exists_pos_of_mem_unitSimplex hα
  rw [← Finset.add_sum_erase Finset.univ (fun i ↦ α i • M i) (Finset.mem_univ i₀)]
  refine (hM i₀).smul hi₀ |>.add_posSemidef ?_
  exact Matrix.posSemidef_sum (Finset.univ.erase i₀) fun i _ ↦ (hM i).posSemidef.smul (hα.1 i)

/-- If every vertex matrix `M i` satisfies `(-M i).PosDef`, then `(-(∑ i, α i • M i)).PosDef`
for every `α ∈ unitSimplex N`. -/
theorem negPosDef_convex_sum {n : Type*} {N : ℕ} {α : Fin N → ℝ}
    (hα : α ∈ unitSimplex N) {M : Fin N → Matrix n n ℝ} (hM : ∀ i, (-M i).PosDef) :
    (-(∑ i, α i • M i)).PosDef := by
  have hEq : -(∑ i, α i • M i) = ∑ i, α i • (-M i) := by
    simp only [Finset.sum_neg_distrib, smul_neg]
  rw [hEq]
  exact posDef_convex_sum hα hM

/-- If every vertex matrix `M i` satisfies `(-M i).PosSemidef`, then
`(-(∑ i, α i • M i)).PosSemidef` for every `α ∈ unitSimplex N`. -/
theorem negPosSemidef_convex_sum {n : Type*} {N : ℕ} {α : Fin N → ℝ}
    (hα : α ∈ unitSimplex N) {M : Fin N → Matrix n n ℝ} (hM : ∀ i, (-M i).PosSemidef) :
    (-(∑ i, α i • M i)).PosSemidef := by
  have hEq : -(∑ i, α i • M i) = ∑ i, α i • (-M i) := by
    simp only [Finset.sum_neg_distrib, smul_neg]
  rw [hEq]
  exact posSemidef_convex_sum hα hM

/-- Every element of `polytopeHull N B` is positive semidefinite if all vertices `B i` are. -/
theorem posSemidef_of_mem_polytopeHull {n : Type*} {N : ℕ} {B : Fin N → Matrix n n ℝ}
    (hB : ∀ i, (B i).PosSemidef) {M : Matrix n n ℝ} (hM : M ∈ polytopeHull N B) :
    M.PosSemidef := by
  obtain ⟨α, hα, rfl⟩ := hM; exact posSemidef_convex_sum hα hB

/-- Every element of `polytopeHull N B` is positive definite if all vertices `B i` are. -/
theorem posDef_of_mem_polytopeHull {n : Type*} {N : ℕ} {B : Fin N → Matrix n n ℝ}
    (hB : ∀ i, (B i).PosDef) {M : Matrix n n ℝ} (hM : M ∈ polytopeHull N B) :
    M.PosDef := by
  obtain ⟨α, hα, rfl⟩ := hM; exact posDef_convex_sum hα hB

/-- Every element `M ∈ polytopeHull N B` satisfies `(-M).PosDef` if `(-B i).PosDef` for all `i`. -/
theorem negPosDef_of_mem_polytopeHull {n : Type*} {N : ℕ} {B : Fin N → Matrix n n ℝ}
    (hB : ∀ i, (-B i).PosDef) {M : Matrix n n ℝ} (hM : M ∈ polytopeHull N B) :
    (-M).PosDef := by
  obtain ⟨α, hα, rfl⟩ := hM; exact negPosDef_convex_sum hα hB

/-- Every element `M ∈ polytopeHull N B` satisfies `(-M).PosSemidef` if `(-B i).PosSemidef`
for all `i`. -/
theorem negPosSemidef_of_mem_polytopeHull {n : Type*} {N : ℕ} {B : Fin N → Matrix n n ℝ}
    (hB : ∀ i, (-B i).PosSemidef) {M : Matrix n n ℝ} (hM : M ∈ polytopeHull N B) :
    (-M).PosSemidef := by
  obtain ⟨α, hα, rfl⟩ := hM; exact negPosSemidef_convex_sum hα hB

end PolytopicHulls

/-! ### 4. Benchmark and Sharpness Witnesses -/

section Witnesses

/-- Active saturation benchmark witness: at `uBar = 1`, `u = 3`, `w = 5 / 2`, the input
saturates at `satScalar 1 3 = 1` with deadzone `2` and `deadzoneScalar 1 3 * (2 - 5 / 2) < 0`. -/
theorem deadzoneScalar_active_saturation_witness :
    (0 : ℝ) ≤ 1 ∧ (1 : ℝ) < 3 ∧ |(3 : ℝ) - 5 / 2| ≤ 1 ∧
      satScalar 1 3 = 1 ∧ deadzoneScalar 1 3 = 2 ∧
      deadzoneScalar 1 3 * (deadzoneScalar 1 3 - 5 / 2) < 0 := by
  have huBar : (0 : ℝ) ≤ 1 := by norm_num
  have hu : (1 : ℝ) < 3 := by norm_num
  have huw : (3 : ℝ) - 5 / 2 < 1 := by norm_num
  have habs : |(3 : ℝ) - 5 / 2| ≤ 1 := by norm_num
  have hsat : satScalar 1 3 = 1 := satScalar_eq_of_le huBar hu.le
  have hdz : deadzoneScalar 1 3 = 2 := by
    rw [deadzoneScalar_eq_sub_of_le huBar hu.le]; norm_num
  exact ⟨huBar, hu, habs, hsat, hdz, deadzoneScalar_mul_sub_neg_of_lt huBar hu huw⟩

/-- Sharpness counterexample showing `deadzoneScalar_mul_sub_nonpos` fails when `|u - w| > uBar`. -/
theorem deadzoneScalar_sector_sharpness_witness :
    (0 : ℝ) ≤ 1 ∧ (1 : ℝ) < |(3 : ℝ) - 1| ∧
      ¬ (deadzoneScalar 1 3 * (deadzoneScalar 1 3 - 1) ≤ 0) := by
  have huBar : (0 : ℝ) ≤ 1 := by norm_num
  have habs : (1 : ℝ) < |(3 : ℝ) - 1| := by norm_num
  have hdz : deadzoneScalar 1 3 = 2 := by
    rw [deadzoneScalar_eq_sub_of_le huBar (by norm_num)]; norm_num
  refine ⟨huBar, habs, ?_⟩
  rw [hdz]
  norm_num

/-- Two-channel matrix deadzone sector benchmark witness with one saturated component and one
unsaturated component, certifying strict negativity of the bilinear sector form. -/
theorem deadzoneVec_sector_witness :
    let K : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 0, 1]
    let L : Matrix (Fin 2) (Fin 2) ℝ := !![7 / 4, 1; 0, 1]
    let uBar : Fin 2 → ℝ := ![1, 2]
    let U : Fin 2 → ℝ := ![3, 1 / 2]
    let z : Fin 2 → ℝ := ![2, -1]
    (∀ i, |(K *ᵥ z - L *ᵥ z) i| ≤ uBar i) ∧
      deadzoneVec uBar (K *ᵥ z) ⬝ᵥ
        (Matrix.diagonal U *ᵥ (deadzoneVec uBar (K *ᵥ z) - L *ᵥ z)) < 0 := by
  intro K L uBar U z
  have hKz : K *ᵥ z = ![3, -1] := by
    ext i
    fin_cases i
    · simp [K, z, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; norm_num
    · simp [K, z, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hLz : L *ᵥ z = ![5 / 2, -1] := by
    ext i
    fin_cases i
    · simp [L, z, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; norm_num
    · simp [L, z, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hKL : ∀ i, |(K *ᵥ z - L *ᵥ z) i| ≤ uBar i := by
    intro i
    fin_cases i
    · simp [hKz, hLz, uBar]; norm_num
    · simp [hKz, hLz, uBar]
  have hdz : deadzoneVec uBar (K *ᵥ z) = ![2, 0] := by
    ext i
    fin_cases i
    · simp only [deadzoneVec_apply, hKz, uBar]
      rw [deadzoneScalar_eq_sub_of_le (by norm_num) (by norm_num)]; norm_num
    · simp only [deadzoneVec_apply, hKz, uBar]
      exact deadzoneScalar_eq_zero_of_abs_le (by norm_num)
  refine ⟨hKL, ?_⟩
  rw [dotProduct_diagonal_mulVec_eq_sum, hdz, hLz]
  simp [Fin.sum_univ_two, U]
  norm_num

private lemma posDef_finTwo_of_symm {a b c : ℝ}
    (hquad : ∀ x : Fin 2 → ℝ, x ≠ 0 → 0 < a * x 0 ^ 2 + 2 * b * x 0 * x 1 + c * x 1 ^ 2) :
    (!![a, b; b, c] : Matrix (Fin 2) (Fin 2) ℝ).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp, fun x hx ↦ ?_⟩
  have hEq : star x ⬝ᵥ ((!![a, b; b, c] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ x) =
      a * x 0 ^ 2 + 2 * b * x 0 * x 1 + c * x 1 ^ 2 := by
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
  rw [hEq]
  exact hquad x hx

/-- Non-diagonal `2 × 2` polytopic Hurwitz LMI benchmark witness: two non-commuting symmetric
matrices `M₀, M₁` satisfying `(-M₀).PosDef` and `(-M₁).PosDef` have every convex combination
`M ∈ polytopeHull 2 ![M₀, M₁]` satisfying `(-M).PosDef`. -/
theorem polytopeHull_negPosDef_witness :
    let M₀ : Matrix (Fin 2) (Fin 2) ℝ := !![-2, 1; 1, -3]
    let M₁ : Matrix (Fin 2) (Fin 2) ℝ := !![-4, -1; -1, -2]
    let α : Fin 2 → ℝ := ![1 / 3, 2 / 3]
    let M : Matrix (Fin 2) (Fin 2) ℝ := ∑ i, α i • ![M₀, M₁] i
    (-M₀).PosDef ∧ (-M₁).PosDef ∧ α ∈ unitSimplex 2 ∧
      M ∈ polytopeHull 2 ![M₀, M₁] ∧ (-M).PosDef := by
  intro M₀ M₁ α M
  have hnz : ∀ x : Fin 2 → ℝ, x ≠ 0 → x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    intro x hx; by_contra h; push Not at h; apply hx; ext i; fin_cases i <;> simp [h]
  have hM₀ : (-M₀).PosDef := by
    have hneg : -M₀ = !![(2 : ℝ), -1; -1, 3] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [M₀]
    rw [hneg]
    refine posDef_finTwo_of_symm fun x hx ↦ ?_
    have hId : (2 : ℝ) * x 0 ^ 2 + 2 * (-1) * x 0 * x 1 + 3 * x 1 ^ 2 =
        (x 0 - x 1) ^ 2 + x 0 ^ 2 + 2 * x 1 ^ 2 := by ring
    rw [hId]; rcases hnz x hx with h0 | h1 <;> positivity
  have hM₁ : (-M₁).PosDef := by
    have hneg : -M₁ = !![(4 : ℝ), 1; 1, 2] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [M₁]
    rw [hneg]
    refine posDef_finTwo_of_symm fun x hx ↦ ?_
    have hId : (4 : ℝ) * x 0 ^ 2 + 2 * 1 * x 0 * x 1 + 2 * x 1 ^ 2 =
        (x 0 + x 1) ^ 2 + 3 * x 0 ^ 2 + x 1 ^ 2 := by ring
    rw [hId]; rcases hnz x hx with h0 | h1 <;> positivity
  have hα : α ∈ unitSimplex 2 :=
    ⟨fun i ↦ by fin_cases i <;> norm_num [α], by simp [Fin.sum_univ_two, α]; norm_num⟩
  have hHull : M ∈ polytopeHull 2 ![M₀, M₁] := ⟨α, hα, rfl⟩
  have hM : (-M).PosDef :=
    negPosDef_of_mem_polytopeHull (fun i ↦ by fin_cases i <;> assumption) hHull
  exact ⟨hM₀, hM₁, hα, hHull, hM⟩

end Witnesses

end Dynamics
