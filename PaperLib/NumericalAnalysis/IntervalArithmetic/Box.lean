module

public import PaperLib.NumericalAnalysis.IntervalArithmetic.Basic
public import Mathlib.Data.Matrix.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Interval Boxes, Interval Matrices, and Interval Extensions

This module develops coordinate interval boxes, interval matrices, and general interval extensions
built on `IntervalArithmetic.Basic`:

1. **Interval boxes**: coordinatewise box membership `boxMem`, `boxSet`, strict interior
   `boxInterior`, max norm `boxMaxNorm`, max radius `boxMaxRadius`, midpoint vector
   `boxMidpoint`, centered hypercubes `centeredBox`, box arithmetic enclosure, and norm-to-cube
   characterizations.
2. **Interval matrices**: entrywise matrix enclosure `intervalMatMem`, mixed scalar-interval matrix
   products (`matMulIntervalVec`, `matMulIntervalMat`), interval-matrix-interval-vector products
   (`intervalMatMulVec`), soundness, monotonicity, and row-sum max-norm bounds
   (`boxMaxNorm_intervalMatMulVec_le`).
3. **General interval extensions**: enclosure, inclusion-isotone, and width-convergent predicates
   for scalar, vector, and matrix-valued maps (`IsIntervalExt`, `IsIsotoneIntervalExt`,
   `IsConvergentIntervalExt`, `IsVectorIntervalExt`, `IsConvergentVectorIntervalExt`,
   `IsMatrixIntervalExt`, `IsConvergentMatrixIntervalExt`), together with a non-convergent constant
   enclosure witness (`constantExt_not_isConvergent_witness`).

## Main declarations

- `IntervalArithmetic.boxMem`, `IntervalArithmetic.boxSet`, `IntervalArithmetic.boxInterior`,
  `IntervalArithmetic.boxMaxNorm`, `IntervalArithmetic.boxMaxRadius`,
  `IntervalArithmetic.boxMidpoint`, `IntervalArithmetic.centeredBox`,
  `IntervalArithmetic.le_centeredBox_zero_iff`.
- `IntervalArithmetic.intervalMatMem`, `IntervalArithmetic.matMulIntervalVec`,
  `IntervalArithmetic.matMulIntervalMat`, `IntervalArithmetic.intervalMatMulVec`,
  `IntervalArithmetic.mulVec_mem_matMulIntervalVec`,
  `IntervalArithmetic.mulVec_mem_intervalMatMulVec`,
  `IntervalArithmetic.boxMaxNorm_intervalMatMulVec_le`.
- `IntervalArithmetic.IsIntervalExt`, `IntervalArithmetic.IsIsotoneIntervalExt`,
  `IntervalArithmetic.IsConvergentIntervalExt`, `IntervalArithmetic.IsVectorIntervalExt`,
  `IntervalArithmetic.IsConvergentVectorIntervalExt`, `IntervalArithmetic.IsMatrixIntervalExt`,
  `IntervalArithmetic.IsConvergentMatrixIntervalExt`,
  `IntervalArithmetic.constantExt_not_isConvergent_witness`.
-/

@[expose] public section

namespace IntervalArithmetic

open scoped BigOperators

/-! ### 1. Interval Boxes -/

section Boxes

variable {ι α : Type*}

/-- Componentwise membership `x ∈ B` in an axis-aligned interval box `B : ι → NonemptyInterval α`.
-/
def boxMem [Preorder α] (x : ι → α) (B : ι → NonemptyInterval α) : Prop :=
  ∀ i, x i ∈ B i

lemma boxMem_def [Preorder α] (x : ι → α) (B : ι → NonemptyInterval α) :
    boxMem x B ↔ ∀ i, x i ∈ B i := Iff.rfl

/-- Set of vectors enclosed by a box `B`. -/
def boxSet [PartialOrder α] (B : ι → NonemptyInterval α) : Set (ι → α) :=
  {x | boxMem x B}

@[simp, grind =]
lemma mem_boxSet_iff [PartialOrder α] (x : ι → α) (B : ι → NonemptyInterval α) :
    x ∈ boxSet B ↔ ∀ i, x i ∈ B i := Iff.rfl

/-- Strict open interior of an interval box `B`. -/
def boxInterior [LT α] [LE α] (B : ι → NonemptyInterval α) : Set (ι → α) :=
  {x | ∀ i, (B i).fst < x i ∧ x i < (B i).snd}

@[simp, grind =]
lemma mem_boxInterior_iff [LT α] [LE α] (x : ι → α) (B : ι → NonemptyInterval α) :
    x ∈ boxInterior B ↔ ∀ i, (B i).fst < x i ∧ x i < (B i).snd := Iff.rfl

lemma boxInterior_subset_boxSet [PartialOrder α] {B : ι → NonemptyInterval α} :
    boxInterior B ⊆ boxSet B := fun _ hx i ↦ ⟨(hx i).1.le, (hx i).2.le⟩

lemma boxMem_mono [PartialOrder α] {x : ι → α} {B₁ B₂ : ι → NonemptyInterval α}
    (hB : B₁ ≤ B₂) (hx : boxMem x B₁) : boxMem x B₂ := fun i ↦
  NonemptyInterval.coe_subset_coe.mpr (hB i) (hx i)

lemma add_mem_add_box [Add α] [Preorder α] [AddLeftMono α] [AddRightMono α]
    {x y : ι → α} {B₁ B₂ : ι → NonemptyInterval α} (hx : boxMem x B₁) (hy : boxMem y B₂) :
    boxMem (x + y) (B₁ + B₂) := fun i ↦
  ⟨add_le_add (hx i).1 (hy i).1, add_le_add (hx i).2 (hy i).2⟩

lemma neg_mem_neg_box [AddCommGroup α] [PartialOrder α] [IsOrderedAddMonoid α]
    {x : ι → α} {B : ι → NonemptyInterval α} (hx : boxMem x B) :
    boxMem (-x) (-B) := fun i ↦ NonemptyInterval.neg_mem_neg _ _ (hx i)

lemma sub_mem_sub_box [AddCommGroup α] [PartialOrder α] [IsOrderedAddMonoid α]
    {x y : ι → α} {B₁ B₂ : ι → NonemptyInterval α} (hx : boxMem x B₁) (hy : boxMem y B₂) :
    boxMem (x - y) (B₁ - B₂) := fun i ↦ NonemptyInterval.sub_mem_sub _ _ (hx i) (hy i)

lemma boxMem_smul [CommRing α] [LinearOrder α] [IsStrictOrderedRing α]
    {c : α} {x : ι → α} {B : ι → NonemptyInterval α} (hx : boxMem x B) :
    boxMem (fun i ↦ c * x i) (fun i ↦ smul c (B i)) := fun i ↦ smul_mem_smul (hx i)

lemma boxMem_castReal_iff {B : ι → NonemptyInterval ℚ} {x : ι → ℚ} :
    boxMem (fun i ↦ (x i : ℝ)) (fun i ↦ castReal (B i)) ↔ boxMem x B := by
  simp [boxMem]

/-- Maximum magnitude norm `‖B‖ = max_i ‖B_i‖` of a nonempty-indexed interval box. -/
def boxMaxNorm [Fintype ι] [Nonempty ι] [CommRing α] [LinearOrder α]
    (B : ι → NonemptyInterval α) : α :=
  Finset.univ.sup' Finset.univ_nonempty fun i ↦ intervalNorm (B i)

lemma boxMaxNorm_def [Fintype ι] [Nonempty ι] [CommRing α] [LinearOrder α]
    (B : ι → NonemptyInterval α) :
    boxMaxNorm B = Finset.univ.sup' Finset.univ_nonempty fun i ↦ intervalNorm (B i) := rfl

theorem intervalNorm_le_boxMaxNorm [Fintype ι] [Nonempty ι] [CommRing α] [LinearOrder α]
    (B : ι → NonemptyInterval α) (i : ι) :
    intervalNorm (B i) ≤ boxMaxNorm B :=
  Finset.le_sup' (fun j ↦ intervalNorm (B j)) (Finset.mem_univ i)

theorem boxMaxNorm_nonneg [Fintype ι] [Nonempty ι]
    [CommRing α] [LinearOrder α] [IsStrictOrderedRing α] (B : ι → NonemptyInterval α) :
    0 ≤ boxMaxNorm B :=
  le_trans (intervalNorm_nonneg _) (intervalNorm_le_boxMaxNorm B (Classical.arbitrary ι))

theorem boxMaxNorm_le_iff [Fintype ι] [Nonempty ι] [CommRing α] [LinearOrder α]
    {B : ι → NonemptyInterval α} {r : α} :
    boxMaxNorm B ≤ r ↔ ∀ i, intervalNorm (B i) ≤ r := by
  simp [boxMaxNorm, Finset.sup'_le_iff]

theorem boxMaxNorm_lt_iff [Fintype ι] [Nonempty ι] [CommRing α] [LinearOrder α]
    {B : ι → NonemptyInterval α} {r : α} :
    boxMaxNorm B < r ↔ ∀ i, intervalNorm (B i) < r := by
  simp [boxMaxNorm, Finset.sup'_lt_iff]

theorem boxMaxNorm_mono [Fintype ι] [Nonempty ι]
    [CommRing α] [LinearOrder α] [IsStrictOrderedRing α]
    {B₁ B₂ : ι → NonemptyInterval α} (h : B₁ ≤ B₂) :
    boxMaxNorm B₁ ≤ boxMaxNorm B₂ :=
  boxMaxNorm_le_iff.mpr fun i ↦ le_trans (intervalNorm_mono (h i)) (intervalNorm_le_boxMaxNorm B₂ i)

theorem abs_apply_le_boxMaxNorm [Fintype ι] [Nonempty ι]
    [CommRing α] [LinearOrder α] [IsStrictOrderedRing α]
    {x : ι → α} {B : ι → NonemptyInterval α} (hx : boxMem x B) (i : ι) :
    |x i| ≤ boxMaxNorm B :=
  le_trans (abs_le_intervalNorm_of_mem (hx i)) (intervalNorm_le_boxMaxNorm B i)

/-- Maximum half-width radius `max_i radius (B_i)` of a nonempty-indexed interval box. -/
def boxMaxRadius [Fintype ι] [Nonempty ι] [Field α] [LinearOrder α]
    (B : ι → NonemptyInterval α) : α :=
  Finset.univ.sup' Finset.univ_nonempty fun i ↦ radius (B i)

lemma boxMaxRadius_def [Fintype ι] [Nonempty ι] [Field α] [LinearOrder α]
    (B : ι → NonemptyInterval α) :
    boxMaxRadius B = Finset.univ.sup' Finset.univ_nonempty fun i ↦ radius (B i) := rfl

theorem boxMaxRadius_nonneg [Fintype ι] [Nonempty ι]
    [Field α] [LinearOrder α] [IsStrictOrderedRing α] (B : ι → NonemptyInterval α) :
    0 ≤ boxMaxRadius B :=
  le_trans (radius_nonneg _)
    (Finset.le_sup' (fun i ↦ radius (B i)) (Finset.mem_univ (Classical.arbitrary ι)))

theorem radius_le_boxMaxRadius [Fintype ι] [Nonempty ι] [Field α] [LinearOrder α]
    (B : ι → NonemptyInterval α) (i : ι) :
    radius (B i) ≤ boxMaxRadius B :=
  Finset.le_sup' (fun j ↦ radius (B j)) (Finset.mem_univ i)

theorem boxMaxRadius_le_iff [Fintype ι] [Nonempty ι] [Field α] [LinearOrder α]
    {B : ι → NonemptyInterval α} {r : α} :
    boxMaxRadius B ≤ r ↔ ∀ i, radius (B i) ≤ r := by
  simp [boxMaxRadius, Finset.sup'_le_iff]

/-- Midpoint vector of an interval box. -/
def boxMidpoint [Field α] [LinearOrder α] (B : ι → NonemptyInterval α) : ι → α :=
  fun i ↦ midpoint (B i)

@[simp, grind =]
lemma boxMidpoint_apply [Field α] [LinearOrder α] (B : ι → NonemptyInterval α) (i : ι) :
    boxMidpoint B i = midpoint (B i) := rfl

lemma boxMidpoint_mem [Field α] [LinearOrder α] [IsStrictOrderedRing α]
    (B : ι → NonemptyInterval α) : boxMem (boxMidpoint B) B := fun i ↦ by
  rw [mem_iff_abs_sub_midpoint_le_radius, boxMidpoint_apply, sub_self, abs_zero]
  exact radius_nonneg (B i)

/-- Axis-aligned hypercube `c + r [-1, 1]^ι` centered at `c` with uniform radius `r ≥ 0`. -/
def centeredBox [Field α] [LinearOrder α] [IsStrictOrderedRing α]
    (c : ι → α) (r : α) (hr : 0 ≤ r) : ι → NonemptyInterval α :=
  fun i ↦ centeredInterval (c i) r hr

@[simp, grind =]
lemma centeredBox_apply [Field α] [LinearOrder α] [IsStrictOrderedRing α]
    (c : ι → α) (r : α) (hr : 0 ≤ r) (i : ι) :
    centeredBox c r hr i = centeredInterval (c i) r hr := rfl

@[simp, grind =]
lemma boxMidpoint_centeredBox [Field α] [LinearOrder α] [IsStrictOrderedRing α]
    (c : ι → α) (r : α) (hr : 0 ≤ r) :
    boxMidpoint (centeredBox c r hr) = c := by
  ext i; simp

@[simp, grind =]
lemma boxMaxRadius_centeredBox [Fintype ι] [Nonempty ι]
    [Field α] [LinearOrder α] [IsStrictOrderedRing α] (c : ι → α) (r : α) (hr : 0 ≤ r) :
    boxMaxRadius (centeredBox c r hr) = r := by
  refine le_antisymm (boxMaxRadius_le_iff.mpr fun i ↦ by simp) ?_
  have h := radius_le_boxMaxRadius (centeredBox c r hr) (Classical.arbitrary ι)
  simpa using h

@[simp, grind =]
theorem mem_centeredBox_iff [Field α] [LinearOrder α] [IsStrictOrderedRing α]
    {c x : ι → α} {r : α} (hr : 0 ≤ r) :
    boxMem x (centeredBox c r hr) ↔ ∀ i, |x i - c i| ≤ r := by
  simp [boxMem]

theorem mem_boxInterior_centeredBox_iff [Field α] [LinearOrder α] [IsStrictOrderedRing α]
    {c x : ι → α} {r : α} (hr : 0 ≤ r) :
    x ∈ boxInterior (centeredBox c r hr) ↔ ∀ i, |x i - c i| < r := by
  simp only [mem_boxInterior_iff, centeredBox_apply, centeredInterval_fst, centeredInterval_snd,
    abs_lt]
  constructor
  · intro h i; constructor <;> linarith [(h i).1, (h i).2]
  · intro h i; constructor <;> linarith [(h i).1, (h i).2]

theorem centeredBox_mono [Field α] [LinearOrder α] [IsStrictOrderedRing α]
    (c : ι → α) {r₁ r₂ : α} (h₁ : 0 ≤ r₁) (h₂ : 0 ≤ r₂) (h : r₁ ≤ r₂) :
    centeredBox c r₁ h₁ ≤ centeredBox c r₂ h₂ := fun _ ↦
  centeredInterval_mono h₁ h₂ h

theorem le_centeredBox_zero_iff [Fintype ι] [Nonempty ι]
    [Field α] [LinearOrder α] [IsStrictOrderedRing α]
    {B : ι → NonemptyInterval α} {r : α} (hr : 0 ≤ r) :
    B ≤ centeredBox (fun _ ↦ 0) r hr ↔ boxMaxNorm B ≤ r := by
  simp only [Pi.le_def, centeredBox_apply, le_centeredInterval_zero_iff hr, boxMaxNorm_le_iff]

end Boxes

/-! ### 2. Interval Matrices -/

section Matrices

variable {ι κ μ α : Type*}

/-- Interval matrix membership predicate: every scalar entry `A i j` lies in `M i j`. -/
def intervalMatMem [Preorder α] (A : Matrix κ ι α) (M : Matrix κ ι (NonemptyInterval α)) :
    Prop :=
  ∀ i j, A i j ∈ M i j

lemma intervalMatMem_def [Preorder α] (A : Matrix κ ι α) (M : Matrix κ ι (NonemptyInterval α)) :
    intervalMatMem A M ↔ ∀ i j, A i j ∈ M i j := Iff.rfl

/-- Product of a scalar matrix `A` and an interval vector `v`. -/
def matMulIntervalVec [Fintype ι] [CommRing α] [LinearOrder α] [IsStrictOrderedRing α]
    (A : Matrix κ ι α) (v : ι → NonemptyInterval α) : κ → NonemptyInterval α :=
  fun i ↦ ∑ j : ι, smul (A i j) (v j)

lemma matMulIntervalVec_def [Fintype ι] [CommRing α] [LinearOrder α] [IsStrictOrderedRing α]
    (A : Matrix κ ι α) (v : ι → NonemptyInterval α) :
    matMulIntervalVec A v = fun i ↦ ∑ j : ι, smul (A i j) (v j) := rfl

theorem mulVec_mem_matMulIntervalVec [Fintype ι]
    [CommRing α] [LinearOrder α] [IsStrictOrderedRing α]
    (A : Matrix κ ι α) {x : ι → α} {v : ι → NonemptyInterval α} (hx : boxMem x v) :
    boxMem (A.mulVec x) (matMulIntervalVec A v) := by
  intro i
  rw [Matrix.mulVec, dotProduct, matMulIntervalVec_def]
  exact sum_mem_sum Finset.univ fun j _ ↦ smul_mem_smul (c := A i j) (hx j)

theorem matMulIntervalVec_mono [Fintype ι] [CommRing α] [LinearOrder α] [IsStrictOrderedRing α]
    (A : Matrix κ ι α) {v w : ι → NonemptyInterval α} (h : v ≤ w) :
    matMulIntervalVec A v ≤ matMulIntervalVec A w := fun i ↦
  sum_mono Finset.univ fun j _ ↦ smul_mono (A i j) (h j)

/-- Product of a scalar matrix `A` and an interval matrix `M`. -/
def matMulIntervalMat [Fintype μ] [CommRing α] [LinearOrder α] [IsStrictOrderedRing α]
    (A : Matrix κ μ α) (M : Matrix μ ι (NonemptyInterval α)) :
    Matrix κ ι (NonemptyInterval α) :=
  Matrix.of fun i k ↦ ∑ j : μ, smul (A i j) (M j k)

lemma matMulIntervalMat_def [Fintype μ] [CommRing α] [LinearOrder α] [IsStrictOrderedRing α]
    (A : Matrix κ μ α) (M : Matrix μ ι (NonemptyInterval α)) :
    matMulIntervalMat A M = Matrix.of fun i k ↦ ∑ j : μ, smul (A i j) (M j k) := rfl

theorem matMul_mem_matMulIntervalMat [Fintype μ]
    [CommRing α] [LinearOrder α] [IsStrictOrderedRing α]
    (A : Matrix κ μ α) {B : Matrix μ ι α} {M : Matrix μ ι (NonemptyInterval α)}
    (hB : intervalMatMem B M) :
    intervalMatMem (A * B) (matMulIntervalMat A M) := by
  intro i k
  rw [Matrix.mul_apply, matMulIntervalMat_def, Matrix.of_apply]
  exact sum_mem_sum Finset.univ fun j _ ↦ smul_mem_smul (hB j k)

/-- Product of an interval matrix `M` and an interval vector `v`. -/
def intervalMatMulVec [Fintype ι] [CommRing α] [LinearOrder α] [IsStrictOrderedRing α]
    (M : Matrix κ ι (NonemptyInterval α)) (v : ι → NonemptyInterval α) :
    κ → NonemptyInterval α :=
  fun i ↦ ∑ j : ι, mul (M i j) (v j)

lemma intervalMatMulVec_def [Fintype ι] [CommRing α] [LinearOrder α] [IsStrictOrderedRing α]
    (M : Matrix κ ι (NonemptyInterval α)) (v : ι → NonemptyInterval α) :
    intervalMatMulVec M v = fun i ↦ ∑ j : ι, mul (M i j) (v j) := rfl

theorem mulVec_mem_intervalMatMulVec [Fintype ι]
    [CommRing α] [LinearOrder α] [IsStrictOrderedRing α]
    {B : Matrix κ ι α} {M : Matrix κ ι (NonemptyInterval α)}
    {x : ι → α} {v : ι → NonemptyInterval α}
    (hB : intervalMatMem B M) (hx : boxMem x v) :
    boxMem (B.mulVec x) (intervalMatMulVec M v) := by
  intro i
  rw [Matrix.mulVec, dotProduct, intervalMatMulVec_def]
  exact sum_mem_sum Finset.univ fun j _ ↦ mul_mem_mul (hB i j) (hx j)

theorem intervalMatMulVec_mono [Fintype ι] [CommRing α] [LinearOrder α] [IsStrictOrderedRing α]
    {M₁ M₂ : Matrix κ ι (NonemptyInterval α)} {v₁ v₂ : ι → NonemptyInterval α}
    (hM : ∀ i j, M₁ i j ≤ M₂ i j) (hv : v₁ ≤ v₂) :
    intervalMatMulVec M₁ v₁ ≤ intervalMatMulVec M₂ v₂ := fun i ↦
  sum_mono Finset.univ fun j _ ↦ mul_mono (hM i j) (hv j)

theorem intervalNorm_intervalMatMulVec_le [Fintype ι] [Nonempty ι]
    [CommRing α] [LinearOrder α] [IsStrictOrderedRing α]
    (M : Matrix κ ι (NonemptyInterval α)) (v : ι → NonemptyInterval α) (i : κ) :
    intervalNorm (intervalMatMulVec M v i) ≤
      (∑ j : ι, intervalNorm (M i j)) * boxMaxNorm v := by
  rw [intervalMatMulVec_def, Finset.sum_mul]
  refine le_trans (intervalNorm_sum_le _ _) (Finset.sum_le_sum fun j _ ↦ ?_)
  exact le_trans (intervalNorm_mul_le _ _)
    (mul_le_mul_of_nonneg_left (intervalNorm_le_boxMaxNorm v j) (intervalNorm_nonneg _))

theorem boxMaxNorm_intervalMatMulVec_le [Fintype ι] [Nonempty ι] [Fintype κ] [Nonempty κ]
    [CommRing α] [LinearOrder α] [IsStrictOrderedRing α]
    {M : Matrix κ ι (NonemptyInterval α)} {v : ι → NonemptyInterval α} {μ₀ : α}
    (hM : ∀ i : κ, ∑ j : ι, intervalNorm (M i j) ≤ μ₀) :
    boxMaxNorm (intervalMatMulVec M v) ≤ μ₀ * boxMaxNorm v := by
  rw [boxMaxNorm_le_iff]
  intro i
  exact le_trans (intervalNorm_intervalMatMulVec_le M v i)
    (mul_le_mul_of_nonneg_right (hM i) (boxMaxNorm_nonneg v))

theorem intervalMatMem_mono [PartialOrder α]
    {A : Matrix κ ι α} {M₁ M₂ : Matrix κ ι (NonemptyInterval α)}
    (hM : ∀ i j, M₁ i j ≤ M₂ i j) (hA : intervalMatMem A M₁) :
    intervalMatMem A M₂ := fun i j ↦
  NonemptyInterval.coe_subset_coe.mpr (hM i j) (hA i j)

/-- Bridge `Matrix` subtraction entrywise membership. -/
theorem sub_intervalMatMem [CommRing α] [LinearOrder α] [IsStrictOrderedRing α]
    {A B : Matrix κ ι α} {M N : Matrix κ ι (NonemptyInterval α)}
    (hA : intervalMatMem A M) (hB : intervalMatMem B N) :
    intervalMatMem (A - B) (M - N) := fun i j ↦
  NonemptyInterval.sub_mem_sub _ _ (hA i j) (hB i j)

theorem pure_intervalMatMem [Preorder α] (A : Matrix κ ι α) :
    intervalMatMem A (Matrix.of fun i j ↦ NonemptyInterval.pure (A i j)) := fun i j ↦
  NonemptyInterval.mem_pure_self (A i j)

end Matrices

/-! ### 3. General Interval Extensions -/

section Extensions

variable {ι κ μ : Type*}

/-- Interval enclosure extension for a real-valued function `f : (ι → ℝ) → ℝ`. -/
def IsIntervalExt (f : (ι → ℝ) → ℝ)
    (Fbox : (ι → NonemptyInterval ℝ) → NonemptyInterval ℝ) : Prop :=
  ∀ (B : ι → NonemptyInterval ℝ) (x : ι → ℝ), boxMem x B → f x ∈ Fbox B

lemma isIntervalExt_def (f : (ι → ℝ) → ℝ)
    (Fbox : (ι → NonemptyInterval ℝ) → NonemptyInterval ℝ) :
    IsIntervalExt f Fbox ↔
      ∀ (B : ι → NonemptyInterval ℝ) (x : ι → ℝ), boxMem x B → f x ∈ Fbox B := Iff.rfl

/-- Inclusion-isotone interval extension of a scalar function. -/
def IsIsotoneIntervalExt (f : (ι → ℝ) → ℝ)
    (Fbox : (ι → NonemptyInterval ℝ) → NonemptyInterval ℝ) : Prop :=
  IsIntervalExt f Fbox ∧
    ∀ (B₁ B₂ : ι → NonemptyInterval ℝ), B₁ ≤ B₂ → Fbox B₁ ≤ Fbox B₂

/-- Width-convergent interval extension: interval widths shrink to `0` as box radii shrink to
`0` around any point `z`. -/
def IsConvergentIntervalExt [Fintype ι] [Nonempty ι] (f : (ι → ℝ) → ℝ)
    (Fbox : (ι → NonemptyInterval ℝ) → NonemptyInterval ℝ) : Prop :=
  IsIntervalExt f Fbox ∧
    ∀ (z : ι → ℝ) {ε : ℝ}, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ B : ι → NonemptyInterval ℝ, boxMem z B → boxMaxRadius B ≤ δ → (Fbox B).length ≤ ε

/-- Interval enclosure extension for a vector-valued function `F : (ι → ℝ) → (κ → ℝ)`. -/
def IsVectorIntervalExt (F : (ι → ℝ) → (κ → ℝ))
    (Fbox : (ι → NonemptyInterval ℝ) → (κ → NonemptyInterval ℝ)) : Prop :=
  ∀ i, IsIntervalExt (fun x ↦ F x i) (fun B ↦ Fbox B i)

/-- Width-convergent interval extension for a vector-valued function. -/
def IsConvergentVectorIntervalExt [Fintype ι] [Nonempty ι]
    (F : (ι → ℝ) → (κ → ℝ))
    (Fbox : (ι → NonemptyInterval ℝ) → (κ → NonemptyInterval ℝ)) : Prop :=
  ∀ i, IsConvergentIntervalExt (fun x ↦ F x i) (fun B ↦ Fbox B i)

/-- Interval enclosure extension for a matrix-valued function `J : (ι → ℝ) → Matrix κ μ ℝ`. -/
def IsMatrixIntervalExt (J : (ι → ℝ) → Matrix κ μ ℝ)
    (Jbox : (ι → NonemptyInterval ℝ) → Matrix κ μ (NonemptyInterval ℝ)) : Prop :=
  ∀ (B : ι → NonemptyInterval ℝ) (x : ι → ℝ), boxMem x B → intervalMatMem (J x) (Jbox B)

/-- Width-convergent interval extension for a matrix-valued function. -/
def IsConvergentMatrixIntervalExt [Fintype ι] [Nonempty ι]
    (J : (ι → ℝ) → Matrix κ μ ℝ)
    (Jbox : (ι → NonemptyInterval ℝ) → Matrix κ μ (NonemptyInterval ℝ)) : Prop :=
  IsMatrixIntervalExt J Jbox ∧
    ∀ i j, IsConvergentIntervalExt (fun x ↦ J x i j) (fun B ↦ Jbox B i j)

/-- A valid interval extension need not be width-convergent: the constant extension
`B ↦ [-1, 1]` is sound for `x ↦ 0` (`IsIntervalExt`), yet its length remains `2` on every
arbitrarily small box around `0`. -/
theorem constantExt_not_isConvergent_witness :
    let f : (Unit → ℝ) → ℝ := fun _ ↦ 0
    let Fbox : (Unit → NonemptyInterval ℝ) → NonemptyInterval ℝ :=
      fun _ ↦ centeredInterval 0 1 zero_le_one
    IsIntervalExt f Fbox ∧ ¬ IsConvergentIntervalExt f Fbox := by
  intro f Fbox
  refine ⟨fun B x _ ↦ by simp [f, Fbox], fun ⟨_, hconv⟩ ↦ ?_⟩
  obtain ⟨δ, hδ0, hδ⟩ := hconv (fun _ ↦ 0) (ε := 1) zero_lt_one
  have hmem : boxMem (fun _ : Unit ↦ (0 : ℝ)) (centeredBox (fun _ ↦ 0) δ hδ0.le) :=
    (mem_centeredBox_iff hδ0.le).mpr fun _ ↦ by simpa using hδ0.le
  have hlen := hδ (centeredBox (fun _ ↦ 0) δ hδ0.le) hmem (boxMaxRadius_centeredBox _ _ _).le
  have hF : (Fbox (centeredBox (fun _ ↦ 0) δ hδ0.le)).length = 2 := by
    simp [Fbox, NonemptyInterval.length]
    norm_num
  linarith

end Extensions

end IntervalArithmetic
