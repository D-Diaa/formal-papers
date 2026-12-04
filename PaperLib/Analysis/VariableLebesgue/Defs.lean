/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Variable Exponent Lebesgue Spaces and Maximal Boundedness: Core Definitions

Core geometric and measure-theoretic carriers for variable exponent Lebesgue spaces
$L^{q(\cdot)}(\Omega)$ on `EuclideanSpace ℝ (Fin n)` equipped with canonical Lebesgue measure
`MeasureTheory.volume`, following Diening–Harjulehto–Hästö–Růžička (2011):

- Axis-parallel closed cubes (`AxisCube`), concentric dilations, Euclidean volume, Lebesgue
  measure evaluation, and unsigned integral averages (`cubeAverageENNReal`).
- Pointwise Hölder conjugate exponents (`conjExponent`), local and global exponent extrema
  (`expInf`, `expSup`, `expInfUniv`, `expSupUniv`), and standard exponent classes
  $\mathscr{P}_0(\mathbb{R}^n)$, $\mathscr{P}_1(\mathbb{R}^n)$, and $\mathscr{P}(\mathbb{R}^n)$
  (`MemP0`, `MemP1`, `MemP`).
- Extended nonnegative and real-valued variable exponent modulars and Luxemburg (quasi-)norms
  (`varModularENNReal`, `varLpNormENNReal`, `varModular`, `varLpNorm`) together with variable
  Lebesgue space membership (`MemVarLp`).
- The uncentered Hardy–Littlewood maximal operator over axis-parallel cubes
  (`hardyLittlewoodMaximalENNReal`, `hardyLittlewoodMaximal`) and the maximal-boundedness exponent
  class $\mathscr{B}(\mathbb{R}^n)$ (`MemClassB`).

## Main declarations

- `MeasureTheory.VariableLebesgue.AxisCube`, `MeasureTheory.VariableLebesgue.AxisCube.toSet`,
  `MeasureTheory.VariableLebesgue.AxisCube.unit`, `MeasureTheory.VariableLebesgue.AxisCube.dilate`,
  `MeasureTheory.VariableLebesgue.AxisCube.volume`,
  `MeasureTheory.VariableLebesgue.AxisCube.measure_toSet`,
  `MeasureTheory.VariableLebesgue.AxisCube.measureReal_toSet`,
  `MeasureTheory.VariableLebesgue.AxisCube.norm_sub_center_le`,
  `MeasureTheory.VariableLebesgue.cubeAverageENNReal`.
- `MeasureTheory.VariableLebesgue.conjExponent`, `MeasureTheory.VariableLebesgue.expInf`,
  `MeasureTheory.VariableLebesgue.expSup`, `MeasureTheory.VariableLebesgue.expInfUniv`,
  `MeasureTheory.VariableLebesgue.expSupUniv`, `MeasureTheory.VariableLebesgue.MemP0`,
  `MeasureTheory.VariableLebesgue.MemP1`, `MeasureTheory.VariableLebesgue.MemP`.
- `MeasureTheory.VariableLebesgue.varModularENNReal`,
  `MeasureTheory.VariableLebesgue.varLpNormENNReal`, `MeasureTheory.VariableLebesgue.varModular`,
  `MeasureTheory.VariableLebesgue.varLpNorm`, `MeasureTheory.VariableLebesgue.MemVarLp`.
- `MeasureTheory.VariableLebesgue.hardyLittlewoodMaximalENNReal`,
  `MeasureTheory.VariableLebesgue.hardyLittlewoodMaximal`,
  `MeasureTheory.VariableLebesgue.MemClassB`.
-/

@[expose] public section

namespace MeasureTheory.VariableLebesgue

open Filter MeasureTheory Set
open scoped ENNReal Topology

/-! ### Axis-parallel cubes and unsigned cube averages -/

/-- An axis-parallel closed cube in `EuclideanSpace ℝ (Fin n)` determined by its center and
strictly positive side length. -/
@[ext]
structure AxisCube (n : ℕ) where
  /-- The center of the axis-parallel cube. -/
  center : EuclideanSpace ℝ (Fin n)
  /-- The side length of the axis-parallel cube. -/
  sideLength : ℝ
  /-- Strict positivity of the side length. -/
  sideLength_pos : 0 < sideLength

namespace AxisCube

variable {n : ℕ}

/-- The side length of an axis-parallel cube is nonnegative. -/
lemma sideLength_nonneg (Q : AxisCube n) : 0 ≤ Q.sideLength := Q.sideLength_pos.le

/-- The side length of an axis-parallel cube is nonzero. -/
lemma sideLength_ne_zero (Q : AxisCube n) : Q.sideLength ≠ 0 := Q.sideLength_pos.ne'

/-- Half the side length of an axis-parallel cube is strictly positive. -/
lemma half_sideLength_pos (Q : AxisCube n) : 0 < Q.sideLength / 2 := half_pos Q.sideLength_pos

/-- The closed subset of `EuclideanSpace ℝ (Fin n)` underlying an axis-parallel cube. -/
def toSet (Q : AxisCube n) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i, |x i - Q.center i| ≤ Q.sideLength / 2}

/-- Definitional unfolding of `AxisCube.toSet`. -/
lemma toSet_def (Q : AxisCube n) :
    Q.toSet = {x | ∀ i, |x i - Q.center i| ≤ Q.sideLength / 2} := rfl

@[simp, grind =]
lemma mem_toSet {Q : AxisCube n} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ Q.toSet ↔ ∀ i, |x i - Q.center i| ≤ Q.sideLength / 2 := Iff.rfl

/-- Coordinate-interval characterization of membership in `Q.toSet`. -/
lemma mem_toSet_iff_Icc {Q : AxisCube n} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ Q.toSet ↔
      ∀ i, x i ∈ Icc (Q.center i - Q.sideLength / 2) (Q.center i + Q.sideLength / 2) := by
  simp only [mem_toSet, mem_Icc, abs_sub_le_iff]
  exact ⟨fun h i ↦ ⟨by linarith [h i], by linarith [h i]⟩,
    fun h i ↦ ⟨by linarith [h i], by linarith [h i]⟩⟩

/-- The center of an axis-parallel cube belongs to its underlying set. -/
lemma center_mem_toSet (Q : AxisCube n) : Q.center ∈ Q.toSet := fun _ ↦ by
  simp [Q.half_sideLength_pos.le]

/-- Every axis-parallel cube has a nonempty underlying set. -/
lemma toSet_nonempty (Q : AxisCube n) : Q.toSet.Nonempty := ⟨Q.center, Q.center_mem_toSet⟩

/-- The underlying set of an axis-parallel cube is closed. -/
lemma isClosed_toSet (Q : AxisCube n) : IsClosed Q.toSet := by
  have h : Q.toSet = ⋂ i : Fin n, {x : EuclideanSpace ℝ (Fin n) |
      |x i - Q.center i| ≤ Q.sideLength / 2} := by ext x; simp [mem_toSet]
  rw [h]
  refine isClosed_iInter fun i ↦ isClosed_le ?_ continuous_const
  exact ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).sub continuous_const).abs

/-- The underlying set of an axis-parallel cube is Borel measurable. -/
lemma measurableSet_toSet (Q : AxisCube n) : MeasurableSet Q.toSet :=
  Q.isClosed_toSet.measurableSet

/-- In dimension `0`, every axis-parallel cube fills the entire space. -/
@[simp]
lemma toSet_zero_dim (Q : AxisCube 0) : Q.toSet = univ := by ext x; simp

/-- The unit axis-parallel cube centered at the origin with side length `1`. -/
def unit (n : ℕ) : AxisCube n := ⟨0, 1, zero_lt_one⟩

/-- Definitional unfolding of `AxisCube.unit`. -/
lemma unit_def (n : ℕ) : AxisCube.unit n = ⟨0, 1, zero_lt_one⟩ := rfl

@[simp, grind =]
lemma unit_center (n : ℕ) : (AxisCube.unit n).center = 0 := rfl

@[simp, grind =]
lemma unit_sideLength (n : ℕ) : (AxisCube.unit n).sideLength = 1 := rfl

/-- The concentric dilation of `Q` by a strictly positive scale factor `t`. -/
def dilate (Q : AxisCube n) (t : ℝ) (ht : 0 < t) : AxisCube n :=
  ⟨Q.center, t * Q.sideLength, mul_pos ht Q.sideLength_pos⟩

/-- Definitional unfolding of `AxisCube.dilate`. -/
lemma dilate_def (Q : AxisCube n) (t : ℝ) (ht : 0 < t) :
    Q.dilate t ht = ⟨Q.center, t * Q.sideLength, mul_pos ht Q.sideLength_pos⟩ := rfl

@[simp, grind =]
lemma dilate_center (Q : AxisCube n) (t : ℝ) (ht : 0 < t) :
    (Q.dilate t ht).center = Q.center := rfl

@[simp, grind =]
lemma dilate_sideLength (Q : AxisCube n) (t : ℝ) (ht : 0 < t) :
    (Q.dilate t ht).sideLength = t * Q.sideLength := rfl

@[simp]
lemma dilate_one (Q : AxisCube n) : Q.dilate 1 zero_lt_one = Q := by ext <;> simp

/-- Monotonicity of concentric cube dilations with respect to the scale factor. -/
lemma dilate_toSet_subset (Q : AxisCube n) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    (Q.dilate s hs).toSet ⊆ (Q.dilate t (lt_of_lt_of_le hs hst)).toSet := by
  intro x hx i
  calc |x i - Q.center i| ≤ s * Q.sideLength / 2 := hx i
    _ ≤ t * Q.sideLength / 2 := by nlinarith [Q.sideLength_nonneg]

/-- Any concentric dilation of `Q` by a factor `t ≥ 1` contains `Q`. -/
lemma toSet_subset_dilate (Q : AxisCube n) {t : ℝ} (ht : 1 ≤ t) :
    Q.toSet ⊆ (Q.dilate t (lt_of_lt_of_le zero_lt_one ht)).toSet := by
  simpa using Q.dilate_toSet_subset zero_lt_one ht

/-- The `n`-dimensional Euclidean volume `Q.sideLength ^ n` of an axis-parallel cube `Q`. -/
def volume (Q : AxisCube n) : ℝ := Q.sideLength ^ n

/-- Definitional unfolding of `AxisCube.volume`. -/
lemma volume_def (Q : AxisCube n) : Q.volume = Q.sideLength ^ n := rfl

/-- The Euclidean volume of an axis-parallel cube is strictly positive. -/
lemma volume_pos (Q : AxisCube n) : 0 < Q.volume := pow_pos Q.sideLength_pos n

/-- The Euclidean volume of an axis-parallel cube is nonnegative. -/
lemma volume_nonneg (Q : AxisCube n) : 0 ≤ Q.volume := Q.volume_pos.le

/-- The Euclidean volume of an axis-parallel cube is nonzero. -/
lemma volume_ne_zero (Q : AxisCube n) : Q.volume ≠ 0 := Q.volume_pos.ne'

@[simp, grind =]
lemma unit_volume (n : ℕ) : (AxisCube.unit n).volume = 1 := by simp [volume, unit]

@[simp, grind =]
lemma dilate_volume (Q : AxisCube n) (t : ℝ) (ht : 0 < t) :
    (Q.dilate t ht).volume = t ^ n * Q.volume := by simp [volume, dilate, mul_pow]

/-- The Lebesgue measure of `Q.toSet` in `EuclideanSpace ℝ (Fin n)` equals
`ENNReal.ofReal Q.volume`. -/
theorem measure_toSet (Q : AxisCube n) :
    MeasureTheory.volume Q.toSet = ENNReal.ofReal Q.volume := by
  rw [← (PiLp.volume_preserving_toLp (Fin n)).measure_preimage
    Q.measurableSet_toSet.nullMeasurableSet]
  have hpre : (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) ⁻¹' Q.toSet =
      Set.univ.pi fun i ↦
        Icc (Q.center i - Q.sideLength / 2) (Q.center i + Q.sideLength / 2) := by
    ext x
    simp only [Set.mem_preimage, mem_toSet_iff_Icc, Set.mem_univ_pi]
  rw [hpre, MeasureTheory.volume_pi_pi]
  simp only [Real.volume_Icc]
  have hsub : ∀ i : Fin n,
      (Q.center i + Q.sideLength / 2) - (Q.center i - Q.sideLength / 2) = Q.sideLength :=
    fun _ ↦ by ring
  simp_rw [hsub]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← ENNReal.ofReal_pow Q.sideLength_nonneg, volume_def]

/-- The real-valued Lebesgue measure of `Q.toSet` equals `Q.volume`. -/
theorem measureReal_toSet (Q : AxisCube n) :
    (MeasureTheory.volume Q.toSet).toReal = Q.volume := by
  rw [Q.measure_toSet, ENNReal.toReal_ofReal Q.volume_nonneg]

/-- The Lebesgue measure of an axis-parallel cube is finite. -/
lemma measure_toSet_ne_top (Q : AxisCube n) : MeasureTheory.volume Q.toSet ≠ ⊤ := by
  rw [Q.measure_toSet]; exact ENNReal.ofReal_ne_top

/-- The Lebesgue measure of an axis-parallel cube is strictly positive. -/
lemma measure_toSet_pos (Q : AxisCube n) : 0 < MeasureTheory.volume Q.toSet := by
  rw [Q.measure_toSet]; exact ENNReal.ofReal_pos.mpr Q.volume_pos

/-- Every point of `Q.toSet` lies at Euclidean distance at most `√n * (Q.sideLength / 2)` from
`Q.center`. -/
theorem norm_sub_center_le (Q : AxisCube n) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Q.toSet) :
    ‖x - Q.center‖ ≤ Real.sqrt n * (Q.sideLength / 2) := by
  rw [EuclideanSpace.norm_eq]
  have hsum : ∑ i : Fin n, ‖(x - Q.center) i‖ ^ 2 ≤ (n : ℝ) * (Q.sideLength / 2) ^ 2 := by
    calc ∑ i : Fin n, ‖(x - Q.center) i‖ ^ 2
        ≤ ∑ _i : Fin n, (Q.sideLength / 2) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          simpa [Real.norm_eq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hx i) 2
      _ = (n : ℝ) * (Q.sideLength / 2) ^ 2 := by simp
  calc Real.sqrt (∑ i : Fin n, ‖(x - Q.center) i‖ ^ 2)
      ≤ Real.sqrt ((n : ℝ) * (Q.sideLength / 2) ^ 2) := Real.sqrt_le_sqrt hsum
    _ = Real.sqrt n * (Q.sideLength / 2) := by
        rw [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq Q.half_sideLength_pos.le]

end AxisCube

/-- The unsigned Lebesgue integral average of an `ℝ≥0∞`-valued function over an axis-parallel
cube `Q`. -/
noncomputable def cubeAverageENNReal {n : ℕ} (Q : AxisCube n)
    (g : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) : ℝ≥0∞ :=
  (ENNReal.ofReal Q.volume)⁻¹ * ∫⁻ y in Q.toSet, g y

/-- Definitional unfolding of `cubeAverageENNReal`. -/
lemma cubeAverageENNReal_def {n : ℕ} (Q : AxisCube n)
    (g : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) :
    cubeAverageENNReal Q g = (ENNReal.ofReal Q.volume)⁻¹ * ∫⁻ y in Q.toSet, g y := rfl

@[simp]
lemma cubeAverageENNReal_zero {n : ℕ} (Q : AxisCube n) :
    cubeAverageENNReal Q (fun _ ↦ (0 : ℝ≥0∞)) = 0 := by simp [cubeAverageENNReal]

@[simp]
lemma cubeAverageENNReal_const {n : ℕ} (Q : AxisCube n) (c : ℝ≥0∞) :
    cubeAverageENNReal Q (fun _ ↦ c) = c := by
  rw [cubeAverageENNReal_def, setLIntegral_const, Q.measure_toSet, mul_comm c, ← mul_assoc,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr Q.volume_pos).ne' ENNReal.ofReal_ne_top,
    one_mul]

/-- Monotonicity of `cubeAverageENNReal` with respect to pointwise bounds on `Q.toSet`. -/
lemma cubeAverageENNReal_mono {n : ℕ} (Q : AxisCube n)
    {f g : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hfg : ∀ y ∈ Q.toSet, f y ≤ g y) :
    cubeAverageENNReal Q f ≤ cubeAverageENNReal Q g := by
  rw [cubeAverageENNReal_def, cubeAverageENNReal_def]
  exact mul_le_mul_right (setLIntegral_mono' Q.measurableSet_toSet hfg) _

/-! ### Variable exponents and standard exponent classes -/

/-- Pointwise Hölder conjugate exponent $q'(x) = \frac{q(x)}{q(x) - 1}$ on
`EuclideanSpace ℝ (Fin n)`. -/
noncomputable def conjExponent {n : ℕ} (q : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  q x / (q x - 1)

/-- Definitional unfolding of `conjExponent`. -/
lemma conjExponent_def {n : ℕ} (q : EuclideanSpace ℝ (Fin n) → ℝ) :
    conjExponent q = fun x ↦ q x / (q x - 1) := rfl

@[simp, grind =]
lemma conjExponent_apply {n : ℕ} (q : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    conjExponent q x = q x / (q x - 1) := rfl

/-- Local infimum $q_-(E) = \inf_{x \in E} q(x)$ of a variable exponent $q$ over a set $E$. -/
noncomputable def expInf {n : ℕ} (q : EuclideanSpace ℝ (Fin n) → ℝ)
    (E : Set (EuclideanSpace ℝ (Fin n))) : ℝ :=
  sInf (q '' E)

/-- Definitional unfolding of `expInf`. -/
lemma expInf_def {n : ℕ} (q : EuclideanSpace ℝ (Fin n) → ℝ)
    (E : Set (EuclideanSpace ℝ (Fin n))) :
    expInf q E = sInf (q '' E) := rfl

/-- Local supremum $q_+(E) = \sup_{x \in E} q(x)$ of a variable exponent $q$ over a set $E$. -/
noncomputable def expSup {n : ℕ} (q : EuclideanSpace ℝ (Fin n) → ℝ)
    (E : Set (EuclideanSpace ℝ (Fin n))) : ℝ :=
  sSup (q '' E)

/-- Definitional unfolding of `expSup`. -/
lemma expSup_def {n : ℕ} (q : EuclideanSpace ℝ (Fin n) → ℝ)
    (E : Set (EuclideanSpace ℝ (Fin n))) :
    expSup q E = sSup (q '' E) := rfl

/-- Global infimum $q_- = \inf_{x \in \mathbb{R}^n} q(x)$ of a variable exponent $q$. -/
noncomputable def expInfUniv {n : ℕ} (q : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ :=
  expInf q Set.univ

/-- Definitional unfolding of `expInfUniv`. -/
lemma expInfUniv_def {n : ℕ} (q : EuclideanSpace ℝ (Fin n) → ℝ) :
    expInfUniv q = expInf q Set.univ := rfl

/-- Characterization of `expInfUniv q` as `sInf (Set.range q)`. -/
lemma expInfUniv_eq_sInf_range {n : ℕ} (q : EuclideanSpace ℝ (Fin n) → ℝ) :
    expInfUniv q = sInf (Set.range q) := by simp [expInfUniv, expInf]

/-- Global supremum $q_+ = \sup_{x \in \mathbb{R}^n} q(x)$ of a variable exponent $q$. -/
noncomputable def expSupUniv {n : ℕ} (q : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ :=
  expSup q Set.univ

/-- Definitional unfolding of `expSupUniv`. -/
lemma expSupUniv_def {n : ℕ} (q : EuclideanSpace ℝ (Fin n) → ℝ) :
    expSupUniv q = expSup q Set.univ := rfl

/-- Characterization of `expSupUniv q` as `sSup (Set.range q)`. -/
lemma expSupUniv_eq_sSup_range {n : ℕ} (q : EuclideanSpace ℝ (Fin n) → ℝ) :
    expSupUniv q = sSup (Set.range q) := by simp [expSupUniv, expSup]

@[simp]
lemma expInfUniv_const {n : ℕ} (c : ℝ) :
    expInfUniv (fun _ : EuclideanSpace ℝ (Fin n) ↦ c) = c := by
  rw [expInfUniv_eq_sInf_range, Set.range_const, csInf_singleton]

@[simp]
lemma expSupUniv_const {n : ℕ} (c : ℝ) :
    expSupUniv (fun _ : EuclideanSpace ℝ (Fin n) ↦ c) = c := by
  rw [expSupUniv_eq_sSup_range, Set.range_const, csSup_singleton]

/-- Variable exponent class $\mathscr{P}_0(\mathbb{R}^n)$: Borel measurable exponents $q$ with
$0 < q_-$ and bounded-above range. -/
def MemP0 {n : ℕ} (q : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  Measurable q ∧ 0 < expInfUniv q ∧ BddAbove (Set.range q)

/-- Definitional unfolding of `MemP0`. -/
lemma memP0_def {n : ℕ} (q : EuclideanSpace ℝ (Fin n) → ℝ) :
    MemP0 q = (Measurable q ∧ 0 < expInfUniv q ∧ BddAbove (Set.range q)) := rfl

@[simp, grind =]
lemma memP0_iff {n : ℕ} {q : EuclideanSpace ℝ (Fin n) → ℝ} :
    MemP0 q ↔ Measurable q ∧ 0 < expInfUniv q ∧ BddAbove (Set.range q) := Iff.rfl

/-- Variable exponent class $\mathscr{P}_1(\mathbb{R}^n)$: Borel measurable exponents $q$ with
$1 \le q_-$ and bounded-above range. -/
def MemP1 {n : ℕ} (q : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  Measurable q ∧ 1 ≤ expInfUniv q ∧ BddAbove (Set.range q)

/-- Definitional unfolding of `MemP1`. -/
lemma memP1_def {n : ℕ} (q : EuclideanSpace ℝ (Fin n) → ℝ) :
    MemP1 q = (Measurable q ∧ 1 ≤ expInfUniv q ∧ BddAbove (Set.range q)) := rfl

@[simp, grind =]
lemma memP1_iff {n : ℕ} {q : EuclideanSpace ℝ (Fin n) → ℝ} :
    MemP1 q ↔ Measurable q ∧ 1 ≤ expInfUniv q ∧ BddAbove (Set.range q) := Iff.rfl

/-- Variable exponent class $\mathscr{P}(\mathbb{R}^n)$: Borel measurable exponents $q$ with
$1 < q_-$ and bounded-above range. -/
def MemP {n : ℕ} (q : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  Measurable q ∧ 1 < expInfUniv q ∧ BddAbove (Set.range q)

/-- Definitional unfolding of `MemP`. -/
lemma memP_def {n : ℕ} (q : EuclideanSpace ℝ (Fin n) → ℝ) :
    MemP q = (Measurable q ∧ 1 < expInfUniv q ∧ BddAbove (Set.range q)) := rfl

@[simp, grind =]
lemma memP_iff {n : ℕ} {q : EuclideanSpace ℝ (Fin n) → ℝ} :
    MemP q ↔ Measurable q ∧ 1 < expInfUniv q ∧ BddAbove (Set.range q) := Iff.rfl

/-! ### Variable exponent modulars, Luxemburg norms, and function spaces -/

/-- Extended nonnegative variable exponent modular
$\varrho_{q(\cdot),\Omega}(g) = \int_\Omega g(x)^{q(x)}\,dx$. -/
noncomputable def varModularENNReal {n : ℕ} (q : EuclideanSpace ℝ (Fin n) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (g : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ x in Ω, g x ^ q x

/-- Definitional unfolding of `varModularENNReal`. -/
lemma varModularENNReal_def {n : ℕ} (q : EuclideanSpace ℝ (Fin n) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (g : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) :
    varModularENNReal q Ω g = ∫⁻ x in Ω, g x ^ q x := rfl

/-- Extended nonnegative Luxemburg (quasi-)norm
$\|g\|_{L^{q(\cdot)}(\Omega)} = \inf\{\eta \in (0, \infty) :
  \varrho_{q(\cdot),\Omega}(g/\eta) \le 1\}$. -/
noncomputable def varLpNormENNReal {n : ℕ} (q : EuclideanSpace ℝ (Fin n) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (g : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) : ℝ≥0∞ :=
  sInf {η : ℝ≥0∞ | 0 < η ∧ η < ⊤ ∧ varModularENNReal q Ω (fun x ↦ g x / η) ≤ 1}

/-- Definitional unfolding of `varLpNormENNReal`. -/
lemma varLpNormENNReal_def {n : ℕ} (q : EuclideanSpace ℝ (Fin n) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (g : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) :
    varLpNormENNReal q Ω g =
      sInf {η : ℝ≥0∞ | 0 < η ∧ η < ⊤ ∧ varModularENNReal q Ω (fun x ↦ g x / η) ≤ 1} := rfl

/-- Variable exponent modular $\varrho_{q(\cdot),\Omega}(f) = \int_\Omega |f(x)|^{q(x)}\,dx$ of a
real-valued function $f$. -/
noncomputable def varModular {n : ℕ} (q : EuclideanSpace ℝ (Fin n) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (f : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ≥0∞ :=
  ∫⁻ x in Ω, ENNReal.ofReal |f x| ^ q x

/-- Definitional unfolding of `varModular`. -/
lemma varModular_def {n : ℕ} (q : EuclideanSpace ℝ (Fin n) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    varModular q Ω f = ∫⁻ x in Ω, ENNReal.ofReal |f x| ^ q x := rfl

/-- Variable exponent Luxemburg (quasi-)norm $\|f\|_{L^{q(\cdot)}(\Omega)}$ of a real-valued
function $f$. -/
noncomputable def varLpNorm {n : ℕ} (q : EuclideanSpace ℝ (Fin n) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (f : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ≥0∞ :=
  sInf {η : ℝ≥0∞ | 0 < η ∧ η < ⊤ ∧ varModular q Ω (fun x ↦ f x / η.toReal) ≤ 1}

/-- Definitional unfolding of `varLpNorm`. -/
lemma varLpNorm_def {n : ℕ} (q : EuclideanSpace ℝ (Fin n) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    varLpNorm q Ω f =
      sInf {η : ℝ≥0∞ | 0 < η ∧ η < ⊤ ∧ varModular q Ω (fun x ↦ f x / η.toReal) ≤ 1} := rfl

/-- Membership predicate for the variable exponent Lebesgue space $L^{q(\cdot)}(\Omega)$. -/
def MemVarLp {n : ℕ} (q : EuclideanSpace ℝ (Fin n) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (f : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  AEStronglyMeasurable f (volume.restrict Ω) ∧
    ∃ η : ℝ, 0 < η ∧ varModular q Ω (fun x ↦ f x / η) < ⊤

/-- Definitional unfolding of `MemVarLp`. -/
lemma memVarLp_def {n : ℕ} (q : EuclideanSpace ℝ (Fin n) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    MemVarLp q Ω f = (AEStronglyMeasurable f (volume.restrict Ω) ∧
      ∃ η : ℝ, 0 < η ∧ varModular q Ω (fun x ↦ f x / η) < ⊤) := rfl

@[simp, grind =]
lemma memVarLp_iff {n : ℕ} {q : EuclideanSpace ℝ (Fin n) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ} :
    MemVarLp q Ω f ↔ AEStronglyMeasurable f (volume.restrict Ω) ∧
      ∃ η : ℝ, 0 < η ∧ varModular q Ω (fun x ↦ f x / η) < ⊤ := Iff.rfl

@[simp]
lemma varModularENNReal_zero {n : ℕ} {q : EuclideanSpace ℝ (Fin n) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hq : ∀ x, 0 < q x) :
    varModularENNReal q Ω (fun _ ↦ 0) = 0 := by
  simp [varModularENNReal, ENNReal.zero_rpow_of_pos (hq _)]

@[simp]
lemma varModular_zero {n : ℕ} {q : EuclideanSpace ℝ (Fin n) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hq : ∀ x, 0 < q x) :
    varModular q Ω 0 = 0 := by
  simp [varModular, ENNReal.zero_rpow_of_pos (hq _)]

@[simp]
lemma varModular_abs {n : ℕ} (q : EuclideanSpace ℝ (Fin n) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    varModular q Ω (fun x ↦ |f x|) = varModular q Ω f := by
  simp [varModular]

@[simp]
lemma varModular_neg {n : ℕ} (q : EuclideanSpace ℝ (Fin n) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    varModular q Ω (fun x ↦ -f x) = varModular q Ω f := by
  simp [varModular]

/-! ### Uncentered Hardy–Littlewood maximal operator and class $\mathscr{B}(\mathbb{R}^n)$ -/

/-- Uncentered Hardy–Littlewood maximal operator over axis-parallel cubes for `ℝ≥0∞`-valued
functions on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def hardyLittlewoodMaximalENNReal {n : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) (x : EuclideanSpace ℝ (Fin n)) : ℝ≥0∞ :=
  ⨆ (Q : AxisCube n) (_ : x ∈ Q.toSet), cubeAverageENNReal Q g

/-- Definitional unfolding of `hardyLittlewoodMaximalENNReal`. -/
lemma hardyLittlewoodMaximalENNReal_def {n : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) (x : EuclideanSpace ℝ (Fin n)) :
    hardyLittlewoodMaximalENNReal g x =
      ⨆ (Q : AxisCube n) (_ : x ∈ Q.toSet), cubeAverageENNReal Q g := rfl

@[simp]
lemma hardyLittlewoodMaximalENNReal_zero {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    hardyLittlewoodMaximalENNReal (fun _ ↦ 0) x = 0 := by
  simp [hardyLittlewoodMaximalENNReal]

/-- Uncentered Hardy–Littlewood maximal operator over axis-parallel cubes for real-valued
functions on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def hardyLittlewoodMaximal {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ≥0∞ :=
  hardyLittlewoodMaximalENNReal (fun y ↦ ENNReal.ofReal |f y|) x

/-- Definitional unfolding of `hardyLittlewoodMaximal`. -/
lemma hardyLittlewoodMaximal_def {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    hardyLittlewoodMaximal f x =
      hardyLittlewoodMaximalENNReal (fun y ↦ ENNReal.ofReal |f y|) x := rfl

@[simp]
lemma hardyLittlewoodMaximal_zero {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    hardyLittlewoodMaximal (fun _ ↦ (0 : ℝ)) x = 0 := by
  simp [hardyLittlewoodMaximal]

/-- Variable exponent class $\mathscr{B}(\mathbb{R}^n)$ of exponents
$q \in \mathscr{P}(\mathbb{R}^n)$ for which the Hardy–Littlewood maximal operator is bounded on
$L^{q(\cdot)}(\mathbb{R}^n)$. -/
def MemClassB {n : ℕ} (q : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  MemP q ∧ ∃ C > 0, ∀ g : EuclideanSpace ℝ (Fin n) → ℝ≥0∞,
    varLpNormENNReal q Set.univ g < ⊤ →
    varLpNormENNReal q Set.univ (hardyLittlewoodMaximalENNReal g) ≤
      ENNReal.ofReal C * varLpNormENNReal q Set.univ g

/-- Definitional unfolding of `MemClassB`. -/
lemma memClassB_def {n : ℕ} (q : EuclideanSpace ℝ (Fin n) → ℝ) :
    MemClassB q = (MemP q ∧ ∃ C > 0, ∀ g : EuclideanSpace ℝ (Fin n) → ℝ≥0∞,
      varLpNormENNReal q Set.univ g < ⊤ →
      varLpNormENNReal q Set.univ (hardyLittlewoodMaximalENNReal g) ≤
        ENNReal.ofReal C * varLpNormENNReal q Set.univ g) := rfl

@[simp, grind =]
lemma memClassB_iff {n : ℕ} {q : EuclideanSpace ℝ (Fin n) → ℝ} :
    MemClassB q ↔ MemP q ∧ ∃ C > 0, ∀ g : EuclideanSpace ℝ (Fin n) → ℝ≥0∞,
      varLpNormENNReal q Set.univ g < ⊤ →
      varLpNormENNReal q Set.univ (hardyLittlewoodMaximalENNReal g) ≤
        ENNReal.ofReal C * varLpNormENNReal q Set.univ g := Iff.rfl

/-- Every exponent in $\mathscr{B}(\mathbb{R}^n)$ belongs to $\mathscr{P}(\mathbb{R}^n)$. -/
lemma MemClassB.memP {n : ℕ} {q : EuclideanSpace ℝ (Fin n) → ℝ} (hq : MemClassB q) : MemP q :=
  hq.1

end MeasureTheory.VariableLebesgue
