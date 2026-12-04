module

public import PaperLib.Statistics.IsotonicRegression.Basic
public import PaperLib.Statistics.IsotonicRegression.UnitGridPartition
public import Mathlib.Order.Interval.Finset.Defs

import PaperLib.Statistics.IsotonicRegression.Bregman
import PaperLib.Statistics.IsotonicRegression.MinMax

/-!
# Lattice-Box Block Immersions and Piecewise-Constant Grid Sieves

General coordinatewise lattice-box block $\max$--$\min$, $\min$--$\max$, and midpoint immersions on
arbitrary finite products of locally finite linear orders, piecewise-constant grid sieve functions
over `ProbabilityTheory.unitGridCell` / `ProbabilityTheory.gridLatticeBox`, and one-dimensional
equivalence with `ProbabilityTheory.isotoneLSE`.

## Main declarations

- `ProbabilityTheory.piLatticeBox`, `ProbabilityTheory.latticeBoxWeight`,
  `ProbabilityTheory.boxAvg`, `ProbabilityTheory.blockMaxMinOn`,
  `ProbabilityTheory.blockMinMaxOn`, `ProbabilityTheory.blockMidOn`: finite coordinatewise order
  intervals, box weights, box averages, and weight-filtered block $\max$--$\min$, $\min$--$\max$,
  and midpoint immersions with unconditional monotonicity under nonnegative weights and nonzero
  total box weight, ordering `blockMaxMinOn ≤ blockMinMaxOn` under strictly positive weights, a
  $2 \times 2$ zero-weight reversal witness, idempotence on monotone arrays, shift/scale
  equivariance, and response monotonicity.
- `ProbabilityTheory.gridStepFn`, `ProbabilityTheory.gridBlockMaxMinFn`,
  `ProbabilityTheory.gridBlockMinMaxFn`, `ProbabilityTheory.gridBlockMidFn`,
  `ProbabilityTheory.blockMaxMinOn_unique_eq_sup'_inf'`,
  `ProbabilityTheory.blockMinMaxOn_unique_eq_inf'_sup'`,
  `ProbabilityTheory.blockMaxMinOn_unique_fin_eq_isotoneLSE`,
  `ProbabilityTheory.blockMinMaxOn_unique_fin_eq_isotoneLSE`,
  `ProbabilityTheory.blockMidOn_unique_fin_eq_isotoneLSE`,
  `ProbabilityTheory.gridBlockMaxMinFn_unique_eq_isotoneLSE`: piecewise-constant monotone grid
  sieve immersions and exact 1D equivalence with `ProbabilityTheory.isotoneLSE`.
-/

public section

namespace ProbabilityTheory

/-! ### General lattice-box block max-min, min-max, and midpoint immersions -/

section BlockImmersion
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {α : ι → Type*} [∀ k, LinearOrder (α k)] [∀ k, LocallyFiniteOrder (α k)]

/-- Finite coordinatewise lattice box `[a, b] = ∏ k, Finset.Icc (a k) (b k)`. -/
def piLatticeBox (a b : ∀ k, α k) : Finset (∀ k, α k) :=
  Fintype.piFinset fun k ↦ Finset.Icc (a k) (b k)

/-- Definitional expansion of `piLatticeBox`. -/
theorem piLatticeBox_def (a b : ∀ k, α k) :
    piLatticeBox a b = Fintype.piFinset fun k ↦ Finset.Icc (a k) (b k) := by rfl

@[simp, grind =] theorem mem_piLatticeBox_iff {a b j : ∀ k, α k} :
    j ∈ piLatticeBox a b ↔ a ≤ j ∧ j ≤ b := by
  simp only [piLatticeBox_def, Fintype.mem_piFinset, Finset.mem_Icc, Pi.le_def, forall_and]

@[simp, grind =] theorem piLatticeBox_self (a : ∀ k, α k) : piLatticeBox a a = {a} := by
  ext j; simp only [mem_piLatticeBox_iff, Finset.mem_singleton]
  exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h2 h1, fun h ↦ h ▸ ⟨le_rfl, le_rfl⟩⟩

/-- A lattice box `piLatticeBox a b` is empty when `¬ a ≤ b`. -/
theorem piLatticeBox_eq_empty {a b : ∀ k, α k} (h : ¬ a ≤ b) : piLatticeBox a b = ∅ :=
  Finset.eq_empty_iff_forall_notMem.mpr fun _ hj ↦
    let ⟨h1, h2⟩ := mem_piLatticeBox_iff.mp hj; h (h1.trans h2)

/-- Nonemptiness of `piLatticeBox a b` is equivalent to `a ≤ b`. -/
theorem piLatticeBox_nonempty_iff {a b : ∀ k, α k} : (piLatticeBox a b).Nonempty ↔ a ≤ b :=
  ⟨fun ⟨_, hj⟩ ↦ let ⟨h1, h2⟩ := mem_piLatticeBox_iff.mp hj; h1.trans h2,
   fun h ↦ ⟨a, mem_piLatticeBox_iff.mpr ⟨le_rfl, h⟩⟩⟩

/-- Antitone-left / monotone-right inclusion of coordinatewise lattice boxes. -/
theorem piLatticeBox_subset_of_le {a' a b b' : ∀ k, α k} (ha : a' ≤ a) (hb : b ≤ b') :
    piLatticeBox a b ⊆ piLatticeBox a' b' := fun _ hj ↦
  let ⟨h1, h2⟩ := mem_piLatticeBox_iff.mp hj
  mem_piLatticeBox_iff.mpr ⟨ha.trans h1, h2.trans hb⟩

/-- Intersection of two coordinatewise lattice boxes is a lattice box. -/
theorem piLatticeBox_inter (a₁ b₁ a₂ b₂ : ∀ k, α k) :
    piLatticeBox a₁ b₁ ∩ piLatticeBox a₂ b₂ = piLatticeBox (a₁ ⊔ a₂) (b₁ ⊓ b₂) := by
  ext j
  simp only [Finset.mem_inter, mem_piLatticeBox_iff, sup_le_iff, le_inf_iff]
  tauto

/-- Total weight `∑ j ∈ piLatticeBox j₁ j₂, w j` on a coordinatewise lattice box. -/
def latticeBoxWeight (w : (∀ k, α k) → ℝ) (j₁ j₂ : ∀ k, α k) : ℝ :=
  ∑ j ∈ piLatticeBox j₁ j₂, w j

/-- Definitional expansion of `latticeBoxWeight`. -/
theorem latticeBoxWeight_def (w : (∀ k, α k) → ℝ) (j₁ j₂ : ∀ k, α k) :
    latticeBoxWeight w j₁ j₂ = ∑ j ∈ piLatticeBox j₁ j₂, w j := by rfl

/-- Relationship `latticeBoxWeight w j₁ j₂ = setWeight w (piLatticeBox j₁ j₂)`. -/
theorem latticeBoxWeight_eq_setWeight (w : (∀ k, α k) → ℝ) (j₁ j₂ : ∀ k, α k) :
    latticeBoxWeight w j₁ j₂ = setWeight w (piLatticeBox j₁ j₂) := by rfl

@[simp, grind =] theorem latticeBoxWeight_self (w : (∀ k, α k) → ℝ) (a : ∀ k, α k) :
    latticeBoxWeight w a a = w a := by
  rw [latticeBoxWeight_def, piLatticeBox_self, Finset.sum_singleton]

@[simp, grind =] theorem latticeBoxWeight_of_not_le (w : (∀ k, α k) → ℝ)
    {j₁ j₂ : ∀ k, α k} (h : ¬ j₁ ≤ j₂) : latticeBoxWeight w j₁ j₂ = 0 := by
  rw [latticeBoxWeight_def, piLatticeBox_eq_empty h, Finset.sum_empty]

/-- Nonnegativity of `latticeBoxWeight` when `w ≥ 0` on an enclosing lattice box. -/
theorem latticeBoxWeight_nonneg {a b : ∀ k, α k} {w : (∀ k, α k) → ℝ}
    (hw : ∀ j ∈ piLatticeBox a b, 0 ≤ w j) {j₁ j₂ : ∀ k, α k}
    (hj₁ : a ≤ j₁) (hj₂ : j₂ ≤ b) : 0 ≤ latticeBoxWeight w j₁ j₂ :=
  Finset.sum_nonneg fun j hj ↦ hw j (piLatticeBox_subset_of_le hj₁ hj₂ hj)

/-- Strict positivity of `latticeBoxWeight` when `w > 0` on an enclosing lattice box and
`j₁ ≤ j₂`. -/
theorem latticeBoxWeight_pos {a b : ∀ k, α k} {w : (∀ k, α k) → ℝ}
    (hw : ∀ j ∈ piLatticeBox a b, 0 < w j) {j₁ j₂ : ∀ k, α k}
    (hj₁ : a ≤ j₁) (hj₁₂ : j₁ ≤ j₂) (hj₂ : j₂ ≤ b) : 0 < latticeBoxWeight w j₁ j₂ :=
  Finset.sum_pos (fun j hj ↦ hw j (piLatticeBox_subset_of_le hj₁ hj₂ hj))
    (piLatticeBox_nonempty_iff.mpr hj₁₂)

/-- Antitonicity of `latticeBoxWeight` in the lower endpoint under nonnegative weights. -/
theorem latticeBoxWeight_anti_left {a b : ∀ k, α k} {w : (∀ k, α k) → ℝ}
    (hw : ∀ j ∈ piLatticeBox a b, 0 ≤ w j) {j₁ j₁' j₂ : ∀ k, α k}
    (ha : a ≤ j₁) (hj₁ : j₁ ≤ j₁') (hb : j₂ ≤ b) :
    latticeBoxWeight w j₁' j₂ ≤ latticeBoxWeight w j₁ j₂ :=
  Finset.sum_le_sum_of_subset_of_nonneg (piLatticeBox_subset_of_le hj₁ le_rfl)
    fun j hj _ ↦ hw j (piLatticeBox_subset_of_le ha hb hj)

/-- Monotonicity of `latticeBoxWeight` in the upper endpoint under nonnegative weights. -/
theorem latticeBoxWeight_mono_right {a b : ∀ k, α k} {w : (∀ k, α k) → ℝ}
    (hw : ∀ j ∈ piLatticeBox a b, 0 ≤ w j) {j₁ j₂ j₂' : ∀ k, α k}
    (ha : a ≤ j₁) (hj₂ : j₂ ≤ j₂') (hb : j₂' ≤ b) :
    latticeBoxWeight w j₁ j₂ ≤ latticeBoxWeight w j₁ j₂' :=
  Finset.sum_le_sum_of_subset_of_nonneg (piLatticeBox_subset_of_le le_rfl hj₂)
    fun j hj _ ↦ hw j (piLatticeBox_subset_of_le ha hb hj)

/-- Weighted box average `(∑ j ∈ piLatticeBox j₁ j₂, w j * θ j) / latticeBoxWeight w j₁ j₂`. -/
noncomputable def boxAvg (w θ : (∀ k, α k) → ℝ) (j₁ j₂ : ∀ k, α k) : ℝ :=
  (∑ j ∈ piLatticeBox j₁ j₂, w j * θ j) / latticeBoxWeight w j₁ j₂

/-- Definitional expansion of `boxAvg`. -/
theorem boxAvg_def (w θ : (∀ k, α k) → ℝ) (j₁ j₂ : ∀ k, α k) :
    boxAvg w θ j₁ j₂ =
      (∑ j ∈ piLatticeBox j₁ j₂, w j * θ j) / latticeBoxWeight w j₁ j₂ := by rfl

/-- Relationship `boxAvg w θ j₁ j₂ = weightedMean w θ (piLatticeBox j₁ j₂)`. -/
theorem boxAvg_eq_weightedMean (w θ : (∀ k, α k) → ℝ) (j₁ j₂ : ∀ k, α k) :
    boxAvg w θ j₁ j₂ = weightedMean w θ (piLatticeBox j₁ j₂) := by rfl

@[simp, grind =] theorem boxAvg_self {w : (∀ k, α k) → ℝ} (θ : (∀ k, α k) → ℝ)
    {a : ∀ k, α k} (hwa : w a ≠ 0) : boxAvg w θ a a = θ a := by
  rw [boxAvg_def, piLatticeBox_self, Finset.sum_singleton, latticeBoxWeight_self,
    mul_div_cancel_left₀ _ hwa]

@[simp, grind =] theorem boxAvg_of_not_le (w θ : (∀ k, α k) → ℝ)
    {j₁ j₂ : ∀ k, α k} (h : ¬ j₁ ≤ j₂) : boxAvg w θ j₁ j₂ = 0 := by
  rw [boxAvg_def, piLatticeBox_eq_empty h, Finset.sum_empty, zero_div]

@[simp, grind =] theorem boxAvg_zero (w : (∀ k, α k) → ℝ) (j₁ j₂ : ∀ k, α k) :
    boxAvg w 0 j₁ j₂ = 0 := by
  simp only [boxAvg_def, Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_div]

/-- Monotonicity of `boxAvg` in `θ` under nonnegative box weights. -/
theorem boxAvg_mono {w θ₁ θ₂ : (∀ k, α k) → ℝ} {j₁ j₂ : ∀ k, α k}
    (hw : ∀ j ∈ piLatticeBox j₁ j₂, 0 ≤ w j)
    (hθ : ∀ j ∈ piLatticeBox j₁ j₂, θ₁ j ≤ θ₂ j) :
    boxAvg w θ₁ j₁ j₂ ≤ boxAvg w θ₂ j₁ j₂ :=
  div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left (hθ j hj) (hw j hj))
    (Finset.sum_nonneg hw)

/-- Translation equivariance of `boxAvg` when `latticeBoxWeight w j₁ j₂ ≠ 0`. -/
theorem boxAvg_add_const {w : (∀ k, α k) → ℝ} (θ : (∀ k, α k) → ℝ)
    {j₁ j₂ : ∀ k, α k} (hw : latticeBoxWeight w j₁ j₂ ≠ 0) (c : ℝ) :
    boxAvg w (fun j ↦ θ j + c) j₁ j₂ = boxAvg w θ j₁ j₂ + c := by
  rw [boxAvg_def, boxAvg_def]
  have hsum : ∑ j ∈ piLatticeBox j₁ j₂, w j * (θ j + c) =
      (∑ j ∈ piLatticeBox j₁ j₂, w j * θ j) + latticeBoxWeight w j₁ j₂ * c := by
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, latticeBoxWeight_def]
  rw [hsum, add_div, mul_div_cancel_left₀ c hw]

/-- Scaling homogeneity of `boxAvg`. -/
theorem boxAvg_const_mul (w θ : (∀ k, α k) → ℝ) (j₁ j₂ : ∀ k, α k) (c : ℝ) :
    boxAvg w (fun j ↦ c * θ j) j₁ j₂ = c * boxAvg w θ j₁ j₂ := by
  rw [boxAvg_def, boxAvg_def, mul_div_assoc']
  refine congrArg (· / latticeBoxWeight w j₁ j₂) ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Constant evaluation of `boxAvg` when `latticeBoxWeight w j₁ j₂ ≠ 0`. -/
theorem boxAvg_const {w : (∀ k, α k) → ℝ} {j₁ j₂ : ∀ k, α k}
    (hw : latticeBoxWeight w j₁ j₂ ≠ 0) (c : ℝ) :
    boxAvg w (fun _ ↦ c) j₁ j₂ = c := by
  rw [boxAvg_def, ← Finset.sum_mul, ← latticeBoxWeight_def, mul_div_cancel_left₀ c hw]

/-- Upper bound on `boxAvg` from a uniform upper bound on `piLatticeBox j₁ j₂`. -/
theorem boxAvg_le_of_forall_le {w θ : (∀ k, α k) → ℝ} {j₁ j₂ : ∀ k, α k}
    (hw : ∀ j ∈ piLatticeBox j₁ j₂, 0 ≤ w j) (hwpos : 0 < latticeBoxWeight w j₁ j₂)
    {c : ℝ} (hc : ∀ j ∈ piLatticeBox j₁ j₂, θ j ≤ c) :
    boxAvg w θ j₁ j₂ ≤ c :=
  (boxAvg_mono hw hc).trans_eq (boxAvg_const hwpos.ne' c)

/-- Lower bound on `boxAvg` from a uniform lower bound on `piLatticeBox j₁ j₂`. -/
theorem le_boxAvg_of_forall_le {w θ : (∀ k, α k) → ℝ} {j₁ j₂ : ∀ k, α k}
    (hw : ∀ j ∈ piLatticeBox j₁ j₂, 0 ≤ w j) (hwpos : 0 < latticeBoxWeight w j₁ j₂)
    {c : ℝ} (hc : ∀ j ∈ piLatticeBox j₁ j₂, c ≤ θ j) :
    c ≤ boxAvg w θ j₁ j₂ :=
  (boxAvg_const hwpos.ne' c).symm.trans_le (boxAvg_mono hw hc)

private lemma mem_right_filter_of_mem_left_filter {a b j₀ j₁ : ∀ k, α k}
    {w : (∀ k, α k) → ℝ} (hj₀ : j₀ ≤ b)
    (hj₁ : j₁ ∈ (piLatticeBox a j₀).filter fun j₁ ↦ 0 < latticeBoxWeight w j₁ b) :
    b ∈ (piLatticeBox j₀ b).filter fun j₂ ↦ 0 < latticeBoxWeight w j₁ j₂ :=
  Finset.mem_filter.mpr ⟨mem_piLatticeBox_iff.mpr ⟨hj₀, le_rfl⟩, (Finset.mem_filter.mp hj₁).2⟩

private lemma mem_left_filter_of_mem_right_filter {a b j₀ j₂ : ∀ k, α k}
    {w : (∀ k, α k) → ℝ} (hj₀ : a ≤ j₀)
    (hj₂ : j₂ ∈ (piLatticeBox j₀ b).filter fun j₂ ↦ 0 < latticeBoxWeight w a j₂) :
    a ∈ (piLatticeBox a j₀).filter fun j₁ ↦ 0 < latticeBoxWeight w j₁ j₂ :=
  Finset.mem_filter.mpr ⟨mem_piLatticeBox_iff.mpr ⟨le_rfl, hj₀⟩, (Finset.mem_filter.mp hj₂).2⟩

/-- Weight-filtered block $\max$--$\min$ immersion on `piLatticeBox a b`. -/
noncomputable def blockMaxMinOn (a b : ∀ k, α k) (w θ : (∀ k, α k) → ℝ)
    (j₀ : ∀ k, α k) : ℝ := by
  classical
  exact if h : j₀ ≤ b ∧ ∃ j₁ ∈ piLatticeBox a j₀, 0 < latticeBoxWeight w j₁ b then
    ((piLatticeBox a j₀).filter fun j₁ ↦ 0 < latticeBoxWeight w j₁ b).sup'
      (let ⟨j₁, hj₁, hw⟩ := h.2; ⟨j₁, Finset.mem_filter.mpr ⟨hj₁, hw⟩⟩) fun j₁ ↦
        if hj₁ : 0 < latticeBoxWeight w j₁ b then
          ((piLatticeBox j₀ b).filter fun j₂ ↦ 0 < latticeBoxWeight w j₁ j₂).inf'
            ⟨b, Finset.mem_filter.mpr ⟨mem_piLatticeBox_iff.mpr ⟨h.1, le_rfl⟩, hj₁⟩⟩
            fun j₂ ↦ boxAvg w θ j₁ j₂
        else 0
  else 0

/-- Definitional expansion of `blockMaxMinOn`. -/
theorem blockMaxMinOn_def (a b : ∀ k, α k) (w θ : (∀ k, α k) → ℝ) (j₀ : ∀ k, α k) :
    blockMaxMinOn a b w θ j₀ = by
      classical
      exact if h : j₀ ≤ b ∧ ∃ j₁ ∈ piLatticeBox a j₀, 0 < latticeBoxWeight w j₁ b then
        ((piLatticeBox a j₀).filter fun j₁ ↦ 0 < latticeBoxWeight w j₁ b).sup'
          (let ⟨j₁, hj₁, hw⟩ := h.2; ⟨j₁, Finset.mem_filter.mpr ⟨hj₁, hw⟩⟩) fun j₁ ↦
            if hj₁ : 0 < latticeBoxWeight w j₁ b then
              ((piLatticeBox j₀ b).filter fun j₂ ↦ 0 < latticeBoxWeight w j₁ j₂).inf'
                ⟨b, Finset.mem_filter.mpr ⟨mem_piLatticeBox_iff.mpr ⟨h.1, le_rfl⟩, hj₁⟩⟩
                fun j₂ ↦ boxAvg w θ j₁ j₂
            else 0
      else 0 := by rfl

/-- Weight-filtered block $\min$--$\max$ immersion on `piLatticeBox a b`. -/
noncomputable def blockMinMaxOn (a b : ∀ k, α k) (w θ : (∀ k, α k) → ℝ)
    (j₀ : ∀ k, α k) : ℝ := by
  classical
  exact if h : a ≤ j₀ ∧ ∃ j₂ ∈ piLatticeBox j₀ b, 0 < latticeBoxWeight w a j₂ then
    ((piLatticeBox j₀ b).filter fun j₂ ↦ 0 < latticeBoxWeight w a j₂).inf'
      (let ⟨j₂, hj₂, hw⟩ := h.2; ⟨j₂, Finset.mem_filter.mpr ⟨hj₂, hw⟩⟩) fun j₂ ↦
        if hj₂ : 0 < latticeBoxWeight w a j₂ then
          ((piLatticeBox a j₀).filter fun j₁ ↦ 0 < latticeBoxWeight w j₁ j₂).sup'
            ⟨a, Finset.mem_filter.mpr ⟨mem_piLatticeBox_iff.mpr ⟨le_rfl, h.1⟩, hj₂⟩⟩
            fun j₁ ↦ boxAvg w θ j₁ j₂
        else 0
  else 0

/-- Definitional expansion of `blockMinMaxOn`. -/
theorem blockMinMaxOn_def (a b : ∀ k, α k) (w θ : (∀ k, α k) → ℝ) (j₀ : ∀ k, α k) :
    blockMinMaxOn a b w θ j₀ = by
      classical
      exact if h : a ≤ j₀ ∧ ∃ j₂ ∈ piLatticeBox j₀ b, 0 < latticeBoxWeight w a j₂ then
        ((piLatticeBox j₀ b).filter fun j₂ ↦ 0 < latticeBoxWeight w a j₂).inf'
          (let ⟨j₂, hj₂, hw⟩ := h.2; ⟨j₂, Finset.mem_filter.mpr ⟨hj₂, hw⟩⟩) fun j₂ ↦
            if hj₂ : 0 < latticeBoxWeight w a j₂ then
              ((piLatticeBox a j₀).filter fun j₁ ↦ 0 < latticeBoxWeight w j₁ j₂).sup'
                ⟨a, Finset.mem_filter.mpr ⟨mem_piLatticeBox_iff.mpr ⟨le_rfl, h.1⟩, hj₂⟩⟩
                fun j₁ ↦ boxAvg w θ j₁ j₂
            else 0
      else 0 := by rfl

/-- Block midpoint immersion `(blockMaxMinOn + blockMinMaxOn) / 2`. -/
noncomputable def blockMidOn (a b : ∀ k, α k) (w θ : (∀ k, α k) → ℝ) (j₀ : ∀ k, α k) : ℝ :=
  (blockMaxMinOn a b w θ j₀ + blockMinMaxOn a b w θ j₀) / 2

/-- Definitional expansion of `blockMidOn`. -/
theorem blockMidOn_def (a b : ∀ k, α k) (w θ : (∀ k, α k) → ℝ) :
    blockMidOn a b w θ = fun j₀ ↦ (blockMaxMinOn a b w θ j₀ + blockMinMaxOn a b w θ j₀) / 2 := by
  rfl

@[simp, grind =] theorem blockMidOn_apply (a b : ∀ k, α k) (w θ : (∀ k, α k) → ℝ)
    (j₀ : ∀ k, α k) :
    blockMidOn a b w θ j₀ = (blockMaxMinOn a b w θ j₀ + blockMinMaxOn a b w θ j₀) / 2 := by rfl

@[simp, grind =] theorem blockMaxMinOn_of_not_mem {a b : ∀ k, α k} (w θ : (∀ k, α k) → ℝ)
    {j₀ : ∀ k, α k} (hj₀ : j₀ ∉ piLatticeBox a b) : blockMaxMinOn a b w θ j₀ = 0 := by
  classical
  rw [blockMaxMinOn_def, dite_eq_right]
  rintro ⟨hb, j₁, hj₁, _⟩
  exact absurd (mem_piLatticeBox_iff.mpr ⟨(mem_piLatticeBox_iff.mp hj₁).1.trans
    (mem_piLatticeBox_iff.mp hj₁).2, hb⟩) hj₀

@[simp, grind =] theorem blockMinMaxOn_of_not_mem {a b : ∀ k, α k} (w θ : (∀ k, α k) → ℝ)
    {j₀ : ∀ k, α k} (hj₀ : j₀ ∉ piLatticeBox a b) : blockMinMaxOn a b w θ j₀ = 0 := by
  classical
  rw [blockMinMaxOn_def, dite_eq_right]
  rintro ⟨ha, j₂, hj₂, _⟩
  exact absurd (mem_piLatticeBox_iff.mpr ⟨ha, (mem_piLatticeBox_iff.mp hj₂).1.trans
    (mem_piLatticeBox_iff.mp hj₂).2⟩) hj₀

@[simp, grind =] theorem blockMaxMinOn_zero (a b : ∀ k, α k) (w : (∀ k, α k) → ℝ)
    (j₀ : ∀ k, α k) : blockMaxMinOn a b w 0 j₀ = 0 := by
  classical
  rw [blockMaxMinOn_def]
  split_ifs with h
  · obtain ⟨j₁₀, hj₁₀_mem, hj₁₀_pos⟩ := h.2
    have hj₁₀_flt : j₁₀ ∈ (piLatticeBox a j₀).filter fun j₁ ↦ 0 < latticeBoxWeight w j₁ b :=
      Finset.mem_filter.mpr ⟨hj₁₀_mem, hj₁₀_pos⟩
    have hs1 : ((piLatticeBox a j₀).filter fun j₁ ↦ 0 < latticeBoxWeight w j₁ b).Nonempty :=
      ⟨j₁₀, hj₁₀_flt⟩
    refine le_antisymm (Finset.sup'_le hs1 _ fun j₁ hj₁ ↦ ?_) ?_
    · rw [dite_eq_left (Finset.mem_filter.mp hj₁).2]
      refine Finset.inf'_le_of_le _ (mem_right_filter_of_mem_left_filter h.1 hj₁) ?_
      rw [boxAvg_zero]
    · refine le_trans ?_ (Finset.le_sup' _ hj₁₀_flt)
      rw [dite_eq_left hj₁₀_pos]
      exact Finset.le_inf' _ _ fun j₂ _ ↦ by rw [boxAvg_zero]
  · rfl

@[simp, grind =] theorem blockMinMaxOn_zero (a b : ∀ k, α k) (w : (∀ k, α k) → ℝ)
    (j₀ : ∀ k, α k) : blockMinMaxOn a b w 0 j₀ = 0 := by
  classical
  rw [blockMinMaxOn_def]
  split_ifs with h
  · obtain ⟨j₂₀, hj₂₀_mem, hj₂₀_pos⟩ := h.2
    have hj₂₀_flt : j₂₀ ∈ (piLatticeBox j₀ b).filter fun j₂ ↦ 0 < latticeBoxWeight w a j₂ :=
      Finset.mem_filter.mpr ⟨hj₂₀_mem, hj₂₀_pos⟩
    have hs2 : ((piLatticeBox j₀ b).filter fun j₂ ↦ 0 < latticeBoxWeight w a j₂).Nonempty :=
      ⟨j₂₀, hj₂₀_flt⟩
    refine le_antisymm ?_ (Finset.le_inf' hs2 _ fun j₂ hj₂ ↦ ?_)
    · refine le_trans (Finset.inf'_le _ hj₂₀_flt) ?_
      rw [dite_eq_left hj₂₀_pos]
      exact Finset.sup'_le _ _ fun j₁ _ ↦ by rw [boxAvg_zero]
    · rw [dite_eq_left (Finset.mem_filter.mp hj₂).2]
      refine Finset.le_sup'_of_le _ (mem_left_filter_of_mem_right_filter h.1 hj₂) ?_
      rw [boxAvg_zero]
  · rfl

/-- Explicit filtered `sup'`-`inf'` formula for `blockMaxMinOn` when `j₀ ∈ piLatticeBox a b`
and `0 < latticeBoxWeight w a b`. -/
theorem blockMaxMinOn_eq_sup'_inf' {a b : ∀ k, α k} {w θ : (∀ k, α k) → ℝ}
    {j₀ : ∀ k, α k} (hj₀ : j₀ ∈ piLatticeBox a b) (hwpos : 0 < latticeBoxWeight w a b) :
    blockMaxMinOn a b w θ j₀ =
      @Finset.sup' _ _ _ ((piLatticeBox a j₀).filter (fun j₁ ↦ 0 < latticeBoxWeight w j₁ b))
        ⟨a, Finset.mem_filter.mpr ⟨mem_piLatticeBox_iff.mpr
          ⟨le_rfl, (mem_piLatticeBox_iff.mp hj₀).1⟩, hwpos⟩⟩
        fun j₁ ↦
          if _ : 0 < latticeBoxWeight w j₁ b then
            @Finset.inf' _ _ _
              ((piLatticeBox j₀ b).filter (fun j₂ ↦ 0 < latticeBoxWeight w j₁ j₂))
              ⟨b, Finset.mem_filter.mpr ⟨mem_piLatticeBox_iff.mpr
                ⟨(mem_piLatticeBox_iff.mp hj₀).2, le_rfl⟩, ‹_›⟩⟩
              fun j₂ ↦ boxAvg w θ j₁ j₂
          else 0 := by
  classical
  have hj₀' := mem_piLatticeBox_iff.mp hj₀
  have h : j₀ ≤ b ∧ ∃ j₁ ∈ piLatticeBox a j₀, 0 < latticeBoxWeight w j₁ b :=
    ⟨hj₀'.2, a, mem_piLatticeBox_iff.mpr ⟨le_rfl, hj₀'.1⟩, hwpos⟩
  rw [blockMaxMinOn_def, dite_eq_left h]

/-- Explicit unfiltered `sup'`-`inf'` formula for `blockMaxMinOn` under strictly positive weights
on `piLatticeBox a b`. -/
theorem blockMaxMinOn_eq_sup'_inf'_of_pos {a b : ∀ k, α k} {w θ : (∀ k, α k) → ℝ}
    (hw : ∀ j ∈ piLatticeBox a b, 0 < w j) {j₀ : ∀ k, α k} (hj₀ : j₀ ∈ piLatticeBox a b) :
    blockMaxMinOn a b w θ j₀ =
      (piLatticeBox a j₀).sup' ⟨a, mem_piLatticeBox_iff.mpr
          ⟨le_rfl, (mem_piLatticeBox_iff.mp hj₀).1⟩⟩
        fun j₁ ↦
          (piLatticeBox j₀ b).inf' ⟨b, mem_piLatticeBox_iff.mpr
              ⟨(mem_piLatticeBox_iff.mp hj₀).2, le_rfl⟩⟩
            fun j₂ ↦ boxAvg w θ j₁ j₂ := by
  classical
  have hj₀' := mem_piLatticeBox_iff.mp hj₀
  have hwpos : 0 < latticeBoxWeight w a b :=
    latticeBoxWeight_pos hw le_rfl (hj₀'.1.trans hj₀'.2) le_rfl
  rw [blockMaxMinOn_eq_sup'_inf' hj₀ hwpos]
  have hflt1 : (piLatticeBox a j₀).filter (fun j₁ ↦ 0 < latticeBoxWeight w j₁ b) =
      piLatticeBox a j₀ := Finset.filter_true_of_mem fun j₁ hj₁ ↦ by
    have hj₁' := mem_piLatticeBox_iff.mp hj₁
    exact latticeBoxWeight_pos hw hj₁'.1 (hj₁'.2.trans hj₀'.2) le_rfl
  have hs1 : ((piLatticeBox a j₀).filter fun j₁ ↦ 0 < latticeBoxWeight w j₁ b).Nonempty :=
    ⟨a, Finset.mem_filter.mpr ⟨mem_piLatticeBox_iff.mpr ⟨le_rfl, hj₀'.1⟩, hwpos⟩⟩
  refine Finset.sup'_congr hs1 hflt1 fun j₁ hj₁ ↦ ?_
  have hj₁' := mem_piLatticeBox_iff.mp (Finset.mem_filter.mp hj₁).1
  have hj₁b : 0 < latticeBoxWeight w j₁ b :=
    latticeBoxWeight_pos hw hj₁'.1 (hj₁'.2.trans hj₀'.2) le_rfl
  rw [dite_eq_left hj₁b]
  have hflt2 : (piLatticeBox j₀ b).filter (fun j₂ ↦ 0 < latticeBoxWeight w j₁ j₂) =
      piLatticeBox j₀ b := Finset.filter_true_of_mem fun j₂ hj₂ ↦ by
    have hj₂' := mem_piLatticeBox_iff.mp hj₂
    exact latticeBoxWeight_pos hw hj₁'.1 (hj₁'.2.trans hj₂'.1) hj₂'.2
  have hs2 : ((piLatticeBox j₀ b).filter fun j₂ ↦ 0 < latticeBoxWeight w j₁ j₂).Nonempty :=
    ⟨b, Finset.mem_filter.mpr ⟨mem_piLatticeBox_iff.mpr ⟨hj₀'.2, le_rfl⟩, hj₁b⟩⟩
  exact Finset.inf'_congr hs2 hflt2 fun _ _ ↦ rfl

/-- Explicit filtered `inf'`-`sup'` formula for `blockMinMaxOn` when `j₀ ∈ piLatticeBox a b`
and `0 < latticeBoxWeight w a b`. -/
theorem blockMinMaxOn_eq_inf'_sup' {a b : ∀ k, α k} {w θ : (∀ k, α k) → ℝ}
    {j₀ : ∀ k, α k} (hj₀ : j₀ ∈ piLatticeBox a b) (hwpos : 0 < latticeBoxWeight w a b) :
    blockMinMaxOn a b w θ j₀ =
      @Finset.inf' _ _ _ ((piLatticeBox j₀ b).filter (fun j₂ ↦ 0 < latticeBoxWeight w a j₂))
        ⟨b, Finset.mem_filter.mpr ⟨mem_piLatticeBox_iff.mpr
          ⟨(mem_piLatticeBox_iff.mp hj₀).2, le_rfl⟩, hwpos⟩⟩
        fun j₂ ↦
          if _ : 0 < latticeBoxWeight w a j₂ then
            @Finset.sup' _ _ _
              ((piLatticeBox a j₀).filter (fun j₁ ↦ 0 < latticeBoxWeight w j₁ j₂))
              ⟨a, Finset.mem_filter.mpr ⟨mem_piLatticeBox_iff.mpr
                ⟨le_rfl, (mem_piLatticeBox_iff.mp hj₀).1⟩, ‹_›⟩⟩
              fun j₁ ↦ boxAvg w θ j₁ j₂
          else 0 := by
  classical
  have hj₀' := mem_piLatticeBox_iff.mp hj₀
  have h : a ≤ j₀ ∧ ∃ j₂ ∈ piLatticeBox j₀ b, 0 < latticeBoxWeight w a j₂ :=
    ⟨hj₀'.1, b, mem_piLatticeBox_iff.mpr ⟨hj₀'.2, le_rfl⟩, hwpos⟩
  rw [blockMinMaxOn_def, dite_eq_left h]

/-- Explicit unfiltered `inf'`-`sup'` formula for `blockMinMaxOn` under strictly positive weights
on `piLatticeBox a b`. -/
theorem blockMinMaxOn_eq_inf'_sup'_of_pos {a b : ∀ k, α k} {w θ : (∀ k, α k) → ℝ}
    (hw : ∀ j ∈ piLatticeBox a b, 0 < w j) {j₀ : ∀ k, α k} (hj₀ : j₀ ∈ piLatticeBox a b) :
    blockMinMaxOn a b w θ j₀ =
      (piLatticeBox j₀ b).inf' ⟨b, mem_piLatticeBox_iff.mpr
          ⟨(mem_piLatticeBox_iff.mp hj₀).2, le_rfl⟩⟩
        fun j₂ ↦
          (piLatticeBox a j₀).sup' ⟨a, mem_piLatticeBox_iff.mpr
              ⟨le_rfl, (mem_piLatticeBox_iff.mp hj₀).1⟩⟩
            fun j₁ ↦ boxAvg w θ j₁ j₂ := by
  classical
  have hj₀' := mem_piLatticeBox_iff.mp hj₀
  have hwpos : 0 < latticeBoxWeight w a b :=
    latticeBoxWeight_pos hw le_rfl (hj₀'.1.trans hj₀'.2) le_rfl
  rw [blockMinMaxOn_eq_inf'_sup' hj₀ hwpos]
  have hflt2 : (piLatticeBox j₀ b).filter (fun j₂ ↦ 0 < latticeBoxWeight w a j₂) =
      piLatticeBox j₀ b := Finset.filter_true_of_mem fun j₂ hj₂ ↦ by
    have hj₂' := mem_piLatticeBox_iff.mp hj₂
    exact latticeBoxWeight_pos hw le_rfl (hj₀'.1.trans hj₂'.1) hj₂'.2
  have hs2 : ((piLatticeBox j₀ b).filter fun j₂ ↦ 0 < latticeBoxWeight w a j₂).Nonempty :=
    ⟨b, Finset.mem_filter.mpr ⟨mem_piLatticeBox_iff.mpr ⟨hj₀'.2, le_rfl⟩, hwpos⟩⟩
  refine Finset.inf'_congr hs2 hflt2 fun j₂ hj₂ ↦ ?_
  have hj₂' := mem_piLatticeBox_iff.mp (Finset.mem_filter.mp hj₂).1
  have haj₂ : 0 < latticeBoxWeight w a j₂ :=
    latticeBoxWeight_pos hw le_rfl (hj₀'.1.trans hj₂'.1) hj₂'.2
  rw [dite_eq_left haj₂]
  have hflt1 : (piLatticeBox a j₀).filter (fun j₁ ↦ 0 < latticeBoxWeight w j₁ j₂) =
      piLatticeBox a j₀ := Finset.filter_true_of_mem fun j₁ hj₁ ↦ by
    have hj₁' := mem_piLatticeBox_iff.mp hj₁
    exact latticeBoxWeight_pos hw hj₁'.1 (hj₁'.2.trans hj₂'.1) hj₂'.2
  have hs1 : ((piLatticeBox a j₀).filter fun j₁ ↦ 0 < latticeBoxWeight w j₁ j₂).Nonempty :=
    ⟨a, Finset.mem_filter.mpr ⟨mem_piLatticeBox_iff.mpr ⟨le_rfl, hj₀'.1⟩, haj₂⟩⟩
  exact Finset.sup'_congr hs1 hflt1 fun _ _ ↦ rfl

/-- Monotonicity of `blockMaxMinOn` on `piLatticeBox a b` whenever `0 < latticeBoxWeight w a b`
(even with zero-weight cells). -/
theorem monotoneOn_blockMaxMinOn {a b : ∀ k, α k} {w θ : (∀ k, α k) → ℝ}
    (hwpos : 0 < latticeBoxWeight w a b) :
    MonotoneOn (blockMaxMinOn a b w θ) (piLatticeBox a b : Set (∀ k, α k)) := by
  classical
  intro j₀ hj₀ j₀' hj₀' hle
  rw [Finset.mem_coe] at hj₀ hj₀'
  rw [blockMaxMinOn_eq_sup'_inf' hj₀ hwpos, blockMaxMinOn_eq_sup'_inf' hj₀' hwpos]
  refine Finset.sup'_le _ _ fun j₁ hj₁ ↦ ?_
  have hj₁_mem := Finset.mem_filter.mp hj₁
  have hj₁' : j₁ ∈ (piLatticeBox a j₀').filter fun j₁ ↦ 0 < latticeBoxWeight w j₁ b :=
    Finset.mem_filter.mpr ⟨piLatticeBox_subset_of_le le_rfl hle hj₁_mem.1, hj₁_mem.2⟩
  refine le_trans ?_ (Finset.le_sup' _ hj₁')
  rw [dite_eq_left hj₁_mem.2, dite_eq_left hj₁_mem.2]
  refine Finset.le_inf' _ _ fun j₂ hj₂ ↦ ?_
  have hj₂_mem := Finset.mem_filter.mp hj₂
  have hj₂₀ : j₂ ∈ (piLatticeBox j₀ b).filter fun j₂ ↦ 0 < latticeBoxWeight w j₁ j₂ :=
    Finset.mem_filter.mpr ⟨piLatticeBox_subset_of_le hle le_rfl hj₂_mem.1, hj₂_mem.2⟩
  exact Finset.inf'_le (fun j₂ ↦ boxAvg w θ j₁ j₂) hj₂₀

/-- Monotonicity of `blockMinMaxOn` on `piLatticeBox a b` whenever `0 < latticeBoxWeight w a b`
(even with zero-weight cells). -/
theorem monotoneOn_blockMinMaxOn {a b : ∀ k, α k} {w θ : (∀ k, α k) → ℝ}
    (hwpos : 0 < latticeBoxWeight w a b) :
    MonotoneOn (blockMinMaxOn a b w θ) (piLatticeBox a b : Set (∀ k, α k)) := by
  classical
  intro j₀ hj₀ j₀' hj₀' hle
  rw [Finset.mem_coe] at hj₀ hj₀'
  rw [blockMinMaxOn_eq_inf'_sup' hj₀ hwpos, blockMinMaxOn_eq_inf'_sup' hj₀' hwpos]
  refine Finset.le_inf' _ _ fun j₂ hj₂ ↦ ?_
  have hj₂_mem := Finset.mem_filter.mp hj₂
  have hj₂₀ : j₂ ∈ (piLatticeBox j₀ b).filter fun j₂ ↦ 0 < latticeBoxWeight w a j₂ :=
    Finset.mem_filter.mpr ⟨piLatticeBox_subset_of_le hle le_rfl hj₂_mem.1, hj₂_mem.2⟩
  refine le_trans (Finset.inf'_le _ hj₂₀) ?_
  rw [dite_eq_left hj₂_mem.2, dite_eq_left hj₂_mem.2]
  refine Finset.sup'_le _ _ fun j₁ hj₁ ↦ ?_
  have hj₁_mem := Finset.mem_filter.mp hj₁
  have hj₁' : j₁ ∈ (piLatticeBox a j₀').filter fun j₁ ↦ 0 < latticeBoxWeight w j₁ j₂ :=
    Finset.mem_filter.mpr ⟨piLatticeBox_subset_of_le le_rfl hle hj₁_mem.1, hj₁_mem.2⟩
  exact Finset.le_sup' (fun j₁ ↦ boxAvg w θ j₁ j₂) hj₁'

/-- Monotonicity of `blockMidOn` on `piLatticeBox a b` whenever `0 < latticeBoxWeight w a b`. -/
theorem monotoneOn_blockMidOn {a b : ∀ k, α k} {w θ : (∀ k, α k) → ℝ}
    (hwpos : 0 < latticeBoxWeight w a b) :
    MonotoneOn (blockMidOn a b w θ) (piLatticeBox a b : Set (∀ k, α k)) := fun _ hj₁ _ hj₂ hle ↦
  div_le_div_of_nonneg_right
    (add_le_add (monotoneOn_blockMaxMinOn hwpos hj₁ hj₂ hle)
      (monotoneOn_blockMinMaxOn hwpos hj₁ hj₂ hle))
    (by norm_num)

/-- Under strictly positive weights on `piLatticeBox a b`, `blockMaxMinOn ≤ blockMinMaxOn`. -/
theorem blockMaxMinOn_le_blockMinMaxOn {a b : ∀ k, α k} {w θ : (∀ k, α k) → ℝ}
    (hw : ∀ j ∈ piLatticeBox a b, 0 < w j) (j₀ : ∀ k, α k) :
    blockMaxMinOn a b w θ j₀ ≤ blockMinMaxOn a b w θ j₀ := by
  by_cases hj₀ : j₀ ∈ piLatticeBox a b
  · rw [blockMaxMinOn_eq_sup'_inf'_of_pos hw hj₀, blockMinMaxOn_eq_inf'_sup'_of_pos hw hj₀]
    refine Finset.sup'_le _ _ fun j₁ hj₁ ↦ Finset.le_inf' _ _ fun j₂ hj₂ ↦ ?_
    exact le_trans (Finset.inf'_le (fun j₂ ↦ boxAvg w θ j₁ j₂) hj₂)
      (Finset.le_sup' (fun j₁ ↦ boxAvg w θ j₁ j₂) hj₁)
  · rw [blockMaxMinOn_of_not_mem w θ hj₀, blockMinMaxOn_of_not_mem w θ hj₀]

/-- Strict reversal `blockMinMaxOn < blockMaxMinOn` can occur on a $2 \times 2$ grid when some
cells have zero weight. -/
theorem exists_blockMinMaxOn_lt_blockMaxMinOn_of_zero_weight :
    ∃ (a b j₀ : Fin 2 → Fin 2) (w θ : (Fin 2 → Fin 2) → ℝ),
      (∀ j, 0 ≤ w j) ∧ 0 < latticeBoxWeight w a b ∧ j₀ ∈ piLatticeBox a b ∧
        blockMinMaxOn a b w θ j₀ < blockMaxMinOn a b w θ j₀ := by
  classical
  let a : Fin 2 → Fin 2 := 0
  let b : Fin 2 → Fin 2 := fun _ ↦ 1
  let j₀ : Fin 2 → Fin 2 := ![0, 1]
  let w : (Fin 2 → Fin 2) → ℝ := fun j ↦ if j = a ∨ j = b then 1 else 0
  let θ : (Fin 2 → Fin 2) → ℝ := fun j ↦ if j = b then 10 else 0
  have hw_nonneg : ∀ j, 0 ≤ w j := fun j ↦ by dsimp only [w]; split_ifs <;> norm_num
  have hne_ab : a ≠ b := fun h ↦ by have := congrFun h 0; revert this; decide
  have hj₀_mem : j₀ ∈ piLatticeBox a b := by
    rw [mem_piLatticeBox_iff]; refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩ <;> fin_cases k <;> decide
  have hj₀a : j₀ ≠ a := fun h ↦ by have := congrFun h 1; revert this; decide
  have hj₀b : j₀ ≠ b := fun h ↦ by have := congrFun h 0; revert this; decide
  have hw_a : w a = 1 := by simp [w]
  have hw_b : w b = 1 := by simp [w]
  have hw_j₀ : w j₀ = 0 := by simp [w, hj₀a, hj₀b]
  have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
  have hbox1 : piLatticeBox a j₀ = {a, j₀} := by
    ext j; simp only [mem_piLatticeBox_iff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨_, hj2⟩
      have h0 : j 0 = 0 := by
        rcases hfin2 (j 0) with h | h
        · exact h
        · have := hj2 0; simp [j₀, h] at this
      rcases hfin2 (j 1) with h1 | h1
      · left; ext k; rcases hfin2 k with rfl | rfl <;> simp [a, h0, h1]
      · right; ext k; rcases hfin2 k with rfl | rfl <;> simp [j₀, h0, h1]
    · rintro (rfl | rfl)
      · exact ⟨le_rfl, (mem_piLatticeBox_iff.mp hj₀_mem).1⟩
      · exact ⟨(mem_piLatticeBox_iff.mp hj₀_mem).1, le_rfl⟩
  have hbox2 : piLatticeBox j₀ b = {j₀, b} := by
    ext j; simp only [mem_piLatticeBox_iff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hj1, _⟩
      have h1 : j 1 = 1 := by
        rcases hfin2 (j 1) with h | h
        · have := hj1 1; simp [j₀, h] at this
        · exact h
      rcases hfin2 (j 0) with h0 | h0
      · left; ext k; rcases hfin2 k with rfl | rfl <;> simp [j₀, h0, h1]
      · right; ext k; rcases hfin2 k with rfl | rfl <;> simp [b, h0, h1]
    · rintro (rfl | rfl)
      · exact ⟨le_rfl, (mem_piLatticeBox_iff.mp hj₀_mem).2⟩
      · exact ⟨(mem_piLatticeBox_iff.mp hj₀_mem).2, le_rfl⟩
  have hw_aj₀ : latticeBoxWeight w a j₀ = 1 := by
    rw [latticeBoxWeight_def, hbox1, Finset.sum_pair hj₀a.symm, hw_a, hw_j₀, add_zero]
  have hw_j₀b : latticeBoxWeight w j₀ b = 1 := by
    rw [latticeBoxWeight_def, hbox2, Finset.sum_pair hj₀b, hw_j₀, hw_b, zero_add]
  have hwpos : 0 < latticeBoxWeight w a b := by
    have hle := latticeBoxWeight_mono_right (a := a) (j₁ := a) (fun j _ ↦ hw_nonneg j) le_rfl
      (mem_piLatticeBox_iff.mp hj₀_mem).2 le_rfl
    linarith
  have hmin_le : blockMinMaxOn a b w θ j₀ ≤ 0 := by
    rw [blockMinMaxOn_eq_inf'_sup' hj₀_mem hwpos]
    have hj₀_flt : j₀ ∈ (piLatticeBox j₀ b).filter fun j₂ ↦ 0 < latticeBoxWeight w a j₂ :=
      Finset.mem_filter.mpr
        ⟨mem_piLatticeBox_iff.mpr ⟨le_rfl, (mem_piLatticeBox_iff.mp hj₀_mem).2⟩, by linarith⟩
    refine le_trans (Finset.inf'_le _ hj₀_flt) ?_
    rw [dite_eq_left (by linarith)]
    refine Finset.sup'_le _ _ fun j₁ hj₁ ↦ ?_
    have hj₁_mem := Finset.mem_filter.mp hj₁
    have hj₁a : j₁ = a := by
      have hmem : j₁ ∈ ({a, j₀} : Finset (Fin 2 → Fin 2)) := hbox1 ▸ hj₁_mem.1
      rcases Finset.mem_insert.mp hmem with rfl | hj₁_eq
      · rfl
      · rw [Finset.mem_singleton] at hj₁_eq
        have h0 := hj₁_mem.2
        rw [hj₁_eq, latticeBoxWeight_self, hw_j₀] at h0
        exact absurd h0 (lt_irrefl 0)
    subst hj₁a
    have havg : boxAvg w θ a j₀ = 0 := by
      rw [boxAvg_def, hbox1, Finset.sum_pair hj₀a.symm, show θ a = 0 by simp [θ, hne_ab],
        show θ j₀ = 0 by simp [θ, hj₀b]]
      norm_num
    rw [havg]
  have hmax_ge : 10 ≤ blockMaxMinOn a b w θ j₀ := by
    rw [blockMaxMinOn_eq_sup'_inf' hj₀_mem hwpos]
    have hj₀_flt : j₀ ∈ (piLatticeBox a j₀).filter fun j₁ ↦ 0 < latticeBoxWeight w j₁ b :=
      Finset.mem_filter.mpr
        ⟨mem_piLatticeBox_iff.mpr ⟨(mem_piLatticeBox_iff.mp hj₀_mem).1, le_rfl⟩, by linarith⟩
    refine le_trans ?_ (Finset.le_sup' _ hj₀_flt)
    rw [dite_eq_left (by linarith)]
    refine Finset.le_inf' _ _ fun j₂ hj₂ ↦ ?_
    have hj₂_mem := Finset.mem_filter.mp hj₂
    have hj₂b : j₂ = b := by
      have hmem : j₂ ∈ ({j₀, b} : Finset (Fin 2 → Fin 2)) := hbox2 ▸ hj₂_mem.1
      rcases Finset.mem_insert.mp hmem with hj₂_eq | hj₂_eq
      · have h0 := hj₂_mem.2
        rw [hj₂_eq, latticeBoxWeight_self, hw_j₀] at h0
        exact absurd h0 (lt_irrefl 0)
      · exact Finset.mem_singleton.mp hj₂_eq
    subst hj₂b
    have havg : boxAvg w θ j₀ b = 10 := by
      rw [boxAvg_def, hbox2, Finset.sum_pair hj₀b, hw_j₀, hw_b, show θ b = 10 by simp [θ]]
      norm_num [latticeBoxWeight_def, hbox2, Finset.sum_pair hj₀b, hw_j₀, hw_b]
    rw [havg]
  exact ⟨a, b, j₀, w, θ, hw_nonneg, hwpos, hj₀_mem, by linarith⟩

/-- Idempotence of `blockMaxMinOn` at `j₀ ∈ piLatticeBox a b` for `θ` monotone on
`piLatticeBox a b` under nonnegative weights with `0 < w j₀`. -/
theorem blockMaxMinOn_eq_self {a b : ∀ k, α k} {w θ : (∀ k, α k) → ℝ}
    (hw : ∀ j ∈ piLatticeBox a b, 0 ≤ w j) {j₀ : ∀ k, α k} (hj₀ : j₀ ∈ piLatticeBox a b)
    (hwj₀ : 0 < w j₀)
    (hθ : MonotoneOn θ (piLatticeBox a b : Set (∀ k, α k))) :
    blockMaxMinOn a b w θ j₀ = θ j₀ := by
  classical
  have hj₀' := mem_piLatticeBox_iff.mp hj₀
  have hwpos : 0 < latticeBoxWeight w a b := by
    have hmem := hj₀
    calc 0 < w j₀ := hwj₀
      _ ≤ ∑ j ∈ piLatticeBox a b, w j :=
          Finset.single_le_sum (fun j hj ↦ hw j hj) hmem
  have hw_j₀b : 0 < latticeBoxWeight w j₀ b := by
    have hmem : j₀ ∈ piLatticeBox j₀ b := mem_piLatticeBox_iff.mpr ⟨le_rfl, hj₀'.2⟩
    calc 0 < w j₀ := hwj₀
      _ ≤ ∑ j ∈ piLatticeBox j₀ b, w j :=
          Finset.single_le_sum (fun j hj ↦ hw j (piLatticeBox_subset_of_le hj₀'.1 le_rfl hj)) hmem
  rw [blockMaxMinOn_eq_sup'_inf' hj₀ hwpos]
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ fun j₁ hj₁ ↦ ?_
    have hj₁_mem := Finset.mem_filter.mp hj₁
    have hj₁' := mem_piLatticeBox_iff.mp hj₁_mem.1
    rw [dite_eq_left hj₁_mem.2]
    have hw_j₁j₀ : 0 < latticeBoxWeight w j₁ j₀ := by
      have hmem : j₀ ∈ piLatticeBox j₁ j₀ := mem_piLatticeBox_iff.mpr ⟨hj₁'.2, le_rfl⟩
      calc 0 < w j₀ := hwj₀
        _ ≤ ∑ j ∈ piLatticeBox j₁ j₀, w j :=
            Finset.single_le_sum
              (fun j hj ↦ hw j (piLatticeBox_subset_of_le hj₁'.1 hj₀'.2 hj)) hmem
    have hj₀_flt : j₀ ∈ (piLatticeBox j₀ b).filter fun j₂ ↦ 0 < latticeBoxWeight w j₁ j₂ :=
      Finset.mem_filter.mpr ⟨mem_piLatticeBox_iff.mpr ⟨le_rfl, hj₀'.2⟩, hw_j₁j₀⟩
    refine le_trans (Finset.inf'_le _ hj₀_flt) ?_
    exact boxAvg_le_of_forall_le
      (fun j hj ↦ hw j (piLatticeBox_subset_of_le hj₁'.1 hj₀'.2 hj)) hw_j₁j₀
      fun j hj ↦ hθ (Finset.mem_coe.mpr (piLatticeBox_subset_of_le hj₁'.1 hj₀'.2 hj))
        (Finset.mem_coe.mpr hj₀) (mem_piLatticeBox_iff.mp hj).2
  · have hj₀_flt : j₀ ∈ (piLatticeBox a j₀).filter fun j₁ ↦ 0 < latticeBoxWeight w j₁ b :=
      Finset.mem_filter.mpr ⟨mem_piLatticeBox_iff.mpr ⟨hj₀'.1, le_rfl⟩, hw_j₀b⟩
    refine le_trans ?_ (Finset.le_sup' _ hj₀_flt)
    rw [dite_eq_left hw_j₀b]
    refine Finset.le_inf' _ _ fun j₂ hj₂ ↦ ?_
    have hj₂_mem := Finset.mem_filter.mp hj₂
    have hj₂' := mem_piLatticeBox_iff.mp hj₂_mem.1
    exact le_boxAvg_of_forall_le
      (fun j hj ↦ hw j (piLatticeBox_subset_of_le hj₀'.1 hj₂'.2 hj)) hj₂_mem.2
      fun j hj ↦ hθ (Finset.mem_coe.mpr hj₀)
        (Finset.mem_coe.mpr (piLatticeBox_subset_of_le hj₀'.1 hj₂'.2 hj))
        (mem_piLatticeBox_iff.mp hj).1

/-- Idempotence of `blockMinMaxOn` at `j₀ ∈ piLatticeBox a b` for `θ` monotone on
`piLatticeBox a b` under nonnegative weights with `0 < w j₀`. -/
theorem blockMinMaxOn_eq_self {a b : ∀ k, α k} {w θ : (∀ k, α k) → ℝ}
    (hw : ∀ j ∈ piLatticeBox a b, 0 ≤ w j) {j₀ : ∀ k, α k} (hj₀ : j₀ ∈ piLatticeBox a b)
    (hwj₀ : 0 < w j₀)
    (hθ : MonotoneOn θ (piLatticeBox a b : Set (∀ k, α k))) :
    blockMinMaxOn a b w θ j₀ = θ j₀ := by
  classical
  have hj₀' := mem_piLatticeBox_iff.mp hj₀
  have hwpos : 0 < latticeBoxWeight w a b := by
    calc 0 < w j₀ := hwj₀
      _ ≤ ∑ j ∈ piLatticeBox a b, w j := Finset.single_le_sum (fun j hj ↦ hw j hj) hj₀
  have hw_aj₀ : 0 < latticeBoxWeight w a j₀ := by
    have hmem : j₀ ∈ piLatticeBox a j₀ := mem_piLatticeBox_iff.mpr ⟨hj₀'.1, le_rfl⟩
    calc 0 < w j₀ := hwj₀
      _ ≤ ∑ j ∈ piLatticeBox a j₀, w j :=
          Finset.single_le_sum (fun j hj ↦ hw j (piLatticeBox_subset_of_le le_rfl hj₀'.2 hj)) hmem
  rw [blockMinMaxOn_eq_inf'_sup' hj₀ hwpos]
  refine le_antisymm ?_ ?_
  · have hj₀_flt : j₀ ∈ (piLatticeBox j₀ b).filter fun j₂ ↦ 0 < latticeBoxWeight w a j₂ :=
      Finset.mem_filter.mpr ⟨mem_piLatticeBox_iff.mpr ⟨le_rfl, hj₀'.2⟩, hw_aj₀⟩
    refine le_trans (Finset.inf'_le _ hj₀_flt) ?_
    rw [dite_eq_left hw_aj₀]
    refine Finset.sup'_le _ _ fun j₁ hj₁ ↦ ?_
    have hj₁_mem := Finset.mem_filter.mp hj₁
    have hj₁' := mem_piLatticeBox_iff.mp hj₁_mem.1
    exact boxAvg_le_of_forall_le
      (fun j hj ↦ hw j (piLatticeBox_subset_of_le hj₁'.1 hj₀'.2 hj)) hj₁_mem.2
      fun j hj ↦ hθ (Finset.mem_coe.mpr (piLatticeBox_subset_of_le hj₁'.1 hj₀'.2 hj))
        (Finset.mem_coe.mpr hj₀) (mem_piLatticeBox_iff.mp hj).2
  · refine Finset.le_inf' _ _ fun j₂ hj₂ ↦ ?_
    have hj₂_mem := Finset.mem_filter.mp hj₂
    have hj₂' := mem_piLatticeBox_iff.mp hj₂_mem.1
    rw [dite_eq_left hj₂_mem.2]
    have hw_j₀j₂ : 0 < latticeBoxWeight w j₀ j₂ := by
      have hmem : j₀ ∈ piLatticeBox j₀ j₂ := mem_piLatticeBox_iff.mpr ⟨le_rfl, hj₂'.1⟩
      calc 0 < w j₀ := hwj₀
        _ ≤ ∑ j ∈ piLatticeBox j₀ j₂, w j :=
            Finset.single_le_sum
              (fun j hj ↦ hw j (piLatticeBox_subset_of_le hj₀'.1 hj₂'.2 hj)) hmem
    have hj₀_flt : j₀ ∈ (piLatticeBox a j₀).filter fun j₁ ↦ 0 < latticeBoxWeight w j₁ j₂ :=
      Finset.mem_filter.mpr ⟨mem_piLatticeBox_iff.mpr ⟨hj₀'.1, le_rfl⟩, hw_j₀j₂⟩
    refine le_trans ?_ (Finset.le_sup' _ hj₀_flt)
    exact le_boxAvg_of_forall_le
      (fun j hj ↦ hw j (piLatticeBox_subset_of_le hj₀'.1 hj₂'.2 hj)) hw_j₀j₂
      fun j hj ↦ hθ (Finset.mem_coe.mpr hj₀)
        (Finset.mem_coe.mpr (piLatticeBox_subset_of_le hj₀'.1 hj₂'.2 hj))
        (mem_piLatticeBox_iff.mp hj).1

/-- Idempotence of `blockMidOn` at `j₀ ∈ piLatticeBox a b` for `θ` monotone on
`piLatticeBox a b` under nonnegative weights with `0 < w j₀`. -/
theorem blockMidOn_eq_self {a b : ∀ k, α k} {w θ : (∀ k, α k) → ℝ}
    (hw : ∀ j ∈ piLatticeBox a b, 0 ≤ w j) {j₀ : ∀ k, α k} (hj₀ : j₀ ∈ piLatticeBox a b)
    (hwj₀ : 0 < w j₀)
    (hθ : MonotoneOn θ (piLatticeBox a b : Set (∀ k, α k))) :
    blockMidOn a b w θ j₀ = θ j₀ := by
  rw [blockMidOn_apply, blockMaxMinOn_eq_self hw hj₀ hwj₀ hθ,
    blockMinMaxOn_eq_self hw hj₀ hwj₀ hθ]
  ring

private lemma finset_sup'_add_const {β : Type*} (s : Finset β) (hs : s.Nonempty)
    (f : β → ℝ) (c : ℝ) : s.sup' hs (fun x ↦ f x + c) = s.sup' hs f + c := by
  obtain ⟨x₀, hx₀, hmax⟩ := Finset.exists_mem_eq_sup' hs f
  refine le_antisymm (Finset.sup'_le hs _ fun x hx ↦ add_le_add (Finset.le_sup' f hx) le_rfl) ?_
  rw [hmax]
  exact Finset.le_sup' (fun x ↦ f x + c) hx₀

private lemma finset_inf'_add_const {β : Type*} (s : Finset β) (hs : s.Nonempty)
    (f : β → ℝ) (c : ℝ) : s.inf' hs (fun x ↦ f x + c) = s.inf' hs f + c := by
  refine le_antisymm (sub_le_iff_le_add.mp (Finset.le_inf' hs f fun x hx ↦
    sub_le_iff_le_add.mpr (Finset.inf'_le (fun y ↦ f y + c) hx)))
    (Finset.le_inf' hs _ fun x hx ↦ add_le_add (Finset.inf'_le f hx) le_rfl)

private lemma finset_sup'_const_mul {β : Type*} (s : Finset β) (hs : s.Nonempty)
    (f : β → ℝ) {c : ℝ} (hc : 0 ≤ c) : s.sup' hs (fun x ↦ c * f x) = c * s.sup' hs f := by
  obtain ⟨x₀, hx₀, hmax⟩ := Finset.exists_mem_eq_sup' hs f
  refine le_antisymm (Finset.sup'_le hs _ fun x hx ↦
    mul_le_mul_of_nonneg_left (Finset.le_sup' f hx) hc) ?_
  rw [hmax]
  exact Finset.le_sup' (fun x ↦ c * f x) hx₀

private lemma finset_inf'_const_mul {β : Type*} (s : Finset β) (hs : s.Nonempty)
    (f : β → ℝ) {c : ℝ} (hc : 0 ≤ c) : s.inf' hs (fun x ↦ c * f x) = c * s.inf' hs f := by
  obtain ⟨x₀, hx₀, hmin⟩ := Finset.exists_mem_eq_inf' hs f
  refine le_antisymm ?_ (Finset.le_inf' hs _ fun x hx ↦
    mul_le_mul_of_nonneg_left (Finset.inf'_le f hx) hc)
  rw [hmin]
  exact Finset.inf'_le (fun x ↦ c * f x) hx₀

/-- Constant-shift equivariance of `blockMaxMinOn` at `j₀ ∈ piLatticeBox a b` when
`0 < latticeBoxWeight w a b`. -/
theorem blockMaxMinOn_add_const {a b : ∀ k, α k} {w : (∀ k, α k) → ℝ} (θ : (∀ k, α k) → ℝ)
    {j₀ : ∀ k, α k} (hj₀ : j₀ ∈ piLatticeBox a b) (hwpos : 0 < latticeBoxWeight w a b)
    (c : ℝ) :
    blockMaxMinOn a b w (fun j ↦ θ j + c) j₀ = blockMaxMinOn a b w θ j₀ + c := by
  classical
  have hj₀' := mem_piLatticeBox_iff.mp hj₀
  have hs1 : ((piLatticeBox a j₀).filter fun j₁ ↦ 0 < latticeBoxWeight w j₁ b).Nonempty :=
    ⟨a, Finset.mem_filter.mpr ⟨mem_piLatticeBox_iff.mpr ⟨le_rfl, hj₀'.1⟩, hwpos⟩⟩
  rw [blockMaxMinOn_eq_sup'_inf' hj₀ hwpos, blockMaxMinOn_eq_sup'_inf' hj₀ hwpos]
  refine (Finset.sup'_congr hs1 rfl fun j₁ hj₁ ↦ ?_).trans
    (finset_sup'_add_const _ hs1 _ c)
  have hw₁ := (Finset.mem_filter.mp hj₁).2
  have hs2 : ((piLatticeBox j₀ b).filter fun j₂ ↦ 0 < latticeBoxWeight w j₁ j₂).Nonempty :=
    ⟨b, Finset.mem_filter.mpr ⟨mem_piLatticeBox_iff.mpr ⟨hj₀'.2, le_rfl⟩, hw₁⟩⟩
  rw [dite_eq_left hw₁, dite_eq_left hw₁]
  exact (Finset.inf'_congr hs2 rfl fun j₂ hj₂ ↦
    boxAvg_add_const θ (Finset.mem_filter.mp hj₂).2.ne' c).trans
    (finset_inf'_add_const _ hs2 _ c)

/-- Constant-shift equivariance of `blockMinMaxOn` at `j₀ ∈ piLatticeBox a b` when
`0 < latticeBoxWeight w a b`. -/
theorem blockMinMaxOn_add_const {a b : ∀ k, α k} {w : (∀ k, α k) → ℝ} (θ : (∀ k, α k) → ℝ)
    {j₀ : ∀ k, α k} (hj₀ : j₀ ∈ piLatticeBox a b) (hwpos : 0 < latticeBoxWeight w a b)
    (c : ℝ) :
    blockMinMaxOn a b w (fun j ↦ θ j + c) j₀ = blockMinMaxOn a b w θ j₀ + c := by
  classical
  have hj₀' := mem_piLatticeBox_iff.mp hj₀
  have hs2 : ((piLatticeBox j₀ b).filter fun j₂ ↦ 0 < latticeBoxWeight w a j₂).Nonempty :=
    ⟨b, Finset.mem_filter.mpr ⟨mem_piLatticeBox_iff.mpr ⟨hj₀'.2, le_rfl⟩, hwpos⟩⟩
  rw [blockMinMaxOn_eq_inf'_sup' hj₀ hwpos, blockMinMaxOn_eq_inf'_sup' hj₀ hwpos]
  refine (Finset.inf'_congr hs2 rfl fun j₂ hj₂ ↦ ?_).trans
    (finset_inf'_add_const _ hs2 _ c)
  have hw₂ := (Finset.mem_filter.mp hj₂).2
  have hs1 : ((piLatticeBox a j₀).filter fun j₁ ↦ 0 < latticeBoxWeight w j₁ j₂).Nonempty :=
    ⟨a, Finset.mem_filter.mpr ⟨mem_piLatticeBox_iff.mpr ⟨le_rfl, hj₀'.1⟩, hw₂⟩⟩
  rw [dite_eq_left hw₂, dite_eq_left hw₂]
  exact (Finset.sup'_congr hs1 rfl fun j₁ hj₁ ↦
    boxAvg_add_const θ (Finset.mem_filter.mp hj₁).2.ne' c).trans
    (finset_sup'_add_const _ hs1 _ c)

/-- Constant-shift equivariance of `blockMidOn` at `j₀ ∈ piLatticeBox a b` when
`0 < latticeBoxWeight w a b`. -/
theorem blockMidOn_add_const {a b : ∀ k, α k} {w : (∀ k, α k) → ℝ} (θ : (∀ k, α k) → ℝ)
    {j₀ : ∀ k, α k} (hj₀ : j₀ ∈ piLatticeBox a b) (hwpos : 0 < latticeBoxWeight w a b)
    (c : ℝ) :
    blockMidOn a b w (fun j ↦ θ j + c) j₀ = blockMidOn a b w θ j₀ + c := by
  rw [blockMidOn_apply, blockMaxMinOn_add_const θ hj₀ hwpos c,
    blockMinMaxOn_add_const θ hj₀ hwpos c, blockMidOn_apply]
  ring

/-- Nonnegative scaling homogeneity of `blockMaxMinOn`. -/
theorem blockMaxMinOn_const_mul (a b : ∀ k, α k) (w θ : (∀ k, α k) → ℝ) (j₀ : ∀ k, α k)
    {c : ℝ} (hc : 0 ≤ c) :
    blockMaxMinOn a b w (fun j ↦ c * θ j) j₀ = c * blockMaxMinOn a b w θ j₀ := by
  classical
  rw [blockMaxMinOn_def, blockMaxMinOn_def]
  split_ifs with h
  · obtain ⟨j₁₀, hj₁₀_mem, hj₁₀_pos⟩ := h.2
    have hs1 : ((piLatticeBox a j₀).filter fun j₁ ↦ 0 < latticeBoxWeight w j₁ b).Nonempty :=
      ⟨j₁₀, Finset.mem_filter.mpr ⟨hj₁₀_mem, hj₁₀_pos⟩⟩
    refine (Finset.sup'_congr hs1 rfl fun j₁ hj₁ ↦ ?_).trans
      (finset_sup'_const_mul _ hs1 _ hc)
    have hw₁ := (Finset.mem_filter.mp hj₁).2
    have hs2 : ((piLatticeBox j₀ b).filter fun j₂ ↦ 0 < latticeBoxWeight w j₁ j₂).Nonempty :=
      ⟨b, Finset.mem_filter.mpr ⟨mem_piLatticeBox_iff.mpr ⟨h.1, le_rfl⟩, hw₁⟩⟩
    rw [dite_eq_left hw₁, dite_eq_left hw₁]
    exact (Finset.inf'_congr hs2 rfl fun j₂ _ ↦ boxAvg_const_mul w θ j₁ j₂ c).trans
      (finset_inf'_const_mul _ hs2 _ hc)
  · simp only [mul_zero]

/-- Nonnegative scaling homogeneity of `blockMinMaxOn`. -/
theorem blockMinMaxOn_const_mul (a b : ∀ k, α k) (w θ : (∀ k, α k) → ℝ) (j₀ : ∀ k, α k)
    {c : ℝ} (hc : 0 ≤ c) :
    blockMinMaxOn a b w (fun j ↦ c * θ j) j₀ = c * blockMinMaxOn a b w θ j₀ := by
  classical
  rw [blockMinMaxOn_def, blockMinMaxOn_def]
  split_ifs with h
  · obtain ⟨j₂₀, hj₂₀_mem, hj₂₀_pos⟩ := h.2
    have hs2 : ((piLatticeBox j₀ b).filter fun j₂ ↦ 0 < latticeBoxWeight w a j₂).Nonempty :=
      ⟨j₂₀, Finset.mem_filter.mpr ⟨hj₂₀_mem, hj₂₀_pos⟩⟩
    refine (Finset.inf'_congr hs2 rfl fun j₂ hj₂ ↦ ?_).trans
      (finset_inf'_const_mul _ hs2 _ hc)
    have hw₂ := (Finset.mem_filter.mp hj₂).2
    have hs1 : ((piLatticeBox a j₀).filter fun j₁ ↦ 0 < latticeBoxWeight w j₁ j₂).Nonempty :=
      ⟨a, Finset.mem_filter.mpr ⟨mem_piLatticeBox_iff.mpr ⟨le_rfl, h.1⟩, hw₂⟩⟩
    rw [dite_eq_left hw₂, dite_eq_left hw₂]
    exact (Finset.sup'_congr hs1 rfl fun j₁ _ ↦ boxAvg_const_mul w θ j₁ j₂ c).trans
      (finset_sup'_const_mul _ hs1 _ hc)
  · simp only [mul_zero]

/-- Nonnegative scaling homogeneity of `blockMidOn`. -/
theorem blockMidOn_const_mul (a b : ∀ k, α k) (w θ : (∀ k, α k) → ℝ) (j₀ : ∀ k, α k)
    {c : ℝ} (hc : 0 ≤ c) :
    blockMidOn a b w (fun j ↦ c * θ j) j₀ = c * blockMidOn a b w θ j₀ := by
  rw [blockMidOn_apply, blockMaxMinOn_const_mul a b w θ j₀ hc,
    blockMinMaxOn_const_mul a b w θ j₀ hc, blockMidOn_apply]
  ring

/-- Pointwise monotonicity of `blockMaxMinOn` in the response `θ` under nonnegative weights on
`piLatticeBox a b`. -/
theorem blockMaxMinOn_mono {a b : ∀ k, α k} {w θ₁ θ₂ : (∀ k, α k) → ℝ}
    (hw : ∀ j ∈ piLatticeBox a b, 0 ≤ w j)
    (hθ : ∀ j ∈ piLatticeBox a b, θ₁ j ≤ θ₂ j) (j₀ : ∀ k, α k) :
    blockMaxMinOn a b w θ₁ j₀ ≤ blockMaxMinOn a b w θ₂ j₀ := by
  by_cases hj₀ : j₀ ∈ piLatticeBox a b
  · have hj₀' := mem_piLatticeBox_iff.mp hj₀
    classical
    rw [blockMaxMinOn_def, blockMaxMinOn_def]
    split_ifs with h
    · refine Finset.sup'_le _ _ fun j₁ hj₁ ↦ ?_
      refine le_trans ?_ (Finset.le_sup' _ hj₁)
      have hj₁_mem := Finset.mem_filter.mp hj₁
      have hj₁' := mem_piLatticeBox_iff.mp hj₁_mem.1
      rw [dite_eq_left hj₁_mem.2, dite_eq_left hj₁_mem.2]
      refine Finset.le_inf' _ _ fun j₂ hj₂ ↦ ?_
      refine le_trans (Finset.inf'_le _ hj₂) ?_
      have hj₂' := mem_piLatticeBox_iff.mp (Finset.mem_filter.mp hj₂).1
      exact boxAvg_mono (fun j hj ↦ hw j (piLatticeBox_subset_of_le hj₁'.1 hj₂'.2 hj))
        fun j hj ↦ hθ j (piLatticeBox_subset_of_le hj₁'.1 hj₂'.2 hj)
    · exact le_rfl
  · rw [blockMaxMinOn_of_not_mem w θ₁ hj₀, blockMaxMinOn_of_not_mem w θ₂ hj₀]

/-- Pointwise monotonicity of `blockMinMaxOn` in the response `θ` under nonnegative weights on
`piLatticeBox a b`. -/
theorem blockMinMaxOn_mono {a b : ∀ k, α k} {w θ₁ θ₂ : (∀ k, α k) → ℝ}
    (hw : ∀ j ∈ piLatticeBox a b, 0 ≤ w j)
    (hθ : ∀ j ∈ piLatticeBox a b, θ₁ j ≤ θ₂ j) (j₀ : ∀ k, α k) :
    blockMinMaxOn a b w θ₁ j₀ ≤ blockMinMaxOn a b w θ₂ j₀ := by
  by_cases hj₀ : j₀ ∈ piLatticeBox a b
  · have hj₀' := mem_piLatticeBox_iff.mp hj₀
    classical
    rw [blockMinMaxOn_def, blockMinMaxOn_def]
    split_ifs with h
    · refine Finset.le_inf' _ _ fun j₂ hj₂ ↦ ?_
      refine le_trans (Finset.inf'_le _ hj₂) ?_
      have hj₂_mem := Finset.mem_filter.mp hj₂
      have hj₂' := mem_piLatticeBox_iff.mp hj₂_mem.1
      rw [dite_eq_left hj₂_mem.2, dite_eq_left hj₂_mem.2]
      refine Finset.sup'_le _ _ fun j₁ hj₁ ↦ ?_
      refine le_trans ?_ (Finset.le_sup' _ hj₁)
      have hj₁' := mem_piLatticeBox_iff.mp (Finset.mem_filter.mp hj₁).1
      exact boxAvg_mono (fun j hj ↦ hw j (piLatticeBox_subset_of_le hj₁'.1 hj₂'.2 hj))
        fun j hj ↦ hθ j (piLatticeBox_subset_of_le hj₁'.1 hj₂'.2 hj)
    · exact le_rfl
  · rw [blockMinMaxOn_of_not_mem w θ₁ hj₀, blockMinMaxOn_of_not_mem w θ₂ hj₀]

/-- Pointwise monotonicity of `blockMidOn` in the response `θ` under nonnegative weights on
`piLatticeBox a b`. -/
theorem blockMidOn_mono {a b : ∀ k, α k} {w θ₁ θ₂ : (∀ k, α k) → ℝ}
    (hw : ∀ j ∈ piLatticeBox a b, 0 ≤ w j)
    (hθ : ∀ j ∈ piLatticeBox a b, θ₁ j ≤ θ₂ j) (j₀ : ∀ k, α k) :
    blockMidOn a b w θ₁ j₀ ≤ blockMidOn a b w θ₂ j₀ := by
  rw [blockMidOn_apply, blockMidOn_apply]
  exact div_le_div_of_nonneg_right
    (add_le_add (blockMaxMinOn_mono hw hθ j₀) (blockMinMaxOn_mono hw hθ j₀)) (by norm_num)

end BlockImmersion

/-! ### Piecewise-constant grid sieve space and 1D isotonic-LSE equivalence -/

section SieveAnd1D
section GridSieve
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Piecewise-constant grid function taking value `θ j` on each cell `unitGridCell J j`. -/
noncomputable def gridStepFn (J : ι → ℕ) (θ : (ι → ℤ) → ℝ) (x : ι → ℝ) : ℝ :=
  ∑ j ∈ gridLatticeBox J, θ j * Set.indicator (unitGridCell J j) (fun _ ↦ 1) x

/-- Definitional expansion of `gridStepFn`. -/
theorem gridStepFn_def (J : ι → ℕ) (θ : (ι → ℤ) → ℝ) :
    gridStepFn J θ =
      fun x ↦ ∑ j ∈ gridLatticeBox J, θ j * Set.indicator (unitGridCell J j) (fun _ ↦ 1) x := by
  rfl

/-- Pointwise evaluation of `gridStepFn`. -/
theorem gridStepFn_apply (J : ι → ℕ) (θ : (ι → ℤ) → ℝ) (x : ι → ℝ) :
    gridStepFn J θ x =
      ∑ j ∈ gridLatticeBox J, θ j * Set.indicator (unitGridCell J j) (fun _ ↦ 1) x := by
  rfl

@[simp, grind =] theorem gridStepFn_zero (J : ι → ℕ) (x : ι → ℝ) : gridStepFn J 0 x = 0 := by
  simp only [gridStepFn_apply, Pi.zero_apply, zero_mul, Finset.sum_const_zero]

@[simp, grind =] theorem gridStepFn_eq_of_mem_unitCubePi {J : ι → ℕ} (hJ : ∀ k, 0 < J k)
    (θ : (ι → ℤ) → ℝ) {x : ι → ℝ} (hx : x ∈ unitCubePi ι) :
    gridStepFn J θ x = θ (unitGridIndex J x) := by
  rw [gridStepFn_apply]
  have hmem := unitGridIndex_mem_gridLatticeBox hJ hx
  rw [Finset.sum_eq_single (unitGridIndex J x)]
  · rw [Set.indicator_of_mem ((mem_unitGridCell_iff_unitGridIndex_eq hJ hx hmem).mpr rfl),
      mul_one]
  · intro j hj hne
    have hnot : x ∉ unitGridCell J j := by
      rw [mem_unitGridCell_iff_unitGridIndex_eq hJ hx hj]; exact hne.symm
    rw [Set.indicator_of_notMem hnot, mul_zero]
  · intro hnot; exact absurd hmem hnot

@[simp, grind =] theorem gridStepFn_eq_zero_of_notMem_unitCubePi {J : ι → ℕ}
    (hJ : ∀ k, 0 < J k) (θ : (ι → ℤ) → ℝ) {x : ι → ℝ} (hx : x ∉ unitCubePi ι) :
    gridStepFn J θ x = 0 := by
  rw [gridStepFn_apply]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  have hnot : x ∉ unitGridCell J j := fun h ↦ hx (unitGridCell_subset_unitCubePi hJ hj h)
  rw [Set.indicator_of_notMem hnot, mul_zero]

/-- Measurability of `gridStepFn J θ`. -/
theorem measurable_gridStepFn (J : ι → ℕ) (θ : (ι → ℤ) → ℝ) : Measurable (gridStepFn J θ) := by
  rw [gridStepFn_def]
  exact Finset.measurable_sum _ fun j _ ↦ Measurable.const_mul
    (measurable_const.indicator (measurableSet_unitGridCell J j)) _

/-- Monotonicity of `gridStepFn J θ` on `unitCubePi ι` when `θ` is monotone on `gridLatticeBox J`
and `∀ k, 0 < J k`. -/
theorem monotoneOn_gridStepFn {J : ι → ℕ} (hJ : ∀ k, 0 < J k) {θ : (ι → ℤ) → ℝ}
    (hθ : MonotoneOn θ (gridLatticeBox J : Set (ι → ℤ))) :
    MonotoneOn (gridStepFn J θ) (unitCubePi ι) := by
  intro x hx y hy hxy
  rw [gridStepFn_eq_of_mem_unitCubePi hJ θ hx, gridStepFn_eq_of_mem_unitCubePi hJ θ hy]
  exact hθ (Finset.mem_coe.mpr (unitGridIndex_mem_gridLatticeBox hJ hx))
    (Finset.mem_coe.mpr (unitGridIndex_mem_gridLatticeBox hJ hy)) (unitGridIndex_mono J hxy)

/-- Equivalence `piLatticeBox (fun _ ↦ 1) (fun k ↦ (J k : ℤ)) = gridLatticeBox J`. -/
theorem piLatticeBox_one_eq_gridLatticeBox (J : ι → ℕ) :
    piLatticeBox (fun _ ↦ (1 : ℤ)) (fun k ↦ (J k : ℤ)) = gridLatticeBox J := by
  ext j; simp only [mem_piLatticeBox_iff, mem_gridLatticeBox_iff, Pi.le_def]
  exact forall_and.symm

/-- Piecewise-constant grid $\max$--$\min$ immersion on `ι → ℝ`. -/
noncomputable def gridBlockMaxMinFn (J : ι → ℕ) (w θ : (ι → ℤ) → ℝ) : (ι → ℝ) → ℝ :=
  gridStepFn J (blockMaxMinOn (fun _ ↦ 1) (fun k ↦ (J k : ℤ)) w θ)

/-- Definitional expansion of `gridBlockMaxMinFn`. -/
theorem gridBlockMaxMinFn_def (J : ι → ℕ) (w θ : (ι → ℤ) → ℝ) :
    gridBlockMaxMinFn J w θ =
      gridStepFn J (blockMaxMinOn (fun _ ↦ 1) (fun k ↦ (J k : ℤ)) w θ) := by rfl

@[simp, grind =] theorem gridBlockMaxMinFn_apply (J : ι → ℕ) (w θ : (ι → ℤ) → ℝ)
    (x : ι → ℝ) :
    gridBlockMaxMinFn J w θ x =
      gridStepFn J (blockMaxMinOn (fun _ ↦ 1) (fun k ↦ (J k : ℤ)) w θ) x := by rfl

/-- Piecewise-constant grid $\min$--$\max$ immersion on `ι → ℝ`. -/
noncomputable def gridBlockMinMaxFn (J : ι → ℕ) (w θ : (ι → ℤ) → ℝ) : (ι → ℝ) → ℝ :=
  gridStepFn J (blockMinMaxOn (fun _ ↦ 1) (fun k ↦ (J k : ℤ)) w θ)

/-- Definitional expansion of `gridBlockMinMaxFn`. -/
theorem gridBlockMinMaxFn_def (J : ι → ℕ) (w θ : (ι → ℤ) → ℝ) :
    gridBlockMinMaxFn J w θ =
      gridStepFn J (blockMinMaxOn (fun _ ↦ 1) (fun k ↦ (J k : ℤ)) w θ) := by rfl

@[simp, grind =] theorem gridBlockMinMaxFn_apply (J : ι → ℕ) (w θ : (ι → ℤ) → ℝ)
    (x : ι → ℝ) :
    gridBlockMinMaxFn J w θ x =
      gridStepFn J (blockMinMaxOn (fun _ ↦ 1) (fun k ↦ (J k : ℤ)) w θ) x := by rfl

/-- Piecewise-constant grid midpoint immersion on `ι → ℝ`. -/
noncomputable def gridBlockMidFn (J : ι → ℕ) (w θ : (ι → ℤ) → ℝ) : (ι → ℝ) → ℝ :=
  gridStepFn J (blockMidOn (fun _ ↦ 1) (fun k ↦ (J k : ℤ)) w θ)

/-- Definitional expansion of `gridBlockMidFn`. -/
theorem gridBlockMidFn_def (J : ι → ℕ) (w θ : (ι → ℤ) → ℝ) :
    gridBlockMidFn J w θ =
      gridStepFn J (blockMidOn (fun _ ↦ 1) (fun k ↦ (J k : ℤ)) w θ) := by rfl

@[simp, grind =] theorem gridBlockMidFn_apply (J : ι → ℕ) (w θ : (ι → ℤ) → ℝ)
    (x : ι → ℝ) :
    gridBlockMidFn J w θ x =
      gridStepFn J (blockMidOn (fun _ ↦ 1) (fun k ↦ (J k : ℤ)) w θ) x := by rfl

/-- Measurability of `gridBlockMaxMinFn J w θ`. -/
theorem measurable_gridBlockMaxMinFn (J : ι → ℕ) (w θ : (ι → ℤ) → ℝ) :
    Measurable (gridBlockMaxMinFn J w θ) := measurable_gridStepFn J _

/-- Measurability of `gridBlockMinMaxFn J w θ`. -/
theorem measurable_gridBlockMinMaxFn (J : ι → ℕ) (w θ : (ι → ℤ) → ℝ) :
    Measurable (gridBlockMinMaxFn J w θ) := measurable_gridStepFn J _

/-- Measurability of `gridBlockMidFn J w θ`. -/
theorem measurable_gridBlockMidFn (J : ι → ℕ) (w θ : (ι → ℤ) → ℝ) :
    Measurable (gridBlockMidFn J w θ) := measurable_gridStepFn J _

/-- Monotonicity of `gridBlockMaxMinFn J w θ` on `unitCubePi ι`. -/
theorem monotoneOn_gridBlockMaxMinFn {J : ι → ℕ} (hJ : ∀ k, 0 < J k)
    {w : (ι → ℤ) → ℝ} (hwpos : 0 < ∑ j ∈ gridLatticeBox J, w j) (θ : (ι → ℤ) → ℝ) :
    MonotoneOn (gridBlockMaxMinFn J w θ) (unitCubePi ι) := by
  rw [gridBlockMaxMinFn_def]
  refine monotoneOn_gridStepFn hJ ?_
  rw [← piLatticeBox_one_eq_gridLatticeBox]
  exact monotoneOn_blockMaxMinOn (by simpa only [latticeBoxWeight_def,
    piLatticeBox_one_eq_gridLatticeBox] using hwpos)

/-- Monotonicity of `gridBlockMinMaxFn J w θ` on `unitCubePi ι`. -/
theorem monotoneOn_gridBlockMinMaxFn {J : ι → ℕ} (hJ : ∀ k, 0 < J k)
    {w : (ι → ℤ) → ℝ} (hwpos : 0 < ∑ j ∈ gridLatticeBox J, w j) (θ : (ι → ℤ) → ℝ) :
    MonotoneOn (gridBlockMinMaxFn J w θ) (unitCubePi ι) := by
  rw [gridBlockMinMaxFn_def]
  refine monotoneOn_gridStepFn hJ ?_
  rw [← piLatticeBox_one_eq_gridLatticeBox]
  exact monotoneOn_blockMinMaxOn (by simpa only [latticeBoxWeight_def,
    piLatticeBox_one_eq_gridLatticeBox] using hwpos)

/-- Monotonicity of `gridBlockMidFn J w θ` on `unitCubePi ι`. -/
theorem monotoneOn_gridBlockMidFn {J : ι → ℕ} (hJ : ∀ k, 0 < J k)
    {w : (ι → ℤ) → ℝ} (hwpos : 0 < ∑ j ∈ gridLatticeBox J, w j) (θ : (ι → ℤ) → ℝ) :
    MonotoneOn (gridBlockMidFn J w θ) (unitCubePi ι) := by
  rw [gridBlockMidFn_def]
  refine monotoneOn_gridStepFn hJ ?_
  rw [← piLatticeBox_one_eq_gridLatticeBox]
  exact monotoneOn_blockMidOn (by simpa only [latticeBoxWeight_def,
    piLatticeBox_one_eq_gridLatticeBox] using hwpos)

/-- Ordering `gridBlockMaxMinFn J w θ x ≤ gridBlockMinMaxFn J w θ x` under strictly positive
weights on `gridLatticeBox J`. -/
theorem gridBlockMaxMinFn_le_gridBlockMinMaxFn {J : ι → ℕ} (hJ : ∀ k, 0 < J k)
    {w : (ι → ℤ) → ℝ} (hw : ∀ j ∈ gridLatticeBox J, 0 < w j) (θ : (ι → ℤ) → ℝ)
    (x : ι → ℝ) : gridBlockMaxMinFn J w θ x ≤ gridBlockMinMaxFn J w θ x := by
  by_cases hx : x ∈ unitCubePi ι
  · simp only [gridBlockMaxMinFn_apply, gridBlockMinMaxFn_apply,
      gridStepFn_eq_of_mem_unitCubePi hJ _ hx]
    exact blockMaxMinOn_le_blockMinMaxOn
      (by simpa only [piLatticeBox_one_eq_gridLatticeBox] using hw) _
  · simp only [gridBlockMaxMinFn_apply, gridBlockMinMaxFn_apply,
      gridStepFn_eq_zero_of_notMem_unitCubePi hJ _ hx, le_rfl]

/-- Identity `gridBlockMidFn J w θ x = (gridBlockMaxMinFn J w θ x + gridBlockMinMaxFn J w θ x) / 2`
when `∀ k, 0 < J k`. -/
theorem gridBlockMidFn_eq_mid {J : ι → ℕ} (hJ : ∀ k, 0 < J k) (w θ : (ι → ℤ) → ℝ)
    (x : ι → ℝ) :
    gridBlockMidFn J w θ x = (gridBlockMaxMinFn J w θ x + gridBlockMinMaxFn J w θ x) / 2 := by
  by_cases hx : x ∈ unitCubePi ι
  · simp only [gridBlockMidFn_apply, gridBlockMaxMinFn_apply, gridBlockMinMaxFn_apply,
      gridStepFn_eq_of_mem_unitCubePi hJ _ hx, blockMidOn_apply]
  · simp only [gridBlockMidFn_apply, gridBlockMaxMinFn_apply, gridBlockMinMaxFn_apply,
      gridStepFn_eq_zero_of_notMem_unitCubePi hJ _ hx]
    norm_num

end GridSieve

section Equivalence1D

private lemma piLatticeBox_unique_eq_map {ι β : Type*} [Unique ι] [LinearOrder β]
    [LocallyFiniteOrder β] (a b : β) :
    piLatticeBox (fun _ : ι ↦ a) (fun _ : ι ↦ b) =
      (Finset.Icc a b).map ⟨fun x _ ↦ x, fun _ _ h ↦ congrFun h default⟩ := by
  ext f
  simp only [mem_piLatticeBox_iff, Finset.mem_map, Finset.mem_Icc]
  constructor
  · rintro ⟨ha, hb⟩
    refine ⟨f default, ⟨ha default, hb default⟩, funext fun k ↦ ?_⟩
    rw [Unique.eq_default k]; rfl
  · rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩
    exact ⟨fun _ ↦ hx1, fun _ ↦ hx2⟩

private lemma boxAvg_unique_eq {ι β : Type*} [Unique ι] [LinearOrder β] [LocallyFiniteOrder β]
    (w θ : β → ℝ) (a b : β) :
    boxAvg (fun u : ι → β ↦ w (u default)) (fun u : ι → β ↦ θ (u default))
      (fun _ ↦ a) (fun _ ↦ b) = weightedMean w θ (Finset.Icc a b) := by
  rw [boxAvg_def, weightedMean_def, latticeBoxWeight_def, piLatticeBox_unique_eq_map,
    Finset.sum_map, Finset.sum_map]
  rfl

private lemma finset_sup'_map_unique {γ δ : Type*} (s : Finset γ) (hs : s.Nonempty)
    (e : γ ↪ δ) (f : δ → ℝ) :
    (s.map e).sup' (hs.map) f = s.sup' hs (fun x ↦ f (e x)) := by
  refine le_antisymm (Finset.sup'_le _ _ fun y hy ↦ ?_) (Finset.sup'_le _ _ fun x hx ↦ ?_)
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
    exact Finset.le_sup' (fun x ↦ f (e x)) hx
  · exact Finset.le_sup' f (Finset.mem_map_of_mem e hx)

private lemma finset_inf'_map_unique {γ δ : Type*} (s : Finset γ) (hs : s.Nonempty)
    (e : γ ↪ δ) (f : δ → ℝ) :
    (s.map e).inf' (hs.map) f = s.inf' hs (fun x ↦ f (e x)) := by
  refine le_antisymm (Finset.le_inf' _ _ fun x hx ↦ ?_) (Finset.le_inf' _ _ fun y hy ↦ ?_)
  · exact Finset.inf'_le f (Finset.mem_map_of_mem e hx)
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
    exact Finset.inf'_le (fun x ↦ f (e x)) hx

/-- General 1D reduction on `[Unique ι]`: `blockMaxMinOn` over `[a, b]` reduces to `sup'`-`inf'`
over `Finset.Icc` intervals when `w > 0` on `Finset.Icc a b`. -/
theorem blockMaxMinOn_unique_eq_sup'_inf' {ι β : Type*} [Unique ι] [LinearOrder β]
    [LocallyFiniteOrder β] {w θ : β → ℝ} {a b j₀ : β} (hw : ∀ j ∈ Finset.Icc a b, 0 < w j)
    (hj₀ : j₀ ∈ Finset.Icc a b) :
    blockMaxMinOn (fun _ : ι ↦ a) (fun _ ↦ b) (fun u ↦ w (u default))
      (fun u ↦ θ (u default)) (fun _ ↦ j₀) =
      (Finset.Icc a j₀).sup' ⟨j₀, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj₀).1, le_rfl⟩⟩
        fun j₁ ↦
          (Finset.Icc j₀ b).inf' ⟨j₀, Finset.mem_Icc.mpr ⟨le_rfl, (Finset.mem_Icc.mp hj₀).2⟩⟩
            fun j₂ ↦ weightedMean w θ (Finset.Icc j₁ j₂) := by
  have hw' : ∀ u ∈ piLatticeBox (fun _ : ι ↦ a) (fun _ ↦ b), 0 < w (u default) := fun u hu ↦ by
    rw [piLatticeBox_unique_eq_map, Finset.mem_map] at hu
    obtain ⟨x, hx, rfl⟩ := hu
    exact hw x hx
  have hj₀_mem := Finset.mem_Icc.mp hj₀
  have hj₀' : (fun _ : ι ↦ j₀) ∈ piLatticeBox (fun _ : ι ↦ a) (fun _ ↦ b) :=
    mem_piLatticeBox_iff.mpr ⟨fun _ ↦ hj₀_mem.1, fun _ ↦ hj₀_mem.2⟩
  rw [blockMaxMinOn_eq_sup'_inf'_of_pos hw' hj₀']
  let e : β ↪ (ι → β) := ⟨fun x _ ↦ x, fun _ _ h ↦ congrFun h default⟩
  have hL : piLatticeBox (fun _ : ι ↦ a) (fun _ ↦ j₀) = (Finset.Icc a j₀).map e :=
    piLatticeBox_unique_eq_map a j₀
  have hR : piLatticeBox (fun _ : ι ↦ j₀) (fun _ ↦ b) = (Finset.Icc j₀ b).map e :=
    piLatticeBox_unique_eq_map j₀ b
  have hsL : (piLatticeBox (fun _ : ι ↦ a) (fun _ ↦ j₀)).Nonempty :=
    ⟨fun _ ↦ j₀, mem_piLatticeBox_iff.mpr ⟨fun _ ↦ hj₀_mem.1, fun _ ↦ le_rfl⟩⟩
  have hsIccL : (Finset.Icc a j₀).Nonempty := ⟨j₀, Finset.mem_Icc.mpr ⟨hj₀_mem.1, le_rfl⟩⟩
  have hsR : (piLatticeBox (fun _ : ι ↦ j₀) (fun _ ↦ b)).Nonempty :=
    ⟨fun _ ↦ j₀, mem_piLatticeBox_iff.mpr ⟨fun _ ↦ le_rfl, fun _ ↦ hj₀_mem.2⟩⟩
  have hsIccR : (Finset.Icc j₀ b).Nonempty := ⟨j₀, Finset.mem_Icc.mpr ⟨le_rfl, hj₀_mem.2⟩⟩
  refine (Finset.sup'_congr hsL hL fun _ _ ↦ rfl).trans ?_
  rw [finset_sup'_map_unique]
  refine Finset.sup'_congr hsIccL rfl fun j₁ _ ↦ ?_
  refine (Finset.inf'_congr hsR hR fun _ _ ↦ rfl).trans ?_
  rw [finset_inf'_map_unique]
  refine Finset.inf'_congr hsIccR rfl fun j₂ _ ↦ ?_
  exact boxAvg_unique_eq w θ j₁ j₂

/-- General 1D reduction on `[Unique ι]`: `blockMinMaxOn` over `[a, b]` reduces to `inf'`-`sup'`
over `Finset.Icc` intervals when `w > 0` on `Finset.Icc a b`. -/
theorem blockMinMaxOn_unique_eq_inf'_sup' {ι β : Type*} [Unique ι] [LinearOrder β]
    [LocallyFiniteOrder β] {w θ : β → ℝ} {a b j₀ : β} (hw : ∀ j ∈ Finset.Icc a b, 0 < w j)
    (hj₀ : j₀ ∈ Finset.Icc a b) :
    blockMinMaxOn (fun _ : ι ↦ a) (fun _ ↦ b) (fun u ↦ w (u default))
      (fun u ↦ θ (u default)) (fun _ ↦ j₀) =
      (Finset.Icc j₀ b).inf' ⟨j₀, Finset.mem_Icc.mpr ⟨le_rfl, (Finset.mem_Icc.mp hj₀).2⟩⟩
        fun j₂ ↦
          (Finset.Icc a j₀).sup' ⟨j₀, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj₀).1, le_rfl⟩⟩
            fun j₁ ↦ weightedMean w θ (Finset.Icc j₁ j₂) := by
  have hw' : ∀ u ∈ piLatticeBox (fun _ : ι ↦ a) (fun _ ↦ b), 0 < w (u default) := fun u hu ↦ by
    rw [piLatticeBox_unique_eq_map, Finset.mem_map] at hu
    obtain ⟨x, hx, rfl⟩ := hu
    exact hw x hx
  have hj₀_mem := Finset.mem_Icc.mp hj₀
  have hj₀' : (fun _ : ι ↦ j₀) ∈ piLatticeBox (fun _ : ι ↦ a) (fun _ ↦ b) :=
    mem_piLatticeBox_iff.mpr ⟨fun _ ↦ hj₀_mem.1, fun _ ↦ hj₀_mem.2⟩
  rw [blockMinMaxOn_eq_inf'_sup'_of_pos hw' hj₀']
  let e : β ↪ (ι → β) := ⟨fun x _ ↦ x, fun _ _ h ↦ congrFun h default⟩
  have hL : piLatticeBox (fun _ : ι ↦ a) (fun _ ↦ j₀) = (Finset.Icc a j₀).map e :=
    piLatticeBox_unique_eq_map a j₀
  have hR : piLatticeBox (fun _ : ι ↦ j₀) (fun _ ↦ b) = (Finset.Icc j₀ b).map e :=
    piLatticeBox_unique_eq_map j₀ b
  have hsL : (piLatticeBox (fun _ : ι ↦ a) (fun _ ↦ j₀)).Nonempty :=
    ⟨fun _ ↦ j₀, mem_piLatticeBox_iff.mpr ⟨fun _ ↦ hj₀_mem.1, fun _ ↦ le_rfl⟩⟩
  have hsIccL : (Finset.Icc a j₀).Nonempty := ⟨j₀, Finset.mem_Icc.mpr ⟨hj₀_mem.1, le_rfl⟩⟩
  have hsR : (piLatticeBox (fun _ : ι ↦ j₀) (fun _ ↦ b)).Nonempty :=
    ⟨fun _ ↦ j₀, mem_piLatticeBox_iff.mpr ⟨fun _ ↦ le_rfl, fun _ ↦ hj₀_mem.2⟩⟩
  have hsIccR : (Finset.Icc j₀ b).Nonempty := ⟨j₀, Finset.mem_Icc.mpr ⟨le_rfl, hj₀_mem.2⟩⟩
  refine (Finset.inf'_congr hsR hR fun _ _ ↦ rfl).trans ?_
  rw [finset_inf'_map_unique]
  refine Finset.inf'_congr hsIccR rfl fun j₂ _ ↦ ?_
  refine (Finset.sup'_congr hsL hL fun _ _ ↦ rfl).trans ?_
  rw [finset_sup'_map_unique]
  refine Finset.sup'_congr hsIccL rfl fun j₁ _ ↦ ?_
  exact boxAvg_unique_eq w θ j₁ j₂

/-- Exact 1D equivalence on `Fin (n + 1)`: `blockMaxMinOn` equals `isotoneLSE id w θ j₀`. -/
theorem blockMaxMinOn_unique_fin_eq_isotoneLSE {ι : Type*} [Unique ι] {n : ℕ}
    {w θ : Fin (n + 1) → ℝ} (hw : ∀ j, 0 < w j) (j₀ : Fin (n + 1)) :
    blockMaxMinOn (0 : ι → Fin (n + 1)) (fun _ ↦ Fin.last n) (fun u ↦ w (u default))
      (fun u ↦ θ (u default)) (fun _ ↦ j₀) = isotoneLSE id w θ j₀ := by
  have hj₀ : j₀ ∈ Finset.Icc (0 : Fin (n + 1)) (Fin.last n) :=
    Finset.mem_Icc.mpr ⟨Fin.zero_le j₀, Fin.le_last j₀⟩
  change blockMaxMinOn (fun _ : ι ↦ (0 : Fin (n + 1))) (fun _ ↦ Fin.last n)
    (fun u ↦ w (u default)) (fun u ↦ θ (u default)) (fun _ ↦ j₀) = isotoneLSE id w θ j₀
  rw [blockMaxMinOn_unique_eq_sup'_inf' (fun j _ ↦ hw j) hj₀,
    isotoneLSE_fin_eq_sup'_inf' hw θ j₀]
  have hIic : Finset.Icc (0 : Fin (n + 1)) j₀ = Finset.Iic j₀ := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_Iic, Fin.zero_le, true_and]
  have hIci : Finset.Icc j₀ (Fin.last n) = Finset.Ici j₀ := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_Ici, Fin.le_last, and_true]
  exact Finset.sup'_congr ⟨j₀, Finset.mem_Icc.mpr ⟨Fin.zero_le j₀, le_rfl⟩⟩ hIic fun _ _ ↦
    Finset.inf'_congr ⟨j₀, Finset.mem_Icc.mpr ⟨le_rfl, Fin.le_last j₀⟩⟩ hIci fun _ _ ↦ rfl

/-- Exact 1D equivalence on `Fin (n + 1)`: `blockMinMaxOn` equals `isotoneLSE id w θ j₀`. -/
theorem blockMinMaxOn_unique_fin_eq_isotoneLSE {ι : Type*} [Unique ι] {n : ℕ}
    {w θ : Fin (n + 1) → ℝ} (hw : ∀ j, 0 < w j) (j₀ : Fin (n + 1)) :
    blockMinMaxOn (0 : ι → Fin (n + 1)) (fun _ ↦ Fin.last n) (fun u ↦ w (u default))
      (fun u ↦ θ (u default)) (fun _ ↦ j₀) = isotoneLSE id w θ j₀ := by
  have hj₀ : j₀ ∈ Finset.Icc (0 : Fin (n + 1)) (Fin.last n) :=
    Finset.mem_Icc.mpr ⟨Fin.zero_le j₀, Fin.le_last j₀⟩
  change blockMinMaxOn (fun _ : ι ↦ (0 : Fin (n + 1))) (fun _ ↦ Fin.last n)
    (fun u ↦ w (u default)) (fun u ↦ θ (u default)) (fun _ ↦ j₀) = isotoneLSE id w θ j₀
  rw [blockMinMaxOn_unique_eq_inf'_sup' (fun j _ ↦ hw j) hj₀,
    isotoneLSE_fin_eq_inf'_sup' hw θ j₀]
  have hIic : Finset.Icc (0 : Fin (n + 1)) j₀ = Finset.Iic j₀ := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_Iic, Fin.zero_le, true_and]
  have hIci : Finset.Icc j₀ (Fin.last n) = Finset.Ici j₀ := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_Ici, Fin.le_last, and_true]
  exact Finset.inf'_congr ⟨j₀, Finset.mem_Icc.mpr ⟨le_rfl, Fin.le_last j₀⟩⟩ hIci fun _ _ ↦
    Finset.sup'_congr ⟨j₀, Finset.mem_Icc.mpr ⟨Fin.zero_le j₀, le_rfl⟩⟩ hIic fun _ _ ↦ rfl

/-- Exact 1D equivalence on `Fin (n + 1)`: `blockMidOn` equals `isotoneLSE id w θ j₀`. -/
theorem blockMidOn_unique_fin_eq_isotoneLSE {ι : Type*} [Unique ι] {n : ℕ}
    {w θ : Fin (n + 1) → ℝ} (hw : ∀ j, 0 < w j) (j₀ : Fin (n + 1)) :
    blockMidOn (0 : ι → Fin (n + 1)) (fun _ ↦ Fin.last n) (fun u ↦ w (u default))
      (fun u ↦ θ (u default)) (fun _ ↦ j₀) = isotoneLSE id w θ j₀ := by
  rw [blockMidOn_apply, blockMaxMinOn_unique_fin_eq_isotoneLSE hw j₀,
    blockMinMaxOn_unique_fin_eq_isotoneLSE hw j₀]
  ring

/-- 1D grid-sieve equivalence: for `[Unique ι]` and `0 < J default`, `gridBlockMaxMinFn J w θ x`
equals `isotoneLSE` on the finite bin array `Fin (J default)` at `unitCoordIndex`. -/
theorem gridBlockMaxMinFn_unique_eq_isotoneLSE {ι : Type*} [Unique ι]
    {J : ι → ℕ} (hJ : 0 < J default) {w θ : (ι → ℤ) → ℝ}
    (hw : ∀ j ∈ gridLatticeBox J, 0 < w j) {x : ι → ℝ} (hx : x ∈ unitCubePi ι) :
    let m := J default
    let idx := unitCoordIndex m (x default)
    let w' : Fin m → ℝ := fun i ↦ w (fun _ ↦ (i.1 : ℤ) + 1)
    let θ' : Fin m → ℝ := fun i ↦ θ (fun _ ↦ (i.1 : ℤ) + 1)
    let j₀ : Fin m := ⟨(idx - 1).toNat, by
      have h1 := one_le_unitCoordIndex m (x default)
      have h2 := unitCoordIndex_le hJ (mem_unitCubePi_iff.mp hx default).2
      dsimp only [idx, m] at h1 h2 ⊢
      omega⟩
    gridBlockMaxMinFn J w θ x = isotoneLSE id w' θ' j₀ := by
  intro m idx w' θ' j₀
  have hJall : ∀ k, 0 < J k := fun k ↦ Unique.eq_default k ▸ hJ
  rw [gridBlockMaxMinFn_apply, gridStepFn_eq_of_mem_unitCubePi hJall _ hx]
  have hj_idx : (fun _ : ι ↦ idx) = unitGridIndex J x := funext fun k ↦ by
    rw [unitGridIndex_apply, Unique.eq_default k]
  have hw_Icc : ∀ k ∈ Finset.Icc (1 : ℤ) (m : ℤ), 0 < w (fun _ ↦ k) := fun k hk ↦
    hw (fun _ ↦ k) (mem_gridLatticeBox_iff.mpr fun r ↦ by
      rw [Unique.eq_default r]; exact Finset.mem_Icc.mp hk)
  have h1_le_idx : 1 ≤ idx := one_le_unitCoordIndex m (x default)
  have hidx_le_m : idx ≤ m := unitCoordIndex_le hJ (mem_unitCubePi_iff.mp hx default).2
  have hidx_Icc : idx ∈ Finset.Icc (1 : ℤ) (m : ℤ) := Finset.mem_Icc.mpr ⟨h1_le_idx, hidx_le_m⟩
  have hJfun : (fun k : ι ↦ (J k : ℤ)) = fun _ ↦ (m : ℤ) := funext fun k ↦ by
    rw [Unique.eq_default k]
  have hw_eq : (fun u : ι → ℤ ↦ w (fun _ ↦ u default)) = w := funext fun u ↦ by
    congr 1; funext k; rw [Unique.eq_default k]
  have hθ_eq : (fun u : ι → ℤ ↦ θ (fun _ ↦ u default)) = θ := funext fun u ↦ by
    congr 1; funext k; rw [Unique.eq_default k]
  rw [← hj_idx, hJfun]
  have hred := blockMaxMinOn_unique_eq_sup'_inf' (ι := ι) (β := ℤ)
    (w := fun k ↦ w (fun _ ↦ k)) (θ := fun k ↦ θ (fun _ ↦ k)) hw_Icc hidx_Icc
  simp only [hw_eq, hθ_eq] at hred
  rw [hred]
  have hw'_pos : ∀ i : Fin m, 0 < w' i := fun i ↦
    hw_Icc ((i.1 : ℤ) + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  rw [isotoneLSE_fin_eq_sup'_inf' hw'_pos θ' j₀]
  let e : Fin m ↪ ℤ :=
    ⟨fun i ↦ (i.1 : ℤ) + 1, fun _ _ h ↦ Fin.ext (Nat.cast_injective (add_right_cancel h))⟩
  have he : ∀ i : Fin m, e i = (i.1 : ℤ) + 1 := fun _ ↦ rfl
  have hj₀_val : (j₀.1 : ℤ) = idx - 1 := by dsimp only [j₀]; omega
  have hL : Finset.Icc 1 idx = (Finset.Iic j₀).map e := by
    ext z; simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_Iic, he]
    constructor
    · rintro ⟨hz1, hz2⟩
      refine ⟨⟨(z - 1).toNat, by omega⟩, Fin.le_def.mpr ?_, by dsimp only; omega⟩
      dsimp only [j₀]; omega
    · rintro ⟨i, hi, rfl⟩
      have hi' : (i.1 : ℤ) ≤ j₀.1 := by exact_mod_cast (Fin.le_def.mp hi)
      rw [hj₀_val] at hi'
      omega
  have hR : Finset.Icc idx (m : ℤ) = (Finset.Ici j₀).map e := by
    ext z; simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_Ici, he]
    constructor
    · rintro ⟨hz1, hz2⟩
      refine ⟨⟨(z - 1).toNat, by omega⟩, Fin.le_def.mpr ?_, by dsimp only; omega⟩
      dsimp only [j₀]; omega
    · rintro ⟨i, hi, rfl⟩
      have hi' : (j₀.1 : ℤ) ≤ i.1 := by exact_mod_cast (Fin.le_def.mp hi)
      rw [hj₀_val] at hi'
      omega
  have hsL : (Finset.Icc 1 idx).Nonempty := ⟨idx, Finset.mem_Icc.mpr ⟨h1_le_idx, le_rfl⟩⟩
  have hsIic : (Finset.Iic j₀).Nonempty := ⟨j₀, Finset.mem_Iic.mpr le_rfl⟩
  have hsR : (Finset.Icc idx (m : ℤ)).Nonempty := ⟨idx, Finset.mem_Icc.mpr ⟨le_rfl, hidx_le_m⟩⟩
  have hsIci : (Finset.Ici j₀).Nonempty := ⟨j₀, Finset.mem_Ici.mpr le_rfl⟩
  refine (Finset.sup'_congr hsL hL fun _ _ ↦ rfl).trans ?_
  rw [finset_sup'_map_unique]
  refine Finset.sup'_congr hsIic rfl fun a _ ↦ ?_
  refine (Finset.inf'_congr hsR hR fun _ _ ↦ rfl).trans ?_
  rw [finset_inf'_map_unique]
  refine Finset.inf'_congr hsIci rfl fun b _ ↦ ?_
  have hbox : Finset.Icc (e a) (e b) = (Finset.Icc a b).map e := by
    have ha_lt : a.1 < m := a.2
    have hb_lt : b.1 < m := b.2
    ext z; simp only [Finset.mem_Icc, Finset.mem_map, he]
    constructor
    · rintro ⟨hz1, hz2⟩
      refine ⟨⟨(z - 1).toNat, by omega⟩,
        ⟨Fin.le_def.mpr (by dsimp only; omega), Fin.le_def.mpr (by dsimp only; omega)⟩,
        by dsimp only; omega⟩
    · rintro ⟨i, ⟨hi1, hi2⟩, rfl⟩
      have hi1' : a.1 ≤ i.1 := Fin.le_def.mp hi1
      have hi2' : i.1 ≤ b.1 := Fin.le_def.mp hi2
      omega
  rw [hbox, weightedMean_def, weightedMean_def, setWeight_def, setWeight_def, Finset.sum_map,
    Finset.sum_map]
  rfl

end Equivalence1D
end SieveAnd1D

end ProbabilityTheory
