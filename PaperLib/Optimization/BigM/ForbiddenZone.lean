module

public import PaperLib.Optimization.BigM.IntervalIndicator
public import Mathlib.Analysis.Convex.Hull

import Mathlib.Tactic.Linarith

/-!
# Disjunctive Two-Zone and Forbidden-Zone Linearizations

Reusable optimization infrastructure for disjunctive two-zone operating-band constraints
`x ∈ [a₀, b₀] ∪ [a₁, b₁]` separated by an open forbidden zone `(b₀, a₁)` in mixed-integer linear
programming (MILP) over `ℝ`, covering non-convexity and convex hulls, exact binary linearizations
`a₀ * (1 - κ) + a₁ * κ ≤ x ≤ b₀ * (1 - κ) + b₁ * κ` with `κ ∈ {0, 1}`, zero-anchored
specializations (`a₀ = 0`), continuous LP-relaxation hull collapse and forbidden-zone leakage on
`κ ∈ [0, 1]`, and monotone trajectory invariance under shared vs. endpoint-independent selectors.

## Main declarations

- **Two-zone sets, forbidden zones, and convex hulls**: `Optimization.twoZoneSet`,
  `Optimization.mem_twoZoneSet_iff`, `Optimization.forbiddenZone`,
  `Optimization.mem_forbiddenZone_iff`, `Optimization.disjoint_twoZoneSet_forbiddenZone`,
  `Optimization.notMem_forbiddenZone_of_mem_twoZoneSet`, `Optimization.midpoint_mem_forbiddenZone`,
  `Optimization.not_convex_twoZoneSet`, `Optimization.twoZoneSet_subset_Icc`,
  `Optimization.convexHull_twoZoneSet`.
- **Binary two-zone and zero-anchored linearizations**: `Optimization.IsTwoZoneLinearized`,
  `Optimization.isTwoZoneLinearized_iff`, `Optimization.isTwoZoneLinearized_zero_iff`,
  `Optimization.isTwoZoneLinearized_one_iff`, `Optimization.IsZeroAnchoredTwoZone`,
  `Optimization.isZeroAnchoredTwoZone_iff`,
  `Optimization.isZeroAnchoredTwoZone_iff_isTwoZoneLinearized`,
  `Optimization.IsTwoZoneLinearized.mem_twoZoneSet`,
  `Optimization.IsTwoZoneLinearized.notMem_forbiddenZone`,
  `Optimization.exists_isBinary_isTwoZoneLinearized_iff`,
  `Optimization.exists_isBinary_isZeroAnchoredTwoZone_iff`,
  `Optimization.isTwoZoneLinearized_unique_of_lt`,
  `Optimization.existsUnique_isBinary_isTwoZoneLinearized`.
- **Continuous LP relaxation hull and forbidden-zone leakage**:
  `Optimization.exists_Icc_isTwoZoneLinearized_iff`,
  `Optimization.setOf_exists_Icc_isTwoZoneLinearized_eq_convexHull`,
  `Optimization.exists_lp_relaxation_in_forbiddenZone`.
- **Monotone trajectory invariance and regime crossing**:
  `Optimization.IsTwoZoneLinearized.of_mem_Icc_same_regime`,
  `Optimization.mem_twoZoneSet_of_Icc_same_regime`,
  `Optimization.notMem_forbiddenZone_of_Icc_same_regime`,
  `Optimization.sub_le_max_width_of_same_regime`,
  `Optimization.not_exists_same_regime_of_drop_gt`,
  `Optimization.exists_Icc_mem_forbiddenZone_of_regime_cross`.
- **Concrete numerical witnesses**: `Optimization.twoZone_symmetric_witnesses` on
  `[0, 1 / 4] ∪ [3 / 4, 1]` and `Optimization.twoZone_asymmetric_trajectory_witnesses` on
  `[0, 1 / 4] ∪ [3 / 4, 197 / 200]`.
-/

@[expose] public section

namespace Optimization

/-! ### Two-zone admissible sets, forbidden zones, and convex hulls -/

section TwoZoneAndForbiddenZone

/-- Disjunctive two-zone admissible set `[a₀, b₀] ∪ [a₁, b₁]` in `ℝ`. -/
def twoZoneSet (a₀ b₀ a₁ b₁ : ℝ) : Set ℝ :=
  Set.Icc a₀ b₀ ∪ Set.Icc a₁ b₁

lemma twoZoneSet_def (a₀ b₀ a₁ b₁ : ℝ) :
    twoZoneSet a₀ b₀ a₁ b₁ = Set.Icc a₀ b₀ ∪ Set.Icc a₁ b₁ := rfl

@[simp, grind =]
lemma mem_twoZoneSet_iff (a₀ b₀ a₁ b₁ x : ℝ) :
    x ∈ twoZoneSet a₀ b₀ a₁ b₁ ↔ (a₀ ≤ x ∧ x ≤ b₀) ∨ (a₁ ≤ x ∧ x ≤ b₁) := by
  simp [twoZoneSet_def]

/-- The lower closed zone `[a₀, b₀]` is contained in `twoZoneSet a₀ b₀ a₁ b₁`. -/
theorem subset_twoZoneSet_left (a₀ b₀ a₁ b₁ : ℝ) :
    Set.Icc a₀ b₀ ⊆ twoZoneSet a₀ b₀ a₁ b₁ :=
  Set.subset_union_left

/-- The upper closed zone `[a₁, b₁]` is contained in `twoZoneSet a₀ b₀ a₁ b₁`. -/
theorem subset_twoZoneSet_right (a₀ b₀ a₁ b₁ : ℝ) :
    Set.Icc a₁ b₁ ⊆ twoZoneSet a₀ b₀ a₁ b₁ :=
  Set.subset_union_right

/-- Open forbidden zone `(b₀, a₁)` separating the lower bound `b₀` from the upper bound `a₁`. -/
def forbiddenZone (b₀ a₁ : ℝ) : Set ℝ :=
  Set.Ioo b₀ a₁

lemma forbiddenZone_def (b₀ a₁ : ℝ) :
    forbiddenZone b₀ a₁ = Set.Ioo b₀ a₁ := rfl

@[simp, grind =]
lemma mem_forbiddenZone_iff (b₀ a₁ x : ℝ) :
    x ∈ forbiddenZone b₀ a₁ ↔ b₀ < x ∧ x < a₁ := Iff.rfl

@[simp]
lemma forbiddenZone_eq_empty_iff (b₀ a₁ : ℝ) :
    forbiddenZone b₀ a₁ = ∅ ↔ a₁ ≤ b₀ :=
  Set.Ioo_eq_empty_iff.trans not_lt

@[simp]
lemma forbiddenZone_nonempty_iff (b₀ a₁ : ℝ) :
    (forbiddenZone b₀ a₁).Nonempty ↔ b₀ < a₁ :=
  Set.nonempty_Ioo

/-- The two-zone admissible set `[a₀, b₀] ∪ [a₁, b₁]` and the open forbidden zone `(b₀, a₁)` are
always disjoint. -/
theorem disjoint_twoZoneSet_forbiddenZone (a₀ b₀ a₁ b₁ : ℝ) :
    Disjoint (twoZoneSet a₀ b₀ a₁ b₁) (forbiddenZone b₀ a₁) := by
  rw [Set.disjoint_left]
  intro x hx hforb
  rw [mem_twoZoneSet_iff] at hx
  rw [mem_forbiddenZone_iff] at hforb
  rcases hx with ⟨_, hxb₀⟩ | ⟨ha₁x, _⟩ <;> linarith

/-- Every admissible point in `twoZoneSet a₀ b₀ a₁ b₁` avoids `forbiddenZone b₀ a₁`. -/
theorem notMem_forbiddenZone_of_mem_twoZoneSet {a₀ b₀ a₁ b₁ x : ℝ}
    (hx : x ∈ twoZoneSet a₀ b₀ a₁ b₁) :
    x ∉ forbiddenZone b₀ a₁ :=
  Set.disjoint_left.mp (disjoint_twoZoneSet_forbiddenZone a₀ b₀ a₁ b₁) hx

/-- Every point in `forbiddenZone b₀ a₁` lies outside `twoZoneSet a₀ b₀ a₁ b₁`. -/
theorem notMem_twoZoneSet_of_mem_forbiddenZone {a₀ b₀ a₁ b₁ x : ℝ}
    (hx : x ∈ forbiddenZone b₀ a₁) :
    x ∉ twoZoneSet a₀ b₀ a₁ b₁ :=
  Set.disjoint_right.mp (disjoint_twoZoneSet_forbiddenZone a₀ b₀ a₁ b₁) hx

/-- Whenever `b₀ < a₁`, the midpoint `(b₀ + a₁) / 2` lies strictly inside `forbiddenZone b₀ a₁`. -/
theorem midpoint_mem_forbiddenZone {b₀ a₁ : ℝ} (hgap : b₀ < a₁) :
    (b₀ + a₁) / 2 ∈ forbiddenZone b₀ a₁ := by
  rw [mem_forbiddenZone_iff]
  exact ⟨by linarith, by linarith⟩

/-- Whenever `b₀ < a₁`, the midpoint `(b₀ + a₁) / 2` does not belong to `twoZoneSet a₀ b₀ a₁ b₁`. -/
theorem midpoint_notMem_twoZoneSet {a₀ b₀ a₁ b₁ : ℝ} (hgap : b₀ < a₁) :
    (b₀ + a₁) / 2 ∉ twoZoneSet a₀ b₀ a₁ b₁ :=
  notMem_twoZoneSet_of_mem_forbiddenZone (midpoint_mem_forbiddenZone hgap)

/-- Whenever `a₀ ≤ b₀ < a₁ ≤ b₁`, the two-zone admissible set `[a₀, b₀] ∪ [a₁, b₁]` is not convex
in `ℝ`. -/
theorem not_convex_twoZoneSet {a₀ b₀ a₁ b₁ : ℝ}
    (ha₀ : a₀ ≤ b₀) (hgap : b₀ < a₁) (ha₁ : a₁ ≤ b₁) :
    ¬ Convex ℝ (twoZoneSet a₀ b₀ a₁ b₁) := by
  intro hconv
  have hb₀ : b₀ ∈ twoZoneSet a₀ b₀ a₁ b₁ :=
    (mem_twoZoneSet_iff a₀ b₀ a₁ b₁ b₀).mpr (Or.inl ⟨ha₀, le_rfl⟩)
  have ha₁_mem : a₁ ∈ twoZoneSet a₀ b₀ a₁ b₁ :=
    (mem_twoZoneSet_iff a₀ b₀ a₁ b₁ a₁).mpr (Or.inr ⟨le_rfl, ha₁⟩)
  have hseg : Set.Icc b₀ a₁ ⊆ twoZoneSet a₀ b₀ a₁ b₁ := by
    rw [← segment_eq_Icc hgap.le]
    exact hconv.segment_subset hb₀ ha₁_mem
  have hmid : (b₀ + a₁) / 2 ∈ Set.Icc b₀ a₁ := ⟨by linarith, by linarith⟩
  exact midpoint_notMem_twoZoneSet hgap (hseg hmid)

/-- Whenever `a₀ ≤ a₁` and `b₀ ≤ b₁`, `twoZoneSet a₀ b₀ a₁ b₁` is contained in `[a₀, b₁]`. -/
theorem twoZoneSet_subset_Icc {a₀ b₀ a₁ b₁ : ℝ} (ha : a₀ ≤ a₁) (hb : b₀ ≤ b₁) :
    twoZoneSet a₀ b₀ a₁ b₁ ⊆ Set.Icc a₀ b₁ := by
  intro x hx
  rw [mem_twoZoneSet_iff] at hx
  rcases hx with ⟨hxa₀, hxb₀⟩ | ⟨hxa₁, hxb₁⟩
  · exact ⟨hxa₀, hxb₀.trans hb⟩
  · exact ⟨ha.trans hxa₁, hxb₁⟩

/-- Convex hull identity: whenever `a₀ ≤ b₀ ≤ a₁ ≤ b₁`, the convex hull of
`[a₀, b₀] ∪ [a₁, b₁]` in `ℝ` equals `[a₀, b₁]`. -/
theorem convexHull_twoZoneSet {a₀ b₀ a₁ b₁ : ℝ}
    (ha₀ : a₀ ≤ b₀) (hgap : b₀ ≤ a₁) (ha₁ : a₁ ≤ b₁) :
    convexHull ℝ (twoZoneSet a₀ b₀ a₁ b₁) = Set.Icc a₀ b₁ := by
  refine Set.Subset.antisymm ?_ ?_
  · exact convexHull_min (twoZoneSet_subset_Icc (ha₀.trans hgap) (hgap.trans ha₁))
      (convex_Icc a₀ b₁)
  · rw [← segment_eq_Icc (ha₀.trans (hgap.trans ha₁))]
    refine segment_subset_convexHull ?_ ?_
    · exact (mem_twoZoneSet_iff a₀ b₀ a₁ b₁ a₀).mpr (Or.inl ⟨le_rfl, ha₀⟩)
    · exact (mem_twoZoneSet_iff a₀ b₀ a₁ b₁ b₁).mpr (Or.inr ⟨ha₁, le_rfl⟩)

end TwoZoneAndForbiddenZone

/-! ### Binary two-zone and zero-anchored linearizations -/

section TwoZoneLinearization

/-- Two-zone linear inequality system `a₀ * (1 - κ) + a₁ * κ ≤ x ≤ b₀ * (1 - κ) + b₁ * κ`
selecting `[a₀, b₀]` at `κ = 0` and `[a₁, b₁]` at `κ = 1`. -/
def IsTwoZoneLinearized (a₀ b₀ a₁ b₁ x κ : ℝ) : Prop :=
  a₀ * (1 - κ) + a₁ * κ ≤ x ∧ x ≤ b₀ * (1 - κ) + b₁ * κ

lemma isTwoZoneLinearized_def (a₀ b₀ a₁ b₁ x κ : ℝ) :
    IsTwoZoneLinearized a₀ b₀ a₁ b₁ x κ =
      (a₀ * (1 - κ) + a₁ * κ ≤ x ∧ x ≤ b₀ * (1 - κ) + b₁ * κ) := rfl

@[simp, grind =]
lemma isTwoZoneLinearized_iff (a₀ b₀ a₁ b₁ x κ : ℝ) :
    IsTwoZoneLinearized a₀ b₀ a₁ b₁ x κ ↔
      a₀ * (1 - κ) + a₁ * κ ≤ x ∧ x ≤ b₀ * (1 - κ) + b₁ * κ := Iff.rfl

@[simp high]
lemma isTwoZoneLinearized_zero_iff (a₀ b₀ a₁ b₁ x : ℝ) :
    IsTwoZoneLinearized a₀ b₀ a₁ b₁ x 0 ↔ a₀ ≤ x ∧ x ≤ b₀ := by
  simp [isTwoZoneLinearized_iff]

@[simp high]
lemma isTwoZoneLinearized_one_iff (a₀ b₀ a₁ b₁ x : ℝ) :
    IsTwoZoneLinearized a₀ b₀ a₁ b₁ x 1 ↔ a₁ ≤ x ∧ x ≤ b₁ := by
  simp [isTwoZoneLinearized_iff]

/-- Zero-anchored specialization (`a₀ = 0`) of the two-zone linear system:
`a₁ * κ ≤ x` and `x ≤ b₁ * κ + b₀ * (1 - κ)`. -/
def IsZeroAnchoredTwoZone (b₀ a₁ b₁ x κ : ℝ) : Prop :=
  a₁ * κ ≤ x ∧ x ≤ b₁ * κ + b₀ * (1 - κ)

lemma isZeroAnchoredTwoZone_def (b₀ a₁ b₁ x κ : ℝ) :
    IsZeroAnchoredTwoZone b₀ a₁ b₁ x κ =
      (a₁ * κ ≤ x ∧ x ≤ b₁ * κ + b₀ * (1 - κ)) := rfl

@[simp, grind =]
lemma isZeroAnchoredTwoZone_iff (b₀ a₁ b₁ x κ : ℝ) :
    IsZeroAnchoredTwoZone b₀ a₁ b₁ x κ ↔
      a₁ * κ ≤ x ∧ x ≤ b₁ * κ + b₀ * (1 - κ) := Iff.rfl

@[simp high]
lemma isZeroAnchoredTwoZone_zero_iff (b₀ a₁ b₁ x : ℝ) :
    IsZeroAnchoredTwoZone b₀ a₁ b₁ x 0 ↔ 0 ≤ x ∧ x ≤ b₀ := by
  simp [isZeroAnchoredTwoZone_iff]

@[simp high]
lemma isZeroAnchoredTwoZone_one_iff (b₀ a₁ b₁ x : ℝ) :
    IsZeroAnchoredTwoZone b₀ a₁ b₁ x 1 ↔ a₁ ≤ x ∧ x ≤ b₁ := by
  simp [isZeroAnchoredTwoZone_iff]

/-- Equivalence between `IsZeroAnchoredTwoZone b₀ a₁ b₁ x κ` and
`IsTwoZoneLinearized 0 b₀ a₁ b₁ x κ`. -/
theorem isZeroAnchoredTwoZone_iff_isTwoZoneLinearized (b₀ a₁ b₁ x κ : ℝ) :
    IsZeroAnchoredTwoZone b₀ a₁ b₁ x κ ↔ IsTwoZoneLinearized 0 b₀ a₁ b₁ x κ := by
  simp only [isZeroAnchoredTwoZone_iff, isTwoZoneLinearized_iff, zero_mul, zero_add,
    add_comm (b₀ * (1 - κ))]

/-- Binary soundness: if `(x, κ)` satisfies `IsTwoZoneLinearized a₀ b₀ a₁ b₁ x κ` for a binary
selector `κ ∈ {0, 1}`, then `x ∈ twoZoneSet a₀ b₀ a₁ b₁`. -/
theorem IsTwoZoneLinearized.mem_twoZoneSet {a₀ b₀ a₁ b₁ x κ : ℝ}
    (h : IsTwoZoneLinearized a₀ b₀ a₁ b₁ x κ) (hκ : IsBinary κ) :
    x ∈ twoZoneSet a₀ b₀ a₁ b₁ := by
  rw [mem_twoZoneSet_iff]
  rcases hκ with rfl | rfl
  · exact Or.inl ((isTwoZoneLinearized_zero_iff a₀ b₀ a₁ b₁ x).mp h)
  · exact Or.inr ((isTwoZoneLinearized_one_iff a₀ b₀ a₁ b₁ x).mp h)

/-- Binary forbidden-zone avoidance: if `(x, κ)` satisfies `IsTwoZoneLinearized a₀ b₀ a₁ b₁ x κ`
for a binary selector `κ ∈ {0, 1}`, then `x ∉ forbiddenZone b₀ a₁`. -/
theorem IsTwoZoneLinearized.notMem_forbiddenZone {a₀ b₀ a₁ b₁ x κ : ℝ}
    (h : IsTwoZoneLinearized a₀ b₀ a₁ b₁ x κ) (hκ : IsBinary κ) :
    x ∉ forbiddenZone b₀ a₁ :=
  notMem_forbiddenZone_of_mem_twoZoneSet (h.mem_twoZoneSet hκ)

/-- Binary soundness for the zero-anchored two-zone system. -/
theorem IsZeroAnchoredTwoZone.mem_twoZoneSet {b₀ a₁ b₁ x κ : ℝ}
    (h : IsZeroAnchoredTwoZone b₀ a₁ b₁ x κ) (hκ : IsBinary κ) :
    x ∈ twoZoneSet 0 b₀ a₁ b₁ :=
  ((isZeroAnchoredTwoZone_iff_isTwoZoneLinearized b₀ a₁ b₁ x κ).mp h).mem_twoZoneSet hκ

/-- Binary forbidden-zone avoidance for the zero-anchored two-zone system. -/
theorem IsZeroAnchoredTwoZone.notMem_forbiddenZone {b₀ a₁ b₁ x κ : ℝ}
    (h : IsZeroAnchoredTwoZone b₀ a₁ b₁ x κ) (hκ : IsBinary κ) :
    x ∉ forbiddenZone b₀ a₁ :=
  notMem_forbiddenZone_of_mem_twoZoneSet (h.mem_twoZoneSet hκ)

/-- Exact binary characterization: there exists a binary `κ ∈ {0, 1}` satisfying
`IsTwoZoneLinearized a₀ b₀ a₁ b₁ x κ` if and only if `x ∈ twoZoneSet a₀ b₀ a₁ b₁`. -/
theorem exists_isBinary_isTwoZoneLinearized_iff (a₀ b₀ a₁ b₁ x : ℝ) :
    (∃ κ, IsBinary κ ∧ IsTwoZoneLinearized a₀ b₀ a₁ b₁ x κ) ↔ x ∈ twoZoneSet a₀ b₀ a₁ b₁ := by
  refine ⟨fun ⟨κ, hκ, h⟩ ↦ h.mem_twoZoneSet hκ, fun hx ↦ ?_⟩
  rw [mem_twoZoneSet_iff] at hx
  rcases hx with hx₀ | hx₁
  · exact ⟨0, isBinary_zero, (isTwoZoneLinearized_zero_iff a₀ b₀ a₁ b₁ x).mpr hx₀⟩
  · exact ⟨1, isBinary_one, (isTwoZoneLinearized_one_iff a₀ b₀ a₁ b₁ x).mpr hx₁⟩

/-- Exact binary characterization for the zero-anchored specialization (`a₀ = 0`). -/
theorem exists_isBinary_isZeroAnchoredTwoZone_iff (b₀ a₁ b₁ x : ℝ) :
    (∃ κ, IsBinary κ ∧ IsZeroAnchoredTwoZone b₀ a₁ b₁ x κ) ↔ x ∈ twoZoneSet 0 b₀ a₁ b₁ := by
  simp_rw [isZeroAnchoredTwoZone_iff_isTwoZoneLinearized]
  exact exists_isBinary_isTwoZoneLinearized_iff 0 b₀ a₁ b₁ x

/-- Uniqueness of the binary regime selector across a strict gap `b₀ < a₁`: at most one
`κ ∈ {0, 1}` can satisfy `IsTwoZoneLinearized a₀ b₀ a₁ b₁ x κ`. -/
theorem isTwoZoneLinearized_unique_of_lt {a₀ b₀ a₁ b₁ x κ₁ κ₂ : ℝ}
    (hgap : b₀ < a₁) (hκ₁ : IsBinary κ₁) (hκ₂ : IsBinary κ₂)
    (h₁ : IsTwoZoneLinearized a₀ b₀ a₁ b₁ x κ₁)
    (h₂ : IsTwoZoneLinearized a₀ b₀ a₁ b₁ x κ₂) :
    κ₁ = κ₂ := by
  rcases hκ₁ with rfl | rfl <;> rcases hκ₂ with rfl | rfl
  · rfl
  · rw [isTwoZoneLinearized_zero_iff] at h₁
    rw [isTwoZoneLinearized_one_iff] at h₂
    linarith
  · rw [isTwoZoneLinearized_one_iff] at h₁
    rw [isTwoZoneLinearized_zero_iff] at h₂
    linarith
  · rfl

/-- Existence and uniqueness of the binary regime selector when `b₀ < a₁` and
`x ∈ twoZoneSet a₀ b₀ a₁ b₁`. -/
theorem existsUnique_isBinary_isTwoZoneLinearized {a₀ b₀ a₁ b₁ x : ℝ}
    (hgap : b₀ < a₁) (hx : x ∈ twoZoneSet a₀ b₀ a₁ b₁) :
    ∃! κ, IsBinary κ ∧ IsTwoZoneLinearized a₀ b₀ a₁ b₁ x κ := by
  obtain ⟨κ, hκ, hsat⟩ := (exists_isBinary_isTwoZoneLinearized_iff a₀ b₀ a₁ b₁ x).mpr hx
  exact ⟨κ, ⟨hκ, hsat⟩, fun κ' ⟨hκ', hsat'⟩ ↦
    isTwoZoneLinearized_unique_of_lt hgap hκ' hκ hsat' hsat⟩

end TwoZoneLinearization

/-! ### Continuous LP relaxation hull and forbidden-zone leakage -/

section LPRelaxation

/-- Any continuous LP relaxation solution `κ ∈ [0, 1]` of `IsTwoZoneLinearized a₀ b₀ a₁ b₁ x κ`
places `x` in `[a₀, b₁]` whenever `a₀ ≤ a₁` and `b₀ ≤ b₁`. -/
theorem IsTwoZoneLinearized.mem_Icc_of_mem_Icc {a₀ b₀ a₁ b₁ x κ : ℝ}
    (h : IsTwoZoneLinearized a₀ b₀ a₁ b₁ x κ) (hκ : κ ∈ Set.Icc (0 : ℝ) 1)
    (ha : a₀ ≤ a₁) (hb : b₀ ≤ b₁) :
    x ∈ Set.Icc a₀ b₁ := by
  obtain ⟨hlo, hhi⟩ := h
  obtain ⟨hκ0, hκ1⟩ := hκ
  have h1κ : 0 ≤ 1 - κ := sub_nonneg.mpr hκ1
  refine ⟨?_, ?_⟩
  · calc a₀ = a₀ * (1 - κ) + a₀ * κ := by ring
      _ ≤ a₀ * (1 - κ) + a₁ * κ :=
        add_le_add_right (mul_le_mul_of_nonneg_right ha hκ0) _
      _ ≤ x := hlo
  · calc x ≤ b₀ * (1 - κ) + b₁ * κ := hhi
      _ ≤ b₁ * (1 - κ) + b₁ * κ :=
        add_le_add_left (mul_le_mul_of_nonneg_right hb h1κ) _
      _ = b₁ := by ring

/-- Continuous LP relaxation characterization: whenever `a₀ ≤ b₀ ≤ a₁ ≤ b₁`, there exists
`κ ∈ [0, 1]` satisfying `IsTwoZoneLinearized a₀ b₀ a₁ b₁ x κ` if and only if `x ∈ [a₀, b₁]`. -/
theorem exists_Icc_isTwoZoneLinearized_iff {a₀ b₀ a₁ b₁ x : ℝ}
    (ha₀ : a₀ ≤ b₀) (hgap : b₀ ≤ a₁) (ha₁ : a₁ ≤ b₁) :
    (∃ κ ∈ Set.Icc (0 : ℝ) 1, IsTwoZoneLinearized a₀ b₀ a₁ b₁ x κ) ↔ x ∈ Set.Icc a₀ b₁ := by
  refine ⟨fun ⟨κ, hκ, h⟩ ↦ h.mem_Icc_of_mem_Icc hκ (ha₀.trans hgap) (hgap.trans ha₁), ?_⟩
  rintro ⟨hxa₀, hxb₁⟩
  rcases le_or_gt x b₀ with hxb₀ | hb₀x
  · exact ⟨0, ⟨le_rfl, zero_le_one⟩, (isTwoZoneLinearized_zero_iff a₀ b₀ a₁ b₁ x).mpr ⟨hxa₀, hxb₀⟩⟩
  · have hb₁b₀ : 0 < b₁ - b₀ := by linarith
    let κ : ℝ := (x - b₀) / (b₁ - b₀)
    have hκ0 : 0 ≤ κ := div_nonneg (by linarith) hb₁b₀.le
    have hκ1 : κ ≤ 1 := (div_le_one hb₁b₀).mpr (by linarith)
    have h1κ : 0 ≤ 1 - κ := sub_nonneg.mpr hκ1
    have hU : b₀ * (1 - κ) + b₁ * κ = x := by
      calc b₀ * (1 - κ) + b₁ * κ
          = b₀ + (b₁ - b₀) * ((x - b₀) / (b₁ - b₀)) := by ring
        _ = b₀ + (x - b₀) := by rw [mul_div_cancel₀ _ hb₁b₀.ne']
        _ = x := by ring
    refine ⟨κ, ⟨hκ0, hκ1⟩, ?_, hU.ge⟩
    calc a₀ * (1 - κ) + a₁ * κ
        ≤ b₀ * (1 - κ) + b₁ * κ :=
          add_le_add (mul_le_mul_of_nonneg_right ha₀ h1κ) (mul_le_mul_of_nonneg_right ha₁ hκ0)
      _ = x := hU

/-- Projection of the continuous LP relaxation onto `x` coincides with the convex hull of
`twoZoneSet a₀ b₀ a₁ b₁` whenever `a₀ ≤ b₀ ≤ a₁ ≤ b₁`. -/
theorem setOf_exists_Icc_isTwoZoneLinearized_eq_convexHull {a₀ b₀ a₁ b₁ : ℝ}
    (ha₀ : a₀ ≤ b₀) (hgap : b₀ ≤ a₁) (ha₁ : a₁ ≤ b₁) :
    {x : ℝ | ∃ κ ∈ Set.Icc (0 : ℝ) 1, IsTwoZoneLinearized a₀ b₀ a₁ b₁ x κ} =
      convexHull ℝ (twoZoneSet a₀ b₀ a₁ b₁) := by
  rw [convexHull_twoZoneSet ha₀ hgap ha₁]
  ext x
  exact exists_Icc_isTwoZoneLinearized_iff ha₀ hgap ha₁

/-- Fractional LP leakage into the forbidden zone: whenever `a₀ ≤ b₀ < a₁ ≤ b₁`, there exist a
state `x ∈ forbiddenZone b₀ a₁` and a strictly fractional selector `κ ∈ (0, 1)` satisfying
`IsTwoZoneLinearized a₀ b₀ a₁ b₁ x κ`. -/
theorem exists_lp_relaxation_in_forbiddenZone {a₀ b₀ a₁ b₁ : ℝ}
    (ha₀ : a₀ ≤ b₀) (hgap : b₀ < a₁) (ha₁ : a₁ ≤ b₁) :
    ∃ x ∈ forbiddenZone b₀ a₁, ∃ κ ∈ Set.Ioo (0 : ℝ) 1,
      IsTwoZoneLinearized a₀ b₀ a₁ b₁ x κ := by
  have h2pos : 0 < 2 * (b₁ - b₀) := by linarith
  let x : ℝ := (b₀ + a₁) / 2
  let κ : ℝ := (a₁ - b₀) / (2 * (b₁ - b₀))
  have hκ0 : 0 < κ := div_pos (by linarith) h2pos
  have hκ1 : κ < 1 := (div_lt_one h2pos).mpr (by linarith)
  have hU : b₀ * (1 - κ) + b₁ * κ = x := by
    calc b₀ * (1 - κ) + b₁ * κ
        = b₀ + 2 * (b₁ - b₀) * ((a₁ - b₀) / (2 * (b₁ - b₀))) / 2 := by ring
      _ = b₀ + (a₁ - b₀) / 2 := by rw [mul_div_cancel₀ _ h2pos.ne']
      _ = x := by ring
  refine ⟨x, midpoint_mem_forbiddenZone hgap, κ, ⟨hκ0, hκ1⟩, ?_, hU.ge⟩
  calc a₀ * (1 - κ) + a₁ * κ
      ≤ b₀ * (1 - κ) + b₁ * κ :=
        add_le_add (mul_le_mul_of_nonneg_right ha₀ (sub_nonneg.mpr hκ1.le))
          (mul_le_mul_of_nonneg_right ha₁ hκ0.le)
    _ = x := hU

end LPRelaxation

/-! ### Monotone trajectory invariance and regime crossing -/

section MonotoneTrajectory

/-- Interval invariance under a fixed selector `κ`: if both `xEnd` and `xStart` satisfy
`IsTwoZoneLinearized a₀ b₀ a₁ b₁ _ κ` for the same `κ`, then every intermediate state
`z ∈ [xEnd, xStart]` also satisfies `IsTwoZoneLinearized a₀ b₀ a₁ b₁ z κ`. -/
theorem IsTwoZoneLinearized.of_mem_Icc_same_regime {a₀ b₀ a₁ b₁ xEnd xStart z κ : ℝ}
    (hEnd : IsTwoZoneLinearized a₀ b₀ a₁ b₁ xEnd κ)
    (hStart : IsTwoZoneLinearized a₀ b₀ a₁ b₁ xStart κ)
    (hz : z ∈ Set.Icc xEnd xStart) :
    IsTwoZoneLinearized a₀ b₀ a₁ b₁ z κ :=
  ⟨hEnd.1.trans hz.1, hz.2.trans hStart.2⟩

/-- Monotone trajectory admissibility under a shared binary selector `κ ∈ {0, 1}`: if `xEnd` and
`xStart` satisfy `IsTwoZoneLinearized` for the same binary `κ`, every `z ∈ [xEnd, xStart]` lies in
`twoZoneSet a₀ b₀ a₁ b₁`. -/
theorem mem_twoZoneSet_of_Icc_same_regime {a₀ b₀ a₁ b₁ xEnd xStart z κ : ℝ}
    (hκ : IsBinary κ)
    (hEnd : IsTwoZoneLinearized a₀ b₀ a₁ b₁ xEnd κ)
    (hStart : IsTwoZoneLinearized a₀ b₀ a₁ b₁ xStart κ)
    (hz : z ∈ Set.Icc xEnd xStart) :
    z ∈ twoZoneSet a₀ b₀ a₁ b₁ :=
  (hEnd.of_mem_Icc_same_regime hStart hz).mem_twoZoneSet hκ

/-- Monotone trajectory forbidden-zone avoidance under a shared binary selector `κ ∈ {0, 1}`: if
`xEnd` and `xStart` satisfy `IsTwoZoneLinearized` for the same binary `κ`, every
`z ∈ [xEnd, xStart]` avoids `forbiddenZone b₀ a₁`. -/
theorem notMem_forbiddenZone_of_Icc_same_regime {a₀ b₀ a₁ b₁ xEnd xStart z κ : ℝ}
    (hκ : IsBinary κ)
    (hEnd : IsTwoZoneLinearized a₀ b₀ a₁ b₁ xEnd κ)
    (hStart : IsTwoZoneLinearized a₀ b₀ a₁ b₁ xStart κ)
    (hz : z ∈ Set.Icc xEnd xStart) :
    z ∉ forbiddenZone b₀ a₁ :=
  (hEnd.of_mem_Icc_same_regime hStart hz).notMem_forbiddenZone hκ

/-- Maximum within-regime drop bound: if `xEnd` and `xStart` satisfy `IsTwoZoneLinearized` for the
same binary selector `κ ∈ {0, 1}`, then `xStart - xEnd ≤ max (b₀ - a₀) (b₁ - a₁)`. -/
theorem sub_le_max_width_of_same_regime {a₀ b₀ a₁ b₁ xEnd xStart κ : ℝ}
    (hκ : IsBinary κ)
    (hEnd : IsTwoZoneLinearized a₀ b₀ a₁ b₁ xEnd κ)
    (hStart : IsTwoZoneLinearized a₀ b₀ a₁ b₁ xStart κ) :
    xStart - xEnd ≤ max (b₀ - a₀) (b₁ - a₁) := by
  rcases hκ with rfl | rfl
  · rw [isTwoZoneLinearized_zero_iff] at hEnd hStart
    exact (sub_le_sub hStart.2 hEnd.1).trans (le_max_left _ _)
  · rw [isTwoZoneLinearized_one_iff] at hEnd hStart
    exact (sub_le_sub hStart.2 hEnd.1).trans (le_max_right _ _)

/-- Whenever the state drop exceeds both zone widths (`max (b₀ - a₀) (b₁ - a₁) < xStart - xEnd`),
no shared binary selector `κ ∈ {0, 1}` can satisfy `IsTwoZoneLinearized` at both endpoints. -/
theorem not_exists_same_regime_of_drop_gt {a₀ b₀ a₁ b₁ xEnd xStart : ℝ}
    (hdrop : max (b₀ - a₀) (b₁ - a₁) < xStart - xEnd) :
    ¬ ∃ κ, IsBinary κ ∧
      IsTwoZoneLinearized a₀ b₀ a₁ b₁ xEnd κ ∧
      IsTwoZoneLinearized a₀ b₀ a₁ b₁ xStart κ := by
  rintro ⟨κ, hκ, hEnd, hStart⟩
  exact not_lt_of_ge (sub_le_max_width_of_same_regime hκ hEnd hStart) hdrop

/-- Explicit midpoint witness for regime crossing: whenever `b₀ < a₁`, `xEnd ≤ b₀`, and
`a₁ ≤ xStart`, the midpoint `(b₀ + a₁) / 2` lies in both `[xEnd, xStart]` and
`forbiddenZone b₀ a₁`. -/
theorem midpoint_mem_Icc_inter_forbiddenZone_of_regime_cross {b₀ a₁ xEnd xStart : ℝ}
    (hgap : b₀ < a₁) (hEnd : xEnd ≤ b₀) (hStart : a₁ ≤ xStart) :
    (b₀ + a₁) / 2 ∈ Set.Icc xEnd xStart ∧ (b₀ + a₁) / 2 ∈ forbiddenZone b₀ a₁ :=
  ⟨⟨by linarith, by linarith⟩, midpoint_mem_forbiddenZone hgap⟩

/-- Forbidden-zone crossing across regimes: if `b₀ < a₁`, `xEnd ≤ b₀`, and `a₁ ≤ xStart`, then
the trajectory interval `[xEnd, xStart]` intersects `forbiddenZone b₀ a₁`. -/
theorem exists_Icc_mem_forbiddenZone_of_regime_cross {b₀ a₁ xEnd xStart : ℝ}
    (hgap : b₀ < a₁) (hEnd : xEnd ≤ b₀) (hStart : a₁ ≤ xStart) :
    ∃ z ∈ Set.Icc xEnd xStart, z ∈ forbiddenZone b₀ a₁ :=
  ⟨(b₀ + a₁) / 2, (midpoint_mem_Icc_inter_forbiddenZone_of_regime_cross hgap hEnd hStart).1,
    (midpoint_mem_Icc_inter_forbiddenZone_of_regime_cross hgap hEnd hStart).2⟩

end MonotoneTrajectory

/-! ### Concrete positive, LP-leakage, and endpoint-only failure witnesses -/

section Witnesses

/-- Concrete witnesses on the symmetric two-zone set `[0, 1 / 4] ∪ [3 / 4, 1]`
(`[0, 0.25] ∪ [0.75, 1]`): lower-zone (`x = 1 / 8`, `κ = 0`) and upper-zone (`x = 7 / 8`, `κ = 1`)
feasibility for both `IsTwoZoneLinearized` and `IsZeroAnchoredTwoZone`, binary infeasibility at
the forbidden midpoint `x = 1 / 2`, and LP-relaxation leakage at `(x, κ) = (1 / 2, 1 / 2)`. -/
theorem twoZone_symmetric_witnesses :
    IsTwoZoneLinearized 0 (1 / 4) (3 / 4) 1 (1 / 8) 0 ∧
    IsZeroAnchoredTwoZone (1 / 4) (3 / 4) 1 (1 / 8) 0 ∧
    IsTwoZoneLinearized 0 (1 / 4) (3 / 4) 1 (7 / 8) 1 ∧
    IsZeroAnchoredTwoZone (1 / 4) (3 / 4) 1 (7 / 8) 1 ∧
    (1 / 2 : ℝ) ∈ forbiddenZone (1 / 4) (3 / 4) ∧
    (¬ ∃ κ, IsBinary κ ∧ IsTwoZoneLinearized 0 (1 / 4) (3 / 4) 1 (1 / 2) κ) ∧
    (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧
    IsTwoZoneLinearized 0 (1 / 4) (3 / 4) 1 (1 / 2) (1 / 2) := by
  refine ⟨by norm_num [isTwoZoneLinearized_iff], by norm_num [isZeroAnchoredTwoZone_iff],
    by norm_num [isTwoZoneLinearized_iff], by norm_num [isZeroAnchoredTwoZone_iff],
    by norm_num [mem_forbiddenZone_iff], ?_, by norm_num, by norm_num [isTwoZoneLinearized_iff]⟩
  rw [exists_isBinary_isTwoZoneLinearized_iff, mem_twoZoneSet_iff]
  norm_num

/-- Concrete witnesses on the asymmetric two-zone set `[0, 1 / 4] ∪ [3 / 4, 197 / 200]`
(`[0, 0.25] ∪ [0.75, 0.985]`):
1. Within-regime invariance on `[4 / 5, 19 / 20]` under shared binary selector `κ = 1`.
2. Endpoint-only failure on `[1 / 5, 9 / 10]`: both endpoints belong to
   `twoZoneSet 0 (1 / 4) (3 / 4) (197 / 200)` under distinct selectors (`κ = 0` and `κ = 1`), yet
   `1 / 2 ∈ [1 / 5, 9 / 10] ∩ forbiddenZone (1 / 4) (3 / 4)` and no shared binary `κ ∈ {0, 1}`
   exists (`9 / 10 - 1 / 5 = 7 / 10 > 1 / 4`). -/
theorem twoZone_asymmetric_trajectory_witnesses :
    (∀ z ∈ Set.Icc (4 / 5 : ℝ) (19 / 20),
      z ∈ twoZoneSet 0 (1 / 4) (3 / 4) (197 / 200) ∧ z ∉ forbiddenZone (1 / 4) (3 / 4)) ∧
    (1 / 5 : ℝ) ∈ twoZoneSet 0 (1 / 4) (3 / 4) (197 / 200) ∧
    (9 / 10 : ℝ) ∈ twoZoneSet 0 (1 / 4) (3 / 4) (197 / 200) ∧
    (1 / 2 : ℝ) ∈ Set.Icc (1 / 5 : ℝ) (9 / 10) ∧
    (1 / 2 : ℝ) ∈ forbiddenZone (1 / 4) (3 / 4) ∧
    ¬ ∃ κ, IsBinary κ ∧
      IsTwoZoneLinearized 0 (1 / 4) (3 / 4) (197 / 200) (1 / 5) κ ∧
      IsTwoZoneLinearized 0 (1 / 4) (3 / 4) (197 / 200) (9 / 10) κ := by
  have hEnd1 : IsTwoZoneLinearized 0 (1 / 4) (3 / 4) (197 / 200) (4 / 5) 1 := by
    norm_num [isTwoZoneLinearized_iff]
  have hStart1 : IsTwoZoneLinearized 0 (1 / 4) (3 / 4) (197 / 200) (19 / 20) 1 := by
    norm_num [isTwoZoneLinearized_iff]
  refine ⟨fun z hz ↦ ⟨mem_twoZoneSet_of_Icc_same_regime isBinary_one hEnd1 hStart1 hz,
    notMem_forbiddenZone_of_Icc_same_regime isBinary_one hEnd1 hStart1 hz⟩,
    by norm_num [mem_twoZoneSet_iff], by norm_num [mem_twoZoneSet_iff],
    by norm_num, by norm_num [mem_forbiddenZone_iff],
    not_exists_same_regime_of_drop_gt (by norm_num)⟩

end Witnesses

end Optimization
