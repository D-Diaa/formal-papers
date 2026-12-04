module

public import PaperLib.Optimization.BigM.IntervalIndicator
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Unbounded-Domain Big-$M$ Linearization of Absolute Differences

Mixed-integer linear programming linearization `Optimization.IsBigMAbsLinearized U y z w ξ` of the
absolute difference `w = |y - z|` over unbounded real operands `y, z : ℝ`, parameterized by a
Big-$M$ constant `U : ℝ` and a binary orientation variable `ξ` (`Optimization.IsBinary ξ`).

## Main declarations

* `Optimization.IsBigMAbsLinearized`, `Optimization.isBigMAbsLinearized_def`,
  `Optimization.isBigMAbsLinearized_iff`: Big-$M$ MILP predicate for `w = |y - z|` with
  `ξ ∈ {0, 1}`.
* `Optimization.IsBigMAbsLinearized.eq_abs`,
  `Optimization.IsBigMAbsLinearized.nonneg`,
  `Optimization.IsBigMAbsLinearized.isBinary_xi`: soundness properties for arbitrary `U : ℝ`.
* `Optimization.exists_xi_isBigMAbsLinearized_iff` and `Optimization.isBigMAbsLinearized_indicator`:
  exact existence characterization `w = |y - z| ∧ 2 * |y - z| ≤ U` and explicit indicator witness.
-/

@[expose] public section

namespace Optimization

/-- Mixed-integer linear representation of `w = |y - z|` with Big-$M$ parameter `U` and binary
branch indicator `ξ` (`IsBinary ξ`). -/
def IsBigMAbsLinearized (U y z w ξ : ℝ) : Prop :=
  w ≤ y - z + U * (1 - ξ) ∧ y - z ≤ w ∧ w ≤ -y + z + U * ξ ∧ -y + z ≤ w ∧
    0 ≤ w ∧ IsBinary ξ

theorem isBigMAbsLinearized_def (U y z w ξ : ℝ) :
    IsBigMAbsLinearized U y z w ξ =
      (w ≤ y - z + U * (1 - ξ) ∧ y - z ≤ w ∧ w ≤ -y + z + U * ξ ∧ -y + z ≤ w ∧
        0 ≤ w ∧ IsBinary ξ) :=
  rfl

theorem isBigMAbsLinearized_iff {U y z w ξ : ℝ} :
    IsBigMAbsLinearized U y z w ξ ↔
      w ≤ y - z + U * (1 - ξ) ∧ y - z ≤ w ∧ w ≤ -y + z + U * ξ ∧ -y + z ≤ w ∧
        0 ≤ w ∧ IsBinary ξ :=
  Iff.rfl

/-- Any tuple satisfying `IsBigMAbsLinearized U y z w ξ` satisfies `0 ≤ w`. -/
theorem IsBigMAbsLinearized.nonneg {U y z w ξ : ℝ} (h : IsBigMAbsLinearized U y z w ξ) :
    0 ≤ w :=
  h.2.2.2.2.1

/-- Any tuple satisfying `IsBigMAbsLinearized U y z w ξ` satisfies `IsBinary ξ`. -/
theorem IsBigMAbsLinearized.isBinary_xi {U y z w ξ : ℝ} (h : IsBigMAbsLinearized U y z w ξ) :
    IsBinary ξ :=
  h.2.2.2.2.2

/-- Any tuple satisfying `IsBigMAbsLinearized U y z w ξ` forces `w = |y - z|` regardless of `U`. -/
theorem IsBigMAbsLinearized.eq_abs {U y z w ξ : ℝ} (h : IsBigMAbsLinearized U y z w ξ) :
    w = |y - z| := by
  rcases h with ⟨h1, h2, h3, h4, _, rfl | rfl⟩
  · exact le_antisymm ((show w ≤ -(y - z) by linarith only [h3]).trans (neg_le_abs (y - z)))
      (abs_le'.mpr ⟨h2, by linarith only [h4]⟩)
  · exact le_antisymm ((show w ≤ y - z by linarith only [h1]).trans (le_abs_self (y - z)))
      (abs_le'.mpr ⟨h2, by linarith only [h4]⟩)

/-- A binary indicator `ξ` satisfying `IsBigMAbsLinearized U y z w ξ` exists if and only if
`w = |y - z|` and `2 * |y - z| ≤ U`. -/
theorem exists_xi_isBigMAbsLinearized_iff {U y z w : ℝ} :
    (∃ ξ, IsBigMAbsLinearized U y z w ξ) ↔ w = |y - z| ∧ 2 * |y - z| ≤ U := by
  constructor
  · rintro ⟨ξ, h⟩
    have hw : w = |y - z| := h.eq_abs
    rcases h with ⟨h1, _, h3, _, _, rfl | rfl⟩
    · have habs : |y - z| = -(y - z) := le_antisymm (by linarith only [hw, h3]) (neg_le_abs _)
      exact ⟨hw, by linarith only [hw, h1, habs]⟩
    · have habs : |y - z| = y - z := le_antisymm (by linarith only [hw, h1]) (le_abs_self _)
      exact ⟨hw, by linarith only [hw, h3, habs]⟩
  · rintro ⟨rfl, hU⟩
    by_cases hsign : 0 ≤ y - z
    · rw [abs_of_nonneg hsign] at hU ⊢
      exact ⟨1, isBigMAbsLinearized_iff.mpr ⟨by linarith only, le_rfl, by linarith only [hU],
        by linarith only [hsign], hsign, Or.inr rfl⟩⟩
    · push Not at hsign
      rw [abs_of_neg hsign] at hU ⊢
      exact ⟨0, isBigMAbsLinearized_iff.mpr ⟨by linarith only [hU], by linarith only [hsign],
        by linarith only, by linarith only, by linarith only [hsign], Or.inl rfl⟩⟩

/-- Explicit indicator witness for `IsBigMAbsLinearized` when `2 * |y - z| ≤ U`. -/
theorem isBigMAbsLinearized_indicator {U y z : ℝ} (hU : 2 * |y - z| ≤ U) :
    IsBigMAbsLinearized U y z |y - z| (if 0 ≤ y - z then 1 else 0) := by
  rw [isBigMAbsLinearized_iff]
  by_cases h : 0 ≤ y - z
  · rw [ite_eq_left_iff.mpr fun hnot ↦ absurd h hnot]
    rw [abs_of_nonneg h] at hU ⊢
    exact ⟨by linarith only, le_rfl, by linarith only [hU], by linarith only [h], h, Or.inr rfl⟩
  · rw [ite_eq_right_iff.mpr fun hle ↦ absurd hle h]
    push Not at h
    rw [abs_of_neg h] at hU ⊢
    exact ⟨by linarith only [hU], by linarith only [h], by linarith only, by linarith only,
      by linarith only [h], Or.inl rfl⟩

end Optimization
