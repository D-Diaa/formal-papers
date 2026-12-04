module

public import PaperLib.Optimization.BigM.IntervalIndicator
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Basic

import Mathlib.Tactic.Linarith

/-!
# Binary-Complementarity Linearization of Bounded Absolute Differences

Reusable mixed-integer linear programming (MILP) infrastructure for exact linearization of
`|ρ - lam|` and weighted sums over `[0, 1]²` (and more generally whenever
`|ρ - lam| ≤ 1`) via binary branching `entry ∈ {0, 1}` and complementary directional
slacks `νPos, νNeg ∈ [0, 1]`.

## Main declarations

- **Linearized absolute difference**: `Optimization.IsAbsDiffLinearized`,
  `Optimization.isAbsDiffLinearized_def`, `Optimization.isAbsDiffLinearized_iff`,
  `Optimization.isAbsDiffLinearized_swap_iff`,
  `Optimization.IsAbsDiffLinearized.eq_zero_of_entry_eq_zero`,
  `Optimization.IsAbsDiffLinearized.eq_zero_of_entry_eq_one`,
  `Optimization.IsAbsDiffLinearized.mul_eq_zero`,
  `Optimization.IsAbsDiffLinearized.eq_max_zero`,
  `Optimization.IsAbsDiffLinearized.add_eq_abs`,
  `Optimization.IsAbsDiffLinearized.abs_sub_le_one`,
  `Optimization.IsAbsDiffLinearized.entry_eq_zero_of_lt`,
  `Optimization.IsAbsDiffLinearized.entry_eq_one_of_lt`.
- **Existence and exact inequality/equality equivalences**:
  `Optimization.exists_isAbsDiffLinearized_of_abs_sub_le_one`,
  `Optimization.exists_isAbsDiffLinearized_iff`,
  `Optimization.exists_isAbsDiffLinearized`,
  `Optimization.mul_abs_sub_ge_iff_exists`,
  `Optimization.mul_abs_sub_le_iff_exists`,
  `Optimization.mul_abs_sub_eq_iff_exists`.
- **Finite-sum linearizations**:
  `Optimization.sum_mul_abs_sub_eq_of_isAbsDiffLinearized`,
  `Optimization.finset_sum_mul_abs_sub_ge_iff_exists`,
  `Optimization.sum_mul_abs_sub_ge_iff_exists`,
  `Optimization.sum_mul_mul_abs_sub_ge_iff_exists`,
  `Optimization.sum_mul_abs_sub_le_iff_exists`,
  `Optimization.sum_mul_abs_sub_eq_iff_exists`.
-/

public section

namespace Optimization

/-! ### Binary-complementarity linearization of `|ρ - lam|` -/

section AbsDiffLinearized

/-- MILP linearization of `|ρ - lam|` for `ρ, lam ∈ [0, 1]` using a binary branch selector
`entry ∈ {0, 1}` and bounded complementary slacks `νPos, νNeg ∈ [0, 1]`:
`ρ - lam = νPos - νNeg`, `νPos ≤ 1 - entry`, and `νNeg ≤ entry`. -/
@[expose]
def IsAbsDiffLinearized (ρ lam entry νPos νNeg : ℝ) : Prop :=
  IsBinary entry ∧ 0 ≤ νPos ∧ νPos ≤ 1 ∧ 0 ≤ νNeg ∧ νNeg ≤ 1 ∧
    ρ - lam = νPos - νNeg ∧ νPos ≤ 1 - entry ∧ νNeg ≤ entry

lemma isAbsDiffLinearized_def (ρ lam entry νPos νNeg : ℝ) :
    IsAbsDiffLinearized ρ lam entry νPos νNeg =
      (IsBinary entry ∧ 0 ≤ νPos ∧ νPos ≤ 1 ∧ 0 ≤ νNeg ∧ νNeg ≤ 1 ∧
        ρ - lam = νPos - νNeg ∧ νPos ≤ 1 - entry ∧ νNeg ≤ entry) := rfl

lemma isAbsDiffLinearized_iff (ρ lam entry νPos νNeg : ℝ) :
    IsAbsDiffLinearized ρ lam entry νPos νNeg ↔
      IsBinary entry ∧ 0 ≤ νPos ∧ νPos ≤ 1 ∧ 0 ≤ νNeg ∧ νNeg ≤ 1 ∧
        ρ - lam = νPos - νNeg ∧ νPos ≤ 1 - entry ∧ νNeg ≤ entry := Iff.rfl

/-- Swapping `(ρ, lam)` reverses the directional slacks and complements `entry ↦ 1 - entry`. -/
theorem isAbsDiffLinearized_swap_iff (ρ lam entry νPos νNeg : ℝ) :
    IsAbsDiffLinearized lam ρ (1 - entry) νNeg νPos ↔
      IsAbsDiffLinearized ρ lam entry νPos νNeg := by
  simp only [isAbsDiffLinearized_iff, sub_sub_cancel]
  constructor
  · rintro ⟨hent, hneg0, hneg1, hpos0, hpos1, hdiff, hle1, hle0⟩
    have hent' : IsBinary entry := by simpa using hent.one_sub
    exact ⟨hent', hpos0, hpos1, hneg0, hneg1, by linarith, hle0, hle1⟩
  · rintro ⟨hent, hpos0, hpos1, hneg0, hneg1, hdiff, hle0, hle1⟩
    exact ⟨hent.one_sub, hneg0, hneg1, hpos0, hpos1, by linarith, hle1, hle0⟩

/-- When `entry = 0`, the negative slack vanishes (`νNeg = 0`) and `νPos = ρ - lam`. -/
theorem IsAbsDiffLinearized.eq_zero_of_entry_eq_zero {ρ lam entry νPos νNeg : ℝ}
    (h : IsAbsDiffLinearized ρ lam entry νPos νNeg) (h0 : entry = 0) :
    νNeg = 0 ∧ νPos = ρ - lam := by
  obtain ⟨_, _, _, hneg0, _, hdiff, _, hle⟩ := (isAbsDiffLinearized_iff _ _ _ _ _).mp h
  rw [h0] at hle
  have hneg : νNeg = 0 := le_antisymm hle hneg0
  exact ⟨hneg, by linarith⟩

/-- When `entry = 1`, the positive slack vanishes (`νPos = 0`) and `νNeg = lam - ρ`. -/
theorem IsAbsDiffLinearized.eq_zero_of_entry_eq_one {ρ lam entry νPos νNeg : ℝ}
    (h : IsAbsDiffLinearized ρ lam entry νPos νNeg) (h1 : entry = 1) :
    νPos = 0 ∧ νNeg = lam - ρ := by
  obtain ⟨_, hpos0, _, _, _, hdiff, hle, _⟩ := (isAbsDiffLinearized_iff _ _ _ _ _).mp h
  rw [h1, sub_self] at hle
  have hpos : νPos = 0 := le_antisymm hle hpos0
  exact ⟨hpos, by linarith⟩

/-- Complementarity of the directional slacks: `νPos * νNeg = 0`. -/
theorem IsAbsDiffLinearized.mul_eq_zero {ρ lam entry νPos νNeg : ℝ}
    (h : IsAbsDiffLinearized ρ lam entry νPos νNeg) :
    νPos * νNeg = 0 := by
  rcases (isBinary_iff entry).mp h.1 with rfl | rfl
  · rw [(h.eq_zero_of_entry_eq_zero rfl).1, mul_zero]
  · rw [(h.eq_zero_of_entry_eq_one rfl).1, zero_mul]

/-- Explicit positive-part and negative-part identification:
`νPos = max (ρ - lam) 0` and `νNeg = max (lam - ρ) 0`. -/
theorem IsAbsDiffLinearized.eq_max_zero {ρ lam entry νPos νNeg : ℝ}
    (h : IsAbsDiffLinearized ρ lam entry νPos νNeg) :
    νPos = max (ρ - lam) 0 ∧ νNeg = max (lam - ρ) 0 := by
  obtain ⟨hent, hpos0, _, hneg0, _, _⟩ := (isAbsDiffLinearized_iff _ _ _ _ _).mp h
  rcases (isBinary_iff entry).mp hent with rfl | rfl
  · obtain ⟨rfl, rfl⟩ := h.eq_zero_of_entry_eq_zero rfl
    exact ⟨(max_eq_left hpos0).symm, (max_eq_right (by linarith)).symm⟩
  · obtain ⟨rfl, rfl⟩ := h.eq_zero_of_entry_eq_one rfl
    exact ⟨(max_eq_right (by linarith)).symm, (max_eq_left hneg0).symm⟩

/-- Exact absolute-value reconstruction: `νPos + νNeg = |ρ - lam|` for any feasible tuple. -/
theorem IsAbsDiffLinearized.add_eq_abs {ρ lam entry νPos νNeg : ℝ}
    (h : IsAbsDiffLinearized ρ lam entry νPos νNeg) :
    νPos + νNeg = |ρ - lam| := by
  obtain ⟨hent, hpos0, _, hneg0, _, _⟩ := (isAbsDiffLinearized_iff _ _ _ _ _).mp h
  rcases (isBinary_iff entry).mp hent with rfl | rfl
  · obtain ⟨rfl, rfl⟩ := h.eq_zero_of_entry_eq_zero rfl
    rw [add_zero, abs_of_nonneg hpos0]
  · obtain ⟨rfl, rfl⟩ := h.eq_zero_of_entry_eq_one rfl
    rw [zero_add, ← abs_neg, neg_sub, abs_of_nonneg hneg0]

/-- Any feasible `IsAbsDiffLinearized` tuple enforces `|ρ - lam| ≤ 1`. -/
theorem IsAbsDiffLinearized.abs_sub_le_one {ρ lam entry νPos νNeg : ℝ}
    (h : IsAbsDiffLinearized ρ lam entry νPos νNeg) :
    |ρ - lam| ≤ 1 := by
  rw [← h.add_eq_abs]
  linarith [h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2]

/-- If `lam < ρ`, any feasible `IsAbsDiffLinearized` tuple forces `entry = 0`. -/
theorem IsAbsDiffLinearized.entry_eq_zero_of_lt {ρ lam entry νPos νNeg : ℝ}
    (h : IsAbsDiffLinearized ρ lam entry νPos νNeg) (hlt : lam < ρ) :
    entry = 0 := by
  refine h.1.eq_zero_of_ne_one fun h1 ↦ ?_
  obtain ⟨_, hneg⟩ := h.eq_zero_of_entry_eq_one h1
  linarith [h.2.2.2.1]

/-- If `ρ < lam`, any feasible `IsAbsDiffLinearized` tuple forces `entry = 1`. -/
theorem IsAbsDiffLinearized.entry_eq_one_of_lt {ρ lam entry νPos νNeg : ℝ}
    (h : IsAbsDiffLinearized ρ lam entry νPos νNeg) (hlt : ρ < lam) :
    entry = 1 := by
  refine h.1.eq_one_of_ne_zero fun h0 ↦ ?_
  obtain ⟨_, hpos⟩ := h.eq_zero_of_entry_eq_zero h0
  linarith [h.2.1]

end AbsDiffLinearized

/-! ### Existence, single-term equivalence, and finite-sum linearizations -/

section ExistenceAndSums

private lemma abs_sub_le_one_of_mem_Icc {ρ lam : ℝ}
    (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    |ρ - lam| ≤ 1 :=
  abs_le.mpr ⟨by linarith [hρ.1, hlam.2], by linarith [hρ.2, hlam.1]⟩

/-- Completeness on `|ρ - lam| ≤ 1`: there exist `entry, νPos, νNeg` satisfying
`IsAbsDiffLinearized ρ lam entry νPos νNeg`. -/
theorem exists_isAbsDiffLinearized_of_abs_sub_le_one {ρ lam : ℝ} (h : |ρ - lam| ≤ 1) :
    ∃ entry νPos νNeg, IsAbsDiffLinearized ρ lam entry νPos νNeg := by
  obtain ⟨hlo, hhi⟩ := abs_le.mp h
  rcases le_total lam ρ with hle | hle
  · refine ⟨0, ρ - lam, 0, isBinary_zero, by linarith, by linarith, le_rfl, zero_le_one,
      by linarith, by linarith, le_rfl⟩
  · refine ⟨1, 0, lam - ρ, isBinary_one, le_rfl, zero_le_one, by linarith, by linarith,
      by linarith, by linarith, by linarith⟩

/-- Exact feasibility characterization: `(∃ entry νPos νNeg, IsAbsDiffLinearized ρ lam ...)`
holds if and only if `|ρ - lam| ≤ 1`. -/
theorem exists_isAbsDiffLinearized_iff (ρ lam : ℝ) :
    (∃ entry νPos νNeg, IsAbsDiffLinearized ρ lam entry νPos νNeg) ↔ |ρ - lam| ≤ 1 :=
  ⟨fun ⟨_, _, _, h⟩ ↦ h.abs_sub_le_one, exists_isAbsDiffLinearized_of_abs_sub_le_one⟩

/-- Completeness on `[0, 1]²`: for `ρ, lam ∈ [0, 1]`, there exist `entry, νPos, νNeg` satisfying
`IsAbsDiffLinearized ρ lam entry νPos νNeg`. -/
theorem exists_isAbsDiffLinearized {ρ lam : ℝ}
    (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    ∃ entry νPos νNeg, IsAbsDiffLinearized ρ lam entry νPos νNeg :=
  exists_isAbsDiffLinearized_of_abs_sub_le_one (abs_sub_le_one_of_mem_Icc hρ hlam)

/-- Single-term lower-bound MILP reformulation for `ρ, lam ∈ [0, 1]`:
`α ≤ μ * |ρ - lam|` holds if and only if there exist `entry, νPos, νNeg` satisfying
`IsAbsDiffLinearized ρ lam entry νPos νNeg` and `α ≤ μ * (νPos + νNeg)`. -/
theorem mul_abs_sub_ge_iff_exists {ρ lam μ α : ℝ}
    (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    α ≤ μ * |ρ - lam| ↔
      ∃ entry νPos νNeg, IsAbsDiffLinearized ρ lam entry νPos νNeg ∧ α ≤ μ * (νPos + νNeg) := by
  constructor
  · intro hα
    obtain ⟨entry, νPos, νNeg, hlin⟩ := exists_isAbsDiffLinearized hρ hlam
    exact ⟨entry, νPos, νNeg, hlin, by rwa [hlin.add_eq_abs]⟩
  · rintro ⟨entry, νPos, νNeg, hlin, hα⟩
    rwa [← hlin.add_eq_abs]

/-- Single-term upper-bound MILP reformulation for `ρ, lam ∈ [0, 1]`. -/
theorem mul_abs_sub_le_iff_exists {ρ lam μ α : ℝ}
    (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    μ * |ρ - lam| ≤ α ↔
      ∃ entry νPos νNeg, IsAbsDiffLinearized ρ lam entry νPos νNeg ∧ μ * (νPos + νNeg) ≤ α := by
  constructor
  · intro hα
    obtain ⟨entry, νPos, νNeg, hlin⟩ := exists_isAbsDiffLinearized hρ hlam
    exact ⟨entry, νPos, νNeg, hlin, by rwa [hlin.add_eq_abs]⟩
  · rintro ⟨entry, νPos, νNeg, hlin, hα⟩
    rwa [← hlin.add_eq_abs]

/-- Single-term equality MILP reformulation for `ρ, lam ∈ [0, 1]`. -/
theorem mul_abs_sub_eq_iff_exists {ρ lam μ α : ℝ}
    (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    μ * |ρ - lam| = α ↔
      ∃ entry νPos νNeg, IsAbsDiffLinearized ρ lam entry νPos νNeg ∧ μ * (νPos + νNeg) = α := by
  constructor
  · intro hα
    obtain ⟨entry, νPos, νNeg, hlin⟩ := exists_isAbsDiffLinearized hρ hlam
    exact ⟨entry, νPos, νNeg, hlin, by rwa [hlin.add_eq_abs]⟩
  · rintro ⟨entry, νPos, νNeg, hlin, hα⟩
    rwa [← hlin.add_eq_abs]

/-- Unconditional weighted finite-sum identity for any `IsAbsDiffLinearized` family. -/
theorem sum_mul_abs_sub_eq_of_isAbsDiffLinearized {ι : Type*} (s : Finset ι)
    (w μ ρ lam entry νPos νNeg : ι → ℝ)
    (h : ∀ i ∈ s, IsAbsDiffLinearized (ρ i) (lam i) (entry i) (νPos i) (νNeg i)) :
    ∑ i ∈ s, w i * (μ i * (νPos i + νNeg i)) = ∑ i ∈ s, w i * (μ i * |ρ i - lam i|) :=
  Finset.sum_congr rfl fun i hi ↦ by rw [(h i hi).add_eq_abs]

/-- Finset-level weighted finite-sum lower-bound MILP reformulation for `ρ i, lam i ∈ [0, 1]`. -/
theorem finset_sum_mul_abs_sub_ge_iff_exists {ι : Type*} (s : Finset ι)
    (w μ ρ lam : ι → ℝ) (α : ℝ)
    (hρ : ∀ i ∈ s, ρ i ∈ Set.Icc (0 : ℝ) 1) (hlam : ∀ i ∈ s, lam i ∈ Set.Icc (0 : ℝ) 1) :
    α ≤ ∑ i ∈ s, w i * (μ i * |ρ i - lam i|) ↔
      ∃ entry νPos νNeg : ι → ℝ,
        (∀ i ∈ s, IsAbsDiffLinearized (ρ i) (lam i) (entry i) (νPos i) (νNeg i)) ∧
          α ≤ ∑ i ∈ s, w i * (μ i * (νPos i + νNeg i)) := by
  classical
  constructor
  · intro hα
    let entry : ι → ℝ := fun i ↦ if ρ i < lam i then 1 else 0
    let νPos : ι → ℝ := fun i ↦ if ρ i < lam i then 0 else ρ i - lam i
    let νNeg : ι → ℝ := fun i ↦ if ρ i < lam i then lam i - ρ i else 0
    have hlin : ∀ i ∈ s, IsAbsDiffLinearized (ρ i) (lam i) (entry i) (νPos i) (νNeg i) := by
      intro i hi
      obtain ⟨hlo, hhi⟩ := abs_le.mp (abs_sub_le_one_of_mem_Icc (hρ i hi) (hlam i hi))
      dsimp only [entry, νPos, νNeg]
      split_ifs with hlt
      · exact ⟨isBinary_one, le_rfl, zero_le_one, by linarith, by linarith, by linarith,
          by linarith, by linarith⟩
      · exact ⟨isBinary_zero, by linarith, by linarith, le_rfl, zero_le_one, by linarith,
          by linarith, le_rfl⟩
    refine ⟨entry, νPos, νNeg, hlin, ?_⟩
    rwa [sum_mul_abs_sub_eq_of_isAbsDiffLinearized s w μ ρ lam entry νPos νNeg hlin]
  · rintro ⟨entry, νPos, νNeg, hlin, hα⟩
    rwa [← sum_mul_abs_sub_eq_of_isAbsDiffLinearized s w μ ρ lam entry νPos νNeg hlin]

/-- Finite-sum lower-bound MILP reformulation over an arbitrary finite index `[Fintype ι]` for
weights `w : ι → ℝ`, coefficients `μ : ι → ℝ`, and variables `ρ, lam : ι → ℝ` in `[0, 1]`. -/
theorem sum_mul_abs_sub_ge_iff_exists {ι : Type*} [Fintype ι]
    (w μ ρ lam : ι → ℝ) (α : ℝ)
    (hρ : ∀ i, ρ i ∈ Set.Icc (0 : ℝ) 1) (hlam : ∀ i, lam i ∈ Set.Icc (0 : ℝ) 1) :
    α ≤ ∑ i : ι, w i * (μ i * |ρ i - lam i|) ↔
      ∃ entry νPos νNeg : ι → ℝ,
        (∀ i, IsAbsDiffLinearized (ρ i) (lam i) (entry i) (νPos i) (νNeg i)) ∧
          α ≤ ∑ i : ι, w i * (μ i * (νPos i + νNeg i)) := by
  simpa using finset_sum_mul_abs_sub_ge_iff_exists Finset.univ w μ ρ lam α
    (fun i _ ↦ hρ i) (fun i _ ↦ hlam i)

/-- Left-associated variant of `sum_mul_abs_sub_ge_iff_exists`. -/
theorem sum_mul_mul_abs_sub_ge_iff_exists {ι : Type*} [Fintype ι]
    (w μ ρ lam : ι → ℝ) (α : ℝ)
    (hρ : ∀ i, ρ i ∈ Set.Icc (0 : ℝ) 1) (hlam : ∀ i, lam i ∈ Set.Icc (0 : ℝ) 1) :
    α ≤ ∑ i : ι, w i * μ i * |ρ i - lam i| ↔
      ∃ entry νPos νNeg : ι → ℝ,
        (∀ i, IsAbsDiffLinearized (ρ i) (lam i) (entry i) (νPos i) (νNeg i)) ∧
          α ≤ ∑ i : ι, w i * μ i * (νPos i + νNeg i) := by
  simp only [mul_assoc]
  exact sum_mul_abs_sub_ge_iff_exists w μ ρ lam α hρ hlam

/-- Finite-sum upper-bound MILP reformulation over `[Fintype ι]` for `ρ, lam` in `[0, 1]`. -/
theorem sum_mul_abs_sub_le_iff_exists {ι : Type*} [Fintype ι]
    (w μ ρ lam : ι → ℝ) (α : ℝ)
    (hρ : ∀ i, ρ i ∈ Set.Icc (0 : ℝ) 1) (hlam : ∀ i, lam i ∈ Set.Icc (0 : ℝ) 1) :
    ∑ i : ι, w i * (μ i * |ρ i - lam i|) ≤ α ↔
      ∃ entry νPos νNeg : ι → ℝ,
        (∀ i, IsAbsDiffLinearized (ρ i) (lam i) (entry i) (νPos i) (νNeg i)) ∧
          ∑ i : ι, w i * (μ i * (νPos i + νNeg i)) ≤ α := by
  have hneg := sum_mul_abs_sub_ge_iff_exists (fun i ↦ -w i) μ ρ lam (-α) hρ hlam
  simp only [neg_mul, Finset.sum_neg_distrib, neg_le_neg_iff] at hneg
  exact hneg

/-- Finite-sum equality MILP reformulation over `[Fintype ι]` for `ρ, lam` in `[0, 1]`. -/
theorem sum_mul_abs_sub_eq_iff_exists {ι : Type*} [Fintype ι]
    (w μ ρ lam : ι → ℝ) (α : ℝ)
    (hρ : ∀ i, ρ i ∈ Set.Icc (0 : ℝ) 1) (hlam : ∀ i, lam i ∈ Set.Icc (0 : ℝ) 1) :
    ∑ i : ι, w i * (μ i * |ρ i - lam i|) = α ↔
      ∃ entry νPos νNeg : ι → ℝ,
        (∀ i, IsAbsDiffLinearized (ρ i) (lam i) (entry i) (νPos i) (νNeg i)) ∧
          ∑ i : ι, w i * (μ i * (νPos i + νNeg i)) = α := by
  constructor
  · intro hα
    obtain ⟨entry, νPos, νNeg, hlin, _⟩ :=
      (sum_mul_abs_sub_le_iff_exists w μ ρ lam α hρ hlam).mp hα.le
    refine ⟨entry, νPos, νNeg, hlin, ?_⟩
    rw [sum_mul_abs_sub_eq_of_isAbsDiffLinearized Finset.univ w μ ρ lam entry νPos νNeg
      (fun i _ ↦ hlin i)]
    exact hα
  · rintro ⟨entry, νPos, νNeg, hlin, hα⟩
    rwa [← sum_mul_abs_sub_eq_of_isAbsDiffLinearized Finset.univ w μ ρ lam entry νPos νNeg
      (fun i _ ↦ hlin i)]

end ExistenceAndSums

end Optimization
