module

public import PaperLib.NumberTheory.Additive.CompleteSequence.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Floor-Scaled Sequences and Brown Gap Functions

This module develops the theory of floor-scaled sequences of natural numbers,
complete and strongly complete scaling parameter sets, and integer and real Brown gap functions
together with their fractional-part identity, positivity equivalence, recurrence, and positive
perturbation bounds.

## Main declarations

- `PaperLib.Nat.floorScaleSeq`, `PaperLib.Nat.floorScaleSeq_def`,
  `PaperLib.Nat.floorScaleSeq_apply`, `PaperLib.Nat.natCast_floorScaleSeq_eq_floor`: the
  floor-scaled sequence `n ↦ ⌊α * (s n : ℝ)⌋₊` and its bridge to `Int.floor` for nonnegative
  scaling parameters `0 ≤ α`.
- `PaperLib.Nat.completeScaleSet`, `PaperLib.Nat.completeScaleSet_def`,
  `PaperLib.Nat.mem_completeScaleSet_iff`, `PaperLib.Nat.stronglyCompleteScaleSet`,
  `PaperLib.Nat.stronglyCompleteScaleSet_def`, `PaperLib.Nat.mem_stronglyCompleteScaleSet_iff`:
  the complete scaling set `U_S` and strongly complete scaling set `V_S` of positive real
  parameters.
- `PaperLib.Nat.floorScaleSeq_monotone`, `PaperLib.Nat.floorScaleSeq_mono_scale`,
  `PaperLib.Nat.floorScaleSeq_eq_one_of_mem_Ico`, `PaperLib.Nat.floorScaleSeq_eq_zero_of_lt_inv`,
  `PaperLib.Nat.stronglyCompleteScaleSet_subset_completeScaleSet`,
  `PaperLib.Nat.floorScaleSeq_shift`, `PaperLib.Nat.stronglyCompleteScaleSet_shift_subset`,
  `PaperLib.Nat.completeScaleSet_shift_subset`,
  `PaperLib.Nat.mem_stronglyCompleteScaleSet_iff_shift_one_of_eq_zero`,
  `PaperLib.Nat.mem_completeScaleSet_iff_shift_one_of_eq_zero`: monotonicity, threshold evaluation,
  and tail-shift closure properties of floor-scaled sequences and their scaling sets.
- `PaperLib.Nat.brownGapInt`, `PaperLib.Nat.brownGapInt_def`, `PaperLib.Nat.brownGapInt_zero`,
  `PaperLib.Nat.brownGapReal`, `PaperLib.Nat.brownGapReal_def`, `PaperLib.Nat.brownGapReal_zero`,
  `PaperLib.Nat.brownGapReal_zero_inv`: integer and real Brown gap functions `H_j(x)` and
  `Φ_j(x)` and their index-zero evaluations.
- `PaperLib.Nat.brownGapReal_eq_brownGapInt_add_one_sub_fract`,
  `PaperLib.Nat.brownGapInt_lt_brownGapReal`, `PaperLib.Nat.brownGapReal_le_brownGapInt_add_one`,
  `PaperLib.Nat.brownGapReal_pos_iff_brownGapInt_nonneg`,
  `PaperLib.Nat.brownGapInt_nonneg_iff_floor_le`,
  `PaperLib.Nat.brownGapReal_pos_iff_floorScaleSeq_le`, `PaperLib.Nat.brownGapInt_succ`,
  `PaperLib.Nat.isStronglyCompleteSeq_floorScaleSeq_iff_brownGapReal_pos`: fractional-part
  decomposition, positivity equivalences, recurrence, and characterization of strong completeness
  of `floorScaleSeq s x` via Brown's criterion.
- `PaperLib.Nat.brownGapReal_sub_mul_le_brownGapReal_add`,
  `PaperLib.Nat.brownGapReal_add_pos_of_ge_div`,
  `PaperLib.Nat.floorScaleSeq_add_le_one_add_sum_of_brownGapReal_ge_div`: positive perturbation
  lower bounds and positivity preservation for `brownGapReal`.
- `PaperLib.Nat.one_mem_stronglyCompleteScaleSet_two_pow`,
  `PaperLib.Nat.one_mem_completeScaleSet_two_pow`,
  `PaperLib.Nat.one_half_mem_stronglyCompleteScaleSet_two_pow_succ`,
  `PaperLib.Nat.one_notMem_completeScaleSet_two_pow_succ`,
  `PaperLib.Nat.one_notMem_stronglyCompleteScaleSet_three_pow`: positive and negative witnesses for
  `completeScaleSet` and `stronglyCompleteScaleSet`.

## References

- J. L. Brown, *Note on Complete Sequences of Integers*, Amer. Math. Monthly **68** (1961), no. 6,
  557, `doi:10.2307/2311150`.
- R. L. Graham, *Complete sequences of polynomial values*, Duke Math. J. **31** (1964), no. 2,
  `doi:10.1215/s0012-7094-64-03126-6`.
- J. Folkman, *On the Representation of Integers as Sums of Distinct Terms from a Fixed Sequence*,
  Canad. J. Math. **18** (1966), 643–655, `doi:10.4153/cjm-1966-065-2`.
- H. Halberstam and K. F. Roth, *Sequences*, Springer, 1983, ISBN `978-0-387-90801-4`,
  `doi:10.1007/978-1-4613-8227-0`.
- M. B. Nathanson, *Additive Number Theory*, Springer, 1996, ISBN `9781441928481`,
  `doi:10.1007/978-1-4757-3845-2`.
-/

public section

namespace PaperLib.Nat

/-! ### 1. Floor-Scaled Sequences and Scaling Parameter Sets -/

/-- The floor-scaled sequence `n ↦ ⌊α * (s n : ℝ)⌋₊` associated with `s : ℕ → ℕ` and `α : ℝ`. -/
@[expose] noncomputable def floorScaleSeq (s : ℕ → ℕ) (α : ℝ) : ℕ → ℕ :=
  fun n ↦ ⌊α * (s n : ℝ)⌋₊

/-- Definitional equality for `PaperLib.Nat.floorScaleSeq`. -/
theorem floorScaleSeq_def (s : ℕ → ℕ) (α : ℝ) :
    floorScaleSeq s α = fun n ↦ ⌊α * (s n : ℝ)⌋₊ :=
  rfl

/-- Termwise evaluation of `PaperLib.Nat.floorScaleSeq`. -/
@[grind =]
theorem floorScaleSeq_apply (s : ℕ → ℕ) (α : ℝ) (n : ℕ) :
    floorScaleSeq s α n = ⌊α * (s n : ℝ)⌋₊ :=
  rfl

/-- For nonnegative scaling parameters `0 ≤ α`, the integer cast of `floorScaleSeq s α n` agrees
with the integer floor `⌊α * (s n : ℝ)⌋`. -/
theorem natCast_floorScaleSeq_eq_floor {s : ℕ → ℕ} {α : ℝ} (hα : 0 ≤ α) (n : ℕ) :
    ((floorScaleSeq s α n : ℕ) : ℤ) = ⌊α * (s n : ℝ)⌋ :=
  Int.natCast_floor_eq_floor (mul_nonneg hα (Nat.cast_nonneg (s n)))

/-- The complete scaling set `{α : ℝ | 0 < α ∧ IsCompleteSeq (floorScaleSeq s α)}` of a sequence
`s : ℕ → ℕ`. -/
@[expose] def completeScaleSet (s : ℕ → ℕ) : Set ℝ :=
  {α : ℝ | 0 < α ∧ IsCompleteSeq (floorScaleSeq s α)}

/-- Definitional equality for `PaperLib.Nat.completeScaleSet`. -/
theorem completeScaleSet_def (s : ℕ → ℕ) :
    completeScaleSet s = {α : ℝ | 0 < α ∧ IsCompleteSeq (floorScaleSeq s α)} :=
  rfl

/-- Membership characterization for `PaperLib.Nat.completeScaleSet`. -/
@[simp, grind =]
theorem mem_completeScaleSet_iff {s : ℕ → ℕ} {α : ℝ} :
    α ∈ completeScaleSet s ↔ 0 < α ∧ IsCompleteSeq (floorScaleSeq s α) :=
  Iff.rfl

/-- The strongly complete scaling set
`{α : ℝ | 0 < α ∧ IsStronglyCompleteSeq (floorScaleSeq s α)}` of a sequence `s : ℕ → ℕ`. -/
@[expose] def stronglyCompleteScaleSet (s : ℕ → ℕ) : Set ℝ :=
  {α : ℝ | 0 < α ∧ IsStronglyCompleteSeq (floorScaleSeq s α)}

/-- Definitional equality for `PaperLib.Nat.stronglyCompleteScaleSet`. -/
theorem stronglyCompleteScaleSet_def (s : ℕ → ℕ) :
    stronglyCompleteScaleSet s = {α : ℝ | 0 < α ∧ IsStronglyCompleteSeq (floorScaleSeq s α)} :=
  rfl

/-- Membership characterization for `PaperLib.Nat.stronglyCompleteScaleSet`. -/
@[simp, grind =]
theorem mem_stronglyCompleteScaleSet_iff {s : ℕ → ℕ} {α : ℝ} :
    α ∈ stronglyCompleteScaleSet s ↔ 0 < α ∧ IsStronglyCompleteSeq (floorScaleSeq s α) :=
  Iff.rfl

/-! ### 2. Basic Properties of Floor-Scaled Sequences and Scaling Sets -/

/-- If `s : ℕ → ℕ` is monotone and `0 ≤ α`, then `floorScaleSeq s α` is monotone. -/
theorem floorScaleSeq_monotone {s : ℕ → ℕ} {α : ℝ} (hs : Monotone s) (hα : 0 ≤ α) :
    Monotone (floorScaleSeq s α) := by
  intro m n hmn
  exact Nat.floor_mono (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hs hmn)) hα)

/-- For every fixed index `n : ℕ`, `floorScaleSeq s α n` is monotone in the scaling parameter
`α : ℝ`. -/
theorem floorScaleSeq_mono_scale (s : ℕ → ℕ) {α β : ℝ} (hαβ : α ≤ β) (n : ℕ) :
    floorScaleSeq s α n ≤ floorScaleSeq s β n :=
  Nat.floor_mono (mul_le_mul_of_nonneg_right hαβ (Nat.cast_nonneg (s n)))

/-- If `0 < s i` and `1 / (s i : ℝ) ≤ α < 2 / (s i : ℝ)`, then `floorScaleSeq s α i = 1`. -/
theorem floorScaleSeq_eq_one_of_mem_Ico {s : ℕ → ℕ} {α : ℝ} {i : ℕ} (hsi : 0 < s i)
    (hlo : 1 / (s i : ℝ) ≤ α) (hhi : α < 2 / (s i : ℝ)) :
    floorScaleSeq s α i = 1 := by
  have hsi_real : (0 : ℝ) < s i := Nat.cast_pos.mpr hsi
  rw [floorScaleSeq_apply, Nat.floor_eq_iff' one_ne_zero, Nat.cast_one]
  refine ⟨?_, ?_⟩
  · exact (div_le_iff₀ hsi_real).mp hlo
  · have hlt : α * (s i : ℝ) < 2 := (lt_div_iff₀ hsi_real).mp hhi
    linarith

/-- If `0 < s i` and `α < 1 / (s i : ℝ)`, then `floorScaleSeq s α i = 0`. -/
theorem floorScaleSeq_eq_zero_of_lt_inv {s : ℕ → ℕ} {α : ℝ} {i : ℕ} (hsi : 0 < s i)
    (hhi : α < 1 / (s i : ℝ)) :
    floorScaleSeq s α i = 0 := by
  have hsi_real : (0 : ℝ) < s i := Nat.cast_pos.mpr hsi
  rw [floorScaleSeq_apply, Nat.floor_eq_zero]
  exact (lt_div_iff₀ hsi_real).mp hhi

/-- Every strongly complete scaling parameter is also a complete scaling parameter. -/
theorem stronglyCompleteScaleSet_subset_completeScaleSet (s : ℕ → ℕ) :
    stronglyCompleteScaleSet s ⊆ completeScaleSet s :=
  fun _ ⟨hα, hstrong⟩ ↦ ⟨hα, hstrong.isCompleteSeq⟩

/-- Floor-scaling commutes with tail shifts by `m : ℕ`. -/
theorem floorScaleSeq_shift (s : ℕ → ℕ) (m : ℕ) (α : ℝ) :
    floorScaleSeq (fun n ↦ s (n + m)) α = fun n ↦ floorScaleSeq s α (n + m) :=
  rfl

/-- The strongly complete scaling set of a tail shift `n ↦ s (n + m)` is contained in that of
`s`. -/
theorem stronglyCompleteScaleSet_shift_subset (s : ℕ → ℕ) (m : ℕ) :
    stronglyCompleteScaleSet (fun n ↦ s (n + m)) ⊆ stronglyCompleteScaleSet s := by
  rintro α ⟨hα, hstrong⟩
  rw [floorScaleSeq_shift] at hstrong
  exact ⟨hα, hstrong.of_shift⟩

/-- The complete scaling set of a tail shift `n ↦ s (n + m)` is contained in that of `s`. -/
theorem completeScaleSet_shift_subset (s : ℕ → ℕ) (m : ℕ) :
    completeScaleSet (fun n ↦ s (n + m)) ⊆ completeScaleSet s := by
  rintro α ⟨hα, hcomp⟩
  rw [floorScaleSeq_shift] at hcomp
  exact ⟨hα, hcomp.of_shift⟩

/-- If `floorScaleSeq s α 0 = 0`, membership in `stronglyCompleteScaleSet` is invariant under
dropping the initial term `s 0`. -/
theorem mem_stronglyCompleteScaleSet_iff_shift_one_of_eq_zero {s : ℕ → ℕ} {α : ℝ}
    (h0 : floorScaleSeq s α 0 = 0) :
    α ∈ stronglyCompleteScaleSet s ↔ α ∈ stronglyCompleteScaleSet (fun n ↦ s (n + 1)) := by
  simp only [mem_stronglyCompleteScaleSet_iff, floorScaleSeq_shift, isStronglyCompleteSeq_iff,
    subsetSums_shift_eq_of_eq_zero h0]

/-- If `floorScaleSeq s α 0 = 0`, membership in `completeScaleSet` is invariant under dropping
the initial term `s 0`. -/
theorem mem_completeScaleSet_iff_shift_one_of_eq_zero {s : ℕ → ℕ} {α : ℝ}
    (h0 : floorScaleSeq s α 0 = 0) :
    α ∈ completeScaleSet s ↔ α ∈ completeScaleSet (fun n ↦ s (n + 1)) := by
  simp only [mem_completeScaleSet_iff, floorScaleSeq_shift, isCompleteSeq_iff,
    subsetSums_shift_eq_of_eq_zero h0]

/-! ### 3. Integer and Real Brown Gap Functions -/

/-- The integer Brown gap function
`H_j(x) = 1 + (∑ i ∈ Finset.range j, ⌊x * (s i : ℝ)⌋) - ⌊x * (s j : ℝ)⌋`. -/
@[expose] noncomputable def brownGapInt (s : ℕ → ℕ) (j : ℕ) (x : ℝ) : ℤ :=
  1 + (∑ i ∈ Finset.range j, ⌊x * (s i : ℝ)⌋) - ⌊x * (s j : ℝ)⌋

/-- Definitional equality for `PaperLib.Nat.brownGapInt`. -/
theorem brownGapInt_def (s : ℕ → ℕ) (j : ℕ) (x : ℝ) :
    brownGapInt s j x = 1 + (∑ i ∈ Finset.range j, ⌊x * (s i : ℝ)⌋) - ⌊x * (s j : ℝ)⌋ :=
  rfl

/-- At `j = 0`, the integer Brown gap function reduces to `1 - ⌊x * (s 0 : ℝ)⌋`. -/
@[simp, grind =]
theorem brownGapInt_zero (s : ℕ → ℕ) (x : ℝ) :
    brownGapInt s 0 x = 1 - ⌊x * (s 0 : ℝ)⌋ := by
  simp only [brownGapInt_def, Finset.range_zero, Finset.sum_empty, add_zero]

/-- The real Brown gap function
`Φ_j(x) = 2 + (∑ i ∈ Finset.range j, (⌊x * (s i : ℝ)⌋ : ℝ)) - x * (s j : ℝ)`. -/
@[expose] noncomputable def brownGapReal (s : ℕ → ℕ) (j : ℕ) (x : ℝ) : ℝ :=
  2 + (∑ i ∈ Finset.range j, (⌊x * (s i : ℝ)⌋ : ℝ)) - x * (s j : ℝ)

/-- Definitional equality for `PaperLib.Nat.brownGapReal`. -/
theorem brownGapReal_def (s : ℕ → ℕ) (j : ℕ) (x : ℝ) :
    brownGapReal s j x = 2 + (∑ i ∈ Finset.range j, (⌊x * (s i : ℝ)⌋ : ℝ)) - x * (s j : ℝ) :=
  rfl

/-- At `j = 0`, the real Brown gap function reduces to `2 - x * (s 0 : ℝ)`. -/
@[simp, grind =]
theorem brownGapReal_zero (s : ℕ → ℕ) (x : ℝ) :
    brownGapReal s 0 x = 2 - x * (s 0 : ℝ) := by
  simp only [brownGapReal_def, Finset.range_zero, Finset.sum_empty, add_zero]

/-- When `0 < s 0`, evaluating `brownGapReal s 0` at `1 / (s 0 : ℝ)` gives `1`. -/
theorem brownGapReal_zero_inv {s : ℕ → ℕ} (hs0 : 0 < s 0) :
    brownGapReal s 0 (1 / (s 0 : ℝ)) = 1 := by
  have hs0_ne : (s 0 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs0.ne'
  rw [brownGapReal_zero, one_div_mul_cancel hs0_ne]
  norm_num

/-! ### 4. Fractional-Part Identity, Positivity Equivalence, and Recurrence -/

/-- Fractional-part decomposition `Φ_j(x) = H_j(x) + 1 - Int.fract (x * (s j : ℝ))`. -/
theorem brownGapReal_eq_brownGapInt_add_one_sub_fract (s : ℕ → ℕ) (j : ℕ) (x : ℝ) :
    brownGapReal s j x = (brownGapInt s j x : ℝ) + 1 - Int.fract (x * (s j : ℝ)) := by
  rw [brownGapReal_def, brownGapInt_def]
  have hfract : Int.fract (x * (s j : ℝ)) = x * (s j : ℝ) - ⌊x * (s j : ℝ)⌋ :=
    (Int.self_sub_floor _).symm
  rw [hfract]
  push_cast
  ring

/-- Because `Int.fract < 1`, the integer Brown gap is strictly less than the real Brown gap. -/
theorem brownGapInt_lt_brownGapReal (s : ℕ → ℕ) (j : ℕ) (x : ℝ) :
    (brownGapInt s j x : ℝ) < brownGapReal s j x := by
  rw [brownGapReal_eq_brownGapInt_add_one_sub_fract]
  have hlt : Int.fract (x * (s j : ℝ)) < 1 := Int.fract_lt_one _
  linarith

/-- Because `0 ≤ Int.fract`, the real Brown gap is bounded above by `(brownGapInt s j x : ℝ) + 1`.
-/
theorem brownGapReal_le_brownGapInt_add_one (s : ℕ → ℕ) (j : ℕ) (x : ℝ) :
    brownGapReal s j x ≤ (brownGapInt s j x : ℝ) + 1 := by
  rw [brownGapReal_eq_brownGapInt_add_one_sub_fract]
  have hnonneg : 0 ≤ Int.fract (x * (s j : ℝ)) := Int.fract_nonneg _
  linarith

/-- Positivity of the real Brown gap `Φ_j(x)` is equivalent to nonnegativity of the integer Brown
gap `H_j(x)`. -/
theorem brownGapReal_pos_iff_brownGapInt_nonneg {s : ℕ → ℕ} {j : ℕ} {x : ℝ} :
    0 < brownGapReal s j x ↔ 0 ≤ brownGapInt s j x := by
  constructor
  · intro hpos
    have hle := brownGapReal_le_brownGapInt_add_one s j x
    have hgt : (-1 : ℝ) < (brownGapInt s j x : ℝ) := by linarith
    have hgt_int : (-1 : ℤ) < brownGapInt s j x := by exact_mod_cast hgt
    omega
  · intro hnonneg
    have hnonneg_real : (0 : ℝ) ≤ (brownGapInt s j x : ℝ) := by exact_mod_cast hnonneg
    exact lt_of_le_of_lt hnonneg_real (brownGapInt_lt_brownGapReal s j x)

/-- Nonnegativity of `brownGapInt s j x` is equivalent to the integer-floor Brown inequality
`⌊x * (s j : ℝ)⌋ ≤ 1 + ∑ i ∈ Finset.range j, ⌊x * (s i : ℝ)⌋`. -/
theorem brownGapInt_nonneg_iff_floor_le {s : ℕ → ℕ} {j : ℕ} {x : ℝ} :
    0 ≤ brownGapInt s j x ↔ ⌊x * (s j : ℝ)⌋ ≤ 1 + ∑ i ∈ Finset.range j, ⌊x * (s i : ℝ)⌋ := by
  rw [brownGapInt_def, sub_nonneg]

/-- For `0 ≤ x`, positivity of `brownGapReal s j x` is equivalent to the Brown prefix-sum
inequality `floorScaleSeq s x j ≤ 1 + ∑ i ∈ Finset.range j, floorScaleSeq s x i`. -/
theorem brownGapReal_pos_iff_floorScaleSeq_le {s : ℕ → ℕ} {j : ℕ} {x : ℝ} (hx : 0 ≤ x) :
    0 < brownGapReal s j x ↔
      floorScaleSeq s x j ≤ 1 + ∑ i ∈ Finset.range j, floorScaleSeq s x i := by
  rw [brownGapReal_pos_iff_brownGapInt_nonneg, brownGapInt_nonneg_iff_floor_le]
  have hcast : ∀ i, ⌊x * (s i : ℝ)⌋ = ((floorScaleSeq s x i : ℕ) : ℤ) :=
    fun i ↦ (natCast_floorScaleSeq_eq_floor hx i).symm
  simp_rw [hcast, ← Nat.cast_sum]
  exact_mod_cast Iff.rfl

/-- One-step recurrence for the integer Brown gap function:
`H_{n + 1}(x) = H_n(x) - (⌊x * (s (n + 1) : ℝ)⌋ - 2 * ⌊x * (s n : ℝ)⌋)`. -/
theorem brownGapInt_succ (s : ℕ → ℕ) (n : ℕ) (x : ℝ) :
    brownGapInt s (n + 1) x =
      brownGapInt s n x - (⌊x * (s (n + 1) : ℝ)⌋ - 2 * ⌊x * (s n : ℝ)⌋) := by
  rw [brownGapInt_def, brownGapInt_def, Finset.sum_range_succ]
  ring

/-- Characterization of strong completeness of `floorScaleSeq s x` via `brownGapReal`: when `s` is
monotone, `0 ≤ x`, and `floorScaleSeq s x 0 = 1`, `floorScaleSeq s x` is strongly complete if and
only if `0 < brownGapReal s j x` for every `j ≥ 1`. -/
theorem isStronglyCompleteSeq_floorScaleSeq_iff_brownGapReal_pos {s : ℕ → ℕ} {x : ℝ}
    (hs : Monotone s) (hx : 0 ≤ x) (h0 : floorScaleSeq s x 0 = 1) :
    IsStronglyCompleteSeq (floorScaleSeq s x) ↔ ∀ j ≥ 1, 0 < brownGapReal s j x := by
  rw [isStronglyCompleteSeq_iff_brown h0 (floorScaleSeq_monotone hs hx)]
  refine forall₂_congr fun j _ ↦ ?_
  exact (brownGapReal_pos_iff_floorScaleSeq_le hx).symm

/-! ### 5. Positive Perturbation of Brown Gap Functions -/

/-- For every `0 ≤ u`, shifting `x` to `x + u` decreases `brownGapReal s j` by at most
`u * (s j : ℝ)`. -/
theorem brownGapReal_sub_mul_le_brownGapReal_add (s : ℕ → ℕ) (j : ℕ) (x : ℝ) {u : ℝ}
    (hu : 0 ≤ u) :
    brownGapReal s j x - u * (s j : ℝ) ≤ brownGapReal s j (x + u) := by
  rw [brownGapReal_def, brownGapReal_def]
  have hsum :
      ∑ i ∈ Finset.range j, (⌊x * (s i : ℝ)⌋ : ℝ) ≤
        ∑ i ∈ Finset.range j, (⌊(x + u) * (s i : ℝ)⌋ : ℝ) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    exact Int.cast_le.mpr <| Int.floor_mono <|
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hu) (Nat.cast_nonneg (s i))
  linarith

/-- If `0 < s j`, `0 < s n`, `(s j : ℝ) / (s n : ℝ) ≤ brownGapReal s j x`, and
`0 ≤ u < 1 / (s n : ℝ)`, then `0 < brownGapReal s j (x + u)`. -/
theorem brownGapReal_add_pos_of_ge_div {s : ℕ → ℕ} {j n : ℕ} {x u : ℝ}
    (hsj : 0 < s j) (hsn : 0 < s n) (hge : (s j : ℝ) / (s n : ℝ) ≤ brownGapReal s j x)
    (hu0 : 0 ≤ u) (hu1 : u < 1 / (s n : ℝ)) :
    0 < brownGapReal s j (x + u) := by
  have hsj_real : (0 : ℝ) < s j := Nat.cast_pos.mpr hsj
  have hsn_real : (0 : ℝ) < s n := Nat.cast_pos.mpr hsn
  have husn : u * (s n : ℝ) < 1 := (lt_div_iff₀ hsn_real).mp hu1
  have hmul : u * (s j : ℝ) < (s j : ℝ) / (s n : ℝ) := by
    rw [lt_div_iff₀ hsn_real]
    calc
      u * (s j : ℝ) * (s n : ℝ) = u * (s n : ℝ) * (s j : ℝ) := by ring
      _ < 1 * (s j : ℝ) := mul_lt_mul_of_pos_right husn hsj_real
      _ = (s j : ℝ) := one_mul (s j : ℝ)
  have hle := brownGapReal_sub_mul_le_brownGapReal_add s j x hu0
  linarith

/-- Under `0 ≤ x`, `0 < s j`, `0 < s n`, `(s j : ℝ) / (s n : ℝ) ≤ brownGapReal s j x`, and
`0 ≤ u < 1 / (s n : ℝ)`, the perturbed floor-scaled sequence satisfies the Brown inequality at
index `j`. -/
theorem floorScaleSeq_add_le_one_add_sum_of_brownGapReal_ge_div {s : ℕ → ℕ} {j n : ℕ} {x u : ℝ}
    (hx : 0 ≤ x) (hsj : 0 < s j) (hsn : 0 < s n)
    (hge : (s j : ℝ) / (s n : ℝ) ≤ brownGapReal s j x)
    (hu0 : 0 ≤ u) (hu1 : u < 1 / (s n : ℝ)) :
    floorScaleSeq s (x + u) j ≤ 1 + ∑ i ∈ Finset.range j, floorScaleSeq s (x + u) i :=
  (brownGapReal_pos_iff_floorScaleSeq_le (add_nonneg hx hu0)).mp
    (brownGapReal_add_pos_of_ge_div hsj hsn hge hu0 hu1)

/-! ### 6. Positive and Negative Scaling-Set Witnesses -/

/-- For the powers of two `n ↦ 2 ^ n`, the scaling parameter `1` belongs to
`stronglyCompleteScaleSet`. -/
theorem one_mem_stronglyCompleteScaleSet_two_pow :
    (1 : ℝ) ∈ stronglyCompleteScaleSet (fun n ↦ 2 ^ n) := by
  rw [mem_stronglyCompleteScaleSet_iff]
  refine ⟨zero_lt_one, isStronglyCompleteSeq_two_pow.congr fun n ↦ ?_⟩
  rw [floorScaleSeq_apply, one_mul, Nat.floor_natCast]

/-- For the powers of two `n ↦ 2 ^ n`, the scaling parameter `1` belongs to
`completeScaleSet`. -/
theorem one_mem_completeScaleSet_two_pow :
    (1 : ℝ) ∈ completeScaleSet (fun n ↦ 2 ^ n) :=
  stronglyCompleteScaleSet_subset_completeScaleSet _ one_mem_stronglyCompleteScaleSet_two_pow

/-- For the shifted powers of two `n ↦ 2 ^ (n + 1)`, the scaling parameter `1 / 2` belongs to
`stronglyCompleteScaleSet`. -/
theorem one_half_mem_stronglyCompleteScaleSet_two_pow_succ :
    (1 / 2 : ℝ) ∈ stronglyCompleteScaleSet (fun n ↦ 2 ^ (n + 1)) := by
  rw [mem_stronglyCompleteScaleSet_iff]
  refine ⟨by norm_num, isStronglyCompleteSeq_two_pow.congr fun n ↦ ?_⟩
  rw [floorScaleSeq_apply]
  have hmul : (1 / 2 : ℝ) * ((2 ^ (n + 1) : ℕ) : ℝ) = ((2 ^ n : ℕ) : ℝ) := by
    push_cast
    ring
  rw [hmul, Nat.floor_natCast]

/-- For the shifted powers of two `n ↦ 2 ^ (n + 1)`, the scaling parameter `1` does not belong to
`completeScaleSet`, since every finite subset sum is even. -/
theorem one_notMem_completeScaleSet_two_pow_succ :
    (1 : ℝ) ∉ completeScaleSet (fun n ↦ 2 ^ (n + 1)) := by
  rw [mem_completeScaleSet_iff]
  rintro ⟨_, hcomp⟩
  have hseq : ∀ n, floorScaleSeq (fun k ↦ 2 ^ (k + 1)) 1 n = 2 * 2 ^ n := fun n ↦ by
    rw [floorScaleSeq_apply, one_mul]
    have hcast : ((2 ^ (n + 1) : ℕ) : ℝ) = ((2 * 2 ^ n : ℕ) : ℝ) := by
      congr 1
      ring
    rw [hcast, Nat.floor_natCast]
  replace hcomp : IsCompleteSeq (fun n ↦ 2 * 2 ^ n) := hcomp.congr hseq
  obtain ⟨N, hN⟩ := isCompleteSeq_iff.mp hcomp
  obtain ⟨F, hF⟩ := hN (2 * N + 1) (by omega)
  rw [← Finset.mul_sum] at hF
  omega

/-- For the powers of three `n ↦ 3 ^ n`, the scaling parameter `1` does not belong to
`stronglyCompleteScaleSet`. -/
theorem one_notMem_stronglyCompleteScaleSet_three_pow :
    (1 : ℝ) ∉ stronglyCompleteScaleSet (fun n ↦ 3 ^ n) := by
  rw [mem_stronglyCompleteScaleSet_iff]
  rintro ⟨_, hstrong⟩
  refine not_isStronglyCompleteSeq_three_pow (hstrong.congr fun n ↦ ?_)
  rw [floorScaleSeq_apply, one_mul, Nat.floor_natCast]

end PaperLib.Nat
