module

public import PaperLib.NumberTheory.Additive.CompleteSequence.FloorScaled
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Nested Intervals and Strong Completeness under Doubling

This module formalizes a recursive nested half-open interval construction for floor-scaled
sequences `PaperLib.Nat.floorScaleSeq s α`, extracts their common limit
`PaperLib.Nat.nestedScaleLimit`, and proves that any strictly increasing positive sequence
`s : ℕ → ℕ` satisfying `s (n + 1) ≤ 2 * s n` eventually admits a scaling parameter `α ∈ (0, 1)` for
which `PaperLib.Nat.floorScaleSeq s α` is strongly complete.

## Main declarations

- `PaperLib.Nat.nestedScaleAlphaStep`, `PaperLib.Nat.nestedScaleAlphaStep_def`,
  `PaperLib.Nat.nestedScaleAlphaStep_of_one_le`, `PaperLib.Nat.nestedScaleAlphaStep_of_lt_one`:
  one-step endpoint update map preserving `α` when `1 ≤ PaperLib.Nat.brownGapReal s (n + 1) α` and
  shifting `α` right by `(1 - Int.fract (α * (s n : ℝ))) / (s n : ℝ)` otherwise.
- `PaperLib.Nat.nestedScaleAlpha`, `PaperLib.Nat.nestedScaleAlpha_def`,
  `PaperLib.Nat.nestedScaleAlpha_zero`, `PaperLib.Nat.nestedScaleAlpha_succ`: recursive
  left-endpoint sequence starting at `1 / (s 0 : ℝ)`.
- `PaperLib.Nat.nestedScaleBeta`, `PaperLib.Nat.nestedScaleBeta_def`: right-endpoint sequence
  `PaperLib.Nat.nestedScaleAlpha s n + 1 / (s n : ℝ)`.
- `PaperLib.Nat.nestedScaleInterval`, `PaperLib.Nat.nestedScaleInterval_def`,
  `PaperLib.Nat.mem_nestedScaleInterval_iff`, `PaperLib.Nat.nestedScaleInterval_nonempty`: nested
  half-open intervals
  `Set.Ico (PaperLib.Nat.nestedScaleAlpha s n) (PaperLib.Nat.nestedScaleBeta s n)`.
- `PaperLib.Nat.nestedScaleAlpha_brownGapReal_ge`, `PaperLib.Nat.nestedScaleAlpha_le_succ`,
  `PaperLib.Nat.nestedScaleAlpha_monotone`, `PaperLib.Nat.nestedScaleBeta_succ_lt`,
  `PaperLib.Nat.nestedScaleBeta_strictAnti`, `PaperLib.Nat.nestedScaleAlpha_bounds`,
  `PaperLib.Nat.nestedScaleInterval_succ_subset`, `PaperLib.Nat.nestedScaleInterval_succ_ssubset`,
  `PaperLib.Nat.floorScaleSeq_le_one_add_sum_of_mem_nestedScaleInterval`,
  `PaperLib.Nat.floorScaleSeq_zero_eq_one_of_mem_nestedScaleInterval`: core Brown-gap invariants,
  endpoint monotonicity and enclosure bounds, strict interval nesting, and Brown prefix-sum
  inequalities on `PaperLib.Nat.nestedScaleInterval s n`.
- `PaperLib.Nat.nestedScaleLimit`, `PaperLib.Nat.nestedScaleLimit_def`,
  `PaperLib.Nat.nestedScaleAlpha_tendsto_nestedScaleLimit`,
  `PaperLib.Nat.nestedScaleBeta_tendsto_nestedScaleLimit`,
  `PaperLib.Nat.nestedScaleLimit_mem_nestedScaleInterval`,
  `PaperLib.Nat.nestedScaleLimit_mem_Ico`, `PaperLib.Nat.nestedScaleLimit_mem_Ioo_zero_one`:
  common limit of the nested intervals and its membership in every
  `PaperLib.Nat.nestedScaleInterval s N`, in `[1 / (s 0 : ℝ), 2 / (s 0 : ℝ))`, and in `(0, 1)`.
- `PaperLib.Nat.nestedScaleLimit_isStronglyCompleteSeq`,
  `PaperLib.Nat.nestedScaleLimit_mem_stronglyCompleteScaleSet`,
  `PaperLib.Nat.exists_stronglyComplete_scale_of_le_two_mul`,
  `PaperLib.Nat.exists_stronglyComplete_scale_of_eventually_le_two_mul`,
  `PaperLib.Nat.exists_mem_stronglyCompleteScaleSet_Ioo_of_eventually_le_two_mul`: strong
  completeness theorems for floor-scaled sequences under global and eventual doubling bounds.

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

/-! ### 1. Recursive Endpoint Sequences and Half-Open Intervals -/

/-- One-step update map for the nested-interval left-endpoint sequence: keeps `α` unchanged if
`1 ≤ brownGapReal s (n + 1) α`, and shifts `α` right by
`(1 - Int.fract (α * (s n : ℝ))) / (s n : ℝ)` otherwise. -/
@[expose] noncomputable def nestedScaleAlphaStep (s : ℕ → ℕ) (n : ℕ) (α : ℝ) : ℝ :=
  if 1 ≤ brownGapReal s (n + 1) α then α
  else α + (1 - Int.fract (α * (s n : ℝ))) / (s n : ℝ)

/-- Definitional equality for `PaperLib.Nat.nestedScaleAlphaStep`. -/
theorem nestedScaleAlphaStep_def (s : ℕ → ℕ) (n : ℕ) (α : ℝ) :
    nestedScaleAlphaStep s n α =
      if 1 ≤ brownGapReal s (n + 1) α then α
      else α + (1 - Int.fract (α * (s n : ℝ))) / (s n : ℝ) :=
  rfl

/-- When `1 ≤ brownGapReal s (n + 1) α`, `nestedScaleAlphaStep s n α` keeps `α` unchanged. -/
theorem nestedScaleAlphaStep_of_one_le {s : ℕ → ℕ} {n : ℕ} {α : ℝ}
    (h : 1 ≤ brownGapReal s (n + 1) α) :
    nestedScaleAlphaStep s n α = α := by
  simp only [nestedScaleAlphaStep_def, h, ↓reduceIte]

/-- When `brownGapReal s (n + 1) α < 1`, `nestedScaleAlphaStep s n α` shifts `α` right by
`(1 - Int.fract (α * (s n : ℝ))) / (s n : ℝ)`. -/
theorem nestedScaleAlphaStep_of_lt_one {s : ℕ → ℕ} {n : ℕ} {α : ℝ}
    (h : brownGapReal s (n + 1) α < 1) :
    nestedScaleAlphaStep s n α = α + (1 - Int.fract (α * (s n : ℝ))) / (s n : ℝ) := by
  simp only [nestedScaleAlphaStep_def, not_le.mpr h, ↓reduceIte]

/-- Recursive left-endpoint sequence `α_n` starting at `1 / (s 0 : ℝ)` and iterating
`nestedScaleAlphaStep`. -/
@[expose] noncomputable def nestedScaleAlpha (s : ℕ → ℕ) : ℕ → ℝ
  | 0 => 1 / (s 0 : ℝ)
  | n + 1 => nestedScaleAlphaStep s n (nestedScaleAlpha s n)

/-- Definitional unfolding of `PaperLib.Nat.nestedScaleAlpha` by cases on the index. -/
theorem nestedScaleAlpha_def (s : ℕ → ℕ) (n : ℕ) :
    nestedScaleAlpha s n =
      match n with
      | 0 => 1 / (s 0 : ℝ)
      | m + 1 => nestedScaleAlphaStep s m (nestedScaleAlpha s m) := by
  cases n <;> rfl

/-- Base value of `PaperLib.Nat.nestedScaleAlpha` at index `0`. -/
@[simp, grind =]
theorem nestedScaleAlpha_zero (s : ℕ → ℕ) :
    nestedScaleAlpha s 0 = 1 / (s 0 : ℝ) :=
  rfl

/-- Successor recurrence for `PaperLib.Nat.nestedScaleAlpha`. -/
@[simp, grind =]
theorem nestedScaleAlpha_succ (s : ℕ → ℕ) (n : ℕ) :
    nestedScaleAlpha s (n + 1) = nestedScaleAlphaStep s n (nestedScaleAlpha s n) :=
  rfl

/-- Right-endpoint sequence `nestedScaleAlpha s n + 1 / (s n : ℝ)`. -/
@[expose] noncomputable def nestedScaleBeta (s : ℕ → ℕ) (n : ℕ) : ℝ :=
  nestedScaleAlpha s n + 1 / (s n : ℝ)

/-- Definitional equality for `PaperLib.Nat.nestedScaleBeta`. -/
@[grind =]
theorem nestedScaleBeta_def (s : ℕ → ℕ) (n : ℕ) :
    nestedScaleBeta s n = nestedScaleAlpha s n + 1 / (s n : ℝ) :=
  rfl

/-- Half-open interval `Set.Ico (nestedScaleAlpha s n) (nestedScaleBeta s n)` at stage `n`. -/
@[expose] noncomputable def nestedScaleInterval (s : ℕ → ℕ) (n : ℕ) : Set ℝ :=
  Set.Ico (nestedScaleAlpha s n) (nestedScaleBeta s n)

/-- Definitional equality for `PaperLib.Nat.nestedScaleInterval`. -/
theorem nestedScaleInterval_def (s : ℕ → ℕ) (n : ℕ) :
    nestedScaleInterval s n = Set.Ico (nestedScaleAlpha s n) (nestedScaleBeta s n) :=
  rfl

/-- Membership characterization for `PaperLib.Nat.nestedScaleInterval`. -/
@[simp, grind =]
theorem mem_nestedScaleInterval_iff {s : ℕ → ℕ} {n : ℕ} {x : ℝ} :
    x ∈ nestedScaleInterval s n ↔ nestedScaleAlpha s n ≤ x ∧ x < nestedScaleBeta s n :=
  Set.mem_Ico

/-- Whenever `0 < s n`, the half-open interval `nestedScaleInterval s n` is nonempty. -/
theorem nestedScaleInterval_nonempty {s : ℕ → ℕ} {n : ℕ} (hsn : 0 < s n) :
    (nestedScaleInterval s n).Nonempty := by
  refine ⟨nestedScaleAlpha s n, mem_nestedScaleInterval_iff.mpr ⟨le_rfl, ?_⟩⟩
  rw [nestedScaleBeta_def]
  have hpos : (0 : ℝ) < 1 / (s n : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr hsn)
  linarith

/-! ### 2. Inductive Step Analysis of the Endpoint Construction -/

private lemma pos_of_strictMono_of_two_le {s : ℕ → ℕ} (hs_mono : StrictMono s) (hs0 : 2 ≤ s 0)
    (n : ℕ) : 0 < s n := by
  have hle : s 0 ≤ s n := hs_mono.monotone (Nat.zero_le n)
  omega

private lemma cast_pos_of_strictMono_of_two_le {s : ℕ → ℕ} (hs_mono : StrictMono s)
    (hs0 : 2 ≤ s 0) (n : ℕ) : (0 : ℝ) < (s n : ℝ) :=
  Nat.cast_pos.mpr (pos_of_strictMono_of_two_le hs_mono hs0 n)

private lemma nestedScaleAlphaStep_fract_analysis {s : ℕ → ℕ} (hs_mono : StrictMono s)
    (hs0 : 2 ≤ s 0) (hs_double : ∀ k, s (k + 1) ≤ 2 * s k) (n : ℕ) {α : ℝ}
    (hΦn_ge_one : 1 ≤ brownGapReal s n α) (hlt1 : brownGapReal s (n + 1) α < 1)
    (hlo : 1 / (s 0 : ℝ) ≤ α) :
    let p : ℕ := s n
    let q : ℕ := s (n + 1)
    let d : ℕ := 2 * p - q
    let r : ℝ := Int.fract (α * (p : ℝ))
    brownGapInt s (n + 1) α = 0 ∧
      ⌊2 * r - α * (d : ℝ)⌋ = 1 ∧
      (p : ℝ) / (q : ℝ) < r := by
  dsimp only
  set p : ℕ := s n
  set q : ℕ := s (n + 1)
  set d : ℕ := 2 * p - q
  set an : ℤ := ⌊α * (p : ℝ)⌋
  set an1 : ℤ := ⌊α * (q : ℝ)⌋
  set r : ℝ := Int.fract (α * (p : ℝ))
  set e : ℤ := an1 - 2 * an
  have hq_pos : 0 < q := pos_of_strictMono_of_two_le hs_mono hs0 (n + 1)
  have hq_real : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_pos
  have hs0_pos : (0 : ℝ) < (s 0 : ℝ) := cast_pos_of_strictMono_of_two_le hs_mono hs0 0
  have hq_le_2p_nat : q ≤ 2 * p := hs_double n
  have hs0_lt_q : (s 0 : ℝ) < (q : ℝ) := Nat.cast_lt.mpr (hs_mono (Nat.succ_pos n))
  have hα_pos : 0 < α := lt_of_lt_of_le (one_div_pos.mpr hs0_pos) hlo
  have hd_nonneg : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have hqd_nat : q + d = 2 * p := by omega
  have hq_eq : (q : ℝ) = 2 * (p : ℝ) - (d : ℝ) := by
    have hcast : (q : ℝ) + (d : ℝ) = 2 * (p : ℝ) := by exact_mod_cast hqd_nat
    linarith
  have hr_nonneg : 0 ≤ r := Int.fract_nonneg _
  have hr_lt_one : r < 1 := Int.fract_lt_one _
  have hαp_eq : α * (p : ℝ) = (an : ℝ) + r := (Int.floor_add_fract (α * (p : ℝ))).symm
  have hαq_eq : α * (q : ℝ) = ((2 * an : ℤ) : ℝ) + (2 * r - α * (d : ℝ)) := by
    rw [hq_eq]
    push_cast
    linarith
  have han1_eq : an1 = 2 * an + ⌊2 * r - α * (d : ℝ)⌋ := by
    change ⌊α * (q : ℝ)⌋ = 2 * an + ⌊2 * r - α * (d : ℝ)⌋
    rw [hαq_eq, Int.floor_intCast_add]
  have he_eq_floor : e = ⌊2 * r - α * (d : ℝ)⌋ := by omega
  have hαd_nonneg : 0 ≤ α * (d : ℝ) := mul_nonneg hα_pos.le hd_nonneg
  have he_le_one : e ≤ 1 := by
    rw [he_eq_floor]
    have hlt2 : ⌊2 * r - α * (d : ℝ)⌋ < (2 : ℤ) := by
      rw [Int.floor_lt]
      push_cast
      linarith
    omega
  have hHn1_rec : brownGapInt s (n + 1) α = brownGapInt s n α - e := brownGapInt_succ s n α
  have hHn_ge_r : r ≤ (brownGapInt s n α : ℝ) := by
    have hid := brownGapReal_eq_brownGapInt_add_one_sub_fract s n α
    linarith
  have hHn_nonneg : 0 ≤ brownGapInt s n α := by
    have h0 : (0 : ℝ) ≤ (brownGapInt s n α : ℝ) := le_trans hr_nonneg hHn_ge_r
    exact_mod_cast h0
  have he_nonpos_of_r_zero : r = 0 → e ≤ 0 := fun hr_zero ↦ by
    rw [he_eq_floor, hr_zero]
    have hlt1_floor : ⌊2 * (0 : ℝ) - α * (d : ℝ)⌋ < (1 : ℤ) := by
      rw [Int.floor_lt]
      push_cast
      linarith
    omega
  have hHn1_nonneg : 0 ≤ brownGapInt s (n + 1) α := by
    rcases hr_nonneg.eq_or_lt with hr0 | hr_pos
    · have := he_nonpos_of_r_zero hr0.symm
      omega
    · have hHn_pos : 0 < brownGapInt s n α := by exact_mod_cast lt_of_lt_of_le hr_pos hHn_ge_r
      omega
  have hHn1_eq_zero : brownGapInt s (n + 1) α = 0 := by
    have hle_int1 : brownGapInt s (n + 1) α < 1 := by
      exact_mod_cast (brownGapInt_lt_brownGapReal s (n + 1) α).trans hlt1
    omega
  have hfract_q_pos : 0 < Int.fract (α * (q : ℝ)) := by
    have hid := brownGapReal_eq_brownGapInt_add_one_sub_fract s (n + 1) α
    rw [hHn1_eq_zero, Int.cast_zero, zero_add] at hid
    linarith
  have hr_pos : 0 < r := by
    rcases hr_nonneg.eq_or_lt with hr0 | hr_pos
    · exfalso
      have hr_zero : r = 0 := hr0.symm
      have he_nonpos : e ≤ 0 := he_nonpos_of_r_zero hr_zero
      have he_zero : e = 0 := by omega
      have hfloor_zero : ⌊-(α * (d : ℝ))⌋ = 0 := by
        rw [he_eq_floor, hr_zero, mul_zero, zero_sub] at he_zero
        exact he_zero
      have hneg_nonneg : (0 : ℝ) ≤ -(α * (d : ℝ)) := by
        simpa using (Int.floor_eq_iff.mp hfloor_zero).1
      have hαd_zero : α * (d : ℝ) = 0 := by linarith
      have hαq_int : α * (q : ℝ) = ((2 * an : ℤ) : ℝ) := by
        rw [hαq_eq, hr_zero, hαd_zero]
        ring
      have hfract_zero : Int.fract (α * (q : ℝ)) = 0 := by rw [hαq_int, Int.fract_intCast]
      linarith
    · exact hr_pos
  have hHn_pos : 0 < brownGapInt s n α := by exact_mod_cast lt_of_lt_of_le hr_pos hHn_ge_r
  have he_eq_one : e = 1 := by omega
  have hfloor_eq_one : ⌊2 * r - α * (d : ℝ)⌋ = 1 := by rw [← he_eq_floor, he_eq_one]
  have h2r_ge_one : 1 ≤ 2 * r - α * (d : ℝ) := by
    simpa using (Int.floor_eq_iff.mp hfloor_eq_one).1
  refine ⟨hHn1_eq_zero, hfloor_eq_one, ?_⟩
  rcases Nat.eq_zero_or_pos d with hd0 | hd_pos
  · have hd_real_zero : (d : ℝ) = 0 := by simp [hd0]
    have hq_eq_2p : (q : ℝ) = 2 * (p : ℝ) := by linarith
    have hr_ne_half : r ≠ (1 : ℝ) / 2 := by
      intro hr_half
      have hαq_int : α * (q : ℝ) = ((2 * an + 1 : ℤ) : ℝ) := by
        rw [hαq_eq, hr_half, hd_real_zero]
        push_cast
        ring
      have hfract_zero : Int.fract (α * (q : ℝ)) = 0 := by rw [hαq_int, Int.fract_intCast]
      linarith
    have hr_gt_half : (1 : ℝ) / 2 < r := lt_of_le_of_ne (by linarith) hr_ne_half.symm
    have hp_real : (0 : ℝ) < (p : ℝ) := cast_pos_of_strictMono_of_two_le hs_mono hs0 n
    have hpq_half : (p : ℝ) / (q : ℝ) = (1 : ℝ) / 2 := by
      rw [hq_eq_2p]
      field_simp
    linarith
  · have hd_real_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
    have hα_gt_inv_q : 1 / (q : ℝ) < α :=
      lt_of_lt_of_le (one_div_lt_one_div_of_lt hs0_pos hs0_lt_q) hlo
    have hαd_gt : (d : ℝ) / (q : ℝ) < α * (d : ℝ) := by
      have hmul := mul_lt_mul_of_pos_right hα_gt_inv_q hd_real_pos
      rwa [one_div_mul_eq_div] at hmul
    have h1_add_dq : 1 + (d : ℝ) / (q : ℝ) = 2 * ((p : ℝ) / (q : ℝ)) := by
      rw [one_add_div hq_real.ne', ← mul_div_assoc]
      congr 1
      linarith
    linarith

private lemma nestedScaleAlphaStep_gap_succ_ge_one {s : ℕ → ℕ} (hs_mono : StrictMono s)
    (hs0 : 2 ≤ s 0) (hs_double : ∀ k, s (k + 1) ≤ 2 * s k) (n : ℕ) {α : ℝ} (hα_pos : 0 < α)
    (hHn1_eq_zero : brownGapInt s (n + 1) α = 0)
    (hfloor_eq_one :
      ⌊2 * Int.fract (α * (s n : ℝ)) - α * ((2 * s n - s (n + 1) : ℕ) : ℝ)⌋ = 1) :
    1 ≤ brownGapReal s (n + 1) (α + (1 - Int.fract (α * (s n : ℝ))) / (s n : ℝ)) := by
  set p : ℕ := s n
  set q : ℕ := s (n + 1)
  set d : ℕ := 2 * p - q
  set an : ℤ := ⌊α * (p : ℝ)⌋
  set r : ℝ := Int.fract (α * (p : ℝ))
  set h : ℝ := (1 - r) / (p : ℝ)
  set β : ℝ := α + h
  have hp_real : (0 : ℝ) < (p : ℝ) := cast_pos_of_strictMono_of_two_le hs_mono hs0 n
  have hq_le_2p_nat : q ≤ 2 * p := hs_double n
  have hq_le_2p : (q : ℝ) ≤ 2 * (p : ℝ) := by exact_mod_cast hq_le_2p_nat
  have hd_nonneg : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have hqd_nat : q + d = 2 * p := by omega
  have hq_eq : (q : ℝ) = 2 * (p : ℝ) - (d : ℝ) := by
    have hcast : (q : ℝ) + (d : ℝ) = 2 * (p : ℝ) := by exact_mod_cast hqd_nat
    linarith
  have hr_lt_one : r < 1 := Int.fract_lt_one _
  have hh_pos : 0 < h := _root_.div_pos (by linarith) hp_real
  have hαp_eq : α * (p : ℝ) = (an : ℝ) + r := (Int.floor_add_fract (α * (p : ℝ))).symm
  have hαq_eq : α * (q : ℝ) = ((2 * an : ℤ) : ℝ) + (2 * r - α * (d : ℝ)) := by
    rw [hq_eq]
    push_cast
    linarith
  have hβp_eq : β * (p : ℝ) = ((an + 1 : ℤ) : ℝ) := by
    have hhp : h * (p : ℝ) = 1 - r := div_mul_cancel₀ (1 - r) hp_real.ne'
    calc
      β * (p : ℝ) = α * (p : ℝ) + h * (p : ℝ) := add_mul α h (p : ℝ)
      _ = ((an : ℝ) + r) + (1 - r) := by rw [hαp_eq, hhp]
      _ = ((an + 1 : ℤ) : ℝ) := by push_cast; ring
  have hfloor_βp : ⌊β * (p : ℝ)⌋ = an + 1 := by rw [hβp_eq, Int.floor_intCast]
  have hsum_le :
      (∑ i ∈ Finset.range n, (⌊α * (s i : ℝ)⌋ : ℝ)) ≤
        ∑ i ∈ Finset.range n, (⌊β * (s i : ℝ)⌋ : ℝ) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    exact Int.cast_le.mpr <| Int.floor_mono <|
      mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg (s i))
  have heq12 : brownGapReal s (n + 1) α + 1 - (q : ℝ) * h ≤ brownGapReal s (n + 1) β := by
    rw [brownGapReal_def, brownGapReal_def, Finset.sum_range_succ, Finset.sum_range_succ]
    change 2 + ((∑ i ∈ Finset.range n, (⌊α * (s i : ℝ)⌋ : ℝ)) + (an : ℝ)) - α * (q : ℝ) +
        1 - (q : ℝ) * h ≤
      2 + ((∑ i ∈ Finset.range n, (⌊β * (s i : ℝ)⌋ : ℝ)) + (⌊β * (p : ℝ)⌋ : ℝ)) -
        β * (q : ℝ)
    rw [hfloor_βp]
    push_cast
    have hβq : β * (q : ℝ) = α * (q : ℝ) + (q : ℝ) * h := by
      change (α + h) * (q : ℝ) = α * (q : ℝ) + (q : ℝ) * h
      ring
    linarith
  have hfract_αq : Int.fract (α * (q : ℝ)) = 2 * r - α * (d : ℝ) - 1 := by
    rw [hαq_eq, Int.fract_intCast_add]
    have hsub : Int.fract (2 * r - α * (d : ℝ)) =
        (2 * r - α * (d : ℝ)) - (⌊2 * r - α * (d : ℝ)⌋ : ℝ) :=
      (Int.self_sub_floor _).symm
    rw [hsub, hfloor_eq_one]
    norm_num
  have hΦn1_eq : brownGapReal s (n + 1) α = 2 * (1 - r) + α * (d : ℝ) := by
    rw [brownGapReal_eq_brownGapInt_add_one_sub_fract, hHn1_eq_zero, Int.cast_zero,
      zero_add, hfract_αq]
    ring
  have hqh_le : (q : ℝ) * h ≤ 2 * (1 - r) := by
    have hqp_le_two : (q : ℝ) / (p : ℝ) ≤ 2 := (div_le_iff₀ hp_real).mpr (by linarith)
    calc
      (q : ℝ) * h = ((q : ℝ) / (p : ℝ)) * (1 - r) := by
        change (q : ℝ) * ((1 - r) / (p : ℝ)) = ((q : ℝ) / (p : ℝ)) * (1 - r)
        ring
      _ ≤ 2 * (1 - r) := mul_le_mul_of_nonneg_right hqp_le_two (by linarith)
  have hαd_nonneg : 0 ≤ α * (d : ℝ) := mul_nonneg hα_pos.le hd_nonneg
  linarith

private lemma nestedScaleAlphaStep_invariant {s : ℕ → ℕ} (hs_mono : StrictMono s) (hs0 : 2 ≤ s 0)
    (hs_double : ∀ k, s (k + 1) ≤ 2 * s k) (n : ℕ) {α : ℝ}
    (hgap : ∀ j ≤ n, (s j : ℝ) / (s n : ℝ) ≤ brownGapReal s j α)
    (hlo : 1 / (s 0 : ℝ) ≤ α) :
    let β := nestedScaleAlphaStep s n α
    (∀ j ≤ n + 1, (s j : ℝ) / (s (n + 1) : ℝ) ≤ brownGapReal s j β) ∧
      α ≤ β ∧
      β + 1 / (s (n + 1) : ℝ) < α + 1 / (s n : ℝ) := by
  dsimp only
  set p : ℕ := s n
  set q : ℕ := s (n + 1)
  have hp_real : (0 : ℝ) < (p : ℝ) := cast_pos_of_strictMono_of_two_le hs_mono hs0 n
  have hq_real : (0 : ℝ) < (q : ℝ) := cast_pos_of_strictMono_of_two_le hs_mono hs0 (n + 1)
  have hs0_pos : (0 : ℝ) < (s 0 : ℝ) := cast_pos_of_strictMono_of_two_le hs_mono hs0 0
  have hpq : (p : ℝ) < (q : ℝ) := Nat.cast_lt.mpr (hs_mono (Nat.lt_succ_self n))
  have hα_pos : 0 < α := lt_of_lt_of_le (one_div_pos.mpr hs0_pos) hlo
  by_cases hcase : 1 ≤ brownGapReal s (n + 1) α
  · rw [nestedScaleAlphaStep_of_one_le hcase]
    refine ⟨?_, le_rfl, ?_⟩
    · intro j hj
      rcases Nat.of_le_succ hj with hjn | rfl
      · exact (div_le_div_of_nonneg_left (Nat.cast_nonneg (s j)) hp_real hpq.le).trans (hgap j hjn)
      · rw [div_self hq_real.ne']
        exact hcase
    · linarith [one_div_lt_one_div_of_lt hp_real hpq]
  · have hlt1 : brownGapReal s (n + 1) α < 1 := not_le.mp hcase
    rw [nestedScaleAlphaStep_of_lt_one hlt1]
    have hΦn_ge_one : 1 ≤ brownGapReal s n α := by
      have h := hgap n le_rfl
      rwa [div_self hp_real.ne'] at h
    obtain ⟨hHn1_eq_zero, hfloor_eq_one, hr_gt_pq⟩ :=
      nestedScaleAlphaStep_fract_analysis hs_mono hs0 hs_double n hΦn_ge_one hlt1 hlo
    set r : ℝ := Int.fract (α * (p : ℝ))
    set h : ℝ := (1 - r) / (p : ℝ)
    have hh_pos : 0 < h := _root_.div_pos (by linarith [Int.fract_lt_one (α * (p : ℝ))]) hp_real
    have hh_lt_diff : h < 1 / (p : ℝ) - 1 / (q : ℝ) := by
      have hdiff : 1 / (p : ℝ) - 1 / (q : ℝ) = (1 - (p : ℝ) / (q : ℝ)) / (p : ℝ) := by field_simp
      rw [hdiff]
      exact div_lt_div_of_pos_right (by linarith) hp_real
    refine ⟨?_, by linarith, by linarith⟩
    intro j hj
    rcases Nat.of_le_succ hj with hjn | rfl
    · have hsj_pos : (0 : ℝ) < (s j : ℝ) := cast_pos_of_strictMono_of_two_le hs_mono hs0 j
      have hpert := brownGapReal_sub_mul_le_brownGapReal_add s j α hh_pos.le
      have hgap_j := hgap j hjn
      have hhsj_lt : h * (s j : ℝ) < (s j : ℝ) / (p : ℝ) - (s j : ℝ) / (q : ℝ) := by
        have hmul := mul_lt_mul_of_pos_right hh_lt_diff hsj_pos
        have hrhs :
            (1 / (p : ℝ) - 1 / (q : ℝ)) * (s j : ℝ) =
              (s j : ℝ) / (p : ℝ) - (s j : ℝ) / (q : ℝ) := by
          ring
        rwa [hrhs] at hmul
      linarith
    · rw [div_self hq_real.ne']
      exact nestedScaleAlphaStep_gap_succ_ge_one hs_mono hs0 hs_double n hα_pos hHn1_eq_zero
        hfloor_eq_one

private lemma nestedScaleAlpha_combined_invariant {s : ℕ → ℕ} (hs_mono : StrictMono s)
    (hs0 : 2 ≤ s 0) (hs_double : ∀ n, s (n + 1) ≤ 2 * s n) :
    ∀ n, (∀ j ≤ n, (s j : ℝ) / (s n : ℝ) ≤ brownGapReal s j (nestedScaleAlpha s n)) ∧
      1 / (s 0 : ℝ) ≤ nestedScaleAlpha s n := by
  intro n
  induction n with
  | zero =>
    have hs0_pos : 0 < s 0 := by omega
    have hs0_real : (0 : ℝ) < (s 0 : ℝ) := Nat.cast_pos.mpr hs0_pos
    refine ⟨?_, le_rfl⟩
    intro j hj
    have hj0 : j = 0 := Nat.le_zero.mp hj
    subst hj0
    rw [nestedScaleAlpha_zero, div_self hs0_real.ne', brownGapReal_zero_inv hs0_pos]
  | succ n ih =>
    obtain ⟨hgap, hlo⟩ := ih
    obtain ⟨hgap', hstep_le, _⟩ :=
      nestedScaleAlphaStep_invariant hs_mono hs0 hs_double n hgap hlo
    rw [nestedScaleAlpha_succ]
    exact ⟨hgap', hlo.trans hstep_le⟩

/-! ### 3. Main Invariants of `nestedScaleAlpha`, `nestedScaleBeta`, and `nestedScaleInterval` -/

/-- Under `StrictMono s`, `2 ≤ s 0`, and `∀ k, s (k + 1) ≤ 2 * s k`, at every stage `n` the left
endpoint `nestedScaleAlpha s n` satisfies
`(s j : ℝ) / (s n : ℝ) ≤ brownGapReal s j (nestedScaleAlpha s n)` for all `j ≤ n`. -/
theorem nestedScaleAlpha_brownGapReal_ge {s : ℕ → ℕ} (hs_mono : StrictMono s) (hs0 : 2 ≤ s 0)
    (hs_double : ∀ k, s (k + 1) ≤ 2 * s k) (n j : ℕ) (hj : j ≤ n) :
    (s j : ℝ) / (s n : ℝ) ≤ brownGapReal s j (nestedScaleAlpha s n) :=
  (nestedScaleAlpha_combined_invariant hs_mono hs0 hs_double n).1 j hj

/-- Under `StrictMono s`, `2 ≤ s 0`, and `∀ k, s (k + 1) ≤ 2 * s k`, consecutive left endpoints
satisfy `nestedScaleAlpha s n ≤ nestedScaleAlpha s (n + 1)`. -/
theorem nestedScaleAlpha_le_succ {s : ℕ → ℕ} (hs_mono : StrictMono s) (hs0 : 2 ≤ s 0)
    (hs_double : ∀ k, s (k + 1) ≤ 2 * s k) (n : ℕ) :
    nestedScaleAlpha s n ≤ nestedScaleAlpha s (n + 1) := by
  obtain ⟨hgap, hlo⟩ := nestedScaleAlpha_combined_invariant hs_mono hs0 hs_double n
  rw [nestedScaleAlpha_succ]
  exact (nestedScaleAlphaStep_invariant hs_mono hs0 hs_double n hgap hlo).2.1

/-- Under `StrictMono s`, `2 ≤ s 0`, and `∀ k, s (k + 1) ≤ 2 * s k`, the left-endpoint sequence
`nestedScaleAlpha s` is monotone nondecreasing. -/
theorem nestedScaleAlpha_monotone {s : ℕ → ℕ} (hs_mono : StrictMono s) (hs0 : 2 ≤ s 0)
    (hs_double : ∀ k, s (k + 1) ≤ 2 * s k) :
    Monotone (nestedScaleAlpha s) :=
  monotone_nat_of_le_succ (nestedScaleAlpha_le_succ hs_mono hs0 hs_double)

/-- Under `StrictMono s`, `2 ≤ s 0`, and `∀ k, s (k + 1) ≤ 2 * s k`, consecutive right endpoints
satisfy strict decrease `nestedScaleBeta s (n + 1) < nestedScaleBeta s n`. -/
theorem nestedScaleBeta_succ_lt {s : ℕ → ℕ} (hs_mono : StrictMono s) (hs0 : 2 ≤ s 0)
    (hs_double : ∀ k, s (k + 1) ≤ 2 * s k) (n : ℕ) :
    nestedScaleBeta s (n + 1) < nestedScaleBeta s n := by
  obtain ⟨hgap, hlo⟩ := nestedScaleAlpha_combined_invariant hs_mono hs0 hs_double n
  rw [nestedScaleBeta_def, nestedScaleBeta_def, nestedScaleAlpha_succ]
  exact (nestedScaleAlphaStep_invariant hs_mono hs0 hs_double n hgap hlo).2.2

/-- Under `StrictMono s`, `2 ≤ s 0`, and `∀ k, s (k + 1) ≤ 2 * s k`, the right-endpoint sequence
`nestedScaleBeta s` is strictly decreasing. -/
theorem nestedScaleBeta_strictAnti {s : ℕ → ℕ} (hs_mono : StrictMono s) (hs0 : 2 ≤ s 0)
    (hs_double : ∀ k, s (k + 1) ≤ 2 * s k) :
    StrictAnti (nestedScaleBeta s) :=
  strictAnti_nat_of_succ_lt (nestedScaleBeta_succ_lt hs_mono hs0 hs_double)

/-- Under `StrictMono s`, `2 ≤ s 0`, and `∀ k, s (k + 1) ≤ 2 * s k`, the endpoints satisfy
`1 / (s 0 : ℝ) ≤ nestedScaleAlpha s n < nestedScaleBeta s n ≤ 2 / (s 0 : ℝ)` for every `n`. -/
theorem nestedScaleAlpha_bounds {s : ℕ → ℕ} (hs_mono : StrictMono s) (hs0 : 2 ≤ s 0)
    (hs_double : ∀ k, s (k + 1) ≤ 2 * s k) (n : ℕ) :
    1 / (s 0 : ℝ) ≤ nestedScaleAlpha s n ∧
      nestedScaleAlpha s n < nestedScaleBeta s n ∧
      nestedScaleBeta s n ≤ 2 / (s 0 : ℝ) := by
  have hlo : 1 / (s 0 : ℝ) ≤ nestedScaleAlpha s n :=
    (nestedScaleAlpha_combined_invariant hs_mono hs0 hs_double n).2
  have hsn_pos : (0 : ℝ) < (s n : ℝ) := cast_pos_of_strictMono_of_two_le hs_mono hs0 n
  have hlt : nestedScaleAlpha s n < nestedScaleBeta s n := by
    rw [nestedScaleBeta_def]
    linarith [one_div_pos.mpr hsn_pos]
  have hbeta0 : nestedScaleBeta s 0 = 2 / (s 0 : ℝ) := by
    rw [nestedScaleBeta_def, nestedScaleAlpha_zero]
    ring
  have hhi : nestedScaleBeta s n ≤ 2 / (s 0 : ℝ) := by
    rw [← hbeta0]
    exact (nestedScaleBeta_strictAnti hs_mono hs0 hs_double).antitone (Nat.zero_le n)
  exact ⟨hlo, hlt, hhi⟩

/-- Under `StrictMono s`, `2 ≤ s 0`, and `∀ k, s (k + 1) ≤ 2 * s k`, consecutive half-open
intervals satisfy `nestedScaleInterval s (n + 1) ⊆ nestedScaleInterval s n`. -/
theorem nestedScaleInterval_succ_subset {s : ℕ → ℕ} (hs_mono : StrictMono s) (hs0 : 2 ≤ s 0)
    (hs_double : ∀ k, s (k + 1) ≤ 2 * s k) (n : ℕ) :
    nestedScaleInterval s (n + 1) ⊆ nestedScaleInterval s n := by
  intro x hx
  rw [mem_nestedScaleInterval_iff] at hx ⊢
  exact ⟨(nestedScaleAlpha_le_succ hs_mono hs0 hs_double n).trans hx.1,
    hx.2.trans (nestedScaleBeta_succ_lt hs_mono hs0 hs_double n)⟩

/-- Under `StrictMono s`, `2 ≤ s 0`, and `∀ k, s (k + 1) ≤ 2 * s k`, consecutive half-open
intervals are strictly nested: `nestedScaleInterval s (n + 1) ⊂ nestedScaleInterval s n`. -/
theorem nestedScaleInterval_succ_ssubset {s : ℕ → ℕ} (hs_mono : StrictMono s) (hs0 : 2 ≤ s 0)
    (hs_double : ∀ k, s (k + 1) ≤ 2 * s k) (n : ℕ) :
    nestedScaleInterval s (n + 1) ⊂ nestedScaleInterval s n := by
  rw [Set.ssubset_iff_subset_ne]
  refine ⟨nestedScaleInterval_succ_subset hs_mono hs0 hs_double n, ?_⟩
  intro heq
  have hmem_n : nestedScaleBeta s (n + 1) ∈ nestedScaleInterval s n := by
    rw [mem_nestedScaleInterval_iff]
    refine ⟨?_, nestedScaleBeta_succ_lt hs_mono hs0 hs_double n⟩
    exact (nestedScaleAlpha_le_succ hs_mono hs0 hs_double n).trans
      (nestedScaleAlpha_bounds hs_mono hs0 hs_double (n + 1)).2.1.le
  rw [← heq, mem_nestedScaleInterval_iff] at hmem_n
  exact lt_irrefl _ hmem_n.2

/-- Under `StrictMono s`, `2 ≤ s 0`, and `∀ k, s (k + 1) ≤ 2 * s k`, for every
`x ∈ nestedScaleInterval s n` and `j ≤ n`, `floorScaleSeq s x` satisfies the Brown prefix-sum
inequality `floorScaleSeq s x j ≤ 1 + ∑ i ∈ Finset.range j, floorScaleSeq s x i`. -/
theorem floorScaleSeq_le_one_add_sum_of_mem_nestedScaleInterval {s : ℕ → ℕ}
    (hs_mono : StrictMono s) (hs0 : 2 ≤ s 0) (hs_double : ∀ k, s (k + 1) ≤ 2 * s k)
    {n j : ℕ} {x : ℝ} (hx : x ∈ nestedScaleInterval s n) (hj : j ≤ n) :
    floorScaleSeq s x j ≤ 1 + ∑ i ∈ Finset.range j, floorScaleSeq s x i := by
  rw [mem_nestedScaleInterval_iff, nestedScaleBeta_def] at hx
  have hs0_pos : (0 : ℝ) < (s 0 : ℝ) := cast_pos_of_strictMono_of_two_le hs_mono hs0 0
  have hα_nonneg : 0 ≤ nestedScaleAlpha s n :=
    (one_div_nonneg.mpr hs0_pos.le).trans (nestedScaleAlpha_bounds hs_mono hs0 hs_double n).1
  have hu0 : 0 ≤ x - nestedScaleAlpha s n := sub_nonneg.mpr hx.1
  have hu1 : x - nestedScaleAlpha s n < 1 / (s n : ℝ) := by linarith
  have hadd : nestedScaleAlpha s n + (x - nestedScaleAlpha s n) = x :=
    add_sub_cancel (nestedScaleAlpha s n) x
  simpa only [hadd] using
    floorScaleSeq_add_le_one_add_sum_of_brownGapReal_ge_div
      hα_nonneg
      (pos_of_strictMono_of_two_le hs_mono hs0 j)
      (pos_of_strictMono_of_two_le hs_mono hs0 n)
      (nestedScaleAlpha_brownGapReal_ge hs_mono hs0 hs_double n j hj)
      hu0 hu1

/-- Under `StrictMono s`, `2 ≤ s 0`, and `∀ k, s (k + 1) ≤ 2 * s k`, for every
`x ∈ nestedScaleInterval s n`, the initial floor-scaled term satisfies `floorScaleSeq s x 0 = 1`.
-/
theorem floorScaleSeq_zero_eq_one_of_mem_nestedScaleInterval {s : ℕ → ℕ}
    (hs_mono : StrictMono s) (hs0 : 2 ≤ s 0) (hs_double : ∀ k, s (k + 1) ≤ 2 * s k)
    {n : ℕ} {x : ℝ} (hx : x ∈ nestedScaleInterval s n) :
    floorScaleSeq s x 0 = 1 := by
  rw [mem_nestedScaleInterval_iff] at hx
  obtain ⟨hlo, _, hhi⟩ := nestedScaleAlpha_bounds hs_mono hs0 hs_double n
  exact floorScaleSeq_eq_one_of_mem_Ico (by omega) (hlo.trans hx.1) (hx.2.trans_le hhi)

/-! ### 4. Common Limit and Strong Completeness -/

/-- Supremum of the left-endpoint sequence `nestedScaleAlpha s`, serving as the common limit of
the nested intervals `nestedScaleInterval s n` when `s` is strictly increasing with `2 ≤ s 0` and
`∀ n, s (n + 1) ≤ 2 * s n`. -/
@[expose] noncomputable def nestedScaleLimit (s : ℕ → ℕ) : ℝ :=
  sSup (Set.range (nestedScaleAlpha s))

/-- Definitional equality for `PaperLib.Nat.nestedScaleLimit`. -/
theorem nestedScaleLimit_def (s : ℕ → ℕ) :
    nestedScaleLimit s = sSup (Set.range (nestedScaleAlpha s)) :=
  rfl

private lemma bddAbove_range_nestedScaleAlpha {s : ℕ → ℕ} (hs_mono : StrictMono s) (hs0 : 2 ≤ s 0)
    (hs_double : ∀ n, s (n + 1) ≤ 2 * s n) :
    BddAbove (Set.range (nestedScaleAlpha s)) := by
  refine ⟨2 / (s 0 : ℝ), ?_⟩
  rintro _ ⟨n, rfl⟩
  obtain ⟨_, hlt, hhi⟩ := nestedScaleAlpha_bounds hs_mono hs0 hs_double n
  exact hlt.le.trans hhi

/-- Under `StrictMono s`, `2 ≤ s 0`, and `∀ n, s (n + 1) ≤ 2 * s n`, the left-endpoint sequence
`nestedScaleAlpha s` converges to `nestedScaleLimit s`. -/
theorem nestedScaleAlpha_tendsto_nestedScaleLimit {s : ℕ → ℕ} (hs_mono : StrictMono s)
    (hs0 : 2 ≤ s 0) (hs_double : ∀ n, s (n + 1) ≤ 2 * s n) :
    Filter.Tendsto (nestedScaleAlpha s) Filter.atTop (nhds (nestedScaleLimit s)) := by
  rw [nestedScaleLimit_def]
  exact tendsto_atTop_isLUB (nestedScaleAlpha_monotone hs_mono hs0 hs_double)
    (isLUB_csSup (Set.range_nonempty _)
      (bddAbove_range_nestedScaleAlpha hs_mono hs0 hs_double))

/-- Under `StrictMono s`, `2 ≤ s 0`, and `∀ n, s (n + 1) ≤ 2 * s n`, the right-endpoint sequence
`nestedScaleBeta s` converges to `nestedScaleLimit s`. -/
theorem nestedScaleBeta_tendsto_nestedScaleLimit {s : ℕ → ℕ} (hs_mono : StrictMono s)
    (hs0 : 2 ≤ s 0) (hs_double : ∀ n, s (n + 1) ≤ 2 * s n) :
    Filter.Tendsto (nestedScaleBeta s) Filter.atTop (nhds (nestedScaleLimit s)) := by
  have hs_atTop : Filter.Tendsto (fun n ↦ (s n : ℝ)) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun n ↦ Nat.cast_le.mpr (hs_mono.id_le n))
      tendsto_natCast_atTop_atTop
  have hinv_zero : Filter.Tendsto (fun n ↦ 1 / (s n : ℝ)) Filter.atTop (nhds 0) :=
    hs_atTop.const_div_atTop 1
  have hsum := (nestedScaleAlpha_tendsto_nestedScaleLimit hs_mono hs0 hs_double).add hinv_zero
  rw [add_zero] at hsum
  refine hsum.congr fun n ↦ ?_
  exact (nestedScaleBeta_def s n).symm

/-- Under `StrictMono s`, `2 ≤ s 0`, and `∀ n, s (n + 1) ≤ 2 * s n`, the common limit
`nestedScaleLimit s` belongs to every nested interval `nestedScaleInterval s N`. -/
theorem nestedScaleLimit_mem_nestedScaleInterval {s : ℕ → ℕ} (hs_mono : StrictMono s)
    (hs0 : 2 ≤ s 0) (hs_double : ∀ n, s (n + 1) ≤ 2 * s n) (N : ℕ) :
    nestedScaleLimit s ∈ nestedScaleInterval s N := by
  rw [mem_nestedScaleInterval_iff]
  refine ⟨?_, ?_⟩
  · rw [nestedScaleLimit_def]
    exact le_csSup (bddAbove_range_nestedScaleAlpha hs_mono hs0 hs_double) (Set.mem_range_self N)
  · have hle_succ : nestedScaleLimit s ≤ nestedScaleBeta s (N + 1) := by
      refine le_of_tendsto (nestedScaleBeta_tendsto_nestedScaleLimit hs_mono hs0 hs_double) ?_
      exact Filter.eventually_atTop.mpr
        ⟨N + 1, fun k hk ↦ (nestedScaleBeta_strictAnti hs_mono hs0 hs_double).antitone hk⟩
    exact hle_succ.trans_lt (nestedScaleBeta_succ_lt hs_mono hs0 hs_double N)

/-- Under `StrictMono s`, `2 ≤ s 0`, and `∀ n, s (n + 1) ≤ 2 * s n`, the common limit
`nestedScaleLimit s` satisfies `1 / (s 0 : ℝ) ≤ nestedScaleLimit s < 2 / (s 0 : ℝ)`. -/
theorem nestedScaleLimit_mem_Ico {s : ℕ → ℕ} (hs_mono : StrictMono s) (hs0 : 2 ≤ s 0)
    (hs_double : ∀ n, s (n + 1) ≤ 2 * s n) :
    1 / (s 0 : ℝ) ≤ nestedScaleLimit s ∧ nestedScaleLimit s < 2 / (s 0 : ℝ) := by
  have h0 := mem_nestedScaleInterval_iff.mp
    (nestedScaleLimit_mem_nestedScaleInterval hs_mono hs0 hs_double 0)
  rw [nestedScaleAlpha_zero, nestedScaleBeta_def, nestedScaleAlpha_zero] at h0
  have htwo : 1 / (s 0 : ℝ) + 1 / (s 0 : ℝ) = 2 / (s 0 : ℝ) := by ring
  rwa [htwo] at h0

/-- Under `StrictMono s`, `2 ≤ s 0`, and `∀ n, s (n + 1) ≤ 2 * s n`, the common limit
`nestedScaleLimit s` satisfies `0 < nestedScaleLimit s < 1`. -/
theorem nestedScaleLimit_mem_Ioo_zero_one {s : ℕ → ℕ} (hs_mono : StrictMono s) (hs0 : 2 ≤ s 0)
    (hs_double : ∀ n, s (n + 1) ≤ 2 * s n) :
    0 < nestedScaleLimit s ∧ nestedScaleLimit s < 1 := by
  obtain ⟨hlo, hhi⟩ := nestedScaleLimit_mem_Ico hs_mono hs0 hs_double
  have hs0_real : (2 : ℝ) ≤ (s 0 : ℝ) := by exact_mod_cast hs0
  have hs0_pos : (0 : ℝ) < (s 0 : ℝ) := by linarith
  have hinv_pos : (0 : ℝ) < 1 / (s 0 : ℝ) := one_div_pos.mpr hs0_pos
  have hdiv_le_one : 2 / (s 0 : ℝ) ≤ 1 := (div_le_one hs0_pos).mpr hs0_real
  exact ⟨hinv_pos.trans_le hlo, hhi.trans_le hdiv_le_one⟩

/-- For any strictly increasing sequence `s : ℕ → ℕ` with `2 ≤ s 0` and `∀ n, s (n + 1) ≤ 2 * s n`,
`floorScaleSeq s (nestedScaleLimit s)` is strongly complete. -/
theorem nestedScaleLimit_isStronglyCompleteSeq {s : ℕ → ℕ} (hs_mono : StrictMono s)
    (hs0 : 2 ≤ s 0) (hs_double : ∀ n, s (n + 1) ≤ 2 * s n) :
    IsStronglyCompleteSeq (floorScaleSeq s (nestedScaleLimit s)) := by
  have h0 : floorScaleSeq s (nestedScaleLimit s) 0 = 1 :=
    floorScaleSeq_zero_eq_one_of_mem_nestedScaleInterval hs_mono hs0 hs_double
      (nestedScaleLimit_mem_nestedScaleInterval hs_mono hs0 hs_double 0)
  have hmono : Monotone (floorScaleSeq s (nestedScaleLimit s)) :=
    floorScaleSeq_monotone hs_mono.monotone
      (nestedScaleLimit_mem_Ioo_zero_one hs_mono hs0 hs_double).1.le
  rw [isStronglyCompleteSeq_iff_brown h0 hmono]
  intro j _
  exact floorScaleSeq_le_one_add_sum_of_mem_nestedScaleInterval hs_mono hs0 hs_double
    (nestedScaleLimit_mem_nestedScaleInterval hs_mono hs0 hs_double j) le_rfl

/-- Under `StrictMono s`, `2 ≤ s 0`, and `∀ n, s (n + 1) ≤ 2 * s n`, the common limit
`nestedScaleLimit s` belongs to `stronglyCompleteScaleSet s`. -/
theorem nestedScaleLimit_mem_stronglyCompleteScaleSet {s : ℕ → ℕ} (hs_mono : StrictMono s)
    (hs0 : 2 ≤ s 0) (hs_double : ∀ n, s (n + 1) ≤ 2 * s n) :
    nestedScaleLimit s ∈ stronglyCompleteScaleSet s :=
  mem_stronglyCompleteScaleSet_iff.mpr
    ⟨(nestedScaleLimit_mem_Ioo_zero_one hs_mono hs0 hs_double).1,
      nestedScaleLimit_isStronglyCompleteSeq hs_mono hs0 hs_double⟩

/-- Strong completeness under a global doubling bound: for any strictly increasing sequence
`s : ℕ → ℕ` of positive integers with `s (n + 1) ≤ 2 * s n` for all `n`, there exists
`α ∈ (0, 1)` such that `floorScaleSeq s α` is strongly complete; moreover, when `2 ≤ s 0`, `α`
satisfies `1 / (s 0 : ℝ) ≤ α < 2 / (s 0 : ℝ)`. -/
theorem exists_stronglyComplete_scale_of_le_two_mul {s : ℕ → ℕ} (hs_mono : StrictMono s)
    (hs_pos : ∀ n, 0 < s n) (hs_double : ∀ n, s (n + 1) ≤ 2 * s n) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧
      (2 ≤ s 0 → 1 / (s 0 : ℝ) ≤ α ∧ α < 2 / (s 0 : ℝ)) ∧
      IsStronglyCompleteSeq (floorScaleSeq s α) := by
  by_cases hs0 : 2 ≤ s 0
  · obtain ⟨h0, h1⟩ := nestedScaleLimit_mem_Ioo_zero_one hs_mono hs0 hs_double
    exact ⟨nestedScaleLimit s, h0, h1,
      fun _ ↦ nestedScaleLimit_mem_Ico hs_mono hs0 hs_double,
      nestedScaleLimit_isStronglyCompleteSeq hs_mono hs0 hs_double⟩
  · have hs1 : 2 ≤ s 1 := by
      have h0pos : 0 < s 0 := hs_pos 0
      have hlt : s 0 < s 1 := hs_mono Nat.zero_lt_one
      omega
    have hs'_mono : StrictMono (fun n ↦ s (n + 1)) :=
      fun _ _ hab ↦ hs_mono (Nat.add_lt_add_right hab 1)
    have hs'_double : ∀ n, s (n + 1 + 1) ≤ 2 * s (n + 1) :=
      fun n ↦ hs_double (n + 1)
    obtain ⟨h0, h1⟩ := nestedScaleLimit_mem_Ioo_zero_one hs'_mono hs1 hs'_double
    have hstrong' := nestedScaleLimit_isStronglyCompleteSeq hs'_mono hs1 hs'_double
    rw [floorScaleSeq_shift] at hstrong'
    exact ⟨nestedScaleLimit (fun n ↦ s (n + 1)), h0, h1,
      fun h ↦ (hs0 h).elim, hstrong'.of_shift⟩

/-- Strong completeness under an eventual doubling bound: for any strictly increasing sequence
`s : ℕ → ℕ` of positive integers satisfying `s (n + 1) ≤ 2 * s n` for all sufficiently large `n`,
there exists `α ∈ (0, 1)` such that `floorScaleSeq s α` is strongly complete. -/
theorem exists_stronglyComplete_scale_of_eventually_le_two_mul {s : ℕ → ℕ}
    (hs_mono : StrictMono s) (hs_pos : ∀ n, 0 < s n)
    (hs_double : ∀ᶠ n in Filter.atTop, s (n + 1) ≤ 2 * s n) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧ IsStronglyCompleteSeq (floorScaleSeq s α) := by
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.mp hs_double
  set m : ℕ := max n₀ 1
  have hsm : 2 ≤ s (0 + m) := by
    rw [Nat.zero_add]
    have h0pos : 0 < s 0 := hs_pos 0
    have h01 : s 0 < s 1 := hs_mono Nat.zero_lt_one
    have h1m : s 1 ≤ s m := hs_mono.monotone (le_max_right n₀ 1)
    omega
  have hs'_mono : StrictMono (fun n ↦ s (n + m)) :=
    fun _ _ hab ↦ hs_mono (Nat.add_lt_add_right hab m)
  have hs'_double : ∀ n, s (n + 1 + m) ≤ 2 * s (n + m) := fun n ↦ by
    have hge : n₀ ≤ n + m := (le_max_left n₀ 1).trans (Nat.le_add_left m n)
    have hstep := hn₀ (n + m) hge
    rwa [show n + m + 1 = n + 1 + m by omega] at hstep
  obtain ⟨h0, h1⟩ := nestedScaleLimit_mem_Ioo_zero_one hs'_mono hsm hs'_double
  have hstrong' := nestedScaleLimit_isStronglyCompleteSeq hs'_mono hsm hs'_double
  rw [floorScaleSeq_shift] at hstrong'
  exact ⟨nestedScaleLimit (fun n ↦ s (n + m)), h0, h1, hstrong'.of_shift⟩

/-- For any strictly increasing sequence `s : ℕ → ℕ` of positive integers satisfying
`s (n + 1) ≤ 2 * s n` eventually, the strongly complete scaling set `stronglyCompleteScaleSet s`
intersects `Set.Ioo (0 : ℝ) 1`. -/
theorem exists_mem_stronglyCompleteScaleSet_Ioo_of_eventually_le_two_mul {s : ℕ → ℕ}
    (hs_mono : StrictMono s) (hs_pos : ∀ n, 0 < s n)
    (hs_double : ∀ᶠ n in Filter.atTop, s (n + 1) ≤ 2 * s n) :
    ∃ α ∈ Set.Ioo (0 : ℝ) 1, α ∈ stronglyCompleteScaleSet s := by
  obtain ⟨α, h0, h1, hstrong⟩ :=
    exists_stronglyComplete_scale_of_eventually_le_two_mul hs_mono hs_pos hs_double
  exact ⟨α, ⟨h0, h1⟩, mem_stronglyCompleteScaleSet_iff.mpr ⟨h0, hstrong⟩⟩

end PaperLib.Nat
