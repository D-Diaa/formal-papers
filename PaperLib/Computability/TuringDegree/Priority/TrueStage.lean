module

public import Mathlib.Data.Set.Card
public import Mathlib.Order.Lattice.Nat
public import TauCeti.Computability.Enumeration.Code
public import TauCeti.Computability.TuringDegree
public import TauCeti.Data.Nat.BitIndices

import TauCeti.Computability.Primrec.FiniteSet
import TauCeti.Computability.RE
import TauCeti.Computability.RecursiveIn

/-!
# Least Fresh Entries, Deficiency Stages, and True Stages

Along a finite-stage enumeration `A : ℕ → Finset ℕ` with fresh transition batches
`fresh A s = A (s + 1) \ A s` and union `stageLimit A = ⋃ s, (A s : Set ℕ)`, arbitrary stages can
exhibit spurious bounded oracle computations whose uses are later injured when small numbers enter
`A`. Dekker (1954) introduced the *deficiency stages*—also called *nonbranching stages* or *true
stages* (Lachlan 1966; Soare 1987, Chapters V.2 and VIII.3)—at which `fresh A s` is nonempty and
no later stage transition enumerates an element strictly below the least fresh entry
`leastFresh A s`.

At any true stage `s` of a monotone enumeration `A`, the finite stage `A (s + 1)` already agrees
with `stageLimit A` on the closed prefix `[0, leastFresh A s]`. Consequently, `leastFresh A` grows
strictly along `trueStages A`, every nonempty tail `stageLimit A \ A s₀` realizes its minimum as
`leastFresh A s` at a unique stage `s ≥ s₀` which is automatically a true stage, `trueStages A` is
infinite if and only if `stageLimit A` is infinite, and—when the binary finite-set codes of `A` are
computable—the complement `(trueStages A)ᶜ` is computably enumerable and `trueStages A` has the
exact same Turing degree as `stageLimit A` (Dekker's deficiency theorem).

## Main declarations

* `PaperLib.Priority.leastFresh?`: the optional least fresh entry `min (fresh A s)` in `Option ℕ`,
  returning `none` when `fresh A s = ∅`.
* `PaperLib.Priority.leastFresh`: the totalized least fresh value `(leastFresh? A s).getD 0` in `ℕ`.
* `PaperLib.Priority.IsTrueStage`: predicate asserting that `fresh A s` is nonempty and every later
  fresh entry `y ∈ fresh A t` (`t > s`) satisfies `leastFresh A s ≤ y`.
* `PaperLib.Priority.trueStages`: the set `{s | IsTrueStage A s}` of true stages of `A`.
* `PaperLib.Priority.isTrueStage_iff_forall_gt_lt`,
  `PaperLib.Priority.isTrueStage_iff_mem_succ_iff_mem_stageLimit`,
  `PaperLib.Priority.isTrueStage_iff_forall_ge_mem_iff`,
  `PaperLib.Priority.isTrueStage_tfae_of_nonempty`: fourfold prefix-settlement characterization
  of true stages under monotone stages.
* `PaperLib.Priority.strictMonoOn_leastFresh_trueStages`,
  `PaperLib.Priority.finite_trueStages_leastFresh_lt`,
  `PaperLib.Priority.ncard_trueStages_leastFresh_lt_le`: strict growth of `leastFresh A` on
  `trueStages A` and the counting bound `≤ N` below threshold `N`.
* `PaperLib.Priority.exists_isTrueStage_ge_of_sdiff_nonempty`,
  `PaperLib.Priority.existsUnique_isTrueStage_leastFresh_eq_sInf_sdiff`,
  `PaperLib.Priority.infinite_trueStages_iff_sdiff_zero`,
  `PaperLib.Priority.infinite_trueStages_iff_stageLimit`,
  `PaperLib.Priority.finite_trueStages_and_ncard_le_of_finite_sdiff_zero`: tail-minimum
  true-stage realization, infinitude equivalences, and finite cardinality bound.
* `PaperLib.Priority.primrec_leastFresh?`, `PaperLib.Priority.primrec_leastFresh`,
  `PaperLib.Priority.computable_leastFresh?`, `PaperLib.Priority.computable_leastFresh`,
  `PaperLib.Priority.computablePred_fresh_nonempty`,
  `PaperLib.Priority.computable₂_indicator_stages`, `PaperLib.Priority.rePred_not_isTrueStage`,
  `PaperLib.Priority.rePred_mem_compl_trueStages`: primitive recursiveness, computability, and
  co-enumerability of true stages.
* `PaperLib.Priority.trueStages_turingReducible_stageLimit`,
  `PaperLib.Priority.stageLimit_turingReducible_trueStages`,
  `PaperLib.Priority.trueStages_turingEquivalent_stageLimit`,
  `PaperLib.Priority.computablePred_mem_stageLimit_iff_trueStages`,
  `PaperLib.Priority.exists_stages_trueStages_turingEquivalent_of_rePred`: Dekker's deficiency
  theorem (`trueStages A ≡ᵀ stageLimit A`) and its set-level presentation for c.e. sets.
-/

public section

open Set TauCeti.Enumeration
open scoped Computability

namespace PaperLib.Priority

/-! ### Optional and totalized least fresh entries, and true stages -/

section Defs

/-- The optional least fresh entry `min (fresh A s)` entering in the transition from stage `s` to
`s + 1`, or `none` when `fresh A s = ∅`. -/
def leastFresh? (A : ℕ → Finset ℕ) (s : ℕ) : Option ℕ :=
  if h : (fresh A s).Nonempty then some ((fresh A s).min' h) else none

/-- Explicit conditional formula for `leastFresh?`. -/
theorem leastFresh?_def (A : ℕ → Finset ℕ) (s : ℕ) :
    leastFresh? A s = if h : (fresh A s).Nonempty then some ((fresh A s).min' h) else none := by
  rfl

variable {A : ℕ → Finset ℕ} {s x y : ℕ}

/-- `leastFresh? A s` is `none` if and only if `fresh A s` is empty. -/
@[simp, grind =]
theorem leastFresh?_eq_none_iff : leastFresh? A s = none ↔ fresh A s = ∅ := by
  rw [leastFresh?_def]
  split_ifs with h
  · simp [h.ne_empty]
  · simp [Finset.not_nonempty_iff_eq_empty.mp h]

/-- When `fresh A s` is empty, `leastFresh? A s` is `none`. -/
theorem leastFresh?_of_fresh_eq_empty (h : fresh A s = ∅) : leastFresh? A s = none :=
  leastFresh?_eq_none_iff.mpr h

/-- `leastFresh? A s` is `some` if and only if `fresh A s` is nonempty. -/
@[simp, grind =]
theorem leastFresh?_isSome_iff : (leastFresh? A s).isSome ↔ (fresh A s).Nonempty := by
  rw [Option.isSome_iff_ne_none, Ne, leastFresh?_eq_none_iff, Finset.nonempty_iff_ne_empty]

/-- `leastFresh? A s` is non-`none` if and only if `fresh A s` is nonempty. -/
theorem leastFresh?_ne_none_iff : leastFresh? A s ≠ none ↔ (fresh A s).Nonempty := by
  rw [Ne, leastFresh?_eq_none_iff, Finset.nonempty_iff_ne_empty]

/-- `leastFresh? A s = some x` holds if and only if `x` is the least element of `fresh A s`. -/
@[grind =]
theorem leastFresh?_eq_some_iff :
    leastFresh? A s = some x ↔ x ∈ fresh A s ∧ ∀ y ∈ fresh A s, x ≤ y := by
  rw [leastFresh?_def]
  split_ifs with h
  · simp only [Option.some.injEq]
    refine ⟨?_, fun ⟨hx, hle⟩ ↦
      le_antisymm ((fresh A s).min'_le x hx) (hle _ ((fresh A s).min'_mem h))⟩
    rintro rfl
    exact ⟨(fresh A s).min'_mem h, fun y hy ↦ (fresh A s).min'_le y hy⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at h
    simp [h]

/-- An output of `leastFresh? A s` belongs to `fresh A s`. -/
theorem mem_fresh_of_leastFresh?_eq_some (h : leastFresh? A s = some x) : x ∈ fresh A s :=
  (leastFresh?_eq_some_iff.mp h).1

/-- An output of `leastFresh? A s` is a lower bound on `fresh A s`. -/
theorem le_of_leastFresh?_eq_some (h : leastFresh? A s = some x) (hy : y ∈ fresh A s) : x ≤ y :=
  (leastFresh?_eq_some_iff.mp h).2 y hy

/-- Least-element search on the binary finite-set code of `fresh A s` computes `leastFresh? A s`. -/
theorem leastFresh?_eq_leastBitIndex (A : ℕ → Finset ℕ) (s : ℕ) :
    leastFresh? A s = Nat.leastBitIndex (Finset.equivBitIndices.symm (fresh A s)) := by
  cases h : Nat.leastBitIndex (Finset.equivBitIndices.symm (fresh A s)) with
  | none =>
    rw [Nat.leastBitIndex_eq_none_iff] at h
    have hempty : fresh A s = ∅ := by
      apply Finset.equivBitIndices.symm.injective
      simpa using h
    exact leastFresh?_eq_none_iff.mpr hempty
  | some k =>
    rw [Nat.leastBitIndex_eq_some_iff, Finset.equivBitIndices.apply_symm_apply] at h
    exact leastFresh?_eq_some_iff.mpr h

/-- The totalized least fresh value `min (fresh A s)` entering in the transition from stage `s` to
`s + 1`, defaulting to `0` when `fresh A s = ∅`. -/
def leastFresh (A : ℕ → Finset ℕ) (s : ℕ) : ℕ :=
  (leastFresh? A s).getD 0

/-- `leastFresh A s` is `(leastFresh? A s).getD 0`. -/
theorem leastFresh_def (A : ℕ → Finset ℕ) (s : ℕ) :
    leastFresh A s = (leastFresh? A s).getD 0 := by
  rfl

/-- When `fresh A s` is empty, `leastFresh A s` defaults to `0`. -/
@[simp]
theorem leastFresh_of_fresh_eq_empty (h : fresh A s = ∅) : leastFresh A s = 0 := by
  rw [leastFresh_def, leastFresh?_eq_none_iff.mpr h, Option.getD_none]

/-- Evaluates `leastFresh A s` when `leastFresh? A s = some x`. -/
theorem leastFresh_eq_of_leastFresh?_eq_some (h : leastFresh? A s = some x) :
    leastFresh A s = x := by
  rw [leastFresh_def, h, Option.getD_some]

/-- On a nonempty fresh batch, `leastFresh A s` equals `(fresh A s).min'`. -/
theorem leastFresh_eq_min' (h : (fresh A s).Nonempty) :
    leastFresh A s = (fresh A s).min' h := by
  simp only [leastFresh_def, leastFresh?_def, h, ↓reduceDIte, Option.getD_some]

/-- When `fresh A s` is nonempty, `leastFresh A s` belongs to `fresh A s`. -/
theorem leastFresh_mem_fresh_of_nonempty (h : (fresh A s).Nonempty) :
    leastFresh A s ∈ fresh A s := by
  rw [leastFresh_eq_min' h]
  exact (fresh A s).min'_mem h

/-- Every element of `fresh A s` is at least `leastFresh A s`. -/
theorem leastFresh_le_of_mem_fresh (hy : y ∈ fresh A s) : leastFresh A s ≤ y := by
  have h : (fresh A s).Nonempty := ⟨y, hy⟩
  rw [leastFresh_eq_min' h]
  exact (fresh A s).min'_le y hy

/-- When `fresh A s` is nonempty, `leastFresh? A s` returns `some (leastFresh A s)`. -/
theorem leastFresh?_eq_some_leastFresh_of_nonempty (h : (fresh A s).Nonempty) :
    leastFresh? A s = some (leastFresh A s) :=
  leastFresh?_eq_some_iff.mpr
    ⟨leastFresh_mem_fresh_of_nonempty h, fun _ hy ↦ leastFresh_le_of_mem_fresh hy⟩

/-- Characterizes `leastFresh A s = x` when `fresh A s` is nonempty. -/
theorem leastFresh_eq_iff_of_nonempty (h : (fresh A s).Nonempty) :
    leastFresh A s = x ↔ x ∈ fresh A s ∧ ∀ y ∈ fresh A s, x ≤ y := by
  rw [← Option.some_inj, ← leastFresh?_eq_some_leastFresh_of_nonempty h, leastFresh?_eq_some_iff]

/-- Stage `s` is a **true stage** (Dekker deficiency stage / nonbranching stage) of the
finite-stage enumeration `A` if `fresh A s` is nonempty and every element enumerated at a later
stage transition lies at or above `leastFresh A s`. -/
def IsTrueStage (A : ℕ → Finset ℕ) (s : ℕ) : Prop :=
  (fresh A s).Nonempty ∧ ∀ t > s, ∀ y ∈ fresh A t, leastFresh A s ≤ y

/-- Explicit conjunction defining `IsTrueStage`. -/
theorem isTrueStage_def (A : ℕ → Finset ℕ) (s : ℕ) :
    IsTrueStage A s = ((fresh A s).Nonempty ∧ ∀ t > s, ∀ y ∈ fresh A t, leastFresh A s ≤ y) := by
  rfl

/-- Logical characterization of `IsTrueStage A s`. -/
@[grind =]
theorem isTrueStage_iff :
    IsTrueStage A s ↔ (fresh A s).Nonempty ∧ ∀ t > s, ∀ y ∈ fresh A t, leastFresh A s ≤ y := by
  rfl

/-- An active true stage has a nonempty fresh transition batch. -/
theorem IsTrueStage.nonempty_fresh (hs : IsTrueStage A s) : (fresh A s).Nonempty :=
  hs.1

/-- At a true stage `s`, `leastFresh A s` belongs to `fresh A s`. -/
theorem IsTrueStage.leastFresh_mem_fresh (hs : IsTrueStage A s) :
    leastFresh A s ∈ fresh A s :=
  leastFresh_mem_fresh_of_nonempty hs.nonempty_fresh

/-- At a true stage `s`, every element entering at a later stage `t > s` is at least
`leastFresh A s`. -/
theorem IsTrueStage.leastFresh_le_of_gt {t : ℕ} (hs : IsTrueStage A s) (ht : s < t)
    (hy : y ∈ fresh A t) : leastFresh A s ≤ y :=
  hs.2 t ht y hy

/-- Characterizes failure of `IsTrueStage A s` without assuming monotonicity of `A`: either
`fresh A s` is empty or a later stage enumerates a fresh entry strictly below `leastFresh A s`. -/
theorem not_isTrueStage_iff :
    ¬ IsTrueStage A s ↔
      ¬ (fresh A s).Nonempty ∨ ∃ t > s, ∃ y < leastFresh A s, y ∈ fresh A t := by
  rw [isTrueStage_iff, not_and_or]
  refine or_congr_right ?_
  push Not
  exact exists_congr fun t ↦ and_congr_right fun _ ↦
    ⟨fun ⟨y, hy, hlt⟩ ↦ ⟨y, hlt, hy⟩, fun ⟨y, hlt, hy⟩ ↦ ⟨y, hy, hlt⟩⟩

/-- The set `{s | IsTrueStage A s}` of true stages of the finite-stage enumeration `A`. -/
def trueStages (A : ℕ → Finset ℕ) : Set ℕ :=
  {s | IsTrueStage A s}

/-- `trueStages A` is `{s | IsTrueStage A s}`. -/
theorem trueStages_def (A : ℕ → Finset ℕ) : trueStages A = {s | IsTrueStage A s} := by
  rfl

/-- Membership characterization for `trueStages A`. -/
@[simp, grind =]
theorem mem_trueStages_iff : s ∈ trueStages A ↔ IsTrueStage A s := by
  rfl

end Defs

/-! ### Concrete positive and negative witnesses -/

section Witnesses

/-- At stage `s`, the sole fresh entry of `Finset.range` is `s`. -/
@[simp]
theorem fresh_range (s : ℕ) : fresh Finset.range s = {s} := by
  ext x
  simp only [mem_fresh, Finset.mem_range, Finset.mem_singleton]
  omega

/-- At stage `s`, the optional least fresh entry of `Finset.range` is `some s`. -/
@[simp]
theorem leastFresh?_range (s : ℕ) : leastFresh? Finset.range s = some s := by
  rw [leastFresh?_eq_some_iff, fresh_range]
  simp

/-- At stage `s`, the least fresh entry of `Finset.range` is `s`. -/
@[simp]
theorem leastFresh_range (s : ℕ) : leastFresh Finset.range s = s :=
  leastFresh_eq_of_leastFresh?_eq_some (leastFresh?_range s)

/-- Every stage of the standard initial-segment enumeration `s ↦ Finset.range s` is a true stage. -/
theorem isTrueStage_range (s : ℕ) : IsTrueStage Finset.range s := by
  rw [isTrueStage_iff, fresh_range, leastFresh_range]
  refine ⟨Finset.singleton_nonempty s, fun t ht y hy ↦ ?_⟩
  rw [fresh_range, Finset.mem_singleton] at hy
  omega

/-- Every natural number is a true stage of `Finset.range`. -/
@[simp]
theorem trueStages_range : trueStages Finset.range = Set.univ :=
  Set.eq_univ_of_forall isTrueStage_range

/-- Non-vacuity witness: there exists a monotone finite-stage enumeration possessing a true
stage. -/
theorem exists_monotone_isTrueStage :
    ∃ (A : ℕ → Finset ℕ) (s : ℕ), Monotone A ∧ IsTrueStage A s :=
  ⟨Finset.range, 0, Finset.range_mono, isTrueStage_range 0⟩

/-- Non-tautology witness: there exists a monotone finite-stage enumeration and an active stage `s`
(`(fresh A s).Nonempty`) that is not a true stage, because `1` enters at stage `0` before `0`
enters at stage `1`. -/
theorem exists_monotone_nonempty_fresh_not_isTrueStage :
    ∃ (A : ℕ → Finset ℕ) (s : ℕ),
      Monotone A ∧ (fresh A s).Nonempty ∧ ¬ IsTrueStage A s := by
  let A : ℕ → Finset ℕ := fun s ↦ if s = 0 then ∅ else if s = 1 then {1} else {0, 1}
  have hA : Monotone A := by
    intro s t hst x hx
    dsimp only [A] at hx ⊢
    (split_ifs at hx ⊢ <;> simp_all); omega
  have hfresh0 : fresh A 0 = {1} := by
    ext x
    simp [mem_fresh, A]
  refine ⟨A, 0, hA, hfresh0 ▸ Finset.singleton_nonempty 1, ?_⟩
  rw [not_isTrueStage_iff]
  right
  refine ⟨1, Nat.zero_lt_one, 0, ?_, by simp [mem_fresh, A]⟩
  have hleast : leastFresh A 0 = 1 := by
    apply leastFresh_eq_of_leastFresh?_eq_some
    rw [leastFresh?_eq_some_iff, hfresh0]
    simp
  rw [hleast]
  exact Nat.zero_lt_one

end Witnesses

/-! ### Prefix settlement, strict growth, and infinitude under monotone stages -/

section MonotoneProperties

variable {A : ℕ → Finset ℕ}

/-- Under monotone stages, every fresh entry at a stage `t > s` after a true stage `s` is strictly
greater than `leastFresh A s`. -/
theorem IsTrueStage.leastFresh_lt_of_gt (hA : Monotone A) {s t y : ℕ}
    (hs : IsTrueStage A s) (ht : s < t) (hy : y ∈ fresh A t) :
    leastFresh A s < y := by
  refine lt_of_le_of_ne (hs.leastFresh_le_of_gt ht hy) fun heq ↦ ht.ne ?_
  exact unique_entry_stage hA hs.leastFresh_mem_fresh (heq ▸ hy)

/-- Under monotone stages, `s` is a true stage if and only if `fresh A s` is nonempty and every
later fresh entry is strictly above `leastFresh A s`. -/
theorem isTrueStage_iff_forall_gt_lt (hA : Monotone A) {s : ℕ} :
    IsTrueStage A s ↔
      (fresh A s).Nonempty ∧ ∀ t > s, ∀ y ∈ fresh A t, leastFresh A s < y :=
  ⟨fun hs ↦ ⟨hs.nonempty_fresh, fun _ ht _ hy ↦ hs.leastFresh_lt_of_gt hA ht hy⟩,
    fun ⟨hne, hlt⟩ ↦ isTrueStage_iff.mpr ⟨hne, fun t ht y hy ↦ (hlt t ht y hy).le⟩⟩

/-- At a true stage `s` of a monotone enumeration `A`, the next stage `A (s + 1)` already agrees
with `stageLimit A` on `[0, leastFresh A s]`. -/
theorem IsTrueStage.mem_succ_iff_mem_stageLimit (hA : Monotone A) {s y : ℕ}
    (hs : IsTrueStage A s) (hy : y ≤ leastFresh A s) :
    y ∈ A (s + 1) ↔ y ∈ stageLimit A := by
  refine limit_agrees_of_no_fresh_below hA (u := leastFresh A s + 1) ?_ y
    (Nat.lt_succ_of_le hy)
  intro t ht z hz hzf
  exact absurd (hs.leastFresh_lt_of_gt hA (Nat.lt_of_succ_le ht) hzf) (by omega)

/-- Under monotone stages, `s` is a true stage if and only if `fresh A s` is nonempty and
`A (s + 1)` agrees with `stageLimit A` on `[0, leastFresh A s]`. -/
theorem isTrueStage_iff_mem_succ_iff_mem_stageLimit (hA : Monotone A) {s : ℕ} :
    IsTrueStage A s ↔
      (fresh A s).Nonempty ∧ ∀ y ≤ leastFresh A s, y ∈ A (s + 1) ↔ y ∈ stageLimit A := by
  refine ⟨fun hs ↦ ⟨hs.nonempty_fresh, fun _ hy ↦ hs.mem_succ_iff_mem_stageLimit hA hy⟩, ?_⟩
  rintro ⟨hne, hlim⟩
  rw [isTrueStage_iff]
  refine ⟨hne, fun t ht y hy ↦ ?_⟩
  by_contra! hlt
  have hmem : y ∈ A (s + 1) := (hlim y hlt.le).mpr (mem_stageLimit_of_mem_fresh hy)
  exact (mem_fresh.mp hy).2 (hA (Nat.succ_le_of_lt ht) hmem)

/-- At a true stage `s` of a monotone enumeration `A`, every stage `t ≥ s + 1` agrees with
`A (s + 1)` on `[0, leastFresh A s]`. -/
theorem IsTrueStage.mem_succ_iff_mem_of_ge (hA : Monotone A) {s t y : ℕ}
    (hs : IsTrueStage A s) (ht : s + 1 ≤ t) (hy : y ≤ leastFresh A s) :
    y ∈ A (s + 1) ↔ y ∈ A t :=
  ⟨fun h ↦ hA ht h,
    fun h ↦ (hs.mem_succ_iff_mem_stageLimit hA hy).mpr (subset_stageLimit A t h)⟩

/-- Under monotone stages, `s` is a true stage if and only if `fresh A s` is nonempty and every
stage `t ≥ s + 1` agrees with `A (s + 1)` on `[0, leastFresh A s]`. -/
theorem isTrueStage_iff_forall_ge_mem_iff (hA : Monotone A) {s : ℕ} :
    IsTrueStage A s ↔
      (fresh A s).Nonempty ∧
        ∀ t ≥ s + 1, ∀ y ≤ leastFresh A s, y ∈ A (s + 1) ↔ y ∈ A t := by
  rw [isTrueStage_iff_mem_succ_iff_mem_stageLimit hA]
  refine and_congr_right fun _ ↦ ⟨fun hlim t ht y hy ↦ ?_, fun hge y hy ↦ ?_⟩
  · exact ⟨fun h ↦ hA ht h, fun h ↦ (hlim y hy).mpr (subset_stageLimit A t h)⟩
  · refine ⟨fun h ↦ subset_stageLimit A (s + 1) h, fun h ↦ ?_⟩
    obtain ⟨t, ht⟩ := mem_stageLimit.mp h
    exact (hge (max (s + 1) t) (le_max_left _ _) y hy).mpr (hA (le_max_right _ _) ht)

/-- Fourfold characterization of true stages at an active stage `fresh A s ≠ ∅` of a monotone
enumeration `A`. -/
theorem isTrueStage_tfae_of_nonempty (hA : Monotone A) {s : ℕ} (hne : (fresh A s).Nonempty) :
    [s ∈ trueStages A,
      ∀ t > s, ∀ y ∈ fresh A t, leastFresh A s < y,
      ∀ y ≤ leastFresh A s, y ∈ A (s + 1) ↔ y ∈ stageLimit A,
      ∀ t ≥ s + 1, ∀ y ≤ leastFresh A s, y ∈ A (s + 1) ↔ y ∈ A t].TFAE := by
  tfae_have 1 ↔ 2 := by
    rw [mem_trueStages_iff, isTrueStage_iff_forall_gt_lt hA, and_iff_right hne]
  tfae_have 1 ↔ 3 := by
    rw [mem_trueStages_iff, isTrueStage_iff_mem_succ_iff_mem_stageLimit hA, and_iff_right hne]
  tfae_have 1 ↔ 4 := by
    rw [mem_trueStages_iff, isTrueStage_iff_forall_ge_mem_iff hA, and_iff_right hne]
  tfae_finish

/-- Along true stages of a monotone enumeration, `leastFresh A` is strictly increasing. -/
theorem IsTrueStage.leastFresh_lt_leastFresh (hA : Monotone A) {s₁ s₂ : ℕ}
    (hs₁ : IsTrueStage A s₁) (hs₂ : IsTrueStage A s₂) (hlt : s₁ < s₂) :
    leastFresh A s₁ < leastFresh A s₂ :=
  hs₁.leastFresh_lt_of_gt hA hlt hs₂.leastFresh_mem_fresh

/-- `leastFresh A` is strictly monotone on `trueStages A` whenever `A` is monotone. -/
theorem strictMonoOn_leastFresh_trueStages (hA : Monotone A) :
    StrictMonoOn (leastFresh A) (trueStages A) :=
  fun _ hs₁ _ hs₂ hlt ↦ hs₁.leastFresh_lt_leastFresh hA hs₂ hlt

/-- `leastFresh A` is injective on `trueStages A` whenever `A` is monotone. -/
theorem injOn_leastFresh_trueStages (hA : Monotone A) :
    Set.InjOn (leastFresh A) (trueStages A) :=
  (strictMonoOn_leastFresh_trueStages hA).injOn

/-- For any monotone enumeration `A` and threshold `N`, only finitely many true stages satisfy
`leastFresh A s < N`. -/
theorem finite_trueStages_leastFresh_lt (hA : Monotone A) (N : ℕ) :
    {s ∈ trueStages A | leastFresh A s < N}.Finite :=
  (Set.finite_lt_nat N).of_injOn (fun _ hs ↦ hs.2)
    ((injOn_leastFresh_trueStages hA).mono (Set.sep_subset _ _))

/-- For any monotone enumeration `A` and threshold `N`, at most `N` true stages satisfy
`leastFresh A s < N`. -/
theorem ncard_trueStages_leastFresh_lt_le (hA : Monotone A) (N : ℕ) :
    {s ∈ trueStages A | leastFresh A s < N}.ncard ≤ N := by
  have hsub : {x : ℕ | x < N} = (Finset.range N : Set ℕ) := by
    ext x
    simp
  calc
    {s ∈ trueStages A | leastFresh A s < N}.ncard
        ≤ {x : ℕ | x < N}.ncard :=
      Set.ncard_le_ncard_of_injOn (leastFresh A) (fun _ hs ↦ hs.2)
        ((injOn_leastFresh_trueStages hA).mono (Set.sep_subset _ _)) (Set.finite_lt_nat N)
    _ = N := by rw [hsub, Set.ncard_coe_finset, Finset.card_range]

/-- Under monotone stages, every threshold `N` is eventually exceeded by `leastFresh A s` along
all sufficiently large true stages `s ∈ trueStages A`. -/
theorem exists_stage_forall_trueStages_leastFresh_ge (hA : Monotone A) (N : ℕ) :
    ∃ s₀, ∀ s ∈ trueStages A, s₀ ≤ s → N ≤ leastFresh A s := by
  obtain ⟨B, hB⟩ := (finite_trueStages_leastFresh_lt hA N).bddAbove
  refine ⟨B + 1, fun s hs hle ↦ ?_⟩
  by_contra! hlt
  have hsB : s ≤ B := hB ⟨hs, hlt⟩
  omega

/-- When `trueStages A` is infinite and `A` is monotone, for every stage `s₀` and threshold `N`
there exists a true stage `s ≥ s₀` with `N ≤ leastFresh A s`. -/
theorem exists_mem_trueStages_ge_and_leastFresh_ge (hA : Monotone A)
    (hinf : (trueStages A).Infinite) (s₀ N : ℕ) :
    ∃ s ∈ trueStages A, s₀ ≤ s ∧ N ≤ leastFresh A s := by
  obtain ⟨s₁, hs₁⟩ := exists_stage_forall_trueStages_leastFresh_ge hA N
  obtain ⟨s, hs, hgt⟩ := hinf.exists_gt (max s₀ s₁)
  exact ⟨s, hs, (le_max_left _ _).trans hgt.le, hs₁ s hs ((le_max_right _ _).trans hgt.le)⟩

/-! ### Tail-minimum true-stage realization and infinitude equivalences -/

/-- Under monotone stages, when `stageLimit A \ A s₀` is nonempty, its minimum
`sInf (stageLimit A \ A s₀)` enters `fresh A s` at a unique stage `s`. -/
theorem existsUnique_mem_fresh_sInf_sdiff (hA : Monotone A) {s₀ : ℕ}
    (hne : (stageLimit A \ (A s₀ : Set ℕ)).Nonempty) :
    ∃! s, sInf (stageLimit A \ (A s₀ : Set ℕ)) ∈ fresh A s := by
  have hmem : sInf (stageLimit A \ (A s₀ : Set ℕ)) ∈ stageLimit A \ (A s₀ : Set ℕ) :=
    Nat.sInf_mem hne
  have hnot0 : sInf (stageLimit A \ (A s₀ : Set ℕ)) ∉ A 0 :=
    fun h0 ↦ hmem.2 (hA (Nat.zero_le s₀) h0)
  obtain ⟨s, hs⟩ := exists_mem_fresh_of_mem_stageLimit hmem.1 hnot0
  exact ⟨s, hs, fun t ht ↦ unique_entry_stage hA ht hs⟩

/-- Under monotone stages, when `stageLimit A \ A s₀` is nonempty, its minimum
`sInf (stageLimit A \ A s₀)` is realized as `leastFresh A s` at a true stage `s ≥ s₀`. -/
theorem exists_isTrueStage_ge_of_sdiff_nonempty (hA : Monotone A) {s₀ : ℕ}
    (hne : (stageLimit A \ (A s₀ : Set ℕ)).Nonempty) :
    ∃ s ≥ s₀, IsTrueStage A s ∧ leastFresh A s = sInf (stageLimit A \ (A s₀ : Set ℕ)) := by
  set x := sInf (stageLimit A \ (A s₀ : Set ℕ))
  have hx : x ∈ stageLimit A \ (A s₀ : Set ℕ) := Nat.sInf_mem hne
  obtain ⟨s, hs, -⟩ := existsUnique_mem_fresh_sInf_sdiff hA hne
  have hs₀ : s₀ ≤ s := by
    by_contra! hlt
    exact hx.2 (hA (Nat.succ_le_of_lt hlt) (mem_fresh.mp hs).1)
  have hmin_ge : ∀ t ≥ s₀, ∀ z ∈ fresh A t, x ≤ z := by
    intro t ht z hz
    refine Nat.sInf_le ⟨mem_stageLimit_of_mem_fresh hz, ?_⟩
    exact fun hz₀ ↦ (mem_fresh.mp hz).2 (hA ht hz₀)
  have hleast : leastFresh A s = x :=
    (leastFresh_eq_iff_of_nonempty ⟨x, hs⟩).mpr ⟨hs, hmin_ge s hs₀⟩
  refine ⟨s, hs₀, ?_, hleast⟩
  exact isTrueStage_iff.mpr ⟨⟨x, hs⟩, fun t ht z hz ↦ hleast ▸ hmin_ge t (hs₀.trans ht.le) z hz⟩

/-- Under monotone stages, when `stageLimit A \ A s₀` is nonempty, there is a unique stage `s`
that is a true stage satisfying `leastFresh A s = sInf (stageLimit A \ A s₀)`, and moreover
`s₀ ≤ s`. -/
theorem existsUnique_isTrueStage_leastFresh_eq_sInf_sdiff (hA : Monotone A) {s₀ : ℕ}
    (hne : (stageLimit A \ (A s₀ : Set ℕ)).Nonempty) :
    ∃! s, s ≥ s₀ ∧ IsTrueStage A s ∧ leastFresh A s = sInf (stageLimit A \ (A s₀ : Set ℕ)) := by
  obtain ⟨s, hs₀, htrue, hleast⟩ := exists_isTrueStage_ge_of_sdiff_nonempty hA hne
  refine ⟨s, ⟨hs₀, htrue, hleast⟩, ?_⟩
  rintro t ⟨-, htrue', hleast'⟩
  exact injOn_leastFresh_trueStages hA htrue' htrue (hleast'.trans hleast.symm)

/-- At any true stage `s` of a monotone enumeration `A`, `leastFresh A s` belongs to
`stageLimit A \ A 0`. -/
theorem leastFresh_mem_stageLimit_sdiff_zero (hA : Monotone A) {s : ℕ} (hs : IsTrueStage A s) :
    leastFresh A s ∈ stageLimit A \ (A 0 : Set ℕ) := by
  have hmem := hs.leastFresh_mem_fresh
  exact ⟨mem_stageLimit_of_mem_fresh hmem,
    fun h0 ↦ (mem_fresh.mp hmem).2 (hA (Nat.zero_le s) h0)⟩

/-- When `stageLimit A \ A 0` is finite under monotone stages, `trueStages A` is finite of
cardinality at most `(stageLimit A \ A 0).ncard`. -/
theorem finite_trueStages_and_ncard_le_of_finite_sdiff_zero (hA : Monotone A)
    (hfin : (stageLimit A \ (A 0 : Set ℕ)).Finite) :
    (trueStages A).Finite ∧ (trueStages A).ncard ≤ (stageLimit A \ (A 0 : Set ℕ)).ncard :=
  ⟨hfin.of_injOn (fun _ hs ↦ leastFresh_mem_stageLimit_sdiff_zero hA hs)
      (injOn_leastFresh_trueStages hA),
    Set.ncard_le_ncard_of_injOn (leastFresh A)
      (fun _ hs ↦ leastFresh_mem_stageLimit_sdiff_zero hA hs)
      (injOn_leastFresh_trueStages hA) hfin⟩

/-- When `stageLimit A` is finite under monotone stages, the number of true stages is bounded by
`(stageLimit A \ A 0).ncard`. -/
theorem ncard_trueStages_le_of_finite_stageLimit (hA : Monotone A)
    (hfin : (stageLimit A).Finite) :
    (trueStages A).ncard ≤ (stageLimit A \ (A 0 : Set ℕ)).ncard :=
  (finite_trueStages_and_ncard_le_of_finite_sdiff_zero hA hfin.sdiff).2

/-- Under monotone stages, `trueStages A` is infinite if and only if `stageLimit A \ A 0` is
infinite. -/
theorem infinite_trueStages_iff_sdiff_zero (hA : Monotone A) :
    (trueStages A).Infinite ↔ (stageLimit A \ (A 0 : Set ℕ)).Infinite := by
  refine ⟨fun hinf hfin ↦ hinf (finite_trueStages_and_ncard_le_of_finite_sdiff_zero hA hfin).1,
    fun hinf ↦ Set.infinite_iff_exists_gt.mpr fun s₀ ↦ ?_⟩
  have hlim_inf : (stageLimit A).Infinite := hinf.mono Set.sdiff_subset
  have hne : (stageLimit A \ (A (s₀ + 1) : Set ℕ)).Nonempty :=
    (hlim_inf.sdiff (A (s₀ + 1)).finite_toSet).nonempty
  obtain ⟨s, hs, htrue, -⟩ := exists_isTrueStage_ge_of_sdiff_nonempty hA hne
  exact ⟨s, htrue, Nat.lt_of_succ_le hs⟩

/-- Under monotone stages, `trueStages A` is infinite if and only if `stageLimit A` is infinite. -/
theorem infinite_trueStages_iff_stageLimit (hA : Monotone A) :
    (trueStages A).Infinite ↔ (stageLimit A).Infinite := by
  rw [infinite_trueStages_iff_sdiff_zero hA]
  exact ⟨fun h ↦ h.mono Set.sdiff_subset, fun h ↦ h.sdiff (A 0).finite_toSet⟩

/-- Under monotone stages, `trueStages A` is finite if and only if `stageLimit A` is finite. -/
theorem finite_trueStages_iff_stageLimit (hA : Monotone A) :
    (trueStages A).Finite ↔ (stageLimit A).Finite := by
  rw [← Set.not_infinite, ← Set.not_infinite, infinite_trueStages_iff_stageLimit hA]

/-- Threefold equivalence between infinitude of `trueStages A`, `stageLimit A \ A 0`, and
`stageLimit A` under monotone stages. -/
theorem infinite_trueStages_tfae (hA : Monotone A) :
    [(trueStages A).Infinite,
      (stageLimit A \ (A 0 : Set ℕ)).Infinite,
      (stageLimit A).Infinite].TFAE := by
  tfae_have 1 ↔ 2 := infinite_trueStages_iff_sdiff_zero hA
  tfae_have 1 ↔ 3 := infinite_trueStages_iff_stageLimit hA
  tfae_finish

/-- When `stageLimit A` is infinite and `A` is monotone, there are arbitrarily large true stages. -/
theorem exists_mem_trueStages_ge_of_infinite_stageLimit (hA : Monotone A)
    (hinf : (stageLimit A).Infinite) (s₀ : ℕ) :
    ∃ s ∈ trueStages A, s₀ ≤ s := by
  obtain ⟨s, hs, hs₀, -⟩ := exists_mem_trueStages_ge_and_leastFresh_ge hA
    ((infinite_trueStages_iff_stageLimit hA).mpr hinf) s₀ 0
  exact ⟨s, hs, hs₀⟩

/-- When `stageLimit A` is infinite and `A` is monotone, for every stage `s₀` and threshold `N`
there exists a true stage `s ≥ s₀` with `N ≤ leastFresh A s`. -/
theorem exists_mem_trueStages_ge_and_leastFresh_ge_of_infinite_stageLimit (hA : Monotone A)
    (hinf : (stageLimit A).Infinite) (s₀ N : ℕ) :
    ∃ s ∈ trueStages A, s₀ ≤ s ∧ N ≤ leastFresh A s :=
  exists_mem_trueStages_ge_and_leastFresh_ge hA
    ((infinite_trueStages_iff_stageLimit hA).mpr hinf) s₀ N

end MonotoneProperties

/-! ### Effectivity, co-enumerability, and Dekker's deficiency theorem -/

section Effectivity

variable {A : ℕ → Finset ℕ}

/-- The binary finite-set code of `fresh A s` is the bitwise difference of the codes of
`A (s + 1)` and `A s`. -/
theorem equivBitIndices_symm_fresh (A : ℕ → Finset ℕ) (s : ℕ) :
    Finset.equivBitIndices.symm (fresh A s) =
      Nat.ldiff (Finset.equivBitIndices.symm (A (s + 1)))
        (Finset.equivBitIndices.symm (A s)) := by
  apply Finset.equivBitIndices.injective
  rw [Finset.equivBitIndices.apply_symm_apply, Finset.equivBitIndices_ldiff,
    Finset.equivBitIndices.apply_symm_apply, Finset.equivBitIndices.apply_symm_apply]
  ext x
  rw [mem_fresh, Finset.mem_sdiff]

/-- The binary finite-set codes of `fresh A` are primitive recursive whenever those of `A` are. -/
theorem primrec_equivBitIndices_symm_fresh
    (hA : Primrec fun s ↦ Finset.equivBitIndices.symm (A s)) :
    Primrec fun s ↦ Finset.equivBitIndices.symm (fresh A s) :=
  (Primrec.nat_ldiff.comp (hA.comp Primrec.succ) hA).of_eq fun s ↦
    (equivBitIndices_symm_fresh A s).symm

/-- The binary finite-set codes of `fresh A` are computable whenever those of `A` are. -/
theorem computable_equivBitIndices_symm_fresh
    (hA : Computable fun s ↦ Finset.equivBitIndices.symm (A s)) :
    Computable fun s ↦ Finset.equivBitIndices.symm (fresh A s) :=
  (Primrec.nat_ldiff.to_comp.comp (hA.comp Computable.succ) hA).of_eq fun s ↦
    (equivBitIndices_symm_fresh A s).symm

/-- `leastFresh? A` is primitive recursive whenever the binary finite-set codes of `A` are
primitive recursive. -/
theorem primrec_leastFresh? (hA : Primrec fun s ↦ Finset.equivBitIndices.symm (A s)) :
    Primrec (leastFresh? A) :=
  (Primrec.nat_leastBitIndex.comp (primrec_equivBitIndices_symm_fresh hA)).of_eq fun s ↦
    (leastFresh?_eq_leastBitIndex A s).symm

/-- `leastFresh A` is primitive recursive whenever the binary finite-set codes of `A` are
primitive recursive. -/
theorem primrec_leastFresh (hA : Primrec fun s ↦ Finset.equivBitIndices.symm (A s)) :
    Primrec (leastFresh A) :=
  (Primrec.option_getD.comp (primrec_leastFresh? hA) (Primrec.const 0)).of_eq fun s ↦
    (leastFresh_def A s).symm

/-- Nonemptiness of `fresh A s` is a primitive recursive predicate whenever the binary finite-set
codes of `A` are primitive recursive. -/
theorem primrecPred_fresh_nonempty (hA : Primrec fun s ↦ Finset.equivBitIndices.symm (A s)) :
    PrimrecPred fun s ↦ (fresh A s).Nonempty :=
  (Primrec.eq.comp (Primrec.option_isSome.comp (primrec_leastFresh? hA))
    (Primrec.const true)).of_eq fun _ ↦ by simp

/-- `leastFresh? A` is computable whenever the binary finite-set codes of `A` are computable. -/
theorem computable_leastFresh? (hA : Computable fun s ↦ Finset.equivBitIndices.symm (A s)) :
    Computable (leastFresh? A) :=
  (Primrec.nat_leastBitIndex.to_comp.comp (computable_equivBitIndices_symm_fresh hA)).of_eq
    fun s ↦ (leastFresh?_eq_leastBitIndex A s).symm

/-- `leastFresh A` is computable whenever the binary finite-set codes of `A` are computable. -/
theorem computable_leastFresh (hA : Computable fun s ↦ Finset.equivBitIndices.symm (A s)) :
    Computable (leastFresh A) :=
  (Primrec.option_getD.to_comp.comp (computable_leastFresh? hA) (Computable.const 0)).of_eq
    fun s ↦ (leastFresh_def A s).symm

/-- Nonemptiness of `fresh A s` is a computable predicate whenever the binary finite-set codes of
`A` are computable. -/
theorem computablePred_fresh_nonempty
    (hA : Computable fun s ↦ Finset.equivBitIndices.symm (A s)) :
    ComputablePred fun s ↦ (fresh A s).Nonempty :=
  (Primrec.option_isSome.to_comp.comp (computable_leastFresh? hA)).computablePred.of_eq
    fun _ ↦ leastFresh?_isSome_iff

/-- Uniform membership in `fresh A` is computable whenever the binary finite-set codes of `A` are
computable. -/
theorem computablePred_mem_fresh
    (hA : Computable fun s ↦ Finset.equivBitIndices.symm (A s)) :
    ComputablePred fun p : ℕ × ℕ ↦ p.2 ∈ fresh A p.1 :=
  computablePred_mem_of_computable_equivBitIndices (computable_equivBitIndices_symm_fresh hA)

/-- Whenever the binary finite-set codes of `A` are computable, `s ↦ ¬ IsTrueStage A s` is
computably enumerable (without assuming monotonicity of `A`). -/
theorem rePred_not_isTrueStage
    (hA : Computable fun s ↦ Finset.equivBitIndices.symm (A s)) :
    REPred fun s ↦ ¬ IsTrueStage A s := by
  have hmem : ComputablePred fun p : (ℕ × ℕ) × ℕ ↦ p.2 ∈ fresh A p.1.2 :=
    ComputablePred.computable_of_manyOneReducible
      ⟨fun p ↦ (p.1.2, p.2), (Computable.snd.comp Computable.fst).pair Computable.snd,
        fun _ ↦ Iff.rfl⟩ (computablePred_mem_fresh hA)
  have hbelow : ComputablePred fun q : ℕ × ℕ ↦ ∃ y < leastFresh A q.1, y ∈ fresh A q.2 :=
    ComputablePred.computable_of_manyOneReducible
      ⟨fun q ↦ (q, leastFresh A q.1),
        Computable.id.pair ((computable_leastFresh hA).comp Computable.fst),
        fun _ ↦ Iff.rfl⟩
      (ComputablePred.exists_lt (p := fun (q : ℕ × ℕ) y ↦ y ∈ fresh A q.2) hmem)
  have hlt : ComputablePred fun q : ℕ × ℕ ↦ q.1 < q.2 :=
    PrimrecPred.computablePred (Primrec.nat_lt.comp Primrec.fst Primrec.snd)
  have hbad : ComputablePred fun q : ℕ × ℕ ↦
      ¬ (fresh A q.1).Nonempty ∨ (q.1 < q.2 ∧ ∃ y < leastFresh A q.1, y ∈ fresh A q.2) := by
    have hnot : ComputablePred fun q : ℕ × ℕ ↦ ¬ (fresh A q.1).Nonempty :=
      ComputablePred.computable_of_manyOneReducible
        ⟨Prod.fst, Computable.fst, fun _ ↦ Iff.rfl⟩ (computablePred_fresh_nonempty hA).not
    have hconj := hlt.and hbelow
    exact Computable.computablePred <|
      (Primrec.or.to_comp.comp hnot.decide hconj.decide).of_eq fun _ ↦ by simp
  refine (ComputablePred.rePred_exists (p := fun s t ↦
      ¬ (fresh A s).Nonempty ∨ (s < t ∧ ∃ y < leastFresh A s, y ∈ fresh A t)) hbad).of_eq
    fun s ↦ ?_
  rw [not_isTrueStage_iff]
  exact ⟨fun ⟨t, ht⟩ ↦ ht.elim Or.inl fun h' ↦ Or.inr ⟨t, h'.1, h'.2⟩,
    fun h ↦ h.elim (fun hn ↦ ⟨0, Or.inl hn⟩) fun ⟨t, ht, hy⟩ ↦ ⟨t, Or.inr ⟨ht, hy⟩⟩⟩

/-- Whenever the binary finite-set codes of `A` are computable, the complement `(trueStages A)ᶜ`
is computably enumerable. -/
theorem rePred_mem_compl_trueStages
    (hA : Computable fun s ↦ Finset.equivBitIndices.symm (A s)) :
    REPred (· ∈ (trueStages A)ᶜ) :=
  (rePred_not_isTrueStage hA).of_eq fun _ ↦ by simp

private theorem computablePred_mem_of_finite {S : Set ℕ} (hS : S.Finite) :
    ComputablePred (· ∈ S) := by
  classical
  let code := Finset.equivBitIndices.symm hS.toFinset
  exact (Primrec.mem_equivBitIndices.comp (Primrec.const code) Primrec.id).computablePred.of_eq
    fun x ↦ by simp [code]

/-- Whenever the binary finite-set codes of `A` are computable, the binary stage indicator
`(s, x) ↦ (A s : Set ℕ).indicator 1 x` is binary computable. -/
theorem computable₂_indicator_stages
    (hAc : Computable fun s ↦ Finset.equivBitIndices.symm (A s)) :
    Computable₂ fun s x ↦ (A s : Set ℕ).indicator (1 : ℕ → ℕ) x :=
  (Primrec.indicator_equivBitIndices.to_comp.comp (hAc.comp Computable.fst)
    Computable.snd).of_eq fun _ ↦ by simp only [Finset.equivBitIndices.apply_symm_apply]

/-- **Dekker's Deficiency Theorem (reduction to the limit).** For a monotone enumeration `A` with
computable binary finite-set codes, `trueStages A` is Turing reducible to `stageLimit A`. -/
theorem trueStages_turingReducible_stageLimit (hA : Monotone A)
    (hAc : Computable fun s ↦ Finset.equivBitIndices.symm (A s)) :
    TuringReducible (trueStages A).oracle (stageLimit A).oracle := by
  classical
  rw [(trueStages A).turingReducible_iff_computableIn_indicator]
  have hu : Computable fun s ↦ leastFresh A s + 1 :=
    Computable.succ.comp (computable_leastFresh hAc)
  have hb : ComputableIn₂ {(stageLimit A).oracle}
      fun s z ↦ (A (s + 1) : Set ℕ).indicator (1 : ℕ → ℕ) z :=
    (computable₂_indicator_stages (A := fun s ↦ A (s + 1)) (hAc.comp Computable.succ)).computableIn
  have hleft := (ComputableIn₂.list_range_map hb).comp (ComputableIn.id.pair hu.computableIn)
  have ho : ComputableIn₂ {(stageLimit A).oracle}
      fun (_ : ℕ) z ↦ (stageLimit A).indicator (1 : ℕ → ℕ) z :=
    (stageLimit A).computableIn_indicator.comp ComputableIn.snd
  have hright := (ComputableIn₂.list_range_map ho).comp
    ((ComputableIn.const 0).pair hu.computableIn)
  have heq := (Primrec.eq.decide.computableIn).comp (hleft.pair hright)
  have hne : ComputableIn {(stageLimit A).oracle} fun s ↦ decide (fresh A s).Nonempty :=
    (computablePred_fresh_nonempty hAc).decide.computableIn
  have htest :=
    (Primrec.cond Primrec.id (Primrec.const 1) (Primrec.const 0)).computableIn.comp
      (Primrec.and.computableIn.comp (hne.pair heq))
  refine RecursiveIn.of_eq htest fun s ↦ ?_
  dsimp only [id_eq, Function.comp_def]
  have hiff : (s ∈ trueStages A) ↔
      ((fresh A s).Nonempty ∧
        (List.range (leastFresh A s + 1)).map ((A (s + 1) : Set ℕ).indicator (1 : ℕ → ℕ)) =
          (List.range (leastFresh A s + 1)).map ((stageLimit A).indicator (1 : ℕ → ℕ))) := by
    rw [mem_trueStages_iff, isTrueStage_iff_mem_succ_iff_mem_stageLimit hA]
    refine and_congr_right fun _ ↦ ?_
    rw [List.map_inj_left]
    refine ⟨fun h y hy ↦ ?_, fun h y hy ↦ ?_⟩
    · have hy' : y ≤ leastFresh A s := Nat.lt_succ_iff.mp (List.mem_range.mp hy)
      by_cases h1 : y ∈ A (s + 1) <;> by_cases h2 : y ∈ stageLimit A
      · simp [h1, h2]
      · exact False.elim (h2 ((h y hy').mp h1))
      · exact False.elim (h1 ((h y hy').mpr h2))
      · simp [h1, h2]
    · have heq_ind := h y (List.mem_range.mpr (Nat.lt_succ_of_le hy))
      by_cases h1 : y ∈ A (s + 1) <;> by_cases h2 : y ∈ stageLimit A <;> simp_all
  by_cases hs : s ∈ trueStages A
  · rcases hiff.mp hs with ⟨h1, h2⟩
    simp [hs, h1, h2]
  · have hnot : ¬ ((fresh A s).Nonempty ∧
        (List.range (leastFresh A s + 1)).map ((A (s + 1) : Set ℕ).indicator (1 : ℕ → ℕ)) =
          (List.range (leastFresh A s + 1)).map ((stageLimit A).indicator (1 : ℕ → ℕ))) :=
      fun hc ↦ hs (hiff.mpr hc)
    by_cases h1 : (fresh A s).Nonempty <;> simp_all

/-- **Dekker's Deficiency Theorem (reduction from the limit).** For a monotone enumeration `A` with
computable binary finite-set codes, `stageLimit A` is Turing reducible to `trueStages A`. -/
theorem stageLimit_turingReducible_trueStages (hA : Monotone A)
    (hAc : Computable fun s ↦ Finset.equivBitIndices.symm (A s)) :
    TuringReducible (stageLimit A).oracle (trueStages A).oracle := by
  classical
  by_cases hinf : (stageLimit A).Infinite
  · rw [(stageLimit A).turingReducible_iff_computableIn_indicator]
    have hex : ∀ x : ℕ, ∃ s, s ∈ trueStages A ∧ x ≤ leastFresh A s := fun x ↦ by
      obtain ⟨s, hs, -, hx⟩ :=
        exists_mem_trueStages_ge_and_leastFresh_ge_of_infinite_stageLimit hA hinf 0 x
      exact ⟨s, hs, hx⟩
    let m : ℕ → ℕ := fun x ↦ Nat.find (hex x)
    have hmemT : ComputableIn {(trueStages A).oracle} fun s ↦ decide (s ∈ trueStages A) := by
      refine RecursiveIn.of_eq
        ((Primrec.beq.computableIn).comp
          ((trueStages A).computableIn_indicator.pair (ComputableIn.const 1))) fun s ↦ ?_
      by_cases hs : s ∈ trueStages A <;> simp [hs]
    have hle : Computable fun q : ℕ × ℕ ↦ decide (q.1 ≤ leastFresh A q.2) :=
      Primrec.nat_le.decide.to_comp.comp Computable.fst
        ((computable_leastFresh hAc).comp Computable.snd)
    have hzero : ComputableIn₂ {(trueStages A).oracle} fun x s ↦
        bif (decide (s ∈ trueStages A) && decide (x ≤ leastFresh A s)) then 0 else 1 :=
      RecursiveIn.of_eq
        ((Primrec.cond Primrec.id (Primrec.const 0) (Primrec.const 1)).computableIn.comp
          (Primrec.and.computableIn.comp
            ((hmemT.comp ComputableIn.snd).pair hle.computableIn)))
        fun _ ↦ rfl
    have hm : ComputableIn {(trueStages A).oracle} m := by
      apply RecursiveIn.iff_nat.mpr
      refine (ComputableIn₂.iff_nat.mp hzero).rfind.of_eq_tot fun x ↦ ?_
      apply Nat.mem_rfind.mpr
      constructor
      · rcases Nat.find_spec (hex x) with ⟨h1, h2⟩
        simp only [Nat.unpair_pair, Part.map_eq_map, Part.map_some, Part.mem_some_iff, m, h1, h2,
          decide_true, Bool.and_self, Bool.cond_true]
      · intro s hs
        have hnot := Nat.find_min (hex x) hs
        by_cases h1 : s ∈ trueStages A <;> simp_all
    refine RecursiveIn.of_eq
      ((computable₂_indicator_stages (A := fun s ↦ A (s + 1))
        (hAc.comp Computable.succ)).computableIn.comp (hm.pair ComputableIn.id)) fun x ↦ ?_
    dsimp only [id_eq, Function.comp_def]
    rcases Nat.find_spec (hex x) with ⟨hm_true, hm_le⟩
    have hmem_iff := hm_true.mem_succ_iff_mem_stageLimit hA hm_le
    by_cases hx : x ∈ A (m x + 1)
    · simp [hx, hmem_iff.mp hx]
    · simp [hx, mt hmem_iff.mpr hx]
  · have hfin : (stageLimit A).Finite := Set.not_infinite.mp hinf
    exact ((stageLimit A).turingReducible_empty_iff.mpr
      (computablePred_mem_of_finite hfin)).trans (Set.empty_turingReducible _)

/-- **Dekker's Deficiency Theorem.** For any monotone enumeration `A` with computable binary
finite-set codes, `trueStages A` and `stageLimit A` are Turing equivalent. -/
theorem trueStages_turingEquivalent_stageLimit (hA : Monotone A)
    (hAc : Computable fun s ↦ Finset.equivBitIndices.symm (A s)) :
    TuringEquivalent (trueStages A).oracle (stageLimit A).oracle :=
  ⟨trueStages_turingReducible_stageLimit hA hAc,
    stageLimit_turingReducible_trueStages hA hAc⟩

/-- Under monotone stages with computable binary finite-set codes, `trueStages A` and
`stageLimit A` have the exact same Turing degree. -/
theorem toAntisymmetrization_trueStages_eq_stageLimit (hA : Monotone A)
    (hAc : Computable fun s ↦ Finset.equivBitIndices.symm (A s)) :
    toAntisymmetrization TuringReducible (trueStages A).oracle =
      toAntisymmetrization TuringReducible (stageLimit A).oracle :=
  (toAntisymmetrization_eq TuringReducible _ _).mpr
    (trueStages_turingEquivalent_stageLimit hA hAc)

/-- Under monotone stages with computable binary finite-set codes, membership in `stageLimit A` is
computable if and only if membership in `trueStages A` is computable. -/
theorem computablePred_mem_stageLimit_iff_trueStages (hA : Monotone A)
    (hAc : Computable fun s ↦ Finset.equivBitIndices.symm (A s)) :
    ComputablePred (· ∈ stageLimit A) ↔ ComputablePred (· ∈ trueStages A) := by
  rw [← Set.turingReducible_empty_iff, ← Set.turingReducible_empty_iff]
  exact ⟨fun h ↦ (trueStages_turingReducible_stageLimit hA hAc).trans h,
    fun h ↦ (stageLimit_turingReducible_trueStages hA hAc).trans h⟩

/-- **Set-level Dekker Deficiency Theorem.** Every computably enumerable set `B : Set ℕ` is the
limit of a monotone computable finite-stage enumeration `A` starting at `∅` whose true-stage set
`trueStages A` has computably enumerable complement and is Turing equivalent to `B`. -/
theorem exists_stages_trueStages_turingEquivalent_of_rePred {B : Set ℕ}
    (hB : REPred (· ∈ B)) :
    ∃ A : ℕ → Finset ℕ, Monotone A ∧ A 0 = ∅ ∧
      (Computable fun s ↦ Finset.equivBitIndices.symm (A s)) ∧
      stageLimit A = B ∧ REPred (· ∈ (trueStages A)ᶜ) ∧
      TuringEquivalent (trueStages A).oracle B.oracle := by
  obtain ⟨A, hA, hA0, hAc, hlim⟩ := rePred_iff_exists_stages.mp hB
  have hlimB : stageLimit A = B := by simpa using hlim
  refine ⟨A, hA, hA0, hAc, hlimB, rePred_mem_compl_trueStages hAc, ?_⟩
  simpa only [hlimB] using trueStages_turingEquivalent_stageLimit hA hAc

/-- Every computably enumerable set `B : Set ℕ` is Turing equivalent to a co-computably enumerable
set `T : Set ℕ`. -/
theorem exists_rePred_compl_turingEquivalent_of_rePred {B : Set ℕ}
    (hB : REPred (· ∈ B)) :
    ∃ T : Set ℕ, REPred (· ∈ Tᶜ) ∧ TuringEquivalent T.oracle B.oracle := by
  obtain ⟨A, -, -, -, -, hco, heq⟩ := exists_stages_trueStages_turingEquivalent_of_rePred hB
  exact ⟨trueStages A, hco, heq⟩

end Effectivity

end PaperLib.Priority
