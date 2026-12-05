module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Continuous-Time Interval Variables, CP Global Constraints, and Cumulative Coloring

Reusable constraint-based scheduling infrastructure over `ℝ` modeling continuous-time interval
variables (`Scheduling.TimeInterval`), optional interval variables (`Option TimeInterval`),
CP Optimizer global scheduling relations (`presenceOf`, `startAtEnd`, `endBeforeStart`,
`alternative`, `noOverlap`), cumulative pulse resource constraints (`pulse`,
`IsCumulativeFeasible`), horizon load bounds for pairwise disjoint and parallel-machine interval
families, and greedy interval-graph subset coloring transforming integer-demand cumulative
schedules into explicit disjoint worker-subset assignments.

## Main declarations

- **Continuous-time intervals**: `Scheduling.TimeInterval`, `Scheduling.TimeInterval.duration`,
  `Scheduling.TimeInterval.toIco`, `Scheduling.TimeInterval.toIco_eq_empty_iff`,
  `Scheduling.TimeInterval.toIco_nonempty_iff`, `Scheduling.TimeInterval.ofStartDuration`,
  `Scheduling.TimeInterval.point`, `Scheduling.TimeInterval.shrinkRight`,
  `Scheduling.TimeInterval.finish_shrinkRight_le`, and
  `Scheduling.TimeInterval.toIco_shrinkRight_subset`.
- **Optional interval variables and CP global constraints**: `Scheduling.presenceOf`,
  `Scheduling.startAtEnd`, `Scheduling.startAtEnd_neg_iff`, `Scheduling.endBeforeStart`,
  `Scheduling.endBeforeStart_shrinkRight_left`, `Scheduling.alternative`,
  `Scheduling.alternative_some_unique`, `Scheduling.alternative_of_unique_choice`,
  `Scheduling.sum_presenceOf_of_alternative`, `Scheduling.noOverlap`,
  `Scheduling.disjoint_toIco_iff_of_pos`, `Scheduling.noOverlap_mono_subset`, and
  `Scheduling.noOverlap_shrinkRight`.
- **Pulse step functions and cumulative resource feasibility**: `Scheduling.pulse`,
  `Scheduling.pulse_nonneg`, `Scheduling.pulse_mono_subset`, `Scheduling.IsCumulativeFeasible`,
  `Scheduling.IsCumulativeFeasible.mono_cap`, `Scheduling.IsCumulativeFeasible.mono_height`,
  `Scheduling.IsCumulativeFeasible.mono_subset`, `Scheduling.IsCumulativeFeasible.shrinkRight`,
  and `Scheduling.isCumulativeFeasible_one_iff_noOverlap`.
- **Horizon load bounds and greedy cumulative subset coloring**:
  `Scheduling.sum_sub_le_of_pairwiseDisjoint_Ico`, `Scheduling.sum_duration_le_of_noOverlap`,
  `Scheduling.sum_duration_le_card_mul_of_stage_noOverlap`,
  `Scheduling.exists_worker_subsets_of_isCumulativeFeasible`,
  `Scheduling.isCumulativeFeasible_of_worker_subsets`, and
  `Scheduling.exists_worker_subsets_iff_isCumulativeFeasible`.
- **Non-vacuity and sharpness witnesses**: `Scheduling.disjoint_toIco_zero_duration_sharpness`,
  `Scheduling.interval_relations_positive_witness_fin2`,
  `Scheduling.noOverlap_load_tight_witness_fin2`,
  `Scheduling.noOverlap_load_violation_witness_fin2`,
  `Scheduling.cumulative_coloring_witness_fin3`, and
  `Scheduling.cumulative_coloring_sharpness_witness_fin2`.
-/

@[expose] public section

namespace Scheduling

/-! ### Continuous-time interval variable carrier -/

/-- A continuous-time scheduling interval `[start, finish)` over `ℝ` with `start ≤ finish`. -/
@[ext]
structure TimeInterval where
  /-- Left endpoint (start time) of the interval. -/
  start : ℝ
  /-- Right endpoint (completion/finish time) of the interval. -/
  finish : ℝ
  /-- Well-formedness condition ensuring nonnegative duration `start ≤ finish`. -/
  start_le_finish : start ≤ finish

namespace TimeInterval

/-- Processing duration `finish - start` of a `TimeInterval`. -/
def duration (I : TimeInterval) : ℝ := I.finish - I.start

lemma duration_def (I : TimeInterval) : I.duration = I.finish - I.start := rfl

@[simp, grind =] lemma duration_mk (s f : ℝ) (h : s ≤ f) :
    (⟨s, f, h⟩ : TimeInterval).duration = f - s := rfl

/-- Every `TimeInterval` has nonnegative duration. -/
theorem duration_nonneg (I : TimeInterval) : 0 ≤ I.duration := sub_nonneg.mpr I.start_le_finish

@[simp, grind =] lemma start_add_duration (I : TimeInterval) :
    I.start + I.duration = I.finish := add_sub_cancel I.start I.finish

/-- Right endpoint expressed as `start + duration`. -/
theorem finish_eq_start_add_duration (I : TimeInterval) : I.finish = I.start + I.duration :=
  (add_sub_cancel I.start I.finish).symm

/-- Half-open active execution set `[start, finish) ⊆ ℝ` associated with a `TimeInterval`. -/
def toIco (I : TimeInterval) : Set ℝ := Set.Ico I.start I.finish

lemma toIco_def (I : TimeInterval) : I.toIco = Set.Ico I.start I.finish := rfl

@[simp, grind =] lemma mem_toIco_iff {I : TimeInterval} {t : ℝ} :
    t ∈ I.toIco ↔ I.start ≤ t ∧ t < I.finish := Iff.rfl

/-- The half-open execution set `[start, finish)` is empty if and only if the duration is `0`. -/
theorem toIco_eq_empty_iff {I : TimeInterval} : I.toIco = ∅ ↔ I.duration = 0 := by
  rw [toIco_def, Set.Ico_eq_empty_iff, duration_def]
  have hle := I.start_le_finish
  constructor <;> intro h <;> linarith

/-- The half-open execution set `[start, finish)` is nonempty if and only if `0 < duration`. -/
theorem toIco_nonempty_iff {I : TimeInterval} : I.toIco.Nonempty ↔ 0 < I.duration := by
  rw [toIco_def, Set.nonempty_Ico, duration_def]; exact sub_pos.symm

/-- Left endpoint `I.start` belongs to `I.toIco` if and only if `0 < I.duration`. -/
theorem start_mem_toIco_iff {I : TimeInterval} : I.start ∈ I.toIco ↔ 0 < I.duration := by
  rw [mem_toIco_iff, duration_def]
  exact ⟨fun h ↦ sub_pos.mpr h.2, fun h ↦ ⟨le_rfl, sub_pos.mp h⟩⟩

/-- Construct a `TimeInterval` from a start time `s` and nonnegative duration `d ≥ 0`. -/
def ofStartDuration (s d : ℝ) (hd : 0 ≤ d) : TimeInterval := ⟨s, s + d, by linarith⟩

lemma ofStartDuration_def (s d : ℝ) (hd : 0 ≤ d) :
    ofStartDuration s d hd = ⟨s, s + d, by linarith⟩ := rfl

@[simp, grind =] lemma start_ofStartDuration (s d : ℝ) (hd : 0 ≤ d) :
    (ofStartDuration s d hd).start = s := rfl

@[simp, grind =] lemma finish_ofStartDuration (s d : ℝ) (hd : 0 ≤ d) :
    (ofStartDuration s d hd).finish = s + d := rfl

@[simp, grind =] lemma duration_ofStartDuration (s d : ℝ) (hd : 0 ≤ d) :
    (ofStartDuration s d hd).duration = d := add_sub_cancel_left s d

/-- Degenerate zero-duration interval `[t, t)` concentrated at instant `t`. -/
def point (t : ℝ) : TimeInterval := ⟨t, t, le_rfl⟩

lemma point_def (t : ℝ) : point t = ⟨t, t, le_rfl⟩ := rfl

@[simp, grind =] lemma start_point (t : ℝ) : (point t).start = t := rfl

@[simp, grind =] lemma finish_point (t : ℝ) : (point t).finish = t := rfl

@[simp, grind =] lemma duration_point (t : ℝ) : (point t).duration = 0 := sub_self t

@[simp, grind =] lemma toIco_point (t : ℝ) : (point t).toIco = ∅ := Set.Ico_self t

/-- Right-endpoint contraction keeping `I.start` fixed with reduced duration `d ∈ [0, duration]`. -/
def shrinkRight (I : TimeInterval) (d : ℝ) (hd₀ : 0 ≤ d) (hd : d ≤ I.duration) : TimeInterval :=
  ⟨I.start, I.start + d, let _ := hd; le_add_of_nonneg_right hd₀⟩

lemma shrinkRight_def (I : TimeInterval) (d : ℝ) (hd₀ : 0 ≤ d) (hd : d ≤ I.duration) :
    I.shrinkRight d hd₀ hd = ⟨I.start, I.start + d, by linarith⟩ := rfl

@[simp, grind =] lemma start_shrinkRight (I : TimeInterval) (d : ℝ) (hd₀ : 0 ≤ d)
    (hd : d ≤ I.duration) : (I.shrinkRight d hd₀ hd).start = I.start := rfl

@[simp, grind =] lemma finish_shrinkRight (I : TimeInterval) (d : ℝ) (hd₀ : 0 ≤ d)
    (hd : d ≤ I.duration) : (I.shrinkRight d hd₀ hd).finish = I.start + d := rfl

@[simp, grind =] lemma duration_shrinkRight (I : TimeInterval) (d : ℝ) (hd₀ : 0 ≤ d)
    (hd : d ≤ I.duration) : (I.shrinkRight d hd₀ hd).duration = d := add_sub_cancel_left I.start d

/-- Right-shrinking never increases the finish time. -/
theorem finish_shrinkRight_le (I : TimeInterval) (d : ℝ) (hd₀ : 0 ≤ d) (hd : d ≤ I.duration) :
    (I.shrinkRight d hd₀ hd).finish ≤ I.finish := by
  rw [finish_shrinkRight]; linarith [I.duration_def]

/-- Right-shrinking produces a sub-interval of the active execution set `I.toIco`. -/
theorem toIco_shrinkRight_subset (I : TimeInterval) (d : ℝ) (hd₀ : 0 ≤ d) (hd : d ≤ I.duration) :
    (I.shrinkRight d hd₀ hd).toIco ⊆ I.toIco := fun _ ht ↦
  ⟨ht.1, ht.2.trans_le (I.finish_shrinkRight_le d hd₀ hd)⟩

end TimeInterval

/-! ### Optional interval variables and CP Optimizer global scheduling relations -/

/-- Binary presence indicator (`0` or `1`) of an optional interval variable `iv`. -/
def presenceOf (iv : Option TimeInterval) : ℕ := match iv with | none => 0 | some _ => 1

lemma presenceOf_def (iv : Option TimeInterval) :
    presenceOf iv = match iv with | none => 0 | some _ => 1 := rfl

@[simp, grind =] lemma presenceOf_none : presenceOf none = 0 := rfl

@[simp, grind =] lemma presenceOf_some (I : TimeInterval) : presenceOf (some I) = 1 := rfl

/-- `presenceOf iv` never exceeds `1`. -/
theorem presenceOf_le_one (iv : Option TimeInterval) : presenceOf iv ≤ 1 := by cases iv <;> simp

/-- `presenceOf iv = 1` if and only if `iv` is present (`iv.isSome`). -/
theorem presenceOf_eq_one_iff {iv : Option TimeInterval} : presenceOf iv = 1 ↔ iv.isSome := by
  cases iv <;> simp

/-- `presenceOf iv = 0` if and only if `iv` is absent (`iv = none`). -/
theorem presenceOf_eq_zero_iff {iv : Option TimeInterval} : presenceOf iv = 0 ↔ iv = none := by
  cases iv <;> simp

/-- Exact start-at-end synchronization constraint (`startAtEnd(a, b, delay)`): whenever both `a`
and `b` are present, `Ia.start + delay = Ib.finish`; satisfied vacuously if either is absent. -/
def startAtEnd (a b : Option TimeInterval) (delay : ℝ := 0) : Prop :=
  match a, b with | some Ia, some Ib => Ia.start + delay = Ib.finish | _, _ => True

lemma startAtEnd_def (a b : Option TimeInterval) (delay : ℝ) :
    startAtEnd a b delay =
      match a, b with | some Ia, some Ib => Ia.start + delay = Ib.finish | _, _ => True := rfl

@[simp, grind =] lemma startAtEnd_some_some (Ia Ib : TimeInterval) (delay : ℝ) :
    startAtEnd (some Ia) (some Ib) delay ↔ Ia.start + delay = Ib.finish := Iff.rfl

@[simp] lemma startAtEnd_none_left (b : Option TimeInterval) (delay : ℝ) :
    startAtEnd none b delay := trivial

@[simp] lemma startAtEnd_none_right (a : Option TimeInterval) (delay : ℝ) :
    startAtEnd a none delay := by cases a <;> trivial

/-- Passing negative delay `-t` to `startAtEnd` encodes an exact lag `Ia.start = Ib.finish + t`. -/
theorem startAtEnd_neg_iff {Ia Ib : TimeInterval} {t : ℝ} :
    startAtEnd (some Ia) (some Ib) (-t) ↔ Ia.start = Ib.finish + t := by
  rw [startAtEnd_some_some]; constructor <;> intro h <;> linarith

/-- Precedence constraint (`endBeforeStart(a, b, delay)`): whenever both `a` and `b` are present,
`Ia.finish + delay ≤ Ib.start`; satisfied vacuously if either is absent. -/
def endBeforeStart (a b : Option TimeInterval) (delay : ℝ := 0) : Prop :=
  match a, b with | some Ia, some Ib => Ia.finish + delay ≤ Ib.start | _, _ => True

lemma endBeforeStart_def (a b : Option TimeInterval) (delay : ℝ) :
    endBeforeStart a b delay =
      match a, b with | some Ia, some Ib => Ia.finish + delay ≤ Ib.start | _, _ => True := rfl

@[simp, grind =] lemma endBeforeStart_some_some (Ia Ib : TimeInterval) (delay : ℝ) :
    endBeforeStart (some Ia) (some Ib) delay ↔ Ia.finish + delay ≤ Ib.start := Iff.rfl

@[simp] lemma endBeforeStart_none_left (b : Option TimeInterval) (delay : ℝ) :
    endBeforeStart none b delay := trivial

@[simp] lemma endBeforeStart_none_right (a : Option TimeInterval) (delay : ℝ) :
    endBeforeStart a none delay := by cases a <;> trivial

/-- Shrinking the predecessor interval `Ia` on the right preserves `endBeforeStart`. -/
theorem endBeforeStart_shrinkRight_left {Ia : TimeInterval} {b : Option TimeInterval}
    {delay d : ℝ} (hd₀ : 0 ≤ d) (hd : d ≤ Ia.duration)
    (h : endBeforeStart (some Ia) b delay) :
    endBeforeStart (some (Ia.shrinkRight d hd₀ hd)) b delay := by
  cases b with
  | none => simp
  | some Ib =>
    rw [endBeforeStart_some_some] at h ⊢
    linarith [Ia.finish_shrinkRight_le d hd₀ hd]

/-- Mode/machine selection constraint (`alternative(main, alts)`): if `main` is absent then all
alternatives `alts i` are absent; if `main = some I` then a single alternative `i` equals `some I`
and all other alternatives `j ≠ i` are absent. -/
def alternative {ι : Type*} (main : Option TimeInterval) (alts : ι → Option TimeInterval) : Prop :=
  match main with
  | none => ∀ i, alts i = none
  | some I => ∃ i, alts i = some I ∧ ∀ j, j ≠ i → alts j = none

lemma alternative_def {ι : Type*} (main : Option TimeInterval) (alts : ι → Option TimeInterval) :
    alternative main alts =
      match main with
      | none => ∀ i, alts i = none
      | some I => ∃ i, alts i = some I ∧ ∀ j, j ≠ i → alts j = none := rfl

@[simp] lemma alternative_none {ι : Type*} (alts : ι → Option TimeInterval) :
    alternative none alts ↔ ∀ i, alts i = none := Iff.rfl

@[simp] lemma alternative_some {ι : Type*} (I : TimeInterval) (alts : ι → Option TimeInterval) :
    alternative (some I) alts ↔ ∃ i, alts i = some I ∧ ∀ j, j ≠ i → alts j = none := Iff.rfl

/-- Under `alternative (some I) alts`, there is a unique branch `i` realizing `some I`. -/
theorem alternative_some_unique {ι : Type*} {I : TimeInterval}
    {alts : ι → Option TimeInterval} (h : alternative (some I) alts) :
    ∃! i, alts i = some I := by
  obtain ⟨i, hi, hnone⟩ := h
  exact ⟨i, hi, fun j hj ↦ by_contra fun hji ↦ by simp [hnone j hji] at hj⟩

/-- Any present branch `alts j = some J` under `alternative main alts` synchronizes `main = some J`
and forces all other branches `k ≠ j` to be absent. -/
theorem alternative_eq_of_some {ι : Type*} {main : Option TimeInterval}
    {alts : ι → Option TimeInterval} {j : ι} {J : TimeInterval}
    (h : alternative main alts) (hj : alts j = some J) :
    main = some J ∧ ∀ k, k ≠ j → alts k = none := by
  cases main with
  | none => simp [h j] at hj
  | some I =>
    obtain ⟨i, hi, hnone⟩ := h
    obtain rfl : j = i := by_contra fun hji ↦ by simp [hnone j hji] at hj
    rw [hi] at hj
    injection hj with hIJ
    exact ⟨congrArg some hIJ, hnone⟩

/-- Assigning a designated branch `i` to `main` and all other branches `j ≠ i` to `none` satisfies
`alternative main alts` whether `main` is present or absent. -/
theorem alternative_of_unique_choice {ι : Type*} {main : Option TimeInterval}
    {alts : ι → Option TimeInterval} (i : ι) (hi : alts i = main)
    (hother : ∀ j, j ≠ i → alts j = none) :
    alternative main alts := by
  classical
  cases main with
  | none => intro j; exact if hji : j = i then hji ▸ hi else hother j hji
  | some _ => exact ⟨i, hi, hother⟩

/-- Linear presence conservation under `alternative`: across a finite index type `ι`, the sum of
branch presences equals `presenceOf main`. -/
theorem sum_presenceOf_of_alternative {ι : Type*} [Fintype ι] {main : Option TimeInterval}
    {alts : ι → Option TimeInterval} (h : alternative main alts) :
    ∑ i : ι, presenceOf (alts i) = presenceOf main := by
  classical
  cases main with
  | none =>
    simp only [alternative_none] at h
    simp [h]
  | some I =>
    obtain ⟨i, hi, hnone⟩ := h
    rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [hnone j hji])
      (fun hm ↦ absurd (Finset.mem_univ i) hm)]
    simp [hi]

/-- Disjunctive unary resource constraint (`noOverlap iv`): distinct present intervals have
disjoint half-open execution sets `[start, finish)`. -/
def noOverlap {ι : Type*} (iv : ι → Option TimeInterval) : Prop :=
  ∀ i j, i ≠ j → ∀ I₁ I₂, iv i = some I₁ → iv j = some I₂ → Disjoint I₁.toIco I₂.toIco

lemma noOverlap_def {ι : Type*} (iv : ι → Option TimeInterval) :
    noOverlap iv =
      (∀ i j, i ≠ j → ∀ I₁ I₂, iv i = some I₁ → iv j = some I₂ →
        Disjoint I₁.toIco I₂.toIco) := rfl

@[grind =] lemma noOverlap_iff {ι : Type*} {iv : ι → Option TimeInterval} :
    noOverlap iv ↔
      ∀ i j, i ≠ j → ∀ I₁ I₂, iv i = some I₁ → iv j = some I₂ →
        Disjoint I₁.toIco I₂.toIco := Iff.rfl

/-- Two positive-duration intervals have disjoint half-open execution sets `[start, finish)` if and
only if one finishes no later than the other starts. -/
theorem disjoint_toIco_iff_of_pos {I₁ I₂ : TimeInterval}
    (h₁ : 0 < I₁.duration) (h₂ : 0 < I₂.duration) :
    Disjoint I₁.toIco I₂.toIco ↔ I₁.finish ≤ I₂.start ∨ I₂.finish ≤ I₁.start := by
  constructor
  · intro hdisj
    by_contra h
    push Not at h
    rcases h with ⟨h12, h21⟩
    have hm₁ : max I₁.start I₂.start ∈ I₁.toIco := ⟨le_max_left _ _, max_lt (sub_pos.mp h₁) h12⟩
    have hm₂ : max I₁.start I₂.start ∈ I₂.toIco := ⟨le_max_right _ _, max_lt h21 (sub_pos.mp h₂)⟩
    exact Set.disjoint_left.mp hdisj hm₁ hm₂
  · intro h
    rw [Set.disjoint_left]
    intro t ht₁ ht₂
    rw [TimeInterval.mem_toIco_iff] at ht₁ ht₂
    rcases h with hle | hle <;> linarith

/-- Monotonicity of `noOverlap` under omitting intervals or shrinking active execution sets. -/
theorem noOverlap_mono_subset {ι : Type*} {iv₁ iv₂ : ι → Option TimeInterval}
    (hsub : ∀ i I₁, iv₁ i = some I₁ → ∃ I₂, iv₂ i = some I₂ ∧ I₁.toIco ⊆ I₂.toIco)
    (hno : noOverlap iv₂) :
    noOverlap iv₁ := fun i j hij I₁ J₁ hi₁ hj₁ ↦ by
  obtain ⟨I₂, hi₂, hsub_i⟩ := hsub i I₁ hi₁
  obtain ⟨J₂, hj₂, hsub_j⟩ := hsub j J₁ hj₁
  exact (hno i j hij I₂ J₂ hi₂ hj₂).mono hsub_i hsub_j

/-- Right-shrinking each interval in a present family preserves `noOverlap`. -/
theorem noOverlap_shrinkRight {ι : Type*} {I : ι → TimeInterval} {d : ι → ℝ}
    (hd₀ : ∀ i, 0 ≤ d i) (hd : ∀ i, d i ≤ (I i).duration)
    (hno : noOverlap (fun i ↦ some (I i))) :
    noOverlap (fun i ↦ some ((I i).shrinkRight (d i) (hd₀ i) (hd i))) :=
  noOverlap_mono_subset
    (fun i _ hi ↦ ⟨I i, rfl, Option.some.inj hi ▸ (I i).toIco_shrinkRight_subset _ _ _⟩)
    hno

/-! ### Pulse step functions and cumulative resource feasibility -/

/-- Instantaneous resource usage (`pulse(iv, h)` at time `t`): equals `h` when `iv = some I` and
`t ∈ I.toIco`, and `0` otherwise. -/
noncomputable def pulse (iv : Option TimeInterval) (h : ℝ) (t : ℝ) : ℝ :=
  match iv with
  | none => 0
  | some I => @ite ℝ (t ∈ I.toIco) (Classical.propDecidable _) h 0

lemma pulse_def (iv : Option TimeInterval) (h : ℝ) (t : ℝ) :
    pulse iv h t =
      match iv with
      | none => 0
      | some I => @ite ℝ (t ∈ I.toIco) (Classical.propDecidable _) h 0 := rfl

@[simp, grind =] lemma pulse_none (h t : ℝ) : pulse none h t = 0 := rfl

lemma pulse_some (I : TimeInterval) (h t : ℝ) :
    pulse (some I) h t = @ite ℝ (t ∈ I.toIco) (Classical.propDecidable _) h 0 := rfl

lemma pulse_some_of_mem {I : TimeInterval} (h : ℝ) {t : ℝ} (ht : t ∈ I.toIco) :
    pulse (some I) h t = h := by simp [pulse_some, ht]

lemma pulse_some_of_notMem {I : TimeInterval} (h : ℝ) {t : ℝ} (ht : t ∉ I.toIco) :
    pulse (some I) h t = 0 := by simp [pulse_some, ht]

@[simp] lemma pulse_point (t₀ h t : ℝ) : pulse (some (TimeInterval.point t₀)) h t = 0 := by
  simp [pulse_some]

/-- `pulse iv h t` is nonnegative whenever the height `h` is nonnegative. -/
theorem pulse_nonneg (iv : Option TimeInterval) {h : ℝ} (hh : 0 ≤ h) (t : ℝ) :
    0 ≤ pulse iv h t := by
  cases iv with
  | none => simp
  | some _ => rw [pulse_some]; split_ifs <;> linarith

/-- Monotonicity of `pulse` under interval inclusion and height growth when `0 ≤ h₁`. -/
theorem pulse_mono_subset {I₁ I₂ : TimeInterval} {h₁ h₂ : ℝ}
    (hh₁ : 0 ≤ h₁) (hh : h₁ ≤ h₂) (hsub : I₁.toIco ⊆ I₂.toIco) (t : ℝ) :
    pulse (some I₁) h₁ t ≤ pulse (some I₂) h₂ t := by
  rw [pulse_some, pulse_some]
  split_ifs with ht₁ ht₂ ht₂
  · exact hh
  · exact absurd (hsub ht₁) ht₂
  · exact hh₁.trans hh
  · exact le_rfl

/-- Cumulative resource feasibility (`∑ i, pulse(iv i, h i)(t) ≤ cap` for all `t : ℝ`). -/
def IsCumulativeFeasible {ι : Type*} [Fintype ι] (iv : ι → Option TimeInterval)
    (h : ι → ℝ) (cap : ℝ) : Prop :=
  ∀ t : ℝ, ∑ i : ι, pulse (iv i) (h i) t ≤ cap

lemma isCumulativeFeasible_def {ι : Type*} [Fintype ι] (iv : ι → Option TimeInterval)
    (h : ι → ℝ) (cap : ℝ) :
    IsCumulativeFeasible iv h cap = (∀ t : ℝ, ∑ i : ι, pulse (iv i) (h i) t ≤ cap) := rfl

@[simp, grind =] lemma isCumulativeFeasible_iff {ι : Type*} [Fintype ι]
    {iv : ι → Option TimeInterval} {h : ι → ℝ} {cap : ℝ} :
    IsCumulativeFeasible iv h cap ↔ ∀ t : ℝ, ∑ i : ι, pulse (iv i) (h i) t ≤ cap := Iff.rfl

/-- Enlarging resource capacity `cap₁ ≤ cap₂` preserves `IsCumulativeFeasible`. -/
theorem IsCumulativeFeasible.mono_cap {ι : Type*} [Fintype ι]
    {iv : ι → Option TimeInterval} {h : ι → ℝ} {cap₁ cap₂ : ℝ}
    (hcap : cap₁ ≤ cap₂) (hfeas : IsCumulativeFeasible iv h cap₁) :
    IsCumulativeFeasible iv h cap₂ :=
  fun t ↦ (hfeas t).trans hcap

/-- Reducing pulse heights pointwise `h₁ i ≤ h₂ i` on fixed optional intervals preserves
`IsCumulativeFeasible`. -/
theorem IsCumulativeFeasible.mono_height {ι : Type*} [Fintype ι]
    {iv : ι → Option TimeInterval} {h₁ h₂ : ι → ℝ} {cap : ℝ}
    (hh : ∀ i, h₁ i ≤ h₂ i) (hfeas : IsCumulativeFeasible iv h₂ cap) :
    IsCumulativeFeasible iv h₁ cap := fun t ↦
  (Finset.sum_le_sum fun i _ ↦ by
    cases iv i with
    | none => simp
    | some I => rw [pulse_some, pulse_some]; split_ifs; exacts [hh i, le_rfl]).trans (hfeas t)

/-- Simultaneous monotonicity of `IsCumulativeFeasible` under shrinking intervals or omitting
them, lowering nonnegative heights, and enlarging resource capacity. -/
theorem IsCumulativeFeasible.mono_subset {ι : Type*} [Fintype ι]
    {iv₁ iv₂ : ι → Option TimeInterval} {h₁ h₂ : ι → ℝ} {cap₁ cap₂ : ℝ}
    (hh₁ : ∀ i, 0 ≤ h₁ i) (hh : ∀ i, h₁ i ≤ h₂ i)
    (hsub : ∀ i I₁, iv₁ i = some I₁ → ∃ I₂, iv₂ i = some I₂ ∧ I₁.toIco ⊆ I₂.toIco)
    (hcap : cap₁ ≤ cap₂)
    (hfeas : IsCumulativeFeasible iv₂ h₂ cap₁) :
    IsCumulativeFeasible iv₁ h₁ cap₂ := fun t ↦
  (Finset.sum_le_sum fun i _ ↦ by
    cases hiv₁ : iv₁ i with
    | none => exact pulse_nonneg (iv₂ i) ((hh₁ i).trans (hh i)) t
    | some I₁ =>
      obtain ⟨I₂, hiv₂, hsub_i⟩ := hsub i I₁ hiv₁
      exact hiv₂ ▸ pulse_mono_subset (hh₁ i) (hh i) hsub_i t).trans ((hfeas t).trans hcap)

/-- Right-shrinking intervals with nonnegative pulse heights preserves `IsCumulativeFeasible`. -/
theorem IsCumulativeFeasible.shrinkRight {ι : Type*} [Fintype ι]
    {I : ι → TimeInterval} {d h : ι → ℝ} {cap : ℝ}
    (hh : ∀ i, 0 ≤ h i) (hd₀ : ∀ i, 0 ≤ d i) (hd : ∀ i, d i ≤ (I i).duration)
    (hfeas : IsCumulativeFeasible (fun i ↦ some (I i)) h cap) :
    IsCumulativeFeasible
      (fun i ↦ some ((I i).shrinkRight (d i) (hd₀ i) (hd i))) h cap :=
  hfeas.mono_subset hh (fun _ ↦ le_rfl)
    (fun i _ hi ↦ ⟨I i, rfl, Option.some.inj hi ▸ (I i).toIco_shrinkRight_subset _ _ _⟩) le_rfl

/-- Unit-capacity unit-height cumulative feasibility is equivalent to `noOverlap`. -/
theorem isCumulativeFeasible_one_iff_noOverlap {ι : Type*} [Fintype ι]
    {iv : ι → Option TimeInterval} :
    IsCumulativeFeasible iv (fun _ ↦ 1) 1 ↔ noOverlap iv := by
  classical
  constructor
  · intro hfeas i j hij I₁ I₂ hi₁ hj₂
    rw [Set.disjoint_left]
    intro t ht₁ ht₂
    have hle := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({i, j} : Finset ι))
      (fun k _ _ ↦ pulse_nonneg (iv k) zero_le_one t)
    rw [Finset.sum_pair hij, hi₁, hj₂, pulse_some_of_mem 1 ht₁, pulse_some_of_mem 1 ht₂] at hle
    linarith [hfeas t]
  · intro hno t
    let A : Finset ι := Finset.univ.filter (fun i ↦ 0 < pulse (iv i) 1 t)
    have hcard : A.card ≤ 1 := Finset.card_le_one_iff.mpr fun {i j} hi hj ↦ by
      by_contra hij
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
      cases hivi : iv i with
      | none => simp [hivi] at hi
      | some I₁ =>
        cases hivj : iv j with
        | none => simp [hivj] at hj
        | some I₂ =>
          rw [hivi, pulse_some] at hi
          rw [hivj, pulse_some] at hj
          split_ifs at hi with ht₁ <;> split_ifs at hj with ht₂
          · exact Set.disjoint_left.mp (hno i j hij I₁ I₂ hivi hivj) ht₁ ht₂
          all_goals linarith
    have hsum : ∑ i : ι, pulse (iv i) 1 t = (A.card : ℝ) := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one,
        ← Finset.sum_subset (Finset.subset_univ A)]
      · refine Finset.sum_congr rfl fun i hi ↦ ?_
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        cases hivi : iv i with
        | none => simp [hivi] at hi
        | some I =>
          rw [hivi] at hi
          rw [pulse_some] at hi ⊢
          split_ifs with ht
          · rfl
          · simp [ht] at hi
      · intro i _ hi
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
        exact le_antisymm hi (pulse_nonneg (iv i) zero_le_one t)
    rw [hsum]
    exact_mod_cast hcard

/-! ### Disjoint-interval load bounds and parallel-machine horizon bounds -/

private lemma exists_finset_sorted_list {α : Type*} (s : Finset α) (key : α → ℝ) :
    ∃ L : List α, L.Perm s.toList ∧ L.Nodup ∧ (∀ x, x ∈ L ↔ x ∈ s) ∧
      L.Pairwise (fun u v ↦ key u ≤ key v) := by
  let leKey : α → α → Bool := fun u v ↦ decide (key u ≤ key v)
  let L : List α := s.toList.mergeSort leKey
  have hperm : L.Perm s.toList := List.mergeSort_perm s.toList leKey
  have hp := List.pairwise_mergeSort (le := leKey)
    (fun u v w huv hvw ↦ by
      simp only [leKey, decide_eq_true_eq] at huv hvw ⊢
      exact huv.trans hvw)
    (fun u v ↦ by
      simp only [leKey, Bool.or_eq_true, decide_eq_true_eq]
      exact le_total (key u) (key v))
    s.toList
  exact ⟨L, hperm, hperm.nodup_iff.mpr s.nodup_toList,
    fun x ↦ hperm.mem_iff.trans Finset.mem_toList,
    hp.imp (by simp only [leKey, decide_eq_true_eq]; exact id)⟩

private lemma list_sum_sub_le {ι : Type*} (a b : ι → ℝ) :
    ∀ (x : ι) (xs : List ι),
      List.Pairwise (fun u v ↦ b u ≤ a v) (x :: xs) →
      ∀ C : ℝ, (∀ y ∈ x :: xs, b y ≤ C) →
        ((x :: xs).map (fun y ↦ b y - a y)).sum ≤ C - a x
  | x, [], _, C, hC => by
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    linarith [hC x List.mem_cons_self]
  | x, x' :: xs', hpw, C, hC => by
    rw [List.pairwise_cons] at hpw
    have ih := list_sum_sub_le a b x' xs' hpw.2 C (fun y hy ↦ hC y (List.mem_cons_of_mem x hy))
    simp only [List.map_cons, List.sum_cons] at ih ⊢
    linarith [hpw.1 x' List.mem_cons_self]

/-- Total length bound for pairwise disjoint half-open intervals inside `[r, C]`: for any finite
index set `s` whose intervals `[a i, b i)` have `a i ≤ b i`, lie inside `[r, C]` (`r ≤ C`), and are
pairwise disjoint, `∑ i ∈ s, (b i - a i) ≤ C - r`. -/
theorem sum_sub_le_of_pairwiseDisjoint_Ico {ι : Type*} {s : Finset ι} {a b : ι → ℝ} {r C : ℝ}
    (hrC : r ≤ C) (hab : ∀ i ∈ s, a i ≤ b i) (hbounds : ∀ i ∈ s, r ≤ a i ∧ b i ≤ C)
    (hdisj : (s : Set ι).PairwiseDisjoint (fun i ↦ Set.Ico (a i) (b i))) :
    ∑ i ∈ s, (b i - a i) ≤ C - r := by
  classical
  let sPos : Finset ι := s.filter (fun i ↦ a i < b i)
  have hsum_eq : ∑ i ∈ s, (b i - a i) = ∑ i ∈ sPos, (b i - a i) := by
    refine (Finset.sum_subset (Finset.filter_subset _ s) fun i hi hni ↦ ?_).symm
    simp only [Finset.mem_filter, hi, true_and, not_lt] at hni; linarith [hab i hi]
  rw [hsum_eq]
  obtain ⟨L, hperm, hnodup, hmem, hsorted⟩ := exists_finset_sorted_list sPos a
  have hchain : L.Pairwise (fun u v ↦ b u ≤ a v) := by
    rw [List.pairwise_iff_getElem]
    intro p q hp hq hpq
    have hle : a L[p] ≤ a L[q] := (List.pairwise_iff_getElem.mp hsorted) p q hp hq hpq
    have hne : L[p] ≠ L[q] := fun heq ↦
      (ne_of_lt hpq) ((List.Nodup.getElem_inj_iff hnodup).mp heq)
    have hp_mem : L[p] ∈ sPos := (hmem _).mp (List.getElem_mem hp)
    have hq_mem : L[q] ∈ sPos := (hmem _).mp (List.getElem_mem hq)
    simp only [sPos, Finset.mem_filter] at hp_mem hq_mem
    by_contra hlt; push Not at hlt
    exact Set.disjoint_left.mp (hdisj hp_mem.1 hq_mem.1 hne) ⟨hle, hlt⟩ ⟨le_rfl, hq_mem.2⟩
  rw [← Finset.sum_map_toList sPos (fun y ↦ b y - a y), ← (hperm.map (fun y ↦ b y - a y)).sum_eq]
  cases hL : L with
  | nil => simp; linarith
  | cons x xs =>
    rw [hL] at hchain
    have hx_s : x ∈ s := (Finset.mem_filter.mp ((hmem x).mp (hL ▸ List.mem_cons_self))).1
    have hC_b : ∀ y ∈ x :: xs, b y ≤ C := fun y hy ↦
      (hbounds y (Finset.mem_filter.mp ((hmem y).mp (hL ▸ hy))).1).2
    linarith [list_sum_sub_le a b x xs hchain C hC_b, (hbounds x hx_s).1]

/-- Single-resource duration load bound under `noOverlap`: the total duration of present optional
intervals in `s` executing within `[r, C]` (`r ≤ C`) is at most `C - r`. -/
theorem sum_duration_le_of_noOverlap {ι : Type*} {s : Finset ι} {iv : ι → Option TimeInterval}
    {r C : ℝ} (hno : noOverlap iv) (hrC : r ≤ C)
    (hbounds : ∀ i ∈ s, ∀ I, iv i = some I → r ≤ I.start ∧ I.finish ≤ C) :
    ∑ i ∈ s, Option.elim (iv i) 0 TimeInterval.duration ≤ C - r := by
  let a : ι → ℝ := fun i ↦ Option.elim (iv i) r TimeInterval.start
  let b : ι → ℝ := fun i ↦ Option.elim (iv i) r TimeInterval.finish
  have hterm : ∀ i ∈ s, Option.elim (iv i) 0 TimeInterval.duration = b i - a i := fun i _ ↦ by
    cases hiv : iv i <;> simp [a, b, hiv, TimeInterval.duration_def]
  rw [Finset.sum_congr rfl hterm]
  refine sum_sub_le_of_pairwiseDisjoint_Ico hrC (fun i _ ↦ ?_) (fun i hi ↦ ?_)
    (fun i _ j _ hij ↦ ?_)
  · cases hiv : iv i with
    | none => simp [a, b, hiv]
    | some I => simp [a, b, hiv, I.start_le_finish]
  · cases hiv : iv i with
    | none => simp [a, b, hiv, hrC]
    | some I => simpa only [a, b, hiv, Option.elim_some] using hbounds i hi I hiv
  · change Disjoint (Set.Ico (a i) (b i)) (Set.Ico (a j) (b j))
    cases hivi : iv i with
    | none => simp [a, b, hivi]
    | some I₁ =>
      cases hivj : iv j with
      | none => simp [a, b, hivj]
      | some I₂ =>
        simp only [a, b, hivi, hivj, Option.elim_some]
        exact hno i j hij I₁ I₂ hivi hivj

/-- Parallel-machine stage load bound: if every task `j ∈ J_s` runs on a machine `mach j ∈ M_s`
within `[r, C]` (`r ≤ C`) and tasks sharing a machine have disjoint active intervals, then
`∑ j ∈ J_s, (I j).duration ≤ M_s.card * (C - r)`. -/
theorem sum_duration_le_card_mul_of_stage_noOverlap {J M : Type*} {J_s : Finset J}
    {M_s : Finset M} {I : J → TimeInterval} {mach : J → M} {r C : ℝ}
    (hmach : ∀ j ∈ J_s, mach j ∈ M_s) (hrC : r ≤ C)
    (hbounds : ∀ j ∈ J_s, r ≤ (I j).start ∧ (I j).finish ≤ C)
    (hdisj : ∀ j₁ ∈ J_s, ∀ j₂ ∈ J_s, j₁ ≠ j₂ → mach j₁ = mach j₂ →
      Disjoint (I j₁).toIco (I j₂).toIco) :
    ∑ j ∈ J_s, (I j).duration ≤ (M_s.card : ℝ) * (C - r) := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to hmach]
  have hfiber : ∀ m ∈ M_s, ∑ j ∈ J_s.filter (fun j ↦ mach j = m), (I j).duration ≤ C - r :=
    fun m _ ↦ sum_sub_le_of_pairwiseDisjoint_Ico hrC (fun j _ ↦ (I j).start_le_finish)
      (fun j hj ↦ hbounds j (Finset.mem_filter.mp hj).1) fun j₁ hj₁ j₂ hj₂ hjne ↦ by
        simp only [Finset.mem_coe, Finset.mem_filter] at hj₁ hj₂
        exact hdisj j₁ hj₁.1 j₂ hj₂.1 hjne (hj₁.2.trans hj₂.2.symm)
  exact (Finset.sum_le_card_nsmul M_s _ (C - r) hfiber).trans_eq (nsmul_eq_mul M_s.card (C - r))

/-! ### Greedy interval-graph coloring and worker-subset realization -/

private lemma card_active_copies_le {ι : Type*} [Fintype ι] {I : ι → TimeInterval}
    {dem : ι → ℕ} {W : ℕ}
    (hfeas : IsCumulativeFeasible (fun i ↦ some (I i)) (fun i ↦ (dem i : ℝ)) (W : ℝ))
    {Copy : Type*} (val : Copy → Σ i : ι, Fin (dem i))
    {L : List Copy} (hnodup : L.Nodup) (hval_inj : Function.Injective val) (t₀ : ℝ)
    {A : Finset (Fin L.length)} (hA : ∀ r, r ∈ A ↔ t₀ ∈ (I (val L[r]).1).toIco) :
    A.card ≤ W := by
  classical
  let S : Finset (Σ i : ι, Fin (dem i)) :=
    (Finset.univ.filter (fun i : ι ↦ t₀ ∈ (I i).toIco)).sigma
      (fun i ↦ (Finset.univ : Finset (Fin (dem i))))
  have hmaps : Set.MapsTo (fun r : Fin L.length ↦ val L[r]) (A : Set (Fin L.length)) S := by
    intro r hr
    rw [Finset.mem_coe, hA] at hr
    exact Finset.mem_coe.mpr (Finset.mem_sigma.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩, Finset.mem_univ _⟩)
  have hinj : Set.InjOn (fun r : Fin L.length ↦ val L[r]) (A : Set (Fin L.length)) :=
    fun _ _ _ _ heq ↦ Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp (hval_inj heq))
  have hAS : A.card ≤ S.card := Finset.card_le_card_of_injOn _ hmaps hinj
  have hScard : (S.card : ℝ) = ∑ i : ι, pulse (some (I i)) (dem i : ℝ) t₀ := by
    simp only [S, Finset.card_sigma, Finset.card_univ, Fintype.card_fin, Nat.cast_sum]
    have hsub : ∑ i ∈ Finset.univ.filter (fun i : ι ↦ t₀ ∈ (I i).toIco), (dem i : ℝ) =
        ∑ i ∈ Finset.univ.filter (fun i : ι ↦ t₀ ∈ (I i).toIco),
          pulse (some (I i)) (dem i : ℝ) t₀ :=
      Finset.sum_congr rfl fun i hi ↦
        (pulse_some_of_mem (dem i : ℝ) (Finset.mem_filter.mp hi).2).symm
    rw [hsub]
    refine Finset.sum_subset (Finset.filter_subset (fun i : ι ↦ t₀ ∈ (I i).toIco) Finset.univ)
      fun i _ hi ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact pulse_some_of_notMem (dem i : ℝ) hi
  have hSW : S.card ≤ W := by
    have hreal : (S.card : ℝ) ≤ (W : ℝ) := hScard ▸ hfeas t₀
    exact_mod_cast hreal
  exact hAS.trans hSW

private lemma exists_list_coloring {ι : Type*} [Fintype ι] {I : ι → TimeInterval}
    {dem : ι → ℕ} {W : ℕ}
    (hfeas : IsCumulativeFeasible (fun i ↦ some (I i)) (fun i ↦ (dem i : ℝ)) (W : ℝ))
    {Copy : Type*} (val : Copy → Σ i : ι, Fin (dem i))
    (hdur : ∀ c : Copy, 0 < (I (val c).1).duration)
    (hW_of_copy : Copy → 0 < W)
    {L : List Copy} (hnodup : L.Nodup) (hval_inj : Function.Injective val)
    (hsorted : L.Pairwise (fun a b ↦ (I (val a).1).start ≤ (I (val b).1).start)) :
    ∀ k ≤ L.length, ∃ col : Fin L.length → Fin W,
      ∀ (p q : Fin L.length), p.1 < q.1 → q.1 < k →
        ¬ Disjoint (I (val L[p]).1).toIco (I (val L[q]).1).toIco →
        col p ≠ col q
  | 0, _ => by
    by_cases hL : L.length = 0
    · exact ⟨fun r ↦ Fin.elim0 (hL ▸ r), fun _ _ _ hq ↦ absurd hq (Nat.not_lt_zero _)⟩
    · have hposL : 0 < L.length := Nat.pos_of_ne_zero hL
      exact ⟨fun _ ↦ ⟨0, hW_of_copy L[0]⟩, fun _ _ _ hq ↦ absurd hq (Nat.not_lt_zero _)⟩
  | k + 1, hk => by
    classical
    obtain ⟨col, hcol⟩ :=
      exists_list_coloring hfeas val hdur hW_of_copy hnodup hval_inj hsorted k
        (Nat.le_of_succ_le hk)
    let q₀ : Fin L.length := ⟨k, hk⟩
    let t₀ : ℝ := (I (val L[q₀]).1).start
    let P : Finset (Fin L.length) :=
      Finset.univ.filter (fun p : Fin L.length ↦
        p.1 < k ∧ ¬ Disjoint (I (val L[p]).1).toIco (I (val L[q₀]).1).toIco)
    let A : Finset (Fin L.length) :=
      Finset.univ.filter (fun r : Fin L.length ↦ t₀ ∈ (I (val L[r]).1).toIco)
    have hq₀_notMem : q₀ ∉ P := by simp [P, q₀]
    have hins_sub : insert q₀ P ⊆ A := fun r hr ↦ by
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases Finset.mem_insert.mp hr with rfl | hrP
      · exact TimeInterval.start_mem_toIco_iff.mpr (hdur L[q₀])
      · simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hrP
        have hstart : (I (val L[r]).1).start ≤ t₀ :=
          (List.pairwise_iff_getElem.mp hsorted) r.1 k r.2 hk hrP.1
        obtain ⟨x, hx₁, hx₂⟩ := Set.not_disjoint_iff.mp hrP.2
        exact ⟨hstart, hx₂.1.trans_lt hx₁.2⟩
    have hcard_lt : (P.image col).card < (Finset.univ : Finset (Fin W)).card := by
      have hAW : A.card ≤ W :=
        card_active_copies_le hfeas val hnodup hval_inj t₀ (fun r ↦ by simp [A])
      have h1 : (insert q₀ P).card ≤ A.card := Finset.card_le_card hins_sub
      rw [Finset.card_insert_of_notMem hq₀_notMem] at h1
      rw [Finset.card_univ, Fintype.card_fin]
      exact Nat.lt_of_le_of_lt Finset.card_image_le (Nat.lt_of_succ_le (h1.trans hAW))
    obtain ⟨w₀, _, hw₀⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
    refine ⟨Function.update col q₀ w₀, fun p q hpq hqk hnd ↦ ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hqk with hlt | heq
    · have hp_ne : p ≠ q₀ := fun h ↦ by subst h; exact absurd (hpq.trans hlt) (lt_irrefl _)
      have hq_ne : q ≠ q₀ := fun h ↦ by subst h; exact absurd hlt (lt_irrefl _)
      rw [Function.update_of_ne hp_ne, Function.update_of_ne hq_ne]
      exact hcol p q hpq hlt hnd
    · obtain rfl : q = q₀ := Fin.ext heq
      rw [Function.update_of_ne (Fin.ne_of_lt hpq), Function.update_self]
      exact fun heq_col ↦ hw₀ (heq_col ▸ Finset.mem_image_of_mem col
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpq, hnd⟩))

/-- Greedy interval-graph subset coloring: if integer worker demands satisfy `dem i ≤ W` and the
present interval schedule is cumulative-feasible with capacity `W`, there exist worker subsets
`Q i ⊆ Fin W` of exact cardinality `dem i` such that each individual worker's assigned intervals
are pairwise disjoint. -/
theorem exists_worker_subsets_of_isCumulativeFeasible {ι : Type*} [Fintype ι]
    {I : ι → TimeInterval} {dem : ι → ℕ} {W : ℕ}
    (hdem : ∀ i : ι, dem i ≤ W)
    (hfeas : IsCumulativeFeasible (fun i ↦ some (I i)) (fun i ↦ (dem i : ℝ)) (W : ℝ)) :
    ∃ Q : ι → Finset (Fin W),
      (∀ i : ι, (Q i).card = dem i) ∧
      (∀ (w : Fin W) (i j : ι), i ≠ j → w ∈ Q i → w ∈ Q j → Disjoint (I i).toIco (I j).toIco) := by
  classical
  let Copy : Type _ := {p : Σ i : ι, Fin (dem i) // 0 < (I p.1).duration}
  obtain ⟨L, _, hnodup, hmem_univ, hsorted⟩ :=
    exists_finset_sorted_list (Finset.univ : Finset Copy) (fun c ↦ (I c.1.1).start)
  have hmem : ∀ c : Copy, c ∈ L := fun c ↦ (hmem_univ c).mpr (Finset.mem_univ c)
  obtain ⟨col, hcol⟩ :=
    exists_list_coloring hfeas Subtype.val (fun c ↦ c.2)
      (fun c ↦ Nat.lt_of_lt_of_le c.1.2.pos (hdem c.1.1))
      hnodup Subtype.val_injective hsorted L.length le_rfl
  let pos : Copy → Fin L.length := fun c ↦ ⟨L.idxOf c, List.idxOf_lt_length_iff.mpr (hmem c)⟩
  have hL_pos : ∀ c : Copy, L[pos c] = c := fun c ↦ List.getElem_idxOf _
  let cCol : Copy → Fin W := fun c ↦ col (pos c)
  have hcCol_disj : ∀ (c₁ c₂ : Copy), c₁ ≠ c₂ → cCol c₁ = cCol c₂ →
      Disjoint (I c₁.1.1).toIco (I c₂.1.1).toIco := fun c₁ c₂ hne heq ↦ by
    have hpos_ne : pos c₁ ≠ pos c₂ := fun hp ↦ hne (by rw [← hL_pos c₁, ← hL_pos c₂, hp])
    by_contra hnd
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hpos_ne) with hlt | hgt
    · exact hcol (pos c₁) (pos c₂) hlt (pos c₂).2 (by simpa only [hL_pos] using hnd) heq
    · exact hcol (pos c₂) (pos c₁) hgt (pos c₁).2
        (by simpa only [hL_pos] using fun hd ↦ hnd hd.symm) heq.symm
  let Q : ι → Finset (Fin W) := fun i ↦
    if hi : 0 < (I i).duration then
      (Finset.univ : Finset (Fin (dem i))).image (fun u ↦ cCol ⟨⟨i, u⟩, hi⟩)
    else
      (Finset.univ : Finset (Fin (dem i))).image (Fin.castLE (hdem i))
  refine ⟨Q, fun i ↦ ?_, fun w i j hij hwi hwj ↦ ?_⟩
  · dsimp only [Q]
    split_ifs with hi
    · rw [Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
      intro u₁ u₂ heq
      by_contra hne
      have hc_ne : (⟨⟨i, u₁⟩, hi⟩ : Copy) ≠ ⟨⟨i, u₂⟩, hi⟩ := fun hc ↦
        hne (eq_of_heq (Sigma.mk.inj_iff.mp (Subtype.mk.inj hc)).2)
      obtain ⟨t, ht⟩ := TimeInterval.toIco_nonempty_iff.mpr hi
      exact Set.disjoint_left.mp (hcCol_disj _ _ hc_ne heq) ht ht
    · rw [Finset.card_image_of_injective _ (Fin.castLE_injective (hdem i)),
        Finset.card_univ, Fintype.card_fin]
  · by_cases hi : 0 < (I i).duration
    · by_cases hj : 0 < (I j).duration
      · simp only [Q, hi, hj, ↓reduceDIte, Finset.mem_image, Finset.mem_univ, true_and] at hwi hwj
        obtain ⟨u, rfl⟩ := hwi
        obtain ⟨v, hv⟩ := hwj
        have hc_ne : (⟨⟨i, u⟩, hi⟩ : Copy) ≠ ⟨⟨j, v⟩, hj⟩ := fun hc ↦
          hij (congrArg Sigma.fst (Subtype.mk.inj hc))
        exact hcCol_disj _ _ hc_ne hv.symm
      · rw [TimeInterval.toIco_eq_empty_iff.mpr (le_antisymm (not_lt.mp hj) (I j).duration_nonneg)]
        exact Set.disjoint_empty _
    · rw [TimeInterval.toIco_eq_empty_iff.mpr (le_antisymm (not_lt.mp hi) (I i).duration_nonneg)]
      exact Set.empty_disjoint _

/-- Converse direction: any assignment of worker subsets `Q i ⊆ Fin W` of cardinality `dem i`
whose per-worker assigned intervals are pairwise disjoint satisfies cumulative feasibility with
capacity `W`. -/
theorem isCumulativeFeasible_of_worker_subsets {ι : Type*} [Fintype ι]
    {I : ι → TimeInterval} {dem : ι → ℕ} {W : ℕ} {Q : ι → Finset (Fin W)}
    (hcard : ∀ i : ι, (Q i).card = dem i)
    (hdisj : ∀ (w : Fin W) (i j : ι), i ≠ j → w ∈ Q i → w ∈ Q j →
      Disjoint (I i).toIco (I j).toIco) :
    IsCumulativeFeasible (fun i ↦ some (I i)) (fun i ↦ (dem i : ℝ)) (W : ℝ) := by
  classical
  intro t
  let A : Finset ι := Finset.univ.filter (fun i : ι ↦ t ∈ (I i).toIco)
  have hsum : ∑ i : ι, pulse (some (I i)) (dem i : ℝ) t = ∑ i ∈ A, (dem i : ℝ) := by
    rw [← Finset.sum_subset (Finset.subset_univ A)]
    · exact Finset.sum_congr rfl fun i hi ↦ pulse_some_of_mem _ (Finset.mem_filter.mp hi).2
    · exact fun i _ hi ↦
        pulse_some_of_notMem _ fun ht ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩)
  have hpw : (A : Set ι).PairwiseDisjoint Q := fun i hi j hj hij ↦ by
    simp only [A, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    exact Finset.disjoint_left.mpr fun w hwi hwj ↦
      Set.disjoint_left.mp (hdisj w i j hij hwi hwj) hi hj
  have hnat : ∑ i ∈ A, dem i ≤ W :=
    ((Finset.sum_congr rfl fun i _ ↦ (hcard i).symm).trans (Finset.card_biUnion hpw).symm).le.trans
      ((Finset.card_le_univ _).trans_eq (Fintype.card_fin W))
  rw [hsum, ← Nat.cast_sum]
  exact_mod_cast hnat

/-- Exact equivalence between integer-demand cumulative feasibility and disjoint worker-subset
realizability whenever individual task demands satisfy `dem i ≤ W`. -/
theorem exists_worker_subsets_iff_isCumulativeFeasible {ι : Type*} [Fintype ι]
    {I : ι → TimeInterval} {dem : ι → ℕ} {W : ℕ} (hdem : ∀ i : ι, dem i ≤ W) :
    (∃ Q : ι → Finset (Fin W), (∀ i : ι, (Q i).card = dem i) ∧
      (∀ (w : Fin W) (i j : ι), i ≠ j → w ∈ Q i → w ∈ Q j →
        Disjoint (I i).toIco (I j).toIco)) ↔
      IsCumulativeFeasible (fun i ↦ some (I i)) (fun i ↦ (dem i : ℝ)) (W : ℝ) :=
  ⟨fun ⟨_, hcard, hdisj⟩ ↦ isCumulativeFeasible_of_worker_subsets hcard hdisj,
   exists_worker_subsets_of_isCumulativeFeasible hdem⟩

/-! ### Non-vacuity and sharpness witnesses -/

/-- Sharpness of the positive-duration hypothesis in `disjoint_toIco_iff_of_pos`: a point interval
`[1, 1)` strictly inside `[0, 2)` is disjoint on half-open execution sets while violating
`I₁.finish ≤ I₂.start ∨ I₂.finish ≤ I₁.start`. -/
theorem disjoint_toIco_zero_duration_sharpness :
    let I₁ := TimeInterval.point 1
    let I₂ := TimeInterval.ofStartDuration 0 2 (by norm_num)
    Disjoint I₁.toIco I₂.toIco ∧ ¬ (I₁.finish ≤ I₂.start ∨ I₂.finish ≤ I₁.start) :=
  ⟨by simp, by norm_num⟩

private lemma noOverlap_fin2_of_finish_le_start {I₀ I₁ : TimeInterval}
    (h : I₀.finish ≤ I₁.start) :
    noOverlap (fun i : Fin 2 ↦ if i = 0 then some I₀ else some I₁) := fun i j hij _ _ hi hj ↦ by
  rw [Set.disjoint_left]; intro t ht₁ ht₂; rw [TimeInterval.mem_toIco_iff] at ht₁ ht₂
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · cases hi; cases hj; linarith
  · cases hi; cases hj; linarith
  · exact absurd rfl hij

/-- Non-vacuity witness on `Fin 2` for `presenceOf`, `startAtEnd`, `endBeforeStart`, `alternative`,
and `noOverlap` on positive-duration intervals. -/
theorem interval_relations_positive_witness_fin2 :
    let I₀ := TimeInterval.ofStartDuration 1 2 (by norm_num)
    let I₁ := TimeInterval.ofStartDuration 4 3 (by norm_num)
    let iv : Fin 2 → Option TimeInterval := fun i ↦ if i = 0 then some I₀ else some I₁
    let alts : Fin 2 → Option TimeInterval := fun i ↦ if i = 0 then some I₀ else none
    presenceOf (iv 0) = 1 ∧
    presenceOf (alts 1) = 0 ∧
    startAtEnd (some I₁) (some I₀) (-1) ∧
    endBeforeStart (some I₀) (some I₁) 1 ∧
    alternative (some I₀) alts ∧
    noOverlap iv := by
  intro I₀ I₁ iv alts
  refine ⟨rfl, rfl, by simp [I₀, I₁]; norm_num, by simp [I₀, I₁]; norm_num,
    ⟨0, rfl, fun j hj ↦ by fin_cases j; exacts [absurd rfl hj, rfl]⟩,
    noOverlap_fin2_of_finish_le_start (by simp [I₀, I₁]; norm_num)⟩

/-- Tightness witness on `Fin 2` for `sum_duration_le_of_noOverlap`: two contiguous intervals
`[0, 2)` and `[2, 5)` satisfy `noOverlap` inside `[0, 5]` and achieve total duration `5 = 5 - 0`. -/
theorem noOverlap_load_tight_witness_fin2 :
    let I₀ := TimeInterval.ofStartDuration 0 2 (by norm_num)
    let I₁ := TimeInterval.ofStartDuration 2 3 (by norm_num)
    let iv : Fin 2 → Option TimeInterval := fun i ↦ if i = 0 then some I₀ else some I₁
    noOverlap iv ∧
    (∀ i : Fin 2, ∀ I, iv i = some I → 0 ≤ I.start ∧ I.finish ≤ 5) ∧
    ∑ i : Fin 2, Option.elim (iv i) 0 TimeInterval.duration = 5 - 0 := by
  intro I₀ I₁ iv
  refine ⟨noOverlap_fin2_of_finish_le_start (by simp [I₀, I₁]), ?_, ?_⟩
  · intro i I hi
    fin_cases i <;> cases hi <;>
      simp only [I₀, I₁, TimeInterval.start_ofStartDuration,
        TimeInterval.finish_ofStartDuration] <;>
      norm_num
  · rw [Fin.sum_univ_two]; simp [iv, I₀, I₁]; norm_num

/-- Sharpness witness on `Fin 2` for `sum_duration_le_of_noOverlap`: two overlapping intervals
`[0, 3)` and `[2, 5)` lie inside `[0, 5]` with total duration `6 > 5 - 0`, violating `noOverlap`. -/
theorem noOverlap_load_violation_witness_fin2 :
    let I₀ := TimeInterval.ofStartDuration 0 3 (by norm_num)
    let I₁ := TimeInterval.ofStartDuration 2 3 (by norm_num)
    let iv : Fin 2 → Option TimeInterval := fun i ↦ if i = 0 then some I₀ else some I₁
    ¬ noOverlap iv ∧
    (∀ i : Fin 2, ∀ I, iv i = some I → 0 ≤ I.start ∧ I.finish ≤ 5) ∧
    5 - 0 < ∑ i : Fin 2, Option.elim (iv i) 0 TimeInterval.duration := by
  intro I₀ I₁ iv
  refine ⟨fun hno ↦ ?_, ?_, ?_⟩
  · have hm₀ : (2 : ℝ) ∈ I₀.toIco := by simp [I₀]; norm_num
    have hm₁ : (2 : ℝ) ∈ I₁.toIco := by simp [I₁]
    exact Set.disjoint_left.mp (hno 0 1 (by decide) I₀ I₁ rfl rfl) hm₀ hm₁
  · intro i I hi
    fin_cases i <;> cases hi <;>
      simp only [I₀, I₁, TimeInterval.start_ofStartDuration,
        TimeInterval.finish_ofStartDuration] <;>
      norm_num
  · rw [Fin.sum_univ_two]; simp [iv, I₀, I₁]; norm_num

/-- Non-vacuity witness on `Fin 3` for `IsCumulativeFeasible` and
`exists_worker_subsets_of_isCumulativeFeasible`: tasks `[0, 2)` (demand `2`), `[1, 3)` (demand
`1`), and `[2, 4)` (demand `2`) have total demand `5 > 3`, satisfy cumulative feasibility at
capacity `W = 3` (while failing at `W = 2`), and admit a valid 3-worker subset assignment reusing
workers across disjoint tasks `0` and `2`. -/
theorem cumulative_coloring_witness_fin3 :
    let I : Fin 3 → TimeInterval := fun i ↦
      if i = 0 then TimeInterval.ofStartDuration 0 2 (by norm_num)
      else if i = 1 then TimeInterval.ofStartDuration 1 2 (by norm_num)
      else TimeInterval.ofStartDuration 2 2 (by norm_num)
    let dem : Fin 3 → ℕ := fun i ↦ if i = 0 then 2 else if i = 1 then 1 else 2
    IsCumulativeFeasible (fun i ↦ some (I i)) (fun i ↦ (dem i : ℝ)) 3 ∧
    ¬ IsCumulativeFeasible (fun i ↦ some (I i)) (fun i ↦ (dem i : ℝ)) 2 ∧
    ∃ Q : Fin 3 → Finset (Fin 3),
      (∀ i : Fin 3, (Q i).card = dem i) ∧
      (∀ (w : Fin 3) (i j : Fin 3), i ≠ j → w ∈ Q i → w ∈ Q j →
        Disjoint (I i).toIco (I j).toIco) := by
  intro I dem
  have hdem : ∀ i : Fin 3, dem i ≤ 3 := fun i ↦ by fin_cases i <;> decide
  have hfeas : IsCumulativeFeasible (fun i ↦ some (I i)) (fun i ↦ (dem i : ℝ)) 3 := by
    intro t
    rw [Fin.sum_univ_three]
    dsimp only [I, dem]
    have h20 : (2 : Fin 3) ≠ 0 := by decide
    have h21 : (2 : Fin 3) ≠ 1 := by decide
    simp only [h20, h21, ↓reduceIte, Fin.isValue, pulse_some, TimeInterval.mem_toIco_iff,
      TimeInterval.start_ofStartDuration, TimeInterval.finish_ofStartDuration]
    push_cast
    split_ifs <;> linarith
  have hnfeas : ¬ IsCumulativeFeasible (fun i ↦ some (I i)) (fun i ↦ (dem i : ℝ)) 2 := fun hf ↦ by
    have h1 := hf 1; rw [Fin.sum_univ_three] at h1
    have hp0 : pulse (some (I 0)) (dem 0 : ℝ) 1 = 2 := by
      rw [pulse_some_of_mem _ (by simp [I])]; norm_num [dem]
    have hp1 : pulse (some (I 1)) (dem 1 : ℝ) 1 = 1 := by
      rw [pulse_some_of_mem _ (by simp [I])]; norm_num [dem]
    have hp2 : pulse (some (I 2)) (dem 2 : ℝ) 1 = 0 := pulse_some_of_notMem _ (by simp [I])
    linarith
  exact ⟨hfeas, hnfeas, exists_worker_subsets_of_isCumulativeFeasible hdem hfeas⟩

/-- Sharpness witness on `Fin 2` for `exists_worker_subsets_of_isCumulativeFeasible`: two
overlapping intervals `[0, 2)` and `[1, 3)` each with demand `2 ≤ 3` violate `IsCumulativeFeasible`
at capacity `W = 3` and admit no disjoint 3-worker subset assignment. -/
theorem cumulative_coloring_sharpness_witness_fin2 :
    let I : Fin 2 → TimeInterval := fun i ↦
      if i = 0 then TimeInterval.ofStartDuration 0 2 (by norm_num)
      else TimeInterval.ofStartDuration 1 2 (by norm_num)
    let dem : Fin 2 → ℕ := fun _ ↦ 2
    (∀ i : Fin 2, dem i ≤ 3) ∧
    ¬ IsCumulativeFeasible (fun i ↦ some (I i)) (fun i ↦ (dem i : ℝ)) 3 ∧
    ¬ ∃ Q : Fin 2 → Finset (Fin 3),
        (∀ i : Fin 2, (Q i).card = dem i) ∧
        (∀ (w : Fin 3) (i j : Fin 2), i ≠ j → w ∈ Q i → w ∈ Q j →
          Disjoint (I i).toIco (I j).toIco) := by
  intro I dem
  have hdem : ∀ i : Fin 2, dem i ≤ 3 := fun _ ↦ by decide
  have hnfeas : ¬ IsCumulativeFeasible (fun i ↦ some (I i)) (fun i ↦ (dem i : ℝ)) 3 := fun hf ↦ by
    have h1 := hf 1; rw [Fin.sum_univ_two] at h1
    have hp0 : pulse (some (I 0)) (dem 0 : ℝ) 1 = 2 := by
      rw [pulse_some_of_mem _ (by simp [I])]; norm_num [dem]
    have hp1 : pulse (some (I 1)) (dem 1 : ℝ) 1 = 2 := by
      rw [pulse_some_of_mem _ (by simp [I])]; norm_num [dem]
    linarith
  exact ⟨hdem, hnfeas, (exists_worker_subsets_iff_isCumulativeFeasible hdem).not.mpr hnfeas⟩

end Scheduling
