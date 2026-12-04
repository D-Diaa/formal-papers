module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Fintype.BigOperators

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-!
# Malleable Job Scheduling and Fractional Assignment LP Relaxations

This module develops reusable continuous-time malleable job scheduling infrastructure over `ℝ` in
`namespace Scheduling`. Each operation `o : Op` is assigned a nonempty subset of workers
`Q : Finset ω` of cardinality at most `wMax o` and executes non-preemptively in unison across all
workers in `Q` with duration `p o Q.card`. Under non-increasing processing times on `[1, wMax o]`
and monotone (non-decreasing) total work `w * p o w`, a fractional worker-assignment linear
program yields a valid lower bound on the makespan of every feasible malleable schedule, and its
optimal value admits an exact closed-form expression attained by uniform worker allocation.

## Main declarations

- **Processing-time properties and linear speedup**: `Scheduling.IsNonIncreasingOnCount`,
  `Scheduling.IsNonIncreasingProcTime`, `Scheduling.IsMonotoneWork`,
  `Scheduling.IsNonIncreasingSetProc`, `Scheduling.IsMonotoneSetWork`, subset-to-count bridge
  equivalences (`Scheduling.isNonIncreasingSetProc_card_iff`,
  `Scheduling.isNonIncreasingOnCount_iff_set_card_le`,
  `Scheduling.isMonotoneWork_on_card_iff_set_card_le`), and linear speedup profiles
  `Scheduling.linearSpeedup` and `Scheduling.linearSpeedupCount` with monotonicity theorems
  (`Scheduling.isNonIncreasingSetProc_linearSpeedup`,
  `Scheduling.isMonotoneSetWork_linearSpeedup`,
  `Scheduling.isNonIncreasingProcTime_linearSpeedupCount`,
  `Scheduling.isMonotoneWork_linearSpeedupCount`).
- **Malleable schedule carrier and fractional LP**: `Scheduling.MalleableSchedule`, per-worker
  interval-telescoping load bound `Scheduling.MalleableSchedule.sum_worker_load_le_cMax`,
  fractional LP feasibility predicate `Scheduling.IsMalleableLPFeasible`, feasible objective set
  `Scheduling.malleableLPObjSet`, and optimal LP value `Scheduling.malleableLPOpt`.
- **LP makespan lower bound and closed-form optimum**: induced fractional schedule assignment
  `Scheduling.MalleableSchedule.lpFraction`, feasibility theorem
  `Scheduling.MalleableSchedule.isMalleableLPFeasible_lpFraction`, general makespan lower bound
  `Scheduling.malleableLPOpt_le_cMax`, unconditional linear-speedup specialization
  `Scheduling.malleableLPOpt_linearSpeedupCount_le_cMax`, closed-form expression
  `Scheduling.malleableLPClosedForm`, uniform assignment `Scheduling.uniformMalleableAssignment`,
  and exact LP value identity `Scheduling.malleableLPOpt_eq_malleableLPClosedForm`.
- **Benchmark and hypothesis-sharpness witnesses**: tight positive multi-operation multi-worker
  witness `Scheduling.benchmarkMalleableSchedule` /
  `Scheduling.malleableLPOpt_benchmark_pos_and_tight`, worker-cap sharpness
  `Scheduling.sharpness_workers_card_le`, and monotone-work sharpness under superlinear speedup
  `Scheduling.sharpness_isMonotoneWork`.
-/

@[expose] public section

namespace Scheduling

/-! ### Malleable processing-time properties and linear speedup -/

/-- A processing-time profile `p : ℕ → ℝ` is non-increasing on positive worker counts up to `wMax`
if `p w₂ ≤ p w₁` whenever `1 ≤ w₁ ≤ w₂ ≤ wMax`. -/
def IsNonIncreasingOnCount (p : ℕ → ℝ) (wMax : ℕ) : Prop :=
  ∀ ⦃w₁ w₂ : ℕ⦄, 1 ≤ w₁ → w₁ ≤ w₂ → w₂ ≤ wMax → p w₂ ≤ p w₁

lemma isNonIncreasingOnCount_def (p : ℕ → ℝ) (wMax : ℕ) :
    IsNonIncreasingOnCount p wMax =
      (∀ ⦃w₁ w₂ : ℕ⦄, 1 ≤ w₁ → w₁ ≤ w₂ → w₂ ≤ wMax → p w₂ ≤ p w₁) := rfl

@[simp, grind =] lemma isNonIncreasingOnCount_iff {p : ℕ → ℝ} {wMax : ℕ} :
    IsNonIncreasingOnCount p wMax ↔
      ∀ ⦃w₁ w₂ : ℕ⦄, 1 ≤ w₁ → w₁ ≤ w₂ → w₂ ≤ wMax → p w₂ ≤ p w₁ := Iff.rfl

/-- Restricting the worker-count bound preserves `IsNonIncreasingOnCount`. -/
theorem IsNonIncreasingOnCount.mono_wMax {p : ℕ → ℝ} {wMax₁ wMax₂ : ℕ}
    (h : IsNonIncreasingOnCount p wMax₂) (hle : wMax₁ ≤ wMax₂) :
    IsNonIncreasingOnCount p wMax₁ :=
  fun _ _ hw₁ hw₁₂ hw₂ ↦ h hw₁ hw₁₂ (hw₂.trans hle)

/-- Under `IsNonIncreasingOnCount p wMax`, evaluating at `wMax` lower-bounds `p w` for every
`w ∈ [1, wMax]`. -/
theorem IsNonIncreasingOnCount.apply_wMax_le {p : ℕ → ℝ} {wMax w : ℕ}
    (h : IsNonIncreasingOnCount p wMax) (hw₁ : 1 ≤ w) (hw₂ : w ≤ wMax) :
    p wMax ≤ p w := h hw₁ hw₂ le_rfl

/-- A processing-time profile `p : ℕ → ℝ` is non-increasing on all positive worker counts if
`p w₂ ≤ p w₁` whenever `1 ≤ w₁ ≤ w₂`. -/
def IsNonIncreasingProcTime (p : ℕ → ℝ) : Prop :=
  ∀ ⦃w₁ w₂ : ℕ⦄, 1 ≤ w₁ → w₁ ≤ w₂ → p w₂ ≤ p w₁

lemma isNonIncreasingProcTime_def (p : ℕ → ℝ) :
    IsNonIncreasingProcTime p = (∀ ⦃w₁ w₂ : ℕ⦄, 1 ≤ w₁ → w₁ ≤ w₂ → p w₂ ≤ p w₁) := rfl

@[simp, grind =] lemma isNonIncreasingProcTime_iff {p : ℕ → ℝ} :
    IsNonIncreasingProcTime p ↔ ∀ ⦃w₁ w₂ : ℕ⦄, 1 ≤ w₁ → w₁ ≤ w₂ → p w₂ ≤ p w₁ := Iff.rfl

/-- A globally non-increasing processing-time profile is non-increasing up to any cap `wMax`. -/
theorem IsNonIncreasingProcTime.toOnCount {p : ℕ → ℝ} (h : IsNonIncreasingProcTime p)
    (wMax : ℕ) : IsNonIncreasingOnCount p wMax := fun _ _ hw₁ hw₁₂ _ ↦ h hw₁ hw₁₂

/-- Global non-increasing processing time is equivalent to `IsNonIncreasingOnCount` for every
upper cap `wMax`. -/
theorem isNonIncreasingProcTime_iff_forall_onCount {p : ℕ → ℝ} :
    IsNonIncreasingProcTime p ↔ ∀ wMax, IsNonIncreasingOnCount p wMax :=
  ⟨fun h wMax ↦ h.toOnCount wMax, fun h _ w₂ hw₁ hw₁₂ ↦ h w₂ hw₁ hw₁₂ le_rfl⟩

/-- A processing-time profile `p : ℕ → ℝ` has monotone (non-decreasing) total work on positive
worker counts if `(w₁ : ℝ) * p w₁ ≤ (w₂ : ℝ) * p w₂` whenever `1 ≤ w₁ ≤ w₂`. -/
def IsMonotoneWork (p : ℕ → ℝ) : Prop :=
  ∀ ⦃w₁ w₂ : ℕ⦄, 1 ≤ w₁ → w₁ ≤ w₂ → (w₁ : ℝ) * p w₁ ≤ (w₂ : ℝ) * p w₂

lemma isMonotoneWork_def (p : ℕ → ℝ) :
    IsMonotoneWork p =
      (∀ ⦃w₁ w₂ : ℕ⦄, 1 ≤ w₁ → w₁ ≤ w₂ → (w₁ : ℝ) * p w₁ ≤ (w₂ : ℝ) * p w₂) := rfl

@[simp, grind =] lemma isMonotoneWork_iff {p : ℕ → ℝ} :
    IsMonotoneWork p ↔
      ∀ ⦃w₁ w₂ : ℕ⦄, 1 ≤ w₁ → w₁ ≤ w₂ → (w₁ : ℝ) * p w₁ ≤ (w₂ : ℝ) * p w₂ := Iff.rfl

/-- Under monotone work, `p 1 ≤ (w : ℝ) * p w` holds for every positive worker count `1 ≤ w`. -/
theorem IsMonotoneWork.one_le_mul {p : ℕ → ℝ} (h : IsMonotoneWork p) {w : ℕ} (hw : 1 ≤ w) :
    p 1 ≤ (w : ℝ) * p w := by simpa using h le_rfl hw

/-- Monotone work implies the sublinear-speedup lower bound `p 1 / (w : ℝ) ≤ p w` for `1 ≤ w`. -/
theorem IsMonotoneWork.div_le {p : ℕ → ℝ} (h : IsMonotoneWork p) {w : ℕ} (hw : 1 ≤ w) :
    p 1 / (w : ℝ) ≤ p w := by
  have hw_pos : (0 : ℝ) < (w : ℝ) := by exact_mod_cast (show 0 < w by omega)
  rw [div_le_iff₀ hw_pos, mul_comm]; exact h.one_le_mul hw

/-- A subset-indexed processing-time function `f : Finset ω → ℝ` is non-increasing in the number
of allocated workers if `f Q₂ ≤ f Q₁` for all nonempty worker subsets `Q₁, Q₂` with
`Q₁.card ≤ Q₂.card`. -/
def IsNonIncreasingSetProc {ω : Type*} (f : Finset ω → ℝ) : Prop :=
  ∀ ⦃Q₁ Q₂ : Finset ω⦄, Q₁.Nonempty → Q₂.Nonempty → Q₁.card ≤ Q₂.card → f Q₂ ≤ f Q₁

lemma isNonIncreasingSetProc_def {ω : Type*} (f : Finset ω → ℝ) :
    IsNonIncreasingSetProc f =
      (∀ ⦃Q₁ Q₂ : Finset ω⦄, Q₁.Nonempty → Q₂.Nonempty → Q₁.card ≤ Q₂.card → f Q₂ ≤ f Q₁) := rfl

@[simp, grind =] lemma isNonIncreasingSetProc_iff {ω : Type*} {f : Finset ω → ℝ} :
    IsNonIncreasingSetProc f ↔
      ∀ ⦃Q₁ Q₂ : Finset ω⦄, Q₁.Nonempty → Q₂.Nonempty → Q₁.card ≤ Q₂.card → f Q₂ ≤ f Q₁ :=
  Iff.rfl

/-- A subset-indexed processing-time function `f : Finset ω → ℝ` has monotone (non-decreasing)
total work if `(Q₁.card : ℝ) * f Q₁ ≤ (Q₂.card : ℝ) * f Q₂` for all nonempty worker subsets
`Q₁, Q₂` with `Q₁.card ≤ Q₂.card`. -/
def IsMonotoneSetWork {ω : Type*} (f : Finset ω → ℝ) : Prop :=
  ∀ ⦃Q₁ Q₂ : Finset ω⦄,
    Q₁.Nonempty → Q₂.Nonempty → Q₁.card ≤ Q₂.card →
      (Q₁.card : ℝ) * f Q₁ ≤ (Q₂.card : ℝ) * f Q₂

lemma isMonotoneSetWork_def {ω : Type*} (f : Finset ω → ℝ) :
    IsMonotoneSetWork f =
      (∀ ⦃Q₁ Q₂ : Finset ω⦄,
        Q₁.Nonempty → Q₂.Nonempty → Q₁.card ≤ Q₂.card →
          (Q₁.card : ℝ) * f Q₁ ≤ (Q₂.card : ℝ) * f Q₂) := rfl

@[simp, grind =] lemma isMonotoneSetWork_iff {ω : Type*} {f : Finset ω → ℝ} :
    IsMonotoneSetWork f ↔
      ∀ ⦃Q₁ Q₂ : Finset ω⦄,
        Q₁.Nonempty → Q₂.Nonempty → Q₁.card ≤ Q₂.card →
          (Q₁.card : ℝ) * f Q₁ ≤ (Q₂.card : ℝ) * f Q₂ := Iff.rfl

/-- Any count-indexed profile satisfying `IsNonIncreasingProcTime` induces a subset-indexed
processing-time function `Q ↦ p Q.card` satisfying `IsNonIncreasingSetProc`. -/
theorem IsNonIncreasingProcTime.isNonIncreasingSetProc {ω : Type*} {p : ℕ → ℝ}
    (h : IsNonIncreasingProcTime p) :
    IsNonIncreasingSetProc (fun Q : Finset ω ↦ p Q.card) :=
  fun _ _ hQ₁ _ hle ↦ h (Finset.one_le_card.mpr hQ₁) hle

/-- Any count-indexed profile satisfying `IsMonotoneWork` induces a subset-indexed processing-time
function `Q ↦ p Q.card` satisfying `IsMonotoneSetWork`. -/
theorem IsMonotoneWork.isMonotoneSetWork {ω : Type*} {p : ℕ → ℝ} (h : IsMonotoneWork p) :
    IsMonotoneSetWork (fun Q : Finset ω ↦ p Q.card) :=
  fun _ _ hQ₁ _ hle ↦ h (Finset.one_le_card.mpr hQ₁) hle

section FiniteWorkerSetBridge

variable {ω : Type*} [Fintype ω]

private lemma exists_nonempty_finsets_of_le_card {w₁ w₂ : ℕ}
    (hw₁ : 1 ≤ w₁) (hw₁₂ : w₁ ≤ w₂) (hw₂ : w₂ ≤ Fintype.card ω) :
    ∃ Q₁ Q₂ : Finset ω, Q₁.Nonempty ∧ Q₂.Nonempty ∧ Q₁.card = w₁ ∧ Q₂.card = w₂ := by
  have hu₁ : w₁ ≤ (Finset.univ : Finset ω).card := by
    rw [Finset.card_univ]; exact hw₁₂.trans hw₂
  have hu₂ : w₂ ≤ (Finset.univ : Finset ω).card := by
    rw [Finset.card_univ]; exact hw₂
  obtain ⟨Q₁, -, hQ₁⟩ := Finset.exists_subset_card_eq hu₁
  obtain ⟨Q₂, -, hQ₂⟩ := Finset.exists_subset_card_eq hu₂
  exact ⟨Q₁, Q₂, Finset.one_le_card.mp (hQ₁ ▸ hw₁),
    Finset.one_le_card.mp (hQ₂ ▸ hw₁.trans hw₁₂), hQ₁, hQ₂⟩

/-- When `Fintype.card ω ≤ wMax`, `IsNonIncreasingOnCount p wMax` implies `IsNonIncreasingSetProc`
for `Q ↦ p Q.card`. -/
theorem IsNonIncreasingOnCount.isNonIncreasingSetProc_of_card_le {p : ℕ → ℝ} {wMax : ℕ}
    (hw : Fintype.card ω ≤ wMax) (h : IsNonIncreasingOnCount p wMax) :
    IsNonIncreasingSetProc (fun Q : Finset ω ↦ p Q.card) :=
  fun _ Q₂ hQ₁ _ hle ↦ h (Finset.one_le_card.mpr hQ₁) hle ((Finset.card_le_univ Q₂).trans hw)

/-- When `wMax ≤ Fintype.card ω`, `IsNonIncreasingSetProc` for `Q ↦ p Q.card` implies
`IsNonIncreasingOnCount p wMax`. -/
theorem IsNonIncreasingSetProc.isNonIncreasingOnCount_of_le_card {p : ℕ → ℝ} {wMax : ℕ}
    (h : IsNonIncreasingSetProc (fun Q : Finset ω ↦ p Q.card)) (hw : wMax ≤ Fintype.card ω) :
    IsNonIncreasingOnCount p wMax := by
  intro w₁ w₂ hw₁ hw₁₂ hw₂
  obtain ⟨Q₁, Q₂, hne₁, hne₂, hQ₁, hQ₂⟩ :=
    exists_nonempty_finsets_of_le_card (ω := ω) hw₁ hw₁₂ (hw₂.trans hw)
  simpa only [hQ₁, hQ₂] using h hne₁ hne₂ (by omega)

/-- On a finite worker pool `ω`, `IsNonIncreasingSetProc` for `Q ↦ p Q.card` is equivalent to
`IsNonIncreasingOnCount p (Fintype.card ω)`. -/
theorem isNonIncreasingSetProc_card_iff {p : ℕ → ℝ} :
    IsNonIncreasingSetProc (fun Q : Finset ω ↦ p Q.card) ↔
      IsNonIncreasingOnCount p (Fintype.card ω) :=
  ⟨fun h ↦ h.isNonIncreasingOnCount_of_le_card le_rfl,
    fun h ↦ h.isNonIncreasingSetProc_of_card_le le_rfl⟩

/-- Exact subset-to-count equivalence for bounded worker allocations: whenever
`wMax ≤ Fintype.card ω`, `IsNonIncreasingOnCount p wMax` holds if and only if `Q ↦ p Q.card` is
non-increasing across all nonempty subsets `Q₁, Q₂ : Finset ω` of cardinality at most `wMax`. -/
theorem isNonIncreasingOnCount_iff_set_card_le {p : ℕ → ℝ} {wMax : ℕ}
    (hw : wMax ≤ Fintype.card ω) :
    IsNonIncreasingOnCount p wMax ↔
      ∀ ⦃Q₁ Q₂ : Finset ω⦄,
        Q₁.Nonempty → Q₂.Nonempty → Q₁.card ≤ Q₂.card → Q₂.card ≤ wMax →
          p Q₂.card ≤ p Q₁.card := by
  refine ⟨fun h _ _ hQ₁ _ hle hQ₂ ↦ h (Finset.one_le_card.mpr hQ₁) hle hQ₂, ?_⟩
  intro h w₁ w₂ hw₁ hw₁₂ hw₂
  obtain ⟨Q₁, Q₂, hne₁, hne₂, hQ₁, hQ₂⟩ :=
    exists_nonempty_finsets_of_le_card (ω := ω) hw₁ hw₁₂ (hw₂.trans hw)
  simpa only [hQ₁, hQ₂] using h hne₁ hne₂ (by omega) (hQ₂ ▸ hw₂)

/-- Exact subset-to-count equivalence for monotone work on bounded worker counts: whenever
`wMax ≤ Fintype.card ω`, `(w₁ : ℝ) * p w₁ ≤ (w₂ : ℝ) * p w₂` holds for `1 ≤ w₁ ≤ w₂ ≤ wMax` if
and only if `Q ↦ p Q.card` has non-decreasing work on nonempty subsets of size at most `wMax`. -/
theorem isMonotoneWork_on_card_iff_set_card_le {p : ℕ → ℝ} {wMax : ℕ}
    (hw : wMax ≤ Fintype.card ω) :
    (∀ ⦃w₁ w₂ : ℕ⦄, 1 ≤ w₁ → w₁ ≤ w₂ → w₂ ≤ wMax → (w₁ : ℝ) * p w₁ ≤ (w₂ : ℝ) * p w₂) ↔
      ∀ ⦃Q₁ Q₂ : Finset ω⦄,
        Q₁.Nonempty → Q₂.Nonempty → Q₁.card ≤ Q₂.card → Q₂.card ≤ wMax →
          (Q₁.card : ℝ) * p Q₁.card ≤ (Q₂.card : ℝ) * p Q₂.card := by
  refine ⟨fun h _ _ hQ₁ _ hle hQ₂ ↦ h (Finset.one_le_card.mpr hQ₁) hle hQ₂, ?_⟩
  intro h w₁ w₂ hw₁ hw₁₂ hw₂
  obtain ⟨Q₁, Q₂, hne₁, hne₂, hQ₁, hQ₂⟩ :=
    exists_nonempty_finsets_of_le_card (ω := ω) hw₁ hw₁₂ (hw₂.trans hw)
  simpa only [hQ₁, hQ₂] using h hne₁ hne₂ (by omega) (hQ₂ ▸ hw₂)

/-- On a finite worker pool `ω`, `IsMonotoneSetWork` for `Q ↦ p Q.card` implies monotone work for
all positive worker counts up to `Fintype.card ω`. -/
theorem IsMonotoneSetWork.mul_le_of_le_card {p : ℕ → ℝ}
    (h : IsMonotoneSetWork (fun Q : Finset ω ↦ p Q.card)) ⦃w₁ w₂ : ℕ⦄
    (hw₁ : 1 ≤ w₁) (hw₁₂ : w₁ ≤ w₂) (hw₂ : w₂ ≤ Fintype.card ω) :
    (w₁ : ℝ) * p w₁ ≤ (w₂ : ℝ) * p w₂ :=
  (isMonotoneWork_on_card_iff_set_card_le le_rfl).mpr
    (fun _ _ hQ₁ hQ₂ hle _ ↦ h hQ₁ hQ₂ hle) hw₁ hw₁₂ hw₂

end FiniteWorkerSetBridge

/-- Linear-speedup processing-time function `Q ↦ p₁ / |Q|` on worker subsets `Q : Finset ω`. -/
noncomputable def linearSpeedup (p₁ : ℝ) {ω : Type*} (Q : Finset ω) : ℝ := p₁ / (Q.card : ℝ)

lemma linearSpeedup_def (p₁ : ℝ) {ω : Type*} (Q : Finset ω) :
    linearSpeedup p₁ Q = p₁ / (Q.card : ℝ) := rfl

@[simp, grind =] lemma linearSpeedup_apply (p₁ : ℝ) {ω : Type*} (Q : Finset ω) :
    linearSpeedup p₁ Q = p₁ / (Q.card : ℝ) := rfl

/-- Count-indexed linear-speedup processing-time profile `w ↦ p₁ / w`. -/
noncomputable def linearSpeedupCount (p₁ : ℝ) (w : ℕ) : ℝ := p₁ / (w : ℝ)

lemma linearSpeedupCount_def (p₁ : ℝ) (w : ℕ) : linearSpeedupCount p₁ w = p₁ / (w : ℝ) := rfl

@[simp, grind =] lemma linearSpeedupCount_apply (p₁ : ℝ) (w : ℕ) :
    linearSpeedupCount p₁ w = p₁ / (w : ℝ) := rfl

/-- Subset-indexed `linearSpeedup` factors through `linearSpeedupCount` via subset cardinality. -/
theorem linearSpeedup_eq_linearSpeedupCount (p₁ : ℝ) {ω : Type*} (Q : Finset ω) :
    linearSpeedup p₁ Q = linearSpeedupCount p₁ Q.card := rfl

/-- At a single worker (`w = 1`), `linearSpeedupCount p₁ 1` equals the nominal duration `p₁`. -/
theorem linearSpeedupCount_one (p₁ : ℝ) : linearSpeedupCount p₁ 1 = p₁ := by simp

/-- For nonnegative nominal duration `0 ≤ p₁`, `linearSpeedupCount p₁ w` is nonnegative. -/
theorem linearSpeedupCount_nonneg {p₁ : ℝ} (hp₁ : 0 ≤ p₁) (w : ℕ) :
    0 ≤ linearSpeedupCount p₁ w := div_nonneg hp₁ (Nat.cast_nonneg w)

/-- Total work `|Q| * (p₁ / |Q|)` of `linearSpeedup p₁` on any nonempty worker subset `Q` equals
the nominal single-worker processing time `p₁`. -/
theorem card_mul_linearSpeedup_eq {ω : Type*} (p₁ : ℝ) {Q : Finset ω} (hQ : Q.Nonempty) :
    (Q.card : ℝ) * linearSpeedup p₁ Q = p₁ :=
  mul_div_cancel₀ p₁ (Nat.cast_ne_zero.mpr hQ.card_ne_zero)

/-- Total work `w * (p₁ / w)` of `linearSpeedupCount p₁` at any positive worker count `1 ≤ w`
equals `p₁`. -/
theorem mul_linearSpeedupCount_eq (p₁ : ℝ) {w : ℕ} (hw : 1 ≤ w) :
    (w : ℝ) * linearSpeedupCount p₁ w = p₁ :=
  mul_div_cancel₀ p₁ (Nat.cast_ne_zero.mpr (by omega))

/-- For `0 ≤ p₁`, `linearSpeedup p₁` is non-increasing in the allocated worker-subset size. -/
theorem isNonIncreasingSetProc_linearSpeedup {ω : Type*} {p₁ : ℝ} (hp₁ : 0 ≤ p₁) :
    IsNonIncreasingSetProc (linearSpeedup p₁ (ω := ω)) :=
  fun _ _ hQ₁ _ hle ↦
    div_le_div_of_nonneg_left hp₁ (Nat.cast_pos.mpr hQ₁.card_pos) (Nat.cast_le.mpr hle)

/-- For every `p₁ : ℝ`, `linearSpeedup p₁` has constant (hence monotone) total work across all
nonempty worker subsets. -/
theorem isMonotoneSetWork_linearSpeedup {ω : Type*} (p₁ : ℝ) :
    IsMonotoneSetWork (linearSpeedup p₁ (ω := ω)) := by
  intro Q₁ Q₂ hQ₁ hQ₂ _
  rw [card_mul_linearSpeedup_eq p₁ hQ₁, card_mul_linearSpeedup_eq p₁ hQ₂]

/-- For `0 ≤ p₁`, `linearSpeedupCount p₁` is non-increasing on all positive worker counts. -/
theorem isNonIncreasingProcTime_linearSpeedupCount {p₁ : ℝ} (hp₁ : 0 ≤ p₁) :
    IsNonIncreasingProcTime (linearSpeedupCount p₁) := by
  intro w₁ w₂ hw₁ hle
  have hpos : (0 : ℝ) < (w₁ : ℝ) := by exact_mod_cast (show 0 < w₁ by omega)
  exact div_le_div_of_nonneg_left hp₁ hpos (Nat.cast_le.mpr hle)

/-- For `0 ≤ p₁`, `linearSpeedupCount p₁` is non-increasing up to any worker cap `wMax`. -/
theorem isNonIncreasingOnCount_linearSpeedupCount {p₁ : ℝ} (hp₁ : 0 ≤ p₁) (wMax : ℕ) :
    IsNonIncreasingOnCount (linearSpeedupCount p₁) wMax :=
  (isNonIncreasingProcTime_linearSpeedupCount hp₁).toOnCount wMax

/-- For every `p₁ : ℝ`, `linearSpeedupCount p₁` has constant (hence monotone) total work on all
positive worker counts. -/
theorem isMonotoneWork_linearSpeedupCount (p₁ : ℝ) :
    IsMonotoneWork (linearSpeedupCount p₁) := by
  intro w₁ w₂ hw₁ hle
  rw [mul_linearSpeedupCount_eq p₁ hw₁, mul_linearSpeedupCount_eq p₁ (hw₁.trans hle)]

/-! ### Malleable schedule carrier, worker load bound, and fractional LP -/

/-- A continuous-time non-preemptive malleable schedule for operations `Op` on workers `ω` with
processing-time profiles `p : Op → ℕ → ℝ` and per-operation worker caps `wMax : Op → ℕ`. Each
operation `o` executes simultaneously across the nonempty worker subset `workers o` on the
half-open interval `[start o, start o + p o (workers o).card)` within horizon `[0, cMax]`, and
distinct operations sharing a worker have disjoint execution intervals. -/
@[ext]
structure MalleableSchedule (Op ω : Type*) [DecidableEq ω]
    (p : Op → ℕ → ℝ) (wMax : Op → ℕ) where
  /-- Start time of each operation. -/
  start : Op → ℝ
  /-- Nonempty subset of workers assigned in unison to each operation. -/
  workers : Op → Finset ω
  /-- Schedule makespan upper bound. -/
  cMax : ℝ
  /-- Every operation starts at a nonnegative time. -/
  start_nonneg : ∀ o, 0 ≤ start o
  /-- The makespan is nonnegative. -/
  cMax_nonneg : 0 ≤ cMax
  /-- Every operation is allocated at least one worker. -/
  workers_nonempty : ∀ o, (workers o).Nonempty
  /-- Allocated worker count never exceeds the operation limit `wMax o`. -/
  workers_card_le : ∀ o, (workers o).card ≤ wMax o
  /-- Processing time at the allocated worker count is nonnegative. -/
  proc_nonneg : ∀ o, 0 ≤ p o (workers o).card
  /-- Every operation completes by `cMax`. -/
  finish_le_cMax : ∀ o, start o + p o (workers o).card ≤ cMax
  /-- Distinct operations sharing a worker have disjoint half-open execution intervals. -/
  worker_disjoint : ∀ (w : ω) (o₁ o₂ : Op), o₁ ≠ o₂ →
    w ∈ workers o₁ → w ∈ workers o₂ →
    Disjoint (Set.Ico (start o₁) (start o₁ + p o₁ (workers o₁).card))
      (Set.Ico (start o₂) (start o₂ + p o₂ (workers o₂).card))

section MalleableScheduleAPI

variable {Op ω : Type*} [DecidableEq ω] {p : Op → ℕ → ℝ} {wMax : Op → ℕ}

/-- Every operation in a malleable schedule occupies at least one worker. -/
theorem MalleableSchedule.one_le_workers_card (S : MalleableSchedule Op ω p wMax) (o : Op) :
    1 ≤ (S.workers o).card :=
  Finset.one_le_card.mpr (S.workers_nonempty o)

/-- Feasibility of a malleable schedule implies `1 ≤ wMax o` for every operation `o`. -/
theorem MalleableSchedule.one_le_wMax (S : MalleableSchedule Op ω p wMax) (o : Op) :
    1 ≤ wMax o :=
  (S.one_le_workers_card o).trans (S.workers_card_le o)

/-- Each operation's realized processing duration is bounded above by `S.cMax`. -/
theorem MalleableSchedule.proc_le_cMax (S : MalleableSchedule Op ω p wMax) (o : Op) :
    p o (S.workers o).card ≤ S.cMax := by
  linarith [S.start_nonneg o, S.finish_le_cMax o]

/-- Under `IsNonIncreasingOnCount`, the minimum-split processing time `p o (wMax o)` is bounded
above by `S.cMax` for every operation `o`. -/
theorem MalleableSchedule.proc_wMax_le_cMax (S : MalleableSchedule Op ω p wMax)
    (hni : ∀ o, IsNonIncreasingOnCount (p o) (wMax o)) (o : Op) :
    p o (wMax o) ≤ S.cMax :=
  ((hni o).apply_wMax_le (S.one_le_workers_card o) (S.workers_card_le o)).trans (S.proc_le_cMax o)

private lemma le_or_le_of_disjoint_Ico {a₁ d₁ a₂ d₂ : ℝ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (hdisj : Disjoint (Set.Ico a₁ (a₁ + d₁)) (Set.Ico a₂ (a₂ + d₂))) :
    a₁ + d₁ ≤ a₂ ∨ a₂ + d₂ ≤ a₁ := by
  by_contra h
  push Not at h
  rcases h with ⟨h₁, h₂⟩
  exact Set.disjoint_left.mp hdisj
    ⟨le_max_left a₁ a₂, max_lt (by linarith) h₁⟩
    ⟨le_max_right a₁ a₂, max_lt h₂ (by linarith)⟩

private lemma list_sum_le_of_chain {α : Type*} (s d : α → ℝ) (C : ℝ) :
    ∀ (L : List α) (t : ℝ),
      t ≤ C →
      (∀ x ∈ L, t ≤ s x) →
      (∀ x ∈ L, s x + d x ≤ C) →
      L.Pairwise (fun x y ↦ s x + d x ≤ s y) →
      t + (L.map d).sum ≤ C
  | [], _, htC, _, _, _ => by simpa using htC
  | x :: xs, t, _, hts, hfin, hpair => by
    rw [List.pairwise_cons] at hpair
    have hrec := list_sum_le_of_chain s d C xs (s x + d x)
      (hfin x List.mem_cons_self)
      (fun y hy ↦ hpair.1 y hy)
      (fun y hy ↦ hfin y (List.mem_cons_of_mem x hy))
      hpair.2
    simp only [List.map_cons, List.sum_cons]
    linarith [hts x List.mem_cons_self]

/-- Worker load bound: for any finite operation set `Op` and any worker `w : ω`, the sum of
processing durations of all operations assigned to `w` in `S` is at most `S.cMax`. -/
theorem MalleableSchedule.sum_worker_load_le_cMax [Fintype Op]
    (S : MalleableSchedule Op ω p wMax) (w : ω) :
    ∑ o ∈ Finset.univ.filter (fun o ↦ w ∈ S.workers o), p o (S.workers o).card ≤ S.cMax := by
  classical
  let d : Op → ℝ := fun o ↦ p o (S.workers o).card
  let A : Finset Op := Finset.univ.filter (fun o ↦ w ∈ S.workers o)
  let B : Finset Op := A.filter (fun o ↦ 0 < d o)
  have hAB : ∑ o ∈ A, d o = ∑ o ∈ B, d o := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ A) fun o hoA hoB ↦ ?_
    have hle : d o ≤ 0 := not_lt.mp fun hpos ↦ hoB (Finset.mem_filter.mpr ⟨hoA, hpos⟩)
    exact le_antisymm hle (S.proc_nonneg o)
  let leKey : Op → Op → Bool := fun o₁ o₂ ↦ decide (S.start o₁ ≤ S.start o₂)
  let L : List Op := B.toList.mergeSort leKey
  have hperm : L.Perm B.toList := List.mergeSort_perm B.toList leKey
  have hnodup : L.Nodup := hperm.nodup_iff.mpr B.nodup_toList
  have hmemB : ∀ o ∈ L, o ∈ B := fun o ho ↦ Finset.mem_toList.mp (hperm.subset ho)
  have hsumL : ∑ o ∈ B, d o = (L.map d).sum := by
    rw [← B.sum_map_toList d, ← (hperm.map d).sum_eq]
  have hsorted : L.Pairwise (fun o₁ o₂ ↦ S.start o₁ ≤ S.start o₂) := by
    have hp := List.pairwise_mergeSort (le := leKey)
      (fun a b c hab hbc ↦ by
        simp only [leKey, decide_eq_true_eq] at hab hbc ⊢
        exact hab.trans hbc)
      (fun a b ↦ by
        simp only [leKey, Bool.or_eq_true, decide_eq_true_eq]
        exact le_total (S.start a) (S.start b))
      B.toList
    exact hp.imp fun h ↦ by simpa [leKey] using h
  have hchain : L.Pairwise (fun o₁ o₂ ↦ S.start o₁ + d o₁ ≤ S.start o₂) := by
    rw [List.pairwise_iff_getElem] at hsorted ⊢
    intro i j hi hj hij
    have hne : L[i] ≠ L[j] := fun heq ↦ Nat.ne_of_lt hij (hnodup.getElem_inj_iff.mp heq)
    have hle : S.start L[i] ≤ S.start L[j] := hsorted i j hi hj hij
    have hiB := Finset.mem_filter.mp (hmemB L[i] (List.getElem_mem hi))
    have hjB := Finset.mem_filter.mp (hmemB L[j] (List.getElem_mem hj))
    have hiw : w ∈ S.workers L[i] := (Finset.mem_filter.mp hiB.1).2
    have hjw : w ∈ S.workers L[j] := (Finset.mem_filter.mp hjB.1).2
    rcases le_or_le_of_disjoint_Ico hiB.2 hjB.2 (S.worker_disjoint w L[i] L[j] hne hiw hjw) with
      h1 | h2
    · exact h1
    · linarith [hjB.2]
  have hbound := list_sum_le_of_chain S.start d S.cMax L 0 S.cMax_nonneg
    (fun o _ ↦ S.start_nonneg o) (fun o _ ↦ S.finish_le_cMax o) hchain
  change ∑ o ∈ A, d o ≤ S.cMax
  rw [hAB, hsumL]
  linarith

end MalleableScheduleAPI

section MalleableLP

variable {Op ω : Type*} [Fintype Op] [Fintype ω]

/-- Fractional assignment LP feasibility for malleable job scheduling with processing-time
profiles `p : Op → ℕ → ℝ` and per-operation worker caps `wMax : Op → ℕ`. -/
def IsMalleableLPFeasible (p : Op → ℕ → ℝ) (wMax : Op → ℕ)
    (x : Op → ω → ℝ) (cMax : ℝ) : Prop :=
  (∀ o, 1 ≤ ∑ w : ω, x o w) ∧
  (∀ w, ∑ o : Op, p o 1 * x o w ≤ cMax) ∧
  (∀ o, p o (wMax o) ≤ cMax) ∧
  (∀ o w, 0 ≤ x o w) ∧
  0 ≤ cMax

lemma isMalleableLPFeasible_def (p : Op → ℕ → ℝ) (wMax : Op → ℕ)
    (x : Op → ω → ℝ) (cMax : ℝ) :
    IsMalleableLPFeasible p wMax x cMax =
      ((∀ o, 1 ≤ ∑ w : ω, x o w) ∧
       (∀ w, ∑ o : Op, p o 1 * x o w ≤ cMax) ∧
       (∀ o, p o (wMax o) ≤ cMax) ∧
       (∀ o w, 0 ≤ x o w) ∧
       0 ≤ cMax) := rfl

@[simp, grind =]
lemma isMalleableLPFeasible_iff {p : Op → ℕ → ℝ} {wMax : Op → ℕ}
    {x : Op → ω → ℝ} {cMax : ℝ} :
    IsMalleableLPFeasible p wMax x cMax ↔
      (∀ o, 1 ≤ ∑ w : ω, x o w) ∧
      (∀ w, ∑ o : Op, p o 1 * x o w ≤ cMax) ∧
      (∀ o, p o (wMax o) ≤ cMax) ∧
      (∀ o w, 0 ≤ x o w) ∧
      0 ≤ cMax := Iff.rfl

/-- Increasing the makespan ceiling preserves `IsMalleableLPFeasible`. -/
theorem IsMalleableLPFeasible.mono_cMax {p : Op → ℕ → ℝ} {wMax : Op → ℕ}
    {x : Op → ω → ℝ} {c₁ c₂ : ℝ} (h : IsMalleableLPFeasible p wMax x c₁) (hle : c₁ ≤ c₂) :
    IsMalleableLPFeasible p wMax x c₂ :=
  ⟨h.1, fun w ↦ (h.2.1 w).trans hle, fun o ↦ (h.2.2.1 o).trans hle, h.2.2.2.1,
    h.2.2.2.2.trans hle⟩

/-- Set of feasible objective values `cMax` of the malleable scheduling LP relaxation. -/
def malleableLPObjSet (p : Op → ℕ → ℝ) (wMax : Op → ℕ) : Set ℝ :=
  {c : ℝ | ∃ x : Op → ω → ℝ, IsMalleableLPFeasible p wMax x c}

lemma malleableLPObjSet_def (p : Op → ℕ → ℝ) (wMax : Op → ℕ) :
    malleableLPObjSet (ω := ω) p wMax =
      {c : ℝ | ∃ x : Op → ω → ℝ, IsMalleableLPFeasible p wMax x c} := rfl

@[simp, grind =]
lemma mem_malleableLPObjSet_iff {p : Op → ℕ → ℝ} {wMax : Op → ℕ} {c : ℝ} :
    c ∈ malleableLPObjSet (ω := ω) p wMax ↔
      ∃ x : Op → ω → ℝ, IsMalleableLPFeasible p wMax x c := Iff.rfl

/-- Optimal objective value `sInf (malleableLPObjSet p wMax)` of the malleable scheduling LP
relaxation. -/
noncomputable def malleableLPOpt (p : Op → ℕ → ℝ) (wMax : Op → ℕ) : ℝ :=
  sInf (malleableLPObjSet (ω := ω) p wMax)

lemma malleableLPOpt_def (p : Op → ℕ → ℝ) (wMax : Op → ℕ) :
    malleableLPOpt (ω := ω) p wMax = sInf (malleableLPObjSet (ω := ω) p wMax) := rfl

/-- The malleable LP objective set is bounded below by `0`. -/
theorem bddBelow_malleableLPObjSet (p : Op → ℕ → ℝ) (wMax : Op → ℕ) :
    BddBelow (malleableLPObjSet (ω := ω) p wMax) :=
  ⟨0, fun _ ⟨_, hx⟩ ↦ hx.2.2.2.2⟩

/-- The optimal objective value `malleableLPOpt p wMax` is always nonnegative. -/
theorem malleableLPOpt_nonneg (p : Op → ℕ → ℝ) (wMax : Op → ℕ) :
    0 ≤ malleableLPOpt (ω := ω) p wMax :=
  Real.sInf_nonneg fun _ ⟨_, hx⟩ ↦ hx.2.2.2.2

/-- Every LP-feasible pair `(x, c)` upper-bounds `malleableLPOpt p wMax`. -/
theorem malleableLPOpt_le_of_isMalleableLPFeasible {p : Op → ℕ → ℝ} {wMax : Op → ℕ}
    {x : Op → ω → ℝ} {c : ℝ} (h : IsMalleableLPFeasible p wMax x c) :
    malleableLPOpt (ω := ω) p wMax ≤ c :=
  csInf_le (bddBelow_malleableLPObjSet p wMax) ⟨x, h⟩

end MalleableLP

/-! ### Main LP makespan lower bound and closed-form characterization -/

section LPBound

variable {Op ω : Type*} [DecidableEq ω] {p : Op → ℕ → ℝ} {wMax : Op → ℕ}

/-- Canonical fractional worker assignment `x̄ o w = 1 / |S.workers o|` if `w ∈ S.workers o` and
`0` otherwise, induced by a feasible malleable schedule `S`. -/
noncomputable def MalleableSchedule.lpFraction
    (S : MalleableSchedule Op ω p wMax) (o : Op) (w : ω) : ℝ :=
  if w ∈ S.workers o then 1 / ((S.workers o).card : ℝ) else 0

lemma MalleableSchedule.lpFraction_def
    (S : MalleableSchedule Op ω p wMax) (o : Op) (w : ω) :
    S.lpFraction o w = if w ∈ S.workers o then 1 / ((S.workers o).card : ℝ) else 0 := rfl

@[simp, grind =] lemma MalleableSchedule.lpFraction_apply
    (S : MalleableSchedule Op ω p wMax) (o : Op) (w : ω) :
    S.lpFraction o w = if w ∈ S.workers o then 1 / ((S.workers o).card : ℝ) else 0 := rfl

/-- On an assigned worker `w ∈ S.workers o`, `S.lpFraction o w` equals `1 / |S.workers o|`. -/
theorem MalleableSchedule.lpFraction_of_mem {S : MalleableSchedule Op ω p wMax} {o : Op} {w : ω}
    (hw : w ∈ S.workers o) :
    S.lpFraction o w = 1 / ((S.workers o).card : ℝ) := by simp [hw]

/-- On an unassigned worker `w ∉ S.workers o`, `S.lpFraction o w` vanishes. -/
theorem MalleableSchedule.lpFraction_of_notMem {S : MalleableSchedule Op ω p wMax} {o : Op} {w : ω}
    (hw : w ∉ S.workers o) :
    S.lpFraction o w = 0 := by simp [hw]

/-- Every entry of `S.lpFraction` is nonnegative. -/
theorem MalleableSchedule.lpFraction_nonneg (S : MalleableSchedule Op ω p wMax) (o : Op) (w : ω) :
    0 ≤ S.lpFraction o w := by
  rw [lpFraction_apply]; split_ifs
  · positivity
  · exact le_rfl

/-- For every operation `o`, the fractional shares `S.lpFraction o w` sum to `1` across `ω`. -/
theorem MalleableSchedule.sum_lpFraction [Fintype ω] (S : MalleableSchedule Op ω p wMax) (o : Op) :
    ∑ w : ω, S.lpFraction o w = 1 := by
  simp only [lpFraction_apply]
  rw [← Finset.sum_filter]
  have hfilt : Finset.univ.filter (fun w : ω ↦ w ∈ S.workers o) = S.workers o := by
    ext w; simp
  rw [hfilt, Finset.sum_const, nsmul_eq_mul]
  have hne : ((S.workers o).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (S.workers_nonempty o).card_ne_zero
  exact mul_one_div_cancel hne

/-- If each operation's processing time is non-increasing up to `wMax o` and has monotone work,
then `(S.lpFraction, S.cMax)` is feasible for the malleable scheduling LP relaxation. -/
theorem MalleableSchedule.isMalleableLPFeasible_lpFraction [Fintype Op] [Fintype ω]
    (hni : ∀ o, IsNonIncreasingOnCount (p o) (wMax o))
    (hmw : ∀ o, IsMonotoneWork (p o))
    (S : MalleableSchedule Op ω p wMax) :
    IsMalleableLPFeasible p wMax S.lpFraction S.cMax := by
  refine ⟨fun o ↦ (S.sum_lpFraction o).ge, ?_, S.proc_wMax_le_cMax hni, S.lpFraction_nonneg,
    S.cMax_nonneg⟩
  intro w
  have hsum :
      ∑ o : Op, p o 1 * S.lpFraction o w =
        ∑ o ∈ Finset.univ.filter (fun o ↦ w ∈ S.workers o),
          p o 1 / ((S.workers o).card : ℝ) := by
    simp only [lpFraction_apply, mul_ite, mul_one_div, mul_zero]
    rw [← Finset.sum_filter]
  rw [hsum]
  exact (Finset.sum_le_sum fun o _ ↦ (hmw o).div_le (S.one_le_workers_card o)).trans
    (S.sum_worker_load_le_cMax w)

/-- Malleable LP makespan lower bound: under `IsNonIncreasingOnCount` and `IsMonotoneWork` for
every operation, `malleableLPOpt p wMax ≤ S.cMax` holds for every feasible malleable schedule. -/
theorem malleableLPOpt_le_cMax [Fintype Op] [Fintype ω]
    (hni : ∀ o, IsNonIncreasingOnCount (p o) (wMax o))
    (hmw : ∀ o, IsMonotoneWork (p o))
    (S : MalleableSchedule Op ω p wMax) :
    malleableLPOpt (ω := ω) p wMax ≤ S.cMax :=
  malleableLPOpt_le_of_isMalleableLPFeasible (S.isMalleableLPFeasible_lpFraction hni hmw)

/-- Unconditional linear-speedup LP bound: for `p o = linearSpeedupCount (p₁ o)`, every feasible
malleable schedule `S` satisfies `malleableLPOpt p wMax ≤ S.cMax` with no auxiliary hypotheses on
`p₁` (since nonnegativity of `p₁ o` follows automatically from `S.proc_nonneg o` and
`S.workers_nonempty o`). -/
theorem malleableLPOpt_linearSpeedupCount_le_cMax [Fintype Op] [Fintype ω]
    {p₁ : Op → ℝ} {wMax : Op → ℕ}
    (S : MalleableSchedule Op ω (fun o ↦ linearSpeedupCount (p₁ o)) wMax) :
    malleableLPOpt (ω := ω) (fun o ↦ linearSpeedupCount (p₁ o)) wMax ≤ S.cMax := by
  have hp₁ : ∀ o, 0 ≤ p₁ o := fun o ↦ by
    have hproc : 0 ≤ p₁ o / ((S.workers o).card : ℝ) := S.proc_nonneg o
    have hpos : (0 : ℝ) < ((S.workers o).card : ℝ) :=
      Nat.cast_pos.mpr (S.workers_nonempty o).card_pos
    simpa [div_mul_cancel₀ _ hpos.ne'] using mul_nonneg hproc hpos.le
  exact malleableLPOpt_le_cMax
    (fun o ↦ isNonIncreasingOnCount_linearSpeedupCount (hp₁ o) (wMax o))
    (fun o ↦ isMonotoneWork_linearSpeedupCount (p₁ o))
    S

/-- Linear-speedup LP bound for any profile pointwise equal to `linearSpeedupCount (p₁ o)`. -/
theorem malleableLPOpt_le_cMax_of_eq_linearSpeedupCount [Fintype Op] [Fintype ω]
    {p₁ : Op → ℝ} (hp : ∀ o, p o = linearSpeedupCount (p₁ o))
    (S : MalleableSchedule Op ω p wMax) :
    malleableLPOpt (ω := ω) p wMax ≤ S.cMax := by
  have hpeq : p = fun o ↦ linearSpeedupCount (p₁ o) := funext hp
  subst hpeq
  exact malleableLPOpt_linearSpeedupCount_le_cMax S

end LPBound

/-- Uniform fractional worker assignment `x o w = 1 / |ω|` distributing each operation equally
across all available workers. -/
noncomputable def uniformMalleableAssignment (Op ω : Type*) [Fintype ω] : Op → ω → ℝ :=
  fun _ _ ↦ 1 / (Fintype.card ω : ℝ)

lemma uniformMalleableAssignment_def (Op ω : Type*) [Fintype ω] :
    uniformMalleableAssignment Op ω = fun _ _ ↦ 1 / (Fintype.card ω : ℝ) := rfl

@[simp, grind =]
lemma uniformMalleableAssignment_apply {Op ω : Type*} [Fintype ω] (o : Op) (w : ω) :
    uniformMalleableAssignment Op ω o w = 1 / (Fintype.card ω : ℝ) := rfl

/-- On a nonempty worker pool `ω`, the uniform assignment sums to `1` for every operation. -/
theorem sum_uniformMalleableAssignment {Op ω : Type*} [Fintype ω] [Nonempty ω] (o : Op) :
    ∑ w : ω, uniformMalleableAssignment Op ω o w = 1 := by
  simp only [uniformMalleableAssignment_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_one_div_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

section ClosedForm

variable {Op ω : Type*} [Fintype Op] [Fintype ω]

/-- Closed-form optimal value of the malleable scheduling LP relaxation: the maximum of `0`, the
average single-worker load `(∑ o, p o 1) / |ω|`, and all minimum-split durations `p o (wMax o)`. -/
noncomputable def malleableLPClosedForm (p : Op → ℕ → ℝ) (wMax : Op → ℕ) : ℝ :=
  Finset.univ.fold max (max 0 ((∑ o : Op, p o 1) / (Fintype.card ω : ℝ)))
    (fun o ↦ p o (wMax o))

lemma malleableLPClosedForm_def (p : Op → ℕ → ℝ) (wMax : Op → ℕ) :
    malleableLPClosedForm (ω := ω) p wMax =
      Finset.univ.fold max (max 0 ((∑ o : Op, p o 1) / (Fintype.card ω : ℝ)))
        (fun o ↦ p o (wMax o)) := rfl

/-- Order characterization of `malleableLPClosedForm`: it is bounded above by `c` if and only if
`0 ≤ c`, `(∑ o, p o 1) / |ω| ≤ c`, and `∀ o, p o (wMax o) ≤ c`. -/
theorem malleableLPClosedForm_le_iff {p : Op → ℕ → ℝ} {wMax : Op → ℕ} {c : ℝ} :
    malleableLPClosedForm (ω := ω) p wMax ≤ c ↔
      0 ≤ c ∧ (∑ o : Op, p o 1) / (Fintype.card ω : ℝ) ≤ c ∧ ∀ o : Op, p o (wMax o) ≤ c := by
  rw [malleableLPClosedForm_def, Finset.fold_max_le, max_le_iff]
  simp only [Finset.mem_univ, forall_true_left, and_assoc]

/-- `malleableLPClosedForm` is always nonnegative. -/
theorem malleableLPClosedForm_nonneg (p : Op → ℕ → ℝ) (wMax : Op → ℕ) :
    0 ≤ malleableLPClosedForm (ω := ω) p wMax :=
  (malleableLPClosedForm_le_iff.mp le_rfl).1

/-- `malleableLPClosedForm` dominates the average single-worker load `(∑ o, p o 1) / |ω|`. -/
theorem avg_load_le_malleableLPClosedForm (p : Op → ℕ → ℝ) (wMax : Op → ℕ) :
    (∑ o : Op, p o 1) / (Fintype.card ω : ℝ) ≤ malleableLPClosedForm (ω := ω) p wMax :=
  (malleableLPClosedForm_le_iff.mp le_rfl).2.1

/-- `malleableLPClosedForm` dominates every operation's minimum-split duration `p o (wMax o)`. -/
theorem proc_wMax_le_malleableLPClosedForm (p : Op → ℕ → ℝ) (wMax : Op → ℕ) (o : Op) :
    p o (wMax o) ≤ malleableLPClosedForm (ω := ω) p wMax :=
  (malleableLPClosedForm_le_iff.mp le_rfl).2.2 o

/-- When `∀ o, 0 ≤ p o 1`, the `max 0` guard in `malleableLPClosedForm` simplifies to the
nonnegative average load `(∑ o, p o 1) / |ω|`. -/
theorem malleableLPClosedForm_eq_of_nonneg {p : Op → ℕ → ℝ} (hp₁ : ∀ o, 0 ≤ p o 1)
    (wMax : Op → ℕ) :
    malleableLPClosedForm (ω := ω) p wMax =
      Finset.univ.fold max ((∑ o : Op, p o 1) / (Fintype.card ω : ℝ))
        (fun o ↦ p o (wMax o)) := by
  rw [malleableLPClosedForm_def, max_eq_right]
  exact div_nonneg (Finset.sum_nonneg fun o _ ↦ hp₁ o) (Nat.cast_nonneg _)

/-- Lower-bound direction of the closed-form LP characterization: on a nonempty worker pool `ω`
with nonnegative nominal durations `0 ≤ p o 1`, every LP-feasible pair `(x, c)` satisfies
`malleableLPClosedForm p wMax ≤ c`. -/
theorem malleableLPClosedForm_le_of_isMalleableLPFeasible [Nonempty ω]
    {p : Op → ℕ → ℝ} {wMax : Op → ℕ} {x : Op → ω → ℝ} {c : ℝ}
    (hp₁ : ∀ o, 0 ≤ p o 1) (hfeas : IsMalleableLPFeasible p wMax x c) :
    malleableLPClosedForm (ω := ω) p wMax ≤ c := by
  rw [malleableLPClosedForm_le_iff]
  refine ⟨hfeas.2.2.2.2, ?_, hfeas.2.2.1⟩
  have hcard_pos : (0 : ℝ) < (Fintype.card ω : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [div_le_iff₀ hcard_pos]
  calc
    ∑ o : Op, p o 1 = ∑ o : Op, p o 1 * 1 := by simp
    _ ≤ ∑ o : Op, p o 1 * (∑ w : ω, x o w) :=
        Finset.sum_le_sum fun o _ ↦ mul_le_mul_of_nonneg_left (hfeas.1 o) (hp₁ o)
    _ = ∑ o : Op, ∑ w : ω, p o 1 * x o w :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
    _ = ∑ w : ω, ∑ o : Op, p o 1 * x o w := Finset.sum_comm
    _ ≤ ∑ _w : ω, c := Finset.sum_le_sum fun w _ ↦ hfeas.2.1 w
    _ = c * (Fintype.card ω : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- Achievability direction of the closed-form LP characterization: on any nonempty worker pool
`ω`, the uniform assignment `uniformMalleableAssignment Op ω` is LP-feasible at objective value
`malleableLPClosedForm p wMax`. -/
theorem isMalleableLPFeasible_uniformMalleableAssignment [Nonempty ω]
    (p : Op → ℕ → ℝ) (wMax : Op → ℕ) :
    IsMalleableLPFeasible p wMax (uniformMalleableAssignment Op ω)
      (malleableLPClosedForm (ω := ω) p wMax) := by
  refine ⟨fun o ↦ (sum_uniformMalleableAssignment o).ge, ?_,
    proc_wMax_le_malleableLPClosedForm p wMax,
    fun _ _ ↦ by simp only [uniformMalleableAssignment_apply]; positivity,
    malleableLPClosedForm_nonneg p wMax⟩
  intro w
  have hload :
      ∑ o : Op, p o 1 * uniformMalleableAssignment Op ω o w =
        (∑ o : Op, p o 1) / (Fintype.card ω : ℝ) := by
    simp only [uniformMalleableAssignment_apply]
    rw [← Finset.sum_mul, mul_one_div]
  rw [hload]
  exact avg_load_le_malleableLPClosedForm p wMax

/-- Greatest-lower-bound characterization: when `[Nonempty ω]` and `∀ o, 0 ≤ p o 1`,
`malleableLPClosedForm p wMax` is the greatest lower bound (and minimum) of
`malleableLPObjSet p wMax`. -/
theorem isGLB_malleableLPObjSet_malleableLPClosedForm [Nonempty ω]
    {p : Op → ℕ → ℝ} (hp₁ : ∀ o, 0 ≤ p o 1) (wMax : Op → ℕ) :
    IsGLB (malleableLPObjSet (ω := ω) p wMax) (malleableLPClosedForm (ω := ω) p wMax) :=
  ⟨fun _ ⟨_, hx⟩ ↦ malleableLPClosedForm_le_of_isMalleableLPFeasible hp₁ hx,
    fun _ hb ↦ hb ⟨uniformMalleableAssignment Op ω,
      isMalleableLPFeasible_uniformMalleableAssignment p wMax⟩⟩

/-- Exact closed-form LP optimum theorem: on a nonempty worker pool `ω` with nonnegative
single-worker durations `∀ o, 0 ≤ p o 1`, `malleableLPOpt p wMax` equals
`malleableLPClosedForm p wMax`. -/
theorem malleableLPOpt_eq_malleableLPClosedForm [Nonempty ω]
    {p : Op → ℕ → ℝ} (hp₁ : ∀ o, 0 ≤ p o 1) (wMax : Op → ℕ) :
    malleableLPOpt (ω := ω) p wMax = malleableLPClosedForm (ω := ω) p wMax :=
  (isGLB_malleableLPObjSet_malleableLPClosedForm hp₁ wMax).csInf_eq
    ⟨malleableLPClosedForm (ω := ω) p wMax, uniformMalleableAssignment Op ω,
      isMalleableLPFeasible_uniformMalleableAssignment p wMax⟩

end ClosedForm

/-! ### Benchmark and hypothesis-sharpness witnesses -/

private lemma disjoint_Ico_of_le_or_le {a₁ b₁ a₂ b₂ : ℝ} (h : b₁ ≤ a₂ ∨ b₂ ≤ a₁) :
    Disjoint (Set.Ico a₁ b₁) (Set.Ico a₂ b₂) := by
  rw [Set.disjoint_left]
  intro t ht₁ ht₂
  rcases h with hle | hle <;> linarith [ht₁.1, ht₁.2, ht₂.1, ht₂.2]

/-- Nominal single-worker durations `(6, 3, 3)` for the 3-operation, 2-worker tight benchmark. -/
def benchmarkNominal : Fin 3 → ℝ
  | 0 => 6
  | 1 => 3
  | 2 => 3

/-- Linear-speedup processing-time profile on `Fin 3` with nominal durations `(6, 3, 3)`. -/
noncomputable def benchmarkProc (o : Fin 3) : ℕ → ℝ :=
  linearSpeedupCount (benchmarkNominal o)

/-- Concrete 3-operation, 2-worker malleable schedule achieving makespan `6`: operation `0` uses
both workers `{0, 1}` in unison on `[0, 3)` (duration `6 / 2 = 3`), while operations `1` and `2`
execute in parallel on singletons `{0}` and `{1}` on `[3, 6)` (duration `3 / 1 = 3` each). -/
noncomputable def benchmarkMalleableSchedule :
    MalleableSchedule (Fin 3) (Fin 2) benchmarkProc (fun _ ↦ 2) where
  start o := match o with | 0 => 0 | 1 => 3 | 2 => 3
  workers o := match o with | 0 => Finset.univ | 1 => {0} | 2 => {1}
  cMax := 6
  start_nonneg o := by fin_cases o <;> norm_num
  cMax_nonneg := by norm_num
  workers_nonempty o := by fin_cases o <;> simp
  workers_card_le o := by fin_cases o <;> simp
  proc_nonneg o := linearSpeedupCount_nonneg (by fin_cases o <;> norm_num [benchmarkNominal]) _
  finish_le_cMax o := by fin_cases o <;> simp [benchmarkProc, benchmarkNominal] <;> norm_num
  worker_disjoint w o₁ o₂ hne hw₁ hw₂ := by
    fin_cases w <;> fin_cases o₁ <;> fin_cases o₂
    all_goals simp only [Fin.reduceFinMk, ne_eq, not_true_eq_false] at hne
    all_goals simp only [Fin.reduceFinMk, Fin.isValue, Finset.mem_univ, Finset.mem_singleton,
      Fin.reduceEq] at hw₁ hw₂
    all_goals
      apply disjoint_Ico_of_le_or_le
      simp [benchmarkProc, benchmarkNominal]
      norm_num

/-- Multi-operation multi-worker tightness benchmark: `malleableLPOpt` on `benchmarkProc` is
strictly positive (`6 > 0`), coincides with `benchmarkMalleableSchedule.cMax = 6`, and lower-bounds
every feasible malleable schedule. -/
theorem malleableLPOpt_benchmark_pos_and_tight :
    malleableLPOpt (ω := Fin 2) benchmarkProc (fun _ ↦ 2) = 6 ∧
    0 < malleableLPOpt (ω := Fin 2) benchmarkProc (fun _ ↦ 2) ∧
    benchmarkMalleableSchedule.cMax =
      malleableLPOpt (ω := Fin 2) benchmarkProc (fun _ ↦ 2) ∧
    ∀ S : MalleableSchedule (Fin 3) (Fin 2) benchmarkProc (fun _ ↦ 2), 6 ≤ S.cMax := by
  have hp₁ : ∀ o : Fin 3, 0 ≤ benchmarkProc o 1 := fun o ↦ by
    fin_cases o <;> simp [benchmarkProc, benchmarkNominal]
  have hopt : malleableLPOpt (ω := Fin 2) benchmarkProc (fun _ ↦ 2) = 6 := by
    rw [malleableLPOpt_eq_malleableLPClosedForm hp₁]
    apply le_antisymm
    · rw [malleableLPClosedForm_le_iff]
      refine ⟨by norm_num, ?_, fun o ↦ ?_⟩
      · simp [Fin.sum_univ_three, benchmarkProc, benchmarkNominal]; norm_num
      · fin_cases o <;> simp [benchmarkProc, benchmarkNominal] <;> norm_num
    · have havg := avg_load_le_malleableLPClosedForm (ω := Fin 2) benchmarkProc (fun _ ↦ 2)
      have heval :
          (∑ o : Fin 3, benchmarkProc o 1) / (Fintype.card (Fin 2) : ℝ) = 6 := by
        simp [Fin.sum_univ_three, benchmarkProc, benchmarkNominal]; norm_num
      linarith
  refine ⟨hopt, by linarith, ?_, fun S ↦ ?_⟩
  · change (6 : ℝ) = _; linarith
  · exact hopt ▸ malleableLPOpt_le_cMax_of_eq_linearSpeedupCount (fun _ ↦ rfl) S

/-- Unrestricted 2-operation, 3-worker schedule using all 3 workers in unison (`wMaxFull = 3`) on
nominal durations `(12, 3)`, achieving makespan `12 / 3 + 3 / 3 = 5`. -/
noncomputable def unrestrictedCapSchedule :
    MalleableSchedule (Fin 2) (Fin 3)
      (fun o ↦ linearSpeedupCount (if o = 0 then 12 else 3))
      (fun _ ↦ Fintype.card (Fin 3)) where
  start o := if o = 0 then 0 else 4
  workers _ := Finset.univ
  cMax := 5
  start_nonneg o := by fin_cases o <;> norm_num
  cMax_nonneg := by norm_num
  workers_nonempty _ := Finset.univ_nonempty
  workers_card_le _ := by simp
  proc_nonneg o := linearSpeedupCount_nonneg (by fin_cases o <;> norm_num) _
  finish_le_cMax o := by fin_cases o <;> simp <;> norm_num
  worker_disjoint _ o₁ o₂ hne _ _ := by
    fin_cases o₁ <;> fin_cases o₂
    all_goals simp only [Fin.reduceFinMk, ne_eq, not_true_eq_false] at hne
    all_goals
      apply disjoint_Ico_of_le_or_le
      simp; norm_num

/-- Sharpness of `workers_card_le`: for 2 operations on 3 workers with linear-speedup nominal
durations `(12, 3)` and per-operation cap `wMax o = 2 < 3 = Fintype.card (Fin 3)`, the capped LP
optimum is `6` (due to `p 0 (wMax 0) = 12 / 2 = 6`), whereas `unrestrictedCapSchedule` using all
`3` workers achieves makespan `5 < 6`. -/
theorem sharpness_workers_card_le :
    let p : Fin 2 → ℕ → ℝ := fun o ↦ linearSpeedupCount (if o = 0 then 12 else 3)
    let wMax : Fin 2 → ℕ := fun _ ↦ 2
    (∀ o, IsNonIncreasingProcTime (p o)) ∧
    (∀ o, IsMonotoneWork (p o)) ∧
    (∀ o, wMax o < Fintype.card (Fin 3)) ∧
    malleableLPOpt (ω := Fin 3) p wMax = 6 ∧
    unrestrictedCapSchedule.cMax < malleableLPOpt (ω := Fin 3) p wMax := by
  intro p wMax
  have hp_nonneg : ∀ o : Fin 2, 0 ≤ (if o = 0 then (12 : ℝ) else 3) := fun o ↦ by
    fin_cases o <;> norm_num
  have hp₁ : ∀ o : Fin 2, 0 ≤ p o 1 := fun o ↦ by fin_cases o <;> simp [p]
  have hopt : malleableLPOpt (ω := Fin 3) p wMax = 6 := by
    rw [malleableLPOpt_eq_malleableLPClosedForm hp₁]
    apply le_antisymm
    · rw [malleableLPClosedForm_le_iff]
      refine ⟨by norm_num, ?_, fun o ↦ ?_⟩
      · simp [Fin.sum_univ_two, p]; norm_num
      · fin_cases o <;> simp [p, wMax] <;> norm_num
    · have hp0 := proc_wMax_le_malleableLPClosedForm (ω := Fin 3) p wMax 0
      have heval : p 0 (wMax 0) = 6 := by simp [p, wMax]; norm_num
      linarith
  refine ⟨fun o ↦ isNonIncreasingProcTime_linearSpeedupCount (hp_nonneg o),
    fun _ ↦ isMonotoneWork_linearSpeedupCount _, fun _ ↦ by simp [wMax], hopt, ?_⟩
  change (5 : ℝ) < _; linarith

/-- Superlinear-speedup processing-time profile (`p 1 = 10`, `p w = 1` for `w ≥ 2`) used to
demonstrate sharpness of `IsMonotoneWork`. -/
def superlinearProc (_o : Fin 2) (w : ℕ) : ℝ :=
  if w ≤ 1 then 10 else 1

/-- Valid 2-operation, 2-worker malleable schedule under `superlinearProc` achieving makespan `2`
by running operation `0` on `{0, 1}` over `[0, 1)` and operation `1` on `{0, 1}` over `[1, 2)`. -/
def superlinearMalleableSchedule :
    MalleableSchedule (Fin 2) (Fin 2) superlinearProc (fun _ ↦ 2) where
  start o := if o = 0 then 0 else 1
  workers _ := Finset.univ
  cMax := 2
  start_nonneg o := by fin_cases o <;> norm_num
  cMax_nonneg := by norm_num
  workers_nonempty _ := Finset.univ_nonempty
  workers_card_le _ := by simp
  proc_nonneg o := by fin_cases o <;> simp [superlinearProc]
  finish_le_cMax o := by fin_cases o <;> simp [superlinearProc]; norm_num
  worker_disjoint _ o₁ o₂ hne _ _ := by
    fin_cases o₁ <;> fin_cases o₂
    all_goals simp only [Fin.reduceFinMk, ne_eq, not_true_eq_false] at hne
    all_goals
      apply disjoint_Ico_of_le_or_le
      simp [superlinearProc]

/-- Sharpness of `IsMonotoneWork`: `superlinearProc` satisfies `IsNonIncreasingProcTime` (hence
`IsNonIncreasingOnCount`) while violating `IsMonotoneWork`, and the valid schedule
`superlinearMalleableSchedule` achieves makespan `2 < 10 = malleableLPOpt`. -/
theorem sharpness_isMonotoneWork :
    (∀ o, IsNonIncreasingProcTime (superlinearProc o)) ∧
    (∀ o, IsNonIncreasingOnCount (superlinearProc o) 2) ∧
    (∀ o, ¬ IsMonotoneWork (superlinearProc o)) ∧
    malleableLPOpt (ω := Fin 2) superlinearProc (fun _ ↦ 2) = 10 ∧
    superlinearMalleableSchedule.cMax <
      malleableLPOpt (ω := Fin 2) superlinearProc (fun _ ↦ 2) := by
  have hni : ∀ o : Fin 2, IsNonIncreasingProcTime (superlinearProc o) := by
    intro _ w₁ w₂ hw₁ hle
    simp only [superlinearProc]
    split_ifs with h₂ h₁
    · exact le_rfl
    · omega
    · norm_num
    · exact le_rfl
  have hnot_mw : ∀ o : Fin 2, ¬ IsMonotoneWork (superlinearProc o) := by
    intro o hmw
    have h12 := hmw (w₁ := 1) (w₂ := 2) le_rfl (by decide)
    simp only [superlinearProc, le_refl, ↓reduceIte, Nat.not_ofNat_le_one] at h12
    norm_num at h12
  have hp₁ : ∀ o : Fin 2, 0 ≤ superlinearProc o 1 := fun _ ↦ by simp [superlinearProc]
  have hopt : malleableLPOpt (ω := Fin 2) superlinearProc (fun _ ↦ 2) = 10 := by
    rw [malleableLPOpt_eq_malleableLPClosedForm hp₁]
    apply le_antisymm
    · rw [malleableLPClosedForm_le_iff]
      refine ⟨by norm_num, ?_, fun _ ↦ by simp [superlinearProc]⟩
      simp [superlinearProc]
    · have havg := avg_load_le_malleableLPClosedForm (ω := Fin 2) superlinearProc (fun _ ↦ 2)
      have heval : (∑ o : Fin 2, superlinearProc o 1) / (Fintype.card (Fin 2) : ℝ) = 10 := by
        simp [superlinearProc]
      linarith
  refine ⟨hni, fun o ↦ (hni o).toOnCount 2, hnot_mw, hopt, ?_⟩
  change (2 : ℝ) < _; linarith

end Scheduling
