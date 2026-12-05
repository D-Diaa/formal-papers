module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Data.Finset.Lattice.Fold

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Discrete-Time Signal Temporal Logic and Space Robustness

This module formalizes the syntax, Boolean semantics, finite-horizon locality, propositional
reduction, and exact space robustness (D-SR) of discrete-time Signal Temporal Logic (STL)
over arbitrary state spaces `E` and predicate index types `ι`.

## Main declarations

- `PaperLib.SignalTemporalLogic.TimeInterval`: nonempty bounded discrete-time interval
  `[start, stop]` with `length`, `timeAt`, and `prefixInterval`.
- `PaperLib.SignalTemporalLogic.Formula`: recursive STL syntax with predicates, Boolean connectives
  (`neg`, `and`, `or`, `imp`), and bounded temporal operators (`eventually`, `always`, `until`),
  together with `Formula.horizon` and `Formula.IsPositive`.
- `PaperLib.SignalTemporalLogic.Satisfies`: Boolean satisfaction semantics `(x, k) ⊨ φ`.
- `PaperLib.SignalTemporalLogic.spaceRobustness`: exact discrete-time space robustness `ρ^φ(x, k)`
  defined via `min`/`max` and finite `Finset.inf'`/`Finset.sup'`.
- `PaperLib.SignalTemporalLogic.spaceRobustness_until_eq_sup'_min_always`: explicit expression of
  the `until` robustness in terms of prefix `always` robustness.
- `PaperLib.SignalTemporalLogic.satisfies_congr_on_horizon`,
  `PaperLib.SignalTemporalLogic.spaceRobustness_congr_on_horizon`: finite-horizon locality.
- `PaperLib.SignalTemporalLogic.satisfies_or_iff_neg_and_neg`,
  `PaperLib.SignalTemporalLogic.satisfies_imp_iff_neg_or`,
  `PaperLib.SignalTemporalLogic.satisfies_always_iff_neg_eventually_neg`,
  `PaperLib.SignalTemporalLogic.spaceRobustness_or_eq_neg_and_neg`,
  `PaperLib.SignalTemporalLogic.spaceRobustness_imp_eq_or_neg`,
  `PaperLib.SignalTemporalLogic.spaceRobustness_always_eq_neg_eventually_neg`: derived operator
  equivalences.
- `PaperLib.SignalTemporalLogic.GroundFormula`,
  `PaperLib.SignalTemporalLogic.GroundFormula.Satisfies`,
  `PaperLib.SignalTemporalLogic.exists_groundFormula_equiv`: reduction of every bounded
  discrete-time STL formula at a fixed time `k` to a time-indexed propositional formula built from
  predicates, negation, and conjunction.
- `PaperLib.SignalTemporalLogic.satisfies_of_spaceRobustness_pos`,
  `PaperLib.SignalTemporalLogic.not_satisfies_of_spaceRobustness_neg`,
  `PaperLib.SignalTemporalLogic.spaceRobustness_nonneg_of_satisfies`,
  `PaperLib.SignalTemporalLogic.satisfies_iff_spaceRobustness_nonneg_of_ne_zero`,
  `PaperLib.SignalTemporalLogic.satisfies_iff_spaceRobustness_nonneg_of_isPositive`: soundness and
  completeness of exact space robustness.
- `PaperLib.SignalTemporalLogic.exists_neg_spaceRobustness_zero_not_satisfies`: boundary sharpness
  witness showing that zero space robustness on a negated smooth predicate does not imply
  Boolean satisfaction.
-/

public section

namespace PaperLib.SignalTemporalLogic

/-! ### Discrete-Time Intervals -/

/-- A nonempty bounded discrete-time interval `[start, stop]` in `ℕ`. -/
@[ext]
structure TimeInterval where
  /-- Lower endpoint of the discrete-time interval. -/
  start : ℕ
  /-- Upper endpoint of the discrete-time interval. -/
  stop : ℕ
  /-- Nonemptiness condition `start ≤ stop`. -/
  le_stop : start ≤ stop

namespace TimeInterval

/-- Number of discrete time steps in the interval `[start, stop]`. -/
@[expose] def length (I : TimeInterval) : ℕ :=
  I.stop - I.start + 1

lemma length_def (I : TimeInterval) : I.length = I.stop - I.start + 1 := rfl

lemma length_pos (I : TimeInterval) : 0 < I.length :=
  Nat.succ_pos _

/-- Every discrete-time interval has nonzero length. -/
instance instNeZeroLength (I : TimeInterval) : NeZero I.length :=
  ⟨Nat.ne_of_gt I.length_pos⟩

/-- Every discrete-time interval has a nonempty finite index type `Fin I.length`. -/
instance instNonemptyFinLength (I : TimeInterval) : Nonempty (Fin I.length) :=
  ⟨⟨0, I.length_pos⟩⟩

/-- The `i`-th absolute time index in `k + I`, namely `k + I.start + i`. -/
@[expose] def timeAt (I : TimeInterval) (k : ℕ) (i : Fin I.length) : ℕ :=
  k + I.start + i.val

lemma timeAt_def (I : TimeInterval) (k : ℕ) (i : Fin I.length) :
    I.timeAt k i = k + I.start + i.val := rfl

@[simp]
lemma timeAt_zero (I : TimeInterval) (k : ℕ) :
    I.timeAt k 0 = k + I.start := by
  simp [timeAt]

lemma start_add_val_le_stop (I : TimeInterval) (i : Fin I.length) :
    I.start + i.val ≤ I.stop := by
  have hi : i.val < I.stop - I.start + 1 := i.isLt
  have hle := I.le_stop
  omega

lemma timeAt_mem_Icc (I : TimeInterval) (k : ℕ) (i : Fin I.length) :
    k + I.start ≤ I.timeAt k i ∧ I.timeAt k i ≤ k + I.stop := by
  have h := I.start_add_val_le_stop i
  simp only [timeAt]
  omega

lemma timeAt_le_add_stop (I : TimeInterval) (k : ℕ) (i : Fin I.length) :
    I.timeAt k i ≤ k + I.stop :=
  (I.timeAt_mem_Icc k i).2

lemma le_timeAt (I : TimeInterval) (k : ℕ) (i : Fin I.length) :
    k ≤ I.timeAt k i := by
  have h := (I.timeAt_mem_Icc k i).1
  omega

/-- Index inside `Fin I.length` corresponding to an offset `j ∈ [I.start, I.stop]`. -/
@[expose] def indexOf (I : TimeInterval) {j : ℕ} (hj₁ : I.start ≤ j) (hj₂ : j ≤ I.stop) :
    Fin I.length :=
  ⟨j - I.start, by
    rw [length_def]
    omega⟩

@[simp]
lemma val_indexOf (I : TimeInterval) {j : ℕ} (hj₁ : I.start ≤ j) (hj₂ : j ≤ I.stop) :
    (I.indexOf hj₁ hj₂).val = j - I.start := rfl

@[simp]
lemma timeAt_indexOf (I : TimeInterval) (k : ℕ) {j : ℕ}
    (hj₁ : I.start ≤ j) (hj₂ : j ≤ I.stop) :
    I.timeAt k (I.indexOf hj₁ hj₂) = k + j := by
  simp only [timeAt, indexOf]
  omega

/-- The prefix subinterval `[I.start, I.start + j]` determined by `j : Fin I.length`. -/
@[expose] def prefixInterval (I : TimeInterval) (j : Fin I.length) : TimeInterval :=
  ⟨I.start, I.start + j.val, Nat.le_add_right _ _⟩

lemma prefixInterval_def (I : TimeInterval) (j : Fin I.length) :
    I.prefixInterval j = ⟨I.start, I.start + j.val, Nat.le_add_right _ _⟩ := rfl

@[simp]
lemma prefixInterval_start (I : TimeInterval) (j : Fin I.length) :
    (I.prefixInterval j).start = I.start := rfl

@[simp]
lemma prefixInterval_stop (I : TimeInterval) (j : Fin I.length) :
    (I.prefixInterval j).stop = I.start + j.val := rfl

@[simp]
lemma prefixInterval_length (I : TimeInterval) (j : Fin I.length) :
    (I.prefixInterval j).length = j.val + 1 := by
  simp [length, prefixInterval]

@[simp]
lemma prefixInterval_timeAt (I : TimeInterval) (k : ℕ) (j : Fin I.length)
    (l : Fin (I.prefixInterval j).length) :
    (I.prefixInterval j).timeAt k l = k + I.start + l.val := rfl

lemma prefixInterval_stop_le_stop (I : TimeInterval) (j : Fin I.length) :
    (I.prefixInterval j).stop ≤ I.stop :=
  I.start_add_val_le_stop j

lemma prefixInterval_timeAt_le_timeAt (I : TimeInterval) (k : ℕ) (j : Fin I.length)
    (l : Fin (I.prefixInterval j).length) :
    (I.prefixInterval j).timeAt k l ≤ I.timeAt k j := by
  have hl : l.val < j.val + 1 := by
    simpa [prefixInterval_length] using l.isLt
  simp only [timeAt, prefixInterval_start]
  omega

end TimeInterval

/-! ### STL Formula Syntax, Horizon, and Positivity -/

/-- Recursive syntax of discrete-time Signal Temporal Logic formulas indexed by atomic predicates
in `ι`. -/
inductive Formula (ι : Type*) : Type _
  /-- Atomic predicate `μ_p`. -/
  | pred (p : ι)
  /-- Boolean negation `¬ φ`. -/
  | neg (φ : Formula ι)
  /-- Boolean conjunction `φ₁ ∧ φ₂`. -/
  | and (φ₁ φ₂ : Formula ι)
  /-- Boolean disjunction `φ₁ ∨ φ₂`. -/
  | or (φ₁ φ₂ : Formula ι)
  /-- Boolean implication `φ₁ → φ₂`. -/
  | imp (φ₁ φ₂ : Formula ι)
  /-- Bounded eventually operator `F_I φ`. -/
  | eventually (I : TimeInterval) (φ : Formula ι)
  /-- Bounded always operator `G_I φ`. -/
  | always (I : TimeInterval) (φ : Formula ι)
  /-- Bounded until operator `φ₁ U_I φ₂`. -/
  | until (I : TimeInterval) (φ₁ φ₂ : Formula ι)

namespace Formula

variable {ι : Type*}

/-- The finite lookahead horizon of an STL formula: evaluating `φ` at time `k` depends only on
signal values at times in `[k, k + φ.horizon]`. -/
@[expose] def horizon : Formula ι → ℕ
  | .pred _ => 0
  | .neg φ => φ.horizon
  | .and φ₁ φ₂ => max φ₁.horizon φ₂.horizon
  | .or φ₁ φ₂ => max φ₁.horizon φ₂.horizon
  | .imp φ₁ φ₂ => max φ₁.horizon φ₂.horizon
  | .eventually I φ => I.stop + φ.horizon
  | .always I φ => I.stop + φ.horizon
  | .until I φ₁ φ₂ => I.stop + max φ₁.horizon φ₂.horizon

@[simp] lemma horizon_pred (p : ι) : (Formula.pred p).horizon = 0 := rfl

@[simp] lemma horizon_neg (φ : Formula ι) : (Formula.neg φ).horizon = φ.horizon := rfl

@[simp] lemma horizon_and (φ₁ φ₂ : Formula ι) :
    (Formula.and φ₁ φ₂).horizon = max φ₁.horizon φ₂.horizon := rfl

@[simp] lemma horizon_or (φ₁ φ₂ : Formula ι) :
    (Formula.or φ₁ φ₂).horizon = max φ₁.horizon φ₂.horizon := rfl

@[simp] lemma horizon_imp (φ₁ φ₂ : Formula ι) :
    (Formula.imp φ₁ φ₂).horizon = max φ₁.horizon φ₂.horizon := rfl

@[simp] lemma horizon_eventually (I : TimeInterval) (φ : Formula ι) :
    (Formula.eventually I φ).horizon = I.stop + φ.horizon := rfl

@[simp] lemma horizon_always (I : TimeInterval) (φ : Formula ι) :
    (Formula.always I φ).horizon = I.stop + φ.horizon := rfl

@[simp] lemma horizon_until (I : TimeInterval) (φ₁ φ₂ : Formula ι) :
    (Formula.until I φ₁ φ₂).horizon = I.stop + max φ₁.horizon φ₂.horizon := rfl

/-- Negation- and implication-free (positive) fragment of STL formulas. -/
@[expose] def IsPositive : Formula ι → Prop
  | .pred _ => True
  | .neg _ => False
  | .and φ₁ φ₂ => φ₁.IsPositive ∧ φ₂.IsPositive
  | .or φ₁ φ₂ => φ₁.IsPositive ∧ φ₂.IsPositive
  | .imp _ _ => False
  | .eventually _ φ => φ.IsPositive
  | .always _ φ => φ.IsPositive
  | .until _ φ₁ φ₂ => φ₁.IsPositive ∧ φ₂.IsPositive

@[simp] lemma isPositive_pred (p : ι) : (Formula.pred p).IsPositive ↔ True := Iff.rfl

@[simp] lemma isPositive_neg (φ : Formula ι) : (Formula.neg φ).IsPositive ↔ False := Iff.rfl

@[simp] lemma isPositive_and (φ₁ φ₂ : Formula ι) :
    (Formula.and φ₁ φ₂).IsPositive ↔ φ₁.IsPositive ∧ φ₂.IsPositive := Iff.rfl

@[simp] lemma isPositive_or (φ₁ φ₂ : Formula ι) :
    (Formula.or φ₁ φ₂).IsPositive ↔ φ₁.IsPositive ∧ φ₂.IsPositive := Iff.rfl

@[simp] lemma isPositive_imp (φ₁ φ₂ : Formula ι) :
    (Formula.imp φ₁ φ₂).IsPositive ↔ False := Iff.rfl

@[simp] lemma isPositive_eventually (I : TimeInterval) (φ : Formula ι) :
    (Formula.eventually I φ).IsPositive ↔ φ.IsPositive := Iff.rfl

@[simp] lemma isPositive_always (I : TimeInterval) (φ : Formula ι) :
    (Formula.always I φ).IsPositive ↔ φ.IsPositive := Iff.rfl

@[simp] lemma isPositive_until (I : TimeInterval) (φ₁ φ₂ : Formula ι) :
    (Formula.until I φ₁ φ₂).IsPositive ↔ φ₁.IsPositive ∧ φ₂.IsPositive := Iff.rfl

end Formula

/-! ### Boolean Semantics -/

section Semantics

variable {ι E : Type*}

/-- Boolean satisfaction semantics `(x, k) ⊨ φ` of discrete-time STL for predicate valuation
`val : ι → E → ℝ` and discrete-time signal `x : ℕ → E`. -/
@[expose] def Satisfies (val : ι → E → ℝ) (x : ℕ → E) : ℕ → Formula ι → Prop
  | k, .pred p => 0 ≤ val p (x k)
  | k, .neg φ => ¬ Satisfies val x k φ
  | k, .and φ₁ φ₂ => Satisfies val x k φ₁ ∧ Satisfies val x k φ₂
  | k, .or φ₁ φ₂ => Satisfies val x k φ₁ ∨ Satisfies val x k φ₂
  | k, .imp φ₁ φ₂ => Satisfies val x k φ₁ → Satisfies val x k φ₂
  | k, .eventually I φ =>
      ∃ j, I.start ≤ j ∧ j ≤ I.stop ∧ Satisfies val x (k + j) φ
  | k, .always I φ =>
      ∀ j, I.start ≤ j → j ≤ I.stop → Satisfies val x (k + j) φ
  | k, .until I φ₁ φ₂ =>
      ∃ j, I.start ≤ j ∧ j ≤ I.stop ∧ Satisfies val x (k + j) φ₂ ∧
        ∀ l, I.start ≤ l → l ≤ j → Satisfies val x (k + l) φ₁

@[simp]
lemma satisfies_pred (val : ι → E → ℝ) (x : ℕ → E) (k : ℕ) (p : ι) :
    Satisfies val x k (.pred p) ↔ 0 ≤ val p (x k) := Iff.rfl

@[simp]
lemma satisfies_neg (val : ι → E → ℝ) (x : ℕ → E) (k : ℕ) (φ : Formula ι) :
    Satisfies val x k (.neg φ) ↔ ¬ Satisfies val x k φ := Iff.rfl

@[simp]
lemma satisfies_and (val : ι → E → ℝ) (x : ℕ → E) (k : ℕ) (φ₁ φ₂ : Formula ι) :
    Satisfies val x k (.and φ₁ φ₂) ↔ Satisfies val x k φ₁ ∧ Satisfies val x k φ₂ := Iff.rfl

@[simp]
lemma satisfies_or (val : ι → E → ℝ) (x : ℕ → E) (k : ℕ) (φ₁ φ₂ : Formula ι) :
    Satisfies val x k (.or φ₁ φ₂) ↔ Satisfies val x k φ₁ ∨ Satisfies val x k φ₂ := Iff.rfl

@[simp]
lemma satisfies_imp (val : ι → E → ℝ) (x : ℕ → E) (k : ℕ) (φ₁ φ₂ : Formula ι) :
    Satisfies val x k (.imp φ₁ φ₂) ↔ (Satisfies val x k φ₁ → Satisfies val x k φ₂) := Iff.rfl

@[simp]
lemma satisfies_eventually (val : ι → E → ℝ) (x : ℕ → E) (k : ℕ) (I : TimeInterval)
    (φ : Formula ι) :
    Satisfies val x k (.eventually I φ) ↔
      ∃ j, I.start ≤ j ∧ j ≤ I.stop ∧ Satisfies val x (k + j) φ := Iff.rfl

@[simp]
lemma satisfies_always (val : ι → E → ℝ) (x : ℕ → E) (k : ℕ) (I : TimeInterval)
    (φ : Formula ι) :
    Satisfies val x k (.always I φ) ↔
      ∀ j, I.start ≤ j → j ≤ I.stop → Satisfies val x (k + j) φ := Iff.rfl

@[simp]
lemma satisfies_until (val : ι → E → ℝ) (x : ℕ → E) (k : ℕ) (I : TimeInterval)
    (φ₁ φ₂ : Formula ι) :
    Satisfies val x k (.until I φ₁ φ₂) ↔
      ∃ j, I.start ≤ j ∧ j ≤ I.stop ∧ Satisfies val x (k + j) φ₂ ∧
        ∀ l, I.start ≤ l → l ≤ j → Satisfies val x (k + l) φ₁ := Iff.rfl

lemma satisfies_eventually_iff_exists_fin (val : ι → E → ℝ) (x : ℕ → E) (k : ℕ)
    (I : TimeInterval) (φ : Formula ι) :
    Satisfies val x k (.eventually I φ) ↔ ∃ i : Fin I.length, Satisfies val x (I.timeAt k i) φ := by
  constructor
  · rintro ⟨j, hj₁, hj₂, hφ⟩
    refine ⟨I.indexOf hj₁ hj₂, ?_⟩
    simpa [TimeInterval.timeAt_indexOf] using hφ
  · rintro ⟨i, hφ⟩
    refine ⟨I.start + i.val, Nat.le_add_right _ _, I.start_add_val_le_stop i, ?_⟩
    simpa [TimeInterval.timeAt, Nat.add_assoc] using hφ

lemma satisfies_always_iff_forall_fin (val : ι → E → ℝ) (x : ℕ → E) (k : ℕ)
    (I : TimeInterval) (φ : Formula ι) :
    Satisfies val x k (.always I φ) ↔ ∀ i : Fin I.length, Satisfies val x (I.timeAt k i) φ := by
  constructor
  · intro h i
    have hi := h (I.start + i.val) (Nat.le_add_right _ _) (I.start_add_val_le_stop i)
    simpa [TimeInterval.timeAt, Nat.add_assoc] using hi
  · intro h j hj₁ hj₂
    simpa [TimeInterval.timeAt_indexOf] using h (I.indexOf hj₁ hj₂)

lemma satisfies_until_iff_exists_fin (val : ι → E → ℝ) (x : ℕ → E) (k : ℕ)
    (I : TimeInterval) (φ₁ φ₂ : Formula ι) :
    Satisfies val x k (.until I φ₁ φ₂) ↔
      ∃ j : Fin I.length,
        Satisfies val x k (.always (I.prefixInterval j) φ₁) ∧
          Satisfies val x (I.timeAt k j) φ₂ := by
  constructor
  · rintro ⟨j, hj₁, hj₂, hφ₂, hφ₁⟩
    refine ⟨I.indexOf hj₁ hj₂, ?_, ?_⟩
    · intro l hl₁ hl₂
      apply hφ₁ l hl₁
      simp only [TimeInterval.prefixInterval_stop, TimeInterval.val_indexOf] at hl₂
      omega
    · simpa [TimeInterval.timeAt_indexOf] using hφ₂
  · rintro ⟨j, hφ₁, hφ₂⟩
    refine ⟨I.start + j.val, Nat.le_add_right _ _, I.start_add_val_le_stop j, ?_, ?_⟩
    · simpa [TimeInterval.timeAt, Nat.add_assoc] using hφ₂
    · intro l hl₁ hl₂
      exact hφ₁ l hl₁ hl₂

/-! ### Exact Space Robustness (D-SR) -/

/-- Exact discrete-time space robustness `ρ^φ(x, k)` of an STL formula `φ` evaluated on a signal
`x : ℕ → E` at time `k`, defined via `min`/`max` and finite lattice folds. -/
@[expose] noncomputable def spaceRobustness (val : ι → E → ℝ) (x : ℕ → E) : ℕ → Formula ι → ℝ
  | k, .pred p => val p (x k)
  | k, .neg φ => - spaceRobustness val x k φ
  | k, .and φ₁ φ₂ => min (spaceRobustness val x k φ₁) (spaceRobustness val x k φ₂)
  | k, .or φ₁ φ₂ => max (spaceRobustness val x k φ₁) (spaceRobustness val x k φ₂)
  | k, .imp φ₁ φ₂ => max (- spaceRobustness val x k φ₁) (spaceRobustness val x k φ₂)
  | k, .eventually I φ =>
      (Finset.univ : Finset (Fin I.length)).sup' Finset.univ_nonempty
        (fun i ↦ spaceRobustness val x (I.timeAt k i) φ)
  | k, .always I φ =>
      (Finset.univ : Finset (Fin I.length)).inf' Finset.univ_nonempty
        (fun i ↦ spaceRobustness val x (I.timeAt k i) φ)
  | k, .until I φ₁ φ₂ =>
      (Finset.univ : Finset (Fin I.length)).sup' Finset.univ_nonempty
        (fun j ↦
          min
            ((Finset.univ : Finset (Fin (I.prefixInterval j).length)).inf' Finset.univ_nonempty
              (fun l ↦ spaceRobustness val x ((I.prefixInterval j).timeAt k l) φ₁))
            (spaceRobustness val x (I.timeAt k j) φ₂))

@[simp]
lemma spaceRobustness_pred (val : ι → E → ℝ) (x : ℕ → E) (k : ℕ) (p : ι) :
    spaceRobustness val x k (.pred p) = val p (x k) := rfl

@[simp]
lemma spaceRobustness_neg (val : ι → E → ℝ) (x : ℕ → E) (k : ℕ) (φ : Formula ι) :
    spaceRobustness val x k (.neg φ) = - spaceRobustness val x k φ := rfl

@[simp]
lemma spaceRobustness_and (val : ι → E → ℝ) (x : ℕ → E) (k : ℕ) (φ₁ φ₂ : Formula ι) :
    spaceRobustness val x k (.and φ₁ φ₂) =
      min (spaceRobustness val x k φ₁) (spaceRobustness val x k φ₂) := rfl

@[simp]
lemma spaceRobustness_or (val : ι → E → ℝ) (x : ℕ → E) (k : ℕ) (φ₁ φ₂ : Formula ι) :
    spaceRobustness val x k (.or φ₁ φ₂) =
      max (spaceRobustness val x k φ₁) (spaceRobustness val x k φ₂) := rfl

@[simp]
lemma spaceRobustness_imp (val : ι → E → ℝ) (x : ℕ → E) (k : ℕ) (φ₁ φ₂ : Formula ι) :
    spaceRobustness val x k (.imp φ₁ φ₂) =
      max (- spaceRobustness val x k φ₁) (spaceRobustness val x k φ₂) := rfl

@[simp]
lemma spaceRobustness_eventually (val : ι → E → ℝ) (x : ℕ → E) (k : ℕ)
    (I : TimeInterval) (φ : Formula ι) :
    spaceRobustness val x k (.eventually I φ) =
      (Finset.univ : Finset (Fin I.length)).sup' Finset.univ_nonempty
        (fun i ↦ spaceRobustness val x (I.timeAt k i) φ) := rfl

@[simp]
lemma spaceRobustness_always (val : ι → E → ℝ) (x : ℕ → E) (k : ℕ)
    (I : TimeInterval) (φ : Formula ι) :
    spaceRobustness val x k (.always I φ) =
      (Finset.univ : Finset (Fin I.length)).inf' Finset.univ_nonempty
        (fun i ↦ spaceRobustness val x (I.timeAt k i) φ) := rfl

lemma spaceRobustness_until_def (val : ι → E → ℝ) (x : ℕ → E) (k : ℕ)
    (I : TimeInterval) (φ₁ φ₂ : Formula ι) :
    spaceRobustness val x k (.until I φ₁ φ₂) =
      (Finset.univ : Finset (Fin I.length)).sup' Finset.univ_nonempty
        (fun j ↦
          min
            ((Finset.univ : Finset (Fin (I.prefixInterval j).length)).inf' Finset.univ_nonempty
              (fun l ↦ spaceRobustness val x ((I.prefixInterval j).timeAt k l) φ₁))
            (spaceRobustness val x (I.timeAt k j) φ₂)) := rfl

/-- The space robustness of `φ₁ U_I φ₂` equals the maximum over `j : Fin I.length` of the
minimum of the prefix `always` robustness on `I.prefixInterval j` and the robustness of `φ₂` at
`I.timeAt k j`. -/
@[simp]
theorem spaceRobustness_until_eq_sup'_min_always (val : ι → E → ℝ) (x : ℕ → E) (k : ℕ)
    (I : TimeInterval) (φ₁ φ₂ : Formula ι) :
    spaceRobustness val x k (.until I φ₁ φ₂) =
      (Finset.univ : Finset (Fin I.length)).sup' Finset.univ_nonempty
        (fun j ↦
          min (spaceRobustness val x k (.always (I.prefixInterval j) φ₁))
            (spaceRobustness val x (I.timeAt k j) φ₂)) := rfl

/-! ### Horizon Locality -/

/-- Boolean satisfaction of `φ` at time `k` depends only on the values of the signal on the
closed interval `[k, k + φ.horizon]`. -/
theorem satisfies_congr_on_horizon (val : ι → E → ℝ) {x y : ℕ → E} :
    ∀ (φ : Formula ι) (k : ℕ),
      (∀ t, k ≤ t → t ≤ k + φ.horizon → x t = y t) →
      (Satisfies val x k φ ↔ Satisfies val y k φ)
  | .pred p, k, hxy => by
      have hk : x k = y k := hxy k le_rfl (by simp)
      simp [hk]
  | .neg φ, k, hxy => by
      simp only [satisfies_neg]
      exact not_congr (satisfies_congr_on_horizon val φ k hxy)
  | .and φ₁ φ₂, k, hxy => by
      simp only [satisfies_and]
      refine and_congr
        (satisfies_congr_on_horizon val φ₁ k fun t ht₁ ht₂ ↦
          hxy t ht₁ (ht₂.trans (by simp)))
        (satisfies_congr_on_horizon val φ₂ k fun t ht₁ ht₂ ↦
          hxy t ht₁ (ht₂.trans (by simp)))
  | .or φ₁ φ₂, k, hxy => by
      simp only [satisfies_or]
      refine or_congr
        (satisfies_congr_on_horizon val φ₁ k fun t ht₁ ht₂ ↦
          hxy t ht₁ (ht₂.trans (by simp)))
        (satisfies_congr_on_horizon val φ₂ k fun t ht₁ ht₂ ↦
          hxy t ht₁ (ht₂.trans (by simp)))
  | .imp φ₁ φ₂, k, hxy => by
      simp only [satisfies_imp]
      refine imp_congr
        (satisfies_congr_on_horizon val φ₁ k fun t ht₁ ht₂ ↦
          hxy t ht₁ (ht₂.trans (by simp)))
        (satisfies_congr_on_horizon val φ₂ k fun t ht₁ ht₂ ↦
          hxy t ht₁ (ht₂.trans (by simp)))
  | .eventually I φ, k, hxy => by
      simp only [satisfies_eventually]
      refine exists_congr fun j ↦ and_congr_right fun _ ↦ and_congr_right fun hj₂ ↦ ?_
      exact satisfies_congr_on_horizon val φ (k + j) fun t ht₁ ht₂ ↦
        hxy t (by omega) (by simp only [Formula.horizon_eventually]; omega)
  | .always I φ, k, hxy => by
      simp only [satisfies_always]
      refine forall_congr' fun j ↦ imp_congr_right fun _ ↦ imp_congr_right fun hj₂ ↦ ?_
      exact satisfies_congr_on_horizon val φ (k + j) fun t ht₁ ht₂ ↦
        hxy t (by omega) (by simp only [Formula.horizon_always]; omega)
  | .until I φ₁ φ₂, k, hxy => by
      simp only [satisfies_until]
      refine exists_congr fun j ↦ and_congr_right fun _ ↦ and_congr_right fun hj₂ ↦ ?_
      refine and_congr ?_ ?_
      · exact satisfies_congr_on_horizon val φ₂ (k + j) fun t ht₁ ht₂ ↦
          hxy t (by omega) (by simp only [Formula.horizon_until]; omega)
      · refine forall_congr' fun l ↦ imp_congr_right fun _ ↦ imp_congr_right fun hl₂ ↦ ?_
        exact satisfies_congr_on_horizon val φ₁ (k + l) fun t ht₁ ht₂ ↦
          hxy t (by omega) (by simp only [Formula.horizon_until]; omega)

/-- Exact space robustness of `φ` at time `k` depends only on the values of the signal on the
closed interval `[k, k + φ.horizon]`. -/
theorem spaceRobustness_congr_on_horizon (val : ι → E → ℝ) {x y : ℕ → E} :
    ∀ (φ : Formula ι) (k : ℕ),
      (∀ t, k ≤ t → t ≤ k + φ.horizon → x t = y t) →
      spaceRobustness val x k φ = spaceRobustness val y k φ
  | .pred p, k, hxy => by
      have hk : x k = y k := hxy k le_rfl (by simp)
      simp [hk]
  | .neg φ, k, hxy => by
      simp only [spaceRobustness_neg]
      rw [spaceRobustness_congr_on_horizon val φ k hxy]
  | .and φ₁ φ₂, k, hxy => by
      simp only [spaceRobustness_and]
      rw [spaceRobustness_congr_on_horizon val φ₁ k fun t ht₁ ht₂ ↦
            hxy t ht₁ (ht₂.trans (by simp)),
          spaceRobustness_congr_on_horizon val φ₂ k fun t ht₁ ht₂ ↦
            hxy t ht₁ (ht₂.trans (by simp))]
  | .or φ₁ φ₂, k, hxy => by
      simp only [spaceRobustness_or]
      rw [spaceRobustness_congr_on_horizon val φ₁ k fun t ht₁ ht₂ ↦
            hxy t ht₁ (ht₂.trans (by simp)),
          spaceRobustness_congr_on_horizon val φ₂ k fun t ht₁ ht₂ ↦
            hxy t ht₁ (ht₂.trans (by simp))]
  | .imp φ₁ φ₂, k, hxy => by
      simp only [spaceRobustness_imp]
      rw [spaceRobustness_congr_on_horizon val φ₁ k fun t ht₁ ht₂ ↦
            hxy t ht₁ (ht₂.trans (by simp)),
          spaceRobustness_congr_on_horizon val φ₂ k fun t ht₁ ht₂ ↦
            hxy t ht₁ (ht₂.trans (by simp))]
  | .eventually I φ, k, hxy => by
      simp only [spaceRobustness_eventually]
      refine Finset.sup'_congr Finset.univ_nonempty rfl fun i _ ↦ ?_
      have hi₁ := I.le_timeAt k i
      have hi₂ := I.timeAt_le_add_stop k i
      exact spaceRobustness_congr_on_horizon val φ (I.timeAt k i) fun t ht₁ ht₂ ↦
        hxy t (by omega) (by simp only [Formula.horizon_eventually]; omega)
  | .always I φ, k, hxy => by
      simp only [spaceRobustness_always]
      refine Finset.inf'_congr Finset.univ_nonempty rfl fun i _ ↦ ?_
      have hi₁ := I.le_timeAt k i
      have hi₂ := I.timeAt_le_add_stop k i
      exact spaceRobustness_congr_on_horizon val φ (I.timeAt k i) fun t ht₁ ht₂ ↦
        hxy t (by omega) (by simp only [Formula.horizon_always]; omega)
  | .until I φ₁ φ₂, k, hxy => by
      simp only [spaceRobustness_until_eq_sup'_min_always, spaceRobustness_always]
      refine Finset.sup'_congr Finset.univ_nonempty rfl fun j _ ↦ ?_
      have hj₁ := I.le_timeAt k j
      have hj₂ := I.timeAt_le_add_stop k j
      congr 1
      · refine Finset.inf'_congr Finset.univ_nonempty rfl fun l _ ↦ ?_
        have hl₁ := (I.prefixInterval j).le_timeAt k l
        have hl₂ := (I.prefixInterval_timeAt_le_timeAt k j l).trans hj₂
        exact spaceRobustness_congr_on_horizon val φ₁ ((I.prefixInterval j).timeAt k l)
          fun t ht₁ ht₂ ↦
            hxy t (by omega) (by simp only [Formula.horizon_until]; omega)
      · exact spaceRobustness_congr_on_horizon val φ₂ (I.timeAt k j) fun t ht₁ ht₂ ↦
          hxy t (by omega) (by simp only [Formula.horizon_until]; omega)

/-! ### Derived Operator Equivalences -/

/-- Disjunction is Boolean-equivalent to `¬ (¬ φ₁ ∧ ¬ φ₂)`. -/
theorem satisfies_or_iff_neg_and_neg (val : ι → E → ℝ) (x : ℕ → E) (k : ℕ)
    (φ₁ φ₂ : Formula ι) :
    Satisfies val x k (.or φ₁ φ₂) ↔ Satisfies val x k (.neg (.and (.neg φ₁) (.neg φ₂))) := by
  simp only [satisfies_or, satisfies_neg, satisfies_and]
  tauto

/-- Implication is Boolean-equivalent to `¬ φ₁ ∨ φ₂`. -/
theorem satisfies_imp_iff_neg_or (val : ι → E → ℝ) (x : ℕ → E) (k : ℕ)
    (φ₁ φ₂ : Formula ι) :
    Satisfies val x k (.imp φ₁ φ₂) ↔ Satisfies val x k (.or (.neg φ₁) φ₂) := by
  simp only [satisfies_imp, satisfies_or, satisfies_neg]
  tauto

/-- Bounded always `G_I φ` is Boolean-equivalent to `¬ F_I (¬ φ)`. -/
theorem satisfies_always_iff_neg_eventually_neg (val : ι → E → ℝ) (x : ℕ → E) (k : ℕ)
    (I : TimeInterval) (φ : Formula ι) :
    Satisfies val x k (.always I φ) ↔
      Satisfies val x k (.neg (.eventually I (.neg φ))) := by
  simp only [satisfies_always, satisfies_neg, satisfies_eventually]
  push Not
  rfl

/-- Exact space robustness satisfies De Morgan duality `ρ^{φ₁ ∨ φ₂} = ρ^{¬(¬φ₁ ∧ ¬φ₂)}`. -/
theorem spaceRobustness_or_eq_neg_and_neg (val : ι → E → ℝ) (x : ℕ → E) (k : ℕ)
    (φ₁ φ₂ : Formula ι) :
    spaceRobustness val x k (.or φ₁ φ₂) =
      spaceRobustness val x k (.neg (.and (.neg φ₁) (.neg φ₂))) := by
  simp only [spaceRobustness_or, spaceRobustness_neg, spaceRobustness_and, min_neg_neg, neg_neg]

/-- Exact space robustness satisfies `ρ^{φ₁ → φ₂} = ρ^{¬φ₁ ∨ φ₂}`. -/
theorem spaceRobustness_imp_eq_or_neg (val : ι → E → ℝ) (x : ℕ → E) (k : ℕ)
    (φ₁ φ₂ : Formula ι) :
    spaceRobustness val x k (.imp φ₁ φ₂) =
      spaceRobustness val x k (.or (.neg φ₁) φ₂) := rfl

private lemma inf'_eq_neg_sup'_neg {α : Type*} (s : Finset α) (hs : s.Nonempty) (f : α → ℝ) :
    s.inf' hs f = - s.sup' hs (fun a ↦ - f a) := by
  refine le_antisymm ?_ ?_
  · rw [le_neg, Finset.sup'_le_iff]
    intro a ha
    rw [neg_le_neg_iff]
    exact Finset.inf'_le f ha
  · rw [Finset.le_inf'_iff]
    intro a ha
    rw [neg_le]
    exact Finset.le_sup' (fun b ↦ - f b) ha

/-- Exact space robustness satisfies temporal duality `ρ^{G_I φ} = ρ^{¬ F_I (¬ φ)}`. -/
theorem spaceRobustness_always_eq_neg_eventually_neg (val : ι → E → ℝ) (x : ℕ → E) (k : ℕ)
    (I : TimeInterval) (φ : Formula ι) :
    spaceRobustness val x k (.always I φ) =
      spaceRobustness val x k (.neg (.eventually I (.neg φ))) := by
  simp only [spaceRobustness_always, spaceRobustness_neg, spaceRobustness_eventually]
  exact inf'_eq_neg_sup'_neg Finset.univ Finset.univ_nonempty
    (fun i ↦ spaceRobustness val x (I.timeAt k i) φ)

/-! ### Discrete-Time Propositional Reduction -/

/-- Time-indexed propositional formulas built exclusively from atomic predicates at fixed time
instants, Boolean negation, and Boolean conjunction. -/
inductive GroundFormula (ι : Type*) : Type _
  /-- Atomic predicate `μ_p` evaluated at absolute time `t`. -/
  | atom (t : ℕ) (p : ι)
  /-- Propositional negation. -/
  | neg (ψ : GroundFormula ι)
  /-- Propositional conjunction. -/
  | and (ψ₁ ψ₂ : GroundFormula ι)

namespace GroundFormula

/-- Boolean satisfaction semantics for a time-indexed propositional formula `GroundFormula ι`. -/
@[expose] def Satisfies (val : ι → E → ℝ) (x : ℕ → E) : GroundFormula ι → Prop
  | atom t p => 0 ≤ val p (x t)
  | neg ψ => ¬ Satisfies val x ψ
  | and ψ₁ ψ₂ => Satisfies val x ψ₁ ∧ Satisfies val x ψ₂

@[simp]
lemma satisfies_atom (val : ι → E → ℝ) (x : ℕ → E) (t : ℕ) (p : ι) :
    Satisfies val x (.atom t p) ↔ 0 ≤ val p (x t) := Iff.rfl

@[simp]
lemma satisfies_neg (val : ι → E → ℝ) (x : ℕ → E) (ψ : GroundFormula ι) :
    Satisfies val x (.neg ψ) ↔ ¬ Satisfies val x ψ := Iff.rfl

@[simp]
lemma satisfies_and (val : ι → E → ℝ) (x : ℕ → E) (ψ₁ ψ₂ : GroundFormula ι) :
    Satisfies val x (.and ψ₁ ψ₂) ↔ Satisfies val x ψ₁ ∧ Satisfies val x ψ₂ := Iff.rfl

/-- Derived disjunction `ψ₁ ∨ ψ₂ := ¬(¬ψ₁ ∧ ¬ψ₂)` in `GroundFormula`. -/
@[expose] def or (ψ₁ ψ₂ : GroundFormula ι) : GroundFormula ι :=
  .neg (.and (.neg ψ₁) (.neg ψ₂))

@[simp]
lemma satisfies_or (val : ι → E → ℝ) (x : ℕ → E) (ψ₁ ψ₂ : GroundFormula ι) :
    Satisfies val x (or ψ₁ ψ₂) ↔ Satisfies val x ψ₁ ∨ Satisfies val x ψ₂ := by
  simp only [or, satisfies_neg, satisfies_and]
  tauto

/-- Finite conjunction over a nonempty list of ground formulas indexed by `0, …, n`. -/
@[expose] def bigAnd (f : ℕ → GroundFormula ι) : ℕ → GroundFormula ι
  | 0 => f 0
  | n + 1 => .and (bigAnd f n) (f (n + 1))

/-- Finite disjunction over a nonempty list of ground formulas indexed by `0, …, n`. -/
@[expose] def bigOr (f : ℕ → GroundFormula ι) : ℕ → GroundFormula ι
  | 0 => f 0
  | n + 1 => or (bigOr f n) (f (n + 1))

lemma satisfies_bigAnd (val : ι → E → ℝ) (x : ℕ → E) (f : ℕ → GroundFormula ι) :
    ∀ n : ℕ, Satisfies val x (bigAnd f n) ↔ ∀ i ≤ n, Satisfies val x (f i)
  | 0 => by
      simp [bigAnd]
  | n + 1 => by
      simp only [bigAnd, satisfies_and, satisfies_bigAnd val x f n]
      constructor
      · rintro ⟨h₁, h₂⟩ i hi
        rcases Nat.lt_or_eq_of_le hi with hlt | rfl
        · exact h₁ i (Nat.lt_succ_iff.mp hlt)
        · exact h₂
      · intro h
        exact ⟨fun i hi ↦ h i (Nat.le_succ_of_le hi), h (n + 1) le_rfl⟩

lemma satisfies_bigOr (val : ι → E → ℝ) (x : ℕ → E) (f : ℕ → GroundFormula ι) :
    ∀ n : ℕ, Satisfies val x (bigOr f n) ↔ ∃ i ≤ n, Satisfies val x (f i)
  | 0 => by
      simp [bigOr]
  | n + 1 => by
      simp only [bigOr, satisfies_or, satisfies_bigOr val x f n]
      constructor
      · rintro (⟨i, hi, hfi⟩ | h)
        · exact ⟨i, Nat.le_succ_of_le hi, hfi⟩
        · exact ⟨n + 1, le_rfl, h⟩
      · rintro ⟨i, hi, hfi⟩
        rcases Nat.lt_or_eq_of_le hi with hlt | rfl
        · exact Or.inl ⟨i, Nat.lt_succ_iff.mp hlt, hfi⟩
        · exact Or.inr hfi

end GroundFormula

/-- Compiles a discrete-time STL formula at time `k` into an equivalent time-indexed
propositional formula using only atomic predicates, negation, and conjunction. -/
@[expose] def compileGround : Formula ι → ℕ → GroundFormula ι
  | .pred p, k => .atom k p
  | .neg φ, k => .neg (compileGround φ k)
  | .and φ₁ φ₂, k => .and (compileGround φ₁ k) (compileGround φ₂ k)
  | .or φ₁ φ₂, k => GroundFormula.or (compileGround φ₁ k) (compileGround φ₂ k)
  | .imp φ₁ φ₂, k => GroundFormula.or (.neg (compileGround φ₁ k)) (compileGround φ₂ k)
  | .eventually I φ, k =>
      GroundFormula.bigOr (fun d ↦ compileGround φ (k + I.start + d)) (I.stop - I.start)
  | .always I φ, k =>
      GroundFormula.bigAnd (fun d ↦ compileGround φ (k + I.start + d)) (I.stop - I.start)
  | .until I φ₁ φ₂, k =>
      GroundFormula.bigOr
        (fun d ↦
          .and
            (GroundFormula.bigAnd (fun m ↦ compileGround φ₁ (k + I.start + m)) d)
            (compileGround φ₂ (k + I.start + d)))
        (I.stop - I.start)

/-- Satisfaction of `compileGround φ k` is equivalent to satisfaction of `φ` at time `k`. -/
theorem satisfies_compileGround (val : ι → E → ℝ) (x : ℕ → E) :
    ∀ (φ : Formula ι) (k : ℕ),
      (compileGround φ k).Satisfies val x ↔ Satisfies val x k φ
  | .pred p, k => Iff.rfl
  | .neg φ, k => not_congr (satisfies_compileGround val x φ k)
  | .and φ₁ φ₂, k =>
      and_congr (satisfies_compileGround val x φ₁ k) (satisfies_compileGround val x φ₂ k)
  | .or φ₁ φ₂, k => by
      simp only [compileGround, GroundFormula.satisfies_or, satisfies_or]
      exact or_congr (satisfies_compileGround val x φ₁ k) (satisfies_compileGround val x φ₂ k)
  | .imp φ₁ φ₂, k => by
      simp only [compileGround, GroundFormula.satisfies_or, GroundFormula.satisfies_neg,
        satisfies_imp, satisfies_compileGround val x φ₁ k, satisfies_compileGround val x φ₂ k]
      tauto
  | .eventually I φ, k => by
      simp only [compileGround, GroundFormula.satisfies_bigOr, satisfies_eventually]
      constructor
      · rintro ⟨d, hd, hφ⟩
        refine ⟨I.start + d, Nat.le_add_right _ _, by have := I.le_stop; omega, ?_⟩
        rw [← Nat.add_assoc]
        exact (satisfies_compileGround val x φ (k + I.start + d)).mp hφ
      · rintro ⟨j, hj₁, hj₂, hφ⟩
        refine ⟨j - I.start, by omega, ?_⟩
        rw [satisfies_compileGround]
        have hkj : k + I.start + (j - I.start) = k + j := by omega
        rwa [hkj]
  | .always I φ, k => by
      simp only [compileGround, GroundFormula.satisfies_bigAnd, satisfies_always]
      constructor
      · intro h j hj₁ hj₂
        have hd := h (j - I.start) (by omega)
        rw [satisfies_compileGround] at hd
        have hkj : k + I.start + (j - I.start) = k + j := by omega
        rwa [hkj] at hd
      · intro h d hd
        rw [satisfies_compileGround, Nat.add_assoc]
        exact h (I.start + d) (Nat.le_add_right _ _) (by have := I.le_stop; omega)
  | .until I φ₁ φ₂, k => by
      simp only [compileGround, GroundFormula.satisfies_bigOr, GroundFormula.satisfies_and,
        GroundFormula.satisfies_bigAnd, satisfies_until]
      constructor
      · rintro ⟨d, hd, hφ₁, hφ₂⟩
        refine ⟨I.start + d, Nat.le_add_right _ _, by have := I.le_stop; omega, ?_, ?_⟩
        · rw [← Nat.add_assoc]
          exact (satisfies_compileGround val x φ₂ (k + I.start + d)).mp hφ₂
        · intro l hl₁ hl₂
          have hm := hφ₁ (l - I.start) (by omega)
          rw [satisfies_compileGround] at hm
          have hkl : k + I.start + (l - I.start) = k + l := by omega
          rwa [hkl] at hm
      · rintro ⟨j, hj₁, hj₂, hφ₂, hφ₁⟩
        refine ⟨j - I.start, by omega, ?_, ?_⟩
        · intro m hm
          rw [satisfies_compileGround, Nat.add_assoc]
          exact hφ₁ (I.start + m) (Nat.le_add_right _ _) (by omega)
        · rw [satisfies_compileGround]
          have hkj : k + I.start + (j - I.start) = k + j := by omega
          rwa [hkj]

/-- Every discrete-time STL formula evaluated at a fixed time `k` is uniformly equivalent over
all predicate valuations and signals to a time-indexed propositional formula built only from
atomic predicates, negation, and conjunction. -/
theorem exists_groundFormula_equiv (φ : Formula ι) (k : ℕ) :
    ∃ ψ : GroundFormula ι,
      ∀ (val : ι → E → ℝ) (x : ℕ → E), ψ.Satisfies val x ↔ Satisfies val x k φ :=
  ⟨compileGround φ k, fun val x ↦ satisfies_compileGround val x φ k⟩

/-! ### Soundness and Completeness of Exact Space Robustness -/

private theorem soundness_pair (val : ι → E → ℝ) (x : ℕ → E) :
    ∀ (φ : Formula ι) (k : ℕ),
      (0 < spaceRobustness val x k φ → Satisfies val x k φ) ∧
      (spaceRobustness val x k φ < 0 → ¬ Satisfies val x k φ)
  | .pred p, k =>
      ⟨fun h ↦ le_of_lt h, fun h hsat ↦ not_lt.mpr hsat h⟩
  | .neg φ, k => by
      obtain ⟨hpos, hneg⟩ := soundness_pair val x φ k
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · simp only [spaceRobustness_neg, Left.neg_pos_iff] at h
        exact hneg h
      · simp only [spaceRobustness_neg, Left.neg_neg_iff] at h
        simp only [satisfies_neg, not_not]
        exact hpos h
  | .and φ₁ φ₂, k => by
      obtain ⟨hpos₁, hneg₁⟩ := soundness_pair val x φ₁ k
      obtain ⟨hpos₂, hneg₂⟩ := soundness_pair val x φ₂ k
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · simp only [spaceRobustness_and, lt_min_iff] at h
        exact ⟨hpos₁ h.1, hpos₂ h.2⟩
      · simp only [spaceRobustness_and, min_lt_iff] at h
        rintro ⟨hs₁, hs₂⟩
        rcases h with h₁ | h₂
        · exact hneg₁ h₁ hs₁
        · exact hneg₂ h₂ hs₂
  | .or φ₁ φ₂, k => by
      obtain ⟨hpos₁, hneg₁⟩ := soundness_pair val x φ₁ k
      obtain ⟨hpos₂, hneg₂⟩ := soundness_pair val x φ₂ k
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · simp only [spaceRobustness_or, lt_max_iff] at h
        exact h.imp hpos₁ hpos₂
      · simp only [spaceRobustness_or, max_lt_iff] at h
        rintro (hs₁ | hs₂)
        · exact hneg₁ h.1 hs₁
        · exact hneg₂ h.2 hs₂
  | .imp φ₁ φ₂, k => by
      obtain ⟨hpos₁, hneg₁⟩ := soundness_pair val x φ₁ k
      obtain ⟨hpos₂, hneg₂⟩ := soundness_pair val x φ₂ k
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · simp only [spaceRobustness_imp, lt_max_iff, Left.neg_pos_iff] at h
        intro hs₁
        rcases h with h₁ | h₂
        · exact False.elim (hneg₁ h₁ hs₁)
        · exact hpos₂ h₂
      · simp only [spaceRobustness_imp, max_lt_iff, Left.neg_neg_iff] at h
        intro himp
        exact hneg₂ h.2 (himp (hpos₁ h.1))
  | .eventually I φ, k => by
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · simp only [spaceRobustness_eventually, Finset.lt_sup'_iff] at h
        obtain ⟨i, -, hi⟩ := h
        rw [satisfies_eventually_iff_exists_fin]
        exact ⟨i, (soundness_pair val x φ (I.timeAt k i)).1 hi⟩
      · simp only [spaceRobustness_eventually, Finset.sup'_lt_iff] at h
        rw [satisfies_eventually_iff_exists_fin]
        rintro ⟨i, hsat⟩
        exact (soundness_pair val x φ (I.timeAt k i)).2 (h i (Finset.mem_univ i)) hsat
  | .always I φ, k => by
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · simp only [spaceRobustness_always, Finset.lt_inf'_iff] at h
        rw [satisfies_always_iff_forall_fin]
        intro i
        exact (soundness_pair val x φ (I.timeAt k i)).1 (h i (Finset.mem_univ i))
      · simp only [spaceRobustness_always, Finset.inf'_lt_iff] at h
        obtain ⟨i, -, hi⟩ := h
        rw [satisfies_always_iff_forall_fin]
        intro hall
        exact (soundness_pair val x φ (I.timeAt k i)).2 hi (hall i)
  | .until I φ₁ φ₂, k => by
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · simp only [spaceRobustness_until_eq_sup'_min_always, spaceRobustness_always,
          Finset.lt_sup'_iff, lt_min_iff, Finset.lt_inf'_iff] at h
        obtain ⟨j, -, hj₁, hj₂⟩ := h
        rw [satisfies_until_iff_exists_fin]
        refine ⟨j, ?_, (soundness_pair val x φ₂ (I.timeAt k j)).1 hj₂⟩
        rw [satisfies_always_iff_forall_fin]
        intro l
        exact (soundness_pair val x φ₁ ((I.prefixInterval j).timeAt k l)).1
          (hj₁ l (Finset.mem_univ l))
      · simp only [spaceRobustness_until_eq_sup'_min_always, spaceRobustness_always,
          Finset.sup'_lt_iff, min_lt_iff, Finset.inf'_lt_iff] at h
        rw [satisfies_until_iff_exists_fin]
        rintro ⟨j, hj₁, hj₂⟩
        rcases h j (Finset.mem_univ j) with ⟨l, -, hlt₁⟩ | hlt₂
        · rw [satisfies_always_iff_forall_fin] at hj₁
          exact (soundness_pair val x φ₁ ((I.prefixInterval j).timeAt k l)).2 hlt₁ (hj₁ l)
        · exact (soundness_pair val x φ₂ (I.timeAt k j)).2 hlt₂ hj₂

/-- Soundness (positive margin): strictly positive space robustness implies Boolean
satisfaction. -/
theorem satisfies_of_spaceRobustness_pos (val : ι → E → ℝ) (x : ℕ → E) (k : ℕ) (φ : Formula ι)
    (h : 0 < spaceRobustness val x k φ) :
    Satisfies val x k φ :=
  (soundness_pair val x φ k).1 h

/-- Soundness (negative margin): strictly negative space robustness implies Boolean
dissatisfaction. -/
theorem not_satisfies_of_spaceRobustness_neg (val : ι → E → ℝ) (x : ℕ → E) (k : ℕ)
    (φ : Formula ι) (h : spaceRobustness val x k φ < 0) :
    ¬ Satisfies val x k φ :=
  (soundness_pair val x φ k).2 h

/-- Completeness: Boolean satisfaction implies nonnegative space robustness. -/
theorem spaceRobustness_nonneg_of_satisfies (val : ι → E → ℝ) (x : ℕ → E) (k : ℕ)
    (φ : Formula ι) (h : Satisfies val x k φ) :
    0 ≤ spaceRobustness val x k φ := by
  by_contra hlt
  push Not at hlt
  exact not_satisfies_of_spaceRobustness_neg val x k φ hlt h

/-- Away from the zero-robustness boundary, Boolean satisfaction is equivalent to nonnegative
space robustness for arbitrary STL formulas. -/
theorem satisfies_iff_spaceRobustness_nonneg_of_ne_zero (val : ι → E → ℝ) (x : ℕ → E) (k : ℕ)
    (φ : Formula ι) (hne : spaceRobustness val x k φ ≠ 0) :
    Satisfies val x k φ ↔ 0 ≤ spaceRobustness val x k φ := by
  constructor
  · exact spaceRobustness_nonneg_of_satisfies val x k φ
  · intro hnn
    exact satisfies_of_spaceRobustness_pos val x k φ (lt_of_le_of_ne hnn hne.symm)

/-- For negation- and implication-free (positive) STL formulas, Boolean satisfaction is
unconditionally equivalent to nonnegative space robustness, including on the zero boundary. -/
theorem satisfies_iff_spaceRobustness_nonneg_of_isPositive (val : ι → E → ℝ) (x : ℕ → E) :
    ∀ (φ : Formula ι) (k : ℕ),
      φ.IsPositive → (Satisfies val x k φ ↔ 0 ≤ spaceRobustness val x k φ)
  | .pred p, k, _ => Iff.rfl
  | .neg _, _, hpos => False.elim hpos
  | .and φ₁ φ₂, k, ⟨hp₁, hp₂⟩ => by
      simp only [satisfies_and, spaceRobustness_and, le_min_iff,
        satisfies_iff_spaceRobustness_nonneg_of_isPositive val x φ₁ k hp₁,
        satisfies_iff_spaceRobustness_nonneg_of_isPositive val x φ₂ k hp₂]
  | .or φ₁ φ₂, k, ⟨hp₁, hp₂⟩ => by
      simp only [satisfies_or, spaceRobustness_or, le_max_iff,
        satisfies_iff_spaceRobustness_nonneg_of_isPositive val x φ₁ k hp₁,
        satisfies_iff_spaceRobustness_nonneg_of_isPositive val x φ₂ k hp₂]
  | .imp _ _, _, hpos => False.elim hpos
  | .eventually I φ, k, hp => by
      rw [satisfies_eventually_iff_exists_fin, spaceRobustness_eventually, Finset.le_sup'_iff]
      constructor
      · rintro ⟨i, hi⟩
        exact ⟨i, Finset.mem_univ i,
          (satisfies_iff_spaceRobustness_nonneg_of_isPositive val x φ (I.timeAt k i) hp).mp hi⟩
      · rintro ⟨i, -, hi⟩
        exact ⟨i,
          (satisfies_iff_spaceRobustness_nonneg_of_isPositive val x φ (I.timeAt k i) hp).mpr hi⟩
  | .always I φ, k, hp => by
      rw [satisfies_always_iff_forall_fin, spaceRobustness_always, Finset.le_inf'_iff]
      constructor
      · intro h i _
        exact (satisfies_iff_spaceRobustness_nonneg_of_isPositive val x φ (I.timeAt k i) hp).mp
          (h i)
      · intro h i
        exact (satisfies_iff_spaceRobustness_nonneg_of_isPositive val x φ (I.timeAt k i) hp).mpr
          (h i (Finset.mem_univ i))
  | .until I φ₁ φ₂, k, ⟨hp₁, hp₂⟩ => by
      rw [satisfies_until_iff_exists_fin, spaceRobustness_until_eq_sup'_min_always,
        Finset.le_sup'_iff]
      constructor
      · rintro ⟨j, hj₁, hj₂⟩
        rw [satisfies_always_iff_forall_fin] at hj₁
        refine ⟨j, Finset.mem_univ j, le_min ?_ ?_⟩
        · rw [spaceRobustness_always, Finset.le_inf'_iff]
          intro l _
          exact (satisfies_iff_spaceRobustness_nonneg_of_isPositive val x φ₁
            ((I.prefixInterval j).timeAt k l) hp₁).mp (hj₁ l)
        · exact (satisfies_iff_spaceRobustness_nonneg_of_isPositive val x φ₂
            (I.timeAt k j) hp₂).mp hj₂
      · rintro ⟨j, -, hj⟩
        rw [le_min_iff, spaceRobustness_always, Finset.le_inf'_iff] at hj
        refine ⟨j, ?_,
          (satisfies_iff_spaceRobustness_nonneg_of_isPositive val x φ₂
            (I.timeAt k j) hp₂).mpr hj.2⟩
        rw [satisfies_always_iff_forall_fin]
        intro l
        exact (satisfies_iff_spaceRobustness_nonneg_of_isPositive val x φ₁
          ((I.prefixInterval j).timeAt k l) hp₁).mpr (hj.1 l (Finset.mem_univ l))

end Semantics

/-! ### Boundary Sharpness and Concrete Euclidean Witnesses -/

/-- Sharpness of the zero-robustness boundary: on the negated smooth predicate `¬ (f(x) ≥ 0)`
with `f = id` (`C^∞`) and the constant zero signal, the exact space robustness vanishes (`0 ≥ 0`)
while Boolean satisfaction fails. -/
theorem exists_neg_spaceRobustness_zero_not_satisfies :
    ∃ (f : ℝ → ℝ) (x : ℕ → ℝ),
      ContDiff ℝ (⊤ : WithTop ℕ∞) f ∧
      spaceRobustness (fun (_ : Unit) ↦ f) x 0 (.neg (.pred ())) = 0 ∧
      ¬ Satisfies (fun (_ : Unit) ↦ f) x 0 (.neg (.pred ())) := by
  refine ⟨id, fun _ ↦ (0 : ℝ), contDiff_id, ?_, ?_⟩
  · simp
  · simp

private noncomputable def euclid2 (a b : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![a, b]

private lemma euclid2_apply_zero (a b : ℝ) : euclid2 a b 0 = a := rfl

private lemma euclid2_apply_one (a b : ℝ) : euclid2 a b 1 = b := rfl

/-- Concrete `EuclideanSpace ℝ (Fin 2)` witness exhibiting both a satisfied and a violated
trajectory for the bounded `eventually` operator `F_{[0, 2]} (x₀ ≥ 0)`. -/
private theorem exists_euclidean_eventually_witness :
    ∃ (val : Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ) (I : TimeInterval)
      (xSat xViol : ℕ → EuclideanSpace ℝ (Fin 2)),
      Satisfies val xSat 0 (.eventually I (.pred 0)) ∧
      0 < spaceRobustness val xSat 0 (.eventually I (.pred 0)) ∧
      ¬ Satisfies val xViol 0 (.eventually I (.pred 0)) ∧
      spaceRobustness val xViol 0 (.eventually I (.pred 0)) < 0 := by
  let val : Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ v ↦ v 0
  let I : TimeInterval := ⟨0, 2, by omega⟩
  let xSat : ℕ → EuclideanSpace ℝ (Fin 2) := fun t ↦ if t = 1 then euclid2 1 0 else euclid2 (-1) 0
  let xViol : ℕ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ euclid2 (-1) 0
  have hsatPos : 0 < spaceRobustness val xSat 0 (.eventually I (.pred 0)) := by
    rw [spaceRobustness_eventually, Finset.lt_sup'_iff]
    refine ⟨⟨1, by decide⟩, Finset.mem_univ _, ?_⟩
    simp [val, I, xSat, TimeInterval.timeAt, euclid2_apply_zero]
  have hviolNeg : spaceRobustness val xViol 0 (.eventually I (.pred 0)) < 0 := by
    rw [spaceRobustness_eventually, Finset.sup'_lt_iff]
    intro i _
    simp [val, xViol, euclid2_apply_zero]
  exact ⟨val, I, xSat, xViol,
    satisfies_of_spaceRobustness_pos val xSat 0 _ hsatPos,
    hsatPos,
    not_satisfies_of_spaceRobustness_neg val xViol 0 _ hviolNeg,
    hviolNeg⟩

/-- Concrete `EuclideanSpace ℝ (Fin 2)` witness exhibiting both a satisfied and a violated
trajectory for the bounded `always` operator `G_{[0, 2]} (x₀ ≥ 0)`. -/
private theorem exists_euclidean_always_witness :
    ∃ (val : Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ) (I : TimeInterval)
      (xSat xViol : ℕ → EuclideanSpace ℝ (Fin 2)),
      Satisfies val xSat 0 (.always I (.pred 0)) ∧
      0 < spaceRobustness val xSat 0 (.always I (.pred 0)) ∧
      ¬ Satisfies val xViol 0 (.always I (.pred 0)) ∧
      spaceRobustness val xViol 0 (.always I (.pred 0)) < 0 := by
  let val : Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ v ↦ v 0
  let I : TimeInterval := ⟨0, 2, by omega⟩
  let xSat : ℕ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ euclid2 1 0
  let xViol : ℕ → EuclideanSpace ℝ (Fin 2) := fun t ↦ if t = 2 then euclid2 (-1) 0 else euclid2 1 0
  have hsatPos : 0 < spaceRobustness val xSat 0 (.always I (.pred 0)) := by
    rw [spaceRobustness_always, Finset.lt_inf'_iff]
    intro i _
    simp [val, xSat, euclid2_apply_zero]
  have hviolNeg : spaceRobustness val xViol 0 (.always I (.pred 0)) < 0 := by
    rw [spaceRobustness_always, Finset.inf'_lt_iff]
    refine ⟨⟨2, by decide⟩, Finset.mem_univ _, ?_⟩
    simp [val, I, xViol, TimeInterval.timeAt, euclid2_apply_zero]
  exact ⟨val, I, xSat, xViol,
    satisfies_of_spaceRobustness_pos val xSat 0 _ hsatPos,
    hsatPos,
    not_satisfies_of_spaceRobustness_neg val xViol 0 _ hviolNeg,
    hviolNeg⟩

/-- Concrete `EuclideanSpace ℝ (Fin 2)` witness exhibiting both a satisfied and a violated
trajectory for the bounded `until` operator `(x₀ ≥ 0) U_{[0, 2]} (x₁ ≥ 0)`. -/
private theorem exists_euclidean_until_witness :
    ∃ (val : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ) (I : TimeInterval)
      (xSat xViol : ℕ → EuclideanSpace ℝ (Fin 2)),
      Satisfies val xSat 0 (.until I (.pred 0) (.pred 1)) ∧
      0 < spaceRobustness val xSat 0 (.until I (.pred 0) (.pred 1)) ∧
      ¬ Satisfies val xViol 0 (.until I (.pred 0) (.pred 1)) ∧
      spaceRobustness val xViol 0 (.until I (.pred 0) (.pred 1)) < 0 := by
  let val : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := fun p v ↦ v p
  let I : TimeInterval := ⟨0, 2, by omega⟩
  let xSat : ℕ → EuclideanSpace ℝ (Fin 2) := fun t ↦
    if t = 0 then euclid2 1 (-1)
    else if t = 1 then euclid2 1 1
    else euclid2 (-1) (-1)
  let xViol : ℕ → EuclideanSpace ℝ (Fin 2) := fun t ↦
    if t = 0 then euclid2 (-1) (-1)
    else euclid2 1 1
  have hsatPos : 0 < spaceRobustness val xSat 0 (.until I (.pred 0) (.pred 1)) := by
    rw [spaceRobustness_until_eq_sup'_min_always, Finset.lt_sup'_iff]
    refine ⟨⟨1, by decide⟩, Finset.mem_univ _, lt_min ?_ ?_⟩
    · rw [spaceRobustness_always, Finset.lt_inf'_iff]
      intro l _
      have hl : l.val = 0 ∨ l.val = 1 := by
        have hlt : l.val < 2 := by simpa [I] using l.isLt
        omega
      rcases hl with h0 | h1
      · simp [val, I, xSat, TimeInterval.prefixInterval_timeAt, h0, euclid2_apply_zero]
      · simp [val, I, xSat, TimeInterval.prefixInterval_timeAt, h1, euclid2_apply_zero]
    · simp [val, I, xSat, TimeInterval.timeAt, euclid2_apply_one]
  have hviolNeg : spaceRobustness val xViol 0 (.until I (.pred 0) (.pred 1)) < 0 := by
    rw [spaceRobustness_until_eq_sup'_min_always, Finset.sup'_lt_iff]
    intro j _
    rw [min_lt_iff]
    left
    rw [spaceRobustness_always, Finset.inf'_lt_iff]
    refine ⟨⟨0, (I.prefixInterval j).length_pos⟩, Finset.mem_univ _, ?_⟩
    simp [val, I, xViol, euclid2_apply_zero]
  exact ⟨val, I, xSat, xViol,
    satisfies_of_spaceRobustness_pos val xSat 0 _ hsatPos,
    hsatPos,
    not_satisfies_of_spaceRobustness_neg val xViol 0 _ hviolNeg,
    hviolNeg⟩

end PaperLib.SignalTemporalLogic
