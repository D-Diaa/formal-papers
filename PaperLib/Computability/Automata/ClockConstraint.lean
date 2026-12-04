module

public import Mathlib.Basic.NNReal.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Set.Lattice.Indexed

import Mathlib.Tactic.Linarith

/-!
# Clock Valuations, Clock Constraints, Zones, and Timer Environments

This module formalizes the Alur--Dill foundation of clocks, clock valuations, diagonal clock
constraints, semantic clock zones (including weak past and clock-reset images), and partial
timer environments over $\mathbb{R}_{\ge 0}$.

## Main declarations

- `TimedAutomata.ClockValuation`, `TimedAutomata.ClockValuation.zero`,
  `TimedAutomata.ClockValuation.const`, `TimedAutomata.ClockValuation.delay`,
  `TimedAutomata.ClockValuation.reset`: total clock valuations $\nu : X \to \mathbb{R}_{\ge 0}$,
  initial valuation $\nu_0$, uniform time delay $\nu + t$, and finite clock reset
  $\nu[\lambda \mapsto 0]$.
- `TimedAutomata.ClockConstraint`, `TimedAutomata.ClockConstraint.clocks`,
  `TimedAutomata.ClockConstraint.Satisfies`, `TimedAutomata.ClockConstraint.Entails`,
  `TimedAutomata.ClockConstraint.IsWeakPastOf`: inductive syntax of Boolean combinations of
  atomic clock and clock-difference guards over $\mathbb{N}$, syntactic clock set, satisfaction
  $\nu \models \delta$, semantic entailment, and syntactic weak past.
- `TimedAutomata.ClockZone`, `TimedAutomata.ClockConstraint.toZone`,
  `TimedAutomata.ClockZone.weakPast`, `TimedAutomata.ClockZone.resetImage`,
  `TimedAutomata.ClockZone.IsPastClosed`: semantic clock zones
  $Z \subseteq (X \to \mathbb{R}_{\ge 0})$, weak past $\downarrow Z$, reset image
  $Z[\lambda \mapsto 0]$, and past-closure.
- `TimedAutomata.TimerEnv`, `TimedAutomata.TimerEnv.empty`, `TimedAutomata.TimerEnv.update`,
  `TimedAutomata.TimerEnv.reset`, `TimedAutomata.TimerEnv.delay`,
  `TimedAutomata.TimerEnv.Disjoint`, `TimedAutomata.TimerEnv.union`,
  `TimedAutomata.TimerEnv.InDomain`, `TimedAutomata.TimerEnv.Satisfies`,
  `TimedAutomata.TimerEnv.SatisfiesInDomain`: partial timer environments
  $\theta : T \rightharpoonup \mathbb{R}_{\ge 0}$ with disjoint union, time delay, timer reset,
  and raw as well as active-domain guard satisfaction.
-/

public section

open scoped NNReal

namespace TimedAutomata

universe u

/-! ### Clock Valuations -/

/-- A clock valuation assigns each clock in `Clock` a non-negative real value in
$\mathbb{R}_{\ge 0}$. -/
abbrev ClockValuation (Clock : Type u) : Type u := Clock → ℝ≥0

namespace ClockValuation

variable {Clock : Type u}

/-- The initial clock valuation $\nu_0$ assigning $0$ to every clock. -/
def zero : ClockValuation Clock := fun _ ↦ 0

lemma zero_def : (zero : ClockValuation Clock) = fun _ ↦ 0 := by rfl

@[simp]
lemma zero_apply (x : Clock) : (zero : ClockValuation Clock) x = 0 := by rfl

/-- The constant clock valuation assigning $t \in \mathbb{R}_{\ge 0}$ to every clock. -/
def const (t : ℝ≥0) : ClockValuation Clock := fun _ ↦ t

lemma const_def (t : ℝ≥0) : (const t : ClockValuation Clock) = fun _ ↦ t := by rfl

@[simp]
lemma const_apply (t : ℝ≥0) (x : Clock) : (const t : ClockValuation Clock) x = t := by rfl

@[simp]
lemma const_zero : (const 0 : ClockValuation Clock) = zero := by rfl

/-- Time delay $\nu + t$, advancing every clock uniformly by $t \in \mathbb{R}_{\ge 0}$. -/
def delay (ν : ClockValuation Clock) (t : ℝ≥0) : ClockValuation Clock :=
  fun x ↦ ν x + t

lemma delay_def (ν : ClockValuation Clock) (t : ℝ≥0) :
    ν.delay t = fun x ↦ ν x + t := by rfl

@[simp]
lemma delay_apply (ν : ClockValuation Clock) (t : ℝ≥0) (x : Clock) :
    ν.delay t x = ν x + t := by rfl

/-- Advancing a valuation by $0$ leaves it unchanged. -/
@[simp]
theorem delay_zero (ν : ClockValuation Clock) : ν.delay 0 = ν := by
  funext x
  simp

/-- Advancing by $t_1$ and then by $t_2$ equals advancing by $t_1 + t_2$. -/
@[simp]
theorem delay_add (ν : ClockValuation Clock) (t₁ t₂ : ℝ≥0) :
    (ν.delay t₁).delay t₂ = ν.delay (t₁ + t₂) := by
  funext x
  simp [add_assoc]

@[simp]
theorem zero_delay (t : ℝ≥0) : (zero : ClockValuation Clock).delay t = const t := by
  funext x
  simp

/-- Clock reset $\nu[\lambda \mapsto 0]$, setting every clock in the finite set $\lambda$ to $0$
and leaving all other clocks unchanged. -/
def reset [DecidableEq Clock] (ν : ClockValuation Clock) (R : Finset Clock) :
    ClockValuation Clock :=
  fun x ↦ if x ∈ R then 0 else ν x

lemma reset_def [DecidableEq Clock] (ν : ClockValuation Clock) (R : Finset Clock) :
    ν.reset R = fun x ↦ if x ∈ R then 0 else ν x := by rfl

@[simp]
lemma reset_apply [DecidableEq Clock] (ν : ClockValuation Clock) (R : Finset Clock) (x : Clock) :
    ν.reset R x = if x ∈ R then 0 else ν x := by rfl

lemma reset_apply_of_mem [DecidableEq Clock] {ν : ClockValuation Clock} {R : Finset Clock}
    {x : Clock} (hx : x ∈ R) : ν.reset R x = 0 := by
  simp [hx]

lemma reset_apply_of_notMem [DecidableEq Clock] {ν : ClockValuation Clock} {R : Finset Clock}
    {x : Clock} (hx : x ∉ R) : ν.reset R x = ν x := by
  simp [hx]

/-- Resetting the empty set of clocks leaves a valuation unchanged. -/
@[simp]
theorem reset_empty [DecidableEq Clock] (ν : ClockValuation Clock) : ν.reset ∅ = ν := by
  funext x
  simp

/-- Sequentially resetting $R_1$ then $R_2$ equals resetting $R_1 \cup R_2$. -/
@[simp]
theorem reset_reset [DecidableEq Clock] (ν : ClockValuation Clock) (R₁ R₂ : Finset Clock) :
    (ν.reset R₁).reset R₂ = ν.reset (R₁ ∪ R₂) := by
  funext x
  by_cases h₂ : x ∈ R₂ <;> by_cases h₁ : x ∈ R₁ <;> simp [h₁, h₂]

/-- Resetting the same clock set twice is idempotent. -/
theorem reset_idemp [DecidableEq Clock] (ν : ClockValuation Clock) (R : Finset Clock) :
    (ν.reset R).reset R = ν.reset R := by
  simp

/-- Resetting clocks on the zero valuation leaves it unchanged. -/
@[simp]
theorem zero_reset [DecidableEq Clock] (R : Finset Clock) :
    (zero : ClockValuation Clock).reset R = zero := by
  funext x
  simp

end ClockValuation

/-! ### Clock Constraints -/

/-- Inductive syntax of diagonal clock constraints $\delta \in \mathbb{G}(X)$ over a clock type
`Clock` with natural-number constants. -/
inductive ClockConstraint (Clock : Type u) : Type u
  /-- The tautological constraint $\mathrm{true}$. -/
  | true : ClockConstraint Clock
  /-- Strict lower bound $x > n$. -/
  | gt (x : Clock) (n : ℕ) : ClockConstraint Clock
  /-- Exact equality $x = n$. -/
  | eq (x : Clock) (n : ℕ) : ClockConstraint Clock
  /-- Strict clock difference $x - y > n$. -/
  | diffGt (x y : Clock) (n : ℕ) : ClockConstraint Clock
  /-- Exact clock difference $x - y = n$. -/
  | diffEq (x y : Clock) (n : ℕ) : ClockConstraint Clock
  /-- Boolean negation $\neg \delta$. -/
  | not (δ : ClockConstraint Clock) : ClockConstraint Clock
  /-- Boolean conjunction $\delta_1 \land \delta_2$. -/
  | and (δ₁ δ₂ : ClockConstraint Clock) : ClockConstraint Clock
  deriving DecidableEq, Repr

namespace ClockConstraint

variable {Clock : Type u}

/-- The unsatisfiable constraint $\mathrm{false} := \neg \mathrm{true}$. -/
def false : ClockConstraint Clock := .not .true

lemma false_def : (false : ClockConstraint Clock) = .not .true := by rfl

/-- Boolean disjunction $\delta_1 \lor \delta_2 := \neg(\neg\delta_1 \land \neg\delta_2)$. -/
def or (δ₁ δ₂ : ClockConstraint Clock) : ClockConstraint Clock :=
  .not (.and (.not δ₁) (.not δ₂))

lemma or_def (δ₁ δ₂ : ClockConstraint Clock) :
    δ₁.or δ₂ = .not (.and (.not δ₁) (.not δ₂)) := by rfl

/-- Non-strict upper bound $x \le n := \neg(x > n)$. -/
def le (x : Clock) (n : ℕ) : ClockConstraint Clock := .not (.gt x n)

lemma le_def (x : Clock) (n : ℕ) : le x n = .not (.gt x n) := by rfl

/-- Strict upper bound $x < n := \neg(x > n) \land \neg(x = n)$. -/
def lt (x : Clock) (n : ℕ) : ClockConstraint Clock := .and (.not (.gt x n)) (.not (.eq x n))

lemma lt_def (x : Clock) (n : ℕ) : lt x n = .and (.not (.gt x n)) (.not (.eq x n)) := by rfl

/-- Non-strict lower bound $x \ge n := (x > n) \lor (x = n)$. -/
def ge (x : Clock) (n : ℕ) : ClockConstraint Clock := or (.gt x n) (.eq x n)

lemma ge_def (x : Clock) (n : ℕ) : ge x n = or (.gt x n) (.eq x n) := by rfl

/-- Non-strict difference upper bound $x - y \le n := \neg(x - y > n)$. -/
def diffLe (x y : Clock) (n : ℕ) : ClockConstraint Clock := .not (.diffGt x y n)

lemma diffLe_def (x y : Clock) (n : ℕ) : diffLe x y n = .not (.diffGt x y n) := by rfl

/-- Strict difference upper bound $x - y < n := \neg(x - y > n) \land \neg(x - y = n)$. -/
def diffLt (x y : Clock) (n : ℕ) : ClockConstraint Clock :=
  .and (.not (.diffGt x y n)) (.not (.diffEq x y n))

lemma diffLt_def (x y : Clock) (n : ℕ) :
    diffLt x y n = .and (.not (.diffGt x y n)) (.not (.diffEq x y n)) := by rfl

/-- Non-strict difference lower bound $x - y \ge n := (x - y > n) \lor (x - y = n)$. -/
def diffGe (x y : Clock) (n : ℕ) : ClockConstraint Clock :=
  or (.diffGt x y n) (.diffEq x y n)

lemma diffGe_def (x y : Clock) (n : ℕ) :
    diffGe x y n = or (.diffGt x y n) (.diffEq x y n) := by rfl

/-- Finite disjunction $\bigvee_{\delta \in L} \delta$ of a list of clock constraints. -/
def disj : List (ClockConstraint Clock) → ClockConstraint Clock
  | [] => false
  | δ :: ds => or δ (disj ds)

@[simp]
lemma disj_nil : disj ([] : List (ClockConstraint Clock)) = false := by rfl

@[simp]
lemma disj_cons (δ : ClockConstraint Clock) (ds : List (ClockConstraint Clock)) :
    disj (δ :: ds) = or δ (disj ds) := by rfl

/-- The set of clocks occurring syntactically in a clock constraint. -/
def clocks : ClockConstraint Clock → Set Clock
  | .true => ∅
  | .gt x _ => {z | z = x}
  | .eq x _ => {z | z = x}
  | .diffGt x y _ => {z | z = x ∨ z = y}
  | .diffEq x y _ => {z | z = x ∨ z = y}
  | .not δ => δ.clocks
  | .and δ₁ δ₂ => δ₁.clocks ∪ δ₂.clocks

@[simp]
lemma mem_clocks_true (z : Clock) :
    z ∈ (ClockConstraint.true : ClockConstraint Clock).clocks ↔ False := by
  change z ∈ (∅ : Set Clock) ↔ False
  simp

@[simp]
lemma mem_clocks_gt (z x : Clock) (n : ℕ) :
    z ∈ (ClockConstraint.gt x n).clocks ↔ z = x := Iff.rfl

@[simp]
lemma mem_clocks_eq (z x : Clock) (n : ℕ) :
    z ∈ (ClockConstraint.eq x n).clocks ↔ z = x := Iff.rfl

@[simp]
lemma mem_clocks_diffGt (z x y : Clock) (n : ℕ) :
    z ∈ (ClockConstraint.diffGt x y n).clocks ↔ z = x ∨ z = y := Iff.rfl

@[simp]
lemma mem_clocks_diffEq (z x y : Clock) (n : ℕ) :
    z ∈ (ClockConstraint.diffEq x y n).clocks ↔ z = x ∨ z = y := Iff.rfl

@[simp]
lemma mem_clocks_not (z : Clock) (δ : ClockConstraint Clock) :
    z ∈ (ClockConstraint.not δ).clocks ↔ z ∈ δ.clocks := Iff.rfl

@[simp]
lemma mem_clocks_and (z : Clock) (δ₁ δ₂ : ClockConstraint Clock) :
    z ∈ (ClockConstraint.and δ₁ δ₂).clocks ↔ z ∈ δ₁.clocks ∨ z ∈ δ₂.clocks := by
  change z ∈ δ₁.clocks ∪ δ₂.clocks ↔ _
  simp only [Set.mem_union]

/-- Satisfaction relation $\nu \models \delta$ between a clock valuation and a clock constraint.
Differences $x - y$ are evaluated in $\mathbb{R}$ so negative differences are represented
faithfully without truncated subtraction. -/
def Satisfies (ν : ClockValuation Clock) : ClockConstraint Clock → Prop
  | .true => True
  | .gt x n => (n : ℝ) < (ν x : ℝ)
  | .eq x n => (ν x : ℝ) = (n : ℝ)
  | .diffGt x y n => (n : ℝ) < (ν x : ℝ) - (ν y : ℝ)
  | .diffEq x y n => (ν x : ℝ) - (ν y : ℝ) = (n : ℝ)
  | .not δ => ¬ δ.Satisfies ν
  | .and δ₁ δ₂ => δ₁.Satisfies ν ∧ δ₂.Satisfies ν

@[simp]
lemma satisfies_true (ν : ClockValuation Clock) :
    (ClockConstraint.true : ClockConstraint Clock).Satisfies ν ↔ True := Iff.rfl

@[simp]
lemma satisfies_gt (ν : ClockValuation Clock) (x : Clock) (n : ℕ) :
    (ClockConstraint.gt x n).Satisfies ν ↔ (n : ℝ) < (ν x : ℝ) := Iff.rfl

@[simp]
lemma satisfies_eq (ν : ClockValuation Clock) (x : Clock) (n : ℕ) :
    (ClockConstraint.eq x n).Satisfies ν ↔ (ν x : ℝ) = (n : ℝ) := Iff.rfl

@[simp]
lemma satisfies_diffGt (ν : ClockValuation Clock) (x y : Clock) (n : ℕ) :
    (ClockConstraint.diffGt x y n).Satisfies ν ↔ (n : ℝ) < (ν x : ℝ) - (ν y : ℝ) := Iff.rfl

@[simp]
lemma satisfies_diffEq (ν : ClockValuation Clock) (x y : Clock) (n : ℕ) :
    (ClockConstraint.diffEq x y n).Satisfies ν ↔ (ν x : ℝ) - (ν y : ℝ) = (n : ℝ) := Iff.rfl

@[simp]
lemma satisfies_not (ν : ClockValuation Clock) (δ : ClockConstraint Clock) :
    (ClockConstraint.not δ).Satisfies ν ↔ ¬ δ.Satisfies ν := Iff.rfl

@[simp]
lemma satisfies_and (ν : ClockValuation Clock) (δ₁ δ₂ : ClockConstraint Clock) :
    (ClockConstraint.and δ₁ δ₂).Satisfies ν ↔ δ₁.Satisfies ν ∧ δ₂.Satisfies ν := Iff.rfl

@[simp]
lemma satisfies_false (ν : ClockValuation Clock) :
    (ClockConstraint.false : ClockConstraint Clock).Satisfies ν ↔ False := by
  simp [false]

@[simp]
lemma satisfies_or (ν : ClockValuation Clock) (δ₁ δ₂ : ClockConstraint Clock) :
    (δ₁.or δ₂).Satisfies ν ↔ δ₁.Satisfies ν ∨ δ₂.Satisfies ν := by
  simp only [or, satisfies_not, satisfies_and]
  tauto

@[simp]
lemma satisfies_le (ν : ClockValuation Clock) (x : Clock) (n : ℕ) :
    (le x n).Satisfies ν ↔ (ν x : ℝ) ≤ (n : ℝ) := by
  simp [le]

@[simp]
lemma satisfies_lt (ν : ClockValuation Clock) (x : Clock) (n : ℕ) :
    (lt x n).Satisfies ν ↔ (ν x : ℝ) < (n : ℝ) := by
  simp only [lt, satisfies_and, satisfies_not, satisfies_gt, satisfies_eq, not_lt]
  constructor
  · rintro ⟨h1, h2⟩
    exact lt_of_le_of_ne h1 h2
  · intro h
    exact ⟨le_of_lt h, ne_of_lt h⟩

@[simp]
lemma satisfies_ge (ν : ClockValuation Clock) (x : Clock) (n : ℕ) :
    (ge x n).Satisfies ν ↔ (n : ℝ) ≤ (ν x : ℝ) := by
  simp only [ge, satisfies_or, satisfies_gt, satisfies_eq]
  constructor
  · rintro (h | h) <;> linarith
  · intro h
    rcases lt_or_eq_of_le h with hlt | heq
    · exact Or.inl hlt
    · exact Or.inr heq.symm

@[simp]
lemma satisfies_diffLe (ν : ClockValuation Clock) (x y : Clock) (n : ℕ) :
    (diffLe x y n).Satisfies ν ↔ (ν x : ℝ) - (ν y : ℝ) ≤ (n : ℝ) := by
  simp [diffLe]

@[simp]
lemma satisfies_diffLt (ν : ClockValuation Clock) (x y : Clock) (n : ℕ) :
    (diffLt x y n).Satisfies ν ↔ (ν x : ℝ) - (ν y : ℝ) < (n : ℝ) := by
  simp only [diffLt, satisfies_and, satisfies_not, satisfies_diffGt, satisfies_diffEq, not_lt]
  constructor
  · rintro ⟨h1, h2⟩
    exact lt_of_le_of_ne h1 h2
  · intro h
    exact ⟨le_of_lt h, ne_of_lt h⟩

@[simp]
lemma satisfies_diffGe (ν : ClockValuation Clock) (x y : Clock) (n : ℕ) :
    (diffGe x y n).Satisfies ν ↔ (n : ℝ) ≤ (ν x : ℝ) - (ν y : ℝ) := by
  simp only [diffGe, satisfies_or, satisfies_diffGt, satisfies_diffEq]
  constructor
  · rintro (h | h) <;> linarith
  · intro h
    rcases lt_or_eq_of_le h with hlt | heq
    · exact Or.inl hlt
    · exact Or.inr heq.symm

@[simp]
theorem satisfies_disj (ν : ClockValuation Clock) (ds : List (ClockConstraint Clock)) :
    (disj ds).Satisfies ν ↔ ∃ δ ∈ ds, δ.Satisfies ν := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    simp [ih]

/-- Clock-difference guards are invariant under uniform time delay $\nu \mapsto \nu + t$. -/
theorem satisfies_diffGt_delay (ν : ClockValuation Clock) (t : ℝ≥0) (x y : Clock) (n : ℕ) :
    (ClockConstraint.diffGt x y n).Satisfies (ν.delay t) ↔
      (ClockConstraint.diffGt x y n).Satisfies ν := by
  simp [NNReal.coe_add]

/-- Clock-difference equality guards are invariant under uniform time delay
$\nu \mapsto \nu + t$. -/
theorem satisfies_diffEq_delay (ν : ClockValuation Clock) (t : ℝ≥0) (x y : Clock) (n : ℕ) :
    (ClockConstraint.diffEq x y n).Satisfies (ν.delay t) ↔
      (ClockConstraint.diffEq x y n).Satisfies ν := by
  simp [NNReal.coe_add]

/-- Semantic entailment $\delta_1 \models \delta_2$ between clock constraints. -/
def Entails (δ₁ δ₂ : ClockConstraint Clock) : Prop :=
  ∀ ν : ClockValuation Clock, δ₁.Satisfies ν → δ₂.Satisfies ν

lemma entails_def (δ₁ δ₂ : ClockConstraint Clock) :
    δ₁.Entails δ₂ = ∀ ν : ClockValuation Clock, δ₁.Satisfies ν → δ₂.Satisfies ν := by rfl

lemma entails_iff {δ₁ δ₂ : ClockConstraint Clock} :
    δ₁.Entails δ₂ ↔ ∀ ν : ClockValuation Clock, δ₁.Satisfies ν → δ₂.Satisfies ν := Iff.rfl

theorem entails_refl (δ : ClockConstraint Clock) : δ.Entails δ := fun _ h ↦ h

theorem entails_trans {δ₁ δ₂ δ₃ : ClockConstraint Clock}
    (h₁₂ : δ₁.Entails δ₂) (h₂₃ : δ₂.Entails δ₃) : δ₁.Entails δ₃ :=
  fun ν h ↦ h₂₃ ν (h₁₂ ν h)

/-- Syntactic weak past specification: $\delta'$ is a weak past of $\delta$ iff
$\nu \models \delta' \iff \exists t \in \mathbb{R}_{\ge 0}, \nu + t \models \delta$. -/
def IsWeakPastOf (δ' δ : ClockConstraint Clock) : Prop :=
  ∀ ν : ClockValuation Clock, δ'.Satisfies ν ↔ ∃ t : ℝ≥0, δ.Satisfies (ν.delay t)

lemma isWeakPastOf_def (δ' δ : ClockConstraint Clock) :
    δ'.IsWeakPastOf δ =
      ∀ ν : ClockValuation Clock, δ'.Satisfies ν ↔ ∃ t : ℝ≥0, δ.Satisfies (ν.delay t) := by rfl

lemma isWeakPastOf_iff {δ' δ : ClockConstraint Clock} :
    δ'.IsWeakPastOf δ ↔
      ∀ ν : ClockValuation Clock, δ'.Satisfies ν ↔ ∃ t : ℝ≥0, δ.Satisfies (ν.delay t) := Iff.rfl

/-- For any natural bounds $m < n$ and clock $x$, the weak past of $m < x < n$ is semantically
equivalent to $x < n$. -/
theorem isWeakPastOf_gt_lt {m n : ℕ} (h : m < n) (x : Clock) :
    (lt x n).IsWeakPastOf (.and (.gt x m) (lt x n)) := by
  intro ν
  simp only [satisfies_lt, satisfies_and, satisfies_gt, ClockValuation.delay_apply,
    NNReal.coe_add]
  constructor
  · intro hlt
    by_cases hm : (m : ℝ) < (ν x : ℝ)
    · exact ⟨0, by simp [hm, hlt]⟩
    · have hle : (ν x : ℝ) ≤ (m : ℝ) := not_lt.mp hm
      have hmn : (m : ℝ) < (n : ℝ) := Nat.cast_lt.mpr h
      have hpos : (0 : ℝ) ≤ ((m : ℝ) + (n : ℝ)) / 2 - (ν x : ℝ) := by linarith
      refine ⟨(⟨((m : ℝ) + (n : ℝ)) / 2 - (ν x : ℝ), hpos⟩ : ℝ≥0), ?_, ?_⟩
      · change (m : ℝ) < (ν x : ℝ) + (((m : ℝ) + (n : ℝ)) / 2 - (ν x : ℝ))
        linarith
      · change (ν x : ℝ) + (((m : ℝ) + (n : ℝ)) / 2 - (ν x : ℝ)) < (n : ℝ)
        linarith
  · rintro ⟨t, _, hn⟩
    have ht : (0 : ℝ) ≤ (t : ℝ) := t.coe_nonneg
    linarith

/-- For any clock $x$ and natural bound $n$, the weak past of $x > n$ is semantically equivalent
to $\mathrm{true}$. -/
theorem isWeakPastOf_gt (x : Clock) (n : ℕ) :
    (ClockConstraint.true : ClockConstraint Clock).IsWeakPastOf (.gt x n) := by
  intro ν
  simp only [satisfies_true, true_iff, satisfies_gt, ClockValuation.delay_apply,
    NNReal.coe_add]
  have hpos : (0 : ℝ) ≤ (n : ℝ) + 1 := by
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  refine ⟨(⟨(n : ℝ) + 1, hpos⟩ : ℝ≥0), ?_⟩
  have h0 : (0 : ℝ) ≤ (ν x : ℝ) := (ν x).coe_nonneg
  change (n : ℝ) < (ν x : ℝ) + ((n : ℝ) + 1)
  linarith

/-- Concrete weak-past witness: $\downarrow(3 < x < 5)$ is semantically equivalent to $x < 5$. -/
theorem isWeakPastOf_gt_three_lt_five (x : Clock) :
    (lt x 5).IsWeakPastOf (.and (.gt x 3) (lt x 5)) :=
  isWeakPastOf_gt_lt (by decide : 3 < 5) x

/-- Concrete weak-past witness: $\downarrow(x > 2)$ is semantically equivalent to
$\mathrm{true}$. -/
theorem isWeakPastOf_gt_two (x : Clock) :
    (ClockConstraint.true : ClockConstraint Clock).IsWeakPastOf (.gt x 2) :=
  isWeakPastOf_gt x 2

end ClockConstraint

/-! ### Semantic Clock Zones -/

/-- A semantic clock zone is a set of clock valuations $Z \subseteq (X \to \mathbb{R}_{\ge 0})$. -/
abbrev ClockZone (Clock : Type u) : Type u := Set (ClockValuation Clock)

namespace ClockConstraint

variable {Clock : Type u}

/-- The semantic clock zone denoted by a syntactic clock constraint $\delta$. -/
def toZone (δ : ClockConstraint Clock) : ClockZone Clock :=
  {ν | δ.Satisfies ν}

lemma toZone_def (δ : ClockConstraint Clock) : δ.toZone = {ν | δ.Satisfies ν} := by rfl

@[simp]
lemma mem_toZone_iff (δ : ClockConstraint Clock) (ν : ClockValuation Clock) :
    ν ∈ δ.toZone ↔ δ.Satisfies ν := Iff.rfl

@[simp]
lemma toZone_true : (ClockConstraint.true : ClockConstraint Clock).toZone = Set.univ := by
  ext ν; simp

@[simp]
lemma toZone_false : (ClockConstraint.false : ClockConstraint Clock).toZone = ∅ := by
  ext ν; simp

@[simp]
lemma toZone_and (δ₁ δ₂ : ClockConstraint Clock) :
    (ClockConstraint.and δ₁ δ₂).toZone = δ₁.toZone ∩ δ₂.toZone := by
  ext ν; simp

@[simp]
lemma toZone_or (δ₁ δ₂ : ClockConstraint Clock) :
    (δ₁.or δ₂).toZone = δ₁.toZone ∪ δ₂.toZone := by
  ext ν; simp

lemma entails_iff_toZone_subset {δ₁ δ₂ : ClockConstraint Clock} :
    δ₁.Entails δ₂ ↔ δ₁.toZone ⊆ δ₂.toZone := Iff.rfl

end ClockConstraint

namespace ClockZone

variable {Clock : Type u}

/-- The weak past $\downarrow Z = \{\nu \mid \exists t \in \mathbb{R}_{\ge 0}, \nu + t \in Z\}$
of a semantic clock zone $Z$. -/
def weakPast (Z : ClockZone Clock) : ClockZone Clock :=
  {ν | ∃ t : ℝ≥0, ν.delay t ∈ Z}

lemma weakPast_def (Z : ClockZone Clock) :
    weakPast Z = {ν | ∃ t : ℝ≥0, ν.delay t ∈ Z} := by rfl

@[simp]
lemma mem_weakPast_iff {Z : ClockZone Clock} {ν : ClockValuation Clock} :
    ν ∈ weakPast Z ↔ ∃ t : ℝ≥0, ν.delay t ∈ Z := Iff.rfl

/-- A clock zone is past-closed if whenever $\nu + t \in Z$, also $\nu \in Z$. -/
def IsPastClosed (Z : ClockZone Clock) : Prop :=
  ∀ (ν : ClockValuation Clock) (t : ℝ≥0), ν.delay t ∈ Z → ν ∈ Z

lemma isPastClosed_def (Z : ClockZone Clock) :
    IsPastClosed Z = ∀ (ν : ClockValuation Clock) (t : ℝ≥0), ν.delay t ∈ Z → ν ∈ Z := by rfl

lemma isPastClosed_iff {Z : ClockZone Clock} :
    IsPastClosed Z ↔ ∀ (ν : ClockValuation Clock) (t : ℝ≥0), ν.delay t ∈ Z → ν ∈ Z := Iff.rfl

/-- The universal clock zone is past-closed. -/
theorem isPastClosed_univ : IsPastClosed (Set.univ : ClockZone Clock) :=
  fun _ _ _ ↦ trivial

/-- The empty clock zone is past-closed. -/
theorem isPastClosed_empty : IsPastClosed (∅ : ClockZone Clock) :=
  fun _ _ h ↦ h

/-- The weak past of any zone is past-closed. -/
theorem isPastClosed_weakPast (Z : ClockZone Clock) : IsPastClosed (weakPast Z) := by
  intro ν t ⟨t', ht'⟩
  exact ⟨t + t', by simpa [ClockValuation.delay_add] using ht'⟩

/-- Every zone is contained in its weak past (take $t = 0$). -/
theorem subset_weakPast (Z : ClockZone Clock) : Z ⊆ weakPast Z :=
  fun ν hν ↦ ⟨0, by simpa using hν⟩

/-- Weak past is monotone under set inclusion. -/
theorem weakPast_mono {Z₁ Z₂ : ClockZone Clock} (h : Z₁ ⊆ Z₂) : weakPast Z₁ ⊆ weakPast Z₂ :=
  fun _ ⟨t, ht⟩ ↦ ⟨t, h ht⟩

/-- Weak past is idempotent: $\downarrow(\downarrow Z) = \downarrow Z$. -/
@[simp]
theorem weakPast_weakPast (Z : ClockZone Clock) : weakPast (weakPast Z) = weakPast Z := by
  apply Set.Subset.antisymm
  · rintro ν ⟨t₁, t₂, ht⟩
    exact ⟨t₁ + t₂, by simpa [ClockValuation.delay_add] using ht⟩
  · exact subset_weakPast (weakPast Z)

@[simp]
theorem weakPast_empty : weakPast (∅ : ClockZone Clock) = ∅ := by
  ext ν; simp

@[simp]
theorem weakPast_univ : weakPast (Set.univ : ClockZone Clock) = Set.univ := by
  ext ν; simp

/-- Weak past distributes over binary unions. -/
theorem weakPast_union (Z₁ Z₂ : ClockZone Clock) :
    weakPast (Z₁ ∪ Z₂) = weakPast Z₁ ∪ weakPast Z₂ := by
  ext ν
  simp only [mem_weakPast_iff, Set.mem_union]
  constructor
  · rintro ⟨t, h | h⟩
    · exact Or.inl ⟨t, h⟩
    · exact Or.inr ⟨t, h⟩
  · rintro (⟨t, h⟩ | ⟨t, h⟩)
    · exact ⟨t, Or.inl h⟩
    · exact ⟨t, Or.inr h⟩

/-- Weak past distributes over arbitrary indexed unions. -/
theorem weakPast_iUnion {ι : Sort*} (Z : ι → ClockZone Clock) :
    weakPast (⋃ i, Z i) = ⋃ i, weakPast (Z i) := by
  ext ν
  simp only [mem_weakPast_iff, Set.mem_iUnion]
  exact ⟨fun ⟨t, i, h⟩ ↦ ⟨i, t, h⟩, fun ⟨i, t, h⟩ ↦ ⟨t, i, h⟩⟩

/-- The reset image $Z[\lambda \mapsto 0] = \{\nu[\lambda \mapsto 0] \mid \nu \in Z\}$ of a clock
zone under a finite clock reset set $\lambda$. -/
def resetImage [DecidableEq Clock] (R : Finset Clock) (Z : ClockZone Clock) : ClockZone Clock :=
  {ν' | ∃ ν ∈ Z, ν' = ν.reset R}

lemma resetImage_def [DecidableEq Clock] (R : Finset Clock) (Z : ClockZone Clock) :
    resetImage R Z = {ν' | ∃ ν ∈ Z, ν' = ν.reset R} := by rfl

@[simp]
lemma mem_resetImage_iff [DecidableEq Clock] {R : Finset Clock} {Z : ClockZone Clock}
    {ν' : ClockValuation Clock} :
    ν' ∈ resetImage R Z ↔ ∃ ν ∈ Z, ν' = ν.reset R := Iff.rfl

/-- Inclusion of a reset image $Z_1[\lambda \mapsto 0] \subseteq Z_2$ holds iff resetting every
valuation in $Z_1$ lands in $Z_2$. -/
theorem resetImage_subset_iff [DecidableEq Clock] {R : Finset Clock}
    {Z₁ Z₂ : ClockZone Clock} :
    resetImage R Z₁ ⊆ Z₂ ↔ ∀ ν ∈ Z₁, ν.reset R ∈ Z₂ := by
  constructor
  · intro h ν hν
    exact h ⟨ν, hν, rfl⟩
  · rintro h ν' ⟨ν, hν, rfl⟩
    exact h ν hν

@[simp]
theorem resetImage_empty_finset [DecidableEq Clock] (Z : ClockZone Clock) :
    resetImage (∅ : Finset Clock) Z = Z := by
  ext ν
  simp

end ClockZone

/-! ### Partial Timer Environments -/

/-- A partial timer environment $\theta : T \rightharpoonup \mathbb{R}_{\ge 0}$ maps active process
timers to their elapsed non-negative real values. -/
abbrev TimerEnv (Timer : Type u) : Type u := Timer → Option ℝ≥0

namespace TimerEnv

variable {Timer : Type u}

/-- The empty timer environment $\emptyset$. -/
def empty : TimerEnv Timer := fun _ ↦ none

lemma empty_def : (empty : TimerEnv Timer) = fun _ ↦ none := by rfl

@[simp]
lemma empty_apply (x : Timer) : (empty : TimerEnv Timer) x = none := by rfl

/-- Updating (or inserting) a timer $x \mapsto v$ in a timer environment. -/
def update [DecidableEq Timer] (θ : TimerEnv Timer) (x : Timer) (v : ℝ≥0) : TimerEnv Timer :=
  Function.update θ x (some v)

lemma update_def [DecidableEq Timer] (θ : TimerEnv Timer) (x : Timer) (v : ℝ≥0) :
    θ.update x v = Function.update θ x (some v) := by rfl

@[simp]
lemma update_apply_same [DecidableEq Timer] (θ : TimerEnv Timer) (x : Timer) (v : ℝ≥0) :
    θ.update x v x = some v := by
  simp [update]

@[simp]
lemma update_apply_ne [DecidableEq Timer] (θ : TimerEnv Timer) {x y : Timer} (v : ℝ≥0)
    (h : y ≠ x) : θ.update x v y = θ y := by
  simp [update, h]

/-- Setting or resetting a timer $x$ to $0$ in a timer environment. -/
def reset [DecidableEq Timer] (θ : TimerEnv Timer) (x : Timer) : TimerEnv Timer :=
  θ.update x 0

lemma reset_def [DecidableEq Timer] (θ : TimerEnv Timer) (x : Timer) :
    θ.reset x = θ.update x 0 := by rfl

@[simp]
lemma reset_apply_same [DecidableEq Timer] (θ : TimerEnv Timer) (x : Timer) :
    θ.reset x x = some 0 := by
  simp [reset]

@[simp]
lemma reset_apply_ne [DecidableEq Timer] (θ : TimerEnv Timer) {x y : Timer} (h : y ≠ x) :
    θ.reset x y = θ y := by
  simp [reset, h]

/-- Advancing every active timer in $\theta$ by $t \in \mathbb{R}_{\ge 0}$. -/
def delay (θ : TimerEnv Timer) (t : ℝ≥0) : TimerEnv Timer :=
  fun x ↦ (θ x).map (· + t)

lemma delay_def (θ : TimerEnv Timer) (t : ℝ≥0) :
    θ.delay t = fun x ↦ (θ x).map (· + t) := by rfl

@[simp]
lemma delay_apply (θ : TimerEnv Timer) (t : ℝ≥0) (x : Timer) :
    θ.delay t x = (θ x).map (· + t) := by rfl

/-- Domain of active timers in $\theta$. -/
def dom (θ : TimerEnv Timer) : Set Timer := {x | (θ x).isSome}

lemma dom_def (θ : TimerEnv Timer) : θ.dom = {x | (θ x).isSome} := by rfl

@[simp]
lemma mem_dom_iff (θ : TimerEnv Timer) (x : Timer) : x ∈ θ.dom ↔ (θ x).isSome := Iff.rfl

@[simp]
theorem delay_zero (θ : TimerEnv Timer) : θ.delay 0 = θ := by
  funext x
  cases h : θ x <;> simp [h]

@[simp]
theorem delay_add (θ : TimerEnv Timer) (t₁ t₂ : ℝ≥0) :
    (θ.delay t₁).delay t₂ = θ.delay (t₁ + t₂) := by
  funext x
  cases h : θ x <;> simp [h, add_assoc]

@[simp]
theorem delay_empty (t : ℝ≥0) : (empty : TimerEnv Timer).delay t = empty := by
  funext x
  simp

theorem delay_update [DecidableEq Timer] (θ : TimerEnv Timer) (x : Timer) (v t : ℝ≥0) :
    (θ.update x v).delay t = (θ.delay t).update x (v + t) := by
  funext y
  by_cases h : y = x
  · subst h; simp
  · simp [h]

/-- Two timer environments have disjoint domains. -/
def Disjoint (θ₁ θ₂ : TimerEnv Timer) : Prop :=
  ∀ x : Timer, θ₁ x = none ∨ θ₂ x = none

lemma disjoint_def (θ₁ θ₂ : TimerEnv Timer) :
    Disjoint θ₁ θ₂ = ∀ x : Timer, θ₁ x = none ∨ θ₂ x = none := by rfl

lemma disjoint_iff {θ₁ θ₂ : TimerEnv Timer} :
    Disjoint θ₁ θ₂ ↔ ∀ x : Timer, θ₁ x = none ∨ θ₂ x = none := Iff.rfl

theorem disjoint_symm {θ₁ θ₂ : TimerEnv Timer} (h : Disjoint θ₁ θ₂) : Disjoint θ₂ θ₁ :=
  fun x ↦ (h x).symm

theorem disjoint_empty_left (θ : TimerEnv Timer) : Disjoint empty θ :=
  fun _ ↦ Or.inl rfl

theorem disjoint_empty_right (θ : TimerEnv Timer) : Disjoint θ empty :=
  fun _ ↦ Or.inr rfl

theorem disjoint_delay {θ₁ θ₂ : TimerEnv Timer} (h : Disjoint θ₁ θ₂) (t : ℝ≥0) :
    Disjoint (θ₁.delay t) (θ₂.delay t) := by
  intro x
  rcases h x with hx | hx
  · exact Or.inl (by simp [hx])
  · exact Or.inr (by simp [hx])

/-- Left-biased union of timer environments, agreeing with disjoint union on disjoint domains. -/
def union (θ₁ θ₂ : TimerEnv Timer) : TimerEnv Timer :=
  fun x ↦ (θ₁ x).or (θ₂ x)

lemma union_def (θ₁ θ₂ : TimerEnv Timer) :
    union θ₁ θ₂ = fun x ↦ (θ₁ x).or (θ₂ x) := by rfl

@[simp]
lemma union_apply (θ₁ θ₂ : TimerEnv Timer) (x : Timer) :
    union θ₁ θ₂ x = (θ₁ x).or (θ₂ x) := by rfl

@[simp]
theorem union_empty_left (θ : TimerEnv Timer) : union empty θ = θ := by
  funext x
  simp

@[simp]
theorem union_empty_right (θ : TimerEnv Timer) : union θ empty = θ := by
  funext x
  cases h : θ x <;> simp [h]

theorem union_comm_of_disjoint {θ₁ θ₂ : TimerEnv Timer} (h : Disjoint θ₁ θ₂) :
    union θ₁ θ₂ = union θ₂ θ₁ := by
  funext x
  rcases h x with hx | hx <;> simp [hx]

theorem union_assoc (θ₁ θ₂ θ₃ : TimerEnv Timer) :
    union (union θ₁ θ₂) θ₃ = union θ₁ (union θ₂ θ₃) := by
  funext x
  cases h : θ₁ x <;> simp [h]

theorem delay_union (θ₁ θ₂ : TimerEnv Timer) (t : ℝ≥0) :
    (union θ₁ θ₂).delay t = union (θ₁.delay t) (θ₂.delay t) := by
  funext x
  cases h : θ₁ x <;> simp [h]

/-- Raw structural satisfaction of a clock constraint $\delta$ by a partial timer environment
$\theta$. Atomic guards require their referenced timers to be active in $\theta$, whereas
`.not` is interpreted by classical negation on `Prop` without checking domain membership (so
inactive timers vacuously satisfy derived guards such as `ClockConstraint.le` or
`ClockConstraint.lt`). For active-domain semantics that prevents vacuous satisfaction on
inactive timers, use `TimerEnv.SatisfiesInDomain`. -/
def Satisfies (θ : TimerEnv Timer) : ClockConstraint Timer → Prop
  | .true => True
  | .gt x n => ∃ v : ℝ≥0, θ x = some v ∧ (n : ℝ) < (v : ℝ)
  | .eq x n => ∃ v : ℝ≥0, θ x = some v ∧ (v : ℝ) = (n : ℝ)
  | .diffGt x y n =>
      ∃ vx vy : ℝ≥0, θ x = some vx ∧ θ y = some vy ∧ (n : ℝ) < (vx : ℝ) - (vy : ℝ)
  | .diffEq x y n =>
      ∃ vx vy : ℝ≥0, θ x = some vx ∧ θ y = some vy ∧ (vx : ℝ) - (vy : ℝ) = (n : ℝ)
  | .not δ => ¬ Satisfies θ δ
  | .and δ₁ δ₂ => Satisfies θ δ₁ ∧ Satisfies θ δ₂

@[simp]
lemma satisfies_true (θ : TimerEnv Timer) :
    Satisfies θ (.true : ClockConstraint Timer) ↔ True := Iff.rfl

@[simp]
lemma satisfies_gt (θ : TimerEnv Timer) (x : Timer) (n : ℕ) :
    Satisfies θ (.gt x n) ↔ ∃ v : ℝ≥0, θ x = some v ∧ (n : ℝ) < (v : ℝ) := Iff.rfl

@[simp]
lemma satisfies_eq (θ : TimerEnv Timer) (x : Timer) (n : ℕ) :
    Satisfies θ (.eq x n) ↔ ∃ v : ℝ≥0, θ x = some v ∧ (v : ℝ) = (n : ℝ) := Iff.rfl

@[simp]
lemma satisfies_diffGt (θ : TimerEnv Timer) (x y : Timer) (n : ℕ) :
    Satisfies θ (.diffGt x y n) ↔
      ∃ vx vy : ℝ≥0, θ x = some vx ∧ θ y = some vy ∧ (n : ℝ) < (vx : ℝ) - (vy : ℝ) := Iff.rfl

@[simp]
lemma satisfies_diffEq (θ : TimerEnv Timer) (x y : Timer) (n : ℕ) :
    Satisfies θ (.diffEq x y n) ↔
      ∃ vx vy : ℝ≥0, θ x = some vx ∧ θ y = some vy ∧ (vx : ℝ) - (vy : ℝ) = (n : ℝ) := Iff.rfl

@[simp]
lemma satisfies_not (θ : TimerEnv Timer) (δ : ClockConstraint Timer) :
    Satisfies θ (.not δ) ↔ ¬ Satisfies θ δ := Iff.rfl

@[simp]
lemma satisfies_and (θ : TimerEnv Timer) (δ₁ δ₂ : ClockConstraint Timer) :
    Satisfies θ (.and δ₁ δ₂) ↔ Satisfies θ δ₁ ∧ Satisfies θ δ₂ := Iff.rfl

/-- Embedding a total clock valuation $\nu$ as a partial timer environment `some ∘ ν` preserves
constraint satisfaction identically. -/
theorem satisfies_of_total (ν : ClockValuation Timer) (δ : ClockConstraint Timer) :
    Satisfies (fun x ↦ some (ν x)) δ ↔ δ.Satisfies ν := by
  induction δ with
  | true => simp
  | gt x n => simp
  | eq x n => simp
  | diffGt x y n => simp
  | diffEq x y n => simp
  | not δ ih => simp [ih]
  | and δ₁ δ₂ ih₁ ih₂ => simp [ih₁, ih₂]

lemma mem_dom_iff_exists (θ : TimerEnv Timer) (x : Timer) :
    x ∈ θ.dom ↔ ∃ v : ℝ≥0, θ x = some v := by
  cases h : θ x with
  | none => simp [h]
  | some v => simp [h]

@[simp]
lemma dom_delay (θ : TimerEnv Timer) (t : ℝ≥0) : (θ.delay t).dom = θ.dom := by
  ext x
  cases h : θ x <;> simp [h]

/-- All timers occurring syntactically in $\delta$ are active in the partial timer environment
$\theta$. -/
def InDomain (θ : TimerEnv Timer) (δ : ClockConstraint Timer) : Prop :=
  δ.clocks ⊆ θ.dom

lemma inDomain_def (θ : TimerEnv Timer) (δ : ClockConstraint Timer) :
    θ.InDomain δ = (δ.clocks ⊆ θ.dom) := by rfl

lemma inDomain_iff {θ : TimerEnv Timer} {δ : ClockConstraint Timer} :
    θ.InDomain δ ↔ ∀ x ∈ δ.clocks, x ∈ θ.dom := Iff.rfl

@[simp]
lemma inDomain_true (θ : TimerEnv Timer) :
    θ.InDomain (.true : ClockConstraint Timer) ↔ True :=
  iff_true_intro fun _ h ↦ False.elim ((ClockConstraint.mem_clocks_true _).mp h)

@[simp]
lemma inDomain_gt (θ : TimerEnv Timer) (x : Timer) (n : ℕ) :
    θ.InDomain (.gt x n) ↔ x ∈ θ.dom := by
  refine ⟨fun h ↦ h rfl, ?_⟩
  rintro hx _ rfl
  exact hx

@[simp]
lemma inDomain_eq (θ : TimerEnv Timer) (x : Timer) (n : ℕ) :
    θ.InDomain (.eq x n) ↔ x ∈ θ.dom := by
  refine ⟨fun h ↦ h rfl, ?_⟩
  rintro hx _ rfl
  exact hx

@[simp]
lemma inDomain_diffGt (θ : TimerEnv Timer) (x y : Timer) (n : ℕ) :
    θ.InDomain (.diffGt x y n) ↔ x ∈ θ.dom ∧ y ∈ θ.dom := by
  refine ⟨fun h ↦ ⟨h (Or.inl rfl), h (Or.inr rfl)⟩, ?_⟩
  rintro ⟨hx, hy⟩ _ (rfl | rfl)
  · exact hx
  · exact hy

@[simp]
lemma inDomain_diffEq (θ : TimerEnv Timer) (x y : Timer) (n : ℕ) :
    θ.InDomain (.diffEq x y n) ↔ x ∈ θ.dom ∧ y ∈ θ.dom := by
  refine ⟨fun h ↦ ⟨h (Or.inl rfl), h (Or.inr rfl)⟩, ?_⟩
  rintro ⟨hx, hy⟩ _ (rfl | rfl)
  · exact hx
  · exact hy

@[simp]
lemma inDomain_not (θ : TimerEnv Timer) (δ : ClockConstraint Timer) :
    θ.InDomain (.not δ) ↔ θ.InDomain δ := Iff.rfl

@[simp]
lemma inDomain_and (θ : TimerEnv Timer) (δ₁ δ₂ : ClockConstraint Timer) :
    θ.InDomain (.and δ₁ δ₂) ↔ θ.InDomain δ₁ ∧ θ.InDomain δ₂ := by
  simp only [inDomain_iff, ClockConstraint.mem_clocks_and]
  refine ⟨fun h ↦ ⟨fun z hz ↦ h z (Or.inl hz), fun z hz ↦ h z (Or.inr hz)⟩, ?_⟩
  rintro ⟨h₁, h₂⟩ z (hz | hz)
  · exact h₁ z hz
  · exact h₂ z hz

@[simp]
lemma inDomain_false (θ : TimerEnv Timer) :
    θ.InDomain (.false : ClockConstraint Timer) ↔ True := by
  simp [ClockConstraint.false]

@[simp]
lemma inDomain_or (θ : TimerEnv Timer) (δ₁ δ₂ : ClockConstraint Timer) :
    θ.InDomain (δ₁.or δ₂) ↔ θ.InDomain δ₁ ∧ θ.InDomain δ₂ := by
  simp [ClockConstraint.or]

@[simp]
lemma inDomain_le (θ : TimerEnv Timer) (x : Timer) (n : ℕ) :
    θ.InDomain (.le x n) ↔ x ∈ θ.dom := by
  simp [ClockConstraint.le]

@[simp]
lemma inDomain_lt (θ : TimerEnv Timer) (x : Timer) (n : ℕ) :
    θ.InDomain (.lt x n) ↔ x ∈ θ.dom := by
  simp [ClockConstraint.lt]

@[simp]
lemma inDomain_ge (θ : TimerEnv Timer) (x : Timer) (n : ℕ) :
    θ.InDomain (.ge x n) ↔ x ∈ θ.dom := by
  simp [ClockConstraint.ge]

@[simp]
lemma inDomain_diffLe (θ : TimerEnv Timer) (x y : Timer) (n : ℕ) :
    θ.InDomain (.diffLe x y n) ↔ x ∈ θ.dom ∧ y ∈ θ.dom := by
  simp [ClockConstraint.diffLe]

@[simp]
lemma inDomain_diffLt (θ : TimerEnv Timer) (x y : Timer) (n : ℕ) :
    θ.InDomain (.diffLt x y n) ↔ x ∈ θ.dom ∧ y ∈ θ.dom := by
  simp [ClockConstraint.diffLt]

@[simp]
lemma inDomain_diffGe (θ : TimerEnv Timer) (x y : Timer) (n : ℕ) :
    θ.InDomain (.diffGe x y n) ↔ x ∈ θ.dom ∧ y ∈ θ.dom := by
  simp [ClockConstraint.diffGe]

@[simp]
lemma inDomain_delay (θ : TimerEnv Timer) (t : ℝ≥0) (δ : ClockConstraint Timer) :
    (θ.delay t).InDomain δ ↔ θ.InDomain δ := by
  simp only [InDomain, dom_delay]

/-- Every clock constraint lies in the domain of a total timer environment
`fun x ↦ some (ν x)`. -/
theorem inDomain_of_total (ν : ClockValuation Timer) (δ : ClockConstraint Timer) :
    InDomain (fun x ↦ some (ν x)) δ := by
  intro _ _
  simp

/-- Active-domain satisfaction of a clock constraint $\delta$ by a partial timer environment
$\theta$: every timer occurring in $\delta$ must be active in $\theta$, and $\theta$ must
satisfy $\delta$. Unlike `TimerEnv.Satisfies`, inactive timers never vacuously satisfy negated
or derived upper-bound guards such as `ClockConstraint.le` or `ClockConstraint.lt`. -/
def SatisfiesInDomain (θ : TimerEnv Timer) (δ : ClockConstraint Timer) : Prop :=
  θ.InDomain δ ∧ θ.Satisfies δ

lemma satisfiesInDomain_def (θ : TimerEnv Timer) (δ : ClockConstraint Timer) :
    θ.SatisfiesInDomain δ = (θ.InDomain δ ∧ θ.Satisfies δ) := by rfl

lemma satisfiesInDomain_iff {θ : TimerEnv Timer} {δ : ClockConstraint Timer} :
    θ.SatisfiesInDomain δ ↔ θ.InDomain δ ∧ θ.Satisfies δ := Iff.rfl

@[simp]
lemma satisfiesInDomain_true (θ : TimerEnv Timer) :
    θ.SatisfiesInDomain (.true : ClockConstraint Timer) ↔ True := by
  simp [SatisfiesInDomain]

@[simp]
lemma satisfiesInDomain_gt (θ : TimerEnv Timer) (x : Timer) (n : ℕ) :
    θ.SatisfiesInDomain (.gt x n) ↔ ∃ v : ℝ≥0, θ x = some v ∧ (n : ℝ) < (v : ℝ) := by
  simp only [SatisfiesInDomain, inDomain_gt, satisfies_gt, and_iff_right_iff_imp]
  rintro ⟨v, hv, _⟩
  simp [hv]

@[simp]
lemma satisfiesInDomain_eq (θ : TimerEnv Timer) (x : Timer) (n : ℕ) :
    θ.SatisfiesInDomain (.eq x n) ↔ ∃ v : ℝ≥0, θ x = some v ∧ (v : ℝ) = (n : ℝ) := by
  simp only [SatisfiesInDomain, inDomain_eq, satisfies_eq, and_iff_right_iff_imp]
  rintro ⟨v, hv, _⟩
  simp [hv]

@[simp]
lemma satisfiesInDomain_diffGt (θ : TimerEnv Timer) (x y : Timer) (n : ℕ) :
    θ.SatisfiesInDomain (.diffGt x y n) ↔
      ∃ vx vy : ℝ≥0, θ x = some vx ∧ θ y = some vy ∧ (n : ℝ) < (vx : ℝ) - (vy : ℝ) := by
  simp only [SatisfiesInDomain, inDomain_diffGt, satisfies_diffGt, and_iff_right_iff_imp]
  rintro ⟨vx, vy, hx, hy, _⟩
  exact ⟨by simp [hx], by simp [hy]⟩

@[simp]
lemma satisfiesInDomain_diffEq (θ : TimerEnv Timer) (x y : Timer) (n : ℕ) :
    θ.SatisfiesInDomain (.diffEq x y n) ↔
      ∃ vx vy : ℝ≥0, θ x = some vx ∧ θ y = some vy ∧ (vx : ℝ) - (vy : ℝ) = (n : ℝ) := by
  simp only [SatisfiesInDomain, inDomain_diffEq, satisfies_diffEq, and_iff_right_iff_imp]
  rintro ⟨vx, vy, hx, hy, _⟩
  exact ⟨by simp [hx], by simp [hy]⟩

lemma satisfiesInDomain_not (θ : TimerEnv Timer) (δ : ClockConstraint Timer) :
    θ.SatisfiesInDomain (.not δ) ↔ θ.InDomain δ ∧ ¬ θ.SatisfiesInDomain δ := by
  simp only [SatisfiesInDomain, inDomain_not, satisfies_not]
  tauto

@[simp]
lemma satisfiesInDomain_and (θ : TimerEnv Timer) (δ₁ δ₂ : ClockConstraint Timer) :
    θ.SatisfiesInDomain (.and δ₁ δ₂) ↔ θ.SatisfiesInDomain δ₁ ∧ θ.SatisfiesInDomain δ₂ := by
  simp only [SatisfiesInDomain, inDomain_and, satisfies_and]
  tauto

@[simp]
lemma satisfiesInDomain_false (θ : TimerEnv Timer) :
    θ.SatisfiesInDomain (.false : ClockConstraint Timer) ↔ False := by
  simp [SatisfiesInDomain, ClockConstraint.false]

lemma satisfiesInDomain_or (θ : TimerEnv Timer) (δ₁ δ₂ : ClockConstraint Timer) :
    θ.SatisfiesInDomain (δ₁.or δ₂) ↔
      θ.InDomain δ₁ ∧ θ.InDomain δ₂ ∧ (θ.Satisfies δ₁ ∨ θ.Satisfies δ₂) := by
  simp only [SatisfiesInDomain, ClockConstraint.or, inDomain_not, inDomain_and,
    satisfies_not, satisfies_and]
  tauto

@[simp]
lemma satisfiesInDomain_le (θ : TimerEnv Timer) (x : Timer) (n : ℕ) :
    θ.SatisfiesInDomain (.le x n) ↔ ∃ v : ℝ≥0, θ x = some v ∧ (v : ℝ) ≤ (n : ℝ) := by
  simp only [SatisfiesInDomain, ClockConstraint.le, inDomain_not, inDomain_gt,
    satisfies_not, satisfies_gt]
  constructor
  · rintro ⟨hx, hnot⟩
    rcases (mem_dom_iff_exists θ x).mp hx with ⟨v, hv⟩
    exact ⟨v, hv, not_lt.mp fun hgt ↦ hnot ⟨v, hv, hgt⟩⟩
  · rintro ⟨v, hv, hle⟩
    refine ⟨by simp [hv], ?_⟩
    rintro ⟨v', hv', hgt⟩
    have heq : v' = v := Option.some.inj (hv'.symm.trans hv)
    subst heq
    linarith

@[simp]
lemma satisfiesInDomain_lt (θ : TimerEnv Timer) (x : Timer) (n : ℕ) :
    θ.SatisfiesInDomain (.lt x n) ↔ ∃ v : ℝ≥0, θ x = some v ∧ (v : ℝ) < (n : ℝ) := by
  simp only [SatisfiesInDomain, ClockConstraint.lt, inDomain_and, inDomain_not,
    inDomain_gt, inDomain_eq, and_self, satisfies_and, satisfies_not, satisfies_gt,
    satisfies_eq]
  constructor
  · rintro ⟨hx, hnotgt, hnoteq⟩
    rcases (mem_dom_iff_exists θ x).mp hx with ⟨v, hv⟩
    have hle : (v : ℝ) ≤ (n : ℝ) := not_lt.mp fun hgt ↦ hnotgt ⟨v, hv, hgt⟩
    have hne : (v : ℝ) ≠ (n : ℝ) := fun heq ↦ hnoteq ⟨v, hv, heq⟩
    exact ⟨v, hv, lt_of_le_of_ne hle hne⟩
  · rintro ⟨v, hv, hlt⟩
    refine ⟨by simp [hv], ?_, ?_⟩
    · rintro ⟨v', hv', hgt⟩
      have heq : v' = v := Option.some.inj (hv'.symm.trans hv)
      subst heq
      linarith
    · rintro ⟨v', hv', heqv⟩
      have heq : v' = v := Option.some.inj (hv'.symm.trans hv)
      subst heq
      linarith

/-- Under active-domain semantics, the unsatisfiable guard $x < 0$ is never satisfied, even
when $x$ is inactive in $\theta$. -/
theorem not_satisfiesInDomain_lt_zero (θ : TimerEnv Timer) (x : Timer) :
    ¬ θ.SatisfiesInDomain (.lt x 0) := by
  rw [satisfiesInDomain_lt]
  rintro ⟨v, _, hlt⟩
  have hv : (0 : ℝ) ≤ (v : ℝ) := v.coe_nonneg
  have h0 : ((0 : ℕ) : ℝ) = 0 := Nat.cast_zero
  linarith

@[simp]
lemma satisfiesInDomain_ge (θ : TimerEnv Timer) (x : Timer) (n : ℕ) :
    θ.SatisfiesInDomain (.ge x n) ↔ ∃ v : ℝ≥0, θ x = some v ∧ (n : ℝ) ≤ (v : ℝ) := by
  simp only [ClockConstraint.ge, satisfiesInDomain_or, inDomain_gt, inDomain_eq,
    satisfies_gt, satisfies_eq]
  constructor
  · rintro ⟨_, _, ⟨v, hv, hgt⟩ | ⟨v, hv, heq⟩⟩
    · exact ⟨v, hv, le_of_lt hgt⟩
    · exact ⟨v, hv, le_of_eq heq.symm⟩
  · rintro ⟨v, hv, hge⟩
    have hx : x ∈ θ.dom := by simp [hv]
    refine ⟨hx, hx, ?_⟩
    rcases lt_or_eq_of_le hge with hlt | heq
    · exact Or.inl ⟨v, hv, hlt⟩
    · exact Or.inr ⟨v, hv, heq.symm⟩

@[simp]
lemma satisfiesInDomain_diffLe (θ : TimerEnv Timer) (x y : Timer) (n : ℕ) :
    θ.SatisfiesInDomain (.diffLe x y n) ↔
      ∃ vx vy : ℝ≥0, θ x = some vx ∧ θ y = some vy ∧ (vx : ℝ) - (vy : ℝ) ≤ (n : ℝ) := by
  simp only [SatisfiesInDomain, ClockConstraint.diffLe, inDomain_not, inDomain_diffGt,
    satisfies_not, satisfies_diffGt]
  constructor
  · rintro ⟨⟨hx, hy⟩, hnot⟩
    rcases (mem_dom_iff_exists θ x).mp hx with ⟨vx, hvx⟩
    rcases (mem_dom_iff_exists θ y).mp hy with ⟨vy, hvy⟩
    exact ⟨vx, vy, hvx, hvy, not_lt.mp fun hgt ↦ hnot ⟨vx, vy, hvx, hvy, hgt⟩⟩
  · rintro ⟨vx, vy, hvx, hvy, hle⟩
    refine ⟨⟨by simp [hvx], by simp [hvy]⟩, ?_⟩
    rintro ⟨vx', vy', hvx', hvy', hgt⟩
    have hx' : vx' = vx := Option.some.inj (hvx'.symm.trans hvx)
    have hy' : vy' = vy := Option.some.inj (hvy'.symm.trans hvy)
    subst hx' hy'
    linarith

@[simp]
lemma satisfiesInDomain_diffLt (θ : TimerEnv Timer) (x y : Timer) (n : ℕ) :
    θ.SatisfiesInDomain (.diffLt x y n) ↔
      ∃ vx vy : ℝ≥0, θ x = some vx ∧ θ y = some vy ∧ (vx : ℝ) - (vy : ℝ) < (n : ℝ) := by
  simp only [SatisfiesInDomain, ClockConstraint.diffLt, inDomain_and, inDomain_not,
    inDomain_diffGt, inDomain_diffEq, and_self, satisfies_and, satisfies_not,
    satisfies_diffGt, satisfies_diffEq]
  constructor
  · rintro ⟨⟨hx, hy⟩, hnotgt, hnoteq⟩
    rcases (mem_dom_iff_exists θ x).mp hx with ⟨vx, hvx⟩
    rcases (mem_dom_iff_exists θ y).mp hy with ⟨vy, hvy⟩
    have hle : (vx : ℝ) - (vy : ℝ) ≤ (n : ℝ) :=
      not_lt.mp fun hgt ↦ hnotgt ⟨vx, vy, hvx, hvy, hgt⟩
    have hne : (vx : ℝ) - (vy : ℝ) ≠ (n : ℝ) :=
      fun heq ↦ hnoteq ⟨vx, vy, hvx, hvy, heq⟩
    exact ⟨vx, vy, hvx, hvy, lt_of_le_of_ne hle hne⟩
  · rintro ⟨vx, vy, hvx, hvy, hlt⟩
    refine ⟨⟨by simp [hvx], by simp [hvy]⟩, ?_, ?_⟩
    · rintro ⟨vx', vy', hvx', hvy', hgt⟩
      have hx' : vx' = vx := Option.some.inj (hvx'.symm.trans hvx)
      have hy' : vy' = vy := Option.some.inj (hvy'.symm.trans hvy)
      subst hx' hy'
      linarith
    · rintro ⟨vx', vy', hvx', hvy', heq⟩
      have hx' : vx' = vx := Option.some.inj (hvx'.symm.trans hvx)
      have hy' : vy' = vy := Option.some.inj (hvy'.symm.trans hvy)
      subst hx' hy'
      linarith

@[simp]
lemma satisfiesInDomain_diffGe (θ : TimerEnv Timer) (x y : Timer) (n : ℕ) :
    θ.SatisfiesInDomain (.diffGe x y n) ↔
      ∃ vx vy : ℝ≥0, θ x = some vx ∧ θ y = some vy ∧ (n : ℝ) ≤ (vx : ℝ) - (vy : ℝ) := by
  simp only [ClockConstraint.diffGe, satisfiesInDomain_or, inDomain_diffGt, inDomain_diffEq,
    satisfies_diffGt, satisfies_diffEq]
  constructor
  · rintro ⟨_, _, ⟨vx, vy, hvx, hvy, hgt⟩ | ⟨vx, vy, hvx, hvy, heq⟩⟩
    · exact ⟨vx, vy, hvx, hvy, le_of_lt hgt⟩
    · exact ⟨vx, vy, hvx, hvy, le_of_eq heq.symm⟩
  · rintro ⟨vx, vy, hvx, hvy, hge⟩
    have hxy : x ∈ θ.dom ∧ y ∈ θ.dom := ⟨by simp [hvx], by simp [hvy]⟩
    refine ⟨hxy, hxy, ?_⟩
    rcases lt_or_eq_of_le hge with hlt | heq
    · exact Or.inl ⟨vx, vy, hvx, hvy, hlt⟩
    · exact Or.inr ⟨vx, vy, hvx, hvy, heq.symm⟩

/-- On a total timer environment `fun x ↦ some (ν x)`, active-domain satisfaction coincides with
total-valuation satisfaction. -/
theorem satisfiesInDomain_of_total (ν : ClockValuation Timer) (δ : ClockConstraint Timer) :
    SatisfiesInDomain (fun x ↦ some (ν x)) δ ↔ δ.Satisfies ν := by
  rw [satisfiesInDomain_iff, and_iff_right (inDomain_of_total ν δ)]
  exact satisfies_of_total ν δ

/-- If all timers occurring in $\delta$ are active in $\theta$ and $\nu$ is any total clock
valuation extending $\theta$, then $\theta$ satisfies $\delta$ in active-domain semantics iff
$\nu$ satisfies $\delta$. -/
theorem satisfiesInDomain_iff_of_extends {θ : TimerEnv Timer} {ν : ClockValuation Timer}
    {δ : ClockConstraint Timer} (hdom : θ.InDomain δ)
    (hext : ∀ (x : Timer) (v : ℝ≥0), θ x = some v → ν x = v) :
    θ.SatisfiesInDomain δ ↔ δ.Satisfies ν := by
  rw [satisfiesInDomain_iff, and_iff_right hdom]
  induction δ with
  | true => simp
  | gt x n =>
    rcases (mem_dom_iff_exists θ x).mp ((inDomain_gt θ x n).mp hdom) with ⟨v, hv⟩
    simp only [satisfies_gt, ClockConstraint.satisfies_gt, hext x v hv]
    constructor
    · rintro ⟨v', hv', hlt⟩
      have heq : v' = v := Option.some.inj (hv'.symm.trans hv)
      rwa [← heq]
    · intro hlt
      exact ⟨v, hv, hlt⟩
  | eq x n =>
    rcases (mem_dom_iff_exists θ x).mp ((inDomain_eq θ x n).mp hdom) with ⟨v, hv⟩
    simp only [satisfies_eq, ClockConstraint.satisfies_eq, hext x v hv]
    constructor
    · rintro ⟨v', hv', heqv⟩
      have heq : v' = v := Option.some.inj (hv'.symm.trans hv)
      rwa [← heq]
    · intro heqv
      exact ⟨v, hv, heqv⟩
  | diffGt x y n =>
    rcases (inDomain_diffGt θ x y n).mp hdom with ⟨hx, hy⟩
    rcases (mem_dom_iff_exists θ x).mp hx with ⟨vx, hvx⟩
    rcases (mem_dom_iff_exists θ y).mp hy with ⟨vy, hvy⟩
    simp only [satisfies_diffGt, ClockConstraint.satisfies_diffGt,
      hext x vx hvx, hext y vy hvy]
    constructor
    · rintro ⟨vx', vy', hvx', hvy', hlt⟩
      have hx' : vx' = vx := Option.some.inj (hvx'.symm.trans hvx)
      have hy' : vy' = vy := Option.some.inj (hvy'.symm.trans hvy)
      rwa [← hx', ← hy']
    · intro hlt
      exact ⟨vx, vy, hvx, hvy, hlt⟩
  | diffEq x y n =>
    rcases (inDomain_diffEq θ x y n).mp hdom with ⟨hx, hy⟩
    rcases (mem_dom_iff_exists θ x).mp hx with ⟨vx, hvx⟩
    rcases (mem_dom_iff_exists θ y).mp hy with ⟨vy, hvy⟩
    simp only [satisfies_diffEq, ClockConstraint.satisfies_diffEq,
      hext x vx hvx, hext y vy hvy]
    constructor
    · rintro ⟨vx', vy', hvx', hvy', heqv⟩
      have hx' : vx' = vx := Option.some.inj (hvx'.symm.trans hvx)
      have hy' : vy' = vy := Option.some.inj (hvy'.symm.trans hvy)
      rwa [← hx', ← hy']
    · intro heqv
      exact ⟨vx, vy, hvx, hvy, heqv⟩
  | not δ ih =>
    simp only [satisfies_not, ClockConstraint.satisfies_not]
    exact not_congr (ih ((inDomain_not θ δ).mp hdom))
  | and δ₁ δ₂ ih₁ ih₂ =>
    rcases (inDomain_and θ δ₁ δ₂).mp hdom with ⟨h₁, h₂⟩
    simp only [satisfies_and, ClockConstraint.satisfies_and]
    exact and_congr (ih₁ h₁) (ih₂ h₂)

end TimerEnv

end TimedAutomata
