module

public import PaperLib.Probability.Control.FiniteHorizonMDP.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.Tactic.Linarith
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Episodic Stage-Dependent Markov Decision Processes and Simulation Lemma

Zero-indexed, stage-dependent finite-horizon episodic Markov decision processes on discrete state
and action spaces, built on canonical `Mathlib` probability mass functions (`PMF`) and linked to
`PaperLib.ProbabilityTheory.FiniteHorizonMDP`:

- **Stage-dependent episodic MDP** (`ProbabilityTheory.EpisodicMDP`): horizon `horizon : ℕ`,
  stage-indexed transition kernel `transition : ℕ → S → A → PMF S`, and stage-indexed reward
  `reward : ℕ → S → A → ℝ`, with embedding `EpisodicMDP.ofFiniteHorizonMDP`.
- **Policy evaluation & Bellman optimality**: zero-indexed randomized policy values
  (`randPolicyValue`, `randPolicyQValue`, `randPolicyValueLaw`) satisfying backward Bellman
  consistency for `h < M.horizon` and vanishing for `h ≥ M.horizon`; optimal values (`optValue`,
  `optQValue`), deterministic optimal policy (`optDetPolicy`), domination of randomized policies
  (`randPolicyValue_le_optValue`, `randPolicyQValue_le_optQValue`), and uniform bounds.
- **Trajectory PMF & bridge**: zero-indexed trajectory distribution (`trajPMF`, `episodeTrajPMF`),
  expected-reward equivalence (`randPolicyValue_eq_sum_trajPMF`,
  `randPolicyValueLaw_zero_eq_sum_episodeTrajPMF`), and stage-shift equivalence
  (`ofFiniteHorizonMDP_randPolicyValue_eq`).
- **Level-disjoint lifting & simulation lemma**: stage-independent `Option (Fin M.horizon × S)`
  lifting (`liftedTransition`, `liftedReward`, `liftedMDP`) preserving policy values
  (`liftedMDP_randPolicyValue_some`), backward value-difference telescoping
  (`randPolicyValue_sub_step`), trajectory-expectation difference identity
  (`randPolicyValue_sub_eq_sum_trajPMF`), uniform perturbation bounds (`abs_randPolicyValue_sub_le`,
  `abs_randPolicyValue_sub_le_of_nonneg_le_one`), and an explicit `Fin 2 × Fin 2` witness
  (`exists_nontrivial_episodicMDP_witness`).

## Main declarations

- `ProbabilityTheory.EpisodicMDP`, `ProbabilityTheory.EpisodicMDP.ofFiniteHorizonMDP`.
- `ProbabilityTheory.EpisodicMDP.randPolicyValueRem`,
  `ProbabilityTheory.EpisodicMDP.randPolicyValue`,
  `ProbabilityTheory.EpisodicMDP.randPolicyQValue`,
  `ProbabilityTheory.EpisodicMDP.randPolicyValueLaw`.
- `ProbabilityTheory.EpisodicMDP.optValueRem`, `ProbabilityTheory.EpisodicMDP.optValue`,
  `ProbabilityTheory.EpisodicMDP.optQValue`, `ProbabilityTheory.EpisodicMDP.optDetPolicy`,
  `ProbabilityTheory.EpisodicMDP.randPolicyValue_le_optValue`,
  `ProbabilityTheory.EpisodicMDP.randPolicyValue_optDetPolicy_eq_optValue`.
- `ProbabilityTheory.EpisodicMDP.trajPMF`, `ProbabilityTheory.EpisodicMDP.episodeTrajPMF`,
  `ProbabilityTheory.EpisodicMDP.randPolicyValue_eq_sum_trajPMF`,
  `ProbabilityTheory.EpisodicMDP.randPolicyValueLaw_zero_eq_sum_episodeTrajPMF`,
  `ProbabilityTheory.EpisodicMDP.ofFiniteHorizonMDP_randPolicyValue_eq`.
- `ProbabilityTheory.EpisodicMDP.liftedTransition`,
  `ProbabilityTheory.EpisodicMDP.liftedReward`, `ProbabilityTheory.EpisodicMDP.liftedMDP`,
  `ProbabilityTheory.EpisodicMDP.liftedPolicy`,
  `ProbabilityTheory.EpisodicMDP.liftedMDP_randPolicyValue_some`.
- `ProbabilityTheory.EpisodicMDP.randPolicyValue_sub_step`,
  `ProbabilityTheory.EpisodicMDP.randPolicyValue_sub_eq_sum_trajPMF`,
  `ProbabilityTheory.EpisodicMDP.abs_randPolicyValue_sub_le`,
  `ProbabilityTheory.EpisodicMDP.abs_randPolicyValue_sub_le_of_nonneg_le_one`,
  `ProbabilityTheory.exists_nontrivial_episodicMDP_witness`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal

namespace ProbabilityTheory

open PaperLib.ProbabilityTheory (FiniteHorizonMDP)

/-- A stage-dependent episodic Markov decision process with state space `S`, action space `A`,
horizon `horizon : ℕ` (stages `0, …, horizon - 1`), stage-dependent transition kernel
`transition : ℕ → S → A → PMF S`, and stage-dependent reward `reward : ℕ → S → A → ℝ`. -/
@[ext]
structure EpisodicMDP (S : Type*) (A : Type*) where
  /-- Number of decision stages (`0, …, horizon - 1`) in each episode. -/
  horizon : ℕ
  /-- Stage-dependent transition probability mass function. -/
  transition : ℕ → S → A → PMF S
  /-- Stage-dependent one-step reward function. -/
  reward : ℕ → S → A → ℝ

namespace EpisodicMDP

section Embedding

variable {S : Type*} {A : Type*}

/-- Embed a stationary-kernel `FiniteHorizonMDP` as a stage-dependent `EpisodicMDP`. -/
def ofFiniteHorizonMDP (F : FiniteHorizonMDP S A) : EpisodicMDP S A where
  horizon := F.horizon
  transition := fun _ ↦ F.transition
  reward := fun _ ↦ F.reward

/-- Definitional formula for `ofFiniteHorizonMDP`. -/
lemma ofFiniteHorizonMDP_def (F : FiniteHorizonMDP S A) :
    ofFiniteHorizonMDP F =
      { horizon := F.horizon, transition := fun _ ↦ F.transition, reward := fun _ ↦ F.reward } :=
  by rfl

/-- Horizon of an embedded `FiniteHorizonMDP`. -/
@[simp, grind =]
lemma ofFiniteHorizonMDP_horizon (F : FiniteHorizonMDP S A) :
    (ofFiniteHorizonMDP F).horizon = F.horizon := by rfl

/-- Stage transition of an embedded `FiniteHorizonMDP`. -/
@[simp, grind =]
lemma ofFiniteHorizonMDP_transition (F : FiniteHorizonMDP S A) (h : ℕ) (s : S) (a : A) :
    (ofFiniteHorizonMDP F).transition h s a = F.transition s a := by rfl

/-- Stage reward of an embedded `FiniteHorizonMDP`. -/
@[simp, grind =]
lemma ofFiniteHorizonMDP_reward (F : FiniteHorizonMDP S A) (h : ℕ) (s : S) (a : A) :
    (ofFiniteHorizonMDP F).reward h s a = F.reward s a := by rfl

end Embedding

section PolicyEvaluation

variable {S : Type*} {A : Type*} [Fintype S] [Fintype A] (M : EpisodicMDP S A)

/-- Remaining-steps randomized Markov policy value starting at stage `h` with `k` steps
remaining. -/
def randPolicyValueRem (π : ℕ → S → PMF A) : ℕ → ℕ → S → ℝ
  | _, 0, _ => 0
  | h, k + 1, s => ∑ a : A, (π h s a).toReal * (M.reward h s a +
      ∑ s' : S, (M.transition h s a s').toReal * randPolicyValueRem π (h + 1) k s')

/-- Definitional recursion for `randPolicyValueRem`. -/
lemma randPolicyValueRem_def (π : ℕ → S → PMF A) (h k : ℕ) (s : S) :
    M.randPolicyValueRem π h k s = match k with
      | 0 => 0
      | m + 1 => ∑ a : A, (π h s a).toReal * (M.reward h s a +
          ∑ s' : S, (M.transition h s a s').toReal *
            M.randPolicyValueRem π (h + 1) m s') := by cases k <;> rfl

/-- Zero remaining steps yield zero randomized policy value. -/
@[simp, grind =]
lemma randPolicyValueRem_zero (π : ℕ → S → PMF A) (h : ℕ) (s : S) :
    M.randPolicyValueRem π h 0 s = 0 := by rfl

/-- Successor step of `randPolicyValueRem`. -/
@[simp, grind =]
lemma randPolicyValueRem_succ (π : ℕ → S → PMF A) (h k : ℕ) (s : S) :
    M.randPolicyValueRem π h (k + 1) s = ∑ a : A, (π h s a).toReal * (M.reward h s a +
      ∑ s' : S, (M.transition h s a s').toReal * M.randPolicyValueRem π (h + 1) k s') := by rfl

/-- Randomized Markov policy value `V^π_h(s)` from stage `h` through `M.horizon - 1`
(returning `0` for `h ≥ M.horizon`). -/
def randPolicyValue (π : ℕ → S → PMF A) (h : ℕ) (s : S) : ℝ :=
  M.randPolicyValueRem π h (M.horizon - h) s

/-- Definitional formula for `randPolicyValue`. -/
lemma randPolicyValue_def (π : ℕ → S → PMF A) (h : ℕ) (s : S) :
    M.randPolicyValue π h s = M.randPolicyValueRem π h (M.horizon - h) s := by rfl

/-- Terminal boundary condition `V^π_H(s) = 0`. -/
@[simp, grind =]
lemma randPolicyValue_terminal (π : ℕ → S → PMF A) (s : S) :
    M.randPolicyValue π M.horizon s = 0 := by simp [randPolicyValue_def]

/-- Randomized policy value vanishes at or beyond the horizon. -/
lemma randPolicyValue_of_ge (π : ℕ → S → PMF A) {h : ℕ} (hh : M.horizon ≤ h) (s : S) :
    M.randPolicyValue π h s = 0 := by
  rw [randPolicyValue_def, Nat.sub_eq_zero_of_le hh, randPolicyValueRem_zero]

/-- Randomized Markov policy action-value `Q^π_h(s, a)` at stage `h` (returning `0` for
`h ≥ M.horizon`). -/
def randPolicyQValue (π : ℕ → S → PMF A) (h : ℕ) (s : S) (a : A) : ℝ :=
  if h < M.horizon then
    M.reward h s a + ∑ s' : S, (M.transition h s a s').toReal * M.randPolicyValue π (h + 1) s'
  else 0

/-- Definitional formula for `randPolicyQValue`. -/
lemma randPolicyQValue_def (π : ℕ → S → PMF A) (h : ℕ) (s : S) (a : A) :
    M.randPolicyQValue π h s a = if h < M.horizon then
      M.reward h s a + ∑ s' : S, (M.transition h s a s').toReal * M.randPolicyValue π (h + 1) s'
    else 0 := by rfl

/-- Terminal boundary condition `Q^π_H(s, a) = 0`. -/
@[simp, grind =]
lemma randPolicyQValue_terminal (π : ℕ → S → PMF A) (s : S) (a : A) :
    M.randPolicyQValue π M.horizon s a = 0 := by simp [randPolicyQValue_def]

/-- Randomized policy action-value vanishes at or beyond the horizon. -/
lemma randPolicyQValue_of_ge (π : ℕ → S → PMF A) {h : ℕ} (hh : M.horizon ≤ h)
    (s : S) (a : A) : M.randPolicyQValue π h s a = 0 := by
  rw [randPolicyQValue_def, ite_eq_right_iff.mpr fun hlt ↦ absurd hh (Nat.not_le.mpr hlt)]

/-- Bellman action-value recursion for `randPolicyQValue` when `h < M.horizon`. -/
lemma randPolicyQValue_step (π : ℕ → S → PMF A) {h : ℕ} (hh : h < M.horizon)
    (s : S) (a : A) :
    M.randPolicyQValue π h s a = M.reward h s a +
      ∑ s' : S, (M.transition h s a s').toReal * M.randPolicyValue π (h + 1) s' := by
  rw [randPolicyQValue_def, ite_eq_left_iff.mpr fun hnot ↦ absurd hh hnot]

/-- Exact Bellman consistency linking `randPolicyValue` and `randPolicyQValue` at all stages. -/
lemma randPolicyValue_eq_sum_randPolicyQValue (π : ℕ → S → PMF A) (h : ℕ) (s : S) :
    M.randPolicyValue π h s = ∑ a : A, (π h s a).toReal * M.randPolicyQValue π h s a := by
  by_cases hh : h < M.horizon
  · rw [randPolicyValue_def, show M.horizon - h = (M.horizon - (h + 1)) + 1 by omega,
      randPolicyValueRem_succ]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [M.randPolicyQValue_step π hh s a]; simp_rw [randPolicyValue_def]
  · have hge : M.horizon ≤ h := Nat.le_of_not_lt hh
    simp [M.randPolicyValue_of_ge π hge s, M.randPolicyQValue_of_ge π hge s]

/-- Bellman evaluation equation for `randPolicyValue` when `h < M.horizon`. -/
lemma randPolicyValue_step (π : ℕ → S → PMF A) {h : ℕ} (hh : h < M.horizon) (s : S) :
    M.randPolicyValue π h s = ∑ a : A, (π h s a).toReal * (M.reward h s a +
      ∑ s' : S, (M.transition h s a s').toReal * M.randPolicyValue π (h + 1) s') := by
  rw [M.randPolicyValue_eq_sum_randPolicyQValue π h s]
  exact Finset.sum_congr rfl fun a _ ↦ by rw [M.randPolicyQValue_step π hh s a]

/-- Initial-distribution expectation `V^π_h(ρ) = ∑ s, ρ(s) V^π_h(s)`. -/
def randPolicyValueLaw (π : ℕ → S → PMF A) (h : ℕ) (ρ : PMF S) : ℝ :=
  ∑ s : S, (ρ s).toReal * M.randPolicyValue π h s

/-- Definitional formula for `randPolicyValueLaw`. -/
lemma randPolicyValueLaw_def (π : ℕ → S → PMF A) (h : ℕ) (ρ : PMF S) :
    M.randPolicyValueLaw π h ρ = ∑ s : S, (ρ s).toReal * M.randPolicyValue π h s := by rfl

/-- `randPolicyValueLaw` evaluated on a Dirac initial state `PMF.pure s`. -/
@[simp, grind =]
lemma randPolicyValueLaw_pure (π : ℕ → S → PMF A) (h : ℕ) (s : S) :
    M.randPolicyValueLaw π h (PMF.pure s) = M.randPolicyValue π h s := by
  classical
  simp [randPolicyValueLaw_def, PMF.pure_apply, apply_ite ENNReal.toReal]

/-- Terminal boundary condition for `randPolicyValueLaw`. -/
@[simp, grind =]
lemma randPolicyValueLaw_terminal (π : ℕ → S → PMF A) (ρ : PMF S) :
    M.randPolicyValueLaw π M.horizon ρ = 0 := by simp [randPolicyValueLaw_def]

/-- Nonnegativity of `randPolicyValueRem` when stage rewards are nonnegative on `< h + k`. -/
lemma randPolicyValueRem_nonneg (π : ℕ → S → PMF A) :
    ∀ (k h : ℕ) (s : S), (∀ t < h + k, ∀ x a, 0 ≤ M.reward t x a) →
      0 ≤ M.randPolicyValueRem π h k s := by
  intro k; induction k with
  | zero => intro h s _; simp
  | succ k ih =>
      intro h s hr; rw [randPolicyValueRem_succ]
      refine Finset.sum_nonneg fun a _ ↦ mul_nonneg ENNReal.toReal_nonneg ?_
      exact add_nonneg (hr h (by omega) s a) (Finset.sum_nonneg fun s' _ ↦
        mul_nonneg ENNReal.toReal_nonneg (ih (h + 1) s' fun t ht ↦ hr t (by omega)))

/-- Nonnegativity of `randPolicyValue` when stage rewards are nonnegative on `< M.horizon`. -/
lemma randPolicyValue_nonneg (hr : ∀ t < M.horizon, ∀ x a, 0 ≤ M.reward t x a)
    (π : ℕ → S → PMF A) (h : ℕ) (s : S) : 0 ≤ M.randPolicyValue π h s := by
  by_cases hh : h < M.horizon
  · rw [randPolicyValue_def]; exact M.randPolicyValueRem_nonneg π _ h s fun t ht ↦ hr t (by omega)
  · rw [M.randPolicyValue_of_ge π (Nat.le_of_not_lt hh) s]

/-- Upper bound `randPolicyValueRem ≤ k` when stage rewards are at most `1` on `< h + k`. -/
lemma randPolicyValueRem_le (π : ℕ → S → PMF A) :
    ∀ (k h : ℕ) (s : S), (∀ t < h + k, ∀ x a, M.reward t x a ≤ 1) →
      M.randPolicyValueRem π h k s ≤ k := by
  intro k; induction k with
  | zero => intro h s _; simp
  | succ k ih =>
      intro h s hr1; rw [randPolicyValueRem_succ]
      refine PMF.sum_toReal_mul_le (π h s) Finset.univ (Nat.cast_nonneg (k + 1)) fun a _ ↦ ?_
      have hsum : ∑ s' : S, (M.transition h s a s').toReal *
          M.randPolicyValueRem π (h + 1) k s' ≤ k :=
        PMF.sum_toReal_mul_le (M.transition h s a) Finset.univ (Nat.cast_nonneg k)
          fun s' _ ↦ ih (h + 1) s' fun t ht ↦ hr1 t (by omega)
      push_cast; linarith [hr1 h (by omega) s a]

/-- Horizon upper bound `randPolicyValue ≤ M.horizon - h` when stage rewards are at most `1`. -/
lemma randPolicyValue_le (hr1 : ∀ t < M.horizon, ∀ x a, M.reward t x a ≤ 1)
    (π : ℕ → S → PMF A) (h : ℕ) (s : S) :
    M.randPolicyValue π h s ≤ ((M.horizon - h : ℕ) : ℝ) := by
  by_cases hh : h < M.horizon
  · rw [randPolicyValue_def]; exact M.randPolicyValueRem_le π _ h s fun t ht ↦ hr1 t (by omega)
  · have hge : M.horizon ≤ h := Nat.le_of_not_lt hh
    rw [M.randPolicyValue_of_ge π hge s, Nat.sub_eq_zero_of_le hge, Nat.cast_zero]

/-- Absolute value bound `|randPolicyValueRem π h k s| ≤ R * k` when `|M.reward t x a| ≤ R`
for stages `t < h + k`. -/
lemma abs_randPolicyValueRem_le {R : ℝ} (π : ℕ → S → PMF A) :
    ∀ (k h : ℕ) (s : S), (∀ t < h + k, ∀ x a, |M.reward t x a| ≤ R) →
      |M.randPolicyValueRem π h k s| ≤ R * k := by
  intro k; induction k with
  | zero => intro h s _; simp
  | succ k ih =>
      intro h s hR; rw [randPolicyValueRem_succ]
      obtain ⟨a₀, _⟩ := PMF.support_nonempty (π h s)
      have hR0 : 0 ≤ R := (abs_nonneg _).trans (hR h (by omega) s a₀)
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      simp_rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
      refine PMF.sum_toReal_mul_le (π h s) Finset.univ (mul_nonneg hR0 (Nat.cast_nonneg (k + 1)))
        fun a _ ↦ ?_
      have hsum : |∑ s' : S, (M.transition h s a s').toReal *
          M.randPolicyValueRem π (h + 1) k s'| ≤ R * k := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        simp_rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
        exact PMF.sum_toReal_mul_le (M.transition h s a) Finset.univ
          (mul_nonneg hR0 (Nat.cast_nonneg k)) fun s' _ ↦ ih (h + 1) s' fun t ht ↦ hR t (by omega)
      have htri := abs_add_le (M.reward h s a)
        (∑ s' : S, (M.transition h s a s').toReal * M.randPolicyValueRem π (h + 1) k s')
      push_cast; linarith [hR h (by omega) s a]

/-- Absolute value bound `|randPolicyValue π h s| ≤ R * (M.horizon - h)` when `|M.reward| ≤ R`
on stages `< M.horizon`. -/
lemma abs_randPolicyValue_le {R : ℝ}
    (hR : ∀ t < M.horizon, ∀ x a, |M.reward t x a| ≤ R)
    (π : ℕ → S → PMF A) (h : ℕ) (s : S) :
    |M.randPolicyValue π h s| ≤ R * ((M.horizon - h : ℕ) : ℝ) := by
  by_cases hh : h < M.horizon
  · rw [randPolicyValue_def]; exact M.abs_randPolicyValueRem_le π _ h s fun t ht ↦ hR t (by omega)
  · have hge : M.horizon ≤ h := Nat.le_of_not_lt hh
    rw [M.randPolicyValue_of_ge π hge s, Nat.sub_eq_zero_of_le hge]; simp

end PolicyEvaluation

section Optimality

variable {S : Type*} {A : Type*} [Fintype S] [Fintype A] [Nonempty A] (M : EpisodicMDP S A)

/-- Remaining-steps optimal value starting at stage `h` with `k` steps remaining. -/
def optValueRem : ℕ → ℕ → S → ℝ
  | _, 0, _ => 0
  | h, k + 1, s => Finset.univ.sup' Finset.univ_nonempty fun a : A ↦
      M.reward h s a + ∑ s' : S, (M.transition h s a s').toReal * optValueRem (h + 1) k s'

/-- Definitional recursion for `optValueRem`. -/
lemma optValueRem_def (h k : ℕ) (s : S) :
    M.optValueRem h k s = match k with
      | 0 => 0
      | m + 1 => Finset.univ.sup' Finset.univ_nonempty fun a : A ↦
          M.reward h s a +
            ∑ s' : S, (M.transition h s a s').toReal * M.optValueRem (h + 1) m s' := by
  cases k <;> rfl

/-- Zero remaining steps yield zero optimal value. -/
@[simp, grind =]
lemma optValueRem_zero (h : ℕ) (s : S) : M.optValueRem h 0 s = 0 := by rfl

/-- Successor step of `optValueRem`. -/
@[simp, grind =]
lemma optValueRem_succ (h k : ℕ) (s : S) :
    M.optValueRem h (k + 1) s = Finset.univ.sup' Finset.univ_nonempty fun a : A ↦
      M.reward h s a + ∑ s' : S, (M.transition h s a s').toReal * M.optValueRem (h + 1) k s' := by
  rfl

/-- Optimal value function `V⋆_h(s)` from stage `h` through `M.horizon - 1`. -/
def optValue (h : ℕ) (s : S) : ℝ := M.optValueRem h (M.horizon - h) s

/-- Definitional formula for `optValue`. -/
lemma optValue_def (h : ℕ) (s : S) : M.optValue h s = M.optValueRem h (M.horizon - h) s := by rfl

/-- Terminal boundary condition `V⋆_H(s) = 0`. -/
@[simp, grind =]
lemma optValue_terminal (s : S) : M.optValue M.horizon s = 0 := by simp [optValue_def]

/-- Optimal value vanishes at or beyond the horizon. -/
lemma optValue_of_ge {h : ℕ} (hh : M.horizon ≤ h) (s : S) : M.optValue h s = 0 := by
  rw [optValue_def, Nat.sub_eq_zero_of_le hh, optValueRem_zero]

/-- Optimal action-value function `Q⋆_h(s, a)` at stage `h` (vanishing for `h ≥ M.horizon`). -/
def optQValue (h : ℕ) (s : S) (a : A) : ℝ :=
  if h < M.horizon then
    M.reward h s a + ∑ s' : S, (M.transition h s a s').toReal * M.optValue (h + 1) s'
  else 0

/-- Definitional formula for `optQValue`. -/
lemma optQValue_def (h : ℕ) (s : S) (a : A) :
    M.optQValue h s a = if h < M.horizon then
      M.reward h s a + ∑ s' : S, (M.transition h s a s').toReal * M.optValue (h + 1) s'
    else 0 := by rfl

/-- Terminal boundary condition `Q⋆_H(s, a) = 0`. -/
@[simp, grind =]
lemma optQValue_terminal (s : S) (a : A) : M.optQValue M.horizon s a = 0 := by
  simp [optQValue_def]

/-- Optimal action-value vanishes at or beyond the horizon. -/
lemma optQValue_of_ge {h : ℕ} (hh : M.horizon ≤ h) (s : S) (a : A) : M.optQValue h s a = 0 := by
  rw [optQValue_def, ite_eq_right_iff.mpr fun hlt ↦ absurd hh (Nat.not_le.mpr hlt)]

/-- Bellman optimality equation for `Q⋆_h(s, a)` when `h < M.horizon`. -/
lemma optQValue_step {h : ℕ} (hh : h < M.horizon) (s : S) (a : A) :
    M.optQValue h s a = M.reward h s a +
      ∑ s' : S, (M.transition h s a s').toReal * M.optValue (h + 1) s' := by
  rw [optQValue_def, ite_eq_left_iff.mpr fun hnot ↦ absurd hh hnot]

/-- Optimal Bellman equation relating `V⋆_h(s)` and `Q⋆_h(s, a)` at every stage `h`. -/
theorem optValue_eq_sup'_optQValue (h : ℕ) (s : S) :
    M.optValue h s = Finset.univ.sup' Finset.univ_nonempty fun a : A ↦ M.optQValue h s a := by
  by_cases hh : h < M.horizon
  · rw [optValue_def, show M.horizon - h = (M.horizon - (h + 1)) + 1 by omega, optValueRem_succ]
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le Finset.univ_nonempty _ fun a _ ↦ ?_
      simp_rw [← optValue_def]; rw [← M.optQValue_step hh s a]
      exact Finset.le_sup' (fun b : A ↦ M.optQValue h s b) (Finset.mem_univ a)
    · refine Finset.sup'_le Finset.univ_nonempty _ fun a _ ↦ ?_
      rw [M.optQValue_step hh s a]; simp_rw [optValue_def]
      exact Finset.le_sup' (fun b : A ↦ M.reward h s b + ∑ s' : S,
        (M.transition h s b s').toReal * M.optValueRem (h + 1) (M.horizon - (h + 1)) s')
        (Finset.mem_univ a)
  · have hge : M.horizon ≤ h := Nat.le_of_not_lt hh
    rw [M.optValue_of_ge hge s]
    obtain ⟨a₀⟩ := ‹Nonempty A›
    exact le_antisymm ((M.optQValue_of_ge hge s a₀).symm.le.trans
      (Finset.le_sup' (fun b : A ↦ M.optQValue h s b) (Finset.mem_univ a₀)))
      (Finset.sup'_le Finset.univ_nonempty _ fun a _ ↦ (M.optQValue_of_ge hge s a).le)

/-- Optimal greedy deterministic Markov policy selecting a maximizer of `optQValue`. -/
def optDetPolicy (h : ℕ) (s : S) : A :=
  (Finset.univ.exists_mem_eq_sup' Finset.univ_nonempty fun a : A ↦ M.optQValue h s a).choose

/-- Definitional formula for `optDetPolicy`. -/
lemma optDetPolicy_def (h : ℕ) (s : S) :
    M.optDetPolicy h s = (Finset.univ.exists_mem_eq_sup' Finset.univ_nonempty
      fun a : A ↦ M.optQValue h s a).choose := by rfl

/-- `optDetPolicy` attains `optValue` inside `optQValue`. -/
lemma optQValue_optDetPolicy (h : ℕ) (s : S) :
    M.optQValue h s (M.optDetPolicy h s) = M.optValue h s := by
  rw [optValue_eq_sup'_optQValue, optDetPolicy_def]
  exact ((Finset.univ.exists_mem_eq_sup' Finset.univ_nonempty
    fun a : A ↦ M.optQValue h s a).choose_spec.2).symm

/-- Remaining-steps domination of randomized policy values by `optValueRem`. -/
lemma randPolicyValueRem_le_optValueRem (π : ℕ → S → PMF A) (h k : ℕ) (s : S) :
    M.randPolicyValueRem π h k s ≤ M.optValueRem h k s := by
  induction k generalizing h s with
  | zero => simp
  | succ k ih =>
      rw [randPolicyValueRem_succ, optValueRem_succ]
      let g : A → ℝ := fun a ↦ M.reward h s a +
        ∑ s' : S, (M.transition h s a s').toReal * M.optValueRem (h + 1) k s'
      have hbound : ∀ a : A, M.reward h s a + ∑ s' : S,
          (M.transition h s a s').toReal * M.randPolicyValueRem π (h + 1) k s' ≤
          Finset.univ.sup' Finset.univ_nonempty g := fun a ↦
        (add_le_add_right (Finset.sum_le_sum fun s' _ ↦
          mul_le_mul_of_nonneg_left (ih (h + 1) s') ENNReal.toReal_nonneg) _).trans
          (Finset.le_sup' g (Finset.mem_univ a))
      calc
        ∑ a : A, (π h s a).toReal * (M.reward h s a + ∑ s' : S,
            (M.transition h s a s').toReal * M.randPolicyValueRem π (h + 1) k s')
          ≤ ∑ a : A, (π h s a).toReal * Finset.univ.sup' Finset.univ_nonempty g :=
              Finset.sum_le_sum fun a _ ↦
                mul_le_mul_of_nonneg_left (hbound a) ENNReal.toReal_nonneg
        _ = Finset.univ.sup' Finset.univ_nonempty g := by
              rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]

/-- Bellman dominance: every randomized Markov policy achieves value at most `optValue`. -/
theorem randPolicyValue_le_optValue (π : ℕ → S → PMF A) (h : ℕ) (s : S) :
    M.randPolicyValue π h s ≤ M.optValue h s := by
  rw [randPolicyValue_def, optValue_def]
  exact M.randPolicyValueRem_le_optValueRem π h (M.horizon - h) s

/-- Action-value Bellman dominance: `randPolicyQValue ≤ optQValue`. -/
theorem randPolicyQValue_le_optQValue (π : ℕ → S → PMF A) (h : ℕ) (s : S) (a : A) :
    M.randPolicyQValue π h s a ≤ M.optQValue h s a := by
  by_cases hh : h < M.horizon
  · rw [M.randPolicyQValue_step π hh s a, M.optQValue_step hh s a]
    gcongr with s'; exact M.randPolicyValue_le_optValue π (h + 1) s'
  · have hge : M.horizon ≤ h := Nat.le_of_not_lt hh
    rw [M.randPolicyQValue_of_ge π hge s a, M.optQValue_of_ge hge s a]

/-- **Deterministic greedy policy optimality**: `optDetPolicy` attains `optValue` at every stage
and state. -/
theorem randPolicyValue_optDetPolicy_eq_optValue (h : ℕ) (s : S) :
    M.randPolicyValue (fun t x ↦ PMF.pure (M.optDetPolicy t x)) h s = M.optValue h s := by
  classical
  suffices hgen : ∀ k h s, M.randPolicyValue (fun t x ↦ PMF.pure (M.optDetPolicy t x)) h s =
      M.optValue h s ∨ k < M.horizon - h from
    (hgen (M.horizon - h) h s).resolve_right (lt_irrefl _)
  intro k; induction k with
  | zero =>
      intro h s; by_cases hlt : h < M.horizon
      · right; omega
      · left; have hge : M.horizon ≤ h := Nat.le_of_not_lt hlt
        rw [M.randPolicyValue_of_ge _ hge s, M.optValue_of_ge hge s]
  | succ k ih =>
      intro h s; by_cases hle : M.horizon - h ≤ k + 1
      · by_cases hlt : h < M.horizon
        · left; rw [M.randPolicyValue_step _ hlt s]
          simp only [PMF.pure_apply, apply_ite ENNReal.toReal, ENNReal.toReal_one,
            ENNReal.toReal_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
            Finset.mem_univ, ite_true]
          have hnext : ∀ s' : S, M.randPolicyValue
              (fun t x ↦ PMF.pure (M.optDetPolicy t x)) (h + 1) s' = M.optValue (h + 1) s' :=
            fun s' ↦ (ih (h + 1) s').resolve_right (by omega)
          simp_rw [hnext]
          rw [← M.optQValue_step hlt s (M.optDetPolicy h s), M.optQValue_optDetPolicy h s]
        · left; have hge : M.horizon ≤ h := Nat.le_of_not_lt hlt
          rw [M.randPolicyValue_of_ge _ hge s, M.optValue_of_ge hge s]
      · right; omega

/-- Nonnegativity of `optValueRem` when stage rewards are nonnegative on `< h + k`. -/
lemma optValueRem_nonneg (h k : ℕ) (s : S) (hr : ∀ t < h + k, ∀ x a, 0 ≤ M.reward t x a) :
    0 ≤ M.optValueRem h k s := by
  obtain ⟨a₀⟩ := ‹Nonempty A›
  exact (M.randPolicyValueRem_nonneg (fun _ _ ↦ PMF.pure a₀) k h s hr).trans
    (M.randPolicyValueRem_le_optValueRem (fun _ _ ↦ PMF.pure a₀) h k s)

/-- Nonnegativity of `optValue` when stage rewards are nonnegative on `< M.horizon`. -/
lemma optValue_nonneg (hr : ∀ t < M.horizon, ∀ x a, 0 ≤ M.reward t x a) (h : ℕ) (s : S) :
    0 ≤ M.optValue h s := by
  by_cases hh : h < M.horizon
  · rw [optValue_def]; exact M.optValueRem_nonneg h _ s fun t ht ↦ hr t (by omega)
  · rw [M.optValue_of_ge (Nat.le_of_not_lt hh) s]

/-- Upper bound `optValueRem ≤ k` when stage rewards are at most `1` on `< h + k`. -/
lemma optValueRem_le :
    ∀ (k h : ℕ) (s : S), (∀ t < h + k, ∀ x a, M.reward t x a ≤ 1) →
      M.optValueRem h k s ≤ k := by
  intro k; induction k with
  | zero => intro h s _; simp
  | succ k ih =>
      intro h s hr1; rw [optValueRem_succ]
      refine Finset.sup'_le Finset.univ_nonempty _ fun a _ ↦ ?_
      have hsum : ∑ s' : S, (M.transition h s a s').toReal * M.optValueRem (h + 1) k s' ≤ k :=
        PMF.sum_toReal_mul_le (M.transition h s a) Finset.univ (Nat.cast_nonneg k)
          fun s' _ ↦ ih (h + 1) s' fun t ht ↦ hr1 t (by omega)
      push_cast; linarith [hr1 h (by omega) s a]

/-- Horizon upper bound `optValue ≤ M.horizon - h` when stage rewards are at most `1`. -/
lemma optValue_le (hr1 : ∀ t < M.horizon, ∀ x a, M.reward t x a ≤ 1) (h : ℕ) (s : S) :
    M.optValue h s ≤ ((M.horizon - h : ℕ) : ℝ) := by
  by_cases hh : h < M.horizon
  · rw [optValue_def]; exact M.optValueRem_le _ h s fun t ht ↦ hr1 t (by omega)
  · have hge : M.horizon ≤ h := Nat.le_of_not_lt hh
    rw [M.optValue_of_ge hge s, Nat.sub_eq_zero_of_le hge, Nat.cast_zero]

end Optimality

section TrajectoryLaw

variable {S : Type*} {A : Type*} (M : EpisodicMDP S A)

/-- Zero-indexed trajectory distribution `PMF (Fin k → S × A)` over `k` stages starting at stage
`h` and state `s` under randomized Markov policy `π`. -/
def trajPMF (π : ℕ → S → PMF A) : (h k : ℕ) → S → PMF (Fin k → S × A)
  | _, 0, _ => PMF.pure Fin.elim0
  | h, k + 1, s => (π h s).bind fun a ↦ (M.transition h s a).bind fun s' ↦
      (trajPMF π (h + 1) k s').map (Fin.cons (s, a))

/-- Definitional recursion for `trajPMF`. -/
lemma trajPMF_def (π : ℕ → S → PMF A) (h k : ℕ) (s : S) :
    M.trajPMF π h k s = match k with
      | 0 => PMF.pure Fin.elim0
      | m + 1 => (π h s).bind fun a ↦ (M.transition h s a).bind fun s' ↦
          (M.trajPMF π (h + 1) m s').map (Fin.cons (s, a)) := by cases k <;> rfl

/-- Zero-length trajectory distribution is the Dirac measure on `Fin.elim0`. -/
@[simp, grind =]
lemma trajPMF_zero (π : ℕ → S → PMF A) (h : ℕ) (s : S) :
    M.trajPMF π h 0 s = PMF.pure Fin.elim0 := by rfl

/-- Successor-length trajectory distribution unfolds via one policy step and one kernel step. -/
lemma trajPMF_succ (π : ℕ → S → PMF A) (h k : ℕ) (s : S) :
    M.trajPMF π h (k + 1) s = (π h s).bind fun a ↦ (M.transition h s a).bind fun s' ↦
      (M.trajPMF π (h + 1) k s').map (Fin.cons (s, a)) := by rfl

/-- Full-episode trajectory distribution over `Fin M.horizon → S × A` starting from initial state
distribution `ρ`. -/
def episodeTrajPMF (ρ : PMF S) (π : ℕ → S → PMF A) : PMF (Fin M.horizon → S × A) :=
  ρ.bind (M.trajPMF π 0 M.horizon)

/-- Definitional formula for `episodeTrajPMF`. -/
lemma episodeTrajPMF_def (ρ : PMF S) (π : ℕ → S → PMF A) :
    M.episodeTrajPMF ρ π = ρ.bind (M.trajPMF π 0 M.horizon) := by rfl

/-- `episodeTrajPMF` evaluated on a Dirac initial state `PMF.pure s`. -/
@[simp, grind =]
lemma episodeTrajPMF_pure (s : S) (π : ℕ → S → PMF A) :
    M.episodeTrajPMF (PMF.pure s) π = M.trajPMF π 0 M.horizon s := by
  simp [episodeTrajPMF_def]

section TrajExpectation

variable [Fintype S] [Fintype A]

/-- One-step disintegration of expectations over `M.trajPMF π h (k + 1) s`. -/
lemma sum_trajPMF_succ_apply (π : ℕ → S → PMF A) (h k : ℕ) (s : S)
    (f : (Fin (k + 1) → S × A) → ℝ) :
    ∑ ω : Fin (k + 1) → S × A, (M.trajPMF π h (k + 1) s ω).toReal * f ω =
      ∑ a : A, (π h s a).toReal * ∑ s' : S, (M.transition h s a s').toReal *
        ∑ ω' : Fin k → S × A, (M.trajPMF π (h + 1) k s' ω').toReal *
          f (Fin.cons (s, a) ω') := by
  classical
  have hmass (a : A) (s' : S) (ω : Fin (k + 1) → S × A) :
      ((M.trajPMF π (h + 1) k s').map (Fin.cons (s, a)) ω).toReal =
        if ω 0 = (s, a) then (M.trajPMF π (h + 1) k s' (Fin.tail ω)).toReal else 0 := by
    rw [PMF.map_apply]
    have htsum : (∑' x : Fin k → S × A,
        if ω = Fin.cons (s, a) x then M.trajPMF π (h + 1) k s' x else 0) =
        if ω 0 = (s, a) then M.trajPMF π (h + 1) k s' (Fin.tail ω) else 0 := by
      rw [tsum_fintype]
      by_cases h0 : ω 0 = (s, a)
      · have huniq : ∀ x : Fin k → S × A, (ω = Fin.cons (s, a) x) ↔ x = Fin.tail ω := fun x ↦
          ⟨fun hω ↦ by subst hω; simp,
           fun hω ↦ by subst hω; funext i; exact Fin.cases h0 (fun _ ↦ rfl) i⟩
        simp_rw [huniq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]; simp [h0]
      · have hne : ∀ x : Fin k → S × A, ω ≠ Fin.cons (s, a) x := fun x hω ↦ h0 (by simp [hω])
        simp [h0, hne]
    convert congrArg ENNReal.toReal htsum; split_ifs <;> simp
  have hbind (ω : Fin (k + 1) → S × A) :
      (M.trajPMF π h (k + 1) s ω).toReal =
        ∑ a : A, (π h s a).toReal * ∑ s' : S, (M.transition h s a s').toReal *
          ((M.trajPMF π (h + 1) k s').map (Fin.cons (s, a)) ω).toReal := by
    rw [trajPMF_succ, PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum
      (fun a _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [ENNReal.toReal_mul]; congr 1
    rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum
      (fun s' _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))]
    exact Finset.sum_congr rfl fun s' _ ↦ by rw [ENNReal.toReal_mul]
  calc
    ∑ ω : Fin (k + 1) → S × A, (M.trajPMF π h (k + 1) s ω).toReal * f ω
      = ∑ ω : Fin (k + 1) → S × A, ∑ a : A, ∑ s' : S,
          (π h s a).toReal * ((M.transition h s a s').toReal *
            (((M.trajPMF π (h + 1) k s').map (Fin.cons (s, a)) ω).toReal * f ω)) :=
          Finset.sum_congr rfl fun ω _ ↦ by
            rw [hbind ω]; simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
    _ = ∑ a : A, ∑ s' : S, ∑ ω : Fin (k + 1) → S × A,
          (π h s a).toReal * ((M.transition h s a s').toReal *
            (((M.trajPMF π (h + 1) k s').map (Fin.cons (s, a)) ω).toReal * f ω)) := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = _ := by
          simp_rw [← Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ ↦ congrArg _ ?_
          refine Finset.sum_congr rfl fun s' _ ↦ congrArg _ ?_
          simp_rw [hmass a s']
          rw [← Equiv.sum_comp (Fin.consEquiv (fun _ ↦ S × A)), Fintype.sum_prod_type]
          simp only [Fin.consEquiv_apply, Fin.cons_zero, Fin.tail_cons, ite_mul, zero_mul]
          rw [Finset.sum_comm]; simp

/-- **Equivalence of remaining-steps value recursion and expected trajectory reward**:
`M.randPolicyValueRem π h k s` equals the expectation under `M.trajPMF π h k s` of the
`k`-step sum of stage-dependent rewards. -/
theorem randPolicyValueRem_eq_sum_trajPMF (π : ℕ → S → PMF A) :
    ∀ (k h : ℕ) (s : S), M.randPolicyValueRem π h k s =
      ∑ ω : Fin k → S × A, (M.trajPMF π h k s ω).toReal *
        ∑ i : Fin k, M.reward (h + i.1) (ω i).1 (ω i).2 := by
  intro k; induction k with
  | zero => intro h s; simp
  | succ k ih =>
      intro h s; rw [randPolicyValueRem_succ, sum_trajPMF_succ_apply]
      refine Finset.sum_congr rfl fun a _ ↦ congrArg _ ?_
      have hstep (s' : S) :
          ∑ ω' : Fin k → S × A, (M.trajPMF π (h + 1) k s' ω').toReal *
            ∑ i : Fin (k + 1), M.reward (h + i.1)
              ((Fin.cons (α := fun _ ↦ S × A) (s, a) ω' i)).1
              ((Fin.cons (α := fun _ ↦ S × A) (s, a) ω' i)).2 =
            M.reward h s a + M.randPolicyValueRem π (h + 1) k s' := by
        have hrew (ω' : Fin k → S × A) :
            ∑ i : Fin (k + 1), M.reward (h + i.1)
              ((Fin.cons (α := fun _ ↦ S × A) (s, a) ω' i)).1
              ((Fin.cons (α := fun _ ↦ S × A) (s, a) ω' i)).2 =
              M.reward h s a + ∑ i : Fin k, M.reward (h + 1 + i.1) (ω' i).1 (ω' i).2 := by
          rw [Fin.sum_univ_succ]
          simp only [Fin.val_zero, add_zero, Fin.cons_zero, Fin.val_succ, Fin.cons_succ]
          congr 1; exact Finset.sum_congr rfl fun i _ ↦ by rw [show h + (i.1 + 1) =
            h + 1 + i.1 by omega]
        simp_rw [hrew, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
          PMF.sum_toReal_eq_one, one_mul, ih (h + 1) s']
      simp_rw [hstep, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
        PMF.sum_toReal_eq_one, one_mul]

/-- **Full-horizon trajectory value equivalence**: `M.randPolicyValue π h s` equals the
expected total reward under `M.trajPMF π h (M.horizon - h) s`. -/
theorem randPolicyValue_eq_sum_trajPMF (π : ℕ → S → PMF A) (h : ℕ) (s : S) :
    M.randPolicyValue π h s =
      ∑ ω : Fin (M.horizon - h) → S × A,
        (M.trajPMF π h (M.horizon - h) s ω).toReal *
          ∑ i : Fin (M.horizon - h), M.reward (h + i.1) (ω i).1 (ω i).2 := by
  rw [randPolicyValue_def]; exact M.randPolicyValueRem_eq_sum_trajPMF π (M.horizon - h) h s

/-- **Episode trajectory expectation identity**: `M.randPolicyValueLaw π 0 ρ` equals the
expected total episode reward under `M.episodeTrajPMF ρ π`. -/
theorem randPolicyValueLaw_zero_eq_sum_episodeTrajPMF (ρ : PMF S) (π : ℕ → S → PMF A) :
    M.randPolicyValueLaw π 0 ρ =
      ∑ ω : Fin M.horizon → S × A, (M.episodeTrajPMF ρ π ω).toReal *
        ∑ i : Fin M.horizon, M.reward i.1 (ω i).1 (ω i).2 := by
  classical
  have hbind (ω : Fin M.horizon → S × A) :
      (M.episodeTrajPMF ρ π ω).toReal =
        ∑ s : S, (ρ s).toReal * (M.trajPMF π 0 M.horizon s ω).toReal := by
    rw [episodeTrajPMF_def, PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum
      (fun s _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))]
    exact Finset.sum_congr rfl fun s _ ↦ by rw [ENNReal.toReal_mul]
  calc
    M.randPolicyValueLaw π 0 ρ
      = ∑ s : S, ∑ ω : Fin M.horizon → S × A,
          ((ρ s).toReal * (M.trajPMF π 0 M.horizon s ω).toReal) *
            ∑ i : Fin M.horizon, M.reward i.1 (ω i).1 (ω i).2 := by
          rw [randPolicyValueLaw_def]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [show M.randPolicyValue π 0 s = _ by
            simpa using M.randPolicyValue_eq_sum_trajPMF π 0 s]
          simp_rw [Finset.mul_sum, mul_assoc]
    _ = ∑ ω : Fin M.horizon → S × A,
          (∑ s : S, (ρ s).toReal * (M.trajPMF π 0 M.horizon s ω).toReal) *
            ∑ i : Fin M.horizon, M.reward i.1 (ω i).1 (ω i).2 := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun ω _ ↦ by rw [← Finset.sum_mul]
    _ = _ := Finset.sum_congr rfl fun ω _ ↦ by rw [hbind ω]

/-- Stage-shifted equivalence between the policy value of `EpisodicMDP.ofFiniteHorizonMDP F`
and `FiniteHorizonMDP.randPolicyValue` on `F`. -/
theorem ofFiniteHorizonMDP_randPolicyValue_eq (F : FiniteHorizonMDP S A)
    (π : ℕ → S → PMF A) (h : ℕ) (s : S) :
    (ofFiniteHorizonMDP F).randPolicyValue (fun t ↦ π (t + 1)) h s =
      F.randPolicyValue π (h + 1) s := by
  have hrem : ∀ k h : ℕ, h + k = F.horizon → ∀ s : S,
      (ofFiniteHorizonMDP F).randPolicyValueRem (fun t ↦ π (t + 1)) h k s =
        F.randPolicyValueRem π k s := by
    intro k; induction k with
    | zero => intro h _ s; rw [randPolicyValueRem_zero, FiniteHorizonMDP.randPolicyValueRem_zero]
    | succ k ih =>
        intro h hk s; rw [randPolicyValueRem_succ, FiniteHorizonMDP.randPolicyValueRem_succ,
          show F.horizon - k = h + 1 by omega]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        simp only [ofFiniteHorizonMDP_reward, ofFiniteHorizonMDP_transition]
        congr 2; exact Finset.sum_congr rfl fun s' _ ↦ by rw [ih (h + 1) (by omega) s']
  by_cases hh : h ≤ F.horizon
  · rw [randPolicyValue_def, FiniteHorizonMDP.randPolicyValue_def, ofFiniteHorizonMDP_horizon,
      show F.horizon + 1 - (h + 1) = F.horizon - h by omega]
    exact hrem (F.horizon - h) h (by omega) s
  · rw [randPolicyValue_def, FiniteHorizonMDP.randPolicyValue_def,
      show (ofFiniteHorizonMDP F).horizon - h = 0 by rw [ofFiniteHorizonMDP_horizon]; omega,
      show F.horizon + 1 - (h + 1) = 0 by omega,
      randPolicyValueRem_zero, FiniteHorizonMDP.randPolicyValueRem_zero]

end TrajExpectation

end TrajectoryLaw

section LevelDisjointLifting

section LiftedDefs

variable {S : Type*} {A : Type*} (M : EpisodicMDP S A)

/-- Stage-independent transition kernel on `Option (Fin M.horizon × S)` sending `(h, s)` to
`some (h + 1, s')` via `M.transition h.1 s a` when `h.1 + 1 < M.horizon`, and absorbing into
`none` when `h.1 + 1 = M.horizon` or at `none`. -/
def liftedTransition : Option (Fin M.horizon × S) → A → PMF (Option (Fin M.horizon × S))
  | none, _ => PMF.pure none
  | some (h, s), a =>
      if hlt : h.1 + 1 < M.horizon then
        (M.transition h.1 s a).map (fun s' ↦ some (⟨h.1 + 1, hlt⟩, s'))
      else PMF.pure none

/-- Definitional formula for `liftedTransition`. -/
lemma liftedTransition_def (os : Option (Fin M.horizon × S)) (a : A) :
    M.liftedTransition os a = match os with
      | none => PMF.pure none
      | some (h, s) =>
          if hlt : h.1 + 1 < M.horizon then
            (M.transition h.1 s a).map (fun s' ↦ some (⟨h.1 + 1, hlt⟩, s'))
          else PMF.pure none := by cases os <;> rfl

/-- Cemetery transition stays at `none` deterministically. -/
@[simp, grind =]
lemma liftedTransition_none (a : A) : M.liftedTransition none a = PMF.pure none := by rfl

/-- Live-state transition formula for `liftedTransition`. -/
@[simp, grind =]
lemma liftedTransition_some (h : Fin M.horizon) (s : S) (a : A) :
    M.liftedTransition (some (h, s)) a =
      if hlt : h.1 + 1 < M.horizon then
        (M.transition h.1 s a).map (fun s' ↦ some (⟨h.1 + 1, hlt⟩, s'))
      else PMF.pure none := by rfl

/-- Live-state transition at non-terminal stage `h.1 + 1 < M.horizon`. -/
lemma liftedTransition_some_lt {h : Fin M.horizon} (hlt : h.1 + 1 < M.horizon) (s : S) (a : A) :
    M.liftedTransition (some (h, s)) a =
      (M.transition h.1 s a).map (fun s' ↦ some (⟨h.1 + 1, hlt⟩, s')) := by
  rw [liftedTransition_some]; split_ifs; rfl

/-- Live-state transition at the final stage `h.1 + 1 = M.horizon` absorbs into `none`. -/
lemma liftedTransition_some_last {h : Fin M.horizon} (hlast : ¬ h.1 + 1 < M.horizon)
    (s : S) (a : A) : M.liftedTransition (some (h, s)) a = PMF.pure none := by
  rw [liftedTransition_some]; split_ifs; rfl

/-- Stage-independent reward on `Option (Fin M.horizon × S)` returning `M.reward h.1 s a` at
`some (h, s)` and `0` at the absorbing sink `none`. -/
def liftedReward : Option (Fin M.horizon × S) → A → ℝ
  | none, _ => 0
  | some (h, s), a => M.reward h.1 s a

/-- Definitional formula for `liftedReward`. -/
lemma liftedReward_def (os : Option (Fin M.horizon × S)) (a : A) :
    M.liftedReward os a = match os with
      | none => 0
      | some (h, s) => M.reward h.1 s a := by cases os <;> rfl

/-- Cemetery reward vanishes identically. -/
@[simp, grind =]
lemma liftedReward_none (a : A) : M.liftedReward none a = 0 := by rfl

/-- Live-state reward on `liftedReward`. -/
@[simp, grind =]
lemma liftedReward_some (h : Fin M.horizon) (s : S) (a : A) :
    M.liftedReward (some (h, s)) a = M.reward h.1 s a := by rfl

/-- Stage-independent `FiniteHorizonMDP` on `Option (Fin M.horizon × S)` lifting `M`. -/
def liftedMDP : FiniteHorizonMDP (Option (Fin M.horizon × S)) A where
  transition := M.liftedTransition
  reward := M.liftedReward
  horizon := M.horizon

/-- Definitional formula for `liftedMDP`. -/
lemma liftedMDP_def : M.liftedMDP =
    { transition := M.liftedTransition, reward := M.liftedReward, horizon := M.horizon } := by
  rfl

/-- Horizon of `liftedMDP`. -/
@[simp, grind =]
lemma liftedMDP_horizon : M.liftedMDP.horizon = M.horizon := by rfl

/-- Transition kernel of `liftedMDP`. -/
@[simp, grind =]
lemma liftedMDP_transition (os : Option (Fin M.horizon × S)) (a : A) :
    M.liftedMDP.transition os a = M.liftedTransition os a := by rfl

/-- Reward of `liftedMDP`. -/
@[simp, grind =]
lemma liftedMDP_reward (os : Option (Fin M.horizon × S)) (a : A) :
    M.liftedMDP.reward os a = M.liftedReward os a := by rfl

end LiftedDefs

section LiftedPolicyDefs

variable {S : Type*} {A : Type*}

/-- Lift an episodic policy `π : ℕ → S → PMF A` to a stationary policy on
`Option (Fin H × S)` using fallback distribution `d : PMF A` at `none`. -/
def liftedPolicy (H : ℕ) (d : PMF A) (π : ℕ → S → PMF A) :
    ℕ → Option (Fin H × S) → PMF A :=
  fun _ os ↦ os.elim d fun p ↦ π p.1.1 p.2

/-- Definitional formula for `liftedPolicy`. -/
lemma liftedPolicy_def (H : ℕ) (d : PMF A) (π : ℕ → S → PMF A) (t : ℕ)
    (os : Option (Fin H × S)) :
    liftedPolicy H d π t os = os.elim d fun p ↦ π p.1.1 p.2 := by rfl

/-- `liftedPolicy` at the cemetery state `none` returns the fallback distribution `d`. -/
@[simp, grind =]
lemma liftedPolicy_none (H : ℕ) (d : PMF A) (π : ℕ → S → PMF A) (t : ℕ) :
    liftedPolicy H d π t none = d := by rfl

/-- `liftedPolicy` at a live state `some (h, s)` returns `π h.1 s`. -/
@[simp, grind =]
lemma liftedPolicy_some (H : ℕ) (d : PMF A) (π : ℕ → S → PMF A) (t : ℕ)
    (h : Fin H) (s : S) :
    liftedPolicy H d π t (some (h, s)) = π h.1 s := by rfl

end LiftedPolicyDefs

section LiftedEquivalence

variable {S : Type*} {A : Type*} [Fintype S] [Fintype A] (M : EpisodicMDP S A)

private lemma sum_map_toReal_mul {α β : Type*} [Fintype α] [Fintype β]
    (μ : PMF α) (f : α → β) (g : β → ℝ) :
    ∑ b : β, (μ.map f b).toReal * g b = ∑ a : α, (μ a).toReal * g (f a) := by
  classical
  have hmap (b : β) :
      (μ.map f b).toReal = ∑ a : α, if b = f a then (μ a).toReal else 0 := by
    rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum (fun a _ ↦ by
      split_ifs
      · exact PMF.apply_ne_top _ _
      · exact ENNReal.zero_ne_top)]
    exact Finset.sum_congr rfl fun a _ ↦ by split_ifs <;> simp
  calc
    ∑ b : β, (μ.map f b).toReal * g b
      = ∑ b : β, ∑ a : α, (if b = f a then (μ a).toReal else 0) * g b :=
          Finset.sum_congr rfl fun b _ ↦ by rw [hmap b, Finset.sum_mul]
    _ = ∑ a : α, ∑ b : β, (if b = f a then (μ a).toReal else 0) * g b := Finset.sum_comm
    _ = ∑ a : α, (μ a).toReal * g (f a) :=
          Finset.sum_congr rfl fun a _ ↦ by simp [ite_mul, zero_mul]

private lemma liftedMDP_randPolicyValueRem_none
    (π' : ℕ → Option (Fin M.horizon × S) → PMF A) (k : ℕ) :
    M.liftedMDP.randPolicyValueRem π' k none = 0 := by
  classical
  induction k with
  | zero => rw [FiniteHorizonMDP.randPolicyValueRem_zero]
  | succ k ih =>
      rw [FiniteHorizonMDP.randPolicyValueRem_succ]
      simp [PMF.pure_apply, apply_ite ENNReal.toReal, ih]

/-- Value starting from the absorbing sink `none` in `M.liftedMDP` always vanishes. -/
@[simp, grind =]
lemma liftedMDP_randPolicyValue_none
    (π' : ℕ → Option (Fin M.horizon × S) → PMF A) (t : ℕ) :
    M.liftedMDP.randPolicyValue π' t none = 0 := by
  rw [FiniteHorizonMDP.randPolicyValue_def]; exact M.liftedMDP_randPolicyValueRem_none π' _

private lemma liftedMDP_randPolicyValueRem_some (d : PMF A) (π : ℕ → S → PMF A) :
    ∀ (k : ℕ) (h : Fin M.horizon) (s : S), M.horizon - h.1 ≤ k →
      M.liftedMDP.randPolicyValueRem (liftedPolicy M.horizon d π) k (some (h, s)) =
        M.randPolicyValue π h.1 s := by
  intro k; induction k with
  | zero => intro h _ hk; exfalso; have := h.isLt; omega
  | succ k ih =>
      intro h s hk
      rw [FiniteHorizonMDP.randPolicyValueRem_succ, M.randPolicyValue_step π h.isLt s]
      simp only [liftedMDP_horizon, liftedPolicy_some, liftedMDP_reward, liftedReward_some,
        liftedMDP_transition]
      refine Finset.sum_congr rfl fun a _ ↦ congrArg _ (congrArg _ ?_)
      by_cases hlt : h.1 + 1 < M.horizon
      · rw [M.liftedTransition_some_lt hlt s a, sum_map_toReal_mul]
        exact Finset.sum_congr rfl fun s' _ ↦
          congrArg _ (ih ⟨h.1 + 1, hlt⟩ s' (by simp; omega))
      · rw [M.liftedTransition_some_last hlt s a]
        classical
        simp [PMF.pure_apply, apply_ite ENNReal.toReal,
          M.liftedMDP_randPolicyValueRem_none (liftedPolicy M.horizon d π) k,
          M.randPolicyValue_of_ge π (Nat.le_of_not_lt hlt)]

/-- **Stage-independent lifting equivalence**: for every `t ≤ h.1 + 1`, the finite-horizon
value of `liftedPolicy M.horizon d π` on `M.liftedMDP` at `some (h, s)` equals
`M.randPolicyValue π h.1 s`. -/
theorem liftedMDP_randPolicyValue_some (d : PMF A) (π : ℕ → S → PMF A)
    (h : Fin M.horizon) (s : S) {t : ℕ} (ht : t ≤ h.1 + 1) :
    M.liftedMDP.randPolicyValue (liftedPolicy M.horizon d π) t (some (h, s)) =
      M.randPolicyValue π h.1 s := by
  rw [FiniteHorizonMDP.randPolicyValue_def, liftedMDP_horizon]
  exact M.liftedMDP_randPolicyValueRem_some d π (M.horizon + 1 - t) h s (by omega)

/-- Stage-aligned specialization (`t = h.1 + 1`) of `liftedMDP_randPolicyValue_some`. -/
theorem liftedMDP_randPolicyValue_some_stage (d : PMF A) (π : ℕ → S → PMF A)
    (h : Fin M.horizon) (s : S) :
    M.liftedMDP.randPolicyValue (liftedPolicy M.horizon d π) (h.1 + 1) (some (h, s)) =
      M.randPolicyValue π h.1 s :=
  M.liftedMDP_randPolicyValue_some d π h s le_rfl

end LiftedEquivalence

end LevelDisjointLifting

section SimulationLemma

variable {S : Type*} {A : Type*} [Fintype S] [Fintype A]

/-- **Backward value-difference telescoping identity**: for two episodic MDPs `M₁, M₂` with
equal horizons and `h < M₁.horizon`, `V₁ - V₂` at stage `h` decomposes into one-step reward and
transition discrepancies against `V₂` plus the continuation value difference. -/
theorem randPolicyValue_sub_step (M₁ M₂ : EpisodicMDP S A) (hh : M₁.horizon = M₂.horizon)
    (π : ℕ → S → PMF A) {h : ℕ} (hlt : h < M₁.horizon) (s : S) :
    M₁.randPolicyValue π h s - M₂.randPolicyValue π h s =
      ∑ a : A, (π h s a).toReal *
        ((M₁.reward h s a - M₂.reward h s a) +
          ∑ s' : S, ((M₁.transition h s a s').toReal - (M₂.transition h s a s').toReal) *
            M₂.randPolicyValue π (h + 1) s' +
          ∑ s' : S, (M₁.transition h s a s').toReal *
            (M₁.randPolicyValue π (h + 1) s' - M₂.randPolicyValue π (h + 1) s')) := by
  have hlt2 : h < M₂.horizon := hh ▸ hlt
  rw [M₁.randPolicyValue_step π hlt s, M₂.randPolicyValue_step π hlt2 s, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← mul_sub]; congr 1
  have hsplit :
      (∑ s' : S, (M₁.transition h s a s').toReal * M₁.randPolicyValue π (h + 1) s') -
        (∑ s' : S, (M₂.transition h s a s').toReal * M₂.randPolicyValue π (h + 1) s') =
        ∑ s' : S, ((M₁.transition h s a s').toReal - (M₂.transition h s a s').toReal) *
          M₂.randPolicyValue π (h + 1) s' +
        ∑ s' : S, (M₁.transition h s a s').toReal *
          (M₁.randPolicyValue π (h + 1) s' - M₂.randPolicyValue π (h + 1) s') := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun s' _ ↦ by ring
  linarith

/-- **Simulation lemma (exact trajectory expectation identity)**: for two episodic MDPs `M₁, M₂`
with `M₁.horizon = M₂.horizon`, `M₁.randPolicyValue π h s - M₂.randPolicyValue π h s` equals the
`M₁`-trajectory expectation of the sum of per-stage reward and transition value differences. -/
theorem randPolicyValue_sub_eq_sum_trajPMF (M₁ M₂ : EpisodicMDP S A)
    (hh : M₁.horizon = M₂.horizon) (π : ℕ → S → PMF A) (h : ℕ) (s : S) :
    M₁.randPolicyValue π h s - M₂.randPolicyValue π h s =
      ∑ ω : Fin (M₁.horizon - h) → S × A,
        (M₁.trajPMF π h (M₁.horizon - h) s ω).toReal *
          ∑ i : Fin (M₁.horizon - h),
            ((M₁.reward (h + i.1) (ω i).1 (ω i).2 -
              M₂.reward (h + i.1) (ω i).1 (ω i).2) +
              ∑ s' : S,
                ((M₁.transition (h + i.1) (ω i).1 (ω i).2 s').toReal -
                 (M₂.transition (h + i.1) (ω i).1 (ω i).2 s').toReal) *
                  M₂.randPolicyValue π (h + i.1 + 1) s') := by
  let Mdiff : EpisodicMDP S A :=
    { horizon := M₁.horizon
      transition := M₁.transition
      reward := fun t x a ↦ (M₁.reward t x a - M₂.reward t x a) +
        ∑ s' : S, ((M₁.transition t x a s').toReal - (M₂.transition t x a s').toReal) *
          M₂.randPolicyValue π (t + 1) s' }
  have htraj : ∀ k t x, Mdiff.trajPMF π t k x = M₁.trajPMF π t k x := by
    intro k; induction k with
    | zero => intro t x; rw [Mdiff.trajPMF_zero, M₁.trajPMF_zero]
    | succ k ih =>
        intro t x; rw [Mdiff.trajPMF_succ, M₁.trajPMF_succ]
        congr 1; funext a; congr 1; funext s'; rw [ih (t + 1) s']
  have hval : ∀ k t x, k = M₁.horizon - t →
      M₁.randPolicyValue π t x - M₂.randPolicyValue π t x = Mdiff.randPolicyValue π t x := by
    intro k; induction k with
    | zero =>
        intro t x hk; have hge1 : M₁.horizon ≤ t := Nat.le_of_sub_eq_zero hk.symm
        rw [M₁.randPolicyValue_of_ge π hge1 x, M₂.randPolicyValue_of_ge π (hh ▸ hge1) x,
          Mdiff.randPolicyValue_of_ge π hge1 x, sub_zero]
    | succ k ih =>
        intro t x hk; have hlt : t < M₁.horizon := by omega
        rw [randPolicyValue_sub_step M₁ M₂ hh π hlt x, Mdiff.randPolicyValue_step π hlt x]
        refine Finset.sum_congr rfl fun a _ ↦ congrArg _ ?_
        have hih : ∀ s' : S, M₁.randPolicyValue π (t + 1) s' -
            M₂.randPolicyValue π (t + 1) s' = Mdiff.randPolicyValue π (t + 1) s' :=
          fun s' ↦ ih (t + 1) s' (by omega)
        exact congrArg₂ (· + ·) rfl
          (Finset.sum_congr rfl fun s' _ ↦ by rw [hih s'])
  rw [hval (M₁.horizon - h) h s rfl, Mdiff.randPolicyValue_eq_sum_trajPMF π h s]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [htraj]

private lemma sum_fin_rev_cast (K : ℕ) :
    ∑ i : Fin K, ((K - 1 - i.1 : ℕ) : ℝ) = (K : ℝ) * ((K - 1 : ℕ) : ℝ) / 2 := by
  induction K with
  | zero => simp
  | succ K ih =>
      rw [Fin.sum_univ_succ]
      have htail : ∑ i : Fin K, ((K + 1 - 1 - (i.succ).1 : ℕ) : ℝ) =
          ∑ i : Fin K, ((K - 1 - i.1 : ℕ) : ℝ) :=
        Finset.sum_congr rfl fun i _ ↦ by simp only [Fin.val_succ]; congr 1; omega
      rw [htail, ih]
      simp only [Fin.val_zero, Nat.add_sub_cancel, tsub_zero]
      cases K with
      | zero => norm_num
      | succ m => simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]; ring

private lemma abs_randPolicyValue_sub_le_aux (M₁ M₂ : EpisodicMDP S A)
    (hh : M₁.horizon = M₂.horizon) {εR εP B : ℝ}
    (hεR0 : 0 ≤ εR) (hεP0 : 0 ≤ εP) (hB0 : 0 ≤ B)
    (hεR : ∀ t < M₁.horizon, ∀ x a, |M₁.reward t x a - M₂.reward t x a| ≤ εR)
    (π : ℕ → S → PMF A) (h : ℕ) (s : S)
    (hV : ∀ i : Fin (M₁.horizon - h), ∀ x a,
      |∑ s' : S, ((M₁.transition (h + i.1) x a s').toReal -
          (M₂.transition (h + i.1) x a s').toReal) * M₂.randPolicyValue π (h + i.1 + 1) s'| ≤
        B * ((M₁.horizon - h - 1 - i.1 : ℕ) : ℝ) * εP) :
    |M₁.randPolicyValue π h s - M₂.randPolicyValue π h s| ≤
      ((M₁.horizon - h : ℕ) : ℝ) * εR +
        B * (((M₁.horizon - h : ℕ) : ℝ) * ((M₁.horizon - h - 1 : ℕ) : ℝ) / 2) * εP := by
  set K := M₁.horizon - h
  let g : Fin K → (Fin K → S × A) → ℝ := fun i ω ↦
    (M₁.reward (h + i.1) (ω i).1 (ω i).2 - M₂.reward (h + i.1) (ω i).1 (ω i).2) +
      ∑ s' : S, ((M₁.transition (h + i.1) (ω i).1 (ω i).2 s').toReal -
        (M₂.transition (h + i.1) (ω i).1 (ω i).2 s').toReal) *
          M₂.randPolicyValue π (h + i.1 + 1) s'
  have hterm : ∀ ω : Fin K → S × A,
      |∑ i : Fin K, g i ω| ≤
        (K : ℝ) * εR + B * ((K : ℝ) * ((K - 1 : ℕ) : ℝ) / 2) * εP := fun ω ↦ by
    have hi_bound : ∀ i : Fin K,
        |g i ω| ≤ εR + B * ((K - 1 - i.1 : ℕ) : ℝ) * εP := fun i ↦
      (abs_add_le _ _).trans (add_le_add (hεR (h + i.1) (by omega) _ _) (hV i _ _))
    calc
      |∑ i : Fin K, g i ω| ≤ ∑ i : Fin K, |g i ω| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin K, (εR + B * ((K - 1 - i.1 : ℕ) : ℝ) * εP) :=
          Finset.sum_le_sum fun i _ ↦ hi_bound i
      _ = (K : ℝ) * εR + B * ((K : ℝ) * ((K - 1 : ℕ) : ℝ) / 2) * εP := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
          congr 1; simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, sum_fin_rev_cast K]
  have hnonneg : 0 ≤ (K : ℝ) * εR + B * ((K : ℝ) * ((K - 1 : ℕ) : ℝ) / 2) * εP :=
    add_nonneg (mul_nonneg (Nat.cast_nonneg _) hεR0)
      (mul_nonneg (mul_nonneg hB0 (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        (by norm_num))) hεP0)
  rw [randPolicyValue_sub_eq_sum_trajPMF M₁ M₂ hh π h s]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simp_rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
  exact PMF.sum_toReal_mul_le (M₁.trajPMF π h K s) Finset.univ hnonneg fun ω _ ↦ hterm ω

/-- **Simulation lemma (uniform `ℓ₁`-transition and reward perturbation bound)**: for two
horizons-matched episodic MDPs `M₁, M₂` with reward difference `≤ εR`, transition `ℓ₁` distance
`≤ εP`, and `|M₂.reward| ≤ R`,
`|V₁ - V₂| ≤ (H - h) * εR + R * ((H - h) * (H - h - 1) / 2) * εP`. -/
theorem abs_randPolicyValue_sub_le (M₁ M₂ : EpisodicMDP S A) (hh : M₁.horizon = M₂.horizon)
    {εR εP R : ℝ}
    (hεR : ∀ t < M₁.horizon, ∀ x a, |M₁.reward t x a - M₂.reward t x a| ≤ εR)
    (hεP : ∀ t < M₁.horizon, ∀ x a,
      ∑ s' : S, |(M₁.transition t x a s').toReal - (M₂.transition t x a s').toReal| ≤ εP)
    (hR : ∀ t < M₂.horizon, ∀ x a, |M₂.reward t x a| ≤ R)
    (π : ℕ → S → PMF A) (h : ℕ) (s : S) :
    |M₁.randPolicyValue π h s - M₂.randPolicyValue π h s| ≤
      ((M₁.horizon - h : ℕ) : ℝ) * εR +
        R * (((M₁.horizon - h : ℕ) : ℝ) * ((M₁.horizon - h - 1 : ℕ) : ℝ) / 2) * εP := by
  by_cases hlt : h < M₁.horizon
  · obtain ⟨a₀, _⟩ := PMF.support_nonempty (π h s)
    have hεR0 : 0 ≤ εR := (abs_nonneg _).trans (hεR h hlt s a₀)
    have hεP0 : 0 ≤ εP := (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _).trans (hεP h hlt s a₀)
    have hR0 : 0 ≤ R := (abs_nonneg _).trans (hR h (hh ▸ hlt) s a₀)
    refine abs_randPolicyValue_sub_le_aux M₁ M₂ hh hεR0 hεP0 hR0 hεR π h s fun i x a ↦ ?_
    have hit : h + i.1 < M₁.horizon := by omega
    have hV : ∀ s' : S, |M₂.randPolicyValue π (h + i.1 + 1) s'| ≤
        R * ((M₁.horizon - h - 1 - i.1 : ℕ) : ℝ) := fun s' ↦ by
      simpa [show M₂.horizon - (h + i.1 + 1) = M₁.horizon - h - 1 - i.1 by omega] using
        M₂.abs_randPolicyValue_le hR π (h + i.1 + 1) s'
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    simp_rw [abs_mul]
    calc
      ∑ s' : S, |(M₁.transition (h + i.1) x a s').toReal -
          (M₂.transition (h + i.1) x a s').toReal| * |M₂.randPolicyValue π (h + i.1 + 1) s'|
        ≤ ∑ s' : S, |(M₁.transition (h + i.1) x a s').toReal -
            (M₂.transition (h + i.1) x a s').toReal| *
              (R * ((M₁.horizon - h - 1 - i.1 : ℕ) : ℝ)) :=
            Finset.sum_le_sum fun s' _ ↦ mul_le_mul_of_nonneg_left (hV s') (abs_nonneg _)
      _ = R * ((M₁.horizon - h - 1 - i.1 : ℕ) : ℝ) * ∑ s' : S,
            |(M₁.transition (h + i.1) x a s').toReal -
              (M₂.transition (h + i.1) x a s').toReal| := by rw [← Finset.sum_mul, mul_comm]
      _ ≤ R * ((M₁.horizon - h - 1 - i.1 : ℕ) : ℝ) * εP :=
            mul_le_mul_of_nonneg_left (hεP (h + i.1) hit x a)
              (mul_nonneg hR0 (Nat.cast_nonneg _))
  · have hge1 : M₁.horizon ≤ h := Nat.le_of_not_lt hlt
    rw [M₁.randPolicyValue_of_ge π hge1 s, M₂.randPolicyValue_of_ge π (hh ▸ hge1) s,
      Nat.sub_eq_zero_of_le hge1]; simp

/-- **Sharp `[0, 1]`-reward Simulation Lemma**: when `M₂.reward` lies in `[0, 1]`, centering
at `(M₁.horizon - h - 1 - i) / 2` yields the sharper `1/4`-factor bound
`|V₁ - V₂| ≤ (H - h) * εR + ((H - h) * (H - h - 1) / 4) * εP`. -/
theorem abs_randPolicyValue_sub_le_of_nonneg_le_one (M₁ M₂ : EpisodicMDP S A)
    (hh : M₁.horizon = M₂.horizon) {εR εP : ℝ}
    (hεR : ∀ t < M₁.horizon, ∀ x a, |M₁.reward t x a - M₂.reward t x a| ≤ εR)
    (hεP : ∀ t < M₁.horizon, ∀ x a,
      ∑ s' : S, |(M₁.transition t x a s').toReal - (M₂.transition t x a s').toReal| ≤ εP)
    (h0 : ∀ t < M₂.horizon, ∀ x a, 0 ≤ M₂.reward t x a)
    (h1 : ∀ t < M₂.horizon, ∀ x a, M₂.reward t x a ≤ 1)
    (π : ℕ → S → PMF A) (h : ℕ) (s : S) :
    |M₁.randPolicyValue π h s - M₂.randPolicyValue π h s| ≤
      ((M₁.horizon - h : ℕ) : ℝ) * εR +
        (((M₁.horizon - h : ℕ) : ℝ) * ((M₁.horizon - h - 1 : ℕ) : ℝ) / 4) * εP := by
  by_cases hlt : h < M₁.horizon
  · obtain ⟨a₀, _⟩ := PMF.support_nonempty (π h s)
    have hεR0 : 0 ≤ εR := (abs_nonneg _).trans (hεR h hlt s a₀)
    have hεP0 : 0 ≤ εP := (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _).trans (hεP h hlt s a₀)
    have haux := abs_randPolicyValue_sub_le_aux M₁ M₂ hh hεR0 hεP0 (B := (1 / 2 : ℝ))
      (by norm_num) hεR π h s fun i x a ↦ by
        have hit : h + i.1 < M₁.horizon := by omega
        set m : ℝ := ((M₁.horizon - h - 1 - i.1 : ℕ) : ℝ)
        have hzero : ∑ s' : S, ((M₁.transition (h + i.1) x a s').toReal -
            (M₂.transition (h + i.1) x a s').toReal) * (m / 2) = 0 := by
          rw [← Finset.sum_mul, Finset.sum_sub_distrib, PMF.sum_toReal_eq_one,
            PMF.sum_toReal_eq_one, sub_self, zero_mul]
        have hshift :
            ∑ s' : S, ((M₁.transition (h + i.1) x a s').toReal -
                (M₂.transition (h + i.1) x a s').toReal) * M₂.randPolicyValue π (h + i.1 + 1) s' =
              ∑ s' : S, ((M₁.transition (h + i.1) x a s').toReal -
                (M₂.transition (h + i.1) x a s').toReal) *
                  (M₂.randPolicyValue π (h + i.1 + 1) s' - m / 2) := by
          rw [← sub_zero (∑ s' : S, _), ← hzero, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun s' _ ↦ by ring
        have hV_abs : ∀ s' : S, |M₂.randPolicyValue π (h + i.1 + 1) s' - m / 2| ≤ m / 2 :=
          fun s' ↦ by
            have hlo := M₂.randPolicyValue_nonneg h0 π (h + i.1 + 1) s'
            have hhi : M₂.randPolicyValue π (h + i.1 + 1) s' ≤ m := by
              simpa [show M₂.horizon - (h + i.1 + 1) = M₁.horizon - h - 1 - i.1 by omega] using
                M₂.randPolicyValue_le h1 π (h + i.1 + 1) s'
            exact abs_le.mpr ⟨by linarith, by linarith⟩
        rw [hshift]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        simp_rw [abs_mul]
        calc
          ∑ s' : S, |(M₁.transition (h + i.1) x a s').toReal -
              (M₂.transition (h + i.1) x a s').toReal| *
                |M₂.randPolicyValue π (h + i.1 + 1) s' - m / 2|
            ≤ ∑ s' : S, |(M₁.transition (h + i.1) x a s').toReal -
                (M₂.transition (h + i.1) x a s').toReal| * (m / 2) :=
                Finset.sum_le_sum fun s' _ ↦ mul_le_mul_of_nonneg_left (hV_abs s') (abs_nonneg _)
          _ = (m / 2) * ∑ s' : S, |(M₁.transition (h + i.1) x a s').toReal -
                (M₂.transition (h + i.1) x a s').toReal| := by rw [← Finset.sum_mul, mul_comm]
          _ ≤ (1 / 2) * m * εP := by
                have hm0 : 0 ≤ m / 2 := div_nonneg (Nat.cast_nonneg _) (by norm_num)
                rw [show (1 / 2 : ℝ) * m * εP = m / 2 * εP by ring]
                exact mul_le_mul_of_nonneg_left (hεP (h + i.1) hit x a) hm0
    linarith
  · have hge1 : M₁.horizon ≤ h := Nat.le_of_not_lt hlt
    rw [M₁.randPolicyValue_of_ge π hge1 s, M₂.randPolicyValue_of_ge π (hh ▸ hge1) s,
      Nat.sub_eq_zero_of_le hge1]; simp

end SimulationLemma

end EpisodicMDP

section Witnesses

/-- Non-degenerate 2-step `Fin 2 × Fin 2` witness demonstrating stage nonstationarity, strict
suboptimality of the stationary uniform policy versus `optDetPolicy`, and exact sharpness of
`EpisodicMDP.abs_randPolicyValue_sub_le` at `εR = 1 / 2`, `R = 1`, `εP = 2`. -/
theorem exists_nontrivial_episodicMDP_witness :
    ∃ (M₁ M₂ : EpisodicMDP (Fin 2) (Fin 2)) (πUnif π₀ : ℕ → Fin 2 → PMF (Fin 2)),
      M₁.horizon = 2 ∧ M₂.horizon = 2 ∧
      M₁.reward 0 1 1 ≠ M₁.reward 1 1 1 ∧
      M₁.transition 0 0 0 ≠ M₁.transition 1 0 0 ∧
      M₁.randPolicyValue πUnif 0 0 < M₁.optValue 0 0 ∧
      M₁.randPolicyValue (fun t x ↦ PMF.pure (M₁.optDetPolicy t x)) 0 0 = M₁.optValue 0 0 ∧
      (∀ t < M₁.horizon, ∀ x a, |M₁.reward t x a - M₂.reward t x a| ≤ (1 / 2 : ℝ)) ∧
      (∀ t < M₁.horizon, ∀ x a,
        ∑ s' : Fin 2, |(M₁.transition t x a s').toReal - (M₂.transition t x a s').toReal| ≤
          (2 : ℝ)) ∧
      (∀ t < M₂.horizon, ∀ x a, |M₂.reward t x a| ≤ (1 : ℝ)) ∧
      0 < |M₁.randPolicyValue π₀ 0 0 - M₂.randPolicyValue π₀ 0 0| ∧
      |M₁.randPolicyValue π₀ 0 0 - M₂.randPolicyValue π₀ 0 0| =
        ((M₁.horizon - 0 : ℕ) : ℝ) * (1 / 2) +
          1 * (((M₁.horizon - 0 : ℕ) : ℝ) * ((M₁.horizon - 0 - 1 : ℕ) : ℝ) / 2) * 2 := by
  let M₁ : EpisodicMDP (Fin 2) (Fin 2) :=
    { horizon := 2
      transition := fun h _ _ ↦ if h = 0 then PMF.pure 1 else PMF.pure 0
      reward := fun h s a ↦
        if h = 0 then (if a = 0 then 1 else 0)
        else (if s = 1 then (if a = 1 then (3 / 2 : ℝ) else 1) else (-1 / 2 : ℝ)) }
  let M₂ : EpisodicMDP (Fin 2) (Fin 2) :=
    { horizon := 2
      transition := fun _ _ _ ↦ PMF.pure 0
      reward := fun h s a ↦
        if h = 0 then (if a = 0 then (1 / 2 : ℝ) else (-1 / 2 : ℝ))
        else (if s = 1 then (if a = 1 then 1 else (1 / 2 : ℝ)) else (-1 : ℝ)) }
  let uDist : PMF (Fin 2) := PMF.ofFintype (fun _ : Fin 2 ↦ (2⁻¹ : ℝ≥0∞))
    (by rw [Fin.sum_univ_two, ENNReal.inv_two_add_inv_two])
  let πUnif : ℕ → Fin 2 → PMF (Fin 2) := fun _ _ ↦ uDist
  let π₀ : ℕ → Fin 2 → PMF (Fin 2) := fun h _ ↦ PMF.pure (if h = 0 then 0 else 1)
  have hu : ∀ a : Fin 2, (uDist a).toReal = 1 / 2 := fun a ↦ by
    simp [uDist, PMF.ofFintype_apply, ENNReal.toReal_inv]
  have hopt11 : M₁.optValue 1 1 = 3 / 2 := by
    rw [EpisodicMDP.optValue_def, show M₁.horizon - 1 = 1 from rfl, EpisodicMDP.optValueRem_succ]
    simp only [EpisodicMDP.optValueRem_zero, mul_zero, Finset.sum_const_zero, add_zero]
    refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun a _ ↦ by
      fin_cases a <;> dsimp [M₁] <;> norm_num) ?_
    have hle := Finset.le_sup' (fun a : Fin 2 ↦ M₁.reward 1 1 a) (Finset.mem_univ (1 : Fin 2))
    simp only [M₁] at hle; norm_num at hle; exact hle
  have hopt00 : M₁.optValue 0 0 = 5 / 2 := by
    rw [EpisodicMDP.optValue_def, show M₁.horizon - 0 = 2 from rfl, EpisodicMDP.optValueRem_succ]
    have hrem1 : ∀ s' : Fin 2, M₁.optValueRem 1 1 s' = M₁.optValue 1 s' := fun s' ↦ by
      rw [EpisodicMDP.optValue_def]; rfl
    have hsum : ∀ a : Fin 2, ∑ s' : Fin 2,
        (M₁.transition 0 0 a s').toReal * M₁.optValueRem 1 1 s' = 3 / 2 := fun a ↦ by
      rw [Fin.sum_univ_two, hrem1 0, hrem1 1]
      simp [M₁, hopt11]
    simp_rw [hsum]
    refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun a _ ↦ by
      fin_cases a <;> dsimp [M₁] <;> norm_num) ?_
    have hle := Finset.le_sup'
      (fun a : Fin 2 ↦ M₁.reward 0 0 a + (3 / 2 : ℝ)) (Finset.mem_univ (0 : Fin 2))
    simp only [M₁] at hle; norm_num at hle; exact hle
  have hunif : M₁.randPolicyValue πUnif 0 0 = 7 / 4 := by
    rw [EpisodicMDP.randPolicyValue_def, show M₁.horizon - 0 = 2 from rfl,
      EpisodicMDP.randPolicyValueRem_succ]
    simp only [EpisodicMDP.randPolicyValueRem_succ, EpisodicMDP.randPolicyValueRem_zero,
      mul_zero, Finset.sum_const_zero, add_zero, Fin.sum_univ_two, πUnif, hu]
    dsimp [M₁]; simp; norm_num
  have hV1 : M₁.randPolicyValue π₀ 0 0 = 5 / 2 := by
    rw [EpisodicMDP.randPolicyValue_def, show M₁.horizon - 0 = 2 from rfl,
      EpisodicMDP.randPolicyValueRem_succ]
    simp only [EpisodicMDP.randPolicyValueRem_succ, EpisodicMDP.randPolicyValueRem_zero,
      mul_zero, Finset.sum_const_zero, add_zero, Fin.sum_univ_two, π₀]
    dsimp [M₁]; simp; norm_num
  have hV2 : M₂.randPolicyValue π₀ 0 0 = -1 / 2 := by
    rw [EpisodicMDP.randPolicyValue_def, show M₂.horizon - 0 = 2 from rfl,
      EpisodicMDP.randPolicyValueRem_succ]
    simp only [EpisodicMDP.randPolicyValueRem_succ, EpisodicMDP.randPolicyValueRem_zero,
      mul_zero, Finset.sum_const_zero, add_zero, Fin.sum_univ_two, π₀]
    dsimp [M₂]; simp; norm_num
  refine ⟨M₁, M₂, πUnif, π₀, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [M₁]; norm_num
  · intro h; have h0 := congrArg (fun μ : PMF (Fin 2) ↦ μ 0) h; simp [M₁] at h0
  · linarith
  · exact M₁.randPolicyValue_optDetPolicy_eq_optValue 0 0
  · intro t _ x a; dsimp [M₁, M₂]; split_ifs <;> norm_num
  · intro t _ x a; rw [Fin.sum_univ_two]; dsimp [M₁, M₂]
    split_ifs <;> simp <;> norm_num
  · intro t _ x a; dsimp [M₂]; split_ifs <;> norm_num
  · rw [hV1, hV2]; norm_num
  · rw [hV1, hV2]; norm_num [M₁]

end Witnesses

end ProbabilityTheory
