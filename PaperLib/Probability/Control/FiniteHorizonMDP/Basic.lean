module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.Tactic.Linarith
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Finite-Horizon Markov Decision Processes: Value Evaluation, Trajectories, and Dynamic Programming

Operator-theoretic and trajectory-level foundations for finite-horizon discrete Markov decision
processes on finite state and action spaces, built directly on canonical `Mathlib` probability mass
functions (`PMF`):

- **Finite-horizon MDP structure** (`PaperLib.ProbabilityTheory.FiniteHorizonMDP`):
  transition kernel `transition : S → A → PMF S`, reward `reward : S → A → ℝ`, and finite
  horizon `horizon : ℕ`.
- **Policy evaluation & path laws**: deterministic (`detPolicyValue`) and randomized
  (`randPolicyValue`) nonstationary Markov policy values via backward recursion, trajectory laws
  (`trajPMF`, `episodeTrajPMF`) over `Fin k → S × A`, and exact equivalence between backward
  value recursion and expected total reward under `trajPMF`.
- **Constrained Bellman optimality**: action-availability-constrained optimal values (`optValue`),
  backward dynamic programming, attainment by a deterministic greedy Markov policy
  (`greedyDetPolicy`), domination over all randomized admissible policies, and monotonicity under
  enlarging available action sets.
- **Masked MDPs with cemetery absorption**: canonical `Option S` cemetery augmentation
  (`maskedMDP`), boundedness under `[0, 1]` rewards, policy lifting (`liftPolicy`,
  `liftDetPolicy`), and upper domination by constrained `optValue`.

## Main declarations

- `PaperLib.ProbabilityTheory.FiniteHorizonMDP`,
  `PaperLib.ProbabilityTheory.FiniteHorizonMDP.detPolicyValue`,
  `PaperLib.ProbabilityTheory.FiniteHorizonMDP.detPolicyValueLaw`,
  `PaperLib.ProbabilityTheory.FiniteHorizonMDP.randPolicyValue`,
  `PaperLib.ProbabilityTheory.FiniteHorizonMDP.randPolicyValueLaw`.
- `PaperLib.ProbabilityTheory.FiniteHorizonMDP.trajPMF`,
  `PaperLib.ProbabilityTheory.FiniteHorizonMDP.episodeTrajPMF`,
  `PaperLib.ProbabilityTheory.FiniteHorizonMDP.randPolicyValue_eq_sum_trajPMF`.
- `PaperLib.ProbabilityTheory.FiniteHorizonMDP.IsAdmissible`,
  `PaperLib.ProbabilityTheory.FiniteHorizonMDP.optValue`,
  `PaperLib.ProbabilityTheory.FiniteHorizonMDP.optValueLaw`,
  `PaperLib.ProbabilityTheory.FiniteHorizonMDP.greedyDetPolicy`,
  `PaperLib.ProbabilityTheory.FiniteHorizonMDP.randPolicyValue_le_optValue`,
  `PaperLib.ProbabilityTheory.FiniteHorizonMDP.detPolicyValue_greedyDetPolicy`,
  `PaperLib.ProbabilityTheory.FiniteHorizonMDP.optValue_mono_avail`.
- `PaperLib.ProbabilityTheory.FiniteHorizonMDP.maskedMDP`,
  `PaperLib.ProbabilityTheory.FiniteHorizonMDP.somePair`,
  `PaperLib.ProbabilityTheory.FiniteHorizonMDP.liftPolicy`,
  `PaperLib.ProbabilityTheory.FiniteHorizonMDP.liftDetPolicy`,
  `PaperLib.ProbabilityTheory.FiniteHorizonMDP.randPolicyValue_maskedMDP_le_optValue`.

## References

- R. Bellman, *A Markovian Decision Process*, Indiana Univ. Math. J. 6 (1957), no. 4, 679–684,
  doi:10.1512/iumj.1957.6.56038.
- L. S. Shapley, *Stochastic Games*, Proc. Natl. Acad. Sci. USA 39 (1953), no. 10, 1095–1100,
  doi:10.1073/pnas.39.10.1953.
- M. L. Puterman, *Markov Decision Processes: Discrete Stochastic Dynamic Programming*, Wiley
  (1994), doi:10.1002/9780470316887.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal

namespace PaperLib.ProbabilityTheory

/-- A finite-horizon Markov decision process with state space `S`, action space `A`,
transition kernel `transition : S → A → PMF S`, reward function `reward : S → A → ℝ`,
and finite horizon `horizon : ℕ`. -/
@[ext]
structure FiniteHorizonMDP (S A : Type*) where
  /-- One-step state transition probability mass function. -/
  transition : S → A → PMF S
  /-- One-step deterministic expected reward. -/
  reward : S → A → ℝ
  /-- Number of decision steps per episode (`1, …, horizon`). -/
  horizon : ℕ

namespace FiniteHorizonMDP

section PolicyEvaluation

variable {S A : Type*} [Fintype S] (M : FiniteHorizonMDP S A)

/-- Remaining-steps deterministic Markov policy value starting from step
`M.horizon - k` (when `k < M.horizon`) with `k + 1` steps remaining. -/
def detPolicyValueRem (π : ℕ → S → A) : ℕ → S → ℝ
  | 0, _ => 0
  | k + 1, s =>
      let h := M.horizon - k
      M.reward s (π h s) +
        ∑ s' : S, (M.transition s (π h s) s').toReal * detPolicyValueRem π k s'

/-- Definitional recursion for `detPolicyValueRem`. -/
lemma detPolicyValueRem_def (π : ℕ → S → A) (k : ℕ) (s : S) :
    M.detPolicyValueRem π k s = match k with
      | 0 => 0
      | m + 1 => M.reward s (π (M.horizon - m) s) +
          ∑ s' : S, (M.transition s (π (M.horizon - m) s) s').toReal *
            M.detPolicyValueRem π m s' := by
  cases k <;> rfl

/-- Zero remaining steps yield zero value. -/
@[simp, grind =]
lemma detPolicyValueRem_zero (π : ℕ → S → A) (s : S) :
    M.detPolicyValueRem π 0 s = 0 := by rfl

/-- Successor step of `detPolicyValueRem`. -/
@[simp, grind =]
lemma detPolicyValueRem_succ (π : ℕ → S → A) (k : ℕ) (s : S) :
    M.detPolicyValueRem π (k + 1) s = M.reward s (π (M.horizon - k) s) +
      ∑ s' : S, (M.transition s (π (M.horizon - k) s) s').toReal *
        M.detPolicyValueRem π k s' := by rfl

/-- Deterministic Markov policy value `J_π(t, s)` from step `t` through `M.horizon`
(returning `0` for `t > M.horizon`). -/
def detPolicyValue (π : ℕ → S → A) (t : ℕ) (s : S) : ℝ :=
  M.detPolicyValueRem π (M.horizon + 1 - t) s

/-- Definitional formula for `detPolicyValue`. -/
lemma detPolicyValue_def (π : ℕ → S → A) (t : ℕ) (s : S) :
    M.detPolicyValue π t s = M.detPolicyValueRem π (M.horizon + 1 - t) s := by rfl

/-- Terminal boundary condition `J_π(H + 1, s) = 0`. -/
@[simp, grind =]
lemma detPolicyValue_terminal (π : ℕ → S → A) (s : S) :
    M.detPolicyValue π (M.horizon + 1) s = 0 := by
  simp [detPolicyValue]

/-- Value vanishes beyond the horizon. -/
lemma detPolicyValue_of_gt (π : ℕ → S → A) {t : ℕ} (ht : M.horizon < t) (s : S) :
    M.detPolicyValue π t s = 0 := by
  have hsub : M.horizon + 1 - t = 0 := by omega
  simp [detPolicyValue, hsub]

/-- Bellman policy evaluation equation for `detPolicyValue` at `t ≤ M.horizon`. -/
lemma detPolicyValue_step (π : ℕ → S → A) {t : ℕ} (ht : t ≤ M.horizon) (s : S) :
    M.detPolicyValue π t s = M.reward s (π t s) +
      ∑ s' : S, (M.transition s (π t s) s').toReal * M.detPolicyValue π (t + 1) s' := by
  have hk : M.horizon + 1 - t = (M.horizon - t) + 1 := by omega
  have hh : M.horizon - (M.horizon - t) = t := by omega
  have hk' : M.horizon + 1 - (t + 1) = M.horizon - t := by omega
  rw [detPolicyValue, hk, detPolicyValueRem_succ, hh]
  simp [detPolicyValue, hk']

/-- Initial-distribution expectation `J_π(t, ρ) = ∑ s, ρ(s) J_π(t, s)`. -/
def detPolicyValueLaw (π : ℕ → S → A) (t : ℕ) (ρ : PMF S) : ℝ :=
  ∑ s : S, (ρ s).toReal * M.detPolicyValue π t s

/-- Definitional formula for `detPolicyValueLaw`. -/
lemma detPolicyValueLaw_def (π : ℕ → S → A) (t : ℕ) (ρ : PMF S) :
    M.detPolicyValueLaw π t ρ = ∑ s : S, (ρ s).toReal * M.detPolicyValue π t s := by rfl

/-- `detPolicyValueLaw` evaluated on a Dirac initial state `PMF.pure s`. -/
@[simp, grind =]
lemma detPolicyValueLaw_pure (π : ℕ → S → A) (t : ℕ) (s : S) :
    M.detPolicyValueLaw π t (PMF.pure s) = M.detPolicyValue π t s := by
  classical
  simp [detPolicyValueLaw, PMF.pure_apply, apply_ite ENNReal.toReal]

section Randomized

variable [Fintype A]

/-- Remaining-steps randomized Markov policy value. -/
def randPolicyValueRem (π : ℕ → S → PMF A) : ℕ → S → ℝ
  | 0, _ => 0
  | k + 1, s =>
      let h := M.horizon - k
      ∑ a : A, (π h s a).toReal * (M.reward s a +
        ∑ s' : S, (M.transition s a s').toReal * randPolicyValueRem π k s')

/-- Definitional formula for `randPolicyValueRem`. -/
lemma randPolicyValueRem_def (π : ℕ → S → PMF A) (k : ℕ) (s : S) :
    M.randPolicyValueRem π k s = match k with
      | 0 => 0
      | m + 1 => ∑ a : A, (π (M.horizon - m) s a).toReal * (M.reward s a +
          ∑ s' : S, (M.transition s a s').toReal * M.randPolicyValueRem π m s') := by
  cases k <;> rfl

/-- Zero remaining steps yield zero randomized policy value. -/
@[simp, grind =]
lemma randPolicyValueRem_zero (π : ℕ → S → PMF A) (s : S) :
    M.randPolicyValueRem π 0 s = 0 := by rfl

/-- Successor step of `randPolicyValueRem`. -/
@[simp, grind =]
lemma randPolicyValueRem_succ (π : ℕ → S → PMF A) (k : ℕ) (s : S) :
    M.randPolicyValueRem π (k + 1) s = ∑ a : A, (π (M.horizon - k) s a).toReal *
      (M.reward s a + ∑ s' : S, (M.transition s a s').toReal *
        M.randPolicyValueRem π k s') := by rfl

/-- Randomized Markov policy value `J_π(t, s)` from step `t` through `M.horizon`. -/
def randPolicyValue (π : ℕ → S → PMF A) (t : ℕ) (s : S) : ℝ :=
  M.randPolicyValueRem π (M.horizon + 1 - t) s

/-- Definitional formula for `randPolicyValue`. -/
lemma randPolicyValue_def (π : ℕ → S → PMF A) (t : ℕ) (s : S) :
    M.randPolicyValue π t s = M.randPolicyValueRem π (M.horizon + 1 - t) s := by rfl

/-- Terminal boundary condition for randomized policies. -/
@[simp, grind =]
lemma randPolicyValue_terminal (π : ℕ → S → PMF A) (s : S) :
    M.randPolicyValue π (M.horizon + 1) s = 0 := by
  simp [randPolicyValue]

/-- Bellman evaluation equation for `randPolicyValue` at `t ≤ M.horizon`. -/
lemma randPolicyValue_step (π : ℕ → S → PMF A) {t : ℕ} (ht : t ≤ M.horizon) (s : S) :
    M.randPolicyValue π t s = ∑ a : A, (π t s a).toReal * (M.reward s a +
      ∑ s' : S, (M.transition s a s').toReal * M.randPolicyValue π (t + 1) s') := by
  have hk : M.horizon + 1 - t = (M.horizon - t) + 1 := by omega
  have hh : M.horizon - (M.horizon - t) = t := by omega
  have hk' : M.horizon + 1 - (t + 1) = M.horizon - t := by omega
  rw [randPolicyValue, hk, randPolicyValueRem_succ, hh]
  simp [randPolicyValue, hk']

/-- Deterministic policy embedded as pure `PMF` recovers `detPolicyValue`. -/
@[simp]
lemma randPolicyValue_pure (π : ℕ → S → A) (t : ℕ) (s : S) :
    M.randPolicyValue (fun h x ↦ PMF.pure (π h x)) t s = M.detPolicyValue π t s := by
  classical
  simp only [randPolicyValue, detPolicyValue]
  induction M.horizon + 1 - t generalizing s with
  | zero => simp
  | succ k ih =>
      simp only [randPolicyValueRem_succ, detPolicyValueRem_succ, PMF.pure_apply,
        apply_ite ENNReal.toReal, ENNReal.toReal_one, ENNReal.toReal_zero, ite_mul,
        one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      congr 1
      refine Finset.sum_congr rfl fun s' _ ↦ ?_
      rw [ih s']

/-- Initial-distribution expectation for a randomized Markov policy. -/
def randPolicyValueLaw (π : ℕ → S → PMF A) (t : ℕ) (ρ : PMF S) : ℝ :=
  ∑ s : S, (ρ s).toReal * M.randPolicyValue π t s

/-- Definitional formula for `randPolicyValueLaw`. -/
lemma randPolicyValueLaw_def (π : ℕ → S → PMF A) (t : ℕ) (ρ : PMF S) :
    M.randPolicyValueLaw π t ρ = ∑ s : S, (ρ s).toReal * M.randPolicyValue π t s := by rfl

/-- `randPolicyValueLaw` on a pure deterministic policy equals `detPolicyValueLaw`. -/
@[simp]
lemma randPolicyValueLaw_pure (π : ℕ → S → A) (t : ℕ) (ρ : PMF S) :
    M.randPolicyValueLaw (fun h x ↦ PMF.pure (π h x)) t ρ =
      M.detPolicyValueLaw π t ρ := by
  simp [randPolicyValueLaw, detPolicyValueLaw]

/-- `randPolicyValueLaw` evaluated on a Dirac initial state `PMF.pure s`. -/
@[simp, grind =]
lemma randPolicyValueLaw_pure_state (π : ℕ → S → PMF A) (t : ℕ) (s : S) :
    M.randPolicyValueLaw π t (PMF.pure s) = M.randPolicyValue π t s := by
  classical
  simp [randPolicyValueLaw, PMF.pure_apply, apply_ite ENNReal.toReal]

end Randomized

end PolicyEvaluation

section TrajectoryLaw

variable {S A : Type*} (M : FiniteHorizonMDP S A)

/-- Trajectory distribution `PMF (Fin k → S × A)` over `k` steps starting at step `t` and
state `s` under randomized Markov policy `π`. -/
def trajPMF (π : ℕ → S → PMF A) : (t k : ℕ) → S → PMF (Fin k → S × A)
  | _, 0, _ => PMF.pure Fin.elim0
  | t, k + 1, s =>
      (π t s).bind fun a ↦ (M.transition s a).bind fun s' ↦
        (trajPMF π (t + 1) k s').map (Fin.cons (s, a))

/-- Zero-length trajectory distribution is the Dirac measure on `Fin.elim0`. -/
@[simp, grind =]
lemma trajPMF_zero (π : ℕ → S → PMF A) (t : ℕ) (s : S) :
    M.trajPMF π t 0 s = PMF.pure Fin.elim0 := by rfl

/-- Successor-length trajectory distribution unfolds via one policy step and kernel step. -/
lemma trajPMF_succ (π : ℕ → S → PMF A) (t k : ℕ) (s : S) :
    M.trajPMF π t (k + 1) s =
      (π t s).bind fun a ↦ (M.transition s a).bind fun s' ↦
        (M.trajPMF π (t + 1) k s').map (Fin.cons (s, a)) := by rfl

/-- Full-episode trajectory distribution starting from initial state distribution `ρ`. -/
def episodeTrajPMF (ρ : PMF S) (π : ℕ → S → PMF A) : PMF (Fin M.horizon → S × A) :=
  ρ.bind (M.trajPMF π 1 M.horizon)

/-- Definitional formula for `episodeTrajPMF`. -/
lemma episodeTrajPMF_def (ρ : PMF S) (π : ℕ → S → PMF A) :
    M.episodeTrajPMF ρ π = ρ.bind (M.trajPMF π 1 M.horizon) := by rfl

section TrajExpectation

variable [Fintype S] [Fintype A]

/-- One-step disintegration of expectations over `M.trajPMF π t (k + 1) s`. -/
lemma sum_trajPMF_succ_apply (π : ℕ → S → PMF A) (t k : ℕ) (s : S)
    (f : (Fin (k + 1) → S × A) → ℝ) :
    ∑ ω : Fin (k + 1) → S × A, (M.trajPMF π t (k + 1) s ω).toReal * f ω =
      ∑ a : A, (π t s a).toReal * ∑ s' : S, (M.transition s a s').toReal *
        ∑ ω' : Fin k → S × A, (M.trajPMF π (t + 1) k s' ω').toReal *
          f (Fin.cons (s, a) ω') := by
  classical
  have hmass (a : A) (s' : S) (ω : Fin (k + 1) → S × A) :
      ((M.trajPMF π (t + 1) k s').map (Fin.cons (s, a)) ω).toReal =
        if ω 0 = (s, a) then (M.trajPMF π (t + 1) k s' (Fin.tail ω)).toReal else 0 := by
    rw [PMF.map_apply]
    have htsum : (∑' a_1 : Fin k → S × A,
        if ω = Fin.cons (s, a) a_1 then M.trajPMF π (t + 1) k s' a_1 else 0) =
        if ω 0 = (s, a) then M.trajPMF π (t + 1) k s' (Fin.tail ω) else 0 := by
      rw [tsum_fintype]
      by_cases h0 : ω 0 = (s, a)
      · have huniq : ∀ x : Fin k → S × A, (ω = Fin.cons (s, a) x) ↔ x = Fin.tail ω := by
          intro x; constructor
          · intro h; subst h; simp
          · intro h; subst h; funext i; refine Fin.cases ?_ ?_ i
            · exact h0
            · intro j; rfl
        simp_rw [huniq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        simp [h0]
      · have hne : ∀ x : Fin k → S × A, ω ≠ Fin.cons (s, a) x := fun x h ↦ h0 (by simp [h])
        simp [h0, hne]
    convert congrArg ENNReal.toReal htsum
    split_ifs <;> simp
  have hbind (ω : Fin (k + 1) → S × A) :
      (M.trajPMF π t (k + 1) s ω).toReal =
        ∑ a : A, (π t s a).toReal * ∑ s' : S, (M.transition s a s').toReal *
          ((M.trajPMF π (t + 1) k s').map (Fin.cons (s, a)) ω).toReal := by
    rw [trajPMF_succ, PMF.bind_apply, tsum_fintype,
      ENNReal.toReal_sum
        (fun a _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [ENNReal.toReal_mul]
    congr 1
    rw [PMF.bind_apply, tsum_fintype,
      ENNReal.toReal_sum
        (fun s' _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))]
    refine Finset.sum_congr rfl fun s' _ ↦ by rw [ENNReal.toReal_mul]
  calc
    ∑ ω : Fin (k + 1) → S × A, (M.trajPMF π t (k + 1) s ω).toReal * f ω
      = ∑ ω : Fin (k + 1) → S × A,
          (∑ a : A, (π t s a).toReal * ∑ s' : S, (M.transition s a s').toReal *
            ((M.trajPMF π (t + 1) k s').map (Fin.cons (s, a)) ω).toReal) * f ω := by
          refine Finset.sum_congr rfl fun ω _ ↦ by rw [hbind ω]
    _ = ∑ ω : Fin (k + 1) → S × A, ∑ a : A, ∑ s' : S,
          (π t s a).toReal * ((M.transition s a s').toReal *
            (((M.trajPMF π (t + 1) k s').map (Fin.cons (s, a)) ω).toReal * f ω)) := by
          refine Finset.sum_congr rfl fun ω _ ↦ ?_
          simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
    _ = ∑ a : A, ∑ ω : Fin (k + 1) → S × A, ∑ s' : S,
          (π t s a).toReal * ((M.transition s a s').toReal *
            (((M.trajPMF π (t + 1) k s').map (Fin.cons (s, a)) ω).toReal * f ω)) :=
          Finset.sum_comm
    _ = ∑ a : A, ∑ s' : S, ∑ ω : Fin (k + 1) → S × A,
          (π t s a).toReal * ((M.transition s a s').toReal *
            (((M.trajPMF π (t + 1) k s').map (Fin.cons (s, a)) ω).toReal * f ω)) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ a : A, (π t s a).toReal * ∑ s' : S, (M.transition s a s').toReal *
          ∑ ω : Fin (k + 1) → S × A,
            ((M.trajPMF π (t + 1) k s').map (Fin.cons (s, a)) ω).toReal * f ω := by
          simp_rw [← Finset.mul_sum]
    _ = _ := by
          refine Finset.sum_congr rfl fun a _ ↦ congrArg _ ?_
          refine Finset.sum_congr rfl fun s' _ ↦ congrArg _ ?_
          simp_rw [hmass a s']
          let e : (S × A) × (Fin k → S × A) ≃ (Fin (k + 1) → S × A) :=
            Fin.consEquiv (fun _ ↦ S × A)
          rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
          simp only [e, Fin.consEquiv_apply, Fin.cons_zero, Fin.tail_cons, ite_mul, zero_mul]
          rw [Finset.sum_comm]
          simp

/-- **Equivalence of backward value recursion and expected trajectory reward**:
for any randomized Markov policy `π` and `k ≤ M.horizon + 1`, `M.randPolicyValueRem π k s`
equals the expectation under `M.trajPMF π (M.horizon + 1 - k) k s` of the `k`-step sum of
rewards. -/
theorem randPolicyValueRem_eq_sum_trajPMF (π : ℕ → S → PMF A) :
    ∀ (k : ℕ), k ≤ M.horizon + 1 → ∀ (s : S),
      M.randPolicyValueRem π k s =
        ∑ ω : Fin k → S × A, (M.trajPMF π (M.horizon + 1 - k) k s ω).toReal *
          ∑ i : Fin k, M.reward (ω i).1 (ω i).2 := by
  intro k
  induction k with
  | zero =>
      intro _ s
      simp
  | succ k ih =>
      intro hk s
      have hk' : k ≤ M.horizon + 1 := Nat.le_of_succ_le hk
      have hidx : M.horizon + 1 - (k + 1) = M.horizon - k := by omega
      have hnext : M.horizon - k + 1 = M.horizon + 1 - k := by omega
      rw [randPolicyValueRem_succ, hidx, sum_trajPMF_succ_apply, hnext]
      refine Finset.sum_congr rfl fun a _ ↦ congrArg _ ?_
      have hsum_s' : ∑ s' : S, (M.transition s a s').toReal *
          ∑ ω' : Fin k → S × A, (M.trajPMF π (M.horizon + 1 - k) k s' ω').toReal *
            ∑ i : Fin (k + 1), M.reward
              ((Fin.cons (α := fun _ ↦ S × A) (s, a) ω' i)).1
              ((Fin.cons (α := fun _ ↦ S × A) (s, a) ω' i)).2 =
          M.reward s a + ∑ s' : S, (M.transition s a s').toReal * M.randPolicyValueRem π k s' := by
        have hstep (s' : S) :
            ∑ ω' : Fin k → S × A, (M.trajPMF π (M.horizon + 1 - k) k s' ω').toReal *
              ∑ i : Fin (k + 1), M.reward
                ((Fin.cons (α := fun _ ↦ S × A) (s, a) ω' i)).1
                ((Fin.cons (α := fun _ ↦ S × A) (s, a) ω' i)).2 =
              M.reward s a + M.randPolicyValueRem π k s' := by
          have hrew (ω' : Fin k → S × A) :
              ∑ i : Fin (k + 1), M.reward
                ((Fin.cons (α := fun _ ↦ S × A) (s, a) ω' i)).1
                ((Fin.cons (α := fun _ ↦ S × A) (s, a) ω' i)).2 =
                M.reward s a + ∑ i : Fin k, M.reward (ω' i).1 (ω' i).2 := by
            rw [Fin.sum_univ_succ]
            simp [Fin.cons_zero, Fin.cons_succ]
          simp_rw [hrew, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
            PMF.sum_toReal_eq_one, one_mul, ih hk' s']
        simp_rw [hstep, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
          PMF.sum_toReal_eq_one, one_mul]
      exact hsum_s'.symm

/-- **Full-horizon value equivalence**: `randPolicyValue M π t s` equals the trajectory expectation
over `M.trajPMF π t (M.horizon + 1 - t) s` whenever `1 ≤ t`. -/
theorem randPolicyValue_eq_sum_trajPMF (π : ℕ → S → PMF A) (t : ℕ) (s : S)
    (ht : 1 ≤ t) :
    M.randPolicyValue π t s =
      ∑ ω : Fin (M.horizon + 1 - t) → S × A,
        (M.trajPMF π t (M.horizon + 1 - t) s ω).toReal *
          ∑ i : Fin (M.horizon + 1 - t), M.reward (ω i).1 (ω i).2 := by
  by_cases hle : t ≤ M.horizon + 1
  · have hsub : M.horizon + 1 - (M.horizon + 1 - t) = t := by omega
    rw [randPolicyValue_def]
    simpa [hsub] using M.randPolicyValueRem_eq_sum_trajPMF π (M.horizon + 1 - t) (by omega) s
  · have h0 : M.horizon + 1 - t = 0 := by omega
    simp [randPolicyValue_def, h0]

/-- `randPolicyValueLaw M π 1 ρ` equals the expectation of total rewards under `episodeTrajPMF`. -/
theorem randPolicyValueLaw_one_eq_sum_episodeTrajPMF (ρ : PMF S) (π : ℕ → S → PMF A) :
    M.randPolicyValueLaw π 1 ρ =
      ∑ ω : Fin M.horizon → S × A, (M.episodeTrajPMF ρ π ω).toReal *
        ∑ i : Fin M.horizon, M.reward (ω i).1 (ω i).2 := by
  classical
  have hbind (ω : Fin M.horizon → S × A) :
      (M.episodeTrajPMF ρ π ω).toReal =
        ∑ s : S, (ρ s).toReal * (M.trajPMF π 1 M.horizon s ω).toReal := by
    rw [episodeTrajPMF_def, PMF.bind_apply, tsum_fintype,
      ENNReal.toReal_sum
        (fun s _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))]
    refine Finset.sum_congr rfl fun s _ ↦ by rw [ENNReal.toReal_mul]
  calc
    M.randPolicyValueLaw π 1 ρ
      = ∑ s : S, (ρ s).toReal *
          ∑ ω : Fin M.horizon → S × A, (M.trajPMF π 1 M.horizon s ω).toReal *
            ∑ i : Fin M.horizon, M.reward (ω i).1 (ω i).2 := by
          refine Finset.sum_congr rfl fun s _ ↦ congrArg _ ?_
          simpa using M.randPolicyValue_eq_sum_trajPMF π 1 s (by omega)
    _ = ∑ s : S, ∑ ω : Fin M.horizon → S × A,
          ((ρ s).toReal * (M.trajPMF π 1 M.horizon s ω).toReal) *
            ∑ i : Fin M.horizon, M.reward (ω i).1 (ω i).2 := by
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          simp_rw [Finset.mul_sum, mul_assoc]
    _ = ∑ ω : Fin M.horizon → S × A, ∑ s : S,
          ((ρ s).toReal * (M.trajPMF π 1 M.horizon s ω).toReal) *
            ∑ i : Fin M.horizon, M.reward (ω i).1 (ω i).2 :=
          Finset.sum_comm
    _ = ∑ ω : Fin M.horizon → S × A,
          (∑ s : S, (ρ s).toReal * (M.trajPMF π 1 M.horizon s ω).toReal) *
            ∑ i : Fin M.horizon, M.reward (ω i).1 (ω i).2 := by
          refine Finset.sum_congr rfl fun ω _ ↦ by rw [← Finset.sum_mul]
    _ = _ := by
          refine Finset.sum_congr rfl fun ω _ ↦ by rw [hbind ω]

end TrajExpectation

end TrajectoryLaw

section Admissibility

/-- A randomized Markov policy `π` is admissible on `avail : S → Set A` if at every state `s`
where `avail s` is nonempty, every action in the support of `π h s` lies in `avail s`. -/
def IsAdmissible {S A : Type*} (avail : S → Set A) (π : ℕ → S → PMF A) : Prop :=
  ∀ h s a, a ∈ (π h s).support → (∃ b, b ∈ avail s) → a ∈ avail s

/-- Characterization of `IsAdmissible`. -/
@[grind =]
lemma isAdmissible_iff {S A : Type*} (avail : S → Set A) (π : ℕ → S → PMF A) :
    IsAdmissible avail π ↔
      ∀ h s a, a ∈ (π h s).support → (∃ b, b ∈ avail s) → a ∈ avail s := by rfl

end Admissibility

section ConstrainedDP

variable {S A : Type*} [Fintype S] [Fintype A] (M : FiniteHorizonMDP S A)

/-- Remaining-steps optimal value under action availability constraint `avail : S → Set A`
(with `0` value at dead-end states where `avail s = ∅`). -/
def optValueRem (avail : S → Set A) : ℕ → S → ℝ
  | 0, _ => 0
  | k + 1, s => by
      classical
      exact if hne : (Finset.univ.filter (fun a : A ↦ a ∈ avail s)).Nonempty then
        (Finset.univ.filter (fun a : A ↦ a ∈ avail s)).sup' hne
          (fun a ↦ M.reward s a +
            ∑ s' : S, (M.transition s a s').toReal * optValueRem avail k s')
      else 0

/-- Zero remaining steps yield zero optimal value. -/
@[simp, grind =]
lemma optValueRem_zero (avail : S → Set A) (s : S) :
    M.optValueRem avail 0 s = 0 := by rfl

/-- Successor step of `optValueRem`. -/
lemma optValueRem_succ (avail : S → Set A) (k : ℕ) (s : S) :
    M.optValueRem avail (k + 1) s = by
      classical
      exact if hne : (Finset.univ.filter (fun a : A ↦ a ∈ avail s)).Nonempty then
        (Finset.univ.filter (fun a : A ↦ a ∈ avail s)).sup' hne
          (fun a ↦ M.reward s a +
            ∑ s' : S, (M.transition s a s').toReal * M.optValueRem avail k s')
      else 0 := by rfl

private lemma finset_sup'_congr {α : Type*} {s₁ s₂ : Finset α} (hs : s₁ = s₂)
    (h₁ : s₁.Nonempty) (h₂ : s₂.Nonempty) {f g : α → ℝ} (hfg : ∀ a ∈ s₁, f a = g a) :
    s₁.sup' h₁ f = s₂.sup' h₂ g := by
  subst hs
  refine le_antisymm ?_ ?_
  · exact Finset.sup'_le h₁ _ fun a ha ↦ (hfg a ha).le.trans (Finset.le_sup' g ha)
  · exact Finset.sup'_le h₂ _ fun a ha ↦ (hfg a ha).symm.le.trans (Finset.le_sup' f ha)

/-- Decidability-agnostic successor step of `optValueRem` when `avail s` is nonempty. -/
lemma optValueRem_succ_eq_sup' (avail : S → Set A) (k : ℕ) {s : S}
    [DecidablePred (· ∈ avail s)]
    (hne : (Finset.univ.filter (fun a : A ↦ a ∈ avail s)).Nonempty) :
    M.optValueRem avail (k + 1) s =
      (Finset.univ.filter (fun a : A ↦ a ∈ avail s)).sup' hne
        (fun a ↦ M.reward s a +
          ∑ s' : S, (M.transition s a s').toReal * M.optValueRem avail k s') := by
  rw [optValueRem_succ]
  split_ifs with hne'
  · exact finset_sup'_congr (Finset.filter_congr_decidable _ _ _) hne' hne fun _ _ ↦ rfl
  · exfalso
    obtain ⟨a, ha⟩ := hne
    exact hne' ⟨a, by simpa using ha⟩

/-- Successor step of `optValueRem` vanishes when `avail s` is empty. -/
lemma optValueRem_succ_eq_zero (avail : S → Set A) (k : ℕ) {s : S}
    (he : ¬ (avail s).Nonempty) :
    M.optValueRem avail (k + 1) s = 0 := by
  rw [optValueRem_succ]
  split_ifs with hne
  · exfalso
    obtain ⟨a, ha⟩ := hne
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    exact he ⟨a, ha⟩
  · rfl

/-- Constrained optimal value `V^*(t, s)` from step `t` through `M.horizon`. -/
def optValue (avail : S → Set A) (t : ℕ) (s : S) : ℝ :=
  M.optValueRem avail (M.horizon + 1 - t) s

/-- Definitional formula for `optValue`. -/
lemma optValue_def (avail : S → Set A) (t : ℕ) (s : S) :
    M.optValue avail t s = M.optValueRem avail (M.horizon + 1 - t) s := by rfl

/-- Terminal boundary condition `V^*(H + 1, s) = 0`. -/
@[simp, grind =]
lemma optValue_terminal (avail : S → Set A) (s : S) :
    M.optValue avail (M.horizon + 1) s = 0 := by
  simp [optValue]

/-- Initial-distribution optimal value `V^*(t, ρ) = ∑ s, ρ(s) V^*(t, s)`. -/
def optValueLaw (avail : S → Set A) (t : ℕ) (ρ : PMF S) : ℝ :=
  ∑ s : S, (ρ s).toReal * M.optValue avail t s

/-- Definitional formula for `optValueLaw`. -/
lemma optValueLaw_def (avail : S → Set A) (t : ℕ) (ρ : PMF S) :
    M.optValueLaw avail t ρ = ∑ s : S, (ρ s).toReal * M.optValue avail t s := by rfl

/-- Nonnegativity of `optValueRem` when rewards are nonnegative. -/
lemma optValueRem_nonneg {avail : S → Set A} (hr : ∀ s a, 0 ≤ M.reward s a)
    (k : ℕ) (s : S) : 0 ≤ M.optValueRem avail k s := by
  classical
  induction k generalizing s with
  | zero => simp
  | succ k ih =>
      rw [optValueRem_succ]
      split_ifs with hne
      · obtain ⟨a, ha⟩ := hne
        have ha_nonneg : 0 ≤ M.reward s a +
            ∑ s' : S, (M.transition s a s').toReal * M.optValueRem avail k s' :=
          add_nonneg (hr s a) (Finset.sum_nonneg fun s' _ ↦
            mul_nonneg ENNReal.toReal_nonneg (ih s'))
        exact ha_nonneg.trans (Finset.le_sup' (fun b ↦ M.reward s b +
          ∑ s' : S, (M.transition s b s').toReal * M.optValueRem avail k s') ha)
      · exact le_rfl

/-- Nonnegativity of `optValue` when rewards are nonnegative. -/
lemma optValue_nonneg {avail : S → Set A} (hr : ∀ s a, 0 ≤ M.reward s a)
    (t : ℕ) (s : S) : 0 ≤ M.optValue avail t s :=
  M.optValueRem_nonneg hr _ s

/-- Upper bound `optValueRem ≤ k` when rewards are at most `1`. -/
lemma optValueRem_le {avail : S → Set A} (hr1 : ∀ s a, M.reward s a ≤ 1)
    (k : ℕ) (s : S) : M.optValueRem avail k s ≤ k := by
  classical
  induction k generalizing s with
  | zero => simp
  | succ k ih =>
      rw [optValueRem_succ]
      split_ifs with hne
      · refine Finset.sup'_le hne _ fun a _ ↦ ?_
        have hsum : ∑ s' : S, (M.transition s a s').toReal * M.optValueRem avail k s' ≤ k := by
          simpa using PMF.sum_toReal_mul_le (M.transition s a) Finset.univ (Nat.cast_nonneg k)
            fun s' _ ↦ ih s'
        push_cast
        linarith [hr1 s a]
      · exact Nat.cast_nonneg _

/-- Monotonicity of `optValueRem` under enlarging the available action set (for `reward ≥ 0`). -/
lemma optValueRem_mono_avail {avail₁ avail₂ : S → Set A} (hsub : ∀ s, avail₁ s ⊆ avail₂ s)
    (hr : ∀ s a, 0 ≤ M.reward s a) (k : ℕ) (s : S) :
    M.optValueRem avail₁ k s ≤ M.optValueRem avail₂ k s := by
  classical
  induction k generalizing s with
  | zero => simp
  | succ k ih =>
      by_cases h₁ : (avail₁ s).Nonempty
      · have h₂ : (avail₂ s).Nonempty := ⟨h₁.some, hsub s h₁.some_mem⟩
        have hne₁ : (Finset.univ.filter (fun a : A ↦ a ∈ avail₁ s)).Nonempty :=
          ⟨h₁.some, by simpa using h₁.some_mem⟩
        have hne₂ : (Finset.univ.filter (fun a : A ↦ a ∈ avail₂ s)).Nonempty :=
          ⟨h₂.some, by simpa using h₂.some_mem⟩
        rw [M.optValueRem_succ_eq_sup' avail₁ k hne₁, M.optValueRem_succ_eq_sup' avail₂ k hne₂]
        refine Finset.sup'_le hne₁ _ fun a ha ↦ ?_
        have ha₂ : a ∈ Finset.univ.filter (fun b : A ↦ b ∈ avail₂ s) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
          exact hsub s ha
        have hle : M.reward s a + ∑ s' : S, (M.transition s a s').toReal *
              M.optValueRem avail₁ k s' ≤
            M.reward s a + ∑ s' : S, (M.transition s a s').toReal *
              M.optValueRem avail₂ k s' := by
          gcongr with s'
          exact ih s'
        exact hle.trans (Finset.le_sup' (fun b ↦ M.reward s b +
          ∑ s' : S, (M.transition s b s').toReal * M.optValueRem avail₂ k s') ha₂)
      · rw [M.optValueRem_succ_eq_zero avail₁ k h₁]
        exact M.optValueRem_nonneg hr (k + 1) s

/-- Monotonicity of `optValue` under enlarging the available action set. -/
theorem optValue_mono_avail {avail₁ avail₂ : S → Set A} (hsub : ∀ s, avail₁ s ⊆ avail₂ s)
    (hr : ∀ s a, 0 ≤ M.reward s a) (t : ℕ) (s : S) :
    M.optValue avail₁ t s ≤ M.optValue avail₂ t s :=
  M.optValueRem_mono_avail hsub hr _ s

/-- Monotonicity of `optValueLaw` under enlarging the available action set. -/
theorem optValueLaw_mono_avail {avail₁ avail₂ : S → Set A} (hsub : ∀ s, avail₁ s ⊆ avail₂ s)
    (hr : ∀ s a, 0 ≤ M.reward s a) (t : ℕ) (ρ : PMF S) :
    M.optValueLaw avail₁ t ρ ≤ M.optValueLaw avail₂ t ρ :=
  Finset.sum_le_sum fun s _ ↦
    mul_le_mul_of_nonneg_left (M.optValue_mono_avail hsub hr t s) ENNReal.toReal_nonneg

/-- Greedy deterministic policy attaining `optValue` when every state has at least one available
action. -/
def greedyDetPolicy [Nonempty A] (avail : S → Set A) (h : ℕ) (s : S) : A := by
  classical
  exact if hne : (Finset.univ.filter (fun a : A ↦ a ∈ avail s)).Nonempty then
    ((Finset.univ.filter (fun a : A ↦ a ∈ avail s)).exists_mem_eq_sup' hne
      (fun a ↦ M.reward s a +
        ∑ s' : S, (M.transition s a s').toReal * M.optValue avail (h + 1) s')).choose
  else Classical.arbitrary A

/-- `greedyDetPolicy` always selects an action in `avail s` whenever `avail s` is nonempty. -/
lemma greedyDetPolicy_mem [Nonempty A] (avail : S → Set A) (h : ℕ) {s : S}
    (hs : (avail s).Nonempty) : M.greedyDetPolicy avail h s ∈ avail s := by
  classical
  have hne : (Finset.univ.filter (fun a : A ↦ a ∈ avail s)).Nonempty := by
    obtain ⟨a, ha⟩ := hs
    exact ⟨a, by simpa using ha⟩
  dsimp only [greedyDetPolicy]
  split_ifs
  have hmem := ((Finset.univ.filter (fun a : A ↦ a ∈ avail s)).exists_mem_eq_sup' hne
    (fun a ↦ M.reward s a +
      ∑ s' : S, (M.transition s a s').toReal * M.optValue avail (h + 1) s')).choose_spec.1
  simpa using hmem

/-- **Deterministic greedy policy optimality**: if every state has a nonempty available action set,
`greedyDetPolicy` attains `optValue` at every `(t, s)`. -/
theorem detPolicyValue_greedyDetPolicy [Nonempty A] (avail : S → Set A)
    (hnonempty : ∀ s, (avail s).Nonempty) (t : ℕ) (s : S) :
    M.detPolicyValue (M.greedyDetPolicy avail) t s = M.optValue avail t s := by
  classical
  by_cases ht : t ≤ M.horizon
  · simp only [detPolicyValue, optValue]
    have hrem : ∀ k : ℕ, k ≤ M.horizon → ∀ s : S,
        M.detPolicyValueRem (M.greedyDetPolicy avail) (k + 1) s =
          M.optValueRem avail (k + 1) s := by
      intro k hk s
      induction k generalizing s with
      | zero =>
          have hne : (Finset.univ.filter (fun a : A ↦ a ∈ avail s)).Nonempty := by
            obtain ⟨a, ha⟩ := hnonempty s; exact ⟨a, by simpa using ha⟩
          rw [detPolicyValueRem_succ, M.optValueRem_succ_eq_sup' avail 0 hne]
          simp only [detPolicyValueRem_zero, optValueRem_zero, mul_zero,
            Finset.sum_const_zero, add_zero]
          let a := M.greedyDetPolicy avail (M.horizon - 0) s
          have ha_eq : a = ((Finset.univ.filter (fun b : A ↦ b ∈ avail s)).exists_mem_eq_sup' hne
              (fun b ↦ M.reward s b + ∑ s' : S, (M.transition s b s').toReal *
                M.optValue avail (M.horizon - 0 + 1) s')).choose := by
            dsimp only [a, greedyDetPolicy]
            split_ifs
            rfl
          have hspec := (Finset.exists_mem_eq_sup' hne (fun b ↦ M.reward s b +
            ∑ s' : S, (M.transition s b s').toReal *
              M.optValue avail (M.horizon - 0 + 1) s')).choose_spec.2
          have hzero' : ∀ b : A, ∑ s' : S, (M.transition s b s').toReal *
              M.optValue avail (M.horizon - 0 + 1) s' = 0 := fun b ↦ by
            simp [optValue]
          have ha_rew : M.reward s a =
              M.reward s a + ∑ s' : S, (M.transition s a s').toReal *
                M.optValue avail (M.horizon - 0 + 1) s' := by
            rw [hzero' a, add_zero]
          change M.reward s a = _
          calc
            M.reward s a = M.reward s a + ∑ s' : S, (M.transition s a s').toReal *
                M.optValue avail (M.horizon - 0 + 1) s' := ha_rew
            _ = (Finset.univ.filter (fun b : A ↦ b ∈ avail s)).sup' hne
                  (fun b ↦ M.reward s b + ∑ s' : S, (M.transition s b s').toReal *
                    M.optValue avail (M.horizon - 0 + 1) s') := by
                  rw [ha_eq]; exact hspec.symm
            _ = _ := finset_sup'_congr rfl hne hne fun b _ ↦ by rw [hzero' b, add_zero]
      | succ k ih =>
          have hk' : k ≤ M.horizon := Nat.le_of_succ_le hk
          have hne : (Finset.univ.filter (fun a : A ↦ a ∈ avail s)).Nonempty := by
            obtain ⟨a, ha⟩ := hnonempty s; exact ⟨a, by simpa using ha⟩
          rw [detPolicyValueRem_succ, M.optValueRem_succ_eq_sup' avail (k + 1) hne]
          have hih : ∀ s', M.detPolicyValueRem (M.greedyDetPolicy avail) (k + 1) s' =
              M.optValueRem avail (k + 1) s' := fun s' ↦ ih hk' s'
          have hsum_eq : ∑ s' : S, (M.transition s
              (M.greedyDetPolicy avail (M.horizon - (k + 1)) s) s').toReal *
              M.detPolicyValueRem (M.greedyDetPolicy avail) (k + 1) s' =
            ∑ s' : S, (M.transition s
              (M.greedyDetPolicy avail (M.horizon - (k + 1)) s) s').toReal *
              M.optValueRem avail (k + 1) s' := by
            refine Finset.sum_congr rfl fun s' _ ↦ by rw [hih s']
          rw [hsum_eq]
          let a := M.greedyDetPolicy avail (M.horizon - (k + 1)) s
          have ha_eq : a = ((Finset.univ.filter (fun b : A ↦ b ∈ avail s)).exists_mem_eq_sup' hne
              (fun b ↦ M.reward s b + ∑ s' : S, (M.transition s b s').toReal *
                M.optValue avail (M.horizon - (k + 1) + 1) s')).choose := by
            dsimp only [a, greedyDetPolicy]
            split_ifs
            rfl
          have hspec := (Finset.exists_mem_eq_sup' hne (fun b ↦ M.reward s b +
            ∑ s' : S, (M.transition s b s').toReal *
              M.optValue avail (M.horizon - (k + 1) + 1) s')).choose_spec.2
          have hopt : ∀ s', M.optValue avail (M.horizon - (k + 1) + 1) s' =
              M.optValueRem avail (k + 1) s' := fun s' ↦ by
            have hsub : M.horizon + 1 - (M.horizon - (k + 1) + 1) = k + 1 := by omega
            simp [optValue, hsub]
          have hlhs : ∀ b : A, M.reward s b + ∑ s' : S, (M.transition s b s').toReal *
                M.optValueRem avail (k + 1) s' =
              M.reward s b + ∑ s' : S, (M.transition s b s').toReal *
                M.optValue avail (M.horizon - (k + 1) + 1) s' := fun b ↦ by
            congr 1; refine Finset.sum_congr rfl fun s' _ ↦ by rw [hopt s']
          change M.reward s a + ∑ s' : S, (M.transition s a s').toReal *
              M.optValueRem avail (k + 1) s' = _
          calc
            M.reward s a + ∑ s' : S, (M.transition s a s').toReal *
                M.optValueRem avail (k + 1) s'
              = M.reward s a + ∑ s' : S, (M.transition s a s').toReal *
                  M.optValue avail (M.horizon - (k + 1) + 1) s' := hlhs a
            _ = (Finset.univ.filter (fun b : A ↦ b ∈ avail s)).sup' hne
                  (fun b ↦ M.reward s b + ∑ s' : S, (M.transition s b s').toReal *
                    M.optValue avail (M.horizon - (k + 1) + 1) s') := by
                  rw [ha_eq]; exact hspec.symm
            _ = _ := finset_sup'_congr rfl hne hne fun b _ ↦ (hlhs b).symm
    have hsplit : M.horizon + 1 - t = (M.horizon - t) + 1 := by omega
    rw [hsplit]
    exact hrem (M.horizon - t) (Nat.sub_le _ _) s
  · have h0 : M.horizon + 1 - t = 0 := by omega
    simp [detPolicyValue, optValue, h0]

/-- **Bellman dominance over randomized policies**: any randomized Markov policy `π` whose
support is contained in `avail` has value at most `optValue M avail t s`. -/
theorem randPolicyValue_le_optValue (avail : S → Set A) (π : ℕ → S → PMF A)
    (hπ : ∀ h s a, a ∈ (π h s).support → a ∈ avail s) (t : ℕ) (s : S) :
    M.randPolicyValue π t s ≤ M.optValue avail t s := by
  classical
  simp only [randPolicyValue, optValue]
  induction M.horizon + 1 - t generalizing s with
  | zero => simp
  | succ k ih =>
      rw [randPolicyValueRem_succ, optValueRem_succ]
      have hsub : ∀ a ∈ (π (M.horizon - k) s).support,
          a ∈ Finset.univ.filter (fun b : A ↦ b ∈ avail s) := fun a ha ↦ by
        simp [hπ (M.horizon - k) s a ha]
      obtain ⟨a₀, ha₀⟩ := PMF.support_nonempty (π (M.horizon - k) s)
      have hne : (Finset.univ.filter (fun b : A ↦ b ∈ avail s)).Nonempty := ⟨a₀, hsub a₀ ha₀⟩
      split_ifs
      let g : A → ℝ := fun b ↦ M.reward s b +
        ∑ s' : S, (M.transition s b s').toReal * M.optValueRem avail k s'
      have hbound : ∀ a ∈ (π (M.horizon - k) s).support,
          M.reward s a + ∑ s' : S, (M.transition s a s').toReal * M.randPolicyValueRem π k s' ≤
            (Finset.univ.filter (fun b : A ↦ b ∈ avail s)).sup' hne g := fun a ha ↦ by
        have hstep : M.reward s a +
            ∑ s' : S, (M.transition s a s').toReal * M.randPolicyValueRem π k s' ≤ g a := by
          dsimp only [g]
          gcongr with s'
          exact ih s'
        exact hstep.trans (Finset.le_sup' g (hsub a ha))
      calc
        ∑ a : A, (π (M.horizon - k) s a).toReal * (M.reward s a +
            ∑ s' : S, (M.transition s a s').toReal * M.randPolicyValueRem π k s')
          ≤ ∑ a : A, (π (M.horizon - k) s a).toReal *
              ((Finset.univ.filter (fun b : A ↦ b ∈ avail s)).sup' hne g) := by
              refine Finset.sum_le_sum fun a _ ↦ ?_
              by_cases ha : a ∈ (π (M.horizon - k) s).support
              · exact mul_le_mul_of_nonneg_left (hbound a ha) ENNReal.toReal_nonneg
              · have hp0 : π (M.horizon - k) s a = 0 := by simpa [PMF.mem_support_iff] using ha
                simp [hp0]
        _ = (Finset.univ.filter (fun b : A ↦ b ∈ avail s)).sup' hne g := by
              rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]

/-- **Bellman dominance over deterministic policies**: any deterministic Markov policy `π` taking
actions in `avail` has value at most `optValue M avail t s`. -/
theorem detPolicyValue_le_optValue (avail : S → Set A) (π : ℕ → S → A)
    (hπ : ∀ h s, π h s ∈ avail s) (t : ℕ) (s : S) :
    M.detPolicyValue π t s ≤ M.optValue avail t s := by
  rw [← M.randPolicyValue_pure π t s]
  refine M.randPolicyValue_le_optValue avail (fun h x ↦ PMF.pure (π h x)) ?_ t s
  intro h x a ha
  rw [PMF.support_pure, Set.mem_singleton_iff] at ha
  subst ha
  exact hπ h x

end ConstrainedDP

section MaskedMDP

variable {S A : Type*} (M : FiniteHorizonMDP S A)

/-- Masked finite-horizon MDP on the cemetery-augmented state space `Option S`, where `none`
denotes the absorbing cemetery state `s_†` and `some s` denotes a live state `s ∈ S`. Invalid
actions (`m (s, a) = false`) yield reward `0` and transition deterministically to `none`. -/
def maskedMDP (m : S × A → Bool) : FiniteHorizonMDP (Option S) A where
  transition os a := match os with
    | none => PMF.pure none
    | some s => if m (s, a) then (M.transition s a).map some else PMF.pure none
  reward os a := match os with
    | none => 0
    | some s => if m (s, a) then M.reward s a else 0
  horizon := M.horizon

/-- Definitional horizon of `maskedMDP`. -/
@[simp, grind =]
lemma maskedMDP_horizon (m : S × A → Bool) : (M.maskedMDP m).horizon = M.horizon := by rfl

/-- Cemetery reward vanishes identically. -/
@[simp, grind =]
lemma maskedMDP_reward_none (m : S × A → Bool) (a : A) :
    (M.maskedMDP m).reward none a = 0 := by rfl

/-- Live-state masked reward. -/
@[simp, grind =]
lemma maskedMDP_reward_some (m : S × A → Bool) (s : S) (a : A) :
    (M.maskedMDP m).reward (some s) a = if m (s, a) then M.reward s a else 0 := by rfl

/-- Cemetery transitions stay at `none` deterministically. -/
@[simp, grind =]
lemma maskedMDP_transition_none (m : S × A → Bool) (a : A) :
    (M.maskedMDP m).transition none a = PMF.pure none := by rfl

/-- Live-state masked transition. -/
@[simp, grind =]
lemma maskedMDP_transition_some (m : S × A → Bool) (s : S) (a : A) :
    (M.maskedMDP m).transition (some s) a =
      if m (s, a) then (M.transition s a).map some else PMF.pure none := by rfl

/-- Lift a target set `T : Set (S × A)` to `Option S × A` matching only live states `some s`. -/
def somePair (T : Set (S × A)) : Set (Option S × A) :=
  {p | ∃ s, p.1 = some s ∧ (s, p.2) ∈ T}

/-- Characterization of membership in `somePair`. -/
lemma mem_somePair_iff (T : Set (S × A)) (os : Option S) (a : A) :
    (os, a) ∈ somePair T ↔ ∃ s, os = some s ∧ (s, a) ∈ T := by rfl

/-- `somePair` membership at `none` is always false. -/
@[simp]
lemma none_mem_somePair (T : Set (S × A)) (a : A) : (none, a) ∉ somePair T := by
  simp [somePair]

/-- `somePair` membership at `some s` reduces to membership in `T`. -/
@[simp, grind =]
lemma some_mem_somePair (T : Set (S × A)) (s : S) (a : A) :
    (some s, a) ∈ somePair T ↔ (s, a) ∈ T := by
  simp [somePair]

/-- Lifting a policy on `S` to `Option S` by playing a fallback action `a₀` at `none`. -/
def liftPolicy (a₀ : A) (π : ℕ → S → PMF A) : ℕ → Option S → PMF A :=
  fun h os ↦ os.elim (PMF.pure a₀) (π h)

/-- Lifting a deterministic policy on `S` to `Option S` by playing `a₀` at `none`. -/
def liftDetPolicy (a₀ : A) (π : ℕ → S → A) : ℕ → Option S → A :=
  fun h os ↦ os.elim a₀ (π h)

/-- Evaluation of `liftPolicy` at `some s`. -/
@[simp, grind =]
lemma liftPolicy_some (a₀ : A) (π : ℕ → S → PMF A) (h : ℕ) (s : S) :
    liftPolicy a₀ π h (some s) = π h s := by rfl

/-- Evaluation of `liftDetPolicy` at `some s`. -/
@[simp, grind =]
lemma liftDetPolicy_some (a₀ : A) (π : ℕ → S → A) (h : ℕ) (s : S) :
    liftDetPolicy a₀ π h (some s) = π h s := by rfl

private lemma sum_map_some_mul [Fintype S] (μ : PMF S) (f : Option S → ℝ) :
    ∑ os : Option S, (μ.map some os).toReal * f os =
      ∑ s : S, (μ s).toReal * f (some s) := by
  classical
  rw [Fintype.sum_option]
  have hnone : (μ.map some none).toReal = 0 := by
    rw [PMF.map_apply]
    simp
  have hsome (s : S) : (μ.map some (some s)).toReal = (μ s).toReal := by
    rw [PMF.map_apply]
    have h1 : (∑' x : S, if (some s : Option S) = some x then μ x else 0) = μ s := by
      rw [tsum_fintype]
      simp
    convert congrArg ENNReal.toReal h1
  simp_rw [hnone, zero_mul, zero_add, hsome]

section MaskedDetProperties

variable [Fintype S]

/-- Remaining-steps value starting from `none` is always zero for any deterministic policy. -/
@[simp, grind =]
lemma detPolicyValueRem_maskedMDP_none (m : S × A → Bool) (π : ℕ → Option S → A) (k : ℕ) :
    (M.maskedMDP m).detPolicyValueRem π k none = 0 := by
  classical
  induction k with
  | zero => simp
  | succ k ih =>
      rw [detPolicyValueRem_succ]
      simp [PMF.pure_apply, apply_ite ENNReal.toReal, ih]

/-- Value starting from the cemetery state `none` is always zero for any deterministic policy. -/
@[simp, grind =]
lemma detPolicyValue_maskedMDP_none (m : S × A → Bool) (π : ℕ → Option S → A) (t : ℕ) :
    (M.maskedMDP m).detPolicyValue π t none = 0 := by
  simp [detPolicyValue, maskedMDP_horizon]

/-- Remaining-steps lifted deterministic policy value identity on `M.maskedMDP m`. -/
theorem detPolicyValueRem_maskedMDP_liftDetPolicy_eq (m : S × A → Bool) (a₀ : A)
    (π : ℕ → S → A) (hπ : ∀ h s, m (s, π h s) = true) (k : ℕ) (s : S) :
    (M.maskedMDP m).detPolicyValueRem (liftDetPolicy a₀ π) k (some s) =
      M.detPolicyValueRem π k s := by
  induction k generalizing s with
  | zero => simp
  | succ k ih =>
      rw [detPolicyValueRem_succ, detPolicyValueRem_succ]
      simp only [maskedMDP_horizon, liftDetPolicy_some]
      have hm : m (s, π (M.horizon - k) s) = true := hπ (M.horizon - k) s
      simp only [maskedMDP_reward_some, maskedMDP_transition_some, hm, ite_true]
      congr 1
      rw [sum_map_some_mul]
      simp_rw [ih]

/-- Full-horizon lifted deterministic policy value identity on `M.maskedMDP m`. -/
theorem detPolicyValue_maskedMDP_liftDetPolicy_eq (m : S × A → Bool) (a₀ : A)
    (π : ℕ → S → A) (hπ : ∀ h s, m (s, π h s) = true) (t : ℕ) (s : S) :
    (M.maskedMDP m).detPolicyValue (liftDetPolicy a₀ π) t (some s) = M.detPolicyValue π t s := by
  simpa [detPolicyValue, maskedMDP_horizon] using
    M.detPolicyValueRem_maskedMDP_liftDetPolicy_eq m a₀ π hπ (M.horizon + 1 - t) s

end MaskedDetProperties

section MaskedProperties

variable [Fintype S] [Fintype A]

/-- Remaining-steps value starting from `none` is zero for any randomized policy. -/
@[simp, grind =]
lemma randPolicyValueRem_maskedMDP_none (m : S × A → Bool) (π : ℕ → Option S → PMF A) (k : ℕ) :
    (M.maskedMDP m).randPolicyValueRem π k none = 0 := by
  classical
  induction k with
  | zero => simp
  | succ k ih =>
      rw [randPolicyValueRem_succ]
      simp [PMF.pure_apply, apply_ite ENNReal.toReal, ih]

/-- Value starting from the cemetery state `none` is always zero for any randomized policy. -/
@[simp, grind =]
lemma randPolicyValue_maskedMDP_none (m : S × A → Bool) (π : ℕ → Option S → PMF A) (t : ℕ) :
    (M.maskedMDP m).randPolicyValue π t none = 0 := by
  simp [randPolicyValue, maskedMDP_horizon]

/-- Remaining-steps nonnegativity of masked policy values when `M.reward ≥ 0`. -/
lemma randPolicyValueRem_maskedMDP_nonneg (m : S × A → Bool) (π : ℕ → Option S → PMF A)
    (hr : ∀ s a, 0 ≤ M.reward s a) (k : ℕ) (os : Option S) :
    0 ≤ (M.maskedMDP m).randPolicyValueRem π k os := by
  induction k generalizing os with
  | zero => simp
  | succ k ih =>
      rw [randPolicyValueRem_succ]
      refine Finset.sum_nonneg fun a _ ↦ mul_nonneg ENNReal.toReal_nonneg ?_
      refine add_nonneg ?_ (Finset.sum_nonneg fun os' _ ↦ mul_nonneg ENNReal.toReal_nonneg (ih os'))
      cases os with
      | none => simp
      | some s =>
          rw [maskedMDP_reward_some]
          split_ifs
          · exact hr s a
          · exact le_rfl

/-- Nonnegativity of masked policy values when `M.reward ≥ 0`. -/
lemma randPolicyValue_maskedMDP_nonneg (m : S × A → Bool) (π : ℕ → Option S → PMF A)
    (hr : ∀ s a, 0 ≤ M.reward s a) (t : ℕ) (os : Option S) :
    0 ≤ (M.maskedMDP m).randPolicyValue π t os :=
  M.randPolicyValueRem_maskedMDP_nonneg m π hr _ os

/-- Upper bound `randPolicyValueRem (maskedMDP m) ≤ k` when `M.reward ≤ 1`. -/
lemma randPolicyValueRem_maskedMDP_le (m : S × A → Bool) (π : ℕ → Option S → PMF A)
    (hr1 : ∀ s a, M.reward s a ≤ 1) (k : ℕ) (os : Option S) :
    (M.maskedMDP m).randPolicyValueRem π k os ≤ k := by
  induction k generalizing os with
  | zero => simp
  | succ k ih =>
      rw [randPolicyValueRem_succ]
      have hstep : ∀ a : A, (M.maskedMDP m).reward os a +
          ∑ os' : Option S, ((M.maskedMDP m).transition os a os').toReal *
            (M.maskedMDP m).randPolicyValueRem π k os' ≤ (k + 1 : ℕ) := fun a ↦ by
        have hr_le : (M.maskedMDP m).reward os a ≤ 1 := by
          cases os with
          | none => simp
          | some s =>
              rw [maskedMDP_reward_some]
              split_ifs
              · exact hr1 s a
              · exact zero_le_one
        have hsum : ∑ os' : Option S, ((M.maskedMDP m).transition os a os').toReal *
            (M.maskedMDP m).randPolicyValueRem π k os' ≤ k := by
          simpa using PMF.sum_toReal_mul_le ((M.maskedMDP m).transition os a) Finset.univ
            (Nat.cast_nonneg k) (fun os' _ ↦ ih os')
        push_cast
        linarith
      simpa using PMF.sum_toReal_mul_le (π (M.horizon - k) os) Finset.univ
        (Nat.cast_nonneg (k + 1)) (fun a _ ↦ hstep a)

/-- Upper bound on `(M.maskedMDP m).randPolicyValue π t os` when `M.reward ≤ 1`. -/
lemma randPolicyValue_maskedMDP_le (m : S × A → Bool) (π : ℕ → Option S → PMF A)
    (hr1 : ∀ s a, M.reward s a ≤ 1) (t : ℕ) (os : Option S) :
    (M.maskedMDP m).randPolicyValue π t os ≤ ((M.horizon + 1 - t : ℕ) : ℝ) := by
  simpa [randPolicyValue, maskedMDP_horizon] using
    M.randPolicyValueRem_maskedMDP_le m π hr1 (M.horizon + 1 - t) os

/-- Horizon upper bound `(M.maskedMDP m).randPolicyValue π t os ≤ M.horizon` for `1 ≤ t`. -/
lemma randPolicyValue_maskedMDP_le_horizon (m : S × A → Bool) (π : ℕ → Option S → PMF A)
    (hr1 : ∀ s a, M.reward s a ≤ 1) {t : ℕ} (ht : 1 ≤ t) (os : Option S) :
    (M.maskedMDP m).randPolicyValue π t os ≤ M.horizon := by
  refine (M.randPolicyValue_maskedMDP_le m π hr1 t os).trans ?_
  exact_mod_cast (by omega : M.horizon + 1 - t ≤ M.horizon)

/-- Upper bound on `(M.maskedMDP m).randPolicyValueLaw π t ρ` for `1 ≤ t`. -/
lemma randPolicyValueLaw_maskedMDP_le_horizon (m : S × A → Bool) (π : ℕ → Option S → PMF A)
    (hr1 : ∀ s a, M.reward s a ≤ 1) {t : ℕ} (ht : 1 ≤ t) (ρ : PMF (Option S)) :
    (M.maskedMDP m).randPolicyValueLaw π t ρ ≤ M.horizon := by
  simpa [randPolicyValueLaw] using PMF.sum_toReal_mul_le ρ Finset.univ (Nat.cast_nonneg M.horizon)
    fun os _ ↦ M.randPolicyValue_maskedMDP_le_horizon m π hr1 ht os

/-- Nonnegativity of `(M.maskedMDP m).randPolicyValueLaw π t ρ` when `M.reward ≥ 0`. -/
lemma randPolicyValueLaw_maskedMDP_nonneg (m : S × A → Bool) (π : ℕ → Option S → PMF A)
    (hr : ∀ s a, 0 ≤ M.reward s a) (t : ℕ) (ρ : PMF (Option S)) :
    0 ≤ (M.maskedMDP m).randPolicyValueLaw π t ρ :=
  Finset.sum_nonneg fun os _ ↦ mul_nonneg ENNReal.toReal_nonneg
    (M.randPolicyValue_maskedMDP_nonneg m π hr t os)

/-- When `M.reward ≥ 0`, any policy in `M.maskedMDP m` earns at most the constrained optimal value
of `M` on `{a | m (s, a) = true}`. -/
theorem randPolicyValueRem_maskedMDP_le_optValueRem (m : S × A → Bool)
    (π : ℕ → Option S → PMF A) (hr : ∀ s a, 0 ≤ M.reward s a) (k : ℕ) (s : S) :
    (M.maskedMDP m).randPolicyValueRem π k (some s) ≤
      M.optValueRem (fun x ↦ {a | m (x, a) = true}) k s := by
  classical
  induction k generalizing s with
  | zero => simp
  | succ k ih =>
      rw [randPolicyValueRem_succ]
      have hbranch : ∀ a : A, (M.maskedMDP m).reward (some s) a +
          ∑ os' : Option S, ((M.maskedMDP m).transition (some s) a os').toReal *
            (M.maskedMDP m).randPolicyValueRem π k os' ≤
          M.optValueRem (fun x ↦ {a | m (x, a) = true}) (k + 1) s := fun a ↦ by
        rw [maskedMDP_reward_some, maskedMDP_transition_some]
        by_cases hm : m (s, a) = true
        · simp only [hm, ite_true, sum_map_some_mul]
          have ha_mem : a ∈ Finset.univ.filter (fun b : A ↦ b ∈ {b | m (s, b) = true}) := by
            simp [hm]
          have hne : (Finset.univ.filter (fun b : A ↦ b ∈ {b | m (s, b) = true})).Nonempty :=
            ⟨a, ha_mem⟩
          have hstep : M.reward s a + ∑ s' : S, (M.transition s a s').toReal *
              (M.maskedMDP m).randPolicyValueRem π k (some s') ≤
              M.reward s a + ∑ s' : S, (M.transition s a s').toReal *
                M.optValueRem (fun x ↦ {b | m (x, b) = true}) k s' := by
            gcongr with s'
            exact ih s'
          refine hstep.trans ?_
          rw [M.optValueRem_succ_eq_sup' (fun x ↦ {b | m (x, b) = true}) k hne]
          exact Finset.le_sup' (fun b ↦ M.reward s b + ∑ s' : S, (M.transition s b s').toReal *
            M.optValueRem (fun x ↦ {b | m (x, b) = true}) k s') ha_mem
        · simp only [hm, Bool.false_eq_true, ite_false, zero_add]
          have hsum0 : ∑ os' : Option S, ((PMF.pure (none : Option S)) os').toReal *
              (M.maskedMDP m).randPolicyValueRem π k os' = 0 := by
            simp [PMF.pure_apply, apply_ite ENNReal.toReal]
          rw [hsum0]
          exact M.optValueRem_nonneg hr (k + 1) s
      simpa using PMF.sum_toReal_mul_le (π (M.horizon - k) (some s)) Finset.univ
        (M.optValueRem_nonneg hr (k + 1) s) (fun a _ ↦ hbranch a)

/-- When `M.reward ≥ 0`, any policy on `M.maskedMDP m` starting from `some s` has value at most
`M.optValue (fun x ↦ {a | m (x, a) = true}) t s`. -/
theorem randPolicyValue_maskedMDP_le_optValue (m : S × A → Bool)
    (π : ℕ → Option S → PMF A) (hr : ∀ s a, 0 ≤ M.reward s a) (t : ℕ) (s : S) :
    (M.maskedMDP m).randPolicyValue π t (some s) ≤
      M.optValue (fun x ↦ {a | m (x, a) = true}) t s := by
  simpa [randPolicyValue, optValue, maskedMDP_horizon] using
    M.randPolicyValueRem_maskedMDP_le_optValueRem m π hr (M.horizon + 1 - t) s

/-- Lifting a valid policy on `M` (playing only actions with `m (s, a) = true`) preserves its
value in `M.maskedMDP m`. -/
theorem randPolicyValueRem_maskedMDP_liftPolicy_eq (m : S × A → Bool) (a₀ : A)
    (π : ℕ → S → PMF A) (hπ : ∀ h s a, a ∈ (π h s).support → m (s, a) = true)
    (k : ℕ) (s : S) :
    (M.maskedMDP m).randPolicyValueRem (liftPolicy a₀ π) k (some s) =
      M.randPolicyValueRem π k s := by
  classical
  induction k generalizing s with
  | zero => simp
  | succ k ih =>
      rw [randPolicyValueRem_succ, randPolicyValueRem_succ]
      simp only [maskedMDP_horizon, liftPolicy_some]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      by_cases ha : a ∈ (π (M.horizon - k) s).support
      · have hm : m (s, a) = true := hπ (M.horizon - k) s a ha
        simp only [maskedMDP_reward_some, maskedMDP_transition_some, hm, ite_true]
        congr 2
        rw [sum_map_some_mul]
        simp_rw [ih]
      · have hp0 : π (M.horizon - k) s a = 0 := by simpa [PMF.mem_support_iff] using ha
        simp [hp0]

/-- Full-horizon lifted policy value identity on `M.maskedMDP m` for valid policies. -/
theorem randPolicyValue_maskedMDP_liftPolicy_eq (m : S × A → Bool) (a₀ : A)
    (π : ℕ → S → PMF A) (hπ : ∀ h s a, a ∈ (π h s).support → m (s, a) = true)
    (t : ℕ) (s : S) :
    (M.maskedMDP m).randPolicyValue (liftPolicy a₀ π) t (some s) = M.randPolicyValue π t s := by
  simpa [randPolicyValue, maskedMDP_horizon] using
    M.randPolicyValueRem_maskedMDP_liftPolicy_eq m a₀ π hπ (M.horizon + 1 - t) s

end MaskedProperties

end MaskedMDP

end FiniteHorizonMDP

section Witnesses

/-- Non-degenerate 2-state, 2-action, horizon-2 MDP witness showing `FiniteHorizonMDP` policy
evaluation, greedy optimality, and masked cemetery coupling are jointly inhabited with positive
optimal value and nonzero mask penalty. -/
private theorem exists_nontrivial_finiteHorizonMDP_witness :
    ∃ (M : FiniteHorizonMDP (Fin 2) (Fin 2)) (m : Fin 2 × Fin 2 → Bool)
      (π : ℕ → Option (Fin 2) → Fin 2),
      M.horizon = 2 ∧
      (∀ s a, 0 ≤ M.reward s a ∧ M.reward s a ≤ 1) ∧
      (M.maskedMDP m).detPolicyValue π 1 (some 0) = 0 ∧
      M.optValue (fun x ↦ {a | m (x, a) = true}) 1 0 = 2 ∧
      M.detPolicyValue (M.greedyDetPolicy (fun x ↦ {a | m (x, a) = true})) 1 0 = 2 := by
  let M : FiniteHorizonMDP (Fin 2) (Fin 2) :=
    { transition := fun _ _ ↦ PMF.pure 1
      reward := fun _ a ↦ if a = 0 then 1 else 0
      horizon := 2 }
  let m : Fin 2 × Fin 2 → Bool := fun (_, a) ↦ decide (a = 0)
  let π : ℕ → Option (Fin 2) → Fin 2 := fun _ _ ↦ 1
  have hopt1 : ∀ s : Fin 2, M.optValueRem (fun x ↦ {a | m (x, a) = true}) 1 s = 1 := fun s ↦ by
    have hflt : Finset.univ.filter (fun a : Fin 2 ↦ a ∈ {b | m (s, b) = true}) = {0} := by
      ext a; simp [m]
    have hne :
        (Finset.univ.filter (fun a : Fin 2 ↦ a ∈ {b | m (s, b) = true})).Nonempty := by
      rw [hflt]; exact Finset.singleton_nonempty 0
    rw [M.optValueRem_succ_eq_sup' (fun x ↦ {b | m (x, b) = true}) 0 hne]
    simp only [hflt, Finset.sup'_singleton, FiniteHorizonMDP.optValueRem_zero, mul_zero,
      Finset.sum_const_zero, add_zero]
    simp [M]
  have hopt10 : M.optValue (fun x ↦ {a | m (x, a) = true}) 1 0 = 2 := by
    rw [FiniteHorizonMDP.optValue_def]
    have hs : M.horizon + 1 - 1 = 2 := by rfl
    have hflt :
        Finset.univ.filter (fun a : Fin 2 ↦ a ∈ {b | m ((0 : Fin 2), b) = true}) = {0} := by
      ext a; simp [m]
    have hne :
        (Finset.univ.filter (fun a : Fin 2 ↦ a ∈ {b | m ((0 : Fin 2), b) = true})).Nonempty := by
      rw [hflt]; exact Finset.singleton_nonempty 0
    rw [hs, M.optValueRem_succ_eq_sup' (fun x ↦ {b | m (x, b) = true}) 1 hne]
    simp only [hflt, Finset.sup'_singleton]
    have hsum : ∑ s' : Fin 2, (M.transition 0 0 s').toReal *
        M.optValueRem (fun x ↦ {a | m (x, a) = true}) 1 s' = 1 := by
      simp [M, hopt1, PMF.pure_apply, apply_ite ENNReal.toReal]
    rw [hsum]
    norm_num [M]
  refine ⟨M, m, π, rfl, fun _ a ↦ by dsimp [M]; split_ifs <;> norm_num, ?_, hopt10, ?_⟩
  · simp [FiniteHorizonMDP.detPolicyValue, FiniteHorizonMDP.detPolicyValueRem, M, m, π,
      PMF.pure_apply, apply_ite ENNReal.toReal]
  · rw [M.detPolicyValue_greedyDetPolicy (fun x ↦ {a | m (x, a) = true})
      (fun _ ↦ ⟨0, by simp [m]⟩) 1 0]
    exact hopt10

/-- Strict separation witness under enlarging available action sets in `optValue`. -/
private theorem exists_nontrivial_finiteHorizonMDP_avail_strict_lt :
    ∃ (M : FiniteHorizonMDP (Fin 2) (Fin 2)) (avail₁ avail₂ : Fin 2 → Set (Fin 2)),
      (∀ s, avail₁ s ⊆ avail₂ s) ∧
      (∀ s a, 0 ≤ M.reward s a) ∧
      M.optValue avail₁ 1 0 < M.optValue avail₂ 1 0 := by
  let M : FiniteHorizonMDP (Fin 2) (Fin 2) :=
    { transition := fun _ _ ↦ PMF.pure 0
      reward := fun _ a ↦ if a = 0 then 0 else 1
      horizon := 1 }
  have hflt₁ : Finset.univ.filter (fun a : Fin 2 ↦ a ∈ ({0} : Set (Fin 2))) = {0} := by
    ext a; simp
  have hflt₂ : Finset.univ.filter (fun a : Fin 2 ↦ a ∈ (Set.univ : Set (Fin 2))) = Finset.univ := by
    ext a; simp
  have hne₁ : (Finset.univ.filter (fun a : Fin 2 ↦ a ∈ ({0} : Set (Fin 2)))).Nonempty := by
    rw [hflt₁]; exact Finset.singleton_nonempty 0
  have hne₂ : (Finset.univ.filter (fun a : Fin 2 ↦ a ∈ (Set.univ : Set (Fin 2)))).Nonempty := by
    rw [hflt₂]; exact Finset.univ_nonempty
  refine ⟨M, fun _ ↦ {0}, fun _ ↦ Set.univ, fun _ _ _ ↦ trivial,
    fun _ a ↦ by dsimp [M]; split_ifs <;> norm_num, ?_⟩
  rw [FiniteHorizonMDP.optValue_def, FiniteHorizonMDP.optValue_def]
  have hs : M.horizon + 1 - 1 = 1 := by rfl
  rw [hs, M.optValueRem_succ_eq_sup' (fun _ ↦ {0}) 0 hne₁,
    M.optValueRem_succ_eq_sup' (fun _ ↦ Set.univ) 0 hne₂]
  simp only [hflt₁, hflt₂, Finset.sup'_singleton, FiniteHorizonMDP.optValueRem_zero, mul_zero,
    Finset.sum_const_zero, add_zero]
  have h0 : M.reward 0 0 = 0 := by simp [M]
  have h1 : (1 : ℝ) ≤ Finset.univ.sup' Finset.univ_nonempty (fun a : Fin 2 ↦ M.reward 0 a) := by
    have : M.reward 0 1 = 1 := by simp [M]
    rw [← this]
    exact Finset.le_sup' (fun a : Fin 2 ↦ M.reward 0 a) (Finset.mem_univ 1)
  linarith

end Witnesses

end PaperLib.ProbabilityTheory
