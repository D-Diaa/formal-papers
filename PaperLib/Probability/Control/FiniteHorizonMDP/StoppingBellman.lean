module

public import PaperLib.Probability.Control.FiniteHorizonMDP.Coupling

import Mathlib.Tactic.Linarith
import Mathlib.Topology.Order.Basic
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Finite-Horizon MDPs: Mixed Control-Stopping Bellman Equation and Clearing Price

Mixed control-and-stopping Bellman dynamic programming for finite-horizon discrete Markov decision
processes on finite state and action spaces, trajectory-level equivalence, and clearing-price
characterization:

- **Stop and continuation sets** (`stopSet`, `contSet`, `stoppingAvail`): partition of actions into
  stopping actions `(s, a) ∈ T` and available continuation actions `a ∈ avail s \ stopSet T s`.
- **Mixed control-stopping Bellman optimality** (`stoppingValueRem`, `stoppingValue`,
  `stoppingValueLaw`): backward dynamic programming with stopping bonus `lam : ℝ`, upper bounds
  and nonnegativity, reduction to `optValue` at `lam = 0`, and domination over masked cemetery
  and constrained optimal values at `lam = M.horizon`.
- **Stopped policy evaluation and greedy attainment** (`stoppingPolicyValueRem`,
  `stoppingPolicyValue`, `stoppingPolicyValueLaw`, `greedyStoppingDetPolicy`): domination by
  `stoppingValue`, attainment by a deterministic greedy Markov policy, trajectory expectation
  representation via `stoppedRewardSum` and `hitProbLaw`, and decomposition into hitting bonus plus
  masked continuation value.
- **Regularity and clearing price** (`stoppingValueLaw_mono_lam`, `abs_stoppingValueLaw_sub_le`,
  `continuous_stoppingValueLaw`, `clearingPrice`): monotonicity and `1`-Lipschitz continuity in
  `lam`, attainment of the clearing threshold `clearingPrice`, positive hitting probability above
  the `lam = 0` threshold, and equivalence with the infimum regret-to-information ratio.

## Main declarations

- `PaperLib.ProbabilityTheory.FiniteHorizonMDP.stopSet`,
  `PaperLib.ProbabilityTheory.FiniteHorizonMDP.contSet`,
  `PaperLib.ProbabilityTheory.FiniteHorizonMDP.stoppingAvail`.
- `PaperLib.ProbabilityTheory.FiniteHorizonMDP.stoppingValueRem`,
  `PaperLib.ProbabilityTheory.FiniteHorizonMDP.stoppingValue`,
  `PaperLib.ProbabilityTheory.FiniteHorizonMDP.stoppingValueLaw`,
  `PaperLib.ProbabilityTheory.FiniteHorizonMDP.stoppingValueRem_zero_eq_optValueRem`,
  `PaperLib.ProbabilityTheory.FiniteHorizonMDP.randPolicyValueRem_maskedMDP_le_stoppingValueRem`,
  `PaperLib.ProbabilityTheory.FiniteHorizonMDP.optValueLaw_le_stoppingValueLaw_horizon`.
- `PaperLib.ProbabilityTheory.FiniteHorizonMDP.stoppingPolicyValueRem`,
  `PaperLib.ProbabilityTheory.FiniteHorizonMDP.stoppingPolicyValue`,
  `PaperLib.ProbabilityTheory.FiniteHorizonMDP.stoppingPolicyValueLaw`,
  `PaperLib.ProbabilityTheory.FiniteHorizonMDP.greedyStoppingDetPolicy`,
  `PaperLib.ProbabilityTheory.FiniteHorizonMDP.stoppingPolicyValue_greedyStoppingDetPolicy`,
  `PaperLib.ProbabilityTheory.FiniteHorizonMDP.stoppingPolicyValueRem_eq_sum_trajPMF`,
  `PaperLib.ProbabilityTheory.FiniteHorizonMDP.stoppingPolicyValueLaw_one_eq_sum_episodeTrajPMF`,
  and `stoppingPolicyValueLaw_one_le_hitProbLaw_add_maskedMDP` (in
  `PaperLib.ProbabilityTheory.FiniteHorizonMDP`).
- `PaperLib.ProbabilityTheory.FiniteHorizonMDP.stoppingValueLaw_mono_lam`,
  `PaperLib.ProbabilityTheory.FiniteHorizonMDP.abs_stoppingValueLaw_sub_le`,
  `PaperLib.ProbabilityTheory.FiniteHorizonMDP.continuous_stoppingValueLaw`,
  `PaperLib.ProbabilityTheory.FiniteHorizonMDP.clearingPrice`,
  `PaperLib.ProbabilityTheory.FiniteHorizonMDP.le_stoppingValueLaw_clearingPrice`,
  `PaperLib.ProbabilityTheory.FiniteHorizonMDP.hitProbLaw_pos_of_le_stoppingPolicyValueLaw`,
  `PaperLib.ProbabilityTheory.FiniteHorizonMDP.clearingPrice_eq_sInf_ratio`.

## References

- R. Bellman, *A Markovian Decision Process*, Indiana Univ. Math. J. 6 (1957), no. 4, 679–684,
  doi:10.1512/iumj.1957.6.56038.
- J. L. Snell, *Applications of Martingale System Theorems*, Trans. Amer. Math. Soc. 73 (1952),
  no. 2, 293–312, doi:10.1090/s0002-9947-1952-0050209-9.
- M. L. Puterman, *Markov Decision Processes: Discrete Stochastic Dynamic Programming*, Wiley
  (1994), doi:10.1002/9780470316887.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal

namespace PaperLib.ProbabilityTheory

namespace FiniteHorizonMDP

section StoppingActionSets

/-- Stopping action set at state `s` induced by target set `T : Set (S × A)`. -/
def stopSet {S A : Type*} (T : Set (S × A)) (s : S) : Set A :=
  {a | (s, a) ∈ T}

/-- Available continuation actions at state `s` outside the stopping set `T`. -/
def contSet {S A : Type*} (avail : S → Set A) (T : Set (S × A)) (s : S) : Set A :=
  {a ∈ avail s | (s, a) ∉ T}

/-- Combined stopping and continuation actions available at state `s`. -/
def stoppingAvail {S A : Type*} (avail : S → Set A) (T : Set (S × A)) (s : S) : Set A :=
  stopSet T s ∪ contSet avail T s

/-- Membership characterization for `stopSet`. -/
@[simp, grind =]
lemma mem_stopSet_iff {S A : Type*} (T : Set (S × A)) (s : S) (a : A) :
    a ∈ stopSet T s ↔ (s, a) ∈ T := by rfl

/-- Membership characterization for `contSet`. -/
@[grind =]
lemma mem_contSet_iff {S A : Type*} (avail : S → Set A) (T : Set (S × A)) (s : S) (a : A) :
    a ∈ contSet avail T s ↔ a ∈ avail s ∧ (s, a) ∉ T := by rfl

/-- Membership characterization for `stoppingAvail`. -/
@[simp, grind =]
lemma mem_stoppingAvail_iff {S A : Type*} (avail : S → Set A) (T : Set (S × A)) (s : S) (a : A) :
    a ∈ stoppingAvail avail T s ↔ (s, a) ∈ T ∨ a ∈ avail s := by
  simp only [stoppingAvail, Set.mem_union, mem_stopSet_iff, mem_contSet_iff]
  tauto

end StoppingActionSets

section StoppingBellman

variable {S A : Type*} [Fintype S] [Fintype A] (M : FiniteHorizonMDP S A)

/-- Remaining-steps mixed control-stopping Bellman optimal value with stopping bonus `lam` upon
entering `T` and continuation actions restricted to `contSet avail T`. -/
def stoppingValueRem (avail : S → Set A) (T : Set (S × A)) (lam : ℝ) : ℕ → S → ℝ
  | 0, _ => 0
  | k + 1, s => by
      classical
      let F := Finset.univ.filter (fun a : A ↦ a ∈ avail s ∧ (s, a) ∉ T)
      exact if ∃ a : A, (s, a) ∈ T then
        if hne : F.Nonempty then
          max lam (F.sup' hne (fun a ↦ M.reward s a +
            ∑ s' : S, (M.transition s a s').toReal * stoppingValueRem avail T lam k s'))
        else lam
      else
        if hne : F.Nonempty then
          F.sup' hne (fun a ↦ M.reward s a +
            ∑ s' : S, (M.transition s a s').toReal * stoppingValueRem avail T lam k s')
        else 0

/-- Definitional recursion for `stoppingValueRem`. -/
lemma stoppingValueRem_def (avail : S → Set A) (T : Set (S × A)) (lam : ℝ) (k : ℕ) (s : S) :
    M.stoppingValueRem avail T lam k s = match k with
      | 0 => 0
      | m + 1 => by
          classical
          let F := Finset.univ.filter (fun a : A ↦ a ∈ avail s ∧ (s, a) ∉ T)
          exact if ∃ a : A, (s, a) ∈ T then
            if hne : F.Nonempty then
              max lam (F.sup' hne (fun a ↦ M.reward s a +
                ∑ s' : S, (M.transition s a s').toReal * M.stoppingValueRem avail T lam m s'))
            else lam
          else
            if hne : F.Nonempty then
              F.sup' hne (fun a ↦ M.reward s a +
                ∑ s' : S, (M.transition s a s').toReal * M.stoppingValueRem avail T lam m s')
            else 0 := by
  cases k <;> rfl

/-- Zero remaining steps yield zero stopping optimal value. -/
@[simp, grind =]
lemma stoppingValueRem_zero (avail : S → Set A) (T : Set (S × A)) (lam : ℝ) (s : S) :
    M.stoppingValueRem avail T lam 0 s = 0 := by rfl

/-- Successor step of `stoppingValueRem`. -/
lemma stoppingValueRem_succ (avail : S → Set A) (T : Set (S × A)) (lam : ℝ) (k : ℕ) (s : S) :
    M.stoppingValueRem avail T lam (k + 1) s = by
      classical
      let F := Finset.univ.filter (fun a : A ↦ a ∈ avail s ∧ (s, a) ∉ T)
      exact if ∃ a : A, (s, a) ∈ T then
        if hne : F.Nonempty then
          max lam (F.sup' hne (fun a ↦ M.reward s a +
            ∑ s' : S, (M.transition s a s').toReal * M.stoppingValueRem avail T lam k s'))
        else lam
      else
        if hne : F.Nonempty then
          F.sup' hne (fun a ↦ M.reward s a +
            ∑ s' : S, (M.transition s a s').toReal * M.stoppingValueRem avail T lam k s')
        else 0 := by rfl

private lemma finset_sup'_congr {α : Type*} {s₁ s₂ : Finset α} (hs : s₁ = s₂)
    (h₁ : s₁.Nonempty) (h₂ : s₂.Nonempty) {f g : α → ℝ} (hfg : ∀ a ∈ s₁, f a = g a) :
    s₁.sup' h₁ f = s₂.sup' h₂ g := by
  subst hs
  refine le_antisymm ?_ ?_
  · exact Finset.sup'_le h₁ _ fun a ha ↦ (hfg a ha).le.trans (Finset.le_sup' g ha)
  · exact Finset.sup'_le h₂ _ fun a ha ↦ (hfg a ha).symm.le.trans (Finset.le_sup' f ha)

/-- Any continuation action `a ∈ avail s` outside `T` bounds `stoppingValueRem (k + 1)` from
below by its Bellman backup. -/
lemma le_stoppingValueRem_succ_of_mem_cont (avail : S → Set A) (T : Set (S × A)) (lam : ℝ)
    (k : ℕ) {s : S} {a : A} (hav : a ∈ avail s) (hnot : (s, a) ∉ T) :
    M.reward s a +
        ∑ s' : S, (M.transition s a s').toReal * M.stoppingValueRem avail T lam k s' ≤
      M.stoppingValueRem avail T lam (k + 1) s := by
  classical
  rw [stoppingValueRem_succ]
  have ha : a ∈ Finset.univ.filter (fun b : A ↦ b ∈ avail s ∧ (s, b) ∉ T) := by
    simp [hav, hnot]
  have hne : (Finset.univ.filter (fun b : A ↦ b ∈ avail s ∧ (s, b) ∉ T)).Nonempty := ⟨a, ha⟩
  let q : A → ℝ := fun b ↦ M.reward s b +
    ∑ s' : S, (M.transition s b s').toReal * M.stoppingValueRem avail T lam k s'
  have hle : q a ≤ (Finset.univ.filter (fun b : A ↦ b ∈ avail s ∧ (s, b) ∉ T)).sup' hne q :=
    Finset.le_sup' q ha
  by_cases hstop : ∃ b : A, (s, b) ∈ T <;> simp only [hstop, ite_true, ite_false]
  · split_ifs
    refine hle.trans (le_trans ?_ (le_max_right _ _))
    exact (finset_sup'_congr (f := q) rfl hne _ fun _ _ ↦ rfl).le
  · split_ifs
    exact hle.trans_eq (finset_sup'_congr rfl hne _ fun _ _ ↦ rfl)

/-- Any stopping action `(s, a) ∈ T` bounds `stoppingValueRem (k + 1)` from below by `lam`. -/
lemma le_stoppingValueRem_succ_of_mem_stop (avail : S → Set A) (T : Set (S × A)) (lam : ℝ)
    (k : ℕ) {s : S} {a : A} (hmem : (s, a) ∈ T) :
    lam ≤ M.stoppingValueRem avail T lam (k + 1) s := by
  classical
  rw [stoppingValueRem_succ]
  have hstop : ∃ b : A, (s, b) ∈ T := ⟨a, hmem⟩
  simp only [hstop, ite_true]
  split_ifs
  · exact le_max_left _ _
  · exact le_rfl

/-- Upper-bounding all stopping and continuation branches at a non-dead-end state bounds
`stoppingValueRem (k + 1)` from above. -/
lemma stoppingValueRem_succ_le_of_bounds (avail : S → Set A) (T : Set (S × A)) (lam : ℝ)
    (k : ℕ) {s : S} {B : ℝ}
    (hstop : ∀ a : A, (s, a) ∈ T → lam ≤ B)
    (hcont : ∀ a : A, a ∈ avail s → (s, a) ∉ T →
      M.reward s a +
        ∑ s' : S, (M.transition s a s').toReal * M.stoppingValueRem avail T lam k s' ≤ B)
    (hne : (∃ a : A, (s, a) ∈ T) ∨ (∃ a ∈ avail s, (s, a) ∉ T)) :
    M.stoppingValueRem avail T lam (k + 1) s ≤ B := by
  classical
  rw [stoppingValueRem_succ]
  by_cases hs : ∃ a : A, (s, a) ∈ T <;> simp only [hs, ite_true, ite_false]
  · obtain ⟨a, ha⟩ := hs
    split_ifs with hc
    · refine max_le (hstop a ha) (Finset.sup'_le hc _ fun b hb ↦ ?_)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
      exact hcont b hb.1 hb.2
    · exact hstop a ha
  · split_ifs with hc
    · refine Finset.sup'_le hc _ fun b hb ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
      exact hcont b hb.1 hb.2
    · exfalso
      rcases hne with hst | ⟨a, hav, hnot⟩
      · exact hs hst
      · exact hc ⟨a, by simp [hav, hnot]⟩

/-- At a dead-end state where neither stopping nor continuation actions exist, `stoppingValueRem`
at `k + 1` vanishes. -/
lemma stoppingValueRem_succ_eq_zero_of_empty (avail : S → Set A) (T : Set (S × A)) (lam : ℝ)
    (k : ℕ) {s : S} (hstop : ∀ a : A, (s, a) ∉ T)
    (hcont : ∀ a : A, a ∈ avail s → (s, a) ∈ T) :
    M.stoppingValueRem avail T lam (k + 1) s = 0 := by
  classical
  rw [stoppingValueRem_succ]
  have hs : ¬ ∃ a : A, (s, a) ∈ T := fun ⟨a, ha⟩ ↦ hstop a ha
  have hc : ¬ (Finset.univ.filter (fun a : A ↦ a ∈ avail s ∧ (s, a) ∉ T)).Nonempty := by
    rintro ⟨a, ha⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    exact ha.2 (hcont a ha.1)
  simp [hs, hc]

/-- Decidability-agnostic successor formula when both stopping and continuation actions exist. -/
lemma stoppingValueRem_succ_eq_max_of_nonempty (avail : S → Set A) (T : Set (S × A)) (lam : ℝ)
    (k : ℕ) {s : S} [DecidablePred (fun a : A ↦ a ∈ avail s ∧ (s, a) ∉ T)]
    (hstop : ∃ a : A, (s, a) ∈ T)
    (hcont : (Finset.univ.filter (fun a : A ↦ a ∈ avail s ∧ (s, a) ∉ T)).Nonempty) :
    M.stoppingValueRem avail T lam (k + 1) s =
      max lam ((Finset.univ.filter (fun a : A ↦ a ∈ avail s ∧ (s, a) ∉ T)).sup' hcont
        (fun a ↦ M.reward s a +
          ∑ s' : S, (M.transition s a s').toReal * M.stoppingValueRem avail T lam k s')) := by
  rw [stoppingValueRem_succ]
  simp only [hstop, ite_true]
  split_ifs with hc
  · congr 1
    exact finset_sup'_congr (Finset.filter_congr_decidable _ _ _) hc hcont fun _ _ ↦ rfl
  · exfalso
    obtain ⟨a, ha⟩ := hcont
    exact hc ⟨a, by simpa using ha⟩

/-- Successor formula when stopping actions exist but continuation actions are empty. -/
lemma stoppingValueRem_succ_eq_lam_of_stop_only (avail : S → Set A) (T : Set (S × A)) (lam : ℝ)
    (k : ℕ) {s : S} (hstop : ∃ a : A, (s, a) ∈ T)
    (hcont : ∀ a : A, a ∈ avail s → (s, a) ∈ T) :
    M.stoppingValueRem avail T lam (k + 1) s = lam := by
  classical
  rw [stoppingValueRem_succ]
  have hc : ¬ (Finset.univ.filter (fun a : A ↦ a ∈ avail s ∧ (s, a) ∉ T)).Nonempty := by
    rintro ⟨a, ha⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    exact ha.2 (hcont a ha.1)
  simp [hstop, hc]

/-- Decidability-agnostic successor formula when only continuation actions exist. -/
lemma stoppingValueRem_succ_eq_sup'_of_cont_only (avail : S → Set A) (T : Set (S × A)) (lam : ℝ)
    (k : ℕ) {s : S} [DecidablePred (fun a : A ↦ a ∈ avail s ∧ (s, a) ∉ T)]
    (hstop : ∀ a : A, (s, a) ∉ T)
    (hcont : (Finset.univ.filter (fun a : A ↦ a ∈ avail s ∧ (s, a) ∉ T)).Nonempty) :
    M.stoppingValueRem avail T lam (k + 1) s =
      (Finset.univ.filter (fun a : A ↦ a ∈ avail s ∧ (s, a) ∉ T)).sup' hcont
        (fun a ↦ M.reward s a +
          ∑ s' : S, (M.transition s a s').toReal * M.stoppingValueRem avail T lam k s') := by
  rw [stoppingValueRem_succ]
  have hs : ¬ ∃ a : A, (s, a) ∈ T := fun ⟨a, ha⟩ ↦ hstop a ha
  simp only [hs, ite_false]
  split_ifs with hc
  · exact finset_sup'_congr (Finset.filter_congr_decidable _ _ _) hc hcont fun _ _ ↦ rfl
  · exfalso
    obtain ⟨a, ha⟩ := hcont
    exact hc ⟨a, by simpa using ha⟩

/-- Mixed control-stopping Bellman optimal value `V_stop^λ(t, s)` from step `t` through
`M.horizon`. -/
def stoppingValue (avail : S → Set A) (T : Set (S × A)) (lam : ℝ) (t : ℕ) (s : S) : ℝ :=
  M.stoppingValueRem avail T lam (M.horizon + 1 - t) s

/-- Definitional formula for `stoppingValue`. -/
lemma stoppingValue_def (avail : S → Set A) (T : Set (S × A)) (lam : ℝ) (t : ℕ) (s : S) :
    M.stoppingValue avail T lam t s = M.stoppingValueRem avail T lam (M.horizon + 1 - t) s := by
  rfl

/-- Terminal boundary condition `V_stop^λ(H + 1, s) = 0`. -/
@[simp, grind =]
lemma stoppingValue_terminal (avail : S → Set A) (T : Set (S × A)) (lam : ℝ) (s : S) :
    M.stoppingValue avail T lam (M.horizon + 1) s = 0 := by
  simp [stoppingValue]

/-- Initial-distribution mixed control-stopping optimal value `V_stop^λ(t, ρ)`. -/
def stoppingValueLaw (avail : S → Set A) (T : Set (S × A)) (lam : ℝ) (t : ℕ) (ρ : PMF S) : ℝ :=
  ∑ s : S, (ρ s).toReal * M.stoppingValue avail T lam t s

/-- Definitional formula for `stoppingValueLaw`. -/
lemma stoppingValueLaw_def (avail : S → Set A) (T : Set (S × A)) (lam : ℝ) (t : ℕ)
    (ρ : PMF S) :
    M.stoppingValueLaw avail T lam t ρ =
      ∑ s : S, (ρ s).toReal * M.stoppingValue avail T lam t s := by rfl

/-- `stoppingValueLaw` evaluated on a Dirac initial state `PMF.pure s`. -/
@[simp, grind =]
lemma stoppingValueLaw_pure (avail : S → Set A) (T : Set (S × A)) (lam : ℝ) (t : ℕ) (s : S) :
    M.stoppingValueLaw avail T lam t (PMF.pure s) = M.stoppingValue avail T lam t s := by
  classical
  simp [stoppingValueLaw, PMF.pure_apply, apply_ite ENNReal.toReal]

/-- Nonnegativity of `stoppingValueRem` when `0 ≤ lam` and `0 ≤ M.reward`. -/
lemma stoppingValueRem_nonneg {avail : S → Set A} {T : Set (S × A)} {lam : ℝ}
    (hlam : 0 ≤ lam) (hr : ∀ s a, 0 ≤ M.reward s a) (k : ℕ) (s : S) :
    0 ≤ M.stoppingValueRem avail T lam k s := by
  induction k generalizing s with
  | zero => simp
  | succ k ih =>
      by_cases hs : ∃ a : A, (s, a) ∈ T
      · obtain ⟨a, ha⟩ := hs
        exact hlam.trans (M.le_stoppingValueRem_succ_of_mem_stop avail T lam k ha)
      · by_cases hc : ∃ a ∈ avail s, (s, a) ∉ T
        · obtain ⟨a, hav, hnot⟩ := hc
          have ha0 : 0 ≤ M.reward s a +
              ∑ s' : S, (M.transition s a s').toReal * M.stoppingValueRem avail T lam k s' :=
            add_nonneg (hr s a) (Finset.sum_nonneg fun s' _ ↦
              mul_nonneg ENNReal.toReal_nonneg (ih s'))
          exact ha0.trans (M.le_stoppingValueRem_succ_of_mem_cont avail T lam k hav hnot)
        · push Not at hs hc
          rw [M.stoppingValueRem_succ_eq_zero_of_empty avail T lam k hs hc]

/-- Nonnegativity of `stoppingValue` when `0 ≤ lam` and `0 ≤ M.reward`. -/
lemma stoppingValue_nonneg {avail : S → Set A} {T : Set (S × A)} {lam : ℝ}
    (hlam : 0 ≤ lam) (hr : ∀ s a, 0 ≤ M.reward s a) (t : ℕ) (s : S) :
    0 ≤ M.stoppingValue avail T lam t s :=
  M.stoppingValueRem_nonneg hlam hr _ s

/-- Nonnegativity of `stoppingValueLaw` when `0 ≤ lam` and `0 ≤ M.reward`. -/
lemma stoppingValueLaw_nonneg {avail : S → Set A} {T : Set (S × A)} {lam : ℝ}
    (hlam : 0 ≤ lam) (hr : ∀ s a, 0 ≤ M.reward s a) (t : ℕ) (ρ : PMF S) :
    0 ≤ M.stoppingValueLaw avail T lam t ρ :=
  Finset.sum_nonneg fun s _ ↦
    mul_nonneg ENNReal.toReal_nonneg (M.stoppingValue_nonneg hlam hr t s)

/-- Upper bound `M.stoppingValueRem avail T lam k s ≤ k + max lam 0` when `M.reward ≤ 1`. -/
lemma stoppingValueRem_le {avail : S → Set A} {T : Set (S × A)} {lam : ℝ}
    (hr1 : ∀ s a, M.reward s a ≤ 1) (k : ℕ) (s : S) :
    M.stoppingValueRem avail T lam k s ≤ (k : ℝ) + max lam 0 := by
  induction k generalizing s with
  | zero => simp
  | succ k ih =>
      have hB0 : 0 ≤ (k : ℝ) + max lam 0 := add_nonneg (Nat.cast_nonneg k) (le_max_right _ _)
      by_cases hne : (∃ a : A, (s, a) ∈ T) ∨ (∃ a ∈ avail s, (s, a) ∉ T)
      · refine M.stoppingValueRem_succ_le_of_bounds avail T lam k ?_ ?_ hne
        · intro a _
          have h1 : lam ≤ max lam 0 := le_max_left _ _
          push_cast; linarith
        · intro a _ _
          have hsum : ∑ s' : S, (M.transition s a s').toReal *
              M.stoppingValueRem avail T lam k s' ≤ (k : ℝ) + max lam 0 := by
            simpa using PMF.sum_toReal_mul_le (M.transition s a) Finset.univ hB0
              fun s' _ ↦ ih s'
          push_cast; linarith [hr1 s a]
      · push Not at hne
        rw [M.stoppingValueRem_succ_eq_zero_of_empty avail T lam k hne.1 hne.2]
        push_cast; linarith [le_max_right lam 0]

/-- At `lam = 0` with nonnegative rewards, `stoppingValueRem` coincides with `optValueRem` on
`contSet avail T`. -/
theorem stoppingValueRem_zero_eq_optValueRem (avail : S → Set A) (T : Set (S × A))
    (hr : ∀ s a, 0 ≤ M.reward s a) (k : ℕ) (s : S) :
    M.stoppingValueRem avail T 0 k s = M.optValueRem (contSet avail T) k s := by
  classical
  induction k generalizing s with
  | zero => simp
  | succ k ih =>
      rw [stoppingValueRem_succ, optValueRem_succ]
      have hflt : Finset.univ.filter (fun a : A ↦ a ∈ avail s ∧ (s, a) ∉ T) =
          Finset.univ.filter (fun a : A ↦ a ∈ contSet avail T s) := by
        ext a; simp only [mem_contSet_iff, Finset.mem_filter, Finset.mem_univ, true_and]
      simp_rw [ih]
      by_cases hstop : ∃ a : A, (s, a) ∈ T <;> simp only [hstop, ite_true, ite_false]
      · by_cases hne₁ : (Finset.univ.filter (fun a : A ↦ a ∈ avail s ∧ (s, a) ∉ T)).Nonempty
        · have hne₂ : (Finset.univ.filter (fun a : A ↦ a ∈ contSet avail T s)).Nonempty :=
            hflt ▸ hne₁
          split_ifs
          have hsup_eq : (Finset.univ.filter (fun a : A ↦ a ∈ avail s ∧ (s, a) ∉ T)).sup' hne₁
              (fun a ↦ M.reward s a + ∑ s' : S, (M.transition s a s').toReal *
                M.optValueRem (contSet avail T) k s') =
              (Finset.univ.filter (fun a : A ↦ a ∈ contSet avail T s)).sup' hne₂
              (fun a ↦ M.reward s a + ∑ s' : S, (M.transition s a s').toReal *
                M.optValueRem (contSet avail T) k s') :=
            finset_sup'_congr hflt hne₁ hne₂ fun _ _ ↦ rfl
          rw [hsup_eq, max_eq_right]
          obtain ⟨a, ha⟩ := hne₂
          have ha0 : 0 ≤ M.reward s a + ∑ s' : S, (M.transition s a s').toReal *
              M.optValueRem (contSet avail T) k s' :=
            add_nonneg (hr s a) (Finset.sum_nonneg fun s' _ ↦
              mul_nonneg ENNReal.toReal_nonneg (M.optValueRem_nonneg hr k s'))
          exact ha0.trans (Finset.le_sup' (fun b ↦ M.reward s b + ∑ s' : S,
            (M.transition s b s').toReal * M.optValueRem (contSet avail T) k s') ha)
        · have hne₂ : ¬ (Finset.univ.filter (fun a : A ↦ a ∈ contSet avail T s)).Nonempty := by
            rwa [← hflt]
          split_ifs
          rfl
      · by_cases hne₁ : (Finset.univ.filter (fun a : A ↦ a ∈ avail s ∧ (s, a) ∉ T)).Nonempty
        · have hne₂ : (Finset.univ.filter (fun a : A ↦ a ∈ contSet avail T s)).Nonempty :=
            hflt ▸ hne₁
          split_ifs
          exact finset_sup'_congr hflt hne₁ hne₂ fun _ _ ↦ rfl
        · have hne₂ : ¬ (Finset.univ.filter (fun a : A ↦ a ∈ contSet avail T s)).Nonempty := by
            rwa [← hflt]
          split_ifs
          rfl

/-- At `lam = 0` with nonnegative rewards, `stoppingValue` coincides with `optValue` on
`contSet avail T`. -/
theorem stoppingValue_zero_eq_optValue (avail : S → Set A) (T : Set (S × A))
    (hr : ∀ s a, 0 ≤ M.reward s a) (t : ℕ) (s : S) :
    M.stoppingValue avail T 0 t s = M.optValue (contSet avail T) t s := by
  rw [stoppingValue_def, optValue_def]
  exact M.stoppingValueRem_zero_eq_optValueRem avail T hr _ s

/-- At `lam = 0` with nonnegative rewards, `stoppingValueLaw` coincides with `optValueLaw` on
`contSet avail T`. -/
theorem stoppingValueLaw_zero_eq_optValueLaw (avail : S → Set A) (T : Set (S × A))
    (hr : ∀ s a, 0 ≤ M.reward s a) (t : ℕ) (ρ : PMF S) :
    M.stoppingValueLaw avail T 0 t ρ = M.optValueLaw (contSet avail T) t ρ := by
  simp only [stoppingValueLaw_def, optValueLaw_def]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [M.stoppingValue_zero_eq_optValue avail T hr t s]

private lemma sum_map_some_mul (μ : PMF S) (f : Option S → ℝ) :
    ∑ os : Option S, (μ.map some os).toReal * f os =
      ∑ s : S, (μ s).toReal * f (some s) := by
  classical
  rw [Fintype.sum_option]
  have hnone : (μ.map some none).toReal = 0 := by rw [PMF.map_apply]; simp
  have hsome (s : S) : (μ.map some (some s)).toReal = (μ s).toReal := by
    rw [PMF.map_apply]
    have h1 : (∑' x : S, if (some s : Option S) = some x then μ x else 0) = μ s := by
      rw [tsum_fintype]; simp
    convert congrArg ENNReal.toReal h1
  simp_rw [hnone, zero_mul, zero_add, hsome]

/-- On a `[0, 1]`-bounded MDP, any policy in `M.maskedMDP m` whose valid actions lie in
`avail ∪ T` has value bounded by `M.stoppingValueRem avail T lam k s` whenever `k ≤ lam`. -/
theorem randPolicyValueRem_maskedMDP_le_stoppingValueRem (avail : S → Set A)
    (T : Set (S × A)) (m : S × A → Bool)
    (hm : ∀ x a, m (x, a) = true → a ∈ avail x ∨ (x, a) ∈ T)
    (hr0 : ∀ x a, 0 ≤ M.reward x a) (hr1 : ∀ x a, M.reward x a ≤ 1)
    (π : ℕ → Option S → PMF A) {lam : ℝ} :
    ∀ (k : ℕ), (k : ℝ) ≤ lam → ∀ (s : S),
      (M.maskedMDP m).randPolicyValueRem π k (some s) ≤
        M.stoppingValueRem avail T lam k s := by
  intro k hk
  induction k with
  | zero => intro s; simp
  | succ k ih =>
      intro s
      have hk_le : (k : ℝ) ≤ lam :=
        (show (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) from by exact_mod_cast Nat.le_succ k).trans hk
      have hlam0 : 0 ≤ lam := (Nat.cast_nonneg (k + 1)).trans hk
      rw [randPolicyValueRem_succ]
      have hbranch : ∀ a : A, (M.maskedMDP m).reward (some s) a +
          ∑ os' : Option S, ((M.maskedMDP m).transition (some s) a os').toReal *
            (M.maskedMDP m).randPolicyValueRem π k os' ≤
          M.stoppingValueRem avail T lam (k + 1) s := fun a ↦ by
        rw [maskedMDP_reward_some, maskedMDP_transition_some]
        by_cases hma : m (s, a) = true
        · simp only [hma, ite_true, sum_map_some_mul]
          by_cases hmem : (s, a) ∈ T
          · have hsum : ∑ s' : S, (M.transition s a s').toReal *
                (M.maskedMDP m).randPolicyValueRem π k (some s') ≤ k := by
              simpa using PMF.sum_toReal_mul_le (M.transition s a) Finset.univ
                (Nat.cast_nonneg k)
                fun s' _ ↦ M.randPolicyValueRem_maskedMDP_le m π hr1 k (some s')
            have hle_k1 : M.reward s a + ∑ s' : S, (M.transition s a s').toReal *
                (M.maskedMDP m).randPolicyValueRem π k (some s') ≤ ((k + 1 : ℕ) : ℝ) := by
              push_cast; linarith [hr1 s a]
            exact (hle_k1.trans hk).trans
              (M.le_stoppingValueRem_succ_of_mem_stop avail T lam k hmem)
          · have hav : a ∈ avail s := (hm s a hma).resolve_right hmem
            have hstep : M.reward s a + ∑ s' : S, (M.transition s a s').toReal *
                (M.maskedMDP m).randPolicyValueRem π k (some s') ≤
                M.reward s a + ∑ s' : S, (M.transition s a s').toReal *
                  M.stoppingValueRem avail T lam k s' := by
              gcongr with s'; exact ih hk_le s'
            exact hstep.trans (M.le_stoppingValueRem_succ_of_mem_cont avail T lam k hav hmem)
        · simp only [hma, Bool.false_eq_true, ite_false, zero_add]
          have hsum0 : ∑ os' : Option S, ((PMF.pure (none : Option S)) os').toReal *
              (M.maskedMDP m).randPolicyValueRem π k os' = 0 := by
            classical
            simp [PMF.pure_apply, apply_ite ENNReal.toReal]
          rw [hsum0]
          exact M.stoppingValueRem_nonneg hlam0 hr0 (k + 1) s
      simpa using PMF.sum_toReal_mul_le (π (M.horizon - k) (some s)) Finset.univ
        (M.stoppingValueRem_nonneg hlam0 hr0 (k + 1) s) (fun a _ ↦ hbranch a)

/-- Direct remaining-steps comparison between constrained `optValueRem` on a mask and
`stoppingValueRem` when `k ≤ lam`. -/
theorem optValueRem_le_stoppingValueRem (avail : S → Set A) (T : Set (S × A))
    (m : S × A → Bool) (hm : ∀ x a, m (x, a) = true → a ∈ avail x ∨ (x, a) ∈ T)
    (hr0 : ∀ x a, 0 ≤ M.reward x a) (hr1 : ∀ x a, M.reward x a ≤ 1) {lam : ℝ} :
    ∀ (k : ℕ), (k : ℝ) ≤ lam → ∀ (s : S),
      M.optValueRem (fun x ↦ {a | m (x, a) = true}) k s ≤
        M.stoppingValueRem avail T lam k s := by
  classical
  intro k hk
  induction k with
  | zero => intro s; simp
  | succ k ih =>
      intro s
      have hk_le : (k : ℝ) ≤ lam :=
        (show (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) from by exact_mod_cast Nat.le_succ k).trans hk
      have hlam0 : 0 ≤ lam := (Nat.cast_nonneg (k + 1)).trans hk
      by_cases hne : ({a : A | m (s, a) = true}).Nonempty
      · have hne_f : (Finset.univ.filter (fun a : A ↦ a ∈ {b | m (s, b) = true})).Nonempty := by
          obtain ⟨a, ha⟩ := hne; exact ⟨a, by simpa using ha⟩
        rw [M.optValueRem_succ_eq_sup' (fun x ↦ {a | m (x, a) = true}) k hne_f]
        refine Finset.sup'_le hne_f _ fun a ha ↦ ?_
        have hma : m (s, a) = true := by simpa using ha
        by_cases hstop : (s, a) ∈ T
        · have hsum : ∑ s' : S, (M.transition s a s').toReal *
              M.optValueRem (fun x ↦ {b | m (x, b) = true}) k s' ≤ k := by
            simpa using PMF.sum_toReal_mul_le (M.transition s a) Finset.univ
              (Nat.cast_nonneg k) fun s' _ ↦ M.optValueRem_le hr1 k s'
          have hle_k1 : M.reward s a + ∑ s' : S, (M.transition s a s').toReal *
              M.optValueRem (fun x ↦ {b | m (x, b) = true}) k s' ≤ ((k + 1 : ℕ) : ℝ) := by
            push_cast; linarith [hr1 s a]
          exact (hle_k1.trans hk).trans (M.le_stoppingValueRem_succ_of_mem_stop avail T lam k hstop)
        · have hav : a ∈ avail s := (hm s a hma).resolve_right hstop
          have hstep : M.reward s a + ∑ s' : S, (M.transition s a s').toReal *
              M.optValueRem (fun x ↦ {b | m (x, b) = true}) k s' ≤
              M.reward s a + ∑ s' : S, (M.transition s a s').toReal *
                M.stoppingValueRem avail T lam k s' := by
            gcongr with s'; exact ih hk_le s'
          exact hstep.trans (M.le_stoppingValueRem_succ_of_mem_cont avail T lam k hav hstop)
      · rw [M.optValueRem_succ_eq_zero (fun x ↦ {a | m (x, a) = true}) k hne]
        exact M.stoppingValueRem_nonneg hlam0 hr0 (k + 1) s

/-- Full-horizon initial-law bound `optValueLaw ≤ stoppingValueLaw` at stopping bonus `M.horizon`
for any mask contained in `avail ∪ T`. -/
theorem optValueLaw_le_stoppingValueLaw_horizon (avail : S → Set A) (T : Set (S × A))
    (m : S × A → Bool) (hm : ∀ x a, m (x, a) = true → a ∈ avail x ∨ (x, a) ∈ T)
    (hr0 : ∀ x a, 0 ≤ M.reward x a) (hr1 : ∀ x a, M.reward x a ≤ 1) (ρ : PMF S) :
    M.optValueLaw (fun x ↦ {a | m (x, a) = true}) 1 ρ ≤
      M.stoppingValueLaw avail T M.horizon 1 ρ := by
  rw [optValueLaw_def, stoppingValueLaw_def]
  refine Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  simpa [optValue_def, stoppingValue_def] using
    M.optValueRem_le_stoppingValueRem avail T m hm hr0 hr1 M.horizon le_rfl s

end StoppingBellman

section StoppingPolicy

variable {S A : Type*} [Fintype S] [Fintype A] (M : FiniteHorizonMDP S A)

/-- Remaining-steps stopped policy value functional under stopping target `T`, stopping bonus
`lam`, and continuation availability `avail`, zeroing out inadmissible actions. -/
def stoppingPolicyValueRem (avail : S → Set A) (T : Set (S × A)) (lam : ℝ)
    (π : ℕ → S → PMF A) : ℕ → S → ℝ
  | 0, _ => 0
  | k + 1, s => by
      classical
      exact ∑ a : A, (π (M.horizon - k) s a).toReal *
        if (s, a) ∈ T then lam
        else if a ∈ avail s then M.reward s a +
          ∑ s' : S, (M.transition s a s').toReal * stoppingPolicyValueRem avail T lam π k s'
        else 0

/-- Definitional recursion for `stoppingPolicyValueRem`. -/
lemma stoppingPolicyValueRem_def (avail : S → Set A) (T : Set (S × A)) (lam : ℝ)
    (π : ℕ → S → PMF A) (k : ℕ) (s : S) :
    M.stoppingPolicyValueRem avail T lam π k s = match k with
      | 0 => 0
      | m + 1 => by
          classical
          exact ∑ a : A, (π (M.horizon - m) s a).toReal *
            if (s, a) ∈ T then lam
            else if a ∈ avail s then M.reward s a +
              ∑ s' : S, (M.transition s a s').toReal *
                M.stoppingPolicyValueRem avail T lam π m s'
            else 0 := by
  cases k <;> rfl

/-- Zero remaining steps yield zero stopped policy value. -/
@[simp, grind =]
lemma stoppingPolicyValueRem_zero (avail : S → Set A) (T : Set (S × A)) (lam : ℝ)
    (π : ℕ → S → PMF A) (s : S) :
    M.stoppingPolicyValueRem avail T lam π 0 s = 0 := by rfl

/-- Successor step of `stoppingPolicyValueRem`. -/
@[simp, grind =]
lemma stoppingPolicyValueRem_succ (avail : S → Set A) (T : Set (S × A)) (lam : ℝ)
    (π : ℕ → S → PMF A) (k : ℕ) (s : S) :
    M.stoppingPolicyValueRem avail T lam π (k + 1) s = by
      classical
      exact ∑ a : A, (π (M.horizon - k) s a).toReal *
        if (s, a) ∈ T then lam
        else if a ∈ avail s then M.reward s a +
          ∑ s' : S, (M.transition s a s').toReal *
            M.stoppingPolicyValueRem avail T lam π k s'
        else 0 := by rfl

/-- Stopped policy value `J_stop^λ(π, t, s)` from step `t` through `M.horizon`. -/
def stoppingPolicyValue (avail : S → Set A) (T : Set (S × A)) (lam : ℝ)
    (π : ℕ → S → PMF A) (t : ℕ) (s : S) : ℝ :=
  M.stoppingPolicyValueRem avail T lam π (M.horizon + 1 - t) s

/-- Definitional formula for `stoppingPolicyValue`. -/
lemma stoppingPolicyValue_def (avail : S → Set A) (T : Set (S × A)) (lam : ℝ)
    (π : ℕ → S → PMF A) (t : ℕ) (s : S) :
    M.stoppingPolicyValue avail T lam π t s =
      M.stoppingPolicyValueRem avail T lam π (M.horizon + 1 - t) s := by rfl

/-- Terminal boundary condition `J_stop^λ(π, H + 1, s) = 0`. -/
@[simp, grind =]
lemma stoppingPolicyValue_terminal (avail : S → Set A) (T : Set (S × A)) (lam : ℝ)
    (π : ℕ → S → PMF A) (s : S) :
    M.stoppingPolicyValue avail T lam π (M.horizon + 1) s = 0 := by
  simp [stoppingPolicyValue]

/-- One-step Bellman evaluation equation for `stoppingPolicyValue` at `t ≤ M.horizon`. -/
lemma stoppingPolicyValue_step (avail : S → Set A) (T : Set (S × A)) (lam : ℝ)
    (π : ℕ → S → PMF A) {t : ℕ} (ht : t ≤ M.horizon) (s : S) :
    M.stoppingPolicyValue avail T lam π t s = by
      classical
      exact ∑ a : A, (π t s a).toReal *
        if (s, a) ∈ T then lam
        else if a ∈ avail s then M.reward s a +
          ∑ s' : S, (M.transition s a s').toReal *
            M.stoppingPolicyValue avail T lam π (t + 1) s'
        else 0 := by
  have hk : M.horizon + 1 - t = (M.horizon - t) + 1 := by omega
  have hh : M.horizon - (M.horizon - t) = t := by omega
  have hk' : M.horizon + 1 - (t + 1) = M.horizon - t := by omega
  rw [stoppingPolicyValue, hk, stoppingPolicyValueRem_succ, hh]
  simp [stoppingPolicyValue, hk']

/-- Initial-distribution stopped policy value `J_stop^λ(π, t, ρ)`. -/
def stoppingPolicyValueLaw (avail : S → Set A) (T : Set (S × A)) (lam : ℝ)
    (π : ℕ → S → PMF A) (t : ℕ) (ρ : PMF S) : ℝ :=
  ∑ s : S, (ρ s).toReal * M.stoppingPolicyValue avail T lam π t s

/-- Definitional formula for `stoppingPolicyValueLaw`. -/
lemma stoppingPolicyValueLaw_def (avail : S → Set A) (T : Set (S × A)) (lam : ℝ)
    (π : ℕ → S → PMF A) (t : ℕ) (ρ : PMF S) :
    M.stoppingPolicyValueLaw avail T lam π t ρ =
      ∑ s : S, (ρ s).toReal * M.stoppingPolicyValue avail T lam π t s := by rfl

/-- `stoppingPolicyValueLaw` evaluated on a Dirac initial state `PMF.pure s`. -/
@[simp, grind =]
lemma stoppingPolicyValueLaw_pure_state (avail : S → Set A) (T : Set (S × A)) (lam : ℝ)
    (π : ℕ → S → PMF A) (t : ℕ) (s : S) :
    M.stoppingPolicyValueLaw avail T lam π t (PMF.pure s) =
      M.stoppingPolicyValue avail T lam π t s := by
  classical
  simp [stoppingPolicyValueLaw, PMF.pure_apply, apply_ite ENNReal.toReal]

/-- Remaining-steps Bellman dominance: any policy supported in `stoppingAvail avail T` has
stopped value at most `stoppingValueRem`. -/
theorem stoppingPolicyValueRem_le_stoppingValueRem (avail : S → Set A) (T : Set (S × A))
    (lam : ℝ) (π : ℕ → S → PMF A)
    (hπ : ∀ h s a, a ∈ (π h s).support → (s, a) ∈ T ∨ a ∈ avail s) (k : ℕ) (s : S) :
    M.stoppingPolicyValueRem avail T lam π k s ≤ M.stoppingValueRem avail T lam k s := by
  classical
  induction k generalizing s with
  | zero => simp
  | succ k ih =>
      rw [stoppingPolicyValueRem_succ]
      calc
        ∑ a : A, (π (M.horizon - k) s a).toReal *
            (if (s, a) ∈ T then lam
            else if a ∈ avail s then M.reward s a +
              ∑ s' : S, (M.transition s a s').toReal *
                M.stoppingPolicyValueRem avail T lam π k s'
            else 0)
          ≤ ∑ a : A, (π (M.horizon - k) s a).toReal *
              M.stoppingValueRem avail T lam (k + 1) s := by
              refine Finset.sum_le_sum fun a _ ↦ ?_
              by_cases ha : a ∈ (π (M.horizon - k) s).support
              · refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
                by_cases hstop : (s, a) ∈ T
                · simp only [hstop, ite_true]
                  exact M.le_stoppingValueRem_succ_of_mem_stop avail T lam k hstop
                · have hav : a ∈ avail s := (hπ (M.horizon - k) s a ha).resolve_left hstop
                  simp only [hstop, ite_false, hav, ite_true]
                  have hstep : M.reward s a + ∑ s' : S, (M.transition s a s').toReal *
                        M.stoppingPolicyValueRem avail T lam π k s' ≤
                      M.reward s a + ∑ s' : S, (M.transition s a s').toReal *
                        M.stoppingValueRem avail T lam k s' := by
                    gcongr with s'; exact ih s'
                  exact hstep.trans
                    (M.le_stoppingValueRem_succ_of_mem_cont avail T lam k hav hstop)
              · have hp0 : π (M.horizon - k) s a = 0 := by simpa [PMF.mem_support_iff] using ha
                simp [hp0]
        _ = M.stoppingValueRem avail T lam (k + 1) s := by
              rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]

/-- Full-horizon Bellman dominance for `stoppingPolicyValue` over policies supported in
`stoppingAvail avail T`. -/
theorem stoppingPolicyValue_le_stoppingValue (avail : S → Set A) (T : Set (S × A))
    (lam : ℝ) (π : ℕ → S → PMF A)
    (hπ : ∀ h s a, a ∈ (π h s).support → (s, a) ∈ T ∨ a ∈ avail s) (t : ℕ) (s : S) :
    M.stoppingPolicyValue avail T lam π t s ≤ M.stoppingValue avail T lam t s :=
  M.stoppingPolicyValueRem_le_stoppingValueRem avail T lam π hπ _ s

/-- Initial-law Bellman dominance for `stoppingPolicyValueLaw` over policies supported in
`stoppingAvail avail T`. -/
theorem stoppingPolicyValueLaw_le_stoppingValueLaw (avail : S → Set A) (T : Set (S × A))
    (lam : ℝ) (π : ℕ → S → PMF A)
    (hπ : ∀ h s a, a ∈ (π h s).support → (s, a) ∈ T ∨ a ∈ avail s) (t : ℕ) (ρ : PMF S) :
    M.stoppingPolicyValueLaw avail T lam π t ρ ≤ M.stoppingValueLaw avail T lam t ρ :=
  Finset.sum_le_sum fun s _ ↦
    mul_le_mul_of_nonneg_left
      (M.stoppingPolicyValue_le_stoppingValue avail T lam π hπ t s) ENNReal.toReal_nonneg

/-- Greedy deterministic Markov policy for the mixed control-stopping Bellman equation. -/
def greedyStoppingDetPolicy [Nonempty A] (avail : S → Set A) (T : Set (S × A)) (lam : ℝ)
    (h : ℕ) (s : S) : A := by
  classical
  let F := Finset.univ.filter (fun a : A ↦ a ∈ avail s ∧ (s, a) ∉ T)
  let q : A → ℝ := fun a ↦ M.reward s a +
    ∑ s' : S, (M.transition s a s').toReal * M.stoppingValue avail T lam (h + 1) s'
  exact if hs : ∃ a : A, (s, a) ∈ T then
    if hne : F.Nonempty then
      if F.sup' hne q ≤ lam then hs.choose
      else (F.exists_mem_eq_sup' hne q).choose
    else hs.choose
  else
    if hne : F.Nonempty then (F.exists_mem_eq_sup' hne q).choose
    else Classical.arbitrary A

private lemma greedyStoppingDetPolicy_spec [Nonempty A] (avail : S → Set A) (T : Set (S × A))
    (lam : ℝ) (h : ℕ) (s : S)
    (hnonempty : (∃ a, (s, a) ∈ T) ∨ (∃ a ∈ avail s, (s, a) ∉ T)) :
    ((s, M.greedyStoppingDetPolicy avail T lam h s) ∈ T ∨
      M.greedyStoppingDetPolicy avail T lam h s ∈ avail s) ∧
    ∀ k : ℕ, (∀ s', M.stoppingValue avail T lam (h + 1) s' =
        M.stoppingValueRem avail T lam k s') →
      ((s, M.greedyStoppingDetPolicy avail T lam h s) ∈ T →
        lam = M.stoppingValueRem avail T lam (k + 1) s) ∧
      ((s, M.greedyStoppingDetPolicy avail T lam h s) ∉ T →
        M.greedyStoppingDetPolicy avail T lam h s ∈ avail s ∧
        M.reward s (M.greedyStoppingDetPolicy avail T lam h s) +
          ∑ s' : S, (M.transition s (M.greedyStoppingDetPolicy avail T lam h s) s').toReal *
            M.stoppingValueRem avail T lam k s' =
          M.stoppingValueRem avail T lam (k + 1) s) := by
  classical
  let F := Finset.univ.filter (fun b : A ↦ b ∈ avail s ∧ (s, b) ∉ T)
  let q : A → ℝ := fun b ↦ M.reward s b +
    ∑ s' : S, (M.transition s b s').toReal * M.stoppingValue avail T lam (h + 1) s'
  by_cases hs : ∃ b : A, (s, b) ∈ T
  · by_cases hne : F.Nonempty
    · by_cases hcmp : F.sup' hne q ≤ lam
      · have ha : M.greedyStoppingDetPolicy avail T lam h s = hs.choose := by
          dsimp only [greedyStoppingDetPolicy]
          split_ifs
          rfl
        rw [ha]
        refine ⟨Or.inl hs.choose_spec, fun k hstep ↦ ⟨fun _ ↦ ?_, fun hnot ↦ ?_⟩⟩
        · let qk : A → ℝ := fun b ↦ M.reward s b +
            ∑ s' : S, (M.transition s b s').toReal * M.stoppingValueRem avail T lam k s'
          have hqk : F.sup' hne qk ≤ lam := by
            refine (finset_sup'_congr rfl hne hne fun b _ ↦ ?_).trans_le hcmp
            dsimp only [qk, q]
            congr 1; refine Finset.sum_congr rfl fun s' _ ↦ by rw [hstep s']
          rw [M.stoppingValueRem_succ_eq_max_of_nonempty avail T lam k hs hne, max_eq_left hqk]
        · exact absurd hs.choose_spec hnot
      · have ha : M.greedyStoppingDetPolicy avail T lam h s =
            (F.exists_mem_eq_sup' hne q).choose := by
          dsimp only [greedyStoppingDetPolicy]
          split_ifs
          rfl
        have hspec := (F.exists_mem_eq_sup' hne q).choose_spec
        have hmem : (F.exists_mem_eq_sup' hne q).choose ∈ avail s ∧
            (s, (F.exists_mem_eq_sup' hne q).choose) ∉ T := by
          simpa [F] using hspec.1
        rw [ha]
        refine ⟨Or.inr hmem.1, fun k hstep ↦ ⟨fun hst ↦ absurd hst hmem.2, fun _ ↦ ⟨hmem.1, ?_⟩⟩⟩
        let qk : A → ℝ := fun b ↦ M.reward s b +
          ∑ s' : S, (M.transition s b s').toReal * M.stoppingValueRem avail T lam k s'
        have hlt : lam < F.sup' hne qk := by
          have h1 := finset_sup'_congr rfl hne hne fun b _ ↦ show q b = qk b by
            dsimp only [q, qk]
            congr 1; refine Finset.sum_congr rfl fun s' _ ↦ by rw [hstep s']
          rw [← h1]; exact lt_of_not_ge hcmp
        have hval : M.reward s (F.exists_mem_eq_sup' hne q).choose +
            ∑ s' : S, (M.transition s (F.exists_mem_eq_sup' hne q).choose s').toReal *
              M.stoppingValueRem avail T lam k s' = F.sup' hne qk := by
          calc
            _ = q (F.exists_mem_eq_sup' hne q).choose := by
                  dsimp only [q]
                  congr 1; refine Finset.sum_congr rfl fun s' _ ↦ by rw [← hstep s']
            _ = F.sup' hne q := hspec.2.symm
            _ = F.sup' hne qk := finset_sup'_congr rfl hne hne fun b _ ↦ by
                  dsimp only [q, qk]
                  congr 1; refine Finset.sum_congr rfl fun s' _ ↦ by rw [hstep s']
        rw [hval, M.stoppingValueRem_succ_eq_max_of_nonempty avail T lam k hs hne,
          max_eq_right hlt.le]
    · have ha : M.greedyStoppingDetPolicy avail T lam h s = hs.choose := by
        dsimp only [greedyStoppingDetPolicy]
        split_ifs
        rfl
      rw [ha]
      refine ⟨Or.inl hs.choose_spec, fun k _ ↦ ⟨fun _ ↦ ?_, fun hnot ↦ ?_⟩⟩
      · rw [M.stoppingValueRem_succ_eq_lam_of_stop_only avail T lam k hs]
        intro c hc
        by_contra hnot
        exact hne ⟨c, by simp [F, hc, hnot]⟩
      · exact absurd hs.choose_spec hnot
  · have hne : F.Nonempty := by
      rcases hnonempty with hst | ⟨c, hc, hnot⟩
      · exact absurd hst hs
      · exact ⟨c, by simp [F, hc, hnot]⟩
    have ha : M.greedyStoppingDetPolicy avail T lam h s =
        (F.exists_mem_eq_sup' hne q).choose := by
      dsimp only [greedyStoppingDetPolicy]
      split_ifs
      rfl
    have hspec := (F.exists_mem_eq_sup' hne q).choose_spec
    have hmem : (F.exists_mem_eq_sup' hne q).choose ∈ avail s ∧
        (s, (F.exists_mem_eq_sup' hne q).choose) ∉ T := by
      simpa [F] using hspec.1
    rw [ha]
    refine ⟨Or.inr hmem.1, fun k hstep ↦ ⟨fun hst ↦ absurd hst hmem.2, fun _ ↦ ⟨hmem.1, ?_⟩⟩⟩
    have hstop_not : ∀ c : A, (s, c) ∉ T := fun c hc ↦ hs ⟨c, hc⟩
    let qk : A → ℝ := fun b ↦ M.reward s b +
      ∑ s' : S, (M.transition s b s').toReal * M.stoppingValueRem avail T lam k s'
    have hval : M.reward s (F.exists_mem_eq_sup' hne q).choose +
        ∑ s' : S, (M.transition s (F.exists_mem_eq_sup' hne q).choose s').toReal *
          M.stoppingValueRem avail T lam k s' = F.sup' hne qk := by
      calc
        _ = q (F.exists_mem_eq_sup' hne q).choose := by
              dsimp only [q]
              congr 1; refine Finset.sum_congr rfl fun s' _ ↦ by rw [← hstep s']
        _ = F.sup' hne q := hspec.2.symm
        _ = F.sup' hne qk := finset_sup'_congr rfl hne hne fun b _ ↦ by
              dsimp only [q, qk]
              congr 1; refine Finset.sum_congr rfl fun s' _ ↦ by rw [hstep s']
    rw [hval, M.stoppingValueRem_succ_eq_sup'_of_cont_only avail T lam k hstop_not hne]

/-- Whenever every state has either a stopping or a continuation action, `greedyStoppingDetPolicy`
always chooses an action in `stoppingAvail avail T s`. -/
lemma greedyStoppingDetPolicy_mem [Nonempty A] (avail : S → Set A) (T : Set (S × A)) (lam : ℝ)
    (hnonempty : ∀ s, (∃ a, (s, a) ∈ T) ∨ (∃ a ∈ avail s, (s, a) ∉ T)) (h : ℕ) (s : S) :
    M.greedyStoppingDetPolicy avail T lam h s ∈ stoppingAvail avail T s :=
  (mem_stoppingAvail_iff avail T s _).mpr
    (M.greedyStoppingDetPolicy_spec avail T lam h s (hnonempty s)).1

/-- **Greedy attainment for `stoppingValue`**: whenever every state admits a stopping or
continuation action, `greedyStoppingDetPolicy` attains `stoppingValue` at every `(t, s)`. -/
theorem stoppingPolicyValue_greedyStoppingDetPolicy [Nonempty A] (avail : S → Set A)
    (T : Set (S × A)) (lam : ℝ)
    (hnonempty : ∀ s, (∃ a, (s, a) ∈ T) ∨ (∃ a ∈ avail s, (s, a) ∉ T)) (t : ℕ) (s : S) :
    M.stoppingPolicyValue avail T lam
        (fun h x ↦ PMF.pure (M.greedyStoppingDetPolicy avail T lam h x)) t s =
      M.stoppingValue avail T lam t s := by
  classical
  have hrem : ∀ k : ℕ, k ≤ M.horizon + 1 → ∀ x : S,
      M.stoppingPolicyValueRem avail T lam
          (fun h y ↦ PMF.pure (M.greedyStoppingDetPolicy avail T lam h y)) k x =
        M.stoppingValueRem avail T lam k x := by
    intro k hk
    induction k with
    | zero => intro x; simp
    | succ k ih =>
        intro x
        have hk_le : k ≤ M.horizon + 1 := Nat.le_of_succ_le hk
        have hstep_idx : ∀ y : S, M.stoppingValue avail T lam (M.horizon - k + 1) y =
            M.stoppingValueRem avail T lam k y := fun y ↦ by
          have hsub : M.horizon + 1 - (M.horizon - k + 1) = k := by omega
          simp [stoppingValue_def, hsub]
        rw [stoppingPolicyValueRem_succ]
        simp only [PMF.pure_apply, apply_ite ENNReal.toReal, ENNReal.toReal_one,
          ENNReal.toReal_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
          Finset.mem_univ, ite_true]
        have hih_sum : ∀ a : A, ∑ s' : S, (M.transition x a s').toReal *
            M.stoppingPolicyValueRem avail T lam
              (fun h y ↦ PMF.pure (M.greedyStoppingDetPolicy avail T lam h y)) k s' =
            ∑ s' : S, (M.transition x a s').toReal * M.stoppingValueRem avail T lam k s' :=
          fun a ↦ Finset.sum_congr rfl fun s' _ ↦ by rw [ih hk_le s']
        simp_rw [hih_sum]
        have hsp := (M.greedyStoppingDetPolicy_spec avail T lam (M.horizon - k) x
          (hnonempty x)).2 k hstep_idx
        split_ifs with h1 h2
        · exact hsp.1 h1
        · exact (hsp.2 h1).2
        · exact absurd (hsp.2 h1).1 h2
  exact hrem (M.horizon + 1 - t) (Nat.sub_le _ _) s

/-- Initial-distribution greedy attainment for `stoppingValueLaw`. -/
theorem stoppingPolicyValueLaw_greedyStoppingDetPolicy [Nonempty A] (avail : S → Set A)
    (T : Set (S × A)) (lam : ℝ)
    (hnonempty : ∀ s, (∃ a, (s, a) ∈ T) ∨ (∃ a ∈ avail s, (s, a) ∉ T)) (t : ℕ) (ρ : PMF S) :
    M.stoppingPolicyValueLaw avail T lam
        (fun h x ↦ PMF.pure (M.greedyStoppingDetPolicy avail T lam h x)) t ρ =
      M.stoppingValueLaw avail T lam t ρ := by
  simp only [stoppingPolicyValueLaw_def, stoppingValueLaw_def]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [M.stoppingPolicyValue_greedyStoppingDetPolicy avail T lam hnonempty t s]

/-- **Trajectory equivalence for `stoppingPolicyValueRem`**: for policies supported in
`stoppingAvail avail T` and `k ≤ M.horizon + 1`, the backward stopped value equals the expected
pre-hit reward sum plus `lam` times the hitting probability of `T`. -/
theorem stoppingPolicyValueRem_eq_sum_trajPMF (avail : S → Set A) (T : Set (S × A)) (lam : ℝ)
    (π : ℕ → S → PMF A) (hπ : ∀ h s a, a ∈ (π h s).support → (s, a) ∈ T ∨ a ∈ avail s) :
    ∀ (k : ℕ), k ≤ M.horizon + 1 → ∀ (s : S),
      M.stoppingPolicyValueRem avail T lam π k s =
        (∑ ω : Fin k → S × A, (M.trajPMF π (M.horizon + 1 - k) k s ω).toReal *
          M.stoppedRewardSum T ω) + lam * M.hitProbRem T π k s := by
  classical
  intro k
  induction k with
  | zero => intro _ s; simp
  | succ k ih =>
      intro hk s
      have hk' : k ≤ M.horizon + 1 := Nat.le_of_succ_le hk
      have hidx : M.horizon + 1 - (k + 1) = M.horizon - k := by omega
      have hnext : M.horizon - k + 1 = M.horizon + 1 - k := by omega
      rw [stoppingPolicyValueRem_succ, hitProbRem_succ, hidx, sum_trajPMF_succ_apply, hnext,
        Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      by_cases ha : a ∈ (π (M.horizon - k) s).support
      · by_cases hsa : (s, a) ∈ T
        · have hrew0 : ∀ s' : S, ∑ ω' : Fin k → S × A,
              (M.trajPMF π (M.horizon + 1 - k) k s' ω').toReal *
                M.stoppedRewardSum T (Fin.cons (s, a) ω') = 0 := fun s' ↦ by
            simp [M.stoppedRewardSum_cons_of_mem T _ hsa]
          simp only [hsa, ite_true, hrew0, mul_zero, Finset.sum_const_zero, zero_add, mul_one]
          ring
        · have hav : a ∈ avail s := (hπ (M.horizon - k) s a ha).resolve_left hsa
          simp only [hsa, ite_false, hav, ite_true]
          have hrew_sum : ∑ s' : S, (M.transition s a s').toReal * ∑ ω' : Fin k → S × A,
              (M.trajPMF π (M.horizon + 1 - k) k s' ω').toReal *
                M.stoppedRewardSum T (Fin.cons (s, a) ω') =
              M.reward s a + ∑ s' : S, (M.transition s a s').toReal *
                ∑ ω' : Fin k → S × A, (M.trajPMF π (M.horizon + 1 - k) k s' ω').toReal *
                  M.stoppedRewardSum T ω' := by
            have hstep (s' : S) : ∑ ω' : Fin k → S × A,
                (M.trajPMF π (M.horizon + 1 - k) k s' ω').toReal *
                  M.stoppedRewardSum T (Fin.cons (s, a) ω') =
                M.reward s a + ∑ ω' : Fin k → S × A,
                  (M.trajPMF π (M.horizon + 1 - k) k s' ω').toReal *
                    M.stoppedRewardSum T ω' := by
              simp_rw [M.stoppedRewardSum_cons_of_notMem T _ hsa, mul_add,
                Finset.sum_add_distrib, ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
            simp_rw [hstep, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
              PMF.sum_toReal_eq_one, one_mul]
          have hih : ∑ s' : S, (M.transition s a s').toReal *
              M.stoppingPolicyValueRem avail T lam π k s' =
              (∑ s' : S, (M.transition s a s').toReal *
                ∑ ω' : Fin k → S × A, (M.trajPMF π (M.horizon + 1 - k) k s' ω').toReal *
                  M.stoppedRewardSum T ω') +
              lam * ∑ s' : S, (M.transition s a s').toReal * M.hitProbRem T π k s' := by
            simp_rw [ih hk', mul_add, Finset.sum_add_distrib, Finset.mul_sum]
            congr 1; refine Finset.sum_congr rfl fun s' _ ↦ by ring
          rw [hrew_sum, hih]; ring
      · have hp0 : π (M.horizon - k) s a = 0 := by simpa [PMF.mem_support_iff] using ha
        simp [hp0]

/-- **Episode trajectory equivalence for `stoppingPolicyValueLaw`**: for any policy supported in
`stoppingAvail avail T`, `stoppingPolicyValueLaw avail T lam π 1 ρ` equals the expected stopped
reward sum plus `lam * hitProbLaw T π 1 ρ`. -/
theorem stoppingPolicyValueLaw_one_eq_sum_episodeTrajPMF (avail : S → Set A) (T : Set (S × A))
    (lam : ℝ) (ρ : PMF S) (π : ℕ → S → PMF A)
    (hπ : ∀ h s a, a ∈ (π h s).support → (s, a) ∈ T ∨ a ∈ avail s) :
    M.stoppingPolicyValueLaw avail T lam π 1 ρ =
      (∑ ω : Fin M.horizon → S × A, (M.episodeTrajPMF ρ π ω).toReal *
        M.stoppedRewardSum T ω) + lam * M.hitProbLaw T π 1 ρ := by
  classical
  have hbind (ω : Fin M.horizon → S × A) :
      (M.episodeTrajPMF ρ π ω).toReal =
        ∑ s : S, (ρ s).toReal * (M.trajPMF π 1 M.horizon s ω).toReal := by
    rw [episodeTrajPMF_def, PMF.bind_apply, tsum_fintype,
      ENNReal.toReal_sum
        (fun s _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))]
    refine Finset.sum_congr rfl fun s _ ↦ by rw [ENNReal.toReal_mul]
  have hrew : ∑ s : S, (ρ s).toReal *
      ∑ ω : Fin M.horizon → S × A, (M.trajPMF π 1 M.horizon s ω).toReal *
        M.stoppedRewardSum T ω =
      ∑ ω : Fin M.horizon → S × A, (M.episodeTrajPMF ρ π ω).toReal *
        M.stoppedRewardSum T ω := by
    calc
      _ = ∑ s : S, ∑ ω : Fin M.horizon → S × A,
            ((ρ s).toReal * (M.trajPMF π 1 M.horizon s ω).toReal) *
              M.stoppedRewardSum T ω := by
            refine Finset.sum_congr rfl fun s _ ↦ ?_; simp_rw [Finset.mul_sum, mul_assoc]
      _ = ∑ ω : Fin M.horizon → S × A, ∑ s : S,
            ((ρ s).toReal * (M.trajPMF π 1 M.horizon s ω).toReal) *
              M.stoppedRewardSum T ω := Finset.sum_comm
      _ = ∑ ω : Fin M.horizon → S × A,
            (∑ s : S, (ρ s).toReal * (M.trajPMF π 1 M.horizon s ω).toReal) *
              M.stoppedRewardSum T ω :=
            Finset.sum_congr rfl fun ω _ ↦ (Finset.sum_mul ..).symm
      _ = _ := Finset.sum_congr rfl fun ω _ ↦ by rw [hbind ω]
  calc
    M.stoppingPolicyValueLaw avail T lam π 1 ρ
      = ∑ s : S, (ρ s).toReal *
          ((∑ ω : Fin M.horizon → S × A, (M.trajPMF π 1 M.horizon s ω).toReal *
            M.stoppedRewardSum T ω) + lam * M.hitProb T π 1 s) := by
          refine Finset.sum_congr rfl fun s _ ↦ congrArg _ ?_
          have hsub1 : M.horizon + 1 - 1 = M.horizon := by omega
          have hsub2 : M.horizon + 1 - M.horizon = 1 := by omega
          rw [stoppingPolicyValue_def, hitProb_def, hsub1]
          simpa [hsub2] using
            M.stoppingPolicyValueRem_eq_sum_trajPMF avail T lam π hπ M.horizon (by omega) s
    _ = (∑ s : S, (ρ s).toReal *
          ∑ ω : Fin M.horizon → S × A, (M.trajPMF π 1 M.horizon s ω).toReal *
            M.stoppedRewardSum T ω) +
          lam * ∑ s : S, (ρ s).toReal * M.hitProb T π 1 s := by
          simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl fun s _ ↦ by ring
    _ = _ := by rw [hrew, hitProbLaw_def]

/-- Decomposition bound comparing `stoppingPolicyValueRem` against `lam * hitProbRem` plus the
lifted continuation value in `M.maskedMDP m`. -/
theorem stoppingPolicyValueRem_le_hitProb_add_maskedMDP (avail : S → Set A) (T : Set (S × A))
    (m : S × A → Bool) (lam : ℝ) (a₀ : A) (π : ℕ → S → PMF A)
    (hπ : ∀ h s a, a ∈ (π h s).support → (s, a) ∈ T ∨ a ∈ avail s)
    (hm : ∀ s a, a ∈ avail s → m (s, a) = true) (hr0 : ∀ s a, 0 ≤ M.reward s a)
    (k : ℕ) (s : S) :
    M.stoppingPolicyValueRem avail T lam π k s ≤
      lam * M.hitProbRem T π k s +
        (M.maskedMDP m).randPolicyValueRem (liftPolicy a₀ π) k (some s) := by
  classical
  induction k generalizing s with
  | zero => simp
  | succ k ih =>
      rw [stoppingPolicyValueRem_succ, hitProbRem_succ, randPolicyValueRem_succ,
        maskedMDP_horizon, liftPolicy_some, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun a _ ↦ ?_
      by_cases ha : a ∈ (π (M.horizon - k) s).support
      · rw [← mul_assoc, mul_comm lam _, mul_assoc, ← mul_add]
        refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        by_cases hstop : (s, a) ∈ T
        · simp only [hstop, ite_true, mul_one]
          have hrew0 : 0 ≤ (M.maskedMDP m).reward (some s) a := by
            rw [maskedMDP_reward_some]; split_ifs
            · exact hr0 s a
            · exact le_rfl
          have hval0 : 0 ≤ ∑ os' : Option S,
              ((M.maskedMDP m).transition (some s) a os').toReal *
                (M.maskedMDP m).randPolicyValueRem (liftPolicy a₀ π) k os' :=
            Finset.sum_nonneg fun os' _ ↦ mul_nonneg ENNReal.toReal_nonneg
              (M.randPolicyValueRem_maskedMDP_nonneg m (liftPolicy a₀ π) hr0 k os')
          linarith
        · have hav : a ∈ avail s := (hπ (M.horizon - k) s a ha).resolve_left hstop
          have hma : m (s, a) = true := hm s a hav
          simp only [hstop, ite_false, hav, ite_true, maskedMDP_reward_some,
            maskedMDP_transition_some, hma, sum_map_some_mul]
          have hih : ∑ s' : S, (M.transition s a s').toReal *
                M.stoppingPolicyValueRem avail T lam π k s' ≤
              lam * ∑ s' : S, (M.transition s a s').toReal * M.hitProbRem T π k s' +
                ∑ s' : S, (M.transition s a s').toReal *
                  (M.maskedMDP m).randPolicyValueRem (liftPolicy a₀ π) k (some s') := by
            calc
              _ ≤ ∑ s' : S, (M.transition s a s').toReal *
                    (lam * M.hitProbRem T π k s' +
                      (M.maskedMDP m).randPolicyValueRem (liftPolicy a₀ π) k (some s')) :=
                    Finset.sum_le_sum fun s' _ ↦
                      mul_le_mul_of_nonneg_left (ih s') ENNReal.toReal_nonneg
              _ = _ := by
                    simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
                    congr 1; refine Finset.sum_congr rfl fun s' _ ↦ by ring
          linarith
      · have hp0 : π (M.horizon - k) s a = 0 := by simpa [PMF.mem_support_iff] using ha
        simp [hp0]

/-- Evaluation of `(M.maskedMDP m).randPolicyValueLaw π t (ρ.map some)` on live states. -/
@[simp]
lemma randPolicyValueLaw_maskedMDP_map_some (m : S × A → Bool) (π : ℕ → Option S → PMF A)
    (t : ℕ) (ρ : PMF S) :
    (M.maskedMDP m).randPolicyValueLaw π t (ρ.map some) =
      ∑ s : S, (ρ s).toReal * (M.maskedMDP m).randPolicyValue π t (some s) := by
  rw [randPolicyValueLaw_def]
  exact sum_map_some_mul ρ _

/-- Initial-distribution decomposition bound comparing `stoppingPolicyValueLaw` against
`lam * hitProbLaw` plus the lifted continuation value in `M.maskedMDP m`. -/
theorem stoppingPolicyValueLaw_one_le_hitProbLaw_add_maskedMDP (avail : S → Set A)
    (T : Set (S × A)) (m : S × A → Bool) (lam : ℝ) (a₀ : A) (ρ : PMF S)
    (π : ℕ → S → PMF A)
    (hπ : ∀ h s a, a ∈ (π h s).support → (s, a) ∈ T ∨ a ∈ avail s)
    (hm : ∀ s a, a ∈ avail s → m (s, a) = true) (hr0 : ∀ s a, 0 ≤ M.reward s a) :
    M.stoppingPolicyValueLaw avail T lam π 1 ρ ≤
      lam * M.hitProbLaw T π 1 ρ +
        (M.maskedMDP m).randPolicyValueLaw (liftPolicy a₀ π) 1 (ρ.map some) := by
  rw [stoppingPolicyValueLaw_def, hitProbLaw_def, randPolicyValueLaw_maskedMDP_map_some,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun s _ ↦ ?_
  rw [← mul_assoc, mul_comm lam _, mul_assoc, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  simpa [stoppingPolicyValue_def, hitProb_def, randPolicyValue_def, maskedMDP_horizon] using
    M.stoppingPolicyValueRem_le_hitProb_add_maskedMDP avail T m lam a₀ π hπ hm hr0 M.horizon s

end StoppingPolicy

section ClearingPrice

variable {S A : Type*} [Fintype S] [Fintype A] (M : FiniteHorizonMDP S A)

/-- Monotonicity of `stoppingValueRem` in the stopping bonus `lam`. -/
lemma stoppingValueRem_mono_lam (avail : S → Set A) (T : Set (S × A)) {lam₁ lam₂ : ℝ}
    (hlam : lam₁ ≤ lam₂) (k : ℕ) (s : S) :
    M.stoppingValueRem avail T lam₁ k s ≤ M.stoppingValueRem avail T lam₂ k s := by
  induction k generalizing s with
  | zero => simp
  | succ k ih =>
      by_cases hne : (∃ a : A, (s, a) ∈ T) ∨ (∃ a ∈ avail s, (s, a) ∉ T)
      · refine M.stoppingValueRem_succ_le_of_bounds avail T lam₁ k ?_ ?_ hne
        · intro a ha; exact hlam.trans (M.le_stoppingValueRem_succ_of_mem_stop avail T lam₂ k ha)
        · intro a hav hnot
          have hstep : M.reward s a + ∑ s' : S, (M.transition s a s').toReal *
                M.stoppingValueRem avail T lam₁ k s' ≤
              M.reward s a + ∑ s' : S, (M.transition s a s').toReal *
                M.stoppingValueRem avail T lam₂ k s' := by
            gcongr with s'; exact ih s'
          exact hstep.trans (M.le_stoppingValueRem_succ_of_mem_cont avail T lam₂ k hav hnot)
      · push Not at hne
        rw [M.stoppingValueRem_succ_eq_zero_of_empty avail T lam₁ k hne.1 hne.2,
          M.stoppingValueRem_succ_eq_zero_of_empty avail T lam₂ k hne.1 hne.2]

/-- Monotonicity of `stoppingValue` in the stopping bonus `lam`. -/
lemma stoppingValue_mono_lam (avail : S → Set A) (T : Set (S × A)) {lam₁ lam₂ : ℝ}
    (hlam : lam₁ ≤ lam₂) (t : ℕ) (s : S) :
    M.stoppingValue avail T lam₁ t s ≤ M.stoppingValue avail T lam₂ t s :=
  M.stoppingValueRem_mono_lam avail T hlam _ s

/-- Monotonicity of `stoppingValueLaw` in the stopping bonus `lam`. -/
theorem stoppingValueLaw_mono_lam (avail : S → Set A) (T : Set (S × A)) {lam₁ lam₂ : ℝ}
    (hlam : lam₁ ≤ lam₂) (t : ℕ) (ρ : PMF S) :
    M.stoppingValueLaw avail T lam₁ t ρ ≤ M.stoppingValueLaw avail T lam₂ t ρ :=
  Finset.sum_le_sum fun s _ ↦
    mul_le_mul_of_nonneg_left (M.stoppingValue_mono_lam avail T hlam t s) ENNReal.toReal_nonneg

private lemma stoppingValueRem_sub_le_abs (avail : S → Set A) (T : Set (S × A)) :
    ∀ (lam₁ lam₂ : ℝ) (k : ℕ) (s : S),
      M.stoppingValueRem avail T lam₁ k s ≤
        M.stoppingValueRem avail T lam₂ k s + |lam₁ - lam₂| := by
  intro lam₁ lam₂ k
  induction k with
  | zero => intro s; simp
  | succ k ih =>
      intro s
      by_cases hne : (∃ a : A, (s, a) ∈ T) ∨ (∃ a ∈ avail s, (s, a) ∉ T)
      · refine M.stoppingValueRem_succ_le_of_bounds avail T lam₁ k ?_ ?_ hne
        · intro a ha
          have h1 : lam₁ ≤ lam₂ + |lam₁ - lam₂| := by linarith [le_abs_self (lam₁ - lam₂)]
          exact h1.trans (add_le_add_left
            (M.le_stoppingValueRem_succ_of_mem_stop avail T lam₂ k ha) _)
        · intro a hav hnot
          have hsum : ∑ s' : S, (M.transition s a s').toReal *
                M.stoppingValueRem avail T lam₁ k s' ≤
              (∑ s' : S, (M.transition s a s').toReal *
                M.stoppingValueRem avail T lam₂ k s') + |lam₁ - lam₂| := by
            calc
              _ ≤ ∑ s' : S, (M.transition s a s').toReal *
                    (M.stoppingValueRem avail T lam₂ k s' + |lam₁ - lam₂|) :=
                    Finset.sum_le_sum fun s' _ ↦
                      mul_le_mul_of_nonneg_left (ih s') ENNReal.toReal_nonneg
              _ = _ := by
                    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
                      PMF.sum_toReal_eq_one, one_mul]
          have hstep : M.reward s a + ∑ s' : S, (M.transition s a s').toReal *
                M.stoppingValueRem avail T lam₁ k s' ≤
              (M.reward s a + ∑ s' : S, (M.transition s a s').toReal *
                M.stoppingValueRem avail T lam₂ k s') + |lam₁ - lam₂| := by linarith
          exact hstep.trans (add_le_add_left
            (M.le_stoppingValueRem_succ_of_mem_cont avail T lam₂ k hav hnot) _)
      · push Not at hne
        rw [M.stoppingValueRem_succ_eq_zero_of_empty avail T lam₁ k hne.1 hne.2,
          M.stoppingValueRem_succ_eq_zero_of_empty avail T lam₂ k hne.1 hne.2]
        simp

/-- `1`-Lipschitz continuity of `stoppingValueRem` in the stopping bonus `lam`. -/
lemma abs_stoppingValueRem_sub_le (avail : S → Set A) (T : Set (S × A)) (lam₁ lam₂ : ℝ)
    (k : ℕ) (s : S) :
    |M.stoppingValueRem avail T lam₁ k s - M.stoppingValueRem avail T lam₂ k s| ≤
      |lam₁ - lam₂| := by
  refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
  · linarith [M.stoppingValueRem_sub_le_abs avail T lam₁ lam₂ k s]
  · have hsym := M.stoppingValueRem_sub_le_abs avail T lam₂ lam₁ k s
    rw [abs_sub_comm] at hsym; linarith

/-- `1`-Lipschitz continuity of `stoppingValue` in the stopping bonus `lam`. -/
lemma abs_stoppingValue_sub_le (avail : S → Set A) (T : Set (S × A)) (lam₁ lam₂ : ℝ)
    (t : ℕ) (s : S) :
    |M.stoppingValue avail T lam₁ t s - M.stoppingValue avail T lam₂ t s| ≤ |lam₁ - lam₂| :=
  M.abs_stoppingValueRem_sub_le avail T lam₁ lam₂ _ s

/-- `1`-Lipschitz continuity of `stoppingValueLaw` in the stopping bonus `lam`. -/
theorem abs_stoppingValueLaw_sub_le (avail : S → Set A) (T : Set (S × A)) (lam₁ lam₂ : ℝ)
    (t : ℕ) (ρ : PMF S) :
    |M.stoppingValueLaw avail T lam₁ t ρ - M.stoppingValueLaw avail T lam₂ t ρ| ≤
      |lam₁ - lam₂| := by
  calc
    _ = |∑ s : S, (ρ s).toReal *
          (M.stoppingValue avail T lam₁ t s - M.stoppingValue avail T lam₂ t s)| := by
          simp only [stoppingValueLaw_def, ← Finset.sum_sub_distrib, ← mul_sub]
    _ ≤ ∑ s : S, (ρ s).toReal *
          |M.stoppingValue avail T lam₁ t s - M.stoppingValue avail T lam₂ t s| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    _ ≤ ∑ s : S, (ρ s).toReal * |lam₁ - lam₂| :=
          Finset.sum_le_sum fun s _ ↦
            mul_le_mul_of_nonneg_left (M.abs_stoppingValue_sub_le avail T lam₁ lam₂ t s)
              ENNReal.toReal_nonneg
    _ = |lam₁ - lam₂| := by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]

/-- Continuity of `lam ↦ M.stoppingValueLaw avail T lam t ρ`. -/
theorem continuous_stoppingValueLaw (avail : S → Set A) (T : Set (S × A)) (t : ℕ) (ρ : PMF S) :
    Continuous (fun lam : ℝ ↦ M.stoppingValueLaw avail T lam t ρ) := by
  rw [Metric.continuous_iff]
  intro lam eps heps
  refine ⟨eps, heps, fun lam' hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  exact (M.abs_stoppingValueLaw_sub_le avail T lam' lam t ρ).trans_lt hdist

/-- Clearing price `λ^*(c)` for ceiling threshold `c`, defined as the infimum over `lam ≥ 0`
for which `M.stoppingValueLaw avail T lam 1 ρ ≥ c`. -/
def clearingPrice (avail : S → Set A) (T : Set (S × A)) (ρ : PMF S) (c : ℝ) : ℝ :=
  sInf {lam : ℝ | 0 ≤ lam ∧ c ≤ M.stoppingValueLaw avail T lam 1 ρ}

/-- Definitional formula for `clearingPrice`. -/
lemma clearingPrice_def (avail : S → Set A) (T : Set (S × A)) (ρ : PMF S) (c : ℝ) :
    M.clearingPrice avail T ρ c =
      sInf {lam : ℝ | 0 ≤ lam ∧ c ≤ M.stoppingValueLaw avail T lam 1 ρ} := by rfl

/-- Nonnegativity of `clearingPrice` when the feasible bonus set is nonempty. -/
lemma clearingPrice_nonneg (avail : S → Set A) (T : Set (S × A)) (ρ : PMF S) (c : ℝ)
    (hne : {lam : ℝ | 0 ≤ lam ∧ c ≤ M.stoppingValueLaw avail T lam 1 ρ}.Nonempty) :
    0 ≤ M.clearingPrice avail T ρ c :=
  le_csInf hne fun _ hlam ↦ hlam.1

/-- **Attainment of the clearing price**: if `{lam ≥ 0 | c ≤ V_stop^lam(1, ρ)}` is nonempty,
then its infimum `M.clearingPrice avail T ρ c` belongs to the set. -/
theorem le_stoppingValueLaw_clearingPrice (avail : S → Set A) (T : Set (S × A)) (ρ : PMF S)
    (c : ℝ) (hne : {lam : ℝ | 0 ≤ lam ∧ c ≤ M.stoppingValueLaw avail T lam 1 ρ}.Nonempty) :
    c ≤ M.stoppingValueLaw avail T (M.clearingPrice avail T ρ c) 1 ρ := by
  let S_set : Set ℝ := {lam : ℝ | 0 ≤ lam ∧ c ≤ M.stoppingValueLaw avail T lam 1 ρ}
  have hclosed : IsClosed S_set :=
    (isClosed_le continuous_const continuous_id).inter
      (isClosed_le continuous_const (M.continuous_stoppingValueLaw avail T 1 ρ))
  exact (hclosed.csInf_mem hne ⟨0, fun _ h ↦ h.1⟩).2

/-- Any feasible bonus `lam ≥ 0` with `c ≤ M.stoppingValueLaw avail T lam 1 ρ` bounds
`clearingPrice` from above. -/
lemma clearingPrice_le_of_le (avail : S → Set A) (T : Set (S × A)) (ρ : PMF S) (c : ℝ)
    {lam : ℝ} (h0 : 0 ≤ lam) (hle : c ≤ M.stoppingValueLaw avail T lam 1 ρ) :
    M.clearingPrice avail T ρ c ≤ lam :=
  csInf_le ⟨0, fun _ h ↦ h.1⟩ ⟨h0, hle⟩

/-- Any admissible policy attaining stopped value at least `c > V_stop^0(1, ρ)` under a
nonnegative bonus `lam ≥ 0` must hit `T` with strictly positive probability. -/
theorem hitProbLaw_pos_of_le_stoppingPolicyValueLaw (avail : S → Set A) (T : Set (S × A))
    (ρ : PMF S) (c : ℝ) {lam : ℝ} (hc : M.stoppingValueLaw avail T 0 1 ρ < c)
    (h0 : 0 ≤ lam) (π : ℕ → S → PMF A)
    (hπ : ∀ h s a, a ∈ (π h s).support → (s, a) ∈ T ∨ a ∈ avail s)
    (hval : c ≤ M.stoppingPolicyValueLaw avail T lam π 1 ρ) :
    0 < M.hitProbLaw T π 1 ρ := by
  have heq_lam := M.stoppingPolicyValueLaw_one_eq_sum_episodeTrajPMF avail T lam ρ π hπ
  have heq_0 := M.stoppingPolicyValueLaw_one_eq_sum_episodeTrajPMF avail T 0 ρ π hπ
  have h0_le := M.stoppingPolicyValueLaw_le_stoppingValueLaw avail T 0 π hπ 1 ρ
  rw [zero_mul, add_zero] at heq_0
  have hmul_pos : 0 < lam * M.hitProbLaw T π 1 ρ := by linarith
  exact pos_of_mul_pos_right hmul_pos h0

/-- **Ratio characterization of the clearing price**: whenever every state admits a stopping or
continuation action, `V_stop^0(1, ρ) < c`, and the feasible bonus set is nonempty,
`M.clearingPrice avail T ρ c` equals the infimum over admissible positive-hit policies of the
regret-to-information ratio `(c - E_ρ^π[stoppedRewardSum]) / p_T^π(1, ρ)`. -/
theorem clearingPrice_eq_sInf_ratio [Nonempty A] (avail : S → Set A) (T : Set (S × A))
    (ρ : PMF S) (c : ℝ)
    (hnonempty : ∀ s, (∃ a, (s, a) ∈ T) ∨ (∃ a ∈ avail s, (s, a) ∉ T))
    (hc : M.stoppingValueLaw avail T 0 1 ρ < c)
    (hne_set : {lam : ℝ | 0 ≤ lam ∧ c ≤ M.stoppingValueLaw avail T lam 1 ρ}.Nonempty) :
    M.clearingPrice avail T ρ c =
      sInf {r : ℝ | ∃ π : ℕ → S → PMF A,
        (∀ h s a, a ∈ (π h s).support → (s, a) ∈ T ∨ a ∈ avail s) ∧
        0 < M.hitProbLaw T π 1 ρ ∧
        r = (c - ∑ ω : Fin M.horizon → S × A, (M.episodeTrajPMF ρ π ω).toReal *
          M.stoppedRewardSum T ω) / M.hitProbLaw T π 1 ρ} := by
  let E : (ℕ → S → PMF A) → ℝ := fun π ↦
    ∑ ω : Fin M.horizon → S × A, (M.episodeTrajPMF ρ π ω).toReal * M.stoppedRewardSum T ω
  let R : Set ℝ := {r : ℝ | ∃ π : ℕ → S → PMF A,
    (∀ h s a, a ∈ (π h s).support → (s, a) ∈ T ∨ a ∈ avail s) ∧
    0 < M.hitProbLaw T π 1 ρ ∧ r = (c - E π) / M.hitProbLaw T π 1 ρ}
  change M.clearingPrice avail T ρ c = sInf R
  let lam_star := M.clearingPrice avail T ρ c
  have hlam0 : 0 ≤ lam_star := M.clearingPrice_nonneg avail T ρ c hne_set
  have hlam_c : c ≤ M.stoppingValueLaw avail T lam_star 1 ρ :=
    M.le_stoppingValueLaw_clearingPrice avail T ρ c hne_set
  let π_star : ℕ → S → PMF A := fun h x ↦ PMF.pure (M.greedyStoppingDetPolicy avail T lam_star h x)
  have hπ_star : ∀ h s a, a ∈ (π_star h s).support → (s, a) ∈ T ∨ a ∈ avail s := by
    intro h s a ha; rw [PMF.support_pure, Set.mem_singleton_iff] at ha; subst ha
    exact (mem_stoppingAvail_iff avail T s _).mp
      (M.greedyStoppingDetPolicy_mem avail T lam_star hnonempty h s)
  have hval_star : c ≤ M.stoppingPolicyValueLaw avail T lam_star π_star 1 ρ := by
    rw [M.stoppingPolicyValueLaw_greedyStoppingDetPolicy avail T lam_star hnonempty 1 ρ]
    exact hlam_c
  have hp_star : 0 < M.hitProbLaw T π_star 1 ρ :=
    M.hitProbLaw_pos_of_le_stoppingPolicyValueLaw avail T ρ c hc hlam0 π_star hπ_star hval_star
  let r_star : ℝ := (c - E π_star) / M.hitProbLaw T π_star 1 ρ
  have hr_star_mem : r_star ∈ R := ⟨π_star, hπ_star, hp_star, rfl⟩
  have hR_bdd : BddBelow R := by
    refine ⟨0, ?_⟩
    rintro r ⟨π, hπ, hp, rfl⟩
    have heq0 := M.stoppingPolicyValueLaw_one_eq_sum_episodeTrajPMF avail T 0 ρ π hπ
    rw [zero_mul, add_zero] at heq0
    have h0_le := M.stoppingPolicyValueLaw_le_stoppingValueLaw avail T 0 π hπ 1 ρ
    exact div_nonneg (by linarith) hp.le
  refine le_antisymm ?_ ?_
  · refine le_csInf ⟨r_star, hr_star_mem⟩ ?_
    rintro r ⟨π, hπ, hp, rfl⟩
    have heq0 := M.stoppingPolicyValueLaw_one_eq_sum_episodeTrajPMF avail T 0 ρ π hπ
    rw [zero_mul, add_zero] at heq0
    have h0_le := M.stoppingPolicyValueLaw_le_stoppingValueLaw avail T 0 π hπ 1 ρ
    have hr0 : 0 ≤ (c - E π) / M.hitProbLaw T π 1 ρ := div_nonneg (by linarith) hp.le
    have heqr := M.stoppingPolicyValueLaw_one_eq_sum_episodeTrajPMF avail T
      ((c - E π) / M.hitProbLaw T π 1 ρ) ρ π hπ
    have hcancel : (c - E π) / M.hitProbLaw T π 1 ρ * M.hitProbLaw T π 1 ρ = c - E π :=
      div_mul_cancel₀ _ hp.ne'
    have hdom := M.stoppingPolicyValueLaw_le_stoppingValueLaw avail T
      ((c - E π) / M.hitProbLaw T π 1 ρ) π hπ 1 ρ
    exact M.clearingPrice_le_of_le avail T ρ c hr0 (by linarith)
  · have heq_star :=
      M.stoppingPolicyValueLaw_one_eq_sum_episodeTrajPMF avail T lam_star ρ π_star hπ_star
    have hr_le : r_star ≤ lam_star := (div_le_iff₀ hp_star).mpr (by linarith)
    exact (csInf_le hR_bdd hr_star_mem).trans hr_le

end ClearingPrice

end FiniteHorizonMDP

section Witnesses

/-- Non-degenerate 2-state, 2-action, horizon-2 MDP witness showing `stoppingValue`,
`clearingPrice`, and `clearingPrice_eq_sInf_ratio` are jointly inhabited with `stoppingValueLaw` at
`lam = 0` strictly below `c = 1` and strictly positive `clearingPrice = 1 / 2`. -/
private theorem exists_nontrivial_stoppingBellman_witness :
    ∃ (M : FiniteHorizonMDP (Fin 2) (Fin 2)) (avail : Fin 2 → Set (Fin 2))
      (T : Set (Fin 2 × Fin 2)) (ρ : PMF (Fin 2)),
      M.horizon = 2 ∧
      (∀ s a, 0 ≤ M.reward s a ∧ M.reward s a ≤ 1) ∧
      (∀ s, (∃ a, (s, a) ∈ T) ∨ (∃ a ∈ avail s, (s, a) ∉ T)) ∧
      M.stoppingValueLaw avail T 0 1 ρ < 1 ∧
      {lam : ℝ | 0 ≤ lam ∧ 1 ≤ M.stoppingValueLaw avail T lam 1 ρ}.Nonempty ∧
      M.clearingPrice avail T ρ 1 = 1 / 2 ∧
      sInf {r : ℝ | ∃ π : ℕ → Fin 2 → PMF (Fin 2),
        (∀ h s a, a ∈ (π h s).support → (s, a) ∈ T ∨ a ∈ avail s) ∧
        0 < M.hitProbLaw T π 1 ρ ∧
        r = (1 - ∑ ω : Fin M.horizon → Fin 2 × Fin 2, (M.episodeTrajPMF ρ π ω).toReal *
          M.stoppedRewardSum T ω) / M.hitProbLaw T π 1 ρ} = 1 / 2 := by
  let M : FiniteHorizonMDP (Fin 2) (Fin 2) :=
    { transition := fun _ a ↦ if a = 0 then PMF.pure 1 else PMF.pure 0
      reward := fun s a ↦ if s = 0 ∧ a = 0 then 1 / 2 else 0
      horizon := 2 }
  let avail : Fin 2 → Set (Fin 2) := fun _ ↦ Set.univ
  let T : Set (Fin 2 × Fin 2) := {(1, 0)}
  let ρ : PMF (Fin 2) := PMF.pure 0
  have hnonempty : ∀ s : Fin 2, (∃ a, (s, a) ∈ T) ∨ (∃ a ∈ avail s, (s, a) ∉ T) := fun s ↦ by
    fin_cases s
    · right; exact ⟨0, Set.mem_univ _, by simp [T]⟩
    · left; exact ⟨0, by simp [T]⟩
  have hflt0 : Finset.univ.filter (fun a : Fin 2 ↦ a ∈ avail 0 ∧ ((0 : Fin 2), a) ∉ T) =
      Finset.univ := by ext a; simp [avail, T]
  have hflt1 : Finset.univ.filter (fun a : Fin 2 ↦ a ∈ avail 1 ∧ ((1 : Fin 2), a) ∉ T) = {1} := by
    ext a; fin_cases a <;> simp [avail, T]
  have hval_formula (lam : ℝ) : M.stoppingValueLaw avail T lam 1 ρ = 1 / 2 + max lam 0 := by
    rw [FiniteHorizonMDP.stoppingValueLaw_pure, FiniteHorizonMDP.stoppingValue_def]
    change M.stoppingValueRem avail T lam 2 0 = 1 / 2 + max lam 0
    have hne0 : (Finset.univ.filter
        (fun a : Fin 2 ↦ a ∈ avail 0 ∧ ((0 : Fin 2), a) ∉ T)).Nonempty := by
      rw [hflt0]; exact Finset.univ_nonempty
    have hv10 : M.stoppingValueRem avail T lam 1 0 = 1 / 2 := by
      rw [M.stoppingValueRem_succ_eq_sup'_of_cont_only avail T lam 0 (fun a ↦ by simp [T]) hne0]
      simp only [hflt0, FiniteHorizonMDP.stoppingValueRem_zero, mul_zero,
        Finset.sum_const_zero, add_zero]
      refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun a _ ↦ ?_) ?_
      · fin_cases a <;> simp [M]
      · exact (show (1 / 2 : ℝ) = M.reward 0 0 from by simp [M]).trans_le
          (Finset.le_sup' (fun a : Fin 2 ↦ M.reward 0 a) (Finset.mem_univ 0))
    have hv11 : M.stoppingValueRem avail T lam 1 1 = max lam 0 := by
      have hne1 : (Finset.univ.filter
          (fun a : Fin 2 ↦ a ∈ avail 1 ∧ ((1 : Fin 2), a) ∉ T)).Nonempty := by
        rw [hflt1]; exact Finset.singleton_nonempty 1
      rw [M.stoppingValueRem_succ_eq_max_of_nonempty avail T lam 0 ⟨0, by simp [T]⟩ hne1]
      simp only [hflt1, Finset.sup'_singleton, FiniteHorizonMDP.stoppingValueRem_zero, mul_zero,
        Finset.sum_const_zero, add_zero, show M.reward 1 1 = 0 from by simp [M]]
    rw [M.stoppingValueRem_succ_eq_sup'_of_cont_only avail T lam 1 (fun a ↦ by simp [T]) hne0]
    simp only [hflt0]
    have hq0 : M.reward 0 0 + ∑ s' : Fin 2, (M.transition 0 0 s').toReal *
        M.stoppingValueRem avail T lam 1 s' = 1 / 2 + max lam 0 := by
      have hsum : ∑ s' : Fin 2, (M.transition 0 0 s').toReal *
          M.stoppingValueRem avail T lam 1 s' = max lam 0 := by
        classical
        have h1 : ∑ s' : Fin 2, (M.transition 0 0 s').toReal *
            M.stoppingValueRem avail T lam 1 s' = M.stoppingValueRem avail T lam 1 1 := by
          simp [M, PMF.pure_apply, apply_ite ENNReal.toReal]
        rw [h1, hv11]
      rw [hsum]; simp [M]
    have hq1 : M.reward 0 1 + ∑ s' : Fin 2, (M.transition 0 1 s').toReal *
        M.stoppingValueRem avail T lam 1 s' = 1 / 2 := by
      have hsum : ∑ s' : Fin 2, (M.transition 0 1 s').toReal *
          M.stoppingValueRem avail T lam 1 s' = 1 / 2 := by
        classical
        have h0 : ∑ s' : Fin 2, (M.transition 0 1 s').toReal *
            M.stoppingValueRem avail T lam 1 s' = M.stoppingValueRem avail T lam 1 0 := by
          simp [M, PMF.pure_apply, apply_ite ENNReal.toReal]
        rw [h0, hv10]
      rw [hsum]; simp [M]
    refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun a _ ↦ ?_) ?_
    · fin_cases a
      · dsimp; rw [hq0]
      · dsimp; rw [hq1]; linarith [le_max_right lam 0]
    · rw [← hq0]
      exact Finset.le_sup' (fun a : Fin 2 ↦ M.reward 0 a + ∑ s' : Fin 2,
        (M.transition 0 a s').toReal * M.stoppingValueRem avail T lam 1 s') (Finset.mem_univ 0)
  have hc : M.stoppingValueLaw avail T 0 1 ρ < 1 := by rw [hval_formula 0]; norm_num
  have hne_set : {lam : ℝ | 0 ≤ lam ∧ 1 ≤ M.stoppingValueLaw avail T lam 1 ρ}.Nonempty :=
    ⟨1 / 2, by norm_num, by rw [hval_formula (1 / 2)]; norm_num⟩
  have hcp : M.clearingPrice avail T ρ 1 = 1 / 2 := by
    refine le_antisymm
      (M.clearingPrice_le_of_le avail T ρ 1 (by norm_num) (by rw [hval_formula (1 / 2)]; norm_num))
      (le_csInf hne_set fun lam ⟨h0, hle⟩ ↦ ?_)
    rw [hval_formula lam, max_eq_left h0] at hle; linarith
  have hratio : sInf {r : ℝ | ∃ π : ℕ → Fin 2 → PMF (Fin 2),
      (∀ h s a, a ∈ (π h s).support → (s, a) ∈ T ∨ a ∈ avail s) ∧
      0 < M.hitProbLaw T π 1 ρ ∧
      r = (1 - ∑ ω : Fin M.horizon → Fin 2 × Fin 2, (M.episodeTrajPMF ρ π ω).toReal *
        M.stoppedRewardSum T ω) / M.hitProbLaw T π 1 ρ} = 1 / 2 := by
    rw [← M.clearingPrice_eq_sInf_ratio avail T ρ 1 hnonempty hc hne_set]; exact hcp
  refine ⟨M, avail, T, ρ, rfl, fun s a ↦ by dsimp [M]; split_ifs <;> norm_num,
    hnonempty, hc, hne_set, hcp, hratio⟩

end Witnesses

end PaperLib.ProbabilityTheory

