module

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Partially Observable Markov Decision Processes and Bayesian Belief Updates

This module develops finite-horizon and infinite-horizon Partially Observable Markov Decision
Processes (`ProbabilityTheory.POMDP`) and exact Bayesian belief-state filtering on canonical
`Mathlib` and `TauCeti` probability mass functions (`PMF`), following Sondik (1971),
Kaelbling–Littman–Cassandra (*Artificial Intelligence* 101, 1998), and Baier–Katoen
(*Principles of Model Checking*, Chapter 10):

- The universe-polymorphic structure `ProbabilityTheory.POMDP S A O` with initial states
  `initStates : Set S`, partial action-enabled transition kernel `trans : S → A → Option (PMF S)`,
  and observation distribution kernel `obs : S → A → PMF O` (where `obs s' a o` is the probability
  of observing `o` upon arriving at state `s'` under action `a`).
- Enabled action sets (`POMDP.enabledActions`), post-state supports (`POMDP.postStates`),
  observation supports (`POMDP.obsSupport`), uniform enabled-action compatibility
  (`POMDP.HasUniformEnabledActions`), and the underlying MDP (`POMDP.underlyingMDP`).
- Belief states (`PMF S`), belief-set probability mass (`POMDP.beliefMass`), prior-to-posterior
  predicted state weights (`POMDP.nextStateWeight`), observation likelihood (`POMDP.obsProb`), and
  the normalized Bayesian belief update (`POMDP.bayesUpdate`).
- Exact support evolution (`POMDP.bayesUpdate_support_eq`): the support of the Bayesian posterior
  `M.bayesUpdate b a o hpos` equals the intersection of the one-step reachable support
  `⋃ s ∈ b.support, M.postStates s a` with the observation support `M.obsSupport a o`.
- Concrete two-state noisy-sensor `POMDP (Fin 2) (Fin 2) (Fin 2)` witness verifying non-vacuity,
  exact Bayesian posterior calculation, and support update identities.

## Main declarations

- `ProbabilityTheory.POMDP`, `ProbabilityTheory.POMDP.enabledActions`,
  `ProbabilityTheory.POMDP.postStates`, `ProbabilityTheory.POMDP.obsSupport`,
  `ProbabilityTheory.POMDP.HasUniformEnabledActions`, `ProbabilityTheory.POMDP.underlyingMDP`.
- `ProbabilityTheory.POMDP.beliefMass`, `ProbabilityTheory.POMDP.beliefMass_nonneg`,
  `ProbabilityTheory.POMDP.beliefMass_le_one`, `ProbabilityTheory.POMDP.beliefMass_mono`,
  `ProbabilityTheory.POMDP.BeliefEnabled`, `ProbabilityTheory.POMDP.nextStateWeight`,
  `ProbabilityTheory.POMDP.obsProb`, `ProbabilityTheory.POMDP.obsProb_nonneg`,
  `ProbabilityTheory.POMDP.sum_obsProb_eq_one`.
- `ProbabilityTheory.POMDP.bayesUpdate`, `ProbabilityTheory.POMDP.bayesUpdate_apply`,
  `ProbabilityTheory.POMDP.bayesUpdate_support_eq`.
- `ProbabilityTheory.POMDP.noisyTwoStatePOMDP`,
  `ProbabilityTheory.POMDP.noisyTwoStatePOMDP_bayesUpdate_zero`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal

namespace ProbabilityTheory

universe u v w

/-! ### Partially Observable Markov Decision Processes -/

/-- A Partially Observable Markov Decision Process (`POMDP`) with state space `S`, action space
`A`, and observation space `O`. Partial action availability is encoded by `trans s a : Option
(PMF S)`, where `some p` gives the next-state distribution and `none` indicates that `a` is
disabled at `s`. Upon arriving at `s'` under action `a`, an observation is drawn from
`obs s' a`. -/
@[ext]
structure POMDP (S : Type u) (A : Type v) (O : Type w) where
  /-- Set of initial states $S_0 \subseteq S$. -/
  initStates : Set S
  /-- Partial state transition kernel $T(s, a) \in \mathrm{Option}(\mathrm{Dist}(S))$. -/
  trans : S → A → Option (PMF S)
  /-- State-action observation kernel $Z(s', a) \in \mathrm{Dist}(O)$. -/
  obs : S → A → PMF O

namespace POMDP

variable {S : Type u} {A : Type v} {O : Type w} (M : POMDP S A O)

/-- Set of enabled actions $A_{\mathrm{E}}(s) = \{a \in A \mid T(s, a) \text{ is defined}\}$ at
state `s`. -/
def enabledActions (s : S) : Set A :=
  {a : A | (M.trans s a).isSome}

/-- Definitional unfolding of `POMDP.enabledActions`. -/
lemma enabledActions_def (s : S) :
    M.enabledActions s = {a : A | (M.trans s a).isSome} := rfl

@[simp, grind =]
theorem mem_enabledActions_iff (s : S) (a : A) :
    a ∈ M.enabledActions s ↔ (M.trans s a).isSome := Iff.rfl

/-- One-step successor support $\mathrm{Post}_s(a)$ of state `s` under action `a` (`∅` if `a` is
disabled at `s`). -/
def postStates (s : S) (a : A) : Set S :=
  match M.trans s a with
  | some p => p.support
  | none => ∅

/-- Definitional unfolding of `POMDP.postStates`. -/
lemma postStates_def (s : S) (a : A) :
    M.postStates s a = match M.trans s a with | some p => p.support | none => ∅ := rfl

@[simp]
theorem postStates_of_trans_eq_some {s : S} {a : A} {p : PMF S} (hp : M.trans s a = some p) :
    M.postStates s a = p.support := by
  simp [postStates, hp]

@[simp, grind =]
theorem postStates_of_trans_eq_none {s : S} {a : A} (hp : M.trans s a = none) :
    M.postStates s a = ∅ := by
  simp [postStates, hp]

/-- Set of states `s'` that can emit observation `o` with positive probability under action `a`. -/
def obsSupport (a : A) (o : O) : Set S :=
  {s' : S | o ∈ (M.obs s' a).support}

/-- Definitional unfolding of `POMDP.obsSupport`. -/
lemma obsSupport_def (a : A) (o : O) :
    M.obsSupport a o = {s' : S | o ∈ (M.obs s' a).support} := rfl

@[simp, grind =]
theorem mem_obsSupport_iff (a : A) (o : O) (s' : S) :
    s' ∈ M.obsSupport a o ↔ o ∈ (M.obs s' a).support := Iff.rfl

/-- Observation-uniform enabled actions: any two states that can produce the same observation `o`
under some action admit identical enabled action sets. -/
def HasUniformEnabledActions : Prop :=
  ∀ {s₁ s₂ : S} {a : A} {o : O},
    s₁ ∈ M.obsSupport a o → s₂ ∈ M.obsSupport a o → M.enabledActions s₁ = M.enabledActions s₂

/-- Definitional unfolding of `POMDP.HasUniformEnabledActions`. -/
lemma hasUniformEnabledActions_def :
    M.HasUniformEnabledActions =
      ∀ {s₁ s₂ : S} {a : A} {o : O},
        s₁ ∈ M.obsSupport a o → s₂ ∈ M.obsSupport a o →
          M.enabledActions s₁ = M.enabledActions s₂ := rfl

/-- Underlying MDP transition kernel obtained by forgetting observations, defaulting to `PMF.pure s`
on disabled state-action pairs. -/
def underlyingMDP : S → A → PMF S :=
  fun s a => (M.trans s a).getD (PMF.pure s)

/-- Definitional unfolding of `POMDP.underlyingMDP`. -/
lemma underlyingMDP_def :
    M.underlyingMDP = fun s a => (M.trans s a).getD (PMF.pure s) := rfl

@[simp]
theorem underlyingMDP_of_trans_eq_some {s : S} {a : A} {p : PMF S} (hp : M.trans s a = some p) :
    M.underlyingMDP s a = p := by
  simp [underlyingMDP, hp]

/-! ### Belief Mass, Observation Likelihood, and Bayesian Belief Update -/

/-- Probability mass $b(\Theta) = \sum_{s \in \Theta} b(s)$ assigned by a belief state `b : PMF S`
to a finite subset of states `Θ : Finset S`. -/
def beliefMass (b : PMF S) (Θ : Finset S) : ℝ :=
  ∑ s ∈ Θ, (b s).toReal

/-- Definitional unfolding of `POMDP.beliefMass`. -/
lemma beliefMass_def (b : PMF S) (Θ : Finset S) :
    beliefMass b Θ = ∑ s ∈ Θ, (b s).toReal := rfl

/-- Belief mass of any finite state set is nonnegative. -/
theorem beliefMass_nonneg (b : PMF S) (Θ : Finset S) : 0 ≤ beliefMass b Θ :=
  Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg

/-- Belief mass is monotone with respect to subset inclusion. -/
theorem beliefMass_mono (b : PMF S) {Θ₁ Θ₂ : Finset S} (h : Θ₁ ⊆ Θ₂) :
    beliefMass b Θ₁ ≤ beliefMass b Θ₂ :=
  Finset.sum_le_sum_of_subset_of_nonneg h fun _ _ _ => ENNReal.toReal_nonneg

/-- Belief mass of any finite state set is at most `1`. -/
theorem beliefMass_le_one [Finite S] (b : PMF S) (Θ : Finset S) :
    beliefMass b Θ ≤ 1 := by
  have := Fintype.ofFinite S
  calc beliefMass b Θ ≤ beliefMass b Finset.univ := beliefMass_mono b (Finset.subset_univ Θ)
    _ = 1 := by simp [beliefMass]

@[simp]
theorem beliefMass_empty (b : PMF S) : beliefMass b ∅ = 0 := by
  simp [beliefMass]

@[simp]
theorem beliefMass_univ [Fintype S] (b : PMF S) : beliefMass b Finset.univ = 1 := by
  simp [beliefMass]

/-- An action `a` is enabled at belief `b` if `a` is enabled at every state in `b.support`. -/
def BeliefEnabled (b : PMF S) (a : A) : Prop :=
  ∀ s ∈ b.support, a ∈ M.enabledActions s

/-- Definitional unfolding of `POMDP.BeliefEnabled`. -/
lemma beliefEnabled_def (b : PMF S) (a : A) :
    M.BeliefEnabled b a = ∀ s ∈ b.support, a ∈ M.enabledActions s := rfl

section FiniteBeliefUpdate

variable [Fintype S]

/-- Predicted state weight $\sum_{s \in S} b(s)\,T(s, a)(s')$ prior to conditioning on the new
observation. -/
def nextStateWeight (b : PMF S) (a : A) (s' : S) : ℝ :=
  ∑ s : S, (b s).toReal *
    match M.trans s a with
    | some p => (p s').toReal
    | none => 0

/-- Definitional unfolding of `POMDP.nextStateWeight`. -/
lemma nextStateWeight_def (b : PMF S) (a : A) (s' : S) :
    M.nextStateWeight b a s' =
      ∑ s : S, (b s).toReal *
        match M.trans s a with
        | some p => (p s').toReal
        | none => 0 := rfl

/-- Every predicted state weight is nonnegative. -/
theorem nextStateWeight_nonneg (b : PMF S) (a : A) (s' : S) :
    0 ≤ M.nextStateWeight b a s' := by
  refine Finset.sum_nonneg fun s _ => mul_nonneg ENNReal.toReal_nonneg ?_
  cases M.trans s a <;> simp [ENNReal.toReal_nonneg]

/-- When action `a` is enabled at belief `b`, the predicted state weights sum to `1`. -/
theorem sum_nextStateWeight_eq_one {b : PMF S} {a : A} (hen : M.BeliefEnabled b a) :
    ∑ s' : S, M.nextStateWeight b a s' = 1 := by
  simp only [nextStateWeight]
  rw [Finset.sum_comm]
  have hrow : ∀ s : S,
      (∑ s' : S, (b s).toReal *
        match M.trans s a with
        | some p => (p s').toReal
        | none => 0) = (b s).toReal := by
    intro s
    rw [← Finset.mul_sum]
    by_cases hs : s ∈ b.support
    · obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp (hen s hs)
      simp [hp]
    · rw [PMF.mem_support_iff, not_not] at hs
      simp [hs]
  simp_rw [hrow, PMF.sum_toReal_eq_one]

/-- Observation probability $\Pr(o \mid b, a) = \sum_{s' \in S} Z(s', a)(o)
\sum_{s \in S} b(s)\,T(s, a)(s')$. -/
def obsProb (b : PMF S) (a : A) (o : O) : ℝ :=
  ∑ s' : S, M.nextStateWeight b a s' * (M.obs s' a o).toReal

/-- Definitional unfolding of `POMDP.obsProb`. -/
lemma obsProb_def (b : PMF S) (a : A) (o : O) :
    M.obsProb b a o = ∑ s' : S, M.nextStateWeight b a s' * (M.obs s' a o).toReal := rfl

/-- Observation probabilities are nonnegative. -/
theorem obsProb_nonneg (b : PMF S) (a : A) (o : O) : 0 ≤ M.obsProb b a o :=
  Finset.sum_nonneg fun s' _ => mul_nonneg (M.nextStateWeight_nonneg b a s') ENNReal.toReal_nonneg

/-- When `O` is finite and action `a` is enabled at belief `b`, the observation probabilities
sum to `1`. -/
theorem sum_obsProb_eq_one [Fintype O] {b : PMF S} {a : A} (hen : M.BeliefEnabled b a) :
    ∑ o : O, M.obsProb b a o = 1 := by
  simp only [obsProb]
  rw [Finset.sum_comm]
  have hcol : ∀ s' : S,
      (∑ o : O, M.nextStateWeight b a s' * (M.obs s' a o).toReal) =
        M.nextStateWeight b a s' := by
    intro s'
    rw [← Finset.mul_sum, PMF.sum_toReal_eq_one, mul_one]
  simp_rw [hcol, M.sum_nextStateWeight_eq_one hen]

/-- Bayesian posterior belief distribution $\tau(b, a, o) \in \mathrm{Dist}(S)$ conditioned on
observing `o` with positive probability `0 < M.obsProb b a o`. -/
def bayesUpdate (b : PMF S) (a : A) (o : O) (hpos : 0 < M.obsProb b a o) : PMF S :=
  PMF.ofFintype
    (fun s' => ENNReal.ofReal
      (M.nextStateWeight b a s' * (M.obs s' a o).toReal / M.obsProb b a o))
    (by
      have hterm : ∀ s' : S,
          0 ≤ M.nextStateWeight b a s' * (M.obs s' a o).toReal / M.obsProb b a o :=
        fun s' => div_nonneg
          (mul_nonneg (M.nextStateWeight_nonneg b a s') ENNReal.toReal_nonneg) hpos.le
      rw [← ENNReal.ofReal_sum_of_nonneg (fun s' _ => hterm s'), ENNReal.ofReal_eq_one]
      simp_rw [div_eq_mul_inv]
      rw [← Finset.sum_mul, ← obsProb_def, mul_inv_cancel₀ hpos.ne'])

/-- Pointwise evaluation of the Bayesian belief update $\tau(b, a, o)(s')$. -/
theorem bayesUpdate_apply (b : PMF S) (a : A) (o : O) (hpos : 0 < M.obsProb b a o) (s' : S) :
    (M.bayesUpdate b a o hpos s').toReal =
      M.nextStateWeight b a s' * (M.obs s' a o).toReal / M.obsProb b a o := by
  simp only [bayesUpdate, PMF.ofFintype_apply]
  refine ENNReal.toReal_ofReal (div_nonneg ?_ hpos.le)
  exact mul_nonneg (M.nextStateWeight_nonneg b a s') ENNReal.toReal_nonneg

private lemma pmf_toReal_ne_zero_iff {α : Type*} (p : PMF α) (x : α) :
    (p x).toReal ≠ 0 ↔ p x ≠ 0 := by
  rw [ENNReal.toReal_ne_zero]
  exact ⟨fun h => h.1, fun h => ⟨h, p.apply_ne_top x⟩⟩

/-- Exact support characterization of the Bayesian belief update: a state `s'` lies in
`(M.bayesUpdate b a o hpos).support` iff `s'` is reachable in one step from some state in
`b.support` under action `a` and `s'` can emit observation `o` under action `a`. -/
theorem bayesUpdate_support_eq (b : PMF S) (a : A) (o : O) (hpos : 0 < M.obsProb b a o) :
    (M.bayesUpdate b a o hpos).support =
      (⋃ s ∈ b.support, M.postStates s a) ∩ M.obsSupport a o := by
  ext s'
  rw [PMF.mem_support_iff, ← pmf_toReal_ne_zero_iff,
    M.bayesUpdate_apply, div_ne_zero_iff, mul_ne_zero_iff,
    pmf_toReal_ne_zero_iff, ← PMF.mem_support_iff]
  simp only [Set.mem_inter_iff, Set.mem_iUnion, exists_prop, mem_obsSupport_iff]
  refine ⟨fun ⟨⟨hw, hobs⟩, _⟩ => ?_, fun ⟨⟨s, hs, hpost⟩, hobs⟩ => ?_⟩
  · obtain ⟨s, -, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
    rw [mul_ne_zero_iff, pmf_toReal_ne_zero_iff, ← PMF.mem_support_iff] at hterm
    refine ⟨⟨s, hterm.1, ?_⟩, hobs⟩
    cases htr : M.trans s a with
    | none => simp [htr] at hterm
    | some p =>
      rw [htr] at hterm
      rw [M.postStates_of_trans_eq_some htr, PMF.mem_support_iff, ← pmf_toReal_ne_zero_iff]
      exact hterm.2
  · refine ⟨⟨?_, hobs⟩, hpos.ne'⟩
    have hnonneg : ∀ u ∈ Finset.univ, 0 ≤ (b u).toReal *
        match M.trans u a with
        | some p => (p s').toReal
        | none => 0 := fun u _ => by
      refine mul_nonneg ENNReal.toReal_nonneg ?_
      cases M.trans u a <;> simp [ENNReal.toReal_nonneg]
    have hterm_pos : 0 < (b s).toReal *
        match M.trans s a with
        | some p => (p s').toReal
        | none => 0 := by
      have hs' : b s ≠ 0 := (PMF.mem_support_iff b s).mp hs
      have hbpos : 0 < (b s).toReal :=
        ENNReal.toReal_pos hs' (PMF.apply_ne_top _ _)
      cases htr : M.trans s a with
      | none => simp [htr] at hpost
      | some p =>
        rw [M.postStates_of_trans_eq_some htr, PMF.mem_support_iff] at hpost
        exact mul_pos hbpos (ENNReal.toReal_pos hpost (PMF.apply_ne_top _ _))
    exact ne_of_gt (Finset.sum_pos' hnonneg ⟨s, Finset.mem_univ s, hterm_pos⟩)

end FiniteBeliefUpdate

/-! ### Concrete Two-State Noisy-Sensor POMDP Witness -/

/-- Two-state POMDP (`Fin 2` states, actions, and observations) modeling a hidden binary state
with a symmetric `3/4`-accurate sensor (`obs s a s = 3/4`) and a state-preserving action `0`. -/
def noisyTwoStatePOMDP : POMDP (Fin 2) (Fin 2) (Fin 2) where
  initStates := Set.univ
  trans s _ := some (PMF.pure s)
  obs s _ :=
    PMF.ofFintype
      (fun o => ENNReal.ofReal (if o = s then (3 / 4 : ℝ) else (1 / 4 : ℝ)))
      (by
        rw [Fin.sum_univ_two]
        fin_cases s <;>
          rw [← ENNReal.ofReal_add (by norm_num) (by norm_num), ENNReal.ofReal_eq_one] <;>
          norm_num)

/-- Starting from the uniform prior on `Fin 2`, observing `0` under action `0` in
`noisyTwoStatePOMDP` updates the posterior belief on state `0` to `3/4` and preserves full
support `Set.univ`. -/
theorem noisyTwoStatePOMDP_bayesUpdate_zero :
    let b₀ : PMF (Fin 2) :=
      PMF.ofFintype (fun _ : Fin 2 => ENNReal.ofReal (1 / 2 : ℝ))
        (by
          rw [Fin.sum_univ_two, ← ENNReal.ofReal_add (by norm_num) (by norm_num),
            ENNReal.ofReal_eq_one]
          norm_num)
    ∃ hpos : 0 < noisyTwoStatePOMDP.obsProb b₀ 0 0,
      (noisyTwoStatePOMDP.bayesUpdate b₀ 0 0 hpos 0).toReal = 3 / 4 ∧
      (noisyTwoStatePOMDP.bayesUpdate b₀ 0 0 hpos).support = Set.univ := by
  intro b₀
  have hb₀ : ∀ s : Fin 2, (b₀ s).toReal = 1 / 2 := fun s => by
    simp [b₀, PMF.ofFintype_apply]
  have hobs : noisyTwoStatePOMDP.obsProb b₀ 0 0 = 1 / 2 := by
    simp [obsProb, nextStateWeight, noisyTwoStatePOMDP, hb₀, Fin.sum_univ_two]
    norm_num
  have hpos : 0 < noisyTwoStatePOMDP.obsProb b₀ 0 0 := by linarith
  refine ⟨hpos, ?_, ?_⟩
  · rw [noisyTwoStatePOMDP.bayesUpdate_apply b₀ 0 0 hpos 0, hobs]
    simp [nextStateWeight, noisyTwoStatePOMDP, hb₀, Fin.sum_univ_two]
    norm_num
  · rw [noisyTwoStatePOMDP.bayesUpdate_support_eq b₀ 0 0 hpos]
    ext s'
    fin_cases s' <;> simp [noisyTwoStatePOMDP, b₀, postStates, obsSupport]

end POMDP

end ProbabilityTheory
