module

public import PaperLib.Probability.Decision.StochasticBandit
public import PaperLib.Probability.Moments.ConditionalSubGaussian
public import PaperLib.Probability.Ergodic.StationaryProcess
public import Mathlib.Order.LiminfLimsup

import PaperLib.Analysis.LectureErgodicTransformations.MeanDecorrelation
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Independence.InfinitePi

/-!
# Nonstationary Interactive Bandits and Dynamic Regret

This module develops a universe-polymorphic formalization of Bayesian nonstationary interactive
bandit environments, randomized and deterministic history-dependent policies, causal interaction
traces, measurable optimal action maps, per-period and asymptotic dynamic regret (against both
optimal action maps and arbitrary benchmark action sequences), full-information feedback, and
conditional sub-Gaussian reward bounds.

## Main Definitions

* `ProbabilityTheory.argmaxFintype`: measurable deterministic `argmax` over any finite nonempty
  type `A`.
* `ProbabilityTheory.BanditPolicy`, `ProbabilityTheory.DeterministicPolicy`,
  `ProbabilityTheory.IsMeasurablePolicy`: randomized and deterministic history-dependent policies
  and joint measurability.
* `ProbabilityTheory.nonstationaryTrace`, `ProbabilityTheory.nonstationaryTraceAction`,
  `ProbabilityTheory.nonstationaryTraceOutcome`, `ProbabilityTheory.nonstationaryTraceReward`:
  recursive causal interaction trace and step projections.
* `ProbabilityTheory.NonstationaryBandit`: environment structure packaging a measure, outcome and
  reward maps, and latent state, exogenous noise, and policy seed processes, together with
  potential outcomes/rewards, histories, realized actions/outcomes/rewards, exogenous dynamics,
  mean rewards, optimal action maps, dynamic regret rates, conditional sub-Gaussianity, and
  full-information feedback.

## Main Results

* `ProbabilityTheory.measurable_argmaxFintype`, `ProbabilityTheory.le_argmaxFintype`,
  `ProbabilityTheory.apply_argmaxFintype_eq_sup'`: optimality and measurability of `argmaxFintype`.
* `ProbabilityTheory.nonstationaryTrace_eq_of_eq_lt`,
  `ProbabilityTheory.measurable_nonstationaryTrace`: causality and joint measurability of
  interaction traces.
* `ProbabilityTheory.NonstationaryBandit.isOptimalActionMap_canonicalOptimalActionMap`,
  `ProbabilityTheory.NonstationaryBandit.meanReward_eq_meanReward_zero_of_identDistrib`:
  measurability, optimality, and time-invariance of mean rewards under identically distributed
  noise.
* `ProbabilityTheory.NonstationaryBandit.avgRegretAgainst_eq_integral_sum`,
  `ProbabilityTheory.NonstationaryBandit.avgRegretAgainst_add`,
  `ProbabilityTheory.NonstationaryBandit.avgRegret_eq_avgRegretAgainst_add`: regret linearity and
  benchmark decomposition identities.
* `ProbabilityTheory.NonstationaryBandit.hasSubgaussianRewards_of_mem_Icc`: conditional
  sub-Gaussianity from almost-surely bounded potential rewards.
* `ProbabilityTheory.NonstationaryBandit.exists_nontrivial_nonstationaryBandit`: explicit
  non-degenerate two-armed nonstationary Bernoulli bandit witness under standard Lean axioms.

All results are proved under standard Lean axioms.
-/

public section

namespace ProbabilityTheory

open MeasureTheory Filter
open scoped NNReal ENNReal ProbabilityTheory

/-! ### Measurable Finite `argmax` -/

section ArgmaxFintype

/-- Measurable deterministic `argmax` over any finite nonempty type `A`, obtained by transferring
`ProbabilityTheory.argmaxFin` along `Fintype.equivFin A`. -/
noncomputable def argmaxFintype {A : Type*} [Fintype A] [Nonempty A] (f : A → ℝ) : A :=
  let e := Fintype.equivFin A
  have : NeZero (Fintype.card A) := ⟨Fintype.card_ne_zero⟩
  e.symm (argmaxFin (fun i ↦ f (e.symm i)))

/-- Definitional unfolding of `ProbabilityTheory.argmaxFintype`. -/
theorem argmaxFintype_def {A : Type*} [Fintype A] [Nonempty A] (f : A → ℝ) :
    argmaxFintype f =
      have : NeZero (Fintype.card A) := ⟨Fintype.card_ne_zero⟩
      (Fintype.equivFin A).symm (argmaxFin (fun i ↦ f ((Fintype.equivFin A).symm i))) := by rfl

/-- Optimality of `ProbabilityTheory.argmaxFintype`: every `a : A` satisfies
`f a ≤ f (argmaxFintype f)`. -/
theorem le_argmaxFintype {A : Type*} [Fintype A] [Nonempty A] (f : A → ℝ) (a : A) :
    f a ≤ f (argmaxFintype f) := by
  rw [argmaxFintype_def]
  have : NeZero (Fintype.card A) := ⟨Fintype.card_ne_zero⟩
  simpa using le_argmaxFin (fun i ↦ f ((Fintype.equivFin A).symm i)) ((Fintype.equivFin A) a)

/-- The value of `f` at `argmaxFintype f` equals the finite supremum over `Finset.univ`. -/
theorem apply_argmaxFintype_eq_sup' {A : Type*} [Fintype A] [Nonempty A] (f : A → ℝ) :
    f (argmaxFintype f) = Finset.univ.sup' Finset.univ_nonempty f := by
  refine le_antisymm (Finset.le_sup' f (Finset.mem_univ _)) ?_
  exact Finset.sup'_le Finset.univ_nonempty f fun a _ ↦ le_argmaxFintype f a

/-- Measurability of `ProbabilityTheory.argmaxFintype` from `A → ℝ` (product σ-algebra) to `A`. -/
theorem measurable_argmaxFintype {A : Type*} [Fintype A] [Nonempty A] [MeasurableSpace A] :
    Measurable (argmaxFintype (A := A)) := by
  have : NeZero (Fintype.card A) := ⟨Fintype.card_ne_zero⟩
  have hfun :
      (argmaxFintype (A := A)) =
        fun f ↦ (Fintype.equivFin A).symm
          (argmaxFin (fun i ↦ f ((Fintype.equivFin A).symm i))) := by
    ext f
    exact argmaxFintype_def f
  rw [hfun]
  have hsymm : Measurable ((Fintype.equivFin A).symm : Fin (Fintype.card A) → A) :=
    measurable_of_countable _
  have hpull : Measurable (fun (f : A → ℝ) (i : Fin (Fintype.card A)) ↦
      f ((Fintype.equivFin A).symm i)) :=
    Measurable.of_eval fun i ↦ measurable_pi_apply ((Fintype.equivFin A).symm i)
  exact hsymm.comp (measurable_argmaxFin.comp hpull)

end ArgmaxFintype

/-! ### Policies and Deterministic Pathwise Traces -/

section PoliciesAndTrace

/-- Randomized history-dependent bandit policy mapping the round index `t`, the length-`t`
action-outcome history, and a randomization seed to an action in `A`. -/
abbrev BanditPolicy (A O Seed : Type*) := (t : ℕ) → (Fin t → A × O) → Seed → A

/-- Deterministic history-dependent bandit policy mapping the round index `t` and the length-`t`
action-outcome history to an action in `A`. -/
abbrev DeterministicPolicy (A O : Type*) := (t : ℕ) → (Fin t → A × O) → A

/-- Embeds a deterministic history-dependent policy as a randomized policy ignoring its seed. -/
abbrev DeterministicPolicy.toBanditPolicy {A O Seed : Type*} (ψ : DeterministicPolicy A O) :
    BanditPolicy A O Seed :=
  fun t h _ ↦ ψ t h

/-- A randomized bandit policy is measurable if its uncurried action rule `(h, s) ↦ π t h s` is
jointly measurable at every round `t`. -/
def IsMeasurablePolicy {A O Seed : Type*} [MeasurableSpace A] [MeasurableSpace O]
    [MeasurableSpace Seed] (π : BanditPolicy A O Seed) : Prop :=
  ∀ t, Measurable (Function.uncurry (π t))

/-- Definitional unfolding of `ProbabilityTheory.IsMeasurablePolicy`. -/
theorem isMeasurablePolicy_def {A O Seed : Type*} [MeasurableSpace A] [MeasurableSpace O]
    [MeasurableSpace Seed] (π : BanditPolicy A O Seed) :
    IsMeasurablePolicy π = ∀ t, Measurable (Function.uncurry (π t)) := by rfl

/-- Characterization of `ProbabilityTheory.IsMeasurablePolicy`. -/
@[simp]
theorem isMeasurablePolicy_iff {A O Seed : Type*} [MeasurableSpace A] [MeasurableSpace O]
    [MeasurableSpace Seed] (π : BanditPolicy A O Seed) :
    IsMeasurablePolicy π ↔ ∀ t, Measurable (Function.uncurry (π t)) := by rfl

/-- A measurable deterministic policy embeds as a measurable randomized policy. -/
theorem DeterministicPolicy.isMeasurablePolicy_toBanditPolicy {A O Seed : Type*}
    [MeasurableSpace A] [MeasurableSpace O] [MeasurableSpace Seed]
    {ψ : DeterministicPolicy A O} (hψ : ∀ t, Measurable (ψ t)) :
    IsMeasurablePolicy (ψ.toBanditPolicy (Seed := Seed)) := by
  rw [isMeasurablePolicy_iff]
  exact fun t ↦ (hψ t).comp measurable_fst

/-- Deterministic pathwise interaction trace of length `t` generated by outcome map `g`,
policy `π`, latent state trajectory `θ`, noise trajectory `w`, and seed trajectory `s`. -/
def nonstationaryTrace {A Θ O W Seed : Type*} (g : A → Θ → W → O) (π : BanditPolicy A O Seed)
    (θ : ℕ → Θ) (w : ℕ → W) (s : ℕ → Seed) : (t : ℕ) → Fin t → A × O
  | 0 => Fin.elim0
  | t + 1 =>
    let h := nonstationaryTrace g π θ w s t
    let a := π t h (s t)
    Fin.snoc h (a, g a (θ t) (w t))

/-- Action selected at round `t` along `ProbabilityTheory.nonstationaryTrace`. -/
def nonstationaryTraceAction {A Θ O W Seed : Type*} (g : A → Θ → W → O)
    (π : BanditPolicy A O Seed) (θ : ℕ → Θ) (w : ℕ → W) (s : ℕ → Seed) (t : ℕ) : A :=
  π t (nonstationaryTrace g π θ w s t) (s t)

/-- Outcome realized at round `t` along `ProbabilityTheory.nonstationaryTrace`. -/
def nonstationaryTraceOutcome {A Θ O W Seed : Type*} (g : A → Θ → W → O)
    (π : BanditPolicy A O Seed) (θ : ℕ → Θ) (w : ℕ → W) (s : ℕ → Seed) (t : ℕ) : O :=
  g (nonstationaryTraceAction g π θ w s t) (θ t) (w t)

/-- Reward realized at round `t` along `ProbabilityTheory.nonstationaryTrace` under reward map
`r`. -/
def nonstationaryTraceReward {A Θ O W Seed : Type*} (g : A → Θ → W → O) (r : O → A → ℝ)
    (π : BanditPolicy A O Seed) (θ : ℕ → Θ) (w : ℕ → W) (s : ℕ → Seed) (t : ℕ) : ℝ :=
  r (nonstationaryTraceOutcome g π θ w s t) (nonstationaryTraceAction g π θ w s t)

/-- Definitional unfolding of `ProbabilityTheory.nonstationaryTraceAction`. -/
theorem nonstationaryTraceAction_def {A Θ O W Seed : Type*} (g : A → Θ → W → O)
    (π : BanditPolicy A O Seed) (θ : ℕ → Θ) (w : ℕ → W) (s : ℕ → Seed) (t : ℕ) :
    nonstationaryTraceAction g π θ w s t = π t (nonstationaryTrace g π θ w s t) (s t) := by rfl

/-- Definitional unfolding of `ProbabilityTheory.nonstationaryTraceOutcome`. -/
theorem nonstationaryTraceOutcome_def {A Θ O W Seed : Type*} (g : A → Θ → W → O)
    (π : BanditPolicy A O Seed) (θ : ℕ → Θ) (w : ℕ → W) (s : ℕ → Seed) (t : ℕ) :
    nonstationaryTraceOutcome g π θ w s t =
      g (nonstationaryTraceAction g π θ w s t) (θ t) (w t) := by rfl

/-- Definitional unfolding of `ProbabilityTheory.nonstationaryTraceReward`. -/
theorem nonstationaryTraceReward_def {A Θ O W Seed : Type*} (g : A → Θ → W → O) (r : O → A → ℝ)
    (π : BanditPolicy A O Seed) (θ : ℕ → Θ) (w : ℕ → W) (s : ℕ → Seed) (t : ℕ) :
    nonstationaryTraceReward g r π θ w s t =
      r (nonstationaryTraceOutcome g π θ w s t) (nonstationaryTraceAction g π θ w s t) := by rfl

/-- At horizon `0`, the pathwise trace is `Fin.elim0`. -/
@[simp, grind =]
theorem nonstationaryTrace_zero {A Θ O W Seed : Type*} (g : A → Θ → W → O)
    (π : BanditPolicy A O Seed) (θ : ℕ → Θ) (w : ℕ → W) (s : ℕ → Seed) :
    nonstationaryTrace g π θ w s 0 = Fin.elim0 := by rfl

/-- One-step recursion appending the round-`t` action-outcome pair to the pathwise trace. -/
theorem nonstationaryTrace_succ {A Θ O W Seed : Type*} (g : A → Θ → W → O)
    (π : BanditPolicy A O Seed) (θ : ℕ → Θ) (w : ℕ → W) (s : ℕ → Seed) (t : ℕ) :
    nonstationaryTrace g π θ w s (t + 1) =
      Fin.snoc (nonstationaryTrace g π θ w s t)
        (nonstationaryTraceAction g π θ w s t, nonstationaryTraceOutcome g π θ w s t) := by rfl

/-- Prior coordinates `k.castSucc` of `nonstationaryTrace` at `t + 1` agree with the length-`t`
trace. -/
@[simp, grind =]
theorem nonstationaryTrace_castSucc {A Θ O W Seed : Type*} (g : A → Θ → W → O)
    (π : BanditPolicy A O Seed) (θ : ℕ → Θ) (w : ℕ → W) (s : ℕ → Seed) (t : ℕ) (k : Fin t) :
    nonstationaryTrace g π θ w s (t + 1) k.castSucc = nonstationaryTrace g π θ w s t k := by
  rw [nonstationaryTrace_succ, Fin.snoc_castSucc]

/-- Final coordinate `Fin.last t` of `nonstationaryTrace` at `t + 1` records the round-`t`
action and outcome. -/
@[simp, grind =]
theorem nonstationaryTrace_last {A Θ O W Seed : Type*} (g : A → Θ → W → O)
    (π : BanditPolicy A O Seed) (θ : ℕ → Θ) (w : ℕ → W) (s : ℕ → Seed) (t : ℕ) :
    nonstationaryTrace g π θ w s (t + 1) (Fin.last t) =
      (nonstationaryTraceAction g π θ w s t, nonstationaryTraceOutcome g π θ w s t) := by
  rw [nonstationaryTrace_succ, Fin.snoc_last]

/-- Causality of `ProbabilityTheory.nonstationaryTrace`: the length-`t` trace depends on
`(θ, w, s)` only through coordinates strictly preceding `t`. -/
theorem nonstationaryTrace_eq_of_eq_lt {A Θ O W Seed : Type*} (g : A → Θ → W → O)
    (π : BanditPolicy A O Seed) {θ θ' : ℕ → Θ} {w w' : ℕ → W} {s s' : ℕ → Seed} {t : ℕ}
    (hθ : ∀ k < t, θ k = θ' k) (hw : ∀ k < t, w k = w' k) (hs : ∀ k < t, s k = s' k) :
    nonstationaryTrace g π θ w s t = nonstationaryTrace g π θ' w' s' t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hprev := ih (fun k hk ↦ hθ k (Nat.lt_succ_of_lt hk))
      (fun k hk ↦ hw k (Nat.lt_succ_of_lt hk)) (fun k hk ↦ hs k (Nat.lt_succ_of_lt hk))
    have hθt : θ t = θ' t := hθ t (Nat.lt_succ_self t)
    have hwt : w t = w' t := hw t (Nat.lt_succ_self t)
    have hst : s t = s' t := hs t (Nat.lt_succ_self t)
    rw [nonstationaryTrace_succ, nonstationaryTrace_succ]
    simp only [nonstationaryTraceAction_def, nonstationaryTraceOutcome_def, hprev, hθt, hwt, hst]

/-- Joint measurability of `ProbabilityTheory.nonstationaryTrace` in the full latent state,
noise, and seed trajectories under joint measurability of `g` and `π`. -/
theorem measurable_nonstationaryTrace {A Θ O W Seed : Type*}
    [MeasurableSpace A] [MeasurableSpace Θ] [MeasurableSpace O]
    [MeasurableSpace W] [MeasurableSpace Seed]
    {g : A → Θ → W → O} (hg : Measurable (fun p : A × Θ × W ↦ g p.1 p.2.1 p.2.2))
    {π : BanditPolicy A O Seed} (hπ : IsMeasurablePolicy π) (t : ℕ) :
    Measurable (fun p : (ℕ → Θ) × (ℕ → W) × (ℕ → Seed) ↦
      nonstationaryTrace g π p.1 p.2.1 p.2.2 t) := by
  induction t with
  | zero =>
    simpa only [nonstationaryTrace_zero] using measurable_const
  | succ t ih =>
    have ha : Measurable (fun p : (ℕ → Θ) × (ℕ → W) × (ℕ → Seed) ↦
        nonstationaryTraceAction g π p.1 p.2.1 p.2.2 t) := by
      have hseed : Measurable (fun p : (ℕ → Θ) × (ℕ → W) × (ℕ → Seed) ↦ p.2.2 t) :=
        (measurable_pi_apply t).comp (measurable_snd.comp measurable_snd)
      exact (hπ t).comp (ih.prodMk hseed)
    have ho : Measurable (fun p : (ℕ → Θ) × (ℕ → W) × (ℕ → Seed) ↦
        nonstationaryTraceOutcome g π p.1 p.2.1 p.2.2 t) := by
      have hθ : Measurable (fun p : (ℕ → Θ) × (ℕ → W) × (ℕ → Seed) ↦ p.1 t) :=
        (measurable_pi_apply t).comp measurable_fst
      have hw : Measurable (fun p : (ℕ → Θ) × (ℕ → W) × (ℕ → Seed) ↦ p.2.1 t) :=
        (measurable_pi_apply t).comp (measurable_fst.comp measurable_snd)
      exact hg.comp (ha.prodMk (hθ.prodMk hw))
    refine Measurable.of_eval fun k ↦ Fin.lastCases ?_ (fun j ↦ ?_) k
    · simp only [nonstationaryTrace_last]
      exact ha.prodMk ho
    · simp only [nonstationaryTrace_castSucc]
      exact (measurable_pi_apply j).comp ih

end PoliciesAndTrace

/-! ### Nonstationary Bandit Environment -/

/-- Bayesian nonstationary interactive bandit environment consisting of a base measure `P`,
outcome and reward maps, a latent state process `state`, an exogenous noise process `noise`, and
an exogenous policy randomization seed process `seed`. -/
@[ext]
structure NonstationaryBandit (Ω A Θ O W Seed : Type*)
    [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace Θ]
    [MeasurableSpace O] [MeasurableSpace W] [MeasurableSpace Seed] where
  /-- Base measure on the sample space `Ω`. -/
  P : Measure Ω
  /-- Outcome transition map `(a, ϑ, w) ↦ g(a, ϑ, w)`. -/
  outcomeMap : A → Θ → W → O
  /-- Reward function `(o, a) ↦ R(o, a)`. -/
  rewardMap : O → A → ℝ
  /-- Latent nonstationary state process `Θ_t`. -/
  state : ℕ → Ω → Θ
  /-- Exogenous per-period noise process `W_t`. -/
  noise : ℕ → Ω → W
  /-- Exogenous policy randomization seed process `S_t`. -/
  seed : ℕ → Ω → Seed

namespace NonstationaryBandit

variable {Ω A Θ O W Seed : Type*}
  [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace Θ]
  [MeasurableSpace O] [MeasurableSpace W] [MeasurableSpace Seed]

/-- Replaces the latent state process of `env` with a deterministic state trajectory `θ'`. -/
def withState (env : NonstationaryBandit Ω A Θ O W Seed) (θ' : ℕ → Θ) :
    NonstationaryBandit Ω A Θ O W Seed :=
  { env with state := fun t _ ↦ θ' t }

/-- Base measure of `withState`. -/
@[simp]
theorem withState_P (env : NonstationaryBandit Ω A Θ O W Seed) (θ' : ℕ → Θ) :
    (env.withState θ').P = env.P := by rfl

/-- Outcome map of `withState`. -/
@[simp]
theorem withState_outcomeMap (env : NonstationaryBandit Ω A Θ O W Seed) (θ' : ℕ → Θ) :
    (env.withState θ').outcomeMap = env.outcomeMap := by rfl

/-- Reward map of `withState`. -/
@[simp]
theorem withState_rewardMap (env : NonstationaryBandit Ω A Θ O W Seed) (θ' : ℕ → Θ) :
    (env.withState θ').rewardMap = env.rewardMap := by rfl

/-- State process of `withState`. -/
@[simp]
theorem withState_state (env : NonstationaryBandit Ω A Θ O W Seed) (θ' : ℕ → Θ) (t : ℕ) (ω : Ω) :
    (env.withState θ').state t ω = θ' t := by rfl

/-- Noise process of `withState`. -/
@[simp]
theorem withState_noise (env : NonstationaryBandit Ω A Θ O W Seed) (θ' : ℕ → Θ) :
    (env.withState θ').noise = env.noise := by rfl

/-- Seed process of `withState`. -/
@[simp]
theorem withState_seed (env : NonstationaryBandit Ω A Θ O W Seed) (θ' : ℕ → Θ) :
    (env.withState θ').seed = env.seed := by rfl

/-- Potential outcome observed when taking action `a` at round `t` on sample point `ω`. -/
def potentialOutcome (env : NonstationaryBandit Ω A Θ O W Seed) (t : ℕ) (a : A) (ω : Ω) : O :=
  env.outcomeMap a (env.state t ω) (env.noise t ω)

/-- Definitional unfolding of `potentialOutcome`. -/
theorem potentialOutcome_def (env : NonstationaryBandit Ω A Θ O W Seed) :
    env.potentialOutcome = fun t a ω ↦ env.outcomeMap a (env.state t ω) (env.noise t ω) := by rfl

/-- Pointwise evaluation of `potentialOutcome`. -/
@[simp]
theorem potentialOutcome_apply (env : NonstationaryBandit Ω A Θ O W Seed) (t : ℕ) (a : A)
    (ω : Ω) :
    env.potentialOutcome t a ω = env.outcomeMap a (env.state t ω) (env.noise t ω) := by rfl

/-- Potential reward received when taking action `a` at round `t` on sample point `ω`. -/
def potentialReward (env : NonstationaryBandit Ω A Θ O W Seed) (t : ℕ) (a : A) (ω : Ω) : ℝ :=
  env.rewardMap (env.potentialOutcome t a ω) a

/-- Definitional unfolding of `potentialReward`. -/
theorem potentialReward_def (env : NonstationaryBandit Ω A Θ O W Seed) :
    env.potentialReward = fun t a ω ↦ env.rewardMap (env.potentialOutcome t a ω) a := by rfl

/-- Pointwise evaluation of `potentialReward`. -/
@[simp]
theorem potentialReward_apply (env : NonstationaryBandit Ω A Θ O W Seed) (t : ℕ) (a : A)
    (ω : Ω) :
    env.potentialReward t a ω = env.rewardMap (env.potentialOutcome t a ω) a := by rfl

/-- Length-`t` action-outcome history realized by policy `π` in environment `env`. -/
def history (env : NonstationaryBandit Ω A Θ O W Seed) (π : BanditPolicy A O Seed) (t : ℕ)
    (ω : Ω) : Fin t → A × O :=
  nonstationaryTrace env.outcomeMap π (fun k ↦ env.state k ω) (fun k ↦ env.noise k ω)
    (fun k ↦ env.seed k ω) t

/-- Definitional unfolding of `history`. -/
theorem history_def (env : NonstationaryBandit Ω A Θ O W Seed) (π : BanditPolicy A O Seed) :
    env.history π = fun t ω ↦
      nonstationaryTrace env.outcomeMap π (fun k ↦ env.state k ω) (fun k ↦ env.noise k ω)
        (fun k ↦ env.seed k ω) t := by rfl

/-- Pointwise evaluation of `history` as a pathwise trace. -/
theorem history_apply (env : NonstationaryBandit Ω A Θ O W Seed) (π : BanditPolicy A O Seed)
    (t : ℕ) (ω : Ω) :
    env.history π t ω =
      nonstationaryTrace env.outcomeMap π (fun k ↦ env.state k ω) (fun k ↦ env.noise k ω)
        (fun k ↦ env.seed k ω) t := by rfl

/-- Action chosen by policy `π` at round `t`. -/
def action (env : NonstationaryBandit Ω A Θ O W Seed) (π : BanditPolicy A O Seed) (t : ℕ)
    (ω : Ω) : A :=
  π t (env.history π t ω) (env.seed t ω)

/-- Definitional unfolding of `action`. -/
theorem action_def (env : NonstationaryBandit Ω A Θ O W Seed) (π : BanditPolicy A O Seed) :
    env.action π = fun t ω ↦ π t (env.history π t ω) (env.seed t ω) := by rfl

/-- Pointwise evaluation of `action`. -/
@[simp]
theorem action_apply (env : NonstationaryBandit Ω A Θ O W Seed) (π : BanditPolicy A O Seed)
    (t : ℕ) (ω : Ω) :
    env.action π t ω = π t (env.history π t ω) (env.seed t ω) := by rfl

/-- Outcome observed under policy `π` at round `t`. -/
def outcome (env : NonstationaryBandit Ω A Θ O W Seed) (π : BanditPolicy A O Seed) (t : ℕ)
    (ω : Ω) : O :=
  env.potentialOutcome t (env.action π t ω) ω

/-- Definitional unfolding of `outcome`. -/
theorem outcome_def (env : NonstationaryBandit Ω A Θ O W Seed) (π : BanditPolicy A O Seed) :
    env.outcome π = fun t ω ↦ env.potentialOutcome t (env.action π t ω) ω := by rfl

/-- Pointwise evaluation of `outcome`. -/
@[simp]
theorem outcome_apply (env : NonstationaryBandit Ω A Θ O W Seed) (π : BanditPolicy A O Seed)
    (t : ℕ) (ω : Ω) :
    env.outcome π t ω = env.potentialOutcome t (env.action π t ω) ω := by rfl

/-- Reward realized under policy `π` at round `t`. -/
def reward (env : NonstationaryBandit Ω A Θ O W Seed) (π : BanditPolicy A O Seed) (t : ℕ)
    (ω : Ω) : ℝ :=
  env.potentialReward t (env.action π t ω) ω

/-- Definitional unfolding of `reward`. -/
theorem reward_def (env : NonstationaryBandit Ω A Θ O W Seed) (π : BanditPolicy A O Seed) :
    env.reward π = fun t ω ↦ env.potentialReward t (env.action π t ω) ω := by rfl

/-- Pointwise evaluation of `reward`. -/
@[simp]
theorem reward_apply (env : NonstationaryBandit Ω A Θ O W Seed) (π : BanditPolicy A O Seed)
    (t : ℕ) (ω : Ω) :
    env.reward π t ω = env.potentialReward t (env.action π t ω) ω := by rfl

/-- At horizon `0`, the realized history is `Fin.elim0`. -/
@[simp, grind =]
theorem history_zero (env : NonstationaryBandit Ω A Θ O W Seed) (π : BanditPolicy A O Seed)
    (ω : Ω) :
    env.history π 0 ω = Fin.elim0 := by rfl

/-- Prior coordinates `k.castSucc` of `env.history π (t + 1) ω` agree with `env.history π t ω k`. -/
@[simp, grind =]
theorem history_castSucc (env : NonstationaryBandit Ω A Θ O W Seed) (π : BanditPolicy A O Seed)
    (t : ℕ) (k : Fin t) (ω : Ω) :
    env.history π (t + 1) ω k.castSucc = env.history π t ω k :=
  nonstationaryTrace_castSucc env.outcomeMap π _ _ _ t k

/-- Final coordinate `Fin.last t` of `env.history π (t + 1) ω` records the round-`t` action and
outcome. -/
@[simp, grind =]
theorem history_last (env : NonstationaryBandit Ω A Θ O W Seed) (π : BanditPolicy A O Seed)
    (t : ℕ) (ω : Ω) :
    env.history π (t + 1) ω (Fin.last t) = (env.action π t ω, env.outcome π t ω) :=
  nonstationaryTrace_last env.outcomeMap π _ _ _ t

/-- Joint measurability of the outcome map, reward map, and state, noise, and seed processes. -/
def IsMeasurableEnv (env : NonstationaryBandit Ω A Θ O W Seed) : Prop :=
  Measurable (fun p : A × Θ × W ↦ env.outcomeMap p.1 p.2.1 p.2.2) ∧
    Measurable (Function.uncurry env.rewardMap) ∧
    (∀ t, Measurable (env.state t)) ∧
    (∀ t, Measurable (env.noise t)) ∧
    (∀ t, Measurable (env.seed t))

/-- Definitional unfolding of `IsMeasurableEnv`. -/
theorem isMeasurableEnv_def (env : NonstationaryBandit Ω A Θ O W Seed) :
    env.IsMeasurableEnv =
      (Measurable (fun p : A × Θ × W ↦ env.outcomeMap p.1 p.2.1 p.2.2) ∧
        Measurable (Function.uncurry env.rewardMap) ∧
        (∀ t, Measurable (env.state t)) ∧
        (∀ t, Measurable (env.noise t)) ∧
        (∀ t, Measurable (env.seed t))) := by rfl

/-- Characterization of `IsMeasurableEnv`. -/
@[simp]
theorem isMeasurableEnv_iff (env : NonstationaryBandit Ω A Θ O W Seed) :
    env.IsMeasurableEnv ↔
      Measurable (fun p : A × Θ × W ↦ env.outcomeMap p.1 p.2.1 p.2.2) ∧
        Measurable (Function.uncurry env.rewardMap) ∧
        (∀ t, Measurable (env.state t)) ∧
        (∀ t, Measurable (env.noise t)) ∧
        (∀ t, Measurable (env.seed t)) := by rfl

/-- Exogenous noise and policy randomization assumptions: i.i.d. noise independent of the state
trajectory, and seed trajectory independent of `(state, noise)`. -/
def HasExogenousDynamics (env : NonstationaryBandit Ω A Θ O W Seed) : Prop :=
  iIndepFun env.noise env.P ∧
    (∀ t, IdentDistrib (env.noise t) (env.noise 0) env.P env.P) ∧
    (fun ω t ↦ env.noise t ω) ⟂ᵢ[env.P] (fun ω t ↦ env.state t ω) ∧
    (fun ω t ↦ env.seed t ω) ⟂ᵢ[env.P]
      (fun ω ↦ (fun t ↦ env.state t ω, fun t ↦ env.noise t ω))

/-- Definitional unfolding of `HasExogenousDynamics`. -/
theorem hasExogenousDynamics_def (env : NonstationaryBandit Ω A Θ O W Seed) :
    env.HasExogenousDynamics =
      (iIndepFun env.noise env.P ∧
        (∀ t, IdentDistrib (env.noise t) (env.noise 0) env.P env.P) ∧
        (fun ω t ↦ env.noise t ω) ⟂ᵢ[env.P] (fun ω t ↦ env.state t ω) ∧
        (fun ω t ↦ env.seed t ω) ⟂ᵢ[env.P]
          (fun ω ↦ (fun t ↦ env.state t ω, fun t ↦ env.noise t ω))) := by rfl

/-- Characterization of `HasExogenousDynamics`. -/
@[simp]
theorem hasExogenousDynamics_iff (env : NonstationaryBandit Ω A Θ O W Seed) :
    env.HasExogenousDynamics ↔
      iIndepFun env.noise env.P ∧
        (∀ t, IdentDistrib (env.noise t) (env.noise 0) env.P env.P) ∧
        (fun ω t ↦ env.noise t ω) ⟂ᵢ[env.P] (fun ω t ↦ env.state t ω) ∧
        (fun ω t ↦ env.seed t ω) ⟂ᵢ[env.P]
          (fun ω ↦ (fun t ↦ env.state t ω, fun t ↦ env.noise t ω)) := by rfl

/-- Expected reward of action `a` at round `t` given fixed latent state `ϑ`. -/
noncomputable def meanReward (env : NonstationaryBandit Ω A Θ O W Seed) (t : ℕ) (a : A)
    (ϑ : Θ) : ℝ :=
  ∫ ω, env.rewardMap (env.outcomeMap a ϑ (env.noise t ω)) a ∂env.P

/-- Definitional unfolding of `meanReward`. -/
theorem meanReward_def (env : NonstationaryBandit Ω A Θ O W Seed) (t : ℕ) (a : A) (ϑ : Θ) :
    env.meanReward t a ϑ =
      ∫ ω, env.rewardMap (env.outcomeMap a ϑ (env.noise t ω)) a ∂env.P := by rfl

/-- Optimal expected reward over a finite nonempty action space at round `t` and latent state
`ϑ`. -/
noncomputable def optimalMeanReward (env : NonstationaryBandit Ω A Θ O W Seed)
    [Fintype A] [Nonempty A] (t : ℕ) (ϑ : Θ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun a ↦ env.meanReward t a ϑ)

/-- Definitional unfolding of `optimalMeanReward`. -/
theorem optimalMeanReward_def (env : NonstationaryBandit Ω A Θ O W Seed)
    [Fintype A] [Nonempty A] (t : ℕ) (ϑ : Θ) :
    env.optimalMeanReward t ϑ =
      Finset.univ.sup' Finset.univ_nonempty (fun a ↦ env.meanReward t a ϑ) := by rfl

/-- A time-indexed measurable map `aStar : ℕ → Θ → A` is an optimal action map if `aStar t ϑ`
maximizes `env.meanReward t · ϑ` for every round `t` and latent state `ϑ`. -/
def IsOptimalActionMap (env : NonstationaryBandit Ω A Θ O W Seed) (aStar : ℕ → Θ → A) : Prop :=
  (∀ t, Measurable (aStar t)) ∧
    ∀ t ϑ a, env.meanReward t a ϑ ≤ env.meanReward t (aStar t ϑ) ϑ

/-- Definitional unfolding of `IsOptimalActionMap`. -/
theorem isOptimalActionMap_def (env : NonstationaryBandit Ω A Θ O W Seed) (aStar : ℕ → Θ → A) :
    env.IsOptimalActionMap aStar =
      ((∀ t, Measurable (aStar t)) ∧
        ∀ t ϑ a, env.meanReward t a ϑ ≤ env.meanReward t (aStar t ϑ) ϑ) := by rfl

/-- Characterization of `IsOptimalActionMap`. -/
@[simp]
theorem isOptimalActionMap_iff (env : NonstationaryBandit Ω A Θ O W Seed) (aStar : ℕ → Θ → A) :
    env.IsOptimalActionMap aStar ↔
      (∀ t, Measurable (aStar t)) ∧
        ∀ t ϑ a, env.meanReward t a ϑ ≤ env.meanReward t (aStar t ϑ) ϑ := by rfl

/-- Canonical optimal action map over a finite nonempty action space, selecting
`argmaxFintype (fun a ↦ env.meanReward t a ϑ)`. -/
noncomputable def canonicalOptimalActionMap (env : NonstationaryBandit Ω A Θ O W Seed)
    [Fintype A] [Nonempty A] (t : ℕ) (ϑ : Θ) : A :=
  argmaxFintype (fun a ↦ env.meanReward t a ϑ)

/-- Definitional unfolding of `canonicalOptimalActionMap`. -/
theorem canonicalOptimalActionMap_def (env : NonstationaryBandit Ω A Θ O W Seed)
    [Fintype A] [Nonempty A] (t : ℕ) (ϑ : Θ) :
    env.canonicalOptimalActionMap t ϑ = argmaxFintype (fun a ↦ env.meanReward t a ϑ) := by rfl

/-- Random optimal action process induced by evaluating `aStar` along the latent state process. -/
def optimalAction (env : NonstationaryBandit Ω A Θ O W Seed) (aStar : ℕ → Θ → A) (t : ℕ)
    (ω : Ω) : A :=
  aStar t (env.state t ω)

/-- Definitional unfolding of `optimalAction`. -/
theorem optimalAction_def (env : NonstationaryBandit Ω A Θ O W Seed) (aStar : ℕ → Θ → A) :
    env.optimalAction aStar = fun t ω ↦ aStar t (env.state t ω) := by rfl

/-- Pointwise evaluation of `optimalAction`. -/
@[simp]
theorem optimalAction_apply (env : NonstationaryBandit Ω A Θ O W Seed) (aStar : ℕ → Θ → A)
    (t : ℕ) (ω : Ω) :
    env.optimalAction aStar t ω = aStar t (env.state t ω) := by rfl

/-- Expected per-period dynamic regret of policy `π` against benchmark action sequence `A_bench`
at round `t`. -/
noncomputable def periodRegretAgainst (env : NonstationaryBandit Ω A Θ O W Seed)
    (π : BanditPolicy A O Seed) (A_bench : ℕ → Ω → A) (t : ℕ) : ℝ :=
  ∫ ω, (env.potentialReward t (A_bench t ω) ω - env.reward π t ω) ∂env.P

/-- Definitional unfolding of `periodRegretAgainst`. -/
theorem periodRegretAgainst_def (env : NonstationaryBandit Ω A Θ O W Seed)
    (π : BanditPolicy A O Seed) (A_bench : ℕ → Ω → A) (t : ℕ) :
    env.periodRegretAgainst π A_bench t =
      ∫ ω, (env.potentialReward t (A_bench t ω) ω - env.reward π t ω) ∂env.P := by rfl

/-- Time-averaged dynamic regret of policy `π` against benchmark action sequence `A_bench` over
horizon `T`. -/
noncomputable def avgRegretAgainst (env : NonstationaryBandit Ω A Θ O W Seed)
    (π : BanditPolicy A O Seed) (A_bench : ℕ → Ω → A) (T : ℕ) : ℝ :=
  (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, env.periodRegretAgainst π A_bench t

/-- Definitional unfolding of `avgRegretAgainst`. -/
theorem avgRegretAgainst_def (env : NonstationaryBandit Ω A Θ O W Seed)
    (π : BanditPolicy A O Seed) (A_bench : ℕ → Ω → A) (T : ℕ) :
    env.avgRegretAgainst π A_bench T =
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, env.periodRegretAgainst π A_bench t := by rfl

/-- Asymptotic upper time-averaged dynamic regret rate of policy `π` against benchmark action
sequence `A_bench`. -/
noncomputable def regretRateAgainst (env : NonstationaryBandit Ω A Θ O W Seed)
    (π : BanditPolicy A O Seed) (A_bench : ℕ → Ω → A) : ℝ :=
  Filter.limsup (fun T ↦ env.avgRegretAgainst π A_bench T) Filter.atTop

/-- Definitional unfolding of `regretRateAgainst`. -/
theorem regretRateAgainst_def (env : NonstationaryBandit Ω A Θ O W Seed)
    (π : BanditPolicy A O Seed) (A_bench : ℕ → Ω → A) :
    env.regretRateAgainst π A_bench =
      Filter.limsup (fun T ↦ env.avgRegretAgainst π A_bench T) Filter.atTop := by rfl

/-- Time-averaged dynamic regret of policy `π` against an optimal action map `aStar` over
horizon `T`. -/
noncomputable def avgRegret (env : NonstationaryBandit Ω A Θ O W Seed)
    (π : BanditPolicy A O Seed) (aStar : ℕ → Θ → A) (T : ℕ) : ℝ :=
  env.avgRegretAgainst π (env.optimalAction aStar) T

/-- Definitional unfolding of `avgRegret`. -/
theorem avgRegret_def (env : NonstationaryBandit Ω A Θ O W Seed)
    (π : BanditPolicy A O Seed) (aStar : ℕ → Θ → A) (T : ℕ) :
    env.avgRegret π aStar T = env.avgRegretAgainst π (env.optimalAction aStar) T := by rfl

/-- Asymptotic upper time-averaged dynamic regret rate of policy `π` against an optimal action map
`aStar`. -/
noncomputable def regretRate (env : NonstationaryBandit Ω A Θ O W Seed)
    (π : BanditPolicy A O Seed) (aStar : ℕ → Θ → A) : ℝ :=
  env.regretRateAgainst π (env.optimalAction aStar)

/-- Definitional unfolding of `regretRate`. -/
theorem regretRate_def (env : NonstationaryBandit Ω A Θ O W Seed)
    (π : BanditPolicy A O Seed) (aStar : ℕ → Θ → A) :
    env.regretRate π aStar = env.regretRateAgainst π (env.optimalAction aStar) := by rfl

/-- Time-averaged expected reward gap of action sequence `A₁` relative to `A₂` over horizon `T`. -/
noncomputable def actionSeqAvgRegret (env : NonstationaryBandit Ω A Θ O W Seed)
    (A₁ A₂ : ℕ → Ω → A) (T : ℕ) : ℝ :=
  (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
    ∫ ω, (env.potentialReward t (A₂ t ω) ω - env.potentialReward t (A₁ t ω) ω) ∂env.P

/-- Definitional unfolding of `actionSeqAvgRegret`. -/
theorem actionSeqAvgRegret_def (env : NonstationaryBandit Ω A Θ O W Seed)
    (A₁ A₂ : ℕ → Ω → A) (T : ℕ) :
    env.actionSeqAvgRegret A₁ A₂ T =
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
        ∫ ω, (env.potentialReward t (A₂ t ω) ω - env.potentialReward t (A₁ t ω) ω) ∂env.P := by
  rfl

/-- Asymptotic upper time-averaged expected reward gap of action sequence `A₁` relative to `A₂`. -/
noncomputable def actionSeqRegretRate (env : NonstationaryBandit Ω A Θ O W Seed)
    (A₁ A₂ : ℕ → Ω → A) : ℝ :=
  Filter.limsup (fun T ↦ env.actionSeqAvgRegret A₁ A₂ T) Filter.atTop

/-- Definitional unfolding of `actionSeqRegretRate`. -/
theorem actionSeqRegretRate_def (env : NonstationaryBandit Ω A Θ O W Seed)
    (A₁ A₂ : ℕ → Ω → A) :
    env.actionSeqRegretRate A₁ A₂ =
      Filter.limsup (fun T ↦ env.actionSeqAvgRegret A₁ A₂ T) Filter.atTop := by rfl

/-- Conditional `σ`-sub-Gaussianity of all potential rewards given the realized history under a
fixed policy `π`. -/
def HasSubgaussianRewardsFor (env : NonstationaryBandit Ω A Θ O W Seed)
    [IsFiniteMeasure env.P] (π : BanditPolicy A O Seed) (σ : ℝ≥0) : Prop :=
  ∀ t (a : A), IsCondSubgaussianGiven (env.potentialReward t a) (env.history π t) σ env.P

/-- Definitional unfolding of `HasSubgaussianRewardsFor`. -/
theorem hasSubgaussianRewardsFor_def (env : NonstationaryBandit Ω A Θ O W Seed)
    [IsFiniteMeasure env.P] (π : BanditPolicy A O Seed) (σ : ℝ≥0) :
    env.HasSubgaussianRewardsFor π σ =
      ∀ t (a : A), IsCondSubgaussianGiven (env.potentialReward t a) (env.history π t) σ env.P := by
  rfl

/-- Characterization of `HasSubgaussianRewardsFor`. -/
@[simp]
theorem hasSubgaussianRewardsFor_iff (env : NonstationaryBandit Ω A Θ O W Seed)
    [IsFiniteMeasure env.P] (π : BanditPolicy A O Seed) (σ : ℝ≥0) :
    env.HasSubgaussianRewardsFor π σ ↔
      ∀ t (a : A), IsCondSubgaussianGiven (env.potentialReward t a) (env.history π t) σ env.P := by
  rfl

/-- Conditional `σ`-sub-Gaussianity of all potential rewards uniformly across all measurable
policies. -/
def HasSubgaussianRewards (env : NonstationaryBandit Ω A Θ O W Seed)
    [IsFiniteMeasure env.P] (σ : ℝ≥0) : Prop :=
  ∀ π, IsMeasurablePolicy π → env.HasSubgaussianRewardsFor π σ

/-- Definitional unfolding of `HasSubgaussianRewards`. -/
theorem hasSubgaussianRewards_def (env : NonstationaryBandit Ω A Θ O W Seed)
    [IsFiniteMeasure env.P] (σ : ℝ≥0) :
    env.HasSubgaussianRewards σ =
      ∀ π, IsMeasurablePolicy π → env.HasSubgaussianRewardsFor π σ := by rfl

/-- Characterization of `HasSubgaussianRewards`. -/
@[simp]
theorem hasSubgaussianRewards_iff (env : NonstationaryBandit Ω A Θ O W Seed)
    [IsFiniteMeasure env.P] (σ : ℝ≥0) :
    env.HasSubgaussianRewards σ ↔
      ∀ π, IsMeasurablePolicy π → env.HasSubgaussianRewardsFor π σ := by rfl

/-- Full-information feedback: the realized potential outcome at round `t` does not depend on the
chosen action `a`. -/
def IsFullInformation (env : NonstationaryBandit Ω A Θ O W Seed) : Prop :=
  ∀ t (a a' : A) ω, env.potentialOutcome t a ω = env.potentialOutcome t a' ω

/-- Definitional unfolding of `IsFullInformation`. -/
theorem isFullInformation_def (env : NonstationaryBandit Ω A Θ O W Seed) :
    env.IsFullInformation =
      ∀ t (a a' : A) ω, env.potentialOutcome t a ω = env.potentialOutcome t a' ω := by rfl

/-- Characterization of `IsFullInformation`. -/
@[simp]
theorem isFullInformation_iff (env : NonstationaryBandit Ω A Θ O W Seed) :
    env.IsFullInformation ↔
      ∀ t (a a' : A) ω, env.potentialOutcome t a ω = env.potentialOutcome t a' ω := by rfl

/-! ### Measurability Properties -/

section Measurability

/-- Potential outcomes are measurable in a measurable environment. -/
theorem measurable_potentialOutcome {env : NonstationaryBandit Ω A Θ O W Seed}
    (henv : env.IsMeasurableEnv) (t : ℕ) (a : A) :
    Measurable (env.potentialOutcome t a) :=
  henv.1.comp (measurable_const.prodMk ((henv.2.2.1 t).prodMk (henv.2.2.2.1 t)))

/-- Potential rewards are measurable in a measurable environment. -/
theorem measurable_potentialReward {env : NonstationaryBandit Ω A Θ O W Seed}
    (henv : env.IsMeasurableEnv) (t : ℕ) (a : A) :
    Measurable (env.potentialReward t a) :=
  henv.2.1.comp ((measurable_potentialOutcome henv t a).prodMk measurable_const)

/-- The length-`t` history is measurable under a measurable environment and policy. -/
theorem measurable_history {env : NonstationaryBandit Ω A Θ O W Seed}
    (henv : env.IsMeasurableEnv) {π : BanditPolicy A O Seed} (hπ : IsMeasurablePolicy π) (t : ℕ) :
    Measurable (env.history π t) := by
  have hpath : Measurable (fun ω : Ω ↦
      (fun k ↦ env.state k ω, fun k ↦ env.noise k ω, fun k ↦ env.seed k ω)) :=
    (Measurable.of_eval henv.2.2.1).prodMk
      ((Measurable.of_eval henv.2.2.2.1).prodMk (Measurable.of_eval henv.2.2.2.2))
  exact (measurable_nonstationaryTrace henv.1 hπ t).comp hpath

/-- Realized actions are measurable under a measurable environment and policy. -/
theorem measurable_action {env : NonstationaryBandit Ω A Θ O W Seed}
    (henv : env.IsMeasurableEnv) {π : BanditPolicy A O Seed} (hπ : IsMeasurablePolicy π) (t : ℕ) :
    Measurable (env.action π t) :=
  (hπ t).comp ((measurable_history henv hπ t).prodMk (henv.2.2.2.2 t))

/-- Realized outcomes are measurable under a measurable environment and policy. -/
theorem measurable_outcome {env : NonstationaryBandit Ω A Θ O W Seed}
    (henv : env.IsMeasurableEnv) {π : BanditPolicy A O Seed} (hπ : IsMeasurablePolicy π) (t : ℕ) :
    Measurable (env.outcome π t) :=
  henv.1.comp ((measurable_action henv hπ t).prodMk ((henv.2.2.1 t).prodMk (henv.2.2.2.1 t)))

/-- Realized rewards are measurable under a measurable environment and policy. -/
theorem measurable_reward {env : NonstationaryBandit Ω A Θ O W Seed}
    (henv : env.IsMeasurableEnv) {π : BanditPolicy A O Seed} (hπ : IsMeasurablePolicy π) (t : ℕ) :
    Measurable (env.reward π t) :=
  henv.2.1.comp ((measurable_outcome henv hπ t).prodMk (measurable_action henv hπ t))

/-- The optimal action process induced by a measurable action map is measurable. -/
theorem measurable_optimalAction {env : NonstationaryBandit Ω A Θ O W Seed}
    (henv : env.IsMeasurableEnv) {aStar : ℕ → Θ → A} (ha : ∀ t, Measurable (aStar t)) (t : ℕ) :
    Measurable (env.optimalAction aStar t) :=
  (ha t).comp (henv.2.2.1 t)

end Measurability

/-! ### Optimal Action Map Properties -/

section OptimalAction

/-- Every action's mean reward is bounded above by `optimalMeanReward`. -/
theorem le_optimalMeanReward (env : NonstationaryBandit Ω A Θ O W Seed)
    [Fintype A] [Nonempty A] (t : ℕ) (ϑ : Θ) (a : A) :
    env.meanReward t a ϑ ≤ env.optimalMeanReward t ϑ :=
  Finset.le_sup' (fun x ↦ env.meanReward t x ϑ) (Finset.mem_univ a)

/-- Evaluating `meanReward` at `canonicalOptimalActionMap` attains `optimalMeanReward`. -/
theorem meanReward_canonicalOptimalActionMap (env : NonstationaryBandit Ω A Θ O W Seed)
    [Fintype A] [Nonempty A] (t : ℕ) (ϑ : Θ) :
    env.meanReward t (env.canonicalOptimalActionMap t ϑ) ϑ = env.optimalMeanReward t ϑ :=
  apply_argmaxFintype_eq_sup' (fun a ↦ env.meanReward t a ϑ)

/-- Over a finite nonempty action space, `canonicalOptimalActionMap` is a measurable optimal
action map whenever `meanReward t a` is measurable for all `t` and `a`. -/
theorem isOptimalActionMap_canonicalOptimalActionMap (env : NonstationaryBandit Ω A Θ O W Seed)
    [Fintype A] [Nonempty A] (hm : ∀ t a, Measurable (env.meanReward t a)) :
    env.IsOptimalActionMap env.canonicalOptimalActionMap := by
  refine ⟨fun t ↦ ?_, fun t ϑ a ↦ le_argmaxFintype (fun x ↦ env.meanReward t x ϑ) a⟩
  have hpi : Measurable (fun (ϑ : Θ) (a : A) ↦ env.meanReward t a ϑ) :=
    Measurable.of_eval fun a ↦ hm t a
  exact measurable_argmaxFintype.comp hpi

/-- Under identically distributed per-period noise, `meanReward` is independent of the round index
`t`. -/
theorem meanReward_eq_meanReward_zero_of_identDistrib {env : NonstationaryBandit Ω A Θ O W Seed}
    (henv : env.IsMeasurableEnv) {t : ℕ}
    (hid : IdentDistrib (env.noise t) (env.noise 0) env.P env.P) (a : A) (ϑ : Θ) :
    env.meanReward t a ϑ = env.meanReward 0 a ϑ := by
  have hf : Measurable (fun w : W ↦ env.rewardMap (env.outcomeMap a ϑ w) a) :=
    henv.2.1.comp ((henv.1.comp (measurable_const.prodMk
      (measurable_const.prodMk measurable_id))).prodMk measurable_const)
  exact (hid.comp hf).integral_eq

end OptimalAction

/-! ### Regret Algebra -/

section RegretAlgebra

/-- Time-averaged regret against any benchmark vanishes at horizon `0`. -/
@[simp]
theorem avgRegretAgainst_zero (env : NonstationaryBandit Ω A Θ O W Seed)
    (π : BanditPolicy A O Seed) (A_bench : ℕ → Ω → A) :
    env.avgRegretAgainst π A_bench 0 = 0 := by
  simp [avgRegretAgainst_def]

/-- Time-averaged regret against an optimal action map vanishes at horizon `0`. -/
@[simp]
theorem avgRegret_zero (env : NonstationaryBandit Ω A Θ O W Seed)
    (π : BanditPolicy A O Seed) (aStar : ℕ → Θ → A) :
    env.avgRegret π aStar 0 = 0 := by
  simp [avgRegret_def]

/-- Time-averaged action-sequence regret vanishes at horizon `0`. -/
@[simp]
theorem actionSeqAvgRegret_zero (env : NonstationaryBandit Ω A Θ O W Seed) (A₁ A₂ : ℕ → Ω → A) :
    env.actionSeqAvgRegret A₁ A₂ 0 = 0 := by
  simp [actionSeqAvgRegret_def]

/-- Time-averaged regret of an action sequence against itself is zero. -/
@[simp]
theorem actionSeqAvgRegret_self (env : NonstationaryBandit Ω A Θ O W Seed) (A₁ : ℕ → Ω → A)
    (T : ℕ) :
    env.actionSeqAvgRegret A₁ A₁ T = 0 := by
  simp [actionSeqAvgRegret_def]

private lemma integrable_sum_range {f : ℕ → Ω → ℝ} {μ : Measure Ω} (T : ℕ)
    (hint : ∀ t < T, Integrable (f t) μ) :
    Integrable (fun ω ↦ ∑ t ∈ Finset.range T, f t ω) μ := by
  induction T with
  | zero => simp
  | succ T ih =>
    have hprev := ih fun t ht ↦ hint t (Nat.lt_succ_of_lt ht)
    have hadd := hprev.add (hint T (Nat.lt_succ_self T))
    exact hadd.congr (Eventually.of_forall fun ω ↦ (Finset.sum_range_succ _ T).symm)

private lemma sum_range_integral_eq {f : ℕ → Ω → ℝ} {μ : Measure Ω} (T : ℕ)
    (hint : ∀ t < T, Integrable (f t) μ) :
    ∑ t ∈ Finset.range T, ∫ ω, f t ω ∂μ = ∫ ω, ∑ t ∈ Finset.range T, f t ω ∂μ := by
  induction T with
  | zero => simp
  | succ T ih =>
    have hprev : ∀ t < T, Integrable (f t) μ := fun t ht ↦ hint t (Nat.lt_succ_of_lt ht)
    have hsum_int := integrable_sum_range T hprev
    rw [Finset.sum_range_succ, ih hprev, ← integral_add hsum_int (hint T (Nat.lt_succ_self T))]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    rw [Finset.sum_range_succ]

/-- Linearity of expectation rewrites `avgRegretAgainst` as the normalized expectation of the
cumulative reward gap over `0, …, T - 1`. -/
theorem avgRegretAgainst_eq_integral_sum (env : NonstationaryBandit Ω A Θ O W Seed)
    (π : BanditPolicy A O Seed) (A_bench : ℕ → Ω → A) (T : ℕ)
    (hint : ∀ t < T, Integrable
      (fun ω ↦ env.potentialReward t (A_bench t ω) ω - env.reward π t ω) env.P) :
    env.avgRegretAgainst π A_bench T =
      (T : ℝ)⁻¹ * ∫ ω, ∑ t ∈ Finset.range T,
        (env.potentialReward t (A_bench t ω) ω - env.reward π t ω) ∂env.P := by
  rw [avgRegretAgainst_def]
  congr 1
  exact sum_range_integral_eq T hint

/-- Benchmark telescoping decomposition: dynamic regret against `A₂` equals regret against `A₁`
plus the action-sequence regret of `A₁` against `A₂`. -/
theorem avgRegretAgainst_add (env : NonstationaryBandit Ω A Θ O W Seed)
    (π : BanditPolicy A O Seed) (A₁ A₂ : ℕ → Ω → A) (T : ℕ)
    (hint₁ : ∀ t < T, Integrable
      (fun ω ↦ env.potentialReward t (A₁ t ω) ω - env.reward π t ω) env.P)
    (hint₂ : ∀ t < T, Integrable
      (fun ω ↦ env.potentialReward t (A₂ t ω) ω - env.potentialReward t (A₁ t ω) ω) env.P) :
    env.avgRegretAgainst π A₂ T =
      env.avgRegretAgainst π A₁ T + env.actionSeqAvgRegret A₁ A₂ T := by
  rw [avgRegretAgainst_def, avgRegretAgainst_def, actionSeqAvgRegret_def, ← mul_add,
    ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have hlt : t < T := Finset.mem_range.mp ht
  rw [periodRegretAgainst_def, periodRegretAgainst_def, ← integral_add (hint₁ t hlt) (hint₂ t hlt)]
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  ring

/-- Specializes `avgRegretAgainst_add` to decompose dynamic regret against an optimal action map
`aStar` through an intermediate benchmark action sequence `A_bench`. -/
theorem avgRegret_eq_avgRegretAgainst_add (env : NonstationaryBandit Ω A Θ O W Seed)
    (π : BanditPolicy A O Seed) (aStar : ℕ → Θ → A) (A_bench : ℕ → Ω → A) (T : ℕ)
    (hint₁ : ∀ t < T, Integrable
      (fun ω ↦ env.potentialReward t (A_bench t ω) ω - env.reward π t ω) env.P)
    (hint₂ : ∀ t < T, Integrable
      (fun ω ↦ env.potentialReward t (env.optimalAction aStar t ω) ω -
        env.potentialReward t (A_bench t ω) ω) env.P) :
    env.avgRegret π aStar T =
      env.avgRegretAgainst π A_bench T +
        env.actionSeqAvgRegret A_bench (env.optimalAction aStar) T :=
  env.avgRegretAgainst_add π A_bench (env.optimalAction aStar) T hint₁ hint₂

end RegretAlgebra

/-! ### Conditional Sub-Gaussianity from Bounded Rewards -/

section SubGaussian

/-- Almost-surely bounded potential rewards in `[l, u]` imply uniform conditional
`(‖u - l‖₊ / 2)`-sub-Gaussianity across all measurable policies. -/
theorem hasSubgaussianRewards_of_mem_Icc {env : NonstationaryBandit Ω A Θ O W Seed}
    [IsFiniteMeasure env.P] (henv : env.IsMeasurableEnv) {l u : ℝ}
    (hb : ∀ t (a : A), ∀ᵐ ω ∂env.P, env.potentialReward t a ω ∈ Set.Icc l u) :
    env.HasSubgaussianRewards (‖u - l‖₊ / 2) := by
  intro π hπ t a
  exact isCondSubgaussianGiven_of_mem_Icc
    (measurable_potentialReward henv t a).aemeasurable
    (measurable_history henv hπ t).aemeasurable (hb t a)

end SubGaussian

/-! ### Non-Vacuity Witness -/

section Witness

private abbrev WitnessSpace := (ℕ → Bool) × (ℕ → Bool) × (ℕ → Bool)

private noncomputable def coinMeasure : Measure (ℕ → Bool) :=
  Measure.infinitePi fun _ : ℕ ↦ MeasureTheory.uniformBoolMeasure

private noncomputable def witnessMeasure : Measure WitnessSpace :=
  coinMeasure.prod (coinMeasure.prod coinMeasure)

private instance instIsProbabilityMeasureCoinMeasure : IsProbabilityMeasure coinMeasure := by
  dsimp only [coinMeasure]
  infer_instance

private instance instIsProbabilityMeasureWitnessMeasure :
    IsProbabilityMeasure witnessMeasure := by
  dsimp only [witnessMeasure]
  infer_instance

private noncomputable def witnessEnv :
    NonstationaryBandit WitnessSpace (Fin 2) Bool ℝ Bool Bool where
  P := witnessMeasure
  outcomeMap a ϑ w := if (a = 0) = ϑ then (if w then (1 : ℝ) else 0) else 0
  rewardMap o _ := o
  state t ω := ω.1 t
  noise t ω := ω.2.1 t
  seed t ω := ω.2.2 t

private instance instIsProbabilityMeasureWitnessEnv : IsProbabilityMeasure witnessEnv.P :=
  instIsProbabilityMeasureWitnessMeasure

private lemma witnessEnv_isMeasurableEnv : witnessEnv.IsMeasurableEnv := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact measurable_of_countable _
  · exact measurable_fst
  · intro t
    exact (measurable_pi_apply t).comp measurable_fst
  · intro t
    exact (measurable_pi_apply t).comp (measurable_fst.comp measurable_snd)
  · intro t
    exact (measurable_pi_apply t).comp (measurable_snd.comp measurable_snd)

private lemma witnessMeasure_mp_fst :
    MeasurePreserving Prod.fst witnessMeasure coinMeasure :=
  measurePreserving_fst

private lemma witnessMeasure_mp_noise :
    MeasurePreserving (fun ω : WitnessSpace ↦ ω.2.1) witnessMeasure coinMeasure :=
  measurePreserving_fst.comp measurePreserving_snd

private lemma coinMeasure_mp_eval (k : ℕ) :
    MeasurePreserving (fun x : ℕ → Bool ↦ x k) coinMeasure MeasureTheory.uniformBoolMeasure :=
  ⟨measurable_pi_apply k, Measure.infinitePi_map_eval _ k⟩

private lemma witnessEnv_mp_noise (k : ℕ) :
    MeasurePreserving (witnessEnv.noise k) witnessMeasure MeasureTheory.uniformBoolMeasure :=
  (coinMeasure_mp_eval k).comp witnessMeasure_mp_noise

private lemma indepFun_fst_snd_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    (Prod.fst : α × β → α) ⟂ᵢ[μ.prod ν] (Prod.snd : α × β → β) := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro s t hs ht
  have h1 : (Prod.fst ⁻¹' s ∩ Prod.snd ⁻¹' t : Set (α × β)) = s ×ˢ t := rfl
  have h2 : (Prod.fst ⁻¹' s : Set (α × β)) = s ×ˢ Set.univ := by ext ⟨x, y⟩; simp
  have h3 : (Prod.snd ⁻¹' t : Set (α × β)) = Set.univ ×ˢ t := by ext ⟨x, y⟩; simp
  rw [h1, h2, h3, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod]
  simp

private lemma witnessEnv_hasExogenousDynamics : witnessEnv.HasExogenousDynamics := by
  have hind_coin : iIndepFun (fun (t : ℕ) (x : ℕ → Bool) ↦ x t) coinMeasure :=
    iIndepFun_infinitePi fun _ ↦ measurable_id
  have hind_noise : iIndepFun witnessEnv.noise witnessMeasure := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets hsets
    have hmap : witnessMeasure.map (fun ω : WitnessSpace ↦ ω.2.1) = coinMeasure :=
      witnessMeasure_mp_noise.map_eq
    have hmeas_noise : Measurable (fun ω : WitnessSpace ↦ ω.2.1) :=
      measurable_fst.comp measurable_snd
    have hpre :
        (⋂ i ∈ S, witnessEnv.noise i ⁻¹' sets i) =
          (fun ω : WitnessSpace ↦ ω.2.1) ⁻¹'
            (⋂ i ∈ S, (fun x : ℕ → Bool ↦ x i) ⁻¹' sets i) := by
      ext ω
      simp [witnessEnv]
    have hset_meas :
        MeasurableSet (⋂ i ∈ S, (fun x : ℕ → Bool ↦ x i) ⁻¹' sets i) :=
      Finset.measurableSet_biInter S fun i hi ↦ (measurable_pi_apply i) (hsets i hi)
    rw [hpre, ← Measure.map_apply hmeas_noise hset_meas, hmap]
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul.mp hind_coin S (sets := sets) hsets]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hi_meas : MeasurableSet ((fun x : ℕ → Bool ↦ x i) ⁻¹' sets i) :=
      (measurable_pi_apply i) (hsets i hi)
    rw [show witnessEnv.noise i ⁻¹' sets i =
      (fun ω : WitnessSpace ↦ ω.2.1) ⁻¹' ((fun x : ℕ → Bool ↦ x i) ⁻¹' sets i) from rfl,
      ← Measure.map_apply hmeas_noise hi_meas, hmap]
  have hid_noise : ∀ t, IdentDistrib (witnessEnv.noise t) (witnessEnv.noise 0)
      witnessMeasure witnessMeasure := fun t ↦
    ⟨(witnessEnv_mp_noise t).aemeasurable, (witnessEnv_mp_noise 0).aemeasurable,
      by rw [(witnessEnv_mp_noise t).map_eq, (witnessEnv_mp_noise 0).map_eq]⟩
  have hind_ns :
      (fun ω t ↦ witnessEnv.noise t ω) ⟂ᵢ[witnessMeasure] (fun ω t ↦ witnessEnv.state t ω) := by
    have hbase : (Prod.fst : WitnessSpace → ℕ → Bool) ⟂ᵢ[witnessMeasure]
        (Prod.snd : WitnessSpace → (ℕ → Bool) × (ℕ → Bool)) :=
      indepFun_fst_snd_prod coinMeasure (coinMeasure.prod coinMeasure)
    exact (hbase.comp measurable_id measurable_fst).symm
  have hind_seed :
      (fun ω t ↦ witnessEnv.seed t ω) ⟂ᵢ[witnessMeasure]
        (fun ω ↦ (fun t ↦ witnessEnv.state t ω, fun t ↦ witnessEnv.noise t ω)) := by
    rw [indepFun_iff_measure_inter_preimage_eq_mul]
    intro s t hs ht
    let e : ((ℕ → Bool) × (ℕ → Bool)) × (ℕ → Bool) ≃ᵐ WitnessSpace :=
      MeasurableEquiv.prodAssoc
    have hmp_inv : MeasurePreserving e.symm witnessMeasure
        ((coinMeasure.prod coinMeasure).prod coinMeasure) :=
      (measurePreserving_prodAssoc coinMeasure coinMeasure coinMeasure).symm
    have hbase : (Prod.snd : ((ℕ → Bool) × (ℕ → Bool)) × (ℕ → Bool) → ℕ → Bool)
        ⟂ᵢ[(coinMeasure.prod coinMeasure).prod coinMeasure]
        (Prod.fst : ((ℕ → Bool) × (ℕ → Bool)) × (ℕ → Bool) → (ℕ → Bool) × (ℕ → Bool)) :=
      (indepFun_fst_snd_prod (coinMeasure.prod coinMeasure) coinMeasure).symm
    have hpre_s : (fun ω : WitnessSpace ↦ fun k ↦ witnessEnv.seed k ω) ⁻¹' s =
        e.symm ⁻¹' (Prod.snd ⁻¹' s) := rfl
    have hpre_t :
        (fun ω : WitnessSpace ↦
          (fun k ↦ witnessEnv.state k ω, fun k ↦ witnessEnv.noise k ω)) ⁻¹' t =
        e.symm ⁻¹' (Prod.fst ⁻¹' t) := rfl
    rw [hpre_s, hpre_t, ← Set.preimage_inter]
    rw [← Measure.map_apply e.symm.measurable ((measurable_snd hs).inter (measurable_fst ht)),
      ← Measure.map_apply e.symm.measurable (measurable_snd hs),
      ← Measure.map_apply e.symm.measurable (measurable_fst ht), hmp_inv.map_eq]
    exact indepFun_iff_measure_inter_preimage_eq_mul.mp hbase s t hs ht
  exact ⟨hind_noise, hid_noise, hind_ns, hind_seed⟩

private lemma witnessEnv_meanReward (t : ℕ) (a : Fin 2) (ϑ : Bool) :
    witnessEnv.meanReward t a ϑ = if (a = 0) = ϑ then (2 : ℝ)⁻¹ else 0 := by
  rw [meanReward_def]
  change ∫ ω, (if (a = 0) = ϑ then (if witnessEnv.noise t ω then (1 : ℝ) else 0) else 0)
    ∂witnessMeasure = _
  split_ifs with h
  · have hmp := witnessEnv_mp_noise t
    have hg : Measurable (fun b : Bool ↦ if b then (1 : ℝ) else 0) := measurable_of_countable _
    rw [← integral_map hmp.aemeasurable hg.aestronglyMeasurable, hmp.map_eq]
    rw [MeasureTheory.uniformBoolMeasure_def, integral_smul_measure,
      integral_add_measure (Integrable.of_finite) (Integrable.of_finite),
      integral_dirac' _ _ hg.stronglyMeasurable,
      integral_dirac' _ _ hg.stronglyMeasurable]
    simp [ENNReal.toReal_inv]
  · simp

private lemma witnessEnv_canonicalOptimalActionMap (t : ℕ) (ϑ : Bool) :
    witnessEnv.canonicalOptimalActionMap t ϑ = if ϑ then 0 else 1 := by
  cases ϑ with
  | true =>
    have hle := le_argmaxFintype (fun a : Fin 2 ↦ witnessEnv.meanReward t a true) 0
    have h0 : witnessEnv.meanReward t 0 true = (2 : ℝ)⁻¹ := by
      simp [witnessEnv_meanReward]
    have h1 : witnessEnv.meanReward t 1 true = 0 := by
      simp [witnessEnv_meanReward]
    match h : witnessEnv.canonicalOptimalActionMap t true with
    | 0 => rfl
    | 1 =>
      exfalso
      rw [← canonicalOptimalActionMap_def, h, h0, h1] at hle
      norm_num at hle
  | false =>
    have hle := le_argmaxFintype (fun a : Fin 2 ↦ witnessEnv.meanReward t a false) 1
    have h0 : witnessEnv.meanReward t 0 false = 0 := by
      simp [witnessEnv_meanReward]
    have h1 : witnessEnv.meanReward t 1 false = (2 : ℝ)⁻¹ := by
      simp [witnessEnv_meanReward]
    match h : witnessEnv.canonicalOptimalActionMap t false with
    | 0 =>
      exfalso
      rw [← canonicalOptimalActionMap_def, h, h0, h1] at hle
      norm_num at hle
    | 1 => rfl

/-- Explicit non-vacuity witness: there exists a non-degenerate two-armed (`Fin 2`) Bayesian
nonstationary bandit on a probability space satisfying joint measurability, exogenous dynamics,
uniform conditional `(1 / 2)`-sub-Gaussianity, stationarity of the latent state process, and
positive probability that the optimal action switches between rounds `0` and `1`. -/
theorem exists_nontrivial_nonstationaryBandit :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω)
      (env : NonstationaryBandit Ω (Fin 2) Bool ℝ Bool Bool)
      (_ : IsProbabilityMeasure env.P),
      Nontrivial (Fin 2) ∧
        env.IsMeasurableEnv ∧
        env.HasExogenousDynamics ∧
        env.HasSubgaussianRewards (1 / 2) ∧
        IsStationaryProcess env.state env.P ∧
        0 < env.P {ω | env.canonicalOptimalActionMap 0 (env.state 0 ω) ≠
          env.canonicalOptimalActionMap 1 (env.state 1 ω)} := by
  refine ⟨WitnessSpace, inferInstance, witnessEnv, instIsProbabilityMeasureWitnessEnv,
    inferInstance, witnessEnv_isMeasurableEnv, witnessEnv_hasExogenousDynamics, ?_, ?_, ?_⟩
  · have hsub : witnessEnv.HasSubgaussianRewards (‖(1 : ℝ) - 0‖₊ / 2) :=
      hasSubgaussianRewards_of_mem_Icc witnessEnv_isMeasurableEnv fun t a ↦
        Eventually.of_forall fun ω ↦ by
          rw [potentialReward_apply, potentialOutcome_apply]
          dsimp only [witnessEnv]
          split_ifs <;> simp
    have hnorm : (‖(1 : ℝ) - 0‖₊ / 2 : ℝ≥0) = 1 / 2 := by
      ext
      simp
    simpa [hnorm] using hsub
  · have hstat : IsStationaryProcess (fun n (x : ℕ → Bool) ↦ x n) coinMeasure :=
      isStationaryProcess_coinFlip
    rw [isStationaryProcess_iff] at hstat ⊢
    refine ⟨fun n ↦ (witnessEnv_isMeasurableEnv.2.2.1 n).aemeasurable, ?_⟩
    have hpath : TauCeti.Probability.pathLaw witnessEnv.P witnessEnv.state =
        TauCeti.Probability.pathLaw coinMeasure (fun n (x : ℕ → Bool) ↦ x n) := by
      rw [TauCeti.Probability.pathLaw_def, TauCeti.Probability.pathLaw_def]
      simpa [witnessEnv] using witnessMeasure_mp_fst.map_eq
    rw [hpath]
    exact hstat.2
  · let S : Set (ℕ → Bool) := Set.pi ({0, 1} : Finset ℕ)
      (fun i ↦ if i = 0 then ({true} : Set Bool) else {false})
    have hsub : (fun ω : WitnessSpace ↦ ω.1) ⁻¹' S ⊆
        {ω | witnessEnv.canonicalOptimalActionMap 0 (witnessEnv.state 0 ω) ≠
          witnessEnv.canonicalOptimalActionMap 1 (witnessEnv.state 1 ω)} := by
      intro ω hω
      have h0 : ω.1 0 = true := by
        simpa [S] using hω 0 (by simp)
      have h1 : ω.1 1 = false := by
        simpa [S] using hω 1 (by simp)
      simp only [Set.mem_ofPred_eq, witnessEnv_canonicalOptimalActionMap]
      change (if ω.1 0 then (0 : Fin 2) else 1) ≠ (if ω.1 1 then (0 : Fin 2) else 1)
      simp [h0, h1]
    have hS_meas : MeasurableSet S :=
      MeasurableSet.pi (Finset.countable_toSet _) fun i _ ↦ by
        split_ifs <;> exact measurableSet_singleton _
    have hpos : 0 < witnessMeasure ((fun ω : WitnessSpace ↦ ω.1) ⁻¹' S) := by
      rw [← Measure.map_apply measurable_fst hS_meas, witnessMeasure_mp_fst.map_eq]
      dsimp only [coinMeasure, S]
      rw [Measure.infinitePi_pi _ fun i _ ↦ by split_ifs <;> exact measurableSet_singleton _]
      rw [Finset.prod_pair (by decide : (0 : ℕ) ≠ 1)]
      simp [MeasureTheory.uniformBoolMeasure_singleton]
    exact lt_of_lt_of_le hpos (measure_mono hsub)

end Witness

end NonstationaryBandit

end ProbabilityTheory

end
