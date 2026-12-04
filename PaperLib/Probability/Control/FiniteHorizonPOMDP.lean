module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Kernel.Basic
public import Mathlib.Probability.Kernel.Composition.MapComap
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.MeasureComp

/-!
# Finite-Horizon Partially Observable Markov Decision Processes

This module defines a measure-theoretic framework for finite-horizon Partially Observable Markov
Decision Processes (POMDPs) over arbitrary measurable state, observation, and action spaces,
together with stochastic behavior policies, history-dependent deterministic target policies,
trajectory probability measures, prefix-coincidence and one-step Markov factorization identities,
reward boundedness and integrability, and a concrete non-degenerate finite witness.

## Main declarations

- `ProbabilityTheory.FullStep`, `ProbabilityTheory.ObsStep`,
  `ProbabilityTheory.FullTrajectory`, `ProbabilityTheory.ObsTrajectory`: single-step and
  finite-horizon trajectory spaces.
- `ProbabilityTheory.FinitePOMDP`: finite-horizon POMDP carrier with prior observation law,
  initial state kernel, time-dependent observation, reward, and transition Markov kernels, and
  uniform almost-everywhere reward bound.
- `ProbabilityTheory.BehaviorPolicy`, `ProbabilityTheory.HistoryTargetPolicy`,
  `ProbabilityTheory.ObsHistoryTargetPolicy`: stochastic behavior and deterministic target
  policies.
- `ProbabilityTheory.behaviorTrajMeasure`, `ProbabilityTheory.evalTrajMeasure`,
  `ProbabilityTheory.prefixEvalTrajMeasure`, `ProbabilityTheory.interveneAtStepTrajMeasure`,
  `ProbabilityTheory.obsBehaviorTrajMeasure`, `ProbabilityTheory.indepTrajMeasure`: induced
  trajectory probability measures.
- `ProbabilityTheory.FinitePOMDP.policyValue`: discounted finite-horizon policy value.
- `ProbabilityTheory.prefixEvalTrajMeasure_zero`,
  `ProbabilityTheory.prefixEvalTrajMeasure_horizon`,
  `ProbabilityTheory.map_restrict_prefixEvalTrajMeasure_eq_evalTrajMeasure`,
  `ProbabilityTheory.integral_rewardAt_prefixEvalTrajMeasure_eq_evalTrajMeasure`: prefix
  coincidence between hybrid and evaluation trajectory measures.
- `ProbabilityTheory.noisySensorPOMDP`, `ProbabilityTheory.exists_nondegenerate_finitePOMDP`:
  concrete non-degenerate finite-horizon POMDP witness with closed-form policy value.

## Source correspondence

Standard measure-theoretic formulation of finite-horizon POMDPs and trajectory laws built by
iterated Markov kernel composition products (`Measure.compProd`), proved under standard Lean
axioms.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ProbabilityTheory

universe u v w

/-! ### Core Trajectory Spaces and POMDP Carriers -/

/-- A single full POMDP step `(s, o, a, r)` of latent state, observation, action, and reward. -/
abbrev FullStep (S : Type u) (O : Type v) (A : Type w) := S × O × A × ℝ

/-- A single observable POMDP step `(o, a, r)` of observation, action, and reward. -/
abbrev ObsStep (O : Type v) (A : Type w) := O × A × ℝ

/-- A length-`H` full POMDP trajectory `(o₀, steps)`. -/
abbrev FullTrajectory (S : Type u) (O : Type v) (A : Type w) (H : ℕ) :=
  O × (Fin H → FullStep S O A)

/-- A length-`H` observable POMDP trajectory `(o₀, steps)`. -/
abbrev ObsTrajectory (O : Type v) (A : Type w) (H : ℕ) :=
  O × (Fin H → ObsStep O A)

/-- A measure-theoretic finite-horizon POMDP with time-dependent observation, reward, and
transition Markov kernels and a uniform almost-everywhere reward bound. -/
structure FinitePOMDP (S : Type u) (O : Type v) (A : Type w)
    [MeasurableSpace S] [MeasurableSpace O] [MeasurableSpace A] where
  /-- Planning horizon `H`. -/
  horizon : ℕ
  /-- Distribution of the initial prior observation `O₀`. -/
  initPriorObs : Measure O
  /-- `initPriorObs` is a probability measure. -/
  isProbabilityMeasure_initPriorObs : IsProbabilityMeasure initPriorObs
  /-- Markov kernel generating the initial latent state `S₁` given `O₀`. -/
  initStateKernel : Kernel O S
  /-- `initStateKernel` is Markov. -/
  isMarkovKernel_initStateKernel : IsMarkovKernel initStateKernel
  /-- Time-dependent observation emission kernel `P_O^{(t)}(· | S_t)`. -/
  obsKernel : ℕ → Kernel S O
  /-- Each observation kernel is Markov. -/
  isMarkovKernel_obsKernel : ∀ t, IsMarkovKernel (obsKernel t)
  /-- Time-dependent reward kernel `P_R^{(t)}(· | S_t, A_t)`. -/
  rewardKernel : ℕ → Kernel (S × A) ℝ
  /-- Each reward kernel is Markov. -/
  isMarkovKernel_rewardKernel : ∀ t, IsMarkovKernel (rewardKernel t)
  /-- Time-dependent state transition kernel `P_T^{(t)}(· | S_t, A_t)`. -/
  transKernel : ℕ → Kernel (S × A) S
  /-- Each transition kernel is Markov. -/
  isMarkovKernel_transKernel : ∀ t, IsMarkovKernel (transKernel t)
  /-- Uniform almost-everywhere bound on single-step reward magnitudes. -/
  rewardBound : ℝ
  /-- Nonnegativity of `rewardBound`. -/
  rewardBound_nonneg : 0 ≤ rewardBound
  /-- Single-step rewards are almost everywhere bounded by `rewardBound`. -/
  reward_ae_bdd : ∀ t s a, ∀ᵐ r ∂(rewardKernel t (s, a)), |r| ≤ rewardBound

section POMDPInstances
variable {S : Type u} {O : Type v} {A : Type w}
  [MeasurableSpace S] [MeasurableSpace O] [MeasurableSpace A]

instance instIsProbabilityMeasureInitPriorObs (M : FinitePOMDP S O A) :
    IsProbabilityMeasure M.initPriorObs := M.isProbabilityMeasure_initPriorObs

instance instIsMarkovKernelInitStateKernel (M : FinitePOMDP S O A) :
    IsMarkovKernel M.initStateKernel := M.isMarkovKernel_initStateKernel

instance instIsMarkovKernelObsKernel (M : FinitePOMDP S O A) (t : ℕ) :
    IsMarkovKernel (M.obsKernel t) := M.isMarkovKernel_obsKernel t

instance instIsMarkovKernelRewardKernel (M : FinitePOMDP S O A) (t : ℕ) :
    IsMarkovKernel (M.rewardKernel t) := M.isMarkovKernel_rewardKernel t

instance instIsMarkovKernelTransKernel (M : FinitePOMDP S O A) (t : ℕ) :
    IsMarkovKernel (M.transKernel t) := M.isMarkovKernel_transKernel t
end POMDPInstances

/-- Stochastic behavior policy whose step-`t` action kernel depends on the latent state `S_t`. -/
structure BehaviorPolicy (S : Type u) (A : Type w) [MeasurableSpace S] [MeasurableSpace A] where
  /-- Action kernel `π_b^{(t)}(· | S_t)` at step `t`. -/
  actKernel : ℕ → Kernel S A
  /-- Each behavior action kernel is Markov. -/
  isMarkovKernel_actKernel : ∀ t, IsMarkovKernel (actKernel t)

instance instIsMarkovKernelBehaviorAct {S : Type u} {A : Type w}
    [MeasurableSpace S] [MeasurableSpace A] (πb : BehaviorPolicy S A) (t : ℕ) :
    IsMarkovKernel (πb.actKernel t) := πb.isMarkovKernel_actKernel t

/-- Deterministic target policy measurable in current observation `O_t` and prior observable
trajectory `τ_{t-1} = (O₀, (O₁, A₁, R₁), ..., (O_{t-1}, A_{t-1}, R_{t-1}))`. -/
structure HistoryTargetPolicy (O : Type v) (A : Type w)
    [MeasurableSpace O] [MeasurableSpace A] where
  /-- Deterministic action rule at step `t`. -/
  act : (t : ℕ) → O → ObsTrajectory O A t → A
  /-- Joint measurability of `act t`. -/
  measurable_act : ∀ t, Measurable (Function.uncurry (act t))

/-- Deterministic target policy measurable in observation and action histories. -/
structure ObsHistoryTargetPolicy (O : Type v) (A : Type w)
    [MeasurableSpace O] [MeasurableSpace A] where
  /-- Deterministic action rule at step `t`. -/
  act : (t : ℕ) → (Fin (t + 1) → O) → (Fin t → A) → A
  /-- Joint measurability of `act t`. -/
  measurable_act : ∀ t, Measurable (Function.uncurry (act t))

/-! ### Trajectory Projections and Coordinate Accessors -/

section Projections
variable {S : Type u} {O : Type v} {A : Type w}

/-- Forget hidden states along a full trajectory to obtain an observable trajectory. -/
def obsTrajectoryProj {H : ℕ} (τ : FullTrajectory S O A H) : ObsTrajectory O A H :=
  (τ.1, fun t ↦ (τ.2 t).2)

theorem obsTrajectoryProj_def {H : ℕ} :
    @obsTrajectoryProj S O A H = fun τ ↦ (τ.1, fun t ↦ (τ.2 t).2) := by rfl

@[simp, grind =]
theorem obsTrajectoryProj_apply {H : ℕ} (τ : FullTrajectory S O A H) :
    obsTrajectoryProj τ = (τ.1, fun t ↦ (τ.2 t).2) := by rfl

/-- Restrict a length-`H` full trajectory to its first `k` steps (`k ≤ H`). -/
def restrictFullTrajectory {k H : ℕ} (hk : k ≤ H) (τ : FullTrajectory S O A H) :
    FullTrajectory S O A k :=
  (τ.1, fun i ↦ τ.2 ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩)

theorem restrictFullTrajectory_def {k H : ℕ} (hk : k ≤ H) :
    @restrictFullTrajectory S O A k H hk =
      fun τ ↦ (τ.1, fun i ↦ τ.2 ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩) := by rfl

@[simp, grind =]
theorem restrictFullTrajectory_apply {k H : ℕ} (hk : k ≤ H) (τ : FullTrajectory S O A H) :
    restrictFullTrajectory hk τ =
      (τ.1, fun i ↦ τ.2 ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩) := by rfl

theorem restrictFullTrajectory_rfl {H : ℕ} (τ : FullTrajectory S O A H) :
    restrictFullTrajectory (le_refl H) τ = τ := by cases τ; rfl

/-- Initial prior observation `O₀` of a full trajectory. -/
def priorObs {H : ℕ} (τ : FullTrajectory S O A H) : O := τ.1

theorem priorObs_def {H : ℕ} : @priorObs S O A H = Prod.fst := by rfl

@[simp, grind =]
theorem priorObs_apply {H : ℕ} (τ : FullTrajectory S O A H) : priorObs τ = τ.1 := by rfl

/-- Latent state `S_t` at step `t`. -/
def stateAt {H : ℕ} (t : Fin H) (τ : FullTrajectory S O A H) : S := (τ.2 t).1

theorem stateAt_def {H : ℕ} (t : Fin H) : @stateAt S O A H t = fun τ ↦ (τ.2 t).1 := by rfl

@[simp, grind =]
theorem stateAt_apply {H : ℕ} (t : Fin H) (τ : FullTrajectory S O A H) :
    stateAt t τ = (τ.2 t).1 := by rfl

/-- Observation `O_t` at step `t`. -/
def obsAt {H : ℕ} (t : Fin H) (τ : FullTrajectory S O A H) : O := (τ.2 t).2.1

theorem obsAt_def {H : ℕ} (t : Fin H) : @obsAt S O A H t = fun τ ↦ (τ.2 t).2.1 := by rfl

@[simp, grind =]
theorem obsAt_apply {H : ℕ} (t : Fin H) (τ : FullTrajectory S O A H) :
    obsAt t τ = (τ.2 t).2.1 := by rfl

/-- Action `A_t` at step `t`. -/
def actionAt {H : ℕ} (t : Fin H) (τ : FullTrajectory S O A H) : A := (τ.2 t).2.2.1

theorem actionAt_def {H : ℕ} (t : Fin H) : @actionAt S O A H t = fun τ ↦ (τ.2 t).2.2.1 := by rfl

@[simp, grind =]
theorem actionAt_apply {H : ℕ} (t : Fin H) (τ : FullTrajectory S O A H) :
    actionAt t τ = (τ.2 t).2.2.1 := by rfl

/-- Scalar reward `R_t` at step `t`. -/
def rewardAt {H : ℕ} (t : Fin H) (τ : FullTrajectory S O A H) : ℝ := (τ.2 t).2.2.2

theorem rewardAt_def {H : ℕ} (t : Fin H) : @rewardAt S O A H t = fun τ ↦ (τ.2 t).2.2.2 := by rfl

@[simp, grind =]
theorem rewardAt_apply {H : ℕ} (t : Fin H) (τ : FullTrajectory S O A H) :
    rewardAt t τ = (τ.2 t).2.2.2 := by rfl

/-- Observable step history `(O_i, A_i, R_i)_{i < t}` prior to step `t`. -/
def obsHistoryBefore {H : ℕ} (t : Fin H) (τ : FullTrajectory S O A H) :
    Fin t.1 → ObsStep O A :=
  fun i ↦ (τ.2 ⟨i.1, Nat.lt_trans i.2 t.2⟩).2

theorem obsHistoryBefore_def {H : ℕ} (t : Fin H) :
    @obsHistoryBefore S O A H t = fun τ i ↦ (τ.2 ⟨i.1, Nat.lt_trans i.2 t.2⟩).2 := by rfl

@[simp, grind =]
theorem obsHistoryBefore_apply {H : ℕ} (t : Fin H) (τ : FullTrajectory S O A H) :
    obsHistoryBefore t τ = fun i ↦ (τ.2 ⟨i.1, Nat.lt_trans i.2 t.2⟩).2 := by rfl

/-- Full observable prefix trajectory `(O₀, (O_i, A_i, R_i)_{i < t})` prior to step `t`. -/
def obsTrajectoryBefore {H : ℕ} (t : Fin H) (τ : FullTrajectory S O A H) :
    ObsTrajectory O A t.1 :=
  (τ.1, obsHistoryBefore t τ)

theorem obsTrajectoryBefore_def {H : ℕ} (t : Fin H) :
    @obsTrajectoryBefore S O A H t = fun τ ↦ (τ.1, obsHistoryBefore t τ) := by rfl

@[simp, grind =]
theorem obsTrajectoryBefore_apply {H : ℕ} (t : Fin H) (τ : FullTrajectory S O A H) :
    obsTrajectoryBefore t τ = (τ.1, fun i ↦ (τ.2 ⟨i.1, Nat.lt_trans i.2 t.2⟩).2) := by rfl

/-- Action prescribed by a history-dependent target policy `πe` at step `t`. -/
def targetAction [MeasurableSpace O] [MeasurableSpace A] {H : ℕ}
    (πe : HistoryTargetPolicy O A) (t : Fin H) (τ : FullTrajectory S O A H) : A :=
  πe.act t.1 (obsAt t τ) (obsTrajectoryBefore t τ)

theorem targetAction_def [MeasurableSpace O] [MeasurableSpace A] {H : ℕ}
    (πe : HistoryTargetPolicy O A) (t : Fin H) :
    @targetAction S O A _ _ H πe t =
      fun τ ↦ πe.act t.1 (obsAt t τ) (obsTrajectoryBefore t τ) := by rfl

@[simp, grind =]
theorem targetAction_apply [MeasurableSpace O] [MeasurableSpace A] {H : ℕ}
    (πe : HistoryTargetPolicy O A) (t : Fin H) (τ : FullTrajectory S O A H) :
    targetAction πe t τ =
      πe.act t.1 (τ.2 t).2.1 (τ.1, fun i ↦ (τ.2 ⟨i.1, Nat.lt_trans i.2 t.2⟩).2) := by rfl

section Measurability
variable [MeasurableSpace S] [MeasurableSpace O] [MeasurableSpace A]

theorem measurable_obsTrajectoryProj {H : ℕ} : Measurable (@obsTrajectoryProj S O A H) := by
  rw [obsTrajectoryProj_def]
  exact measurable_fst.prodMk (Measurable.of_eval fun t ↦ by fun_prop)

theorem measurable_restrictFullTrajectory {k H : ℕ} (hk : k ≤ H) :
    Measurable (@restrictFullTrajectory S O A k H hk) := by
  rw [restrictFullTrajectory_def]
  exact measurable_fst.prodMk (Measurable.of_eval fun i ↦ by fun_prop)

theorem measurable_priorObs {H : ℕ} : Measurable (@priorObs S O A H) := by
  rw [priorObs_def]; fun_prop

theorem measurable_stateAt {H : ℕ} (t : Fin H) : Measurable (@stateAt S O A H t) := by
  rw [stateAt_def]; fun_prop

theorem measurable_obsAt {H : ℕ} (t : Fin H) : Measurable (@obsAt S O A H t) := by
  rw [obsAt_def]; fun_prop

theorem measurable_actionAt {H : ℕ} (t : Fin H) : Measurable (@actionAt S O A H t) := by
  rw [actionAt_def]; fun_prop

theorem measurable_rewardAt {H : ℕ} (t : Fin H) : Measurable (@rewardAt S O A H t) := by
  rw [rewardAt_def]; fun_prop

theorem measurable_obsHistoryBefore {H : ℕ} (t : Fin H) :
    Measurable (@obsHistoryBefore S O A H t) := by
  rw [obsHistoryBefore_def]
  exact Measurable.of_eval fun i ↦ by fun_prop

theorem measurable_obsTrajectoryBefore {H : ℕ} (t : Fin H) :
    Measurable (@obsTrajectoryBefore S O A H t) := by
  rw [obsTrajectoryBefore_def]
  exact measurable_fst.prodMk (measurable_obsHistoryBefore t)

theorem measurable_targetAction {H : ℕ} (πe : HistoryTargetPolicy O A) (t : Fin H) :
    Measurable (@targetAction S O A _ _ H πe t) := by
  rw [targetAction_def]
  exact (πe.measurable_act t.1).comp
    ((measurable_obsAt t).prodMk (measurable_obsTrajectoryBefore t))
end Measurability
end Projections

/-! ### Action Kernels and Inductive Trajectory Measures -/

section TrajectoryMeasures
variable {S : Type u} {O : Type v} {A : Type w}
  [MeasurableSpace S] [MeasurableSpace O] [MeasurableSpace A]

private lemma measurable_finSnoc {α : Type*} [MeasurableSpace α] {k : ℕ} :
    Measurable (fun p : (Fin k → α) × α ↦ Fin.snoc (α := fun _ ↦ α) p.1 p.2) := by
  refine Measurable.of_eval fun i ↦ Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp only [Fin.snoc_last]; exact measurable_snd
  · simp only [Fin.snoc_castSucc]; exact (measurable_pi_apply j).comp measurable_fst

private lemma measurable_stepAssemble {k : ℕ} :
    Measurable (fun p : ((((FullTrajectory S O A k × S) × O) × A) × ℝ) × S ↦
      ((p.1.1.1.1.1.1,
        Fin.snoc (α := fun _ ↦ FullStep S O A) p.1.1.1.1.1.2
          (p.1.1.1.1.2, p.1.1.1.2, p.1.1.2, p.1.2)), p.2)) := by
  have hfst : Measurable (fun p : ((((FullTrajectory S O A k × S) × O) × A) × ℝ) × S ↦
      (p.1.1.1.1.1.2, (p.1.1.1.1.2, p.1.1.1.2, p.1.1.2, p.1.2))) := by fun_prop
  exact ((by fun_prop : Measurable fun p : ((((FullTrajectory S O A k × S) × O) × A) × ℝ) × S ↦
    p.1.1.1.1.1.1).prodMk (measurable_finSnoc.comp hfst)).prodMk measurable_snd

/-- Lift a behavior policy `πb` to a step-`k` action kernel on partial trajectory, state, and
observation. -/
def behaviorActKernel (πb : BehaviorPolicy S A) (k : ℕ) :
    Kernel ((FullTrajectory S O A k × S) × O) A :=
  (πb.actKernel k).comap (fun q ↦ q.1.2) (by fun_prop)

theorem behaviorActKernel_def (πb : BehaviorPolicy S A) (k : ℕ) :
    @behaviorActKernel S O A _ _ _ πb k =
      (πb.actKernel k).comap (fun q ↦ q.1.2) (by fun_prop) := by rfl

@[simp, grind =]
theorem behaviorActKernel_apply (πb : BehaviorPolicy S A) (k : ℕ)
    (q : (FullTrajectory S O A k × S) × O) :
    behaviorActKernel πb k q = πb.actKernel k q.1.2 := by rfl

instance instIsMarkovKernelBehaviorActKernel (πb : BehaviorPolicy S A) (k : ℕ) :
    IsMarkovKernel (@behaviorActKernel S O A _ _ _ πb k) := by
  rw [behaviorActKernel_def]; infer_instance

/-- Lift a deterministic target policy `πe` to a step-`k` deterministic action kernel. -/
def targetActKernel (πe : HistoryTargetPolicy O A) (k : ℕ) :
    Kernel ((FullTrajectory S O A k × S) × O) A :=
  Kernel.deterministic (fun q ↦ πe.act k q.2 (obsTrajectoryProj q.1.1))
    ((πe.measurable_act k).comp
      (measurable_snd.prodMk
        (measurable_obsTrajectoryProj.comp (measurable_fst.comp measurable_fst))))

theorem targetActKernel_def (πe : HistoryTargetPolicy O A) (k : ℕ) :
    @targetActKernel S O A _ _ _ πe k =
      Kernel.deterministic (fun q ↦ πe.act k q.2 (obsTrajectoryProj q.1.1))
        ((πe.measurable_act k).comp
          (measurable_snd.prodMk
            (measurable_obsTrajectoryProj.comp (measurable_fst.comp measurable_fst)))) := by rfl

@[simp, grind =]
theorem targetActKernel_apply (πe : HistoryTargetPolicy O A) (k : ℕ)
    (q : (FullTrajectory S O A k × S) × O) :
    targetActKernel πe k q = Measure.dirac (πe.act k q.2 (obsTrajectoryProj q.1.1)) :=
  Kernel.deterministic_apply _ q

instance instIsMarkovKernelTargetActKernel (πe : HistoryTargetPolicy O A) (k : ℕ) :
    IsMarkovKernel (@targetActKernel S O A _ _ _ πe k) :=
  Kernel.isMarkovKernel_deterministic _

/-- Hybrid step-`k` action kernel running `πe` for `k < m` and `πb` for `k ≥ m`. -/
def prefixActKernel (πb : BehaviorPolicy S A) (πe : HistoryTargetPolicy O A) (m k : ℕ) :
    Kernel ((FullTrajectory S O A k × S) × O) A :=
  if k < m then targetActKernel πe k else behaviorActKernel πb k

theorem prefixActKernel_def (πb : BehaviorPolicy S A) (πe : HistoryTargetPolicy O A) (m k : ℕ) :
    @prefixActKernel S O A _ _ _ πb πe m k =
      if k < m then targetActKernel πe k else behaviorActKernel πb k := by rfl

@[simp, grind =]
theorem prefixActKernel_of_lt (πb : BehaviorPolicy S A) (πe : HistoryTargetPolicy O A)
    {m k : ℕ} (hk : k < m) :
    @prefixActKernel S O A _ _ _ πb πe m k = targetActKernel πe k := by
  rw [prefixActKernel_def]; simp [hk]

@[simp, grind =]
theorem prefixActKernel_of_le (πb : BehaviorPolicy S A) (πe : HistoryTargetPolicy O A)
    {m k : ℕ} (hk : m ≤ k) :
    @prefixActKernel S O A _ _ _ πb πe m k = behaviorActKernel πb k := by
  rw [prefixActKernel_def, ite_eq_right_iff.mpr fun h ↦ (Nat.not_lt.mpr hk h).elim]

instance instIsMarkovKernelPrefixActKernel (πb : BehaviorPolicy S A)
    (πe : HistoryTargetPolicy O A) (m k : ℕ) :
    IsMarkovKernel (@prefixActKernel S O A _ _ _ πb πe m k) := by
  rw [prefixActKernel_def]; split_ifs <;> infer_instance

/-- Step-`k` action kernel running `πe` for `k < t`, fixing `a` at `k = t`, and `πb` for `k > t`. -/
def interveneActKernel (πb : BehaviorPolicy S A) (πe : HistoryTargetPolicy O A)
    (t : ℕ) (a : A) (k : ℕ) : Kernel ((FullTrajectory S O A k × S) × O) A :=
  if k < t then targetActKernel πe k
  else if k = t then Kernel.const _ (Measure.dirac a)
  else behaviorActKernel πb k

theorem interveneActKernel_def (πb : BehaviorPolicy S A) (πe : HistoryTargetPolicy O A)
    (t : ℕ) (a : A) (k : ℕ) :
    @interveneActKernel S O A _ _ _ πb πe t a k =
      if k < t then targetActKernel πe k
      else if k = t then Kernel.const _ (Measure.dirac a)
      else behaviorActKernel πb k := by rfl

@[simp, grind =]
theorem interveneActKernel_of_lt (πb : BehaviorPolicy S A) (πe : HistoryTargetPolicy O A)
    {t k : ℕ} (a : A) (hk : k < t) :
    @interveneActKernel S O A _ _ _ πb πe t a k = targetActKernel πe k := by
  rw [interveneActKernel_def]; simp [hk]

@[simp, grind =]
theorem interveneActKernel_self (πb : BehaviorPolicy S A) (πe : HistoryTargetPolicy O A)
    (t : ℕ) (a : A) :
    @interveneActKernel S O A _ _ _ πb πe t a t = Kernel.const _ (Measure.dirac a) := by
  rw [interveneActKernel_def]; simp

@[simp, grind =]
theorem interveneActKernel_of_gt (πb : BehaviorPolicy S A) (πe : HistoryTargetPolicy O A)
    {t k : ℕ} (a : A) (hk : t < k) :
    @interveneActKernel S O A _ _ _ πb πe t a k = behaviorActKernel πb k := by
  rw [interveneActKernel_def]
  simp [Nat.not_lt.mpr hk.le, Nat.ne_of_gt hk]

instance instIsMarkovKernelInterveneActKernel (πb : BehaviorPolicy S A)
    (πe : HistoryTargetPolicy O A) (t : ℕ) (a : A) (k : ℕ) :
    IsMarkovKernel (@interveneActKernel S O A _ _ _ πb πe t a k) := by
  rw [interveneActKernel_def]; split_ifs <;> infer_instance

/-- Advance a length-`k` partial trajectory-and-state measure by one POMDP step using `actK`. -/
def stepExtendMeasure (M : FinitePOMDP S O A) (k : ℕ)
    (actK : Kernel ((FullTrajectory S O A k × S) × O) A)
    (μ : Measure (FullTrajectory S O A k × S)) :
    Measure (FullTrajectory S O A (k + 1) × S) :=
  ((((μ ⊗ₘ (M.obsKernel k).comap Prod.snd measurable_snd) ⊗ₘ actK) ⊗ₘ
      (M.rewardKernel k).comap (fun p ↦ (p.1.1.2, p.2)) (by fun_prop)) ⊗ₘ
    (M.transKernel k).comap (fun p ↦ (p.1.1.1.2, p.1.2)) (by fun_prop)).map
    (fun p : ((((FullTrajectory S O A k × S) × O) × A) × ℝ) × S ↦
      ((p.1.1.1.1.1.1,
        Fin.snoc (α := fun _ ↦ FullStep S O A) p.1.1.1.1.1.2
          (p.1.1.1.1.2, p.1.1.1.2, p.1.1.2, p.1.2)), p.2))

theorem stepExtendMeasure_def (M : FinitePOMDP S O A) (k : ℕ)
    (actK : Kernel ((FullTrajectory S O A k × S) × O) A)
    (μ : Measure (FullTrajectory S O A k × S)) :
    stepExtendMeasure M k actK μ =
      ((((μ ⊗ₘ (M.obsKernel k).comap Prod.snd measurable_snd) ⊗ₘ actK) ⊗ₘ
          (M.rewardKernel k).comap (fun p ↦ (p.1.1.2, p.2)) (by fun_prop)) ⊗ₘ
        (M.transKernel k).comap (fun p ↦ (p.1.1.1.2, p.1.2)) (by fun_prop)).map
        (fun p : ((((FullTrajectory S O A k × S) × O) × A) × ℝ) × S ↦
          ((p.1.1.1.1.1.1,
            Fin.snoc (α := fun _ ↦ FullStep S O A) p.1.1.1.1.1.2
              (p.1.1.1.1.2, p.1.1.1.2, p.1.1.2, p.1.2)), p.2)) := by rfl

instance instIsProbabilityMeasureStepExtendMeasure (M : FinitePOMDP S O A) (k : ℕ)
    (actK : Kernel ((FullTrajectory S O A k × S) × O) A) [IsMarkovKernel actK]
    (μ : Measure (FullTrajectory S O A k × S)) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (stepExtendMeasure M k actK μ) := by
  rw [stepExtendMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff measurable_stepAssemble.aemeasurable).mpr
    (by infer_instance)

/-- Recursively constructed joint measure on a length-`k` trajectory and subsequent state
`S_{k+1}`. -/
def trajWithStateMeasure (M : FinitePOMDP S O A)
    (actKs : ∀ k, Kernel ((FullTrajectory S O A k × S) × O) A) :
    (k : ℕ) → Measure (FullTrajectory S O A k × S)
  | 0 => (M.initPriorObs ⊗ₘ M.initStateKernel).map (fun p ↦ ((p.1, Fin.elim0), p.2))
  | k + 1 => stepExtendMeasure M k (actKs k) (trajWithStateMeasure M actKs k)

@[simp, grind =]
theorem trajWithStateMeasure_zero (M : FinitePOMDP S O A)
    (actKs : ∀ k, Kernel ((FullTrajectory S O A k × S) × O) A) :
    trajWithStateMeasure M actKs 0 =
      (M.initPriorObs ⊗ₘ M.initStateKernel).map (fun p ↦ ((p.1, Fin.elim0), p.2)) := by rfl

@[simp, grind =]
theorem trajWithStateMeasure_succ (M : FinitePOMDP S O A)
    (actKs : ∀ k, Kernel ((FullTrajectory S O A k × S) × O) A) (k : ℕ) :
    trajWithStateMeasure M actKs (k + 1) =
      stepExtendMeasure M k (actKs k) (trajWithStateMeasure M actKs k) := by rfl

instance instIsProbabilityMeasureTrajWithStateMeasure (M : FinitePOMDP S O A)
    (actKs : ∀ k, Kernel ((FullTrajectory S O A k × S) × O) A)
    [∀ k, IsMarkovKernel (actKs k)] (k : ℕ) :
    IsProbabilityMeasure (trajWithStateMeasure M actKs k) := by
  induction k with
  | zero =>
    rw [trajWithStateMeasure_zero]
    have hm : Measurable (fun p : O × S ↦ ((p.1, (Fin.elim0 : Fin 0 → FullStep S O A)), p.2)) := by
      fun_prop
    exact (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  | succ k ih => rw [trajWithStateMeasure_succ]; infer_instance

/-- Induced probability measure on length-`M.horizon` full trajectories under `actKs`. -/
def trajMeasure (M : FinitePOMDP S O A)
    (actKs : ∀ k, Kernel ((FullTrajectory S O A k × S) × O) A) :
    Measure (FullTrajectory S O A M.horizon) :=
  (trajWithStateMeasure M actKs M.horizon).map Prod.fst

theorem trajMeasure_def (M : FinitePOMDP S O A)
    (actKs : ∀ k, Kernel ((FullTrajectory S O A k × S) × O) A) :
    trajMeasure M actKs = (trajWithStateMeasure M actKs M.horizon).map Prod.fst := by rfl

instance instIsProbabilityMeasureTrajMeasure (M : FinitePOMDP S O A)
    (actKs : ∀ k, Kernel ((FullTrajectory S O A k × S) × O) A)
    [∀ k, IsMarkovKernel (actKs k)] : IsProbabilityMeasure (trajMeasure M actKs) := by
  rw [trajMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr inferInstance

/-- Full-trajectory probability measure generated by behavior policy `πb`. -/
def behaviorTrajMeasure (M : FinitePOMDP S O A) (πb : BehaviorPolicy S A) :
    Measure (FullTrajectory S O A M.horizon) := trajMeasure M (behaviorActKernel πb)

theorem behaviorTrajMeasure_def (M : FinitePOMDP S O A) (πb : BehaviorPolicy S A) :
    behaviorTrajMeasure M πb = trajMeasure M (behaviorActKernel πb) := by rfl

instance instIsProbabilityMeasureBehaviorTrajMeasure (M : FinitePOMDP S O A)
    (πb : BehaviorPolicy S A) : IsProbabilityMeasure (behaviorTrajMeasure M πb) := by
  rw [behaviorTrajMeasure_def]; infer_instance

/-- Full-trajectory probability measure generated by target policy `πe`. -/
def evalTrajMeasure (M : FinitePOMDP S O A) (πe : HistoryTargetPolicy O A) :
    Measure (FullTrajectory S O A M.horizon) := trajMeasure M (targetActKernel πe)

theorem evalTrajMeasure_def (M : FinitePOMDP S O A) (πe : HistoryTargetPolicy O A) :
    evalTrajMeasure M πe = trajMeasure M (targetActKernel πe) := by rfl

instance instIsProbabilityMeasureEvalTrajMeasure (M : FinitePOMDP S O A)
    (πe : HistoryTargetPolicy O A) : IsProbabilityMeasure (evalTrajMeasure M πe) := by
  rw [evalTrajMeasure_def]; infer_instance

/-- Hybrid trajectory measure running `πe` for `t < m` and `πb` for `t ≥ m`. -/
def prefixEvalTrajMeasure (M : FinitePOMDP S O A) (πb : BehaviorPolicy S A)
    (πe : HistoryTargetPolicy O A) (m : ℕ) : Measure (FullTrajectory S O A M.horizon) :=
  trajMeasure M (prefixActKernel πb πe m)

theorem prefixEvalTrajMeasure_def (M : FinitePOMDP S O A) (πb : BehaviorPolicy S A)
    (πe : HistoryTargetPolicy O A) (m : ℕ) :
    prefixEvalTrajMeasure M πb πe m = trajMeasure M (prefixActKernel πb πe m) := by rfl

instance instIsProbabilityMeasurePrefixEvalTrajMeasure (M : FinitePOMDP S O A)
    (πb : BehaviorPolicy S A) (πe : HistoryTargetPolicy O A) (m : ℕ) :
    IsProbabilityMeasure (prefixEvalTrajMeasure M πb πe m) := by
  rw [prefixEvalTrajMeasure_def]; infer_instance

/-- Interventional trajectory measure running `πe` for `k < t`, fixing `a` at `t`, and `πb`
after. -/
def interveneAtStepTrajMeasure (M : FinitePOMDP S O A) (πb : BehaviorPolicy S A)
    (πe : HistoryTargetPolicy O A) (t : ℕ) (a : A) :
    Measure (FullTrajectory S O A M.horizon) := trajMeasure M (interveneActKernel πb πe t a)

theorem interveneAtStepTrajMeasure_def (M : FinitePOMDP S O A) (πb : BehaviorPolicy S A)
    (πe : HistoryTargetPolicy O A) (t : ℕ) (a : A) :
    interveneAtStepTrajMeasure M πb πe t a =
      trajMeasure M (interveneActKernel πb πe t a) := by rfl

instance instIsProbabilityMeasureInterveneAtStepTrajMeasure (M : FinitePOMDP S O A)
    (πb : BehaviorPolicy S A) (πe : HistoryTargetPolicy O A) (t : ℕ) (a : A) :
    IsProbabilityMeasure (interveneAtStepTrajMeasure M πb πe t a) := by
  rw [interveneAtStepTrajMeasure_def]; infer_instance

/-- Observable trajectory probability measure induced by behavior policy `πb`. -/
def obsBehaviorTrajMeasure (M : FinitePOMDP S O A) (πb : BehaviorPolicy S A) :
    Measure (ObsTrajectory O A M.horizon) := (behaviorTrajMeasure M πb).map obsTrajectoryProj

theorem obsBehaviorTrajMeasure_def (M : FinitePOMDP S O A) (πb : BehaviorPolicy S A) :
    obsBehaviorTrajMeasure M πb = (behaviorTrajMeasure M πb).map obsTrajectoryProj := by rfl

instance instIsProbabilityMeasureObsBehaviorTrajMeasure (M : FinitePOMDP S O A)
    (πb : BehaviorPolicy S A) : IsProbabilityMeasure (obsBehaviorTrajMeasure M πb) := by
  rw [obsBehaviorTrajMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff measurable_obsTrajectoryProj.aemeasurable).mpr
    inferInstance

/-- Time-independent product trajectory measure with the same prior observation law and per-step
marginals as `behaviorTrajMeasure M πb`. -/
def indepTrajMeasure (M : FinitePOMDP S O A) (πb : BehaviorPolicy S A) :
    Measure (FullTrajectory S O A M.horizon) :=
  M.initPriorObs.prod
    (Measure.pi fun t : Fin M.horizon ↦ (behaviorTrajMeasure M πb).map (fun τ ↦ τ.2 t))

theorem indepTrajMeasure_def (M : FinitePOMDP S O A) (πb : BehaviorPolicy S A) :
    indepTrajMeasure M πb = M.initPriorObs.prod
      (Measure.pi fun t : Fin M.horizon ↦ (behaviorTrajMeasure M πb).map (fun τ ↦ τ.2 t)) := by rfl

instance instIsProbabilityMeasureIndepTrajMeasure (M : FinitePOMDP S O A)
    (πb : BehaviorPolicy S A) : IsProbabilityMeasure (indepTrajMeasure M πb) := by
  rw [indepTrajMeasure_def]
  have : ∀ t : Fin M.horizon,
      IsProbabilityMeasure ((behaviorTrajMeasure M πb).map (fun τ ↦ τ.2 t)) := fun t ↦
    (Measure.isProbabilityMeasure_map_iff
      ((measurable_pi_apply t).comp measurable_snd).aemeasurable).mpr inferInstance
  infer_instance

/-- Discounted finite-horizon value of a target policy `πe` with discount factor `γ`. -/
def FinitePOMDP.policyValue (M : FinitePOMDP S O A) (πe : HistoryTargetPolicy O A) (γ : ℝ) : ℝ :=
  ∑ t : Fin M.horizon, γ ^ (t : ℕ) * ∫ τ, rewardAt t τ ∂(evalTrajMeasure M πe)

theorem FinitePOMDP.policyValue_def (M : FinitePOMDP S O A) (πe : HistoryTargetPolicy O A)
    (γ : ℝ) : M.policyValue πe γ =
      ∑ t : Fin M.horizon, γ ^ (t : ℕ) * ∫ τ, rewardAt t τ ∂(evalTrajMeasure M πe) := by rfl
end TrajectoryMeasures

/-! ### Prefix Marginals, Prefix Coincidence, and Markov Step Factorization -/

section PrefixAndMarkov
variable {S : Type u} {O : Type v} {A : Type w}
  [MeasurableSpace S] [MeasurableSpace O] [MeasurableSpace A]

private def dropLastFullTrajectory {k : ℕ} (τ : FullTrajectory S O A (k + 1)) :
    FullTrajectory S O A k := (τ.1, fun i ↦ τ.2 i.castSucc)

private lemma measurable_dropLastFullTrajectory {k : ℕ} :
    Measurable (@dropLastFullTrajectory S O A k) :=
  measurable_fst.prodMk (Measurable.of_eval fun i ↦ by fun_prop)

private lemma map_dropLast_stepExtendMeasure (M : FinitePOMDP S O A) (k : ℕ)
    (actK : Kernel ((FullTrajectory S O A k × S) × O) A) [IsMarkovKernel actK]
    (μ : Measure (FullTrajectory S O A k × S)) [IsProbabilityMeasure μ] :
    ((stepExtendMeasure M k actK μ).map Prod.fst).map dropLastFullTrajectory =
      μ.map Prod.fst := by
  rw [stepExtendMeasure_def, Measure.map_map measurable_fst measurable_stepAssemble,
    Measure.map_map measurable_dropLastFullTrajectory (measurable_fst.comp measurable_stepAssemble)]
  have hcomp : dropLastFullTrajectory ∘ Prod.fst ∘
      (fun p : ((((FullTrajectory S O A k × S) × O) × A) × ℝ) × S ↦
        ((p.1.1.1.1.1.1,
          Fin.snoc (α := fun _ ↦ FullStep S O A) p.1.1.1.1.1.2
            (p.1.1.1.1.2, p.1.1.1.2, p.1.1.2, p.1.2)), p.2)) =
      Prod.fst ∘ Prod.fst ∘ Prod.fst ∘ Prod.fst ∘ Prod.fst := by
    funext ⟨⟨⟨⟨⟨⟨o₀, steps⟩, s⟩, o⟩, a⟩, r⟩, s'⟩
    simp [dropLastFullTrajectory]
  rw [hcomp]
  repeat rw [← Measure.map_map measurable_fst (by fun_prop)]
  have h5 : ((((μ ⊗ₘ (M.obsKernel k).comap Prod.snd measurable_snd) ⊗ₘ actK) ⊗ₘ
      (M.rewardKernel k).comap (fun p ↦ (p.1.1.2, p.2)) (by fun_prop)) ⊗ₘ
    (M.transKernel k).comap (fun p ↦ (p.1.1.1.2, p.1.2)) (by fun_prop)).map Prod.fst =
      (((μ ⊗ₘ (M.obsKernel k).comap Prod.snd measurable_snd) ⊗ₘ actK) ⊗ₘ
        (M.rewardKernel k).comap (fun p ↦ (p.1.1.2, p.2)) (by fun_prop)) :=
    Measure.fst_compProd _ _
  have h4 : (((μ ⊗ₘ (M.obsKernel k).comap Prod.snd measurable_snd) ⊗ₘ actK) ⊗ₘ
      (M.rewardKernel k).comap (fun p ↦ (p.1.1.2, p.2)) (by fun_prop)).map Prod.fst =
      (μ ⊗ₘ (M.obsKernel k).comap Prod.snd measurable_snd) ⊗ₘ actK :=
    Measure.fst_compProd _ _
  have h3 : ((μ ⊗ₘ (M.obsKernel k).comap Prod.snd measurable_snd) ⊗ₘ actK).map Prod.fst =
      μ ⊗ₘ (M.obsKernel k).comap Prod.snd measurable_snd :=
    Measure.fst_compProd _ _
  have h2 : (μ ⊗ₘ (M.obsKernel k).comap Prod.snd measurable_snd).map Prod.fst = μ :=
    Measure.fst_compProd _ _
  rw [h5, h4, h3, h2]

/-- Restricting the length-`H` trajectory measure to its first `k ≤ H` steps recovers the
length-`k` trajectory measure. -/
theorem map_restrictFullTrajectory_trajWithStateMeasure (M : FinitePOMDP S O A)
    (actKs : ∀ k, Kernel ((FullTrajectory S O A k × S) × O) A)
    [∀ k, IsMarkovKernel (actKs k)] {k H : ℕ} (hk : k ≤ H) :
    ((trajWithStateMeasure M actKs H).map Prod.fst).map (restrictFullTrajectory hk) =
      (trajWithStateMeasure M actKs k).map Prod.fst := by
  induction H with
  | zero =>
    obtain rfl : k = 0 := Nat.le_zero.mp hk
    have hid : (@restrictFullTrajectory S O A 0 0 hk) = id := funext restrictFullTrajectory_rfl
    rw [hid, Measure.map_id]
  | succ H ih =>
    rcases Nat.eq_or_lt_of_le hk with rfl | hlt
    · have hid : (@restrictFullTrajectory S O A (H + 1) (H + 1) hk) = id :=
        funext restrictFullTrajectory_rfl
      rw [hid, Measure.map_id]
    · have hkH : k ≤ H := Nat.lt_succ_iff.mp hlt
      have hcomp : (@restrictFullTrajectory S O A k (H + 1) hk) =
          restrictFullTrajectory hkH ∘ dropLastFullTrajectory := funext fun _ ↦ rfl
      rw [hcomp, ← Measure.map_map (measurable_restrictFullTrajectory hkH)
          measurable_dropLastFullTrajectory,
        trajWithStateMeasure_succ, map_dropLast_stepExtendMeasure, ih hkH]

/-- Two action-kernel sequences agreeing at all steps `j < k` induce identical length-`k`
trajectory-and-state measures. -/
theorem trajWithStateMeasure_congr_lt (M : FinitePOMDP S O A)
    {actKs₁ actKs₂ : ∀ k, Kernel ((FullTrajectory S O A k × S) × O) A} {k : ℕ}
    (h : ∀ j < k, actKs₁ j = actKs₂ j) :
    trajWithStateMeasure M actKs₁ k = trajWithStateMeasure M actKs₂ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [trajWithStateMeasure_succ, trajWithStateMeasure_succ,
      h k (Nat.lt_succ_self k), ih fun j hj ↦ h j (Nat.lt_succ_of_lt hj)]

/-- Two action-kernel sequences agreeing at steps `j < k` (`k ≤ M.horizon`) have identical `k`-step
prefix marginals. -/
theorem map_restrictFullTrajectory_trajMeasure_congr (M : FinitePOMDP S O A)
    {actKs₁ actKs₂ : ∀ k, Kernel ((FullTrajectory S O A k × S) × O) A}
    [∀ k, IsMarkovKernel (actKs₁ k)] [∀ k, IsMarkovKernel (actKs₂ k)]
    {k : ℕ} (hk : k ≤ M.horizon) (h : ∀ j < k, actKs₁ j = actKs₂ j) :
    (trajMeasure M actKs₁).map (restrictFullTrajectory hk) =
      (trajMeasure M actKs₂).map (restrictFullTrajectory hk) := by
  rw [trajMeasure_def, trajMeasure_def,
    map_restrictFullTrajectory_trajWithStateMeasure M actKs₁ hk,
    map_restrictFullTrajectory_trajWithStateMeasure M actKs₂ hk,
    trajWithStateMeasure_congr_lt M h]

/-- Switching from `πe` to `πb` at step `0` yields `behaviorTrajMeasure`. -/
theorem prefixEvalTrajMeasure_zero (M : FinitePOMDP S O A) (πb : BehaviorPolicy S A)
    (πe : HistoryTargetPolicy O A) :
    prefixEvalTrajMeasure M πb πe 0 = behaviorTrajMeasure M πb := by
  rw [prefixEvalTrajMeasure_def, behaviorTrajMeasure_def, trajMeasure_def, trajMeasure_def]
  exact congrArg (Measure.map Prod.fst)
    (trajWithStateMeasure_congr_lt M fun j _ ↦ prefixActKernel_of_le πb πe (Nat.zero_le j))

/-- Running `πe` for all `M.horizon` steps yields `evalTrajMeasure`. -/
theorem prefixEvalTrajMeasure_horizon (M : FinitePOMDP S O A) (πb : BehaviorPolicy S A)
    (πe : HistoryTargetPolicy O A) :
    prefixEvalTrajMeasure M πb πe M.horizon = evalTrajMeasure M πe := by
  rw [prefixEvalTrajMeasure_def, evalTrajMeasure_def, trajMeasure_def, trajMeasure_def]
  exact congrArg (Measure.map Prod.fst)
    (trajWithStateMeasure_congr_lt M fun j hj ↦ prefixActKernel_of_lt πb πe hj)

/-- For `k ≤ m` and `k ≤ M.horizon`, the `k`-step prefix marginal of `prefixEvalTrajMeasure` equals
that of `evalTrajMeasure`. -/
theorem map_restrict_prefixEvalTrajMeasure_eq_evalTrajMeasure (M : FinitePOMDP S O A)
    (πb : BehaviorPolicy S A) (πe : HistoryTargetPolicy O A) {k m : ℕ}
    (hk : k ≤ M.horizon) (hkm : k ≤ m) :
    (prefixEvalTrajMeasure M πb πe m).map (restrictFullTrajectory hk) =
      (evalTrajMeasure M πe).map (restrictFullTrajectory hk) := by
  rw [prefixEvalTrajMeasure_def, evalTrajMeasure_def]
  exact map_restrictFullTrajectory_trajMeasure_congr M hk fun j hj ↦
    prefixActKernel_of_lt πb πe (Nat.lt_of_lt_of_le hj hkm)

/-- For `t < m`, the marginal law of `R_t` under `prefixEvalTrajMeasure` equals its law under
`evalTrajMeasure`. -/
theorem map_rewardAt_prefixEvalTrajMeasure_eq_evalTrajMeasure (M : FinitePOMDP S O A)
    (πb : BehaviorPolicy S A) (πe : HistoryTargetPolicy O A) {m : ℕ}
    (t : Fin M.horizon) (ht : t.1 < m) :
    (prefixEvalTrajMeasure M πb πe m).map (rewardAt t) =
      (evalTrajMeasure M πe).map (rewardAt t) := by
  have hk : t.1 + 1 ≤ M.horizon := Nat.succ_le_of_lt t.2
  have hcomp : (@rewardAt S O A M.horizon t) =
      rewardAt (Fin.last t.1) ∘ restrictFullTrajectory hk := funext fun _ ↦ rfl
  rw [hcomp,
    ← Measure.map_map (measurable_rewardAt (Fin.last t.1)) (measurable_restrictFullTrajectory hk),
    ← Measure.map_map (measurable_rewardAt (Fin.last t.1)) (measurable_restrictFullTrajectory hk),
    map_restrict_prefixEvalTrajMeasure_eq_evalTrajMeasure M πb πe hk (Nat.succ_le_of_lt ht)]

/-- For `t < m`, the expected step-`t` reward under `prefixEvalTrajMeasure` equals that under
`evalTrajMeasure`. -/
theorem integral_rewardAt_prefixEvalTrajMeasure_eq_evalTrajMeasure (M : FinitePOMDP S O A)
    (πb : BehaviorPolicy S A) (πe : HistoryTargetPolicy O A) {m : ℕ}
    (t : Fin M.horizon) (ht : t.1 < m) :
    ∫ τ, rewardAt t τ ∂(prefixEvalTrajMeasure M πb πe m) =
      ∫ τ, rewardAt t τ ∂(evalTrajMeasure M πe) := by
  have h1 := (integral_map (μ := prefixEvalTrajMeasure M πb πe m)
    (measurable_rewardAt t).aemeasurable aestronglyMeasurable_id).symm
  have h2 := (integral_map (μ := evalTrajMeasure M πe)
    (measurable_rewardAt t).aemeasurable aestronglyMeasurable_id).symm
  simpa only [id_eq] using
    h1.trans ((congrArg (∫ r, r ∂·)
      (map_rewardAt_prefixEvalTrajMeasure_eq_evalTrajMeasure M πb πe t ht)).trans h2.symm)

/-- For `k ≤ t` and `k ≤ M.horizon`, the `k`-step prefix marginal of `interveneAtStepTrajMeasure`
equals that of `evalTrajMeasure`. -/
theorem map_restrict_interveneAtStepTrajMeasure_eq_evalTrajMeasure (M : FinitePOMDP S O A)
    (πb : BehaviorPolicy S A) (πe : HistoryTargetPolicy O A) {k t : ℕ} (a : A)
    (hk : k ≤ M.horizon) (hkt : k ≤ t) :
    (interveneAtStepTrajMeasure M πb πe t a).map (restrictFullTrajectory hk) =
      (evalTrajMeasure M πe).map (restrictFullTrajectory hk) := by
  rw [interveneAtStepTrajMeasure_def, evalTrajMeasure_def]
  exact map_restrictFullTrajectory_trajMeasure_congr M hk fun j hj ↦
    interveneActKernel_of_lt πb πe a (Nat.lt_of_lt_of_le hj hkt)

/-- One-step Markov factorization of `(τ_{< t}, S_t, O_t, A_t, R_t)` under `trajMeasure M actKs`. -/
theorem map_stepRewardTuple_trajMeasure (M : FinitePOMDP S O A)
    (actKs : ∀ k, Kernel ((FullTrajectory S O A k × S) × O) A)
    [∀ k, IsMarkovKernel (actKs k)] (t : Fin M.horizon) :
    (trajMeasure M actKs).map
        (fun τ ↦ ((((restrictFullTrajectory (Nat.le_of_lt t.2) τ, stateAt t τ),
          obsAt t τ), actionAt t τ), rewardAt t τ)) =
      (((trajWithStateMeasure M actKs t.1 ⊗ₘ
          (M.obsKernel t.1).comap Prod.snd measurable_snd) ⊗ₘ actKs t.1) ⊗ₘ
        (M.rewardKernel t.1).comap (fun p ↦ (p.1.1.2, p.2)) (by fun_prop)) := by
  have hk : t.1 + 1 ≤ M.horizon := Nat.succ_le_of_lt t.2
  let extract : FullTrajectory S O A (t.1 + 1) →
      ((((FullTrajectory S O A t.1 × S) × O) × A) × ℝ) :=
    fun τ ↦ ((((dropLastFullTrajectory τ, stateAt (Fin.last t.1) τ),
      obsAt (Fin.last t.1) τ), actionAt (Fin.last t.1) τ), rewardAt (Fin.last t.1) τ)
  have hextract : Measurable extract :=
    (((measurable_dropLastFullTrajectory.prodMk (measurable_stateAt _)).prodMk
      (measurable_obsAt _)).prodMk (measurable_actionAt _)).prodMk (measurable_rewardAt _)
  have hcomp :
      (fun τ ↦ ((((restrictFullTrajectory (Nat.le_of_lt t.2) τ, stateAt t τ),
        obsAt t τ), actionAt t τ), rewardAt t τ)) = extract ∘ restrictFullTrajectory hk :=
    funext fun _ ↦ rfl
  rw [hcomp, ← Measure.map_map hextract (measurable_restrictFullTrajectory hk), trajMeasure_def,
    map_restrictFullTrajectory_trajWithStateMeasure M actKs hk, trajWithStateMeasure_succ,
    stepExtendMeasure_def, Measure.map_map measurable_fst measurable_stepAssemble,
    Measure.map_map hextract (measurable_fst.comp measurable_stepAssemble)]
  have hproj : extract ∘ Prod.fst ∘
      (fun p : ((((FullTrajectory S O A t.1 × S) × O) × A) × ℝ) × S ↦
        ((p.1.1.1.1.1.1,
          Fin.snoc (α := fun _ ↦ FullStep S O A) p.1.1.1.1.1.2
            (p.1.1.1.1.2, p.1.1.1.2, p.1.1.2, p.1.2)), p.2)) = Prod.fst := by
    funext ⟨⟨⟨⟨⟨⟨o₀, steps⟩, s⟩, o⟩, a⟩, r⟩, s'⟩
    simp [extract, dropLastFullTrajectory]
  rw [hproj]
  exact Measure.fst_compProd _ _
end PrefixAndMarkov

/-! ### Reward Boundedness and Integrability -/

section RewardIntegrability
variable {S : Type u} {O : Type v} {A : Type w}
  [MeasurableSpace S] [MeasurableSpace O] [MeasurableSpace A]

/-- Almost-everywhere reward bound `|R_t| ≤ M.rewardBound` under any trajectory measure. -/
theorem ae_abs_rewardAt_le_trajMeasure (M : FinitePOMDP S O A)
    (actKs : ∀ k, Kernel ((FullTrajectory S O A k × S) × O) A)
    [∀ k, IsMarkovKernel (actKs k)] (t : Fin M.horizon) :
    ∀ᵐ τ ∂(trajMeasure M actKs), |rewardAt t τ| ≤ M.rewardBound := by
  let tup : FullTrajectory S O A M.horizon → ((((FullTrajectory S O A t.1 × S) × O) × A) × ℝ) :=
    fun τ ↦ ((((restrictFullTrajectory (Nat.le_of_lt t.2) τ, stateAt t τ),
      obsAt t τ), actionAt t τ), rewardAt t τ)
  have htup : Measurable tup :=
    ((((measurable_restrictFullTrajectory (Nat.le_of_lt t.2)).prodMk (measurable_stateAt t)).prodMk
      (measurable_obsAt t)).prodMk (measurable_actionAt t)).prodMk (measurable_rewardAt t)
  have hs : MeasurableSet
      {q : ((((FullTrajectory S O A t.1 × S) × O) × A) × ℝ) | |q.2| ≤ M.rewardBound} :=
    measurableSet_le (continuous_abs.measurable.comp measurable_snd) measurable_const
  have hae : ∀ᵐ q ∂((trajMeasure M actKs).map tup), |q.2| ≤ M.rewardBound := by
    rw [map_stepRewardTuple_trajMeasure M actKs t, Measure.ae_compProd_iff hs]
    exact Filter.Eventually.of_forall fun p ↦ M.reward_ae_bdd t.1 p.1.1.2 p.2
  exact (ae_map_iff htup.aemeasurable hs).mp hae

/-- Single-step reward `rewardAt t` is integrable under any trajectory measure. -/
theorem integrable_rewardAt_trajMeasure (M : FinitePOMDP S O A)
    (actKs : ∀ k, Kernel ((FullTrajectory S O A k × S) × O) A)
    [∀ k, IsMarkovKernel (actKs k)] (t : Fin M.horizon) :
    Integrable (rewardAt t) (trajMeasure M actKs) :=
  Integrable.of_bound (measurable_rewardAt t).aestronglyMeasurable M.rewardBound
    (by filter_upwards [ae_abs_rewardAt_le_trajMeasure M actKs t] with τ hτ
        simpa only [Real.norm_eq_abs] using hτ)

/-- Single-step reward `rewardAt t` belongs to `L^p` for every `p : ℝ≥0∞`. -/
theorem memLp_rewardAt_trajMeasure (M : FinitePOMDP S O A)
    (actKs : ∀ k, Kernel ((FullTrajectory S O A k × S) × O) A)
    [∀ k, IsMarkovKernel (actKs k)] (t : Fin M.horizon) (p : ℝ≥0∞) :
    MemLp (rewardAt t) p (trajMeasure M actKs) :=
  MemLp.of_bound (measurable_rewardAt t).aestronglyMeasurable M.rewardBound
    (by filter_upwards [ae_abs_rewardAt_le_trajMeasure M actKs t] with τ hτ
        simpa only [Real.norm_eq_abs] using hτ)

/-- Absolute expected reward at step `t` is bounded by `M.rewardBound`. -/
theorem abs_integral_rewardAt_le_trajMeasure (M : FinitePOMDP S O A)
    (actKs : ∀ k, Kernel ((FullTrajectory S O A k × S) × O) A)
    [∀ k, IsMarkovKernel (actKs k)] (t : Fin M.horizon) :
    |∫ τ, rewardAt t τ ∂(trajMeasure M actKs)| ≤ M.rewardBound :=
  abs_integral_le_integral_abs.trans <|
    (integral_mono_ae (integrable_rewardAt_trajMeasure M actKs t).abs
      (integrable_const M.rewardBound) (ae_abs_rewardAt_le_trajMeasure M actKs t)).trans
      (by simp)

theorem integrable_rewardAt_behaviorTrajMeasure (M : FinitePOMDP S O A)
    (πb : BehaviorPolicy S A) (t : Fin M.horizon) :
    Integrable (rewardAt t) (behaviorTrajMeasure M πb) :=
  integrable_rewardAt_trajMeasure M (behaviorActKernel πb) t

theorem integrable_rewardAt_evalTrajMeasure (M : FinitePOMDP S O A)
    (πe : HistoryTargetPolicy O A) (t : Fin M.horizon) :
    Integrable (rewardAt t) (evalTrajMeasure M πe) :=
  integrable_rewardAt_trajMeasure M (targetActKernel πe) t

theorem integrable_rewardAt_prefixEvalTrajMeasure (M : FinitePOMDP S O A)
    (πb : BehaviorPolicy S A) (πe : HistoryTargetPolicy O A) (m : ℕ) (t : Fin M.horizon) :
    Integrable (rewardAt t) (prefixEvalTrajMeasure M πb πe m) :=
  integrable_rewardAt_trajMeasure M (prefixActKernel πb πe m) t

theorem integrable_rewardAt_interveneAtStepTrajMeasure (M : FinitePOMDP S O A)
    (πb : BehaviorPolicy S A) (πe : HistoryTargetPolicy O A) (s : ℕ) (a : A)
    (t : Fin M.horizon) :
    Integrable (rewardAt t) (interveneAtStepTrajMeasure M πb πe s a) :=
  integrable_rewardAt_trajMeasure M (interveneActKernel πb πe s a) t

/-- Almost-everywhere reward bound under the time-independent product trajectory measure. -/
theorem ae_abs_rewardAt_le_indepTrajMeasure (M : FinitePOMDP S O A)
    (πb : BehaviorPolicy S A) (t : Fin M.horizon) :
    ∀ᵐ τ ∂(indepTrajMeasure M πb), |rewardAt t τ| ≤ M.rewardBound := by
  have : ∀ i : Fin M.horizon,
      IsProbabilityMeasure ((behaviorTrajMeasure M πb).map (fun τ ↦ τ.2 i)) := fun i ↦
    (Measure.isProbabilityMeasure_map_iff
      ((measurable_pi_apply i).comp measurable_snd).aemeasurable).mpr inferInstance
  have hmap : (indepTrajMeasure M πb).map (fun τ ↦ τ.2 t) =
      (behaviorTrajMeasure M πb).map (fun τ ↦ τ.2 t) := by
    rw [indepTrajMeasure_def]
    change (M.initPriorObs.prod _).map ((fun f : Fin M.horizon → FullStep S O A ↦ f t) ∘ Prod.snd) =
      _
    rw [← Measure.map_map (measurable_pi_apply t) measurable_snd, Measure.map_snd_prod,
      measure_univ, one_smul, (measurePreserving_eval _ t).map_eq]
  have hs : MeasurableSet {x : FullStep S O A | |x.2.2.2| ≤ M.rewardBound} :=
    measurableSet_le (continuous_abs.measurable.comp (by fun_prop)) measurable_const
  have h1 : ∀ᵐ x ∂((behaviorTrajMeasure M πb).map (fun τ ↦ τ.2 t)), |x.2.2.2| ≤ M.rewardBound :=
    (ae_map_iff ((measurable_pi_apply t).comp measurable_snd).aemeasurable hs).mpr
      (ae_abs_rewardAt_le_trajMeasure M (behaviorActKernel πb) t)
  rw [← hmap] at h1
  exact (ae_map_iff ((measurable_pi_apply t).comp measurable_snd).aemeasurable hs).mp h1

/-- Single-step reward `rewardAt t` is integrable under `indepTrajMeasure M πb`. -/
theorem integrable_rewardAt_indepTrajMeasure (M : FinitePOMDP S O A)
    (πb : BehaviorPolicy S A) (t : Fin M.horizon) :
    Integrable (rewardAt t) (indepTrajMeasure M πb) :=
  Integrable.of_bound (measurable_rewardAt t).aestronglyMeasurable M.rewardBound
    (by filter_upwards [ae_abs_rewardAt_le_indepTrajMeasure M πb t] with τ hτ
        simpa only [Real.norm_eq_abs] using hτ)

/-- Uniform bound on discounted finite-horizon policy value. -/
theorem abs_policyValue_le (M : FinitePOMDP S O A) (πe : HistoryTargetPolicy O A) (γ : ℝ) :
    |M.policyValue πe γ| ≤ (∑ t : Fin M.horizon, |γ| ^ (t : ℕ)) * M.rewardBound := by
  rw [FinitePOMDP.policyValue_def, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ ↦ ?_)
  rw [abs_mul, abs_pow]
  exact mul_le_mul_of_nonneg_left
    (abs_integral_rewardAt_le_trajMeasure M (targetActKernel πe) t) (pow_nonneg (abs_nonneg γ) _)
end RewardIntegrability

/-! ### Concrete Non-Degenerate Witness: Binary Noisy-Sensor POMDP -/

section NoisySensorWitness

private def boolBernoulli (p : ℝ) : Measure Bool :=
  ENNReal.ofReal (1 - p) • Measure.dirac false + ENNReal.ofReal p • Measure.dirac true

private lemma isProbabilityMeasure_boolBernoulli {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    IsProbabilityMeasure (boolBernoulli p) := by
  refine ⟨?_⟩
  simp only [boolBernoulli, add_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_add (sub_nonneg.mpr h1) h0]
  norm_num

/-- Two-state noisy-sensor POMDP over `Bool` states, observations, and actions with flip
probability `eps ∈ [0, 1]`, horizon `H`, and reward `±1` for matching or mismatching the state. -/
@[expose]
def noisySensorPOMDP (H : ℕ) (eps : ℝ) (h0 : 0 ≤ eps) (h1 : eps ≤ 1) :
    FinitePOMDP Bool Bool Bool where
  horizon := H
  initPriorObs :=
    ENNReal.ofReal (1 / 2) • Measure.dirac false + ENNReal.ofReal (1 / 2) • Measure.dirac true
  isProbabilityMeasure_initPriorObs := by
    have h := isProbabilityMeasure_boolBernoulli (p := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    simpa only [boolBernoulli, show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num] using h
  initStateKernel :=
    Kernel.const Bool
      (ENNReal.ofReal (1 / 2) • Measure.dirac false + ENNReal.ofReal (1 / 2) • Measure.dirac true)
  isMarkovKernel_initStateKernel := by
    have h := isProbabilityMeasure_boolBernoulli (p := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    have : IsProbabilityMeasure
        (ENNReal.ofReal (1 / 2) • Measure.dirac false +
          ENNReal.ofReal (1 / 2) • Measure.dirac true) := by
      simpa only [boolBernoulli, show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num] using h
    infer_instance
  obsKernel _ :=
    Kernel.mk
      (fun s ↦
        if s then
          ENNReal.ofReal eps • Measure.dirac false +
            ENNReal.ofReal (1 - eps) • Measure.dirac true
        else
          ENNReal.ofReal (1 - eps) • Measure.dirac false +
            ENNReal.ofReal eps • Measure.dirac true)
      (measurable_of_countable _)
  isMarkovKernel_obsKernel _ := ⟨fun s ↦ by
    dsimp
    split_ifs
    · have h := isProbabilityMeasure_boolBernoulli (sub_nonneg.mpr h1) (by linarith)
      simpa only [boolBernoulli, sub_sub_cancel] using h
    · exact isProbabilityMeasure_boolBernoulli h0 h1⟩
  rewardKernel _ :=
    Kernel.mk (fun sa ↦ Measure.dirac (if sa.1 = sa.2 then (1 : ℝ) else -1))
      (measurable_of_countable _)
  isMarkovKernel_rewardKernel _ := ⟨fun _ ↦ by dsimp; infer_instance⟩
  transKernel _ :=
    Kernel.mk
      (fun sa ↦
        if sa.2 then
          ENNReal.ofReal eps • Measure.dirac false +
            ENNReal.ofReal (1 - eps) • Measure.dirac true
        else
          ENNReal.ofReal (1 - eps) • Measure.dirac false +
            ENNReal.ofReal eps • Measure.dirac true)
      (measurable_of_countable _)
  isMarkovKernel_transKernel _ := ⟨fun sa ↦ by
    dsimp
    split_ifs
    · have h := isProbabilityMeasure_boolBernoulli (sub_nonneg.mpr h1) (by linarith)
      simpa only [boolBernoulli, sub_sub_cancel] using h
    · exact isProbabilityMeasure_boolBernoulli h0 h1⟩
  rewardBound := 1
  rewardBound_nonneg := zero_le_one
  reward_ae_bdd _ s a := by
    change ∀ᵐ r ∂Measure.dirac (if s = a then (1 : ℝ) else -1), |r| ≤ 1
    rw [ae_dirac_iff (measurableSet_le continuous_abs.measurable measurable_const)]
    split_ifs <;> norm_num

@[simp, grind =]
theorem noisySensorPOMDP_horizon (H : ℕ) (eps : ℝ) (h0 : 0 ≤ eps) (h1 : eps ≤ 1) :
    (noisySensorPOMDP H eps h0 h1).horizon = H := by rfl

@[simp, grind =]
theorem noisySensorPOMDP_initPriorObs (H : ℕ) (eps : ℝ) (h0 : 0 ≤ eps) (h1 : eps ≤ 1) :
    (noisySensorPOMDP H eps h0 h1).initPriorObs =
      ENNReal.ofReal (1 / 2) • Measure.dirac false +
        ENNReal.ofReal (1 / 2) • Measure.dirac true := by rfl

@[simp, grind =]
theorem noisySensorPOMDP_initStateKernel (H : ℕ) (eps : ℝ) (h0 : 0 ≤ eps) (h1 : eps ≤ 1) :
    (noisySensorPOMDP H eps h0 h1).initStateKernel =
      Kernel.const Bool
        (ENNReal.ofReal (1 / 2) • Measure.dirac false +
          ENNReal.ofReal (1 / 2) • Measure.dirac true) := by rfl

@[simp, grind =]
theorem noisySensorPOMDP_obsKernel_apply (H : ℕ) (eps : ℝ) (h0 : 0 ≤ eps) (h1 : eps ≤ 1)
    (t : ℕ) (s : Bool) :
    (noisySensorPOMDP H eps h0 h1).obsKernel t s =
      if s then
        ENNReal.ofReal eps • Measure.dirac false + ENNReal.ofReal (1 - eps) • Measure.dirac true
      else
        ENNReal.ofReal (1 - eps) • Measure.dirac false +
          ENNReal.ofReal eps • Measure.dirac true := by rfl

@[simp, grind =]
theorem noisySensorPOMDP_rewardKernel_apply (H : ℕ) (eps : ℝ) (h0 : 0 ≤ eps) (h1 : eps ≤ 1)
    (t : ℕ) (sa : Bool × Bool) :
    (noisySensorPOMDP H eps h0 h1).rewardKernel t sa =
      Measure.dirac (if sa.1 = sa.2 then (1 : ℝ) else -1) := by rfl

@[simp, grind =]
theorem noisySensorPOMDP_transKernel_apply (H : ℕ) (eps : ℝ) (h0 : 0 ≤ eps) (h1 : eps ≤ 1)
    (t : ℕ) (sa : Bool × Bool) :
    (noisySensorPOMDP H eps h0 h1).transKernel t sa =
      if sa.2 then
        ENNReal.ofReal eps • Measure.dirac false + ENNReal.ofReal (1 - eps) • Measure.dirac true
      else
        ENNReal.ofReal (1 - eps) • Measure.dirac false +
          ENNReal.ofReal eps • Measure.dirac true := by rfl

@[simp, grind =]
theorem noisySensorPOMDP_rewardBound (H : ℕ) (eps : ℝ) (h0 : 0 ≤ eps) (h1 : eps ≤ 1) :
    (noisySensorPOMDP H eps h0 h1).rewardBound = 1 := by rfl

/-- Latent-state-dependent stochastic behavior policy for `noisySensorPOMDP`. -/
@[expose]
def noisyBehaviorPolicy : BehaviorPolicy Bool Bool where
  actKernel _ :=
    Kernel.mk
      (fun s ↦
        if s then
          ENNReal.ofReal (1 / 4) • Measure.dirac false +
            ENNReal.ofReal (3 / 4) • Measure.dirac true
        else
          ENNReal.ofReal (3 / 4) • Measure.dirac false +
            ENNReal.ofReal (1 / 4) • Measure.dirac true)
      (measurable_of_countable _)
  isMarkovKernel_actKernel _ := ⟨fun s ↦ by
    dsimp
    split_ifs
    · have h := isProbabilityMeasure_boolBernoulli (p := (3 / 4 : ℝ)) (by norm_num) (by norm_num)
      simpa only [boolBernoulli, show (1 - (3 / 4 : ℝ)) = 1 / 4 by norm_num] using h
    · have h := isProbabilityMeasure_boolBernoulli (p := (1 / 4 : ℝ)) (by norm_num) (by norm_num)
      simpa only [boolBernoulli, show (1 - (1 / 4 : ℝ)) = 3 / 4 by norm_num] using h⟩

theorem noisyBehaviorPolicy_def (t : ℕ) :
    noisyBehaviorPolicy.actKernel t =
      Kernel.mk
        (fun s ↦
          if s then
            ENNReal.ofReal (1 / 4) • Measure.dirac false +
              ENNReal.ofReal (3 / 4) • Measure.dirac true
          else
            ENNReal.ofReal (3 / 4) • Measure.dirac false +
              ENNReal.ofReal (1 / 4) • Measure.dirac true)
        (measurable_of_countable _) := by rfl

@[simp, grind =]
theorem noisyBehaviorPolicy_actKernel_apply (t : ℕ) (s : Bool) :
    noisyBehaviorPolicy.actKernel t s =
      if s then
        ENNReal.ofReal (1 / 4) • Measure.dirac false + ENNReal.ofReal (3 / 4) • Measure.dirac true
      else
        ENNReal.ofReal (3 / 4) • Measure.dirac false +
          ENNReal.ofReal (1 / 4) • Measure.dirac true := by
  rfl

/-- Observation-following deterministic target policy for `noisySensorPOMDP`. -/
@[expose]
def noisyTargetPolicy : HistoryTargetPolicy Bool Bool where
  act _ o _ := o
  measurable_act _ := measurable_fst

theorem noisyTargetPolicy_def (t : ℕ) :
    noisyTargetPolicy.act t = fun o _ ↦ o := by rfl

@[simp, grind =]
theorem noisyTargetPolicy_act (t : ℕ) (o : Bool) (h : ObsTrajectory Bool Bool t) :
    noisyTargetPolicy.act t o h = o := by rfl

private lemma integral_boolBernoulli {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (f : Bool → ℝ) :
    ∫ b, f b ∂(boolBernoulli p) = (1 - p) * f false + p * f true := by
  have : IsFiniteMeasure (ENNReal.ofReal (1 - p) • Measure.dirac false) :=
    ⟨by rw [smul_apply, smul_eq_mul, measure_univ, mul_one]; exact ENNReal.ofReal_lt_top⟩
  have : IsFiniteMeasure (ENNReal.ofReal p • Measure.dirac true) :=
    ⟨by rw [smul_apply, smul_eq_mul, measure_univ, mul_one]; exact ENNReal.ofReal_lt_top⟩
  rw [boolBernoulli, integral_add_measure Integrable.of_finite Integrable.of_finite,
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
    ENNReal.toReal_ofReal (sub_nonneg.mpr h1), ENNReal.toReal_ofReal h0, smul_eq_mul, smul_eq_mul]

/-- Closed-form expected reward at any step `t` for `noisyTargetPolicy` in `noisySensorPOMDP`. -/
theorem integral_rewardAt_noisySensorPOMDP (H : ℕ) (eps : ℝ) (h0 : 0 ≤ eps) (h1 : eps ≤ 1)
    (t : Fin (noisySensorPOMDP H eps h0 h1).horizon) :
    ∫ τ, rewardAt t τ ∂(evalTrajMeasure (noisySensorPOMDP H eps h0 h1) noisyTargetPolicy) =
      1 - 2 * eps := by
  let M := noisySensorPOMDP H eps h0 h1
  let tup : FullTrajectory Bool Bool Bool M.horizon →
      ((((FullTrajectory Bool Bool Bool t.1 × Bool) × Bool) × Bool) × ℝ) :=
    fun τ ↦ ((((restrictFullTrajectory (Nat.le_of_lt t.2) τ, stateAt t τ),
      obsAt t τ), actionAt t τ), rewardAt t τ)
  have htup : Measurable tup :=
    ((((measurable_restrictFullTrajectory (Nat.le_of_lt t.2)).prodMk (measurable_stateAt t)).prodMk
      (measurable_obsAt t)).prodMk (measurable_actionAt t)).prodMk (measurable_rewardAt t)
  rw [show ∫ τ, rewardAt t τ ∂(evalTrajMeasure M noisyTargetPolicy) =
        ∫ q, q.2 ∂((evalTrajMeasure M noisyTargetPolicy).map tup) from
      (integral_map htup.aemeasurable measurable_snd.aestronglyMeasurable).symm,
    evalTrajMeasure_def, map_stepRewardTuple_trajMeasure M (targetActKernel noisyTargetPolicy) t]
  have hint3 : Integrable Prod.snd
      (((trajWithStateMeasure M (targetActKernel noisyTargetPolicy) t.1 ⊗ₘ
          (M.obsKernel t.1).comap Prod.snd measurable_snd) ⊗ₘ
        targetActKernel noisyTargetPolicy t.1) ⊗ₘ
        (M.rewardKernel t.1).comap (fun p ↦ (p.1.1.2, p.2)) (by fun_prop)) := by
    refine Integrable.of_bound measurable_snd.aestronglyMeasurable M.rewardBound ?_
    have hms : MeasurableSet
        {q : ((((FullTrajectory Bool Bool Bool t.1 × Bool) × Bool) × Bool) × ℝ) |
          ‖q.2‖ ≤ M.rewardBound} :=
      measurableSet_le (measurable_norm.comp measurable_snd) measurable_const
    rw [Measure.ae_compProd_iff hms]
    exact Filter.Eventually.of_forall fun p ↦ by
      filter_upwards [M.reward_ae_bdd t.1 p.1.1.2 p.2] with r hr
      simpa only [Real.norm_eq_abs] using hr
  rw [Measure.integral_compProd hint3]
  have hrew : (fun p : (((FullTrajectory Bool Bool Bool t.1 × Bool) × Bool) × Bool) ↦
      ∫ r, r ∂((M.rewardKernel t.1).comap (fun p ↦ (p.1.1.2, p.2)) (by fun_prop) p)) =
      fun p ↦ if p.1.1.2 = p.2 then (1 : ℝ) else -1 := funext fun p ↦ by
    change ∫ r, r ∂Measure.dirac (if p.1.1.2 = p.2 then (1 : ℝ) else -1) = _
    rw [integral_dirac]
  have hint2 : Integrable
      (fun p : ((FullTrajectory Bool Bool Bool t.1 × Bool) × Bool) × Bool ↦
        if p.1.1.2 = p.2 then (1 : ℝ) else -1)
      ((trajWithStateMeasure M (targetActKernel noisyTargetPolicy) t.1 ⊗ₘ
          (M.obsKernel t.1).comap Prod.snd measurable_snd) ⊗ₘ
        targetActKernel noisyTargetPolicy t.1) :=
    Integrable.of_bound
      ((measurable_of_countable fun sa : Bool × Bool ↦ if sa.1 = sa.2 then (1 : ℝ) else -1).comp
        (by fun_prop :
          Measurable fun p : ((FullTrajectory Bool Bool Bool t.1 × Bool) × Bool) × Bool ↦
            (p.1.1.2, p.2))).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun _ ↦ by split_ifs <;> norm_num)
  rw [hrew, Measure.integral_compProd hint2]
  simp only [targetActKernel_apply, noisyTargetPolicy_act, integral_dirac]
  have hint1 : Integrable
      (fun q : (FullTrajectory Bool Bool Bool t.1 × Bool) × Bool ↦
        if q.1.2 = q.2 then (1 : ℝ) else -1)
      (trajWithStateMeasure M (targetActKernel noisyTargetPolicy) t.1 ⊗ₘ
        (M.obsKernel t.1).comap Prod.snd measurable_snd) :=
    Integrable.of_bound
      ((measurable_of_countable fun so : Bool × Bool ↦ if so.1 = so.2 then (1 : ℝ) else -1).comp
        (by fun_prop : Measurable fun q : (FullTrajectory Bool Bool Bool t.1 × Bool) × Bool ↦
          (q.1.2, q.2))).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun _ ↦ by split_ifs <;> norm_num)
  rw [Measure.integral_compProd hint1]
  simp only [Kernel.comap_apply]
  have hobs : ∀ s : Bool,
      ∫ o, (if s = o then (1 : ℝ) else -1) ∂(M.obsKernel t.1 s) = 1 - 2 * eps := by
    intro s
    cases s
    · change ∫ o, (if false = o then (1 : ℝ) else -1) ∂boolBernoulli eps = 1 - 2 * eps
      rw [integral_boolBernoulli h0 h1]; norm_num; ring
    · rw [show M.obsKernel t.1 true = boolBernoulli (1 - eps) by
        simp only [M, noisySensorPOMDP_obsKernel_apply, ↓reduceIte, boolBernoulli, sub_sub_cancel]]
      rw [integral_boolBernoulli (sub_nonneg.mpr h1) (by linarith)]; norm_num; ring
  simp_rw [hobs]
  simp

/-- Closed-form undiscounted policy value for `noisyTargetPolicy` in `noisySensorPOMDP`. -/
theorem policyValue_noisySensorPOMDP (H : ℕ) (eps : ℝ) (h0 : 0 ≤ eps) (h1 : eps ≤ 1) :
    (noisySensorPOMDP H eps h0 h1).policyValue noisyTargetPolicy 1 = (H : ℝ) * (1 - 2 * eps) := by
  rw [FinitePOMDP.policyValue_def]
  simp only [one_pow, one_mul, integral_rewardAt_noisySensorPOMDP, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, noisySensorPOMDP_horizon, nsmul_eq_mul]

/-- Concrete 0-axiom non-degenerate finite-horizon POMDP witness with `0 < eps < 1`, `horizon ≥ 2`,
strictly positive policy value, and probability-measure instances for all induced trajectory
laws. -/
theorem exists_nondegenerate_finitePOMDP :
    ∃ (M : FinitePOMDP Bool Bool Bool) (πb : BehaviorPolicy Bool Bool)
      (πe : HistoryTargetPolicy Bool Bool) (eps : ℝ),
      0 < eps ∧ eps < 1 ∧ 2 ≤ M.horizon ∧ 0 < M.rewardBound ∧
      IsProbabilityMeasure (behaviorTrajMeasure M πb) ∧
      IsProbabilityMeasure (evalTrajMeasure M πe) ∧
      IsProbabilityMeasure (prefixEvalTrajMeasure M πb πe 1) ∧
      IsProbabilityMeasure (interveneAtStepTrajMeasure M πb πe 0 true) ∧
      IsProbabilityMeasure (obsBehaviorTrajMeasure M πb) ∧
      0 < M.policyValue πe 1 := by
  refine ⟨noisySensorPOMDP 2 (1 / 4) (by norm_num) (by norm_num),
    noisyBehaviorPolicy, noisyTargetPolicy, 1 / 4,
    by norm_num, by norm_num, le_rfl, by norm_num,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, ?_⟩
  rw [policyValue_noisySensorPOMDP]
  norm_num

end NoisySensorWitness

end ProbabilityTheory

end
end
