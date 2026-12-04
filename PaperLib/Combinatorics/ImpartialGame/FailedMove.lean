module

public import PaperLib.Combinatorics.ImpartialGame.Remoteness
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Independent Failed-Move Impartial Games: Trajectory Measure and Markov Disintegration

This module constructs the measure-theoretic model of impartial normal-play games with independent
Bernoulli(`p`) move failures (`0 < p ≤ 1`) directly on Mathlib's canonical `Digraph V` carrier,
building on `PaperLib.Combinatorics.ImpartialGame.Remoteness` and
`ProbabilityTheory.Kernel.traj` (Ionescu–Tulcea theorem):

1. **Reachable state space and history-dependent randomized strategies**:
   - `Digraph.ReachableFrom`, `Digraph.PlayStep`, `Digraph.PlayState`;
   - `Digraph.FailedMoveStrategy` mapping any finite play history to a
     `PMF {t : V // G.Adj s t}` at any non-sink position `s`, together with
     `Digraph.FailedMoveStrategy.stationary` for deterministic stationary strategies and
     `Digraph.FailedMoveStrategy.prependHistory` for continuation strategies.
2. **Ionescu–Tulcea trajectory measure and game events**:
   - `Digraph.failedMoveStepPMF`, `Digraph.failedMoveStepKernel`, and `Digraph.playMeasure`
     constructed genuinely on infinite trajectories via `ProbabilityTheory.Kernel.trajMeasure`;
   - `Digraph.terminationTime`, `Digraph.terminatesEvent`, `Digraph.player1WinsEvent`, and
     `Digraph.player2WinsEvent`, together with measurability, disjointness, and partition lemmas.
3. **One-step Markov disintegration**:
   - `Digraph.prependStep` and `Digraph.playMeasure_eq_bind_step_zero`, expressing `playMeasure`
     at `s₀` as the `Measure.bind` of step `0` followed by the shifted continuation `playMeasure`
     with swapped, history-updated strategies.

## Main declarations

- `Digraph.ReachableFrom`, `Digraph.PlayStep`, `Digraph.PlayState`, `Digraph.initialPlayState`
- `Digraph.FailedMoveStrategy`, `Digraph.FailedMoveStrategy.stationary`,
  `Digraph.FailedMoveStrategy.prependHistory`
- `Digraph.failedMoveStepPMF`, `Digraph.failedMoveStepKernel`, `Digraph.playMeasure`,
  `Digraph.playMeasure_eval_zero_eq`
- `Digraph.terminationTime`, `Digraph.terminatesEvent`, `Digraph.player1WinsEvent`,
  `Digraph.player2WinsEvent`, `Digraph.disjoint_player1WinsEvent_player2WinsEvent`,
  `Digraph.player1WinsEvent_union_player2WinsEvent`
- `Digraph.prependStep`, `Digraph.playMeasure_eq_bind_step_zero`
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Preorder ProbabilityTheory Relation Set
open scoped ENNReal NNReal Topology

namespace Digraph

section Model
variable {V : Type*}

/-- The subtype of vertices reachable in zero or more directed steps from an initial position `s₀`
in `G`. -/
abbrev ReachableFrom (G : Digraph V) (s₀ : V) : Type _ :=
  {v : V // ReflTransGen G.Adj s₀ v}

/-- Under `WellFounded (flip G.Adj)` and `G.IsOutLocallyFinite`, `G.ReachableFrom s₀` is finite. -/
theorem finite_reachableFrom {G : Digraph V} (hwf : WellFounded (flip G.Adj))
    (hfin : G.IsOutLocallyFinite) (s₀ : V) : Finite (G.ReachableFrom s₀) :=
  (finite_reachable_of_wellFounded_flip hwf hfin s₀).to_subtype

/-- One step of play in the failed-move game started at `s₀`: the current reachable position,
the previously attempted option (if any), and a Boolean recording whether that attempt succeeded. -/
abbrev PlayStep (G : Digraph V) (s₀ : V) : Type _ :=
  G.ReachableFrom s₀ × Option (G.ReachableFrom s₀) × Bool

/-- Under `WellFounded (flip G.Adj)` and `G.IsOutLocallyFinite`, `G.PlayStep s₀` is finite. -/
theorem finite_playStep {G : Digraph V} (hwf : WellFounded (flip G.Adj))
    (hfin : G.IsOutLocallyFinite) (s₀ : V) : Finite (G.PlayStep s₀) := by
  have := finite_reachableFrom hwf hfin s₀
  infer_instance

/-- State at a discrete time step of the failed-move game started at `s₀`, equipped with the
discrete measurable space `⊤`. -/
structure PlayState (G : Digraph V) (s₀ : V) where
  /-- Current position in the reachable subgraph from `s₀`. -/
  pos : G.ReachableFrom s₀
  /-- Attempted target position on the transition leading into this state (`none` at time `0` or
  after absorption at a sink). -/
  attempt : Option (G.ReachableFrom s₀)
  /-- Whether the transition attempt into this state succeeded (`true` on a move along an arc,
  `false` at time `0`, on a failed attempt, or after absorption at a sink). -/
  succeeded : Bool

attribute [ext] PlayState

/-- Equivalence between `G.PlayState s₀` and `G.PlayStep s₀`. -/
def playStateEquiv (G : Digraph V) (s₀ : V) : G.PlayState s₀ ≃ G.PlayStep s₀ where
  toFun x := (x.pos, x.attempt, x.succeeded)
  invFun x := ⟨x.1, x.2.1, x.2.2⟩
  left_inv x := by cases x; rfl
  right_inv x := by rcases x with ⟨_, _, _⟩; rfl

@[simp] theorem playStateEquiv_apply (G : Digraph V) (s₀ : V) (x : G.PlayState s₀) :
    G.playStateEquiv s₀ x = (x.pos, x.attempt, x.succeeded) := rfl

@[simp] theorem playStateEquiv_symm_apply (G : Digraph V) (s₀ : V) (x : G.PlayStep s₀) :
    (G.playStateEquiv s₀).symm x = ⟨x.1, x.2.1, x.2.2⟩ := rfl

/-- Discrete measurable space on `G.PlayState s₀`. -/
instance instMeasurableSpacePlayState (G : Digraph V) (s₀ : V) :
    MeasurableSpace (G.PlayState s₀) := ⊤

/-- Discrete measurable space witness on `G.PlayState s₀`. -/
instance instDiscreteMeasurableSpacePlayState (G : Digraph V) (s₀ : V) :
    DiscreteMeasurableSpace (G.PlayState s₀) := ⟨fun _ ↦ trivial⟩

/-- Singleton measurability on `G.PlayState s₀`. -/
instance instMeasurableSingletonClassPlayState (G : Digraph V) (s₀ : V) :
    MeasurableSingletonClass (G.PlayState s₀) := inferInstance

/-- Under `WellFounded (flip G.Adj)` and `G.IsOutLocallyFinite`, `G.PlayState s₀` is finite. -/
theorem finite_playState {G : Digraph V} (hwf : WellFounded (flip G.Adj))
    (hfin : G.IsOutLocallyFinite) (s₀ : V) : Finite (G.PlayState s₀) :=
  have := finite_playStep hwf hfin s₀
  Finite.of_equiv (G.PlayStep s₀) (G.playStateEquiv s₀).symm

/-- Initial state at time `0` for the game started at `s₀`. -/
def initialPlayState (G : Digraph V) (s₀ : V) : G.PlayState s₀ :=
  ⟨⟨s₀, .refl⟩, none, false⟩

@[simp] theorem initialPlayState_pos (G : Digraph V) (s₀ : V) :
    (G.initialPlayState s₀).pos = ⟨s₀, .refl⟩ := rfl

/-- Push a `PlayState` along an edge `G.Adj s₀ t` (when `t` reaches `pos`). -/
def PlayState.liftAlong {G : Digraph V} {s₀ t : V} (hst : G.Adj s₀ t)
    (x : G.PlayState t) : G.PlayState s₀ where
  pos := ⟨x.pos.1, .head hst x.pos.2⟩
  attempt := x.attempt.map fun u ↦ ⟨u.1, .head hst u.2⟩
  succeeded := x.succeeded

@[simp] theorem PlayState.liftAlong_pos_coe {G : Digraph V} {s₀ t : V} (hst : G.Adj s₀ t)
    (x : G.PlayState t) : ((x.liftAlong hst).pos : V) = x.pos.1 := rfl

/-- Raw step `(position, attempted_option, succeeded)` independent of the initial anchor `s₀`. -/
abbrev RawStep (V : Type*) : Type _ := V × Option V × Bool

/-- Project `G.PlayState s₀` to a raw step in `V × Option V × Bool`. -/
def PlayState.toRaw {G : Digraph V} {s₀ : V} (x : G.PlayState s₀) : RawStep V :=
  (x.pos.1, x.attempt.map Subtype.val, x.succeeded)

@[simp] theorem PlayState.toRaw_pos {G : Digraph V} {s₀ : V} (x : G.PlayState s₀) :
    x.toRaw.1 = x.pos.1 := rfl

@[simp] theorem PlayState.toRaw_liftAlong {G : Digraph V} {s₀ t : V} (hst : G.Adj s₀ t)
    (x : G.PlayState t) : (x.liftAlong hst).toRaw = x.toRaw := by
  cases x
  simp [PlayState.toRaw, PlayState.liftAlong, Option.map_map]

/-- A **history-dependent randomized strategy** in an impartial game digraph `G`: given any prior
chronological history `List (RawStep V)` and any non-sink current position `s : V` (`¬ G.IsSink s`),
it returns a probability mass function `PMF {t : V // G.Adj s t}` over legal options of `s`. -/
structure FailedMoveStrategy (G : Digraph V) where
  /-- Probability mass function over legal options of `s` given prior observed history. -/
  chooseOption : List (RawStep V) → (s : V) → ¬ G.IsSink s → PMF {t : V // G.Adj s t}

attribute [ext] FailedMoveStrategy

/-- A **deterministic stationary strategy** constructed from a choice of legal option at every
non-sink position `s`. -/
def FailedMoveStrategy.stationary {G : Digraph V}
    (choice : (s : V) → ¬ G.IsSink s → {t : V // G.Adj s t}) : G.FailedMoveStrategy where
  chooseOption _ s hs := PMF.pure (choice s hs)

@[simp] theorem FailedMoveStrategy.stationary_chooseOption {G : Digraph V}
    (choice : (s : V) → ¬ G.IsSink s → {t : V // G.Adj s t})
    (hist : List (RawStep V)) (s : V) (hs : ¬ G.IsSink s) :
    (FailedMoveStrategy.stationary choice).chooseOption hist s hs = PMF.pure (choice s hs) := rfl

/-- Prepend a fixed prefix `pref` to the history observed by a `FailedMoveStrategy`, representing
the continuation strategy in a subgame after `pref` has occurred. -/
def FailedMoveStrategy.prependHistory {G : Digraph V} (π : G.FailedMoveStrategy)
    (pref : List (RawStep V)) : G.FailedMoveStrategy where
  chooseOption hist s hs := π.chooseOption (pref ++ hist) s hs

@[simp] theorem FailedMoveStrategy.prependHistory_chooseOption {G : Digraph V}
    (π : G.FailedMoveStrategy) (pref hist : List (RawStep V)) (s : V) (hs : ¬ G.IsSink s) :
    (π.prependHistory pref).chooseOption hist s hs = π.chooseOption (pref ++ hist) s hs := rfl

@[simp] theorem FailedMoveStrategy.prependHistory_stationary {G : Digraph V}
    (choice : (s : V) → ¬ G.IsSink s → {t : V // G.Adj s t}) (pref : List (RawStep V)) :
    (FailedMoveStrategy.stationary choice).prependHistory pref =
      FailedMoveStrategy.stationary choice := rfl

/-- Observed transitions `[(x 1).toRaw, ..., (x n).toRaw]` up to step `n`, extracted as a
`List (RawStep V)` of length `n`. Each entry `(k + 1)` records the attempted move at turn `k`,
whether it succeeded, and the resulting position at time `k + 1`. -/
def priorTransitionsList {G : Digraph V} {s₀ : V} {n : ℕ}
    (x : ∀ _ : Finset.Iic n, G.PlayState s₀) : List (RawStep V) :=
  List.ofFn fun k : Fin n ↦
    (x ⟨k.1 + 1, Finset.mem_Iic.mpr (Nat.succ_le_of_lt k.2)⟩).toRaw

@[simp] theorem priorTransitionsList_zero {G : Digraph V} {s₀ : V}
    (x : ∀ _ : Finset.Iic 0, G.PlayState s₀) : priorTransitionsList x = [] := by
  simp [priorTransitionsList]

/-- Clamp a real parameter `p : ℝ` into `unitInterval` via `Set.projIcc 0 1 zero_le_one p`. -/
def toUnitInterval (p : ℝ) : unitInterval :=
  Set.projIcc 0 1 zero_le_one p

@[simp] theorem coe_toUnitInterval {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (toUnitInterval p : ℝ) = p := by
  rw [toUnitInterval, Set.coe_projIcc, min_eq_right hp1, max_eq_right hp0]

/-- Bernoulli PMF on `Bool` assigning probability `p` to `true` and `1 - p` to `false`. -/
def bernoulliBoolPMF (p : unitInterval) : PMF Bool :=
  PMF.ofFintype
    (fun b : Bool ↦ if b then ENNReal.ofReal (p : ℝ) else ENNReal.ofReal (1 - (p : ℝ)))
    (by
      rw [Fintype.sum_bool, ite_eq_left rfl, ite_eq_right Bool.false_ne_true,
        ← ENNReal.ofReal_add p.2.1 (sub_nonneg.mpr p.2.2), add_sub_cancel,
        ENNReal.ofReal_one])

@[simp] theorem bernoulliBoolPMF_true (p : unitInterval) :
    bernoulliBoolPMF p true = ENNReal.ofReal (p : ℝ) := rfl

@[simp] theorem bernoulliBoolPMF_false (p : unitInterval) :
    bernoulliBoolPMF p false = ENNReal.ofReal (1 - (p : ℝ)) := rfl

/-- One-step PMF on `G.PlayState s₀` at step `n` (`n % 2 = 0` for Player 1, `n % 2 = 1` for
Player 2) with real parameter `p` clamped to `[0, 1]`. -/
def failedMoveStepPMF (G : Digraph V) (p : ℝ) (π₁ π₂ : G.FailedMoveStrategy)
    (s₀ : V) (n : ℕ) (x : ∀ _ : Finset.Iic n, G.PlayState s₀) : PMF (G.PlayState s₀) := by
  classical
  let cur : G.ReachableFrom s₀ := (x ⟨n, Finset.mem_Iic.mpr le_rfl⟩).pos
  exact if hs : G.IsSink cur.1 then
    PMF.pure ⟨cur, none, false⟩
  else
    let strat := if n % 2 = 0 then π₁ else π₂
    (strat.chooseOption (priorTransitionsList x) cur.1 hs).bind fun t ↦
      let tReach : G.ReachableFrom s₀ := ⟨t.1, cur.2.tail t.2⟩
      (bernoulliBoolPMF (toUnitInterval p)).map fun b ↦
        if b then ⟨tReach, some tReach, true⟩ else ⟨cur, some tReach, false⟩

/-- At step `0` from a sink `s₀`, `failedMoveStepPMF` stays deterministically at
`G.initialPlayState s₀`. -/
theorem failedMoveStepPMF_zero_of_isSink (G : Digraph V) (p : ℝ) (π₁ π₂ : G.FailedMoveStrategy)
    {s₀ : V} (hs : G.IsSink s₀) :
    G.failedMoveStepPMF p π₁ π₂ s₀ 0 (fun _ ↦ G.initialPlayState s₀) =
      PMF.pure (G.initialPlayState s₀) := by
  simp only [failedMoveStepPMF, initialPlayState, hs, ↓reduceDIte]

/-- At step `0` from a non-sink `s₀`, `failedMoveStepPMF` samples an option `t` from
`π₁.chooseOption [] s₀ hs` and moves to `t` with probability `p` or stays at `s₀` with
probability `1 - p`. -/
theorem failedMoveStepPMF_zero_of_not_isSink (G : Digraph V) (p : ℝ) (π₁ π₂ : G.FailedMoveStrategy)
    {s₀ : V} (hs : ¬ G.IsSink s₀) :
    G.failedMoveStepPMF p π₁ π₂ s₀ 0 (fun _ ↦ G.initialPlayState s₀) =
      (π₁.chooseOption [] s₀ hs).bind fun t ↦
        let tReach : G.ReachableFrom s₀ := ⟨t.1, .single t.2⟩
        (bernoulliBoolPMF (toUnitInterval p)).map fun b ↦
          if b then ⟨tReach, some tReach, true⟩ else ⟨⟨s₀, .refl⟩, some tReach, false⟩ := by
  simp only [failedMoveStepPMF, initialPlayState, hs, ↓reduceDIte, Nat.zero_mod, ↓reduceIte,
    priorTransitionsList_zero]

/-- One-step Markov kernel on finite trajectory prefixes `∀ i : Finset.Iic n, G.PlayState s₀`. -/
def failedMoveStepKernel (G : Digraph V) (hwf : WellFounded (flip G.Adj))
    (hfin : G.IsOutLocallyFinite) (p : ℝ) (π₁ π₂ : G.FailedMoveStrategy)
    (s₀ : V) (n : ℕ) : Kernel (∀ _ : Finset.Iic n, G.PlayState s₀) (G.PlayState s₀) where
  toFun x := (G.failedMoveStepPMF p π₁ π₂ s₀ n x).toMeasure
  measurable' := by
    have : Finite (G.PlayState s₀) := finite_playState hwf hfin s₀
    have : Finite (∀ _ : Finset.Iic n, G.PlayState s₀) := Pi.finite
    exact measurable_of_countable _

/-- `failedMoveStepKernel` is a Markov kernel at every step `n`. -/
instance instIsMarkovKernelFailedMoveStepKernel (G : Digraph V) (hwf : WellFounded (flip G.Adj))
    (hfin : G.IsOutLocallyFinite) (p : ℝ) (π₁ π₂ : G.FailedMoveStrategy)
    (s₀ : V) (n : ℕ) : IsMarkovKernel (G.failedMoveStepKernel hwf hfin p π₁ π₂ s₀ n) :=
  ⟨fun x ↦ by
    change IsProbabilityMeasure (G.failedMoveStepPMF p π₁ π₂ s₀ n x).toMeasure
    infer_instance⟩

@[simp] theorem failedMoveStepKernel_apply (G : Digraph V) (hwf : WellFounded (flip G.Adj))
    (hfin : G.IsOutLocallyFinite) (p : ℝ) (π₁ π₂ : G.FailedMoveStrategy)
    (s₀ : V) (n : ℕ) (x : ∀ _ : Finset.Iic n, G.PlayState s₀) :
    G.failedMoveStepKernel hwf hfin p π₁ π₂ s₀ n x =
      (G.failedMoveStepPMF p π₁ π₂ s₀ n x).toMeasure := rfl

/-- The canonical probability measure on infinite play trajectories `ℕ → G.PlayState s₀` started
at `s₀` under Bernoulli parameter `p : ℝ` (clamped to `[0, 1]`) and history-dependent randomized
strategy pair `(π₁, π₂)`, constructed as the Ionescu–Tulcea projective limit `Kernel.trajMeasure`.
-/
def playMeasure (G : Digraph V) (hwf : WellFounded (flip G.Adj)) (hfin : G.IsOutLocallyFinite)
    (p : ℝ) (π₁ π₂ : G.FailedMoveStrategy) (s₀ : V) : Measure (ℕ → G.PlayState s₀) :=
  Kernel.trajMeasure (Measure.dirac (G.initialPlayState s₀))
    (G.failedMoveStepKernel hwf hfin p π₁ π₂ s₀)

/-- Definitional unfolding of `Digraph.playMeasure`. -/
lemma playMeasure_def (G : Digraph V) (hwf : WellFounded (flip G.Adj))
    (hfin : G.IsOutLocallyFinite) (p : ℝ) (π₁ π₂ : G.FailedMoveStrategy) (s₀ : V) :
    G.playMeasure hwf hfin p π₁ π₂ s₀ =
      Kernel.trajMeasure (Measure.dirac (G.initialPlayState s₀))
        (G.failedMoveStepKernel hwf hfin p π₁ π₂ s₀) := rfl

/-- `Digraph.playMeasure` is a probability measure. -/
instance instIsProbabilityMeasurePlayMeasure (G : Digraph V) (hwf : WellFounded (flip G.Adj))
    (hfin : G.IsOutLocallyFinite) (p : ℝ) (π₁ π₂ : G.FailedMoveStrategy) (s₀ : V) :
    IsProbabilityMeasure (G.playMeasure hwf hfin p π₁ π₂ s₀) := by
  rw [playMeasure_def]
  infer_instance

/-- Express `playMeasure` directly as `Kernel.traj ... 0` applied to the initial prefix
`fun _ : Finset.Iic 0 ↦ G.initialPlayState s₀`. -/
theorem playMeasure_eq_traj_zero (G : Digraph V) (hwf : WellFounded (flip G.Adj))
    (hfin : G.IsOutLocallyFinite) (p : ℝ) (π₁ π₂ : G.FailedMoveStrategy) (s₀ : V) :
    G.playMeasure hwf hfin p π₁ π₂ s₀ =
      Kernel.traj (G.failedMoveStepKernel hwf hfin p π₁ π₂ s₀) 0
        (fun _ : Finset.Iic 0 ↦ G.initialPlayState s₀) := by
  rw [playMeasure_def, Kernel.trajMeasure,
    Measure.map_dirac' (MeasurableEquiv.piUnique _).symm.measurable,
    Measure.dirac_bind (Kernel.measurable _)]
  rfl

/-- Coordinate `0` of any trajectory is almost surely `G.initialPlayState s₀`. -/
theorem playMeasure_eval_zero_eq (G : Digraph V) (hwf : WellFounded (flip G.Adj))
    (hfin : G.IsOutLocallyFinite) (p : ℝ) (π₁ π₂ : G.FailedMoveStrategy) (s₀ : V) :
    (G.playMeasure hwf hfin p π₁ π₂ s₀) {ω | ω 0 = G.initialPlayState s₀} = 1 := by
  let x₀ : ∀ _ : Finset.Iic 0, G.PlayState s₀ := fun _ ↦ G.initialPlayState s₀
  have heq : {ω : ℕ → G.PlayState s₀ | ω 0 = G.initialPlayState s₀} =
      frestrictLe (π := fun _ : ℕ ↦ G.PlayState s₀) 0 ⁻¹' ({x₀} : Set _) := by
    ext ω
    simp only [x₀, mem_ofPred_eq, mem_preimage, mem_singleton_iff, funext_iff, Subtype.forall,
      Finset.mem_Iic, Nat.le_zero, frestrictLe_apply]
    exact ⟨fun h i hi ↦ hi ▸ h, fun h ↦ h 0 rfl⟩
  have hmeas : MeasurableSet ({x₀} : Set (∀ _ : Finset.Iic 0, G.PlayState s₀)) :=
    have : Finite (G.PlayState s₀) := finite_playState hwf hfin s₀
    have : Finite (∀ _ : Finset.Iic 0, G.PlayState s₀) := Pi.finite
    Set.Countable.measurableSet (Set.countable_singleton _)
  rw [heq, playMeasure_eq_traj_zero,
    ← Measure.map_apply (measurable_frestrictLe 0) hmeas,
    Kernel.traj_map_frestrictLe_apply, Kernel.partialTraj_self, Kernel.id_apply,
    Measure.dirac_apply' _ hmeas, Set.indicator_of_mem (Set.mem_singleton _), Pi.one_apply]

/-- First hitting time (`ℕ∞`) of a sink (terminal position) along a trajectory `ω`. -/
def terminationTime (G : Digraph V) {s₀ : V} (ω : ℕ → G.PlayState s₀) : ℕ∞ :=
  sInf {n : ℕ∞ | ∃ m : ℕ, n = (m : ℕ∞) ∧ G.IsSink (ω m).pos.1}

/-- Definitional unfolding of `Digraph.terminationTime`. -/
lemma terminationTime_def (G : Digraph V) {s₀ : V} (ω : ℕ → G.PlayState s₀) :
    G.terminationTime ω = sInf {n : ℕ∞ | ∃ m : ℕ, n = (m : ℕ∞) ∧ G.IsSink (ω m).pos.1} := rfl

/-- Event that play eventually reaches a sink (`terminationTime ω < ⊤`). -/
def terminatesEvent (G : Digraph V) (s₀ : V) : Set (ℕ → G.PlayState s₀) :=
  {ω | ∃ m : ℕ, G.IsSink (ω m).pos.1}

/-- Definitional unfolding of `Digraph.terminatesEvent`. -/
lemma terminatesEvent_def (G : Digraph V) (s₀ : V) :
    G.terminatesEvent s₀ = {ω | ∃ m : ℕ, G.IsSink (ω m).pos.1} := rfl

@[simp, grind =] theorem mem_terminatesEvent_iff {G : Digraph V} {s₀ : V}
    {ω : ℕ → G.PlayState s₀} :
    ω ∈ G.terminatesEvent s₀ ↔ ∃ m : ℕ, G.IsSink (ω m).pos.1 := .rfl

/-- Play terminates along `ω` if and only if its sink hitting time `G.terminationTime ω` is finite.
-/
theorem mem_terminatesEvent_iff_terminationTime_ne_top {G : Digraph V} {s₀ : V}
    {ω : ℕ → G.PlayState s₀} :
    ω ∈ G.terminatesEvent s₀ ↔ G.terminationTime ω ≠ ⊤ := by
  rw [mem_terminatesEvent_iff, terminationTime_def, ne_eq, sInf_eq_top]
  simp only [mem_ofPred_eq, not_forall, exists_prop]
  constructor
  · rintro ⟨m, hm⟩
    exact ⟨(m : ℕ∞), ⟨m, rfl, hm⟩, ENat.natCast_ne_top m⟩
  · rintro ⟨_, ⟨m, rfl, hm⟩, -⟩
    exact ⟨m, hm⟩

/-- Event that Player 1 (the player initially to move at step `0`) wins: play reaches a sink for
the first time at an odd step `m` (so Player 2 is to move at the sink and loses). -/
def player1WinsEvent (G : Digraph V) (s₀ : V) : Set (ℕ → G.PlayState s₀) :=
  {ω | ∃ m : ℕ, Odd m ∧ G.terminationTime ω = (m : ℕ∞)}

/-- Definitional unfolding of `Digraph.player1WinsEvent`. -/
lemma player1WinsEvent_def (G : Digraph V) (s₀ : V) :
    G.player1WinsEvent s₀ = {ω | ∃ m : ℕ, Odd m ∧ G.terminationTime ω = (m : ℕ∞)} := rfl

@[simp, grind =] theorem mem_player1WinsEvent_iff {G : Digraph V} {s₀ : V}
    {ω : ℕ → G.PlayState s₀} :
    ω ∈ G.player1WinsEvent s₀ ↔ ∃ m : ℕ, Odd m ∧ G.terminationTime ω = (m : ℕ∞) := .rfl

/-- Event that Player 2 wins: play reaches a sink for the first time at an even step `m`
(including `m = 0` when `s₀` is already a sink). -/
def player2WinsEvent (G : Digraph V) (s₀ : V) : Set (ℕ → G.PlayState s₀) :=
  {ω | ∃ m : ℕ, Even m ∧ G.terminationTime ω = (m : ℕ∞)}

/-- Definitional unfolding of `Digraph.player2WinsEvent`. -/
lemma player2WinsEvent_def (G : Digraph V) (s₀ : V) :
    G.player2WinsEvent s₀ = {ω | ∃ m : ℕ, Even m ∧ G.terminationTime ω = (m : ℕ∞)} := rfl

@[simp, grind =] theorem mem_player2WinsEvent_iff {G : Digraph V} {s₀ : V}
    {ω : ℕ → G.PlayState s₀} :
    ω ∈ G.player2WinsEvent s₀ ↔ ∃ m : ℕ, Even m ∧ G.terminationTime ω = (m : ℕ∞) := .rfl

/-- `player1WinsEvent` and `player2WinsEvent` are disjoint. -/
theorem disjoint_player1WinsEvent_player2WinsEvent (G : Digraph V) (s₀ : V) :
    Disjoint (G.player1WinsEvent s₀) (G.player2WinsEvent s₀) := by
  refine Set.disjoint_left.mpr ?_
  rintro ω ⟨m₁, hodd, hm₁⟩ ⟨m₂, hev, hm₂⟩
  have heq : m₁ = m₂ := ENat.natCast_inj.mp (hm₁.symm.trans hm₂)
  subst heq
  exact Nat.not_even_iff_odd.mpr hodd hev

/-- The union of `player1WinsEvent` and `player2WinsEvent` equals `terminatesEvent`. -/
theorem player1WinsEvent_union_player2WinsEvent (G : Digraph V) (s₀ : V) :
    G.player1WinsEvent s₀ ∪ G.player2WinsEvent s₀ = G.terminatesEvent s₀ := by
  ext ω
  simp only [mem_union, mem_player1WinsEvent_iff, mem_player2WinsEvent_iff,
    mem_terminatesEvent_iff_terminationTime_ne_top]
  constructor
  · rintro (⟨m, -, hm⟩ | ⟨m, -, hm⟩) <;> rw [hm] <;> exact ENat.natCast_ne_top m
  · intro hne
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hne
    rcases Nat.even_or_odd m with hev | hodd
    · exact .inr ⟨m, hev, hm.symm⟩
    · exact .inl ⟨m, hodd, hm.symm⟩

/-- For every `k : ℕ`, the level set `{ω | G.terminationTime ω = k}` is measurable. -/
theorem measurableSet_terminationTime_eq_nat (G : Digraph V) {s₀ : V} (k : ℕ) :
    MeasurableSet {ω : ℕ → G.PlayState s₀ | G.terminationTime ω = (k : ℕ∞)} := by
  have hterm : ∀ m : ℕ, MeasurableSet {ω : ℕ → G.PlayState s₀ | G.IsSink (ω m).pos.1} :=
    fun m ↦ @measurable_pi_apply ℕ (fun _ ↦ G.PlayState s₀) _ m
      {x : G.PlayState s₀ | G.IsSink x.pos.1} trivial
  have hle : ∀ j : ℕ, MeasurableSet {ω : ℕ → G.PlayState s₀ | G.terminationTime ω ≤ (j : ℕ∞)} := by
    intro j
    have heq : {ω : ℕ → G.PlayState s₀ | G.terminationTime ω ≤ (j : ℕ∞)} =
        ⋃ m ∈ Finset.Iic j, {ω | G.IsSink (ω m).pos.1} := by
      ext ω
      simp only [mem_ofPred_eq, mem_iUnion, Finset.mem_Iic]
      constructor
      · intro hle'
        have hne : G.terminationTime ω ≠ ⊤ :=
          ne_of_lt (lt_of_le_of_lt hle' (ENat.natCast_lt_top j))
        obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hne
        have hm_mem : (m : ℕ∞) ∈ {n : ℕ∞ | ∃ i : ℕ, n = (i : ℕ∞) ∧ G.IsSink (ω i).pos.1} := by
          rw [hm]
          exact csInf_mem (nonempty_iff_ne_empty.mpr fun hemp ↦
            hne (by rw [terminationTime_def, hemp, sInf_empty]))
        obtain ⟨i, hi_eq, hi_sink⟩ := hm_mem
        have hmi : m = i := ENat.natCast_inj.mp hi_eq
        subst hmi
        exact ⟨m, ENat.natCast_le_natCast.mp (hm ▸ hle'), hi_sink⟩
      · rintro ⟨m, hmj, hmsink⟩
        exact le_trans (csInf_le (OrderBot.bddBelow _) ⟨m, rfl, hmsink⟩)
          (ENat.natCast_le_natCast.mpr hmj)
    rw [heq]
    exact Finset.measurableSet_biUnion _ fun m _ ↦ hterm m
  cases k with
  | zero =>
    have heq : {ω : ℕ → G.PlayState s₀ | G.terminationTime ω = ((0 : ℕ) : ℕ∞)} =
        {ω | G.terminationTime ω ≤ ((0 : ℕ) : ℕ∞)} := by
      ext ω; simp
    rw [heq]
    exact hle 0
  | succ j =>
    have heq : {ω : ℕ → G.PlayState s₀ | G.terminationTime ω = ((j + 1 : ℕ) : ℕ∞)} =
        {ω | G.terminationTime ω ≤ ((j + 1 : ℕ) : ℕ∞)} \
          {ω | G.terminationTime ω ≤ (j : ℕ∞)} := by
      ext ω
      simp only [mem_ofPred_eq, Set.mem_sdiff]
      constructor
      · intro h
        rw [h]
        exact ⟨le_rfl, not_le.mpr (ENat.natCast_lt_natCast.mpr (Nat.lt_succ_self j))⟩
      · rintro ⟨h1, h2⟩
        have hne : G.terminationTime ω ≠ ⊤ :=
          ne_of_lt (lt_of_le_of_lt h1 (ENat.natCast_lt_top (j + 1)))
        obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hne
        rw [← hm] at h1 h2 ⊢
        have hm1 : m ≤ j + 1 := ENat.natCast_le_natCast.mp h1
        have hm2 : ¬ m ≤ j := fun h ↦ h2 (ENat.natCast_le_natCast.mpr h)
        exact congrArg Nat.cast (by omega)
    rw [heq]
    exact (hle (j + 1)).diff (hle j)

/-- The sink hitting time `G.terminationTime` is measurable on infinite play trajectories. -/
theorem measurable_terminationTime (G : Digraph V) {s₀ : V} :
    Measurable (G.terminationTime (s₀ := s₀)) := by
  classical
  intro S _
  have heq : G.terminationTime (s₀ := s₀) ⁻¹' S =
      (⋃ (k : ℕ) (_ : (k : ℕ∞) ∈ S),
        {ω : ℕ → G.PlayState s₀ | G.terminationTime ω = (k : ℕ∞)}) ∪
        if (⊤ : ℕ∞) ∈ S then {ω : ℕ → G.PlayState s₀ | G.terminationTime ω = ⊤} else ∅ := by
    ext ω
    simp only [mem_preimage, mem_union, mem_iUnion, mem_ofPred_eq]
    cases h : G.terminationTime ω with
    | top =>
      by_cases htop : (⊤ : ℕ∞) ∈ S
      · simp [htop, h]
      · simp [htop]
    | coe k =>
      by_cases hk : (k : ℕ∞) ∈ S
      · refine ⟨fun _ ↦ .inl ⟨k, hk, rfl⟩, fun _ ↦ hk⟩
      · refine ⟨fun hS ↦ (hk hS).elim, ?_⟩
        rintro (⟨j, hj, hkj⟩ | htop)
        · exact (hk (ENat.natCast_inj.mp hkj ▸ hj)).elim
        · split_ifs at htop with ht
          · exact absurd (h.symm.trans htop) (ENat.natCast_ne_top k)
          · exact htop.elim
  rw [heq]
  refine (MeasurableSet.iUnion fun k ↦ MeasurableSet.iUnion fun _ ↦
    G.measurableSet_terminationTime_eq_nat k).union ?_
  split_ifs
  · have htop_eq : {ω : ℕ → G.PlayState s₀ | G.terminationTime ω = ⊤} =
        (⋃ k : ℕ, {ω : ℕ → G.PlayState s₀ | G.terminationTime ω = (k : ℕ∞)})ᶜ := by
      ext ω
      simp only [mem_ofPred_eq, mem_compl_iff, mem_iUnion, not_exists]
      exact ⟨fun h k hk ↦ ENat.natCast_ne_top k (hk.symm.trans h),
        fun h ↦ by
          by_contra hne
          obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hne
          exact h k hk.symm⟩
    rw [htop_eq]
    exact (MeasurableSet.iUnion fun k ↦ G.measurableSet_terminationTime_eq_nat k).compl
  · exact MeasurableSet.empty

/-- `G.terminatesEvent s₀` is measurable. -/
@[measurability] theorem measurableSet_terminatesEvent (G : Digraph V) (s₀ : V) :
    MeasurableSet (G.terminatesEvent s₀) := by
  have heq : G.terminatesEvent s₀ = ⋃ m : ℕ, {ω | G.IsSink (ω m).pos.1} := by
    ext ω; simp [terminatesEvent]
  rw [heq]
  exact MeasurableSet.iUnion fun m ↦
    @measurable_pi_apply ℕ (fun _ ↦ G.PlayState s₀) _ m
      {x : G.PlayState s₀ | G.IsSink x.pos.1} trivial

/-- `G.player1WinsEvent s₀` is measurable. -/
@[measurability] theorem measurableSet_player1WinsEvent (G : Digraph V) (s₀ : V) :
    MeasurableSet (G.player1WinsEvent s₀) := by
  have heq : G.player1WinsEvent s₀ =
      ⋃ (m : ℕ) (_ : Odd m), G.terminationTime ⁻¹' {(m : ℕ∞)} := by
    ext ω; simp [player1WinsEvent]
  rw [heq]
  exact MeasurableSet.iUnion fun m ↦ MeasurableSet.iUnion fun _ ↦
    G.measurable_terminationTime (measurableSet_singleton _)

/-- `G.player2WinsEvent s₀` is measurable. -/
@[measurability] theorem measurableSet_player2WinsEvent (G : Digraph V) (s₀ : V) :
    MeasurableSet (G.player2WinsEvent s₀) := by
  have heq : G.player2WinsEvent s₀ =
      ⋃ (m : ℕ) (_ : Even m), G.terminationTime ⁻¹' {(m : ℕ∞)} := by
    ext ω; simp [player2WinsEvent]
  rw [heq]
  exact MeasurableSet.iUnion fun m ↦ MeasurableSet.iUnion fun _ ↦
    G.measurable_terminationTime (measurableSet_singleton _)

/-- Lift a single play state `x : G.PlayState s` to `G.PlayState s₀` along a reachability witness
`hs : ReflTransGen G.Adj s₀ s`. -/
def PlayState.liftReachable {G : Digraph V} {s₀ s : V} (hs : ReflTransGen G.Adj s₀ s)
    (x : G.PlayState s) : G.PlayState s₀ where
  pos := ⟨x.pos.1, hs.trans x.pos.2⟩
  attempt := x.attempt.map fun u ↦ ⟨u.1, hs.trans u.2⟩
  succeeded := x.succeeded

@[simp] theorem PlayState.toRaw_liftReachable {G : Digraph V} {s₀ s : V}
    (hs : ReflTransGen G.Adj s₀ s) (x : G.PlayState s) :
    (x.liftReachable hs).toRaw = x.toRaw := by
  cases x
  simp [PlayState.toRaw, PlayState.liftReachable, Option.map_map]

@[simp] theorem PlayState.liftReachable_pos_coe {G : Digraph V} {s₀ s : V}
    (hs : ReflTransGen G.Adj s₀ s) (x : G.PlayState s) :
    ((x.liftReachable hs).pos : V) = x.pos.1 := rfl

/-- Prepend `G.initialPlayState s₀` at time `0` and `y : G.PlayState s₀` at time `1` to a subgame
trajectory `ω : ℕ → G.PlayState y.pos.1`, lifting `ω (k + 1)` to `G.PlayState s₀` at time `k + 2`.
-/
def prependStep (G : Digraph V) {s₀ : V} (y : G.PlayState s₀)
    (ω : ℕ → G.PlayState y.pos.1) : ℕ → G.PlayState s₀
  | 0 => G.initialPlayState s₀
  | 1 => y
  | k + 2 => (ω (k + 1)).liftReachable y.pos.2

@[simp] theorem prependStep_zero (G : Digraph V) {s₀ : V} (y : G.PlayState s₀)
    (ω : ℕ → G.PlayState y.pos.1) : G.prependStep y ω 0 = G.initialPlayState s₀ := rfl

@[simp] theorem prependStep_one (G : Digraph V) {s₀ : V} (y : G.PlayState s₀)
    (ω : ℕ → G.PlayState y.pos.1) : G.prependStep y ω 1 = y := rfl

@[simp] theorem prependStep_add_two (G : Digraph V) {s₀ : V} (y : G.PlayState s₀)
    (ω : ℕ → G.PlayState y.pos.1) (k : ℕ) :
    G.prependStep y ω (k + 2) = (ω (k + 1)).liftReachable y.pos.2 := rfl

/-- Measurability of prepending the initial state and a first-step state to a subgame trajectory. -/
@[fun_prop] theorem measurable_prependStep (G : Digraph V) (hwf : WellFounded (flip G.Adj))
    (hfin : G.IsOutLocallyFinite) {s₀ : V} (y : G.PlayState s₀) :
    Measurable (G.prependStep y) := by
  have : Finite (G.PlayState y.pos.1) := finite_playState hwf hfin y.pos.1
  refine Measurable.of_eval fun n ↦ ?_
  match n with
  | 0 => exact measurable_const
  | 1 => exact measurable_const
  | k + 2 =>
    exact (measurable_of_countable (fun x : G.PlayState y.pos.1 ↦ x.liftReachable y.pos.2)).comp
      (measurable_pi_apply (k + 1))

/-- Finite-prefix version of `prependStep`: given `y : G.PlayState s₀` and a subgame prefix
`z : ∀ i : Finset.Iic b, G.PlayState y.pos.1`, produces a prefix of length `b + 1` in `s₀`. -/
private def prependPrefix (G : Digraph V) {s₀ : V} (y : G.PlayState s₀) (b : ℕ)
    (z : ∀ _ : Finset.Iic b, G.PlayState y.pos.1) : ∀ _ : Finset.Iic (b + 1), G.PlayState s₀ :=
  fun i ↦ match i with
  | ⟨0, _⟩ => G.initialPlayState s₀
  | ⟨1, _⟩ => y
  | ⟨k + 2, hi⟩ =>
    (z ⟨k + 1, Finset.mem_Iic.mpr (Nat.le_of_succ_le_succ (Finset.mem_Iic.mp hi))⟩).liftReachable
      y.pos.2

private lemma frestrictLe_prependStep (G : Digraph V) {s₀ : V} (y : G.PlayState s₀) (b : ℕ)
    (ω : ℕ → G.PlayState y.pos.1) :
    frestrictLe (π := fun _ : ℕ ↦ G.PlayState s₀) (b + 1) (G.prependStep y ω) =
      G.prependPrefix y b (frestrictLe (π := fun _ : ℕ ↦ G.PlayState y.pos.1) b ω) := by
  funext ⟨i, hi⟩
  match i with
  | 0 => rfl
  | 1 => rfl
  | k + 2 => rfl

private lemma priorTransitionsList_prependPrefix (G : Digraph V) {s₀ : V} (y : G.PlayState s₀)
    (b : ℕ) (z : ∀ _ : Finset.Iic b, G.PlayState y.pos.1) :
    priorTransitionsList (G.prependPrefix y b z) = y.toRaw :: priorTransitionsList z := by
  apply List.ext_getElem
  · simp [priorTransitionsList]
  · intro i h1 h2
    simp only [priorTransitionsList, List.getElem_ofFn] at h1 h2 ⊢
    cases i with
    | zero => rfl
    | succ k =>
      simp only [List.getElem_cons_succ, List.getElem_ofFn]
      exact PlayState.toRaw_liftReachable y.pos.2 _

private lemma failedMoveStepPMF_prependPrefix (G : Digraph V) (p : ℝ)
    (π₁ π₂ : G.FailedMoveStrategy) {s₀ : V} (y : G.PlayState s₀) (b : ℕ)
    (z : ∀ _ : Finset.Iic b, G.PlayState y.pos.1)
    (hz0 : (z ⟨0, Finset.mem_Iic.mpr (Nat.zero_le b)⟩).pos.1 = y.pos.1) :
    G.failedMoveStepPMF p π₁ π₂ s₀ (b + 1) (G.prependPrefix y b z) =
      (G.failedMoveStepPMF p (π₂.prependHistory [y.toRaw]) (π₁.prependHistory [y.toRaw])
        y.pos.1 b z).map (PlayState.liftReachable y.pos.2) := by
  classical
  let curL : G.ReachableFrom s₀ := (G.prependPrefix y b z ⟨b + 1, Finset.mem_Iic.mpr le_rfl⟩).pos
  let curR : G.ReachableFrom y.pos.1 := (z ⟨b, Finset.mem_Iic.mpr le_rfl⟩).pos
  have hcur : curL = ⟨curR.1, y.pos.2.trans curR.2⟩ := by
    cases b with
    | zero =>
      ext
      simpa [curL, curR, prependPrefix] using hz0.symm
    | succ k => rfl
  have hcur_val : curL.1 = curR.1 := congrArg Subtype.val hcur
  change (if hs' : G.IsSink curL.1 then PMF.pure ⟨curL, none, false⟩
    else
      ((if (b + 1) % 2 = 0 then π₁ else π₂).chooseOption
          (priorTransitionsList (G.prependPrefix y b z)) curL.1 hs').bind fun t ↦
        let tReach : G.ReachableFrom s₀ := ⟨t.1, curL.2.tail t.2⟩
        (bernoulliBoolPMF (toUnitInterval p)).map fun flag ↦
          if flag then ⟨tReach, some tReach, true⟩ else ⟨curL, some tReach, false⟩) =
    (if hs : G.IsSink curR.1 then PMF.pure ⟨curR, none, false⟩
    else
      ((if b % 2 = 0 then π₂.prependHistory [y.toRaw] else π₁.prependHistory [y.toRaw]).chooseOption
          (priorTransitionsList z) curR.1 hs).bind fun t ↦
        let tReach : G.ReachableFrom y.pos.1 := ⟨t.1, curR.2.tail t.2⟩
        (bernoulliBoolPMF (toUnitInterval p)).map fun flag ↦
          if flag then ⟨tReach, some tReach, true⟩ else ⟨curR, some tReach, false⟩).map
      (PlayState.liftReachable y.pos.2)
  have hgen : ∀ (uL : G.ReachableFrom s₀) (uR : G.ReachableFrom y.pos.1),
      uL.1 = uR.1 →
      (if hs' : G.IsSink uL.1 then PMF.pure ⟨uL, none, false⟩
      else
        ((if (b + 1) % 2 = 0 then π₁ else π₂).chooseOption
            (priorTransitionsList (G.prependPrefix y b z)) uL.1 hs').bind fun t ↦
          let tReach : G.ReachableFrom s₀ := ⟨t.1, uL.2.tail t.2⟩
          (bernoulliBoolPMF (toUnitInterval p)).map fun flag ↦
            if flag then ⟨tReach, some tReach, true⟩ else ⟨uL, some tReach, false⟩) =
      (if hs : G.IsSink uR.1 then PMF.pure ⟨uR, none, false⟩
      else
        ((if b % 2 = 0 then π₂.prependHistory [y.toRaw]
            else π₁.prependHistory [y.toRaw]).chooseOption
            (priorTransitionsList z) uR.1 hs).bind fun t ↦
          let tReach : G.ReachableFrom y.pos.1 := ⟨t.1, uR.2.tail t.2⟩
          (bernoulliBoolPMF (toUnitInterval p)).map fun flag ↦
            if flag then ⟨tReach, some tReach, true⟩ else ⟨uR, some tReach, false⟩).map
        (PlayState.liftReachable y.pos.2) := by
    rintro ⟨vL, hvL⟩ ⟨vR, hvR⟩ hveq
    dsimp only at hveq
    subst hveq
    by_cases hs : G.IsSink vL
    · rw [dite_eq_left hs, dite_eq_left hs, PMF.pure_map]
      rfl
    · rw [dite_eq_right hs, dite_eq_right hs, PMF.map_bind]
      have hstrat :
          (if (b + 1) % 2 = 0 then π₁ else π₂).chooseOption
            (priorTransitionsList (G.prependPrefix y b z)) vL hs =
          (if b % 2 = 0 then π₂.prependHistory [y.toRaw]
            else π₁.prependHistory [y.toRaw]).chooseOption
            (priorTransitionsList z) vL hs := by
        rw [priorTransitionsList_prependPrefix]
        by_cases hb : b % 2 = 0
        · have hb1 : (b + 1) % 2 ≠ 0 := by omega
          simp [hb, hb1]
        · have hb1 : (b + 1) % 2 = 0 := by omega
          simp [hb, hb1]
      rw [hstrat]
      refine congrArg (PMF.bind _) (funext fun t ↦ ?_)
      rw [PMF.map_comp]
      exact congrArg (fun g ↦ PMF.map g _) (funext fun flag ↦ by cases flag <;> rfl)
  exact hgen curL curR hcur_val

/-- Prefix-zero support property of `partialTraj κ 0 b z₀`: almost every prefix `z` under
`partialTraj κ 0 b z₀` has coordinate `0` equal to `z₀ 0`. -/
private lemma partialTraj_zero_eval_zero_eq {X : Type*} [MeasurableSpace X] [Finite X]
    [MeasurableSingletonClass X]
    (κ : (n : ℕ) → Kernel (∀ _ : Finset.Iic n, X) X) [∀ n, IsMarkovKernel (κ n)]
    (z₀ : ∀ _ : Finset.Iic 0, X) (b : ℕ) :
    ∀ᵐ z ∂(Kernel.partialTraj (X := fun _ ↦ X) κ 0 b z₀),
      z ⟨0, Finset.mem_Iic.mpr (Nat.zero_le b)⟩ = z₀ ⟨0, Finset.mem_Iic.mpr le_rfl⟩ := by
  have hmap : (Kernel.partialTraj (X := fun _ ↦ X) κ 0 b z₀).map
      (frestrictLe₂ (π := fun _ : ℕ ↦ X) (Nat.zero_le b)) = Measure.dirac z₀ := by
    rw [Kernel.partialTraj_map_frestrictLe₂_apply, Kernel.partialTraj_self, Kernel.id_apply]
  have : Finite (∀ _ : Finset.Iic 0, X) := Pi.finite
  have hmeas : MeasurableSet ({z₀} : Set (∀ _ : Finset.Iic 0, X)) :=
    Set.Countable.measurableSet (Set.countable_singleton z₀)
  have hmeas_pre :
      MeasurableSet (frestrictLe₂ (π := fun _ : ℕ ↦ X) (Nat.zero_le b) ⁻¹' ({z₀} : Set _)) :=
    (measurable_frestrictLe₂ (X := fun _ : ℕ ↦ X) (Nat.zero_le b)) hmeas
  have heq_set : {z : ∀ _ : Finset.Iic b, X |
      z ⟨0, Finset.mem_Iic.mpr (Nat.zero_le b)⟩ = z₀ ⟨0, Finset.mem_Iic.mpr le_rfl⟩} =
      frestrictLe₂ (π := fun _ : ℕ ↦ X) (Nat.zero_le b) ⁻¹' ({z₀} : Set _) := by
    ext z
    simp only [mem_ofPred_eq, mem_preimage, mem_singleton_iff, funext_iff, Subtype.forall,
      Finset.mem_Iic, Nat.le_zero, frestrictLe₂_apply]
    exact ⟨fun h i hi ↦ by subst hi; exact h, fun h ↦ h 0 rfl⟩
  have h1 : (Kernel.partialTraj (X := fun _ ↦ X) κ 0 b z₀)
      (frestrictLe₂ (π := fun _ : ℕ ↦ X) (Nat.zero_le b) ⁻¹' ({z₀} : Set _)) = 1 := by
    have := Measure.map_apply (μ := Kernel.partialTraj (X := fun _ ↦ X) κ 0 b z₀)
      (measurable_frestrictLe₂ (X := fun _ : ℕ ↦ X) (Nat.zero_le b)) hmeas
    rw [← this, hmap, Measure.dirac_apply' _ hmeas,
      Set.indicator_of_mem (Set.mem_singleton _), Pi.one_apply]
  rw [ae_iff]
  have hcompl : {z : ∀ _ : Finset.Iic b, X |
      ¬ z ⟨0, Finset.mem_Iic.mpr (Nat.zero_le b)⟩ = z₀ ⟨0, Finset.mem_Iic.mpr le_rfl⟩} =
      (frestrictLe₂ (π := fun _ : ℕ ↦ X) (Nat.zero_le b) ⁻¹' ({z₀} : Set _))ᶜ := by
    ext z
    rw [mem_compl_iff, ← heq_set, mem_ofPred_eq, mem_ofPred_eq]
  rw [hcompl, measure_compl hmeas_pre (measure_ne_top _ _), h1, measure_univ, tsub_self]

/-- Helper advancing one `partialTraj` step under `prependPrefix`. -/
private lemma partialTraj_prependPrefix_eq (G : Digraph V) (hwf : WellFounded (flip G.Adj))
    (hfin : G.IsOutLocallyFinite) (p : ℝ) (π₁ π₂ : G.FailedMoveStrategy) {s₀ : V}
    (y : G.PlayState s₀) (b : ℕ) :
    Kernel.partialTraj (X := fun _ ↦ G.PlayState s₀)
        (G.failedMoveStepKernel hwf hfin p π₁ π₂ s₀) 1 (b + 1)
        (G.prependPrefix y 0 (fun _ ↦ G.initialPlayState y.pos.1)) =
      (Kernel.partialTraj (X := fun _ ↦ G.PlayState y.pos.1)
        (G.failedMoveStepKernel hwf hfin p
          (π₂.prependHistory [y.toRaw]) (π₁.prependHistory [y.toRaw]) y.pos.1)
        0 b (fun _ ↦ G.initialPlayState y.pos.1)).map (G.prependPrefix y b) := by
  have : Finite (G.PlayState s₀) := finite_playState hwf hfin s₀
  have : Finite (G.PlayState y.pos.1) := finite_playState hwf hfin y.pos.1
  let κ := G.failedMoveStepKernel hwf hfin p π₁ π₂ s₀
  let κ' := G.failedMoveStepKernel hwf hfin p
    (π₂.prependHistory [y.toRaw]) (π₁.prependHistory [y.toRaw]) y.pos.1
  let z₀ : ∀ _ : Finset.Iic 0, G.PlayState y.pos.1 := fun _ ↦ G.initialPlayState y.pos.1
  induction b with
  | zero =>
    rw [Kernel.partialTraj_self, Kernel.partialTraj_self, Kernel.id_apply, Kernel.id_apply,
      Measure.map_dirac' (measurable_of_countable _)]
  | succ b ih =>
    have : Finite (∀ _ : Finset.Iic b, G.PlayState y.pos.1) := Pi.finite
    have : Finite (∀ _ : Finset.Iic (b + 1), G.PlayState y.pos.1) := Pi.finite
    have : Finite (∀ _ : Finset.Iic (b + 1), G.PlayState s₀) := Pi.finite
    have : Finite (∀ _ : Finset.Iic (b + 2), G.PlayState s₀) := Pi.finite
    have hm1 : Measurable (IicProdIoc (X := fun _ ↦ G.PlayState s₀) (b + 1) (b + 2)) :=
      measurable_IicProdIoc
    have hm2 : Measurable (IicProdIoc (X := fun _ ↦ G.PlayState y.pos.1) b (b + 1)) :=
      measurable_IicProdIoc
    rw [Kernel.partialTraj_succ_of_le (Nat.succ_le_succ (Nat.zero_le b)),
      Kernel.partialTraj_succ_of_le (Nat.zero_le b),
      Kernel.map_apply _ hm1, Kernel.map_apply _ hm2,
      Kernel.comp_apply, Kernel.comp_apply, ih,
      Measure.map_map (measurable_of_countable _) hm2,
      Measure.bind_map (measurable_of_countable _).aemeasurable
        (Kernel.measurable _).aemeasurable]
    ext S hS
    rw [Measure.map_apply hm1 hS,
      Measure.bind_apply (hm1 hS) (measurable_of_countable _).aemeasurable,
      Measure.map_apply (measurable_of_countable _) hS,
      Measure.bind_apply ((measurable_of_countable _) hS) (Kernel.measurable _).aemeasurable]
    refine lintegral_congr_ae ?_
    filter_upwards [partialTraj_zero_eval_zero_eq κ' z₀ b] with z hz0
    have hz_pos : (z ⟨0, Finset.mem_Iic.mpr (Nat.zero_le b)⟩).pos.1 = y.pos.1 := by
      rw [hz0]; rfl
    have hlhs :
        ((Kernel.id ×ₖ (κ (b + 1)).map
            (MeasurableEquiv.piSingleton (X := fun _ : ℕ ↦ G.PlayState s₀) (b + 1)))
          (G.prependPrefix y b z)).map
          (IicProdIoc (X := fun _ : ℕ ↦ G.PlayState s₀) (b + 1) (b + 2)) =
        (κ (b + 1) (G.prependPrefix y b z)).map
          (IicProdIoc (X := fun _ : ℕ ↦ G.PlayState s₀) (b + 1) (b + 2) ∘
            Prod.mk (G.prependPrefix y b z) ∘
            MeasurableEquiv.piSingleton (X := fun _ : ℕ ↦ G.PlayState s₀) (b + 1)) := by
      have hk1 :
          ((κ (b + 1)).map
            (MeasurableEquiv.piSingleton (X := fun _ : ℕ ↦ G.PlayState s₀) (b + 1)))
            (G.prependPrefix y b z) =
          (κ (b + 1) (G.prependPrefix y b z)).map
            (MeasurableEquiv.piSingleton (X := fun _ : ℕ ↦ G.PlayState s₀) (b + 1)) :=
        Kernel.map_apply (κ (b + 1))
          (MeasurableEquiv.piSingleton (X := fun _ : ℕ ↦ G.PlayState s₀) (b + 1)).measurable
          (G.prependPrefix y b z)
      rw [Kernel.prod_apply, Kernel.id_apply, hk1, Measure.dirac_prod,
        Measure.map_map hm1 (measurable_of_countable _),
        Measure.map_map (measurable_of_countable _)
          (MeasurableEquiv.piSingleton (X := fun _ : ℕ ↦ G.PlayState s₀) (b + 1)).measurable]
      rfl
    have hrhs :
        (((Kernel.id ×ₖ (κ' b).map
            (MeasurableEquiv.piSingleton (X := fun _ : ℕ ↦ G.PlayState y.pos.1) b)) z).map
          (IicProdIoc (X := fun _ : ℕ ↦ G.PlayState y.pos.1) b (b + 1))).map
          (G.prependPrefix y (b + 1)) =
        (κ' b z).map
          ((G.prependPrefix y (b + 1) ∘
              IicProdIoc (X := fun _ : ℕ ↦ G.PlayState y.pos.1) b (b + 1)) ∘
            Prod.mk z ∘
            MeasurableEquiv.piSingleton (X := fun _ : ℕ ↦ G.PlayState y.pos.1) b) := by
      have hk2 :
          ((κ' b).map
            (MeasurableEquiv.piSingleton (X := fun _ : ℕ ↦ G.PlayState y.pos.1) b)) z =
          (κ' b z).map
            (MeasurableEquiv.piSingleton (X := fun _ : ℕ ↦ G.PlayState y.pos.1) b) :=
        Kernel.map_apply (κ' b)
          (MeasurableEquiv.piSingleton (X := fun _ : ℕ ↦ G.PlayState y.pos.1) b).measurable z
      rw [Kernel.prod_apply, Kernel.id_apply, hk2, Measure.dirac_prod,
        Measure.map_map (measurable_of_countable _) hm2,
        Measure.map_map (measurable_of_countable _) (measurable_of_countable _),
        Measure.map_map (measurable_of_countable _)
          (MeasurableEquiv.piSingleton (X := fun _ : ℕ ↦ G.PlayState y.pos.1) b).measurable]
      rfl
    have hstep : κ (b + 1) (G.prependPrefix y b z) =
        (κ' b z).map (PlayState.liftReachable y.pos.2) := by
      change (G.failedMoveStepPMF p π₁ π₂ s₀ (b + 1) (G.prependPrefix y b z)).toMeasure =
        (G.failedMoveStepPMF p (π₂.prependHistory [y.toRaw]) (π₁.prependHistory [y.toRaw])
          y.pos.1 b z).toMeasure.map (PlayState.liftReachable y.pos.2)
      rw [failedMoveStepPMF_prependPrefix G p π₁ π₂ y b z hz_pos,
        PMF.toMeasure_map _ _ (measurable_of_countable _)]
    have hfn :
        (IicProdIoc (X := fun _ : ℕ ↦ G.PlayState s₀) (b + 1) (b + 2) ∘
            Prod.mk (G.prependPrefix y b z) ∘
            MeasurableEquiv.piSingleton (X := fun _ : ℕ ↦ G.PlayState s₀) (b + 1)) ∘
          PlayState.liftReachable y.pos.2 =
        (G.prependPrefix y (b + 1) ∘
            IicProdIoc (X := fun _ : ℕ ↦ G.PlayState y.pos.1) b (b + 1)) ∘
          Prod.mk z ∘
          MeasurableEquiv.piSingleton (X := fun _ : ℕ ↦ G.PlayState y.pos.1) b := by
      funext w ⟨i, hi⟩
      match i with
      | 0 => simp [IicProdIoc, prependPrefix]
      | 1 =>
        have h1le : 1 ≤ b + 1 := by omega
        simp [IicProdIoc, prependPrefix, h1le]
      | k + 2 =>
        have hi_le : k + 2 ≤ b + 2 := Finset.mem_Iic.mp hi
        by_cases hkb : k + 2 ≤ b + 1
        · have hkb' : k + 1 ≤ b := by omega
          simp [IicProdIoc, prependPrefix, hkb, hkb']
        · have hk_eq : b = k := by omega
          subst hk_eq
          simp [IicProdIoc, prependPrefix, MeasurableEquiv.piSingleton]
    have hmeas_eq :
        ((Kernel.id ×ₖ (κ (b + 1)).map
            (MeasurableEquiv.piSingleton (X := fun _ : ℕ ↦ G.PlayState s₀) (b + 1)))
          (G.prependPrefix y b z)).map
          (IicProdIoc (X := fun _ : ℕ ↦ G.PlayState s₀) (b + 1) (b + 2)) =
        (((Kernel.id ×ₖ (κ' b).map
            (MeasurableEquiv.piSingleton (X := fun _ : ℕ ↦ G.PlayState y.pos.1) b)) z).map
          (IicProdIoc (X := fun _ : ℕ ↦ G.PlayState y.pos.1) b (b + 1))).map
          (G.prependPrefix y (b + 1)) := by
      rw [hlhs, hrhs, hstep,
        Measure.map_map (measurable_of_countable _) (measurable_of_countable _), hfn]
    have evalS := congrArg (fun μ : Measure _ ↦ μ S) hmeas_eq
    simpa only [Measure.map_apply hm1 hS,
      Measure.map_apply (measurable_of_countable _) hS,
      Measure.map_apply hm2 ((measurable_of_countable _) hS), preimage_comp] using evalS

/-- Projective uniqueness of `Kernel.traj κ a x₀` from finite-prefix marginals for `n ≥ a`. -/
private lemma eq_traj_apply_of_map_frestrictLe {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
    (κ : (n : ℕ) → Kernel (∀ i : Finset.Iic n, X i) (X (n + 1))) [∀ n, IsMarkovKernel (κ n)]
    {a : ℕ} (x₀ : ∀ i : Finset.Iic a, X i) (ν : Measure (∀ n, X n))
    (hν : ∀ n ≥ a, ν.map (frestrictLe n) = Kernel.partialTraj κ a n x₀) :
    ν = Kernel.traj κ a x₀ :=
  ((MeasureTheory.isProjectiveLimit_nat_iff' (Kernel.isProjectiveMeasureFamily_partialTraj κ x₀)
      ν a).mpr fun n hn ↦ by rw [MeasureTheory.inducedFamily_Iic, hν n hn]).unique
    (Kernel.isProjectiveLimit_trajFun κ a x₀)

/-- **One-step Markov disintegration of `playMeasure`**: evolving from `s₀` under `(π₁, π₂)` is
identical in law to taking step `0` from `G.initialPlayState s₀` to `y` according to
`failedMoveStepPMF p π₁ π₂ s₀ 0`, and then running `playMeasure` from `y.pos.1` with swapped,
history-updated strategies `(π₂.prependHistory [y.toRaw], π₁.prependHistory [y.toRaw])` pushed
forward along `G.prependStep y`. -/
theorem playMeasure_eq_bind_step_zero (G : Digraph V) (hwf : WellFounded (flip G.Adj))
    (hfin : G.IsOutLocallyFinite) (p : ℝ) (π₁ π₂ : G.FailedMoveStrategy) (s₀ : V) :
    G.playMeasure hwf hfin p π₁ π₂ s₀ =
      (G.failedMoveStepPMF p π₁ π₂ s₀ 0 (fun _ ↦ G.initialPlayState s₀)).toMeasure.bind
        fun y ↦ (G.playMeasure hwf hfin p
          (π₂.prependHistory [y.toRaw]) (π₁.prependHistory [y.toRaw]) y.pos.1).map
          (G.prependStep y) := by
  have : Finite (G.PlayState s₀) := finite_playState hwf hfin s₀
  have : Finite (∀ _ : Finset.Iic 1, G.PlayState s₀) := Pi.finite
  let κ := G.failedMoveStepKernel hwf hfin p π₁ π₂ s₀
  let x₀ : ∀ _ : Finset.Iic 0, G.PlayState s₀ := fun _ ↦ G.initialPlayState s₀
  have h1 : G.playMeasure hwf hfin p π₁ π₂ s₀ =
      (Kernel.traj (X := fun _ ↦ G.PlayState s₀) κ 1) ∘ₘ
        (Kernel.partialTraj (X := fun _ ↦ G.PlayState s₀) κ 0 1 x₀) := by
    rw [playMeasure_eq_traj_zero, ← Kernel.traj_comp_partialTraj (Nat.zero_le 1),
      Kernel.comp_apply]
  have hp1 : Kernel.partialTraj (X := fun _ ↦ G.PlayState s₀) κ 0 1 x₀ =
      (G.failedMoveStepPMF p π₁ π₂ s₀ 0 x₀).toMeasure.map
        (fun y ↦ G.prependPrefix y 0 (fun _ ↦ G.initialPlayState y.pos.1)) := by
    have hm0 : Measurable (IicProdIoc (X := fun _ : ℕ ↦ G.PlayState s₀) 0 1) :=
      measurable_IicProdIoc
    have hk0 :
        ((κ 0).map
          (MeasurableEquiv.piSingleton (X := fun _ : ℕ ↦ G.PlayState s₀) 0)) x₀ =
        (κ 0 x₀).map
          (MeasurableEquiv.piSingleton (X := fun _ : ℕ ↦ G.PlayState s₀) 0) :=
      Kernel.map_apply (κ 0)
        (MeasurableEquiv.piSingleton (X := fun _ : ℕ ↦ G.PlayState s₀) 0).measurable x₀
    rw [Kernel.partialTraj_succ_self, Kernel.map_apply _ hm0,
      Kernel.prod_apply, Kernel.id_apply, hk0,
      Measure.dirac_prod,
      Measure.map_map hm0 (measurable_of_countable _),
      Measure.map_map (hm0.comp (measurable_of_countable _))
        (MeasurableEquiv.piSingleton (X := fun _ : ℕ ↦ G.PlayState s₀) 0).measurable,
      failedMoveStepKernel_apply]
    congr 1
    funext y ⟨i, hi⟩
    have hi_le : i ≤ 1 := Finset.mem_Iic.mp hi
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi_le with rfl | rfl
    · simp [IicProdIoc, prependPrefix, x₀]
    · simp [IicProdIoc, MeasurableEquiv.piSingleton, prependPrefix]
  have htraj : ∀ y : G.PlayState s₀,
      Kernel.traj (X := fun _ ↦ G.PlayState s₀) κ 1
          (G.prependPrefix y 0 (fun _ ↦ G.initialPlayState y.pos.1)) =
        (G.playMeasure hwf hfin p
          (π₂.prependHistory [y.toRaw]) (π₁.prependHistory [y.toRaw]) y.pos.1).map
          (G.prependStep y) := by
    intro y
    refine (eq_traj_apply_of_map_frestrictLe (X := fun _ ↦ G.PlayState s₀) κ
      (G.prependPrefix y 0 (fun _ ↦ G.initialPlayState y.pos.1)) _ ?_).symm
    intro n hn
    obtain ⟨b, rfl⟩ : ∃ b, n = b + 1 := ⟨n - 1, by omega⟩
    have : Finite (G.PlayState y.pos.1) := finite_playState hwf hfin y.pos.1
    have : Finite (∀ _ : Finset.Iic b, G.PlayState y.pos.1) := Pi.finite
    have hpre := G.partialTraj_prependPrefix_eq hwf hfin p π₁ π₂ y b
    have hfr : frestrictLe (π := fun _ : ℕ ↦ G.PlayState s₀) (b + 1) ∘ G.prependStep y =
        G.prependPrefix y b ∘ frestrictLe (π := fun _ : ℕ ↦ G.PlayState y.pos.1) b :=
      funext (G.frestrictLe_prependStep y b)
    rw [hpre,
      Measure.map_map (measurable_frestrictLe (b + 1)) (G.measurable_prependStep hwf hfin y),
      hfr, ← Measure.map_map (measurable_of_countable (G.prependPrefix y b))
        (measurable_frestrictLe (X := fun _ : ℕ ↦ G.PlayState y.pos.1) b),
      playMeasure_eq_traj_zero, Kernel.traj_map_frestrictLe_apply]
  rw [h1, hp1]
  change Measure.bind _ (Kernel.traj (X := fun _ ↦ G.PlayState s₀) κ 1) = _
  rw [Measure.bind_map (measurable_of_countable _).aemeasurable (Kernel.measurable _).aemeasurable]
  exact Measure.bind_congr_right (Filter.Eventually.of_forall htraj)

end Model

end Digraph

end
