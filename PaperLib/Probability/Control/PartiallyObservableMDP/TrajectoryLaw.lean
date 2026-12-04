module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import PaperLib.Probability.Decision.MarkovDecisionProcess.PartiallyObservable

/-!
# Finite-Horizon POMDP Trajectory Laws and Fully Observable MDP Reduction

Joint finite-horizon trajectory distributions for partially observable Markov decision processes
(POMDPs) over observation-history and observation-action-history causal policies, together with
the exact product likelihood formulas, action-conditioned observation extensions, deterministic
observation support laws, and the specialization theorem reducing a fully observable POMDP to
the finite-horizon MDP trajectory distribution.

## Main declarations

- `PaperLib.ProbabilityTheory.ObsHistory`, `PaperLib.ProbabilityTheory.ObsActionHistory`,
  `PaperLib.ProbabilityTheory.ObsHistoryPolicy`, `PaperLib.ProbabilityTheory.ObsActHistoryPolicy`:
  finite-prefix observation and observation-action histories and causal randomized policies.
- `PaperLib.ProbabilityTheory.FiniteHorizonPOMDP`,
  `PaperLib.ProbabilityTheory.FiniteHorizonPOMDP.ofDeterministicObs`,
  `PaperLib.ProbabilityTheory.FiniteHorizonPOMDP.fullyObservable`,
  `PaperLib.ProbabilityTheory.FiniteHorizonActPOMDP`: finite-horizon POMDP carriers with
  state-based, deterministic, and action-conditioned observation kernels.
- `PaperLib.ProbabilityTheory.POMDPTrace`, `PaperLib.ProbabilityTheory.MDPTrace`,
  `PaperLib.ProbabilityTheory.pomdpTraceEquiv`, `PaperLib.ProbabilityTheory.mdpTraceEquiv`:
  finite-horizon state-observation-action and state-action trajectory types and product
  equivalences.
- `PaperLib.ProbabilityTheory.FiniteHorizonPOMDP.tracePMF`,
  `PaperLib.ProbabilityTheory.FiniteHorizonPOMDP.trajPMF`,
  `PaperLib.ProbabilityTheory.FiniteHorizonPOMDP.trajPMF_apply`,
  `PaperLib.ProbabilityTheory.FiniteHorizonPOMDP.toReal_trajPMF_apply`: joint trajectory `PMF` over
  $(s_{0:H}, o_{0:H}, a_{0:H-1})$ and exact product likelihood formula.
- `PaperLib.ProbabilityTheory.mdpTracePMF`, `PaperLib.ProbabilityTheory.mdpTrajPMF`,
  `PaperLib.ProbabilityTheory.mdpTrajPMF_apply`,
  `PaperLib.ProbabilityTheory.toReal_mdpTrajPMF_apply`,
  `PaperLib.ProbabilityTheory.FiniteHorizonPOMDP.map_trajPMF_fullyObservable_eq_mdpTrajPMF`:
  fully observable specialization $o_t = s_t$ recovering the MDP trajectory likelihood $P(\tau)$.
- `PaperLib.ProbabilityTheory.FiniteHorizonActPOMDP.tracePMF`,
  `PaperLib.ProbabilityTheory.FiniteHorizonActPOMDP.trajPMF`: action-conditioned observation
  extension.

## References

- Karl Johan Åström, *Optimal control of Markov processes with incomplete state information*,
  Journal of Mathematical Analysis and Applications (1965), DOI: 10.1016/0022-247x(65)90154-x.
- Richard D. Smallwood and Edward J. Sondik, *The Optimal Control of Partially Observable Markov
  Processes over a Finite Horizon*, Operations Research 21(5) (1973), 1071–1088,
  DOI: 10.1287/opre.21.5.1071.
- George E. Monahan, *State of the Art—A Survey of Partially Observable Markov Decision Processes:
  Theory, Models, and Algorithms*, Management Science (1982), DOI: 10.1287/mnsc.28.1.1.
- Martin L. Puterman, *Markov Decision Processes*, Wiley (1994), DOI: 10.1002/9780470316887.
- Onésimo Hernández-Lerma and Jean Bernard Lasserre, *Discrete-Time Markov Control Processes*,
  Springer (1996), DOI: 10.1007/978-1-4612-0729-0.
- Olav Kallenberg, *Foundations of Modern Probability*, Springer (2021),
  ISBN: 978-3-030-61871-1, DOI: 10.1007/978-3-030-61871-1.
-/

public section

noncomputable section

open scoped BigOperators ENNReal

namespace PaperLib.ProbabilityTheory

open _root_.ProbabilityTheory

universe u v w

/-! ### 1. Observation Histories and Causal History Policies -/

section Histories

/-- Inductive observation history $o_{0:t} = (o_0, \dots, o_t)$ up to step $t \in \mathbb{N}$. -/
inductive ObsHistory (O : Type w) : ℕ → Type w where
  /-- Initial observation $o_0$ at step $t = 0$. -/
  | nil : O → ObsHistory O 0
  /-- Extend observation history by one observation $o_{t+1}$. -/
  | snoc {t : ℕ} : ObsHistory O t → O → ObsHistory O (t + 1)

/-- Most recent observation $o_t$ of an observation history $o_{0:t}$. -/
def ObsHistory.lastObs {O : Type w} : ∀ {t : ℕ}, ObsHistory O t → O
  | 0, .nil o => o
  | _ + 1, .snoc _ o => o

/-- Evaluating `ObsHistory.lastObs` at step `0`. -/
@[simp, grind =]
lemma ObsHistory.lastObs_nil {O : Type w} (o : O) :
    ObsHistory.lastObs (.nil o) = o := by rfl

/-- Evaluating `ObsHistory.lastObs` at step `t + 1`. -/
@[simp, grind =]
lemma ObsHistory.lastObs_snoc {O : Type w} {t : ℕ} (h : ObsHistory O t) (o : O) :
    ObsHistory.lastObs (.snoc h o) = o := by rfl

/-- Extract the prefix `ObsHistory O t` from a vector `o : Fin (k + 1) → O` for `t ≤ k`. -/
def obsHistoryAt {O : Type w} :
    ∀ {k t : ℕ}, t ≤ k → (Fin (k + 1) → O) → ObsHistory O t
  | _, 0, _, o => .nil (o 0)
  | _, t + 1, ht, o =>
      .snoc (obsHistoryAt (Nat.le_of_succ_le ht) o) (o ⟨t + 1, Nat.lt_succ_of_le ht⟩)

/-- At step `0`, `obsHistoryAt` returns `.nil (o 0)`. -/
@[simp, grind =]
lemma obsHistoryAt_zero {O : Type w} {k : ℕ} (h0 : 0 ≤ k) (o : Fin (k + 1) → O) :
    obsHistoryAt h0 o = .nil (o 0) := by rfl

/-- At step `t + 1`, `obsHistoryAt` appends `o ⟨t + 1, _⟩`. -/
@[simp, grind =]
lemma obsHistoryAt_succ {O : Type w} {k t : ℕ} (ht : t + 1 ≤ k) (o : Fin (k + 1) → O) :
    obsHistoryAt ht o =
      .snoc (obsHistoryAt (Nat.le_of_succ_le ht) o) (o ⟨t + 1, Nat.lt_succ_of_le ht⟩) := by
  rfl

/-- Inductive observation-action history $(o_{0:t}, a_{0:t-1})$ up to step $t \in \mathbb{N}$. -/
inductive ObsActionHistory (O : Type w) (A : Type v) : ℕ → Type (max w v) where
  /-- Initial observation $o_0$ at step $t = 0$. -/
  | nil : O → ObsActionHistory O A 0
  /-- Extend observation-action history by action $a_t$ and observation $o_{t+1}$. -/
  | snoc {t : ℕ} : ObsActionHistory O A t → A → O → ObsActionHistory O A (t + 1)

/-- Most recent observation $o_t$ of an observation-action history. -/
def ObsActionHistory.lastObs {O : Type w} {A : Type v} :
    ∀ {t : ℕ}, ObsActionHistory O A t → O
  | 0, .nil o => o
  | _ + 1, .snoc _ _ o => o

/-- Evaluating `ObsActionHistory.lastObs` at step `0`. -/
@[simp, grind =]
lemma ObsActionHistory.lastObs_nil {O : Type w} {A : Type v} (o : O) :
    ObsActionHistory.lastObs (A := A) (.nil o) = o := by rfl

/-- Evaluating `ObsActionHistory.lastObs` at step `t + 1`. -/
@[simp, grind =]
lemma ObsActionHistory.lastObs_snoc {O : Type w} {A : Type v} {t : ℕ}
    (h : ObsActionHistory O A t) (a : A) (o : O) :
    ObsActionHistory.lastObs (.snoc h a o) = o := by rfl

/-- Forget past actions to project `ObsActionHistory O A t` onto `ObsHistory O t`. -/
def ObsActionHistory.toObsHistory {O : Type w} {A : Type v} :
    ∀ {t : ℕ}, ObsActionHistory O A t → ObsHistory O t
  | 0, .nil o => .nil o
  | _ + 1, .snoc h _ o => .snoc h.toObsHistory o

/-- `toObsHistory` at step `0`. -/
@[simp, grind =]
lemma ObsActionHistory.toObsHistory_nil {O : Type w} {A : Type v} (o : O) :
    ObsActionHistory.toObsHistory (A := A) (.nil o) = .nil o := by rfl

/-- `toObsHistory` at step `t + 1`. -/
@[simp, grind =]
lemma ObsActionHistory.toObsHistory_snoc {O : Type w} {A : Type v} {t : ℕ}
    (h : ObsActionHistory O A t) (a : A) (o : O) :
    ObsActionHistory.toObsHistory (.snoc h a o) = .snoc h.toObsHistory o := by rfl

/-- Most recent observation is preserved by `toObsHistory`. -/
@[simp]
lemma ObsActionHistory.lastObs_toObsHistory {O : Type w} {A : Type v} :
    ∀ {t : ℕ} (h : ObsActionHistory O A t), h.toObsHistory.lastObs = h.lastObs
  | 0, .nil _ => by rfl
  | _ + 1, .snoc _ _ _ => by rfl

/-- Extract `ObsActionHistory O A t` from `(o : Fin (k + 1) → O)` and `(a : Fin k → A)` for
`t ≤ k`. -/
def obsActHistoryAt {O : Type w} {A : Type v} :
    ∀ {k t : ℕ}, t ≤ k → (Fin (k + 1) → O) → (Fin k → A) → ObsActionHistory O A t
  | _, 0, _, o, _ => .nil (o 0)
  | _, t + 1, ht, o, a =>
      .snoc (obsActHistoryAt (Nat.le_of_succ_le ht) o a) (a ⟨t, ht⟩)
        (o ⟨t + 1, Nat.lt_succ_of_le ht⟩)

/-- At step `0`, `obsActHistoryAt` returns `.nil (o 0)`. -/
@[simp, grind =]
lemma obsActHistoryAt_zero {O : Type w} {A : Type v} {k : ℕ} (h0 : 0 ≤ k)
    (o : Fin (k + 1) → O) (a : Fin k → A) :
    obsActHistoryAt h0 o a = .nil (o 0) := by rfl

/-- At step `t + 1`, `obsActHistoryAt` appends `(a ⟨t, ht⟩, o ⟨t + 1, _⟩)`. -/
@[simp, grind =]
lemma obsActHistoryAt_succ {O : Type w} {A : Type v} {k t : ℕ} (ht : t + 1 ≤ k)
    (o : Fin (k + 1) → O) (a : Fin k → A) :
    obsActHistoryAt ht o a =
      .snoc (obsActHistoryAt (Nat.le_of_succ_le ht) o a) (a ⟨t, ht⟩)
        (o ⟨t + 1, Nat.lt_succ_of_le ht⟩) := by rfl

private lemma fin_snoc_zero {X : Type*} {n : ℕ} (p : Fin (n + 1) → X) (x : X) :
    Fin.snoc (α := fun _ ↦ X) p x 0 = p 0 := by
  have h : (0 : Fin (n + 2)) = Fin.castSucc (0 : Fin (n + 1)) := Fin.ext (by simp)
  rw [h]
  exact Fin.snoc_castSucc (α := fun _ ↦ X) x p 0

private lemma fin_snoc_lt {X : Type*} {n : ℕ} (p : Fin n → X) (x : X) {i : ℕ} (hi : i < n) :
    Fin.snoc (α := fun _ ↦ X) p x ⟨i, Nat.lt_succ_of_lt hi⟩ = p ⟨i, hi⟩ :=
  Fin.snoc_castSucc (α := fun _ ↦ X) x p ⟨i, hi⟩

private lemma fin_snoc_last_eq {X : Type*} {n : ℕ} (p : Fin n → X) (x : X) :
    Fin.snoc (α := fun _ ↦ X) p x ⟨n, Nat.lt_succ_self n⟩ = x :=
  Fin.snoc_last (α := fun _ ↦ X) x p

private lemma obsActHistoryAt_snoc {O : Type w} {A : Type v} :
    ∀ {k t : ℕ} (ht : t ≤ k) (o : Fin (k + 1) → O) (o' : O) (a : Fin k → A) (a' : A),
      obsActHistoryAt (Nat.le_trans ht (Nat.le_succ k)) (Fin.snoc o o') (Fin.snoc a a') =
        obsActHistoryAt ht o a
  | k, 0, ht, o, o', _, _ => by
      simp only [obsActHistoryAt_zero]
      exact congrArg ObsActionHistory.nil (fin_snoc_zero o o')
  | k, t + 1, ht, o, o', a, a' => by
      simp only [obsActHistoryAt_succ]
      have ih := obsActHistoryAt_snoc (Nat.le_of_succ_le ht) o o' a a'
      rw [ih, fin_snoc_lt a a' ht, fin_snoc_lt o o' (Nat.lt_succ_of_le ht)]

private lemma lastObs_obsActHistoryAt {O : Type w} {A : Type v} :
    ∀ {k t : ℕ} (ht : t ≤ k) (o : Fin (k + 1) → O) (a : Fin k → A),
      (obsActHistoryAt ht o a).lastObs = o ⟨t, Nat.lt_succ_of_le ht⟩
  | _, 0, _, _, _ => by rfl
  | _, _ + 1, _, _, _ => by rfl

/-- Randomized policy conditioned on observation history `π : ∀ t, ObsHistory O t → PMF A`. -/
abbrev ObsHistoryPolicy (O : Type w) (A : Type v) : Type (max w v) :=
  ∀ t : ℕ, ObsHistory O t → PMF A

/-- Randomized policy conditioned on observation-action history
`π : ∀ t, ObsActionHistory O A t → PMF A`. -/
abbrev ObsActHistoryPolicy (O : Type w) (A : Type v) : Type (max w v) :=
  ∀ t : ℕ, ObsActionHistory O A t → PMF A

/-- Lift an observation-history policy to an observation-action-history policy. -/
def ObsHistoryPolicy.toObsActHistoryPolicy {O : Type w} {A : Type v}
    (π : ObsHistoryPolicy O A) : ObsActHistoryPolicy O A :=
  fun t h ↦ π t h.toObsHistory

/-- Definitional unfolding of `ObsHistoryPolicy.toObsActHistoryPolicy`. -/
lemma ObsHistoryPolicy.toObsActHistoryPolicy_def {O : Type w} {A : Type v}
    (π : ObsHistoryPolicy O A) :
    π.toObsActHistoryPolicy = fun t h ↦ π t h.toObsHistory := by rfl

/-- Pointwise evaluation of `ObsHistoryPolicy.toObsActHistoryPolicy`. -/
@[simp, grind =]
lemma ObsHistoryPolicy.toObsActHistoryPolicy_apply {O : Type w} {A : Type v}
    (π : ObsHistoryPolicy O A) (t : ℕ) (h : ObsActionHistory O A t) :
    π.toObsActHistoryPolicy t h = π t h.toObsHistory := by rfl

/-- Embed a time-dependent Markov observation policy `ℕ → O → PMF A` as an `ObsHistoryPolicy`. -/
def ObsHistoryPolicy.ofMarkov {O : Type w} {A : Type v} (π : ℕ → O → PMF A) :
    ObsHistoryPolicy O A :=
  fun t h ↦ π t h.lastObs

/-- Definitional unfolding of `ObsHistoryPolicy.ofMarkov`. -/
lemma ObsHistoryPolicy.ofMarkov_def {O : Type w} {A : Type v} (π : ℕ → O → PMF A) :
    ObsHistoryPolicy.ofMarkov π = fun t h ↦ π t h.lastObs := by rfl

/-- Pointwise evaluation of `ObsHistoryPolicy.ofMarkov`. -/
@[simp, grind =]
lemma ObsHistoryPolicy.ofMarkov_apply {O : Type w} {A : Type v} (π : ℕ → O → PMF A)
    (t : ℕ) (h : ObsHistory O t) :
    ObsHistoryPolicy.ofMarkov π t h = π t h.lastObs := by rfl

end Histories

/-! ### 2. Finite-Horizon POMDP Carriers and Trajectory Types -/

section POMDPCarriers

/-- POMDP dynamics carrier for finite-horizon rollouts, bundling initial state distribution
`initDist : PMF S`, state transition kernel `transition : S → A → PMF S`, and state-based
observation emission `obsKernel : S → PMF O`. The rollout horizon `k` (or `H`) is supplied
separately to `tracePMF` and `trajPMF` rather than stored in the carrier. -/
@[ext]
structure FiniteHorizonPOMDP (S : Type u) (A : Type v) (O : Type w) where
  /-- Initial state probability mass function $P(s_0)$. -/
  initDist : PMF S
  /-- State transition probability kernel $P(s' \mid s, a)$. -/
  transition : S → A → PMF S
  /-- State-conditioned observation kernel $P(o \mid s)$. -/
  obsKernel : S → PMF O

namespace FiniteHorizonPOMDP

/-- POMDP with a deterministic observation map $\widehat{O} : S \to O$, i.e.
$o_t = \widehat{O}(s_t)$. -/
def ofDeterministicObs {S : Type u} {A : Type v} {O : Type w}
    (initDist : PMF S) (transition : S → A → PMF S) (obsMap : S → O) :
    FiniteHorizonPOMDP S A O where
  initDist := initDist
  transition := transition
  obsKernel := fun s ↦ PMF.pure (obsMap s)

/-- Unfolding of `obsKernel` for `FiniteHorizonPOMDP.ofDeterministicObs`. -/
@[simp, grind =]
lemma obsKernel_ofDeterministicObs {S : Type u} {A : Type v} {O : Type w}
    (initDist : PMF S) (transition : S → A → PMF S) (obsMap : S → O) (s : S) :
    (ofDeterministicObs initDist transition obsMap).obsKernel s = PMF.pure (obsMap s) := by rfl

/-- Unfolding of `initDist` for `FiniteHorizonPOMDP.ofDeterministicObs`. -/
@[simp, grind =]
lemma initDist_ofDeterministicObs {S : Type u} {A : Type v} {O : Type w}
    (initDist : PMF S) (transition : S → A → PMF S) (obsMap : S → O) :
    (ofDeterministicObs initDist transition obsMap).initDist = initDist := by rfl

/-- Unfolding of `transition` for `FiniteHorizonPOMDP.ofDeterministicObs`. -/
@[simp, grind =]
lemma transition_ofDeterministicObs {S : Type u} {A : Type v} {O : Type w}
    (initDist : PMF S) (transition : S → A → PMF S) (obsMap : S → O) :
    (ofDeterministicObs initDist transition obsMap).transition = transition := by rfl

/-- Fully observable MDP viewed as a POMDP with $O = S$ and identity observation map
$o_t = s_t$. -/
def fullyObservable {S : Type u} {A : Type v} (initDist : PMF S)
    (transition : S → A → PMF S) : FiniteHorizonPOMDP S A S :=
  ofDeterministicObs initDist transition id

/-- Unfolding of `FiniteHorizonPOMDP.fullyObservable`. -/
lemma fullyObservable_def {S : Type u} {A : Type v} (initDist : PMF S)
    (transition : S → A → PMF S) :
    fullyObservable initDist transition = ofDeterministicObs initDist transition id := by rfl

/-- At each state `s`, `fullyObservable` emits `PMF.pure s`. -/
@[simp, grind =]
lemma obsKernel_fullyObservable {S : Type u} {A : Type v} (initDist : PMF S)
    (transition : S → A → PMF S) (s : S) :
    (fullyObservable initDist transition).obsKernel s = PMF.pure s := by rfl

/-- Initial state distribution of `FiniteHorizonPOMDP.fullyObservable`. -/
@[simp, grind =]
lemma initDist_fullyObservable {S : Type u} {A : Type v} (initDist : PMF S)
    (transition : S → A → PMF S) :
    (fullyObservable initDist transition).initDist = initDist := by rfl

/-- Transition kernel of `FiniteHorizonPOMDP.fullyObservable`. -/
@[simp, grind =]
lemma transition_fullyObservable {S : Type u} {A : Type v} (initDist : PMF S)
    (transition : S → A → PMF S) :
    (fullyObservable initDist transition).transition = transition := by rfl

end FiniteHorizonPOMDP

/-- Action-conditioned POMDP dynamics carrier for finite-horizon rollouts, with initial state
distribution `initDist : PMF S`, initial observation kernel `initObs : S → PMF O`, transition
kernel `transition : S → A → PMF S`, and observation kernel `obsKernel : S → A → PMF O`
($o_{t+1} \sim P(\cdot \mid s_{t+1}, a_t)$). The rollout horizon `k` (or `H`) is supplied
separately to `tracePMF` and `trajPMF` rather than stored in the carrier. -/
@[ext]
structure FiniteHorizonActPOMDP (S : Type u) (A : Type v) (O : Type w) where
  /-- Initial state probability mass function $P(s_0)$. -/
  initDist : PMF S
  /-- Initial observation kernel $P(o_0 \mid s_0)$. -/
  initObs : S → PMF O
  /-- State transition probability kernel $P(s' \mid s, a)$. -/
  transition : S → A → PMF S
  /-- Action-conditioned observation kernel $P(o' \mid s', a)$. -/
  obsKernel : S → A → PMF O

/-- Lift a `FiniteHorizonPOMDP` to a `FiniteHorizonActPOMDP` ignoring the previous action. -/
def FiniteHorizonPOMDP.toActPOMDP {S : Type u} {A : Type v} {O : Type w}
    (M : FiniteHorizonPOMDP S A O) : FiniteHorizonActPOMDP S A O where
  initDist := M.initDist
  initObs := M.obsKernel
  transition := M.transition
  obsKernel := fun s' _ ↦ M.obsKernel s'

/-- Initial state distribution of `FiniteHorizonPOMDP.toActPOMDP`. -/
@[simp, grind =]
lemma FiniteHorizonPOMDP.toActPOMDP_initDist {S : Type u} {A : Type v} {O : Type w}
    (M : FiniteHorizonPOMDP S A O) : M.toActPOMDP.initDist = M.initDist := by rfl

/-- Initial observation kernel of `FiniteHorizonPOMDP.toActPOMDP`. -/
@[simp, grind =]
lemma FiniteHorizonPOMDP.toActPOMDP_initObs {S : Type u} {A : Type v} {O : Type w}
    (M : FiniteHorizonPOMDP S A O) : M.toActPOMDP.initObs = M.obsKernel := by rfl

/-- Transition kernel of `FiniteHorizonPOMDP.toActPOMDP`. -/
@[simp, grind =]
lemma FiniteHorizonPOMDP.toActPOMDP_transition {S : Type u} {A : Type v} {O : Type w}
    (M : FiniteHorizonPOMDP S A O) : M.toActPOMDP.transition = M.transition := by rfl

/-- Action-conditioned observation kernel of `FiniteHorizonPOMDP.toActPOMDP`. -/
@[simp, grind =]
lemma FiniteHorizonPOMDP.toActPOMDP_obsKernel {S : Type u} {A : Type v} {O : Type w}
    (M : FiniteHorizonPOMDP S A O) (s' : S) (a : A) :
    M.toActPOMDP.obsKernel s' a = M.obsKernel s' := by rfl

/-- Bridge an upstream `_root_.ProbabilityTheory.POMDP` (via its totalized `underlyingMDP`) into
`FiniteHorizonActPOMDP`. Invoked as `POMDP.toFiniteHorizonActPOMDP M initDist initObs`. -/
def POMDP.toFiniteHorizonActPOMDP {S : Type u} {A : Type v} {O : Type w}
    (M : POMDP S A O) (initDist : PMF S) (initObs : S → PMF O) :
    FiniteHorizonActPOMDP S A O where
  initDist := initDist
  initObs := initObs
  transition := M.underlyingMDP
  obsKernel := M.obs

/-- Initial state distribution of `POMDP.toFiniteHorizonActPOMDP`. -/
@[simp, grind =]
lemma POMDP.toFiniteHorizonActPOMDP_initDist {S : Type u} {A : Type v} {O : Type w}
    (M : POMDP S A O) (initDist : PMF S) (initObs : S → PMF O) :
    (POMDP.toFiniteHorizonActPOMDP M initDist initObs).initDist = initDist := by rfl

/-- Initial observation kernel of `POMDP.toFiniteHorizonActPOMDP`. -/
@[simp, grind =]
lemma POMDP.toFiniteHorizonActPOMDP_initObs {S : Type u} {A : Type v} {O : Type w}
    (M : POMDP S A O) (initDist : PMF S) (initObs : S → PMF O) :
    (POMDP.toFiniteHorizonActPOMDP M initDist initObs).initObs = initObs := by rfl

/-- Transition kernel of `POMDP.toFiniteHorizonActPOMDP`. -/
@[simp, grind =]
lemma POMDP.toFiniteHorizonActPOMDP_transition {S : Type u} {A : Type v} {O : Type w}
    (M : POMDP S A O) (initDist : PMF S) (initObs : S → PMF O) :
    (POMDP.toFiniteHorizonActPOMDP M initDist initObs).transition = M.underlyingMDP := by rfl

/-- Observation kernel of `POMDP.toFiniteHorizonActPOMDP`. -/
@[simp, grind =]
lemma POMDP.toFiniteHorizonActPOMDP_obsKernel {S : Type u} {A : Type v} {O : Type w}
    (M : POMDP S A O) (initDist : PMF S) (initObs : S → PMF O) :
    (POMDP.toFiniteHorizonActPOMDP M initDist initObs).obsKernel = M.obs := by rfl

end POMDPCarriers

section Traces

/-- Inductive POMDP trajectory $(s_{0:k}, o_{0:k}, a_{0:k-1})$ up to horizon $k$. -/
inductive POMDPTrace (S : Type u) (A : Type v) (O : Type w) : ℕ → Type (max u v w) where
  /-- Initial state and observation pair $(s_0, o_0)$. -/
  | nil : S → O → POMDPTrace S A O 0
  /-- Append action $a_k$, next state $s_{k+1}$, and next observation $o_{k+1}$. -/
  | snoc {k : ℕ} : POMDPTrace S A O k → A → S → O → POMDPTrace S A O (k + 1)

/-- Terminal state $s_k$ of a `POMDPTrace`. -/
def POMDPTrace.lastState {S : Type u} {A : Type v} {O : Type w} :
    ∀ {k : ℕ}, POMDPTrace S A O k → S
  | 0, .nil s₀ _ => s₀
  | _ + 1, .snoc _ _ s' _ => s'

/-- Evaluating `POMDPTrace.lastState` at `k = 0`. -/
@[simp, grind =]
lemma POMDPTrace.lastState_nil {S : Type u} {A : Type v} {O : Type w} (s₀ : S) (o₀ : O) :
    POMDPTrace.lastState (A := A) (.nil s₀ o₀) = s₀ := by rfl

/-- Evaluating `POMDPTrace.lastState` at `k + 1`. -/
@[simp, grind =]
lemma POMDPTrace.lastState_snoc {S : Type u} {A : Type v} {O : Type w} {k : ℕ}
    (prev : POMDPTrace S A O k) (a : A) (s' : S) (o' : O) :
    POMDPTrace.lastState (.snoc prev a s' o') = s' := by rfl

/-- Observable-action history prefix $(o_{0:k}, a_{0:k-1})$ of a `POMDPTrace`. -/
def POMDPTrace.obsActPrefix {S : Type u} {A : Type v} {O : Type w} :
    ∀ {k : ℕ}, POMDPTrace S A O k → ObsActionHistory O A k
  | 0, .nil _ o₀ => .nil o₀
  | _ + 1, .snoc prev a _ o' => .snoc prev.obsActPrefix a o'

/-- Evaluating `POMDPTrace.obsActPrefix` at `k = 0`. -/
@[simp, grind =]
lemma POMDPTrace.obsActPrefix_nil {S : Type u} {A : Type v} {O : Type w} (s₀ : S) (o₀ : O) :
    POMDPTrace.obsActPrefix (A := A) (.nil s₀ o₀) = .nil o₀ := by rfl

/-- Evaluating `POMDPTrace.obsActPrefix` at `k + 1`. -/
@[simp, grind =]
lemma POMDPTrace.obsActPrefix_snoc {S : Type u} {A : Type v} {O : Type w} {k : ℕ}
    (prev : POMDPTrace S A O k) (a : A) (s' : S) (o' : O) :
    POMDPTrace.obsActPrefix (.snoc prev a s' o') = .snoc prev.obsActPrefix a o' := by rfl

/-- Convert a `POMDPTrace` to tuple coordinates `(Fin (k + 1) → S) × (Fin (k + 1) → O) ×
(Fin k → A)`. -/
def POMDPTrace.toProd {S : Type u} {A : Type v} {O : Type w} :
    ∀ {k : ℕ}, POMDPTrace S A O k → (Fin (k + 1) → S) × (Fin (k + 1) → O) × (Fin k → A)
  | 0, .nil s₀ o₀ => (fun _ ↦ s₀, fun _ ↦ o₀, Fin.elim0)
  | _ + 1, .snoc prev a s' o' =>
      let p := prev.toProd
      (Fin.snoc p.1 s', Fin.snoc p.2.1 o', Fin.snoc p.2.2 a)

/-- Unfolding of `POMDPTrace.toProd` at step `0`. -/
@[simp, grind =]
lemma POMDPTrace.toProd_nil {S : Type u} {A : Type v} {O : Type w} (s₀ : S) (o₀ : O) :
    (POMDPTrace.nil (A := A) s₀ o₀).toProd = (fun _ ↦ s₀, fun _ ↦ o₀, Fin.elim0) := by rfl

/-- Unfolding of `POMDPTrace.toProd` at step `k + 1`. -/
@[simp, grind =]
lemma POMDPTrace.toProd_snoc {S : Type u} {A : Type v} {O : Type w} {k : ℕ}
    (prev : POMDPTrace S A O k) (a : A) (s' : S) (o' : O) :
    (POMDPTrace.snoc prev a s' o').toProd =
      (Fin.snoc prev.toProd.1 s', Fin.snoc prev.toProd.2.1 o', Fin.snoc prev.toProd.2.2 a) := by
  rfl

/-- Construct a `POMDPTrace` from `(Fin (k + 1) → S) × (Fin (k + 1) → O) × (Fin k → A)`. -/
def POMDPTrace.ofProd {S : Type u} {A : Type v} {O : Type w} :
    ∀ (k : ℕ), (Fin (k + 1) → S) × (Fin (k + 1) → O) × (Fin k → A) → POMDPTrace S A O k
  | 0, (s, o, _) => .nil (s 0) (o 0)
  | k + 1, (s, o, a) =>
      .snoc (POMDPTrace.ofProd k (Fin.init s, Fin.init o, Fin.init a))
        (a (Fin.last k)) (s (Fin.last (k + 1))) (o (Fin.last (k + 1)))

/-- Unfolding of `POMDPTrace.ofProd` at step `0`. -/
@[simp, grind =]
lemma POMDPTrace.ofProd_zero {S : Type u} {A : Type v} {O : Type w}
    (p : (Fin 1 → S) × (Fin 1 → O) × (Fin 0 → A)) :
    POMDPTrace.ofProd 0 p = .nil (p.1 0) (p.2.1 0) := by rfl

/-- Unfolding of `POMDPTrace.ofProd` at step `k + 1`. -/
@[simp, grind =]
lemma POMDPTrace.ofProd_succ {S : Type u} {A : Type v} {O : Type w} (k : ℕ)
    (p : (Fin (k + 2) → S) × (Fin (k + 2) → O) × (Fin (k + 1) → A)) :
    POMDPTrace.ofProd (k + 1) p =
      .snoc (POMDPTrace.ofProd k (Fin.init p.1, Fin.init p.2.1, Fin.init p.2.2))
        (p.2.2 (Fin.last k)) (p.1 (Fin.last (k + 1))) (p.2.1 (Fin.last (k + 1))) := by rfl

private lemma POMDPTrace.ofProd_toProd {S : Type u} {A : Type v} {O : Type w} :
    ∀ {k : ℕ} (τ : POMDPTrace S A O k), POMDPTrace.ofProd k τ.toProd = τ
  | 0, .nil _ _ => by rfl
  | k + 1, .snoc prev a s' o' => by
      simp only [POMDPTrace.toProd, POMDPTrace.ofProd]
      rw [Fin.init_snoc, Fin.init_snoc, Fin.init_snoc, Fin.snoc_last, Fin.snoc_last,
        Fin.snoc_last, POMDPTrace.ofProd_toProd prev]

private lemma POMDPTrace.toProd_ofProd {S : Type u} {A : Type v} {O : Type w} :
    ∀ (k : ℕ) (p : (Fin (k + 1) → S) × (Fin (k + 1) → O) × (Fin k → A)),
      (POMDPTrace.ofProd k p).toProd = p
  | 0, (s, o, a) => by
      simp only [POMDPTrace.ofProd, POMDPTrace.toProd]
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · ext i; rw [Fin.eq_zero i]
      · ext i; rw [Fin.eq_zero i]
      · ext i; exact Fin.elim0 i
  | k + 1, (s, o, a) => by
      simp only [POMDPTrace.ofProd, POMDPTrace.toProd, POMDPTrace.toProd_ofProd k]
      refine Prod.ext (Fin.snoc_init_self s) (Prod.ext (Fin.snoc_init_self o) ?_)
      exact Fin.snoc_init_self a

/-- Explicit equivalence between `POMDPTrace S A O k` and
`(Fin (k + 1) → S) × (Fin (k + 1) → O) × (Fin k → A)`. -/
def pomdpTraceEquiv (S : Type u) (A : Type v) (O : Type w) (k : ℕ) :
    POMDPTrace S A O k ≃ (Fin (k + 1) → S) × (Fin (k + 1) → O) × (Fin k → A) where
  toFun := POMDPTrace.toProd
  invFun := POMDPTrace.ofProd k
  left_inv := POMDPTrace.ofProd_toProd
  right_inv := POMDPTrace.toProd_ofProd k

/-- Evaluation of `pomdpTraceEquiv` equals `POMDPTrace.toProd`. -/
@[simp, grind =]
lemma pomdpTraceEquiv_apply {S : Type u} {A : Type v} {O : Type w} (k : ℕ)
    (τ : POMDPTrace S A O k) :
    pomdpTraceEquiv S A O k τ = τ.toProd := by rfl

/-- Evaluation of `(pomdpTraceEquiv _ _ _ k).symm` equals `POMDPTrace.ofProd k`. -/
@[simp, grind =]
lemma pomdpTraceEquiv_symm_apply {S : Type u} {A : Type v} {O : Type w} (k : ℕ)
    (p : (Fin (k + 1) → S) × (Fin (k + 1) → O) × (Fin k → A)) :
    (pomdpTraceEquiv S A O k).symm p = POMDPTrace.ofProd k p := by rfl

private lemma obsActPrefix_eq_obsActHistoryAt {S : Type u} {A : Type v} {O : Type w} :
    ∀ {k : ℕ} (τ : POMDPTrace S A O k),
      τ.obsActPrefix = obsActHistoryAt le_rfl τ.toProd.2.1 τ.toProd.2.2
  | 0, .nil _ _ => by rfl
  | k + 1, .snoc prev a s' o' => by
      simp only [POMDPTrace.obsActPrefix_snoc, POMDPTrace.toProd]
      rw [obsActHistoryAt_succ,
        obsActHistoryAt_snoc (le_rfl : k ≤ k) prev.toProd.2.1 o' prev.toProd.2.2 a,
        ← obsActPrefix_eq_obsActHistoryAt prev,
        fin_snoc_last_eq prev.toProd.2.2 a, fin_snoc_last_eq prev.toProd.2.1 o']

private lemma lastState_eq_toProd_last {S : Type u} {A : Type v} {O : Type w} :
    ∀ {k : ℕ} (τ : POMDPTrace S A O k), τ.lastState = τ.toProd.1 (Fin.last k)
  | 0, .nil _ _ => by rfl
  | _ + 1, .snoc prev _ s' _ =>
      (Fin.snoc_last (α := fun _ ↦ S) s' prev.toProd.1).symm

/-- Inductive MDP trajectory $(s_{0:k}, a_{0:k-1})$ up to horizon $k$. -/
inductive MDPTrace (S : Type u) (A : Type v) : ℕ → Type (max u v) where
  /-- Initial state $s_0$ at step $t = 0$. -/
  | nil : S → MDPTrace S A 0
  /-- Append action $a_k$ and next state $s_{k+1}$. -/
  | snoc {k : ℕ} : MDPTrace S A k → A → S → MDPTrace S A (k + 1)

/-- Terminal state $s_k$ of an `MDPTrace`. -/
def MDPTrace.lastState {S : Type u} {A : Type v} : ∀ {k : ℕ}, MDPTrace S A k → S
  | 0, .nil s₀ => s₀
  | _ + 1, .snoc _ _ s' => s'

/-- Evaluating `MDPTrace.lastState` at `k = 0`. -/
@[simp, grind =]
lemma MDPTrace.lastState_nil {S : Type u} {A : Type v} (s₀ : S) :
    MDPTrace.lastState (A := A) (.nil s₀) = s₀ := by rfl

/-- Evaluating `MDPTrace.lastState` at `k + 1`. -/
@[simp, grind =]
lemma MDPTrace.lastState_snoc {S : Type u} {A : Type v} {k : ℕ}
    (prev : MDPTrace S A k) (a : A) (s' : S) :
    MDPTrace.lastState (.snoc prev a s') = s' := by rfl

/-- Convert an `MDPTrace` to tuple coordinates `(Fin (k + 1) → S) × (Fin k → A)`. -/
def MDPTrace.toProd {S : Type u} {A : Type v} :
    ∀ {k : ℕ}, MDPTrace S A k → (Fin (k + 1) → S) × (Fin k → A)
  | 0, .nil s₀ => (fun _ ↦ s₀, Fin.elim0)
  | _ + 1, .snoc prev a s' =>
      let p := prev.toProd
      (Fin.snoc p.1 s', Fin.snoc p.2 a)

/-- Unfolding of `MDPTrace.toProd` at step `0`. -/
@[simp, grind =]
lemma MDPTrace.toProd_nil {S : Type u} {A : Type v} (s₀ : S) :
    (MDPTrace.nil (A := A) s₀).toProd = (fun _ ↦ s₀, Fin.elim0) := by rfl

/-- Unfolding of `MDPTrace.toProd` at step `k + 1`. -/
@[simp, grind =]
lemma MDPTrace.toProd_snoc {S : Type u} {A : Type v} {k : ℕ}
    (prev : MDPTrace S A k) (a : A) (s' : S) :
    (MDPTrace.snoc prev a s').toProd = (Fin.snoc prev.toProd.1 s', Fin.snoc prev.toProd.2 a) := by
  rfl

/-- Construct an `MDPTrace` from `(Fin (k + 1) → S) × (Fin k → A)`. -/
def MDPTrace.ofProd {S : Type u} {A : Type v} :
    ∀ (k : ℕ), (Fin (k + 1) → S) × (Fin k → A) → MDPTrace S A k
  | 0, (s, _) => .nil (s 0)
  | k + 1, (s, a) =>
      .snoc (MDPTrace.ofProd k (Fin.init s, Fin.init a)) (a (Fin.last k)) (s (Fin.last (k + 1)))

/-- Unfolding of `MDPTrace.ofProd` at step `0`. -/
@[simp, grind =]
lemma MDPTrace.ofProd_zero {S : Type u} {A : Type v} (p : (Fin 1 → S) × (Fin 0 → A)) :
    MDPTrace.ofProd 0 p = .nil (p.1 0) := by rfl

/-- Unfolding of `MDPTrace.ofProd` at step `k + 1`. -/
@[simp, grind =]
lemma MDPTrace.ofProd_succ {S : Type u} {A : Type v} (k : ℕ)
    (p : (Fin (k + 2) → S) × (Fin (k + 1) → A)) :
    MDPTrace.ofProd (k + 1) p =
      .snoc (MDPTrace.ofProd k (Fin.init p.1, Fin.init p.2))
        (p.2 (Fin.last k)) (p.1 (Fin.last (k + 1))) := by rfl

private lemma MDPTrace.ofProd_toProd {S : Type u} {A : Type v} :
    ∀ {k : ℕ} (τ : MDPTrace S A k), MDPTrace.ofProd k τ.toProd = τ
  | 0, .nil _ => by rfl
  | k + 1, .snoc prev a s' => by
      simp only [MDPTrace.toProd, MDPTrace.ofProd]
      rw [Fin.init_snoc, Fin.init_snoc, Fin.snoc_last, Fin.snoc_last,
        MDPTrace.ofProd_toProd prev]

private lemma MDPTrace.toProd_ofProd {S : Type u} {A : Type v} :
    ∀ (k : ℕ) (p : (Fin (k + 1) → S) × (Fin k → A)), (MDPTrace.ofProd k p).toProd = p
  | 0, (s, a) => by
      simp only [MDPTrace.ofProd, MDPTrace.toProd]
      refine Prod.ext ?_ ?_
      · ext i; rw [Fin.eq_zero i]
      · ext i; exact Fin.elim0 i
  | k + 1, (s, a) => by
      simp only [MDPTrace.ofProd, MDPTrace.toProd, MDPTrace.toProd_ofProd k]
      exact Prod.ext (Fin.snoc_init_self s) (Fin.snoc_init_self a)

/-- Equivalence between `MDPTrace S A k` and `(Fin (k + 1) → S) × (Fin k → A)`. -/
def mdpTraceEquiv (S : Type u) (A : Type v) (k : ℕ) :
    MDPTrace S A k ≃ (Fin (k + 1) → S) × (Fin k → A) where
  toFun := MDPTrace.toProd
  invFun := MDPTrace.ofProd k
  left_inv := MDPTrace.ofProd_toProd
  right_inv := MDPTrace.toProd_ofProd k

/-- Evaluation of `mdpTraceEquiv`. -/
@[simp, grind =]
lemma mdpTraceEquiv_apply {S : Type u} {A : Type v} (k : ℕ) (τ : MDPTrace S A k) :
    mdpTraceEquiv S A k τ = τ.toProd := by rfl

/-- Evaluation of `(mdpTraceEquiv _ _ k).symm`. -/
@[simp, grind =]
lemma mdpTraceEquiv_symm_apply {S : Type u} {A : Type v} (k : ℕ)
    (p : (Fin (k + 1) → S) × (Fin k → A)) :
    (mdpTraceEquiv S A k).symm p = MDPTrace.ofProd k p := by rfl

/-- Forget observations in a `POMDPTrace` to obtain an `MDPTrace`. -/
def POMDPTrace.forgetObs {S : Type u} {A : Type v} {O : Type w} :
    ∀ {k : ℕ}, POMDPTrace S A O k → MDPTrace S A k
  | 0, .nil s₀ _ => .nil s₀
  | _ + 1, .snoc prev a s' _ => .snoc prev.forgetObs a s'

/-- Unfolding of `POMDPTrace.forgetObs` at step `0`. -/
@[simp, grind =]
lemma POMDPTrace.forgetObs_nil {S : Type u} {A : Type v} {O : Type w} (s₀ : S) (o₀ : O) :
    POMDPTrace.forgetObs (A := A) (.nil s₀ o₀) = .nil s₀ := by rfl

/-- Unfolding of `POMDPTrace.forgetObs` at step `k + 1`. -/
@[simp, grind =]
lemma POMDPTrace.forgetObs_snoc {S : Type u} {A : Type v} {O : Type w} {k : ℕ}
    (prev : POMDPTrace S A O k) (a : A) (s' : S) (o' : O) :
    POMDPTrace.forgetObs (.snoc prev a s' o') = .snoc prev.forgetObs a s' := by rfl

end Traces

/-! ### 3. POMDP Joint Trajectory PMF and Product Likelihood -/

section POMDPDistribution

/-- Inductive joint trajectory `PMF` for a `FiniteHorizonPOMDP` under `ObsActHistoryPolicy`. -/
def FiniteHorizonPOMDP.tracePMF {S : Type u} {A : Type v} {O : Type w}
    (M : FiniteHorizonPOMDP S A O) (π : ObsActHistoryPolicy O A) :
    ∀ k : ℕ, PMF (POMDPTrace S A O k)
  | 0 => M.initDist.bind fun s₀ ↦ (M.obsKernel s₀).map fun o₀ ↦ .nil s₀ o₀
  | k + 1 => (M.tracePMF π k).bind fun prev ↦
      (π k prev.obsActPrefix).bind fun a ↦
        (M.transition prev.lastState a).bind fun s' ↦
          (M.obsKernel s').map fun o' ↦ .snoc prev a s' o'

/-- Base case of `FiniteHorizonPOMDP.tracePMF` at horizon `0`. -/
@[simp, grind =]
lemma FiniteHorizonPOMDP.tracePMF_zero {S : Type u} {A : Type v} {O : Type w}
    (M : FiniteHorizonPOMDP S A O) (π : ObsActHistoryPolicy O A) :
    M.tracePMF π 0 = M.initDist.bind fun s₀ ↦ (M.obsKernel s₀).map fun o₀ ↦ .nil s₀ o₀ := by
  rfl

/-- Step recursion of `FiniteHorizonPOMDP.tracePMF` at horizon `k + 1`. -/
lemma FiniteHorizonPOMDP.tracePMF_succ {S : Type u} {A : Type v} {O : Type w}
    (M : FiniteHorizonPOMDP S A O) (π : ObsActHistoryPolicy O A) (k : ℕ) :
    M.tracePMF π (k + 1) = (M.tracePMF π k).bind fun prev ↦
      (π k prev.obsActPrefix).bind fun a ↦
        (M.transition prev.lastState a).bind fun s' ↦
          (M.obsKernel s').map fun o' ↦ .snoc prev a s' o' := by rfl

private lemma FiniteHorizonPOMDP.tracePMF_zero_apply {S : Type u} {A : Type v} {O : Type w}
    (M : FiniteHorizonPOMDP S A O) (π : ObsActHistoryPolicy O A) (s₀ : S) (o₀ : O) :
    M.tracePMF π 0 (.nil s₀ o₀) = M.initDist s₀ * M.obsKernel s₀ o₀ := by
  classical
  rw [tracePMF_zero, PMF.bind_apply, tsum_eq_single s₀]
  · rw [PMF.map_apply, tsum_eq_single o₀]
    · simp
    · intro o ho; simp [ho.symm]
  · intro s hs
    have hz : ((M.obsKernel s).map fun o ↦ POMDPTrace.nil (A := A) s o) (.nil s₀ o₀) = 0 := by
      rw [PMF.map_apply]
      refine (tsum_congr fun o ↦ ite_eq_right fun h ↦ ?_).trans tsum_zero
      cases h
      exact absurd rfl hs
    rw [hz, mul_zero]

private lemma FiniteHorizonPOMDP.tracePMF_succ_apply {S : Type u} {A : Type v} {O : Type w}
    (M : FiniteHorizonPOMDP S A O) (π : ObsActHistoryPolicy O A) (k : ℕ)
    (prev : POMDPTrace S A O k) (a : A) (s' : S) (o' : O) :
    M.tracePMF π (k + 1) (.snoc prev a s' o') =
      M.tracePMF π k prev * π k prev.obsActPrefix a *
        M.transition prev.lastState a s' * M.obsKernel s' o' := by
  classical
  rw [tracePMF_succ, PMF.bind_apply, tsum_eq_single prev]
  · rw [PMF.bind_apply, tsum_eq_single a]
    · rw [PMF.bind_apply, tsum_eq_single s']
      · rw [PMF.map_apply, tsum_eq_single o']
        · simp [mul_assoc]
        · intro o ho; simp [ho.symm]
      · intro u hu
        have hz : ((M.obsKernel u).map fun o ↦ POMDPTrace.snoc prev a u o)
            (.snoc prev a s' o') = 0 := by
          rw [PMF.map_apply]
          refine (tsum_congr fun o ↦ ite_eq_right fun h ↦ ?_).trans tsum_zero
          cases h
          exact absurd rfl hu
        rw [hz, mul_zero]
    · intro b hb
      have hz : ((M.transition prev.lastState b).bind fun u ↦
          (M.obsKernel u).map fun o ↦ POMDPTrace.snoc prev b u o) (.snoc prev a s' o') = 0 := by
        rw [PMF.bind_apply]
        refine (tsum_congr fun u ↦ ?_).trans tsum_zero
        have h2 : ((M.obsKernel u).map fun o ↦ POMDPTrace.snoc prev b u o)
            (.snoc prev a s' o') = 0 := by
          rw [PMF.map_apply]
          refine (tsum_congr fun o ↦ ite_eq_right fun h ↦ ?_).trans tsum_zero
          cases h
          exact absurd rfl hb
        rw [h2, mul_zero]
      rw [hz, mul_zero]
  · intro q hq
    have hz : ((π k q.obsActPrefix).bind fun b ↦ (M.transition q.lastState b).bind fun u ↦
        (M.obsKernel u).map fun o ↦ POMDPTrace.snoc q b u o) (.snoc prev a s' o') = 0 := by
      rw [PMF.bind_apply]
      refine (tsum_congr fun b ↦ ?_).trans tsum_zero
      have h1 : ((M.transition q.lastState b).bind fun u ↦
          (M.obsKernel u).map fun o ↦ POMDPTrace.snoc q b u o) (.snoc prev a s' o') = 0 := by
        rw [PMF.bind_apply]
        refine (tsum_congr fun u ↦ ?_).trans tsum_zero
        have h2 : ((M.obsKernel u).map fun o ↦ POMDPTrace.snoc q b u o)
            (.snoc prev a s' o') = 0 := by
          rw [PMF.map_apply]
          refine (tsum_congr fun o ↦ ite_eq_right fun h ↦ ?_).trans tsum_zero
          cases h
          exact absurd rfl hq
        rw [h2, mul_zero]
      rw [h1, mul_zero]
    rw [hz, mul_zero]

/-- Joint trajectory `PMF` over `(Fin (H + 1) → S) × (Fin (H + 1) → O) × (Fin H → A)` for a
`FiniteHorizonPOMDP` of horizon `H` under causal history policy `π`. -/
def FiniteHorizonPOMDP.trajPMF {S : Type u} {A : Type v} {O : Type w}
    (M : FiniteHorizonPOMDP S A O) (π : ObsActHistoryPolicy O A) (H : ℕ) :
    PMF ((Fin (H + 1) → S) × (Fin (H + 1) → O) × (Fin H → A)) :=
  (M.tracePMF π H).map POMDPTrace.toProd

/-- Definitional unfolding of `FiniteHorizonPOMDP.trajPMF`. -/
lemma FiniteHorizonPOMDP.trajPMF_def {S : Type u} {A : Type v} {O : Type w}
    (M : FiniteHorizonPOMDP S A O) (π : ObsActHistoryPolicy O A) (H : ℕ) :
    M.trajPMF π H = (M.tracePMF π H).map POMDPTrace.toProd := by rfl

private lemma FiniteHorizonPOMDP.tracePMF_apply_prod {S : Type u} {A : Type v} {O : Type w}
    (M : FiniteHorizonPOMDP S A O) (π : ObsActHistoryPolicy O A) :
    ∀ {k : ℕ} (τ : POMDPTrace S A O k),
      M.tracePMF π k τ =
        M.initDist (τ.toProd.1 0) * M.obsKernel (τ.toProd.1 0) (τ.toProd.2.1 0) *
          ∏ t : Fin k,
            π t.1 (obsActHistoryAt (Nat.le_of_lt t.2) τ.toProd.2.1 τ.toProd.2.2)
              (τ.toProd.2.2 t) *
            M.transition (τ.toProd.1 t.castSucc) (τ.toProd.2.2 t) (τ.toProd.1 t.succ) *
            M.obsKernel (τ.toProd.1 t.succ) (τ.toProd.2.1 t.succ)
  | 0, .nil s₀ o₀ => by
      rw [FiniteHorizonPOMDP.tracePMF_zero_apply]
      simp [POMDPTrace.toProd]
  | k + 1, .snoc prev a s' o' => by
      rw [FiniteHorizonPOMDP.tracePMF_succ_apply,
        FiniteHorizonPOMDP.tracePMF_apply_prod M π prev]
      rw [Fin.prod_univ_castSucc]
      simp only [POMDPTrace.toProd, Fin.val_castSucc, Fin.val_last]
      have h0s := fin_snoc_zero prev.toProd.1 s'
      have h0o := fin_snoc_zero prev.toProd.2.1 o'
      have hterm :
          π k (obsActHistoryAt (Nat.le_of_lt (Nat.lt_succ_self k))
              (Fin.snoc (α := fun _ ↦ O) prev.toProd.2.1 o')
              (Fin.snoc (α := fun _ ↦ A) prev.toProd.2.2 a))
              (Fin.snoc (α := fun _ ↦ A) prev.toProd.2.2 a (Fin.last k)) *
            M.transition (Fin.snoc (α := fun _ ↦ S) prev.toProd.1 s' (Fin.last k).castSucc)
              (Fin.snoc (α := fun _ ↦ A) prev.toProd.2.2 a (Fin.last k))
              (Fin.snoc (α := fun _ ↦ S) prev.toProd.1 s' (Fin.last k).succ) *
            M.obsKernel (Fin.snoc (α := fun _ ↦ S) prev.toProd.1 s' (Fin.last k).succ)
              (Fin.snoc (α := fun _ ↦ O) prev.toProd.2.1 o' (Fin.last k).succ) =
          π k prev.obsActPrefix a * M.transition prev.lastState a s' * M.obsKernel s' o' := by
        rw [obsActHistoryAt_snoc le_rfl, ← obsActPrefix_eq_obsActHistoryAt, Fin.snoc_last,
          Fin.snoc_castSucc, ← lastState_eq_toProd_last, Fin.succ_last,
          Fin.snoc_last, Fin.snoc_last]
      have hprod :
          (∏ t : Fin k,
            π t.1 (obsActHistoryAt (Nat.le_of_lt t.castSucc.2)
              (Fin.snoc (α := fun _ ↦ O) prev.toProd.2.1 o')
              (Fin.snoc (α := fun _ ↦ A) prev.toProd.2.2 a))
              (Fin.snoc (α := fun _ ↦ A) prev.toProd.2.2 a t.castSucc) *
            M.transition (Fin.snoc (α := fun _ ↦ S) prev.toProd.1 s' t.castSucc.castSucc)
              (Fin.snoc (α := fun _ ↦ A) prev.toProd.2.2 a t.castSucc)
              (Fin.snoc (α := fun _ ↦ S) prev.toProd.1 s' t.castSucc.succ) *
            M.obsKernel (Fin.snoc (α := fun _ ↦ S) prev.toProd.1 s' t.castSucc.succ)
              (Fin.snoc (α := fun _ ↦ O) prev.toProd.2.1 o' t.castSucc.succ)) =
          ∏ t : Fin k,
            π t.1 (obsActHistoryAt (Nat.le_of_lt t.2) prev.toProd.2.1 prev.toProd.2.2)
              (prev.toProd.2.2 t) *
            M.transition (prev.toProd.1 t.castSucc) (prev.toProd.2.2 t) (prev.toProd.1 t.succ) *
            M.obsKernel (prev.toProd.1 t.succ) (prev.toProd.2.1 t.succ) := by
        refine Finset.prod_congr rfl fun t _ ↦ ?_
        rw [obsActHistoryAt_snoc (Nat.le_of_lt t.2), Fin.snoc_castSucc,
          Fin.snoc_castSucc, Fin.succ_castSucc, Fin.snoc_castSucc,
          Fin.snoc_castSucc]
      rw [h0s, h0o, hprod, hterm]
      ring

/-- Exact `ℝ≥0∞` product likelihood formula for `FiniteHorizonPOMDP.trajPMF`:
$P(s_{0:H}, o_{0:H}, a_{0:H-1}) = P(s_0)\,P(o_0 \mid s_0) \prod_{t=0}^{H-1}
\pi_t(a_t \mid o_{0:t}, a_{0:t-1})\,P(s_{t+1} \mid s_t, a_t)\,P(o_{t+1} \mid s_{t+1})$. -/
theorem FiniteHorizonPOMDP.trajPMF_apply {S : Type u} {A : Type v} {O : Type w}
    (M : FiniteHorizonPOMDP S A O) (π : ObsActHistoryPolicy O A) (H : ℕ)
    (s : Fin (H + 1) → S) (o : Fin (H + 1) → O) (a : Fin H → A) :
    M.trajPMF π H (s, o, a) =
      M.initDist (s 0) * M.obsKernel (s 0) (o 0) *
        ∏ t : Fin H,
          π t.1 (obsActHistoryAt (Nat.le_of_lt t.2) o a) (a t) *
          M.transition (s t.castSucc) (a t) (s t.succ) *
          M.obsKernel (s t.succ) (o t.succ) := by
  classical
  have heq : M.trajPMF π H (s, o, a) = M.tracePMF π H (POMDPTrace.ofProd H (s, o, a)) := by
    rw [trajPMF_def, PMF.map_apply, tsum_eq_single (POMDPTrace.ofProd H (s, o, a))]
    · simp [POMDPTrace.toProd_ofProd]
    · intro τ hτ
      exact ite_eq_right fun h ↦
        absurd ((congrArg (POMDPTrace.ofProd H) h).trans (POMDPTrace.ofProd_toProd τ)).symm hτ
  rw [heq, tracePMF_apply_prod, POMDPTrace.toProd_ofProd]

/-- Real-valued exact product likelihood formula for `FiniteHorizonPOMDP.trajPMF`. -/
theorem FiniteHorizonPOMDP.toReal_trajPMF_apply {S : Type u} {A : Type v} {O : Type w}
    (M : FiniteHorizonPOMDP S A O) (π : ObsActHistoryPolicy O A) (H : ℕ)
    (s : Fin (H + 1) → S) (o : Fin (H + 1) → O) (a : Fin H → A) :
    (M.trajPMF π H (s, o, a)).toReal =
      (M.initDist (s 0)).toReal * (M.obsKernel (s 0) (o 0)).toReal *
        ∏ t : Fin H,
          (π t.1 (obsActHistoryAt (Nat.le_of_lt t.2) o a) (a t)).toReal *
          (M.transition (s t.castSucc) (a t) (s t.succ)).toReal *
          (M.obsKernel (s t.succ) (o t.succ)).toReal := by
  rw [trajPMF_apply, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_prod]
  refine congrArg _ (Finset.prod_congr rfl fun t _ ↦ ?_)
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul]

/-- Inductive joint trajectory `PMF` over `POMDPTrace` for action-conditioned observations
(`FiniteHorizonActPOMDP`). -/
def FiniteHorizonActPOMDP.tracePMF {S : Type u} {A : Type v} {O : Type w}
    (M : FiniteHorizonActPOMDP S A O) (π : ObsActHistoryPolicy O A) :
    ∀ k : ℕ, PMF (POMDPTrace S A O k)
  | 0 => M.initDist.bind fun s₀ ↦ (M.initObs s₀).map fun o₀ ↦ .nil s₀ o₀
  | k + 1 => (M.tracePMF π k).bind fun prev ↦
      (π k prev.obsActPrefix).bind fun a ↦
        (M.transition prev.lastState a).bind fun s' ↦
          (M.obsKernel s' a).map fun o' ↦ .snoc prev a s' o'

/-- Base case of `FiniteHorizonActPOMDP.tracePMF` at horizon `0`. -/
@[simp, grind =]
lemma FiniteHorizonActPOMDP.tracePMF_zero {S : Type u} {A : Type v} {O : Type w}
    (M : FiniteHorizonActPOMDP S A O) (π : ObsActHistoryPolicy O A) :
    M.tracePMF π 0 = M.initDist.bind fun s₀ ↦ (M.initObs s₀).map fun o₀ ↦ .nil s₀ o₀ := by rfl

/-- Step recursion of `FiniteHorizonActPOMDP.tracePMF` at horizon `k + 1`. -/
lemma FiniteHorizonActPOMDP.tracePMF_succ {S : Type u} {A : Type v} {O : Type w}
    (M : FiniteHorizonActPOMDP S A O) (π : ObsActHistoryPolicy O A) (k : ℕ) :
    M.tracePMF π (k + 1) = (M.tracePMF π k).bind fun prev ↦
      (π k prev.obsActPrefix).bind fun a ↦
        (M.transition prev.lastState a).bind fun s' ↦
          (M.obsKernel s' a).map fun o' ↦ .snoc prev a s' o' := by rfl

/-- Joint trajectory `PMF` over `(Fin (H + 1) → S) × (Fin (H + 1) → O) × (Fin H → A)` for
`FiniteHorizonActPOMDP`. -/
def FiniteHorizonActPOMDP.trajPMF {S : Type u} {A : Type v} {O : Type w}
    (M : FiniteHorizonActPOMDP S A O) (π : ObsActHistoryPolicy O A) (H : ℕ) :
    PMF ((Fin (H + 1) → S) × (Fin (H + 1) → O) × (Fin H → A)) :=
  (M.tracePMF π H).map POMDPTrace.toProd

/-- Definitional unfolding of `FiniteHorizonActPOMDP.trajPMF`. -/
lemma FiniteHorizonActPOMDP.trajPMF_def {S : Type u} {A : Type v} {O : Type w}
    (M : FiniteHorizonActPOMDP S A O) (π : ObsActHistoryPolicy O A) (H : ℕ) :
    M.trajPMF π H = (M.tracePMF π H).map POMDPTrace.toProd := by rfl

private lemma FiniteHorizonActPOMDP.tracePMF_zero_apply {S : Type u} {A : Type v} {O : Type w}
    (M : FiniteHorizonActPOMDP S A O) (π : ObsActHistoryPolicy O A) (s₀ : S) (o₀ : O) :
    M.tracePMF π 0 (.nil s₀ o₀) = M.initDist s₀ * M.initObs s₀ o₀ := by
  classical
  change (M.initDist.bind fun s ↦ (M.initObs s).map fun o ↦ POMDPTrace.nil (A := A) s o)
      (.nil s₀ o₀) = M.initDist s₀ * M.initObs s₀ o₀
  rw [PMF.bind_apply, tsum_eq_single s₀]
  · rw [PMF.map_apply, tsum_eq_single o₀]
    · simp
    · intro o ho; simp [ho.symm]
  · intro s hs
    have hz : ((M.initObs s).map fun o ↦ POMDPTrace.nil (A := A) s o) (.nil s₀ o₀) = 0 := by
      rw [PMF.map_apply]
      refine (tsum_congr fun o ↦ ite_eq_right fun h ↦ ?_).trans tsum_zero
      cases h
      exact absurd rfl hs
    rw [hz, mul_zero]

private lemma FiniteHorizonActPOMDP.tracePMF_succ_apply {S : Type u} {A : Type v} {O : Type w}
    (M : FiniteHorizonActPOMDP S A O) (π : ObsActHistoryPolicy O A) (k : ℕ)
    (prev : POMDPTrace S A O k) (a : A) (s' : S) (o' : O) :
    M.tracePMF π (k + 1) (.snoc prev a s' o') =
      M.tracePMF π k prev * π k prev.obsActPrefix a *
        M.transition prev.lastState a s' * M.obsKernel s' a o' := by
  classical
  change ((M.tracePMF π k).bind fun q ↦ (π k q.obsActPrefix).bind fun b ↦
      (M.transition q.lastState b).bind fun u ↦ (M.obsKernel u b).map fun o ↦
        POMDPTrace.snoc q b u o) (.snoc prev a s' o') = _
  rw [PMF.bind_apply, tsum_eq_single prev]
  · rw [PMF.bind_apply, tsum_eq_single a]
    · rw [PMF.bind_apply, tsum_eq_single s']
      · rw [PMF.map_apply, tsum_eq_single o']
        · simp [mul_assoc]
        · intro o ho; simp [ho.symm]
      · intro u hu
        have hz : ((M.obsKernel u a).map fun o ↦ POMDPTrace.snoc prev a u o)
            (.snoc prev a s' o') = 0 := by
          rw [PMF.map_apply]
          refine (tsum_congr fun o ↦ ite_eq_right fun h ↦ ?_).trans tsum_zero
          cases h
          exact absurd rfl hu
        rw [hz, mul_zero]
    · intro b hb
      have hz : ((M.transition prev.lastState b).bind fun u ↦
          (M.obsKernel u b).map fun o ↦ POMDPTrace.snoc prev b u o) (.snoc prev a s' o') = 0 := by
        rw [PMF.bind_apply]
        refine (tsum_congr fun u ↦ ?_).trans tsum_zero
        have h2 : ((M.obsKernel u b).map fun o ↦ POMDPTrace.snoc prev b u o)
            (.snoc prev a s' o') = 0 := by
          rw [PMF.map_apply]
          refine (tsum_congr fun o ↦ ite_eq_right fun h ↦ ?_).trans tsum_zero
          cases h
          exact absurd rfl hb
        rw [h2, mul_zero]
      rw [hz, mul_zero]
  · intro q hq
    have hz : ((π k q.obsActPrefix).bind fun b ↦ (M.transition q.lastState b).bind fun u ↦
        (M.obsKernel u b).map fun o ↦ POMDPTrace.snoc q b u o) (.snoc prev a s' o') = 0 := by
      rw [PMF.bind_apply]
      refine (tsum_congr fun b ↦ ?_).trans tsum_zero
      have h1 : ((M.transition q.lastState b).bind fun u ↦
          (M.obsKernel u b).map fun o ↦ POMDPTrace.snoc q b u o) (.snoc prev a s' o') = 0 := by
        rw [PMF.bind_apply]
        refine (tsum_congr fun u ↦ ?_).trans tsum_zero
        have h2 : ((M.obsKernel u b).map fun o ↦ POMDPTrace.snoc q b u o)
            (.snoc prev a s' o') = 0 := by
          rw [PMF.map_apply]
          refine (tsum_congr fun o ↦ ite_eq_right fun h ↦ ?_).trans tsum_zero
          cases h
          exact absurd rfl hq
        rw [h2, mul_zero]
      rw [h1, mul_zero]
    rw [hz, mul_zero]

private lemma FiniteHorizonActPOMDP.tracePMF_apply_prod {S : Type u} {A : Type v} {O : Type w}
    (M : FiniteHorizonActPOMDP S A O) (π : ObsActHistoryPolicy O A) :
    ∀ {k : ℕ} (τ : POMDPTrace S A O k),
      M.tracePMF π k τ =
        M.initDist (τ.toProd.1 0) * M.initObs (τ.toProd.1 0) (τ.toProd.2.1 0) *
          ∏ t : Fin k,
            π t.1 (obsActHistoryAt (Nat.le_of_lt t.2) τ.toProd.2.1 τ.toProd.2.2)
              (τ.toProd.2.2 t) *
            M.transition (τ.toProd.1 t.castSucc) (τ.toProd.2.2 t) (τ.toProd.1 t.succ) *
            M.obsKernel (τ.toProd.1 t.succ) (τ.toProd.2.2 t) (τ.toProd.2.1 t.succ)
  | 0, .nil s₀ o₀ => by
      rw [FiniteHorizonActPOMDP.tracePMF_zero_apply]
      simp [POMDPTrace.toProd]
  | k + 1, .snoc prev a s' o' => by
      rw [FiniteHorizonActPOMDP.tracePMF_succ_apply,
        FiniteHorizonActPOMDP.tracePMF_apply_prod M π prev]
      rw [Fin.prod_univ_castSucc]
      simp only [POMDPTrace.toProd, Fin.val_castSucc, Fin.val_last]
      have h0s := fin_snoc_zero prev.toProd.1 s'
      have h0o := fin_snoc_zero prev.toProd.2.1 o'
      have hterm :
          π k (obsActHistoryAt (Nat.le_of_lt (Nat.lt_succ_self k))
              (Fin.snoc (α := fun _ ↦ O) prev.toProd.2.1 o')
              (Fin.snoc (α := fun _ ↦ A) prev.toProd.2.2 a))
              (Fin.snoc (α := fun _ ↦ A) prev.toProd.2.2 a (Fin.last k)) *
            M.transition (Fin.snoc (α := fun _ ↦ S) prev.toProd.1 s' (Fin.last k).castSucc)
              (Fin.snoc (α := fun _ ↦ A) prev.toProd.2.2 a (Fin.last k))
              (Fin.snoc (α := fun _ ↦ S) prev.toProd.1 s' (Fin.last k).succ) *
            M.obsKernel (Fin.snoc (α := fun _ ↦ S) prev.toProd.1 s' (Fin.last k).succ)
              (Fin.snoc (α := fun _ ↦ A) prev.toProd.2.2 a (Fin.last k))
              (Fin.snoc (α := fun _ ↦ O) prev.toProd.2.1 o' (Fin.last k).succ) =
          π k prev.obsActPrefix a * M.transition prev.lastState a s' * M.obsKernel s' a o' := by
        rw [obsActHistoryAt_snoc le_rfl, ← obsActPrefix_eq_obsActHistoryAt, Fin.snoc_last,
          Fin.snoc_castSucc, ← lastState_eq_toProd_last, Fin.succ_last,
          Fin.snoc_last, Fin.snoc_last]
      have hprod :
          (∏ t : Fin k,
            π t.1 (obsActHistoryAt (Nat.le_of_lt t.castSucc.2)
              (Fin.snoc (α := fun _ ↦ O) prev.toProd.2.1 o')
              (Fin.snoc (α := fun _ ↦ A) prev.toProd.2.2 a))
              (Fin.snoc (α := fun _ ↦ A) prev.toProd.2.2 a t.castSucc) *
            M.transition (Fin.snoc (α := fun _ ↦ S) prev.toProd.1 s' t.castSucc.castSucc)
              (Fin.snoc (α := fun _ ↦ A) prev.toProd.2.2 a t.castSucc)
              (Fin.snoc (α := fun _ ↦ S) prev.toProd.1 s' t.castSucc.succ) *
            M.obsKernel (Fin.snoc (α := fun _ ↦ S) prev.toProd.1 s' t.castSucc.succ)
              (Fin.snoc (α := fun _ ↦ A) prev.toProd.2.2 a t.castSucc)
              (Fin.snoc (α := fun _ ↦ O) prev.toProd.2.1 o' t.castSucc.succ)) =
          ∏ t : Fin k,
            π t.1 (obsActHistoryAt (Nat.le_of_lt t.2) prev.toProd.2.1 prev.toProd.2.2)
              (prev.toProd.2.2 t) *
            M.transition (prev.toProd.1 t.castSucc) (prev.toProd.2.2 t) (prev.toProd.1 t.succ) *
            M.obsKernel (prev.toProd.1 t.succ) (prev.toProd.2.2 t) (prev.toProd.2.1 t.succ) := by
        refine Finset.prod_congr rfl fun t _ ↦ ?_
        rw [obsActHistoryAt_snoc (Nat.le_of_lt t.2), Fin.snoc_castSucc,
          Fin.snoc_castSucc, Fin.succ_castSucc, Fin.snoc_castSucc,
          Fin.snoc_castSucc]
      rw [h0s, h0o, hprod, hterm]
      ring

/-- Exact `ℝ≥0∞` product likelihood formula for `FiniteHorizonActPOMDP.trajPMF`. -/
theorem FiniteHorizonActPOMDP.trajPMF_apply {S : Type u} {A : Type v} {O : Type w}
    (M : FiniteHorizonActPOMDP S A O) (π : ObsActHistoryPolicy O A) (H : ℕ)
    (s : Fin (H + 1) → S) (o : Fin (H + 1) → O) (a : Fin H → A) :
    M.trajPMF π H (s, o, a) =
      M.initDist (s 0) * M.initObs (s 0) (o 0) *
        ∏ t : Fin H,
          π t.1 (obsActHistoryAt (Nat.le_of_lt t.2) o a) (a t) *
          M.transition (s t.castSucc) (a t) (s t.succ) *
          M.obsKernel (s t.succ) (a t) (o t.succ) := by
  classical
  have heq : M.trajPMF π H (s, o, a) = M.tracePMF π H (POMDPTrace.ofProd H (s, o, a)) := by
    rw [trajPMF_def, PMF.map_apply, tsum_eq_single (POMDPTrace.ofProd H (s, o, a))]
    · simp [POMDPTrace.toProd_ofProd]
    · intro τ hτ
      exact ite_eq_right fun h ↦
        absurd ((congrArg (POMDPTrace.ofProd H) h).trans (POMDPTrace.ofProd_toProd τ)).symm hτ
  rw [heq, tracePMF_apply_prod, POMDPTrace.toProd_ofProd]

/-- Real-valued exact product likelihood formula for `FiniteHorizonActPOMDP.trajPMF`. -/
theorem FiniteHorizonActPOMDP.toReal_trajPMF_apply {S : Type u} {A : Type v} {O : Type w}
    (M : FiniteHorizonActPOMDP S A O) (π : ObsActHistoryPolicy O A) (H : ℕ)
    (s : Fin (H + 1) → S) (o : Fin (H + 1) → O) (a : Fin H → A) :
    (M.trajPMF π H (s, o, a)).toReal =
      (M.initDist (s 0)).toReal * (M.initObs (s 0) (o 0)).toReal *
        ∏ t : Fin H,
          (π t.1 (obsActHistoryAt (Nat.le_of_lt t.2) o a) (a t)).toReal *
          (M.transition (s t.castSucc) (a t) (s t.succ)).toReal *
          (M.obsKernel (s t.succ) (a t) (o t.succ)).toReal := by
  rw [trajPMF_apply, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_prod]
  refine congrArg _ (Finset.prod_congr rfl fun t _ ↦ ?_)
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul]

end POMDPDistribution

/-! ### 4. Fully Observable MDP Trajectory Law and Specialization -/

section FullyObservableMDP

/-- Inductive MDP trajectory `PMF` over `MDPTrace S A k` for initial distribution `ρ`,
transition kernel `P`, and Markov policy `π : ℕ → S → PMF A`. -/
def mdpTracePMF {S : Type u} {A : Type v} (ρ : PMF S) (P : S → A → PMF S)
    (π : ℕ → S → PMF A) : ∀ k : ℕ, PMF (MDPTrace S A k)
  | 0 => ρ.map .nil
  | k + 1 => (mdpTracePMF ρ P π k).bind fun prev ↦
      (π k prev.lastState).bind fun a ↦
        (P prev.lastState a).map fun s' ↦ .snoc prev a s'

/-- Base case of `mdpTracePMF` at horizon `0`. -/
@[simp, grind =]
lemma mdpTracePMF_zero {S : Type u} {A : Type v} (ρ : PMF S) (P : S → A → PMF S)
    (π : ℕ → S → PMF A) : mdpTracePMF ρ P π 0 = ρ.map .nil := by rfl

/-- Step recursion of `mdpTracePMF` at horizon `k + 1`. -/
lemma mdpTracePMF_succ {S : Type u} {A : Type v} (ρ : PMF S) (P : S → A → PMF S)
    (π : ℕ → S → PMF A) (k : ℕ) :
    mdpTracePMF ρ P π (k + 1) = (mdpTracePMF ρ P π k).bind fun prev ↦
      (π k prev.lastState).bind fun a ↦
        (P prev.lastState a).map fun s' ↦ .snoc prev a s' := by rfl

private lemma mdpTracePMF_zero_apply {S : Type u} {A : Type v} (ρ : PMF S) (P : S → A → PMF S)
    (π : ℕ → S → PMF A) (s₀ : S) :
    mdpTracePMF ρ P π 0 (.nil s₀) = ρ s₀ := by
  classical
  rw [mdpTracePMF_zero, PMF.map_apply, tsum_eq_single s₀]
  · simp
  · intro s hs; exact ite_eq_right fun h ↦ by cases h; exact absurd rfl hs

private lemma mdpTracePMF_succ_apply {S : Type u} {A : Type v} (ρ : PMF S) (P : S → A → PMF S)
    (π : ℕ → S → PMF A) (k : ℕ) (prev : MDPTrace S A k) (a : A) (s' : S) :
    mdpTracePMF ρ P π (k + 1) (.snoc prev a s') =
      mdpTracePMF ρ P π k prev * π k prev.lastState a * P prev.lastState a s' := by
  classical
  rw [mdpTracePMF_succ, PMF.bind_apply, tsum_eq_single prev]
  · rw [PMF.bind_apply, tsum_eq_single a]
    · rw [PMF.map_apply, tsum_eq_single s']
      · simp [mul_assoc]
      · intro u hu; simp [hu.symm]
    · intro b hb
      have hz : ((P prev.lastState b).map fun u ↦ MDPTrace.snoc prev b u)
          (.snoc prev a s') = 0 := by
        rw [PMF.map_apply]
        refine (tsum_congr fun u ↦ ite_eq_right fun h ↦ ?_).trans tsum_zero
        cases h
        exact absurd rfl hb
      rw [hz, mul_zero]
  · intro q hq
    have hz : ((π k q.lastState).bind fun b ↦
        (P q.lastState b).map fun u ↦ MDPTrace.snoc q b u) (.snoc prev a s') = 0 := by
      rw [PMF.bind_apply]
      refine (tsum_congr fun b ↦ ?_).trans tsum_zero
      have h1 : ((P q.lastState b).map fun u ↦ MDPTrace.snoc q b u) (.snoc prev a s') = 0 := by
        rw [PMF.map_apply]
        refine (tsum_congr fun u ↦ ite_eq_right fun h ↦ ?_).trans tsum_zero
        cases h
        exact absurd rfl hq
      rw [h1, mul_zero]
    rw [hz, mul_zero]

/-- Joint MDP trajectory `PMF` over `(Fin (H + 1) → S) × (Fin H → A)` for horizon `H`:
$P(\tau) = P(s_0)\,\prod_{t=0}^{H-1} \pi_t(a_t \mid s_t)\,P(s_{t+1} \mid s_t, a_t)$. -/
def mdpTrajPMF {S : Type u} {A : Type v} (ρ : PMF S) (P : S → A → PMF S)
    (π : ℕ → S → PMF A) (H : ℕ) : PMF ((Fin (H + 1) → S) × (Fin H → A)) :=
  (mdpTracePMF ρ P π H).map MDPTrace.toProd

/-- Definitional unfolding of `mdpTrajPMF`. -/
lemma mdpTrajPMF_def {S : Type u} {A : Type v} (ρ : PMF S) (P : S → A → PMF S)
    (π : ℕ → S → PMF A) (H : ℕ) :
    mdpTrajPMF ρ P π H = (mdpTracePMF ρ P π H).map MDPTrace.toProd := by rfl

private lemma mdpTraceLastState_eq {S : Type u} {A : Type v} :
    ∀ {m : ℕ} (τ : MDPTrace S A m), τ.lastState = τ.toProd.1 (Fin.last m)
  | 0, .nil _ => by rfl
  | _ + 1, .snoc prev _ s' =>
      (Fin.snoc_last (α := fun _ ↦ S) s' prev.toProd.1).symm

private lemma mdpTracePMF_apply_prod {S : Type u} {A : Type v} (ρ : PMF S) (P : S → A → PMF S)
    (π : ℕ → S → PMF A) :
    ∀ {k : ℕ} (τ : MDPTrace S A k),
      mdpTracePMF ρ P π k τ =
        ρ (τ.toProd.1 0) * ∏ t : Fin k,
          π t.1 (τ.toProd.1 t.castSucc) (τ.toProd.2 t) *
          P (τ.toProd.1 t.castSucc) (τ.toProd.2 t) (τ.toProd.1 t.succ)
  | 0, .nil s₀ => by
      rw [mdpTracePMF_zero_apply]
      simp [MDPTrace.toProd]
  | k + 1, .snoc prev a s' => by
      rw [mdpTracePMF_succ_apply, mdpTracePMF_apply_prod ρ P π prev, Fin.prod_univ_castSucc]
      simp only [MDPTrace.toProd, Fin.val_last]
      have h0s := fin_snoc_zero prev.toProd.1 s'
      have hterm :
          π k (Fin.snoc (α := fun _ ↦ S) prev.toProd.1 s' (Fin.last k).castSucc)
              (Fin.snoc (α := fun _ ↦ A) prev.toProd.2 a (Fin.last k)) *
            P (Fin.snoc (α := fun _ ↦ S) prev.toProd.1 s' (Fin.last k).castSucc)
              (Fin.snoc (α := fun _ ↦ A) prev.toProd.2 a (Fin.last k))
              (Fin.snoc (α := fun _ ↦ S) prev.toProd.1 s' (Fin.last k).succ) =
          π k prev.lastState a * P prev.lastState a s' := by
        rw [Fin.snoc_castSucc, ← mdpTraceLastState_eq prev, Fin.succ_last,
          Fin.snoc_last, Fin.snoc_last]
      have hprod :
          (∏ t : Fin k,
            π t.castSucc.1
              (Fin.snoc (α := fun _ ↦ S) prev.toProd.1 s' t.castSucc.castSucc)
              (Fin.snoc (α := fun _ ↦ A) prev.toProd.2 a t.castSucc) *
            P (Fin.snoc (α := fun _ ↦ S) prev.toProd.1 s' t.castSucc.castSucc)
              (Fin.snoc (α := fun _ ↦ A) prev.toProd.2 a t.castSucc)
              (Fin.snoc (α := fun _ ↦ S) prev.toProd.1 s' t.castSucc.succ)) =
          ∏ t : Fin k,
            π t.1 (prev.toProd.1 t.castSucc) (prev.toProd.2 t) *
            P (prev.toProd.1 t.castSucc) (prev.toProd.2 t) (prev.toProd.1 t.succ) := by
        refine Finset.prod_congr rfl fun t _ ↦ ?_
        rw [Fin.val_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc,
          Fin.succ_castSucc, Fin.snoc_castSucc]
      rw [h0s, hprod, hterm]
      ring

/-- Exact `ℝ≥0∞` trajectory likelihood formula for `mdpTrajPMF`:
$P(\tau) = P(s_0)\,\prod_{t=0}^{H-1} \pi_t(a_t \mid s_t)\,P(s_{t+1} \mid s_t, a_t)$. -/
theorem mdpTrajPMF_apply {S : Type u} {A : Type v} (ρ : PMF S) (P : S → A → PMF S)
    (π : ℕ → S → PMF A) (H : ℕ) (s : Fin (H + 1) → S) (a : Fin H → A) :
    mdpTrajPMF ρ P π H (s, a) =
      ρ (s 0) * ∏ t : Fin H, π t.1 (s t.castSucc) (a t) * P (s t.castSucc) (a t) (s t.succ) := by
  classical
  have heq : mdpTrajPMF ρ P π H (s, a) = mdpTracePMF ρ P π H (MDPTrace.ofProd H (s, a)) := by
    rw [mdpTrajPMF_def, PMF.map_apply, tsum_eq_single (MDPTrace.ofProd H (s, a))]
    · simp [MDPTrace.toProd_ofProd]
    · intro τ hτ
      exact ite_eq_right fun h ↦
        absurd ((congrArg (MDPTrace.ofProd H) h).trans (MDPTrace.ofProd_toProd τ)).symm hτ
  rw [heq, mdpTracePMF_apply_prod, MDPTrace.toProd_ofProd]

/-- Real-valued exact trajectory likelihood formula for `mdpTrajPMF`. -/
theorem toReal_mdpTrajPMF_apply {S : Type u} {A : Type v} (ρ : PMF S) (P : S → A → PMF S)
    (π : ℕ → S → PMF A) (H : ℕ) (s : Fin (H + 1) → S) (a : Fin H → A) :
    (mdpTrajPMF ρ P π H (s, a)).toReal =
      (ρ (s 0)).toReal *
        ∏ t : Fin H, (π t.1 (s t.castSucc) (a t)).toReal *
          (P (s t.castSucc) (a t) (s t.succ)).toReal := by
  rw [mdpTrajPMF_apply, ENNReal.toReal_mul, ENNReal.toReal_prod]
  refine congrArg _ (Finset.prod_congr rfl fun t _ ↦ ?_)
  rw [ENNReal.toReal_mul]

/-- Under a deterministic observation map $\widehat{O}$, any trajectory where
$o_t \neq \widehat{O}(s_t)$ at some step $t$ carries zero probability mass. -/
theorem FiniteHorizonPOMDP.trajPMF_ofDeterministicObs_eq_zero_of_ne
    {S : Type u} {A : Type v} {O : Type w} (ρ : PMF S) (P : S → A → PMF S) (obsMap : S → O)
    (π : ObsActHistoryPolicy O A) (H : ℕ) (s : Fin (H + 1) → S) (o : Fin (H + 1) → O)
    (a : Fin H → A) {t : Fin (H + 1)} (ht : o t ≠ obsMap (s t)) :
    (FiniteHorizonPOMDP.ofDeterministicObs ρ P obsMap).trajPMF π H (s, o, a) = 0 := by
  classical
  rw [FiniteHorizonPOMDP.trajPMF_apply]
  refine Fin.cases (fun h0 ↦ ?_) (fun t' ht' ↦ ?_) t ht
  · simp [FiniteHorizonPOMDP.obsKernel_ofDeterministicObs, PMF.pure_apply, h0]
  · have hprod0 :
        (∏ u : Fin H,
          π u.1 (obsActHistoryAt (Nat.le_of_lt u.2) o a) (a u) *
          P (s u.castSucc) (a u) (s u.succ) *
          (PMF.pure (obsMap (s u.succ))) (o u.succ)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ t') (by
        simp [PMF.pure_apply, ht'])
    simpa [FiniteHorizonPOMDP.obsKernel_ofDeterministicObs] using
      congrArg (ρ (s 0) * PMF.pure (obsMap (s 0)) (o 0) * ·) hprod0

/-- Exact fully observable POMDP reduction: when $O = S$ with $o_t = s_t$ and a Markov policy
`π : ℕ → S → PMF A` is embedded via `ObsHistoryPolicy.ofMarkov`, forgetting observations maps
`trajPMF` identically to `mdpTrajPMF`. -/
theorem FiniteHorizonPOMDP.map_trajPMF_fullyObservable_eq_mdpTrajPMF
    {S : Type u} {A : Type v} (ρ : PMF S) (P : S → A → PMF S) (π : ℕ → S → PMF A) (H : ℕ) :
    ((FiniteHorizonPOMDP.fullyObservable ρ P).trajPMF
        (ObsHistoryPolicy.ofMarkov π).toObsActHistoryPolicy H).map
        (fun p ↦ (p.1, p.2.2)) =
      mdpTrajPMF ρ P π H := by
  classical
  ext ⟨s, a⟩
  rw [PMF.map_apply, mdpTrajPMF_apply]
  rw [tsum_eq_single (s, s, a)]
  · split_ifs with h0
    swap; · exact absurd rfl h0
    rw [FiniteHorizonPOMDP.trajPMF_apply]
    simp only [FiniteHorizonPOMDP.fullyObservable_def,
      FiniteHorizonPOMDP.obsKernel_ofDeterministicObs,
      FiniteHorizonPOMDP.initDist_ofDeterministicObs,
      FiniteHorizonPOMDP.transition_ofDeterministicObs, id_eq, PMF.pure_apply, ↓reduceIte,
      mul_one, ObsHistoryPolicy.toObsActHistoryPolicy_apply, ObsHistoryPolicy.ofMarkov_apply,
      ObsActionHistory.lastObs_toObsHistory, lastObs_obsActHistoryAt]
    rfl
  · rintro ⟨s', o', a'⟩ hpne
    split_ifs with h1
    · obtain ⟨hs, ha⟩ := Prod.ext_iff.mp h1
      subst hs; subst ha
      have ho : o' ≠ s := fun h ↦ hpne (by subst h; rfl)
      have hne : ∃ t : Fin (H + 1), o' t ≠ s t := by
        by_contra hAll
        push Not at hAll
        exact ho (funext hAll)
      obtain ⟨t, ht⟩ := hne
      exact FiniteHorizonPOMDP.trajPMF_ofDeterministicObs_eq_zero_of_ne ρ P id
        (ObsHistoryPolicy.ofMarkov π).toObsActHistoryPolicy H s o' a ht
    · rfl

end FullyObservableMDP

/-! ### 5. Concrete `Fin 2` Witnesses -/

section Witnesses

/-- Non-degenerate `Fin 2` POMDP witness with an uninformative blind observation kernel on
`Unit`, separating observation-history policies from latent-state policies. -/
private theorem exists_nontrivial_pomdp_blind_sensor_witness :
    ∃ (M : FiniteHorizonPOMDP (Fin 2) (Fin 2) Unit) (π : ObsActHistoryPolicy Unit (Fin 2)),
      M.initDist 0 ≠ 0 ∧
      M.transition 0 0 1 ≠ M.transition 1 0 1 ∧
      M.trajPMF π 1 (![0, 1], ![(), ()], ![0]) =
        M.initDist 0 * (1 : ℝ≥0∞) * (π 0 (.nil ()) 0 * M.transition 0 0 1 * 1) := by
  let M : FiniteHorizonPOMDP (Fin 2) (Fin 2) Unit :=
    { initDist := PMF.pure 0
      transition := fun s _ ↦ if s = 0 then PMF.pure 1 else PMF.pure 0
      obsKernel := fun _ ↦ PMF.pure () }
  let π : ObsActHistoryPolicy Unit (Fin 2) := fun _ _ ↦ PMF.pure 0
  refine ⟨M, π, ?_, ?_, ?_⟩
  · simp [M]
  · simp [M]
  · rw [FiniteHorizonPOMDP.trajPMF_apply]
    simp [M, π]

/-- Exact non-degenerate `Fin 2` witness checking `map_trajPMF_fullyObservable_eq_mdpTrajPMF`
and positive MDP trajectory likelihood $P(\tau) > 0$. -/
private theorem exists_nontrivial_fullyObservable_traj_witness :
    ∃ (ρ : PMF (Fin 2)) (P : Fin 2 → Fin 2 → PMF (Fin 2)) (π : ℕ → Fin 2 → PMF (Fin 2)),
      ρ 0 ≠ ρ 1 ∧
      P 0 0 1 ≠ P 0 1 1 ∧
      ((FiniteHorizonPOMDP.fullyObservable ρ P).trajPMF
          (ObsHistoryPolicy.ofMarkov π).toObsActHistoryPolicy 1).map
          (fun p ↦ (p.1, p.2.2)) =
        mdpTrajPMF ρ P π 1 ∧
      0 < mdpTrajPMF ρ P π 1 (![0, 1], ![0]) := by
  let ρ : PMF (Fin 2) := PMF.pure 0
  let P : Fin 2 → Fin 2 → PMF (Fin 2) :=
    fun s a ↦ if s = 0 ∧ a = 0 then PMF.pure 1 else PMF.pure 0
  let π : ℕ → Fin 2 → PMF (Fin 2) := fun _ _ ↦ PMF.pure 0
  refine ⟨ρ, P, π, ?_, ?_,
    FiniteHorizonPOMDP.map_trajPMF_fullyObservable_eq_mdpTrajPMF ρ P π 1, ?_⟩
  · simp [ρ]
  · simp [P]
  · rw [mdpTrajPMF_apply]
    simp [ρ, P, π]

end Witnesses

end PaperLib.ProbabilityTheory
