module

public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.EReal.Operations

import Mathlib.Data.Fintype.Lattice
import PaperLib.Data.EReal.Lattice

/-!
# Discrete-Time Control Automata, Alternating Simulations, and Extended-Real Bellman Operators

Foundational definitions and structural API for discrete-time symbolic control, alternating
simulation relations, and dynamic programming over extended-real value and Q-functions:

1. **Control automata and multi-step transitions**: `PaperLib.Dynamics.ControlAutomaton`, one-step
   post-operators (`PaperLib.Dynamics.ControlAutomaton.post`), determinism and nonblocking
   predicates (`PaperLib.Dynamics.ControlAutomaton.IsDeterministic`,
   `PaperLib.Dynamics.ControlAutomaton.IsNonblocking`), multi-step transitions
   (`PaperLib.Dynamics.ControlAutomaton.Steps`), and trajectory uniqueness
   (`PaperLib.Dynamics.ControlAutomaton.IsDeterministic.steps_unique`).
2. **Alternating simulation relations**: one-step post-inclusion (`PaperLib.Dynamics.altSimExt`),
   unrestricted and enabled alternating simulations (`PaperLib.Dynamics.IsAltSim`,
   `PaperLib.Dynamics.IsEnabledAltSim`), identity and composition closure, and nonblocking
   equivalence.
3. **Extended-real Q-recursion, Bellman operators, and control Lyapunov functions**: finite-horizon
   worst-case Q-functions (`PaperLib.Dynamics.qFromValue`), value and Q-Bellman operators
   (`PaperLib.Dynamics.bellmanOp`, `PaperLib.Dynamics.bellmanOpQ`), length-indexed recursive
   extensions (`PaperLib.Dynamics.qExtendFrom`, `PaperLib.Dynamics.IsRecursiveQFrom`),
   Bellman-like predicates (`PaperLib.Dynamics.IsBellmanLikeValue`,
   `PaperLib.Dynamics.IsBellmanLikeQ`), and control Lyapunov functions
   (`PaperLib.Dynamics.IsControlLyapunovOn`).

## Main definitions

- `PaperLib.Dynamics.ControlAutomaton`, `PaperLib.Dynamics.ControlAutomaton.post`,
  `PaperLib.Dynamics.ControlAutomaton.IsDeterministic`,
  `PaperLib.Dynamics.ControlAutomaton.IsNonblocking`,
  `PaperLib.Dynamics.ControlAutomaton.Steps`.
- `PaperLib.Dynamics.altSimExt`, `PaperLib.Dynamics.IsAltSim`,
  `PaperLib.Dynamics.IsEnabledAltSim`.
- `PaperLib.Dynamics.qFromValue`, `PaperLib.Dynamics.bellmanOp`,
  `PaperLib.Dynamics.bellmanOpQ`, `PaperLib.Dynamics.qExtendFrom`,
  `PaperLib.Dynamics.IsRecursiveQFrom`, `PaperLib.Dynamics.IsBellmanLikeValue`,
  `PaperLib.Dynamics.IsBellmanLikeQ`, `PaperLib.Dynamics.IsControlLyapunovOn`.

## Main results

- `PaperLib.Dynamics.ControlAutomaton.mk_step`, `PaperLib.Dynamics.ControlAutomaton.post_def`,
  `PaperLib.Dynamics.ControlAutomaton.mem_post_iff`,
  `PaperLib.Dynamics.ControlAutomaton.isDeterministic_iff`,
  `PaperLib.Dynamics.ControlAutomaton.IsDeterministic.post_eq_singleton`,
  `PaperLib.Dynamics.ControlAutomaton.isNonblocking_iff`,
  `PaperLib.Dynamics.ControlAutomaton.steps_nil_iff`,
  `PaperLib.Dynamics.ControlAutomaton.steps_cons_iff`,
  `PaperLib.Dynamics.ControlAutomaton.steps_singleton_iff`,
  `PaperLib.Dynamics.ControlAutomaton.steps_append_iff`,
  `PaperLib.Dynamics.ControlAutomaton.IsDeterministic.steps_unique`,
  `PaperLib.Dynamics.ControlAutomaton.IsNonblocking.exists_steps`.
- `PaperLib.Dynamics.altSimExt_def`, `PaperLib.Dynamics.altSimExt_iff`,
  `PaperLib.Dynamics.isAltSim_iff`, `PaperLib.Dynamics.isEnabledAltSim_iff`,
  `PaperLib.Dynamics.isEnabledAltSim_eq`, `PaperLib.Dynamics.IsEnabledAltSim.comp`,
  `PaperLib.Dynamics.isAltSim_eq`, `PaperLib.Dynamics.IsAltSim.comp`,
  `PaperLib.Dynamics.IsEnabledAltSim.isAltSim_of_isNonblocking`,
  `PaperLib.Dynamics.IsAltSim.isEnabledAltSim_of_isNonblocking`,
  `PaperLib.Dynamics.isEnabledAltSim_iff_isAltSim`.
- `PaperLib.Dynamics.qFromValue_def`, `PaperLib.Dynamics.qFromValue_nil`,
  `PaperLib.Dynamics.qFromValue_cons`, `PaperLib.Dynamics.qFromValue_cons_of_empty`,
  `PaperLib.Dynamics.qFromValue_cons_of_nonempty`,
  `PaperLib.Dynamics.qFromValue_cons_of_eq_singleton`, `PaperLib.Dynamics.qFromValue_singleton`,
  `PaperLib.Dynamics.qFromValue_mono`, `PaperLib.Dynamics.qFromValue_nonneg`,
  `PaperLib.Dynamics.qFromValue_ne_bot`,
  `PaperLib.Dynamics.ControlAutomaton.IsDeterministic.exists_coe_qFromValue_zero_of_steps`,
  `PaperLib.Dynamics.ControlAutomaton.IsDeterministic.qFromValue_append_of_steps`,
  `PaperLib.Dynamics.ControlAutomaton.IsDeterministic.qFromValue_lt_top_iff`,
  `PaperLib.Dynamics.ControlAutomaton.IsDeterministic.qFromValue_zero_lt_top_iff`.
- `PaperLib.Dynamics.bellmanOp_def`, `PaperLib.Dynamics.bellmanOp_apply`,
  `PaperLib.Dynamics.bellmanOp_mono`, `PaperLib.Dynamics.bellmanOpQ_def`,
  `PaperLib.Dynamics.bellmanOpQ_apply`, `PaperLib.Dynamics.bellmanOpQ_qFromValue_nil`,
  `PaperLib.Dynamics.bellmanOpQ_mono`, `PaperLib.Dynamics.qExtendFrom_of_length_lt`,
  `PaperLib.Dynamics.qExtendFrom_of_length_eq`, `PaperLib.Dynamics.qExtendFrom_cons_of_le`,
  `PaperLib.Dynamics.qExtendFrom_mono`, `PaperLib.Dynamics.isRecursiveQFrom_iff`,
  `PaperLib.Dynamics.isRecursiveQFrom_qFromValue`,
  `PaperLib.Dynamics.isRecursiveQFrom_qExtendFrom`, `PaperLib.Dynamics.IsRecursiveQFrom.mono_le`.
- `PaperLib.Dynamics.isBellmanLikeValue_iff`, `PaperLib.Dynamics.isBellmanLikeQ_iff`,
  `PaperLib.Dynamics.isBellmanLikeQ_iff_append`, `PaperLib.Dynamics.isBellmanLikeQ_iff_snoc`,
  `PaperLib.Dynamics.isBellmanLikeQ_iff_bellmanOpQ`,
  `PaperLib.Dynamics.isControlLyapunovOn_iff`,
  `PaperLib.Dynamics.bellmanOp_le_iff_exists_of_finite`,
  `PaperLib.Dynamics.isControlLyapunovOn_iff_bellmanOp_of_finite`.

## References

* M. L. Puterman, *Markov Decision Processes*, John Wiley & Sons, 1994,
  doi:10.1002/9780470316887.
* F. Borrelli, A. Bemporad, M. Morari, *Predictive Control for Linear and Hybrid Systems*,
  Cambridge University Press, 2017, doi:10.1017/9781139061759.
* G. Pola, A. Girard, P. Tabuada, *Approximately bisimilar symbolic models for nonlinear control
  systems*, Automatica, 2008, doi:10.1016/j.automatica.2008.02.021.
* P. Tabuada, *Verification and Control of Hybrid Systems*, Springer, 2009.
* M. Zamani, P. Mohajerin Esfahani, R. Majumdar, A. Abate, J. Lygeros, *Symbolic Control of
  Stochastic Systems via Approximately Bisimilar Finite Abstractions*, IEEE Transactions on
  Automatic Control, 2014, doi:10.1109/tac.2014.2351652.
* G. Reissig, A. Weber, M. Rungger, *Feedback Refinement Relations for the Synthesis of Symbolic
  Controllers*, IEEE Transactions on Automatic Control, 2016, doi:10.1109/tac.2016.2593947.
* Y. Gilpin, V. Kurtz, H. Lin, *A Smooth Robustness Measure of Signal Temporal Logic for Symbolic
  Control*, IEEE Control Systems Letters, 2020, doi:10.1109/lcsys.2020.3001875.
-/

public section

namespace PaperLib.Dynamics

/-! ### Control automata and multi-step transitions -/

section ControlAutomaton

/-- A discrete-time nondeterministic control automaton with state type `X`, input type `U`, and
single-step transition map `step : X → U → Set X`. -/
@[ext]
structure ControlAutomaton (X U : Type*) where
  /-- Transition set `S.step x u` of successor states of `x` under input `u`. -/
  step : X → U → Set X

/-- Projection of `ControlAutomaton.mk` onto `step`. -/
lemma ControlAutomaton.mk_step {X U : Type*} (step : X → U → Set X) (x : X) (u : U) :
    (ControlAutomaton.mk step).step x u = step x u := rfl

end ControlAutomaton

namespace ControlAutomaton

section Basic

variable {X U : Type*}

/-- One-step post-operator `S.post u x : Set X` of states reachable from `x` under input `u`. -/
def post (S : ControlAutomaton X U) (u : U) (x : X) : Set X := S.step x u

/-- Definitional unfolding of `PaperLib.Dynamics.ControlAutomaton.post`. -/
lemma post_def (S : ControlAutomaton X U) (u : U) (x : X) :
    S.post u x = S.step x u := by rfl

/-- Membership in `S.post u x` is equivalent to `x' ∈ S.step x u`. -/
@[simp, grind =]
lemma mem_post_iff {S : ControlAutomaton X U} {u : U} {x x' : X} :
    x' ∈ S.post u x ↔ x' ∈ S.step x u := Iff.rfl

/-- A control automaton `S` is deterministic if every `(x, u)` has at most one successor. -/
def IsDeterministic (S : ControlAutomaton X U) : Prop := ∀ x u, (S.post u x).Subsingleton

/-- Characterization of `PaperLib.Dynamics.ControlAutomaton.IsDeterministic`. -/
lemma isDeterministic_iff {S : ControlAutomaton X U} :
    S.IsDeterministic ↔ ∀ x u, (S.post u x).Subsingleton := Iff.rfl

/-- In a deterministic automaton, any successor `x' ∈ S.post u x` gives `S.post u x = {x'}`. -/
lemma IsDeterministic.post_eq_singleton {S : ControlAutomaton X U} (hS : S.IsDeterministic)
    {x x' : X} {u : U} (hx' : x' ∈ S.post u x) : S.post u x = {x'} :=
  (hS x u).eq_singleton_of_mem hx'

/-- A control automaton `S` is nonblocking if every `(x, u)` has at least one successor. -/
def IsNonblocking (S : ControlAutomaton X U) : Prop := ∀ x u, (S.post u x).Nonempty

/-- Characterization of `PaperLib.Dynamics.ControlAutomaton.IsNonblocking`. -/
lemma isNonblocking_iff {S : ControlAutomaton X U} :
    S.IsNonblocking ↔ ∀ x u, (S.post u x).Nonempty := Iff.rfl

/-- Finite-horizon multi-step transition relation `S.Steps x us x'` along `us : List U`. -/
def Steps (S : ControlAutomaton X U) : X → List U → X → Prop
  | x, [], x' => x = x'
  | x, u :: us, x' => ∃ x₁ ∈ S.post u x, S.Steps x₁ us x'

/-- Zero-step transitions coincide with state equality. -/
@[simp, grind =]
lemma steps_nil_iff {S : ControlAutomaton X U} {x x' : X} : S.Steps x [] x' ↔ x = x' := Iff.rfl

/-- Inductive characterization of `S.Steps` on `u :: us`. -/
@[grind =]
lemma steps_cons_iff {S : ControlAutomaton X U} {x : X} {u : U} {us : List U} {x' : X} :
    S.Steps x (u :: us) x' ↔ ∃ x₁ ∈ S.post u x, S.Steps x₁ us x' := Iff.rfl

/-- One-step transitions `S.Steps x [u] x'` reduce to `x' ∈ S.post u x`. -/
@[grind =]
lemma steps_singleton_iff {S : ControlAutomaton X U} {x : X} {u : U} {x' : X} :
    S.Steps x [u] x' ↔ x' ∈ S.post u x := by simp [Steps]

/-- Semigroup concatenation law for multi-step transitions along `u₁ ++ u₂`. -/
@[grind =]
theorem steps_append_iff {S : ControlAutomaton X U} {x : X} {u₁ u₂ : List U} {x' : X} :
    S.Steps x (u₁ ++ u₂) x' ↔ ∃ y, S.Steps x u₁ y ∧ S.Steps y u₂ x' := by
  induction u₁ generalizing x with
  | nil => simp
  | cons u rest ih =>
    simp only [List.cons_append, steps_cons_iff, ih]
    exact ⟨fun ⟨x₁, hx₁, y, h₁, h₂⟩ ↦ ⟨y, ⟨x₁, hx₁, h₁⟩, h₂⟩,
      fun ⟨y, ⟨x₁, hx₁, h₁⟩, h₂⟩ ↦ ⟨x₁, hx₁, y, h₁, h₂⟩⟩

/-- In a deterministic automaton, the terminal state after any finite input list `us` is unique. -/
theorem IsDeterministic.steps_unique {S : ControlAutomaton X U} (hS : S.IsDeterministic)
    {x : X} {us : List U} {y₁ y₂ : X} (h₁ : S.Steps x us y₁) (h₂ : S.Steps x us y₂) :
    y₁ = y₂ := by
  induction us generalizing x with
  | nil => rw [steps_nil_iff] at h₁ h₂; exact h₁.symm.trans h₂
  | cons u rest ih =>
    rw [steps_cons_iff] at h₁ h₂
    rcases h₁ with ⟨x₁, hx₁, h₁'⟩
    rcases h₂ with ⟨x₂, hx₂, h₂'⟩
    have hx : x₁ = x₂ := hS x u hx₁ hx₂
    subst hx
    exact ih h₁' h₂'

/-- In a nonblocking automaton, every state `x` and input list `us` admits a terminal state. -/
theorem IsNonblocking.exists_steps {S : ControlAutomaton X U} (hS : S.IsNonblocking)
    (x : X) (us : List U) : ∃ y, S.Steps x us y := by
  induction us generalizing x with
  | nil => exact ⟨x, rfl⟩
  | cons u rest ih =>
    rcases hS x u with ⟨x₁, hx₁⟩
    rcases ih x₁ with ⟨y, hy⟩
    exact ⟨y, x₁, hx₁, hy⟩

end Basic

end ControlAutomaton

/-! ### Alternating simulation relations -/

section AlternatingSimulation

variable {X₁ U₁ X₂ U₂ X₃ U₃ : Type*}

/-- One-step post-inclusion condition for alternating simulation: every `S₂`-successor `x₂'` of
`x₂` under `u₂` is matched by some `S₁`-successor `x₁'` of `x₁` under `u₁` with `R x₁' x₂'`. -/
def altSimExt (S₁ : ControlAutomaton X₁ U₁) (S₂ : ControlAutomaton X₂ U₂)
    (R : X₁ → X₂ → Prop) (x₁ : X₁) (x₂ : X₂) (u₁ : U₁) (u₂ : U₂) : Prop :=
  ∀ x₂' ∈ S₂.post u₂ x₂, ∃ x₁' ∈ S₁.post u₁ x₁, R x₁' x₂'

/-- Definitional unfolding of `PaperLib.Dynamics.altSimExt`. -/
lemma altSimExt_def (S₁ : ControlAutomaton X₁ U₁) (S₂ : ControlAutomaton X₂ U₂)
    (R : X₁ → X₂ → Prop) (x₁ : X₁) (x₂ : X₂) (u₁ : U₁) (u₂ : U₂) :
    altSimExt S₁ S₂ R x₁ x₂ u₁ u₂ =
      ∀ x₂' ∈ S₂.post u₂ x₂, ∃ x₁' ∈ S₁.post u₁ x₁, R x₁' x₂' := by rfl

/-- Characterization of `PaperLib.Dynamics.altSimExt`. -/
@[grind =]
lemma altSimExt_iff {S₁ : ControlAutomaton X₁ U₁} {S₂ : ControlAutomaton X₂ U₂}
    {R : X₁ → X₂ → Prop} {x₁ : X₁} {x₂ : X₂} {u₁ : U₁} {u₂ : U₂} :
    altSimExt S₁ S₂ R x₁ x₂ u₁ u₂ ↔
      ∀ x₂' ∈ S₂.post u₂ x₂, ∃ x₁' ∈ S₁.post u₁ x₁, R x₁' x₂' := Iff.rfl

/-- Unrestricted alternating simulation relation `R` from `S₁` to `S₂`. -/
def IsAltSim (S₁ : ControlAutomaton X₁ U₁) (S₂ : ControlAutomaton X₂ U₂)
    (R : X₁ → X₂ → Prop) : Prop :=
  ∀ ⦃x₁ x₂⦄, R x₁ x₂ → ∀ u₁ : U₁, ∃ u₂ : U₂, altSimExt S₁ S₂ R x₁ x₂ u₁ u₂

/-- Characterization of `PaperLib.Dynamics.IsAltSim`. -/
lemma isAltSim_iff {S₁ : ControlAutomaton X₁ U₁} {S₂ : ControlAutomaton X₂ U₂}
    {R : X₁ → X₂ → Prop} :
    IsAltSim S₁ S₂ R ↔
      ∀ ⦃x₁ x₂⦄, R x₁ x₂ → ∀ u₁ : U₁, ∃ u₂ : U₂, altSimExt S₁ S₂ R x₁ x₂ u₁ u₂ := Iff.rfl

/-- Enabled (Tabuada) alternating simulation relation `R` from `S₁` to `S₂`: every enabled `u₁`
at `x₁` is matched by an enabled `u₂` at `x₂` with `altSimExt S₁ S₂ R x₁ x₂ u₁ u₂`. -/
def IsEnabledAltSim (S₁ : ControlAutomaton X₁ U₁) (S₂ : ControlAutomaton X₂ U₂)
    (R : X₁ → X₂ → Prop) : Prop :=
  ∀ ⦃x₁ x₂⦄, R x₁ x₂ → ∀ u₁ : U₁, (S₁.post u₁ x₁).Nonempty →
    ∃ u₂ : U₂, (S₂.post u₂ x₂).Nonempty ∧ altSimExt S₁ S₂ R x₁ x₂ u₁ u₂

/-- Characterization of `PaperLib.Dynamics.IsEnabledAltSim`. -/
lemma isEnabledAltSim_iff {S₁ : ControlAutomaton X₁ U₁} {S₂ : ControlAutomaton X₂ U₂}
    {R : X₁ → X₂ → Prop} :
    IsEnabledAltSim S₁ S₂ R ↔
      ∀ ⦃x₁ x₂⦄, R x₁ x₂ → ∀ u₁ : U₁, (S₁.post u₁ x₁).Nonempty →
        ∃ u₂ : U₂, (S₂.post u₂ x₂).Nonempty ∧ altSimExt S₁ S₂ R x₁ x₂ u₁ u₂ := Iff.rfl

/-- The equality relation `Eq` is an enabled alternating simulation from `S` to itself. -/
theorem isEnabledAltSim_eq (S : ControlAutomaton X₁ U₁) : IsEnabledAltSim S S Eq := by
  rintro x₁ x₂ rfl u₁ hu₁
  exact ⟨u₁, hu₁, fun x' hx' ↦ ⟨x', hx', rfl⟩⟩

/-- Relational composition of enabled alternating simulations is an enabled alternating simulation.
-/
theorem IsEnabledAltSim.comp {S₁ : ControlAutomaton X₁ U₁} {S₂ : ControlAutomaton X₂ U₂}
    {S₃ : ControlAutomaton X₃ U₃} {R₁₂ : X₁ → X₂ → Prop} {R₂₃ : X₂ → X₃ → Prop}
    (h₁₂ : IsEnabledAltSim S₁ S₂ R₁₂) (h₂₃ : IsEnabledAltSim S₂ S₃ R₂₃) :
    IsEnabledAltSim S₁ S₃ (fun x₁ x₃ ↦ ∃ x₂, R₁₂ x₁ x₂ ∧ R₂₃ x₂ x₃) := by
  rintro x₁ x₃ ⟨x₂, hr₁₂, hr₂₃⟩ u₁ hu₁
  rcases h₁₂ hr₁₂ u₁ hu₁ with ⟨u₂, hu₂, hext₁₂⟩
  rcases h₂₃ hr₂₃ u₂ hu₂ with ⟨u₃, hu₃, hext₂₃⟩
  refine ⟨u₃, hu₃, fun x₃' hx₃' ↦ ?_⟩
  rcases hext₂₃ x₃' hx₃' with ⟨x₂', hx₂', hr₂₃'⟩
  rcases hext₁₂ x₂' hx₂' with ⟨x₁', hx₁', hr₁₂'⟩
  exact ⟨x₁', hx₁', x₂', hr₁₂', hr₂₃'⟩

/-- The equality relation `Eq` is an unrestricted alternating simulation from `S` to itself. -/
theorem isAltSim_eq (S : ControlAutomaton X₁ U₁) : IsAltSim S S Eq := by
  rintro x₁ x₂ rfl u₁
  exact ⟨u₁, fun x' hx' ↦ ⟨x', hx', rfl⟩⟩

/-- Relational composition of unrestricted alternating simulations is an unrestricted alternating
simulation. -/
theorem IsAltSim.comp {S₁ : ControlAutomaton X₁ U₁} {S₂ : ControlAutomaton X₂ U₂}
    {S₃ : ControlAutomaton X₃ U₃} {R₁₂ : X₁ → X₂ → Prop} {R₂₃ : X₂ → X₃ → Prop}
    (h₁₂ : IsAltSim S₁ S₂ R₁₂) (h₂₃ : IsAltSim S₂ S₃ R₂₃) :
    IsAltSim S₁ S₃ (fun x₁ x₃ ↦ ∃ x₂, R₁₂ x₁ x₂ ∧ R₂₃ x₂ x₃) := by
  rintro x₁ x₃ ⟨x₂, hr₁₂, hr₂₃⟩ u₁
  rcases h₁₂ hr₁₂ u₁ with ⟨u₂, hext₁₂⟩
  rcases h₂₃ hr₂₃ u₂ with ⟨u₃, hext₂₃⟩
  refine ⟨u₃, fun x₃' hx₃' ↦ ?_⟩
  rcases hext₂₃ x₃' hx₃' with ⟨x₂', hx₂', hr₂₃'⟩
  rcases hext₁₂ x₂' hx₂' with ⟨x₁', hx₁', hr₁₂'⟩
  exact ⟨x₁', hx₁', x₂', hr₁₂', hr₂₃'⟩

/-- Every enabled alternating simulation from a nonblocking automaton `S₁` is unrestricted. -/
theorem IsEnabledAltSim.isAltSim_of_isNonblocking {S₁ : ControlAutomaton X₁ U₁}
    {S₂ : ControlAutomaton X₂ U₂} {R : X₁ → X₂ → Prop}
    (hR : IsEnabledAltSim S₁ S₂ R) (h₁ : S₁.IsNonblocking) : IsAltSim S₁ S₂ R := by
  intro x₁ x₂ hr u₁
  rcases hR hr u₁ (h₁ x₁ u₁) with ⟨u₂, _, hext⟩
  exact ⟨u₂, hext⟩

/-- Every unrestricted alternating simulation into a nonblocking automaton `S₂` is enabled. -/
theorem IsAltSim.isEnabledAltSim_of_isNonblocking {S₁ : ControlAutomaton X₁ U₁}
    {S₂ : ControlAutomaton X₂ U₂} {R : X₁ → X₂ → Prop}
    (hR : IsAltSim S₁ S₂ R) (h₂ : S₂.IsNonblocking) : IsEnabledAltSim S₁ S₂ R := by
  intro x₁ x₂ hr u₁ _
  rcases hR hr u₁ with ⟨u₂, hext⟩
  exact ⟨u₂, h₂ x₂ u₂, hext⟩

/-- When `S₁` and `S₂` are nonblocking, enabled and unrestricted alternating simulations coincide.
-/
theorem isEnabledAltSim_iff_isAltSim {S₁ : ControlAutomaton X₁ U₁}
    {S₂ : ControlAutomaton X₂ U₂} {R : X₁ → X₂ → Prop}
    (h₁ : S₁.IsNonblocking) (h₂ : S₂.IsNonblocking) :
    IsEnabledAltSim S₁ S₂ R ↔ IsAltSim S₁ S₂ R :=
  ⟨fun h ↦ h.isAltSim_of_isNonblocking h₁, fun h ↦ h.isEnabledAltSim_of_isNonblocking h₂⟩

end AlternatingSimulation

/-! ### Extended-real helpers and finite-horizon worst-case Q-recursion -/

section ERealHelpers

private lemma coe_add_le_coe_add_iff (r : ℝ) (a b : EReal) :
    (r : EReal) + a ≤ (r : EReal) + b ↔ a ≤ b := EReal.add_le_add_iff_coe_left r

private lemma coe_add_sup (r : ℝ) (a b : EReal) :
    (r : EReal) + (a ⊔ b) = ((r : EReal) + a) ⊔ ((r : EReal) + b) :=
  (EReal.addLeftCoeOrderIso r).map_sup a b

private lemma coe_add_sSup_image {α : Type*} (r : ℝ) (f : α → EReal) (s : Set α) :
    (r : EReal) + sSup (f '' s) = sSup ((fun x ↦ (r : EReal) + f x) '' s) := by
  rw [EReal.add_sSup_image_coe, Set.image_image]

private lemma coe_add_lt_top_iff (r : ℝ) (a : EReal) : (r : EReal) + a < ⊤ ↔ a < ⊤ := by
  rw [lt_top_iff_ne_top, lt_top_iff_ne_top, ne_eq, ne_eq, EReal.coe_add_eq_top_iff]

end ERealHelpers

section QFromValue

variable {X U : Type*}

/-- Finite-horizon worst-case Q-function `qFromValue S c V x us` backing up `V : X → EReal`
along `us : List U` under stage cost `c : X → U → ℝ`; blocked transitions incur `⊤`. -/
noncomputable def qFromValue (S : ControlAutomaton X U) (c : X → U → ℝ) (V : X → EReal) :
    X → List U → EReal
  | x, [] => V x
  | x, u :: us =>
    @ite EReal (S.post u x = ∅) (Classical.propDecidable _) ⊤
      ((c x u : EReal) + sSup ((fun x' ↦ qFromValue S c V x' us) '' S.post u x))

/-- Structural pattern-matching characterization of `PaperLib.Dynamics.qFromValue`. -/
theorem qFromValue_def (S : ControlAutomaton X U) (c : X → U → ℝ) (V : X → EReal)
    (x : X) (us : List U) :
    qFromValue S c V x us =
      match us with
      | [] => V x
      | u :: rest =>
        @ite EReal (S.post u x = ∅) (Classical.propDecidable _) ⊤
          ((c x u : EReal) + sSup ((fun x' ↦ qFromValue S c V x' rest) '' S.post u x)) := by
  cases us <;> rfl

/-- Zero-step evaluation of `PaperLib.Dynamics.qFromValue` recovers `V x`. -/
@[simp, grind =]
lemma qFromValue_nil (S : ControlAutomaton X U) (c : X → U → ℝ) (V : X → EReal) (x : X) :
    qFromValue S c V x [] = V x := by rfl

/-- One-step recursive unfolding of `PaperLib.Dynamics.qFromValue` on `u :: us`. -/
lemma qFromValue_cons (S : ControlAutomaton X U) (c : X → U → ℝ) (V : X → EReal)
    (x : X) (u : U) (us : List U) :
    qFromValue S c V x (u :: us) =
      @ite EReal (S.post u x = ∅) (Classical.propDecidable _) ⊤
        ((c x u : EReal) + sSup ((fun x' ↦ qFromValue S c V x' us) '' S.post u x)) := by rfl

/-- When `u` is blocked at `x` (`S.post u x = ∅`), `qFromValue S c V x (u :: us) = ⊤`. -/
lemma qFromValue_cons_of_empty {S : ControlAutomaton X U} {c : X → U → ℝ} {V : X → EReal}
    {x : X} {u : U} {us : List U} (h : S.post u x = ∅) :
    qFromValue S c V x (u :: us) = ⊤ := by
  rw [qFromValue_cons, ite_eq_left h]

/-- When `S.post u x` is nonempty, `qFromValue` adds `(c x u : EReal)` to the supremum over
`S.post u x`. -/
lemma qFromValue_cons_of_nonempty {S : ControlAutomaton X U} {c : X → U → ℝ} {V : X → EReal}
    {x : X} {u : U} {us : List U} (h : (S.post u x).Nonempty) :
    qFromValue S c V x (u :: us) =
      (c x u : EReal) + sSup ((fun x' ↦ qFromValue S c V x' us) '' S.post u x) := by
  rw [qFromValue_cons, ite_eq_right h.ne_empty]

/-- When `S.post u x = {x'}` is a singleton, `qFromValue` reduces to
`(c x u : EReal) + qFromValue S c V x' us`. -/
lemma qFromValue_cons_of_eq_singleton {S : ControlAutomaton X U} {c : X → U → ℝ} {V : X → EReal}
    {x x' : X} {u : U} {us : List U} (h : S.post u x = {x'}) :
    qFromValue S c V x (u :: us) = (c x u : EReal) + qFromValue S c V x' us := by
  rw [qFromValue_cons_of_nonempty (h ▸ Set.singleton_nonempty x'), h,
    Set.image_singleton, sSup_singleton]

/-- One-step singleton-list formula for `PaperLib.Dynamics.qFromValue`. -/
lemma qFromValue_singleton (S : ControlAutomaton X U) (c : X → U → ℝ) (V : X → EReal)
    (x : X) (u : U) :
    qFromValue S c V x [u] =
      @ite EReal (S.post u x = ∅) (Classical.propDecidable _) ⊤
        ((c x u : EReal) + sSup (V '' S.post u x)) := by
  rw [qFromValue_cons]
  simp only [qFromValue_nil]
  rfl

/-- Monotonicity of `PaperLib.Dynamics.qFromValue` with respect to pointwise inequalities
`V₁ ≤ V₂`. -/
theorem qFromValue_mono {S : ControlAutomaton X U} {c : X → U → ℝ} {V₁ V₂ : X → EReal}
    (hV : ∀ x, V₁ x ≤ V₂ x) (x : X) (us : List U) :
    qFromValue S c V₁ x us ≤ qFromValue S c V₂ x us := by
  induction us generalizing x with
  | nil => exact hV x
  | cons u rest ih =>
    by_cases hpost : S.post u x = ∅
    · rw [qFromValue_cons_of_empty hpost, qFromValue_cons_of_empty hpost]
    · have hne : (S.post u x).Nonempty := Set.nonempty_iff_ne_empty.mpr hpost
      rw [qFromValue_cons_of_nonempty hne, qFromValue_cons_of_nonempty hne,
        coe_add_le_coe_add_iff]
      refine sSup_le ?_
      rintro _ ⟨x', hx', rfl⟩
      exact (ih x').trans (le_sSup (Set.mem_image_of_mem _ hx'))

/-- Nonnegativity of `PaperLib.Dynamics.qFromValue` when `c` and `V` are nonnegative. -/
theorem qFromValue_nonneg {S : ControlAutomaton X U} {c : X → U → ℝ} {V : X → EReal}
    (hc : ∀ x u, 0 ≤ c x u) (hV : ∀ x, 0 ≤ V x) (x : X) (us : List U) :
    0 ≤ qFromValue S c V x us := by
  induction us generalizing x with
  | nil => exact hV x
  | cons u rest ih =>
    by_cases hpost : S.post u x = ∅
    · rw [qFromValue_cons_of_empty hpost]; exact le_top
    · obtain ⟨x₀, hx₀⟩ := Set.nonempty_iff_ne_empty.mpr hpost
      rw [qFromValue_cons_of_nonempty ⟨x₀, hx₀⟩]
      exact add_nonneg (EReal.coe_nonneg.mpr (hc x u))
        ((ih x₀).trans (le_sSup (Set.mem_image_of_mem _ hx₀)))

/-- `PaperLib.Dynamics.qFromValue` never takes the value `⊥` when `V` never takes the value `⊥`.
-/
theorem qFromValue_ne_bot {S : ControlAutomaton X U} (c : X → U → ℝ) {V : X → EReal}
    (hV : ∀ x, V x ≠ ⊥) (x : X) (us : List U) :
    qFromValue S c V x us ≠ ⊥ := by
  induction us generalizing x with
  | nil => exact hV x
  | cons u rest ih =>
    by_cases hpost : S.post u x = ∅
    · rw [qFromValue_cons_of_empty hpost]; exact top_ne_bot
    · obtain ⟨x₀, hx₀⟩ := Set.nonempty_iff_ne_empty.mpr hpost
      rw [qFromValue_cons_of_nonempty ⟨x₀, hx₀⟩, EReal.add_ne_bot_iff]
      refine ⟨EReal.coe_ne_bot _, ?_⟩
      have hlt : (⊥ : EReal) < qFromValue S c V x₀ rest := bot_lt_iff_ne_bot.mpr (ih x₀)
      exact (hlt.trans_le (le_sSup (Set.mem_image_of_mem
        (fun x' ↦ qFromValue S c V x' rest) hx₀))).ne'

/-- For a deterministic automaton `S`, any realized trajectory `S.Steps x us y` has finite real
accumulated trajectory cost `qFromValue S c 0 x us = (r : EReal)`. -/
theorem ControlAutomaton.IsDeterministic.exists_coe_qFromValue_zero_of_steps
    {S : ControlAutomaton X U} (hS : S.IsDeterministic) (c : X → U → ℝ)
    {x y : X} {us : List U} (h : S.Steps x us y) :
    ∃ r : ℝ, qFromValue S c 0 x us = (r : EReal) := by
  induction us generalizing x with
  | nil => exact ⟨0, by simp⟩
  | cons u rest ih =>
    rw [ControlAutomaton.steps_cons_iff] at h
    rcases h with ⟨x₁, hx₁, hrest⟩
    rcases ih hrest with ⟨r, hr⟩
    refine ⟨c x u + r, ?_⟩
    rw [qFromValue_cons_of_eq_singleton (hS.post_eq_singleton hx₁), hr, EReal.coe_add]

/-- Concatenation decomposition of `PaperLib.Dynamics.qFromValue` along a deterministic trajectory
`S.Steps x u₁ y`. -/
theorem ControlAutomaton.IsDeterministic.qFromValue_append_of_steps
    {S : ControlAutomaton X U} (hS : S.IsDeterministic) {c : X → U → ℝ} {V : X → EReal}
    {x y : X} {u₁ u₂ : List U} (h : S.Steps x u₁ y) :
    qFromValue S c V x (u₁ ++ u₂) = qFromValue S c 0 x u₁ + qFromValue S c V y u₂ := by
  induction u₁ generalizing x with
  | nil => rw [ControlAutomaton.steps_nil_iff] at h; subst h; simp
  | cons u rest ih =>
    rw [ControlAutomaton.steps_cons_iff] at h
    rcases h with ⟨x₁, hx₁, hrest⟩
    have hsing := hS.post_eq_singleton hx₁
    rw [List.cons_append, qFromValue_cons_of_eq_singleton hsing, ih hrest,
      qFromValue_cons_of_eq_singleton hsing, add_assoc]

/-- Finiteness characterization of `PaperLib.Dynamics.qFromValue` for deterministic automata:
`qFromValue S c V x us < ⊤` iff `S.Steps x us y` holds for some `y` with `V y < ⊤`. -/
theorem ControlAutomaton.IsDeterministic.qFromValue_lt_top_iff
    {S : ControlAutomaton X U} (hS : S.IsDeterministic) (c : X → U → ℝ) (V : X → EReal)
    (x : X) (us : List U) :
    qFromValue S c V x us < ⊤ ↔ ∃ y, S.Steps x us y ∧ V y < ⊤ := by
  induction us generalizing x with
  | nil => simp
  | cons u rest ih =>
    by_cases hpost : S.post u x = ∅
    · simp [qFromValue_cons_of_empty hpost, hpost, ControlAutomaton.steps_cons_iff]
    · obtain ⟨x₁, hx₁⟩ := Set.nonempty_iff_ne_empty.mpr hpost
      have hsing := hS.post_eq_singleton hx₁
      rw [qFromValue_cons_of_eq_singleton hsing, coe_add_lt_top_iff, ih x₁]
      simp [hsing, ControlAutomaton.steps_cons_iff]

/-- For `V = 0` on a deterministic automaton, `qFromValue S c 0 x us < ⊤` iff `us` is feasible from
`x`. -/
theorem ControlAutomaton.IsDeterministic.qFromValue_zero_lt_top_iff
    {S : ControlAutomaton X U} (hS : S.IsDeterministic) (c : X → U → ℝ)
    (x : X) (us : List U) :
    qFromValue S c 0 x us < ⊤ ↔ ∃ y, S.Steps x us y := by
  simp [hS.qFromValue_lt_top_iff]

end QFromValue

/-! ### Bellman operators, recursive Q-extensions, and Lyapunov inequalities -/

section BellmanAndQExtensions

variable {X U : Type*}

/-- One-step value Bellman operator `(bellmanOp S c V) x := ⨅ u : U, qFromValue S c V x [u]`. -/
noncomputable def bellmanOp (S : ControlAutomaton X U) (c : X → U → ℝ) (V : X → EReal)
    (x : X) : EReal :=
  ⨅ u : U, qFromValue S c V x [u]

/-- Function-level definitional identity for `PaperLib.Dynamics.bellmanOp`. -/
theorem bellmanOp_def (S : ControlAutomaton X U) (c : X → U → ℝ) (V : X → EReal) :
    bellmanOp S c V = fun x ↦ ⨅ u : U, qFromValue S c V x [u] := by rfl

/-- Pointwise evaluation of `PaperLib.Dynamics.bellmanOp`. -/
@[grind =]
lemma bellmanOp_apply (S : ControlAutomaton X U) (c : X → U → ℝ) (V : X → EReal) (x : X) :
    bellmanOp S c V x = ⨅ u : U, qFromValue S c V x [u] := by rfl

/-- Monotonicity of `PaperLib.Dynamics.bellmanOp` with respect to pointwise inequalities
`V₁ ≤ V₂`. -/
theorem bellmanOp_mono (S : ControlAutomaton X U) (c : X → U → ℝ) {V₁ V₂ : X → EReal}
    (hV : ∀ x, V₁ x ≤ V₂ x) (x : X) :
    bellmanOp S c V₁ x ≤ bellmanOp S c V₂ x :=
  iInf_mono fun u ↦ qFromValue_mono hV x [u]

/-- One-step Q-Bellman operator `bellmanOpQ Q x us := ⨅ u' : U, Q x (us ++ [u'])`. -/
noncomputable def bellmanOpQ (Q : X → List U → EReal) (x : X) (us : List U) : EReal :=
  ⨅ u' : U, Q x (us ++ [u'])

/-- Function-level definitional identity for `PaperLib.Dynamics.bellmanOpQ`. -/
theorem bellmanOpQ_def (Q : X → List U → EReal) :
    bellmanOpQ Q = fun x us ↦ ⨅ u' : U, Q x (us ++ [u']) := by rfl

/-- Pointwise evaluation of `PaperLib.Dynamics.bellmanOpQ`. -/
@[grind =]
lemma bellmanOpQ_apply (Q : X → List U → EReal) (x : X) (us : List U) :
    bellmanOpQ Q x us = ⨅ u' : U, Q x (us ++ [u']) := by rfl

/-- Evaluating `PaperLib.Dynamics.bellmanOpQ` at `[]` on `qFromValue S c V` recovers
`bellmanOp S c V`. -/
@[simp]
lemma bellmanOpQ_qFromValue_nil (S : ControlAutomaton X U) (c : X → U → ℝ) (V : X → EReal)
    (x : X) : bellmanOpQ (qFromValue S c V) x [] = bellmanOp S c V x := by rfl

/-- Monotonicity of `PaperLib.Dynamics.bellmanOpQ` with respect to pointwise inequalities
`Q₁ ≤ Q₂`. -/
theorem bellmanOpQ_mono {Q₁ Q₂ : X → List U → EReal}
    (hQ : ∀ x us, Q₁ x us ≤ Q₂ x us) (x : X) (us : List U) :
    bellmanOpQ Q₁ x us ≤ bellmanOpQ Q₂ x us :=
  iInf_mono fun u' ↦ hQ x (us ++ [u'])

/-- Length-`k` recursive extension `qExtendFrom S c k Q₀` of `Q₀`: returns `⊥` for length `< k`,
`Q₀` at length `k`, and propagates by the worst-case Bellman backup for length `> k`. -/
noncomputable def qExtendFrom (S : ControlAutomaton X U) (c : X → U → ℝ) (k : ℕ)
    (Q₀ : X → List U → EReal) : X → List U → EReal
  | x, [] => if k = 0 then Q₀ x [] else ⊥
  | x, u :: rest =>
    if rest.length + 1 < k then ⊥
    else if rest.length + 1 = k then Q₀ x (u :: rest)
    else
      @ite EReal (S.post u x = ∅) (Classical.propDecidable _) ⊤
        ((c x u : EReal) + sSup ((fun x' ↦ qExtendFrom S c k Q₀ x' rest) '' S.post u x))

/-- On input sequences strictly shorter than `k`, `PaperLib.Dynamics.qExtendFrom` evaluates to `⊥`.
-/
@[simp]
lemma qExtendFrom_of_length_lt {S : ControlAutomaton X U} {c : X → U → ℝ} {k : ℕ}
    {Q₀ : X → List U → EReal} {x : X} {us : List U} (h : us.length < k) :
    qExtendFrom S c k Q₀ x us = ⊥ := by
  cases us with
  | nil => have hk : k ≠ 0 := Nat.ne_of_gt h; simp [qExtendFrom, hk]
  | cons u rest => have hlt : rest.length + 1 < k := h; simp [qExtendFrom, hlt]

/-- On input sequences of length equal to `k`, `PaperLib.Dynamics.qExtendFrom` agrees with `Q₀`. -/
@[simp]
lemma qExtendFrom_of_length_eq {S : ControlAutomaton X U} {c : X → U → ℝ} {k : ℕ}
    {Q₀ : X → List U → EReal} {x : X} {us : List U} (h : us.length = k) :
    qExtendFrom S c k Q₀ x us = Q₀ x us := by
  cases us with
  | nil => have hk : k = 0 := h.symm; simp [qExtendFrom, hk]
  | cons u rest => have heq : rest.length + 1 = k := h; simp [qExtendFrom, heq]

/-- On `u :: rest` with `k ≤ rest.length`, `PaperLib.Dynamics.qExtendFrom` satisfies the one-step
worst-case Bellman recursion. -/
@[simp]
lemma qExtendFrom_cons_of_le {S : ControlAutomaton X U} {c : X → U → ℝ} {k : ℕ}
    {Q₀ : X → List U → EReal} {x : X} {u : U} {rest : List U} (h : k ≤ rest.length) :
    qExtendFrom S c k Q₀ x (u :: rest) =
      @ite EReal (S.post u x = ∅) (Classical.propDecidable _) ⊤
        ((c x u : EReal) + sSup ((fun x' ↦ qExtendFrom S c k Q₀ x' rest) '' S.post u x)) := by
  have hlt : ¬ rest.length + 1 < k := by omega
  have hne : rest.length + 1 ≠ k := by omega
  simp [qExtendFrom, hlt, hne]

/-- Monotonicity of `PaperLib.Dynamics.qExtendFrom` with respect to `Q₁ ≤ Q₂`. -/
theorem qExtendFrom_mono (S : ControlAutomaton X U) (c : X → U → ℝ) (k : ℕ)
    {Q₁ Q₂ : X → List U → EReal} (hQ : ∀ x us, Q₁ x us ≤ Q₂ x us) (x : X) (us : List U) :
    qExtendFrom S c k Q₁ x us ≤ qExtendFrom S c k Q₂ x us := by
  induction us generalizing x with
  | nil =>
    by_cases hk : k = 0
    · subst hk; simpa using hQ x []
    · have hlt : ([] : List U).length < k := Nat.pos_of_ne_zero hk
      rw [qExtendFrom_of_length_lt hlt, qExtendFrom_of_length_lt hlt]
  | cons u rest ih =>
    rcases lt_trichotomy (rest.length + 1) k with hlt | heq | hgt
    · have hlt' : (u :: rest).length < k := hlt
      rw [qExtendFrom_of_length_lt hlt', qExtendFrom_of_length_lt hlt']
    · have heq' : (u :: rest).length = k := heq
      rw [qExtendFrom_of_length_eq heq', qExtendFrom_of_length_eq heq']
      exact hQ x (u :: rest)
    · have hle : k ≤ rest.length := Nat.lt_succ_iff.mp hgt
      rw [qExtendFrom_cons_of_le hle, qExtendFrom_cons_of_le hle]
      by_cases hpost : S.post u x = ∅
      · simp [hpost]
      · simp only [hpost, ↓reduceIte, coe_add_le_coe_add_iff]
        refine sSup_le ?_
        rintro _ ⟨x', hx', rfl⟩
        exact (ih x').trans (le_sSup (Set.mem_image_of_mem _ hx'))

/-- A Q-function `Q` is recursive from horizon `k` if for all `us` with `k ≤ us.length`,
`Q x (u :: us)` satisfies the one-step worst-case Bellman backup of `Q · us`. -/
def IsRecursiveQFrom (S : ControlAutomaton X U) (c : X → U → ℝ) (k : ℕ)
    (Q : X → List U → EReal) : Prop :=
  ∀ (x : X) (u : U) (us : List U), k ≤ us.length →
    Q x (u :: us) =
      @ite EReal (S.post u x = ∅) (Classical.propDecidable _) ⊤
        ((c x u : EReal) + sSup ((fun x' ↦ Q x' us) '' S.post u x))

/-- Characterization of `PaperLib.Dynamics.IsRecursiveQFrom`. -/
lemma isRecursiveQFrom_iff {S : ControlAutomaton X U} {c : X → U → ℝ} {k : ℕ}
    {Q : X → List U → EReal} :
    IsRecursiveQFrom S c k Q ↔
      ∀ (x : X) (u : U) (us : List U), k ≤ us.length →
        Q x (u :: us) =
          @ite EReal (S.post u x = ∅) (Classical.propDecidable _) ⊤
            ((c x u : EReal) + sSup ((fun x' ↦ Q x' us) '' S.post u x)) := Iff.rfl

/-- `PaperLib.Dynamics.qFromValue S c V` is recursive from horizon `0`. -/
theorem isRecursiveQFrom_qFromValue (S : ControlAutomaton X U) (c : X → U → ℝ)
    (V : X → EReal) : IsRecursiveQFrom S c 0 (qFromValue S c V) :=
  fun x u us _ ↦ qFromValue_cons S c V x u us

/-- `PaperLib.Dynamics.qExtendFrom S c k Q₀` is recursive from horizon `k`. -/
theorem isRecursiveQFrom_qExtendFrom (S : ControlAutomaton X U) (c : X → U → ℝ) (k : ℕ)
    (Q₀ : X → List U → EReal) : IsRecursiveQFrom S c k (qExtendFrom S c k Q₀) :=
  fun _ _ _ hus ↦ qExtendFrom_cons_of_le hus

/-- Recursiveness from horizon `k` implies recursiveness from every larger horizon `l ≥ k`. -/
theorem IsRecursiveQFrom.mono_le {S : ControlAutomaton X U} {c : X → U → ℝ}
    {k l : ℕ} {Q : X → List U → EReal}
    (h : IsRecursiveQFrom S c k Q) (hkl : k ≤ l) : IsRecursiveQFrom S c l Q :=
  fun x u us hus ↦ h x u us (hkl.trans hus)

/-- A value function `V` is Bellman-like for `(S, c)` if `V x ≤ bellmanOp S c V x` for all `x`. -/
def IsBellmanLikeValue (S : ControlAutomaton X U) (c : X → U → ℝ) (V : X → EReal) : Prop :=
  ∀ x, V x ≤ bellmanOp S c V x

/-- Characterization of `PaperLib.Dynamics.IsBellmanLikeValue`. -/
lemma isBellmanLikeValue_iff {S : ControlAutomaton X U} {c : X → U → ℝ} {V : X → EReal} :
    IsBellmanLikeValue S c V ↔ ∀ x, V x ≤ bellmanOp S c V x := Iff.rfl

/-- A Q-function `Q` is Bellman-like if prefixing `us` to length `k ≤ us.length` never increases
`Q x`. -/
def IsBellmanLikeQ (Q : X → List U → EReal) : Prop :=
  ∀ ⦃k l : ℕ⦄, k ≤ l → ∀ (x : X) (us : List U), us.length = l → Q x (us.take k) ≤ Q x us

/-- Characterization of `PaperLib.Dynamics.IsBellmanLikeQ`. -/
lemma isBellmanLikeQ_iff {Q : X → List U → EReal} :
    IsBellmanLikeQ Q ↔
      ∀ ⦃k l : ℕ⦄, k ≤ l → ∀ (x : X) (us : List U), us.length = l → Q x (us.take k) ≤ Q x us :=
  Iff.rfl

/-- A Q-function `Q` is Bellman-like iff appending any suffix `u₂` does not decrease `Q x u₁`. -/
theorem isBellmanLikeQ_iff_append {Q : X → List U → EReal} :
    IsBellmanLikeQ Q ↔ ∀ x u₁ u₂, Q x u₁ ≤ Q x (u₁ ++ u₂) := by
  refine ⟨fun h x u₁ u₂ ↦ ?_, fun h k l _ x us _ ↦ ?_⟩
  · have hle := h (Nat.le_add_right u₁.length u₂.length) x (u₁ ++ u₂) (List.length_append)
    simpa [List.take_left] using hle
  · conv_rhs => rw [← List.take_append_drop k us]
    exact h x (us.take k) (us.drop k)

/-- A Q-function `Q` is Bellman-like iff appending any single control `u'` does not decrease
`Q x us`. -/
theorem isBellmanLikeQ_iff_snoc {Q : X → List U → EReal} :
    IsBellmanLikeQ Q ↔ ∀ x us u', Q x us ≤ Q x (us ++ [u']) := by
  rw [isBellmanLikeQ_iff_append]
  refine ⟨fun h x us u' ↦ h x us [u'], fun h x u₁ u₂ ↦ ?_⟩
  induction u₂ generalizing u₁ with
  | nil => simp
  | cons u' rest ih =>
    calc
      Q x u₁ ≤ Q x (u₁ ++ [u']) := h x u₁ u'
      _ ≤ Q x ((u₁ ++ [u']) ++ rest) := ih (u₁ ++ [u'])
      _ = Q x (u₁ ++ u' :: rest) := by simp [List.append_assoc]

/-- A Q-function `Q` is Bellman-like iff `Q x us ≤ bellmanOpQ Q x us` for all `x` and `us`. -/
theorem isBellmanLikeQ_iff_bellmanOpQ {Q : X → List U → EReal} :
    IsBellmanLikeQ Q ↔ ∀ x us, Q x us ≤ bellmanOpQ Q x us := by
  simp only [isBellmanLikeQ_iff_snoc, bellmanOpQ_apply, le_iInf_iff]

/-- An extended-real function `L : X → EReal` is a control Lyapunov function on `Xf : Set X`
for `(S, c)` if `L = ⊤` outside `Xf`, `L` is finite (`≠ ⊥` and `≠ ⊤`) on `Xf`, and every
`x ∈ Xf` admits an input `u : U` with one-step Q-cost `qFromValue S c L x [u] ≤ L x`. -/
def IsControlLyapunovOn (S : ControlAutomaton X U) (c : X → U → ℝ) (Xf : Set X)
    (L : X → EReal) : Prop :=
  (∀ x ∉ Xf, L x = ⊤) ∧
    ∀ x ∈ Xf, L x ≠ ⊥ ∧ L x ≠ ⊤ ∧ ∃ u : U, qFromValue S c L x [u] ≤ L x

/-- Characterization of `PaperLib.Dynamics.IsControlLyapunovOn`. -/
lemma isControlLyapunovOn_iff {S : ControlAutomaton X U} {c : X → U → ℝ} {Xf : Set X}
    {L : X → EReal} :
    IsControlLyapunovOn S c Xf L ↔
      (∀ x ∉ Xf, L x = ⊤) ∧
        ∀ x ∈ Xf, L x ≠ ⊥ ∧ L x ≠ ⊤ ∧ ∃ u : U, qFromValue S c L x [u] ≤ L x := Iff.rfl

/-- For a finite input type `U` and a threshold `b ≠ ⊤`, `bellmanOp S c V x ≤ b` holds if and only
if some input `u : U` achieves `qFromValue S c V x [u] ≤ b`. -/
theorem bellmanOp_le_iff_exists_of_finite [Finite U] {S : ControlAutomaton X U}
    {c : X → U → ℝ} {V : X → EReal} {x : X} {b : EReal} (hb : b ≠ ⊤) :
    bellmanOp S c V x ≤ b ↔ ∃ u : U, qFromValue S c V x [u] ≤ b := by
  refine ⟨fun hbell ↦ ?_, fun ⟨u, hu⟩ ↦ (iInf_le _ u).trans hu⟩
  rcases isEmpty_or_nonempty U with hU | hU
  · exfalso
    rw [bellmanOp_apply, iInf_of_empty, top_le_iff] at hbell
    exact hb hbell
  · obtain ⟨u₀, hu₀⟩ := Finite.exists_min (fun u : U ↦ qFromValue S c V x [u])
    exact ⟨u₀, (le_iInf hu₀).trans hbell⟩

/-- When the input type `U` is finite, `IsControlLyapunovOn S c Xf L` is equivalent to the
Bellman decrease inequality `bellmanOp S c L x ≤ L x` on `Xf`. -/
theorem isControlLyapunovOn_iff_bellmanOp_of_finite [Finite U]
    {S : ControlAutomaton X U} {c : X → U → ℝ} {Xf : Set X} {L : X → EReal} :
    IsControlLyapunovOn S c Xf L ↔
      (∀ x ∉ Xf, L x = ⊤) ∧ ∀ x ∈ Xf, L x ≠ ⊥ ∧ L x ≠ ⊤ ∧ bellmanOp S c L x ≤ L x := by
  refine and_congr_right fun _ ↦ forall₂_congr fun x _ ↦
    and_congr_right fun _ ↦ and_congr_right fun htop ↦ ?_
  exact (bellmanOp_le_iff_exists_of_finite htop).symm

end BellmanAndQExtensions

end PaperLib.Dynamics
