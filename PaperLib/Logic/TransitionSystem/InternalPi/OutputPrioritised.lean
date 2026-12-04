module

public import PaperLib.Logic.TransitionSystem.InternalPi.LTS

/-!
# Polyadic Internal π-Calculus: Output-Prioritised Labeled Transition System

This module formalizes the output-prioritised labeled transition system for the polyadic internal
π-calculus (πI), in which bound input transitions are enabled only when the source process is
input-reactive (no silent or bound-output transition is available):

- `InternalPi.IsInputReactive`: predicate asserting that every standard transition of a process is
  a bound input, together with α-invariance, equivariance, and constructor closure/refutation laws.
- `InternalPi.OpStep`: output-prioritised process transitions `P --μ-->_op P'`, restricting
  `InternalPi.Step` to silent actions, bound outputs, or transitions from input-reactive sources,
  with action-kind characterizations, α-invariance, and permutation equivariance.
- `InternalPi.OpAgentStep`: lifting of `OpStep` to agents (`Proc ⊕ Abs`) with ground abstraction
  instantiation, constructor inversions, and inclusion into `InternalPi.AgentStep`.
- `InternalPi.opProcLTS`, `InternalPi.opAgentLTS`, and Barendregt
  fresh-binder behavioural relations (`IsPiOpWeakBisimulation`, `PiOpWeakBisim`,
  `IsPiOpExpansion`, `PiOpExpands`, `PiOpContracts`, `PiOpTraceEquiv`,
  `IsAgentOpWeakBisimulation`, `AgentOpWeakBisim`, `IsAgentOpExpansion`, `AgentOpExpands`,
  `AgentOpContracts`, `AgentOpTraceEquiv`), together with reflexivity, symmetry, α-preservation,
  equivariance, agent-embedding equivalence, and positive/negative witnesses.

All results are proved under standard Lean axioms.
-/

public section

namespace InternalPi

universe u v

/-! ### Input-Reactive Processes -/

section InputReactive

variable {Name : Type u} {Const : Type v} [DecidableEq Name]

/-- A process `P` is input-reactive if every standard transition from `P` is a bound input. -/
def IsInputReactive (env : ConstEnv Name Const) (P : Proc Name Const) : Prop :=
  ∀ μ P', Step env μ P P' → μ.isInput

/-- Definitional expansion of `IsInputReactive`. -/
lemma isInputReactive_def (env : ConstEnv Name Const) (P : Proc Name Const) :
    IsInputReactive env P = ∀ μ P', Step env μ P P' → μ.isInput := by rfl

/-- Unfolding lemma for `IsInputReactive`. -/
theorem isInputReactive_iff (env : ConstEnv Name Const) (P : Proc Name Const) :
    IsInputReactive env P ↔ ∀ μ P', Step env μ P P' → μ.isInput := Iff.rfl

namespace IsInputReactive

variable {env : ConstEnv Name Const}

/-- Input-reactivity is invariant under process α-equivalence. -/
theorem equivAlpha {P Q : Proc Name Const} (h : IsInputReactive env P) (hα : P.EquivAlpha Q) :
    IsInputReactive env Q :=
  fun μ Q' hstep => h μ Q' (.alpha hα hstep)

/-- Input-reactivity is equivariant under name permutations for a closed constant environment. -/
theorem perm (henv : env.IsClosed) (π : Equiv.Perm Name) {P : Proc Name Const}
    (h : IsInputReactive env P) : IsInputReactive env (P.perm π) := by
  intro μ Q' hstep
  have h1 : Step env (μ.perm π⁻¹) P (Q'.perm π⁻¹) := by simpa using hstep.perm henv π⁻¹
  exact (Action.perm_isInput π⁻¹ μ).mp (h _ _ h1)

/-- Equivalence form of equivariance for `IsInputReactive`. -/
theorem perm_iff (henv : env.IsClosed) (π : Equiv.Perm Name) (P : Proc Name Const) :
    IsInputReactive env (P.perm π) ↔ IsInputReactive env P :=
  ⟨fun h => by simpa using h.perm henv π⁻¹, fun h => h.perm henv π⟩

/-- The inactive process `0` is vacuously input-reactive. -/
theorem nil : IsInputReactive env (.nil : Proc Name Const) :=
  fun _ _ h => (Step.not_nil h).elim

/-- Any bound input prefix is input-reactive. -/
theorem inp {a : Name} {bs : List Name} {P : Proc Name Const} :
    IsInputReactive env (.inp a bs P) := by
  intro μ R h
  rcases Step.inp_inv h with ⟨bs', _, rfl, _⟩
  exact Action.isInput_inp a bs'

/-- Any replicated input is input-reactive. -/
theorem rep {a : Name} {bs : List Name} {P : Proc Name Const} :
    IsInputReactive env (.rep a bs P) := by
  intro μ R h
  rcases Step.rep_inv h with ⟨P', hstep, _⟩
  exact IsInputReactive.inp _ _ hstep

/-- A well-formed bound output prefix is not input-reactive. -/
theorem not_bout {a : Name} {bs : List Name} {P : Proc Name Const}
    (hnd : bs.Nodup) (ha : a ∉ bs) : ¬ IsInputReactive env (.bout a bs P) :=
  fun h => Action.isInput_bout a bs (h _ _ (.bout hnd ha))

/-- Parallel composition preserves input-reactivity. -/
theorem par {P Q : Proc Name Const} (hP : IsInputReactive env P) (hQ : IsInputReactive env Q) :
    IsInputReactive env (.par P Q) := by
  intro μ R hstep
  rcases Step.par_inv hstep with
    ⟨P', hP', _, _⟩ | ⟨Q', hQ', _, _⟩ | ⟨_, ν, P', Q', _, hP', hQ', _⟩
  · exact hP _ _ hP'
  · exact hQ _ _ hQ'
  · have hin : ν.isInput := hP _ _ hP'
    have hcomp_in : ν.comp.isInput := hQ _ _ hQ'
    have hout : ν.isOutput := (Action.comp_isInput ν).mp hcomp_in
    cases ν <;> simp at hin hout

/-- Name restriction preserves input-reactivity under a closed constant environment. -/
theorem res (henv : env.IsClosed) {x : Name} {P : Proc Name Const} (hP : IsInputReactive env P) :
    IsInputReactive env (.res x P) := by
  intro μ R hstep
  obtain ⟨_, _, P₀', hα, _, hstep₀, _⟩ := Step.res_inv hstep
  rcases (Proc.EquivAlpha.res_iff ..).mp hα with ⟨π, _, _, hbody⟩
  exact (Action.perm_isInput π μ).mp (hP _ _ (.alpha hbody.symm (hstep₀.perm henv π)))

end IsInputReactive

end InputReactive

/-! ### Output-Prioritised Process and Agent Transitions -/

section OpStep

variable {Name : Type u} {Const : Type v} [DecidableEq Name]

/-- Output-prioritised labeled transition relation on internal π-calculus processes:
bound inputs are permitted only when the source process is input-reactive, while silent actions
and bound outputs are always permitted. -/
def OpStep (env : ConstEnv Name Const) (μ : Action Name) (P P' : Proc Name Const) : Prop :=
  Step env μ P P' ∧ (IsInputReactive env P ∨ μ.isOutput ∨ μ = .tau)

/-- Definitional expansion of `OpStep`. -/
lemma opStep_def (env : ConstEnv Name Const) (μ : Action Name) (P P' : Proc Name Const) :
    OpStep env μ P P' = (Step env μ P P' ∧ (IsInputReactive env P ∨ μ.isOutput ∨ μ = .tau)) := by
  rfl

/-- Unfolding lemma for `OpStep`. -/
theorem opStep_iff (env : ConstEnv Name Const) (μ : Action Name) (P P' : Proc Name Const) :
    OpStep env μ P P' ↔ Step env μ P P' ∧ (IsInputReactive env P ∨ μ.isOutput ∨ μ = .tau) :=
  Iff.rfl

namespace OpStep

variable {env : ConstEnv Name Const}

/-- Every output-prioritised transition is a standard transition. -/
theorem toStep {μ : Action Name} {P P' : Proc Name Const} (h : OpStep env μ P P') :
    Step env μ P P' := h.1

/-- Any standard transition from an input-reactive process is an output-prioritised transition. -/
theorem of_inputReactive {μ : Action Name} {P P' : Proc Name Const}
    (hstep : Step env μ P P') (hr : IsInputReactive env P) : OpStep env μ P P' :=
  ⟨hstep, Or.inl hr⟩

/-- Any standard bound output transition is an output-prioritised transition. -/
theorem of_output {μ : Action Name} {P P' : Proc Name Const}
    (hstep : Step env μ P P') (hout : μ.isOutput) : OpStep env μ P P' :=
  ⟨hstep, Or.inr (Or.inl hout)⟩

/-- Any standard silent transition is an output-prioritised transition. -/
theorem of_tau {P P' : Proc Name Const} (hstep : Step env .tau P P') : OpStep env .tau P P' :=
  ⟨hstep, Or.inr (Or.inr rfl)⟩

/-- Silent transitions coincide in the output-prioritised and standard LTS. -/
@[simp] theorem tau_iff (P P' : Proc Name Const) :
    OpStep env .tau P P' ↔ Step env .tau P P' :=
  ⟨toStep, of_tau⟩

/-- Bound output transitions coincide in the output-prioritised and standard LTS. -/
@[simp] theorem bout_iff (a : Name) (bs : List Name) (P P' : Proc Name Const) :
    OpStep env (.bout a bs) P P' ↔ Step env (.bout a bs) P P' :=
  ⟨toStep, fun h => of_output h (Action.isOutput_bout a bs)⟩

/-- Bound input transitions in the output-prioritised LTS require an input-reactive source. -/
@[simp] theorem inp_iff (a : Name) (bs : List Name) (P P' : Proc Name Const) :
    OpStep env (.inp a bs) P P' ↔ Step env (.inp a bs) P P' ∧ IsInputReactive env P := by
  constructor
  · intro h
    refine ⟨h.1, ?_⟩
    rcases h.2 with hr | hout | hτ
    · exact hr
    · exact (Action.isOutput_inp a bs hout).elim
    · cases hτ
  · rintro ⟨hstep, hr⟩
    exact of_inputReactive hstep hr

/-- Source α-conversion for `OpStep`. -/
theorem alpha {μ : Action Name} {P P' P'' : Proc Name Const}
    (hα : P.EquivAlpha P') (h : OpStep env μ P' P'') : OpStep env μ P P'' :=
  ⟨.alpha hα h.1, h.2.imp (fun hr => hr.equivAlpha hα.symm) id⟩

/-- Equivariance of `OpStep` under name permutations for a closed constant environment. -/
theorem perm (henv : env.IsClosed) (π : Equiv.Perm Name) {μ : Action Name}
    {P P' : Proc Name Const} (h : OpStep env μ P P') :
    OpStep env (μ.perm π) (P.perm π) (P'.perm π) := by
  refine ⟨h.1.perm henv π, ?_⟩
  rcases h.2 with hr | hout | hτ
  · exact Or.inl (hr.perm henv π)
  · exact Or.inr (Or.inl ((Action.perm_isOutput π μ).mpr hout))
  · exact Or.inr (Or.inr (hτ ▸ Action.perm_tau π))

/-- Equivalence form of equivariance for `OpStep`. -/
theorem perm_iff (henv : env.IsClosed) (π : Equiv.Perm Name) (μ : Action Name)
    (P P' : Proc Name Const) :
    OpStep env (μ.perm π) (P.perm π) (P'.perm π) ↔ OpStep env μ P P' :=
  ⟨fun h => by simpa using h.perm henv π⁻¹, fun h => h.perm henv π⟩

/-- No process performs an abstraction instantiation action in `OpStep`. -/
theorem not_abs {xs : List Name} {P P' : Proc Name Const} (h : OpStep env (.abs xs) P P') :
    False := h.1.not_abs

end OpStep

/-- Output-prioritised labeled transition system on internal π-calculus agents (`Proc ⊕ Abs`),
extending `OpStep` with ground instantiation of abstractions. -/
inductive OpAgentStep (env : ConstEnv Name Const) :
    Action Name → Agent Name Const → Agent Name Const → Prop
  /-- Output-prioritised process transition lifted to agents. -/
  | proc {μ : Action Name} {P P' : Proc Name Const} :
      OpStep env μ P P' → OpAgentStep env μ (.inl P) (.inl P')
  /-- Ground instantiation of a lambda abstraction `(ys) Q --(xs)--> P`. -/
  | abs_lam {ys : List Name} {Q : Proc Name Const} {xs : List Name} {P : Proc Name Const} :
      xs.Nodup → AbsEquivAlpha ys Q xs P →
      OpAgentStep env (.abs xs) (.inr (.lam ys Q)) (.inl P)
  /-- Ground instantiation of a recursive constant `K --(xs)--> P`. -/
  | abs_const {k : Const} {xs : List Name} {P : Proc Name Const} :
      xs.Nodup → AbsEquivAlpha (env k).params (env k).body xs P →
      OpAgentStep env (.abs xs) (.inr (.const k)) (.inl P)

namespace OpAgentStep

variable {env : ConstEnv Name Const}

/-- Inversion of `OpAgentStep` from a process agent. -/
@[simp] theorem inl_iff (μ : Action Name) (P : Proc Name Const) (A : Agent Name Const) :
    OpAgentStep env μ (.inl P) A ↔ ∃ P', A = .inl P' ∧ OpStep env μ P P' :=
  ⟨fun h => by cases h with | proc hs => exact ⟨_, rfl, hs⟩, fun ⟨_, hA, hs⟩ => hA ▸ .proc hs⟩

/-- Inversion of `OpAgentStep` from a lambda abstraction agent. -/
@[simp] theorem inr_lam_iff (μ : Action Name) (ys : List Name) (Q : Proc Name Const)
    (A : Agent Name Const) :
    OpAgentStep env μ (.inr (.lam ys Q)) A ↔
      ∃ xs P, μ = .abs xs ∧ A = .inl P ∧ xs.Nodup ∧ AbsEquivAlpha ys Q xs P :=
  ⟨fun h => by cases h with | abs_lam h1 h2 => exact ⟨_, _, rfl, rfl, h1, h2⟩,
    fun ⟨_, _, hμ, hA, h1, h2⟩ => hμ ▸ hA ▸ .abs_lam h1 h2⟩

/-- Inversion of `OpAgentStep` from a constant abstraction agent. -/
@[simp] theorem inr_const_iff (μ : Action Name) (k : Const) (A : Agent Name Const) :
    OpAgentStep env μ (.inr (.const k)) A ↔
      ∃ xs P, μ = .abs xs ∧ A = .inl P ∧ xs.Nodup ∧
        AbsEquivAlpha (env k).params (env k).body xs P :=
  ⟨fun h => by cases h with | abs_const h1 h2 => exact ⟨_, _, rfl, rfl, h1, h2⟩,
    fun ⟨_, _, hμ, hA, h1, h2⟩ => hμ ▸ hA ▸ .abs_const h1 h2⟩

/-- Every output-prioritised agent transition is a standard agent transition. -/
theorem toAgentStep {μ : Action Name} {A B : Agent Name Const} (h : OpAgentStep env μ A B) :
    AgentStep env μ A B := by
  cases h with
  | proc hs => exact .proc hs.toStep
  | abs_lam hnd habs =>
    refine .absLam hnd (fun x hx hmem => ?_) habs
    rcases AbsEquivAlpha.iff.mp habs with ⟨π, hmap, hfix, _⟩
    rw [← hmap, List.mem_map] at hx
    rcases hx with ⟨y, hy, hyx⟩
    have hπx : π x = x := hfix x hmem
    have hy_eq_x : y = x := π.injective (hyx.trans hπx.symm)
    exact (Finset.mem_sdiff.mp hmem).2 (List.mem_toFinset.mpr (hy_eq_x ▸ hy))
  | abs_const hnd habs => exact .absConst hnd habs

end OpAgentStep

end OpStep

/-! ### Output-Prioritised LTS and Barendregt Fresh-Binder Behavioural Relations -/

section Relations

variable {Name : Type u} {Const : Type v} [DecidableEq Name]

/-- Relational LTS view of `OpStep` on processes. -/
def opProcLTS (env : ConstEnv Name Const) (μ : Action Name) :
    SetRel (Proc Name Const) (Proc Name Const) := {p | OpStep env μ p.1 p.2}

/-- Definitional expansion of `opProcLTS`. -/
lemma opProcLTS_def (env : ConstEnv Name Const) (μ : Action Name) :
    opProcLTS env μ = {p | OpStep env μ p.1 p.2} := by rfl

/-- Membership characterization for `opProcLTS`. -/
@[simp] theorem mem_opProcLTS_iff (env : ConstEnv Name Const) (μ : Action Name)
    (P Q : Proc Name Const) : (P, Q) ∈ opProcLTS env μ ↔ OpStep env μ P Q := Iff.rfl

/-- Relational LTS view of `OpAgentStep` on agents. -/
def opAgentLTS (env : ConstEnv Name Const) (μ : Action Name) :
    SetRel (Agent Name Const) (Agent Name Const) := {p | OpAgentStep env μ p.1 p.2}

/-- Definitional expansion of `opAgentLTS`. -/
lemma opAgentLTS_def (env : ConstEnv Name Const) (μ : Action Name) :
    opAgentLTS env μ = {p | OpAgentStep env μ p.1 p.2} := by rfl

/-- Membership characterization for `opAgentLTS`. -/
@[simp] theorem mem_opAgentLTS_iff (env : ConstEnv Name Const) (μ : Action Name)
    (A B : Agent Name Const) : (A, B) ∈ opAgentLTS env μ ↔ OpAgentStep env μ A B := Iff.rfl

/-- Barendregt fresh-binder weak bisimulation on processes in the output-prioritised LTS. -/
def IsPiOpWeakBisimulation (env : ConstEnv Name Const)
    (R : SetRel (Proc Name Const) (Proc Name Const)) : Prop :=
  R.IsSymm ∧ ∀ P Q, (P, Q) ∈ R → ∀ μ P', OpStep env μ P P' → (∀ b ∈ μ.bn, b ∉ Q.fn) →
    ∃ Q', (Q, Q') ∈ SetRel.weakStep (opProcLTS env) .tau μ ∧ (P', Q') ∈ R

/-- Definitional expansion of `IsPiOpWeakBisimulation`. -/
lemma isPiOpWeakBisimulation_def (env : ConstEnv Name Const)
    (R : SetRel (Proc Name Const) (Proc Name Const)) :
    IsPiOpWeakBisimulation env R =
      (R.IsSymm ∧ ∀ P Q, (P, Q) ∈ R → ∀ μ P', OpStep env μ P P' → (∀ b ∈ μ.bn, b ∉ Q.fn) →
        ∃ Q', (Q, Q') ∈ SetRel.weakStep (opProcLTS env) .tau μ ∧ (P', Q') ∈ R) := by rfl

/-- Unfolding lemma for `IsPiOpWeakBisimulation`. -/
theorem isPiOpWeakBisimulation_iff (env : ConstEnv Name Const)
    (R : SetRel (Proc Name Const) (Proc Name Const)) :
    IsPiOpWeakBisimulation env R ↔
      R.IsSymm ∧ ∀ P Q, (P, Q) ∈ R → ∀ μ P', OpStep env μ P P' → (∀ b ∈ μ.bn, b ∉ Q.fn) →
        ∃ Q', (Q, Q') ∈ SetRel.weakStep (opProcLTS env) .tau μ ∧ (P', Q') ∈ R := Iff.rfl

/-- Symmetry projection of `IsPiOpWeakBisimulation`. -/
lemma IsPiOpWeakBisimulation.symm {env : ConstEnv Name Const}
    {R : SetRel (Proc Name Const) (Proc Name Const)} (hR : IsPiOpWeakBisimulation env R)
    {P Q : Proc Name Const} (hPQ : (P, Q) ∈ R) : (Q, P) ∈ R := hR.1.symm P Q hPQ

/-- Simulation step projection of `IsPiOpWeakBisimulation`. -/
lemma IsPiOpWeakBisimulation.step {env : ConstEnv Name Const}
    {R : SetRel (Proc Name Const) (Proc Name Const)} (hR : IsPiOpWeakBisimulation env R)
    {P Q : Proc Name Const} (hPQ : (P, Q) ∈ R) {μ : Action Name} {P' : Proc Name Const}
    (hs : OpStep env μ P P') (hfr : ∀ b ∈ μ.bn, b ∉ Q.fn) :
    ∃ Q', (Q, Q') ∈ SetRel.weakStep (opProcLTS env) .tau μ ∧ (P', Q') ∈ R :=
  hR.2 P Q hPQ μ P' hs hfr

/-- Weak bisimilarity on internal π-calculus processes in the output-prioritised LTS. -/
def PiOpWeakBisim (env : ConstEnv Name Const) (P Q : Proc Name Const) : Prop :=
  ∃ R, IsPiOpWeakBisimulation env R ∧ (P, Q) ∈ R

/-- Definitional expansion of `PiOpWeakBisim`. -/
lemma piOpWeakBisim_def (env : ConstEnv Name Const) (P Q : Proc Name Const) :
    PiOpWeakBisim env P Q = ∃ R, IsPiOpWeakBisimulation env R ∧ (P, Q) ∈ R := by rfl

/-- Unfolding lemma for `PiOpWeakBisim`. -/
theorem piOpWeakBisim_iff (env : ConstEnv Name Const) (P Q : Proc Name Const) :
    PiOpWeakBisim env P Q ↔ ∃ R, IsPiOpWeakBisimulation env R ∧ (P, Q) ∈ R := Iff.rfl

/-- Barendregt fresh-binder expansion relation on processes in the output-prioritised LTS.
Each transition of the left process is matched by a `strictWeakStep` of the right process, while
each transition of the right process is matched by an `optStep` of the left process, so the left
process takes at most as many `τ`-steps as the right process. -/
def IsPiOpExpansion (env : ConstEnv Name Const)
    (R : SetRel (Proc Name Const) (Proc Name Const)) : Prop :=
  ∀ P Q, (P, Q) ∈ R →
    (∀ μ P', OpStep env μ P P' → (∀ b ∈ μ.bn, b ∉ Q.fn) →
      ∃ Q', (Q, Q') ∈ SetRel.strictWeakStep (opProcLTS env) .tau μ ∧ (P', Q') ∈ R) ∧
    (∀ μ Q', OpStep env μ Q Q' → (∀ b ∈ μ.bn, b ∉ P.fn) →
      ∃ P', (P, P') ∈ SetRel.optStep (opProcLTS env) .tau μ ∧ (P', Q') ∈ R)

/-- Definitional expansion of `IsPiOpExpansion`. -/
lemma isPiOpExpansion_def (env : ConstEnv Name Const)
    (R : SetRel (Proc Name Const) (Proc Name Const)) :
    IsPiOpExpansion env R =
      ∀ P Q, (P, Q) ∈ R →
        (∀ μ P', OpStep env μ P P' → (∀ b ∈ μ.bn, b ∉ Q.fn) →
          ∃ Q', (Q, Q') ∈ SetRel.strictWeakStep (opProcLTS env) .tau μ ∧ (P', Q') ∈ R) ∧
        (∀ μ Q', OpStep env μ Q Q' → (∀ b ∈ μ.bn, b ∉ P.fn) →
          ∃ P', (P, P') ∈ SetRel.optStep (opProcLTS env) .tau μ ∧ (P', Q') ∈ R) := by rfl

/-- Unfolding lemma for `IsPiOpExpansion`. -/
theorem isPiOpExpansion_iff (env : ConstEnv Name Const)
    (R : SetRel (Proc Name Const) (Proc Name Const)) :
    IsPiOpExpansion env R ↔
      ∀ P Q, (P, Q) ∈ R →
        (∀ μ P', OpStep env μ P P' → (∀ b ∈ μ.bn, b ∉ Q.fn) →
          ∃ Q', (Q, Q') ∈ SetRel.strictWeakStep (opProcLTS env) .tau μ ∧ (P', Q') ∈ R) ∧
        (∀ μ Q', OpStep env μ Q Q' → (∀ b ∈ μ.bn, b ∉ P.fn) →
          ∃ P', (P, P') ∈ SetRel.optStep (opProcLTS env) .tau μ ∧ (P', Q') ∈ R) := Iff.rfl

/-- Left simulation step projection of `IsPiOpExpansion`. -/
lemma IsPiOpExpansion.step_left {env : ConstEnv Name Const}
    {R : SetRel (Proc Name Const) (Proc Name Const)} (hR : IsPiOpExpansion env R)
    {P Q : Proc Name Const} (hPQ : (P, Q) ∈ R) {μ : Action Name} {P' : Proc Name Const}
    (hs : OpStep env μ P P') (hfr : ∀ b ∈ μ.bn, b ∉ Q.fn) :
    ∃ Q', (Q, Q') ∈ SetRel.strictWeakStep (opProcLTS env) .tau μ ∧ (P', Q') ∈ R :=
  (hR P Q hPQ).1 μ P' hs hfr

/-- Right simulation step projection of `IsPiOpExpansion`. -/
lemma IsPiOpExpansion.step_right {env : ConstEnv Name Const}
    {R : SetRel (Proc Name Const) (Proc Name Const)} (hR : IsPiOpExpansion env R)
    {P Q : Proc Name Const} (hPQ : (P, Q) ∈ R) {μ : Action Name} {Q' : Proc Name Const}
    (hs : OpStep env μ Q Q') (hfr : ∀ b ∈ μ.bn, b ∉ P.fn) :
    ∃ P', (P, P') ∈ SetRel.optStep (opProcLTS env) .tau μ ∧ (P', Q') ∈ R :=
  (hR P Q hPQ).2 μ Q' hs hfr

/-- Expansion preorder on internal π-calculus processes in the output-prioritised LTS.
`PiOpExpands env P Q` means that `P` is at least as efficient as `Q`, taking at most as many
`τ`-steps as `Q` (opposite to the Sangiorgi–Walker `P ≳ Q` orientation). -/
def PiOpExpands (env : ConstEnv Name Const) (P Q : Proc Name Const) : Prop :=
  ∃ R, IsPiOpExpansion env R ∧ (P, Q) ∈ R

/-- Definitional expansion of `PiOpExpands`. -/
lemma piOpExpands_def (env : ConstEnv Name Const) (P Q : Proc Name Const) :
    PiOpExpands env P Q = ∃ R, IsPiOpExpansion env R ∧ (P, Q) ∈ R := by rfl

/-- Unfolding lemma for `PiOpExpands`. -/
theorem piOpExpands_iff (env : ConstEnv Name Const) (P Q : Proc Name Const) :
    PiOpExpands env P Q ↔ ∃ R, IsPiOpExpansion env R ∧ (P, Q) ∈ R := Iff.rfl

/-- Contraction preorder on internal π-calculus processes (dual of `PiOpExpands`).
`PiOpContracts env P Q` means `PiOpExpands env Q P`, i.e., `P` takes at least as many `τ`-steps
as `Q`. -/
def PiOpContracts (env : ConstEnv Name Const) (P Q : Proc Name Const) : Prop :=
  PiOpExpands env Q P

/-- Definitional expansion of `PiOpContracts`. -/
lemma piOpContracts_def (env : ConstEnv Name Const) (P Q : Proc Name Const) :
    PiOpContracts env P Q = PiOpExpands env Q P := by rfl

/-- Unfolding lemma for `PiOpContracts`. -/
@[simp] theorem piOpContracts_iff (env : ConstEnv Name Const) (P Q : Proc Name Const) :
    PiOpContracts env P Q ↔ PiOpExpands env Q P := Iff.rfl

/-- Fresh-binder weak trace equivalence on internal π-calculus processes in the
output-prioritised LTS. -/
def PiOpTraceEquiv (env : ConstEnv Name Const) (P Q : Proc Name Const) : Prop :=
  ∀ s : Trace Name, s.IsWellFormed (P.fn ∪ Q.fn) →
    (SetRel.HasWeakTrace (opProcLTS env) .tau P s ↔
      SetRel.HasWeakTrace (opProcLTS env) .tau Q s)

/-- Definitional expansion of `PiOpTraceEquiv`. -/
lemma piOpTraceEquiv_def (env : ConstEnv Name Const) (P Q : Proc Name Const) :
    PiOpTraceEquiv env P Q =
      ∀ s : Trace Name, s.IsWellFormed (P.fn ∪ Q.fn) →
        (SetRel.HasWeakTrace (opProcLTS env) .tau P s ↔
          SetRel.HasWeakTrace (opProcLTS env) .tau Q s) := by rfl

/-- Unfolding lemma for `PiOpTraceEquiv`. -/
theorem piOpTraceEquiv_iff (env : ConstEnv Name Const) (P Q : Proc Name Const) :
    PiOpTraceEquiv env P Q ↔
      ∀ s : Trace Name, s.IsWellFormed (P.fn ∪ Q.fn) →
        (SetRel.HasWeakTrace (opProcLTS env) .tau P s ↔
          SetRel.HasWeakTrace (opProcLTS env) .tau Q s) := Iff.rfl

/-- Barendregt fresh-binder weak bisimulation on agents in the output-prioritised LTS. -/
def IsAgentOpWeakBisimulation (env : ConstEnv Name Const)
    (R : SetRel (Agent Name Const) (Agent Name Const)) : Prop :=
  R.IsSymm ∧ ∀ A B, (A, B) ∈ R → ∀ μ A', OpAgentStep env μ A A' →
    (∀ b ∈ μ.bn, b ∉ Agent.fn B) →
    ∃ B', (B, B') ∈ SetRel.weakStep (opAgentLTS env) .tau μ ∧ (A', B') ∈ R

/-- Definitional expansion of `IsAgentOpWeakBisimulation`. -/
lemma isAgentOpWeakBisimulation_def (env : ConstEnv Name Const)
    (R : SetRel (Agent Name Const) (Agent Name Const)) :
    IsAgentOpWeakBisimulation env R =
      (R.IsSymm ∧ ∀ A B, (A, B) ∈ R → ∀ μ A', OpAgentStep env μ A A' →
        (∀ b ∈ μ.bn, b ∉ Agent.fn B) →
        ∃ B', (B, B') ∈ SetRel.weakStep (opAgentLTS env) .tau μ ∧ (A', B') ∈ R) := by rfl

/-- Unfolding lemma for `IsAgentOpWeakBisimulation`. -/
theorem isAgentOpWeakBisimulation_iff (env : ConstEnv Name Const)
    (R : SetRel (Agent Name Const) (Agent Name Const)) :
    IsAgentOpWeakBisimulation env R ↔
      R.IsSymm ∧ ∀ A B, (A, B) ∈ R → ∀ μ A', OpAgentStep env μ A A' →
        (∀ b ∈ μ.bn, b ∉ Agent.fn B) →
        ∃ B', (B, B') ∈ SetRel.weakStep (opAgentLTS env) .tau μ ∧ (A', B') ∈ R := Iff.rfl

/-- Symmetry projection of `IsAgentOpWeakBisimulation`. -/
lemma IsAgentOpWeakBisimulation.symm {env : ConstEnv Name Const}
    {R : SetRel (Agent Name Const) (Agent Name Const)} (hR : IsAgentOpWeakBisimulation env R)
    {A B : Agent Name Const} (hAB : (A, B) ∈ R) : (B, A) ∈ R := hR.1.symm A B hAB

/-- Simulation step projection of `IsAgentOpWeakBisimulation`. -/
lemma IsAgentOpWeakBisimulation.step {env : ConstEnv Name Const}
    {R : SetRel (Agent Name Const) (Agent Name Const)} (hR : IsAgentOpWeakBisimulation env R)
    {A B : Agent Name Const} (hAB : (A, B) ∈ R) {μ : Action Name} {A' : Agent Name Const}
    (hs : OpAgentStep env μ A A') (hfr : ∀ b ∈ μ.bn, b ∉ Agent.fn B) :
    ∃ B', (B, B') ∈ SetRel.weakStep (opAgentLTS env) .tau μ ∧ (A', B') ∈ R :=
  hR.2 A B hAB μ A' hs hfr

/-- Weak bisimilarity on internal π-calculus agents in the output-prioritised LTS. -/
def AgentOpWeakBisim (env : ConstEnv Name Const) (A B : Agent Name Const) : Prop :=
  ∃ R, IsAgentOpWeakBisimulation env R ∧ (A, B) ∈ R

/-- Definitional expansion of `AgentOpWeakBisim`. -/
lemma agentOpWeakBisim_def (env : ConstEnv Name Const) (A B : Agent Name Const) :
    AgentOpWeakBisim env A B = ∃ R, IsAgentOpWeakBisimulation env R ∧ (A, B) ∈ R := by rfl

/-- Unfolding lemma for `AgentOpWeakBisim`. -/
theorem agentOpWeakBisim_iff (env : ConstEnv Name Const) (A B : Agent Name Const) :
    AgentOpWeakBisim env A B ↔ ∃ R, IsAgentOpWeakBisimulation env R ∧ (A, B) ∈ R := Iff.rfl

/-- Barendregt fresh-binder expansion relation on agents in the output-prioritised LTS.
Each transition of the left agent is matched by a `strictWeakStep` of the right agent, while
each transition of the right agent is matched by an `optStep` of the left agent, so the left
agent takes at most as many `τ`-steps as the right agent. -/
def IsAgentOpExpansion (env : ConstEnv Name Const)
    (R : SetRel (Agent Name Const) (Agent Name Const)) : Prop :=
  ∀ A B, (A, B) ∈ R →
    (∀ μ A', OpAgentStep env μ A A' → (∀ b ∈ μ.bn, b ∉ Agent.fn B) →
      ∃ B', (B, B') ∈ SetRel.strictWeakStep (opAgentLTS env) .tau μ ∧ (A', B') ∈ R) ∧
    (∀ μ B', OpAgentStep env μ B B' → (∀ b ∈ μ.bn, b ∉ Agent.fn A) →
      ∃ A', (A, A') ∈ SetRel.optStep (opAgentLTS env) .tau μ ∧ (A', B') ∈ R)

/-- Definitional expansion of `IsAgentOpExpansion`. -/
lemma isAgentOpExpansion_def (env : ConstEnv Name Const)
    (R : SetRel (Agent Name Const) (Agent Name Const)) :
    IsAgentOpExpansion env R =
      ∀ A B, (A, B) ∈ R →
        (∀ μ A', OpAgentStep env μ A A' → (∀ b ∈ μ.bn, b ∉ Agent.fn B) →
          ∃ B', (B, B') ∈ SetRel.strictWeakStep (opAgentLTS env) .tau μ ∧ (A', B') ∈ R) ∧
        (∀ μ B', OpAgentStep env μ B B' → (∀ b ∈ μ.bn, b ∉ Agent.fn A) →
          ∃ A', (A, A') ∈ SetRel.optStep (opAgentLTS env) .tau μ ∧ (A', B') ∈ R) := by rfl

/-- Unfolding lemma for `IsAgentOpExpansion`. -/
theorem isAgentOpExpansion_iff (env : ConstEnv Name Const)
    (R : SetRel (Agent Name Const) (Agent Name Const)) :
    IsAgentOpExpansion env R ↔
      ∀ A B, (A, B) ∈ R →
        (∀ μ A', OpAgentStep env μ A A' → (∀ b ∈ μ.bn, b ∉ Agent.fn B) →
          ∃ B', (B, B') ∈ SetRel.strictWeakStep (opAgentLTS env) .tau μ ∧ (A', B') ∈ R) ∧
        (∀ μ B', OpAgentStep env μ B B' → (∀ b ∈ μ.bn, b ∉ Agent.fn A) →
          ∃ A', (A, A') ∈ SetRel.optStep (opAgentLTS env) .tau μ ∧ (A', B') ∈ R) := Iff.rfl

/-- Left simulation step projection of `IsAgentOpExpansion`. -/
lemma IsAgentOpExpansion.step_left {env : ConstEnv Name Const}
    {R : SetRel (Agent Name Const) (Agent Name Const)} (hR : IsAgentOpExpansion env R)
    {A B : Agent Name Const} (hAB : (A, B) ∈ R) {μ : Action Name} {A' : Agent Name Const}
    (hs : OpAgentStep env μ A A') (hfr : ∀ b ∈ μ.bn, b ∉ Agent.fn B) :
    ∃ B', (B, B') ∈ SetRel.strictWeakStep (opAgentLTS env) .tau μ ∧ (A', B') ∈ R :=
  (hR A B hAB).1 μ A' hs hfr

/-- Right simulation step projection of `IsAgentOpExpansion`. -/
lemma IsAgentOpExpansion.step_right {env : ConstEnv Name Const}
    {R : SetRel (Agent Name Const) (Agent Name Const)} (hR : IsAgentOpExpansion env R)
    {A B : Agent Name Const} (hAB : (A, B) ∈ R) {μ : Action Name} {B' : Agent Name Const}
    (hs : OpAgentStep env μ B B') (hfr : ∀ b ∈ μ.bn, b ∉ Agent.fn A) :
    ∃ A', (A, A') ∈ SetRel.optStep (opAgentLTS env) .tau μ ∧ (A', B') ∈ R :=
  (hR A B hAB).2 μ B' hs hfr

/-- Expansion preorder on internal π-calculus agents in the output-prioritised LTS.
`AgentOpExpands env A B` means that `A` is at least as efficient as `B`, taking at most as many
`τ`-steps as `B` (opposite to the Sangiorgi–Walker `A ≳ B` orientation). -/
def AgentOpExpands (env : ConstEnv Name Const) (A B : Agent Name Const) : Prop :=
  ∃ R, IsAgentOpExpansion env R ∧ (A, B) ∈ R

/-- Definitional expansion of `AgentOpExpands`. -/
lemma agentOpExpands_def (env : ConstEnv Name Const) (A B : Agent Name Const) :
    AgentOpExpands env A B = ∃ R, IsAgentOpExpansion env R ∧ (A, B) ∈ R := by rfl

/-- Unfolding lemma for `AgentOpExpands`. -/
theorem agentOpExpands_iff (env : ConstEnv Name Const) (A B : Agent Name Const) :
    AgentOpExpands env A B ↔ ∃ R, IsAgentOpExpansion env R ∧ (A, B) ∈ R := Iff.rfl

/-- Contraction preorder on internal π-calculus agents (dual of `AgentOpExpands`).
`AgentOpContracts env A B` means `AgentOpExpands env B A`, i.e., `A` takes at least as many
`τ`-steps as `B`. -/
def AgentOpContracts (env : ConstEnv Name Const) (A B : Agent Name Const) : Prop :=
  AgentOpExpands env B A

/-- Definitional expansion of `AgentOpContracts`. -/
lemma agentOpContracts_def (env : ConstEnv Name Const) (A B : Agent Name Const) :
    AgentOpContracts env A B = AgentOpExpands env B A := by rfl

/-- Unfolding lemma for `AgentOpContracts`. -/
@[simp] theorem agentOpContracts_iff (env : ConstEnv Name Const) (A B : Agent Name Const) :
    AgentOpContracts env A B ↔ AgentOpExpands env B A := Iff.rfl

/-- Fresh-binder weak trace equivalence on internal π-calculus agents in the
output-prioritised LTS. -/
def AgentOpTraceEquiv (env : ConstEnv Name Const) (A B : Agent Name Const) : Prop :=
  ∀ s : Trace Name, s.IsWellFormed (Agent.fn A ∪ Agent.fn B) →
    (SetRel.HasWeakTrace (opAgentLTS env) .tau A s ↔
      SetRel.HasWeakTrace (opAgentLTS env) .tau B s)

/-- Definitional expansion of `AgentOpTraceEquiv`. -/
lemma agentOpTraceEquiv_def (env : ConstEnv Name Const) (A B : Agent Name Const) :
    AgentOpTraceEquiv env A B =
      ∀ s : Trace Name, s.IsWellFormed (Agent.fn A ∪ Agent.fn B) →
        (SetRel.HasWeakTrace (opAgentLTS env) .tau A s ↔
          SetRel.HasWeakTrace (opAgentLTS env) .tau B s) := by rfl

/-- Unfolding lemma for `AgentOpTraceEquiv`. -/
theorem agentOpTraceEquiv_iff (env : ConstEnv Name Const) (A B : Agent Name Const) :
    AgentOpTraceEquiv env A B ↔
      ∀ s : Trace Name, s.IsWellFormed (Agent.fn A ∪ Agent.fn B) →
        (SetRel.HasWeakTrace (opAgentLTS env) .tau A s ↔
          SetRel.HasWeakTrace (opAgentLTS env) .tau B s) := Iff.rfl

end Relations

/-! ### Reflexivity, Symmetry, α-Equivalence, Equivariance, and Agent Embedding -/

section BehaviouralProps

variable {Name : Type u} {Const : Type v} [DecidableEq Name] {env : ConstEnv Name Const}

/-- Every output-prioritised expansion yields a weak bisimulation via its symmetrization. -/
theorem IsPiOpExpansion.isPiOpWeakBisimulation_union_inv
    {R : SetRel (Proc Name Const) (Proc Name Const)} (hR : IsPiOpExpansion env R) :
    IsPiOpWeakBisimulation env (R ∪ R.inv) := by
  refine ⟨⟨fun _ _ h => h.elim Or.inr Or.inl⟩, fun P Q hPQ μ P' hs hfr => ?_⟩
  rcases hPQ with hPQ | hQP
  · obtain ⟨Q', hQ', hr⟩ := hR.step_left hPQ hs hfr
    exact ⟨Q', SetRel.strictWeakStep_subset_weakStep _ _ _ hQ', Or.inl hr⟩
  · obtain ⟨Q', hQ', hr⟩ := hR.step_right hQP hs hfr
    exact ⟨Q', SetRel.mem_weakStep_iff.mpr
      ⟨Q, Q', SetRel.tauStar_refl _ _ _, hQ', SetRel.tauStar_refl _ _ _⟩, Or.inr hr⟩

/-- Reflexivity of `PiOpWeakBisim`. -/
theorem PiOpWeakBisim.refl (env : ConstEnv Name Const) (P : Proc Name Const) :
    PiOpWeakBisim env P P :=
  ⟨SetRel.id, ⟨⟨fun _ _ h => h.symm⟩, fun _ _ hPQ _ P' hs _ =>
    ⟨P', hPQ ▸ SetRel.mem_weakStep_of_step Action.tau hs, rfl⟩⟩, rfl⟩

/-- Symmetry of `PiOpWeakBisim`. -/
theorem PiOpWeakBisim.symm {P Q : Proc Name Const} (h : PiOpWeakBisim env P Q) :
    PiOpWeakBisim env Q P := by
  rcases h with ⟨R, hR, hPQ⟩
  exact ⟨R, hR, hR.symm hPQ⟩

/-- Reflexivity of `PiOpExpands`. -/
theorem PiOpExpands.refl (env : ConstEnv Name Const) (P : Proc Name Const) :
    PiOpExpands env P P :=
  ⟨SetRel.id, fun _ _ hPQ =>
    ⟨fun _ P' hs _ => ⟨P', hPQ ▸ SetRel.mem_strictWeakStep_of_step Action.tau hs, rfl⟩,
     fun _ Q' hs _ => ⟨Q', hPQ.symm ▸ SetRel.mem_optStep_iff.mpr (Or.inl hs), rfl⟩⟩, rfl⟩

/-- Output-prioritised expansion implies weak bisimilarity. -/
theorem PiOpExpands.weakBisim {P Q : Proc Name Const} (h : PiOpExpands env P Q) :
    PiOpWeakBisim env P Q := by
  rcases h with ⟨R, hR, hPQ⟩
  exact ⟨R ∪ R.inv, hR.isPiOpWeakBisimulation_union_inv, Or.inl hPQ⟩

/-- Reflexivity of `PiOpContracts`. -/
theorem PiOpContracts.refl (env : ConstEnv Name Const) (P : Proc Name Const) :
    PiOpContracts env P P := PiOpExpands.refl env P

/-- Output-prioritised contraction implies weak bisimilarity. -/
theorem PiOpContracts.weakBisim {P Q : Proc Name Const} (h : PiOpContracts env P Q) :
    PiOpWeakBisim env P Q := (PiOpExpands.weakBisim h).symm

/-- Reflexivity of `PiOpTraceEquiv`. -/
theorem PiOpTraceEquiv.refl (env : ConstEnv Name Const) (P : Proc Name Const) :
    PiOpTraceEquiv env P P := fun _ _ => Iff.rfl

/-- Symmetry of `PiOpTraceEquiv`. -/
theorem PiOpTraceEquiv.symm {P Q : Proc Name Const} (h : PiOpTraceEquiv env P Q) :
    PiOpTraceEquiv env Q P := fun s hs => (h s (by rwa [Finset.union_comm])).symm

/-- Reflexivity of `AgentOpWeakBisim`. -/
theorem AgentOpWeakBisim.refl (env : ConstEnv Name Const) (A : Agent Name Const) :
    AgentOpWeakBisim env A A :=
  ⟨SetRel.id, ⟨⟨fun _ _ h => h.symm⟩, fun _ _ hAB _ A' hs _ =>
    ⟨A', hAB ▸ SetRel.mem_weakStep_of_step Action.tau hs, rfl⟩⟩, rfl⟩

/-- Symmetry of `AgentOpWeakBisim`. -/
theorem AgentOpWeakBisim.symm {A B : Agent Name Const} (h : AgentOpWeakBisim env A B) :
    AgentOpWeakBisim env B A := by
  rcases h with ⟨R, hR, hAB⟩
  exact ⟨R, hR, hR.symm hAB⟩

/-- Reflexivity of `AgentOpExpands`. -/
theorem AgentOpExpands.refl (env : ConstEnv Name Const) (A : Agent Name Const) :
    AgentOpExpands env A A :=
  ⟨SetRel.id, fun _ _ hAB =>
    ⟨fun _ A' hs _ => ⟨A', hAB ▸ SetRel.mem_strictWeakStep_of_step Action.tau hs, rfl⟩,
     fun _ B' hs _ => ⟨B', hAB.symm ▸ SetRel.mem_optStep_iff.mpr (Or.inl hs), rfl⟩⟩, rfl⟩

/-- Reflexivity of `AgentOpContracts`. -/
theorem AgentOpContracts.refl (env : ConstEnv Name Const) (A : Agent Name Const) :
    AgentOpContracts env A A := AgentOpExpands.refl env A

/-- Reflexivity of `AgentOpTraceEquiv`. -/
theorem AgentOpTraceEquiv.refl (env : ConstEnv Name Const) (A : Agent Name Const) :
    AgentOpTraceEquiv env A A := fun _ _ => Iff.rfl

/-- Symmetry of `AgentOpTraceEquiv`. -/
theorem AgentOpTraceEquiv.symm {A B : Agent Name Const} (h : AgentOpTraceEquiv env A B) :
    AgentOpTraceEquiv env B A := fun s hs => (h s (by rwa [Finset.union_comm])).symm

end BehaviouralProps

namespace Proc.EquivAlpha

variable {Name : Type u} {Const : Type v} [DecidableEq Name]

/-- Process α-equivalence is a strong bisimulation on the output-prioritised πI LTS. -/
theorem isOpStrongBisimulation (env : ConstEnv Name Const) :
    SetRel.IsStrongBisimulation (opProcLTS env) {p | Proc.EquivAlpha p.1 p.2} := by
  rw [SetRel.isStrongBisimulation_iff]
  exact ⟨⟨fun _ _ h => h.symm⟩, fun _ _ hPQ _ P' hstep =>
    ⟨P', OpStep.alpha hPQ.symm hstep, Proc.EquivAlpha.refl P'⟩⟩

/-- α-equivalent processes expand one another in the output-prioritised LTS. -/
theorem piOpExpands (env : ConstEnv Name Const) {P Q : Proc Name Const}
    (h : Proc.EquivAlpha P Q) : PiOpExpands env P Q :=
  ⟨{p | Proc.EquivAlpha p.1 p.2}, fun _ _ hPQ =>
    ⟨fun _ P' hs _ => ⟨P', SetRel.mem_strictWeakStep_of_step Action.tau (OpStep.alpha hPQ.symm hs),
       Proc.EquivAlpha.refl P'⟩,
     fun _ Q' hs _ => ⟨Q', SetRel.mem_optStep_iff.mpr (Or.inl (OpStep.alpha hPQ hs)),
       Proc.EquivAlpha.refl Q'⟩⟩, h⟩

/-- α-equivalent processes are weakly bisimilar in the output-prioritised LTS. -/
theorem piOpWeakBisim (env : ConstEnv Name Const) {P Q : Proc Name Const}
    (h : Proc.EquivAlpha P Q) : PiOpWeakBisim env P Q := (h.piOpExpands env).weakBisim

/-- α-equivalent processes are weakly trace equivalent in the output-prioritised LTS. -/
theorem piOpTraceEquiv (env : ConstEnv Name Const) {P Q : Proc Name Const}
    (h : Proc.EquivAlpha P Q) : PiOpTraceEquiv env P Q := by
  have hwt : SetRel.WeakTraceEquiv (opProcLTS env) .tau P Q :=
    ((SetRel.strongBisim_iff.mpr ⟨_, isOpStrongBisimulation env,
      h⟩).expands .tau).weakBisim.weakTraceEquiv
  intro s hs
  exact (SetRel.weakTraceEquiv_iff.mp hwt) s fun μ hμ =>
    (Action.isVisible_iff μ).mp ((Trace.isVisible_iff s).mp hs.isVisible μ hμ)

end Proc.EquivAlpha

section EquivarianceAndEmbedding

variable {Name : Type u} {Const : Type v} [DecidableEq Name] {env : ConstEnv Name Const}

private theorem bn_perm_notMem_fn {π : Equiv.Perm Name} {μ : Action Name} {V : Proc Name Const}
    (hfr : ∀ b ∈ μ.bn, b ∉ V.fn) : ∀ b' ∈ (μ.perm π).bn, b' ∉ (V.perm π).fn := by
  intro b' hb' hmem
  rw [Action.perm_bn, List.mem_map] at hb'
  rcases hb' with ⟨b, hb, rfl⟩
  rw [Proc.fn_perm, Finset.mem_image] at hmem
  rcases hmem with ⟨y, hy, hyb⟩
  exact hfr b hb (π.injective hyb ▸ hy)

private theorem tauStar_opProcLTS_perm (henv : env.IsClosed) (π : Equiv.Perm Name)
    {P Q : Proc Name Const} (h : (P, Q) ∈ SetRel.tauStar (opProcLTS env) .tau) :
    (P.perm π, Q.perm π) ∈ SetRel.tauStar (opProcLTS env) .tau := by
  rw [SetRel.mem_tauStar_iff] at h ⊢
  induction h with
  | refl => exact .refl
  | tail _ hs ih => exact ih.tail (by simpa using hs.perm henv π)

private theorem optStep_opProcLTS_perm_iff (henv : env.IsClosed) (π : Equiv.Perm Name)
    (μ : Action Name) (P Q : Proc Name Const) :
    (P.perm π, Q.perm π) ∈ SetRel.optStep (opProcLTS env) .tau (μ.perm π) ↔
      (P, Q) ∈ SetRel.optStep (opProcLTS env) .tau μ := by
  simp only [SetRel.mem_optStep_iff, mem_opProcLTS_iff, OpStep.perm_iff henv]
  have hμ : μ.perm π = .tau ↔ μ = .tau :=
    ⟨fun h => by simpa using congrArg (Action.perm π⁻¹) h, fun h => h ▸ Action.perm_tau π⟩
  have hPQ : P.perm π = Q.perm π ↔ P = Q :=
    ⟨fun h => by simpa using congrArg (Proc.perm π⁻¹) h, fun h => h ▸ rfl⟩
  rw [hμ, hPQ]

private theorem weakStep_opProcLTS_perm (henv : env.IsClosed) (π : Equiv.Perm Name)
    {μ : Action Name} {P Q : Proc Name Const}
    (h : (P, Q) ∈ SetRel.weakStep (opProcLTS env) .tau μ) :
    (P.perm π, Q.perm π) ∈ SetRel.weakStep (opProcLTS env) .tau (μ.perm π) := by
  rcases SetRel.mem_weakStep_iff.mp h with ⟨P₁, P₂, h1, h2, h3⟩
  exact SetRel.mem_weakStep_iff.mpr ⟨P₁.perm π, P₂.perm π, tauStar_opProcLTS_perm henv π h1,
    (optStep_opProcLTS_perm_iff henv π μ P₁ P₂).mpr h2, tauStar_opProcLTS_perm henv π h3⟩

private theorem strictWeakStep_opProcLTS_perm (henv : env.IsClosed) (π : Equiv.Perm Name)
    {μ : Action Name} {P Q : Proc Name Const}
    (h : (P, Q) ∈ SetRel.strictWeakStep (opProcLTS env) .tau μ) :
    (P.perm π, Q.perm π) ∈ SetRel.strictWeakStep (opProcLTS env) .tau (μ.perm π) := by
  rcases SetRel.mem_strictWeakStep_iff.mp h with ⟨P₁, P₂, h1, h2, h3⟩
  exact SetRel.mem_strictWeakStep_iff.mpr ⟨P₁.perm π, P₂.perm π, tauStar_opProcLTS_perm henv π h1,
    h2.perm henv π, tauStar_opProcLTS_perm henv π h3⟩

private theorem weakWordStep_opProcLTS_perm (henv : env.IsClosed) (π : Equiv.Perm Name)
    {s : Trace Name} {P Q : Proc Name Const}
    (h : (P, Q) ∈ SetRel.weakWordStep (opProcLTS env) .tau s) :
    (P.perm π, Q.perm π) ∈ SetRel.weakWordStep (opProcLTS env) .tau (s.map (Action.perm π)) := by
  induction s generalizing P with
  | nil =>
    rw [List.map_nil, SetRel.weakWordStep_nil]
    rw [SetRel.weakWordStep_nil] at h
    exact tauStar_opProcLTS_perm henv π h
  | cons μ s ih =>
    rw [List.map_cons, SetRel.mem_weakWordStep_cons_iff]
    rcases SetRel.mem_weakWordStep_cons_iff.mp h with ⟨P₁, P₂, h1, h2, h3⟩
    exact ⟨P₁.perm π, P₂.perm π, tauStar_opProcLTS_perm henv π h1,
      (optStep_opProcLTS_perm_iff henv π μ P₁ P₂).mpr h2, ih h3⟩

private theorem hasWeakTrace_opProcLTS_perm_iff (henv : env.IsClosed) (π : Equiv.Perm Name)
    (P : Proc Name Const) (s : Trace Name) :
    SetRel.HasWeakTrace (opProcLTS env) .tau (P.perm π) (s.map (Action.perm π)) ↔
      SetRel.HasWeakTrace (opProcLTS env) .tau P s := by
  simp only [SetRel.hasWeakTrace_iff]
  refine ⟨fun ⟨Q, hQ⟩ => ⟨Q.perm π⁻¹, ?_⟩,
    fun ⟨Q, hQ⟩ => ⟨Q.perm π, weakWordStep_opProcLTS_perm henv π hQ⟩⟩
  have h' := weakWordStep_opProcLTS_perm henv π⁻¹ hQ
  simpa [List.map_map, Function.comp_def] using h'

/-- Equivariance of weak bisimilarity on `opProcLTS`. -/
theorem PiOpWeakBisim.perm (henv : env.IsClosed) (π : Equiv.Perm Name) {P Q : Proc Name Const}
    (h : PiOpWeakBisim env P Q) : PiOpWeakBisim env (P.perm π) (Q.perm π) := by
  rcases h with ⟨R, hR, hPQ⟩
  refine ⟨{p | (p.1.perm π⁻¹, p.2.perm π⁻¹) ∈ R}, ?_, by simpa using hPQ⟩
  refine ⟨⟨fun _ _ h' => hR.symm h'⟩, fun U V hUV μ U' hs hfr => ?_⟩
  obtain ⟨V', hV', hr⟩ := hR.step hUV (hs.perm henv π⁻¹) (bn_perm_notMem_fn hfr)
  exact ⟨V'.perm π, by simpa using weakStep_opProcLTS_perm henv π hV', by simpa using hr⟩

/-- Equivariance of expansion on `opProcLTS`. -/
theorem PiOpExpands.perm (henv : env.IsClosed) (π : Equiv.Perm Name) {P Q : Proc Name Const}
    (h : PiOpExpands env P Q) : PiOpExpands env (P.perm π) (Q.perm π) := by
  rcases h with ⟨R, hR, hPQ⟩
  refine ⟨{p | (p.1.perm π⁻¹, p.2.perm π⁻¹) ∈ R}, ?_, by simpa using hPQ⟩
  refine fun U V hUV => ⟨fun μ U' hs hfr => ?_, fun μ V' hs hfr => ?_⟩
  · obtain ⟨V', hV', hr⟩ := hR.step_left hUV (hs.perm henv π⁻¹) (bn_perm_notMem_fn hfr)
    exact ⟨V'.perm π, by simpa using strictWeakStep_opProcLTS_perm henv π hV', by simpa using hr⟩
  · obtain ⟨U', hU', hr⟩ := hR.step_right hUV (hs.perm henv π⁻¹) (bn_perm_notMem_fn hfr)
    exact ⟨U'.perm π, by simpa using (optStep_opProcLTS_perm_iff henv π _ _ _).mpr hU',
      by simpa using hr⟩

/-- Equivariance of contraction on `opProcLTS`. -/
theorem PiOpContracts.perm (henv : env.IsClosed) (π : Equiv.Perm Name) {P Q : Proc Name Const}
    (h : PiOpContracts env P Q) : PiOpContracts env (P.perm π) (Q.perm π) :=
  PiOpExpands.perm henv π h

/-- Equivariance of fresh-binder weak trace equivalence on `opProcLTS`. -/
theorem PiOpTraceEquiv.perm (henv : env.IsClosed) (π : Equiv.Perm Name) {P Q : Proc Name Const}
    (h : PiOpTraceEquiv env P Q) : PiOpTraceEquiv env (P.perm π) (Q.perm π) := by
  intro s hs
  have hfn : (P.perm π).fn ∪ (Q.perm π).fn = (P.fn ∪ Q.fn).image π := by
    rw [Proc.fn_perm, Proc.fn_perm, Finset.image_union]
  have hs' : Trace.IsWellFormed (s.map (Action.perm π⁻¹)) (P.fn ∪ Q.fn) := by
    have h1 := (Trace.isWellFormed_map_perm π⁻¹ s ((P.perm π).fn ∪ (Q.perm π).fn)).mpr hs
    rw [hfn, Finset.image_image] at h1
    simpa [Function.comp_def] using h1
  have hmap : (s.map (Action.perm π⁻¹)).map (Action.perm π) = s := by
    simp [List.map_map, Function.comp_def]
  rw [← hmap, hasWeakTrace_opProcLTS_perm_iff henv π P, hasWeakTrace_opProcLTS_perm_iff henv π Q]
  exact h (s.map (Action.perm π⁻¹)) hs'

private theorem tauStar_opAgentLTS_inl_iff (P : Proc Name Const) (A : Agent Name Const) :
    ((.inl P), A) ∈ SetRel.tauStar (opAgentLTS env) .tau ↔
      ∃ P', A = .inl P' ∧ (P, P') ∈ SetRel.tauStar (opProcLTS env) .tau := by
  constructor
  · intro h; rw [SetRel.mem_tauStar_iff] at h
    induction h with
    | refl => exact ⟨P, rfl, SetRel.tauStar_refl _ _ _⟩
    | tail _ hs ih =>
      rcases ih with ⟨P₁, rfl, h1⟩; rcases (OpAgentStep.inl_iff ..).mp hs with ⟨P₂, rfl, h2⟩
      exact ⟨P₂, rfl, SetRel.tauStar_tail h1 h2⟩
  · rintro ⟨P', rfl, h⟩; rw [SetRel.mem_tauStar_iff] at h ⊢
    induction h with | refl => exact .refl | tail _ hs ih => exact ih.tail (.proc hs)

private theorem optStep_opAgentLTS_inl_iff (μ : Action Name) (P : Proc Name Const)
    (A : Agent Name Const) :
    ((.inl P), A) ∈ SetRel.optStep (opAgentLTS env) .tau μ ↔
      ∃ P', A = .inl P' ∧ (P, P') ∈ SetRel.optStep (opProcLTS env) .tau μ := by
  simp only [SetRel.mem_optStep_iff, mem_opAgentLTS_iff, OpAgentStep.inl_iff, mem_opProcLTS_iff]
  refine ⟨fun h => h.elim (fun ⟨P', hA, hs⟩ => ⟨P', hA, Or.inl hs⟩)
      (fun ⟨hμ, hA⟩ => ⟨P, hA.symm, Or.inr ⟨hμ, rfl⟩⟩),
    fun ⟨P', hA, h⟩ => h.elim (fun hs => Or.inl ⟨P', hA, hs⟩)
      (fun ⟨hμ, hP⟩ => Or.inr ⟨hμ, hA ▸ hP ▸ rfl⟩)⟩

private theorem weakStep_opAgentLTS_inl_iff (μ : Action Name) (P : Proc Name Const)
    (A : Agent Name Const) :
    ((.inl P), A) ∈ SetRel.weakStep (opAgentLTS env) .tau μ ↔
      ∃ P', A = .inl P' ∧ (P, P') ∈ SetRel.weakStep (opProcLTS env) .tau μ := by
  refine ⟨fun h => ?_, fun ⟨P', hA, h⟩ => ?_⟩
  · rcases SetRel.mem_weakStep_iff.mp h with ⟨A₁, A₂, h1, h2, h3⟩
    rcases (tauStar_opAgentLTS_inl_iff P A₁).mp h1 with ⟨P₁, rfl, h1'⟩
    rcases (optStep_opAgentLTS_inl_iff μ P₁ A₂).mp h2 with ⟨P₂, rfl, h2'⟩
    rcases (tauStar_opAgentLTS_inl_iff P₂ A).mp h3 with ⟨P', rfl, h3'⟩
    exact ⟨P', rfl, SetRel.mem_weakStep_iff.mpr ⟨P₁, P₂, h1', h2', h3'⟩⟩
  · subst hA; rcases SetRel.mem_weakStep_iff.mp h with ⟨P₁, P₂, h1, h2, h3⟩
    exact SetRel.mem_weakStep_iff.mpr ⟨.inl P₁, .inl P₂,
      (tauStar_opAgentLTS_inl_iff ..).mpr ⟨P₁, rfl, h1⟩,
      (optStep_opAgentLTS_inl_iff ..).mpr ⟨P₂, rfl, h2⟩,
      (tauStar_opAgentLTS_inl_iff ..).mpr ⟨P', rfl, h3⟩⟩

private theorem strictWeakStep_opAgentLTS_inl_iff (μ : Action Name) (P : Proc Name Const)
    (A : Agent Name Const) :
    ((.inl P), A) ∈ SetRel.strictWeakStep (opAgentLTS env) .tau μ ↔
      ∃ P', A = .inl P' ∧ (P, P') ∈ SetRel.strictWeakStep (opProcLTS env) .tau μ := by
  refine ⟨fun h => ?_, fun ⟨P', hA, h⟩ => ?_⟩
  · rcases SetRel.mem_strictWeakStep_iff.mp h with ⟨A₁, A₂, h1, h2, h3⟩
    rcases (tauStar_opAgentLTS_inl_iff P A₁).mp h1 with ⟨P₁, rfl, h1'⟩
    rcases (OpAgentStep.inl_iff μ P₁ A₂).mp h2 with ⟨P₂, rfl, h2'⟩
    rcases (tauStar_opAgentLTS_inl_iff P₂ A).mp h3 with ⟨P', rfl, h3'⟩
    exact ⟨P', rfl, SetRel.mem_strictWeakStep_iff.mpr ⟨P₁, P₂, h1', h2', h3'⟩⟩
  · subst hA; rcases SetRel.mem_strictWeakStep_iff.mp h with ⟨P₁, P₂, h1, h2, h3⟩
    exact SetRel.mem_strictWeakStep_iff.mpr ⟨.inl P₁, .inl P₂,
      (tauStar_opAgentLTS_inl_iff ..).mpr ⟨P₁, rfl, h1⟩, .proc h2,
      (tauStar_opAgentLTS_inl_iff ..).mpr ⟨P', rfl, h3⟩⟩

/-- Weak bisimilarity on process agents in `opAgentLTS` coincides with `PiOpWeakBisim`. -/
theorem agentOpWeakBisim_inl_iff (P Q : Proc Name Const) :
    AgentOpWeakBisim env (.inl P) (.inl Q) ↔ PiOpWeakBisim env P Q := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rcases h with ⟨R, hR, hPQ⟩
    refine ⟨{p | (.inl p.1, .inl p.2) ∈ R},
      ⟨⟨fun _ _ h' => hR.symm h'⟩, fun U V hUV μ U' hs hfr => ?_⟩, hPQ⟩
    obtain ⟨B, hB, hr⟩ := hR.step hUV (.proc hs) (by simpa using hfr)
    rcases (weakStep_opAgentLTS_inl_iff ..).mp hB with ⟨V', rfl, hV'⟩; exact ⟨V', hV', hr⟩
  · rcases h with ⟨R, hR, hPQ⟩
    refine ⟨{p | ∃ U V, p.1 = .inl U ∧ p.2 = .inl V ∧ (U, V) ∈ R},
      ⟨⟨by rintro _ _ ⟨U, V, rfl, rfl, h'⟩; exact ⟨V, U, rfl, rfl, hR.symm h'⟩⟩, ?_⟩,
      ⟨P, Q, rfl, rfl, hPQ⟩⟩
    rintro _ _ ⟨U, V, rfl, rfl, hUV⟩ μ A' hs hfr
    rcases (OpAgentStep.inl_iff ..).mp hs with ⟨U', rfl, hU'⟩
    obtain ⟨V', hV', hr⟩ := hR.step hUV hU' (by simpa using hfr)
    exact ⟨.inl V', (weakStep_opAgentLTS_inl_iff ..).mpr ⟨V', rfl, hV'⟩, ⟨U', V', rfl, rfl, hr⟩⟩

/-- Expansion on process agents in `opAgentLTS` coincides with `PiOpExpands`. -/
theorem agentOpExpands_inl_iff (P Q : Proc Name Const) :
    AgentOpExpands env (.inl P) (.inl Q) ↔ PiOpExpands env P Q := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rcases h with ⟨R, hR, hPQ⟩
    refine ⟨{p | (.inl p.1, .inl p.2) ∈ R},
      fun U V hUV => ⟨fun μ U' hs hfr => ?_, fun μ V' hs hfr => ?_⟩, hPQ⟩
    · obtain ⟨B, hB, hr⟩ := hR.step_left hUV (.proc hs) (by simpa using hfr)
      rcases (strictWeakStep_opAgentLTS_inl_iff ..).mp hB with ⟨V', rfl, hV'⟩; exact ⟨V', hV', hr⟩
    · obtain ⟨A, hA, hr⟩ := hR.step_right hUV (.proc hs) (by simpa using hfr)
      rcases (optStep_opAgentLTS_inl_iff ..).mp hA with ⟨U', rfl, hU'⟩; exact ⟨U', hU', hr⟩
  · rcases h with ⟨R, hR, hPQ⟩
    refine ⟨{p | ∃ U V, p.1 = .inl U ∧ p.2 = .inl V ∧ (U, V) ∈ R}, ?_, ⟨P, Q, rfl, rfl, hPQ⟩⟩
    rintro _ _ ⟨U, V, rfl, rfl, hUV⟩; refine ⟨fun μ A' hs hfr => ?_, fun μ B' hs hfr => ?_⟩
    · rcases (OpAgentStep.inl_iff ..).mp hs with ⟨U', rfl, hU'⟩
      obtain ⟨V', hV', hr⟩ := hR.step_left hUV hU' (by simpa using hfr)
      exact ⟨.inl V', (strictWeakStep_opAgentLTS_inl_iff ..).mpr ⟨V', rfl, hV'⟩,
        ⟨U', V', rfl, rfl, hr⟩⟩
    · rcases (OpAgentStep.inl_iff ..).mp hs with ⟨V', rfl, hV'⟩
      obtain ⟨U', hU', hr⟩ := hR.step_right hUV hV' (by simpa using hfr)
      exact ⟨.inl U', (optStep_opAgentLTS_inl_iff ..).mpr ⟨U', rfl, hU'⟩, ⟨U', V', rfl, rfl, hr⟩⟩

end EquivarianceAndEmbedding

/-! ### Positive and Negative Witnesses -/

section Witnesses

variable {Name : Type u} {Const : Type v} [DecidableEq Name]

/-- Positive witness: for any name `a`, the input-reactive process `a().0` performs an
output-prioritised input transition. -/
theorem exists_opStep_input_of_inputReactive (env : ConstEnv Name Const) (a : Name) :
    ∃ (P P' : Proc Name Const),
      IsInputReactive env P ∧ OpStep env (.inp a []) P P' :=
  ⟨.inp a [] .nil, .nil, IsInputReactive.inp,
    OpStep.of_inputReactive (.inp List.nodup_nil (by simp)) IsInputReactive.inp⟩

/-- Negative witness: for any names `a` and `b`, the process `a().0 | b̄().0` performs a standard
input transition on `a` and an output-prioritised output transition on `b`, yet cannot perform an
output-prioritised input transition on `a`. -/
theorem exists_step_not_opStep (env : ConstEnv Name Const) (a b : Name) :
    ∃ (P P₁ P₂ : Proc Name Const),
      Step env (.inp a []) P P₁ ∧
      OpStep env (.bout b []) P P₂ ∧
      ¬ OpStep env (.inp a []) P P₁ := by
  refine ⟨.par (.inp a [] .nil) (.bout b [] .nil),
    .par .nil (.bout b [] .nil),
    .par (.inp a [] .nil) .nil,
    .parL (.inp List.nodup_nil (by simp)) (by simp),
    (OpStep.bout_iff ..).mpr (.parR (.bout List.nodup_nil (by simp)) (by simp)),
    fun h => ?_⟩
  have hr : IsInputReactive env (.par (.inp a [] .nil) (.bout b [] .nil)) :=
    ((OpStep.inp_iff ..).mp h).2
  have hbout : Step env (.bout b []) (.par (.inp a [] .nil) (.bout b [] .nil))
      (.par (.inp a [] .nil) .nil) :=
    .parR (.bout List.nodup_nil (by simp)) (by simp)
  exact Action.isInput_bout b [] (hr _ _ hbout)

end Witnesses

end InternalPi

end
