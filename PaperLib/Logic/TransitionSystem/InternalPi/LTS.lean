module

public import PaperLib.Logic.TransitionSystem.InternalPi.StaticContext
public import PaperLib.Logic.Bisimulation.Expansion
import Mathlib.Data.Finset.Insert

/-!
# Polyadic Internal π-Calculus: Standard Labeled Transition System and Metatheory

This module formalizes the standard labeled transition system (LTS) of the polyadic internal
π-calculus (πI), together with its core metatheory and Barendregt fresh-binder behavioural
relations built on `PaperLib.Logic.Bisimulation.Expansion`:

- `InternalPi.Step`: standard process transitions `P --μ--> P'` enforcing bound-name freshness
  (bound names of `μ` are pairwise distinct and do not occur free in `P`), with source
  α-conversion, input/bound-output prefixes, parallel composition, restriction, bound
  synchronization, replicated input, and constant unfolding.
- `InternalPi.AgentStep`: extension of `Step` to agents (`Proc ⊕ Abs`) via ground abstraction
  instantiation `(b̃)`, with constructor inversion lemmas and free-name functions `Abs.fn` and
  `Agent.fn`.
- `InternalPi.procLTS`, `InternalPi.agentLTS`, and Barendregt fresh-binder behavioural relations
  (`PiStrongBisim`, `PiWeakBisim`, `PiDivWeakBisim`, `PiExpands`, `PiContracts`, `PiTraceEquiv`,
  `AgentWeakBisim`, `AgentExpands`, `AgentContracts`, `AgentTraceEquiv`).
- Core metatheory: `Step.not_abs`, `Step.isWellFormed`, `Step.fn_action_subset`, `Step.fn_subset`,
  `Step.perm`/`perm_iff`, `Step.resList`, `Step.exists_fresh_bn`, α-equivalence as a strong
  bisimulation, equivariance of behavioural relations, and process-to-agent embedding equivalences.
- Structural inversions for all process constructors (`not_nil`, `inp_inv`, `bout_inv`, `rep_inv`,
  `conApp_inv`, `par_inv`, `res_inv`, `res_inv_of_notMem`, `resList_inv_of_notMem`).
- Subject-polarity and non-interaction invariance (`hasFreeIn_of_inp`, `hasFreeOut_of_bout`,
  `hasFreeIn_subset`, `hasFreeOut_subset`, `cannotInteractProc_tau`, `cannotInteractProc_tauStar`,
  `par_tau_of_cannotInteractProc`, `staticCtx_tau_of_cannotInteractCtx`,
  `tauStar_staticCtx_of_cannotInteractCtx`).

## Formalization Notes

None.

All results are proved under standard Lean axioms.
-/

public section

namespace InternalPi

universe u v

private theorem absEquivAlpha_const_perm {Name : Type u} {Const : Type v} [DecidableEq Name]
    {env : ConstEnv Name Const} (henv : env.IsClosed) (π : Equiv.Perm Name)
    {k : Const} {xs : List Name} {P : Proc Name Const}
    (habs : AbsEquivAlpha (env k).params (env k).body xs P) :
    AbsEquivAlpha (env k).params (env k).body (xs.map π) (P.perm π) := by
  rcases AbsEquivAlpha.iff.mp habs with ⟨τ, hmap, _, hbody⟩
  refine AbsEquivAlpha.iff.mpr ⟨π * τ, by simp [← List.map_map, hmap], fun z hz => ?_, ?_⟩
  · exact ((Finset.mem_sdiff.mp hz).2 (henv.body_fn_subset k (Finset.mem_sdiff.mp hz).1)).elim
  · simpa [Proc.perm_mul] using hbody.perm π

/-! ### Standard Process and Agent LTS -/

/-- Standard labeled transition system for processes of the polyadic internal π-calculus,
enforcing bound-name freshness relative to the source process's free names. -/
inductive Step {Name : Type u} {Const : Type v} [DecidableEq Name] (env : ConstEnv Name Const) :
    Action Name → Proc Name Const → Proc Name Const → Prop
  /-- Source α-conversion (`alpha`). -/
  | alpha {μ : Action Name} {P P' P'' : Proc Name Const} :
      P.EquivAlpha P' → Step env μ P' P'' → Step env μ P P''
  /-- Bound input prefix (`pre`). -/
  | inp {a : Name} {bs : List Name} {P : Proc Name Const} :
      bs.Nodup → a ∉ bs → Step env (.inp a bs) (.inp a bs P) P
  /-- Bound output prefix (`pre`). -/
  | bout {a : Name} {bs : List Name} {P : Proc Name Const} :
      bs.Nodup → a ∉ bs → Step env (.bout a bs) (.bout a bs P) P
  /-- Left parallel transition (`parL`). -/
  | parL {μ : Action Name} {P P' Q : Proc Name Const} :
      Step env μ P P' → (∀ b ∈ μ.bn, b ∉ Q.fn) → Step env μ (.par P Q) (.par P' Q)
  /-- Right parallel transition (`parR`). -/
  | parR {μ : Action Name} {P Q Q' : Proc Name Const} :
      Step env μ Q Q' → (∀ b ∈ μ.bn, b ∉ P.fn) → Step env μ (.par P Q) (.par P Q')
  /-- Name restriction (`res`). -/
  | res {μ : Action Name} {x : Name} {P P' : Proc Name Const} :
      Step env μ P P' → x ∉ μ.names → Step env μ (.res x P) (.res x P')
  /-- Bound synchronization (`com`). -/
  | com {μ : Action Name} {P P' Q Q' : Proc Name Const} :
      Step env μ P P' → Step env μ.comp Q Q' → μ.isIO →
      Step env .tau (.par P Q) (Proc.resList μ.bn (.par P' Q'))
  /-- Replicated input (`rep`). -/
  | rep {μ : Action Name} {a : Name} {bs : List Name} {P P' : Proc Name Const} :
      Step env μ (.inp a bs P) P' → Step env μ (.rep a bs P) (.par P' (.rep a bs P))
  /-- Constant unfolding (`con`). -/
  | con {μ : Action Name} {k : Const} {xs : List Name} {P P' : Proc Name Const} :
      AbsEquivAlpha (env k).params (env k).body xs P → Step env μ P P' →
      (∀ b ∈ μ.bn, b ∉ xs) → Step env μ (.conApp k xs) P'

/-- Standard labeled transition system for agents (`Proc ⊕ Abs`), extending `Step` with ground
instantiation of abstractions (`abs`). -/
inductive AgentStep {Name : Type u} {Const : Type v} [DecidableEq Name]
    (env : ConstEnv Name Const) : Action Name → Agent Name Const → Agent Name Const → Prop
  /-- Process transition lifted to agents. -/
  | proc {μ : Action Name} {P P' : Proc Name Const} :
      Step env μ P P' → AgentStep env μ (.inl P) (.inl P')
  /-- Ground instantiation of a lambda abstraction `(ys) Q --(xs)--> P`. -/
  | absLam {xs ys : List Name} {Q P : Proc Name Const} :
      xs.Nodup → (∀ x ∈ xs, x ∉ (Q.fn \ ys.toFinset)) →
      AbsEquivAlpha ys Q xs P → AgentStep env (.abs xs) (.inr (.lam ys Q)) (.inl P)
  /-- Ground instantiation of a recursive constant `K --(xs)--> P`. -/
  | absConst {k : Const} {xs : List Name} {P : Proc Name Const} :
      xs.Nodup → AbsEquivAlpha (env k).params (env k).body xs P →
      AgentStep env (.abs xs) (.inr (.const k)) (.inl P)

namespace AgentStep

variable {Name : Type u} {Const : Type v} [DecidableEq Name] {env : ConstEnv Name Const}

@[simp] theorem inl_iff (μ : Action Name) (P : Proc Name Const) (A : Agent Name Const) :
    AgentStep env μ (.inl P) A ↔ ∃ P', A = .inl P' ∧ Step env μ P P' :=
  ⟨fun h => by cases h with | proc hs => exact ⟨_, rfl, hs⟩, fun ⟨_, hA, hs⟩ => hA ▸ .proc hs⟩

@[simp] theorem inr_lam_iff (μ : Action Name) (ys : List Name) (Q : Proc Name Const)
    (A : Agent Name Const) :
    AgentStep env μ (.inr (.lam ys Q)) A ↔
      ∃ xs P, μ = .abs xs ∧ A = .inl P ∧ xs.Nodup ∧
        (∀ x ∈ xs, x ∉ Q.fn \ ys.toFinset) ∧ AbsEquivAlpha ys Q xs P :=
  ⟨fun h => by cases h with | absLam h1 h2 h3 => exact ⟨_, _, rfl, rfl, h1, h2, h3⟩,
    fun ⟨_, _, hμ, hA, h1, h2, h3⟩ => hμ ▸ hA ▸ .absLam h1 h2 h3⟩

@[simp] theorem inr_const_iff (μ : Action Name) (k : Const) (A : Agent Name Const) :
    AgentStep env μ (.inr (.const k)) A ↔
      ∃ xs P, μ = .abs xs ∧ A = .inl P ∧ xs.Nodup ∧
        AbsEquivAlpha (env k).params (env k).body xs P :=
  ⟨fun h => by cases h with | absConst h1 h2 => exact ⟨_, _, rfl, rfl, h1, h2⟩,
    fun ⟨_, _, hμ, hA, h1, h2⟩ => hμ ▸ hA ▸ .absConst h1 h2⟩

end AgentStep

/-! ### Free Names of Abstractions and Agents -/

section AgentFn

variable {Name : Type u} {Const : Type v}

/-- Free names of an abstraction (recursive constants are closed and have no free names). -/
def Abs.fn [DecidableEq Name] : Abs Name Const → Finset Name
  | .lam xs P => P.fn \ xs.toFinset
  | .const _ => ∅

/-- Definitional expansion of `Abs.fn`. -/
lemma Abs.fn_def [DecidableEq Name] (F : Abs Name Const) :
    F.fn = match F with | .lam xs P => P.fn \ xs.toFinset | .const _ => ∅ := by
  cases F <;> rfl

@[simp] theorem Abs.fn_lam [DecidableEq Name] (xs : List Name) (P : Proc Name Const) :
    (Abs.lam xs P).fn = P.fn \ xs.toFinset := by rfl

@[simp] theorem Abs.fn_const [DecidableEq Name] (k : Const) :
    (Abs.const k : Abs Name Const).fn = ∅ := by rfl

/-- Free names of an agent (`Proc ⊕ Abs`). -/
def Agent.fn [DecidableEq Name] : Agent Name Const → Finset Name
  | .inl P => P.fn
  | .inr F => F.fn

/-- Definitional expansion of `Agent.fn`. -/
lemma Agent.fn_def [DecidableEq Name] (A : Agent Name Const) :
    Agent.fn A = match A with | .inl P => P.fn | .inr F => F.fn := by
  cases A <;> rfl

@[simp] theorem Agent.fn_inl [DecidableEq Name] (P : Proc Name Const) :
    Agent.fn (.inl P : Agent Name Const) = P.fn := by rfl

@[simp] theorem Agent.fn_inr [DecidableEq Name] (F : Abs Name Const) :
    Agent.fn (.inr F : Agent Name Const) = F.fn := by rfl

end AgentFn

/-! ### LTS Wrappers and Barendregt Fresh-Binder Behavioural Relations -/

section Relations

variable {Name : Type u} {Const : Type v} [DecidableEq Name]

/-- Relational LTS view of `Step` on processes. -/
def procLTS (env : ConstEnv Name Const) (μ : Action Name) :
    SetRel (Proc Name Const) (Proc Name Const) := {p | Step env μ p.1 p.2}

/-- Definitional expansion of `procLTS`. -/
lemma procLTS_def (env : ConstEnv Name Const) (μ : Action Name) :
    procLTS env μ = {p | Step env μ p.1 p.2} := by rfl

@[simp] theorem mem_procLTS_iff (env : ConstEnv Name Const) (μ : Action Name)
    (P Q : Proc Name Const) : (P, Q) ∈ procLTS env μ ↔ Step env μ P Q := Iff.rfl

/-- Relational LTS view of `AgentStep` on agents. -/
def agentLTS (env : ConstEnv Name Const) (μ : Action Name) :
    SetRel (Agent Name Const) (Agent Name Const) := {p | AgentStep env μ p.1 p.2}

/-- Definitional expansion of `agentLTS`. -/
lemma agentLTS_def (env : ConstEnv Name Const) (μ : Action Name) :
    agentLTS env μ = {p | AgentStep env μ p.1 p.2} := by rfl

@[simp] theorem mem_agentLTS_iff (env : ConstEnv Name Const) (μ : Action Name)
    (A B : Agent Name Const) : (A, B) ∈ agentLTS env μ ↔ AgentStep env μ A B := Iff.rfl

/-- Barendregt fresh-binder strong bisimulation on internal π-calculus processes. -/
def IsPiStrongBisimulation (env : ConstEnv Name Const)
    (R : SetRel (Proc Name Const) (Proc Name Const)) : Prop :=
  R.IsSymm ∧ ∀ P Q, (P, Q) ∈ R → ∀ μ P', Step env μ P P' →
    (∀ b ∈ μ.bn, b ∉ Q.fn) → ∃ Q', Step env μ Q Q' ∧ (P', Q') ∈ R

/-- Definitional expansion of `IsPiStrongBisimulation`. -/
lemma isPiStrongBisimulation_def (env : ConstEnv Name Const)
    (R : SetRel (Proc Name Const) (Proc Name Const)) :
    IsPiStrongBisimulation env R =
      (R.IsSymm ∧ ∀ P Q, (P, Q) ∈ R → ∀ μ P', Step env μ P P' →
        (∀ b ∈ μ.bn, b ∉ Q.fn) → ∃ Q', Step env μ Q Q' ∧ (P', Q') ∈ R) := by rfl

@[simp] theorem isPiStrongBisimulation_iff (env : ConstEnv Name Const)
    (R : SetRel (Proc Name Const) (Proc Name Const)) :
    IsPiStrongBisimulation env R ↔
      R.IsSymm ∧ ∀ P Q, (P, Q) ∈ R → ∀ μ P', Step env μ P P' →
        (∀ b ∈ μ.bn, b ∉ Q.fn) → ∃ Q', Step env μ Q Q' ∧ (P', Q') ∈ R := Iff.rfl

/-- Symmetry of pairs in a fresh-binder strong bisimulation. -/
lemma IsPiStrongBisimulation.symm {env : ConstEnv Name Const}
    {R : SetRel (Proc Name Const) (Proc Name Const)} (hR : IsPiStrongBisimulation env R)
    {P Q : Proc Name Const} (hPQ : (P, Q) ∈ R) : (Q, P) ∈ R :=
  have : R.IsSymm := hR.1
  R.symm hPQ

/-- Forward step of a fresh-binder strong bisimulation. -/
lemma IsPiStrongBisimulation.step {env : ConstEnv Name Const}
    {R : SetRel (Proc Name Const) (Proc Name Const)} (hR : IsPiStrongBisimulation env R)
    {P Q : Proc Name Const} (hPQ : (P, Q) ∈ R) {μ : Action Name} {P' : Proc Name Const}
    (hs : Step env μ P P') (hfr : ∀ b ∈ μ.bn, b ∉ Q.fn) :
    ∃ Q', Step env μ Q Q' ∧ (P', Q') ∈ R := hR.2 P Q hPQ μ P' hs hfr

/-- Strong bisimilarity on internal π-calculus processes (with fresh-binder side-condition). -/
def PiStrongBisim (env : ConstEnv Name Const) (P Q : Proc Name Const) : Prop :=
  ∃ R, IsPiStrongBisimulation env R ∧ (P, Q) ∈ R

/-- Definitional expansion of `PiStrongBisim`. -/
lemma piStrongBisim_def (env : ConstEnv Name Const) (P Q : Proc Name Const) :
    PiStrongBisim env P Q = (∃ R, IsPiStrongBisimulation env R ∧ (P, Q) ∈ R) := by rfl

@[simp] theorem piStrongBisim_iff (env : ConstEnv Name Const) (P Q : Proc Name Const) :
    PiStrongBisim env P Q ↔ ∃ R, IsPiStrongBisimulation env R ∧ (P, Q) ∈ R := Iff.rfl

/-- Barendregt fresh-binder weak bisimulation on internal π-calculus processes. -/
def IsPiWeakBisimulation (env : ConstEnv Name Const)
    (R : SetRel (Proc Name Const) (Proc Name Const)) : Prop :=
  R.IsSymm ∧ ∀ P Q, (P, Q) ∈ R → ∀ μ P', Step env μ P P' →
    (∀ b ∈ μ.bn, b ∉ Q.fn) →
    ∃ Q', (Q, Q') ∈ SetRel.weakStep (procLTS env) .tau μ ∧ (P', Q') ∈ R

/-- Definitional expansion of `IsPiWeakBisimulation`. -/
lemma isPiWeakBisimulation_def (env : ConstEnv Name Const)
    (R : SetRel (Proc Name Const) (Proc Name Const)) :
    IsPiWeakBisimulation env R =
      (R.IsSymm ∧ ∀ P Q, (P, Q) ∈ R → ∀ μ P', Step env μ P P' →
        (∀ b ∈ μ.bn, b ∉ Q.fn) →
        ∃ Q', (Q, Q') ∈ SetRel.weakStep (procLTS env) .tau μ ∧ (P', Q') ∈ R) := by rfl

@[simp] theorem isPiWeakBisimulation_iff (env : ConstEnv Name Const)
    (R : SetRel (Proc Name Const) (Proc Name Const)) :
    IsPiWeakBisimulation env R ↔
      R.IsSymm ∧ ∀ P Q, (P, Q) ∈ R → ∀ μ P', Step env μ P P' →
        (∀ b ∈ μ.bn, b ∉ Q.fn) →
        ∃ Q', (Q, Q') ∈ SetRel.weakStep (procLTS env) .tau μ ∧ (P', Q') ∈ R := Iff.rfl

/-- Symmetry of pairs in a fresh-binder weak bisimulation. -/
lemma IsPiWeakBisimulation.symm {env : ConstEnv Name Const}
    {R : SetRel (Proc Name Const) (Proc Name Const)} (hR : IsPiWeakBisimulation env R)
    {P Q : Proc Name Const} (hPQ : (P, Q) ∈ R) : (Q, P) ∈ R :=
  have : R.IsSymm := hR.1
  R.symm hPQ

/-- Forward step of a fresh-binder weak bisimulation. -/
lemma IsPiWeakBisimulation.step {env : ConstEnv Name Const}
    {R : SetRel (Proc Name Const) (Proc Name Const)} (hR : IsPiWeakBisimulation env R)
    {P Q : Proc Name Const} (hPQ : (P, Q) ∈ R) {μ : Action Name} {P' : Proc Name Const}
    (hs : Step env μ P P') (hfr : ∀ b ∈ μ.bn, b ∉ Q.fn) :
    ∃ Q', (Q, Q') ∈ SetRel.weakStep (procLTS env) .tau μ ∧ (P', Q') ∈ R :=
  hR.2 P Q hPQ μ P' hs hfr

/-- Weak bisimilarity on internal π-calculus processes (with fresh-binder side-condition). -/
def PiWeakBisim (env : ConstEnv Name Const) (P Q : Proc Name Const) : Prop :=
  ∃ R, IsPiWeakBisimulation env R ∧ (P, Q) ∈ R

/-- Definitional expansion of `PiWeakBisim`. -/
lemma piWeakBisim_def (env : ConstEnv Name Const) (P Q : Proc Name Const) :
    PiWeakBisim env P Q = (∃ R, IsPiWeakBisimulation env R ∧ (P, Q) ∈ R) := by rfl

@[simp] theorem piWeakBisim_iff (env : ConstEnv Name Const) (P Q : Proc Name Const) :
    PiWeakBisim env P Q ↔ ∃ R, IsPiWeakBisimulation env R ∧ (P, Q) ∈ R := Iff.rfl

/-- Barendregt fresh-binder divergence-respecting weak bisimulation on processes. -/
def IsPiDivWeakBisimulation (env : ConstEnv Name Const)
    (R : SetRel (Proc Name Const) (Proc Name Const)) : Prop :=
  IsPiWeakBisimulation env R ∧
    ∀ P Q, (P, Q) ∈ R →
      (SetRel.Diverges (procLTS env) .tau P ↔ SetRel.Diverges (procLTS env) .tau Q)

/-- Definitional expansion of `IsPiDivWeakBisimulation`. -/
lemma isPiDivWeakBisimulation_def (env : ConstEnv Name Const)
    (R : SetRel (Proc Name Const) (Proc Name Const)) :
    IsPiDivWeakBisimulation env R =
      (IsPiWeakBisimulation env R ∧
        ∀ P Q, (P, Q) ∈ R →
          (SetRel.Diverges (procLTS env) .tau P ↔
            SetRel.Diverges (procLTS env) .tau Q)) := by rfl

@[simp] theorem isPiDivWeakBisimulation_iff (env : ConstEnv Name Const)
    (R : SetRel (Proc Name Const) (Proc Name Const)) :
    IsPiDivWeakBisimulation env R ↔
      IsPiWeakBisimulation env R ∧
        ∀ P Q, (P, Q) ∈ R →
          (SetRel.Diverges (procLTS env) .tau P ↔
            SetRel.Diverges (procLTS env) .tau Q) := Iff.rfl

/-- Divergence-respecting weak bisimilarity on internal π-calculus processes. -/
def PiDivWeakBisim (env : ConstEnv Name Const) (P Q : Proc Name Const) : Prop :=
  ∃ R, IsPiDivWeakBisimulation env R ∧ (P, Q) ∈ R

/-- Definitional expansion of `PiDivWeakBisim`. -/
lemma piDivWeakBisim_def (env : ConstEnv Name Const) (P Q : Proc Name Const) :
    PiDivWeakBisim env P Q = (∃ R, IsPiDivWeakBisimulation env R ∧ (P, Q) ∈ R) := by rfl

@[simp] theorem piDivWeakBisim_iff (env : ConstEnv Name Const) (P Q : Proc Name Const) :
    PiDivWeakBisim env P Q ↔ ∃ R, IsPiDivWeakBisimulation env R ∧ (P, Q) ∈ R := Iff.rfl

/-- Barendregt fresh-binder expansion relation on internal π-calculus processes. -/
def IsPiExpansion (env : ConstEnv Name Const)
    (R : SetRel (Proc Name Const) (Proc Name Const)) : Prop :=
  ∀ P Q, (P, Q) ∈ R →
    (∀ μ P', Step env μ P P' → (∀ b ∈ μ.bn, b ∉ Q.fn) →
      ∃ Q', (Q, Q') ∈ SetRel.strictWeakStep (procLTS env) .tau μ ∧ (P', Q') ∈ R) ∧
    (∀ μ Q', Step env μ Q Q' → (∀ b ∈ μ.bn, b ∉ P.fn) →
      ∃ P', (P, P') ∈ SetRel.optStep (procLTS env) .tau μ ∧ (P', Q') ∈ R)

/-- Definitional expansion of `IsPiExpansion`. -/
lemma isPiExpansion_def (env : ConstEnv Name Const)
    (R : SetRel (Proc Name Const) (Proc Name Const)) :
    IsPiExpansion env R =
      (∀ P Q, (P, Q) ∈ R →
        (∀ μ P', Step env μ P P' → (∀ b ∈ μ.bn, b ∉ Q.fn) →
          ∃ Q', (Q, Q') ∈ SetRel.strictWeakStep (procLTS env) .tau μ ∧ (P', Q') ∈ R) ∧
        (∀ μ Q', Step env μ Q Q' → (∀ b ∈ μ.bn, b ∉ P.fn) →
          ∃ P', (P, P') ∈ SetRel.optStep (procLTS env) .tau μ ∧ (P', Q') ∈ R)) := by rfl

@[simp] theorem isPiExpansion_iff (env : ConstEnv Name Const)
    (R : SetRel (Proc Name Const) (Proc Name Const)) :
    IsPiExpansion env R ↔
      ∀ P Q, (P, Q) ∈ R →
        (∀ μ P', Step env μ P P' → (∀ b ∈ μ.bn, b ∉ Q.fn) →
          ∃ Q', (Q, Q') ∈ SetRel.strictWeakStep (procLTS env) .tau μ ∧ (P', Q') ∈ R) ∧
        (∀ μ Q', Step env μ Q Q' → (∀ b ∈ μ.bn, b ∉ P.fn) →
          ∃ P', (P, P') ∈ SetRel.optStep (procLTS env) .tau μ ∧ (P', Q') ∈ R) := Iff.rfl

/-- Left-to-right transfer step of a fresh-binder expansion. -/
lemma IsPiExpansion.step_left {env : ConstEnv Name Const}
    {R : SetRel (Proc Name Const) (Proc Name Const)} (hR : IsPiExpansion env R)
    {P Q : Proc Name Const} (hPQ : (P, Q) ∈ R) {μ : Action Name} {P' : Proc Name Const}
    (hs : Step env μ P P') (hfr : ∀ b ∈ μ.bn, b ∉ Q.fn) :
    ∃ Q', (Q, Q') ∈ SetRel.strictWeakStep (procLTS env) .tau μ ∧ (P', Q') ∈ R :=
  (hR P Q hPQ).1 μ P' hs hfr

/-- Right-to-left transfer step of a fresh-binder expansion. -/
lemma IsPiExpansion.step_right {env : ConstEnv Name Const}
    {R : SetRel (Proc Name Const) (Proc Name Const)} (hR : IsPiExpansion env R)
    {P Q : Proc Name Const} (hPQ : (P, Q) ∈ R) {μ : Action Name} {Q' : Proc Name Const}
    (hs : Step env μ Q Q') (hfr : ∀ b ∈ μ.bn, b ∉ P.fn) :
    ∃ P', (P, P') ∈ SetRel.optStep (procLTS env) .tau μ ∧ (P', Q') ∈ R :=
  (hR P Q hPQ).2 μ Q' hs hfr

/-- Expansion preorder on internal π-calculus processes (`Q` expands `P`). -/
def PiExpands (env : ConstEnv Name Const) (P Q : Proc Name Const) : Prop :=
  ∃ R, IsPiExpansion env R ∧ (P, Q) ∈ R

/-- Definitional expansion of `PiExpands`. -/
lemma piExpands_def (env : ConstEnv Name Const) (P Q : Proc Name Const) :
    PiExpands env P Q = (∃ R, IsPiExpansion env R ∧ (P, Q) ∈ R) := by rfl

@[simp] theorem piExpands_iff (env : ConstEnv Name Const) (P Q : Proc Name Const) :
    PiExpands env P Q ↔ ∃ R, IsPiExpansion env R ∧ (P, Q) ∈ R := Iff.rfl

/-- Contraction preorder on internal π-calculus processes (dual of `PiExpands`). -/
def PiContracts (env : ConstEnv Name Const) (P Q : Proc Name Const) : Prop :=
  PiExpands env Q P

/-- Definitional expansion of `PiContracts`. -/
lemma piContracts_def (env : ConstEnv Name Const) (P Q : Proc Name Const) :
    PiContracts env P Q = PiExpands env Q P := by rfl

@[simp] theorem piContracts_iff (env : ConstEnv Name Const) (P Q : Proc Name Const) :
    PiContracts env P Q ↔ PiExpands env Q P := Iff.rfl

/-- Weak trace equivalence on internal π-calculus processes over well-formed traces. -/
def PiTraceEquiv (env : ConstEnv Name Const) (P Q : Proc Name Const) : Prop :=
  ∀ s : Trace Name, Trace.IsWellFormed s (P.fn ∪ Q.fn) →
    (SetRel.HasWeakTrace (procLTS env) .tau P s ↔ SetRel.HasWeakTrace (procLTS env) .tau Q s)

/-- Definitional expansion of `PiTraceEquiv`. -/
lemma piTraceEquiv_def (env : ConstEnv Name Const) (P Q : Proc Name Const) :
    PiTraceEquiv env P Q =
      (∀ s : Trace Name, Trace.IsWellFormed s (P.fn ∪ Q.fn) →
        (SetRel.HasWeakTrace (procLTS env) .tau P s ↔
          SetRel.HasWeakTrace (procLTS env) .tau Q s)) := by rfl

@[simp] theorem piTraceEquiv_iff (env : ConstEnv Name Const) (P Q : Proc Name Const) :
    PiTraceEquiv env P Q ↔
      ∀ s : Trace Name, Trace.IsWellFormed s (P.fn ∪ Q.fn) →
        (SetRel.HasWeakTrace (procLTS env) .tau P s ↔
          SetRel.HasWeakTrace (procLTS env) .tau Q s) := Iff.rfl

/-- Barendregt fresh-binder weak bisimulation on internal π-calculus agents. -/
def IsAgentWeakBisimulation (env : ConstEnv Name Const)
    (R : SetRel (Agent Name Const) (Agent Name Const)) : Prop :=
  R.IsSymm ∧ ∀ A B, (A, B) ∈ R → ∀ μ A', AgentStep env μ A A' →
    (∀ b ∈ μ.bn, b ∉ Agent.fn B) →
    ∃ B', (B, B') ∈ SetRel.weakStep (agentLTS env) .tau μ ∧ (A', B') ∈ R

/-- Definitional expansion of `IsAgentWeakBisimulation`. -/
lemma isAgentWeakBisimulation_def (env : ConstEnv Name Const)
    (R : SetRel (Agent Name Const) (Agent Name Const)) :
    IsAgentWeakBisimulation env R =
      (R.IsSymm ∧ ∀ A B, (A, B) ∈ R → ∀ μ A', AgentStep env μ A A' →
        (∀ b ∈ μ.bn, b ∉ Agent.fn B) →
        ∃ B', (B, B') ∈ SetRel.weakStep (agentLTS env) .tau μ ∧ (A', B') ∈ R) := by rfl

@[simp] theorem isAgentWeakBisimulation_iff (env : ConstEnv Name Const)
    (R : SetRel (Agent Name Const) (Agent Name Const)) :
    IsAgentWeakBisimulation env R ↔
      R.IsSymm ∧ ∀ A B, (A, B) ∈ R → ∀ μ A', AgentStep env μ A A' →
        (∀ b ∈ μ.bn, b ∉ Agent.fn B) →
        ∃ B', (B, B') ∈ SetRel.weakStep (agentLTS env) .tau μ ∧ (A', B') ∈ R := Iff.rfl

/-- Symmetry of pairs in an agent weak bisimulation. -/
lemma IsAgentWeakBisimulation.symm {env : ConstEnv Name Const}
    {R : SetRel (Agent Name Const) (Agent Name Const)} (hR : IsAgentWeakBisimulation env R)
    {A B : Agent Name Const} (hAB : (A, B) ∈ R) : (B, A) ∈ R :=
  have : R.IsSymm := hR.1
  R.symm hAB

/-- Forward step of an agent weak bisimulation. -/
lemma IsAgentWeakBisimulation.step {env : ConstEnv Name Const}
    {R : SetRel (Agent Name Const) (Agent Name Const)} (hR : IsAgentWeakBisimulation env R)
    {A B : Agent Name Const} (hAB : (A, B) ∈ R) {μ : Action Name} {A' : Agent Name Const}
    (hs : AgentStep env μ A A') (hfr : ∀ b ∈ μ.bn, b ∉ Agent.fn B) :
    ∃ B', (B, B') ∈ SetRel.weakStep (agentLTS env) .tau μ ∧ (A', B') ∈ R :=
  hR.2 A B hAB μ A' hs hfr

/-- Weak bisimilarity on internal π-calculus agents (with fresh-binder side-condition). -/
def AgentWeakBisim (env : ConstEnv Name Const) (A B : Agent Name Const) : Prop :=
  ∃ R, IsAgentWeakBisimulation env R ∧ (A, B) ∈ R

/-- Definitional expansion of `AgentWeakBisim`. -/
lemma agentWeakBisim_def (env : ConstEnv Name Const) (A B : Agent Name Const) :
    AgentWeakBisim env A B = (∃ R, IsAgentWeakBisimulation env R ∧ (A, B) ∈ R) := by rfl

@[simp] theorem agentWeakBisim_iff (env : ConstEnv Name Const) (A B : Agent Name Const) :
    AgentWeakBisim env A B ↔ ∃ R, IsAgentWeakBisimulation env R ∧ (A, B) ∈ R := Iff.rfl

/-- Barendregt fresh-binder expansion relation on internal π-calculus agents. -/
def IsAgentExpansion (env : ConstEnv Name Const)
    (R : SetRel (Agent Name Const) (Agent Name Const)) : Prop :=
  ∀ A B, (A, B) ∈ R →
    (∀ μ A', AgentStep env μ A A' → (∀ b ∈ μ.bn, b ∉ Agent.fn B) →
      ∃ B', (B, B') ∈ SetRel.strictWeakStep (agentLTS env) .tau μ ∧ (A', B') ∈ R) ∧
    (∀ μ B', AgentStep env μ B B' → (∀ b ∈ μ.bn, b ∉ Agent.fn A) →
      ∃ A', (A, A') ∈ SetRel.optStep (agentLTS env) .tau μ ∧ (A', B') ∈ R)

/-- Definitional expansion of `IsAgentExpansion`. -/
lemma isAgentExpansion_def (env : ConstEnv Name Const)
    (R : SetRel (Agent Name Const) (Agent Name Const)) :
    IsAgentExpansion env R =
      (∀ A B, (A, B) ∈ R →
        (∀ μ A', AgentStep env μ A A' → (∀ b ∈ μ.bn, b ∉ Agent.fn B) →
          ∃ B', (B, B') ∈ SetRel.strictWeakStep (agentLTS env) .tau μ ∧ (A', B') ∈ R) ∧
        (∀ μ B', AgentStep env μ B B' → (∀ b ∈ μ.bn, b ∉ Agent.fn A) →
          ∃ A', (A, A') ∈ SetRel.optStep (agentLTS env) .tau μ ∧ (A', B') ∈ R)) := by rfl

@[simp] theorem isAgentExpansion_iff (env : ConstEnv Name Const)
    (R : SetRel (Agent Name Const) (Agent Name Const)) :
    IsAgentExpansion env R ↔
      ∀ A B, (A, B) ∈ R →
        (∀ μ A', AgentStep env μ A A' → (∀ b ∈ μ.bn, b ∉ Agent.fn B) →
          ∃ B', (B, B') ∈ SetRel.strictWeakStep (agentLTS env) .tau μ ∧ (A', B') ∈ R) ∧
        (∀ μ B', AgentStep env μ B B' → (∀ b ∈ μ.bn, b ∉ Agent.fn A) →
          ∃ A', (A, A') ∈ SetRel.optStep (agentLTS env) .tau μ ∧ (A', B') ∈ R) := Iff.rfl

/-- Left-to-right transfer step of an agent expansion. -/
lemma IsAgentExpansion.step_left {env : ConstEnv Name Const}
    {R : SetRel (Agent Name Const) (Agent Name Const)} (hR : IsAgentExpansion env R)
    {A B : Agent Name Const} (hAB : (A, B) ∈ R) {μ : Action Name} {A' : Agent Name Const}
    (hs : AgentStep env μ A A') (hfr : ∀ b ∈ μ.bn, b ∉ Agent.fn B) :
    ∃ B', (B, B') ∈ SetRel.strictWeakStep (agentLTS env) .tau μ ∧ (A', B') ∈ R :=
  (hR A B hAB).1 μ A' hs hfr

/-- Right-to-left transfer step of an agent expansion. -/
lemma IsAgentExpansion.step_right {env : ConstEnv Name Const}
    {R : SetRel (Agent Name Const) (Agent Name Const)} (hR : IsAgentExpansion env R)
    {A B : Agent Name Const} (hAB : (A, B) ∈ R) {μ : Action Name} {B' : Agent Name Const}
    (hs : AgentStep env μ B B') (hfr : ∀ b ∈ μ.bn, b ∉ Agent.fn A) :
    ∃ A', (A, A') ∈ SetRel.optStep (agentLTS env) .tau μ ∧ (A', B') ∈ R :=
  (hR A B hAB).2 μ B' hs hfr

/-- Expansion preorder on internal π-calculus agents (`B` expands `A`). -/
def AgentExpands (env : ConstEnv Name Const) (A B : Agent Name Const) : Prop :=
  ∃ R, IsAgentExpansion env R ∧ (A, B) ∈ R

/-- Definitional expansion of `AgentExpands`. -/
lemma agentExpands_def (env : ConstEnv Name Const) (A B : Agent Name Const) :
    AgentExpands env A B = (∃ R, IsAgentExpansion env R ∧ (A, B) ∈ R) := by rfl

@[simp] theorem agentExpands_iff (env : ConstEnv Name Const) (A B : Agent Name Const) :
    AgentExpands env A B ↔ ∃ R, IsAgentExpansion env R ∧ (A, B) ∈ R := Iff.rfl

/-- Contraction preorder on internal π-calculus agents (dual of `AgentExpands`). -/
def AgentContracts (env : ConstEnv Name Const) (A B : Agent Name Const) : Prop :=
  AgentExpands env B A

/-- Definitional expansion of `AgentContracts`. -/
lemma agentContracts_def (env : ConstEnv Name Const) (A B : Agent Name Const) :
    AgentContracts env A B = AgentExpands env B A := by rfl

@[simp] theorem agentContracts_iff (env : ConstEnv Name Const) (A B : Agent Name Const) :
    AgentContracts env A B ↔ AgentExpands env B A := Iff.rfl

/-- Weak trace equivalence on internal π-calculus agents over well-formed traces. -/
def AgentTraceEquiv (env : ConstEnv Name Const) (A B : Agent Name Const) : Prop :=
  ∀ s : Trace Name, Trace.IsWellFormed s (Agent.fn A ∪ Agent.fn B) →
    (SetRel.HasWeakTrace (agentLTS env) .tau A s ↔ SetRel.HasWeakTrace (agentLTS env) .tau B s)

/-- Definitional expansion of `AgentTraceEquiv`. -/
lemma agentTraceEquiv_def (env : ConstEnv Name Const) (A B : Agent Name Const) :
    AgentTraceEquiv env A B =
      (∀ s : Trace Name, Trace.IsWellFormed s (Agent.fn A ∪ Agent.fn B) →
        (SetRel.HasWeakTrace (agentLTS env) .tau A s ↔
          SetRel.HasWeakTrace (agentLTS env) .tau B s)) := by rfl

@[simp] theorem agentTraceEquiv_iff (env : ConstEnv Name Const) (A B : Agent Name Const) :
    AgentTraceEquiv env A B ↔
      ∀ s : Trace Name, Trace.IsWellFormed s (Agent.fn A ∪ Agent.fn B) →
        (SetRel.HasWeakTrace (agentLTS env) .tau A s ↔
          SetRel.HasWeakTrace (agentLTS env) .tau B s) := Iff.rfl

end Relations

/-! ### Core Metatheory of `Step` and `AgentStep` -/

namespace Step

variable {Name : Type u} {Const : Type v} [DecidableEq Name] {env : ConstEnv Name Const}

/-- No process can perform an abstraction instantiation action `(b̃)`. -/
theorem not_abs {xs : List Name} {P P' : Proc Name Const} (h : Step env (.abs xs) P P') :
    False := by
  generalize hμ : Action.abs xs = μ at h
  induction h with
  | alpha _ _ ih | parL _ _ ih | parR _ _ ih | res _ _ ih | rep _ ih | con _ _ _ ih => exact ih hμ
  | inp | bout | com => cases hμ

/-- Every process transition carries a well-formed action relative to the source's free names. -/
theorem isWellFormed {μ : Action Name} {P P' : Proc Name Const} (h : Step env μ P P') :
    μ.IsWellFormed P.fn := by
  induction h with
  | alpha hα _ ih => rwa [hα.fn_eq]
  | inp hnd ha =>
    rw [Action.isWellFormed_inp]
    exact ⟨hnd, ha, fun b hb hmem => by
      simp only [Proc.fn_inp, Finset.mem_insert, Finset.mem_sdiff, List.mem_toFinset] at hmem
      exact hmem.elim (fun h' => ha (h' ▸ hb)) (fun h' => h'.2 hb)⟩
  | bout hnd ha =>
    rw [Action.isWellFormed_bout]
    exact ⟨hnd, ha, fun b hb hmem => by
      simp only [Proc.fn_bout, Finset.mem_insert, Finset.mem_sdiff, List.mem_toFinset] at hmem
      exact hmem.elim (fun h' => ha (h' ▸ hb)) (fun h' => h'.2 hb)⟩
  | parL _ hQ ih =>
    rw [Action.isWellFormed_iff] at ih ⊢
    exact ⟨ih.1, fun b hb => ⟨(ih.2 b hb).1, by simp [(ih.2 b hb).2, hQ b hb]⟩⟩
  | parR _ hP ih =>
    rw [Action.isWellFormed_iff] at ih ⊢
    exact ⟨ih.1, fun b hb => ⟨(ih.2 b hb).1, by simp [hP b hb, (ih.2 b hb).2]⟩⟩
  | res _ _ ih => rw [Proc.fn_res]; exact ih.mono (Finset.erase_subset _ _)
  | com => exact Action.isWellFormed_tau _
  | rep _ ih => simpa using ih
  | con _ _ hxs ih =>
    rw [Action.isWellFormed_iff] at ih ⊢
    exact ⟨ih.1, fun b hb => ⟨(ih.2 b hb).1, by simpa using hxs b hb⟩⟩

/-- Under a closed constant environment, any free name of a transition label is free in the source
process. -/
theorem fn_action_subset (henv : env.IsClosed) {μ : Action Name} {P P' : Proc Name Const}
    (h : Step env μ P P') : μ.fn ⊆ P.fn := by
  induction h with
  | alpha hα _ ih => rwa [hα.fn_eq]
  | inp | bout => intro x hx; simp_all
  | parL _ _ ih => exact ih.trans (by rw [Proc.fn_par]; exact Finset.subset_union_left)
  | parR _ _ ih => exact ih.trans (by rw [Proc.fn_par]; exact Finset.subset_union_right)
  | @res μ x P _ _ hx ih =>
    intro y hy; rw [Proc.fn_res, Finset.mem_erase]
    exact ⟨fun h' => hx (h' ▸ Action.names_def μ ▸ Finset.mem_union_left _ hy), ih hy⟩
  | com => simp
  | rep _ ih => simpa using ih
  | @con μ k xs P _ habs _ _ ih =>
    intro y hy; by_contra hnot
    have hmem : y ∈ P.fn \ xs.toFinset := Finset.mem_sdiff.mpr ⟨ih hy, by simpa using hnot⟩
    rw [← habs.fn_eq, Finset.mem_sdiff] at hmem
    exact hmem.2 (henv.body_fn_subset k hmem.1)

/-- Under a closed constant environment, free names of a derivative process are contained in the
source's free names together with the action's bound names. -/
theorem fn_subset (henv : env.IsClosed) {μ : Action Name} {P P' : Proc Name Const}
    (h : Step env μ P P') : P'.fn ⊆ P.fn ∪ μ.bn.toFinset := by
  induction h with
  | alpha hα _ ih => rwa [hα.fn_eq]
  | @inp a bs P _ _ | @bout a bs P _ _ =>
    intro x hx; by_cases hxb : x ∈ bs
    · exact Finset.mem_union_right _ (by simpa using hxb)
    · exact Finset.mem_union_left _ (by simp [hx, hxb])
  | parL _ _ ih =>
    intro x hx; simp only [Proc.fn_par, Finset.mem_union] at hx ⊢
    exact hx.elim (fun h' => (Finset.mem_union.mp (ih h')).elim (Or.inl ∘ Or.inl) Or.inr)
      (Or.inl ∘ Or.inr)
  | parR _ _ ih =>
    intro x hx; simp only [Proc.fn_par, Finset.mem_union] at hx ⊢
    exact hx.elim (Or.inl ∘ Or.inl)
      (fun h' => (Finset.mem_union.mp (ih h')).elim (Or.inl ∘ Or.inr) Or.inr)
  | @res μ x P P' _ _ ih =>
    intro y hy; rw [Proc.fn_res, Finset.mem_erase] at hy
    refine (Finset.mem_union.mp (ih hy.2)).elim (fun hP => ?_) (Finset.mem_union_right _)
    rw [Proc.fn_res]; exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hy.1, hP⟩)
  | @com μ P P' Q Q' _ _ _ ihP ihQ =>
    intro x hx; rw [Proc.fn_par]
    simp only [Proc.fn_resList, Proc.fn_par, Finset.mem_sdiff, Finset.mem_union] at hx
    rcases hx with ⟨hP' | hQ', hnbn⟩
    · exact (Finset.mem_union.mp (ihP hP')).elim
        (fun hP => Finset.mem_union_left _ (Finset.mem_union_left _ hP)) (fun h => (hnbn h).elim)
    · exact (Finset.mem_union.mp (ihQ hQ')).elim
        (fun hQ => Finset.mem_union_left _ (Finset.mem_union_right _ hQ))
        (fun h => (hnbn (by simpa using h)).elim)
  | rep _ ih =>
    intro x hx; simp only [Proc.fn_par, Finset.mem_union] at hx
    exact hx.elim (fun hP' => by simpa using ih hP') (Finset.mem_union_left _)
  | @con μ k xs P P' habs _ _ ih =>
    intro x hx; refine (Finset.mem_union.mp (ih hx)).elim (fun hP => ?_) (Finset.mem_union_right _)
    refine Finset.mem_union_left _ ?_; by_contra hnot
    have hmem : x ∈ P.fn \ xs.toFinset := Finset.mem_sdiff.mpr ⟨hP, by simpa using hnot⟩
    rw [← habs.fn_eq, Finset.mem_sdiff] at hmem; exact hmem.2 (henv.body_fn_subset k hmem.1)

/-- Silent transitions do not introduce new free names under a closed constant environment. -/
theorem fn_subset_of_tau (henv : env.IsClosed) {P P' : Proc Name Const}
    (h : Step env .tau P P') : P'.fn ⊆ P.fn := by simpa using fn_subset henv h

/-- Equivariance of `Step` under name permutations for a closed constant environment. -/
theorem perm (henv : env.IsClosed) (π : Equiv.Perm Name) {μ : Action Name}
    {P P' : Proc Name Const} (h : Step env μ P P') :
    Step env (μ.perm π) (P.perm π) (P'.perm π) := by
  induction h with
  | alpha hα _ ih => exact .alpha (hα.perm π) ih
  | @inp a bs P hnd ha =>
    rw [Action.perm_inp, Proc.perm_inp]
    exact .inp (hnd.map π.injective) fun hm => by
      rcases List.mem_map.mp hm with ⟨b, hb, hba⟩; exact ha (π.injective hba ▸ hb)
  | @bout a bs P hnd ha =>
    rw [Action.perm_bout, Proc.perm_bout]
    exact .bout (hnd.map π.injective) fun hm => by
      rcases List.mem_map.mp hm with ⟨b, hb, hba⟩; exact ha (π.injective hba ▸ hb)
  | parL _ hQ ih =>
    rw [Proc.perm_par, Proc.perm_par]; refine .parL ih fun y hy => ?_
    rw [Action.perm_bn, List.mem_map] at hy; rcases hy with ⟨b, hb, rfl⟩
    simpa [Proc.fn_perm] using hQ b hb
  | parR _ hP ih =>
    rw [Proc.perm_par, Proc.perm_par]; refine .parR ih fun y hy => ?_
    rw [Action.perm_bn, List.mem_map] at hy; rcases hy with ⟨b, hb, rfl⟩
    simpa [Proc.fn_perm] using hP b hb
  | res _ hx ih =>
    rw [Proc.perm_res, Proc.perm_res]; refine .res ih fun hm => ?_
    rw [Action.perm_names, Finset.mem_image] at hm
    rcases hm with ⟨y, hy, hyx⟩; exact hx (π.injective hyx ▸ hy)
  | @com μ P P' Q Q' _ _ hio ihP ihQ =>
    rw [Action.perm_tau, Proc.perm_par, Proc.perm_resList, Proc.perm_par, ← Action.perm_bn]
    exact .com ihP (by simpa [Action.perm_comp] using ihQ) ((Action.perm_isIO π μ).mpr hio)
  | rep _ ih =>
    rw [Proc.perm_rep, Proc.perm_par, Proc.perm_rep]; rw [Proc.perm_inp] at ih; exact .rep ih
  | con habs _ hxs ih =>
    rw [Proc.perm_conApp]; refine .con (absEquivAlpha_const_perm henv π habs) ih fun y hy => ?_
    rw [Action.perm_bn, List.mem_map] at hy; rcases hy with ⟨b, hb, rfl⟩; simpa using hxs b hb

/-- Equivalence form of equivariance for `Step` under a closed constant environment. -/
theorem perm_iff (henv : env.IsClosed) (π : Equiv.Perm Name) (μ : Action Name)
    (P P' : Proc Name Const) : Step env (μ.perm π) (P.perm π) (P'.perm π) ↔ Step env μ P P' :=
  ⟨fun h => by simpa using h.perm henv π⁻¹, fun h => h.perm henv π⟩

/-- Lifting a transition through an iterated restriction whose names do not occur in the action. -/
theorem resList {μ : Action Name} {cs : List Name} {P P' : Proc Name Const}
    (h : Step env μ P P') (hcs : ∀ c ∈ cs, c ∉ μ.names) :
    Step env μ (Proc.resList cs P) (Proc.resList cs P') := by
  induction cs with
  | nil => rw [Proc.resList_nil, Proc.resList_nil]; exact h
  | cons c cs ih =>
    rw [Proc.resList_cons, Proc.resList_cons]
    exact .res (ih fun y hy => hcs y (List.mem_cons_of_mem c hy)) (hcs c (List.mem_cons_self ..))

/-- Over an infinite name type and closed environment, the bound names of any transition can be
α-renamed away from any finite set `S` while fixing `P.fn` and `μ.fn` pointwise. -/
theorem exists_fresh_bn [Infinite Name] (henv : env.IsClosed) {μ : Action Name}
    {P P' : Proc Name Const} (h : Step env μ P P') (S : Finset Name) :
    ∃ π : Equiv.Perm Name,
      (∀ x ∈ P.fn, π x = x) ∧ (∀ x ∈ μ.fn, π x = x) ∧
      Step env (μ.perm π) P (P'.perm π) ∧ ∀ b ∈ (μ.perm π).bn, b ∉ S := by
  have hwf := h.isWellFormed
  have hdisj : ∀ b ∈ μ.bn, b ∉ P.fn ∪ μ.fn := fun b hb hmem => by
    have h' := ((Action.isWellFormed_iff μ P.fn).mp hwf).2 b hb
    exact (Finset.mem_union.mp hmem).elim h'.2 h'.1
  obtain ⟨π, hfix, hfresh⟩ := exists_perm_fix_finset_disjoint (P.fn ∪ μ.fn) S hwf.nodup hdisj
  have hfixP : ∀ x ∈ P.fn, π x = x := fun x hx => hfix x (Finset.mem_union_left _ hx)
  have hfixμ : ∀ x ∈ μ.fn, π x = x := fun x hx => hfix x (Finset.mem_union_right _ hx)
  refine ⟨π, hfixP, hfixμ, .alpha (Proc.EquivAlpha.perm_of_eqOn_fn hfixP).symm (h.perm henv π),
    fun y hy => ?_⟩
  rw [Action.perm_bn, List.mem_map] at hy; rcases hy with ⟨b, hb, rfl⟩; exact hfresh b hb

end Step

/-! ### α-Equivalence as Strong Bisimulation, Equivariance, and Agent Embedding -/

namespace Proc.EquivAlpha

variable {Name : Type u} {Const : Type v} [DecidableEq Name]

/-- Process α-equivalence is a raw strong bisimulation on `procLTS`. -/
theorem isStrongBisimulation (env : ConstEnv Name Const) :
    SetRel.IsStrongBisimulation (procLTS env) {p | Proc.EquivAlpha p.1 p.2} := by
  rw [SetRel.isStrongBisimulation_iff]
  exact ⟨⟨fun _ _ h => h.symm⟩, fun _ _ hPQ _ P' hstep =>
    ⟨P', .alpha hPQ.symm hstep, Proc.EquivAlpha.refl P'⟩⟩

/-- Process α-equivalence is a fresh-binder strong bisimulation on the standard πI LTS. -/
theorem isPiStrongBisimulation (env : ConstEnv Name Const) :
    IsPiStrongBisimulation env {p | Proc.EquivAlpha p.1 p.2} :=
  ⟨⟨fun _ _ h => h.symm⟩, fun _ _ hPQ _ P' hstep _ =>
    ⟨P', .alpha hPQ.symm hstep, Proc.EquivAlpha.refl P'⟩⟩

/-- α-equivalent processes are strongly bisimilar. -/
theorem piStrongBisim (env : ConstEnv Name Const) {P Q : Proc Name Const}
    (h : Proc.EquivAlpha P Q) : PiStrongBisim env P Q :=
  ⟨_, isPiStrongBisimulation env, h⟩

/-- α-equivalent processes expand one another. -/
theorem piExpands (env : ConstEnv Name Const) {P Q : Proc Name Const}
    (h : Proc.EquivAlpha P Q) : PiExpands env P Q := by
  refine ⟨{p | Proc.EquivAlpha p.1 p.2}, fun U V hUV => ⟨fun μ U' hs _ => ?_, fun μ V' hs _ => ?_⟩,
    h⟩
  · exact ⟨U', SetRel.mem_strictWeakStep_of_step Action.tau
      ((mem_procLTS_iff env μ V U').mpr (Step.alpha hUV.symm hs)), .refl U'⟩
  · exact ⟨V', SetRel.mem_optStep_of_step Action.tau
      ((mem_procLTS_iff env μ U V').mpr (Step.alpha hUV hs)), .refl V'⟩

/-- α-equivalent processes contract one another. -/
theorem piContracts (env : ConstEnv Name Const) {P Q : Proc Name Const}
    (h : Proc.EquivAlpha P Q) : PiContracts env P Q := h.symm.piExpands env

/-- α-equivalent processes are weakly bisimilar. -/
theorem piWeakBisim (env : ConstEnv Name Const) {P Q : Proc Name Const}
    (h : Proc.EquivAlpha P Q) : PiWeakBisim env P Q :=
  ⟨{p | Proc.EquivAlpha p.1 p.2},
    ⟨⟨fun _ _ h' => h'.symm⟩, fun _ V hUV μ U' hs _ =>
      ⟨U', SetRel.mem_weakStep_of_step Action.tau
        ((mem_procLTS_iff env μ V U').mpr (Step.alpha hUV.symm hs)), .refl U'⟩⟩, h⟩

/-- α-equivalent processes are weakly trace equivalent. -/
theorem piTraceEquiv (env : ConstEnv Name Const) {P Q : Proc Name Const}
    (h : Proc.EquivAlpha P Q) : PiTraceEquiv env P Q := by
  have hs : SetRel.StrongBisim (procLTS env) P Q := ⟨_, isStrongBisimulation env, h⟩
  have ht := SetRel.weakTraceEquiv_iff.mp ((hs.expands .tau).weakBisim).weakTraceEquiv
  exact fun s hwf => ht s fun μ hμ =>
    (Action.isVisible_iff μ).mp ((Trace.isVisible_iff s).mp hwf.isVisible μ hμ)

/-- α-equivalent processes are divergence-respecting weakly bisimilar. -/
theorem piDivWeakBisim (env : ConstEnv Name Const) {P Q : Proc Name Const}
    (h : Proc.EquivAlpha P Q) : PiDivWeakBisim env P Q := by
  refine ⟨{p | Proc.EquivAlpha p.1 p.2}, ⟨⟨⟨fun _ _ h' => h'.symm⟩, fun _ V hUV μ U' hs _ =>
    ⟨U', SetRel.mem_weakStep_of_step Action.tau
      ((mem_procLTS_iff env μ V U').mpr (Step.alpha hUV.symm hs)), .refl U'⟩⟩, ?_⟩, h⟩
  intro U V hUV
  have h1 : SetRel.StrongBisim (procLTS env) U V := ⟨_, isStrongBisimulation env, hUV⟩
  exact ⟨(h1.expands .tau).diverges, (h1.symm.expands .tau).diverges⟩

end Proc.EquivAlpha

section EquivarianceAndEmbedding

variable {Name : Type u} {Const : Type v} [DecidableEq Name] {env : ConstEnv Name Const}

private lemma bn_perm_inv_notMem (π : Equiv.Perm Name) {μ : Action Name} {V : Proc Name Const}
    (hfr : ∀ b ∈ μ.bn, b ∉ V.fn) :
    ∀ b ∈ (μ.perm π⁻¹).bn, b ∉ (V.perm π⁻¹).fn := by
  intro b hb hmem
  rw [Action.perm_bn, List.mem_map] at hb; rcases hb with ⟨x, hx, rfl⟩
  rw [Proc.fn_perm, Finset.mem_image] at hmem; rcases hmem with ⟨y, hy, hyx⟩
  exact hfr x hx (π⁻¹.injective hyx ▸ hy)

/-- Equivariance of `tauStar` on `procLTS` under a closed constant environment. -/
theorem tauStar_procLTS_perm (henv : env.IsClosed) (π : Equiv.Perm Name) {P Q : Proc Name Const}
    (h : (P, Q) ∈ SetRel.tauStar (procLTS env) .tau) :
    (P.perm π, Q.perm π) ∈ SetRel.tauStar (procLTS env) .tau := by
  rw [SetRel.mem_tauStar_iff] at h ⊢
  induction h with
  | refl => exact .refl
  | tail _ hs ih => exact ih.tail (by simpa using hs.perm henv π)

/-- Equivalence form of equivariance for `tauStar` on `procLTS`. -/
theorem tauStar_procLTS_perm_iff (henv : env.IsClosed) (π : Equiv.Perm Name)
    (P Q : Proc Name Const) :
    (P.perm π, Q.perm π) ∈ SetRel.tauStar (procLTS env) .tau ↔
      (P, Q) ∈ SetRel.tauStar (procLTS env) .tau :=
  ⟨fun h => by simpa using tauStar_procLTS_perm henv π⁻¹ h, tauStar_procLTS_perm henv π⟩

/-- Equivariance of `optStep` on `procLTS` under a closed constant environment. -/
theorem optStep_procLTS_perm_iff (henv : env.IsClosed) (π : Equiv.Perm Name) (μ : Action Name)
    (P Q : Proc Name Const) :
    (P.perm π, Q.perm π) ∈ SetRel.optStep (procLTS env) .tau (μ.perm π) ↔
      (P, Q) ∈ SetRel.optStep (procLTS env) .tau μ := by
  simp only [SetRel.mem_optStep_iff, mem_procLTS_iff, Step.perm_iff henv]
  have hμ : μ.perm π = .tau ↔ μ = .tau :=
    ⟨fun h => by simpa using congrArg (Action.perm π⁻¹) h, fun h => h ▸ Action.perm_tau π⟩
  have hPQ : P.perm π = Q.perm π ↔ P = Q :=
    ⟨fun h => by simpa using congrArg (Proc.perm π⁻¹) h, fun h => h ▸ rfl⟩
  rw [hμ, hPQ]

/-- Equivariance of `weakStep` on `procLTS` under a closed constant environment. -/
theorem weakStep_procLTS_perm (henv : env.IsClosed) (π : Equiv.Perm Name) {μ : Action Name}
    {P Q : Proc Name Const} (h : (P, Q) ∈ SetRel.weakStep (procLTS env) .tau μ) :
    (P.perm π, Q.perm π) ∈ SetRel.weakStep (procLTS env) .tau (μ.perm π) := by
  rcases SetRel.mem_weakStep_iff.mp h with ⟨P₁, P₂, h1, h2, h3⟩
  exact SetRel.mem_weakStep_iff.mpr ⟨P₁.perm π, P₂.perm π, tauStar_procLTS_perm henv π h1,
    (optStep_procLTS_perm_iff henv π μ P₁ P₂).mpr h2, tauStar_procLTS_perm henv π h3⟩

/-- Equivariance of `strictWeakStep` on `procLTS` under a closed constant environment. -/
theorem strictWeakStep_procLTS_perm (henv : env.IsClosed) (π : Equiv.Perm Name) {μ : Action Name}
    {P Q : Proc Name Const} (h : (P, Q) ∈ SetRel.strictWeakStep (procLTS env) .tau μ) :
    (P.perm π, Q.perm π) ∈ SetRel.strictWeakStep (procLTS env) .tau (μ.perm π) := by
  rcases SetRel.mem_strictWeakStep_iff.mp h with ⟨P₁, P₂, h1, h2, h3⟩
  exact SetRel.mem_strictWeakStep_iff.mpr ⟨P₁.perm π, P₂.perm π, tauStar_procLTS_perm henv π h1,
    h2.perm henv π, tauStar_procLTS_perm henv π h3⟩

/-- Equivariance of strong bisimilarity on `procLTS`. -/
theorem PiStrongBisim.perm (henv : env.IsClosed) (π : Equiv.Perm Name) {P Q : Proc Name Const}
    (h : PiStrongBisim env P Q) : PiStrongBisim env (P.perm π) (Q.perm π) := by
  rcases h with ⟨R, hR, hPQ⟩
  refine ⟨{p | (p.1.perm π⁻¹, p.2.perm π⁻¹) ∈ R}, ⟨⟨fun _ _ h' => hR.symm h'⟩, ?_⟩,
    by simpa using hPQ⟩
  intro U V hUV μ U' hs hfr
  obtain ⟨V', hV', hr⟩ := hR.step hUV (hs.perm henv π⁻¹) (bn_perm_inv_notMem π hfr)
  exact ⟨V'.perm π, by simpa using hV'.perm henv π, by simpa using hr⟩

/-- Equivariance of weak bisimilarity on `procLTS`. -/
theorem PiWeakBisim.perm (henv : env.IsClosed) (π : Equiv.Perm Name) {P Q : Proc Name Const}
    (h : PiWeakBisim env P Q) : PiWeakBisim env (P.perm π) (Q.perm π) := by
  rcases h with ⟨R, hR, hPQ⟩
  refine ⟨{p | (p.1.perm π⁻¹, p.2.perm π⁻¹) ∈ R}, ⟨⟨fun _ _ h' => hR.symm h'⟩, ?_⟩,
    by simpa using hPQ⟩
  intro U V hUV μ U' hs hfr
  obtain ⟨V', hV', hr⟩ := hR.step hUV (hs.perm henv π⁻¹) (bn_perm_inv_notMem π hfr)
  exact ⟨V'.perm π, by simpa using weakStep_procLTS_perm henv π hV', by simpa using hr⟩

/-- Equivariance of expansion on `procLTS`. -/
theorem PiExpands.perm (henv : env.IsClosed) (π : Equiv.Perm Name) {P Q : Proc Name Const}
    (h : PiExpands env P Q) : PiExpands env (P.perm π) (Q.perm π) := by
  rcases h with ⟨R, hR, hPQ⟩
  refine ⟨{p | (p.1.perm π⁻¹, p.2.perm π⁻¹) ∈ R}, ?_, by simpa using hPQ⟩
  refine fun U V hUV => ⟨fun μ U' hs hfr => ?_, fun μ V' hs hfr => ?_⟩
  · obtain ⟨V', hV', hr⟩ := hR.step_left hUV (hs.perm henv π⁻¹) (bn_perm_inv_notMem π hfr)
    exact ⟨V'.perm π, by simpa using strictWeakStep_procLTS_perm henv π hV', by simpa using hr⟩
  · obtain ⟨U', hU', hr⟩ := hR.step_right hUV (hs.perm henv π⁻¹) (bn_perm_inv_notMem π hfr)
    exact ⟨U'.perm π, by simpa using (optStep_procLTS_perm_iff henv π _ _ _).mpr hU',
      by simpa using hr⟩

/-- Equivariance of contraction on `procLTS`. -/
theorem PiContracts.perm (henv : env.IsClosed) (π : Equiv.Perm Name) {P Q : Proc Name Const}
    (h : PiContracts env P Q) : PiContracts env (P.perm π) (Q.perm π) :=
  PiExpands.perm henv π h

/-- Silent reachability in `agentLTS` from a process stays in processes and matches `procLTS`. -/
theorem tauStar_agentLTS_inl_iff (P : Proc Name Const) (A : Agent Name Const) :
    ((.inl P), A) ∈ SetRel.tauStar (agentLTS env) .tau ↔
      ∃ P', A = .inl P' ∧ (P, P') ∈ SetRel.tauStar (procLTS env) .tau := by
  constructor
  · intro h; rw [SetRel.mem_tauStar_iff] at h
    induction h with
    | refl => exact ⟨P, rfl, SetRel.tauStar_refl _ _ _⟩
    | tail _ hs ih =>
      rcases ih with ⟨P₁, rfl, h1⟩; rcases (AgentStep.inl_iff ..).mp hs with ⟨P₂, rfl, h2⟩
      exact ⟨P₂, rfl, SetRel.tauStar_tail h1 h2⟩
  · rintro ⟨P', rfl, h⟩; rw [SetRel.mem_tauStar_iff] at h ⊢
    induction h with | refl => exact .refl | tail _ hs ih => exact ih.tail (.proc hs)

/-- Optional transitions in `agentLTS` from a process coincide with `optStep` in `procLTS`. -/
theorem optStep_agentLTS_inl_iff (μ : Action Name) (P : Proc Name Const) (A : Agent Name Const) :
    ((.inl P), A) ∈ SetRel.optStep (agentLTS env) .tau μ ↔
      ∃ P', A = .inl P' ∧ (P, P') ∈ SetRel.optStep (procLTS env) .tau μ := by
  simp only [SetRel.mem_optStep_iff, mem_agentLTS_iff, AgentStep.inl_iff, mem_procLTS_iff]
  refine ⟨fun h => h.elim (fun ⟨P', hA, hs⟩ => ⟨P', hA, Or.inl hs⟩)
      (fun ⟨hμ, hA⟩ => ⟨P, hA.symm, Or.inr ⟨hμ, rfl⟩⟩),
    fun ⟨P', hA, h⟩ => h.elim (fun hs => Or.inl ⟨P', hA, hs⟩)
      (fun ⟨hμ, hP⟩ => Or.inr ⟨hμ, hA ▸ hP ▸ rfl⟩)⟩

/-- Weak transitions in `agentLTS` from a process coincide with `weakStep` in `procLTS`. -/
theorem weakStep_agentLTS_inl_iff (μ : Action Name) (P : Proc Name Const) (A : Agent Name Const) :
    ((.inl P), A) ∈ SetRel.weakStep (agentLTS env) .tau μ ↔
      ∃ P', A = .inl P' ∧ (P, P') ∈ SetRel.weakStep (procLTS env) .tau μ := by
  refine ⟨fun h => ?_, fun ⟨P', hA, h⟩ => ?_⟩
  · rcases SetRel.mem_weakStep_iff.mp h with ⟨A₁, A₂, h1, h2, h3⟩
    rcases (tauStar_agentLTS_inl_iff P A₁).mp h1 with ⟨P₁, rfl, h1'⟩
    rcases (optStep_agentLTS_inl_iff μ P₁ A₂).mp h2 with ⟨P₂, rfl, h2'⟩
    rcases (tauStar_agentLTS_inl_iff P₂ A).mp h3 with ⟨P', rfl, h3'⟩
    exact ⟨P', rfl, SetRel.mem_weakStep_iff.mpr ⟨P₁, P₂, h1', h2', h3'⟩⟩
  · subst hA; rcases SetRel.mem_weakStep_iff.mp h with ⟨P₁, P₂, h1, h2, h3⟩
    exact SetRel.mem_weakStep_iff.mpr ⟨.inl P₁, .inl P₂,
      (tauStar_agentLTS_inl_iff ..).mpr ⟨P₁, rfl, h1⟩,
      (optStep_agentLTS_inl_iff ..).mpr ⟨P₂, rfl, h2⟩,
      (tauStar_agentLTS_inl_iff ..).mpr ⟨P', rfl, h3⟩⟩

/-- Strict weak transitions in `agentLTS` from a process coincide with `strictWeakStep`. -/
theorem strictWeakStep_agentLTS_inl_iff (μ : Action Name) (P : Proc Name Const)
    (A : Agent Name Const) :
    ((.inl P), A) ∈ SetRel.strictWeakStep (agentLTS env) .tau μ ↔
      ∃ P', A = .inl P' ∧ (P, P') ∈ SetRel.strictWeakStep (procLTS env) .tau μ := by
  refine ⟨fun h => ?_, fun ⟨P', hA, h⟩ => ?_⟩
  · rcases SetRel.mem_strictWeakStep_iff.mp h with ⟨A₁, A₂, h1, h2, h3⟩
    rcases (tauStar_agentLTS_inl_iff P A₁).mp h1 with ⟨P₁, rfl, h1'⟩
    rcases (AgentStep.inl_iff μ P₁ A₂).mp h2 with ⟨P₂, rfl, h2'⟩
    rcases (tauStar_agentLTS_inl_iff P₂ A).mp h3 with ⟨P', rfl, h3'⟩
    exact ⟨P', rfl, SetRel.mem_strictWeakStep_iff.mpr ⟨P₁, P₂, h1', h2', h3'⟩⟩
  · subst hA; rcases SetRel.mem_strictWeakStep_iff.mp h with ⟨P₁, P₂, h1, h2, h3⟩
    exact SetRel.mem_strictWeakStep_iff.mpr ⟨.inl P₁, .inl P₂,
      (tauStar_agentLTS_inl_iff ..).mpr ⟨P₁, rfl, h1⟩, .proc h2,
      (tauStar_agentLTS_inl_iff ..).mpr ⟨P', rfl, h3⟩⟩

/-- Weak bisimilarity on process agents coincides with `PiWeakBisim`. -/
theorem agentWeakBisim_inl_iff (P Q : Proc Name Const) :
    AgentWeakBisim env (.inl P) (.inl Q) ↔ PiWeakBisim env P Q := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rcases h with ⟨R, hR, hPQ⟩
    refine ⟨{p | (.inl p.1, .inl p.2) ∈ R}, ⟨⟨fun _ _ h' => hR.symm h'⟩, ?_⟩, hPQ⟩
    intro U V hUV μ U' hs hfr
    obtain ⟨B, hB, hr⟩ := hR.step hUV (.proc hs) (by simpa using hfr)
    rcases (weakStep_agentLTS_inl_iff ..).mp hB with ⟨V', rfl, hV'⟩; exact ⟨V', hV', hr⟩
  · rcases h with ⟨R, hR, hPQ⟩
    refine ⟨{p | ∃ U V, p.1 = .inl U ∧ p.2 = .inl V ∧ (U, V) ∈ R},
      ⟨⟨by rintro _ _ ⟨U, V, rfl, rfl, h'⟩; exact ⟨V, U, rfl, rfl, hR.symm h'⟩⟩, ?_⟩,
      ⟨P, Q, rfl, rfl, hPQ⟩⟩
    rintro _ _ ⟨U, V, rfl, rfl, hUV⟩ μ A' hs hfr
    rcases (AgentStep.inl_iff ..).mp hs with ⟨U', rfl, hU'⟩
    obtain ⟨V', hV', hr⟩ := hR.step hUV hU' (by simpa using hfr)
    exact ⟨.inl V', (weakStep_agentLTS_inl_iff ..).mpr ⟨V', rfl, hV'⟩, ⟨U', V', rfl, rfl, hr⟩⟩

/-- Expansion on process agents coincides with `PiExpands`. -/
theorem agentExpands_inl_iff (P Q : Proc Name Const) :
    AgentExpands env (.inl P) (.inl Q) ↔ PiExpands env P Q := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rcases h with ⟨R, hR, hPQ⟩
    refine ⟨{p | (.inl p.1, .inl p.2) ∈ R},
      fun U V hUV => ⟨fun μ U' hs hfr => ?_, fun μ V' hs hfr => ?_⟩, hPQ⟩
    · obtain ⟨B, hB, hr⟩ := hR.step_left hUV (.proc hs) (by simpa using hfr)
      rcases (strictWeakStep_agentLTS_inl_iff ..).mp hB with ⟨V', rfl, hV'⟩; exact ⟨V', hV', hr⟩
    · obtain ⟨A, hA, hr⟩ := hR.step_right hUV (.proc hs) (by simpa using hfr)
      rcases (optStep_agentLTS_inl_iff ..).mp hA with ⟨U', rfl, hU'⟩; exact ⟨U', hU', hr⟩
  · rcases h with ⟨R, hR, hPQ⟩
    refine ⟨{p | ∃ U V, p.1 = .inl U ∧ p.2 = .inl V ∧ (U, V) ∈ R}, ?_, ⟨P, Q, rfl, rfl, hPQ⟩⟩
    rintro _ _ ⟨U, V, rfl, rfl, hUV⟩; refine ⟨fun μ A' hs hfr => ?_, fun μ B' hs hfr => ?_⟩
    · rcases (AgentStep.inl_iff ..).mp hs with ⟨U', rfl, hU'⟩
      obtain ⟨V', hV', hr⟩ := hR.step_left hUV hU' (by simpa using hfr)
      exact ⟨.inl V', (strictWeakStep_agentLTS_inl_iff ..).mpr ⟨V', rfl, hV'⟩,
        ⟨U', V', rfl, rfl, hr⟩⟩
    · rcases (AgentStep.inl_iff ..).mp hs with ⟨V', rfl, hV'⟩
      obtain ⟨U', hU', hr⟩ := hR.step_right hUV hV' (by simpa using hfr)
      exact ⟨.inl U', (optStep_agentLTS_inl_iff ..).mpr ⟨U', rfl, hU'⟩, ⟨U', V', rfl, rfl, hr⟩⟩

/-- Contraction on process agents coincides with `PiContracts`. -/
theorem agentContracts_inl_iff (P Q : Proc Name Const) :
    AgentContracts env (.inl P) (.inl Q) ↔ PiContracts env P Q :=
  agentExpands_inl_iff Q P

end EquivarianceAndEmbedding

/-! ### Structural Inversion Lemmas for `Step` -/

namespace Step

variable {Name : Type u} {Const : Type v} [DecidableEq Name] {env : ConstEnv Name Const}

private theorem elim_alpha {μ : Action Name} {S T R : Proc Name Const} (h : Step env μ S R)
    (hα : S.EquivAlpha T) {C : Prop}
    (hinp : ∀ {a bs P}, μ = .inp a bs → bs.Nodup → a ∉ bs → R = P →
      (Proc.inp a bs P).EquivAlpha T → C)
    (hbout : ∀ {a bs P}, μ = .bout a bs → bs.Nodup → a ∉ bs → R = P →
      (Proc.bout a bs P).EquivAlpha T → C)
    (hparL : ∀ {P P' Q}, Step env μ P P' → (∀ b ∈ μ.bn, b ∉ Q.fn) → R = .par P' Q →
      (Proc.par P Q).EquivAlpha T → C)
    (hparR : ∀ {P Q Q'}, Step env μ Q Q' → (∀ b ∈ μ.bn, b ∉ P.fn) → R = .par P Q' →
      (Proc.par P Q).EquivAlpha T → C)
    (hres : ∀ {x P P'}, Step env μ P P' → x ∉ μ.names → R = .res x P' →
      (Proc.res x P).EquivAlpha T → C)
    (hcom : ∀ {ν P P' Q Q'}, μ = .tau → Step env ν P P' → Step env ν.comp Q Q' → ν.isIO →
      R = Proc.resList ν.bn (.par P' Q') → (Proc.par P Q).EquivAlpha T → C)
    (hrep : ∀ {a bs P P'}, Step env μ (.inp a bs P) P' → R = .par P' (.rep a bs P) →
      (Proc.rep a bs P).EquivAlpha T → C)
    (hcon : ∀ {k xs P}, AbsEquivAlpha (env k).params (env k).body xs P → Step env μ P R →
      (∀ b ∈ μ.bn, b ∉ xs) → (Proc.conApp k xs).EquivAlpha T → C) : C := by
  induction h with
  | alpha hα' _ ih => exact ih (hα'.symm.trans hα) hinp hbout hparL hparR hres hcom hrep hcon
  | inp hnd ha => exact hinp rfl hnd ha rfl hα
  | bout hnd ha => exact hbout rfl hnd ha rfl hα
  | parL hP hfr => exact hparL hP hfr rfl hα
  | parR hQ hfr => exact hparR hQ hfr rfl hα
  | res hP hx => exact hres hP hx rfl hα
  | com hP hQ hio => exact hcom rfl hP hQ hio rfl hα
  | rep hP => exact hrep hP rfl hα
  | con habs hP hxs => exact hcon habs hP hxs hα

/-- The inactive process `0` has no outgoing transitions. -/
theorem not_nil {μ : Action Name} {R : Proc Name Const} (h : Step env μ .nil R) : False :=
  elim_alpha h (.refl _) (fun _ _ _ _ h' => by cases h') (fun _ _ _ _ h' => by cases h')
    (fun _ _ _ h' => by cases h') (fun _ _ _ h' => by cases h') (fun _ _ _ h' => by cases h')
    (fun _ _ _ _ _ h' => by cases h') (fun _ _ h' => by cases h') (fun _ _ _ h' => by cases h')

/-- Inversion of transitions from a bound input prefix. -/
theorem inp_inv {μ : Action Name} {a : Name} {bs : List Name} {P R : Proc Name Const}
    (h : Step env μ (.inp a bs P) R) :
    ∃ bs' P', μ = .inp a bs' ∧ bs'.Nodup ∧ a ∉ bs' ∧ AbsEquivAlpha bs P bs' P' ∧ R = P' :=
  elim_alpha h (.refl _)
    (fun hμ hnd ha hR h' => by
      rcases (Proc.EquivAlpha.inp_iff ..).mp h' with ⟨rfl, habs⟩
      rw [← absEquivAlpha_def] at habs; exact ⟨_, _, hμ, hnd, ha, habs.symm, hR⟩)
    (by intros; cases ‹_›) (by intros; cases ‹_›) (by intros; cases ‹_›) (by intros; cases ‹_›)
    (by intros; cases ‹_›) (by intros; cases ‹_›) (by intros; cases ‹_›)

/-- Inversion of transitions from a bound output prefix. -/
theorem bout_inv {μ : Action Name} {a : Name} {bs : List Name} {P R : Proc Name Const}
    (h : Step env μ (.bout a bs P) R) :
    ∃ bs' P', μ = .bout a bs' ∧ bs'.Nodup ∧ a ∉ bs' ∧ AbsEquivAlpha bs P bs' P' ∧ R = P' :=
  elim_alpha h (.refl _) (by intros; cases ‹_›)
    (fun hμ hnd ha hR h' => by
      rcases (Proc.EquivAlpha.bout_iff ..).mp h' with ⟨rfl, habs⟩
      rw [← absEquivAlpha_def] at habs; exact ⟨_, _, hμ, hnd, ha, habs.symm, hR⟩)
    (by intros; cases ‹_›) (by intros; cases ‹_›) (by intros; cases ‹_›)
    (by intros; cases ‹_›) (by intros; cases ‹_›) (by intros; cases ‹_›)

/-- Inversion of transitions from a replicated input. -/
theorem rep_inv {μ : Action Name} {a : Name} {bs : List Name} {P R : Proc Name Const}
    (h : Step env μ (.rep a bs P) R) :
    ∃ P', Step env μ (.inp a bs P) P' ∧ R.EquivAlpha (.par P' (.rep a bs P)) :=
  elim_alpha h (.refl _) (by intros; cases ‹_›) (by intros; cases ‹_›) (by intros; cases ‹_›)
    (by intros; cases ‹_›) (by intros; cases ‹_›) (by intros; cases ‹_›)
    (fun hstep hR h' => by
      rcases (Proc.EquivAlpha.rep_iff ..).mp h' with ⟨ha, habs⟩
      rw [← absEquivAlpha_def] at habs
      have hinp : (Proc.inp a bs P).EquivAlpha (.inp _ _ _) :=
        (Proc.EquivAlpha.inp_iff ..).mpr ⟨ha.symm, by rw [← absEquivAlpha_def]; exact habs.symm⟩
      exact ⟨_, .alpha hinp hstep, hR ▸ .par (.refl _) h'⟩)
    (by intros; cases ‹_›)

/-- Inversion of transitions from a constant application. -/
theorem conApp_inv {μ : Action Name} {k : Const} {xs : List Name} {R : Proc Name Const}
    (h : Step env μ (.conApp k xs) R) :
    ∃ P, AbsEquivAlpha (env k).params (env k).body xs P ∧ Step env μ P R ∧
      (∀ b ∈ μ.bn, b ∉ xs) :=
  elim_alpha h (.refl _) (by intros; cases ‹_›) (by intros; cases ‹_›) (by intros; cases ‹_›)
    (by intros; cases ‹_›) (by intros; cases ‹_›) (by intros; cases ‹_›) (by intros; cases ‹_›)
    (fun habs hstep hxs h' => by
      rcases (Proc.EquivAlpha.conApp_iff ..).mp h' with ⟨rfl, rfl⟩; exact ⟨_, habs, hstep, hxs⟩)

/-- Inversion of transitions from a parallel composition up to α-equivalence. -/
theorem par_inv {μ : Action Name} {P Q R : Proc Name Const} (h : Step env μ (.par P Q) R) :
    (∃ P', Step env μ P P' ∧ (∀ b ∈ μ.bn, b ∉ Q.fn) ∧ R.EquivAlpha (.par P' Q)) ∨
    (∃ Q', Step env μ Q Q' ∧ (∀ b ∈ μ.bn, b ∉ P.fn) ∧ R.EquivAlpha (.par P Q')) ∨
    (μ = .tau ∧ ∃ ν P' Q', ν.isIO ∧ Step env ν P P' ∧ Step env ν.comp Q Q' ∧
      R = Proc.resList ν.bn (.par P' Q')) :=
  elim_alpha h (.refl _) (by intros; cases ‹_›) (by intros; cases ‹_›)
    (fun hP hfr hR h' => by
      rcases (Proc.EquivAlpha.par_iff ..).mp h' with ⟨hPα, hQα⟩
      exact Or.inl ⟨_, .alpha hPα.symm hP, fun b hb => hQα.fn_eq ▸ hfr b hb,
        hR ▸ .par (.refl _) hQα⟩)
    (fun hQ hfr hR h' => by
      rcases (Proc.EquivAlpha.par_iff ..).mp h' with ⟨hPα, hQα⟩
      exact Or.inr (Or.inl ⟨_, .alpha hQα.symm hQ, fun b hb => hPα.fn_eq ▸ hfr b hb,
        hR ▸ .par hPα (.refl _)⟩))
    (by intros; cases ‹_›)
    (fun hμ hP hQ hio hR h' => by
      rcases (Proc.EquivAlpha.par_iff ..).mp h' with ⟨hPα, hQα⟩
      exact Or.inr (Or.inr ⟨hμ, _, _, _, hio, .alpha hPα.symm hP, .alpha hQα.symm hQ, hR⟩))
    (by intros; cases ‹_›) (by intros; cases ‹_›)

/-- Raw inversion of transitions from a name restriction. -/
theorem res_inv {μ : Action Name} {x : Name} {P R : Proc Name Const} (h : Step env μ (.res x P) R) :
    ∃ y P₀ P₀', (Proc.res y P₀).EquivAlpha (.res x P) ∧ y ∉ μ.names ∧
      Step env μ P₀ P₀' ∧ R = .res y P₀' :=
  elim_alpha h (.refl _) (by intros; cases ‹_›) (by intros; cases ‹_›) (by intros; cases ‹_›)
    (by intros; cases ‹_›) (fun hP₀ hy hR h' => ⟨_, _, _, h', hy, hP₀, hR⟩)
    (by intros; cases ‹_›) (by intros; cases ‹_›) (by intros; cases ‹_›)

/-- Clean inversion of transitions from `(.res x P)` when `x ∉ μ.names` and `env` is closed. -/
theorem res_inv_of_notMem (henv : env.IsClosed) {μ : Action Name} {x : Name}
    {P R : Proc Name Const} (h : Step env μ (.res x P) R) (hx : x ∉ μ.names) :
    ∃ P', Step env μ P P' ∧ R.EquivAlpha (.res x P') := by
  obtain ⟨y, P₀, P₀', hα, hy, hstep, rfl⟩ := res_inv h
  rcases (Proc.EquivAlpha.res_iff ..).mp hα with ⟨π, hπy, hfix, hbody⟩
  have hx_not_erase : x ∉ P₀.fn.erase y := by
    intro hmem; have hπx := hfix x hmem; rw [Finset.mem_erase] at hmem
    exact hmem.1 (π.injective (hπx.trans hπy.symm))
  let σ : Equiv.Perm Name := Equiv.swap y x
  have hagree : ∀ z ∈ P₀.fn, (π⁻¹ * σ) z = z := by
    intro z hz; by_cases hzy : z = y
    · subst hzy; simp only [Equiv.Perm.coe_mul, Function.comp_apply, σ, Equiv.swap_apply_left]
      exact π.injective (by simp [hπy])
    · have hzm : z ∈ P₀.fn.erase y := Finset.mem_erase.mpr ⟨hzy, hz⟩
      have hzx : z ≠ x := fun hzx => hx_not_erase (hzx ▸ hzm)
      simp only [Equiv.Perm.coe_mul, Function.comp_apply, σ, Equiv.swap_apply_of_ne_of_ne hzy hzx]
      exact π.injective (by simp [hfix z hzm])
  have hP₀σ : (P₀.perm σ).EquivAlpha P :=
    (by simpa [Proc.perm_mul] using (Proc.EquivAlpha.perm_of_eqOn_fn hagree).perm π :
      (P₀.perm σ).EquivAlpha (P₀.perm π)).trans hbody
  have hμσ : μ.perm σ = μ := by
    have hne : ∀ z ∈ μ.names, z ≠ y ∧ z ≠ x := fun z hz =>
      ⟨fun h => hy (h ▸ hz), fun h => hx (h ▸ hz)⟩
    have hmap : ∀ {bs : List Name}, (∀ b ∈ bs, b ≠ y ∧ b ≠ x) → bs.map σ = bs := fun hbs =>
      (List.map_congr_left fun b hb =>
        Equiv.swap_apply_of_ne_of_ne (hbs b hb).1 (hbs b hb).2).trans (List.map_id _)
    cases μ with
    | tau => exact Action.perm_tau σ
    | inp a bs =>
      have ha := hne a (by simp)
      rw [Action.perm_inp, Equiv.swap_apply_of_ne_of_ne ha.1 ha.2,
        hmap fun b hb => hne b (by simp [hb])]
    | bout a bs =>
      have ha := hne a (by simp)
      rw [Action.perm_bout, Equiv.swap_apply_of_ne_of_ne ha.1 ha.2,
        hmap fun b hb => hne b (by simp [hb])]
    | abs _ => exact (not_abs hstep).elim
  have hx_not_P₀' : x ∉ P₀'.fn.erase y := by
    intro hmem; rw [Finset.mem_erase] at hmem
    rcases Finset.mem_union.mp (fn_subset henv hstep hmem.2) with hP₀x | hbn
    · exact hx_not_erase (Finset.mem_erase.mpr ⟨hmem.1, hP₀x⟩)
    · exact hx (Action.names_def μ ▸ Finset.mem_union_right _ hbn)
  exact ⟨P₀'.perm σ, .alpha hP₀σ.symm (by simpa [hμσ] using hstep.perm henv σ),
    Proc.EquivAlpha.res_swap_fresh' hx_not_P₀'⟩

/-- Clean inversion of transitions from `Proc.resList cs P` when `cs` avoids `μ.names`. -/
theorem resList_inv_of_notMem (henv : env.IsClosed) {μ : Action Name} {cs : List Name}
    {P R : Proc Name Const} (h : Step env μ (Proc.resList cs P) R)
    (hcs : ∀ c ∈ cs, c ∉ μ.names) :
    ∃ P', Step env μ P P' ∧ R.EquivAlpha (Proc.resList cs P') := by
  induction cs generalizing R with
  | nil => rw [Proc.resList_nil] at h; exact ⟨R, h, by rw [Proc.resList_nil]; exact .refl R⟩
  | cons c cs ih =>
    rw [Proc.resList_cons] at h
    obtain ⟨Q, hQ, hRα⟩ := res_inv_of_notMem henv h (hcs c (List.mem_cons_self ..))
    obtain ⟨P', hP', hQα⟩ := ih hQ (fun y hy => hcs y (List.mem_cons_of_mem c hy))
    refine ⟨P', hP', ?_⟩
    rw [Proc.resList_cons]
    exact hRα.trans (.res (π := 1) rfl (fun _ _ => rfl) (by simpa using hQα))

/-! ### Polarity and Non-Interaction Invariance -/

/-- Under a closed environment, an input transition witnesses a free input subject at `a`. -/
theorem hasFreeIn_of_inp (henv : env.IsClosed) {a : Name} {bs : List Name}
    {P P' : Proc Name Const} (h : Step env (.inp a bs) P P') : HasFreeIn env P a := by
  generalize hμ : Action.inp a bs = μ at h
  induction h with
  | alpha hα _ ih => exact (ih hμ).equivAlpha henv hα.symm
  | inp => cases hμ; exact .inp_subj _ _ _
  | bout | com => cases hμ
  | parL _ _ ih => exact .parL (ih hμ)
  | parR _ _ ih => exact .parR (ih hμ)
  | @res μ x _ _ _ hx ih => subst hμ; exact .res (fun hax => hx (by simp [hax])) (ih rfl)
  | rep _ ih => exact (HasFreeIn.rep_iff ..).mpr ((HasFreeIn.inp_iff ..).mp (ih hμ))
  | con habs _ _ ih => exact (HasFreeIn.conApp_iff_of_absEquivAlpha henv habs a).mpr (ih hμ)

/-- Under a closed environment, a bound output transition witnesses a free output subject at `a`. -/
theorem hasFreeOut_of_bout (henv : env.IsClosed) {a : Name} {bs : List Name}
    {P P' : Proc Name Const} (h : Step env (.bout a bs) P P') : HasFreeOut env P a := by
  generalize hμ : Action.bout a bs = μ at h
  induction h with
  | alpha hα _ ih => exact (ih hμ).equivAlpha henv hα.symm
  | bout => cases hμ; exact .bout_subj _ _ _
  | inp | com => cases hμ
  | parL _ _ ih => exact .parL (ih hμ)
  | parR _ _ ih => exact .parR (ih hμ)
  | @res μ x _ _ _ hx ih => subst hμ; exact .res (fun hax => hx (by simp [hax])) (ih rfl)
  | rep _ ih => exact (HasFreeOut.rep_iff ..).mpr ((HasFreeOut.inp_iff ..).mp (ih hμ))
  | con habs _ _ ih => exact (HasFreeOut.conApp_iff_of_absEquivAlpha henv habs a).mpr (ih hμ)

/-- Under a closed environment, transitions create no new free input subjects outside `μ.bn`. -/
theorem hasFreeIn_subset (henv : env.IsClosed) {μ : Action Name} {P P' : Proc Name Const}
    (h : Step env μ P P') : ∀ x, x ∉ μ.bn → HasFreeIn env P' x → HasFreeIn env P x := by
  induction h with
  | alpha hα _ ih => exact fun x hx h' => (ih x hx h').equivAlpha henv hα.symm
  | inp => intro x hx h'; rw [Action.bn_inp] at hx; exact .inp_body hx h'
  | bout => intro x hx h'; rw [Action.bn_bout] at hx; exact .bout_body hx h'
  | parL _ _ ih =>
    exact fun x hx h' => ((HasFreeIn.par_iff ..).mp h').elim (fun h1 => .parL (ih x hx h1)) .parR
  | parR _ _ ih =>
    exact fun x hx h' => ((HasFreeIn.par_iff ..).mp h').elim .parL (fun h2 => .parR (ih x hx h2))
  | res _ _ ih =>
    intro x hx h'; rcases (HasFreeIn.res_iff ..).mp h' with ⟨hne, hP'⟩; exact .res hne (ih x hx hP')
  | com _ _ _ ihP ihQ =>
    intro x _ h'; rcases (HasFreeIn.resList_iff ..).mp h' with ⟨hnb, hpar⟩
    exact ((HasFreeIn.par_iff ..).mp hpar).elim
      (fun h1 => .parL (ihP x hnb h1)) (fun h2 => .parR (ihQ x (by simpa using hnb) h2))
  | rep _ ih =>
    exact fun x hx h' => ((HasFreeIn.par_iff ..).mp h').elim
      (fun h1 => (HasFreeIn.rep_iff ..).mpr ((HasFreeIn.inp_iff ..).mp (ih x hx h1))) id
  | con habs _ _ ih =>
    exact fun x hx h' => (HasFreeIn.conApp_iff_of_absEquivAlpha henv habs x).mpr (ih x hx h')

/-- Under a closed environment, transitions create no new free output subjects outside `μ.bn`. -/
theorem hasFreeOut_subset (henv : env.IsClosed) {μ : Action Name} {P P' : Proc Name Const}
    (h : Step env μ P P') : ∀ x, x ∉ μ.bn → HasFreeOut env P' x → HasFreeOut env P x := by
  induction h with
  | alpha hα _ ih => exact fun x hx h' => (ih x hx h').equivAlpha henv hα.symm
  | inp => intro x hx h'; rw [Action.bn_inp] at hx; exact .inp_body hx h'
  | bout => intro x hx h'; rw [Action.bn_bout] at hx; exact .bout_body hx h'
  | parL _ _ ih =>
    exact fun x hx h' => ((HasFreeOut.par_iff ..).mp h').elim (fun h1 => .parL (ih x hx h1)) .parR
  | parR _ _ ih =>
    exact fun x hx h' => ((HasFreeOut.par_iff ..).mp h').elim .parL (fun h2 => .parR (ih x hx h2))
  | res _ _ ih =>
    intro x hx h'; rcases (HasFreeOut.res_iff ..).mp h' with ⟨hne, hP'⟩
    exact .res hne (ih x hx hP')
  | com _ _ _ ihP ihQ =>
    intro x _ h'; rcases (HasFreeOut.resList_iff ..).mp h' with ⟨hnb, hpar⟩
    exact ((HasFreeOut.par_iff ..).mp hpar).elim
      (fun h1 => .parL (ihP x hnb h1)) (fun h2 => .parR (ihQ x (by simpa using hnb) h2))
  | rep _ ih =>
    exact fun x hx h' => ((HasFreeOut.par_iff ..).mp h').elim
      (fun h1 => (HasFreeOut.rep_iff ..).mpr ((HasFreeOut.inp_iff ..).mp (ih x hx h1))) id
  | con habs _ _ ih =>
    exact fun x hx h' => (HasFreeOut.conApp_iff_of_absEquivAlpha henv habs x).mpr (ih x hx h')

/-- Silent transitions preserve process non-interaction under a closed constant environment. -/
theorem cannotInteractProc_tau (henv : env.IsClosed) {P P' Q : Proc Name Const}
    (hci : CannotInteractProc env P Q) (h : Step env .tau P P') :
    CannotInteractProc env P' Q := by
  rcases (cannotInteractProc_iff env P Q).mp hci with ⟨h1, h2⟩
  exact (cannotInteractProc_iff env P' Q).mpr
    ⟨fun x hIn hOut => h1 x (hasFreeIn_subset henv h x (by simp) hIn) hOut,
      fun x hOut hIn => h2 x (hasFreeOut_subset henv h x (by simp) hOut) hIn⟩

/-- Multi-step silent reductions preserve process non-interaction under a closed environment. -/
theorem cannotInteractProc_tauStar (henv : env.IsClosed) {P P' Q : Proc Name Const}
    (hci : CannotInteractProc env P Q) (h : (P, P') ∈ SetRel.tauStar (procLTS env) .tau) :
    CannotInteractProc env P' Q := by
  rw [SetRel.mem_tauStar_iff] at h
  induction h with | refl => exact hci | tail _ hs ih => exact cannotInteractProc_tau henv ih hs

/-- If two processes cannot interact, any silent step of their parallel composition is internal to
one side and preserves non-interaction. -/
theorem par_tau_of_cannotInteractProc (henv : env.IsClosed) {P Q R : Proc Name Const}
    (hci : CannotInteractProc env P Q) (h : Step env .tau (.par P Q) R) :
    (∃ P', Step env .tau P P' ∧ R.EquivAlpha (.par P' Q) ∧ CannotInteractProc env P' Q) ∨
    (∃ Q', Step env .tau Q Q' ∧ R.EquivAlpha (.par P Q') ∧ CannotInteractProc env P Q') := by
  rcases par_inv h with ⟨P', hP', _, hα⟩ | ⟨Q', hQ', _, hα⟩ | ⟨_, ν, P', Q', hio, hP', hQ', _⟩
  · exact Or.inl ⟨P', hP', hα, cannotInteractProc_tau henv hci hP'⟩
  · exact Or.inr ⟨Q', hQ', hα, (cannotInteractProc_tau henv hci.symm hQ').symm⟩
  · rcases (Action.isIO_iff ν).mp hio with hin | hout
    · rcases (Action.isInput_iff ν).mp hin with ⟨a, bs, rfl⟩
      rw [Action.comp_inp] at hQ'
      exact (((cannotInteractProc_iff env P Q).mp hci).1 a
        (hasFreeIn_of_inp henv hP') (hasFreeOut_of_bout henv hQ')).elim
    · rcases (Action.isOutput_iff ν).mp hout with ⟨a, bs, rfl⟩
      rw [Action.comp_bout] at hQ'
      exact (((cannotInteractProc_iff env P Q).mp hci).2 a
        (hasFreeOut_of_bout henv hP') (hasFreeIn_of_inp henv hQ')).elim

/-- If a static context `C` cannot interact with `P`, any silent step of `C.plug P` arises either
internally in `C.proc` or internally in `P`, preserving non-interaction. -/
theorem staticCtx_tau_of_cannotInteractCtx (henv : env.IsClosed)
    {C : StaticCtx Name Const} {P R : Proc Name Const}
    (hci : CannotInteractCtx env C P) (h : Step env .tau (C.plug P) R) :
    (∃ C' : StaticCtx Name Const,
      C'.resNames = C.resNames ∧ Step env .tau C.proc C'.proc ∧
      R.EquivAlpha (C'.plug P) ∧ CannotInteractCtx env C' P) ∨
    (∃ P' : Proc Name Const,
      Step env .tau P P' ∧ R.EquivAlpha (C.plug P') ∧ CannotInteractCtx env C P') := by
  rw [StaticCtx.plug_def] at h
  obtain ⟨Q, hQ, hRα⟩ := resList_inv_of_notMem henv h (by simp)
  rcases par_tau_of_cannotInteractProc henv ((cannotInteractCtx_iff env C P).mp hci) hQ with
    ⟨R', hR', hQα, hci'⟩ | ⟨P', hP', hQα, hci'⟩
  · exact Or.inl ⟨⟨C.resNames, R'⟩, rfl, hR',
      by rw [StaticCtx.plug_def]; exact hRα.trans (Proc.EquivAlpha.resList C.resNames hQα),
      (cannotInteractCtx_iff ..).mpr hci'⟩
  · exact Or.inr ⟨P', hP',
      by rw [StaticCtx.plug_def]; exact hRα.trans (Proc.EquivAlpha.resList C.resNames hQα),
      (cannotInteractCtx_iff ..).mpr hci'⟩

/-- Multi-step silent reductions of `C.plug P` when `C` cannot interact with `P` decompose into
independent silent reductions of `C.proc` and `P`, preserving non-interaction. -/
theorem tauStar_staticCtx_of_cannotInteractCtx (henv : env.IsClosed)
    {C : StaticCtx Name Const} {P R : Proc Name Const}
    (hci : CannotInteractCtx env C P)
    (h : (C.plug P, R) ∈ SetRel.tauStar (procLTS env) .tau) :
    ∃ (C' : StaticCtx Name Const) (P' : Proc Name Const),
      C'.resNames = C.resNames ∧
      (C.proc, C'.proc) ∈ SetRel.tauStar (procLTS env) .tau ∧
      (P, P') ∈ SetRel.tauStar (procLTS env) .tau ∧
      R.EquivAlpha (C'.plug P') ∧ CannotInteractCtx env C' P' := by
  rw [SetRel.mem_tauStar_iff] at h
  induction h with
  | refl => exact ⟨C, P, rfl, SetRel.tauStar_refl _ _ _, SetRel.tauStar_refl _ _ _, .refl _, hci⟩
  | @tail Q R _ hstep ih =>
    obtain ⟨C₁, P₁, hres₁, hC₁, hP₁, hQα, hci₁⟩ := ih
    rcases staticCtx_tau_of_cannotInteractCtx henv hci₁ (.alpha hQα.symm hstep) with
      ⟨C₂, hres₂, hC₂, hRα, hci₂⟩ | ⟨P₂, hP₂, hRα, hci₂⟩
    · exact ⟨C₂, P₁, hres₂.trans hres₁, SetRel.tauStar_tail hC₁ hC₂, hP₁, hRα, hci₂⟩
    · exact ⟨C₁, P₂, hres₁, hC₁, SetRel.tauStar_tail hP₁ hP₂, hRα, hci₂⟩

end Step

end InternalPi

end
