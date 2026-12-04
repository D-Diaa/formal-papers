module

public import Mathlib.Logic.Relation
public import Mathlib.Order.FixedPoints

/-!
# Guarded Command Language, Operational Semantics, and Total-Correctness Hoare Logic

Defines Dijkstra's Guarded Command Language (GCL) extended with named specification blocks and
procedure calls over an arbitrary state space `State`, together with big-step operational
semantics, dynamic-logic diamond modalities, and total-correctness weakest preconditions.

## Main declarations

- `HoareRefinement.Contract`, `HoareRefinement.MethodSpec`: pre- and postcondition contracts and
  sound operational method specifications over `State`.
- `HoareRefinement.Stmt`: GCL statements (`hole`, `skip`, `assign`, `seq`, `cond`, `loop`, `block`,
  `call`), variable-update helper `HoareRefinement.Stmt.varAssign`, and concreteness predicates
  `HoareRefinement.Stmt.IsConcrete` and `HoareRefinement.Stmt.IsHoleFree`.
- `HoareRefinement.BigStep`, `HoareRefinement.Diamond`: big-step terminating operational semantics
  and total-correctness dynamic-logic diamond modality `⟨S⟩ Q`.
- `HoareRefinement.WpHom`, `HoareRefinement.Wp`, `HoareRefinement.HoareValid`: Knaster--Tarski
  inductive loop weakest precondition, monotone weakest-precondition semantics, and
  total-correctness Hoare triple validity `{P} S {Q}`, with monotonicity
  (`HoareRefinement.Wp.mono`), soundness relative to operational execution
  (`HoareRefinement.hoareValid_imp_diamond`), and equivalence on deterministic statements
  (`HoareRefinement.diamond_iff_hoareValid_of_det`).
-/

@[expose] public section

namespace HoareRefinement

universe u v

/-- A single-state pre- and postcondition contract `(pre, post)` over state space `State`. -/
@[ext]
structure Contract (State : Type u) where
  /-- The precondition predicate on pre-states. -/
  pre : State → Prop
  /-- The postcondition predicate on post-states. -/
  post : State → Prop

/-- A relational method specification over state space `State`, pairing a precondition `pre`, a
two-state postcondition `post σ₀ σ₁` (relating pre-state `σ₀` to post-state `σ₁`), an operational
transition relation `exec`, and a soundness proof guaranteeing termination and postcondition
satisfaction from every state satisfying `pre`. -/
@[ext]
structure MethodSpec (State : Type u) where
  /-- The method precondition on initial states. -/
  pre : State → Prop
  /-- The relational postcondition relating initial state `σ₀` and final state `σ₁`. -/
  post : State → State → Prop
  /-- The operational execution relation of the method. -/
  exec : State → State → Prop
  /-- Every execution starting in a state satisfying `pre` terminates and satisfies `post`. -/
  sound : ∀ σ₀, pre σ₀ → (∃ σ₁, exec σ₀ σ₁) ∧ ∀ σ₁, exec σ₀ σ₁ → post σ₀ σ₁

/-- Constructs a deterministic `MethodSpec` from a total state transformer `f : State → State` and
a relational contract `(pre, post)`. -/
def MethodSpec.ofTotalFun {State : Type u} (pre : State → Prop) (post : State → State → Prop)
    (f : State → State) (hf : ∀ σ, pre σ → post σ (f σ)) : MethodSpec State where
  pre := pre
  post := post
  exec := fun σ₀ σ₁ ↦ σ₁ = f σ₀
  sound := fun σ₀ hpre ↦ ⟨⟨f σ₀, rfl⟩, fun _ h ↦ h ▸ hf σ₀ hpre⟩

/-- Statements of Dijkstra's Guarded Command Language (GCL) over state space `State`, extended
with abstract statement placeholders (`hole`), named specification blocks (`block`), and method
calls (`call`). -/
inductive Stmt (State : Type u) : Type u where
  /-- An unrefined abstract statement placeholder (program hole). -/
  | hole : Stmt State
  /-- The empty statement `skip` leaving the state unchanged. -/
  | skip : Stmt State
  /-- Deterministic state assignment `x := E` modeled as a state update `f : State → State`. -/
  | assign : (State → State) → Stmt State
  /-- Sequential composition `S₁ ; S₂`. -/
  | seq : Stmt State → Stmt State → Stmt State
  /-- Multi-branch guarded selection `if G₁ → S₁ elseif ... Gₙ → Sₙ fi`. -/
  | cond : List ((State → Prop) × Stmt State) → Stmt State
  /-- Guarded repetition `do [I, V] G → S od` annotated with invariant `I` and variant `V`. -/
  | loop : (State → Prop) → (State → Int) → (State → Prop) → Stmt State → Stmt State
  /-- A named abstract block `Block B` carrying precondition `P'` and relational postcondition
  `Q' : State → State → Prop` relating pre- and post-states. -/
  | block : String → (State → Prop) → (State → State → Prop) → Stmt State
  /-- A call to a named method `m` in the method environment. -/
  | call : String → Stmt State

/-- Custom structural induction principle for `Stmt`, handling the nested `List` in `cond`. -/
@[elab_as_elim]
theorem Stmt.recOn' {State : Type u} {motive : Stmt State → Prop}
    (hole : motive .hole)
    (skip : motive .skip)
    (assign : ∀ f, motive (.assign f))
    (seq : ∀ S₁ S₂, motive S₁ → motive S₂ → motive (.seq S₁ S₂))
    (cond : ∀ branches, (∀ b ∈ branches, motive b.2) → motive (.cond branches))
    (loop : ∀ I V G body, motive body → motive (.loop I V G body))
    (block : ∀ name P Q, motive (.block name P Q))
    (call : ∀ m, motive (.call m)) :
    ∀ S : Stmt State, motive S :=
  @Stmt.rec State motive (fun bs ↦ ∀ b ∈ bs, motive b.2) (fun b ↦ motive b.2)
    hole skip assign seq cond loop block call
    (fun _ h ↦ False.elim (List.not_mem_nil h))
    (fun _ _ ihb ihbs _ h ↦ by
      rcases List.mem_cons.1 h with rfl | hmem
      · exact ihb
      · exact ihbs _ hmem)
    (fun _ _ ih ↦ ih)

/-- Assignment `x := E` on variable-valuation states `Var → Val`. -/
def Stmt.varAssign {Var : Type u} {Val : Type v} [DecidableEq Var]
    (x : Var) (E : (Var → Val) → Val) : Stmt (Var → Val) :=
  .assign (fun σ y ↦ if y = x then E σ else σ y)

/-- Defining equation for `Stmt.varAssign`. -/
theorem Stmt.varAssign_def {Var : Type u} {Val : Type v} [DecidableEq Var]
    (x : Var) (E : (Var → Val) → Val) :
    Stmt.varAssign x E = .assign (fun σ y ↦ if y = x then E σ else σ y) :=
  rfl

mutual
  /-- A statement is concrete if it contains neither abstract holes (`hole`) nor uninstantiated
  specification blocks (`block`). -/
  def Stmt.IsConcrete {State : Type u} : Stmt State → Prop
    | .hole => False
    | .skip => True
    | .assign _ => True
    | .seq S₁ S₂ => S₁.IsConcrete ∧ S₂.IsConcrete
    | .cond branches => Stmt.branchesConcrete branches
    | .loop _ _ _ body => body.IsConcrete
    | .block _ _ _ => False
    | .call _ => True

  /-- Auxiliary concreteness predicate for branch lists of guarded selection. -/
  def Stmt.branchesConcrete {State : Type u} : List ((State → Prop) × Stmt State) → Prop
    | [] => True
    | (_, s) :: bs => s.IsConcrete ∧ Stmt.branchesConcrete bs
end

@[simp, grind =]
theorem Stmt.branchesConcrete_iff {State : Type u}
    (branches : List ((State → Prop) × Stmt State)) :
    Stmt.branchesConcrete branches ↔ ∀ b ∈ branches, b.2.IsConcrete := by
  induction branches with
  | nil => simp [Stmt.branchesConcrete]
  | cons b bs ih =>
      rcases b with ⟨g, s⟩
      simp [Stmt.branchesConcrete, ih]

@[simp, grind =]
theorem Stmt.isConcrete_hole {State : Type u} : (Stmt.hole : Stmt State).IsConcrete ↔ False :=
  Iff.rfl

@[simp, grind =]
theorem Stmt.isConcrete_skip {State : Type u} : (Stmt.skip : Stmt State).IsConcrete ↔ True :=
  Iff.rfl

@[simp, grind =]
theorem Stmt.isConcrete_assign {State : Type u} (f : State → State) :
    (Stmt.assign f).IsConcrete ↔ True :=
  Iff.rfl

@[simp, grind =]
theorem Stmt.isConcrete_seq {State : Type u} (S₁ S₂ : Stmt State) :
    (Stmt.seq S₁ S₂).IsConcrete ↔ S₁.IsConcrete ∧ S₂.IsConcrete :=
  Iff.rfl

@[simp, grind =]
theorem Stmt.isConcrete_cond {State : Type u} (branches : List ((State → Prop) × Stmt State)) :
    (Stmt.cond branches).IsConcrete ↔ ∀ b ∈ branches, b.2.IsConcrete :=
  Stmt.branchesConcrete_iff branches

@[simp, grind =]
theorem Stmt.isConcrete_loop {State : Type u} (I : State → Prop) (V : State → Int)
    (G : State → Prop) (body : Stmt State) :
    (Stmt.loop I V G body).IsConcrete ↔ body.IsConcrete :=
  Iff.rfl

@[simp, grind =]
theorem Stmt.isConcrete_block {State : Type u} (name : String) (P : State → Prop)
    (Q : State → State → Prop) :
    (Stmt.block name P Q).IsConcrete ↔ False :=
  Iff.rfl

@[simp, grind =]
theorem Stmt.isConcrete_call {State : Type u} (m : String) :
    (Stmt.call m : Stmt State).IsConcrete ↔ True :=
  Iff.rfl

mutual
  /-- A statement is hole-free if it contains no raw `hole` constructors (though it may still
  contain named `block` placeholders awaiting block instantiation). -/
  def Stmt.IsHoleFree {State : Type u} : Stmt State → Prop
    | .hole => False
    | .skip => True
    | .assign _ => True
    | .seq S₁ S₂ => S₁.IsHoleFree ∧ S₂.IsHoleFree
    | .cond branches => Stmt.branchesHoleFree branches
    | .loop _ _ _ body => body.IsHoleFree
    | .block _ _ _ => True
    | .call _ => True

  /-- Auxiliary hole-freeness predicate for branch lists of guarded selection. -/
  def Stmt.branchesHoleFree {State : Type u} : List ((State → Prop) × Stmt State) → Prop
    | [] => True
    | (_, s) :: bs => s.IsHoleFree ∧ Stmt.branchesHoleFree bs
end

@[simp, grind =]
theorem Stmt.branchesHoleFree_iff {State : Type u}
    (branches : List ((State → Prop) × Stmt State)) :
    Stmt.branchesHoleFree branches ↔ ∀ b ∈ branches, b.2.IsHoleFree := by
  induction branches with
  | nil => simp [Stmt.branchesHoleFree]
  | cons b bs ih =>
      rcases b with ⟨g, s⟩
      simp [Stmt.branchesHoleFree, ih]

@[simp, grind =]
theorem Stmt.isHoleFree_hole {State : Type u} : (Stmt.hole : Stmt State).IsHoleFree ↔ False :=
  Iff.rfl

@[simp, grind =]
theorem Stmt.isHoleFree_skip {State : Type u} : (Stmt.skip : Stmt State).IsHoleFree ↔ True :=
  Iff.rfl

@[simp, grind =]
theorem Stmt.isHoleFree_assign {State : Type u} (f : State → State) :
    (Stmt.assign f).IsHoleFree ↔ True :=
  Iff.rfl

@[simp, grind =]
theorem Stmt.isHoleFree_seq {State : Type u} (S₁ S₂ : Stmt State) :
    (Stmt.seq S₁ S₂).IsHoleFree ↔ S₁.IsHoleFree ∧ S₂.IsHoleFree :=
  Iff.rfl

@[simp, grind =]
theorem Stmt.isHoleFree_cond {State : Type u} (branches : List ((State → Prop) × Stmt State)) :
    (Stmt.cond branches).IsHoleFree ↔ ∀ b ∈ branches, b.2.IsHoleFree :=
  Stmt.branchesHoleFree_iff branches

@[simp, grind =]
theorem Stmt.isHoleFree_loop {State : Type u} (I : State → Prop) (V : State → Int)
    (G : State → Prop) (body : Stmt State) :
    (Stmt.loop I V G body).IsHoleFree ↔ body.IsHoleFree :=
  Iff.rfl

@[simp, grind =]
theorem Stmt.isHoleFree_block {State : Type u} (name : String) (P : State → Prop)
    (Q : State → State → Prop) :
    (Stmt.block name P Q).IsHoleFree ↔ True :=
  Iff.rfl

@[simp, grind =]
theorem Stmt.isHoleFree_call {State : Type u} (m : String) :
    (Stmt.call m : Stmt State).IsHoleFree ↔ True :=
  Iff.rfl

/-- Every concrete statement is hole-free. -/
theorem Stmt.IsConcrete.isHoleFree {State : Type u} {S : Stmt State} (h : S.IsConcrete) :
    S.IsHoleFree := by
  induction S using Stmt.recOn' with
  | hole => exact False.elim h
  | skip => trivial
  | assign _ => trivial
  | seq S₁ S₂ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | cond branches ih =>
      rw [Stmt.isConcrete_cond] at h
      rw [Stmt.isHoleFree_cond]
      intro b hb
      exact ih b hb (h b hb)
  | loop I V G body ih => exact ih h
  | block _ _ _ => exact False.elim h
  | call _ => trivial

/-- Big-step terminating operational semantics `BigStep env S σ σ'` for concrete GCL statements
relative to a method environment `env : String → MethodSpec State`. -/
inductive BigStep {State : Type u} (env : String → MethodSpec State) :
    Stmt State → State → State → Prop where
  /-- `skip` terminates immediately in the initial state. -/
  | skip (σ : State) : BigStep env .skip σ σ
  /-- `assign f` updates the state from `σ` to `f σ`. -/
  | assign (f : State → State) (σ : State) : BigStep env (.assign f) σ (f σ)
  /-- `seq S₁ S₂` executes `S₁` to an intermediate state `σ₁` and then `S₂` to `σ₂`. -/
  | seq {S₁ S₂ : Stmt State} {σ₀ σ₁ σ₂ : State} :
      BigStep env S₁ σ₀ σ₁ → BigStep env S₂ σ₁ σ₂ → BigStep env (.seq S₁ S₂) σ₀ σ₂
  /-- `cond branches` non-deterministically selects an enabled branch `(G, S)` and executes `S`. -/
  | cond {branches : List ((State → Prop) × Stmt State)} {b : (State → Prop) × Stmt State}
      {σ σ' : State} :
      b ∈ branches → b.1 σ → BigStep env b.2 σ σ' → BigStep env (.cond branches) σ σ'
  /-- `loop I V G body` terminates immediately when guard `G` is false. -/
  | loopFalse {I : State → Prop} {V : State → Int} {G : State → Prop} {body : Stmt State}
      {σ : State} : ¬ G σ → BigStep env (.loop I V G body) σ σ
  /-- `loop I V G body` executes `body` and repeats when guard `G` holds. -/
  | loopTrue {I : State → Prop} {V : State → Int} {G : State → Prop} {body : Stmt State}
      {σ₀ σ₁ σ₂ : State} :
      G σ₀ → BigStep env body σ₀ σ₁ → BigStep env (.loop I V G body) σ₁ σ₂ →
        BigStep env (.loop I V G body) σ₀ σ₂
  /-- `call m` executes the relational transition of `env m` when its precondition holds. -/
  | call {m : String} {σ₀ σ₁ : State} :
      (env m).pre σ₀ → (env m).exec σ₀ σ₁ → BigStep env (.call m) σ₀ σ₁

/-- Dynamic-logic diamond modality `P ⟹ ⟨S⟩ Q`: from every initial state satisfying `P`, there
exists a terminating execution of `S` reaching a state satisfying `Q`. -/
def Diamond {State : Type u} (env : String → MethodSpec State)
    (P : State → Prop) (S : Stmt State) (Q : State → Prop) : Prop :=
  ∀ σ, P σ → ∃ σ', BigStep env S σ σ' ∧ Q σ'

@[simp, grind =]
theorem diamond_iff {State : Type u} (env : String → MethodSpec State)
    (P : State → Prop) (S : Stmt State) (Q : State → Prop) :
    Diamond env P S Q ↔ ∀ σ, P σ → ∃ σ', BigStep env S σ σ' ∧ Q σ' :=
  Iff.rfl

/-- Knaster--Tarski inductive loop weakest precondition `LoopWp step G Q σ`: starting at `σ`,
every execution of `do G → body od` terminates in finitely many steps in a state satisfying `Q`. -/
def LoopWp {State : Type u} (step : (State → Prop) →o (State → Prop))
    (G Q : State → Prop) : State → Prop :=
  OrderHom.lfp
    { toFun := fun R σ ↦ (¬ G σ ∧ Q σ) ∨ (G σ ∧ step R σ)
      monotone' := fun _ _ hR σ h ↦ by
        rcases h with ⟨hnG, hq⟩ | ⟨hG, hs⟩
        · exact Or.inl ⟨hnG, hq⟩
        · exact Or.inr ⟨hG, step.monotone hR σ hs⟩ }

/-- Loop exit introduction rule for `LoopWp`. -/
theorem LoopWp.done {State : Type u} {step : (State → Prop) →o (State → Prop)}
    {G Q : State → Prop} {σ : State} (hnG : ¬ G σ) (hq : Q σ) :
    LoopWp step G Q σ := by
  unfold LoopWp
  rw [← OrderHom.map_lfp]
  exact Or.inl ⟨hnG, hq⟩

/-- Loop iteration introduction rule for `LoopWp`. -/
theorem LoopWp.step {State : Type u} {step : (State → Prop) →o (State → Prop)}
    {G Q : State → Prop} {σ : State} (hG : G σ) (hbody : step (LoopWp step G Q) σ) :
    LoopWp step G Q σ := by
  unfold LoopWp
  rw [← OrderHom.map_lfp]
  exact Or.inr ⟨hG, hbody⟩

/-- Unfolding characterization of `LoopWp`. -/
theorem loopWp_iff {State : Type u} (step : (State → Prop) →o (State → Prop))
    (G Q : State → Prop) (σ : State) :
    LoopWp step G Q σ ↔ (¬ G σ ∧ Q σ) ∨ (G σ ∧ step (LoopWp step G Q) σ) := by
  conv_lhs => unfold LoopWp; rw [← OrderHom.map_lfp]
  rfl

/-- Knaster--Tarski induction principle for `LoopWp`. -/
theorem LoopWp.ind {State : Type u} {step : (State → Prop) →o (State → Prop)}
    {G Q Inv : State → Prop}
    (hdone : ∀ σ, ¬ G σ → Q σ → Inv σ)
    (hstep : ∀ σ, G σ → step Inv σ → Inv σ) :
    ∀ σ, LoopWp step G Q σ → Inv σ := by
  refine OrderHom.lfp_le _ (a := Inv) ?_
  intro σ h
  rcases h with ⟨hnG, hq⟩ | ⟨hG, hs⟩
  · exact hdone σ hnG hq
  · exact hstep σ hG hs

/-- Monotonicity of `LoopWp` in the postcondition `Q` and step transformer `step`. -/
theorem LoopWp.mono {State : Type u} {step₁ step₂ : (State → Prop) →o (State → Prop)}
    (hstep : ∀ (R : State → Prop) (σ : State), step₁ R σ → step₂ R σ)
    {G Q₁ Q₂ : State → Prop} (hQ : ∀ σ, Q₁ σ → Q₂ σ) {σ : State}
    (h : LoopWp step₁ G Q₁ σ) : LoopWp step₂ G Q₂ σ := by
  refine LoopWp.ind (fun σ' hnG hq ↦ LoopWp.done hnG (hQ σ' hq)) ?_ σ h
  intro σ' hG hbody
  exact LoopWp.step hG (hstep (LoopWp step₂ G Q₂) σ' hbody)

private def branchesAllWp {State : Type u}
    (wpStmt : Stmt State → (State → Prop) →o (State → Prop)) :
    List ((State → Prop) × Stmt State) → (State → Prop) →o (State → Prop) :=
  List.rec
    { toFun := fun _ _ ↦ True
      monotone' := fun _ _ _ _ _ ↦ trivial }
    (fun b _ ih ↦
      { toFun := fun Q σ ↦ (b.1 σ → wpStmt b.2 Q σ) ∧ ih Q σ
        monotone' := fun _ _ hQ σ ⟨h1, h2⟩ ↦
          ⟨fun hg ↦ (wpStmt b.2).monotone hQ σ (h1 hg), ih.monotone hQ σ h2⟩ })

private theorem branchesAllWp_apply {State : Type u}
    (wpStmt : Stmt State → (State → Prop) →o (State → Prop))
    (branches : List ((State → Prop) × Stmt State)) (Q : State → Prop) (σ : State) :
    branchesAllWp wpStmt branches Q σ ↔ ∀ b ∈ branches, b.1 σ → wpStmt b.2 Q σ := by
  induction branches with
  | nil =>
      change True ↔ _
      simp
  | cons b bs ih =>
      change ((b.1 σ → wpStmt b.2 Q σ) ∧ branchesAllWp wpStmt bs Q σ) ↔ _
      rw [ih, List.forall_mem_cons]

/-- Monotone weakest-precondition operator `WpHom env S : (State → Prop) →o (State → Prop)`. -/
def WpHom {State : Type u} (env : String → MethodSpec State) :
    Stmt State → (State → Prop) →o (State → Prop) :=
  @Stmt.rec State
    (fun _ ↦ (State → Prop) →o (State → Prop))
    (fun _ ↦ (State → Prop) →o (State → Prop))
    (fun _ ↦ (State → Prop) →o (State → Prop))
    { toFun := fun _ _ ↦ False
      monotone' := fun _ _ _ _ h ↦ False.elim h }
    { toFun := fun Q σ ↦ Q σ
      monotone' := fun _ _ hQ σ h ↦ hQ σ h }
    (fun f ↦
      { toFun := fun Q σ ↦ Q (f σ)
        monotone' := fun _ _ hQ σ h ↦ hQ (f σ) h })
    (fun _ _ wp₁ wp₂ ↦ wp₁.comp wp₂)
    (fun branches wpBranches ↦
      { toFun := fun Q σ ↦ (∃ b ∈ branches, b.1 σ) ∧ wpBranches Q σ
        monotone' := fun _ _ hQ σ ⟨hex, hall⟩ ↦ ⟨hex, wpBranches.monotone hQ σ hall⟩ })
    (fun _ _ G _ wpBody ↦
      { toFun := fun Q σ ↦ LoopWp wpBody G Q σ
        monotone' := fun _ _ hQ _ h ↦ LoopWp.mono (fun _ _ hs ↦ hs) hQ h })
    (fun _ P' Q' ↦
      { toFun := fun Q σ ↦ P' σ ∧ ∀ σ', Q' σ σ' → Q σ'
        monotone' := fun _ _ hQ _ ⟨hp, hpost⟩ ↦ ⟨hp, fun σ' hq' ↦ hQ σ' (hpost σ' hq')⟩ })
    (fun m ↦
      { toFun := fun Q σ ↦ (env m).pre σ ∧ ∀ σ', (env m).post σ σ' → Q σ'
        monotone' := fun _ _ hQ _ ⟨hp, hpost⟩ ↦ ⟨hp, fun σ' hm ↦ hQ σ' (hpost σ' hm)⟩ })
    { toFun := fun _ _ ↦ True
      monotone' := fun _ _ _ _ _ ↦ trivial }
    (fun b _ wpHead wpTail ↦
      { toFun := fun Q σ ↦ (b.1 σ → wpHead Q σ) ∧ wpTail Q σ
        monotone' := fun _ _ hQ σ ⟨h1, h2⟩ ↦
          ⟨fun hg ↦ wpHead.monotone hQ σ (h1 hg), wpTail.monotone hQ σ h2⟩ })
    (fun _ _ wpS ↦ wpS)

private theorem wpHom_cond_eq {State : Type u} (env : String → MethodSpec State)
    (branches : List ((State → Prop) × Stmt State)) (Q : State → Prop) (σ : State) :
    WpHom env (.cond branches) Q σ =
      ((∃ b ∈ branches, b.1 σ) ∧ branchesAllWp (WpHom env) branches Q σ) := by
  have hrec : ∀ bs : List ((State → Prop) × Stmt State),
      (@Stmt.rec_1 State
        (fun _ ↦ (State → Prop) →o (State → Prop))
        (fun _ ↦ (State → Prop) →o (State → Prop))
        (fun _ ↦ (State → Prop) →o (State → Prop))
        { toFun := fun _ _ ↦ False
          monotone' := fun _ _ _ _ h ↦ False.elim h }
        { toFun := fun Q σ ↦ Q σ
          monotone' := fun _ _ hQ σ h ↦ hQ σ h }
        (fun f ↦
          { toFun := fun Q σ ↦ Q (f σ)
            monotone' := fun _ _ hQ σ h ↦ hQ (f σ) h })
        (fun _ _ wp₁ wp₂ ↦ wp₁.comp wp₂)
        (fun branches wpBranches ↦
          { toFun := fun Q σ ↦ (∃ b ∈ branches, b.1 σ) ∧ wpBranches Q σ
            monotone' := fun _ _ hQ σ ⟨hex, hall⟩ ↦ ⟨hex, wpBranches.monotone hQ σ hall⟩ })
        (fun _ _ G _ wpBody ↦
          { toFun := fun Q σ ↦ LoopWp wpBody G Q σ
            monotone' := fun _ _ hQ _ h ↦ LoopWp.mono (fun _ _ hs ↦ hs) hQ h })
        (fun _ P' Q' ↦
          { toFun := fun Q σ ↦ P' σ ∧ ∀ σ', Q' σ σ' → Q σ'
            monotone' := fun _ _ hQ _ ⟨hp, hpost⟩ ↦ ⟨hp, fun σ' hq' ↦ hQ σ' (hpost σ' hq')⟩ })
        (fun m ↦
          { toFun := fun Q σ ↦ (env m).pre σ ∧ ∀ σ', (env m).post σ σ' → Q σ'
            monotone' := fun _ _ hQ _ ⟨hp, hpost⟩ ↦ ⟨hp, fun σ' hm ↦ hQ σ' (hpost σ' hm)⟩ })
        { toFun := fun _ _ ↦ True
          monotone' := fun _ _ _ _ _ ↦ trivial }
        (fun b _ wpHead wpTail ↦
          { toFun := fun Q σ ↦ (b.1 σ → wpHead Q σ) ∧ wpTail Q σ
            monotone' := fun _ _ hQ σ ⟨h1, h2⟩ ↦
              ⟨fun hg ↦ wpHead.monotone hQ σ (h1 hg), wpTail.monotone hQ σ h2⟩ })
        (fun _ _ wpS ↦ wpS) bs) Q σ = branchesAllWp (WpHom env) bs Q σ := by
    intro bs
    induction bs with
    | nil => rfl
    | cons b bs ih => exact congrArg ((b.1 σ → WpHom env b.2 Q σ) ∧ ·) ih
  exact congrArg ((∃ b ∈ branches, b.1 σ) ∧ ·) (hrec branches)

/-- Demonic total-correctness weakest precondition `Wp env S Q σ`: starting from state `σ`, every
execution of `S` terminates in a state satisfying `Q`. -/
def Wp {State : Type u} (env : String → MethodSpec State)
    (S : Stmt State) (Q : State → Prop) (σ : State) : Prop :=
  WpHom env S Q σ

@[simp, grind =]
theorem wp_hole {State : Type u} (env : String → MethodSpec State) (Q : State → Prop) (σ : State) :
    Wp env .hole Q σ ↔ False :=
  Iff.rfl

@[simp, grind =]
theorem wp_skip {State : Type u} (env : String → MethodSpec State) (Q : State → Prop) (σ : State) :
    Wp env .skip Q σ ↔ Q σ :=
  Iff.rfl

@[simp, grind =]
theorem wp_assign {State : Type u} (env : String → MethodSpec State) (f : State → State)
    (Q : State → Prop) (σ : State) : Wp env (.assign f) Q σ ↔ Q (f σ) :=
  Iff.rfl

@[simp, grind =]
theorem wp_seq {State : Type u} (env : String → MethodSpec State) (S₁ S₂ : Stmt State)
    (Q : State → Prop) (σ : State) : Wp env (.seq S₁ S₂) Q σ ↔ Wp env S₁ (Wp env S₂ Q) σ :=
  Iff.rfl

@[simp, grind =]
theorem wp_cond {State : Type u} (env : String → MethodSpec State)
    (branches : List ((State → Prop) × Stmt State)) (Q : State → Prop) (σ : State) :
    Wp env (.cond branches) Q σ ↔
      (∃ b ∈ branches, b.1 σ) ∧ ∀ b ∈ branches, b.1 σ → Wp env b.2 Q σ := by
  change WpHom env (.cond branches) Q σ ↔ _
  rw [wpHom_cond_eq, branchesAllWp_apply]
  rfl

@[simp, grind =]
theorem wp_loop {State : Type u} (env : String → MethodSpec State) (I : State → Prop)
    (V : State → Int) (G : State → Prop) (body : Stmt State) (Q : State → Prop) (σ : State) :
    Wp env (.loop I V G body) Q σ ↔ LoopWp (WpHom env body) G Q σ :=
  Iff.rfl

@[simp, grind =]
theorem wp_block {State : Type u} (env : String → MethodSpec State) (name : String)
    (P' : State → Prop) (Q' : State → State → Prop) (Q : State → Prop) (σ : State) :
    Wp env (.block name P' Q') Q σ ↔ P' σ ∧ ∀ σ', Q' σ σ' → Q σ' :=
  Iff.rfl

@[simp, grind =]
theorem wp_call {State : Type u} (env : String → MethodSpec State) (m : String)
    (Q : State → Prop) (σ : State) :
    Wp env (.call m) Q σ ↔ (env m).pre σ ∧ ∀ σ', (env m).post σ σ' → Q σ' :=
  Iff.rfl

/-- Weakest precondition `Wp env S` is monotone in the postcondition `Q`. -/
theorem Wp.mono {State : Type u} (env : String → MethodSpec State) (S : Stmt State)
    {Q₁ Q₂ : State → Prop} (hQ : ∀ σ, Q₁ σ → Q₂ σ) :
    ∀ σ, Wp env S Q₁ σ → Wp env S Q₂ σ :=
  (WpHom env S).monotone hQ

/-- Total-correctness Hoare triple `{P} S {Q}`: whenever precondition `P σ` holds, `S`
terminates and establishes postcondition `Q` upon termination. -/
def HoareValid {State : Type u} (env : String → MethodSpec State)
    (P : State → Prop) (S : Stmt State) (Q : State → Prop) : Prop :=
  ∀ σ, P σ → Wp env S Q σ

@[simp, grind =]
theorem hoareValid_iff {State : Type u} (env : String → MethodSpec State)
    (P : State → Prop) (S : Stmt State) (Q : State → Prop) :
    HoareValid env P S Q ↔ ∀ σ, P σ → Wp env S Q σ :=
  Iff.rfl

/-- Pointwise soundness of `Wp` relative to `BigStep`: whenever `Wp env S Q σ` holds for a
concrete statement `S`, there exists a terminating execution `BigStep env S σ σ'` with `Q σ'`,
and every terminating execution from `σ` satisfies `Q`. -/
theorem wp_sound_bigStep {State : Type u} (env : String → MethodSpec State) (S : Stmt State)
    (hconc : S.IsConcrete) :
    ∀ (Q : State → Prop) (σ : State), Wp env S Q σ →
      (∃ σ', BigStep env S σ σ' ∧ Q σ') ∧ (∀ σ', BigStep env S σ σ' → Q σ') := by
  induction S using Stmt.recOn' with
  | hole =>
      exact False.elim hconc
  | skip =>
      intro Q σ hq
      refine ⟨⟨σ, BigStep.skip σ, hq⟩, ?_⟩
      intro σ' hstep
      cases hstep
      exact hq
  | assign f =>
      intro Q σ hq
      refine ⟨⟨f σ, BigStep.assign f σ, hq⟩, ?_⟩
      intro σ' hstep
      cases hstep
      exact hq
  | seq S₁ S₂ ih₁ ih₂ =>
      intro Q σ hwp
      rcases (ih₁ hconc.1 (Wp env S₂ Q) σ hwp) with ⟨⟨σ₁, hstep₁, hwp₂⟩, hall₁⟩
      rcases (ih₂ hconc.2 Q σ₁ hwp₂) with ⟨⟨σ₂, hstep₂, hq₂⟩, _⟩
      refine ⟨⟨σ₂, BigStep.seq hstep₁ hstep₂, hq₂⟩, ?_⟩
      intro σ' hstep
      cases hstep with
      | seq hs₁ hs₂ =>
          exact (ih₂ hconc.2 Q _ (hall₁ _ hs₁)).2 σ' hs₂
  | cond branches ih =>
      intro Q σ hwp
      rw [wp_cond] at hwp
      rw [Stmt.isConcrete_cond] at hconc
      rcases hwp with ⟨⟨b, hb, hgb⟩, hall⟩
      rcases (ih b hb (hconc b hb) Q σ (hall b hb hgb)) with ⟨⟨σ', hstep, hq⟩, _⟩
      refine ⟨⟨σ', BigStep.cond hb hgb hstep, hq⟩, ?_⟩
      intro σ'' hstep'
      cases hstep' with
      | cond hb' hgb' hs' =>
          exact (ih _ hb' (hconc _ hb') Q σ (hall _ hb' hgb')).2 σ'' hs'
  | loop I V G body ih =>
      intro Q σ hloop
      rw [wp_loop] at hloop
      refine LoopWp.ind
        (Inv := fun s ↦
          (∃ σ', BigStep env (.loop I V G body) s σ' ∧ Q σ') ∧
          (∀ σ', BigStep env (.loop I V G body) s σ' → Q σ'))
        ?_ ?_ σ hloop
      · intro s hnG hq
        refine ⟨⟨s, BigStep.loopFalse hnG, hq⟩, ?_⟩
        intro σ' hstep
        cases hstep with
        | loopFalse _ => exact hq
        | loopTrue hG _ _ => exact False.elim (hnG hG)
      · intro s hG hbody
        rcases (ih hconc _ s hbody) with ⟨⟨σ₁, hs₁, ih₁⟩, hall₁⟩
        rcases ih₁ with ⟨⟨σ₂, hs₂, hq₂⟩, _⟩
        refine ⟨⟨σ₂, BigStep.loopTrue hG hs₁ hs₂, hq₂⟩, ?_⟩
        intro σ' hstep
        cases hstep with
        | loopFalse hnG => exact False.elim (hnG hG)
        | loopTrue _ hs₁' hs₂' =>
            exact (hall₁ _ hs₁').2 σ' hs₂'
  | block _ _ _ =>
      exact False.elim hconc
  | call m =>
      intro Q σ ⟨hpre, hpost⟩
      rcases (env m).sound σ hpre with ⟨⟨σ₁, hexec⟩, hmsound⟩
      refine ⟨⟨σ₁, BigStep.call hpre hexec, hpost σ₁ (hmsound σ₁ hexec)⟩, ?_⟩
      intro σ' hstep
      cases hstep with
      | call _ hexec' => exact hpost σ' (hmsound σ' hexec')

/-- Total-correctness Hoare triple validity implies dynamic-logic diamond validity on every
concrete statement `S`. -/
theorem hoareValid_imp_diamond {State : Type u} (env : String → MethodSpec State)
    {P : State → Prop} {S : Stmt State} {Q : State → Prop}
    (hconc : S.IsConcrete) (h : HoareValid env P S Q) : Diamond env P S Q :=
  fun σ hp ↦ (wp_sound_bigStep env S hconc Q σ (h σ hp)).1

mutual
  /-- Structural determinism for GCL statements: disjoint branch guards and deterministic
  substatements and procedure postconditions. -/
  def Stmt.IsStructDet {State : Type u} (env : String → MethodSpec State) : Stmt State → Prop
    | .hole => False
    | .skip => True
    | .assign _ => True
    | .seq S₁ S₂ => S₁.IsStructDet env ∧ S₂.IsStructDet env
    | .cond branches =>
        (∀ b₁ ∈ branches, ∀ b₂ ∈ branches, ∀ σ, b₁.1 σ → b₂.1 σ → b₁ = b₂) ∧
        Stmt.branchesStructDet env branches
    | .loop _ _ _ body => body.IsStructDet env
    | .block _ _ _ => False
    | .call m => ∀ σ σ₁ σ₂, (env m).post σ σ₁ → (env m).post σ σ₂ → σ₁ = σ₂

  /-- Auxiliary structural determinism predicate for guarded selection branches. -/
  def Stmt.branchesStructDet {State : Type u} (env : String → MethodSpec State) :
      List ((State → Prop) × Stmt State) → Prop
    | [] => True
    | (_, s) :: bs => s.IsStructDet env ∧ Stmt.branchesStructDet env bs
end

@[simp, grind =]
theorem Stmt.branchesStructDet_iff {State : Type u} (env : String → MethodSpec State)
    (branches : List ((State → Prop) × Stmt State)) :
    Stmt.branchesStructDet env branches ↔ ∀ b ∈ branches, b.2.IsStructDet env := by
  induction branches with
  | nil => simp [Stmt.branchesStructDet]
  | cons b bs ih =>
      rcases b with ⟨g, s⟩
      simp [Stmt.branchesStructDet, ih]

@[simp, grind =]
theorem Stmt.isStructDet_cond {State : Type u} (env : String → MethodSpec State)
    (branches : List ((State → Prop) × Stmt State)) :
    (Stmt.cond branches).IsStructDet env ↔
      (∀ b₁ ∈ branches, ∀ b₂ ∈ branches, ∀ σ, b₁.1 σ → b₂.1 σ → b₁ = b₂) ∧
      ∀ b ∈ branches, b.2.IsStructDet env :=
  and_congr_right fun _ ↦ Stmt.branchesStructDet_iff env branches

/-- For a concrete structurally deterministic statement `S`, a big-step execution
`BigStep env S σ σ₁` satisfying `Q σ₁` implies `Wp env S Q σ`. -/
theorem wp_of_bigStep_of_det {State : Type u} (env : String → MethodSpec State) :
    ∀ (S : Stmt State), S.IsConcrete → S.IsStructDet env →
      ∀ {Q : State → Prop} {σ σ₁ : State},
        BigStep env S σ σ₁ → Q σ₁ → Wp env S Q σ := by
  intro S
  induction S using Stmt.recOn' with
  | hole =>
      intro hconc
      exact False.elim hconc
  | skip =>
      intro _ _ Q σ σ₁ hstep hq
      cases hstep
      exact hq
  | assign f =>
      intro _ _ Q σ σ₁ hstep hq
      cases hstep
      exact hq
  | seq S₁ S₂ ih₁ ih₂ =>
      intro hconc hdet Q σ σ₂ hstep hq
      cases hstep with
      | seq hs₁ hs₂ =>
          exact ih₁ hconc.1 hdet.1 hs₁ (ih₂ hconc.2 hdet.2 hs₂ hq)
  | cond branches ih =>
      intro hconc hdet Q σ σ₁ hstep hq
      rw [Stmt.isConcrete_cond] at hconc
      rw [Stmt.isStructDet_cond] at hdet
      rw [wp_cond]
      cases hstep with
      | cond hb hgb hs =>
          refine ⟨⟨_, hb, hgb⟩, fun b' hb' hgb' ↦ ?_⟩
          have hbeq : b' = _ := hdet.1 b' hb' _ hb σ hgb' hgb
          subst hbeq
          exact ih _ hb (hconc _ hb) (hdet.2 _ hb) hs hq
  | loop I V G body ih =>
      intro hconc hdet Q σ σ₁ hstep hq
      rw [wp_loop]
      generalize hS : Stmt.loop I V G body = S' at hstep
      induction hstep generalizing Q with
      | skip => cases hS
      | assign => cases hS
      | seq => cases hS
      | cond => cases hS
      | call => cases hS
      | loopFalse hnG =>
          cases hS
          exact LoopWp.done hnG hq
      | loopTrue hG hs₁ hs₂ _ ihLoop =>
          cases hS
          exact LoopWp.step hG (ih hconc hdet hs₁ (ihLoop hq rfl))
  | block _ _ _ =>
      intro hconc
      exact False.elim hconc
  | call m =>
      intro _ hdet Q σ σ₁ hstep hq
      cases hstep with
      | call hpre hexec =>
          refine ⟨hpre, fun σ₂ hpost₂ ↦ ?_⟩
          have hpost₁ : (env m).post σ σ₁ := ((env m).sound σ hpre).2 σ₁ hexec
          exact (hdet σ σ₁ σ₂ hpost₁ hpost₂) ▸ hq

/-- For structurally deterministic concrete statements, diamond validity and Hoare validity
coincide. -/
theorem diamond_iff_hoareValid_of_det {State : Type u} (env : String → MethodSpec State)
    {P : State → Prop} {S : Stmt State} {Q : State → Prop}
    (hconc : S.IsConcrete) (hdet : S.IsStructDet env) :
    Diamond env P S Q ↔ HoareValid env P S Q := by
  constructor
  · intro hdiam σ hp
    rcases hdiam σ hp with ⟨σ₁, hstep₁, hq₁⟩
    exact wp_of_bigStep_of_det env S hconc hdet hstep₁ hq₁
  · exact hoareValid_imp_diamond env hconc

end HoareRefinement
