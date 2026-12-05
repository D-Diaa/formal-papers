module

public import PaperLib.Computability.LambdaCalculus.AbstractMachine
public import PaperLib.Computability.LambdaCalculus.SillyStrategy
public import PaperLib.Computability.LambdaCalculus.SillyStructuralReduction
import Mathlib.Order.Prod.Lex.Basic

/-!
# The Silly Milner Abstract Machine (Silly MAM)

This module formalizes the Silly Milner Abstract Machine (Silly MAM) for the weak Silly
Substitution Calculus (SSC), its read-back into explicit-substitution terms, its qualitative
and contextual invariants, and its key machine properties including refined principal
projection into the call-by-silly strategy.

## Main Definitions & Results

1. **Machine specification & read-back**: `SillyMAMState`, `SillyMAMLabel`, `envVars`,
   `pansVars`, `decodeStack`, `decodeEnv`, `decodePansTerm`, `decodePansWeakCtx`,
   `decodeState`, `SillyMAMState.allBinders`, `SillyMAMState.allVars`,
   `SillyMAMState.termsOfState`, `SillyMAMStep`, `SillyMAMInit`, and
   `sillyMAM : AbstractMachine (Term V) (SillyMAMState V) SillyMAMLabel`.
2. **Qualitative invariants**: `SillyMAMInvariant`, `sillyMAM_invariant_of_reachable`,
   `sillyMAM_closure_invariant`, and `sillyMAM_wellBound_invariant`.
3. **Contextual read-back invariant**: `isAnswer_decodePansTerm`, `decodePansAuxCtx`,
   `isAuxWeakCtx_decodePans`, `isAuxWeakCtx_decodeEnv_decodePans`,
   `isSillyWeakCtx_decodePans_decodeStack`, and
   `isSillyWeakCtx_decodeEnv_decodePans_decodeStack`.
4. **Key machine properties & refined projection**: `sillyMAM_refined_projection_m`,
   `sillyMAM_refined_projection_e`, `sillyMAM_projection_m`, `sillyMAM_projection_e`,
   `sillyMAM_search_transparency`, `sillyMAM_search_terminating`, and `sillyMAM_halt`.

## Axioms

All results in this module rely solely on standard Lean axioms.
-/

public section

namespace LinearSubstitutionCalculus

universe u

section MachineDefinition

variable {V : Type u}

/-- State of the Silly Milner Abstract Machine: partial answers `pans` (most recent entry at
the head), active code `code`, argument stack `stack`, and environment `env`. -/
@[ext]
structure SillyMAMState (V : Type u) : Type u where
  /-- Partial answer entries `(v, x)`, with the most recently pushed entry at the head. -/
  pans : List (PreTerm V × V)
  /-- Active pre-term under evaluation. -/
  code : PreTerm V
  /-- Argument stack (topmost argument at the head). -/
  stack : List (PreTerm V)
  /-- Explicit substitution environment (newest binding at the head). -/
  env : List (V × PreTerm V)

/-- Transition labels of the Silly MAM: two search transitions (`sea1`, `sea2`) and two
principal transitions (`m`, `e`). -/
inductive SillyMAMLabel : Type
  | sea1
  | sea2
  | m
  | e
  deriving DecidableEq

/-- Principal-step classifier for Silly MAM transition labels. -/
def SillyMAMLabel.isPrincipal : SillyMAMLabel → Bool
  | .sea1 => false
  | .sea2 => false
  | .m => true
  | .e => true

theorem SillyMAMLabel.isPrincipal_def (l : SillyMAMLabel) :
    l.isPrincipal = match l with
      | .sea1 => false | .sea2 => false | .m => true | .e => true := by
  cases l <;> rfl

@[simp] theorem SillyMAMLabel.isPrincipal_sea1 : SillyMAMLabel.sea1.isPrincipal = false := by rfl

@[simp] theorem SillyMAMLabel.isPrincipal_sea2 : SillyMAMLabel.sea2.isPrincipal = false := by rfl

@[simp] theorem SillyMAMLabel.isPrincipal_m : SillyMAMLabel.m.isPrincipal = true := by rfl

@[simp] theorem SillyMAMLabel.isPrincipal_e : SillyMAMLabel.e.isPrincipal = true := by rfl

/-- Ordered list of all binder occurrences across partial answers, code, stack, and environment. -/
def SillyMAMState.allBinders (s : SillyMAMState V) : List V :=
  (s.pans.flatMap fun p => p.1.boundVarList ++ [p.2]) ++
    s.code.boundVarList ++
    (s.stack.flatMap PreTerm.boundVarList) ++
    (s.env.flatMap fun e => e.1 :: e.2.boundVarList)

theorem SillyMAMState.allBinders_def (s : SillyMAMState V) :
    s.allBinders =
      (s.pans.flatMap fun p => p.1.boundVarList ++ [p.2]) ++
        s.code.boundVarList ++
        (s.stack.flatMap PreTerm.boundVarList) ++
        (s.env.flatMap fun e => e.1 :: e.2.boundVarList) := by rfl

/-- The active code, stack entries, and environment entries of a Silly MAM state. -/
def SillyMAMState.termsOfState (s : SillyMAMState V) : List (PreTerm V) :=
  s.code :: s.stack ++ s.env.map Prod.snd

theorem SillyMAMState.termsOfState_def (s : SillyMAMState V) :
    s.termsOfState = s.code :: s.stack ++ s.env.map Prod.snd := by rfl

@[simp] theorem SillyMAMState.mem_termsOfState_iff (s : SillyMAMState V) (e : PreTerm V) :
    e ∈ s.termsOfState ↔ e = s.code ∨ e ∈ s.stack ∨ ∃ x, (x, e) ∈ s.env := by
  simp only [termsOfState_def, List.cons_append, List.mem_cons, List.mem_append, List.mem_map,
    Prod.exists]
  constructor
  · rintro (h | h | ⟨x, _, hmem, rfl⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨x, hmem⟩)
  · rintro (h | h | ⟨x, hmem⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨x, e, hmem, rfl⟩)

variable [DecidableEq V]

/-- Environment keys as a finite set of variables. -/
def envVars : List (V × PreTerm V) → Finset V
  | [] => ∅
  | (x, _) :: E => insert x (envVars E)

theorem envVars_def (E : List (V × PreTerm V)) :
    envVars E = match E with | [] => ∅ | (x, _) :: E' => insert x (envVars E') := by
  cases E <;> rfl

@[simp] theorem envVars_nil : envVars ([] : List (V × PreTerm V)) = ∅ := by rfl

@[simp] theorem envVars_cons (x : V) (u : PreTerm V) (E : List (V × PreTerm V)) :
    envVars ((x, u) :: E) = insert x (envVars E) := by rfl

@[simp] theorem envVars_append (E₁ E₂ : List (V × PreTerm V)) :
    envVars (E₁ ++ E₂) = envVars E₁ ∪ envVars E₂ := by
  induction E₁ with
  | nil => simp
  | cons p E₁ ih => rcases p with ⟨x, u⟩; simp [ih, Finset.insert_union]

theorem mem_envVars_iff {E : List (V × PreTerm V)} {x : V} :
    x ∈ envVars E ↔ ∃ u : PreTerm V, (x, u) ∈ E := by
  induction E with
  | nil => simp
  | cons p E ih =>
    rcases p with ⟨y, u⟩
    simp only [envVars_cons, Finset.mem_insert, List.mem_cons, Prod.mk.injEq, ih]
    constructor
    · rintro (rfl | ⟨w, hw⟩)
      · exact ⟨u, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨w, Or.inr hw⟩
    · rintro ⟨w, ⟨rfl, rfl⟩ | hw⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨w, hw⟩

/-- Partial-answer bound variables as a finite set. -/
def pansVars : List (PreTerm V × V) → Finset V
  | [] => ∅
  | (_, x) :: ps => insert x (pansVars ps)

theorem pansVars_def (ps : List (PreTerm V × V)) :
    pansVars ps = match ps with | [] => ∅ | (_, x) :: ps' => insert x (pansVars ps') := by
  cases ps <;> rfl

@[simp] theorem pansVars_nil : pansVars ([] : List (PreTerm V × V)) = ∅ := by rfl

@[simp] theorem pansVars_cons (v : PreTerm V) (x : V) (ps : List (PreTerm V × V)) :
    pansVars ((v, x) :: ps) = insert x (pansVars ps) := by rfl

@[simp] theorem pansVars_append (ps₁ ps₂ : List (PreTerm V × V)) :
    pansVars (ps₁ ++ ps₂) = pansVars ps₁ ∪ pansVars ps₂ := by
  induction ps₁ with
  | nil => simp
  | cons p ps₁ ih => rcases p with ⟨v, x⟩; simp [ih, Finset.insert_union]

theorem mem_pansVars_iff {ps : List (PreTerm V × V)} {x : V} :
    x ∈ pansVars ps ↔ ∃ v : PreTerm V, (v, x) ∈ ps := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    rcases p with ⟨v, y⟩
    simp only [pansVars_cons, Finset.mem_insert, List.mem_cons, Prod.mk.injEq, ih]
    constructor
    · rintro (rfl | ⟨w, hw⟩)
      · exact ⟨v, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨w, Or.inr hw⟩
    · rintro ⟨w, ⟨rfl, rfl⟩ | hw⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨w, hw⟩

/-- Read-back of an argument stack as a call-by-name applicative context. -/
def decodeStack : List (PreTerm V) → NameCtx V
  | [] => .hole
  | u :: π => (decodeStack π).comp (.appL .hole (Term.mk u))

theorem decodeStack_def (π : List (PreTerm V)) :
    decodeStack π = match π with
      | [] => .hole | u :: π' => (decodeStack π').comp (.appL .hole (Term.mk u)) := by
  cases π <;> rfl

@[simp] theorem decodeStack_nil : decodeStack ([] : List (PreTerm V)) = .hole := by rfl

@[simp] theorem decodeStack_cons (u : PreTerm V) (π : List (PreTerm V)) :
    decodeStack (u :: π) = (decodeStack π).comp (.appL .hole (Term.mk u)) := by rfl

theorem plug_decodeStack_cons (u : PreTerm V) (π : List (PreTerm V)) (t : Term V) :
    (decodeStack (u :: π)).plug t = (decodeStack π).plug (.app t (Term.mk u)) := by
  simp [NameCtx.plug_comp]

@[simp] theorem capturedVars_decodeStack (π : List (PreTerm V)) :
    (decodeStack π).capturedVars = ∅ := by
  induction π with
  | nil => simp
  | cons u π ih => simp [NameCtx.capturedVars_comp, ih]

theorem plug_decodeStack_eq_foldl (π : List (PreTerm V)) (t : Term V) :
    (decodeStack π).plug t = (π.map Term.mk).foldl Term.app t := by
  induction π generalizing t with
  | nil => simp
  | cons u π ih => simp [ih]

/-- Read-back of an environment as a substitution context. -/
def decodeEnv : List (V × PreTerm V) → SubCtx V
  | [] => .hole
  | (x, u) :: E => (decodeEnv E).comp (.esub .hole x (Term.mk u))

theorem decodeEnv_def (E : List (V × PreTerm V)) :
    decodeEnv E = match E with
      | [] => .hole | (x, u) :: E' => (decodeEnv E').comp (.esub .hole x (Term.mk u)) := by
  cases E <;> rfl

@[simp] theorem decodeEnv_nil : decodeEnv ([] : List (V × PreTerm V)) = .hole := by rfl

@[simp] theorem decodeEnv_cons (x : V) (u : PreTerm V) (E : List (V × PreTerm V)) :
    decodeEnv ((x, u) :: E) = (decodeEnv E).comp (.esub .hole x (Term.mk u)) := by rfl

theorem plug_decodeEnv_cons (x : V) (u : PreTerm V) (E : List (V × PreTerm V))
    (t : Term V) :
    (decodeEnv ((x, u) :: E)).plug t = (decodeEnv E).plug (.esub t x (Term.mk u)) := by
  simp [SubCtx.plug_comp]

theorem decodeEnv_append (E₁ E₂ : List (V × PreTerm V)) :
    decodeEnv (E₁ ++ E₂) = (decodeEnv E₂).comp (decodeEnv E₁) := by
  induction E₁ with
  | nil => simp
  | cons p E₁ ih => rcases p with ⟨x, u⟩; simp [ih, SubCtx.comp_assoc]

@[simp] theorem plug_decodeEnv_append (E₁ E₂ : List (V × PreTerm V)) (t : Term V) :
    (decodeEnv (E₁ ++ E₂)).plug t = (decodeEnv E₂).plug ((decodeEnv E₁).plug t) := by
  rw [decodeEnv_append, SubCtx.plug_comp]

@[simp] theorem capturedVars_decodeEnv (E : List (V × PreTerm V)) :
    (decodeEnv E).capturedVars = envVars E := by
  induction E with
  | nil => simp
  | cons p E ih => rcases p with ⟨x, u⟩; simp [SubCtx.capturedVars_comp, ih]

/-- Read-back of partial answers applied to a term. -/
def decodePansTerm : List (PreTerm V × V) → Term V → Term V
  | [], t => t
  | (v, x) :: ps, t => .esub (decodePansTerm ps (Term.mk v)) x t

theorem decodePansTerm_def (ps : List (PreTerm V × V)) (t : Term V) :
    decodePansTerm ps t = match ps with
      | [] => t | (v, x) :: ps' => .esub (decodePansTerm ps' (Term.mk v)) x t := by
  cases ps <;> rfl

@[simp] theorem decodePansTerm_nil (t : Term V) :
    decodePansTerm ([] : List (PreTerm V × V)) t = t := by rfl

@[simp] theorem decodePansTerm_cons (v : PreTerm V) (x : V) (ps : List (PreTerm V × V))
    (t : Term V) :
    decodePansTerm ((v, x) :: ps) t = .esub (decodePansTerm ps (Term.mk v)) x t := by rfl

/-- Read-back of partial answers as a weak context. -/
def decodePansWeakCtx : List (PreTerm V × V) → WeakCtx V
  | [] => .hole
  | (v, x) :: ps => .esubR (decodePansTerm ps (Term.mk v)) x .hole

theorem decodePansWeakCtx_def (ps : List (PreTerm V × V)) :
    decodePansWeakCtx ps = match ps with
      | [] => .hole | (v, x) :: ps' => .esubR (decodePansTerm ps' (Term.mk v)) x .hole := by
  cases ps <;> rfl

@[simp] theorem decodePansWeakCtx_nil :
    decodePansWeakCtx ([] : List (PreTerm V × V)) = .hole := by rfl

@[simp] theorem decodePansWeakCtx_cons (v : PreTerm V) (x : V) (ps : List (PreTerm V × V)) :
    decodePansWeakCtx ((v, x) :: ps) = .esubR (decodePansTerm ps (Term.mk v)) x .hole := by rfl

@[simp] theorem plug_decodePansWeakCtx (ps : List (PreTerm V × V)) (t : Term V) :
    (decodePansWeakCtx ps).plug t = decodePansTerm ps t := by
  cases ps with
  | nil => simp
  | cons p ps => rcases p with ⟨v, x⟩; simp

@[simp] theorem capturedVars_decodePansWeakCtx (ps : List (PreTerm V × V)) :
    (decodePansWeakCtx ps).capturedVars = ∅ := by
  cases ps with
  | nil => simp
  | cons p ps => rcases p with ⟨v, x⟩; simp

/-- Read-back of a Silly MAM state to an LSC term. -/
def decodeState (s : SillyMAMState V) : Term V :=
  (decodeEnv s.env).plug (decodePansTerm s.pans ((decodeStack s.stack).plug (Term.mk s.code)))

theorem decodeState_def (s : SillyMAMState V) :
    decodeState s =
      (decodeEnv s.env).plug
        (decodePansTerm s.pans ((decodeStack s.stack).plug (Term.mk s.code))) := by rfl

@[simp] theorem decodeState_mk (P : List (PreTerm V × V)) (c : PreTerm V)
    (π : List (PreTerm V)) (E : List (V × PreTerm V)) :
    decodeState ⟨P, c, π, E⟩ =
      (decodeEnv E).plug (decodePansTerm P ((decodeStack π).plug (Term.mk c))) := by rfl

/-- Finite set of all free and bound variables occurring anywhere in a Silly MAM state. -/
def SillyMAMState.allVars (s : SillyMAMState V) : Finset V :=
  (s.pans.foldr (fun p acc => p.1.allVars ∪ insert p.2 acc) ∅) ∪
    s.code.allVars ∪
    (s.stack.foldr (fun u acc => u.allVars ∪ acc) ∅) ∪
    (s.env.foldr (fun e acc => insert e.1 (e.2.allVars ∪ acc)) ∅)

theorem SillyMAMState.allVars_def (s : SillyMAMState V) :
    s.allVars =
      (s.pans.foldr (fun p acc => p.1.allVars ∪ insert p.2 acc) ∅) ∪
        s.code.allVars ∪
        (s.stack.foldr (fun u acc => u.allVars ∪ acc) ∅) ∪
        (s.env.foldr (fun e acc => insert e.1 (e.2.allVars ∪ acc)) ∅) := by rfl

/-- Labeled single-step transition relation of the Silly MAM. -/
inductive SillyMAMStep : SillyMAMLabel → SillyMAMState V → SillyMAMState V → Prop
  | sea1 (P : List (PreTerm V × V)) (t u : PreTerm V) (π : List (PreTerm V))
      (E : List (V × PreTerm V)) :
      SillyMAMStep .sea1 ⟨P, .app t u, π, E⟩ ⟨P, t, u :: π, E⟩
  | m (P : List (PreTerm V × V)) (x : V) (t u : PreTerm V) (π : List (PreTerm V))
      (E : List (V × PreTerm V)) :
      SillyMAMStep .m ⟨P, .lam x t, u :: π, E⟩ ⟨P, t, π, (x, u) :: E⟩
  | e (P : List (PreTerm V × V)) (x : V) (u u' : PreTerm V) (π : List (PreTerm V))
      (E₁ E₂ : List (V × PreTerm V))
      (halpha : AlphaEq u u') (hwb : u'.WellBound)
      (hfresh : Disjoint u'.bv (SillyMAMState.allVars ⟨P, .var x, π, E₁ ++ (x, u) :: E₂⟩)) :
      SillyMAMStep .e ⟨P, .var x, π, E₁ ++ (x, u) :: E₂⟩ ⟨P, u', π, E₁ ++ (x, u) :: E₂⟩
  | sea2 (P : List (PreTerm V × V)) (v : PreTerm V) (hv : v.IsValue) (x : V) (u : PreTerm V)
      (E : List (V × PreTerm V)) :
      SillyMAMStep .sea2 ⟨P, v, [], (x, u) :: E⟩ ⟨(v, x) :: P, u, [], E⟩

/-- Initialization relation associating closed pure λ-terms to well-bound initial states. -/
def SillyMAMInit (t : Term V) (s : SillyMAMState V) : Prop :=
  ∃ e : PreTerm V, e.isLambdaTerm ∧ e.IsClosed ∧ e.WellBound ∧ Term.mk e = t ∧
    s = ⟨[], e, [], []⟩

theorem sillyMAMInit_def (t : Term V) (s : SillyMAMState V) :
    SillyMAMInit t s =
      ∃ e : PreTerm V, e.isLambdaTerm ∧ e.IsClosed ∧ e.WellBound ∧ Term.mk e = t ∧
        s = ⟨[], e, [], []⟩ := by rfl

@[simp] theorem sillyMAMInit_iff {t : Term V} {s : SillyMAMState V} :
    SillyMAMInit t s ↔
      ∃ e : PreTerm V, e.isLambdaTerm ∧ e.IsClosed ∧ e.WellBound ∧ Term.mk e = t ∧
        s = ⟨[], e, [], []⟩ := by rfl

/-- The Silly Milner Abstract Machine packaged as an `AbstractMachine`. -/
def sillyMAM : AbstractMachine (Term V) (SillyMAMState V) SillyMAMLabel where
  step := SillyMAMStep
  isPrincipal := SillyMAMLabel.isPrincipal
  init := SillyMAMInit
  readback := decodeState
  init_readback := by
    rintro t s ⟨e, _, _, _, rfl, rfl⟩
    simp

@[simp] theorem sillyMAM_step (l : SillyMAMLabel) (s₁ s₂ : SillyMAMState V) :
    (sillyMAM (V := V)).step l s₁ s₂ ↔ SillyMAMStep l s₁ s₂ := by rfl

@[simp] theorem sillyMAM_init (t : Term V) (s : SillyMAMState V) :
    (sillyMAM (V := V)).init t s ↔ SillyMAMInit t s := by rfl

@[simp] theorem sillyMAM_readback (s : SillyMAMState V) :
    (sillyMAM (V := V)).readback s = decodeState s := by rfl

end MachineDefinition

@[simp] theorem sillyMAM_isPrincipal (V : Type u) [DecidableEq V] (l : SillyMAMLabel) :
    (sillyMAM (V := V)).isPrincipal l = l.isPrincipal := by rfl

/-! ## Qualitative Invariants -/

section QualitativeInvariants

variable {V : Type u} [DecidableEq V]

private theorem mem_foldr_pans_allVars {ps : List (PreTerm V × V)} {p : PreTerm V × V}
    (hp : p ∈ ps) :
    p.1.allVars ⊆ ps.foldr (fun q acc => q.1.allVars ∪ insert q.2 acc) ∅ ∧
      p.2 ∈ ps.foldr (fun q acc => q.1.allVars ∪ insert q.2 acc) ∅ := by
  induction ps with
  | nil => simp at hp
  | cons q ps ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact ⟨Finset.subset_union_left,
        Finset.mem_union_right _ (Finset.mem_insert_self _ _)⟩
    · rcases ih hp' with ⟨h1, h2⟩
      exact ⟨h1.trans (Finset.subset_insert _ _ |>.trans Finset.subset_union_right),
        Finset.mem_union_right _ (Finset.mem_insert_of_mem h2)⟩

private theorem mem_foldr_stack_allVars {π : List (PreTerm V)} {u : PreTerm V} (hu : u ∈ π) :
    u.allVars ⊆ π.foldr (fun w acc => w.allVars ∪ acc) ∅ := by
  induction π with
  | nil => simp at hu
  | cons w π ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp hu with rfl | hu'
    · exact Finset.subset_union_left
    · exact (ih hu').trans Finset.subset_union_right

private theorem mem_foldr_env_allVars {E : List (V × PreTerm V)} {e : V × PreTerm V}
    (he : e ∈ E) :
    e.1 ∈ E.foldr (fun q acc => insert q.1 (q.2.allVars ∪ acc)) ∅ ∧
      e.2.allVars ⊆ E.foldr (fun q acc => insert q.1 (q.2.allVars ∪ acc)) ∅ := by
  induction E with
  | nil => simp at he
  | cons q E ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp he with rfl | he'
    · exact ⟨Finset.mem_insert_self _ _,
        Finset.subset_union_left.trans (Finset.subset_insert _ _)⟩
    · rcases ih he' with ⟨h1, h2⟩
      exact ⟨Finset.mem_insert_of_mem (Finset.mem_union_right _ h1),
        h2.trans (Finset.subset_union_right.trans (Finset.subset_insert _ _))⟩

/-- Every variable appearing in `s.allBinders` also belongs to `s.allVars`. -/
theorem SillyMAMState.mem_allVars_of_mem_allBinders {s : SillyMAMState V} {x : V}
    (hx : x ∈ s.allBinders) : x ∈ s.allVars := by
  rw [allBinders_def] at hx
  rw [allVars_def]
  simp only [List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with (((⟨p, hp, hxp | hx2⟩ | hxc) | ⟨u, hu, hxu⟩) | ⟨e, he, hx1 | hxe⟩)
  · have hsub := (mem_foldr_pans_allVars hp).1
    have hmem : x ∈ p.1.allVars :=
      (PreTerm.mem_allVars_iff p.1 x).mpr
        (Or.inr ((PreTerm.mem_bv_iff_mem_boundVarList p.1 x).mpr hxp))
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (hsub hmem)))
  · rw [hx2]
    exact Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_union_left _ (mem_foldr_pans_allVars hp).2))
  · have hmem : x ∈ s.code.allVars :=
      (PreTerm.mem_allVars_iff s.code x).mpr
        (Or.inr ((PreTerm.mem_bv_iff_mem_boundVarList s.code x).mpr hxc))
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hmem))
  · have hsub := mem_foldr_stack_allVars hu
    have hmem : x ∈ u.allVars :=
      (PreTerm.mem_allVars_iff u x).mpr
        (Or.inr ((PreTerm.mem_bv_iff_mem_boundVarList u x).mpr hxu))
    exact Finset.mem_union_left _ (Finset.mem_union_right _ (hsub hmem))
  · rw [hx1]
    exact Finset.mem_union_right _ (mem_foldr_env_allVars he).1
  · have hsub := (mem_foldr_env_allVars he).2
    have hmem : x ∈ e.2.allVars :=
      (PreTerm.mem_allVars_iff e.2 x).mpr
        (Or.inr ((PreTerm.mem_bv_iff_mem_boundVarList e.2 x).mpr hxe))
    exact Finset.mem_union_right _ (hsub hmem)

/-- Inductive invariant holding on all reachable states of the Silly MAM: all pre-terms are pure
λ-terms, all partial-answer terms are values, all binders are pairwise distinct, and every free
variable is bound by an entry strictly to its right. -/
structure SillyMAMInvariant (s : SillyMAMState V) : Prop where
  code_isLambdaTerm : s.code.isLambdaTerm
  stack_isLambdaTerm : ∀ u ∈ s.stack, u.isLambdaTerm
  env_isLambdaTerm : ∀ e ∈ s.env, e.2.isLambdaTerm
  pans_isLambdaTerm : ∀ p ∈ s.pans, p.1.isLambdaTerm
  pans_isValue : ∀ p ∈ s.pans, p.1.IsValue
  nodup_allBinders : s.allBinders.Nodup
  code_fv : s.code.fv ⊆ envVars s.env
  stack_fv : ∀ u ∈ s.stack, u.fv ⊆ envVars s.env
  env_fv : ∀ E₁ x u E₂, s.env = E₁ ++ (x, u) :: E₂ → u.fv ⊆ envVars E₂
  pans_fv : ∀ P₁ v x P₂, s.pans = P₁ ++ (v, x) :: P₂ →
    v.fv ⊆ insert x (pansVars P₁ ∪ envVars s.env)

/-- Every initial state satisfies `SillyMAMInvariant`. -/
theorem sillyMAMInvariant_of_init {t : Term V} {s : SillyMAMState V}
    (hinit : (sillyMAM (V := V)).init t s) : SillyMAMInvariant s := by
  rcases (sillyMAM_init t s).mp hinit with ⟨e, hlam, hcl, hwb, _, rfl⟩
  refine ⟨hlam, by simp, by simp, by simp, by simp, ?_, ?_, by simp, ?_, ?_⟩
  · simpa [SillyMAMState.allBinders_def, PreTerm.wellBound_iff] using hwb
  · simp [(PreTerm.isClosed_iff e).mp hcl]
  · intro E₁ x u E₂ h; cases E₁ <;> simp at h
  · intro P₁ v x P₂ h; cases P₁ <;> simp at h

omit [DecidableEq V] in
private theorem allBinders_perm_m {P : List (PreTerm V × V)} {x : V} {t u : PreTerm V}
    {π : List (PreTerm V)} {E : List (V × PreTerm V)} :
    (⟨P, t, π, (x, u) :: E⟩ : SillyMAMState V).allBinders.Perm
      (⟨P, .lam x t, u :: π, E⟩ : SillyMAMState V).allBinders := by
  simp only [SillyMAMState.allBinders_def, PreTerm.boundVarList_lam, List.flatMap_cons]
  set pB := P.flatMap fun p => p.1.boundVarList ++ [p.2]
  set sB := π.flatMap PreTerm.boundVarList
  set eB := E.flatMap fun e => e.1 :: e.2.boundVarList
  have h1 : (sB ++ (x :: u.boundVarList)).Perm (x :: (u.boundVarList ++ sB)) :=
    List.perm_append_comm
  have h2 : (t.boundVarList ++ (sB ++ (x :: u.boundVarList))).Perm
      (x :: (t.boundVarList ++ (u.boundVarList ++ sB))) :=
    ((List.Perm.refl t.boundVarList).append h1).trans List.perm_middle
  have h3 : (pB ++ (t.boundVarList ++ (sB ++ (x :: u.boundVarList)))).Perm
      (pB ++ (x :: (t.boundVarList ++ (u.boundVarList ++ sB)))) :=
    (List.Perm.refl pB).append h2
  have h4 := h3.append_right eB
  simpa [List.append_assoc] using h4

omit [DecidableEq V] in
private theorem allBinders_perm_sea2 {P : List (PreTerm V × V)} {v : PreTerm V} {x : V}
    {u : PreTerm V} {E : List (V × PreTerm V)} :
    (⟨(v, x) :: P, u, [], E⟩ : SillyMAMState V).allBinders.Perm
      (⟨P, v, [], (x, u) :: E⟩ : SillyMAMState V).allBinders := by
  simp only [SillyMAMState.allBinders_def, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  set pB := P.flatMap fun p => p.1.boundVarList ++ [p.2]
  set eB := E.flatMap fun e => e.1 :: e.2.boundVarList
  have h1 : ((v.boundVarList ++ [x]) ++ pB).Perm (pB ++ (v.boundVarList ++ [x])) :=
    List.perm_append_comm
  have h2 := (h1.append_right u.boundVarList).append_right eB
  simpa [List.append_assoc] using h2

omit [DecidableEq V] in
private theorem allBinders_perm_e {P : List (PreTerm V × V)} {x : V} {u' : PreTerm V}
    {π : List (PreTerm V)} {E : List (V × PreTerm V)} :
    (⟨P, u', π, E⟩ : SillyMAMState V).allBinders.Perm
      (u'.boundVarList ++ (⟨P, .var x, π, E⟩ : SillyMAMState V).allBinders) := by
  simp only [SillyMAMState.allBinders_def, PreTerm.boundVarList_var, List.append_nil]
  set pB := P.flatMap fun p => p.1.boundVarList ++ [p.2]
  set sB := π.flatMap PreTerm.boundVarList
  set eB := E.flatMap fun e => e.1 :: e.2.boundVarList
  have h1 : (pB ++ u'.boundVarList).Perm (u'.boundVarList ++ pB) := List.perm_append_comm
  have h2 := (h1.append_right sB).append_right eB
  simpa [List.append_assoc] using h2

/-- `SillyMAMInvariant` is preserved by every Silly MAM transition. -/
theorem sillyMAMInvariant_of_step [Infinite V] {l : SillyMAMLabel} {s₁ s₂ : SillyMAMState V}
    (hinv : SillyMAMInvariant s₁) (hstep : (sillyMAM (V := V)).step l s₁ s₂) :
    SillyMAMInvariant s₂ := by
  cases hstep with
  | sea1 P t u π E =>
    have hlam := (PreTerm.isLambdaTerm_app t u).mp hinv.code_isLambdaTerm
    have hfv : t.fv ∪ u.fv ⊆ envVars E := by simpa [PreTerm.fv_app] using hinv.code_fv
    refine ⟨hlam.1, ?_, hinv.env_isLambdaTerm, hinv.pans_isLambdaTerm, hinv.pans_isValue,
      ?_, Finset.union_subset_left hfv, ?_, hinv.env_fv, hinv.pans_fv⟩
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hw'
      · exact hlam.2
      · exact hinv.stack_isLambdaTerm w hw'
    · have hbn := hinv.nodup_allBinders
      simpa [SillyMAMState.allBinders_def, PreTerm.boundVarList_app, List.append_assoc] using hbn
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hw'
      · exact Finset.union_subset_right hfv
      · exact hinv.stack_fv w hw'
  | m P x t u π E =>
    have hlamt : t.isLambdaTerm := (PreTerm.isLambdaTerm_lam x t).mp hinv.code_isLambdaTerm
    have hlamu : u.isLambdaTerm := hinv.stack_isLambdaTerm u (List.mem_cons_self ..)
    have hfvu : u.fv ⊆ envVars E := hinv.stack_fv u (List.mem_cons_self ..)
    have hfvt : t.fv ⊆ insert x (envVars E) := by
      intro z hz
      by_cases hzx : z = x
      · exact hzx ▸ Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (hinv.code_fv (by simp [PreTerm.fv_lam, hz, hzx]))
    refine ⟨hlamt, fun w hw => hinv.stack_isLambdaTerm w (List.mem_cons_of_mem _ hw), ?_,
      hinv.pans_isLambdaTerm, hinv.pans_isValue,
      allBinders_perm_m.nodup_iff.mpr hinv.nodup_allBinders, hfvt, ?_, ?_, ?_⟩
    · intro e he
      rcases List.mem_cons.mp he with rfl | he'
      · exact hlamu
      · exact hinv.env_isLambdaTerm e he'
    · intro w hw
      exact (hinv.stack_fv w (List.mem_cons_of_mem _ hw)).trans (Finset.subset_insert _ _)
    · intro E₁ y w E₂ heq
      cases E₁ with
      | nil =>
        simp only [List.nil_append, List.cons.injEq, Prod.mk.injEq] at heq
        rcases heq with ⟨⟨rfl, rfl⟩, rfl⟩
        exact hfvu
      | cons q E₁' =>
        simp only [List.cons_append, List.cons.injEq] at heq
        exact hinv.env_fv E₁' y w E₂ heq.2
    · intro P₁ v y P₂ hP
      refine (hinv.pans_fv P₁ v y P₂ hP).trans ?_
      intro z hz
      simp only [envVars_cons, Finset.mem_insert, Finset.mem_union] at hz ⊢
      tauto
  | e P x u u' π E₁ E₂ halpha hwb hfresh =>
    have hu_mem : (x, u) ∈ E₁ ++ (x, u) :: E₂ := List.mem_append_right _ (List.mem_cons_self ..)
    have hlamu : u.isLambdaTerm := hinv.env_isLambdaTerm (x, u) hu_mem
    have hlamu' : u'.isLambdaTerm := halpha.isLambdaTerm_iff.mp hlamu
    have hfvu' : u'.fv ⊆ envVars (E₁ ++ (x, u) :: E₂) := by
      rw [← halpha.fv_eq]
      exact (hinv.env_fv E₁ x u E₂ rfl).trans (by
        intro z hz; simp [Finset.mem_union, Finset.mem_insert, hz])
    refine ⟨hlamu', hinv.stack_isLambdaTerm, hinv.env_isLambdaTerm, hinv.pans_isLambdaTerm,
      hinv.pans_isValue, ?_, hfvu', hinv.stack_fv, hinv.env_fv, hinv.pans_fv⟩
    have hnodup_s := hinv.nodup_allBinders
    have hnodup_u' : u'.boundVarList.Nodup := (PreTerm.wellBound_iff u').mp hwb
    have hdisj_list : ∀ z ∈ u'.boundVarList,
        z ∉ (⟨P, .var x, π, E₁ ++ (x, u) :: E₂⟩ : SillyMAMState V).allBinders := by
      intro z hz hzs
      have hzbv : z ∈ u'.bv := (PreTerm.mem_bv_iff_mem_boundVarList u' z).mpr hz
      have hzv : z ∈ (⟨P, .var x, π, E₁ ++ (x, u) :: E₂⟩ : SillyMAMState V).allVars :=
        SillyMAMState.mem_allVars_of_mem_allBinders hzs
      exact Finset.disjoint_left.mp hfresh hzbv hzv
    rw [allBinders_perm_e.nodup_iff, List.nodup_append]
    exact ⟨hnodup_u', hnodup_s, fun z hz _ hzs hEq => hdisj_list z hz (hEq ▸ hzs)⟩
  | sea2 P v hv x u E =>
    have hlamu : u.isLambdaTerm := hinv.env_isLambdaTerm (x, u) (List.mem_cons_self ..)
    refine ⟨hlamu, by simp, fun e he => hinv.env_isLambdaTerm e (List.mem_cons_of_mem _ he),
      ?_, ?_, allBinders_perm_sea2.nodup_iff.mpr hinv.nodup_allBinders,
      hinv.env_fv [] x u E rfl, by simp, ?_, ?_⟩
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact hinv.code_isLambdaTerm
      · exact hinv.pans_isLambdaTerm p hp'
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact hv
      · exact hinv.pans_isValue p hp'
    · intro E₁ y w E₂ heq
      exact hinv.env_fv ((x, u) :: E₁) y w E₂ (congrArg ((x, u) :: ·) heq)
    · intro P₁ v' y P₂ hP
      cases P₁ with
      | nil =>
        simp only [List.nil_append, List.cons.injEq, Prod.mk.injEq] at hP
        rcases hP with ⟨⟨rfl, rfl⟩, rfl⟩
        simpa [pansVars_nil, envVars_cons] using hinv.code_fv
      | cons q P₁' =>
        simp only [List.cons_append, List.cons.injEq] at hP
        rcases hP with ⟨rfl, hP'⟩
        have hsub := hinv.pans_fv P₁' v' y P₂ hP'
        intro z hz
        have hz' := hsub hz
        simp only [pansVars_cons, envVars_cons, Finset.mem_insert, Finset.mem_union] at hz' ⊢
        tauto

/-- Every reachable Silly MAM state satisfies `SillyMAMInvariant`. -/
theorem sillyMAM_invariant_of_reachable [Infinite V] {s : SillyMAMState V}
    (hreach : (sillyMAM (V := V)).IsReachable s) : SillyMAMInvariant s := by
  rcases (AbstractMachine.isReachable_iff sillyMAM).mp hreach with ⟨t, hrf⟩
  rcases (AbstractMachine.isReachableFrom_iff sillyMAM).mp hrf with ⟨s₀, hinit, hrtc⟩
  clear hreach hrf
  induction hrtc with
  | refl => exact sillyMAMInvariant_of_init hinit
  | tail _ hstep ih =>
    rcases (AbstractMachine.anyStep_iff sillyMAM).mp hstep with ⟨l, hl⟩
    exact sillyMAMInvariant_of_step ih hl

/-- **Closure invariant**: in any reachable Silly MAM state, free variables of `code` and every
`stack` entry are bound in `env`, free variables of each `env` entry are bound strictly to its
right in `env`, and free variables of each partial-answer value are bound by its own variable,
newer partial answers, or `env`. -/
theorem sillyMAM_closure_invariant [Infinite V] {s : SillyMAMState V}
    (hreach : (sillyMAM (V := V)).IsReachable s) :
    (∀ e ∈ s.termsOfState, e.fv ⊆ envVars s.env) ∧
    (∀ E₁ x u E₂, s.env = E₁ ++ (x, u) :: E₂ → u.fv ⊆ envVars E₂) ∧
    (∀ P₁ v x P₂, s.pans = P₁ ++ (v, x) :: P₂ →
      v.fv ⊆ insert x (pansVars P₁ ∪ envVars s.env)) := by
  have hinv := sillyMAM_invariant_of_reachable hreach
  refine ⟨?_, hinv.env_fv, hinv.pans_fv⟩
  intro e he
  rcases (SillyMAMState.mem_termsOfState_iff s e).mp he with rfl | hst | ⟨x, hmem⟩
  · exact hinv.code_fv
  · exact hinv.stack_fv e hst
  · rcases List.append_of_mem hmem with ⟨E₁, E₂, hE⟩
    refine (hinv.env_fv E₁ x e E₂ hE).trans ?_
    intro z hz
    rw [hE, envVars_append, envVars_cons]
    exact Finset.mem_union_right _ (Finset.mem_insert_of_mem hz)

/-- **Well-bound invariant**: in any reachable Silly MAM state, all binders are pairwise distinct;
no binder of `code` occurs in `envVars` or `pansVars`; every environment key `x` in
`E₁ ++ (x, u) :: E₂` is absent from `E₁`, `u`, and `E₂`; and every partial-answer variable `x`
in `P₁ ++ (v, x) :: P₂` is absent from `P₁`, `code`, `stack`, and `env`. -/
theorem sillyMAM_wellBound_invariant [Infinite V] {s : SillyMAMState V}
    (hreach : (sillyMAM (V := V)).IsReachable s) :
    s.allBinders.Nodup ∧
    (∀ x ∈ s.code.bv, x ∉ envVars s.env ∧ x ∉ pansVars s.pans) ∧
    (∀ E₁ x u E₂, s.env = E₁ ++ (x, u) :: E₂ →
      x ∉ envVars E₁ ∧ x ∉ envVars E₂ ∧ x ∉ u.allVars ∧
      ∀ y w, (y, w) ∈ E₂ → x ≠ y ∧ x ∉ w.allVars) ∧
    (∀ P₁ v x P₂, s.pans = P₁ ++ (v, x) :: P₂ →
      x ∉ pansVars P₁ ∧ x ∉ envVars s.env ∧ x ∉ s.code.allVars ∧
      (∀ u ∈ s.stack, x ∉ u.allVars) ∧
      (∀ y u, (y, u) ∈ s.env → x ≠ y ∧ x ∉ u.allVars) ∧
      (∀ v' y, (v', y) ∈ P₁ → x ≠ y ∧ x ∉ v'.allVars)) := by
  have hinv := sillyMAM_invariant_of_reachable hreach
  have hnodup := hinv.nodup_allBinders
  refine ⟨hnodup, ?_, ?_, ?_⟩
  · intro x hx
    have hxb : x ∈ s.code.boundVarList := (PreTerm.mem_bv_iff_mem_boundVarList s.code x).mp hx
    rw [SillyMAMState.allBinders_def] at hnodup
    have h1 := List.nodup_append.mp hnodup
    have h2 := List.nodup_append.mp h1.1
    have h3 := List.nodup_append.mp h2.1
    constructor
    · intro hxe
      rcases mem_envVars_iff.mp hxe with ⟨u, hu⟩
      have hmem : x ∈ s.env.flatMap fun e => e.1 :: e.2.boundVarList :=
        List.mem_flatMap.mpr ⟨(x, u), hu, List.mem_cons_self ..⟩
      exact h1.2.2 x (List.mem_append_left _ (List.mem_append_right _ hxb)) x hmem rfl
    · intro hxp
      rcases mem_pansVars_iff.mp hxp with ⟨v, hv⟩
      have hmem : x ∈ s.pans.flatMap fun p => p.1.boundVarList ++ [p.2] :=
        List.mem_flatMap.mpr ⟨(v, x), hv, List.mem_append_right _ (List.mem_singleton_self x)⟩
      exact h3.2.2 x hmem x hxb rfl
  · intro E₁ x u E₂ hE
    have hnodupE : ((E₁ ++ (x, u) :: E₂).flatMap fun e => e.1 :: e.2.boundVarList).Nodup := by
      rw [SillyMAMState.allBinders_def, hE] at hnodup
      exact (List.nodup_append.mp hnodup).2.1
    rw [List.flatMap_append, List.flatMap_cons, List.nodup_append] at hnodupE
    have hhead : x ∉ u.boundVarList ++ (E₂.flatMap fun e => e.1 :: e.2.boundVarList) :=
      (List.nodup_cons.mp hnodupE.2.1).1
    have hxE₁ : x ∉ envVars E₁ := by
      intro hm
      rcases mem_envVars_iff.mp hm with ⟨w, hw⟩
      exact hnodupE.2.2 x (List.mem_flatMap.mpr ⟨(x, w), hw, List.mem_cons_self ..⟩)
        x (List.mem_cons_self ..) rfl
    have hxE₂ : x ∉ envVars E₂ := by
      intro hm
      rcases mem_envVars_iff.mp hm with ⟨w, hw⟩
      exact hhead (List.mem_append_right _
        (List.mem_flatMap.mpr ⟨(x, w), hw, List.mem_cons_self ..⟩))
    have hxu_all : x ∉ u.allVars := by
      rw [PreTerm.mem_allVars_iff]
      rintro (hfv | hbv)
      · exact hxE₂ (hinv.env_fv E₁ x u E₂ hE hfv)
      · exact hhead (List.mem_append_left _ ((PreTerm.mem_bv_iff_mem_boundVarList u x).mp hbv))
    refine ⟨hxE₁, hxE₂, hxu_all, ?_⟩
    intro y w hmem
    rcases List.append_of_mem hmem with ⟨E₂₁, E₂₂, hE₂⟩
    have hxy : x ≠ y := by
      rintro rfl
      exact hxE₂ (mem_envVars_iff.mpr ⟨w, hmem⟩)
    have hxw_fv : x ∉ w.fv := by
      intro hm
      have hsub := hinv.env_fv (E₁ ++ (x, u) :: E₂₁) y w E₂₂ (by simp [hE, hE₂])
      have : x ∈ envVars E₂ := by rw [hE₂]; simp [hsub hm]
      exact hxE₂ this
    have hxw_bv : x ∉ w.bv := by
      intro hm
      exact hhead (List.mem_append_right _ (List.mem_flatMap.mpr ⟨(y, w), hmem,
        List.mem_cons_of_mem _ ((PreTerm.mem_bv_iff_mem_boundVarList w x).mp hm)⟩))
    exact ⟨hxy, by simp [PreTerm.mem_allVars_iff, hxw_fv, hxw_bv]⟩
  · intro P₁ v x P₂ hP
    rw [SillyMAMState.allBinders_def, hP] at hnodup
    have h1 := List.nodup_append.mp hnodup
    have h2 := List.nodup_append.mp h1.1
    have h3 := List.nodup_append.mp h2.1
    have hxP_mem : x ∈ (P₁ ++ (v, x) :: P₂).flatMap fun p => p.1.boundVarList ++ [p.2] :=
      List.mem_flatMap.mpr ⟨(v, x), List.mem_append_right _ (List.mem_cons_self ..),
        List.mem_append_right _ (List.mem_singleton_self x)⟩
    have hP_nodup := h3.1
    rw [List.flatMap_append, List.flatMap_cons, List.nodup_append] at hP_nodup
    have hxP₁ : x ∉ pansVars P₁ := by
      intro hm
      rcases mem_pansVars_iff.mp hm with ⟨v', hv'⟩
      have hL : x ∈ P₁.flatMap fun p => p.1.boundVarList ++ [p.2] :=
        List.mem_flatMap.mpr ⟨(v', x), hv', List.mem_append_right _ (List.mem_singleton_self x)⟩
      have hR : x ∈ (v.boundVarList ++ [x]) ++ P₂.flatMap fun p => p.1.boundVarList ++ [p.2] :=
        List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self x))
      exact hP_nodup.2.2 x hL x hR rfl
    have hxE : x ∉ envVars s.env := by
      intro hm
      rcases mem_envVars_iff.mp hm with ⟨u, hu⟩
      exact h1.2.2 x (List.mem_append_left _ (List.mem_append_left _ hxP_mem)) x
        (List.mem_flatMap.mpr ⟨(x, u), hu, List.mem_cons_self ..⟩) rfl
    have hxcode : x ∉ s.code.allVars := by
      rw [PreTerm.mem_allVars_iff]
      rintro (hfv | hbv)
      · exact hxE (hinv.code_fv hfv)
      · exact h3.2.2 x hxP_mem x ((PreTerm.mem_bv_iff_mem_boundVarList s.code x).mp hbv) rfl
    refine ⟨hxP₁, hxE, hxcode, ?_, ?_, ?_⟩
    · intro u hu
      rw [PreTerm.mem_allVars_iff]
      rintro (hfv | hbv)
      · exact hxE (hinv.stack_fv u hu hfv)
      · exact h2.2.2 x (List.mem_append_left _ hxP_mem) x
          (List.mem_flatMap.mpr ⟨u, hu, (PreTerm.mem_bv_iff_mem_boundVarList u x).mp hbv⟩) rfl
    · intro y u hu
      have hxy : x ≠ y := by rintro rfl; exact hxE (mem_envVars_iff.mpr ⟨u, hu⟩)
      have hxu : x ∉ u.allVars := by
        rw [PreTerm.mem_allVars_iff]
        rintro (hfv | hbv)
        · rcases List.append_of_mem hu with ⟨E₁, E₂, hE⟩
          have : x ∈ envVars s.env := by rw [hE]; simp [hinv.env_fv E₁ y u E₂ hE hfv]
          exact hxE this
        · exact h1.2.2 x (List.mem_append_left _ (List.mem_append_left _ hxP_mem)) x
            (List.mem_flatMap.mpr ⟨(y, u), hu,
              List.mem_cons_of_mem _ ((PreTerm.mem_bv_iff_mem_boundVarList u x).mp hbv)⟩) rfl
      exact ⟨hxy, hxu⟩
    · intro v' y hv'
      have hxy : x ≠ y := by rintro rfl; exact hxP₁ (mem_pansVars_iff.mpr ⟨v', hv'⟩)
      have hxv' : x ∉ v'.allVars := by
        rw [PreTerm.mem_allVars_iff]
        rintro (hfv | hbv)
        · rcases List.append_of_mem hv' with ⟨P₁₁, P₁₂, hP₁⟩
          have hsub := hinv.pans_fv P₁₁ v' y (P₁₂ ++ (v, x) :: P₂) (by simp [hP, hP₁])
          have hmem := hsub hfv
          simp only [Finset.mem_insert, Finset.mem_union] at hmem
          rcases hmem with rfl | hmem₁ | hmem₂
          · exact hxy rfl
          · exact hxP₁ (by rw [hP₁]; simp [hmem₁])
          · exact hxE hmem₂
        · have hL : x ∈ P₁.flatMap fun p => p.1.boundVarList ++ [p.2] :=
            List.mem_flatMap.mpr ⟨(v', y), hv',
              List.mem_append_left _ ((PreTerm.mem_bv_iff_mem_boundVarList v' x).mp hbv)⟩
          have hR : x ∈ (v.boundVarList ++ [x]) ++
              P₂.flatMap fun p => p.1.boundVarList ++ [p.2] :=
            List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self x))
          exact hP_nodup.2.2 x hL x hR rfl
      exact ⟨hxy, hxv'⟩

end QualitativeInvariants

/-! ## Contextual Read-Back Invariant -/

section ContextualReadBack

variable {V : Type u} [DecidableEq V]

/-- If every value in `ps` is a λ-abstraction and `a` is an answer, then `decodePansTerm ps a`
is an answer. -/
theorem isAnswer_decodePansTerm {ps : List (PreTerm V × V)} {a : Term V}
    (hps : ∀ p ∈ ps, p.1.IsValue) (ha : IsAnswer a) :
    IsAnswer (decodePansTerm ps a) := by
  induction ps generalizing a with
  | nil => simpa using ha
  | cons p ps ih =>
    rcases p with ⟨v, x⟩
    have hv : (Term.mk v).IsValue :=
      (Term.isValue_mk_iff v).mpr (hps (v, x) (List.mem_cons_self ..))
    have hps' : ∀ q ∈ ps, q.1.IsValue := fun q hq => hps q (List.mem_cons_of_mem _ hq)
    exact IsAnswer.esub x (ih hps' (IsAnswer.val hv)) ha

/-- Auxiliary context corresponding to a partial-answer list whose entries are values. -/
def decodePansAuxCtx : (ps : List (PreTerm V × V)) → (∀ p ∈ ps, p.1.IsValue) → AuxCtx V
  | [], _ => .hole
  | (v, x) :: ps, hps =>
    let ha : IsAnswer (decodePansTerm ps (Term.mk v)) :=
      isAnswer_decodePansTerm (fun q hq => hps q (List.mem_cons_of_mem _ hq))
        (IsAnswer.val ((Term.isValue_mk_iff v).mpr (hps (v, x) (List.mem_cons_self ..))))
    .ansEsub (decodePansTerm ps (Term.mk v)) ha x .hole

@[simp] theorem toWeakCtx_decodePansAuxCtx (ps : List (PreTerm V × V))
    (hps : ∀ p ∈ ps, p.1.IsValue) :
    (decodePansAuxCtx ps hps).toWeakCtx = decodePansWeakCtx ps := by
  cases ps with
  | nil => simp [decodePansAuxCtx, AuxCtx.toWeakCtx_hole]
  | cons p ps => rcases p with ⟨v, x⟩; simp [decodePansAuxCtx, AuxCtx.toWeakCtx_ansEsub]

@[simp] theorem plug_decodePansAuxCtx (ps : List (PreTerm V × V))
    (hps : ∀ p ∈ ps, p.1.IsValue) (t : Term V) :
    (decodePansAuxCtx ps hps).plug t = decodePansTerm ps t := by
  rw [← AuxCtx.plug_toWeakCtx, toWeakCtx_decodePansAuxCtx, plug_decodePansWeakCtx]

@[simp] theorem capturedVars_decodePansAuxCtx (ps : List (PreTerm V × V))
    (hps : ∀ p ∈ ps, p.1.IsValue) :
    (decodePansAuxCtx ps hps).capturedVars = ∅ := by
  rw [← AuxCtx.capturedVars_toWeakCtx, toWeakCtx_decodePansAuxCtx, capturedVars_decodePansWeakCtx]

private theorem subCtx_toAuxCtx_toWeakCtx (L : SubCtx V) :
    L.toAuxCtx.toWeakCtx = L.toWeakCtx := by
  induction L with
  | hole => simp [SubCtx.toAuxCtx_hole, AuxCtx.toWeakCtx_hole]
  | esub L x u ih => simp [SubCtx.toAuxCtx_esub, AuxCtx.toWeakCtx_esubL, ih]

/-- **Contextual read-back** (part 1): `decodePansWeakCtx s.pans` is an auxiliary weak context
for every reachable Silly MAM state `s`. -/
theorem isAuxWeakCtx_decodePans [Infinite V] {s : SillyMAMState V}
    (hreach : (sillyMAM (V := V)).IsReachable s) :
    IsAuxWeakCtx (decodePansWeakCtx s.pans) := by
  have hinv := sillyMAM_invariant_of_reachable hreach
  exact isAuxWeakCtx_iff.mpr ⟨decodePansAuxCtx s.pans hinv.pans_isValue,
    (toWeakCtx_decodePansAuxCtx s.pans hinv.pans_isValue).symm⟩

/-- **Contextual read-back** (part 2): the composition of environment and partial-answer
read-backs is an auxiliary weak context for every reachable state. -/
theorem isAuxWeakCtx_decodeEnv_decodePans [Infinite V] {s : SillyMAMState V}
    (hreach : (sillyMAM (V := V)).IsReachable s) :
    IsAuxWeakCtx ((decodeEnv s.env).toWeakCtx.comp (decodePansWeakCtx s.pans)) := by
  have hinv := sillyMAM_invariant_of_reachable hreach
  refine isAuxWeakCtx_iff.mpr
    ⟨(decodeEnv s.env).toAuxCtx.comp (decodePansAuxCtx s.pans hinv.pans_isValue), ?_⟩
  rw [AuxCtx.toWeakCtx_comp, subCtx_toAuxCtx_toWeakCtx, toWeakCtx_decodePansAuxCtx]

/-- **Contextual read-back** (part 3): the composition of partial-answer and stack read-backs is
a silly weak context for every reachable state. -/
theorem isSillyWeakCtx_decodePans_decodeStack [Infinite V] {s : SillyMAMState V}
    (hreach : (sillyMAM (V := V)).IsReachable s) :
    IsSillyWeakCtx ((decodePansWeakCtx s.pans).comp (decodeStack s.stack).toWeakCtx) := by
  have hinv := sillyMAM_invariant_of_reachable hreach
  refine isSillyWeakCtx_iff.mpr
    ⟨⟨decodePansAuxCtx s.pans hinv.pans_isValue, decodeStack s.stack⟩, ?_⟩
  rw [SillyCtx.toWeakCtx_mk, toWeakCtx_decodePansAuxCtx]

/-- **Contextual read-back** (part 4): the full context around `code` in a reachable Silly MAM
state is a silly weak context. -/
theorem isSillyWeakCtx_decodeEnv_decodePans_decodeStack [Infinite V] {s : SillyMAMState V}
    (hreach : (sillyMAM (V := V)).IsReachable s) :
    IsSillyWeakCtx (((decodeEnv s.env).toWeakCtx.comp (decodePansWeakCtx s.pans)).comp
      (decodeStack s.stack).toWeakCtx) := by
  have hinv := sillyMAM_invariant_of_reachable hreach
  refine isSillyWeakCtx_iff.mpr
    ⟨⟨(decodeEnv s.env).toAuxCtx.comp (decodePansAuxCtx s.pans hinv.pans_isValue),
      decodeStack s.stack⟩, ?_⟩
  rw [SillyCtx.toWeakCtx_mk, AuxCtx.toWeakCtx_comp, subCtx_toAuxCtx_toWeakCtx,
    toWeakCtx_decodePansAuxCtx]

end ContextualReadBack

/-! ## Key Properties & Refined Principal Projection -/

section KeyProperties

variable {V : Type u} [DecidableEq V]

private theorem fv_decodePansTerm_subset [Infinite V] (ps : List (PreTerm V × V)) (t : Term V) :
    (decodePansTerm ps t).fv ⊆ t.fv ∪ (ps.foldr (fun p acc => p.1.fv ∪ acc) ∅) := by
  induction ps generalizing t with
  | nil => simp
  | cons p ps ih =>
    rcases p with ⟨v, x⟩
    simp only [decodePansTerm_cons, Term.fv_esub, List.foldr_cons]
    intro z hz
    rcases Finset.mem_union.mp hz with hz1 | hz2
    · have hz' := ih (Term.mk v) (Finset.mem_of_mem_erase hz1)
      simp only [Term.fv_mk, Finset.mem_union] at hz' ⊢
      tauto
    · exact Finset.mem_union_left _ hz2

/-- **Refined principal projection for multiplicative steps**: every `.m` transition from a
reachable state reads back to a call-by-silly multiplicative step followed by a single `Stred`
rearrangement. -/
theorem sillyMAM_refined_projection_m [Infinite V] {s s' : SillyMAMState V}
    (hreach : (sillyMAM (V := V)).IsReachable s) (hstep : (sillyMAM (V := V)).step .m s s') :
    ∃ m : Term V, StepCbSMult (decodeState s) m ∧ Stred m (decodeState s') := by
  cases hstep with
  | m P x t u π E =>
    have hinv := sillyMAM_invariant_of_reachable hreach
    have hwb := (sillyMAM_wellBound_invariant hreach).2.1
    have hx_bv : x ∈ (PreTerm.lam x t).bv := by simp [PreTerm.bv_lam]
    have ⟨hxE, hxP⟩ := hwb x hx_bv
    let A_P := decodePansAuxCtx P hinv.pans_isValue
    let A : AuxCtx V := (decodeEnv E).toAuxCtx.comp A_P
    let Y : SillyCtx V := ⟨A, decodeStack π⟩
    let m : Term V := Y.plug (.esub (Term.mk t) x (Term.mk u))
    refine ⟨m, ?_, ?_⟩
    · have hroot : RootMult (.app (.lam x (Term.mk t)) (Term.mk u))
          (.esub (Term.mk t) x (Term.mk u)) :=
        rootMult_iff.mpr ⟨.hole, x, Term.mk t, Term.mk u, by simp, by simp, by simp⟩
      refine stepCbSMult_iff.mpr (sillyClosure_iff.mpr ⟨Y, _, _, hroot, ?_, rfl⟩)
      simp [Y, A, A_P, SillyCtx.plug_mk, AuxCtx.plug_comp, SubCtx.plug_toAuxCtx]
    · have hfresh_stack : ∀ arg ∈ π.map Term.mk, x ∉ arg.fv := by
        intro arg harg
        rcases List.mem_map.mp harg with ⟨w, hw, rfl⟩
        rw [Term.fv_mk]
        exact fun hx => hxE (hinv.stack_fv w (List.mem_cons_of_mem _ hw) hx)
      have hstapp_inner : StredApp
          ((decodeStack π).plug (.esub (Term.mk t) x (Term.mk u)))
          (.esub ((decodeStack π).plug (Term.mk t)) x (Term.mk u)) := by
        rw [plug_decodeStack_eq_foldl, plug_decodeStack_eq_foldl]
        exact StredApp.pull_esub_out_of_apps x (Term.mk t) (Term.mk u) (π.map Term.mk)
          hfresh_stack
      have hstapp : StredApp m
          (A.plug (.esub ((decodeStack π).plug (Term.mk t)) x (Term.mk u))) := by
        simpa [m, Y, SillyCtx.plug_mk, AuxCtx.plug_toWeakCtx] using
          hstapp_inner.weakCtx_plug A.toWeakCtx
      have hstans : StredAns
          (A.plug (.esub ((decodeStack π).plug (Term.mk t)) x (Term.mk u)))
          (decodeState ⟨P, t, π, (x, u) :: E⟩) := by
        simp only [A, A_P, AuxCtx.plug_comp, SubCtx.plug_toAuxCtx, plug_decodePansAuxCtx,
          decodeState_mk, plug_decodeEnv_cons]
        cases hP : P with
        | nil => exact StredAns.refl _
        | cons p ps =>
          rcases p with ⟨v, z⟩
          have hps_val : ∀ q ∈ ps, q.1.IsValue := fun q hq =>
            hinv.pans_isValue q (hP ▸ List.mem_cons_of_mem _ hq)
          have hv_val : (Term.mk v).IsValue :=
            (Term.isValue_mk_iff v).mpr (hinv.pans_isValue (v, z) (hP ▸ List.mem_cons_self ..))
          have ha : IsAnswer (decodePansTerm ps (Term.mk v)) :=
            isAnswer_decodePansTerm hps_val (IsAnswer.val hv_val)
          have hxa : x ∉ (decodePansTerm ps (Term.mk v)).fv := by
            intro hxm
            have hsub := fv_decodePansTerm_subset ps (Term.mk v) hxm
            rcases Finset.mem_union.mp hsub with hxv | hxps
            · rw [Term.fv_mk] at hxv
              have hfv_v := hinv.pans_fv [] v z ps (by simp [hP]) hxv
              simp only [pansVars_nil, Finset.empty_union, Finset.mem_insert] at hfv_v
              rcases hfv_v with rfl | hmemE
              · exact hxP (by simp [hP])
              · exact hxE hmemE
            · have : ∃ q ∈ ps, x ∈ q.1.fv := by
                clear * - hxps
                induction ps with
                | nil => simp at hxps
                | cons q qs ih =>
                  simp only [List.foldr_cons, Finset.mem_union] at hxps
                  rcases hxps with hq | hqs
                  · exact ⟨q, List.mem_cons_self .., hq⟩
                  · rcases ih hqs with ⟨r, hr, hxr⟩
                    exact ⟨r, List.mem_cons_of_mem _ hr, hxr⟩
              rcases this with ⟨⟨v', y'⟩, hmem_ps, hxv'⟩
              rcases List.append_of_mem hmem_ps with ⟨P₁', P₂', rfl⟩
              have hfv_v' := hinv.pans_fv ((v, z) :: P₁') v' y' P₂' (by simp [hP]) hxv'
              simp only [Finset.mem_insert, Finset.mem_union] at hfv_v'
              rcases hfv_v' with rfl | hmemP | hmemE
              · exact hxP (by rw [hP]; simp [pansVars_cons, pansVars_append])
              · exact hxP (by
                  rw [hP]; simp only [pansVars_cons, pansVars_append, Finset.mem_insert,
                    Finset.mem_union] at hmemP ⊢; tauto)
              · exact hxE hmemE
          have hroot_ans : RootStredAns
              (.esub (decodePansTerm ps (Term.mk v)) z
                (.esub ((decodeStack π).plug (Term.mk t)) x (Term.mk u)))
              (.esub (.esub (decodePansTerm ps (Term.mk v)) z
                ((decodeStack π).plug (Term.mk t))) x (Term.mk u)) :=
            rootStredAns_iff.mpr ⟨decodePansTerm ps (Term.mk v), (decodeStack π).plug (Term.mk t),
              Term.mk u, z, x, ha, hxa, rfl, rfl⟩
          exact (StredAns.of_root hroot_ans).subCtx_plug (decodeEnv E)
      exact stred_iff.mpr ⟨_, hstapp, hstans⟩

/-- **Refined principal projection for exponential steps**: every `.e` transition from a reachable
state reads back directly to a call-by-silly auxiliary exponential step `StepCbSEaa`. -/
theorem sillyMAM_refined_projection_e [Infinite V] {s s' : SillyMAMState V}
    (hreach : (sillyMAM (V := V)).IsReachable s) (hstep : (sillyMAM (V := V)).step .e s s') :
    StepCbSEaa (decodeState s) (decodeState s') := by
  cases hstep with
  | e P x u u' π E₁ E₂ halpha hwb hfresh =>
    have hinv := sillyMAM_invariant_of_reachable hreach
    have hwbE := (sillyMAM_wellBound_invariant hreach).2.2.1 E₁ x u E₂ rfl
    have hmk : Term.mk u' = Term.mk u := Term.mk_eq_mk_iff.mpr halpha.symm
    let A_out : AuxCtx V := (decodeEnv E₂).toAuxCtx
    let A_P := decodePansAuxCtx P hinv.pans_isValue
    let Y_in : SillyCtx V := ⟨(decodeEnv E₁).toAuxCtx.comp A_P, decodeStack π⟩
    have hcap : Y_in.toWeakCtx.capturedVars = envVars E₁ := by
      simp [Y_in, A_P, AuxCtx.capturedVars_comp, SubCtx.capturedVars_toAuxCtx]
    have hx_not_cap : x ∉ Y_in.toWeakCtx.capturedVars := by
      rw [hcap]; exact hwbE.1
    have hdisj : Disjoint (insert x Y_in.toWeakCtx.capturedVars) (Term.mk u).fv := by
      rw [hcap, Term.fv_mk, Finset.disjoint_left]
      intro z hz hzu
      have hzE₂ : z ∈ envVars E₂ := hinv.env_fv E₁ x u E₂ rfl hzu
      rcases Finset.mem_insert.mp hz with rfl | hzE₁
      · exact hwbE.2.1 hzE₂
      · have hnodupE : ((E₁ ++ (x, u) :: E₂).flatMap fun e => e.1 :: e.2.boundVarList).Nodup := by
          have hn := hinv.nodup_allBinders
          rw [SillyMAMState.allBinders_def] at hn
          exact (List.nodup_append.mp hn).2.1
        rw [List.flatMap_append, List.flatMap_cons, List.nodup_append] at hnodupE
        rcases mem_envVars_iff.mp hzE₁ with ⟨w₁, hw₁⟩
        rcases mem_envVars_iff.mp hzE₂ with ⟨w₂, hw₂⟩
        have hL : z ∈ E₁.flatMap fun e => e.1 :: e.2.boundVarList :=
          List.mem_flatMap.mpr ⟨(z, w₁), hw₁, List.mem_cons_self ..⟩
        have hR : z ∈ (x :: u.boundVarList) ++ E₂.flatMap fun e => e.1 :: e.2.boundVarList :=
          List.mem_append_right _ (List.mem_flatMap.mpr ⟨(z, w₂), hw₂, List.mem_cons_self ..⟩)
        exact hnodupE.2.2 z hL z hR rfl
    have hroot : RootExp IsSillyWeakCtx
        (.esub (Y_in.toWeakCtx.plug (.var x)) x (Term.mk u))
        (.esub (Y_in.toWeakCtx.plug (Term.mk u)) x (Term.mk u)) :=
      rootExp_iff.mpr ⟨Y_in.toWeakCtx, x, Term.mk u, isSillyWeakCtx_toWeakCtx Y_in,
        hx_not_cap, hdisj, rfl, rfl⟩
    refine stepCbSEaa_iff.mpr (auxClosure_iff.mpr ⟨A_out, _, _, hroot, ?_, ?_⟩)
    · simp [A_out, Y_in, A_P, AuxCtx.plug_comp, SubCtx.plug_toAuxCtx]
    · simp [A_out, Y_in, A_P, hmk, AuxCtx.plug_comp, SubCtx.plug_toAuxCtx]

/-- **Principal projection for multiplicative steps**. -/
theorem sillyMAM_projection_m [Infinite V] {s s' : SillyMAMState V}
    (hreach : (sillyMAM (V := V)).IsReachable s) (hstep : (sillyMAM (V := V)).step .m s s') :
    ∃ m : Term V, StepWeakMult (decodeState s) m ∧ Stred m (decodeState s') := by
  rcases sillyMAM_refined_projection_m hreach hstep with ⟨m, hm, hst⟩
  exact ⟨m, hm.stepWeakMult, hst⟩

/-- **Principal projection for exponential steps**. -/
theorem sillyMAM_projection_e [Infinite V] {s s' : SillyMAMState V}
    (hreach : (sillyMAM (V := V)).IsReachable s) (hstep : (sillyMAM (V := V)).step .e s s') :
    StepWeakExp (decodeState s) (decodeState s') :=
  (sillyMAM_refined_projection_e hreach hstep).stepWeakExp

/-- **Search transparency**: every search step leaves `decodeState` unchanged. -/
theorem sillyMAM_search_transparency {s s' : SillyMAMState V}
    (hstep : (sillyMAM (V := V)).searchStep s s') :
    decodeState s = decodeState s' := by
  rcases (AbstractMachine.searchStep_iff sillyMAM).mp hstep with ⟨l, hl, hst⟩
  cases hst with
  | sea1 P t u π E => simp
  | sea2 P v hv x u E => simp
  | m => simp at hl
  | e => simp at hl

/-- **Search termination**: the search transition relation `sillyMAM.searchStep` is
terminating. -/
theorem sillyMAM_search_terminating :
    Relation.IsTerminating (sillyMAM (V := V)).searchStep := by
  let measure : SillyMAMState V → ℕ × ℕ := fun s => (s.env.length, s.code.size)
  have hwf : WellFounded (InvImage (Prod.Lex (· < ·) (· < ·)) measure) :=
    InvImage.wf measure (WellFounded.prod_lex Nat.lt_wfRel.wf Nat.lt_wfRel.wf)
  rw [Relation.isTerminating_iff]
  refine Subrelation.wf (r := InvImage (Prod.Lex (· < ·) (· < ·)) measure) ?_ hwf
  intro s' s hstep
  rcases (AbstractMachine.searchStep_iff sillyMAM).mp hstep with ⟨l, hl, hst⟩
  cases hst with
  | sea1 P t u π E =>
    refine Prod.Lex.right _ ?_
    simp [PreTerm.size_app]; omega
  | sea2 P v hv x u E =>
    exact Prod.Lex.left _ _ (Nat.lt_succ_self E.length)
  | m => simp at hl
  | e => simp at hl

/-- **Halt property**: every reachable final state has a value as active code, empty stack, and
empty environment, and reads back to an answer. -/
theorem sillyMAM_halt [Infinite V] {s : SillyMAMState V}
    (hreach : (sillyMAM (V := V)).IsReachable s) (hfin : (sillyMAM (V := V)).IsFinal s) :
    s.code.IsValue ∧ s.stack = [] ∧ s.env = [] ∧ IsAnswer (decodeState s) := by
  have hinv := sillyMAM_invariant_of_reachable hreach
  have hno := AbstractMachine.isFinal_iff_not_step.mp hfin
  have hval : s.code.IsValue := by
    cases hc : s.code with
    | var x =>
      have hx : x ∈ envVars s.env := hinv.code_fv (by simp [hc, PreTerm.fv_var])
      rcases mem_envVars_iff.mp hx with ⟨u, hu⟩
      rcases List.append_of_mem hu with ⟨E₁, E₂, hE⟩
      obtain ⟨u', halpha, hwb, hfresh⟩ := exists_wellBound_alphaEq u s.allVars
      have hst : SillyMAMStep .e s ⟨s.pans, u', s.stack, s.env⟩ := by
        cases s with
        | mk P c π E =>
          simp only at hc hE
          subst hc; subst hE
          exact SillyMAMStep.e P x u u' π E₁ E₂ halpha hwb hfresh
      exact absurd hst (hno .e _)
    | lam x t => exact (PreTerm.isValue_iff _).mpr ⟨x, t, rfl⟩
    | app t u =>
      have hst : SillyMAMStep .sea1 s ⟨s.pans, t, u :: s.stack, s.env⟩ := by
        cases s with
        | mk P c π E =>
          simp only at hc; subst hc
          exact SillyMAMStep.sea1 P t u π E
      exact absurd hst (hno .sea1 _)
    | esub t x u =>
      have hlam := hinv.code_isLambdaTerm
      simp [hc, PreTerm.isLambdaTerm_esub] at hlam
  have hstack : s.stack = [] := by
    cases hs : s.stack with
    | nil => rfl
    | cons u π =>
      rcases (PreTerm.isValue_iff s.code).mp hval with ⟨x, t, hc⟩
      have hst : SillyMAMStep .m s ⟨s.pans, t, π, (x, u) :: s.env⟩ := by
        cases s with
        | mk P c π' E =>
          simp only at hc hs; subst hc; subst hs
          exact SillyMAMStep.m P x t u π E
      exact absurd hst (hno .m _)
  have henv : s.env = [] := by
    cases he : s.env with
    | nil => rfl
    | cons p E =>
      rcases p with ⟨x, u⟩
      have hst : SillyMAMStep .sea2 s ⟨(s.code, x) :: s.pans, u, [], E⟩ := by
        cases s with
        | mk P c π E' =>
          simp only at hstack he; subst hstack; subst he
          exact SillyMAMStep.sea2 P c hval x u E
      exact absurd hst (hno .sea2 _)
  have hans : IsAnswer (decodeState s) := by
    rw [decodeState_def, hstack, henv]
    simp only [decodeEnv_nil, SubCtx.plug_hole, decodeStack_nil, NameCtx.plug_hole]
    exact isAnswer_decodePansTerm hinv.pans_isValue
      (IsAnswer.val ((Term.isValue_mk_iff s.code).mpr hval))
  exact ⟨hval, hstack, henv, hans⟩

end KeyProperties

end LinearSubstitutionCalculus
