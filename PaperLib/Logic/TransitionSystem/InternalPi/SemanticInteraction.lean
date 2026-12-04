module

public import PaperLib.Logic.TransitionSystem.InternalPi.Congruence
import Mathlib.Data.Finset.Insert

/-!
# Polyadic Internal π-Calculus: Nested Static Contexts and Semantic Non-Interaction

This module develops nested static contexts and semantic input/output reachability and
non-interaction predicates for the polyadic internal π-calculus (πI):

- **Nested static contexts**: `NestedStaticCtx` with plugging (`plug`), composition (`comp`),
  embedding of `StaticCtx` (`ofStaticCtx`), permutation (`perm`), free names (`fn`),
  hole-enclosing restriction names (`resNames`), all bound restriction names (`boundNames`),
  α-congruence, and precongruence under `PiStrongBisim`, `PiExpands`, `PiContracts`, and
  `PiWeakBisim`.
- **Semantic non-interaction and transition decomposition**: `StepPath`, `CanReachIn`,
  `CanReachOut`, `SemCannotInteractProc`, and `SemCannotInteractNestedCtx` with weak-bisimulation
  invariance, composition, and transition decomposition for silent and visible steps.

## Formalization Notes

None.

All results are proved under standard Lean axioms.
-/

public section

namespace InternalPi

universe u v

section Helpers
variable {Name : Type u} {Const : Type v} [DecidableEq Name] {env : ConstEnv Name Const}

private theorem step_fresh_bn_avoid [Infinite Name] (henv : env.IsClosed)
    {μ : Action Name} {P P' : Proc Name Const} (h : Step env μ P P')
    (F T : Finset Name) (hF : ∀ b ∈ μ.bn, b ∉ F) :
    ∃ π : Equiv.Perm Name,
      (∀ x ∈ P.fn, π x = x) ∧ (∀ x ∈ F, π x = x) ∧ (∀ x ∈ μ.fn, π x = x) ∧
      Step env (μ.perm π) P (P'.perm π) ∧ ∀ b ∈ (μ.perm π).bn, b ∉ T := by
  have hwf := h.isWellFormed
  have hdisj : ∀ b ∈ μ.bn, b ∉ P.fn ∪ F ∪ μ.fn := by
    intro b hb hmem
    have h' := ((Action.isWellFormed_iff μ P.fn).mp hwf).2 b hb
    simp only [Finset.mem_union] at hmem
    rcases hmem with (h1 | h2) | h3
    · exact h'.2 h1
    · exact hF b hb h2
    · exact h'.1 h3
  obtain ⟨π, hfix, hfresh⟩ :=
    exists_perm_fix_finset_disjoint (P.fn ∪ F ∪ μ.fn) T hwf.nodup hdisj
  have hfixP : ∀ x ∈ P.fn, π x = x := fun x hx => hfix x (by simp [hx])
  refine ⟨π, hfixP, fun x hx => hfix x (by simp [hx]), fun x hx => hfix x (by simp [hx]),
    Step.alpha (Proc.EquivAlpha.perm_of_eqOn_fn hfixP).symm (h.perm henv π), fun y hy => ?_⟩
  rw [Action.perm_bn, List.mem_map] at hy; rcases hy with ⟨b, hb, rfl⟩; exact hfresh b hb
end Helpers

/-! ### Nested Static Contexts -/

section NestedContexts
/-- Nested static contexts built from a hole, parallel composition on the left, and name
restriction. -/
inductive NestedStaticCtx (Name : Type u) (Const : Type v) : Type (max u v)
  | hole : NestedStaticCtx Name Const
  | parL : Proc Name Const → NestedStaticCtx Name Const → NestedStaticCtx Name Const
  | res : Name → NestedStaticCtx Name Const → NestedStaticCtx Name Const
  deriving DecidableEq

namespace NestedStaticCtx

variable {Name : Type u} {Const : Type v}

/-- Plug a process `P` into a nested static context `C`. -/
def plug : NestedStaticCtx Name Const → Proc Name Const → Proc Name Const
  | .hole, P => P
  | .parL R C, P => .par R (C.plug P)
  | .res a C, P => .res a (C.plug P)

/-- Definitional expansion of `NestedStaticCtx.plug`. -/
lemma plug_def (C : NestedStaticCtx Name Const) (P : Proc Name Const) :
    C.plug P = match C with
      | .hole => P
      | .parL R C => .par R (C.plug P)
      | .res a C => .res a (C.plug P) := by
  cases C <;> rfl

@[simp] theorem plug_hole (P : Proc Name Const) :
    (NestedStaticCtx.hole : NestedStaticCtx Name Const).plug P = P := by rfl

@[simp] theorem plug_parL (R : Proc Name Const) (C : NestedStaticCtx Name Const)
    (P : Proc Name Const) : (NestedStaticCtx.parL R C).plug P = .par R (C.plug P) := by rfl

@[simp] theorem plug_res (a : Name) (C : NestedStaticCtx Name Const) (P : Proc Name Const) :
    (NestedStaticCtx.res a C).plug P = .res a (C.plug P) := by rfl

/-- Composition of two nested static contexts. -/
def comp : NestedStaticCtx Name Const → NestedStaticCtx Name Const → NestedStaticCtx Name Const
  | .hole, C₂ => C₂
  | .parL R C₁, C₂ => .parL R (C₁.comp C₂)
  | .res a C₁, C₂ => .res a (C₁.comp C₂)

/-- Definitional expansion of `NestedStaticCtx.comp`. -/
lemma comp_def (C₁ C₂ : NestedStaticCtx Name Const) :
    C₁.comp C₂ = match C₁ with
      | .hole => C₂
      | .parL R C₁ => .parL R (C₁.comp C₂)
      | .res a C₁ => .res a (C₁.comp C₂) := by
  cases C₁ <;> rfl

@[simp] theorem comp_hole_left (C : NestedStaticCtx Name Const) :
    NestedStaticCtx.hole.comp C = C := by rfl

@[simp] theorem comp_parL (R : Proc Name Const) (C₁ C₂ : NestedStaticCtx Name Const) :
    (NestedStaticCtx.parL R C₁).comp C₂ = .parL R (C₁.comp C₂) := by rfl

@[simp] theorem comp_res (a : Name) (C₁ C₂ : NestedStaticCtx Name Const) :
    (NestedStaticCtx.res a C₁).comp C₂ = .res a (C₁.comp C₂) := by rfl

@[simp] theorem comp_hole_right (C : NestedStaticCtx Name Const) :
    C.comp .hole = C := by
  induction C with
  | hole => rfl
  | parL R C ih => rw [comp_parL, ih]
  | res a C ih => rw [comp_res, ih]

@[simp] theorem plug_comp (C₁ C₂ : NestedStaticCtx Name Const) (P : Proc Name Const) :
    (C₁.comp C₂).plug P = C₁.plug (C₂.plug P) := by
  induction C₁ with
  | hole => rfl
  | parL R C₁ ih => simp [ih]
  | res a C₁ ih => simp [ih]

/-- Embed a flat `StaticCtx` as a `NestedStaticCtx`. -/
def ofStaticCtx (C : StaticCtx Name Const) : NestedStaticCtx Name Const :=
  C.resNames.foldr NestedStaticCtx.res (.parL C.proc .hole)

/-- Definitional expansion of `NestedStaticCtx.ofStaticCtx`. -/
lemma ofStaticCtx_def (C : StaticCtx Name Const) :
    ofStaticCtx C = C.resNames.foldr NestedStaticCtx.res (.parL C.proc .hole) := by rfl

@[simp] theorem plug_ofStaticCtx (C : StaticCtx Name Const) (P : Proc Name Const) :
    (ofStaticCtx C).plug P = C.plug P := by
  rw [StaticCtx.plug_def, ofStaticCtx_def]
  induction C.resNames with
  | nil => rw [List.foldr_nil, Proc.resList_nil, plug_parL, plug_hole]
  | cons a cs ih => rw [List.foldr_cons, plug_res, ih, Proc.resList_cons]

/-- Action of a name permutation on a nested static context. -/
def perm (π : Equiv.Perm Name) : NestedStaticCtx Name Const → NestedStaticCtx Name Const
  | .hole => .hole
  | .parL R C => .parL (R.perm π) (C.perm π)
  | .res a C => .res (π a) (C.perm π)

/-- Definitional expansion of `NestedStaticCtx.perm`. -/
lemma perm_def (π : Equiv.Perm Name) (C : NestedStaticCtx Name Const) :
    C.perm π = match C with
      | .hole => .hole
      | .parL R C => .parL (R.perm π) (C.perm π)
      | .res a C => .res (π a) (C.perm π) := by
  cases C <;> rfl

@[simp] theorem perm_hole (π : Equiv.Perm Name) :
    (NestedStaticCtx.hole : NestedStaticCtx Name Const).perm π = .hole := by rfl

@[simp] theorem perm_parL (π : Equiv.Perm Name) (R : Proc Name Const)
    (C : NestedStaticCtx Name Const) :
    (NestedStaticCtx.parL R C).perm π = .parL (R.perm π) (C.perm π) := by rfl

@[simp] theorem perm_res (π : Equiv.Perm Name) (a : Name) (C : NestedStaticCtx Name Const) :
    (NestedStaticCtx.res a C).perm π = .res (π a) (C.perm π) := by rfl

@[simp] theorem plug_perm (π : Equiv.Perm Name) (C : NestedStaticCtx Name Const)
    (P : Proc Name Const) : (C.perm π).plug (P.perm π) = (C.plug P).perm π := by
  induction C with
  | hole => rfl
  | parL R C ih => simp [Proc.perm_par, ih]
  | res a C ih => simp [Proc.perm_res, ih]

/-- Free names of a nested static context. -/
def fn [DecidableEq Name] : NestedStaticCtx Name Const → Finset Name
  | .hole => ∅
  | .parL R C => R.fn ∪ C.fn
  | .res a C => C.fn.erase a

/-- Definitional expansion of `NestedStaticCtx.fn`. -/
lemma fn_def [DecidableEq Name] (C : NestedStaticCtx Name Const) :
    C.fn = match C with
      | .hole => ∅
      | .parL R C => R.fn ∪ C.fn
      | .res a C => C.fn.erase a := by
  cases C <;> rfl

@[simp] theorem fn_hole [DecidableEq Name] :
    (NestedStaticCtx.hole : NestedStaticCtx Name Const).fn = ∅ := by rfl

@[simp] theorem fn_parL [DecidableEq Name] (R : Proc Name Const) (C : NestedStaticCtx Name Const) :
    (NestedStaticCtx.parL R C).fn = R.fn ∪ C.fn := by rfl

@[simp] theorem fn_res [DecidableEq Name] (a : Name) (C : NestedStaticCtx Name Const) :
    (NestedStaticCtx.res a C).fn = C.fn.erase a := by rfl

/-- Restricted names enclosing the hole of a nested static context. -/
def resNames : NestedStaticCtx Name Const → List Name
  | .hole => []
  | .parL _ C => C.resNames
  | .res a C => a :: C.resNames

/-- Definitional expansion of `NestedStaticCtx.resNames`. -/
lemma resNames_def (C : NestedStaticCtx Name Const) :
    C.resNames = match C with
      | .hole => []
      | .parL _ C => C.resNames
      | .res a C => a :: C.resNames := by
  cases C <;> rfl

@[simp] theorem resNames_hole :
    (NestedStaticCtx.hole : NestedStaticCtx Name Const).resNames = [] := by rfl

@[simp] theorem resNames_parL (R : Proc Name Const) (C : NestedStaticCtx Name Const) :
    (NestedStaticCtx.parL R C).resNames = C.resNames := by rfl

@[simp] theorem resNames_res (a : Name) (C : NestedStaticCtx Name Const) :
    (NestedStaticCtx.res a C).resNames = a :: C.resNames := by rfl

/-- All bound restriction names occurring anywhere in a nested static context. -/
def boundNames : NestedStaticCtx Name Const → List Name
  | .hole => []
  | .parL _ C => C.boundNames
  | .res a C => a :: C.boundNames

/-- Definitional expansion of `NestedStaticCtx.boundNames`. -/
lemma boundNames_def (C : NestedStaticCtx Name Const) :
    C.boundNames = match C with
      | .hole => []
      | .parL _ C => C.boundNames
      | .res a C => a :: C.boundNames := by
  cases C <;> rfl

@[simp] theorem boundNames_hole :
    (NestedStaticCtx.hole : NestedStaticCtx Name Const).boundNames = [] := by rfl

@[simp] theorem boundNames_parL (R : Proc Name Const) (C : NestedStaticCtx Name Const) :
    (NestedStaticCtx.parL R C).boundNames = C.boundNames := by rfl

@[simp] theorem boundNames_res (a : Name) (C : NestedStaticCtx Name Const) :
    (NestedStaticCtx.res a C).boundNames = a :: C.boundNames := by rfl

@[simp] theorem fn_plug [DecidableEq Name] (C : NestedStaticCtx Name Const)
    (P : Proc Name Const) : (C.plug P).fn = C.fn ∪ (P.fn \ C.resNames.toFinset) := by
  induction C with
  | hole => simp
  | parL R C ih =>
    simp only [plug_parL, Proc.fn_par, ih, fn_parL, resNames_parL, Finset.union_assoc]
  | res a C ih =>
    simp only [plug_res, Proc.fn_res, ih, fn_res, resNames_res, List.toFinset_cons]
    ext x
    simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert, not_or]
    tauto

/-- Plugging α-equivalent processes into a nested static context yields α-equivalent processes. -/
theorem plug_equivAlpha [DecidableEq Name] (C : NestedStaticCtx Name Const)
    {P Q : Proc Name Const} (h : Proc.EquivAlpha P Q) :
    Proc.EquivAlpha (C.plug P) (C.plug Q) := by
  induction C with
  | hole => exact h
  | parL R C ih => exact .par (.refl R) ih
  | res a C ih => exact .res 1 rfl (fun _ _ => rfl) (by simpa using ih)
end NestedStaticCtx

variable {Name : Type u} {Const : Type v} [DecidableEq Name] {env : ConstEnv Name Const}

/-- Precongruence of `PiStrongBisim` under nested static contexts. -/
theorem PiStrongBisim.nestedStaticCtx [Infinite Name] (henv : env.IsClosed)
    (C : NestedStaticCtx Name Const) {P Q : Proc Name Const} (h : PiStrongBisim env P Q) :
    PiStrongBisim env (C.plug P) (C.plug Q) := by
  induction C with
  | hole => exact h
  | parL R C ih => exact PiStrongBisim.par henv (.refl env R) ih
  | res a C ih => exact PiStrongBisim.res henv a ih

/-- Precongruence of `PiExpands` under nested static contexts. -/
theorem PiExpands.nestedStaticCtx [Infinite Name] (henv : env.IsClosed)
    (C : NestedStaticCtx Name Const) {P Q : Proc Name Const} (h : PiExpands env P Q) :
    PiExpands env (C.plug P) (C.plug Q) := by
  induction C with
  | hole => exact h
  | parL R C ih => exact PiExpands.par henv (.refl env R) ih
  | res a C ih => exact PiExpands.res henv a ih

/-- Precongruence of `PiContracts` under nested static contexts. -/
theorem PiContracts.nestedStaticCtx [Infinite Name] (henv : env.IsClosed)
    (C : NestedStaticCtx Name Const) {P Q : Proc Name Const} (h : PiContracts env P Q) :
    PiContracts env (C.plug P) (C.plug Q) := by
  induction C with
  | hole => exact h
  | parL R C ih => exact PiContracts.par henv (.refl env R) ih
  | res a C ih => exact PiContracts.res henv a ih

/-- Precongruence of `PiWeakBisim` under nested static contexts. -/
theorem PiWeakBisim.nestedStaticCtx [Infinite Name] (henv : env.IsClosed)
    (C : NestedStaticCtx Name Const) {P Q : Proc Name Const} (h : PiWeakBisim env P Q) :
    PiWeakBisim env (C.plug P) (C.plug Q) := by
  induction C with
  | hole => exact h
  | parL R C ih => exact PiWeakBisim.par henv (.refl env R) ih
  | res a C ih => exact PiWeakBisim.res henv a ih
end NestedContexts

/-! ### Semantic Non-Interaction and Transition Decomposition -/

section SemanticNonInteraction
variable {Name : Type u} {Const : Type v} [DecidableEq Name]

/-- Multi-step labeled transition path in the standard πI LTS. -/
inductive StepPath (env : ConstEnv Name Const) :
    List (Action Name) → Proc Name Const → Proc Name Const → Prop
  | nil (P : Proc Name Const) : StepPath env [] P P
  | cons {μ : Action Name} {tr : List (Action Name)} {P Q R : Proc Name Const} :
      Step env μ P Q → StepPath env tr Q R → StepPath env (μ :: tr) P R

namespace StepPath

variable {env : ConstEnv Name Const}

@[simp] theorem nil_iff (P Q : Proc Name Const) : StepPath env [] P Q ↔ P = Q :=
  ⟨fun h => by cases h; rfl, fun h => h ▸ .nil P⟩

@[simp] theorem cons_iff (μ : Action Name) (tr : List (Action Name)) (P R : Proc Name Const) :
    StepPath env (μ :: tr) P R ↔ ∃ Q, Step env μ P Q ∧ StepPath env tr Q R :=
  ⟨fun h => by cases h with | cons h1 h2 => exact ⟨_, h1, h2⟩, fun ⟨_, h1, h2⟩ => .cons h1 h2⟩

/-- Concatenation of two transition paths. -/
theorem trans {tr₁ tr₂ : List (Action Name)} {P Q R : Proc Name Const}
    (h1 : StepPath env tr₁ P Q) (h2 : StepPath env tr₂ Q R) :
    StepPath env (tr₁ ++ tr₂) P R := by
  induction h1 with
  | nil => exact h2
  | cons hs _ ih => exact .cons hs (ih h2)

/-- Alpha-equivalence at the source of a non-empty transition path. -/
theorem alpha_cons {μ : Action Name} {tr : List (Action Name)} {P P₀ Q R : Proc Name Const}
    (hα : P.EquivAlpha P₀) (h1 : Step env μ P₀ Q) (h2 : StepPath env tr Q R) :
    StepPath env (μ :: tr) P R :=
  .cons (Step.alpha hα h1) h2

/-- Equivariance of `StepPath` under name permutations. -/
theorem perm (henv : env.IsClosed) (π : Equiv.Perm Name) {tr : List (Action Name)}
    {P Q : Proc Name Const} (h : StepPath env tr P Q) :
    StepPath env (tr.map (Action.perm π)) (P.perm π) (Q.perm π) := by
  induction h with
  | nil => exact .nil _
  | cons hs _ ih => exact .cons (hs.perm henv π) ih

/-- A `tauStar` path induces a `StepPath` whose actions are all `.tau`. -/
theorem of_tauStar {P Q : Proc Name Const}
    (h : (P, Q) ∈ SetRel.tauStar (procLTS env) .tau) :
    ∃ tr, (∀ μ ∈ tr, μ = .tau) ∧ StepPath env tr P Q := by
  rw [SetRel.mem_tauStar_iff] at h
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨[], by simp, .nil _⟩
  | head hs _ ih =>
    rcases ih with ⟨tr, htr, hpath⟩
    refine ⟨.tau :: tr, fun μ hm => ?_, .cons ((mem_procLTS_iff ..).mp hs) hpath⟩
    rcases List.mem_cons.mp hm with rfl | hm
    · rfl
    · exact htr μ hm
end StepPath

/-- A process `P` can reach a free input on `x` if it can execute a transition path without
binding `x` ending in a process able to perform an input on `x`. -/
def CanReachIn (env : ConstEnv Name Const) (P : Proc Name Const) (x : Name) : Prop :=
  ∃ (tr : List (Action Name)) (P' : Proc Name Const) (bs : List Name) (P'' : Proc Name Const),
    (∀ μ ∈ tr, x ∉ μ.bn) ∧ StepPath env tr P P' ∧ Step env (.inp x bs) P' P''

/-- Definitional expansion of `CanReachIn`. -/
lemma canReachIn_def (env : ConstEnv Name Const) (P : Proc Name Const) (x : Name) :
    CanReachIn env P x =
      (∃ (tr : List (Action Name)) (P' : Proc Name Const) (bs : List Name) (P'' : Proc Name Const),
        (∀ μ ∈ tr, x ∉ μ.bn) ∧ StepPath env tr P P' ∧ Step env (.inp x bs) P' P'') := by rfl

/-- Unfolding lemma for `CanReachIn`. -/
@[simp] theorem canReachIn_iff (env : ConstEnv Name Const) (P : Proc Name Const) (x : Name) :
    CanReachIn env P x ↔
      ∃ (tr : List (Action Name)) (P' : Proc Name Const) (bs : List Name) (P'' : Proc Name Const),
        (∀ μ ∈ tr, x ∉ μ.bn) ∧ StepPath env tr P P' ∧ Step env (.inp x bs) P' P'' :=
  Iff.rfl

/-- A process `P` can reach a free output on `x` if it can execute a transition path without
binding `x` ending in a process able to perform a bound output on `x`. -/
def CanReachOut (env : ConstEnv Name Const) (P : Proc Name Const) (x : Name) : Prop :=
  ∃ (tr : List (Action Name)) (P' : Proc Name Const) (bs : List Name) (P'' : Proc Name Const),
    (∀ μ ∈ tr, x ∉ μ.bn) ∧ StepPath env tr P P' ∧ Step env (.bout x bs) P' P''

/-- Definitional expansion of `CanReachOut`. -/
lemma canReachOut_def (env : ConstEnv Name Const) (P : Proc Name Const) (x : Name) :
    CanReachOut env P x =
      (∃ (tr : List (Action Name)) (P' : Proc Name Const) (bs : List Name) (P'' : Proc Name Const),
        (∀ μ ∈ tr, x ∉ μ.bn) ∧ StepPath env tr P P' ∧ Step env (.bout x bs) P' P'') := by rfl

/-- Unfolding lemma for `CanReachOut`. -/
@[simp] theorem canReachOut_iff (env : ConstEnv Name Const) (P : Proc Name Const) (x : Name) :
    CanReachOut env P x ↔
      ∃ (tr : List (Action Name)) (P' : Proc Name Const) (bs : List Name) (P'' : Proc Name Const),
        (∀ μ ∈ tr, x ∉ μ.bn) ∧ StepPath env tr P P' ∧ Step env (.bout x bs) P' P'' :=
  Iff.rfl

namespace CanReachIn

variable {env : ConstEnv Name Const}

private theorem hasFreeIn_aux (henv : env.IsClosed) {tr : List (Action Name)}
    {P P' : Proc Name Const} {x : Name} (htr : ∀ μ ∈ tr, x ∉ μ.bn)
    (hpath : StepPath env tr P P') (hfin : HasFreeIn env P' x) : HasFreeIn env P x := by
  induction hpath with
  | nil => exact hfin
  | @cons μ tr U V W hs _ ih =>
    exact Step.hasFreeIn_subset henv hs x (htr μ (List.mem_cons_self ..))
      (ih (fun ν hν => htr ν (List.mem_cons_of_mem μ hν)) hfin)

/-- Semantic input reachability implies syntactic free input occurrence under a closed
environment. -/
theorem hasFreeIn (henv : env.IsClosed) {P : Proc Name Const} {x : Name}
    (h : CanReachIn env P x) : HasFreeIn env P x := by
  rcases (canReachIn_iff env P x).mp h with ⟨tr, P', bs, P'', htr, hpath, hstep⟩
  exact hasFreeIn_aux henv htr hpath (Step.hasFreeIn_of_inp henv hstep)

/-- Backward closure of `CanReachIn` under a transition whose bound names avoid `x`. -/
theorem of_step {μ : Action Name} {P P' : Proc Name Const} {x : Name}
    (hs : Step env μ P P') (hx : x ∉ μ.bn) (h : CanReachIn env P' x) :
    CanReachIn env P x := by
  rcases (canReachIn_iff env P' x).mp h with ⟨tr, U, bs, V, htr, hpath, hinp⟩
  exact (canReachIn_iff env P x).mpr ⟨μ :: tr, U, bs, V, fun ν hν => by
    rcases List.mem_cons.mp hν with rfl | hν; exacts [hx, htr ν hν], .cons hs hpath, hinp⟩

/-- Backward closure of `CanReachIn` under silent multi-step transitions. -/
theorem of_tauStar {P P' : Proc Name Const} {x : Name}
    (hτ : (P, P') ∈ SetRel.tauStar (procLTS env) .tau) (h : CanReachIn env P' x) :
    CanReachIn env P x := by
  rcases StepPath.of_tauStar hτ with ⟨tr₁, htr₁, hpath₁⟩
  rcases (canReachIn_iff env P' x).mp h with ⟨tr₂, U, bs, V, htr₂, hpath₂, hinp⟩
  refine (canReachIn_iff env P x).mpr ⟨tr₁ ++ tr₂, U, bs, V, fun ν hν => ?_,
    hpath₁.trans hpath₂, hinp⟩
  rcases List.mem_append.mp hν with h1 | h2
  · rw [htr₁ ν h1]; simp
  · exact htr₂ ν h2

/-- Invariance of `CanReachIn` under α-equivalence. -/
theorem equivAlpha {P Q : Proc Name Const} {x : Name}
    (hα : P.EquivAlpha Q) (h : CanReachIn env Q x) : CanReachIn env P x := by
  rcases (canReachIn_iff env Q x).mp h with ⟨tr, U, bs, V, htr, hpath, hinp⟩
  cases hpath with
  | nil => exact (canReachIn_iff env P x).mpr ⟨[], P, bs, V, htr, .nil _, Step.alpha hα hinp⟩
  | cons hs hrest =>
    exact (canReachIn_iff env P x).mpr ⟨_ :: _, U, bs, V, htr, .cons (Step.alpha hα hs) hrest, hinp⟩

/-- Equivariance of `CanReachIn` under name permutations. -/
theorem perm (henv : env.IsClosed) (π : Equiv.Perm Name) {P : Proc Name Const} {x : Name}
    (h : CanReachIn env P x) : CanReachIn env (P.perm π) (π x) := by
  rcases (canReachIn_iff env P x).mp h with ⟨tr, U, bs, V, htr, hpath, hinp⟩
  refine (canReachIn_iff env (P.perm π) (π x)).mpr
    ⟨tr.map (Action.perm π), U.perm π, bs.map π, V.perm π, fun ν hν => ?_,
      hpath.perm henv π, by simpa using hinp.perm henv π⟩
  rcases List.mem_map.mp hν with ⟨μ, hμ, rfl⟩
  rw [Action.perm_bn, List.mem_map]
  rintro ⟨b, hb, hbx⟩
  exact htr μ hμ (π.injective hbx ▸ hb)

private theorem of_piWeakBisim_aux [Infinite Name] (henv : env.IsClosed)
    {tr : List (Action Name)} {P U V Q : Proc Name Const} {bs : List Name} {x : Name}
    (htr : ∀ μ ∈ tr, x ∉ μ.bn) (hpath : StepPath env tr P U) (hinp : Step env (.inp x bs) U V)
    (hw : PiWeakBisim env P Q) : CanReachIn env Q x := by
  induction hpath generalizing Q bs V with
  | nil P₀ =>
    have hxbs : x ∉ (Action.inp x bs).bn := fun hx =>
      (((Action.isWellFormed_iff (.inp x bs) P₀.fn).mp hinp.isWellFormed).2 x hx).1
        (Action.fn_inp x bs ▸ Finset.mem_singleton_self x)
    obtain ⟨π, _, hfixF, _, hinp', hfresh⟩ :=
      step_fresh_bn_avoid henv hinp {x} Q.fn (fun b hb hm =>
        hxbs (Finset.mem_singleton.mp hm ▸ hb))
    have hxfix : π x = x := hfixF x (Finset.mem_singleton_self x)
    rcases (piWeakBisim_iff env P₀ Q).mp hw with ⟨R, hR, hPQ⟩
    obtain ⟨Q', hQ', _⟩ := hR.step hPQ hinp' hfresh
    have hne : (Action.inp x bs).perm π ≠ .tau := by simp
    rw [← SetRel.strictWeakStep_eq_weakStep_of_ne (procLTS env) hne] at hQ'
    rcases SetRel.mem_strictWeakStep_iff.mp hQ' with ⟨Q₁, Q₂, htau1, hstep, _⟩
    rw [Action.perm_inp, hxfix] at hstep
    exact of_tauStar htau1 ((canReachIn_iff env Q₁ x).mpr
      ⟨[], Q₁, bs.map π, Q₂, by simp, .nil _, (mem_procLTS_iff ..).mp hstep⟩)
  | @cons μ tr P₀ P₁ U hstep hrest ih =>
    have hxμ : x ∉ μ.bn := htr μ (List.mem_cons_self ..)
    obtain ⟨π, _, hfixF, _, hstep', hfresh⟩ :=
      step_fresh_bn_avoid henv hstep {x} Q.fn (fun b hb hm =>
        hxμ (Finset.mem_singleton.mp hm ▸ hb))
    have hxfix : π x = x := hfixF x (Finset.mem_singleton_self x)
    rcases (piWeakBisim_iff env P₀ Q).mp hw with ⟨R, hR, hPQ⟩
    obtain ⟨Q', hQ', hr⟩ := hR.step hPQ hstep' hfresh
    have hwQ' : PiWeakBisim env P₁ (Q'.perm π⁻¹) := by
      have hw1 : PiWeakBisim env (P₁.perm π) Q' :=
        (piWeakBisim_iff env (P₁.perm π) Q').mpr ⟨R, hR, hr⟩
      simpa [Proc.perm_inv_perm] using PiWeakBisim.perm henv π⁻¹ hw1
    have hQ'in : CanReachIn env Q' x := by
      have h1 := (ih (fun μ' hμ' => htr μ' (List.mem_cons_of_mem μ hμ')) hinp hwQ').perm henv π
      simpa [Proc.perm_perm_inv, hxfix] using h1
    rcases SetRel.mem_weakStep_iff.mp hQ' with ⟨Q₁, Q₂, htau1, hopt, htau2⟩
    have hQ₂in : CanReachIn env Q₂ x := of_tauStar htau2 hQ'in
    have hQ₁in : CanReachIn env Q₁ x := by
      rcases SetRel.mem_optStep_iff.mp hopt with hs | ⟨_, rfl⟩
      · have hxbn : x ∉ (μ.perm π).bn := by
          rw [Action.perm_bn, List.mem_map]
          rintro ⟨b, hb, hbx⟩
          exact hxμ (π.injective (hbx.trans hxfix.symm) ▸ hb)
        exact of_step ((mem_procLTS_iff ..).mp hs) hxbn hQ₂in
      · exact hQ₂in
    exact of_tauStar htau1 hQ₁in

/-- Invariance of `CanReachIn` under fresh-binder weak bisimilarity. -/
theorem of_piWeakBisim [Infinite Name] (henv : env.IsClosed) {P Q : Proc Name Const} {x : Name}
    (hw : PiWeakBisim env P Q) (h : CanReachIn env P x) : CanReachIn env Q x := by
  rcases (canReachIn_iff env P x).mp h with ⟨tr, U, bs, V, htr, hpath, hinp⟩
  exact of_piWeakBisim_aux henv htr hpath hinp hw
end CanReachIn

namespace CanReachOut

variable {env : ConstEnv Name Const}

private theorem hasFreeOut_aux (henv : env.IsClosed) {tr : List (Action Name)}
    {P P' : Proc Name Const} {x : Name} (htr : ∀ μ ∈ tr, x ∉ μ.bn)
    (hpath : StepPath env tr P P') (hfout : HasFreeOut env P' x) : HasFreeOut env P x := by
  induction hpath with
  | nil => exact hfout
  | @cons μ tr U V W hs _ ih =>
    exact Step.hasFreeOut_subset henv hs x (htr μ (List.mem_cons_self ..))
      (ih (fun ν hν => htr ν (List.mem_cons_of_mem μ hν)) hfout)

/-- Semantic output reachability implies syntactic free output occurrence under a closed
environment. -/
theorem hasFreeOut (henv : env.IsClosed) {P : Proc Name Const} {x : Name}
    (h : CanReachOut env P x) : HasFreeOut env P x := by
  rcases (canReachOut_iff env P x).mp h with ⟨tr, P', bs, P'', htr, hpath, hstep⟩
  exact hasFreeOut_aux henv htr hpath (Step.hasFreeOut_of_bout henv hstep)

/-- Backward closure of `CanReachOut` under a transition whose bound names avoid `x`. -/
theorem of_step {μ : Action Name} {P P' : Proc Name Const} {x : Name}
    (hs : Step env μ P P') (hx : x ∉ μ.bn) (h : CanReachOut env P' x) :
    CanReachOut env P x := by
  rcases (canReachOut_iff env P' x).mp h with ⟨tr, U, bs, V, htr, hpath, hbout⟩
  exact (canReachOut_iff env P x).mpr ⟨μ :: tr, U, bs, V, fun ν hν => by
    rcases List.mem_cons.mp hν with rfl | hν; exacts [hx, htr ν hν], .cons hs hpath, hbout⟩

/-- Backward closure of `CanReachOut` under silent multi-step transitions. -/
theorem of_tauStar {P P' : Proc Name Const} {x : Name}
    (hτ : (P, P') ∈ SetRel.tauStar (procLTS env) .tau) (h : CanReachOut env P' x) :
    CanReachOut env P x := by
  rcases StepPath.of_tauStar hτ with ⟨tr₁, htr₁, hpath₁⟩
  rcases (canReachOut_iff env P' x).mp h with ⟨tr₂, U, bs, V, htr₂, hpath₂, hbout⟩
  refine (canReachOut_iff env P x).mpr ⟨tr₁ ++ tr₂, U, bs, V, fun ν hν => ?_,
    hpath₁.trans hpath₂, hbout⟩
  rcases List.mem_append.mp hν with h1 | h2
  · rw [htr₁ ν h1]; simp
  · exact htr₂ ν h2

/-- Invariance of `CanReachOut` under α-equivalence. -/
theorem equivAlpha {P Q : Proc Name Const} {x : Name}
    (hα : P.EquivAlpha Q) (h : CanReachOut env Q x) : CanReachOut env P x := by
  rcases (canReachOut_iff env Q x).mp h with ⟨tr, U, bs, V, htr, hpath, hbout⟩
  cases hpath with
  | nil => exact (canReachOut_iff env P x).mpr ⟨[], P, bs, V, htr, .nil _, Step.alpha hα hbout⟩
  | cons hs hrest =>
    exact (canReachOut_iff env P x).mpr ⟨_ :: _, U, bs, V, htr, .cons (Step.alpha hα hs) hrest,
      hbout⟩

/-- Equivariance of `CanReachOut` under name permutations. -/
theorem perm (henv : env.IsClosed) (π : Equiv.Perm Name) {P : Proc Name Const} {x : Name}
    (h : CanReachOut env P x) : CanReachOut env (P.perm π) (π x) := by
  rcases (canReachOut_iff env P x).mp h with ⟨tr, U, bs, V, htr, hpath, hbout⟩
  refine (canReachOut_iff env (P.perm π) (π x)).mpr
    ⟨tr.map (Action.perm π), U.perm π, bs.map π, V.perm π, fun ν hν => ?_,
      hpath.perm henv π, by simpa using hbout.perm henv π⟩
  rcases List.mem_map.mp hν with ⟨μ, hμ, rfl⟩
  rw [Action.perm_bn, List.mem_map]
  rintro ⟨b, hb, hbx⟩
  exact htr μ hμ (π.injective hbx ▸ hb)

private theorem of_piWeakBisim_aux [Infinite Name] (henv : env.IsClosed)
    {tr : List (Action Name)} {P U V Q : Proc Name Const} {bs : List Name} {x : Name}
    (htr : ∀ μ ∈ tr, x ∉ μ.bn) (hpath : StepPath env tr P U) (hbout : Step env (.bout x bs) U V)
    (hw : PiWeakBisim env P Q) : CanReachOut env Q x := by
  induction hpath generalizing Q bs V with
  | nil P₀ =>
    have hxbs : x ∉ (Action.bout x bs).bn := fun hx =>
      (((Action.isWellFormed_iff (.bout x bs) P₀.fn).mp hbout.isWellFormed).2 x hx).1
        (Action.fn_bout x bs ▸ Finset.mem_singleton_self x)
    obtain ⟨π, _, hfixF, _, hbout', hfresh⟩ :=
      step_fresh_bn_avoid henv hbout {x} Q.fn (fun b hb hm =>
        hxbs (Finset.mem_singleton.mp hm ▸ hb))
    have hxfix : π x = x := hfixF x (Finset.mem_singleton_self x)
    rcases (piWeakBisim_iff env P₀ Q).mp hw with ⟨R, hR, hPQ⟩
    obtain ⟨Q', hQ', _⟩ := hR.step hPQ hbout' hfresh
    have hne : (Action.bout x bs).perm π ≠ .tau := by simp
    rw [← SetRel.strictWeakStep_eq_weakStep_of_ne (procLTS env) hne] at hQ'
    rcases SetRel.mem_strictWeakStep_iff.mp hQ' with ⟨Q₁, Q₂, htau1, hstep, _⟩
    rw [Action.perm_bout, hxfix] at hstep
    exact of_tauStar htau1 ((canReachOut_iff env Q₁ x).mpr
      ⟨[], Q₁, bs.map π, Q₂, by simp, .nil _, (mem_procLTS_iff ..).mp hstep⟩)
  | @cons μ tr P₀ P₁ U hstep hrest ih =>
    have hxμ : x ∉ μ.bn := htr μ (List.mem_cons_self ..)
    obtain ⟨π, _, hfixF, _, hstep', hfresh⟩ :=
      step_fresh_bn_avoid henv hstep {x} Q.fn (fun b hb hm =>
        hxμ (Finset.mem_singleton.mp hm ▸ hb))
    have hxfix : π x = x := hfixF x (Finset.mem_singleton_self x)
    rcases (piWeakBisim_iff env P₀ Q).mp hw with ⟨R, hR, hPQ⟩
    obtain ⟨Q', hQ', hr⟩ := hR.step hPQ hstep' hfresh
    have hwQ' : PiWeakBisim env P₁ (Q'.perm π⁻¹) := by
      have hw1 : PiWeakBisim env (P₁.perm π) Q' :=
        (piWeakBisim_iff env (P₁.perm π) Q').mpr ⟨R, hR, hr⟩
      simpa [Proc.perm_inv_perm] using PiWeakBisim.perm henv π⁻¹ hw1
    have hQ'in : CanReachOut env Q' x := by
      have h1 := (ih (fun μ' hμ' => htr μ' (List.mem_cons_of_mem μ hμ')) hbout hwQ').perm henv π
      simpa [Proc.perm_perm_inv, hxfix] using h1
    rcases SetRel.mem_weakStep_iff.mp hQ' with ⟨Q₁, Q₂, htau1, hopt, htau2⟩
    have hQ₂in : CanReachOut env Q₂ x := of_tauStar htau2 hQ'in
    have hQ₁in : CanReachOut env Q₁ x := by
      rcases SetRel.mem_optStep_iff.mp hopt with hs | ⟨_, rfl⟩
      · have hxbn : x ∉ (μ.perm π).bn := by
          rw [Action.perm_bn, List.mem_map]
          rintro ⟨b, hb, hbx⟩
          exact hxμ (π.injective (hbx.trans hxfix.symm) ▸ hb)
        exact of_step ((mem_procLTS_iff ..).mp hs) hxbn hQ₂in
      · exact hQ₂in
    exact of_tauStar htau1 hQ₁in

/-- Invariance of `CanReachOut` under fresh-binder weak bisimilarity. -/
theorem of_piWeakBisim [Infinite Name] (henv : env.IsClosed) {P Q : Proc Name Const} {x : Name}
    (hw : PiWeakBisim env P Q) (h : CanReachOut env P x) : CanReachOut env Q x := by
  rcases (canReachOut_iff env P x).mp h with ⟨tr, U, bs, V, htr, hpath, hbout⟩
  exact of_piWeakBisim_aux henv htr hpath hbout hw
end CanReachOut

section ReachabilityRes
variable {env : ConstEnv Name Const}
private theorem canReachIn_of_res_aux [Infinite Name] (henv : env.IsClosed)
    {tr : List (Action Name)} {S U V : Proc Name Const} {bs : List Name} {x : Name}
    (htr : ∀ μ ∈ tr, x ∉ μ.bn) (hpath : StepPath env tr S U) (hinp : Step env (.inp x bs) U V) :
    ∀ {a : Name} {P : Proc Name Const}, S = .res a P → x ≠ a → CanReachIn env P x := by
  induction hpath generalizing bs V with
  | nil S₀ =>
    intro a P hsrc hne
    subst hsrc
    have hxbs : x ∉ (Action.inp x bs).bn := fun hx =>
      (((Action.isWellFormed_iff (.inp x bs)
        (Proc.res a P).fn).mp hinp.isWellFormed).2 x hx).1
        (Action.fn_inp x bs ▸ Finset.mem_singleton_self x)
    obtain ⟨w, hw⟩ := Infinite.exists_notMem_finset ({x} ∪ bs.toFinset ∪ P.fn ∪ {a})
    have hwx : w ≠ x := fun h => hw (Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_singleton.mpr h))))
    have hwP : w ∉ P.fn := fun h => hw (Finset.mem_union_left _
      (Finset.mem_union_right _ h))
    let τ : Equiv.Perm Name := Equiv.swap a w
    have hswap : (Proc.res a P).EquivAlpha (.res w (P.perm τ)) :=
      @Proc.EquivAlpha.res_swap_fresh _ _ _ a w P hwP
    obtain ⟨π, _, hfixF, _, hinp', hfresh⟩ :=
      step_fresh_bn_avoid henv (Step.alpha hswap.symm hinp) {x} {a, w} (fun b hb hm =>
        hxbs (Finset.mem_singleton.mp hm ▸ hb))
    have hxfix : π x = x := hfixF x (Finset.mem_singleton_self x)
    have hperm_eq : (Action.inp x bs).perm π = .inp x (bs.map π) := by
      rw [Action.perm_inp, hxfix]
    have hnot : w ∉ (Action.inp x (bs.map π)).names := by
      rw [Action.names_inp]
      intro hm
      rcases Finset.mem_insert.mp hm with h1 | h2
      · exact hwx h1
      · have h2' : w ∈ (Action.inp x (bs.map π)).bn.toFinset := by
          rw [Action.bn_inp]; exact h2
        exact hfresh w (hperm_eq ▸ List.mem_toFinset.mp h2')
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self w))
    rw [hperm_eq] at hinp'
    obtain ⟨U', hU', _⟩ := Step.res_inv_of_notMem henv hinp' hnot
    have ha_not : a ∉ (Action.inp x (bs.map π)).names := by
      rw [Action.names_inp]
      intro hm
      rcases Finset.mem_insert.mp hm with h1 | h2
      · exact hne h1.symm
      · have h2' : a ∈ (Action.inp x (bs.map π)).bn.toFinset := by
          rw [Action.bn_inp]; exact h2
        exact hfresh a (hperm_eq ▸ List.mem_toFinset.mp h2') (Finset.mem_insert_self a {w})
    have hstepP : Step env (Action.inp x (bs.map π)) P (U'.perm τ⁻¹) := by
      have hp := hU'.perm henv τ⁻¹
      have hact : (Action.inp x (bs.map π)).perm τ⁻¹ = .inp x (bs.map π) := by
        rw [Action.perm_inp]
        have hxa : x ≠ a := hne
        have hxw : x ≠ w := hwx.symm
        have hxτ : τ⁻¹ x = x := by
          simp [τ, Equiv.Perm.inv_def, Equiv.swap_apply_of_ne_of_ne hxa hxw]
        have hbsτ : (bs.map π).map (τ⁻¹ : Equiv.Perm Name) = bs.map π := by
          refine (List.map_congr_left fun b hb => ?_).trans (List.map_id _)
          have hba : b ≠ a := fun h => ha_not (Action.names_inp x (bs.map π) ▸
            Finset.mem_insert_of_mem (List.mem_toFinset.mpr (h ▸ hb)))
          have hbw : b ≠ w := fun h => hnot (Action.names_inp x (bs.map π) ▸
            Finset.mem_insert_of_mem (List.mem_toFinset.mpr (h ▸ hb)))
          exact Equiv.swap_apply_of_ne_of_ne hba hbw
        rw [hxτ, hbsτ]
      rw [hact] at hp
      have hfixP : ∀ z ∈ P.fn, (τ⁻¹ * τ) z = z := fun z _ => by simp
      exact Step.alpha (Proc.EquivAlpha.perm_of_eqOn_fn hfixP).symm
        (by simpa [Proc.perm_mul] using hp)
    exact (canReachIn_iff env P x).mpr ⟨[], P, bs.map π, U'.perm τ⁻¹, by simp, .nil _, hstepP⟩
  | @cons μ tr S₀ P₁ U hs hrest ih =>
    intro a P hsrc hne
    subst hsrc
    have hxμ : x ∉ μ.bn := htr μ (List.mem_cons_self ..)
    obtain ⟨w, hw⟩ := Infinite.exists_notMem_finset (μ.names ∪ P.fn ∪ {a, x})
    have hwμ : w ∉ μ.names :=
      fun h => hw (Finset.mem_union_left _ (Finset.mem_union_left _ h))
    have hwP : w ∉ P.fn :=
      fun h => hw (Finset.mem_union_left _ (Finset.mem_union_right _ h))
    have hwx : w ≠ x := fun h => hw (Finset.mem_union_right _
      (Finset.mem_insert_of_mem (Finset.mem_singleton.mpr h)))
    let τ : Equiv.Perm Name := Equiv.swap a w
    have hswap : (Proc.res a P).EquivAlpha (.res w (P.perm τ)) :=
      @Proc.EquivAlpha.res_swap_fresh _ _ _ a w P hwP
    obtain ⟨R', hR', hP₁α⟩ := Step.res_inv_of_notMem henv (Step.alpha hswap.symm hs) hwμ
    have hR'in : CanReachIn env R' x := by
      cases P₁ with
      | res z M =>
        rcases (Proc.EquivAlpha.res_iff_exists_fresh).mp hP₁α with ⟨c, hcz, hcw, hbody⟩
        have hxz : x ≠ z := ((HasFreeIn.res_iff z M x).mp
          (CanReachIn.hasFreeIn_aux henv (fun ν hν => htr ν (List.mem_cons_of_mem μ hν)) hrest
            (Step.hasFreeIn_of_inp henv hinp))).1
        have hM_in : CanReachIn env M x :=
          ih (fun ν hν => htr ν (List.mem_cons_of_mem μ hν)) hinp rfl hxz
        have hperm1 := hM_in.perm henv (Equiv.swap z c)
        have hEquiv := CanReachIn.equivAlpha hbody.symm hperm1
        have hperm2 := hEquiv.perm henv (Equiv.swap w c)
        have hswap1 : Equiv.swap z c x = x := by
          have hxc : x ≠ c := by
            intro h; subst h
            have hxM := ((HasFreeIn.res_iff z M x).mp
              (CanReachIn.hasFreeIn_aux henv (fun ν hν => htr ν (List.mem_cons_of_mem μ hν)) hrest
                (Step.hasFreeIn_of_inp henv hinp))).2.mem_fn henv
            exact hcz (Finset.mem_erase.mpr ⟨hxz, hxM⟩)
          exact Equiv.swap_apply_of_ne_of_ne hxz hxc
        have hswap2 : Equiv.swap w c x = x := by
          have hxw : x ≠ w := fun h => hwx h.symm
          have hxc : x ≠ c := by
            intro h; subst h
            have hxR' : x ∈ R'.fn := by
              have hxP₁ := (CanReachIn.hasFreeIn_aux henv
                (fun ν hν => htr ν (List.mem_cons_of_mem μ hν)) hrest
                (Step.hasFreeIn_of_inp henv hinp)).mem_fn henv
              rw [hP₁α.fn_eq, Proc.fn_res] at hxP₁
              exact Finset.mem_of_mem_erase hxP₁
            exact hcw (Finset.mem_erase.mpr ⟨hxw, hxR'⟩)
          exact Equiv.swap_apply_of_ne_of_ne hxw hxc
        rw [hswap1, hswap2] at hperm2
        have hfixR' : ∀ y ∈ R'.fn, (Equiv.swap w c * Equiv.swap w c) y = y := fun y _ => by simp
        exact hperm2.equivAlpha
          (by simpa [Proc.perm_mul] using (Proc.EquivAlpha.perm_of_eqOn_fn hfixR').symm)
      | nil => exact absurd hP₁α (by intro h; cases h)
      | inp _ _ _ => exact absurd hP₁α (by intro h; cases h)
      | bout _ _ _ => exact absurd hP₁α (by intro h; cases h)
      | par _ _ => exact absurd hP₁α (by intro h; cases h)
      | rep _ _ _ => exact absurd hP₁α (by intro h; cases h)
      | conApp _ _ => exact absurd hP₁α (by intro h; cases h)
    have hPin := (CanReachIn.of_step hR' hxμ hR'in).perm henv τ⁻¹
    have hτx : τ⁻¹ x = x := Equiv.swap_apply_of_ne_of_ne hne hwx.symm
    rw [hτx] at hPin
    have hfix : ∀ z ∈ P.fn, (τ⁻¹ * τ) z = z := fun z _ => by simp
    exact hPin.equivAlpha
      (by simpa [Proc.perm_mul] using (Proc.EquivAlpha.perm_of_eqOn_fn hfix).symm)

/-- Input reachability through a restriction `(.res a P)` implies `x ≠ a` and input reachability
in `P` under a closed environment. -/
theorem CanReachIn.of_res [Infinite Name] (henv : env.IsClosed)
    {a : Name} {P : Proc Name Const} {x : Name} (h : CanReachIn env (.res a P) x) :
    x ≠ a ∧ CanReachIn env P x := by
  have hne : x ≠ a := ((HasFreeIn.res_iff a P x).mp (h.hasFreeIn henv)).1
  rcases (canReachIn_iff env (.res a P) x).mp h with ⟨tr, U, bs, V, htr, hpath, hinp⟩
  exact ⟨hne, canReachIn_of_res_aux henv htr hpath hinp rfl hne⟩

private theorem canReachOut_of_res_aux [Infinite Name] (henv : env.IsClosed)
    {tr : List (Action Name)} {S U V : Proc Name Const} {bs : List Name} {x : Name}
    (htr : ∀ μ ∈ tr, x ∉ μ.bn) (hpath : StepPath env tr S U) (hbout : Step env (.bout x bs) U V) :
    ∀ {a : Name} {P : Proc Name Const}, S = .res a P → x ≠ a → CanReachOut env P x := by
  induction hpath generalizing bs V with
  | nil S₀ =>
    intro a P hsrc hne
    subst hsrc
    have hxbs : x ∉ (Action.bout x bs).bn := fun hx =>
      (((Action.isWellFormed_iff (.bout x bs)
        (Proc.res a P).fn).mp hbout.isWellFormed).2 x hx).1
        (Action.fn_bout x bs ▸ Finset.mem_singleton_self x)
    obtain ⟨w, hw⟩ := Infinite.exists_notMem_finset ({x} ∪ bs.toFinset ∪ P.fn ∪ {a})
    have hwx : w ≠ x := fun h => hw (Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_singleton.mpr h))))
    have hwP : w ∉ P.fn := fun h => hw (Finset.mem_union_left _
      (Finset.mem_union_right _ h))
    let τ : Equiv.Perm Name := Equiv.swap a w
    have hswap : (Proc.res a P).EquivAlpha (.res w (P.perm τ)) :=
      @Proc.EquivAlpha.res_swap_fresh _ _ _ a w P hwP
    obtain ⟨π, _, hfixF, _, hbout', hfresh⟩ :=
      step_fresh_bn_avoid henv (Step.alpha hswap.symm hbout) {x} {a, w} (fun b hb hm =>
        hxbs (Finset.mem_singleton.mp hm ▸ hb))
    have hxfix : π x = x := hfixF x (Finset.mem_singleton_self x)
    have hperm_eq : (Action.bout x bs).perm π = .bout x (bs.map π) := by
      rw [Action.perm_bout, hxfix]
    have hnot : w ∉ (Action.bout x (bs.map π)).names := by
      rw [Action.names_bout]
      intro hm
      rcases Finset.mem_insert.mp hm with h1 | h2
      · exact hwx h1
      · have h2' : w ∈ (Action.bout x (bs.map π)).bn.toFinset := by
          rw [Action.bn_bout]; exact h2
        exact hfresh w (hperm_eq ▸ List.mem_toFinset.mp h2')
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self w))
    rw [hperm_eq] at hbout'
    obtain ⟨U', hU', _⟩ := Step.res_inv_of_notMem henv hbout' hnot
    have ha_not : a ∉ (Action.bout x (bs.map π)).names := by
      rw [Action.names_bout]
      intro hm
      rcases Finset.mem_insert.mp hm with h1 | h2
      · exact hne h1.symm
      · have h2' : a ∈ (Action.bout x (bs.map π)).bn.toFinset := by
          rw [Action.bn_bout]; exact h2
        exact hfresh a (hperm_eq ▸ List.mem_toFinset.mp h2') (Finset.mem_insert_self a {w})
    have hstepP : Step env (Action.bout x (bs.map π)) P (U'.perm τ⁻¹) := by
      have hp := hU'.perm henv τ⁻¹
      have hact : (Action.bout x (bs.map π)).perm τ⁻¹ = .bout x (bs.map π) := by
        rw [Action.perm_bout]
        have hxa : x ≠ a := hne
        have hxw : x ≠ w := hwx.symm
        have hxτ : τ⁻¹ x = x := by
          simp [τ, Equiv.Perm.inv_def, Equiv.swap_apply_of_ne_of_ne hxa hxw]
        have hbsτ : (bs.map π).map (τ⁻¹ : Equiv.Perm Name) = bs.map π := by
          refine (List.map_congr_left fun b hb => ?_).trans (List.map_id _)
          have hba : b ≠ a := fun h => ha_not (Action.names_bout x (bs.map π) ▸
            Finset.mem_insert_of_mem (List.mem_toFinset.mpr (h ▸ hb)))
          have hbw : b ≠ w := fun h => hnot (Action.names_bout x (bs.map π) ▸
            Finset.mem_insert_of_mem (List.mem_toFinset.mpr (h ▸ hb)))
          exact Equiv.swap_apply_of_ne_of_ne hba hbw
        rw [hxτ, hbsτ]
      rw [hact] at hp
      have hfixP : ∀ z ∈ P.fn, (τ⁻¹ * τ) z = z := fun z _ => by simp
      exact Step.alpha (Proc.EquivAlpha.perm_of_eqOn_fn hfixP).symm
        (by simpa [Proc.perm_mul] using hp)
    exact (canReachOut_iff env P x).mpr ⟨[], P, bs.map π, U'.perm τ⁻¹, by simp, .nil _, hstepP⟩
  | @cons μ tr S₀ P₁ U hs hrest ih =>
    intro a P hsrc hne
    subst hsrc
    have hxμ : x ∉ μ.bn := htr μ (List.mem_cons_self ..)
    obtain ⟨w, hw⟩ := Infinite.exists_notMem_finset (μ.names ∪ P.fn ∪ {a, x})
    have hwμ : w ∉ μ.names :=
      fun h => hw (Finset.mem_union_left _ (Finset.mem_union_left _ h))
    have hwP : w ∉ P.fn :=
      fun h => hw (Finset.mem_union_left _ (Finset.mem_union_right _ h))
    have hwx : w ≠ x := fun h => hw (Finset.mem_union_right _
      (Finset.mem_insert_of_mem (Finset.mem_singleton.mpr h)))
    let τ : Equiv.Perm Name := Equiv.swap a w
    have hswap : (Proc.res a P).EquivAlpha (.res w (P.perm τ)) :=
      @Proc.EquivAlpha.res_swap_fresh _ _ _ a w P hwP
    obtain ⟨R', hR', hP₁α⟩ := Step.res_inv_of_notMem henv (Step.alpha hswap.symm hs) hwμ
    have hR'out : CanReachOut env R' x := by
      cases P₁ with
      | res z M =>
        rcases (Proc.EquivAlpha.res_iff_exists_fresh).mp hP₁α with ⟨c, hcz, hcw, hbody⟩
        have hxz : x ≠ z := ((HasFreeOut.res_iff z M x).mp
          (CanReachOut.hasFreeOut_aux henv (fun ν hν => htr ν (List.mem_cons_of_mem μ hν)) hrest
            (Step.hasFreeOut_of_bout henv hbout))).1
        have hM_out : CanReachOut env M x :=
          ih (fun ν hν => htr ν (List.mem_cons_of_mem μ hν)) hbout rfl hxz
        have hperm1 := hM_out.perm henv (Equiv.swap z c)
        have hEquiv := CanReachOut.equivAlpha hbody.symm hperm1
        have hperm2 := hEquiv.perm henv (Equiv.swap w c)
        have hswap1 : Equiv.swap z c x = x := by
          have hxc : x ≠ c := by
            intro h; subst h
            have hxM := ((HasFreeOut.res_iff z M x).mp
              (CanReachOut.hasFreeOut_aux henv (fun ν hν => htr ν (List.mem_cons_of_mem μ hν)) hrest
                (Step.hasFreeOut_of_bout henv hbout))).2.mem_fn henv
            exact hcz (Finset.mem_erase.mpr ⟨hxz, hxM⟩)
          exact Equiv.swap_apply_of_ne_of_ne hxz hxc
        have hswap2 : Equiv.swap w c x = x := by
          have hxw : x ≠ w := fun h => hwx h.symm
          have hxc : x ≠ c := by
            intro h; subst h
            have hxR' : x ∈ R'.fn := by
              have hxP₁ := (CanReachOut.hasFreeOut_aux henv
                (fun ν hν => htr ν (List.mem_cons_of_mem μ hν)) hrest
                (Step.hasFreeOut_of_bout henv hbout)).mem_fn henv
              rw [hP₁α.fn_eq, Proc.fn_res] at hxP₁
              exact Finset.mem_of_mem_erase hxP₁
            exact hcw (Finset.mem_erase.mpr ⟨hxw, hxR'⟩)
          exact Equiv.swap_apply_of_ne_of_ne hxw hxc
        rw [hswap1, hswap2] at hperm2
        have hfixR' : ∀ y ∈ R'.fn, (Equiv.swap w c * Equiv.swap w c) y = y := fun y _ => by simp
        exact hperm2.equivAlpha
          (by simpa [Proc.perm_mul] using (Proc.EquivAlpha.perm_of_eqOn_fn hfixR').symm)
      | nil => exact absurd hP₁α (by intro h; cases h)
      | inp _ _ _ => exact absurd hP₁α (by intro h; cases h)
      | bout _ _ _ => exact absurd hP₁α (by intro h; cases h)
      | par _ _ => exact absurd hP₁α (by intro h; cases h)
      | rep _ _ _ => exact absurd hP₁α (by intro h; cases h)
      | conApp _ _ => exact absurd hP₁α (by intro h; cases h)
    have hPout := (CanReachOut.of_step hR' hxμ hR'out).perm henv τ⁻¹
    have hτx : τ⁻¹ x = x := Equiv.swap_apply_of_ne_of_ne hne hwx.symm
    rw [hτx] at hPout
    have hfix : ∀ z ∈ P.fn, (τ⁻¹ * τ) z = z := fun z _ => by simp
    exact hPout.equivAlpha
      (by simpa [Proc.perm_mul] using (Proc.EquivAlpha.perm_of_eqOn_fn hfix).symm)

/-- Output reachability through a restriction `(.res a P)` implies `x ≠ a` and output reachability
in `P` under a closed environment. -/
theorem CanReachOut.of_res [Infinite Name] (henv : env.IsClosed)
    {a : Name} {P : Proc Name Const} {x : Name} (h : CanReachOut env (.res a P) x) :
    x ≠ a ∧ CanReachOut env P x := by
  have hne : x ≠ a := ((HasFreeOut.res_iff a P x).mp (h.hasFreeOut henv)).1
  rcases (canReachOut_iff env (.res a P) x).mp h with ⟨tr, U, bs, V, htr, hpath, hbout⟩
  exact ⟨hne, canReachOut_of_res_aux henv htr hpath hbout rfl hne⟩
end ReachabilityRes

/-- Two processes cannot semantically interact if neither can reach a free input on a channel
where the other can reach a free output. -/
def SemCannotInteractProc (env : ConstEnv Name Const) (P Q : Proc Name Const) : Prop :=
  (∀ x, CanReachIn env P x → ¬ CanReachOut env Q x) ∧
  (∀ x, CanReachOut env P x → ¬ CanReachIn env Q x)

/-- Definitional expansion of `SemCannotInteractProc`. -/
lemma semCannotInteractProc_def (env : ConstEnv Name Const) (P Q : Proc Name Const) :
    SemCannotInteractProc env P Q =
      ((∀ x, CanReachIn env P x → ¬ CanReachOut env Q x) ∧
       (∀ x, CanReachOut env P x → ¬ CanReachIn env Q x)) := by rfl

/-- Unfolding lemma for `SemCannotInteractProc`. -/
@[simp] theorem semCannotInteractProc_iff (env : ConstEnv Name Const) (P Q : Proc Name Const) :
    SemCannotInteractProc env P Q ↔
      (∀ x, CanReachIn env P x → ¬ CanReachOut env Q x) ∧
      (∀ x, CanReachOut env P x → ¬ CanReachIn env Q x) :=
  Iff.rfl

namespace SemCannotInteractProc

variable {env : ConstEnv Name Const}

/-- Symmetry of semantic process non-interaction. -/
theorem symm {P Q : Proc Name Const} (h : SemCannotInteractProc env P Q) :
    SemCannotInteractProc env Q P := by
  rcases (semCannotInteractProc_iff env P Q).mp h with ⟨h1, h2⟩
  exact (semCannotInteractProc_iff env Q P).mpr
    ⟨fun x hIn hOut => h2 x hOut hIn, fun x hOut hIn => h1 x hIn hOut⟩

/-- Syntactic non-interaction implies semantic non-interaction under a closed environment. -/
theorem of_cannotInteractProc (henv : env.IsClosed) {P Q : Proc Name Const}
    (h : CannotInteractProc env P Q) : SemCannotInteractProc env P Q := by
  rcases (cannotInteractProc_iff env P Q).mp h with ⟨h1, h2⟩
  exact (semCannotInteractProc_iff env P Q).mpr
    ⟨fun x hIn hOut => h1 x (hIn.hasFreeIn henv) (hOut.hasFreeOut henv),
      fun x hOut hIn => h2 x (hOut.hasFreeOut henv) (hIn.hasFreeIn henv)⟩

/-- The inactive process `0` cannot semantically interact with any process on the left. -/
theorem nil_left (P : Proc Name Const) : SemCannotInteractProc env .nil P := by
  refine (semCannotInteractProc_iff env .nil P).mpr ⟨fun x hIn _ => ?_, fun x hOut _ => ?_⟩
  · rcases (canReachIn_iff env .nil x).mp hIn with ⟨tr, P', _, _, _, hpath, hinp⟩
    cases hpath with
    | nil => exact (Step.not_nil hinp).elim
    | cons hs _ => exact (Step.not_nil hs).elim
  · rcases (canReachOut_iff env .nil x).mp hOut with ⟨tr, P', _, _, _, hpath, hbout⟩
    cases hpath with
    | nil => exact (Step.not_nil hbout).elim
    | cons hs _ => exact (Step.not_nil hs).elim

/-- The inactive process `0` cannot semantically interact with any process on the right. -/
theorem nil_right (P : Proc Name Const) : SemCannotInteractProc env P .nil :=
  (nil_left P).symm

/-- Semantic non-interaction is preserved forward by silent steps on the left. -/
theorem of_tau_left {P P' Q : Proc Name Const}
    (h : SemCannotInteractProc env P Q) (hs : Step env .tau P P') :
    SemCannotInteractProc env P' Q := by
  rcases (semCannotInteractProc_iff env P Q).mp h with ⟨h1, h2⟩
  exact (semCannotInteractProc_iff env P' Q).mpr
    ⟨fun x hIn hOut => h1 x (CanReachIn.of_step hs (by simp) hIn) hOut,
      fun x hOut hIn => h2 x (CanReachOut.of_step hs (by simp) hOut) hIn⟩

/-- Semantic non-interaction is preserved forward by multi-step silent reductions on the left. -/
theorem of_tauStar_left {P P' Q : Proc Name Const}
    (h : SemCannotInteractProc env P Q)
    (hτ : (P, P') ∈ SetRel.tauStar (procLTS env) .tau) :
    SemCannotInteractProc env P' Q := by
  rw [SetRel.mem_tauStar_iff] at hτ
  induction hτ with
  | refl => exact h
  | tail _ hs ih => exact ih.of_tau_left ((mem_procLTS_iff ..).mp hs)

/-- Semantic non-interaction is preserved forward by steps on the left whose bound names avoid
the free names of the partner (in particular, all Barendregt-fresh steps). -/
theorem of_step_left {μ : Action Name} {P P' Q : Proc Name Const}
    (h : SemCannotInteractProc env P Q) (hs : Step env μ P P')
    (hfr : ∀ b ∈ μ.bn, b ∉ Q.fn) (henv : env.IsClosed) :
    SemCannotInteractProc env P' Q := by
  rcases (semCannotInteractProc_iff env P Q).mp h with ⟨h1, h2⟩
  refine (semCannotInteractProc_iff env P' Q).mpr ⟨fun x hIn hOut => ?_, fun x hOut hIn => ?_⟩
  · have hxQ : x ∉ μ.bn := fun hm => hfr x hm ((hOut.hasFreeOut henv).mem_fn henv)
    exact h1 x (CanReachIn.of_step hs hxQ hIn) hOut
  · have hxQ : x ∉ μ.bn := fun hm => hfr x hm ((hIn.hasFreeIn henv).mem_fn henv)
    exact h2 x (CanReachOut.of_step hs hxQ hOut) hIn

/-- Semantic non-interaction is invariant on the left under α-equivalence. -/
theorem equivAlpha_left {P₁ P₂ Q : Proc Name Const}
    (h : SemCannotInteractProc env P₁ Q) (hα : P₁.EquivAlpha P₂) :
    SemCannotInteractProc env P₂ Q := by
  rcases (semCannotInteractProc_iff env P₁ Q).mp h with ⟨h1, h2⟩
  exact (semCannotInteractProc_iff env P₂ Q).mpr
    ⟨fun x hIn hOut => h1 x (hIn.equivAlpha hα) hOut,
      fun x hOut hIn => h2 x (hOut.equivAlpha hα) hIn⟩

/-- Semantic non-interaction is invariant on the right under α-equivalence. -/
theorem equivAlpha_right {P Q₁ Q₂ : Proc Name Const}
    (h : SemCannotInteractProc env P Q₁) (hα : Q₁.EquivAlpha Q₂) :
    SemCannotInteractProc env P Q₂ :=
  (h.symm.equivAlpha_left hα).symm

/-- Semantic non-interaction is invariant on the left under fresh-binder weak bisimilarity. -/
theorem of_piWeakBisim_left [Infinite Name] (henv : env.IsClosed) {P₁ P₂ Q : Proc Name Const}
    (h : SemCannotInteractProc env P₁ Q) (hw : PiWeakBisim env P₁ P₂) :
    SemCannotInteractProc env P₂ Q := by
  rcases (semCannotInteractProc_iff env P₁ Q).mp h with ⟨h1, h2⟩
  exact (semCannotInteractProc_iff env P₂ Q).mpr
    ⟨fun x hIn hOut => h1 x (hIn.of_piWeakBisim henv hw.symm) hOut,
      fun x hOut hIn => h2 x (hOut.of_piWeakBisim henv hw.symm) hIn⟩

/-- Semantic non-interaction is invariant on the right under fresh-binder weak bisimilarity. -/
theorem of_piWeakBisim_right [Infinite Name] (henv : env.IsClosed) {P Q₁ Q₂ : Proc Name Const}
    (h : SemCannotInteractProc env P Q₁) (hw : PiWeakBisim env Q₁ Q₂) :
    SemCannotInteractProc env P Q₂ :=
  (of_piWeakBisim_left henv h.symm hw).symm

/-- Equivariance of semantic process non-interaction under name permutations. -/
theorem perm (henv : env.IsClosed) (π : Equiv.Perm Name)
    {P Q : Proc Name Const} (h : SemCannotInteractProc env P Q) :
    SemCannotInteractProc env (P.perm π) (Q.perm π) := by
  rcases (semCannotInteractProc_iff env P Q).mp h with ⟨h1, h2⟩
  refine (semCannotInteractProc_iff env (P.perm π) (Q.perm π)).mpr
    ⟨fun x hIn hOut => ?_, fun x hOut hIn => ?_⟩
  · exact h1 (π⁻¹ x) (by simpa using hIn.perm henv π⁻¹) (by simpa using hOut.perm henv π⁻¹)
  · exact h2 (π⁻¹ x) (by simpa using hOut.perm henv π⁻¹) (by simpa using hIn.perm henv π⁻¹)

/-- Restriction on the left preserves semantic non-interaction. -/
theorem res_left [Infinite Name] (henv : env.IsClosed) (a : Name) {P Q : Proc Name Const}
    (h : SemCannotInteractProc env P Q) : SemCannotInteractProc env (.res a P) Q := by
  rcases (semCannotInteractProc_iff env P Q).mp h with ⟨h1, h2⟩
  exact (semCannotInteractProc_iff env (.res a P) Q).mpr
    ⟨fun x hIn hOut => h1 x (CanReachIn.of_res henv hIn).2 hOut,
      fun x hOut hIn => h2 x (CanReachOut.of_res henv hOut).2 hIn⟩

/-- Restriction on the right preserves semantic non-interaction. -/
theorem res_right [Infinite Name] (henv : env.IsClosed) (a : Name) {P Q : Proc Name Const}
    (h : SemCannotInteractProc env P Q) : SemCannotInteractProc env P (.res a Q) :=
  (res_left henv a h.symm).symm

/-- Iterated restriction on the left preserves semantic non-interaction. -/
theorem resList_left [Infinite Name] (henv : env.IsClosed) (cs : List Name)
    {P Q : Proc Name Const} (h : SemCannotInteractProc env P Q) :
    SemCannotInteractProc env (Proc.resList cs P) Q := by
  induction cs with
  | nil => rw [Proc.resList_nil]; exact h
  | cons c cs ih => rw [Proc.resList_cons]; exact res_left henv c ih

/-- Iterated restriction on the right preserves semantic non-interaction. -/
theorem resList_right [Infinite Name] (henv : env.IsClosed) (cs : List Name)
    {P Q : Proc Name Const} (h : SemCannotInteractProc env P Q) :
    SemCannotInteractProc env P (Proc.resList cs Q) :=
  (resList_left henv cs h.symm).symm

end SemCannotInteractProc

section ReachabilityPar
variable {env : ConstEnv Name Const}
/-- Semantic reachability of input or output in a parallel composition `(P | Q)` reduces to
reachability in `P` or `Q` when `P` and `Q` cannot semantically interact. -/
theorem canReach_par_of_semCannotInteractProc
    (henv : env.IsClosed) {P Q : Proc Name Const} (hci : SemCannotInteractProc env P Q) :
    (∀ x, CanReachIn env (.par P Q) x → CanReachIn env P x ∨ CanReachIn env Q x) ∧
    (∀ x, CanReachOut env (.par P Q) x → CanReachOut env P x ∨ CanReachOut env Q x) := by
  have hgen : ∀ (tr : List (Action Name)) (U V W : Proc Name Const),
      StepPath env tr (.par U V) W → SemCannotInteractProc env U V →
      (∀ x, (∀ μ ∈ tr, x ∉ μ.bn) →
        (∀ bs W', Step env (.inp x bs) W W' → CanReachIn env U x ∨ CanReachIn env V x) ∧
        (∀ bs W', Step env (.bout x bs) W W' → CanReachOut env U x ∨ CanReachOut env V x)) := by
    intro tr
    induction tr with
    | nil =>
      intro U V W hpath _ x _
      cases hpath with
      | nil =>
        refine ⟨fun bs W' hinp => ?_, fun bs W' hbout => ?_⟩
        · rcases Step.par_inv hinp with
            ⟨U', hU', _, _⟩ | ⟨V', hV', _, _⟩ | ⟨hcontra, _, _, _, _, _, _, _⟩
          · exact Or.inl ((canReachIn_iff env U x).mpr ⟨[], U, bs, U', by simp, .nil _, hU'⟩)
          · exact Or.inr ((canReachIn_iff env V x).mpr ⟨[], V, bs, V', by simp, .nil _, hV'⟩)
          · cases hcontra
        · rcases Step.par_inv hbout with
            ⟨U', hU', _, _⟩ | ⟨V', hV', _, _⟩ | ⟨hcontra, _, _, _, _, _, _, _⟩
          · exact Or.inl ((canReachOut_iff env U x).mpr ⟨[], U, bs, U', by simp, .nil _, hU'⟩)
          · exact Or.inr ((canReachOut_iff env V x).mpr ⟨[], V, bs, V', by simp, .nil _, hV'⟩)
          · cases hcontra
    | cons μ tr' ih =>
      intro U V W hpath hci' x hxtr
      generalize hsrc : Proc.par U V = S at hpath
      cases hpath with
      | cons hs hrest =>
        subst hsrc
        have hxμ : x ∉ μ.bn := hxtr μ (List.mem_cons_self ..)
        have hxtr' : ∀ ν ∈ tr', x ∉ ν.bn := fun ν hν => hxtr ν (List.mem_cons_of_mem μ hν)
        rcases Step.par_inv hs with
          ⟨U', hU', hfr, hMα⟩ | ⟨V', hV', hfr, hMα⟩ | ⟨rfl, ν, U', V', hio, hU', hV', rfl⟩
        · have hci₁ : SemCannotInteractProc env U' V :=
            SemCannotInteractProc.of_step_left hci' hU' hfr henv
          cases hrest with
          | nil =>
            refine ⟨fun bs W' hinp => ?_, fun bs W' hbout => ?_⟩
            · have hinp' : Step env (.inp x bs) (.par U' V) W' := Step.alpha hMα.symm hinp
              rcases Step.par_inv hinp' with
                ⟨U'', hU'', _, _⟩ | ⟨V', hV', _, _⟩ | ⟨hcontra, _, _, _, _, _, _, _⟩
              · exact Or.inl (CanReachIn.of_step hU' hxμ
                  ((canReachIn_iff env U' x).mpr ⟨[], U', bs, U'', by simp, .nil _, hU''⟩))
              · exact Or.inr ((canReachIn_iff env V x).mpr ⟨[], V, bs, V', by simp, .nil _, hV'⟩)
              · cases hcontra
            · have hbout' : Step env (.bout x bs) (.par U' V) W' := Step.alpha hMα.symm hbout
              rcases Step.par_inv hbout' with
                ⟨U'', hU'', _, _⟩ | ⟨V', hV', _, _⟩ | ⟨hcontra, _, _, _, _, _, _, _⟩
              · exact Or.inl (CanReachOut.of_step hU' hxμ
                  ((canReachOut_iff env U' x).mpr ⟨[], U', bs, U'', by simp, .nil _, hU''⟩))
              · exact Or.inr ((canReachOut_iff env V x).mpr ⟨[], V, bs, V', by simp, .nil _, hV'⟩)
              · cases hcontra
          | cons hs2 hrest2 =>
            have hsub := ih U' V W (StepPath.alpha_cons hMα.symm hs2 hrest2) hci₁ x hxtr'
            refine ⟨fun bs W' hinp => ?_, fun bs W' hbout => ?_⟩
            · rcases hsub.1 bs W' hinp with hU'in | hVin
              · exact Or.inl (CanReachIn.of_step hU' hxμ hU'in)
              · exact Or.inr hVin
            · rcases hsub.2 bs W' hbout with hU'out | hVout
              · exact Or.inl (CanReachOut.of_step hU' hxμ hU'out)
              · exact Or.inr hVout
        · have hci₁ : SemCannotInteractProc env U V' :=
            (SemCannotInteractProc.of_step_left hci'.symm hV' hfr henv).symm
          cases hrest with
          | nil =>
            refine ⟨fun bs W' hinp => ?_, fun bs W' hbout => ?_⟩
            · have hinp' : Step env (.inp x bs) (.par U V') W' := Step.alpha hMα.symm hinp
              rcases Step.par_inv hinp' with
                ⟨U', hU', _, _⟩ | ⟨V'', hV'', _, _⟩ | ⟨hcontra, _, _, _, _, _, _, _⟩
              · exact Or.inl ((canReachIn_iff env U x).mpr ⟨[], U, bs, U', by simp, .nil _, hU'⟩)
              · exact Or.inr (CanReachIn.of_step hV' hxμ
                  ((canReachIn_iff env V' x).mpr ⟨[], V', bs, V'', by simp, .nil _, hV''⟩))
              · cases hcontra
            · have hbout' : Step env (.bout x bs) (.par U V') W' := Step.alpha hMα.symm hbout
              rcases Step.par_inv hbout' with
                ⟨U', hU', _, _⟩ | ⟨V'', hV'', _, _⟩ | ⟨hcontra, _, _, _, _, _, _, _⟩
              · exact Or.inl ((canReachOut_iff env U x).mpr ⟨[], U, bs, U', by simp, .nil _, hU'⟩)
              · exact Or.inr (CanReachOut.of_step hV' hxμ
                  ((canReachOut_iff env V' x).mpr ⟨[], V', bs, V'', by simp, .nil _, hV''⟩))
              · cases hcontra
          | cons hs2 hrest2 =>
            have hsub := ih U V' W (StepPath.alpha_cons hMα.symm hs2 hrest2) hci₁ x hxtr'
            refine ⟨fun bs W' hinp => ?_, fun bs W' hbout => ?_⟩
            · rcases hsub.1 bs W' hinp with hUin | hV'in
              · exact Or.inl hUin
              · exact Or.inr (CanReachIn.of_step hV' hxμ hV'in)
            · rcases hsub.2 bs W' hbout with hUout | hV'out
              · exact Or.inl hUout
              · exact Or.inr (CanReachOut.of_step hV' hxμ hV'out)
        · rcases (Action.isIO_iff ν).mp hio with hin | hout
          · rcases (Action.isInput_iff ν).mp hin with ⟨a, bs, rfl⟩
            rw [Action.comp_inp] at hV'
            exact (((semCannotInteractProc_iff env U V).mp hci').1 a
              ((canReachIn_iff env U a).mpr ⟨[], U, bs, U', by simp, .nil _, hU'⟩)
              ((canReachOut_iff env V a).mpr ⟨[], V, bs, V', by simp, .nil _, hV'⟩)).elim
          · rcases (Action.isOutput_iff ν).mp hout with ⟨a, bs, rfl⟩
            rw [Action.comp_bout] at hV'
            exact (((semCannotInteractProc_iff env U V).mp hci').2 a
              ((canReachOut_iff env U a).mpr ⟨[], U, bs, U', by simp, .nil _, hU'⟩)
              ((canReachIn_iff env V a).mpr ⟨[], V, bs, V', by simp, .nil _, hV'⟩)).elim
  refine ⟨fun x hIn => ?_, fun x hOut => ?_⟩
  · rcases (canReachIn_iff env (.par P Q) x).mp hIn with ⟨tr, W, bs, W', htr, hpath, hinp⟩
    exact (hgen tr P Q W hpath hci x htr).1 bs W' hinp
  · rcases (canReachOut_iff env (.par P Q) x).mp hOut with ⟨tr, W, bs, W', htr, hpath, hbout⟩
    exact (hgen tr P Q W hpath hci x htr).2 bs W' hbout

/-- Parallel composition preserves semantic non-interaction on the left when components do not
semantically interact. -/
theorem SemCannotInteractProc.par_left (henv : env.IsClosed) {P₁ P₂ Q : Proc Name Const}
    (h12 : SemCannotInteractProc env P₁ P₂)
    (h1 : SemCannotInteractProc env P₁ Q) (h2 : SemCannotInteractProc env P₂ Q) :
    SemCannotInteractProc env (.par P₁ P₂) Q := by
  have hsub := canReach_par_of_semCannotInteractProc henv h12
  rcases (semCannotInteractProc_iff env P₁ Q).mp h1 with ⟨h1i, h1o⟩
  rcases (semCannotInteractProc_iff env P₂ Q).mp h2 with ⟨h2i, h2o⟩
  refine (semCannotInteractProc_iff env (.par P₁ P₂) Q).mpr ⟨fun x hIn hOut => ?_,
    fun x hOut hIn => ?_⟩
  · exact (hsub.1 x hIn).elim (fun h => h1i x h hOut) (fun h => h2i x h hOut)
  · exact (hsub.2 x hOut).elim (fun h => h1o x h hIn) (fun h => h2o x h hIn)

/-- Parallel composition preserves semantic non-interaction on the right when components do not
semantically interact. -/
theorem SemCannotInteractProc.par_right (henv : env.IsClosed) {P Q₁ Q₂ : Proc Name Const}
    (h12 : SemCannotInteractProc env Q₁ Q₂)
    (h1 : SemCannotInteractProc env P Q₁) (h2 : SemCannotInteractProc env P Q₂) :
    SemCannotInteractProc env P (.par Q₁ Q₂) :=
  (par_left henv h12 h1.symm h2.symm).symm
end ReachabilityPar

/-- A nested static context cannot semantically interact with a process `P` if each parallel
companion along the context cannot semantically interact with the sub-context plugged around `P`. -/
def SemCannotInteractNestedCtx (env : ConstEnv Name Const) :
    NestedStaticCtx Name Const → Proc Name Const → Prop
  | .hole, _ => True
  | .parL R C, P => SemCannotInteractProc env R (C.plug P) ∧ SemCannotInteractNestedCtx env C P
  | .res _ C, P => SemCannotInteractNestedCtx env C P

/-- Definitional expansion of `SemCannotInteractNestedCtx`. -/
lemma semCannotInteractNestedCtx_def (env : ConstEnv Name Const)
    (C : NestedStaticCtx Name Const) (P : Proc Name Const) :
    SemCannotInteractNestedCtx env C P =
      match C with
      | .hole => True
      | .parL R C => SemCannotInteractProc env R (C.plug P) ∧ SemCannotInteractNestedCtx env C P
      | .res _ C => SemCannotInteractNestedCtx env C P := by
  cases C <;> rfl

@[simp] theorem semCannotInteractNestedCtx_hole (env : ConstEnv Name Const)
    (P : Proc Name Const) : SemCannotInteractNestedCtx env .hole P ↔ True := Iff.rfl

@[simp] theorem semCannotInteractNestedCtx_parL (env : ConstEnv Name Const)
    (R : Proc Name Const) (C : NestedStaticCtx Name Const) (P : Proc Name Const) :
    SemCannotInteractNestedCtx env (.parL R C) P ↔
      SemCannotInteractProc env R (C.plug P) ∧ SemCannotInteractNestedCtx env C P := Iff.rfl

@[simp] theorem semCannotInteractNestedCtx_res (env : ConstEnv Name Const)
    (a : Name) (C : NestedStaticCtx Name Const) (P : Proc Name Const) :
    SemCannotInteractNestedCtx env (.res a C) P ↔ SemCannotInteractNestedCtx env C P := Iff.rfl

namespace SemCannotInteractNestedCtx

variable {env : ConstEnv Name Const}

/-- Embedding of syntactic static-context non-interaction into semantic nested-context
non-interaction. -/
theorem of_staticCtx (henv : env.IsClosed) {C : StaticCtx Name Const} {P : Proc Name Const}
    (h : CannotInteractCtx env C P) :
    SemCannotInteractNestedCtx env (.ofStaticCtx C) P := by
  rw [NestedStaticCtx.ofStaticCtx_def]
  have hproc : SemCannotInteractProc env C.proc P :=
    SemCannotInteractProc.of_cannotInteractProc henv ((cannotInteractCtx_iff env C P).mp h)
  induction C.resNames with
  | nil => exact (semCannotInteractNestedCtx_parL env C.proc .hole P).mpr ⟨hproc, trivial⟩
  | cons a cs ih => simp [ih]

/-- Invariance of `SemCannotInteractNestedCtx` under α-equivalence of the plugged process. -/
theorem equivAlpha {C : NestedStaticCtx Name Const} {P Q : Proc Name Const}
    (h : SemCannotInteractNestedCtx env C P) (hα : P.EquivAlpha Q) :
    SemCannotInteractNestedCtx env C Q := by
  induction C with
  | hole => exact trivial
  | parL R C ih =>
    rcases (semCannotInteractNestedCtx_parL env R C P).mp h with ⟨hR, hC⟩
    exact (semCannotInteractNestedCtx_parL env R C Q).mpr
      ⟨hR.equivAlpha_right (C.plug_equivAlpha hα), ih hC⟩
  | res a C ih =>
    exact (semCannotInteractNestedCtx_res env a C Q).mpr
      (ih ((semCannotInteractNestedCtx_res env a C P).mp h))

/-- Invariance of `SemCannotInteractNestedCtx` under fresh-binder weak bisimilarity. -/
theorem of_piWeakBisim [Infinite Name] (henv : env.IsClosed)
    {C : NestedStaticCtx Name Const} {P Q : Proc Name Const}
    (h : SemCannotInteractNestedCtx env C P) (hw : PiWeakBisim env P Q) :
    SemCannotInteractNestedCtx env C Q := by
  induction C with
  | hole => exact trivial
  | parL R C ih =>
    rcases (semCannotInteractNestedCtx_parL env R C P).mp h with ⟨hR, hC⟩
    exact (semCannotInteractNestedCtx_parL env R C Q).mpr
      ⟨hR.of_piWeakBisim_right henv (PiWeakBisim.nestedStaticCtx henv C hw), ih hC⟩
  | res a C ih =>
    exact (semCannotInteractNestedCtx_res env a C Q).mpr
      (ih ((semCannotInteractNestedCtx_res env a C P).mp h))

/-- Composition of non-interacting nested static contexts. -/
theorem comp (C₁ C₂ : NestedStaticCtx Name Const) (P : Proc Name Const) :
    SemCannotInteractNestedCtx env (C₁.comp C₂) P ↔
      SemCannotInteractNestedCtx env C₁ (C₂.plug P) ∧ SemCannotInteractNestedCtx env C₂ P := by
  induction C₁ with
  | hole => simp
  | parL R C₁ ih =>
    simp only [NestedStaticCtx.comp_parL, semCannotInteractNestedCtx_parL,
      NestedStaticCtx.plug_comp, ih]
    tauto
  | res a C₁ ih =>
    simp only [NestedStaticCtx.comp_res, semCannotInteractNestedCtx_res, ih]

/-- Equivariance of semantic nested-context non-interaction under name permutations. -/
theorem perm (henv : env.IsClosed) (π : Equiv.Perm Name)
    {C : NestedStaticCtx Name Const} {P : Proc Name Const}
    (h : SemCannotInteractNestedCtx env C P) :
    SemCannotInteractNestedCtx env (C.perm π) (P.perm π) := by
  induction C with
  | hole => exact trivial
  | parL R C ih =>
    rcases (semCannotInteractNestedCtx_parL env R C P).mp h with ⟨hR, hC⟩
    exact (semCannotInteractNestedCtx_parL env (R.perm π) (C.perm π) (P.perm π)).mpr
      ⟨by simpa [NestedStaticCtx.plug_perm] using SemCannotInteractProc.perm henv π hR, ih hC⟩
  | res a C ih =>
    exact (semCannotInteractNestedCtx_res env (π a) (C.perm π) (P.perm π)).mpr
      (ih ((semCannotInteractNestedCtx_res env a C P).mp h))

/-- If `C` cannot semantically interact with `P`, any silent transition of `C.plug P` originates
either internally inside `C` (preserving `SemCannotInteractNestedCtx`) or internally inside `P`
(preserving `SemCannotInteractNestedCtx`). -/
theorem tau_step (henv : env.IsClosed)
    {C : NestedStaticCtx Name Const} {P W : Proc Name Const}
    (hci : SemCannotInteractNestedCtx env C P) (h : Step env .tau (C.plug P) W) :
    (∃ C' : NestedStaticCtx Name Const,
      W.EquivAlpha (C'.plug P) ∧ SemCannotInteractNestedCtx env C' P ∧
      (∀ Q : Proc Name Const, SemCannotInteractNestedCtx env C Q →
        ∃ W', Step env .tau (C.plug Q) W' ∧ W'.EquivAlpha (C'.plug Q))) ∨
    (∃ P' : Proc Name Const,
      Step env .tau P P' ∧ W.EquivAlpha (C.plug P') ∧ SemCannotInteractNestedCtx env C P') := by
  induction C generalizing W with
  | hole =>
    exact Or.inr ⟨W, h, .refl W, trivial⟩
  | parL R C ih =>
    rw [NestedStaticCtx.plug_parL] at h
    rcases (semCannotInteractNestedCtx_parL env R C P).mp hci with ⟨hR, hC⟩
    rcases Step.par_inv h with ⟨R', hR', _, hWα⟩ | ⟨M, hM, _, hWα⟩ | ⟨_, ν, R', M, hio, hR', hM, _⟩
    · refine Or.inl ⟨.parL R' C, by simpa using hWα, ?_, ?_⟩
      · exact (semCannotInteractNestedCtx_parL env R' C P).mpr
          ⟨hR.of_tau_left hR', hC⟩
      · intro Q _
        exact ⟨.par R' (C.plug Q), Step.parL hR' (by simp), .refl _⟩
    · rcases ih hC hM with ⟨C', hMα, hC', hsim⟩ | ⟨P', hP', hMα, hC'⟩
      · refine Or.inl ⟨.parL R C',
          by simpa using hWα.trans (.par (.refl R) hMα), ?_, ?_⟩
        · exact (semCannotInteractNestedCtx_parL env R C' P).mpr
            ⟨(hR.symm.of_tau_left hM).symm.equivAlpha_right hMα, hC'⟩
        · intro Q hCQ
          obtain ⟨M', hM', hM'α⟩ := hsim Q ((semCannotInteractNestedCtx_parL env R C Q).mp hCQ).2
          exact ⟨.par R M', Step.parR hM' (by simp),
            by simpa using Proc.EquivAlpha.par (.refl R) hM'α⟩
      · refine Or.inr ⟨P', hP', by simpa using hWα.trans (.par (.refl R) hMα), ?_⟩
        exact (semCannotInteractNestedCtx_parL env R C P').mpr
          ⟨(hR.symm.of_tau_left hM).symm.equivAlpha_right hMα, hC'⟩
    · rcases (Action.isIO_iff ν).mp hio with hin | hout
      · rcases (Action.isInput_iff ν).mp hin with ⟨a, bs, rfl⟩
        rw [Action.comp_inp] at hM
        exact ((semCannotInteractProc_iff env R (C.plug P)).mp hR).1 a
          ((canReachIn_iff env R a).mpr ⟨[], R, bs, R', by simp, .nil _, hR'⟩)
          ((canReachOut_iff env (C.plug P) a).mpr ⟨[], C.plug P, bs, M, by simp, .nil _,
            hM⟩) |>.elim
      · rcases (Action.isOutput_iff ν).mp hout with ⟨a, bs, rfl⟩
        rw [Action.comp_bout] at hM
        exact ((semCannotInteractProc_iff env R (C.plug P)).mp hR).2 a
          ((canReachOut_iff env R a).mpr ⟨[], R, bs, R', by simp, .nil _, hR'⟩)
          ((canReachIn_iff env (C.plug P) a).mpr ⟨[], C.plug P, bs, M, by simp, .nil _, hM⟩) |>.elim
  | res a C ih =>
    rw [NestedStaticCtx.plug_res] at h
    have hC := (semCannotInteractNestedCtx_res env a C P).mp hci
    obtain ⟨M, hM, hWα⟩ := Step.res_inv_of_notMem henv h (by simp)
    rcases ih hC hM with ⟨C', hMα, hC', hsim⟩ | ⟨P', hP', hMα, hC'⟩
    · refine Or.inl ⟨.res a C',
        by simpa using hWα.trans (.res 1 rfl (fun _ _ => rfl) (by simpa using hMα)),
        (semCannotInteractNestedCtx_res env a C' P).mpr hC', fun Q hCQ => ?_⟩
      obtain ⟨M', hM', hM'α⟩ := hsim Q ((semCannotInteractNestedCtx_res env a C Q).mp hCQ)
      exact ⟨.res a M', Step.res hM' (by simp),
        by simpa using Proc.EquivAlpha.res 1 rfl (fun _ _ => rfl) (by simpa using hM'α)⟩
    · refine Or.inr ⟨P', hP',
        by simpa using hWα.trans (.res 1 rfl (fun _ _ => rfl) (by simpa using hMα)),
        (semCannotInteractNestedCtx_res env a C P').mpr hC'⟩

/-- If `C` cannot semantically interact with `P`, any Barendregt-fresh visible transition `ℓ ≠ .tau`
of `C.plug P` whose bound names avoid `C.boundNames` originates either inside `C` (with `C`
performing `ℓ` without touching `P`) or inside `P` (with `P` performing `ℓ` and `ℓ` avoiding
`C.resNames`), preserving `SemCannotInteractNestedCtx`. -/
theorem visible_step (henv : env.IsClosed)
    {ℓ : Action Name} (hℓ : ℓ ≠ .tau)
    {C : NestedStaticCtx Name Const} {P W : Proc Name Const}
    (hci : SemCannotInteractNestedCtx env C P) (h : Step env ℓ (C.plug P) W)
    (hfrC : ∀ b ∈ ℓ.bn, b ∉ C.fn)
    (hfrB : ∀ b ∈ ℓ.bn, b ∉ C.boundNames)
    (hfrP : ∀ b ∈ ℓ.bn, b ∉ P.fn) :
    (∃ C' : NestedStaticCtx Name Const,
      W.EquivAlpha (C'.plug P) ∧ SemCannotInteractNestedCtx env C' P ∧
      (∀ Q : Proc Name Const, (∀ b ∈ ℓ.bn, b ∉ Q.fn) → SemCannotInteractNestedCtx env C Q →
        ∃ W', Step env ℓ (C.plug Q) W' ∧ W'.EquivAlpha (C'.plug Q))) ∨
    (∃ P' : Proc Name Const,
      (∀ c ∈ C.resNames, c ∉ ℓ.names) ∧
      Step env ℓ P P' ∧ W.EquivAlpha (C.plug P') ∧ SemCannotInteractNestedCtx env C P') := by
  induction C generalizing W with
  | hole =>
    exact Or.inr ⟨W, by simp, h, .refl W, trivial⟩
  | parL R C ih =>
    rw [NestedStaticCtx.plug_parL] at h
    rcases (semCannotInteractNestedCtx_parL env R C P).mp hci with ⟨hR, hC⟩
    have hfrR : ∀ b ∈ ℓ.bn, b ∉ R.fn :=
      fun b hb hm => hfrC b hb (NestedStaticCtx.fn_parL R C ▸ Finset.mem_union_left _ hm)
    have hfrC' : ∀ b ∈ ℓ.bn, b ∉ C.fn :=
      fun b hb hm => hfrC b hb (NestedStaticCtx.fn_parL R C ▸ Finset.mem_union_right _ hm)
    have hfrB' : ∀ b ∈ ℓ.bn, b ∉ C.boundNames :=
      fun b hb hm => hfrB b hb (NestedStaticCtx.boundNames_parL R C ▸ hm)
    rcases Step.par_inv h with ⟨R', hR', _, hWα⟩ | ⟨M, hM, _, hWα⟩ | ⟨hcontra, _, _, _, _, _, _, _⟩
    · have hfrCP : ∀ b ∈ ℓ.bn, b ∉ (C.plug P).fn := by
        intro b hb hm
        rw [NestedStaticCtx.fn_plug, Finset.mem_union, Finset.mem_sdiff] at hm
        exact hm.elim (fun h1 => hfrC' b hb h1) (fun h2 => hfrP b hb h2.1)
      refine Or.inl ⟨.parL R' C, by simpa using hWα, ?_, ?_⟩
      · exact (semCannotInteractNestedCtx_parL env R' C P).mpr
          ⟨hR.of_step_left hR' hfrCP henv, hC⟩
      · intro Q hfrQ _
        have hfrCQ : ∀ b ∈ ℓ.bn, b ∉ (C.plug Q).fn := by
          intro b hb hm
          rw [NestedStaticCtx.fn_plug, Finset.mem_union, Finset.mem_sdiff] at hm
          exact hm.elim (fun h1 => hfrC' b hb h1) (fun h2 => hfrQ b hb h2.1)
        exact ⟨.par R' (C.plug Q), Step.parL hR' hfrCQ, .refl _⟩
    · rcases ih hC hM hfrC' hfrB' with ⟨C', hMα, hC', hsim⟩ | ⟨P', hres, hP', hMα, hC'⟩
      · refine Or.inl ⟨.parL R C',
          by simpa using hWα.trans (.par (.refl R) hMα), ?_, ?_⟩
        · exact (semCannotInteractNestedCtx_parL env R C' P).mpr
            ⟨(hR.symm.of_step_left hM hfrR henv).symm.equivAlpha_right hMα, hC'⟩
        · intro Q hfrQ hCQ
          obtain ⟨M', hM', hM'α⟩ :=
            hsim Q hfrQ ((semCannotInteractNestedCtx_parL env R C Q).mp hCQ).2
          exact ⟨.par R M', Step.parR hM' hfrR,
            by simpa using Proc.EquivAlpha.par (.refl R) hM'α⟩
      · refine Or.inr ⟨P', by simpa using hres, hP',
          by simpa using hWα.trans (.par (.refl R) hMα), ?_⟩
        exact (semCannotInteractNestedCtx_parL env R C P').mpr
          ⟨(hR.symm.of_step_left hM hfrR henv).symm.equivAlpha_right hMα, hC'⟩
    · exact (hℓ hcontra).elim
  | res a C ih =>
    rw [NestedStaticCtx.plug_res] at h
    have hC := (semCannotInteractNestedCtx_res env a C P).mp hci
    have haℓ : a ∉ ℓ.names := by
      intro ha
      rcases Finset.mem_union.mp (Action.names_def ℓ ▸ ha) with hfn | hbn
      · have haCP := Step.fn_action_subset henv h hfn
        rw [Proc.fn_res] at haCP
        exact (Finset.mem_erase.mp haCP).1 rfl
      · exact hfrB a (List.mem_toFinset.mp hbn)
          (NestedStaticCtx.boundNames_res a C ▸ List.mem_cons_self ..)
    obtain ⟨M, hM, hWα⟩ := Step.res_inv_of_notMem henv h haℓ
    have hfrC' : ∀ b ∈ ℓ.bn, b ∉ C.fn := by
      intro b hb hm
      by_cases hba : b = a
      · exact haℓ (hba ▸ Action.names_def ℓ ▸ Finset.mem_union_right _ (List.mem_toFinset.mpr hb))
      · exact hfrC b hb (NestedStaticCtx.fn_res a C ▸ Finset.mem_erase.mpr ⟨hba, hm⟩)
    have hfrB' : ∀ b ∈ ℓ.bn, b ∉ C.boundNames :=
      fun b hb hm => hfrB b hb (NestedStaticCtx.boundNames_res a C ▸ List.mem_cons_of_mem a hm)
    rcases ih hC hM hfrC' hfrB' with ⟨C', hMα, hC', hsim⟩ | ⟨P', hres, hP', hMα, hC'⟩
    · refine Or.inl ⟨.res a C',
        by simpa using hWα.trans (.res 1 rfl (fun _ _ => rfl) (by simpa using hMα)),
        (semCannotInteractNestedCtx_res env a C' P).mpr hC', fun Q hfrQ hCQ => ?_⟩
      obtain ⟨M', hM', hM'α⟩ := hsim Q hfrQ ((semCannotInteractNestedCtx_res env a C Q).mp hCQ)
      exact ⟨.res a M', Step.res hM' haℓ,
        by simpa using Proc.EquivAlpha.res 1 rfl (fun _ _ => rfl) (by simpa using hM'α)⟩
    · refine Or.inr ⟨P', fun c hc => ?_, hP',
        by simpa using hWα.trans (.res 1 rfl (fun _ _ => rfl) (by simpa using hMα)),
        (semCannotInteractNestedCtx_res env a C P').mpr hC'⟩
      rcases List.mem_cons.mp (NestedStaticCtx.resNames_res a C ▸ hc) with rfl | hc'
      · exact haℓ
      · exact hres c hc'
end SemCannotInteractNestedCtx
end SemanticNonInteraction
end InternalPi

end
