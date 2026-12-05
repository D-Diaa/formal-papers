module

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Fintype.Defs
public import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Fintype.EquivFin

/-!
# Polyadic Internal π-Calculus: Actions, Traces, Processes, and Environments

This module formalizes the core syntactic objects of the polyadic internal π-calculus (πI),
in which all output actions are bound and tuples of names are exchanged in communication steps:

- `InternalPi.Action`: labeled transition actions (silent `τ`, bound input `a(b̃)`, bound output
  `ā(b̃)`, and abstraction instantiation `(b̃)`), with bound/free names, complement, permutation,
  and bound-name well-formedness `Action.IsWellFormed`.
- `InternalPi.Trace`: finite sequences of actions, with bound/free names, visibility
  (`Trace.IsVisible`), and bound-name freshness `Trace.IsWellFormed` across prefixes and state
  free names.
- `InternalPi.Proc`, `InternalPi.Abs`, `InternalPi.Agent`, `InternalPi.ConstDef`,
  `InternalPi.ConstEnv`: normalized processes, abstractions, agents, and constant environments,
  with `Proc.resList`, `Proc.fn`, `Proc.size`, `Proc.perm`, and `ConstEnv.IsClosed`.
- Fresh-name list and support-fixing permutation existence lemmas over infinite name types.

## Formalization Notes

None.

All results are proved under standard Lean axioms.
-/

public section

namespace InternalPi

universe u v

private theorem list_toFinset_map {α : Type*} {β : Type*} [DecidableEq α] [DecidableEq β]
    (f : α → β) (l : List α) : (l.map f).toFinset = l.toFinset.image f := by
  ext x; simp

/-! ### Actions -/

/-- Labeled transition actions of the polyadic internal π-calculus. -/
inductive Action (Name : Type u) : Type u
  /-- Silent internal transition `τ`. -/ | tau
  /-- Bound input action `a(b̃)`. -/ | inp (subj : Name) (objs : List Name)
  /-- Bound output action `ā(b̃)`. -/ | bout (subj : Name) (objs : List Name)
  /-- Ground abstraction instantiation action `(b̃)`. -/ | abs (objs : List Name)
  deriving DecidableEq

namespace Action

variable {Name : Type u}

/-- An action is visible if it is not the silent action `τ`. -/
def isVisible (μ : Action Name) : Prop := μ ≠ .tau

/-- Definitional expansion of `Action.isVisible`. -/
lemma isVisible_def (μ : Action Name) : μ.isVisible = (μ ≠ .tau) := by rfl

/-- Unfolding lemma for `Action.isVisible`. -/
theorem isVisible_iff (μ : Action Name) : μ.isVisible ↔ μ ≠ .tau := Iff.rfl

@[simp] theorem isVisible_tau : ¬ (Action.tau : Action Name).isVisible := fun h => h rfl

@[simp] theorem isVisible_inp (a : Name) (bs : List Name) : (Action.inp a bs).isVisible :=
  fun h => by cases h

@[simp] theorem isVisible_bout (a : Name) (bs : List Name) : (Action.bout a bs).isVisible :=
  fun h => by cases h

@[simp] theorem isVisible_abs (bs : List Name) : (Action.abs bs).isVisible := fun h => by cases h

/-- Predicate characterizing bound input actions `a(b̃)`. -/
def isInput (μ : Action Name) : Prop := ∃ a bs, μ = .inp a bs

/-- Definitional expansion of `Action.isInput`. -/
lemma isInput_def (μ : Action Name) : μ.isInput = ∃ a bs, μ = .inp a bs := by rfl

/-- Unfolding lemma for `Action.isInput`. -/
theorem isInput_iff (μ : Action Name) : μ.isInput ↔ ∃ a bs, μ = .inp a bs := Iff.rfl

@[simp] theorem isInput_tau : ¬ (Action.tau : Action Name).isInput := by rintro ⟨_, _, h⟩; cases h

@[simp] theorem isInput_inp (a : Name) (bs : List Name) : (Action.inp a bs).isInput := ⟨a, bs, rfl⟩

@[simp] theorem isInput_bout (a : Name) (bs : List Name) : ¬ (Action.bout a bs).isInput := by
  rintro ⟨_, _, h⟩; cases h

@[simp] theorem isInput_abs (bs : List Name) : ¬ (Action.abs bs).isInput := by
  rintro ⟨_, _, h⟩; cases h

/-- Predicate characterizing bound output actions `ā(b̃)`. -/
def isOutput (μ : Action Name) : Prop := ∃ a bs, μ = .bout a bs

/-- Definitional expansion of `Action.isOutput`. -/
lemma isOutput_def (μ : Action Name) : μ.isOutput = ∃ a bs, μ = .bout a bs := by rfl

/-- Unfolding lemma for `Action.isOutput`. -/
theorem isOutput_iff (μ : Action Name) : μ.isOutput ↔ ∃ a bs, μ = .bout a bs := Iff.rfl

@[simp] theorem isOutput_tau : ¬ (Action.tau : Action Name).isOutput := by rintro ⟨_, _, h⟩; cases h

@[simp] theorem isOutput_inp (a : Name) (bs : List Name) : ¬ (Action.inp a bs).isOutput := by
  rintro ⟨_, _, h⟩; cases h

@[simp] theorem isOutput_bout (a : Name) (bs : List Name) : (Action.bout a bs).isOutput :=
  ⟨a, bs, rfl⟩

@[simp] theorem isOutput_abs (bs : List Name) : ¬ (Action.abs bs).isOutput := by
  rintro ⟨_, _, h⟩; cases h

/-- Predicate characterizing input or output actions. -/
def isIO (μ : Action Name) : Prop := μ.isInput ∨ μ.isOutput

/-- Definitional expansion of `Action.isIO`. -/
lemma isIO_def (μ : Action Name) : μ.isIO = (μ.isInput ∨ μ.isOutput) := by rfl

/-- Unfolding lemma for `Action.isIO`. -/
theorem isIO_iff (μ : Action Name) : μ.isIO ↔ μ.isInput ∨ μ.isOutput := Iff.rfl

@[simp] theorem isIO_tau : ¬ (Action.tau : Action Name).isIO := by
  rw [isIO_iff]; rintro (h | h) <;> simp at h

@[simp] theorem isIO_inp (a : Name) (bs : List Name) : (Action.inp a bs).isIO :=
  Or.inl (isInput_inp a bs)

@[simp] theorem isIO_bout (a : Name) (bs : List Name) : (Action.bout a bs).isIO :=
  Or.inr (isOutput_bout a bs)

@[simp] theorem isIO_abs (bs : List Name) : ¬ (Action.abs bs).isIO := by
  rw [isIO_iff]; rintro (h | h) <;> simp at h

/-- Every input or output action is visible. -/
theorem isIO.isVisible {μ : Action Name} (h : μ.isIO) : μ.isVisible := by cases μ <;> simp_all

/-- Bound names of an action. -/
def bn : Action Name → List Name
  | .tau => [] | .inp _ bs => bs | .bout _ bs => bs | .abs bs => bs

/-- Definitional expansion of `Action.bn`. -/
lemma bn_def (μ : Action Name) :
    μ.bn = match μ with
      | .tau => [] | .inp _ bs => bs | .bout _ bs => bs | .abs bs => bs := by cases μ <;> rfl

@[simp] theorem bn_tau : (Action.tau : Action Name).bn = [] := by rfl

@[simp] theorem bn_inp (a : Name) (bs : List Name) : (Action.inp a bs).bn = bs := by rfl

@[simp] theorem bn_bout (a : Name) (bs : List Name) : (Action.bout a bs).bn = bs := by rfl

@[simp] theorem bn_abs (bs : List Name) : (Action.abs bs).bn = bs := by rfl

/-- Free names (the subject, if any) of an action. -/
def fn : Action Name → Finset Name
  | .tau => ∅ | .inp a _ => {a} | .bout a _ => {a} | .abs _ => ∅

/-- Definitional expansion of `Action.fn`. -/
lemma fn_def (μ : Action Name) :
    μ.fn = match μ with
      | .tau => ∅ | .inp a _ => {a} | .bout a _ => {a} | .abs _ => ∅ := by cases μ <;> rfl

@[simp] theorem fn_tau : (Action.tau : Action Name).fn = ∅ := by rfl

@[simp] theorem fn_inp (a : Name) (bs : List Name) : (Action.inp a bs).fn = {a} := by rfl

@[simp] theorem fn_bout (a : Name) (bs : List Name) : (Action.bout a bs).fn = {a} := by rfl

@[simp] theorem fn_abs (bs : List Name) : (Action.abs bs).fn = ∅ := by rfl

/-- All names (free and bound) occurring in an action. -/
def names [DecidableEq Name] (μ : Action Name) : Finset Name := μ.fn ∪ μ.bn.toFinset

/-- Unfolding lemma for `Action.names`. -/
theorem names_def [DecidableEq Name] (μ : Action Name) : μ.names = μ.fn ∪ μ.bn.toFinset := by rfl

@[simp] theorem names_tau [DecidableEq Name] : (Action.tau : Action Name).names = ∅ := by
  simp [names_def]

@[simp] theorem names_inp [DecidableEq Name] (a : Name) (bs : List Name) :
    (Action.inp a bs).names = insert a bs.toFinset := by simp [names_def]

@[simp] theorem names_bout [DecidableEq Name] (a : Name) (bs : List Name) :
    (Action.bout a bs).names = insert a bs.toFinset := by simp [names_def]

@[simp] theorem names_abs [DecidableEq Name] (bs : List Name) :
    (Action.abs bs).names = bs.toFinset := by simp [names_def]

/-- Complementary action swapping bound inputs and bound outputs. -/
def comp : Action Name → Action Name
  | .tau => .tau | .inp a bs => .bout a bs | .bout a bs => .inp a bs | .abs bs => .abs bs

/-- Definitional expansion of `Action.comp`. -/
lemma comp_def (μ : Action Name) :
    μ.comp = match μ with
      | .tau => .tau | .inp a bs => .bout a bs
      | .bout a bs => .inp a bs | .abs bs => .abs bs := by cases μ <;> rfl

@[simp] theorem comp_tau : (Action.tau : Action Name).comp = .tau := by rfl

@[simp] theorem comp_inp (a : Name) (bs : List Name) :
    (Action.inp a bs).comp = .bout a bs := by rfl

@[simp] theorem comp_bout (a : Name) (bs : List Name) :
    (Action.bout a bs).comp = .inp a bs := by rfl

@[simp] theorem comp_abs (bs : List Name) : (Action.abs bs).comp = .abs bs := by rfl

@[simp] theorem comp_comp (μ : Action Name) : μ.comp.comp = μ := by cases μ <;> rfl

@[simp] theorem comp_bn (μ : Action Name) : μ.comp.bn = μ.bn := by cases μ <;> rfl

@[simp] theorem comp_fn (μ : Action Name) : μ.comp.fn = μ.fn := by cases μ <;> rfl

@[simp] theorem comp_names [DecidableEq Name] (μ : Action Name) : μ.comp.names = μ.names := by
  simp [names_def]

@[simp] theorem comp_isVisible (μ : Action Name) : μ.comp.isVisible ↔ μ.isVisible := by
  cases μ <;> simp

@[simp] theorem comp_isInput (μ : Action Name) : μ.comp.isInput ↔ μ.isOutput := by
  cases μ <;> simp

@[simp] theorem comp_isOutput (μ : Action Name) : μ.comp.isOutput ↔ μ.isInput := by
  cases μ <;> simp

@[simp] theorem comp_isIO (μ : Action Name) : μ.comp.isIO ↔ μ.isIO := by cases μ <;> simp

/-- Action of a name permutation on an `Action`. -/
def perm (π : Equiv.Perm Name) : Action Name → Action Name
  | .tau => .tau | .inp a bs => .inp (π a) (bs.map π)
  | .bout a bs => .bout (π a) (bs.map π) | .abs bs => .abs (bs.map π)

/-- Definitional expansion of `Action.perm`. -/
lemma perm_def (π : Equiv.Perm Name) (μ : Action Name) :
    μ.perm π = match μ with
      | .tau => .tau | .inp a bs => .inp (π a) (bs.map π)
      | .bout a bs => .bout (π a) (bs.map π) | .abs bs => .abs (bs.map π) := by
  cases μ <;> rfl

@[simp] theorem perm_tau (π : Equiv.Perm Name) :
    (Action.tau : Action Name).perm π = .tau := by rfl

@[simp] theorem perm_inp (π : Equiv.Perm Name) (a : Name) (bs : List Name) :
    (Action.inp a bs).perm π = .inp (π a) (bs.map π) := by rfl

@[simp] theorem perm_bout (π : Equiv.Perm Name) (a : Name) (bs : List Name) :
    (Action.bout a bs).perm π = .bout (π a) (bs.map π) := by rfl

@[simp] theorem perm_abs (π : Equiv.Perm Name) (bs : List Name) :
    (Action.abs bs).perm π = .abs (bs.map π) := by rfl

@[simp] theorem perm_one (μ : Action Name) : μ.perm 1 = μ := by cases μ <;> simp

/-- Composition law for `Action.perm`. -/
theorem perm_mul (π₁ π₂ : Equiv.Perm Name) (μ : Action Name) :
    (μ.perm π₂).perm π₁ = μ.perm (π₁ * π₂) := by
  cases μ <;> simp [List.map_map, Function.comp_def]

@[simp] theorem perm_inv_perm (π : Equiv.Perm Name) (μ : Action Name) :
    (μ.perm π).perm π⁻¹ = μ := by rw [perm_mul, inv_mul_cancel, perm_one]

@[simp] theorem perm_perm_inv (π : Equiv.Perm Name) (μ : Action Name) :
    (μ.perm π⁻¹).perm π = μ := by rw [perm_mul, mul_inv_cancel, perm_one]

@[simp] theorem perm_comp (π : Equiv.Perm Name) (μ : Action Name) :
    μ.comp.perm π = (μ.perm π).comp := by cases μ <;> rfl

@[simp] theorem perm_bn (π : Equiv.Perm Name) (μ : Action Name) :
    (μ.perm π).bn = μ.bn.map π := by cases μ <;> rfl

@[simp] theorem perm_fn [DecidableEq Name] (π : Equiv.Perm Name) (μ : Action Name) :
    (μ.perm π).fn = μ.fn.image π := by cases μ <;> simp

@[simp] theorem perm_names [DecidableEq Name] (π : Equiv.Perm Name) (μ : Action Name) :
    (μ.perm π).names = μ.names.image π := by
  cases μ <;> simp [Finset.image_insert, list_toFinset_map]

@[simp] theorem perm_isVisible (π : Equiv.Perm Name) (μ : Action Name) :
    (μ.perm π).isVisible ↔ μ.isVisible := by cases μ <;> simp

@[simp] theorem perm_isInput (π : Equiv.Perm Name) (μ : Action Name) :
    (μ.perm π).isInput ↔ μ.isInput := by cases μ <;> simp

@[simp] theorem perm_isOutput (π : Equiv.Perm Name) (μ : Action Name) :
    (μ.perm π).isOutput ↔ μ.isOutput := by cases μ <;> simp

@[simp] theorem perm_isIO (π : Equiv.Perm Name) (μ : Action Name) :
    (μ.perm π).isIO ↔ μ.isIO := by cases μ <;> simp

/-- An action `μ` is well-formed relative to a set `F` of state free names when its bound names
are pairwise distinct, do not occur free in `μ`, and do not belong to `F`. -/
def IsWellFormed [DecidableEq Name] (μ : Action Name) (F : Finset Name) : Prop :=
  μ.bn.Nodup ∧ Disjoint μ.bn.toFinset (μ.fn ∪ F)

/-- Definitional expansion of `Action.IsWellFormed`. -/
lemma isWellFormed_def [DecidableEq Name] (μ : Action Name) (F : Finset Name) :
    μ.IsWellFormed F = (μ.bn.Nodup ∧ Disjoint μ.bn.toFinset (μ.fn ∪ F)) := by rfl

/-- Elementwise unfolding characterization of `Action.IsWellFormed`. -/
theorem isWellFormed_iff [DecidableEq Name] (μ : Action Name) (F : Finset Name) :
    μ.IsWellFormed F ↔ μ.bn.Nodup ∧ ∀ b ∈ μ.bn, b ∉ μ.fn ∧ b ∉ F := by
  rw [isWellFormed_def, Finset.disjoint_left]
  simp only [List.mem_toFinset, Finset.mem_union, not_or]

private lemma isWellFormed_sub_iff [DecidableEq Name] {μ : Action Name} {a : Name}
    {bs : List Name} {F : Finset Name} (hbn : μ.bn = bs) (hfn : μ.fn = {a}) :
    μ.IsWellFormed F ↔ bs.Nodup ∧ a ∉ bs ∧ ∀ b ∈ bs, b ∉ F := by
  rw [isWellFormed_iff, hbn, hfn]; simp only [Finset.mem_singleton]
  exact ⟨fun ⟨hnd, h⟩ => ⟨hnd, fun ha => (h a ha).1 rfl, fun b hb => (h b hb).2⟩,
    fun ⟨hnd, ha, hF⟩ => ⟨hnd, fun b hb => ⟨fun hba => ha (hba ▸ hb), hF b hb⟩⟩⟩

@[simp] theorem isWellFormed_tau [DecidableEq Name] (F : Finset Name) :
    (Action.tau : Action Name).IsWellFormed F := by rw [isWellFormed_iff]; simp

@[simp] theorem isWellFormed_inp [DecidableEq Name] (a : Name) (bs : List Name) (F : Finset Name) :
    (Action.inp a bs).IsWellFormed F ↔ bs.Nodup ∧ a ∉ bs ∧ ∀ b ∈ bs, b ∉ F :=
  isWellFormed_sub_iff (bn_inp a bs) (fn_inp a bs)

@[simp] theorem isWellFormed_bout [DecidableEq Name] (a : Name) (bs : List Name) (F : Finset Name) :
    (Action.bout a bs).IsWellFormed F ↔ bs.Nodup ∧ a ∉ bs ∧ ∀ b ∈ bs, b ∉ F :=
  isWellFormed_sub_iff (bn_bout a bs) (fn_bout a bs)

@[simp] theorem isWellFormed_abs [DecidableEq Name] (bs : List Name) (F : Finset Name) :
    (Action.abs bs).IsWellFormed F ↔ bs.Nodup ∧ ∀ b ∈ bs, b ∉ F := by rw [isWellFormed_iff]; simp

theorem IsWellFormed.nodup [DecidableEq Name] {μ : Action Name} {F : Finset Name}
    (h : μ.IsWellFormed F) : μ.bn.Nodup := ((isWellFormed_iff μ F).mp h).1

theorem IsWellFormed.disjoint [DecidableEq Name] {μ : Action Name} {F : Finset Name}
    (h : μ.IsWellFormed F) : Disjoint μ.bn.toFinset F :=
  Finset.disjoint_left.mpr fun b hb =>
    (((isWellFormed_iff μ F).mp h).2 b (List.mem_toFinset.mp hb)).2

theorem IsWellFormed.disjoint_fn [DecidableEq Name] {μ : Action Name} {F : Finset Name}
    (h : μ.IsWellFormed F) : Disjoint μ.bn.toFinset μ.fn :=
  Finset.disjoint_left.mpr fun b hb =>
    (((isWellFormed_iff μ F).mp h).2 b (List.mem_toFinset.mp hb)).1

theorem IsWellFormed.mono [DecidableEq Name] {μ : Action Name} {F₁ F₂ : Finset Name}
    (hsub : F₁ ⊆ F₂) (h : μ.IsWellFormed F₂) : μ.IsWellFormed F₁ := by
  rw [isWellFormed_iff] at h ⊢
  exact ⟨h.1, fun b hb => ⟨(h.2 b hb).1, fun hb₁ => (h.2 b hb).2 (hsub hb₁)⟩⟩

@[simp] theorem isWellFormed_comp [DecidableEq Name] (μ : Action Name) (F : Finset Name) :
    μ.comp.IsWellFormed F ↔ μ.IsWellFormed F := by simp [isWellFormed_def]

@[simp] theorem isWellFormed_perm [DecidableEq Name] (π : Equiv.Perm Name)
    (μ : Action Name) (F : Finset Name) :
    (μ.perm π).IsWellFormed (F.image π) ↔ μ.IsWellFormed F := by
  rw [isWellFormed_iff, isWellFormed_iff, perm_bn, List.nodup_map_iff π.injective, perm_fn]
  constructor
  · rintro ⟨hnd, h⟩; refine ⟨hnd, fun b hb => ?_⟩
    have h' := h (π b) (List.mem_map_of_mem hb)
    exact ⟨fun hfn => h'.1 (Finset.mem_image_of_mem π hfn),
      fun hF => h'.2 (Finset.mem_image_of_mem π hF)⟩
  · rintro ⟨hnd, h⟩; refine ⟨hnd, fun y hy => ?_⟩
    rcases List.mem_map.mp hy with ⟨b, hb, rfl⟩; have h' := h b hb
    exact ⟨fun hfn => by rcases Finset.mem_image.mp hfn with ⟨x, hx, hxb⟩
                         exact h'.1 (π.injective hxb ▸ hx),
      fun hF => by rcases Finset.mem_image.mp hF with ⟨x, hx, hxb⟩
                   exact h'.2 (π.injective hxb ▸ hx)⟩

end Action

/-! ### Traces and Bound-Name Freshness -/

/-- A trace is a finite sequence of actions. -/
abbrev Trace (Name : Type u) : Type u := List (Action Name)

namespace Trace

variable {Name : Type u}

/-- Concatenated list of bound names occurring along a trace. -/
def bn (s : Trace Name) : List Name := s.flatMap Action.bn

/-- Definitional expansion of `Trace.bn`. -/
lemma bn_def (s : Trace Name) : Trace.bn s = s.flatMap Action.bn := by rfl

@[simp] theorem bn_nil : Trace.bn ([] : Trace Name) = [] := by rfl

@[simp] theorem bn_cons (μ : Action Name) (s : Trace Name) :
    Trace.bn (μ :: s) = μ.bn ++ Trace.bn s := by rfl

@[simp] theorem bn_append (s₁ s₂ : Trace Name) :
    Trace.bn (s₁ ++ s₂) = Trace.bn s₁ ++ Trace.bn s₂ := by simp [bn_def]

@[simp] theorem bn_map_perm (π : Equiv.Perm Name) (s : Trace Name) :
    Trace.bn (s.map (Action.perm π)) = (Trace.bn s).map π := by
  induction s with | nil => rfl | cons μ s ih => simp [ih]

/-- Free names of a trace (actions' free names not bound by earlier actions in the trace). -/
def fn [DecidableEq Name] : Trace Name → Finset Name
  | [] => ∅ | μ :: s => μ.fn ∪ (fn s \ μ.bn.toFinset)

/-- Definitional expansion of `Trace.fn`. -/
lemma fn_def [DecidableEq Name] (s : Trace Name) :
    Trace.fn s = match s with
      | [] => ∅ | μ :: t => μ.fn ∪ (Trace.fn t \ μ.bn.toFinset) := by cases s <;> rfl

@[simp] theorem fn_nil [DecidableEq Name] : Trace.fn ([] : Trace Name) = ∅ := by rfl

@[simp] theorem fn_cons [DecidableEq Name] (μ : Action Name) (s : Trace Name) :
    Trace.fn (μ :: s) = μ.fn ∪ (Trace.fn s \ μ.bn.toFinset) := by rfl

@[simp] theorem fn_map_perm [DecidableEq Name] (π : Equiv.Perm Name) (s : Trace Name) :
    Trace.fn (s.map (Action.perm π)) = (Trace.fn s).image π := by
  induction s with
  | nil => simp
  | cons μ s ih =>
    simp [ih, Finset.image_union, Finset.image_sdiff _ _ π.injective, list_toFinset_map]

/-- All names (free or bound) occurring in a trace. -/
def names [DecidableEq Name] : Trace Name → Finset Name
  | [] => ∅ | μ :: s => μ.names ∪ names s

/-- Definitional expansion of `Trace.names`. -/
lemma names_def [DecidableEq Name] (s : Trace Name) :
    Trace.names s = match s with | [] => ∅ | μ :: t => μ.names ∪ Trace.names t := by
  cases s <;> rfl

@[simp] theorem names_nil [DecidableEq Name] : Trace.names ([] : Trace Name) = ∅ := by rfl

@[simp] theorem names_cons [DecidableEq Name] (μ : Action Name) (s : Trace Name) :
    Trace.names (μ :: s) = μ.names ∪ Trace.names s := by rfl

@[simp] theorem names_append [DecidableEq Name] (s₁ s₂ : Trace Name) :
    Trace.names (s₁ ++ s₂) = Trace.names s₁ ∪ Trace.names s₂ := by
  induction s₁ with | nil => simp | cons μ s₁ ih => simp [ih, Finset.union_assoc]

@[simp] theorem names_map_perm [DecidableEq Name] (π : Equiv.Perm Name) (s : Trace Name) :
    Trace.names (s.map (Action.perm π)) = (Trace.names s).image π := by
  induction s with | nil => simp | cons μ s ih => simp [ih, Finset.image_union]

/-- All names of a trace equal the union of its free names and bound names. -/
theorem names_eq_fn_union_bn [DecidableEq Name] (s : Trace Name) :
    Trace.names s = Trace.fn s ∪ (Trace.bn s).toFinset := by
  induction s with
  | nil => simp
  | cons μ s ih =>
    rw [names_cons, ih, fn_cons, bn_cons, List.toFinset_append, Action.names_def]
    ext x; simp only [Finset.mem_union, Finset.mem_sdiff, List.mem_toFinset]; tauto

/-- A trace is visible when every action in it is visible (non-silent). -/
def IsVisible (s : Trace Name) : Prop := ∀ μ ∈ s, μ.isVisible

/-- Definitional expansion of `Trace.IsVisible`. -/
lemma isVisible_def (s : Trace Name) : Trace.IsVisible s = ∀ μ ∈ s, μ.isVisible := by rfl

/-- Unfolding lemma for `Trace.IsVisible`. -/
theorem isVisible_iff (s : Trace Name) : Trace.IsVisible s ↔ ∀ μ ∈ s, μ.isVisible := Iff.rfl

@[simp] theorem isVisible_nil : Trace.IsVisible ([] : Trace Name) := by intro _ h; cases h

@[simp] theorem isVisible_cons (μ : Action Name) (s : Trace Name) :
    Trace.IsVisible (μ :: s) ↔ μ.isVisible ∧ Trace.IsVisible s := by simp [isVisible_iff]

@[simp] theorem isVisible_append (s₁ s₂ : Trace Name) :
    Trace.IsVisible (s₁ ++ s₂) ↔ Trace.IsVisible s₁ ∧ Trace.IsVisible s₂ := by
  simp [isVisible_iff, or_imp, forall_and]

@[simp] theorem isVisible_map_perm (π : Equiv.Perm Name) (s : Trace Name) :
    Trace.IsVisible (s.map (Action.perm π)) ↔ Trace.IsVisible s := by simp [isVisible_iff]

/-- A trace `s` is well-formed relative to initial free names `F` when every action in `s` is
visible, its bound names are pairwise distinct and disjoint from its own subject, and every bound
name is fresh with respect to `F` and all names occurring in earlier actions of `s`. -/
def IsWellFormed [DecidableEq Name] : Trace Name → Finset Name → Prop
  | [], _ => True
  | μ :: s, F => μ.isVisible ∧ μ.IsWellFormed F ∧ IsWellFormed s (F ∪ μ.names)

/-- Definitional expansion of `Trace.IsWellFormed`. -/
lemma isWellFormed_def [DecidableEq Name] (s : Trace Name) (F : Finset Name) :
    Trace.IsWellFormed s F = match s with
      | [] => True
      | μ :: t => μ.isVisible ∧ μ.IsWellFormed F ∧ Trace.IsWellFormed t (F ∪ μ.names) := by
  cases s <;> rfl

@[simp] theorem isWellFormed_nil [DecidableEq Name] (F : Finset Name) :
    Trace.IsWellFormed ([] : Trace Name) F := by trivial

@[simp] theorem isWellFormed_cons [DecidableEq Name] (μ : Action Name) (s : Trace Name)
    (F : Finset Name) :
    Trace.IsWellFormed (μ :: s) F ↔
      μ.isVisible ∧ μ.IsWellFormed F ∧ Trace.IsWellFormed s (F ∪ μ.names) := by rfl

/-- Singleton characterization of `Trace.IsWellFormed`. -/
theorem isWellFormed_singleton [DecidableEq Name] (μ : Action Name) (F : Finset Name) :
    Trace.IsWellFormed ([μ] : Trace Name) F ↔ μ.isVisible ∧ μ.IsWellFormed F := by simp

@[simp] theorem isWellFormed_append [DecidableEq Name] (s₁ s₂ : Trace Name) (F : Finset Name) :
    Trace.IsWellFormed (s₁ ++ s₂) F ↔
      Trace.IsWellFormed s₁ F ∧ Trace.IsWellFormed s₂ (F ∪ Trace.names s₁) := by
  induction s₁ generalizing F with
  | nil => simp
  | cons μ s₁ ih =>
    simp only [List.cons_append, isWellFormed_cons, names_cons, ih, Finset.union_assoc, and_assoc]

theorem IsWellFormed.mono [DecidableEq Name] {s : Trace Name} {F₁ F₂ : Finset Name}
    (hsub : F₁ ⊆ F₂) (h : Trace.IsWellFormed s F₂) : Trace.IsWellFormed s F₁ := by
  induction s generalizing F₁ F₂ with
  | nil => exact isWellFormed_nil F₁
  | cons μ s ih =>
    rcases (isWellFormed_cons μ s F₂).mp h with ⟨hvis, hμ, hs⟩
    exact (isWellFormed_cons μ s F₁).mpr
      ⟨hvis, hμ.mono hsub, ih (Finset.union_subset_union_left hsub) hs⟩

theorem IsWellFormed.isVisible [DecidableEq Name] {s : Trace Name} {F : Finset Name}
    (h : Trace.IsWellFormed s F) : Trace.IsVisible s := by
  induction s generalizing F with
  | nil => exact isVisible_nil
  | cons μ s ih =>
    rcases (isWellFormed_cons μ s F).mp h with ⟨hvis, _, hs⟩
    exact (isVisible_cons μ s).mpr ⟨hvis, ih hs⟩

theorem IsWellFormed.disjoint_bn [DecidableEq Name] {s : Trace Name} {F : Finset Name}
    (h : Trace.IsWellFormed s F) : Disjoint (Trace.bn s).toFinset F := by
  induction s generalizing F with
  | nil => simp
  | cons μ s ih =>
    rcases (isWellFormed_cons μ s F).mp h with ⟨_, hμ, hs⟩
    rw [bn_cons, List.toFinset_append, Finset.disjoint_union_left]
    exact ⟨hμ.disjoint, (ih hs).mono_right Finset.subset_union_left⟩

theorem IsWellFormed.nodup_bn [DecidableEq Name] {s : Trace Name} {F : Finset Name}
    (h : Trace.IsWellFormed s F) : (Trace.bn s).Nodup := by
  induction s generalizing F with
  | nil => simp
  | cons μ s ih =>
    rcases (isWellFormed_cons μ s F).mp h with ⟨_, hμ, hs⟩
    rw [bn_cons, List.nodup_append]
    refine ⟨hμ.nodup, ih hs, fun a ha b hb hab => ?_⟩
    have hdisj := Finset.disjoint_left.mp (disjoint_bn hs) (List.mem_toFinset.mpr hb)
    exact hdisj (Finset.mem_union_right F
      (hab ▸ Action.names_def μ ▸ Finset.mem_union_right μ.fn (List.mem_toFinset.mpr ha)))

@[simp] theorem isWellFormed_map_perm [DecidableEq Name] (π : Equiv.Perm Name)
    (s : Trace Name) (F : Finset Name) :
    Trace.IsWellFormed (s.map (Action.perm π)) (F.image π) ↔ Trace.IsWellFormed s F := by
  induction s generalizing F with
  | nil => simp
  | cons μ s ih => simp [← Finset.image_union, ih]

end Trace

/-! ### Processes, Abstractions, Agents, and Constant Environments -/

/-- Normalized processes of the polyadic internal π-calculus. -/
inductive Proc (Name : Type u) (Const : Type v) : Type (max u v)
  /-- Inactive process `0`. -/ | nil
  /-- Bound input prefix `a(b̃).P`. -/ | inp (a : Name) (bs : List Name) (P : Proc Name Const)
  /-- Bound output prefix `ā(b̃).P`. -/ | bout (a : Name) (bs : List Name) (P : Proc Name Const)
  /-- Name restriction `(ν a) P`. -/ | res (a : Name) (P : Proc Name Const)
  /-- Parallel composition `P | Q`. -/ | par (P Q : Proc Name Const)
  /-- Replicated input `!a(b̃).P`. -/ | rep (a : Name) (bs : List Name) (P : Proc Name Const)
  /-- Normalized constant application `K⟨ã⟩`. -/ | conApp (k : Const) (args : List Name)
  deriving DecidableEq

/-- Abstractions of the polyadic internal π-calculus. -/
inductive Abs (Name : Type u) (Const : Type v) : Type (max u v)
  /-- Name-parametrized process `(ã) P`. -/ | lam (params : List Name) (body : Proc Name Const)
  /-- Recursive constant `K`. -/ | const (k : Const)
  deriving DecidableEq

/-- Agents of the internal π-calculus are either processes or abstractions. -/
abbrev Agent (Name : Type u) (Const : Type v) : Type (max u v) :=
  Proc Name Const ⊕ Abs Name Const

/-- Defining equation `K ≜ (params) body` of a recursive process constant. -/
@[ext]
structure ConstDef (Name : Type u) (Const : Type v) : Type (max u v) where
  /-- Formal parameter names of the constant. -/ params : List Name
  /-- Body process of the constant. -/ body : Proc Name Const
  deriving DecidableEq

/-- Environment mapping each constant identifier to its defining equation. -/
abbrev ConstEnv (Name : Type u) (Const : Type v) : Type (max u v) :=
  Const → ConstDef Name Const

namespace Proc

variable {Name : Type u} {Const : Type v}

/-- Iterated restriction `(ν c̃) P` over a list of names. -/
def resList : List Name → Proc Name Const → Proc Name Const
  | [], P => P | a :: cs, P => .res a (resList cs P)

/-- Definitional expansion of `Proc.resList`. -/
lemma resList_def (cs : List Name) (P : Proc Name Const) :
    resList cs P = match cs with | [] => P | a :: t => .res a (resList t P) := by
  cases cs <;> rfl

@[simp] theorem resList_nil (P : Proc Name Const) : resList [] P = P := by rfl

@[simp] theorem resList_cons (a : Name) (cs : List Name) (P : Proc Name Const) :
    resList (a :: cs) P = .res a (resList cs P) := by rfl

@[simp] theorem resList_append (cs₁ cs₂ : List Name) (P : Proc Name Const) :
    resList (cs₁ ++ cs₂) P = resList cs₁ (resList cs₂ P) := by
  induction cs₁ with | nil => rfl | cons _ _ ih => simp [ih]

/-- Free names of a process. -/
def fn [DecidableEq Name] : Proc Name Const → Finset Name
  | .nil => ∅
  | .inp a bs P => insert a (P.fn \ bs.toFinset)
  | .bout a bs P => insert a (P.fn \ bs.toFinset)
  | .res a P => P.fn.erase a
  | .par P Q => P.fn ∪ Q.fn
  | .rep a bs P => insert a (P.fn \ bs.toFinset)
  | .conApp _ args => args.toFinset

/-- Definitional expansion of `Proc.fn`. -/
lemma fn_def [DecidableEq Name] (P : Proc Name Const) :
    P.fn = match P with
      | .nil => ∅ | .inp a bs Q => insert a (Q.fn \ bs.toFinset)
      | .bout a bs Q => insert a (Q.fn \ bs.toFinset) | .res a Q => Q.fn.erase a
      | .par Q R => Q.fn ∪ R.fn | .rep a bs Q => insert a (Q.fn \ bs.toFinset)
      | .conApp _ args => args.toFinset := by cases P <;> rfl

@[simp] theorem fn_nil [DecidableEq Name] : (Proc.nil : Proc Name Const).fn = ∅ := by rfl

@[simp] theorem fn_inp [DecidableEq Name] (a : Name) (bs : List Name) (P : Proc Name Const) :
    (Proc.inp a bs P).fn = insert a (P.fn \ bs.toFinset) := by rfl

@[simp] theorem fn_bout [DecidableEq Name] (a : Name) (bs : List Name) (P : Proc Name Const) :
    (Proc.bout a bs P).fn = insert a (P.fn \ bs.toFinset) := by rfl

@[simp] theorem fn_res [DecidableEq Name] (a : Name) (P : Proc Name Const) :
    (Proc.res a P).fn = P.fn.erase a := by rfl

@[simp] theorem fn_par [DecidableEq Name] (P Q : Proc Name Const) :
    (Proc.par P Q).fn = P.fn ∪ Q.fn := by rfl

@[simp] theorem fn_rep [DecidableEq Name] (a : Name) (bs : List Name) (P : Proc Name Const) :
    (Proc.rep a bs P).fn = insert a (P.fn \ bs.toFinset) := by rfl

@[simp] theorem fn_conApp [DecidableEq Name] (k : Const) (args : List Name) :
    (Proc.conApp k args).fn = args.toFinset := by rfl

@[simp] theorem fn_resList [DecidableEq Name] (cs : List Name) (P : Proc Name Const) :
    (resList cs P).fn = P.fn \ cs.toFinset := by
  induction cs with
  | nil => simp
  | cons a cs ih => ext x; simp [ih, and_assoc, and_comm]

/-- Structural size of a process (strictly positive and invariant under name permutation). -/
def size : Proc Name Const → ℕ
  | .nil => 1 | .inp _ _ P => P.size + 1 | .bout _ _ P => P.size + 1
  | .res _ P => P.size + 1 | .par P Q => P.size + Q.size + 1
  | .rep _ _ P => P.size + 1 | .conApp _ _ => 1

/-- Definitional expansion of `Proc.size`. -/
lemma size_def (P : Proc Name Const) :
    P.size = match P with
      | .nil => 1 | .inp _ _ Q => Q.size + 1 | .bout _ _ Q => Q.size + 1
      | .res _ Q => Q.size + 1 | .par Q R => Q.size + R.size + 1
      | .rep _ _ Q => Q.size + 1 | .conApp _ _ => 1 := by cases P <;> rfl

@[simp] theorem size_nil : (Proc.nil : Proc Name Const).size = 1 := by rfl

@[simp] theorem size_inp (a : Name) (bs : List Name) (P : Proc Name Const) :
    (Proc.inp a bs P).size = P.size + 1 := by rfl

@[simp] theorem size_bout (a : Name) (bs : List Name) (P : Proc Name Const) :
    (Proc.bout a bs P).size = P.size + 1 := by rfl

@[simp] theorem size_res (a : Name) (P : Proc Name Const) :
    (Proc.res a P).size = P.size + 1 := by rfl

@[simp] theorem size_par (P Q : Proc Name Const) :
    (Proc.par P Q).size = P.size + Q.size + 1 := by rfl

@[simp] theorem size_rep (a : Name) (bs : List Name) (P : Proc Name Const) :
    (Proc.rep a bs P).size = P.size + 1 := by rfl

@[simp] theorem size_conApp (k : Const) (args : List Name) :
    (Proc.conApp k args).size = 1 := by rfl

/-- Every process has strictly positive structural size. -/
theorem size_pos (P : Proc Name Const) : 0 < P.size := by cases P <;> simp

/-! ### Nominal Permutation Action -/

/-- Structural action of a name permutation on a process. -/
def perm (π : Equiv.Perm Name) : Proc Name Const → Proc Name Const
  | .nil => .nil | .inp a bs P => .inp (π a) (bs.map π) (P.perm π)
  | .bout a bs P => .bout (π a) (bs.map π) (P.perm π)
  | .res a P => .res (π a) (P.perm π) | .par P Q => .par (P.perm π) (Q.perm π)
  | .rep a bs P => .rep (π a) (bs.map π) (P.perm π)
  | .conApp k args => .conApp k (args.map π)

/-- Definitional expansion of `Proc.perm`. -/
lemma perm_def (π : Equiv.Perm Name) (P : Proc Name Const) :
    P.perm π = match P with
      | .nil => .nil | .inp a bs Q => .inp (π a) (bs.map π) (Q.perm π)
      | .bout a bs Q => .bout (π a) (bs.map π) (Q.perm π)
      | .res a Q => .res (π a) (Q.perm π) | .par Q R => .par (Q.perm π) (R.perm π)
      | .rep a bs Q => .rep (π a) (bs.map π) (Q.perm π)
      | .conApp k args => .conApp k (args.map π) := by cases P <;> rfl

@[simp] theorem perm_nil (π : Equiv.Perm Name) :
    (Proc.nil : Proc Name Const).perm π = .nil := by rfl

@[simp] theorem perm_inp (π : Equiv.Perm Name) (a : Name) (bs : List Name) (P : Proc Name Const) :
    (Proc.inp a bs P).perm π = .inp (π a) (bs.map π) (P.perm π) := by rfl

@[simp] theorem perm_bout (π : Equiv.Perm Name) (a : Name) (bs : List Name) (P : Proc Name Const) :
    (Proc.bout a bs P).perm π = .bout (π a) (bs.map π) (P.perm π) := by rfl

@[simp] theorem perm_res (π : Equiv.Perm Name) (a : Name) (P : Proc Name Const) :
    (Proc.res a P).perm π = .res (π a) (P.perm π) := by rfl

@[simp] theorem perm_par (π : Equiv.Perm Name) (P Q : Proc Name Const) :
    (Proc.par P Q).perm π = .par (P.perm π) (Q.perm π) := by rfl

@[simp] theorem perm_rep (π : Equiv.Perm Name) (a : Name) (bs : List Name) (P : Proc Name Const) :
    (Proc.rep a bs P).perm π = .rep (π a) (bs.map π) (P.perm π) := by rfl

@[simp] theorem perm_conApp (π : Equiv.Perm Name) (k : Const) (args : List Name) :
    (Proc.conApp k args).perm π = .conApp k (args.map π) := by rfl

@[simp] theorem perm_one (P : Proc Name Const) : P.perm 1 = P := by induction P <;> simp [*]

/-- Composition law for `Proc.perm`. -/
theorem perm_mul (π₁ π₂ : Equiv.Perm Name) (P : Proc Name Const) :
    (P.perm π₂).perm π₁ = P.perm (π₁ * π₂) := by
  induction P <;> simp [List.map_map, Function.comp_def, *]

@[simp] theorem perm_inv_perm (π : Equiv.Perm Name) (P : Proc Name Const) :
    (P.perm π).perm π⁻¹ = P := by rw [perm_mul, inv_mul_cancel, perm_one]

@[simp] theorem perm_perm_inv (π : Equiv.Perm Name) (P : Proc Name Const) :
    (P.perm π⁻¹).perm π = P := by rw [perm_mul, mul_inv_cancel, perm_one]

@[simp] theorem size_perm (π : Equiv.Perm Name) (P : Proc Name Const) :
    (P.perm π).size = P.size := by induction P <;> simp [*]

@[simp] theorem fn_perm [DecidableEq Name] (π : Equiv.Perm Name) (P : Proc Name Const) :
    (P.perm π).fn = P.fn.image π := by
  induction P with
  | nil => simp
  | inp _ _ _ ih =>
    simp [ih, Finset.image_insert, Finset.image_sdiff _ _ π.injective, list_toFinset_map]
  | bout _ _ _ ih =>
    simp [ih, Finset.image_insert, Finset.image_sdiff _ _ π.injective, list_toFinset_map]
  | res _ _ ih => simp [ih, Finset.image_erase π.injective]
  | par _ _ ihP ihQ => simp [ihP, ihQ, Finset.image_union]
  | rep _ _ _ ih =>
    simp [ih, Finset.image_insert, Finset.image_sdiff _ _ π.injective, list_toFinset_map]
  | conApp _ _ => simp [list_toFinset_map]

@[simp] theorem perm_resList (π : Equiv.Perm Name) (cs : List Name) (P : Proc Name Const) :
    (resList cs P).perm π = resList (cs.map π) (P.perm π) := by
  induction cs with | nil => rfl | cons _ _ ih => simp [ih]

end Proc

section ClosedEnv

variable {Name : Type u} {Const : Type v}

/-- A constant environment is closed if every constant has pairwise distinct parameters and
no free names outside its parameter list. -/
def ConstEnv.IsClosed [DecidableEq Name] (env : ConstEnv Name Const) : Prop :=
  ∀ k, (env k).params.Nodup ∧ (env k).body.fn ⊆ (env k).params.toFinset

/-- Definitional expansion of `ConstEnv.IsClosed`. -/
lemma ConstEnv.isClosed_def [DecidableEq Name] (env : ConstEnv Name Const) :
    env.IsClosed = ∀ k, (env k).params.Nodup ∧ (env k).body.fn ⊆ (env k).params.toFinset := by
  rfl

/-- Unfolding characterization of `ConstEnv.IsClosed`. -/
theorem ConstEnv.isClosed_iff [DecidableEq Name] (env : ConstEnv Name Const) :
    env.IsClosed ↔ ∀ k, (env k).params.Nodup ∧ (env k).body.fn ⊆ (env k).params.toFinset :=
  Iff.rfl

/-- Parameters of any constant in a closed environment are pairwise distinct. -/
theorem ConstEnv.IsClosed.params_nodup [DecidableEq Name] {env : ConstEnv Name Const}
    (h : env.IsClosed) (k : Const) : (env k).params.Nodup := ((ConstEnv.isClosed_iff env).mp h k).1

/-- Free names of a constant body in a closed environment lie in its parameter list. -/
theorem ConstEnv.IsClosed.body_fn_subset [DecidableEq Name] {env : ConstEnv Name Const}
    (h : env.IsClosed) (k : Const) : (env k).body.fn ⊆ (env k).params.toFinset :=
  ((ConstEnv.isClosed_iff env).mp h k).2

end ClosedEnv

/-! ### Fresh Names and Permutations -/

/-- Over an infinite name set, there exists a duplicate-free list of any given length avoiding
a finite set of names. -/
theorem exists_fresh_list {Name : Type u} [Infinite Name] (n : ℕ) (S : Finset Name) :
    ∃ xs : List Name, xs.length = n ∧ xs.Nodup ∧ ∀ x ∈ xs, x ∉ S := by
  classical
  induction n generalizing S with
  | zero => exact ⟨[], rfl, List.nodup_nil, by simp⟩
  | succ n ih =>
    obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset S
    obtain ⟨xs, hlen, hnd, hxs⟩ := ih (insert a S)
    refine ⟨a :: xs, by simp [hlen], List.nodup_cons.mpr
      ⟨fun hmem => hxs a hmem (Finset.mem_insert_self a S), hnd⟩, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact ha
    · exact fun hxS => hxs x hmem (Finset.mem_insert_of_mem hxS)

/-- Given two duplicate-free lists of equal length disjoint from a finite set `S`, there exists
a name permutation mapping the first list to the second while fixing `S` pointwise. -/
theorem exists_perm_map_eq {Name : Type u} {xs ys : List Name} (hlen : xs.length = ys.length)
    (hx : xs.Nodup) (hy : ys.Nodup)
    (S : Finset Name) (hSx : ∀ x ∈ xs, x ∉ S) (hSy : ∀ y ∈ ys, y ∉ S) :
    ∃ π : Equiv.Perm Name, xs.map π = ys ∧ ∀ s ∈ S, π s = s := by
  classical
  suffices h : ∀ (n : ℕ) (xs ys : List Name) (S : Finset Name),
      xs.length = n → ys.length = n → xs.Nodup → ys.Nodup →
      (∀ x ∈ xs, x ∉ S) → (∀ y ∈ ys, y ∉ S) →
      ∃ π : Equiv.Perm Name, xs.map π = ys ∧ ∀ s ∈ S, π s = s from
    h xs.length xs ys S rfl hlen.symm hx hy hSx hSy
  intro n; induction n with
  | zero =>
    intro xs ys S hxs hys _ _ _ _
    cases xs <;> cases ys <;> simp at hxs hys
    exact ⟨1, rfl, fun _ _ => rfl⟩
  | succ n ih =>
    intro xs ys S hxs hys hx hy hSx hSy
    rcases xs with _ | ⟨x, xs⟩; · simp at hxs
    rcases ys with _ | ⟨y, ys⟩; · simp at hys
    rw [List.nodup_cons] at hx hy
    let σ : Equiv.Perm Name := Equiv.swap x y
    have hσS : ∀ s ∈ S, σ s = s := fun s hs => Equiv.swap_apply_of_ne_of_ne
      (fun h => hSx x (by simp) (h ▸ hs)) (fun h => hSy y (by simp) (h ▸ hs))
    have hxs'_disj : ∀ z ∈ xs.map σ, z ∉ insert y S := by
      intro z hz; rw [List.mem_map] at hz; rcases hz with ⟨w, hw, rfl⟩
      rw [Finset.mem_insert]; rintro (hwy | hwS)
      · exact hx.1 (σ.injective (by simpa [σ] using hwy : σ w = σ x) ▸ hw)
      · exact hSx w (by simp [hw]) (σ.injective (hσS (σ w) hwS) ▸ hwS)
    have hys_disj : ∀ z ∈ ys, z ∉ insert y S := by
      intro z hz; rw [Finset.mem_insert]; rintro (rfl | hzS)
      · exact hy.1 hz
      · exact hSy z (by simp [hz]) hzS
    obtain ⟨τ, hτmap, hτfix⟩ := ih (xs.map σ) ys (insert y S)
      (by simpa using hxs) (by simpa using hys) (hx.2.map σ.injective) hy.2 hxs'_disj hys_disj
    refine ⟨τ * σ, ?_, fun s hs => ?_⟩
    · simp only [List.map_cons, Equiv.Perm.coe_mul, Function.comp_apply]
      rw [show τ (σ x) = y by simpa [σ] using hτfix y (Finset.mem_insert_self y S),
        show xs.map (⇑τ ∘ ⇑σ) = ys by simpa [List.map_map] using hτmap]
    · simp only [Equiv.Perm.coe_mul, Function.comp_apply, hσS s hs]
      exact hτfix s (Finset.mem_insert_of_mem hs)

/-- Over an infinite name set, any duplicate-free list disjoint from `S` can be moved outside `T`
by a permutation fixing `S` pointwise. -/
theorem exists_perm_fix_finset_disjoint {Name : Type u} [Infinite Name]
    (S T : Finset Name) {xs : List Name} (hx : xs.Nodup) (hSx : ∀ x ∈ xs, x ∉ S) :
    ∃ π : Equiv.Perm Name, (∀ s ∈ S, π s = s) ∧ ∀ x ∈ xs, π x ∉ T := by
  classical
  obtain ⟨ys, hlen, hy, hST⟩ := exists_fresh_list xs.length (S ∪ T)
  obtain ⟨π, hmap, hfix⟩ := exists_perm_map_eq hlen.symm hx hy S hSx
    (fun y hy' hyS => hST y hy' (Finset.mem_union_left T hyS))
  exact ⟨π, hfix, fun x hx' hxT =>
    hST (π x) (hmap ▸ List.mem_map_of_mem hx') (Finset.mem_union_right S hxT)⟩

end InternalPi

end
