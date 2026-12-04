module

public import PaperLib.ModelTheory.FiniteModelTheory.UniversalModel

import Mathlib.Tactic.FinCases

/-!
# Instance Cliquewidth of Relational Instances

This module formalizes **instance cliquewidth**
(`RelModelTheory.InstanceCliqueWidth.instanceCliqueWidth`) for relational instances over arbitrary
signatures and constant types using unary vertex-coloring tree expressions (`const`, `star`,
`oplus`, `recolor`, `add`, and `void`).

## Main declarations

- `RelModelTheory.InstanceCliqueWidth.CwDecorator`: tree decorators for unary-color cliquewidth
  expressions over finite color set `Cols`, constants `C`, and signature `sig`.
- `RelModelTheory.InstanceCliqueWidth.CwDecoratedTree`,
  `RelModelTheory.InstanceCliqueWidth.CwDecoratedTree.IsPseudoleaf`,
  `RelModelTheory.InstanceCliqueWidth.CwDecoratedTree.IsUnaryOp`,
  `RelModelTheory.InstanceCliqueWidth.CwDecoratedTree.IsWellDecorated`: decorated expression trees
  and well-decoration conditions.
- `RelModelTheory.InstanceCliqueWidth.CwDecoratedTree.ent`,
  `RelModelTheory.InstanceCliqueWidth.CwCol`,
  `RelModelTheory.InstanceCliqueWidth.CwCol.mem_ent`,
  `RelModelTheory.InstanceCliqueWidth.CwDecoratedTree.atomsAt`,
  `RelModelTheory.InstanceCliqueWidth.CwDecoratedTree.toInstanceAt`,
  `RelModelTheory.InstanceCliqueWidth.CwDecoratedTree.toInstance`,
  `RelModelTheory.InstanceCliqueWidth.CwDecoratedTree.toInstance_isCountable`:
  upward inductive unary-color semantics and represented relational instance.
- `RelModelTheory.InstanceCliqueWidth.HasInstanceCliqueWidthLe`,
  `RelModelTheory.InstanceCliqueWidth.instanceCliqueWidth`,
  `RelModelTheory.InstanceCliqueWidth.instanceCliqueWidth_le_iff`,
  `RelModelTheory.InstanceCliqueWidth.instanceCliqueWidth_lt_top_iff`,
  `RelModelTheory.InstanceCliqueWidth.isomorphic_instanceCliqueWidth_eq`,
  `RelModelTheory.InstanceCliqueWidth.instanceCliqueWidth_singletonDatabase_le_two`,
  `RelModelTheory.InstanceCliqueWidth.instanceCliqueWidth_singletonDatabase_eq_two`: instance
  cliquewidth measure, isomorphism invariance, and exact value `2` on the singleton database
  witness.
-/

public section

namespace RelModelTheory.InstanceCliqueWidth

open PaperLib.RelModelTheory

universe u v w w₁ w₂

/-! ### 1. Cliquewidth Decorators and Well-Decorated Expression Trees -/

section CwTrees

/-- Tree decorators for instance cliquewidth expressions over unary color set `Cols`, constants
`C`, and relational signature `sig`. -/
inductive CwDecorator (Cols : Type) (C : Type v) (sig : RelSignature.{u}) : Type (max u v)
  /-- Pseudoleaf introducing constant `c` with color `κ`. -/
  | const (c : C) (κ : Cols) : CwDecorator Cols C sig
  /-- Pseudoleaf introducing a fresh null named by the tree node with color `κ`. -/
  | star (κ : Cols) : CwDecorator Cols C sig
  /-- Binary disjoint union of the left and right child subtrees. -/
  | oplus : CwDecorator Cols C sig
  /-- Unary operator recoloring all `κ`-colored elements in the left child to `μ`. -/
  | recolor (κ μ : Cols) : CwDecorator Cols C sig
  /-- Unary operator adding all `pred`-atoms whose `i`-th entry has color `ks i`. -/
  | add (pred : sig.Pred) (ks : Fin (sig.arity pred) → Cols) : CwDecorator Cols C sig
  /-- Unused / empty node marker. -/
  | void : CwDecorator Cols C sig

/-- A cliquewidth-decorated binary tree assigns at most one non-`void` `CwDecorator` to each node
`s : List Bool`. -/
@[ext]
structure CwDecoratedTree (Cols : Type) [Fintype Cols] [DecidableEq Cols]
    (C : Type v) (sig : RelSignature.{u}) : Type (max u v) where
  /-- Decorator assigned to each binary tree address `s : List Bool`. -/
  dec : List Bool → CwDecorator Cols C sig

namespace CwDecoratedTree

variable {Cols : Type} [Fintype Cols] [DecidableEq Cols] {C : Type v} {sig : RelSignature.{u}}

/-- A node `s` is a *pseudoleaf* of `T` if it carries `const c κ` or `star κ`. -/
def IsPseudoleaf (T : CwDecoratedTree Cols C sig) (s : List Bool) : Prop :=
  (∃ (c : C) (κ : Cols), T.dec s = .const c κ) ∨ (∃ κ : Cols, T.dec s = .star κ)

/-- Definitional unfolding of `CwDecoratedTree.IsPseudoleaf`. -/
theorem isPseudoleaf_def (T : CwDecoratedTree Cols C sig) (s : List Bool) :
    T.IsPseudoleaf s =
      ((∃ (c : C) (κ : Cols), T.dec s = .const c κ) ∨ (∃ κ : Cols, T.dec s = .star κ)) := by rfl

/-- Characterization of `CwDecoratedTree.IsPseudoleaf`. -/
@[simp, grind =]
theorem isPseudoleaf_iff {T : CwDecoratedTree Cols C sig} {s : List Bool} :
    T.IsPseudoleaf s ↔
      (∃ (c : C) (κ : Cols), T.dec s = .const c κ) ∨ (∃ κ : Cols, T.dec s = .star κ) :=
  Iff.rfl

/-- A node `s` carries a unary cliquewidth operator (`recolor` or `add`). -/
def IsUnaryOp (T : CwDecoratedTree Cols C sig) (s : List Bool) : Prop :=
  (∃ κ μ : Cols, T.dec s = .recolor κ μ) ∨
    (∃ (P : sig.Pred) (ks : Fin (sig.arity P) → Cols), T.dec s = .add P ks)

/-- Definitional unfolding of `CwDecoratedTree.IsUnaryOp`. -/
theorem isUnaryOp_def (T : CwDecoratedTree Cols C sig) (s : List Bool) :
    T.IsUnaryOp s =
      ((∃ κ μ : Cols, T.dec s = .recolor κ μ) ∨
        (∃ (P : sig.Pred) (ks : Fin (sig.arity P) → Cols), T.dec s = .add P ks)) := by rfl

/-- Characterization of `CwDecoratedTree.IsUnaryOp`. -/
@[simp, grind =]
theorem isUnaryOp_iff {T : CwDecoratedTree Cols C sig} {s : List Bool} :
    T.IsUnaryOp s ↔
      (∃ κ μ : Cols, T.dec s = .recolor κ μ) ∨
        (∃ (P : sig.Pred) (ks : Fin (sig.arity P) → Cols), T.dec s = .add P ks) := Iff.rfl

/-- A cliquewidth-decorated tree `T` is *well-decorated* if:
1. proper descendants of pseudoleaves are `void`;
2. right subtrees (`s ++ [true] ++ s'`) of unary operators are `void`;
3. proper descendants of `void` nodes are `void`;
4. each constant `c : C` appears at most once globally. -/
def IsWellDecorated (T : CwDecoratedTree Cols C sig) : Prop :=
  (∀ s, T.IsPseudoleaf s → ∀ s' : List Bool, s' ≠ [] → T.dec (s ++ s') = .void) ∧
    (∀ s, T.IsUnaryOp s → ∀ s' : List Bool, T.dec (s ++ [true] ++ s') = .void) ∧
    (∀ s, T.dec s = .void → ∀ s' : List Bool, s' ≠ [] → T.dec (s ++ s') = .void) ∧
    (∀ (c : C) (s₁ s₂ : List Bool) (κ₁ κ₂ : Cols),
      T.dec s₁ = .const c κ₁ → T.dec s₂ = .const c κ₂ → s₁ = s₂)

/-- Definitional unfolding of `CwDecoratedTree.IsWellDecorated`. -/
theorem isWellDecorated_def (T : CwDecoratedTree Cols C sig) :
    T.IsWellDecorated =
      ((∀ s, T.IsPseudoleaf s → ∀ s' : List Bool, s' ≠ [] → T.dec (s ++ s') = .void) ∧
        (∀ s, T.IsUnaryOp s → ∀ s' : List Bool, T.dec (s ++ [true] ++ s') = .void) ∧
        (∀ s, T.dec s = .void → ∀ s' : List Bool, s' ≠ [] → T.dec (s ++ s') = .void) ∧
        (∀ (c : C) (s₁ s₂ : List Bool) (κ₁ κ₂ : Cols),
          T.dec s₁ = .const c κ₁ → T.dec s₂ = .const c κ₂ → s₁ = s₂)) := by rfl

/-- Characterization of `CwDecoratedTree.IsWellDecorated`. -/
@[simp, grind =]
theorem isWellDecorated_iff {T : CwDecoratedTree Cols C sig} :
    T.IsWellDecorated ↔
      (∀ s, T.IsPseudoleaf s → ∀ s' : List Bool, s' ≠ [] → T.dec (s ++ s') = .void) ∧
        (∀ s, T.IsUnaryOp s → ∀ s' : List Bool, T.dec (s ++ [true] ++ s') = .void) ∧
        (∀ s, T.dec s = .void → ∀ s' : List Bool, s' ≠ [] → T.dec (s ++ s') = .void) ∧
        (∀ (c : C) (s₁ s₂ : List Bool) (κ₁ κ₂ : Cols),
          T.dec s₁ = .const c κ₁ → T.dec s₂ = .const c κ₂ → s₁ = s₂) := Iff.rfl

/-- Each constant appears at most once globally in a well-decorated cliquewidth tree. -/
theorem IsWellDecorated.const_unique_node {T : CwDecoratedTree Cols C sig} (hT : T.IsWellDecorated)
    {c : C} {s₁ s₂ : List Bool} {κ₁ κ₂ : Cols}
    (h₁ : T.dec s₁ = .const c κ₁) (h₂ : T.dec s₂ = .const c κ₂) :
    s₁ = s₂ :=
  hT.2.2.2 c s₁ s₂ κ₁ κ₂ h₁ h₂

end CwDecoratedTree

end CwTrees

/-! ### 2. Inductive Unary Coloring and Represented Relational Instance -/

section Semantics

variable {Cols : Type} [Fintype Cols] [DecidableEq Cols] {C : Type v} {sig : RelSignature.{u}}

namespace CwDecoratedTree

/-- The set of entities (`C ⊕ List Bool`) introduced in the subtree of `T` rooted at `s`. -/
def ent (T : CwDecoratedTree Cols C sig) (s : List Bool) : Set (C ⊕ List Bool) :=
  {t | (∃ (s' : List Bool) (κ : Cols), t = Sum.inr (s ++ s') ∧ T.dec (s ++ s') = .star κ) ∨
    (∃ (c : C) (s' : List Bool) (κ : Cols), t = Sum.inl c ∧ T.dec (s ++ s') = .const c κ)}

/-- Definitional unfolding of `CwDecoratedTree.ent`. -/
theorem ent_def (T : CwDecoratedTree Cols C sig) (s : List Bool) :
    T.ent s =
      {t | (∃ (s' : List Bool) (κ : Cols), t = Sum.inr (s ++ s') ∧ T.dec (s ++ s') = .star κ) ∨
        (∃ (c : C) (s' : List Bool) (κ : Cols),
          t = Sum.inl c ∧ T.dec (s ++ s') = .const c κ)} := by rfl

/-- Membership characterization for `CwDecoratedTree.ent`. -/
@[simp, grind =]
theorem mem_ent_iff {T : CwDecoratedTree Cols C sig} {s : List Bool} {t : C ⊕ List Bool} :
    t ∈ T.ent s ↔
      (∃ (s' : List Bool) (κ : Cols), t = Sum.inr (s ++ s') ∧ T.dec (s ++ s') = .star κ) ∨
        (∃ (c : C) (s' : List Bool) (κ : Cols),
          t = Sum.inl c ∧ T.dec (s ++ s') = .const c κ) := Iff.rfl

/-- Entities of a descendant subtree `s ++ s'` belong to `T.ent s`. -/
theorem ent_append_subset (T : CwDecoratedTree Cols C sig) (s s' : List Bool) :
    T.ent (s ++ s') ⊆ T.ent s := by
  rintro t (⟨s'', κ, rfl, h⟩ | ⟨c, s'', κ, rfl, h⟩)
  · left
    exact ⟨s' ++ s'', κ, by rw [List.append_assoc], by simpa [List.append_assoc] using h⟩
  · right
    exact ⟨c, s' ++ s'', κ, rfl, by simpa [List.append_assoc] using h⟩

end CwDecoratedTree

/-- Upward inductive unary coloring semantics `CwCol T s κ t`: term `t : C ⊕ List Bool` carries
unary color `κ : Cols` at node `s` of cliquewidth expression tree `T`. -/
inductive CwCol (T : CwDecoratedTree Cols C sig) : List Bool → Cols → C ⊕ List Bool → Prop
  | constLeaf {s : List Bool} {c : C} {κ : Cols} (h : T.dec s = .const c κ) :
      CwCol T s κ (Sum.inl c)
  | starLeaf {s : List Bool} {κ : Cols} (h : T.dec s = .star κ) :
      CwCol T s κ (Sum.inr s)
  | oplusLeft {s : List Bool} {κ : Cols} {t : C ⊕ List Bool} (h : T.dec s = .oplus)
      (ht : CwCol T (s ++ [false]) κ t) :
      CwCol T s κ t
  | oplusRight {s : List Bool} {κ : Cols} {t : C ⊕ List Bool} (h : T.dec s = .oplus)
      (ht : CwCol T (s ++ [true]) κ t) :
      CwCol T s κ t
  | recolorHit {s : List Bool} {κ μ : Cols} {t : C ⊕ List Bool} (h : T.dec s = .recolor κ μ)
      (ht : CwCol T (s ++ [false]) κ t) :
      CwCol T s μ t
  | recolorKeep {s : List Bool} {κ μ ν : Cols} {t : C ⊕ List Bool} (h : T.dec s = .recolor κ μ)
      (hne : ν ≠ κ) (ht : CwCol T (s ++ [false]) ν t) :
      CwCol T s ν t
  | addProp {s : List Bool} {P : sig.Pred} {ks : Fin (sig.arity P) → Cols} {ν : Cols}
      {t : C ⊕ List Bool} (h : T.dec s = .add P ks) (ht : CwCol T (s ++ [false]) ν t) :
      CwCol T s ν t

namespace CwCol

/-- Every colored term at node `s` belongs to the entity set `T.ent s`. -/
theorem mem_ent {T : CwDecoratedTree Cols C sig} {s : List Bool} {κ : Cols}
    {t : C ⊕ List Bool} (h : CwCol T s κ t) : t ∈ T.ent s := by
  induction h with
  | @constLeaf s c κ hdec =>
    right
    exact ⟨c, [], κ, rfl, by simpa using hdec⟩
  | @starLeaf s κ hdec =>
    left
    exact ⟨[], κ, by simp, by simpa using hdec⟩
  | @oplusLeft s _ _ _ _ ih =>
    exact T.ent_append_subset s [false] ih
  | @oplusRight s _ _ _ _ ih =>
    exact T.ent_append_subset s [true] ih
  | @recolorHit s _ _ _ _ _ ih =>
    exact T.ent_append_subset s [false] ih
  | @recolorKeep s _ _ _ _ _ _ _ ih =>
    exact T.ent_append_subset s [false] ih
  | @addProp s _ _ _ _ _ _ ih =>
    exact T.ent_append_subset s [false] ih

end CwCol

namespace CwDecoratedTree

/-- The set of `sig`-atoms generated at node `s` of `T` via an `add` instruction. -/
def atomsAt (T : CwDecoratedTree Cols C sig) (s : List Bool) : Set (RelAtom sig (C ⊕ List Bool)) :=
  {a | ∃ ks : Fin (sig.arity a.pred) → Cols,
    T.dec s = .add a.pred ks ∧
      ∀ i : Fin (sig.arity a.pred), CwCol T (s ++ [false]) (ks i) (a.args i)}

/-- Definitional unfolding of `CwDecoratedTree.atomsAt`. -/
theorem atomsAt_def (T : CwDecoratedTree Cols C sig) (s : List Bool) :
    T.atomsAt s =
      {a | ∃ ks : Fin (sig.arity a.pred) → Cols,
        T.dec s = .add a.pred ks ∧
          ∀ i : Fin (sig.arity a.pred), CwCol T (s ++ [false]) (ks i) (a.args i)} := by rfl

/-- Membership characterization for `CwDecoratedTree.atomsAt`. -/
@[simp]
theorem mem_atomsAt_iff {T : CwDecoratedTree Cols C sig} {s : List Bool}
    {a : RelAtom sig (C ⊕ List Bool)} :
    a ∈ T.atomsAt s ↔
      ∃ ks : Fin (sig.arity a.pred) → Cols,
        T.dec s = .add a.pred ks ∧
          ∀ i : Fin (sig.arity a.pred), CwCol T (s ++ [false]) (ks i) (a.args i) := Iff.rfl

/-- Every argument of an atom in `T.atomsAt s` belongs to `T.ent s`. -/
theorem mem_ent_of_mem_atomsAt {T : CwDecoratedTree Cols C sig} {s : List Bool}
    {a : RelAtom sig (C ⊕ List Bool)} (ha : a ∈ T.atomsAt s) (i : Fin (sig.arity a.pred)) :
    a.args i ∈ T.ent s := by
  rcases ha with ⟨ks, _, hargs⟩
  exact T.ent_append_subset s [false] (hargs i).mem_ent

/-- The relational instance represented by the subtree of `T` rooted at `s`. -/
def toInstanceAt (T : CwDecoratedTree Cols C sig) (s : List Bool) :
    RelInstance sig C (List Bool) where
  facts := ⋃ s' : List Bool, T.atomsAt (s ++ s')
  domain := T.ent s
  mem_domain_of_mem_facts ha i := by
    rcases Set.mem_iUnion.mp ha with ⟨s', hs'⟩
    exact T.ent_append_subset s s' (T.mem_ent_of_mem_atomsAt hs' i)

/-- Definitional unfolding of `CwDecoratedTree.toInstanceAt`. -/
theorem toInstanceAt_def (T : CwDecoratedTree Cols C sig) (s : List Bool) :
    T.toInstanceAt s =
      { facts := ⋃ s' : List Bool, T.atomsAt (s ++ s')
        domain := T.ent s
        mem_domain_of_mem_facts := fun ha i ↦ by
          rcases Set.mem_iUnion.mp ha with ⟨s', hs'⟩
          exact T.ent_append_subset s s' (T.mem_ent_of_mem_atomsAt hs' i) } := by rfl

/-- Domain of `T.toInstanceAt s` equals `T.ent s`. -/
@[simp, grind =]
theorem toInstanceAt_domain (T : CwDecoratedTree Cols C sig) (s : List Bool) :
    (T.toInstanceAt s).domain = T.ent s := by rfl

/-- Facts of `T.toInstanceAt s` equal `⋃ s', T.atomsAt (s ++ s')`. -/
@[simp, grind =]
theorem toInstanceAt_facts (T : CwDecoratedTree Cols C sig) (s : List Bool) :
    (T.toInstanceAt s).facts = ⋃ s' : List Bool, T.atomsAt (s ++ s') := by rfl

/-- The relational instance represented at the root `[]` of `T`. -/
def toInstance (T : CwDecoratedTree Cols C sig) : RelInstance sig C (List Bool) :=
  T.toInstanceAt []

/-- Definitional unfolding of `CwDecoratedTree.toInstance`. -/
theorem toInstance_def (T : CwDecoratedTree Cols C sig) :
    T.toInstance = T.toInstanceAt [] := by rfl

/-- Domain of `T.toInstance` equals `T.ent []`. -/
@[simp, grind =]
theorem toInstance_domain (T : CwDecoratedTree Cols C sig) :
    T.toInstance.domain = T.ent [] := by rfl

/-- Fact membership in `T.toInstance`. -/
@[simp]
theorem mem_toInstance_facts_iff (T : CwDecoratedTree Cols C sig)
    {a : RelAtom sig (C ⊕ List Bool)} :
    a ∈ T.toInstance.facts ↔ ∃ s : List Bool, a ∈ T.atomsAt s := by
  rw [toInstance_def, toInstanceAt_facts, Set.mem_iUnion]
  simp only [List.nil_append]

/-- Every cliquewidth tree represents a countable relational instance. -/
theorem toInstance_isCountable (T : CwDecoratedTree Cols C sig) :
    T.toInstance.IsCountable := by
  classical
  have hconst_mem : ∀ c : C, Sum.inl c ∈ T.toInstance.domain →
      ∃ (s : List Bool) (κ : Cols), T.dec s = .const c κ := by
    intro c hc
    rw [toInstance_domain, mem_ent_iff] at hc
    rcases hc with ⟨_, _, hEq, _⟩ | ⟨c', s', κ, hEq, hc'⟩
    · cases hEq
    · cases hEq
      exact ⟨s', κ, by simpa using hc'⟩
  have hstar_mem : ∀ s : List Bool, Sum.inr s ∈ T.toInstance.domain →
      ∃ κ : Cols, T.dec s = .star κ := by
    intro s hs
    rw [toInstance_domain, mem_ent_iff] at hs
    rcases hs with ⟨s', κ, hEq, hs'⟩ | ⟨_, _, _, hEq, _⟩
    · simp only [List.nil_append] at hEq
      cases hEq
      exact ⟨κ, by simpa using hs'⟩
    · cases hEq
  let f : T.toInstance.domain → List Bool
    | ⟨Sum.inr s, _⟩ => s
    | ⟨Sum.inl c, hc⟩ => (hconst_mem c hc).choose
  have hinj : Function.Injective f := by
    rintro ⟨t₁, h₁⟩ ⟨t₂, h₂⟩ heq
    rcases t₁ with c₁ | s₁ <;> rcases t₂ with c₂ | s₂
    · obtain ⟨κ₁, hs₁⟩ := (hconst_mem c₁ h₁).choose_spec
      obtain ⟨κ₂, hs₂⟩ := (hconst_mem c₂ h₂).choose_spec
      have hsame : (hconst_mem c₁ h₁).choose = (hconst_mem c₂ h₂).choose := heq
      rw [hsame, hs₂] at hs₁
      cases hs₁
      rfl
    · obtain ⟨κ₁, hs₁⟩ := (hconst_mem c₁ h₁).choose_spec
      obtain ⟨κ₂, hs₂⟩ := hstar_mem s₂ h₂
      have hsame : (hconst_mem c₁ h₁).choose = s₂ := heq
      rw [hsame, hs₂] at hs₁
      cases hs₁
    · obtain ⟨κ₁, hs₁⟩ := hstar_mem s₁ h₁
      obtain ⟨κ₂, hs₂⟩ := (hconst_mem c₂ h₂).choose_spec
      have hsame : s₁ = (hconst_mem c₂ h₂).choose := heq
      rw [← hsame, hs₁] at hs₂
      cases hs₂
    · have hs : s₁ = s₂ := heq
      subst hs
      rfl
  exact (@Set.countable_coe_iff _ T.toInstance.domain).mp hinj.countable

end CwDecoratedTree

end Semantics

/-! ### 3. Instance Cliquewidth Measure and Non-Vacuity Witness -/

section WidthAndWitness

/-- An instance `I` has *instance cliquewidth at most `k`* if there exist a finite color set `Cols`
of cardinality at most `k` and a well-decorated cliquewidth tree `T` representing an instance
isomorphic to `I`. -/
def HasInstanceCliqueWidthLe {sig : RelSignature.{u}} {C : Type v} {N : Type w}
    (I : RelInstance sig C N) (k : ℕ) : Prop :=
  ∃ (Cols : Type) (_ : Fintype Cols) (_ : DecidableEq Cols)
    (T : CwDecoratedTree Cols C sig),
    T.IsWellDecorated ∧ I.Isomorphic T.toInstance ∧ Fintype.card Cols ≤ k

/-- Definitional unfolding of `HasInstanceCliqueWidthLe`. -/
theorem hasInstanceCliqueWidthLe_def {sig : RelSignature.{u}} {C : Type v} {N : Type w}
    (I : RelInstance sig C N) (k : ℕ) :
    HasInstanceCliqueWidthLe I k =
      (∃ (Cols : Type) (_ : Fintype Cols) (_ : DecidableEq Cols)
        (T : CwDecoratedTree Cols C sig),
        T.IsWellDecorated ∧ I.Isomorphic T.toInstance ∧ Fintype.card Cols ≤ k) := by rfl

/-- Characterization of `HasInstanceCliqueWidthLe`. -/
@[simp, grind =]
theorem hasInstanceCliqueWidthLe_iff {sig : RelSignature.{u}} {C : Type v} {N : Type w}
    {I : RelInstance sig C N} {k : ℕ} :
    HasInstanceCliqueWidthLe I k ↔
      ∃ (Cols : Type) (_ : Fintype Cols) (_ : DecidableEq Cols)
        (T : CwDecoratedTree Cols C sig),
        T.IsWellDecorated ∧ I.Isomorphic T.toInstance ∧ Fintype.card Cols ≤ k := Iff.rfl

/-- The *instance cliquewidth* of a relational instance `I`, defined as the infimum of
`Fintype.card Cols` over all well-decorated cliquewidth trees representing an instance isomorphic to
`I` (and `⊤` if none exists). -/
noncomputable def instanceCliqueWidth (sig : RelSignature.{u}) (C : Type v) :
    WidthMeasure.{u, v, w} sig C :=
  fun I ↦ ⨅ (Cols : Type) (_ : Fintype Cols) (_ : DecidableEq Cols)
    (T : CwDecoratedTree Cols C sig) (_ : T.IsWellDecorated) (_ : I.Isomorphic T.toInstance),
    (Fintype.card Cols : ℕ∞)

/-- Definitional unfolding of `instanceCliqueWidth`. -/
theorem instanceCliqueWidth_def (sig : RelSignature.{u}) (C : Type v) :
    @instanceCliqueWidth.{u, v, w} sig C =
      fun {N : Type w} (I : RelInstance sig C N) ↦
        ⨅ (Cols : Type) (_ : Fintype Cols) (_ : DecidableEq Cols)
          (T : CwDecoratedTree Cols C sig) (_ : T.IsWellDecorated)
          (_ : I.Isomorphic T.toInstance), (Fintype.card Cols : ℕ∞) := by rfl

/-- Any well-decorated cliquewidth representation with at most `k` colors bounds
`instanceCliqueWidth` by `k`. -/
theorem instanceCliqueWidth_le_of_exists {sig : RelSignature.{u}} {C : Type v} {N : Type w}
    {I : RelInstance sig C N} {k : ℕ} (h : HasInstanceCliqueWidthLe I k) :
    instanceCliqueWidth sig C I ≤ k := by
  rcases h with ⟨Cols, instF, instD, T, hT, hiso, hcard⟩
  refine iInf_le_of_le Cols (iInf_le_of_le instF (iInf_le_of_le instD
    (iInf_le_of_le T (iInf_le_of_le hT (iInf_le_of_le hiso ?_)))))
  exact Nat.cast_le.mpr hcard

/-- Characterization of `instanceCliqueWidth sig C I ≤ k` for natural numbers `k`. -/
theorem instanceCliqueWidth_le_iff {sig : RelSignature.{u}} {C : Type v} {N : Type w}
    {I : RelInstance sig C N} {k : ℕ} :
    instanceCliqueWidth sig C I ≤ k ↔ HasInstanceCliqueWidthLe I k := by
  constructor
  · intro hle
    by_contra hno
    have hgt : ∀ (Cols : Type) (_ : Fintype Cols) (_ : DecidableEq Cols)
        (T : CwDecoratedTree Cols C sig),
        T.IsWellDecorated → I.Isomorphic T.toInstance →
        ((k : ℕ∞) + 1) ≤ (Fintype.card Cols : ℕ∞) := by
      intro Cols instF instD T hT hiso
      have hcard_gt : k < Fintype.card Cols := by
        by_contra hle'
        exact hno ⟨Cols, instF, instD, T, hT, hiso, Nat.le_of_not_lt hle'⟩
      exact_mod_cast hcard_gt
    have hk1 : ((k : ℕ∞) + 1) ≤ instanceCliqueWidth sig C I :=
      le_iInf fun Cols ↦ le_iInf fun instF ↦ le_iInf fun instD ↦ le_iInf fun T ↦
        le_iInf fun hT ↦ le_iInf fun hiso ↦ hgt Cols instF instD T hT hiso
    have hcontra := hk1.trans hle
    have hlt : (k : ℕ∞) < (k : ℕ∞) + 1 := by exact_mod_cast Nat.lt_succ_self k
    exact (lt_of_le_of_lt hcontra hlt).false
  · exact instanceCliqueWidth_le_of_exists

/-- Characterization of finite instance cliquewidth `instanceCliqueWidth sig C I < ⊤`. -/
theorem instanceCliqueWidth_lt_top_iff {sig : RelSignature.{u}} {C : Type v} {N : Type w}
    {I : RelInstance sig C N} :
    instanceCliqueWidth sig C I < ⊤ ↔
      ∃ (Cols : Type) (_ : Fintype Cols) (_ : DecidableEq Cols)
        (T : CwDecoratedTree Cols C sig),
        T.IsWellDecorated ∧ I.Isomorphic T.toInstance := by
  constructor
  · intro hlt
    obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hlt.ne
    obtain ⟨Cols, instF, instD, T, hT, hiso, _⟩ :=
      instanceCliqueWidth_le_iff.mp hk.symm.le
    exact ⟨Cols, instF, instD, T, hT, hiso⟩
  · rintro ⟨Cols, instF, instD, T, hT, hiso⟩
    have hle : instanceCliqueWidth sig C I ≤ Fintype.card Cols :=
      instanceCliqueWidth_le_of_exists ⟨Cols, instF, instD, T, hT, hiso, le_rfl⟩
    exact hle.trans_lt (ENat.natCast_lt_top _)

/-- Instance cliquewidth is invariant under relational instance isomorphisms across arbitrary null
universes. -/
theorem isomorphic_instanceCliqueWidth_eq {sig : RelSignature.{u}} {C : Type v}
    {N₁ : Type w₁} {N₂ : Type w₂} {I : RelInstance sig C N₁} {J : RelInstance sig C N₂}
    (h : I.Isomorphic J) :
    instanceCliqueWidth sig C I = instanceCliqueWidth sig C J := by
  refine le_antisymm ?_ ?_
  · refine le_iInf fun Cols ↦ le_iInf fun instF ↦ le_iInf fun instD ↦ le_iInf fun T ↦
        le_iInf fun hT ↦ le_iInf fun hiso ↦ ?_
    exact instanceCliqueWidth_le_of_exists ⟨Cols, instF, instD, T, hT, h.trans hiso, le_rfl⟩
  · refine le_iInf fun Cols ↦ le_iInf fun instF ↦ le_iInf fun instD ↦ le_iInf fun T ↦
        le_iInf fun hT ↦ le_iInf fun hiso ↦ ?_
    exact instanceCliqueWidth_le_of_exists ⟨Cols, instF, instD, T, hT, h.symm.trans hiso, le_rfl⟩

private def singletonCwTree : CwDecoratedTree Bool (Fin 2) chainSig where
  dec s :=
    if s = [] then .add () ![false, true]
    else if s = [false] then .oplus
    else if s = [false, false] then .const (0 : Fin 2) false
    else if s = [false, true] then .const (1 : Fin 2) true
    else .void

private lemma singletonCwTree_dec_eq_void_of_three_le_length {s : List Bool}
    (h : 3 ≤ s.length) : singletonCwTree.dec s = .void := by
  simp only [singletonCwTree]
  split_ifs <;> simp_all

private lemma singletonCwTree_dec_cons_true (s : List Bool) :
    singletonCwTree.dec (true :: s) = .void := by
  simp only [singletonCwTree]
  split_ifs <;> simp_all

private lemma singletonCwTree_dec_star_false {s : List Bool} {κ : Bool} :
    singletonCwTree.dec s = .star κ ↔ False := by
  simp only [singletonCwTree]
  split_ifs <;> simp

private lemma singletonCwTree_dec_const_iff {s : List Bool} {c : Fin 2} {κ : Bool} :
    singletonCwTree.dec s = .const c κ ↔
      (s = [false, false] ∧ c = 0 ∧ κ = false) ∨
      (s = [false, true] ∧ c = 1 ∧ κ = true) := by
  simp only [singletonCwTree]
  split_ifs with h1 h2 h3 h4
  · simp [h1]
  · simp [h2]
  · subst h3
    constructor
    · intro h
      cases h
      exact Or.inl ⟨rfl, rfl, rfl⟩
    · rintro (⟨_, rfl, rfl⟩ | ⟨habs, _⟩)
      · rfl
      · cases habs
  · subst h4
    constructor
    · intro h
      cases h
      exact Or.inr ⟨rfl, rfl, rfl⟩
    · rintro (⟨habs, _⟩ | ⟨_, rfl, rfl⟩)
      · cases habs
      · rfl
  · simp [h3, h4]

private lemma singletonCwTree_dec_add_iff {s : List Bool} {ks : Fin (chainSig.arity ()) → Bool} :
    singletonCwTree.dec s = .add () ks ↔ s = [] ∧ ks = ![false, true] := by
  simp only [singletonCwTree]
  split_ifs with h1 h2 h3 h4
  · subst h1
    constructor
    · intro h
      cases h
      exact ⟨rfl, rfl⟩
    · rintro ⟨_, rfl⟩
      rfl
  · simp [h2]
  · simp [h3]
  · simp [h4]
  · simp [h1]

private lemma singletonCwTree_isWellDecorated : singletonCwTree.IsWellDecorated := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro s (⟨c, κ, h⟩ | ⟨κ, h⟩) s' hs'
    · rw [singletonCwTree_dec_const_iff] at h
      have hlen : 3 ≤ (s ++ s').length := by
        have hs'pos : 0 < s'.length := List.length_pos_of_ne_nil hs'
        rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp <;> omega
      exact singletonCwTree_dec_eq_void_of_three_le_length hlen
    · exact absurd h singletonCwTree_dec_star_false.mp
  · rintro s (⟨κ, μ, h⟩ | ⟨⟨⟩, ks, h⟩) s'
    · simp only [singletonCwTree] at h
      split_ifs at h
    · obtain ⟨rfl, _⟩ := singletonCwTree_dec_add_iff.mp h
      exact singletonCwTree_dec_cons_true s'
  · intro s hs s' hs'
    simp only [singletonCwTree] at hs
    split_ifs at hs with h1 h2 h3 h4
    cases hs
    cases s with
    | nil => exact absurd rfl h1
    | cons b₁ s₁ =>
      cases b₁ with
      | true => exact singletonCwTree_dec_cons_true _
      | false =>
        cases s₁ with
        | nil => exact absurd rfl h2
        | cons b₂ s₂ =>
          cases s₂ with
          | nil =>
            cases b₂
            · exact absurd rfl h3
            · exact absurd rfl h4
          | cons _ _ =>
            refine singletonCwTree_dec_eq_void_of_three_le_length ?_
            simp only [List.length_append, List.length_cons]
            omega
  · intro c s₁ s₂ κ₁ κ₂ h₁ h₂
    rw [singletonCwTree_dec_const_iff] at h₁ h₂
    rcases h₁ with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;>
      rcases h₂ with ⟨rfl, hc2, _⟩ | ⟨rfl, hc2, _⟩
    · rfl
    · cases hc2
    · cases hc2
    · rfl

private lemma singletonCwTree_col_false_false_iff {κ : Bool} {t : Fin 2 ⊕ List Bool} :
    CwCol singletonCwTree [false, false] κ t ↔ κ = false ∧ t = Sum.inl 0 := by
  constructor
  · intro h
    cases h with
    | constLeaf hdec =>
      rcases singletonCwTree_dec_const_iff.mp hdec with ⟨_, hc, hk⟩ | ⟨habs, _⟩
      · exact ⟨hk, by rw [hc]⟩
      · simp at habs
    | starLeaf hdec => exact absurd hdec singletonCwTree_dec_star_false.mp
    | oplusLeft hdec => simp [singletonCwTree] at hdec
    | oplusRight hdec => simp [singletonCwTree] at hdec
    | recolorHit hdec => simp [singletonCwTree] at hdec
    | recolorKeep hdec => simp [singletonCwTree] at hdec
    | addProp hdec => simp [singletonCwTree] at hdec
  · rintro ⟨rfl, rfl⟩
    exact CwCol.constLeaf (by simp [singletonCwTree])

private lemma singletonCwTree_col_false_true_iff {κ : Bool} {t : Fin 2 ⊕ List Bool} :
    CwCol singletonCwTree [false, true] κ t ↔ κ = true ∧ t = Sum.inl 1 := by
  constructor
  · intro h
    cases h with
    | constLeaf hdec =>
      rcases singletonCwTree_dec_const_iff.mp hdec with ⟨habs, _⟩ | ⟨_, hc, hk⟩
      · simp at habs
      · exact ⟨hk, by rw [hc]⟩
    | starLeaf hdec => exact absurd hdec singletonCwTree_dec_star_false.mp
    | oplusLeft hdec => simp [singletonCwTree] at hdec
    | oplusRight hdec => simp [singletonCwTree] at hdec
    | recolorHit hdec => simp [singletonCwTree] at hdec
    | recolorKeep hdec => simp [singletonCwTree] at hdec
    | addProp hdec => simp [singletonCwTree] at hdec
  · rintro ⟨rfl, rfl⟩
    exact CwCol.constLeaf (by simp [singletonCwTree])

private lemma singletonCwTree_col_false_iff {κ : Bool} {t : Fin 2 ⊕ List Bool} :
    CwCol singletonCwTree [false] κ t ↔
      (κ = false ∧ t = Sum.inl 0) ∨ (κ = true ∧ t = Sum.inl 1) := by
  constructor
  · intro h
    cases h with
    | constLeaf hdec => simp [singletonCwTree] at hdec
    | starLeaf hdec => exact absurd hdec singletonCwTree_dec_star_false.mp
    | oplusLeft _ ht =>
      left
      exact singletonCwTree_col_false_false_iff.mp ht
    | oplusRight _ ht =>
      right
      exact singletonCwTree_col_false_true_iff.mp ht
    | recolorHit hdec => simp [singletonCwTree] at hdec
    | recolorKeep hdec => simp [singletonCwTree] at hdec
    | addProp hdec => simp [singletonCwTree] at hdec
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact CwCol.oplusLeft (by simp [singletonCwTree])
        (CwCol.constLeaf (by simp [singletonCwTree]))
    · exact CwCol.oplusRight (by simp [singletonCwTree])
        (CwCol.constLeaf (by simp [singletonCwTree]))

private lemma singletonCwTree_toInstance_domain :
    singletonCwTree.toInstance.domain = {Sum.inl (0 : Fin 2), Sum.inl (1 : Fin 2)} := by
  ext t
  rw [CwDecoratedTree.toInstance_domain, CwDecoratedTree.mem_ent_iff]
  constructor
  · rintro (⟨s', κ, _, hs'⟩ | ⟨c, s', κ, rfl, hs'⟩)
    · exact absurd hs' singletonCwTree_dec_star_false.mp
    · simp only [List.nil_append] at hs'
      obtain ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ := singletonCwTree_dec_const_iff.mp hs'
      · left; rfl
      · right; rfl
  · rintro (rfl | rfl)
    · right; exact ⟨0, [false, false], false, rfl, by simp [singletonCwTree]⟩
    · right; exact ⟨1, [false, true], true, rfl, by simp [singletonCwTree]⟩

private lemma singletonCwTree_toInstance_facts :
    singletonCwTree.toInstance.facts = {⟨(), ![Sum.inl (0 : Fin 2), Sum.inl (1 : Fin 2)]⟩} := by
  ext a
  rcases a with ⟨⟨⟩, fa⟩
  rw [CwDecoratedTree.mem_toInstance_facts_iff]
  simp only [CwDecoratedTree.mem_atomsAt_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨s, ks, hdec, hargs⟩
    obtain ⟨rfl, rfl⟩ := singletonCwTree_dec_add_iff.mp hdec
    have h0 := singletonCwTree_col_false_iff.mp (hargs ⟨0, by decide⟩)
    have h1 := singletonCwTree_col_false_iff.mp (hargs ⟨1, by decide⟩)
    rcases h0 with ⟨_, h0val⟩ | ⟨habs, _⟩
    · rcases h1 with ⟨habs, _⟩ | ⟨_, h1val⟩
      · cases habs
      · congr 1
        funext i
        fin_cases i
        · exact h0val
        · exact h1val
    · cases habs
  · intro ha
    have hfa : fa = ![Sum.inl (0 : Fin 2), Sum.inl (1 : Fin 2)] :=
      eq_of_heq (RelAtom.ext_iff.mp ha).2
    subst hfa
    refine ⟨[], ![false, true], by simp [singletonCwTree], fun i ↦ ?_⟩
    fin_cases i
    · exact singletonCwTree_col_false_iff.mpr (Or.inl ⟨rfl, rfl⟩)
    · exact singletonCwTree_col_false_iff.mpr (Or.inr ⟨rfl, rfl⟩)

private lemma singletonDatabase_domain_eq :
    (singletonDatabase.toRelInstance Empty).domain =
      {Sum.inl (0 : Fin 2), Sum.inl (1 : Fin 2)} := by
  ext t
  rw [Database.toRelInstance_def, RelInstance.ofFacts_domain,
    RelInstance.mem_activeDomainOfFacts_iff]
  have hatoms : singletonDatabase.atoms = {⟨(), ![0, 1]⟩} := rfl
  rw [hatoms]
  simp only [Set.mem_image, Finset.mem_coe, Finset.mem_singleton, exists_eq_left,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨_, rfl, i, rfl⟩
    fin_cases i <;> simp
  · rintro (rfl | rfl)
    · exact ⟨_, rfl, ⟨0, by decide⟩, rfl⟩
    · exact ⟨_, rfl, ⟨1, by decide⟩, rfl⟩

private lemma singletonCwTree_isomorphic :
    (singletonDatabase.toRelInstance Empty).Isomorphic singletonCwTree.toInstance := by
  let f : Fin 2 ⊕ Empty → Fin 2 ⊕ List Bool := Sum.elim Sum.inl Empty.elim
  let g : Fin 2 ⊕ List Bool → Fin 2 ⊕ Empty := fun t ↦ match t with
    | Sum.inl c => Sum.inl c
    | Sum.inr _ => Sum.inl 0
  refine ⟨RelInstance.Iso.ofTotal f g ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
  · intro t ht
    rw [singletonDatabase_domain_eq] at ht
    rw [singletonCwTree_toInstance_domain]
    rcases ht with rfl | rfl <;> simp [f]
  · intro t ht
    rw [singletonCwTree_toInstance_domain] at ht
    rw [singletonDatabase_domain_eq]
    rcases ht with rfl | rfl <;> simp [g]
  · intro t ht
    rw [singletonDatabase_domain_eq] at ht
    rcases ht with rfl | rfl <;> rfl
  · intro t ht
    rw [singletonCwTree_toInstance_domain] at ht
    rcases ht with rfl | rfl <;> rfl
  · intro c _; rfl
  · intro c _; rfl
  · intro a ha
    rw [Database.mem_toRelInstance_facts_iff] at ha
    have hatoms : singletonDatabase.atoms = {⟨(), ![0, 1]⟩} := rfl
    rw [hatoms] at ha
    rcases ha with ⟨d, hd, rfl⟩
    rw [Finset.mem_singleton] at hd
    subst hd
    rw [singletonCwTree_toInstance_facts, Set.mem_singleton_iff]
    ext1
    · rfl
    · refine heq_of_eq (funext fun i ↦ ?_)
      fin_cases i <;> rfl
  · intro b hb
    rw [singletonCwTree_toInstance_facts, Set.mem_singleton_iff] at hb
    subst hb
    rw [Database.mem_toRelInstance_facts_iff]
    have hatoms : singletonDatabase.atoms = {⟨(), ![0, 1]⟩} := rfl
    rw [hatoms]
    refine ⟨⟨(), ![0, 1]⟩, Finset.mem_singleton_self _, ?_⟩
    ext1
    · rfl
    · refine heq_of_eq (funext fun i ↦ ?_)
      fin_cases i <;> rfl

/-- The singleton database `S(0, 1)` over `Fin 2` has instance cliquewidth at most `2`. -/
theorem instanceCliqueWidth_singletonDatabase_le_two :
    instanceCliqueWidth chainSig (Fin 2) (singletonDatabase.toRelInstance Empty) ≤ 2 := by
  refine instanceCliqueWidth_le_of_exists ⟨Bool, inferInstance, inferInstance, singletonCwTree,
    singletonCwTree_isWellDecorated, singletonCwTree_isomorphic, ?_⟩
  simp

/-- Any cliquewidth representation of `S(0, 1)` over `Fin 2` requires at least `2` colors, so
`instanceCliqueWidth chainSig (Fin 2) (singletonDatabase.toRelInstance Empty) = 2`. -/
theorem instanceCliqueWidth_singletonDatabase_eq_two :
    instanceCliqueWidth chainSig (Fin 2) (singletonDatabase.toRelInstance Empty) = 2 := by
  refine le_antisymm instanceCliqueWidth_singletonDatabase_le_two ?_
  refine le_iInf fun Cols ↦ le_iInf fun instF ↦ le_iInf fun _ ↦ le_iInf fun T ↦
      le_iInf fun _ ↦ le_iInf fun hiso ↦ ?_
  by_contra hlt
  have hle1 : Fintype.card Cols ≤ 1 := by
    have hnot : ¬ (2 : ℕ∞) ≤ Fintype.card Cols := hlt
    have hnat : ¬ 2 ≤ Fintype.card Cols := fun h ↦ hnot (Nat.cast_le.mpr h)
    omega
  have : Subsingleton Cols := Fintype.card_le_one_iff_subsingleton.mp hle1
  rcases hiso with ⟨e⟩
  have hfact :
      (⟨(), ![Sum.inl (0 : Fin 2), Sum.inl (1 : Fin 2)]⟩ :
        RelAtom chainSig (Fin 2 ⊕ Empty)) ∈ (singletonDatabase.toRelInstance Empty).facts := by
    rw [Database.mem_toRelInstance_facts_iff]
    have hatoms : singletonDatabase.atoms = {⟨(), ![0, 1]⟩} := rfl
    rw [hatoms]
    refine ⟨⟨(), ![0, 1]⟩, Finset.mem_singleton_self _, ?_⟩
    ext1
    · rfl
    · refine heq_of_eq (funext fun i ↦ ?_)
      fin_cases i <;> rfl
  have hmem0 : Sum.inl (0 : Fin 2) ∈ (singletonDatabase.toRelInstance Empty).domain := by
    simpa using (singletonDatabase.toRelInstance Empty).mem_domain_of_mem_facts hfact ⟨0, by decide⟩
  have hmem1 : Sum.inl (1 : Fin 2) ∈ (singletonDatabase.toRelInstance Empty).domain := by
    simpa using (singletonDatabase.toRelInstance Empty).mem_domain_of_mem_facts hfact ⟨1, by decide⟩
  have hefact : (⟨(), ![Sum.inl (0 : Fin 2), Sum.inl (1 : Fin 2)]⟩ :
      RelAtom chainSig (Fin 2 ⊕ List Bool)) ∈ T.toInstance.facts := by
    have ha := (e.map_fact_iff (fun i ↦
      (singletonDatabase.toRelInstance Empty).mem_domain_of_mem_facts hfact i)).mp hfact
    convert ha using 1
    ext1
    · rfl
    · refine heq_of_eq (funext fun i ↦ ?_)
      fin_cases i
      · exact (e.map_const 0 hmem0).symm
      · exact (e.map_const 1 hmem1).symm
  rw [CwDecoratedTree.mem_toInstance_facts_iff] at hefact
  rcases hefact with ⟨s, ks, hdec, hargs⟩
  have h0col : CwCol T (s ++ [false]) (ks ⟨0, by decide⟩) (Sum.inl (0 : Fin 2)) := by
    simpa using hargs ⟨0, by decide⟩
  have hself_T : (⟨(), ![Sum.inl (0 : Fin 2), Sum.inl (0 : Fin 2)]⟩ :
      RelAtom chainSig (Fin 2 ⊕ List Bool)) ∈ T.toInstance.facts := by
    rw [CwDecoratedTree.mem_toInstance_facts_iff]
    refine ⟨s, ks, hdec, fun i ↦ ?_⟩
    have hkeq : ks i = ks ⟨0, by decide⟩ := Subsingleton.elim _ _
    rw [hkeq]
    fin_cases i <;> exact h0col
  have h0T : Sum.inl (0 : Fin 2) ∈ T.toInstance.domain := (e.mem_domain_inl_iff 0).mp hmem0
  have hself_D : (⟨(), ![Sum.inl (0 : Fin 2), Sum.inl (0 : Fin 2)]⟩ :
      RelAtom chainSig (Fin 2 ⊕ Empty)) ∈ (singletonDatabase.toRelInstance Empty).facts := by
    have hb := (e.symm.map_fact_iff (fun i ↦ by fin_cases i <;> exact h0T)).mp hself_T
    convert hb using 1
    ext1
    · rfl
    · refine heq_of_eq (funext fun i ↦ ?_)
      fin_cases i <;> exact (e.inv_const 0 h0T).symm
  rw [Database.mem_toRelInstance_facts_iff] at hself_D
  have hatoms : singletonDatabase.atoms = {⟨(), ![0, 1]⟩} := rfl
  rw [hatoms] at hself_D
  rcases hself_D with ⟨d, hd, hd_eq⟩
  rw [Finset.mem_singleton] at hd
  subst hd
  have h1eq := congrFun (eq_of_heq (RelAtom.ext_iff.mp hd_eq).2) ⟨1, by decide⟩
  rw [RelAtom.toSum_args] at h1eq
  simp at h1eq

end WidthAndWitness

end RelModelTheory.InstanceCliqueWidth
