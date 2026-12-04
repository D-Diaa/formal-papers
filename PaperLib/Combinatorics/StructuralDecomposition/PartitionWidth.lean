module

public import PaperLib.Data.List.Shuffle
public import PaperLib.ModelTheory.FiniteModelTheory.UniversalModel
public import Mathlib.Data.PNat.Defs

import Mathlib.Tactic.FinCases

/-!
# Partition Width of Relational Instances

This module formalizes **partition width** (`PaperLib.RelModelTheory.PartitionWidth.partitionWidth`)
for relational instances over arbitrary signatures and constant types via well-decorated infinite
binary trees equipped with finite tuple-color specifications and shuffle-based update instructions.

## Main declarations

- `PaperLib.RelModelTheory.PartitionWidth.ColorSpec`: finite color sets with positive arities and
  distinguished original-tuple colors `origCol` of arities `1, ..., maxArity`.
- `PaperLib.RelModelTheory.PartitionWidth.Instr`,
  `PaperLib.RelModelTheory.PartitionWidth.Instr.Incompatible`,
  `PaperLib.RelModelTheory.PartitionWidth.Instr.Compatible`: tree update instructions (`cadd`,
  `recol`, `radd`, `unradd`) and instruction compatibility.
- `PaperLib.RelModelTheory.PartitionWidth.treeSig`,
  `PaperLib.RelModelTheory.PartitionWidth.ibtree`,
  `PaperLib.RelModelTheory.PartitionWidth.Decorator`,
  `PaperLib.RelModelTheory.PartitionWidth.DecoratedTree`,
  `PaperLib.RelModelTheory.PartitionWidth.DecoratedTree.IsPseudoleaf`,
  `PaperLib.RelModelTheory.PartitionWidth.DecoratedTree.IsWellDecorated`: adorned infinite binary
  trees and well-decoration conditions.
- `PaperLib.RelModelTheory.PartitionWidth.DecoratedTree.ent`,
  `PaperLib.RelModelTheory.PartitionWidth.Col`,
  `PaperLib.RelModelTheory.PartitionWidth.Col.length_eq`,
  `PaperLib.RelModelTheory.PartitionWidth.Col.mem_ent`,
  `PaperLib.RelModelTheory.PartitionWidth.DecoratedTree.atomsAt`,
  `PaperLib.RelModelTheory.PartitionWidth.DecoratedTree.toInstanceAt`,
  `PaperLib.RelModelTheory.PartitionWidth.DecoratedTree.toInstance`,
  `PaperLib.RelModelTheory.PartitionWidth.DecoratedTree.IsWellDecorated.toInstance_isCountable`,
  `PaperLib.RelModelTheory.PartitionWidth.DecoratedTree.origNode`: upward inductive coloring
  semantics and represented relational instance.
- `PaperLib.RelModelTheory.PartitionWidth.HasPartitionWidthLe`,
  `PaperLib.RelModelTheory.PartitionWidth.partitionWidth`,
  `PaperLib.RelModelTheory.PartitionWidth.partitionWidth_le_iff`,
  `PaperLib.RelModelTheory.PartitionWidth.isomorphic_partitionWidth_eq`,
  `PaperLib.RelModelTheory.PartitionWidth.partitionWidth_singletonDatabase_eq_two`: partition width
  measure, isomorphism invariance, and exact value `2` on the singleton database witness.
-/

public section

namespace PaperLib.RelModelTheory.PartitionWidth

open PaperLib.RelModelTheory

universe u v w w₁ w₂

/-! ### 1. Color Specifications and Update Instructions -/

section ColorAndInstructions

/-- A finite tuple-color specification up to maximum signature arity `maxArity`, assigning each
color a positive arity `ℕ+` and providing distinguished original colors `origCol i` for every
arity `1 ≤ i ≤ maxArity`. -/
structure ColorSpec (maxArity : ℕ) : Type 1 where
  /-- Underlying finite type of colors. -/
  Color : Type
  /-- Finiteness instance on `Color`. -/
  fintype : Fintype Color
  /-- Decidable equality instance on `Color`. -/
  decEq : DecidableEq Color
  /-- Positive tuple arity of each color. -/
  arity : Color → ℕ+
  /-- Distinguished `i`-ary color for original leaf tuples of length `1 ≤ i ≤ maxArity`. -/
  origCol : (i : ℕ) → 1 ≤ i → i ≤ maxArity → Color
  /-- Each distinguished `origCol i` has arity equal to `i`. -/
  origCol_arity :
    ∀ (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i ≤ maxArity), (arity (origCol i hi1 hi2) : ℕ) = i

instance instFintypeColorSpecColor {maxArity : ℕ} (cs : ColorSpec maxArity) :
    Fintype cs.Color :=
  cs.fintype

instance instDecidableEqColorSpecColor {maxArity : ℕ} (cs : ColorSpec maxArity) :
    DecidableEq cs.Color :=
  cs.decEq

/-- Update instructions over color specification `cs` and signature `sig`:
- `cadd κ μ I target`: merge `κ`-tuples from left child and `μ`-tuples from right child via
  `I`-shuffle into color `target`.
- `recol κ target dir`: recolor `κ`-tuples from child `dir` into color `target`.
- `radd κ μ I pred`: create `pred`-facts from `I`-shuffled `(κ, μ)`-tuples across children.
- `unradd κ pred dir`: create `pred`-facts from `κ`-tuples of child `dir`. -/
inductive Instr {sig : RelSignature.{u}} (cs : ColorSpec sig.sigArity) : Type u
  | cadd (κ μ : cs.Color) (I : Finset ℕ) (target : cs.Color)
      (h_arity : (cs.arity κ : ℕ) + (cs.arity μ : ℕ) = (cs.arity target : ℕ))
      (h_sub : I ⊆ Finset.Icc 1 (cs.arity target : ℕ))
      (h_card : I.card = (cs.arity κ : ℕ)) : Instr cs
  | recol (κ target : cs.Color) (dir : Bool)
      (h_arity : cs.arity κ = cs.arity target) : Instr cs
  | radd (κ μ : cs.Color) (I : Finset ℕ) (pred : sig.Pred)
      (h_arity : (cs.arity κ : ℕ) + (cs.arity μ : ℕ) = sig.arity pred)
      (h_sub : I ⊆ Finset.Icc 1 (sig.arity pred))
      (h_card : I.card = (cs.arity κ : ℕ)) : Instr cs
  | unradd (κ : cs.Color) (pred : sig.Pred) (dir : Bool)
      (h_arity : (cs.arity κ : ℕ) = sig.arity pred) : Instr cs

namespace Instr

/-- Two update instructions are *incompatible* when both are `cadd` or both are `recol`, agree on
all input parameters, and disagree on their output target color. -/
inductive Incompatible {sig : RelSignature.{u}} {cs : ColorSpec sig.sigArity} :
    Instr cs → Instr cs → Prop
  | cadd {κ μ : cs.Color} {I : Finset ℕ} {t₁ t₂ : cs.Color}
      {ha₁ hs₁ hc₁ ha₂ hs₂ hc₂} (hne : t₁ ≠ t₂) :
      Incompatible (.cadd κ μ I t₁ ha₁ hs₁ hc₁) (.cadd κ μ I t₂ ha₂ hs₂ hc₂)
  | recol {κ : cs.Color} {t₁ t₂ : cs.Color} {d : Bool} {ha₁ ha₂} (hne : t₁ ≠ t₂) :
      Incompatible (.recol κ t₁ d ha₁) (.recol κ t₂ d ha₂)

/-- Incompatibility of instructions is symmetric. -/
theorem Incompatible.symm {sig : RelSignature.{u}} {cs : ColorSpec sig.sigArity}
    {ι₁ ι₂ : Instr cs} (h : ι₁.Incompatible ι₂) : ι₂.Incompatible ι₁ := by
  cases h with
  | cadd hne => exact Incompatible.cadd hne.symm
  | recol hne => exact Incompatible.recol hne.symm

/-- Two update instructions are *compatible* if they are not incompatible. -/
def Compatible {sig : RelSignature.{u}} {cs : ColorSpec sig.sigArity}
    (ι₁ ι₂ : Instr cs) : Prop :=
  ¬ ι₁.Incompatible ι₂

/-- Definitional unfolding of `Instr.Compatible`. -/
theorem compatible_def {sig : RelSignature.{u}} {cs : ColorSpec sig.sigArity}
    (ι₁ ι₂ : Instr cs) :
    ι₁.Compatible ι₂ = ¬ ι₁.Incompatible ι₂ := by rfl

/-- Characterization of `Instr.Compatible`. -/
@[simp, grind =]
theorem compatible_iff {sig : RelSignature.{u}} {cs : ColorSpec sig.sigArity}
    {ι₁ ι₂ : Instr cs} :
    ι₁.Compatible ι₂ ↔ ¬ ι₁.Incompatible ι₂ := Iff.rfl

/-- Every instruction is compatible with itself. -/
theorem Compatible.refl {sig : RelSignature.{u}} {cs : ColorSpec sig.sigArity}
    (ι : Instr cs) : ι.Compatible ι := by
  intro h
  cases h with
  | cadd hne => exact hne rfl
  | recol hne => exact hne rfl

/-- Symmetry of instruction compatibility. -/
theorem Compatible.symm {sig : RelSignature.{u}} {cs : ColorSpec sig.sigArity}
    {ι₁ ι₂ : Instr cs} (h : ι₁.Compatible ι₂) : ι₂.Compatible ι₁ :=
  fun hinc ↦ h hinc.symm

/-- Commutativity of instruction compatibility. -/
theorem compatible_comm {sig : RelSignature.{u}} {cs : ColorSpec sig.sigArity}
    (ι₁ ι₂ : Instr cs) :
    ι₁.Compatible ι₂ ↔ ι₂.Compatible ι₁ :=
  ⟨Compatible.symm, Compatible.symm⟩

end Instr

end ColorAndInstructions

/-! ### 2. Infinite Binary Tree, Decorators, and Well-Decorated Trees -/

section DecoratedTrees

/-- Binary signature `{false, true}` representing the left (`0`) and right (`1`) child edges of
the infinite binary tree. -/
@[expose]
def treeSig : RelSignature.{0} where
  Pred := Bool
  arity _ := 2

/-- Definitional unfolding of `treeSig`. -/
theorem treeSig_def :
    treeSig = { Pred := Bool, arity := fun _ ↦ 2 } := by rfl

/-- Arity of both child predicates of `treeSig` is `2`. -/
@[simp]
theorem treeSig_arity (b : Bool) : treeSig.arity b = 2 := by rfl

/-- The infinite binary tree instance over `List Bool` nulls, containing `S₀(s, s ++ [false])` and
`S₁(s, s ++ [true])` for all `s : List Bool`. -/
def ibtree : RelInstance treeSig Empty (List Bool) :=
  RelInstance.ofFacts
    {a | ∃ (b : Bool) (s : List Bool), a = ⟨b, ![Sum.inr s, Sum.inr (s ++ [b])]⟩}

/-- Definitional unfolding of `ibtree`. -/
theorem ibtree_def :
    ibtree = RelInstance.ofFacts
      {a | ∃ (b : Bool) (s : List Bool), a = ⟨b, ![Sum.inr s, Sum.inr (s ++ [b])]⟩} := by rfl

/-- Fact membership in `ibtree`. -/
theorem mem_ibtree_facts_iff {a : RelAtom treeSig (Empty ⊕ List Bool)} :
    a ∈ ibtree.facts ↔
      ∃ (b : Bool) (s : List Bool), a = ⟨b, ![Sum.inr s, Sum.inr (s ++ [b])]⟩ := by
  rw [ibtree_def, RelInstance.ofFacts_facts]
  rfl

/-- `ibtree` is a countable instance. -/
theorem ibtree_isCountable : ibtree.IsCountable :=
  RelInstance.isCountable_of_countable ibtree

/-- Node decorators over `(cs, C, sig)`: nullary pseudoleaf markers `star` and `const c`, together
with update instructions `instr ι`. -/
inductive Decorator {sig : RelSignature.{u}} (cs : ColorSpec sig.sigArity) (C : Type v) :
    Type (max u v)
  | star : Decorator cs C
  | const (c : C) : Decorator cs C
  | instr (ι : Instr cs) : Decorator cs C

/-- Signature of adorned infinite binary trees extending `treeSig` with unary predicates for
`Decorator cs C`. -/
@[expose]
def adornedSig {sig : RelSignature.{u}} (cs : ColorSpec sig.sigArity) (C : Type v) :
    RelSignature.{max u v} where
  Pred := Bool ⊕ Decorator cs C
  arity := Sum.elim (fun _ ↦ 2) (fun _ ↦ 1)

/-- Definitional unfolding of `adornedSig`. -/
theorem adornedSig_def {sig : RelSignature.{u}} (cs : ColorSpec sig.sigArity) (C : Type v) :
    adornedSig cs C =
      { Pred := Bool ⊕ Decorator cs C, arity := Sum.elim (fun _ ↦ 2) (fun _ ↦ 1) } := by rfl

/-- Arity of binary tree edges in `adornedSig`. -/
@[simp]
theorem adornedSig_arity_inl {sig : RelSignature.{u}} {cs : ColorSpec sig.sigArity} {C : Type v}
    (b : Bool) : (adornedSig cs C).arity (Sum.inl b) = 2 := by rfl

/-- Arity of unary decorators in `adornedSig`. -/
@[simp]
theorem adornedSig_arity_inr {sig : RelSignature.{u}} {cs : ColorSpec sig.sigArity} {C : Type v}
    (d : Decorator cs C) : (adornedSig cs C).arity (Sum.inr d) = 1 := by rfl

/-- A decorated infinite binary tree assigns a set of `(node, decorator)` pairs over `List Bool`
and `Decorator cs C`. -/
@[ext]
structure DecoratedTree {sig : RelSignature.{u}} (cs : ColorSpec sig.sigArity) (C : Type v) :
    Type (max u v) where
  /-- Set of pairs `(s, dec)` decorating node `s : List Bool` with `dec`. -/
  decs : Set (List Bool × Decorator cs C)

namespace DecoratedTree

variable {sig : RelSignature.{u}} {cs : ColorSpec sig.sigArity} {C : Type v}

/-- Node `s` carries decorator `d` in `T`. -/
def HasDec (T : DecoratedTree cs C) (s : List Bool) (d : Decorator cs C) : Prop :=
  (s, d) ∈ T.decs

/-- Definitional unfolding of `DecoratedTree.HasDec`. -/
theorem hasDec_def (T : DecoratedTree cs C) (s : List Bool) (d : Decorator cs C) :
    T.HasDec s d = ((s, d) ∈ T.decs) := by rfl

/-- Characterization of `DecoratedTree.HasDec`. -/
@[simp, grind =]
theorem hasDec_iff {T : DecoratedTree cs C} {s : List Bool} {d : Decorator cs C} :
    T.HasDec s d ↔ (s, d) ∈ T.decs := Iff.rfl

/-- View a decorated tree `T` as an adorned relational instance over `adornedSig cs C`, extending
`ibtree` with unary decorator atoms `dec(s)`. -/
def toAdornedInstance (T : DecoratedTree cs C) :
    RelInstance (adornedSig cs C) Empty (List Bool) :=
  RelInstance.ofFacts
    ({a | ∃ (b : Bool) (s : List Bool),
        a = ⟨Sum.inl b, ![Sum.inr s, Sum.inr (s ++ [b])]⟩} ∪
      {a | ∃ (s : List Bool) (d : Decorator cs C),
        (s, d) ∈ T.decs ∧ a = ⟨Sum.inr d, ![Sum.inr s]⟩})

/-- Definitional unfolding of `DecoratedTree.toAdornedInstance`. -/
theorem toAdornedInstance_def (T : DecoratedTree cs C) :
    T.toAdornedInstance =
      RelInstance.ofFacts
        ({a | ∃ (b : Bool) (s : List Bool),
            a = ⟨Sum.inl b, ![Sum.inr s, Sum.inr (s ++ [b])]⟩} ∪
          {a | ∃ (s : List Bool) (d : Decorator cs C),
            (s, d) ∈ T.decs ∧ a = ⟨Sum.inr d, ![Sum.inr s]⟩}) := by rfl

/-- Fact membership characterization for `DecoratedTree.toAdornedInstance`. -/
theorem mem_toAdornedInstance_facts_iff (T : DecoratedTree cs C)
    {a : RelAtom (adornedSig cs C) (Empty ⊕ List Bool)} :
    a ∈ T.toAdornedInstance.facts ↔
      (∃ (b : Bool) (s : List Bool), a = ⟨Sum.inl b, ![Sum.inr s, Sum.inr (s ++ [b])]⟩) ∨
        (∃ (s : List Bool) (d : Decorator cs C),
          (s, d) ∈ T.decs ∧ a = ⟨Sum.inr d, ![Sum.inr s]⟩) := by
  rw [toAdornedInstance_def, RelInstance.ofFacts_facts]
  rfl

/-- Every adorned instance `T.toAdornedInstance` is countable. -/
theorem toAdornedInstance_isCountable (T : DecoratedTree cs C) :
    T.toAdornedInstance.IsCountable :=
  RelInstance.isCountable_of_countable T.toAdornedInstance

/-- A node `s : List Bool` is a *pseudoleaf* of `T` if it is decorated by `star` or `const c`. -/
def IsPseudoleaf (T : DecoratedTree cs C) (s : List Bool) : Prop :=
  (s, .star) ∈ T.decs ∨ ∃ c : C, (s, .const c) ∈ T.decs

/-- Definitional unfolding of `DecoratedTree.IsPseudoleaf`. -/
theorem isPseudoleaf_def (T : DecoratedTree cs C) (s : List Bool) :
    T.IsPseudoleaf s = ((s, .star) ∈ T.decs ∨ ∃ c : C, (s, .const c) ∈ T.decs) := by rfl

/-- Characterization of `DecoratedTree.IsPseudoleaf`. -/
@[grind =]
theorem isPseudoleaf_iff {T : DecoratedTree cs C} {s : List Bool} :
    T.IsPseudoleaf s ↔ (s, .star) ∈ T.decs ∨ ∃ c : C, (s, .const c) ∈ T.decs := Iff.rfl

/-- A decorated tree `T` is *well-decorated* if:
1. every pseudoleaf carries no other decorator;
2. proper descendants of pseudoleaves are undecorated;
3. each constant `c : C` appears at most once;
4. any two instructions at the same node are compatible. -/
def IsWellDecorated (T : DecoratedTree cs C) : Prop :=
  (∀ s d₁ d₂, (s, d₁) ∈ T.decs → (s, d₂) ∈ T.decs →
      (d₁ = .star ∨ ∃ c : C, d₁ = .const c) → d₁ = d₂) ∧
    (∀ s, T.IsPseudoleaf s → ∀ s' : List Bool, s' ≠ [] → ∀ d, (s ++ s', d) ∉ T.decs) ∧
    (∀ c : C, ∀ s₁ s₂, (s₁, .const c) ∈ T.decs → (s₂, .const c) ∈ T.decs → s₁ = s₂) ∧
    (∀ s ι₁ ι₂, (s, .instr ι₁) ∈ T.decs → (s, .instr ι₂) ∈ T.decs → ι₁.Compatible ι₂)

/-- Definitional unfolding of `DecoratedTree.IsWellDecorated`. -/
theorem isWellDecorated_def (T : DecoratedTree cs C) :
    T.IsWellDecorated =
      ((∀ s d₁ d₂, (s, d₁) ∈ T.decs → (s, d₂) ∈ T.decs →
          (d₁ = .star ∨ ∃ c : C, d₁ = .const c) → d₁ = d₂) ∧
        (∀ s, T.IsPseudoleaf s → ∀ s' : List Bool, s' ≠ [] → ∀ d, (s ++ s', d) ∉ T.decs) ∧
        (∀ c : C, ∀ s₁ s₂, (s₁, .const c) ∈ T.decs → (s₂, .const c) ∈ T.decs → s₁ = s₂) ∧
        (∀ s ι₁ ι₂, (s, .instr ι₁) ∈ T.decs → (s, .instr ι₂) ∈ T.decs → ι₁.Compatible ι₂)) := by
  rfl

/-- Characterization of `DecoratedTree.IsWellDecorated`. -/
@[grind =]
theorem isWellDecorated_iff {T : DecoratedTree cs C} :
    T.IsWellDecorated ↔
      (∀ s d₁ d₂, (s, d₁) ∈ T.decs → (s, d₂) ∈ T.decs →
          (d₁ = .star ∨ ∃ c : C, d₁ = .const c) → d₁ = d₂) ∧
        (∀ s, T.IsPseudoleaf s → ∀ s' : List Bool, s' ≠ [] → ∀ d, (s ++ s', d) ∉ T.decs) ∧
        (∀ c : C, ∀ s₁ s₂, (s₁, .const c) ∈ T.decs → (s₂, .const c) ∈ T.decs → s₁ = s₂) ∧
        (∀ s ι₁ ι₂, (s, .instr ι₁) ∈ T.decs → (s, .instr ι₂) ∈ T.decs → ι₁.Compatible ι₂) :=
  Iff.rfl

/-- At a pseudoleaf of a well-decorated tree, `const` uniquely determines the constant. -/
theorem IsWellDecorated.const_inj_at {T : DecoratedTree cs C} (hT : T.IsWellDecorated)
    {s : List Bool} {c₁ c₂ : C} (h₁ : (s, .const c₁) ∈ T.decs) (h₂ : (s, .const c₂) ∈ T.decs) :
    c₁ = c₂ := by
  have heq := hT.1 s (.const c₁) (.const c₂) h₁ h₂ (Or.inr ⟨c₁, rfl⟩)
  exact Decorator.const.inj heq

/-- Each constant appears at most once globally in a well-decorated tree. -/
theorem IsWellDecorated.const_unique_node {T : DecoratedTree cs C} (hT : T.IsWellDecorated)
    {c : C} {s₁ s₂ : List Bool} (h₁ : (s₁, .const c) ∈ T.decs) (h₂ : (s₂, .const c) ∈ T.decs) :
    s₁ = s₂ :=
  hT.2.2.1 c s₁ s₂ h₁ h₂

/-- A pseudoleaf of a well-decorated tree carries no update instruction. -/
theorem IsWellDecorated.not_instr_of_isPseudoleaf {T : DecoratedTree cs C}
    (hT : T.IsWellDecorated) {s : List Bool} (hs : T.IsPseudoleaf s) (ι : Instr cs) :
    (s, .instr ι) ∉ T.decs := by
  intro hins
  rcases hs with hstar | ⟨c, hconst⟩
  · cases hT.1 s .star (.instr ι) hstar hins (Or.inl rfl)
  · cases hT.1 s (.const c) (.instr ι) hconst hins (Or.inr ⟨c, rfl⟩)

end DecoratedTree

end DecoratedTrees

/-! ### 3. Entities, Inductive Coloring, Represented Instance, and Origin Map -/

section Semantics

variable {sig : RelSignature.{u}} {cs : ColorSpec sig.sigArity} {C : Type v}

namespace DecoratedTree

/-- The set of entities (`C ⊕ List Bool`) occurring in the subtree of `T` rooted at `s`. -/
def ent (T : DecoratedTree cs C) (s : List Bool) : Set (C ⊕ List Bool) :=
  {t | (∃ s' : List Bool, t = Sum.inr (s ++ s') ∧ (s ++ s', .star) ∈ T.decs) ∨
    (∃ (c : C) (s' : List Bool), t = Sum.inl c ∧ (s ++ s', .const c) ∈ T.decs)}

/-- Definitional unfolding of `DecoratedTree.ent`. -/
theorem ent_def (T : DecoratedTree cs C) (s : List Bool) :
    T.ent s =
      {t | (∃ s' : List Bool, t = Sum.inr (s ++ s') ∧ (s ++ s', .star) ∈ T.decs) ∨
        (∃ (c : C) (s' : List Bool), t = Sum.inl c ∧ (s ++ s', .const c) ∈ T.decs)} := by rfl

/-- Membership characterization for `DecoratedTree.ent`. -/
@[grind =]
theorem mem_ent_iff {T : DecoratedTree cs C} {s : List Bool} {t : C ⊕ List Bool} :
    t ∈ T.ent s ↔
      (∃ s' : List Bool, t = Sum.inr (s ++ s') ∧ (s ++ s', .star) ∈ T.decs) ∨
        (∃ (c : C) (s' : List Bool), t = Sum.inl c ∧ (s ++ s', .const c) ∈ T.decs) := Iff.rfl

/-- Entities of a descendant subtree `s ++ s'` belong to `T.ent s`. -/
theorem ent_append_subset (T : DecoratedTree cs C) (s s' : List Bool) :
    T.ent (s ++ s') ⊆ T.ent s := by
  rintro t (⟨s'', rfl, h⟩ | ⟨c, s'', rfl, h⟩)
  · left
    exact ⟨s' ++ s'', by rw [List.append_assoc], by simpa [List.append_assoc] using h⟩
  · right
    exact ⟨c, s' ++ s'', rfl, by simpa [List.append_assoc] using h⟩

end DecoratedTree

/-- Upward inductive coloring semantics `Col T s λ xs`: tuple `xs : List (C ⊕ List Bool)` carries
color `λ` at node `s` of decorated tree `T`.
- Pseudoleaves `const c` and `star` generate replicated tuples `(c, ..., c)` and `(s, ..., s)` of
  color `origCol i` for every `1 ≤ i ≤ sig.sigArity`.
- Non-pseudoleaves apply `cadd` shuffles across children, `recol` recolorings from child `d`, and
  unchanged propagation from child `d` for colors not targeted as the source of any `recol` in
  direction `d`. -/
inductive Col {sig : RelSignature.{u}} {cs : ColorSpec sig.sigArity} {C : Type v}
    (T : DecoratedTree cs C) : List Bool → cs.Color → List (C ⊕ List Bool) → Prop
  | constLeaf {s : List Bool} {c : C} (hdec : (s, .const c) ∈ T.decs)
      {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ sig.sigArity) :
      Col T s (cs.origCol i hi1 hi2) (List.replicate i (Sum.inl c))
  | starLeaf {s : List Bool} (hdec : (s, .star) ∈ T.decs)
      {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ sig.sigArity) :
      Col T s (cs.origCol i hi1 hi2) (List.replicate i (Sum.inr s))
  | cadd {s : List Bool} {κ μ : cs.Color} {I : Finset ℕ} {target : cs.Color}
      {ha hs hc}
      (hnot : ¬ T.IsPseudoleaf s)
      (hdec : (s, .instr (.cadd κ μ I target ha hs hc)) ∈ T.decs)
      {xs ys : List (C ⊕ List Bool)}
      (hx : Col T (s ++ [false]) κ xs)
      (hy : Col T (s ++ [true]) μ ys) :
      Col T s target (PaperLib.List.indexShuffle I xs ys)
  | recol {s : List Bool} {κ target : cs.Color} {d : Bool} {ha}
      (hnot : ¬ T.IsPseudoleaf s)
      (hdec : (s, .instr (.recol κ target d ha)) ∈ T.decs)
      {xs : List (C ⊕ List Bool)}
      (hx : Col T (s ++ [d]) κ xs) :
      Col T s target xs
  | prop {s : List Bool} {κ : cs.Color} {d : Bool}
      (hnot : ¬ T.IsPseudoleaf s)
      (hnorecol : ∀ (target : cs.Color) (ha : cs.arity κ = cs.arity target),
        (s, .instr (.recol κ target d ha)) ∉ T.decs)
      {xs : List (C ⊕ List Bool)}
      (hx : Col T (s ++ [d]) κ xs) :
      Col T s κ xs

namespace Col

/-- Every tuple `xs` satisfying `Col T s κ xs` has length equal to `cs.arity κ`. -/
theorem length_eq {T : DecoratedTree cs C} {s : List Bool} {κ : cs.Color}
    {xs : List (C ⊕ List Bool)} (h : Col T s κ xs) :
    xs.length = (cs.arity κ : ℕ) := by
  induction h with
  | constLeaf _ hi1 hi2 =>
    rw [List.length_replicate, cs.origCol_arity _ hi1 hi2]
  | starLeaf _ hi1 hi2 =>
    rw [List.length_replicate, cs.origCol_arity _ hi1 hi2]
  | @cadd s κ μ I target ha hs hc _ _ xs ys hx hy ihx ihy =>
    rw [PaperLib.List.length_indexShuffle, ihx, ihy, ha]
  | @recol s κ target d ha _ _ xs hx ih =>
    rw [ih, ha]
  | prop _ _ _ ih =>
    exact ih

/-- Every entry of a tuple satisfying `Col T s κ xs` belongs to `T.ent s`. -/
theorem mem_ent {T : DecoratedTree cs C} {s : List Bool} {κ : cs.Color}
    {xs : List (C ⊕ List Bool)} (h : Col T s κ xs) :
    ∀ t ∈ xs, t ∈ T.ent s := by
  induction h with
  | @constLeaf s c hdec i _ _ =>
    intro t ht
    rw [List.mem_replicate] at ht
    rcases ht with ⟨_, rfl⟩
    right
    exact ⟨c, [], rfl, by simpa using hdec⟩
  | @starLeaf s hdec i _ _ =>
    intro t ht
    rw [List.mem_replicate] at ht
    rcases ht with ⟨_, rfl⟩
    left
    exact ⟨[], by simp, by simpa using hdec⟩
  | @cadd s κ μ I target _ _ _ _ _ xs ys hx hy ihx ihy =>
    intro t ht
    rw [PaperLib.List.mem_indexShuffle_iff] at ht
    rcases ht with htx | hty
    · exact T.ent_append_subset s [false] (ihx t htx)
    · exact T.ent_append_subset s [true] (ihy t hty)
  | @recol s κ target d _ _ _ xs hx ih =>
    intro t ht
    exact T.ent_append_subset s [d] (ih t ht)
  | @prop s κ d _ _ xs hx ih =>
    intro t ht
    exact T.ent_append_subset s [d] (ih t ht)

end Col

namespace DecoratedTree

/-- The set of `sig`-atoms generated at node `s` of decorated tree `T` via `radd` and `unradd`
instructions when `s` is not a pseudoleaf. -/
def atomsAt (T : DecoratedTree cs C) (s : List Bool) : Set (RelAtom sig (C ⊕ List Bool)) :=
  {a | ¬ T.IsPseudoleaf s ∧
    ((∃ (κ μ : cs.Color) (I : Finset ℕ)
        (h_ar : (cs.arity κ : ℕ) + (cs.arity μ : ℕ) = sig.arity a.pred)
        (h_sub : I ⊆ Finset.Icc 1 (sig.arity a.pred))
        (h_card : I.card = (cs.arity κ : ℕ)),
      (s, .instr (.radd κ μ I a.pred h_ar h_sub h_card)) ∈ T.decs ∧
        ∃ (xs ys : List (C ⊕ List Bool))
          (hx : Col T (s ++ [false]) κ xs) (hy : Col T (s ++ [true]) μ ys),
          ∀ i : Fin (sig.arity a.pred),
            a.args i = (PaperLib.List.indexShuffle I xs ys)[i.1]'(by
              rw [PaperLib.List.length_indexShuffle, hx.length_eq, hy.length_eq, h_ar]
              exact i.2)) ∨
    (∃ (κ : cs.Color) (h_ar : (cs.arity κ : ℕ) = sig.arity a.pred) (d : Bool),
      (s, .instr (.unradd κ a.pred d h_ar)) ∈ T.decs ∧
        ∃ (xs : List (C ⊕ List Bool)) (hx : Col T (s ++ [d]) κ xs),
          ∀ i : Fin (sig.arity a.pred),
            a.args i = xs[i.1]'(by rw [hx.length_eq, h_ar]; exact i.2)))}

/-- Definitional unfolding of `DecoratedTree.atomsAt`. -/
theorem atomsAt_def (T : DecoratedTree cs C) (s : List Bool) :
    T.atomsAt s =
      {a | ¬ T.IsPseudoleaf s ∧
        ((∃ (κ μ : cs.Color) (I : Finset ℕ)
            (h_ar : (cs.arity κ : ℕ) + (cs.arity μ : ℕ) = sig.arity a.pred)
            (h_sub : I ⊆ Finset.Icc 1 (sig.arity a.pred))
            (h_card : I.card = (cs.arity κ : ℕ)),
          (s, .instr (.radd κ μ I a.pred h_ar h_sub h_card)) ∈ T.decs ∧
            ∃ (xs ys : List (C ⊕ List Bool))
              (hx : Col T (s ++ [false]) κ xs) (hy : Col T (s ++ [true]) μ ys),
              ∀ i : Fin (sig.arity a.pred),
                a.args i = (PaperLib.List.indexShuffle I xs ys)[i.1]'(by
                  rw [PaperLib.List.length_indexShuffle, hx.length_eq, hy.length_eq, h_ar]
                  exact i.2)) ∨
        (∃ (κ : cs.Color) (h_ar : (cs.arity κ : ℕ) = sig.arity a.pred) (d : Bool),
          (s, .instr (.unradd κ a.pred d h_ar)) ∈ T.decs ∧
            ∃ (xs : List (C ⊕ List Bool)) (hx : Col T (s ++ [d]) κ xs),
              ∀ i : Fin (sig.arity a.pred),
                a.args i = xs[i.1]'(by rw [hx.length_eq, h_ar]; exact i.2)))} := by rfl

/-- Characterization of atom membership in `T.atomsAt s`. -/
theorem mem_atomsAt_iff {T : DecoratedTree cs C} {s : List Bool}
    {a : RelAtom sig (C ⊕ List Bool)} :
    a ∈ T.atomsAt s ↔
      ¬ T.IsPseudoleaf s ∧
        ((∃ (κ μ : cs.Color) (I : Finset ℕ)
            (h_ar : (cs.arity κ : ℕ) + (cs.arity μ : ℕ) = sig.arity a.pred)
            (h_sub : I ⊆ Finset.Icc 1 (sig.arity a.pred))
            (h_card : I.card = (cs.arity κ : ℕ)),
          (s, .instr (.radd κ μ I a.pred h_ar h_sub h_card)) ∈ T.decs ∧
            ∃ (xs ys : List (C ⊕ List Bool))
              (hx : Col T (s ++ [false]) κ xs) (hy : Col T (s ++ [true]) μ ys),
              ∀ i : Fin (sig.arity a.pred),
                a.args i = (PaperLib.List.indexShuffle I xs ys)[i.1]'(by
                  rw [PaperLib.List.length_indexShuffle, hx.length_eq, hy.length_eq, h_ar]
                  exact i.2)) ∨
        (∃ (κ : cs.Color) (h_ar : (cs.arity κ : ℕ) = sig.arity a.pred) (d : Bool),
          (s, .instr (.unradd κ a.pred d h_ar)) ∈ T.decs ∧
            ∃ (xs : List (C ⊕ List Bool)) (hx : Col T (s ++ [d]) κ xs),
              ∀ i : Fin (sig.arity a.pred),
                a.args i = xs[i.1]'(by rw [hx.length_eq, h_ar]; exact i.2))) := Iff.rfl

/-- Every argument of an atom in `T.atomsAt s` belongs to `T.ent s`. -/
theorem mem_ent_of_mem_atomsAt {T : DecoratedTree cs C} {s : List Bool}
    {a : RelAtom sig (C ⊕ List Bool)} (ha : a ∈ T.atomsAt s) (i : Fin (sig.arity a.pred)) :
    a.args i ∈ T.ent s := by
  rcases ha with ⟨_, ⟨κ, μ, I, h_ar, h_sub, h_card, _, xs, ys, hx, hy, hargs⟩ |
      ⟨κ, h_ar, d, _, xs, hx, hargs⟩⟩
  · rw [hargs i]
    have hmem : (PaperLib.List.indexShuffle I xs ys)[i.1]'(by
        rw [PaperLib.List.length_indexShuffle, hx.length_eq, hy.length_eq, h_ar]; exact i.2) ∈
        PaperLib.List.indexShuffle I xs ys :=
      List.getElem_mem _
    rw [PaperLib.List.mem_indexShuffle_iff] at hmem
    rcases hmem with htx | hty
    · exact T.ent_append_subset s [false] (hx.mem_ent _ htx)
    · exact T.ent_append_subset s [true] (hy.mem_ent _ hty)
  · rw [hargs i]
    have hmem : xs[i.1]'(by rw [hx.length_eq, h_ar]; exact i.2) ∈ xs := List.getElem_mem _
    exact T.ent_append_subset s [d] (hx.mem_ent _ hmem)

/-- The relational instance represented by the subtree of `T` rooted at `s`. -/
def toInstanceAt (T : DecoratedTree cs C) (s : List Bool) : RelInstance sig C (List Bool) where
  facts := ⋃ s' : List Bool, T.atomsAt (s ++ s')
  domain := T.ent s
  mem_domain_of_mem_facts ha i := by
    rcases Set.mem_iUnion.mp ha with ⟨s', hs'⟩
    exact T.ent_append_subset s s' (T.mem_ent_of_mem_atomsAt hs' i)

/-- Definitional unfolding of `DecoratedTree.toInstanceAt`. -/
theorem toInstanceAt_def (T : DecoratedTree cs C) (s : List Bool) :
    T.toInstanceAt s =
      { facts := ⋃ s' : List Bool, T.atomsAt (s ++ s')
        domain := T.ent s
        mem_domain_of_mem_facts := fun ha i ↦ by
          rcases Set.mem_iUnion.mp ha with ⟨s', hs'⟩
          exact T.ent_append_subset s s' (T.mem_ent_of_mem_atomsAt hs' i) } := by rfl

/-- Domain of `T.toInstanceAt s` equals `T.ent s`. -/
@[simp, grind =]
theorem toInstanceAt_domain (T : DecoratedTree cs C) (s : List Bool) :
    (T.toInstanceAt s).domain = T.ent s := by rfl

/-- Facts of `T.toInstanceAt s` equal `⋃ s', T.atomsAt (s ++ s')`. -/
@[simp, grind =]
theorem toInstanceAt_facts (T : DecoratedTree cs C) (s : List Bool) :
    (T.toInstanceAt s).facts = ⋃ s' : List Bool, T.atomsAt (s ++ s') := by rfl

/-- The relational instance represented at the root `[]` of `T`. -/
def toInstance (T : DecoratedTree cs C) : RelInstance sig C (List Bool) :=
  T.toInstanceAt []

/-- Definitional unfolding of `DecoratedTree.toInstance`. -/
theorem toInstance_def (T : DecoratedTree cs C) :
    T.toInstance = T.toInstanceAt [] := by rfl

/-- Domain of `T.toInstance` equals `T.ent []`. -/
@[simp, grind =]
theorem toInstance_domain (T : DecoratedTree cs C) :
    T.toInstance.domain = T.ent [] := by rfl

/-- Facts of `T.toInstance` equal `⋃ s', T.atomsAt s'`. -/
theorem toInstance_facts (T : DecoratedTree cs C) :
    T.toInstance.facts = ⋃ s' : List Bool, T.atomsAt s' := by
  simp [toInstance_def]

/-- Fact membership in `T.toInstance`. -/
theorem mem_toInstance_facts_iff (T : DecoratedTree cs C)
    {a : RelAtom sig (C ⊕ List Bool)} :
    a ∈ T.toInstance.facts ↔ ∃ s : List Bool, a ∈ T.atomsAt s := by
  rw [toInstance_def, toInstanceAt_facts, Set.mem_iUnion]
  simp only [List.nil_append]

/-- Every well-decorated tree represents a countable relational instance (without assuming `C`
itself is countable, since each constant in the tree occupies a unique node in `List Bool`). -/
theorem IsWellDecorated.toInstance_isCountable {T : DecoratedTree cs C}
    (hT : T.IsWellDecorated) : T.toInstance.IsCountable := by
  classical
  have hconst_mem : ∀ c : C, Sum.inl c ∈ T.toInstance.domain →
      ∃ s : List Bool, (s, .const c) ∈ T.decs := by
    intro c hc
    rw [toInstance_domain, mem_ent_iff] at hc
    rcases hc with ⟨_, hEq, _⟩ | ⟨c', s', hEq, hc'⟩
    · cases hEq
    · cases hEq
      exact ⟨s', by simpa using hc'⟩
  have hstar_mem : ∀ s : List Bool, Sum.inr s ∈ T.toInstance.domain →
      (s, .star) ∈ T.decs := by
    intro s hs
    rw [toInstance_domain, mem_ent_iff] at hs
    rcases hs with ⟨s', hEq, hs'⟩ | ⟨_, _, hEq, _⟩
    · simp only [List.nil_append] at hEq
      cases hEq
      simpa using hs'
    · cases hEq
  let f : T.toInstance.domain → List Bool
    | ⟨Sum.inr s, _⟩ => s
    | ⟨Sum.inl c, hc⟩ => (hconst_mem c hc).choose
  have hinj : Function.Injective f := by
    rintro ⟨t₁, h₁⟩ ⟨t₂, h₂⟩ heq
    rcases t₁ with c₁ | s₁ <;> rcases t₂ with c₂ | s₂
    · have hs₁ := (hconst_mem c₁ h₁).choose_spec
      have hs₂ := (hconst_mem c₂ h₂).choose_spec
      have hsame : (hconst_mem c₁ h₁).choose = (hconst_mem c₂ h₂).choose := heq
      rw [← hsame] at hs₂
      have hc : c₁ = c₂ := hT.const_inj_at hs₁ hs₂
      subst hc
      rfl
    · have hs₁ := (hconst_mem c₁ h₁).choose_spec
      have hstar₂ := hstar_mem s₂ h₂
      have hsame : (hconst_mem c₁ h₁).choose = s₂ := heq
      rw [hsame] at hs₁
      cases hT.1 s₂ (.const c₁) .star hs₁ hstar₂ (Or.inr ⟨c₁, rfl⟩)
    · have hstar₁ := hstar_mem s₁ h₁
      have hs₂ := (hconst_mem c₂ h₂).choose_spec
      have hsame : s₁ = (hconst_mem c₂ h₂).choose := heq
      rw [← hsame] at hs₂
      cases hT.1 s₁ .star (.const c₂) hstar₁ hs₂ (Or.inl rfl)
    · have hs : s₁ = s₂ := heq
      subst hs
      rfl
  exact (@Set.countable_coe_iff _ T.toInstance.domain).mp hinj.countable

/-- Origin-node map sending each null `Sum.inr s` to `s` and each constant `Sum.inl c` to the
pseudoleaf node carrying `const c` (or `[]` if `c` does not appear in `T`). -/
noncomputable def origNode (T : DecoratedTree cs C) : C ⊕ List Bool → List Bool
  | Sum.inr s => s
  | Sum.inl c => by
    classical
    exact if h : ∃ s : List Bool, (s, .const c) ∈ T.decs then h.choose else []

/-- Definitional unfolding of `DecoratedTree.origNode`. -/
theorem origNode_def (T : DecoratedTree cs C) :
    T.origNode = fun t : C ⊕ List Bool ↦
      match t with
      | Sum.inr s => s
      | Sum.inl c => by
        classical
        exact if h : ∃ s : List Bool, (s, .const c) ∈ T.decs then h.choose else [] := by
  rfl

/-- `origNode` acts as the identity on nulls `Sum.inr s`. -/
@[simp]
theorem origNode_inr (T : DecoratedTree cs C) (s : List Bool) :
    T.origNode (Sum.inr s) = s := by rfl

/-- When `c` appears as `.const c` in `T`, `(T.origNode (Sum.inl c), .const c) ∈ T.decs`. -/
theorem origNode_inl_mem_of_exists {T : DecoratedTree cs C} {c : C}
    (h : ∃ s : List Bool, (s, .const c) ∈ T.decs) :
    (T.origNode (Sum.inl c), .const c) ∈ T.decs := by
  classical
  have hval : T.origNode (Sum.inl c) = h.choose := by
    change (if h' : ∃ s : List Bool, (s, .const c) ∈ T.decs then h'.choose else []) = h.choose
    split_ifs
    rfl
  rw [hval]
  exact h.choose_spec

/-- On a well-decorated tree, `origNode (Sum.inl c)` equals the unique node `s` where `const c`
appears. -/
theorem origNode_inl_eq_of_mem {T : DecoratedTree cs C} (hT : T.IsWellDecorated)
    {c : C} {s : List Bool} (hs : (s, .const c) ∈ T.decs) :
    T.origNode (Sum.inl c) = s := by
  classical
  change (if h : ∃ s' : List Bool, (s', .const c) ∈ T.decs then h.choose else []) = s
  split_ifs with h_ex
  · exact hT.const_unique_node h_ex.choose_spec hs
  · exact absurd ⟨s, hs⟩ h_ex

/-- When `c` does not appear as `.const c` in `T`, `origNode (Sum.inl c)` equals `[]`. -/
theorem origNode_inl_of_not_exists {T : DecoratedTree cs C} {c : C}
    (h : ¬ ∃ s : List Bool, (s, .const c) ∈ T.decs) :
    T.origNode (Sum.inl c) = [] := by
  classical
  change (if h' : ∃ s' : List Bool, (s', .const c) ∈ T.decs then h'.choose else []) = []
  split_ifs
  rfl

/-- Evaluation of `origNode` on constants `Sum.inl c`. -/
theorem origNode_inl (T : DecoratedTree cs C) (c : C)
    [Decidable (∃ s : List Bool, (s, .const c) ∈ T.decs)] :
    T.origNode (Sum.inl c) =
      if h : ∃ s : List Bool, (s, .const c) ∈ T.decs then h.choose else [] := by
  split_ifs with h
  · rw [origNode_def]
    dsimp only
    split_ifs
    rfl
  · exact origNode_inl_of_not_exists h

end DecoratedTree

end Semantics

/-! ### 4. Partition Width Measure and Non-Vacuity Witness -/

section WidthAndWitness

/-- An instance `I` has *partition width at most `k`* if there exist a `k`-color specification
`cs` and a well-decorated tree `T` representing an instance isomorphic to `I`. -/
def HasPartitionWidthLe {sig : RelSignature.{u}} {C : Type v} {N : Type w}
    (I : RelInstance sig C N) (k : ℕ) : Prop :=
  ∃ (cs : ColorSpec sig.sigArity) (T : DecoratedTree cs C),
    T.IsWellDecorated ∧ I.Isomorphic T.toInstance ∧ Fintype.card cs.Color ≤ k

/-- Definitional unfolding of `HasPartitionWidthLe`. -/
theorem hasPartitionWidthLe_def {sig : RelSignature.{u}} {C : Type v} {N : Type w}
    (I : RelInstance sig C N) (k : ℕ) :
    HasPartitionWidthLe I k =
      (∃ (cs : ColorSpec sig.sigArity) (T : DecoratedTree cs C),
        T.IsWellDecorated ∧ I.Isomorphic T.toInstance ∧ Fintype.card cs.Color ≤ k) := by rfl

/-- Characterization of `HasPartitionWidthLe`. -/
@[grind =]
theorem hasPartitionWidthLe_iff {sig : RelSignature.{u}} {C : Type v} {N : Type w}
    {I : RelInstance sig C N} {k : ℕ} :
    HasPartitionWidthLe I k ↔
      ∃ (cs : ColorSpec sig.sigArity) (T : DecoratedTree cs C),
        T.IsWellDecorated ∧ I.Isomorphic T.toInstance ∧ Fintype.card cs.Color ≤ k := Iff.rfl

/-- The *partition width* of a relational instance `I`, defined as the infimum of
`Fintype.card cs.Color` over all well-decorated trees `T` whose represented instance is isomorphic
to `I` (and `⊤` if no such representation exists). -/
noncomputable def partitionWidth (sig : RelSignature.{u}) (C : Type v) :
    RelModelTheory.WidthMeasure.{u, v, w} sig C :=
  fun I ↦ ⨅ (cs : ColorSpec sig.sigArity) (T : DecoratedTree cs C)
    (_ : T.IsWellDecorated) (_ : I.Isomorphic T.toInstance), (Fintype.card cs.Color : ℕ∞)

/-- Definitional unfolding of `partitionWidth`. -/
theorem partitionWidth_def (sig : RelSignature.{u}) (C : Type v) :
    @partitionWidth.{u, v, w} sig C =
      fun {N : Type w} (I : RelInstance sig C N) ↦
        ⨅ (cs : ColorSpec sig.sigArity) (T : DecoratedTree cs C)
          (_ : T.IsWellDecorated) (_ : I.Isomorphic T.toInstance),
          (Fintype.card cs.Color : ℕ∞) := by rfl

/-- Evaluation of `partitionWidth` on an instance `I`. -/
theorem partitionWidth_apply (sig : RelSignature.{u}) (C : Type v) {N : Type w}
    (I : RelInstance sig C N) :
    partitionWidth sig C I =
      ⨅ (cs : ColorSpec sig.sigArity) (T : DecoratedTree cs C)
        (_ : T.IsWellDecorated) (_ : I.Isomorphic T.toInstance),
        (Fintype.card cs.Color : ℕ∞) := by rfl

/-- Any well-decorated representation with `Fintype.card cs.Color ≤ k` bounds `partitionWidth` by
`k`. -/
theorem partitionWidth_le_of_exists {sig : RelSignature.{u}} {C : Type v} {N : Type w}
    {I : RelInstance sig C N} {k : ℕ} (h : HasPartitionWidthLe I k) :
    partitionWidth sig C I ≤ k := by
  rcases h with ⟨cs, T, hT, hiso, hcard⟩
  refine iInf_le_of_le cs (iInf_le_of_le T (iInf_le_of_le hT (iInf_le_of_le hiso ?_)))
  exact Nat.cast_le.mpr hcard

/-- Characterization of `partitionWidth sig C I ≤ k` for natural numbers `k`. -/
theorem partitionWidth_le_iff {sig : RelSignature.{u}} {C : Type v} {N : Type w}
    {I : RelInstance sig C N} {k : ℕ} :
    partitionWidth sig C I ≤ k ↔ HasPartitionWidthLe I k := by
  constructor
  · intro hle
    by_contra hno
    have hgt : ∀ (cs : ColorSpec sig.sigArity) (T : DecoratedTree cs C),
        T.IsWellDecorated → I.Isomorphic T.toInstance →
        ((k : ℕ∞) + 1) ≤ (Fintype.card cs.Color : ℕ∞) := by
      intro cs T hT hiso
      have hcard_gt : k < Fintype.card cs.Color := by
        by_contra hle'
        exact hno ⟨cs, T, hT, hiso, Nat.le_of_not_lt hle'⟩
      exact_mod_cast hcard_gt
    have hk1 : ((k : ℕ∞) + 1) ≤ partitionWidth sig C I :=
      le_iInf fun cs ↦ le_iInf fun T ↦ le_iInf fun hT ↦ le_iInf fun hiso ↦
        hgt cs T hT hiso
    have hcontra := hk1.trans hle
    have hlt : (k : ℕ∞) < (k : ℕ∞) + 1 := by
      exact_mod_cast Nat.lt_succ_self k
    exact (lt_of_le_of_lt hcontra hlt).false
  · exact partitionWidth_le_of_exists

/-- Characterization of finite partition width `partitionWidth sig C I < ⊤`. -/
theorem partitionWidth_lt_top_iff {sig : RelSignature.{u}} {C : Type v} {N : Type w}
    {I : RelInstance sig C N} :
    partitionWidth sig C I < ⊤ ↔
      ∃ (cs : ColorSpec sig.sigArity) (T : DecoratedTree cs C),
        T.IsWellDecorated ∧ I.Isomorphic T.toInstance := by
  constructor
  · intro hlt
    obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hlt.ne
    obtain ⟨cs, T, hT, hiso, _⟩ := partitionWidth_le_iff.mp hk.symm.le
    exact ⟨cs, T, hT, hiso⟩
  · rintro ⟨cs, T, hT, hiso⟩
    have hle : partitionWidth sig C I ≤ Fintype.card cs.Color :=
      partitionWidth_le_of_exists ⟨cs, T, hT, hiso, le_rfl⟩
    exact hle.trans_lt (ENat.natCast_lt_top _)

/-- Partition width is invariant under relational instance isomorphisms across arbitrary null
universes. -/
theorem isomorphic_partitionWidth_eq {sig : RelSignature.{u}} {C : Type v}
    {N₁ : Type w₁} {N₂ : Type w₂} {I : RelInstance sig C N₁} {J : RelInstance sig C N₂}
    (h : I.Isomorphic J) :
    partitionWidth sig C I = partitionWidth sig C J := by
  refine le_antisymm ?_ ?_
  · refine le_iInf fun cs ↦ le_iInf fun T ↦ le_iInf fun hT ↦ le_iInf fun hiso ↦ ?_
    exact partitionWidth_le_of_exists ⟨cs, T, hT, h.trans hiso, le_rfl⟩
  · refine le_iInf fun cs ↦ le_iInf fun T ↦ le_iInf fun hT ↦ le_iInf fun hiso ↦ ?_
    exact partitionWidth_le_of_exists ⟨cs, T, hT, h.symm.trans hiso, le_rfl⟩

private lemma chainSig_sigArity_eq_two : chainSig.sigArity = 2 := by
  rw [RelSignature.sigArity_def]
  have hr : Set.range chainSig.arity = {2} := by
    ext n
    simp only [Set.mem_range, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, h⟩ ↦ h.symm, fun h ↦ ⟨(), h.symm⟩⟩
  rw [hr, csSup_singleton]

private def boolColorSpec : ColorSpec chainSig.sigArity where
  Color := Bool
  fintype := inferInstance
  decEq := inferInstance
  arity b := if b then ⟨2, by decide⟩ else ⟨1, by decide⟩
  origCol i hi1 hi2 :=
    if i = 1 then false else true
  origCol_arity i hi1 hi2 := by
    have hle : i ≤ 2 := chainSig_sigArity_eq_two ▸ hi2
    have hi : i = 1 ∨ i = 2 := by omega
    rcases hi with rfl | rfl <;> simp

private lemma singleton_radd_arity :
    (boolColorSpec.arity false : ℕ) + (boolColorSpec.arity false : ℕ) = chainSig.arity () := by
  simp [boolColorSpec]

private lemma singleton_radd_sub :
    ({1} : Finset ℕ) ⊆ Finset.Icc 1 (chainSig.arity ()) := by
  simp

private lemma singleton_radd_card :
    ({1} : Finset ℕ).card = (boolColorSpec.arity false : ℕ) := by
  simp [boolColorSpec]

private def singletonTree : DecoratedTree boolColorSpec (Fin 2) where
  decs :=
    {([false], .const (0 : Fin 2)),
     ([true], .const (1 : Fin 2)),
     ([], .instr (.radd false false {1} ()
       singleton_radd_arity singleton_radd_sub singleton_radd_card))}

private lemma singletonTree_isWellDecorated : singletonTree.IsWellDecorated := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s d₁ d₂ h₁ h₂ hleaf
    simp only [singletonTree, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at h₁ h₂
    rcases h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases h₂ with ⟨_, rfl⟩ | ⟨habs, _⟩ | ⟨habs, _⟩
      · rfl
      · cases habs
      · cases habs
    · rcases h₂ with ⟨habs, _⟩ | ⟨_, rfl⟩ | ⟨habs, _⟩
      · cases habs
      · rfl
      · cases habs
    · rcases hleaf with hstar | ⟨c, hc⟩
      · cases hstar
      · cases hc
  · intro s hs s' hs' d hd
    simp only [DecoratedTree.isPseudoleaf_iff, singletonTree, Set.mem_insert_iff,
      Set.mem_singleton_iff, Prod.mk.injEq] at hs
    simp only [singletonTree, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hd
    rcases hs with hst | ⟨c, hcons⟩
    · rcases hst with ⟨_, h1⟩ | ⟨_, h2⟩ | ⟨_, h3⟩
      · cases h1
      · cases h2
      · cases h3
    · rcases hcons with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨_, hc3⟩
      · rcases hd with ⟨h1, _⟩ | ⟨h2, _⟩ | ⟨h3, _⟩
        · have : s' = [] := by simpa using h1
          exact hs' this
        · simp at h2
        · simp at h3
      · rcases hd with ⟨h1, _⟩ | ⟨h2, _⟩ | ⟨h3, _⟩
        · simp at h1
        · have : s' = [] := by simpa using h2
          exact hs' this
        · simp at h3
      · cases hc3
  · intro c s₁ s₂ h₁ h₂
    simp only [singletonTree, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at h₁ h₂
    rcases h₁ with ⟨rfl, hc1⟩ | ⟨rfl, hc1⟩ | ⟨_, hc1⟩
    · cases hc1
      rcases h₂ with ⟨rfl, _⟩ | ⟨rfl, hc2⟩ | ⟨_, hc2⟩
      · rfl
      · cases hc2
      · cases hc2
    · cases hc1
      rcases h₂ with ⟨rfl, hc2⟩ | ⟨rfl, _⟩ | ⟨_, hc2⟩
      · cases hc2
      · rfl
      · cases hc2
    · cases hc1
  · intro s ι₁ ι₂ h₁ h₂
    simp only [singletonTree, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at h₁ h₂
    rcases h₁ with ⟨_, hd1⟩ | ⟨_, hd1⟩ | ⟨rfl, hd1⟩
    · cases hd1
    · cases hd1
    · rcases h₂ with ⟨_, hd2⟩ | ⟨_, hd2⟩ | ⟨_, hd2⟩
      · cases hd2
      · cases hd2
      · rw [Decorator.instr.inj hd1, Decorator.instr.inj hd2]
        exact Instr.Compatible.refl _

private lemma singletonTree_col_false :
    Col singletonTree [false] false [Sum.inl (0 : Fin 2)] := by
  have h1 : 1 ≤ 1 := le_rfl
  have h2 : 1 ≤ chainSig.sigArity := by rw [chainSig_sigArity_eq_two]; decide
  have hcol : boolColorSpec.origCol 1 h1 h2 = false := rfl
  let P : boolColorSpec.Color → Prop := fun κ ↦ Col singletonTree [false] κ [Sum.inl (0 : Fin 2)]
  exact hcol ▸ (Col.constLeaf (by simp [singletonTree]) h1 h2 : P (boolColorSpec.origCol 1 h1 h2))

private lemma singletonTree_col_true :
    Col singletonTree [true] false [Sum.inl (1 : Fin 2)] := by
  have h1 : 1 ≤ 1 := le_rfl
  have h2 : 1 ≤ chainSig.sigArity := by rw [chainSig_sigArity_eq_two]; decide
  have hcol : boolColorSpec.origCol 1 h1 h2 = false := rfl
  let P : boolColorSpec.Color → Prop := fun κ ↦ Col singletonTree [true] κ [Sum.inl (1 : Fin 2)]
  exact hcol ▸ (Col.constLeaf (by simp [singletonTree]) h1 h2 : P (boolColorSpec.origCol 1 h1 h2))

private lemma singletonTree_col_eq_aux {s : List Bool} {κ : boolColorSpec.Color}
    {xs : List (Fin 2 ⊕ List Bool)} (h : Col singletonTree s κ xs) :
    (s = [false] → κ = false → xs = [Sum.inl (0 : Fin 2)]) ∧
    (s = [true] → κ = false → xs = [Sum.inl (1 : Fin 2)]) := by
  cases h with
  | constLeaf hdec hi1 hi2 =>
    rename_i c i
    have hi : ∀ hcol : boolColorSpec.origCol i hi1 hi2 = false, i = 1 := by
      intro hcol
      have har := congrArg (fun x : boolColorSpec.Color ↦ (boolColorSpec.arity x : ℕ)) hcol
      rw [boolColorSpec.origCol_arity i hi1 hi2] at har
      simpa [boolColorSpec] using har
    simp only [singletonTree, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hdec
    rcases hdec with ⟨rfl, hc⟩ | ⟨rfl, hc⟩ | ⟨_, hc⟩
    · cases hc
      refine ⟨fun _ hcol ↦ ?_, fun habs _ ↦ by cases habs⟩
      have hieq : i = 1 := hi hcol
      subst hieq
      rfl
    · cases hc
      refine ⟨fun habs _ ↦ (by cases habs), fun _ hcol ↦ ?_⟩
      have hieq : i = 1 := hi hcol
      subst hieq
      rfl
    · cases hc
  | starLeaf hdec =>
    simp only [singletonTree, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hdec
    rcases hdec with ⟨_, hs⟩ | ⟨_, hs⟩ | ⟨_, hs⟩ <;> cases hs
  | cadd _ hdec =>
    simp only [singletonTree, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hdec
    rcases hdec with ⟨_, hi⟩ | ⟨_, hi⟩ | ⟨_, hi⟩ <;> cases hi
  | recol _ hdec =>
    simp only [singletonTree, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hdec
    rcases hdec with ⟨_, hi⟩ | ⟨_, hi⟩ | ⟨_, hi⟩ <;> cases hi
  | prop hnot =>
    exact ⟨fun hs _ ↦ absurd (hs ▸ Or.inr ⟨0, by simp [singletonTree]⟩) hnot,
      fun hs _ ↦ absurd (hs ▸ Or.inr ⟨1, by simp [singletonTree]⟩) hnot⟩

private lemma singletonTree_col_false_eq {xs : List (Fin 2 ⊕ List Bool)}
    (h : Col singletonTree [false] false xs) : xs = [Sum.inl (0 : Fin 2)] :=
  (singletonTree_col_eq_aux h).1 rfl rfl

private lemma singletonTree_col_true_eq {ys : List (Fin 2 ⊕ List Bool)}
    (h : Col singletonTree [true] false ys) : ys = [Sum.inl (1 : Fin 2)] :=
  (singletonTree_col_eq_aux h).2 rfl rfl

private lemma singletonTree_toInstance_domain :
    singletonTree.toInstance.domain = {Sum.inl (0 : Fin 2), Sum.inl (1 : Fin 2)} := by
  ext t
  rw [DecoratedTree.toInstance_domain, DecoratedTree.mem_ent_iff]
  simp only [singletonTree, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq,
    List.nil_append, Set.mem_singleton_iff]
  constructor
  · rintro (⟨_, _, ⟨_, hs⟩ | ⟨_, hs⟩ | ⟨_, hs⟩⟩ | ⟨c, s', rfl, ⟨rfl, hc⟩ | ⟨rfl, hc⟩ | ⟨_, hc⟩⟩)
    · cases hs
    · cases hs
    · cases hs
    · cases hc; left; rfl
    · cases hc; right; rfl
    · cases hc
  · rintro (rfl | rfl)
    · right; exact ⟨0, [false], rfl, Or.inl ⟨rfl, rfl⟩⟩
    · right; exact ⟨1, [true], rfl, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩

private lemma singletonTree_toInstance_facts :
    singletonTree.toInstance.facts = {⟨(), ![Sum.inl (0 : Fin 2), Sum.inl (1 : Fin 2)]⟩} := by
  ext a
  rcases a with ⟨⟨⟩, fa⟩
  rw [DecoratedTree.mem_toInstance_facts_iff]
  simp only [DecoratedTree.mem_atomsAt_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨s, _, ⟨κ, μ, I, h_ar, h_sub, h_card, hdec, xs, ys, hx, hy, hargs⟩ |
        ⟨κ, h_ar, d, hdec, _, _, _⟩⟩
    · simp only [singletonTree, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hdec
      rcases hdec with ⟨_, hi⟩ | ⟨_, hi⟩ | ⟨rfl, hi⟩
      · cases hi
      · cases hi
      · have hi' : Instr.radd κ μ I () h_ar h_sub h_card =
            Instr.radd false false {1} ()
              singleton_radd_arity singleton_radd_sub singleton_radd_card :=
          Decorator.instr.inj hi
        have hpar : κ = false ∧ μ = false ∧ I = {1} := by cases hi'; exact ⟨rfl, rfl, rfl⟩
        rcases hpar with ⟨rfl, rfl, rfl⟩
        have hxs := singletonTree_col_false_eq hx
        have hys := singletonTree_col_true_eq hy
        subst hxs hys
        have hshuf : PaperLib.List.indexShuffle {1}
            ([Sum.inl (0 : Fin 2)] : List (Fin 2 ⊕ List Bool)) [Sum.inl (1 : Fin 2)] =
            [Sum.inl 0, Sum.inl 1] := by
          simp only [PaperLib.List.indexShuffle_def, PaperLib.List.indexShuffleAux_cons_cons,
            PaperLib.List.indexShuffleAux_nil_left, Finset.mem_singleton, ↓reduceIte]
        congr 1
        funext i
        have hi0 := hargs i
        simp only [hshuf] at hi0
        fin_cases i <;> simpa using hi0
    · simp only [singletonTree, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hdec
      rcases hdec with ⟨_, hi⟩ | ⟨_, hi⟩ | ⟨_, hi⟩ <;> cases hi
  · intro ha
    have hfa : fa = ![Sum.inl (0 : Fin 2), Sum.inl (1 : Fin 2)] :=
      eq_of_heq (RelAtom.ext_iff.mp ha).2
    subst hfa
    refine ⟨[], ?_, Or.inl ⟨false, false, {1}, singleton_radd_arity, singleton_radd_sub,
        singleton_radd_card, ?_, [Sum.inl 0], [Sum.inl 1],
        singletonTree_col_false, singletonTree_col_true, fun i ↦ ?_⟩⟩
    · simp only [DecoratedTree.isPseudoleaf_iff, singletonTree, Set.mem_insert_iff,
        Set.mem_singleton_iff, Prod.mk.injEq]
      rintro ((⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩) | ⟨_, ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩⟩)
      · cases h1
      · cases h1
      · cases h2
      · cases h1
      · cases h1
      · cases h2
    · simp [singletonTree]
    · have hshuf : PaperLib.List.indexShuffle {1}
          ([Sum.inl (0 : Fin 2)] : List (Fin 2 ⊕ List Bool)) [Sum.inl (1 : Fin 2)] =
          [Sum.inl 0, Sum.inl 1] := by
        simp only [PaperLib.List.indexShuffle_def, PaperLib.List.indexShuffleAux_cons_cons,
          PaperLib.List.indexShuffleAux_nil_left, Finset.mem_singleton, ↓reduceIte]
      simp only [hshuf]
      fin_cases i <;> rfl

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

private lemma singletonTree_isomorphic :
    (singletonDatabase.toRelInstance Empty).Isomorphic singletonTree.toInstance := by
  let f : Fin 2 ⊕ Empty → Fin 2 ⊕ List Bool := Sum.elim Sum.inl Empty.elim
  let g : Fin 2 ⊕ List Bool → Fin 2 ⊕ Empty := fun t ↦ match t with
    | Sum.inl c => Sum.inl c
    | Sum.inr _ => Sum.inl 0
  refine ⟨RelInstance.Iso.ofTotal f g ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
  · intro t ht
    rw [singletonDatabase_domain_eq] at ht
    rw [singletonTree_toInstance_domain]
    rcases ht with rfl | rfl <;> simp [f]
  · intro t ht
    rw [singletonTree_toInstance_domain] at ht
    rw [singletonDatabase_domain_eq]
    rcases ht with rfl | rfl <;> simp [g]
  · intro t ht
    rw [singletonDatabase_domain_eq] at ht
    rcases ht with rfl | rfl <;> rfl
  · intro t ht
    rw [singletonTree_toInstance_domain] at ht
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
    rw [singletonTree_toInstance_facts, Set.mem_singleton_iff]
    ext1
    · rfl
    · refine heq_of_eq (funext fun i ↦ ?_)
      fin_cases i <;> rfl
  · intro b hb
    rw [singletonTree_toInstance_facts, Set.mem_singleton_iff] at hb
    subst hb
    rw [Database.mem_toRelInstance_facts_iff]
    have hatoms : singletonDatabase.atoms = {⟨(), ![0, 1]⟩} := rfl
    rw [hatoms]
    refine ⟨⟨(), ![0, 1]⟩, Finset.mem_singleton_self _, ?_⟩
    ext1
    · rfl
    · refine heq_of_eq (funext fun i ↦ ?_)
      fin_cases i <;> rfl

/-- The singleton database `S(0, 1)` over `Fin 2` has partition width equal to `2`. -/
theorem partitionWidth_singletonDatabase_eq_two :
    partitionWidth chainSig (Fin 2) (singletonDatabase.toRelInstance Empty) = 2 := by
  have hle : partitionWidth chainSig (Fin 2) (singletonDatabase.toRelInstance Empty) ≤ 2 := by
    refine partitionWidth_le_of_exists ⟨boolColorSpec, singletonTree,
      singletonTree_isWellDecorated, singletonTree_isomorphic, ?_⟩
    simp [boolColorSpec]
  refine le_antisymm hle ?_
  refine le_iInf fun cs ↦ le_iInf fun _ ↦ le_iInf fun _ ↦ le_iInf fun _ ↦ ?_
  have h1 : 1 ≤ 1 := le_rfl
  have h1_le : 1 ≤ chainSig.sigArity := by rw [chainSig_sigArity_eq_two]; decide
  have h2 : 1 ≤ 2 := by decide
  have h2_le : 2 ≤ chainSig.sigArity := by rw [chainSig_sigArity_eq_two]
  have hne : cs.origCol 1 h1 h1_le ≠ cs.origCol 2 h2 h2_le := by
    intro heq
    have har := congrArg (fun x : cs.Color ↦ (cs.arity x : ℕ)) heq
    rw [cs.origCol_arity 1 h1 h1_le, cs.origCol_arity 2 h2 h2_le] at har
    omega
  have htwo : 2 ≤ Fintype.card cs.Color := Fintype.one_lt_card_iff.mpr ⟨_, _, hne⟩
  exact Nat.cast_le.mpr htwo

end WidthAndWitness

end PaperLib.RelModelTheory.PartitionWidth
