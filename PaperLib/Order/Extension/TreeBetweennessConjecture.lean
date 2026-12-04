/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.ModelTheory.MultiSorted.Syntax
public import PaperLib.Order.Extension.ForestPoset
public import Mathlib.ModelTheory.Semantics
public import Mathlib.Order.Bounds.Defs
public import Mathlib.Order.Directed

import Mathlib.Order.Preorder.Finite

/-!
# Monadic Second-Order Logic and Induced Betweenness in Order-Theoretic Trees

This module develops the canonical two-sorted monadic second-order expansion of an arbitrary
first-order language, the ternary relational signature of betweenness structures, order-theoretic
tree betweenness on join-complete dual forest posets, and Courcelle's open conjecture on the
monadic second-order axiomatizability of induced betweenness in order-theoretic trees. All theorems
in this module are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), while Courcelle's conjecture is stated as an explicit `Prop` predicate:

1. **Monadic second-order syntax and semantics (`PaperLib.FirstOrder.Language`)**: Every
   single-sorted first-order language `L : Language.{u, v}` expands to a two-sorted language
   `PaperLib.FirstOrder.Language.toMSOMSLanguage L : MSLanguage.{u, v, 0} Bool` over `Bool`
   (`false` for individuals, `true` for monadic subsets), interpreting `L`-symbols on `M` and the
   binary membership relation `∈` on `M × Set M` via `PaperLib.FirstOrder.Language.msoMSStructure`.
   First-order isomorphisms lift to multi-sorted MSO isomorphisms
   (`PaperLib.FirstOrder.Language.Equiv.toMSOEquiv`), yielding isomorphism invariance of
   `PaperLib.FirstOrder.Language.MSOSentence.Realize`, and first-order sentences embed
   truth-preservingly via `PaperLib.FirstOrder.Language.Sentence.toMSOSentence`.
2. **Ternary betweenness structures and dual-forest betweenness (`PaperLib.Order`)**: On any
   partial order `P`, `PaperLib.Order.dualForestBetweenness P x y z` holds when `x, y, z` are
   pairwise distinct, `{x, z}` admits a least upper bound `m`, and `x < y ≤ m` or `z < y ≤ m`. A
   ternary relation `B` on `N` satisfies `PaperLib.Order.IsInducedDualForestTreeBetweenness B` when
   `(N, B)` embeds as an induced ternary substructure into
   `(P, PaperLib.Order.dualForestBetweenness P)` for some order-theoretic tree (join-complete dual
   forest poset) `P`, i.e. `_root_.Order.IsDualForestPoset P` and every pair `{x, z}` in `P` admits
   a least upper bound.
3. **Invariance, four-point axiom, unconditional classes, sharpness, and Courcelle's conjecture**:
   Proves isomorphism invariance, endpoint symmetry, middle-right asymmetry
   (`PaperLib.Order.dualForestBetweenness.not_swap_right`), the upper-bound characterization, the
   $4$-point tree-betweenness axiom (`PaperLib.Order.dualForestBetweenness.four_point`,
   `PaperLib.Order.IsInducedDualForestTreeBetweenness.four_point`), membership of all strict linear
   betweenness relations, all join-semilattice dual forest posets, and all finite upward-directed
   dual forest posets, nontrivial 3-element and 4-element separation counterexamples, and formulates
   `PaperLib.Order.InducedOTreeBetweennessMSOConjecture` and its countable restriction.

## Main definitions

- `PaperLib.FirstOrder.Language.MSOFunctions`, `PaperLib.FirstOrder.Language.MSORelations`,
  `PaperLib.FirstOrder.Language.toMSOMSLanguage`, `PaperLib.FirstOrder.Language.msoMSStructure`:
  two-sorted MSO signature and canonical `(M, Set M)` structure expansion.
- `PaperLib.FirstOrder.Language.MSOFormula`, `PaperLib.FirstOrder.Language.MSOSentence`,
  `PaperLib.FirstOrder.Language.MSOFormula.Realize`,
  `PaperLib.FirstOrder.Language.MSOSentence.Realize`,
  `PaperLib.FirstOrder.Language.Equiv.toMSOEquiv`, `PaperLib.FirstOrder.Language.finToMSOBVar`,
  `PaperLib.FirstOrder.Language.Term.toMSOTerm`,
  `PaperLib.FirstOrder.Language.BoundedFormula.toMSOBoundedFormula`,
  `PaperLib.FirstOrder.Language.Sentence.toMSOSentence`: MSO formulas, satisfaction, isomorphism
  lift, and syntactic embedding of first-order sentences.
- `PaperLib.FirstOrder.Language.ternaryRelLanguage`,
  `PaperLib.FirstOrder.Language.ternaryRelSymb`,
  `PaperLib.FirstOrder.Language.ternaryRelStructure`,
  `PaperLib.FirstOrder.Language.ternaryRelEquivOfEquiv`: signature, canonical structure, and
  structure isomorphism for a single ternary relation.
- `PaperLib.Order.dualForestBetweenness`, `PaperLib.Order.IsInducedDualForestTreeBetweenness`:
  betweenness in partial orders via binary least upper bounds and induced betweenness in
  join-complete dual forest posets.
- `PaperLib.Order.InducedOTreeBetweennessMSOConjectureInUniv`,
  `PaperLib.Order.InducedOTreeBetweennessMSOConjecture`,
  `PaperLib.Order.CountableInducedOTreeBetweennessMSOConjecture`: Courcelle's open conjecture on
  MSO definability of induced betweenness in order-theoretic trees.

## Main results

- `PaperLib.FirstOrder.Language.Equiv.realize_msoSentence`: MSO sentence invariance under
  first-order isomorphisms.
- `PaperLib.FirstOrder.Language.Sentence.realize_toMSOSentence`: truth-preserving lifting of
  first-order sentences into MSO sentences.
- `PaperLib.Order.dualForestBetweenness_iff_forall_upperBounds`,
  `PaperLib.Order.dualForestBetweenness_symm`,
  `PaperLib.Order.dualForestBetweenness.not_swap_right`,
  `PaperLib.Order.dualForestBetweenness.four_point`,
  `PaperLib.OrderIso.dualForestBetweenness_iff`,
  `PaperLib.Order.dualForestBetweenness_linearOrder_iff`: upper-bound equivalence, symmetry,
  middle-right asymmetry, $4$-point tree-betweenness axiom, order-isomorphism invariance, and
  linear-order equivalence.
- `PaperLib.Order.IsInducedDualForestTreeBetweenness.symm`,
  `PaperLib.Order.IsInducedDualForestTreeBetweenness.not_swap_right`,
  `PaperLib.Order.IsInducedDualForestTreeBetweenness.four_point`,
  `PaperLib.Order.IsInducedDualForestTreeBetweenness.congr`,
  `PaperLib.Order.isInducedDualForestTreeBetweenness_iff_of_equiv`,
  `PaperLib.Order.isInducedDualForestTreeBetweenness_of_injective`,
  `PaperLib.Order.isInducedDualForestTreeBetweenness_dualForestBetweenness`,
  `PaperLib.Order.isInducedDualForestTreeBetweenness_of_semilatticeSup`,
  `PaperLib.Order.isInducedDualForestTreeBetweenness_of_finite_dualForestPoset`,
  `PaperLib.Order.isInducedDualForestTreeBetweenness_linearBetweenness`: inherited tree-betweenness
  axioms, isomorphism invariance, and unconditional families of induced dual-forest tree
  betweenness relations.
- `PaperLib.Order.not_isInducedDualForestTreeBetweenness_fin_three_distinct`,
  `PaperLib.Order.not_isInducedDualForestTreeBetweenness_fin_four_single_pair`,
  `PaperLib.Order.exists_nontrivial_not_isInducedDualForestTreeBetweenness`: 3-element and
  4-element separation counterexamples and nontriviality witness.
- `PaperLib.Order.InducedOTreeBetweennessMSOConjecture.countable`: countable specialization of
  Courcelle's conjecture.

## References

* B. Courcelle, *Axiomatization of betweenness in order-theoretic trees* (2021), Logical Methods in
  Computer Science 17(1), Paper 11, Conjecture 3.24, doi:10.23638/lmcs-17(1:11)2021.
* [W. Hodges, *A Shorter Model Theory*][Hodges97] (1997), Cambridge University Press, Ch. 1--2
  (Signatures, structures, and isomorphisms), ISBN 0521587131.
* [B. A. Davey and H. A. Priestley, *Introduction to lattices and order*][davey_priestley] (2002),
  Cambridge University Press, New York, Ch. 1--2 (Partial orders, chains, and suprema),
  doi:10.1017/cbo9780511809088, ISBN 0-521-78451-4, MR1902334.

## Tags

monadic second-order logic, betweenness, dual forest poset, order-theoretic tree,
Courcelle conjecture
-/

public section

namespace PaperLib

namespace FirstOrder.Language

open _root_.FirstOrder _root_.FirstOrder.Language

section MSO

universe u v w w' z

/-- Function symbols of the two-sorted monadic second-order signature associated with a
first-order language `L`: every `n`-ary function symbol of `L` acts on sort `false`
(individuals). -/
inductive MSOFunctions (L : _root_.FirstOrder.Language.{u, v}) :
    (n : ℕ) → (Fin n → Bool) → Bool → Type u
  /-- Lifted `n`-ary function symbol of `L` on individual sort `false`. -/
  | ofFunc {n : ℕ} (f : L.Functions n) : MSOFunctions L n (fun _ ↦ false) false

/-- Relation symbols of the two-sorted monadic second-order signature associated with a
first-order language `L`: lifted `n`-ary relation symbols of `L` on sort `false` (individuals),
together with the binary membership relation `mem` of sort profile `![false, true]`. -/
inductive MSORelations (L : _root_.FirstOrder.Language.{u, v}) :
    (n : ℕ) → (Fin n → Bool) → Type v
  /-- Lifted `n`-ary relation symbol of `L` on individual sort `false`. -/
  | ofRel {n : ℕ} (R : L.Relations n) : MSORelations L n (fun _ ↦ false)
  /-- Binary set-membership relation `x ∈ X` of profile `![false, true]`. -/
  | mem : MSORelations L 2 ![false, true]

/-- Canonical two-sorted (`Bool`: `false` = individuals, `true` = monadic subsets) multi-sorted
first-order language representing monadic second-order logic over `L`. -/
@[expose]
def toMSOMSLanguage (L : _root_.FirstOrder.Language.{u, v}) :
    MSLanguage.{u, max v 0, 0} Bool where
  Functions := MSOFunctions L
  Relations := MSORelations L

/-- Canonical two-sorted `toMSOMSLanguage L`-structure on `Bool.rec M (Set M)` induced by an
`L`-structure on `M`, interpreting sort `false` as `M`, sort `true` as `Set M`, lifted `L`-symbols
via `L.Structure M`, and `MSORelations.mem` as set membership `x ∈ X`. -/
@[expose, instance_reducible]
def msoMSStructure (L : _root_.FirstOrder.Language.{u, v}) (M : Type w) [L.Structure M] :
    (toMSOMSLanguage L).MSStructure (Bool.rec M (Set M)) where
  funMap
    | MSOFunctions.ofFunc f, xs => Structure.funMap f xs
  relMap
    | MSORelations.ofRel R => {xs | Structure.RelMap R xs}
    | MSORelations.mem => {xs | let x : M := xs 0; let s : Set M := xs 1; x ∈ s}

/-- Monadic second-order formula over `L` in free-variable family `α : Bool → Type z`. -/
@[expose]
def MSOFormula (L : _root_.FirstOrder.Language.{u, v}) (α : Bool → Type z) :
    Type (max u v z) :=
  (toMSOMSLanguage L).MSFormula α

/-- Monadic second-order sentence (closed MSO formula) over `L`. -/
@[expose]
def MSOSentence (L : _root_.FirstOrder.Language.{u, v}) : Type (max u v) :=
  (toMSOMSLanguage L).MSSentence

/-- Tarski satisfaction of an open monadic second-order formula `φ : MSOFormula L α` in an
`L`-structure `M` under free-variable valuation `v`. -/
@[expose]
def MSOFormula.Realize {L : _root_.FirstOrder.Language.{u, v}} {M : Type w} [L.Structure M]
    {α : Bool → Type z} (φ : MSOFormula L α)
    (v : ∀ b : Bool, α b → Bool.rec M (Set M) b) : Prop :=
  @MSLanguage.MSFormula.Realize Bool (toMSOMSLanguage L) (Bool.rec M (Set M))
    (msoMSStructure L M) α φ v

/-- Definitional unfolding of `PaperLib.FirstOrder.Language.MSOFormula.Realize`. -/
theorem MSOFormula.realize_def {L : _root_.FirstOrder.Language.{u, v}} {M : Type w} [L.Structure M]
    {α : Bool → Type z} (φ : MSOFormula L α)
    (v : ∀ b : Bool, α b → Bool.rec M (Set M) b) :
    MSOFormula.Realize φ v =
      @MSLanguage.MSFormula.Realize Bool (toMSOMSLanguage L) (Bool.rec M (Set M))
        (msoMSStructure L M) α φ v :=
  rfl

/-- Characterization of `PaperLib.FirstOrder.Language.MSOFormula.Realize`. -/
@[simp, grind =]
theorem MSOFormula.realize_iff {L : _root_.FirstOrder.Language.{u, v}} {M : Type w} [L.Structure M]
    {α : Bool → Type z} {φ : MSOFormula L α}
    {v : ∀ b : Bool, α b → Bool.rec M (Set M) b} :
    MSOFormula.Realize φ v ↔
      @MSLanguage.MSBoundedFormula.Realize Bool (toMSOMSLanguage L) (Bool.rec M (Set M))
        (msoMSStructure L M) α [] φ v MSLanguage.BVar.elimNil :=
  Iff.rfl

/-- Tarski satisfaction of a monadic second-order sentence `φ : MSOSentence L` in an `L`-structure
`M`. -/
@[expose]
def MSOSentence.Realize {L : _root_.FirstOrder.Language.{u, v}} (M : Type w) [L.Structure M]
    (φ : MSOSentence L) : Prop :=
  @MSLanguage.MSSentence.Realize Bool (toMSOMSLanguage L) (Bool.rec M (Set M))
    (msoMSStructure L M) φ

/-- Definitional unfolding of `PaperLib.FirstOrder.Language.MSOSentence.Realize`. -/
theorem MSOSentence.realize_def {L : _root_.FirstOrder.Language.{u, v}} (M : Type w) [L.Structure M]
    (φ : MSOSentence L) :
    MSOSentence.Realize M φ =
      @MSLanguage.MSSentence.Realize Bool (toMSOMSLanguage L) (Bool.rec M (Set M))
        (msoMSStructure L M) φ :=
  rfl

/-- Characterization of `PaperLib.FirstOrder.Language.MSOSentence.Realize` in terms of
`MSBoundedFormula.Realize`. -/
theorem MSOSentence.realize_iff {L : _root_.FirstOrder.Language.{u, v}} {M : Type w} [L.Structure M]
    {φ : MSOSentence L} :
    MSOSentence.Realize M φ ↔
      @MSLanguage.MSBoundedFormula.Realize Bool (toMSOMSLanguage L) (Bool.rec M (Set M))
        (msoMSStructure L M) (fun _ ↦ Empty) [] φ (fun _ ↦ Empty.elim)
        MSLanguage.BVar.elimNil :=
  Iff.rfl

/-- Negation of an `MSOSentence` realizes as logical negation. -/
@[simp, grind =]
theorem MSOSentence.realize_not {L : _root_.FirstOrder.Language.{u, v}} {M : Type w} [L.Structure M]
    {φ : MSOSentence L} :
    MSOSentence.Realize M (MSLanguage.MSBoundedFormula.not φ) ↔ ¬ MSOSentence.Realize M φ :=
  Iff.rfl

/-- Every first-order `L`-isomorphism `g : M ≃[L] N` canonically lifts to a multi-sorted
isomorphism between the MSO expansions `msoMSStructure L M` and `msoMSStructure L N`. -/
@[expose]
def Equiv.toMSOEquiv {L : _root_.FirstOrder.Language.{u, v}} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] (g : M ≃[L] N) :
    @MSLanguage.Equiv Bool (toMSOMSLanguage L) (Bool.rec M (Set M))
      (Bool.rec N (Set N)) (msoMSStructure L M) (msoMSStructure L N) :=
  let _ := msoMSStructure L M
  let _ := msoMSStructure L N
  { toEquiv := fun
      | false => g.toEquiv
      | true => Equiv.setCongr g.toEquiv
    map_fun' := fun
      | MSOFunctions.ofFunc f, xs => g.map_fun f xs
    map_rel' := fun
      | MSORelations.ofRel R, xs => g.map_rel R xs
      | MSORelations.mem, xs => by
        let x : M := xs 0
        let s : Set M := xs 1
        change g.toEquiv x ∈ Equiv.setCongr g.toEquiv s ↔ x ∈ s
        simp only [Equiv.setCongr_apply, Set.mem_image, Equiv.apply_eq_iff_eq, exists_eq_right] }

/-- Isomorphic first-order `L`-structures satisfy the exact same monadic second-order sentences. -/
theorem Equiv.realize_msoSentence {L : _root_.FirstOrder.Language.{u, v}} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] (g : M ≃[L] N) (φ : MSOSentence L) :
    MSOSentence.Realize M φ ↔ MSOSentence.Realize N φ := by
  let _ := msoMSStructure L M
  let _ := msoMSStructure L N
  exact MSLanguage.Equiv.realize_sentence (Equiv.toMSOEquiv g) φ

/-- Embeds `Fin n` into `MSLanguage.BVar (List.replicate n false) false` by mapping `Fin.last` to
`BVar.zero` and `Fin.castSucc` via `BVar.succ`. -/
@[expose]
def finToMSOBVar : ∀ {n : ℕ}, Fin n → MSLanguage.BVar (List.replicate n false) false
  | 0, i => i.elim0
  | n + 1, ⟨i, hi⟩ =>
    if h : i = n then
      MSLanguage.BVar.zero
    else
      MSLanguage.BVar.succ (finToMSOBVar ⟨i, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hi) h⟩)

private def finEnvToMSOBVar {M : Type w} :
    ∀ {n : ℕ}, (Fin n → M) →
      ∀ ⦃b : Bool⦄, MSLanguage.BVar (List.replicate n false) b → Bool.rec M (Set M) b
  | 0, _, _, v => nomatch v
  | n + 1, xs, _, v => MSLanguage.BVar.cons (M := fun b ↦ Bool.rec M (Set M) b) (s₀ := false)
      (xs (Fin.last n)) (finEnvToMSOBVar (Fin.init xs)) v

private lemma finEnvToMSOBVar_snoc {M : Type w} {n : ℕ} (xs : Fin n → M) (a : M) :
    @finEnvToMSOBVar M (n + 1) (Fin.snoc xs a) =
      MSLanguage.BVar.cons (M := fun b ↦ Bool.rec M (Set M) b) (s₀ := false) a
        (finEnvToMSOBVar xs) := by
  funext b v
  cases v with
  | zero => simp only [finEnvToMSOBVar, MSLanguage.BVar.cons_zero, Fin.snoc_last]
  | succ u => simp only [finEnvToMSOBVar, MSLanguage.BVar.cons_succ, Fin.init_snoc]

private lemma finEnvToMSOBVar_finToMSOBVar {M : Type w} :
    ∀ {n : ℕ} (xs : Fin n → M) (i : Fin n),
      finEnvToMSOBVar xs (finToMSOBVar i) = xs i
  | 0, _, i => i.elim0
  | n + 1, xs, ⟨i, hi⟩ => by
    dsimp only [finToMSOBVar, finEnvToMSOBVar]
    split_ifs with h
    · subst h
      rfl
    · simp only [MSLanguage.BVar.cons_succ]
      rw [finEnvToMSOBVar_finToMSOBVar (Fin.init xs)]
      rfl

/-- Lifts a first-order `L`-term `t : L.Term α` to an individual-sorted multi-sorted term over
`toMSOMSLanguage L` along `g : α → β false`. -/
@[expose]
def Term.toMSOTerm {L : _root_.FirstOrder.Language.{u, v}} {α : Type z} {β : Bool → Type w}
    (g : α → β false) :
    L.Term α → (toMSOMSLanguage L).MSTerm β false
  | .var a => .var (g a)
  | .func f ts => .func (.ofFunc f) (fun i ↦ Term.toMSOTerm g (ts i))

private lemma Term.realize_toMSOTerm_bd {L : _root_.FirstOrder.Language.{u, v}} {M : Type w}
    [L.Structure M] {α : Type z} {β : Bool → Type w'} {n : ℕ} (g : α → β false)
    (v : ∀ b : Bool, β b → Bool.rec M (Set M) b) (xs : Fin n → M)
    (t : L.Term (α ⊕ Fin n)) :
    @MSLanguage.MSTerm.realize Bool (toMSOMSLanguage L) (fun b ↦ Bool.rec M (Set M) b)
      (msoMSStructure L M)
      (fun s ↦ β s ⊕ MSLanguage.BVar (List.replicate n false) s)
      (fun s ↦ Sum.elim (v s) (@finEnvToMSOBVar M n xs s)) false
      (Term.toMSOTerm (Sum.map g finToMSOBVar) t) =
    t.realize (Sum.elim (fun a ↦ v false (g a)) xs) := by
  induction t with
  | var x =>
    rcases x with a | i
    · rfl
    · exact finEnvToMSOBVar_finToMSOBVar xs i
  | func f ts ih =>
    change Structure.funMap f _ = Structure.funMap f _
    exact congrArg (Structure.funMap f) (funext ih)

/-- Lifts a first-order bounded formula `φ : L.BoundedFormula α n` to a bounded formula of
`toMSOMSLanguage L` in bound-variable context `List.replicate n false` along `g : α → β false`. -/
@[expose]
def BoundedFormula.toMSOBoundedFormula {L : _root_.FirstOrder.Language.{u, v}} {α : Type z}
    {β : Bool → Type w} (g : α → β false) :
    ∀ {n : ℕ}, L.BoundedFormula α n →
      (toMSOMSLanguage L).MSBoundedFormula β (List.replicate n false)
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ =>
    .equal (Term.toMSOTerm (Sum.map g finToMSOBVar) t₁)
      (Term.toMSOTerm (Sum.map g finToMSOBVar) t₂)
  | _, .rel R ts =>
    .rel (.ofRel R) (fun i ↦ Term.toMSOTerm (Sum.map g finToMSOBVar) (ts i))
  | _, .imp φ₁ φ₂ =>
    .imp (BoundedFormula.toMSOBoundedFormula g φ₁) (BoundedFormula.toMSOBoundedFormula g φ₂)
  | _, .all θ => .all false (BoundedFormula.toMSOBoundedFormula g θ)

private lemma BoundedFormula.realize_toMSOBoundedFormula
    {L : _root_.FirstOrder.Language.{u, v}} {M : Type w} [L.Structure M]
    {α : Type z} {β : Bool → Type w'} (g : α → β false)
    (v : ∀ b : Bool, β b → Bool.rec M (Set M) b) :
    ∀ {n : ℕ} (φ : L.BoundedFormula α n) (xs : Fin n → M),
      @MSLanguage.MSBoundedFormula.Realize Bool (toMSOMSLanguage L)
        (fun b ↦ Bool.rec M (Set M) b) (msoMSStructure L M) β (List.replicate n false)
        (BoundedFormula.toMSOBoundedFormula g φ) v (@finEnvToMSOBVar M n xs) ↔
      φ.Realize (fun a ↦ v false (g a)) xs
  | _, .falsum, _ => Iff.rfl
  | _, .equal t₁ t₂, xs => by
    change _ = _ ↔ _ = _
    rw [Term.realize_toMSOTerm_bd (M := M), Term.realize_toMSOTerm_bd (M := M)]
  | _, .rel R ts, xs => by
    change @Structure.RelMap L M _ _ R _ ↔ @Structure.RelMap L M _ _ R _
    exact iff_of_eq (congrArg (@Structure.RelMap L M _ _ R)
      (funext fun i ↦ Term.realize_toMSOTerm_bd g v xs (ts i)))
  | _, .imp φ₁ φ₂, xs =>
    imp_congr (BoundedFormula.realize_toMSOBoundedFormula g v φ₁ xs)
      (BoundedFormula.realize_toMSOBoundedFormula g v φ₂ xs)
  | _, .all θ, xs => by
    change (∀ a : M, _) ↔ ∀ a : M, _
    refine forall_congr' fun a ↦ ?_
    rw [← finEnvToMSOBVar_snoc xs a]
    exact BoundedFormula.realize_toMSOBoundedFormula g v θ (Fin.snoc xs a)

/-- Canonical syntactic embedding of a first-order `L`-sentence into `MSOSentence L`. -/
@[expose]
def Sentence.toMSOSentence {L : _root_.FirstOrder.Language.{u, v}} (φ : L.Sentence) :
    MSOSentence L :=
  BoundedFormula.toMSOBoundedFormula (β := fun _ ↦ Empty) Empty.elim φ

/-- An `L`-structure `M` satisfies `Sentence.toMSOSentence φ` in monadic second-order logic if and
only if `M` satisfies the first-order sentence `φ`. -/
@[simp, grind =]
theorem Sentence.realize_toMSOSentence {L : _root_.FirstOrder.Language.{u, v}} {M : Type w}
    [L.Structure M] (φ : L.Sentence) :
    MSOSentence.Realize M (Sentence.toMSOSentence φ) ↔ M ⊨ φ := by
  rw [MSOSentence.realize_iff, Sentence.Realize, Formula.Realize]
  have h := BoundedFormula.realize_toMSOBoundedFormula (L := L) (M := M)
    (β := fun _ ↦ Empty) Empty.elim (fun _ ↦ Empty.elim) φ default
  have henv : (@finEnvToMSOBVar M 0 default) = MSLanguage.BVar.elimNil :=
    MSLanguage.BVar.eq_elimNil _
  have hv : (fun a : Empty ↦ (Empty.elim (Empty.elim a) : M)) = default :=
    Subsingleton.elim _ _
  rwa [henv, hv] at h

/-! ### Signature and Canonical Structures of a Single Ternary Relation -/

/-- Relational first-order signature consisting of a single ternary relation symbol (`Unit` at
arity `3` and `PEmpty` at all other arities) and no function symbols. -/
@[expose]
def ternaryRelLanguage : _root_.FirstOrder.Language.{0, 0} where
  Functions _ := PEmpty
  Relations
    | 3 => Unit
    | _ => PEmpty

/-- The unique ternary relation symbol of `PaperLib.FirstOrder.Language.ternaryRelLanguage`. -/
abbrev ternaryRelSymb : ternaryRelLanguage.Relations 3 := ()

/-- `PaperLib.FirstOrder.Language.ternaryRelLanguage` is a relational language. -/
instance instIsRelationalTernaryRelLanguage : ternaryRelLanguage.IsRelational :=
  fun _ ↦ ⟨PEmpty.elim⟩

/-- Canonical `ternaryRelLanguage`-structure on `N` interpreting the unique ternary relation symbol
as `B : N → N → N → Prop`. -/
@[expose, instance_reducible]
def ternaryRelStructure {N : Type w} (B : N → N → N → Prop) :
    ternaryRelLanguage.Structure N where
  funMap f := PEmpty.elim f
  RelMap {n} r xs :=
    match n, r with
    | 3, () => B (xs 0) (xs 1) (xs 2)
    | 0, r => PEmpty.elim r
    | 1, r => PEmpty.elim r
    | 2, r => PEmpty.elim r
    | _ + 4, r => PEmpty.elim r

/-- Evaluation of `ternaryRelSymb` in `ternaryRelStructure B`. -/
@[simp]
theorem ternaryRelStructure_relMap {N : Type w} (B : N → N → N → Prop) (xs : Fin 3 → N) :
    (ternaryRelStructure B).RelMap ternaryRelSymb xs ↔ B (xs 0) (xs 1) (xs 2) :=
  Iff.rfl

/-- Any bijection `e : M ≃ N` intertwining ternary relations `B₁` and `B₂` induces a first-order
structure isomorphism `M ≃[ternaryRelLanguage] N`. -/
@[expose]
def ternaryRelEquivOfEquiv {M : Type w} {N : Type w'}
    {B₁ : M → M → M → Prop} {B₂ : N → N → N → Prop} (e : M ≃ N)
    (hB : ∀ x y z : M, B₁ x y z ↔ B₂ (e x) (e y) (e z)) :
    @_root_.FirstOrder.Language.Equiv ternaryRelLanguage M N
      (ternaryRelStructure B₁) (ternaryRelStructure B₂) :=
  let _ := ternaryRelStructure B₁
  let _ := ternaryRelStructure B₂
  { toFun := e
    invFun := e.symm
    left_inv := e.left_inv
    right_inv := e.right_inv
    map_fun' := fun f ↦ PEmpty.elim f
    map_rel' := fun {n} r xs ↦
      match n, r with
      | 3, () => (hB (xs 0) (xs 1) (xs 2)).symm
      | 0, r => PEmpty.elim r
      | 1, r => PEmpty.elim r
      | 2, r => PEmpty.elim r
      | _ + 4, r => PEmpty.elim r }

end MSO

end FirstOrder.Language

namespace Order

section DualForestBetweenness

universe w

/-- Order-theoretic tree/forest betweenness on a partially ordered type `P`: `y` lies strictly
between `x` and `z` when `x, y, z` are pairwise distinct, `{x, z}` admits a least upper bound `m`,
and either `x < y ≤ m` or `z < y ≤ m`. -/
@[expose]
def dualForestBetweenness (P : Type*) [PartialOrder P] (x y z : P) : Prop :=
  x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
    ∃ m : P, IsLUB ({x, z} : Set P) m ∧ ((x < y ∧ y ≤ m) ∨ (z < y ∧ y ≤ m))

/-- Definitional unfolding of `PaperLib.Order.dualForestBetweenness`. -/
theorem dualForestBetweenness_def (P : Type*) [PartialOrder P] (x y z : P) :
    dualForestBetweenness P x y z =
      (x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
        ∃ m : P, IsLUB ({x, z} : Set P) m ∧ ((x < y ∧ y ≤ m) ∨ (z < y ∧ y ≤ m))) :=
  rfl

/-- Characterization of `PaperLib.Order.dualForestBetweenness`. -/
@[grind =]
theorem dualForestBetweenness_iff {P : Type*} [PartialOrder P] {x y z : P} :
    dualForestBetweenness P x y z ↔
      x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
        ∃ m : P, IsLUB ({x, z} : Set P) m ∧ ((x < y ∧ y ≤ m) ∨ (z < y ∧ y ≤ m)) :=
  Iff.rfl

/-- When `{x, z}` admits a least upper bound (for instance in any join-complete poset),
`PaperLib.Order.dualForestBetweenness P x y z` is equivalent to pairwise distinctness,
`x < y ∨ z < y`, and `y` lying below every common upper bound of `{x, z}`. -/
theorem dualForestBetweenness_iff_forall_upperBounds {P : Type*} [PartialOrder P]
    (hJ : ∀ a b : P, ∃ m : P, IsLUB ({a, b} : Set P) m) {x y z : P} :
    dualForestBetweenness P x y z ↔
      x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ (x < y ∨ z < y) ∧ ∀ u : P, x ≤ u → z ≤ u → y ≤ u := by
  constructor
  · rintro ⟨hxy, hxz, hyz, m, hm, ⟨hxy_lt, hym⟩ | ⟨hzy_lt, hym⟩⟩
    · refine ⟨hxy, hxz, hyz, Or.inl hxy_lt, fun u hxu hzu ↦ hym.trans (hm.2 ?_)⟩
      rintro w (rfl | rfl); exacts [hxu, hzu]
    · refine ⟨hxy, hxz, hyz, Or.inr hzy_lt, fun u hxu hzu ↦ hym.trans (hm.2 ?_)⟩
      rintro w (rfl | rfl); exacts [hxu, hzu]
  · rintro ⟨hxy, hxz, hyz, hlt, hub⟩
    obtain ⟨m, hm⟩ := hJ x z
    have hym : y ≤ m := hub m (hm.1 (Set.mem_insert _ _)) (hm.1 (Set.mem_insert_of_mem _ rfl))
    refine ⟨hxy, hxz, hyz, m, hm, ?_⟩
    rcases hlt with hxy_lt | hzy_lt
    · exact Or.inl ⟨hxy_lt, hym⟩
    · exact Or.inr ⟨hzy_lt, hym⟩

/-- Endpoint symmetry of `PaperLib.Order.dualForestBetweenness`. -/
theorem dualForestBetweenness_symm {P : Type*} [PartialOrder P] {x y z : P} :
    dualForestBetweenness P x y z ↔ dualForestBetweenness P z y x := by
  have aux : ∀ {a b c : P},
      dualForestBetweenness P a b c → dualForestBetweenness P c b a := by
    rintro a b c ⟨hab, hac, hbc, m, hm, hbr⟩
    exact ⟨hbc.symm, hac.symm, hab.symm, m, Set.pair_comm a c ▸ hm, hbr.symm⟩
  exact ⟨aux, aux⟩

private lemma isLUB_pair_of_le {P : Type*} [PartialOrder P] {a b : P} (hab : a ≤ b) :
    IsLUB ({a, b} : Set P) b :=
  ⟨by rintro u (rfl | rfl); exacts [hab, le_rfl], fun _ hw ↦ hw (Set.mem_insert_of_mem a rfl)⟩

/-- Strict asymmetry in the second and third arguments: in any partial order `P`,
`PaperLib.Order.dualForestBetweenness P x y z` excludes
`PaperLib.Order.dualForestBetweenness P x z y`. -/
theorem dualForestBetweenness.not_swap_right {P : Type*} [PartialOrder P] {x y z : P}
    (h : dualForestBetweenness P x y z) :
    ¬ dualForestBetweenness P x z y := by
  rintro ⟨_, _, _, m₂, hm₂, hbr₂⟩
  rcases h with ⟨_, _, hyz, m₁, hm₁, hbr₁⟩
  rcases hbr₁ with ⟨hxy_lt, hym₁⟩ | ⟨hzy_lt, hym₁⟩
  · -- Case 1: `x < y ≤ m₁`; then `m₂ = y`, forcing `x < z ≤ y` and hence `m₁ = z`.
    obtain rfl : m₂ = y := hm₂.unique (isLUB_pair_of_le hxy_lt.le)
    rcases hbr₂ with ⟨hxz_lt, hzy_le⟩ | ⟨hyz_lt, hzy_le⟩
    · obtain rfl : m₁ = z := hm₁.unique (isLUB_pair_of_le hxz_lt.le)
      exact hyz (le_antisymm hym₁ hzy_le)
    · exact lt_irrefl z (lt_of_le_of_lt hzy_le hyz_lt)
  · -- Case 2: `z < y ≤ m₁`; then `y < z` is impossible, forcing `x < z ≤ m₂` and `m₁ = z`.
    rcases hbr₂ with ⟨hxz_lt, _⟩ | ⟨hyz_lt, _⟩
    · obtain rfl : m₁ = z := hm₁.unique (isLUB_pair_of_le hxz_lt.le)
      exact not_le_of_gt hzy_lt hym₁
    · exact lt_asymm hzy_lt hyz_lt

/-- Four-point tree-betweenness axiom: in any order-theoretic tree (a dual forest poset with
binary least upper bounds), `dualForestBetweenness P x y z` and `w ≠ y` imply
`dualForestBetweenness P x y w ∨ dualForestBetweenness P w y z`. -/
theorem dualForestBetweenness.four_point {P : Type*} [PartialOrder P]
    (hF : _root_.Order.IsDualForestPoset P)
    (hJ : ∀ a b : P, ∃ m : P, IsLUB ({a, b} : Set P) m)
    {x y z : P} (h : dualForestBetweenness P x y z) (w : P) (hwy : w ≠ y) :
    dualForestBetweenness P x y w ∨ dualForestBetweenness P w y z := by
  rcases h with ⟨hxy, hxz, hyz, m, hm, ⟨hxy_lt, hy_le_m⟩ | ⟨hzy_lt, hy_le_m⟩⟩
  · obtain ⟨m₁, hm₁⟩ := hJ x w
    have hx_le_m₁ : x ≤ m₁ := hm₁.1 (Set.mem_insert _ _)
    have hw_le_m₁ : w ≤ m₁ := hm₁.1 (Set.mem_insert_of_mem _ rfl)
    rcases hF hxy_lt.le hx_le_m₁ with hy_le_m₁ | hm₁_le_y
    · have hxw : x ≠ w := by
        rintro rfl
        obtain rfl : m₁ = x := hm₁.unique (isLUB_pair_of_le le_rfl)
        exact not_le_of_gt hxy_lt hy_le_m₁
      exact Or.inl ⟨hxy, hxw, hwy.symm, m₁, hm₁, Or.inl ⟨hxy_lt, hy_le_m₁⟩⟩
    · rcases lt_or_eq_of_le hm₁_le_y with hm₁_lt_y | rfl
      · have hw_lt_y : w < y := lt_of_le_of_lt hw_le_m₁ hm₁_lt_y
        have hwz : w ≠ z := by
          rintro rfl
          obtain rfl : m₁ = m := hm₁.unique hm
          exact not_le_of_gt hm₁_lt_y hy_le_m
        obtain ⟨m₂, hm₂⟩ := hJ w z
        have hw_le_m₂ : w ≤ m₂ := hm₂.1 (Set.mem_insert _ _)
        have hz_le_m₂ : z ≤ m₂ := hm₂.1 (Set.mem_insert_of_mem _ rfl)
        have hy_le_m₂ : y ≤ m₂ := by
          rcases hF hw_le_m₁ hw_le_m₂ with hm₁_le_m₂ | hm₂_le_m₁
          · exact hy_le_m.trans (hm.2 fun u hu ↦ by
              rcases hu with rfl | rfl
              · exact hx_le_m₁.trans hm₁_le_m₂
              · exact hz_le_m₂)
          · have hm_le_m₁ : m ≤ m₁ := hm.2 fun u hu ↦ by
              rcases hu with rfl | rfl
              · exact hx_le_m₁
              · exact hz_le_m₂.trans hm₂_le_m₁
            exact (not_le_of_gt hm₁_lt_y (hy_le_m.trans hm_le_m₁)).elim
        exact Or.inr ⟨hwy, hwz, hyz, m₂, hm₂, Or.inl ⟨hw_lt_y, hy_le_m₂⟩⟩
      · have hxw : x ≠ w := by
          rintro rfl
          obtain rfl : m₁ = x := hm₁.unique (isLUB_pair_of_le le_rfl)
          exact hxy rfl
        exact Or.inl ⟨hxy, hxw, hwy.symm, m₁, hm₁, Or.inl ⟨hxy_lt, le_rfl⟩⟩
  · have hm' : IsLUB ({z, x} : Set P) m := Set.pair_comm x z ▸ hm
    obtain ⟨m₁, hm₁⟩ := hJ z w
    have hz_le_m₁ : z ≤ m₁ := hm₁.1 (Set.mem_insert _ _)
    have hw_le_m₁ : w ≤ m₁ := hm₁.1 (Set.mem_insert_of_mem _ rfl)
    rcases hF hzy_lt.le hz_le_m₁ with hy_le_m₁ | hm₁_le_y
    · have hzw : z ≠ w := by
        rintro rfl
        obtain rfl : m₁ = z := hm₁.unique (isLUB_pair_of_le le_rfl)
        exact not_le_of_gt hzy_lt hy_le_m₁
      exact Or.inr (dualForestBetweenness_symm.mp
        ⟨hyz.symm, hzw, hwy.symm, m₁, hm₁, Or.inl ⟨hzy_lt, hy_le_m₁⟩⟩)
    · rcases lt_or_eq_of_le hm₁_le_y with hm₁_lt_y | rfl
      · have hw_lt_y : w < y := lt_of_le_of_lt hw_le_m₁ hm₁_lt_y
        have hwx : w ≠ x := by
          rintro rfl
          obtain rfl : m₁ = m := hm₁.unique hm'
          exact not_le_of_gt hm₁_lt_y hy_le_m
        obtain ⟨m₂, hm₂⟩ := hJ w x
        have hw_le_m₂ : w ≤ m₂ := hm₂.1 (Set.mem_insert _ _)
        have hx_le_m₂ : x ≤ m₂ := hm₂.1 (Set.mem_insert_of_mem _ rfl)
        have hy_le_m₂ : y ≤ m₂ := by
          rcases hF hw_le_m₁ hw_le_m₂ with hm₁_le_m₂ | hm₂_le_m₁
          · exact hy_le_m.trans (hm'.2 fun u hu ↦ by
              rcases hu with rfl | rfl
              · exact hz_le_m₁.trans hm₁_le_m₂
              · exact hx_le_m₂)
          · have hm_le_m₁ : m ≤ m₁ := hm'.2 fun u hu ↦ by
              rcases hu with rfl | rfl
              · exact hz_le_m₁
              · exact hx_le_m₂.trans hm₂_le_m₁
            exact (not_le_of_gt hm₁_lt_y (hy_le_m.trans hm_le_m₁)).elim
        exact Or.inl (dualForestBetweenness_symm.mpr
          ⟨hwy, hwx, hxy.symm, m₂, hm₂, Or.inl ⟨hw_lt_y, hy_le_m₂⟩⟩)
      · have hzw : z ≠ w := by
          rintro rfl
          obtain rfl : m₁ = z := hm₁.unique (isLUB_pair_of_le le_rfl)
          exact hyz.symm rfl
        exact Or.inr (dualForestBetweenness_symm.mp
          ⟨hyz.symm, hzw, hwy.symm, m₁, hm₁, Or.inl ⟨hzy_lt, le_rfl⟩⟩)

private lemma orderIso_isLUB_pair {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    (e : P ≃o Q) {x z m : P} (hm : IsLUB ({x, z} : Set P) m) :
    IsLUB ({e x, e z} : Set Q) (e m) := by
  refine ⟨?_, fun w hw ↦ (e.le_symm_apply).mp (hm.2 ?_)⟩
  · rintro u (rfl | rfl)
    · exact e.map_rel_iff.mpr (hm.1 (Set.mem_insert _ _))
    · exact e.map_rel_iff.mpr (hm.1 (Set.mem_insert_of_mem _ rfl))
  · rintro u (rfl | rfl)
    · exact (e.le_symm_apply).mpr (hw (Set.mem_insert _ _))
    · exact (e.le_symm_apply).mpr (hw (Set.mem_insert_of_mem _ rfl))

private lemma orderIso_dualForestBetweenness_mp {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    (e : P ≃o Q) {x y z : P} (h : dualForestBetweenness P x y z) :
    dualForestBetweenness Q (e x) (e y) (e z) := by
  rcases h with ⟨hxy, hxz, hyz, m, hm, hbr⟩
  refine ⟨e.injective.ne hxy, e.injective.ne hxz, e.injective.ne hyz, e m,
    orderIso_isLUB_pair e hm, ?_⟩
  rcases hbr with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨e.lt_iff_lt.mpr h1, e.map_rel_iff.mpr h2⟩
  · exact Or.inr ⟨e.lt_iff_lt.mpr h1, e.map_rel_iff.mpr h2⟩

end DualForestBetweenness

end Order

namespace OrderIso

/-- Order isomorphisms preserve and reflect `PaperLib.Order.dualForestBetweenness`. -/
theorem dualForestBetweenness_iff {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    (e : P ≃o Q) {x y z : P} :
    PaperLib.Order.dualForestBetweenness Q (e x) (e y) (e z) ↔
      PaperLib.Order.dualForestBetweenness P x y z :=
  ⟨fun h ↦ by
    simpa only [OrderIso.symm_apply_apply] using
      PaperLib.Order.orderIso_dualForestBetweenness_mp e.symm h,
   PaperLib.Order.orderIso_dualForestBetweenness_mp e⟩

end OrderIso

namespace Order

section DualForestBetweenness

universe w

/-- On any linear order `L`, `PaperLib.Order.dualForestBetweenness L x y z` coincides with strict
linear betweenness `(x < y ∧ y < z) ∨ (z < y ∧ y < x)`. -/
theorem dualForestBetweenness_linearOrder_iff {L : Type*} [LinearOrder L] {x y z : L} :
    dualForestBetweenness L x y z ↔ (x < y ∧ y < z) ∨ (z < y ∧ y < x) := by
  constructor
  · rintro ⟨hxy, _, hyz, m, hm, hbr⟩
    obtain rfl : m = max x z := hm.unique isLUB_pair
    rcases le_total x z with hle | hle
    · rw [max_eq_right hle] at hbr
      rcases hbr with ⟨hxy_lt, hyz_le⟩ | ⟨hzy_lt, hyz_le⟩
      · exact Or.inl ⟨hxy_lt, lt_of_le_of_ne hyz_le hyz⟩
      · exact (lt_irrefl z (lt_of_lt_of_le hzy_lt hyz_le)).elim
    · rw [max_eq_left hle] at hbr
      rcases hbr with ⟨hxy_lt, hyx_le⟩ | ⟨hzy_lt, hyx_le⟩
      · exact (lt_irrefl x (lt_of_lt_of_le hxy_lt hyx_le)).elim
      · exact Or.inr ⟨hzy_lt, lt_of_le_of_ne hyx_le hxy.symm⟩
  · rintro (⟨hxy, hyz⟩ | ⟨hzy, hyx⟩)
    · refine ⟨hxy.ne, (hxy.trans hyz).ne, hyz.ne, max x z, isLUB_pair, Or.inl ⟨hxy, ?_⟩⟩
      rw [max_eq_right (hxy.trans hyz).le]
      exact hyz.le
    · refine ⟨hyx.ne', (hzy.trans hyx).ne', hzy.ne', max x z, isLUB_pair, Or.inr ⟨hzy, ?_⟩⟩
      rw [max_eq_left (hzy.trans hyx).le]
      exact hyx.le

/-- A ternary relation `B` on `N : Type w` is an **induced dual-forest tree betweenness** (induced
betweenness in an order-theoretic tree) if `N` embeds injectively into a join-complete dual forest
poset `P : Type w` (every principal upper set is a chain and every pair admits a least upper bound)
so that `B` is the pullback of `PaperLib.Order.dualForestBetweenness P`. -/
@[expose]
def IsInducedDualForestTreeBetweenness {N : Type w} (B : N → N → N → Prop) : Prop :=
  ∃ (P : Type w) (_ : PartialOrder P),
    _root_.Order.IsDualForestPoset P ∧ (∀ x z : P, ∃ m : P, IsLUB ({x, z} : Set P) m) ∧
      ∃ f : N → P, Function.Injective f ∧
        ∀ x y z : N, B x y z ↔ dualForestBetweenness P (f x) (f y) (f z)

/-- Definitional unfolding of `PaperLib.Order.IsInducedDualForestTreeBetweenness`. -/
theorem isInducedDualForestTreeBetweenness_def {N : Type w} (B : N → N → N → Prop) :
    IsInducedDualForestTreeBetweenness B =
      (∃ (P : Type w) (_ : PartialOrder P),
        _root_.Order.IsDualForestPoset P ∧ (∀ x z : P, ∃ m : P, IsLUB ({x, z} : Set P) m) ∧
          ∃ f : N → P, Function.Injective f ∧
            ∀ x y z : N, B x y z ↔ dualForestBetweenness P (f x) (f y) (f z)) :=
  rfl

/-- Characterization of `PaperLib.Order.IsInducedDualForestTreeBetweenness`. -/
@[grind =]
theorem isInducedDualForestTreeBetweenness_iff {N : Type w} {B : N → N → N → Prop} :
    IsInducedDualForestTreeBetweenness B ↔
      ∃ (P : Type w) (_ : PartialOrder P),
        _root_.Order.IsDualForestPoset P ∧ (∀ x z : P, ∃ m : P, IsLUB ({x, z} : Set P) m) ∧
          ∃ f : N → P, Function.Injective f ∧
            ∀ x y z : N, B x y z ↔ dualForestBetweenness P (f x) (f y) (f z) :=
  Iff.rfl

/-- Every induced dual-forest tree betweenness is symmetric in its outer arguments. -/
theorem IsInducedDualForestTreeBetweenness.symm {N : Type w} {B : N → N → N → Prop}
    (hB : IsInducedDualForestTreeBetweenness B) {x y z : N} :
    B x y z ↔ B z y x := by
  rcases hB with ⟨P, instP, _, _, f, _, hiff⟩
  let _ := instP
  exact (hiff x y z).trans (dualForestBetweenness_symm.trans (hiff z y x).symm)

/-- Every induced dual-forest tree betweenness is asymmetric in its middle and right arguments. -/
theorem IsInducedDualForestTreeBetweenness.not_swap_right {N : Type w} {B : N → N → N → Prop}
    (hB : IsInducedDualForestTreeBetweenness B) {x y z : N} (h : B x y z) :
    ¬ B x z y := by
  rcases hB with ⟨P, instP, _, _, f, _, hiff⟩
  let _ := instP
  intro h'
  exact ((hiff x y z).mp h).not_swap_right ((hiff x z y).mp h')

/-- Every induced dual-forest tree betweenness satisfies the $4$-point tree-betweenness axiom:
`B x y z` and `w ≠ y` imply `B x y w ∨ B w y z`. -/
theorem IsInducedDualForestTreeBetweenness.four_point {N : Type w} {B : N → N → N → Prop}
    (hB : IsInducedDualForestTreeBetweenness B) {x y z : N} (h : B x y z)
    (w : N) (hwy : w ≠ y) :
    B x y w ∨ B w y z := by
  rcases hB with ⟨P, instP, hF, hJ, f, hf, hiff⟩
  let _ := instP
  rcases dualForestBetweenness.four_point hF hJ ((hiff x y z).mp h) (f w) (hf.ne hwy) with
    h1 | h2
  · exact Or.inl ((hiff x y w).mpr h1)
  · exact Or.inr ((hiff w y z).mpr h2)

/-- Transport of `PaperLib.Order.IsInducedDualForestTreeBetweenness` along a bijection
`e : M ≃ N` within the same universe intertwining ternary relations `B₁` and `B₂`. -/
theorem IsInducedDualForestTreeBetweenness.congr {M N : Type w}
    {B₁ : M → M → M → Prop} {B₂ : N → N → N → Prop}
    (h₁ : IsInducedDualForestTreeBetweenness B₁) (e : M ≃ N)
    (he : ∀ x y z : M, B₁ x y z ↔ B₂ (e x) (e y) (e z)) :
    IsInducedDualForestTreeBetweenness B₂ := by
  rcases h₁ with ⟨P, instP, hF, hJ, f, hf, hiff⟩
  refine ⟨P, instP, hF, hJ, f ∘ e.symm, hf.comp e.symm.injective, fun x y z ↦ ?_⟩
  have hx := he (e.symm x) (e.symm y) (e.symm z)
  simp only [Equiv.apply_symm_apply] at hx
  exact hx.symm.trans (hiff (e.symm x) (e.symm y) (e.symm z))

/-- Isomorphism invariance of `PaperLib.Order.IsInducedDualForestTreeBetweenness` along a
bijection `e` within the same universe intertwining `B₁` and `B₂`. -/
theorem isInducedDualForestTreeBetweenness_iff_of_equiv {M N : Type w}
    {B₁ : M → M → M → Prop} {B₂ : N → N → N → Prop} (e : M ≃ N)
    (he : ∀ x y z : M, B₁ x y z ↔ B₂ (e x) (e y) (e z)) :
    IsInducedDualForestTreeBetweenness B₁ ↔ IsInducedDualForestTreeBetweenness B₂ :=
  ⟨fun h ↦ h.congr e he, fun h ↦ h.congr e.symm fun x y z ↦ by
    simpa only [Equiv.apply_symm_apply] using (he (e.symm x) (e.symm y) (e.symm z)).symm⟩

/-- Every ternary relation pulled back along an injection `f : N → P` from a join-complete dual
forest poset `P` in the same universe satisfies
`PaperLib.Order.IsInducedDualForestTreeBetweenness`. -/
theorem isInducedDualForestTreeBetweenness_of_injective {N P : Type w} [PartialOrder P]
    (hF : _root_.Order.IsDualForestPoset P)
    (hJ : ∀ x z : P, ∃ m : P, IsLUB ({x, z} : Set P) m)
    {f : N → P} (hf : Function.Injective f) :
    IsInducedDualForestTreeBetweenness
      (fun x y z : N ↦ dualForestBetweenness P (f x) (f y) (f z)) :=
  ⟨P, ‹PartialOrder P›, hF, hJ, f, hf, fun _ _ _ ↦ Iff.rfl⟩

/-- The full betweenness relation `PaperLib.Order.dualForestBetweenness P` of any join-complete
dual forest poset `P` satisfies `PaperLib.Order.IsInducedDualForestTreeBetweenness`. -/
theorem isInducedDualForestTreeBetweenness_dualForestBetweenness (P : Type w) [PartialOrder P]
    (hF : _root_.Order.IsDualForestPoset P)
    (hJ : ∀ x z : P, ∃ m : P, IsLUB ({x, z} : Set P) m) :
    IsInducedDualForestTreeBetweenness (dualForestBetweenness P) :=
  isInducedDualForestTreeBetweenness_of_injective hF hJ Function.injective_id

/-- The full betweenness relation `PaperLib.Order.dualForestBetweenness P` of any join-semilattice
dual forest poset `P` satisfies `PaperLib.Order.IsInducedDualForestTreeBetweenness`. -/
theorem isInducedDualForestTreeBetweenness_of_semilatticeSup (P : Type w) [SemilatticeSup P]
    (hF : _root_.Order.IsDualForestPoset P) :
    IsInducedDualForestTreeBetweenness (dualForestBetweenness P) :=
  isInducedDualForestTreeBetweenness_dualForestBetweenness P hF fun x z ↦ ⟨x ⊔ z, isLUB_pair⟩

/-- On any finite upward-directed dual forest poset `N`, `PaperLib.Order.dualForestBetweenness N`
satisfies `PaperLib.Order.IsInducedDualForestTreeBetweenness`, and when `N` is nonempty it admits a
greatest root `r` so that every binary least upper bound exists in `N`. -/
theorem isInducedDualForestTreeBetweenness_of_finite_dualForestPoset (N : Type w) [PartialOrder N]
    [Finite N] (hF : _root_.Order.IsDualForestPoset N) [IsDirectedOrder N] :
    IsInducedDualForestTreeBetweenness (dualForestBetweenness N) ∧
      (Nonempty N → ∃ r : N, (∀ x : N, x ≤ r) ∧ ∀ x z : N, ∃ m : N, IsLUB ({x, z} : Set N) m) := by
  have hnonempty :
      Nonempty N → ∃ r : N, (∀ x : N, x ≤ r) ∧ ∀ x z : N, ∃ m : N, IsLUB ({x, z} : Set N) m := by
    rintro ⟨x₀⟩
    -- Step 1: Exhibit a greatest element `r` using finiteness and upward-directedness.
    obtain ⟨r, _, hr_max⟩ := Set.univ.toFinite.exists_maximal ⟨x₀, trivial⟩
    have hr_top : ∀ x : N, x ≤ r := fun x ↦
      let ⟨u, hru, hxu⟩ := exists_ge_ge r x
      hxu.trans (hr_max trivial hru)
    -- Step 2: Any minimal element of the finite chain of common upper bounds is `IsLUB {x, z}`.
    refine ⟨r, hr_top, fun x z ↦ ?_⟩
    let U : Set N := {w : N | x ≤ w ∧ z ≤ w}
    obtain ⟨m, hmU, hm_min⟩ := U.toFinite.exists_minimal ⟨r, hr_top x, hr_top z⟩
    refine ⟨m, ⟨by rintro u (rfl | rfl); exacts [hmU.1, hmU.2], fun w hw ↦ ?_⟩⟩
    have hwU : w ∈ U := ⟨hw (Set.mem_insert x {z}), hw (Set.mem_insert_of_mem x rfl)⟩
    rcases hF hmU.1 hwU.1 with hmw | hwm
    · exact hmw
    · exact hm_min hwU hwm
  have hJ : ∀ x z : N, ∃ m : N, IsLUB ({x, z} : Set N) m := fun x z ↦
    (hnonempty ⟨x⟩).choose_spec.2 x z
  exact ⟨isInducedDualForestTreeBetweenness_dualForestBetweenness N hF hJ, hnonempty⟩

/-- For every linearly ordered type `L`, strict linear betweenness
`(x < y ∧ y < z) ∨ (z < y ∧ y < x)` satisfies
`PaperLib.Order.IsInducedDualForestTreeBetweenness`. -/
theorem isInducedDualForestTreeBetweenness_linearBetweenness (L : Type w) [LinearOrder L] :
    IsInducedDualForestTreeBetweenness (fun x y z : L ↦ (x < y ∧ y < z) ∨ (z < y ∧ y < x)) :=
  ⟨L, inferInstance, _root_.Order.IsDualForestPoset.of_linearOrder L,
    fun _ _ ↦ ⟨_, isLUB_pair⟩, id, Function.injective_id,
    fun _ _ _ ↦ dualForestBetweenness_linearOrder_iff.symm⟩

/-- Sharpness / non-tautology witness on `Fin 3`: the irreflexive symmetric relation holding on all
pairwise distinct triples fails `PaperLib.Order.IsInducedDualForestTreeBetweenness` because
`(0, 1, 2)` and `(0, 2, 1)` cannot simultaneously hold in any partial order. -/
theorem not_isInducedDualForestTreeBetweenness_fin_three_distinct :
    ¬ IsInducedDualForestTreeBetweenness
        (fun x y z : Fin 3 ↦ x ≠ y ∧ x ≠ z ∧ y ≠ z) := by
  rintro ⟨P, instP, _, _, f, _, hiff⟩
  let _ := instP
  have h012 : dualForestBetweenness P (f 0) (f 1) (f 2) := (hiff 0 1 2).mp (by decide)
  have h021 : dualForestBetweenness P (f 0) (f 2) (f 1) := (hiff 0 2 1).mp (by decide)
  exact h012.not_swap_right h021

/-- Four-point sharpness witness on `Fin 4`: the symmetric irreflexive relation
`{(0, 1, 2), (2, 1, 0)}` satisfies middle-right asymmetry yet fails
`PaperLib.Order.IsInducedDualForestTreeBetweenness` because it violates the $4$-point
tree-betweenness axiom at `w = 3`. -/
theorem not_isInducedDualForestTreeBetweenness_fin_four_single_pair :
    ¬ IsInducedDualForestTreeBetweenness
        (fun x y z : Fin 4 ↦ (x = 0 ∧ y = 1 ∧ z = 2) ∨ (x = 2 ∧ y = 1 ∧ z = 0)) := by
  intro hB
  rcases hB.four_point (x := 0) (y := 1) (z := 2) (Or.inl ⟨rfl, rfl, rfl⟩) 3 (by decide) with
    h013 | h312
  · simp at h013
  · simp at h312

/-- Non-vacuity and non-tautology witness: there exists a nontrivial finite type carrying both a
ternary relation satisfying `PaperLib.Order.IsInducedDualForestTreeBetweenness` and an irreflexive
symmetric ternary relation failing it. -/
theorem exists_nontrivial_not_isInducedDualForestTreeBetweenness :
    ∃ (N : Type) (_ : Finite N) (_ : Nontrivial N) (B₁ B₂ : N → N → N → Prop),
      IsInducedDualForestTreeBetweenness B₁ ∧ ¬ IsInducedDualForestTreeBetweenness B₂ :=
  ⟨Fin 3, inferInstance, inferInstance,
    fun x y z ↦ (x < y ∧ y < z) ∨ (z < y ∧ y < x),
    fun x y z ↦ x ≠ y ∧ x ≠ z ∧ y ≠ z,
    isInducedDualForestTreeBetweenness_linearBetweenness (Fin 3),
    not_isInducedDualForestTreeBetweenness_fin_three_distinct⟩

/-! ### Courcelle's Conjecture on Monadic Second-Order Definability of Induced O-Tree Betweenness -/

/-- Universe-indexed formulation of Courcelle's conjecture in universe `w`: there exists a single
monadic second-order sentence `φ` over `PaperLib.FirstOrder.Language.ternaryRelLanguage`
characterizing `PaperLib.Order.IsInducedDualForestTreeBetweenness` across all ternary structures in
`Type w`. -/
@[expose]
def InducedOTreeBetweennessMSOConjectureInUniv : Prop :=
  ∃ φ : PaperLib.FirstOrder.Language.MSOSentence
      PaperLib.FirstOrder.Language.ternaryRelLanguage,
    ∀ ⦃N : Type w⦄ (B : N → N → N → Prop),
      @PaperLib.FirstOrder.Language.MSOSentence.Realize
        PaperLib.FirstOrder.Language.ternaryRelLanguage N
        (PaperLib.FirstOrder.Language.ternaryRelStructure B) φ ↔
        IsInducedDualForestTreeBetweenness B

/-- **Courcelle's Induced O-Tree Betweenness MSO Conjecture**: the class of ternary relational
structures `(N, B)` isomorphic to an induced betweenness relation of an order-theoretic tree
(`PaperLib.Order.IsInducedDualForestTreeBetweenness B`) is axiomatizable by a monadic second-order
sentence over the single-ternary-relation signature
`PaperLib.FirstOrder.Language.ternaryRelLanguage`.

Formulated as an open problem in Bruno Courcelle, "Axiomatization of betweenness in order-theoretic
trees," *Logical Methods in Computer Science* **17**(1) (2021), Paper 11, Conjecture 3.24. -/
@[expose]
def InducedOTreeBetweennessMSOConjecture : Prop :=
  ∃ φ : PaperLib.FirstOrder.Language.MSOSentence
      PaperLib.FirstOrder.Language.ternaryRelLanguage,
    ∀ ⦃N : Type⦄ (B : N → N → N → Prop),
      @PaperLib.FirstOrder.Language.MSOSentence.Realize
        PaperLib.FirstOrder.Language.ternaryRelLanguage N
        (PaperLib.FirstOrder.Language.ternaryRelStructure B) φ ↔
        IsInducedDualForestTreeBetweenness B

/-- Definitional unfolding of `PaperLib.Order.InducedOTreeBetweennessMSOConjecture`. -/
theorem inducedOTreeBetweennessMSOConjecture_def :
    InducedOTreeBetweennessMSOConjecture =
      (∃ φ : PaperLib.FirstOrder.Language.MSOSentence
          PaperLib.FirstOrder.Language.ternaryRelLanguage,
        ∀ ⦃N : Type⦄ (B : N → N → N → Prop),
          @PaperLib.FirstOrder.Language.MSOSentence.Realize
            PaperLib.FirstOrder.Language.ternaryRelLanguage N
            (PaperLib.FirstOrder.Language.ternaryRelStructure B) φ ↔
            IsInducedDualForestTreeBetweenness B) :=
  rfl

/-- Characterization of `PaperLib.Order.InducedOTreeBetweennessMSOConjecture`. -/
@[grind =]
theorem inducedOTreeBetweennessMSOConjecture_iff :
    InducedOTreeBetweennessMSOConjecture ↔
      ∃ φ : PaperLib.FirstOrder.Language.MSOSentence
          PaperLib.FirstOrder.Language.ternaryRelLanguage,
        ∀ ⦃N : Type⦄ (B : N → N → N → Prop),
          @PaperLib.FirstOrder.Language.MSOSentence.Realize
            PaperLib.FirstOrder.Language.ternaryRelLanguage N
            (PaperLib.FirstOrder.Language.ternaryRelStructure B) φ ↔
            IsInducedDualForestTreeBetweenness B :=
  Iff.rfl

/-- Restriction of Courcelle's conjecture to countable ternary structures `(N, B)`. -/
@[expose]
def CountableInducedOTreeBetweennessMSOConjecture : Prop :=
  ∃ φ : PaperLib.FirstOrder.Language.MSOSentence
      PaperLib.FirstOrder.Language.ternaryRelLanguage,
    ∀ ⦃N : Type⦄ [Countable N] (B : N → N → N → Prop),
      @PaperLib.FirstOrder.Language.MSOSentence.Realize
        PaperLib.FirstOrder.Language.ternaryRelLanguage N
        (PaperLib.FirstOrder.Language.ternaryRelStructure B) φ ↔
        IsInducedDualForestTreeBetweenness B

/-- Conditional specialization: `PaperLib.Order.InducedOTreeBetweennessMSOConjecture` implies its
countable restriction `PaperLib.Order.CountableInducedOTreeBetweennessMSOConjecture`. -/
theorem InducedOTreeBetweennessMSOConjecture.countable
    (h : InducedOTreeBetweennessMSOConjecture) :
    CountableInducedOTreeBetweennessMSOConjecture :=
  let ⟨φ, hφ⟩ := h
  ⟨φ, fun _ _ B ↦ hφ B⟩

end DualForestBetweenness

end Order

end PaperLib
