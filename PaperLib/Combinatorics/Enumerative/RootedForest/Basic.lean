module

public import PaperLib.Combinatorics.RecursiveTree.OrderedTree
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Nat.Factorial.Basic

import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Basic.Finite.Prod
import Mathlib.Basic.Finite.Sigma
import Mathlib.Data.List.OfFn
import Mathlib.Data.Set.Finite.Range

/-!
# Non-Planar Rooted Trees, Rooted Forests, and Automorphism Cardinalities

This module defines isomorphism classes of non-planar `Ω`-decorated rooted trees
(`PaperLib.RootedForest.Tree Ω`) and rooted forests (`PaperLib.RootedForest.Forest Ω`), built as
the child-permutation quotient of `OrderedTree Ω` from
`PaperLib.Combinatorics.RecursiveTree.OrderedTree`:
1. **Child-permutation equivalence on `OrderedTree Ω`**: `PaperLib.OrderedTree.PermEqv`,
   equivalence laws, `PaperLib.OrderedTree.permSetoid`, permutation and `Forall₂` invariance,
   invariant vertex counts and root labels, decidability under `[DecidableEq Ω]`, and degree-wise
   finiteness.
2. **Non-planar rooted trees and rooted forests**: `PaperLib.RootedForest.Tree Ω` and
   `PaperLib.RootedForest.Forest Ω`, the quotient map `PaperLib.RootedForest.Tree.ofOrdered`, the
   grafting operator `PaperLib.RootedForest.Tree.bPlus` and its inverse
   `PaperLib.RootedForest.Tree.bPlusEquiv`, structural induction/recursion
   (`PaperLib.RootedForest.Tree.ind`, `PaperLib.RootedForest.Tree.recOn`), vertex counts
   (`PaperLib.RootedForest.Tree.vertexCount`, `PaperLib.RootedForest.Forest.vertexCount`), leaf
   counts and linearity (`PaperLib.RootedForest.Tree.leafCount`,
   `PaperLib.RootedForest.Tree.isLinear`), automorphism cardinalities
   (`PaperLib.RootedForest.Forest.multisetSymm`, `PaperLib.RootedForest.Forest.autCard`,
   `PaperLib.RootedForest.Tree.autCard`) with small-tree evaluations, and degree-wise finiteness.

## Main definitions

- `PaperLib.OrderedTree.PermEqv`, `PaperLib.OrderedTree.permSetoid`,
  `PaperLib.OrderedTree.decidePermEqv`, `PaperLib.OrderedTree.instDecidableRelPermEqv`:
  child-permutation equivalence on `OrderedTree Ω`, its setoid, and decidability.
- `PaperLib.RootedForest.Tree`, `PaperLib.RootedForest.Forest`: isomorphism classes of non-planar
  `Ω`-decorated rooted trees and rooted forests.
- `PaperLib.RootedForest.Tree.ofOrdered`, `PaperLib.RootedForest.Tree.bPlus`,
  `PaperLib.RootedForest.Tree.rootLabel`, `PaperLib.RootedForest.Tree.children`,
  `PaperLib.RootedForest.Tree.bPlusEquiv`, `PaperLib.RootedForest.Tree.recOn`: quotient
  projection, grafting bijection $B_+$, root label and child multiset extractors, and recursion.
- `PaperLib.RootedForest.Tree.vertexCount`, `PaperLib.RootedForest.Forest.vertexCount`,
  `PaperLib.RootedForest.Tree.leafCount`, `PaperLib.RootedForest.Tree.isLinear`: vertex counts,
  leaf counts, and linearity.
- `PaperLib.RootedForest.Forest.multisetSymm`, `PaperLib.RootedForest.Forest.autCard`,
  `PaperLib.RootedForest.Tree.autCard`: symmetry factors and automorphism group cardinalities.

## Main results

- `PaperLib.OrderedTree.PermEqv.node_perm`, `PaperLib.OrderedTree.PermEqv.node_forall₂`,
  `PaperLib.OrderedTree.PermEqv.nodeCount_eq`, `PaperLib.OrderedTree.PermEqv.label_eq`:
  invariance of `PermEqv`, vertex counts, and root labels.
- `PaperLib.RootedForest.Tree.bPlus_rootLabel_children`, `PaperLib.RootedForest.Tree.bPlus_inj`,
  `PaperLib.RootedForest.Tree.ind`, `PaperLib.RootedForest.Tree.recOn_bPlus`: structural
  bijection, induction, and recursion laws.
- `PaperLib.RootedForest.Tree.autCard_bPlus`, `PaperLib.RootedForest.Tree.autCard_pos`,
  `PaperLib.RootedForest.Forest.autCard_pos`, `PaperLib.RootedForest.Tree.finite_vertexCount_eq`,
  `PaperLib.RootedForest.Forest.finite_vertexCount_eq`: automorphism formulas, positivity, and
  degree-wise finiteness.

## References

- François Bergeron, Gilbert Labelle, and Pierre Leroux, *Combinatorial Species and Tree-like
  Structures*, Cambridge University Press (1997), DOI: `10.1017/cbo9781107325913`.
- Alain Connes and Dirk Kreimer, *Hopf Algebras, Renormalization and Noncommutative Geometry*,
  Communications in Mathematical Physics (1998), DOI: `10.1007/s002200050499`.
- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, Cambridge University Press
  (2009), DOI: `10.1017/cbo9780511801655`.
- Loïc Foissy, *Les algèbres de Hopf des arbres enracinés décorés, I*, Bulletin des Sciences
  Mathématiques (2002), DOI: `10.1016/s0007-4497(02)01108-9`.
- Richard Otter, *The Number of Trees*, Annals of Mathematics (1948), DOI: `10.2307/1969046`.
- Tianjie Zhang, Xing Gao, and Li Guo, *Hopf algebras of rooted forests, cocycles, and free
  Rota-Baxter algebras*, Journal of Mathematical Physics (2016), DOI: `10.1063/1.4963727`.
-/

public section
open Finset Function

namespace PaperLib

/-! ### 1. Child-Permutation Equivalence on `OrderedTree Ω` -/

namespace OrderedTree
open _root_.OrderedTree
variable {Ω : Type*}

/-- Child-permutation equivalence on `OrderedTree Ω`: two ordered trees are equivalent iff they
have the same root label and a bijection between their child lists pairing equivalent child
subtrees. -/
def PermEqv : OrderedTree Ω → OrderedTree Ω → Prop
  | .node a cs₁, .node b cs₂ =>
    a = b ∧ ∃ e : Fin cs₁.length ≃ Fin cs₂.length, ∀ i : Fin cs₁.length,
      PermEqv cs₁[i] cs₂[e i]
termination_by t₁ _ => t₁.nodeCount
decreasing_by exact nodeCount_child_lt (List.getElem_mem _)

/-- Definitional characterization of `PaperLib.OrderedTree.PermEqv`. -/
theorem permEqv_def (t₁ t₂ : OrderedTree Ω) :
    PermEqv t₁ t₂ = match t₁, t₂ with
      | .node a cs₁, .node b cs₂ =>
        a = b ∧ ∃ e : Fin cs₁.length ≃ Fin cs₂.length, ∀ i : Fin cs₁.length,
          PermEqv cs₁[i] cs₂[e i] := by cases t₁; cases t₂; rw [PermEqv]

@[grind =] theorem permEqv_node_iff {a b : Ω} {cs₁ cs₂ : List (OrderedTree Ω)} :
    PermEqv (.node a cs₁) (.node b cs₂) ↔
      a = b ∧ ∃ e : Fin cs₁.length ≃ Fin cs₂.length, ∀ i : Fin cs₁.length,
        PermEqv cs₁[i] cs₂[e i] := by rw [PermEqv]

/-- `OrderedTree.PermEqv` is reflexive. -/
@[refl] theorem PermEqv.refl (t : OrderedTree Ω) : PermEqv t t := by
  induction t with | node _ _ ih =>
    rw [permEqv_node_iff]; exact ⟨rfl, Equiv.refl _, fun i ↦ ih _ (List.getElem_mem _)⟩

/-- `OrderedTree.PermEqv` is symmetric. -/
@[symm] theorem PermEqv.symm {t₁ t₂ : OrderedTree Ω} (h : PermEqv t₁ t₂) : PermEqv t₂ t₁ := by
  induction t₁ generalizing t₂ with | node _ _ ih =>
    cases t₂ with | node _ cs₂ =>
      obtain ⟨rfl, e, he⟩ := permEqv_node_iff.mp h
      refine permEqv_node_iff.mpr ⟨rfl, e.symm, fun j ↦ ?_⟩
      have hj := ih _ (List.getElem_mem _) (he (e.symm j))
      have hidx : cs₂[e (e.symm j)] = cs₂[j] := by simp
      rwa [hidx] at hj

/-- `OrderedTree.PermEqv` is transitive. -/
@[trans] theorem PermEqv.trans {t₁ t₂ t₃ : OrderedTree Ω}
    (h₁₂ : PermEqv t₁ t₂) (h₂₃ : PermEqv t₂ t₃) : PermEqv t₁ t₃ := by
  induction t₁ generalizing t₂ t₃ with | node _ _ ih =>
    cases t₂ with | node _ _ => cases t₃ with | node _ _ =>
      obtain ⟨rfl, e₁, he₁⟩ := permEqv_node_iff.mp h₁₂
      obtain ⟨rfl, e₂, he₂⟩ := permEqv_node_iff.mp h₂₃
      exact permEqv_node_iff.mpr
        ⟨rfl, e₁.trans e₂, fun i ↦ ih _ (List.getElem_mem _) (he₁ i) (he₂ (e₁ i))⟩

/-- The setoid on `OrderedTree Ω` generated by child-permutation equivalence `PermEqv`. -/
@[expose] def permSetoid (Ω : Type*) : Setoid (OrderedTree Ω) where
  r := PermEqv
  iseqv := ⟨PermEqv.refl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- Equivalence on `Fin (n + 1) ≃ Fin (m + 1)` extending `e : Fin n ≃ Fin m` at `0`. -/
def consFinEquiv {n m : ℕ} (e : Fin n ≃ Fin m) : Fin (n + 1) ≃ Fin (m + 1) where
  toFun := Fin.cases 0 (fun j ↦ (e j).succ)
  invFun := Fin.cases 0 (fun j ↦ (e.symm j).succ)
  left_inv := Fin.cases rfl (fun j ↦ by simp)
  right_inv := Fin.cases rfl (fun j ↦ by simp)

private theorem exists_equiv_of_perm {α : Type*} {l₁ l₂ : List α} (h : l₁.Perm l₂) :
    ∃ e : Fin l₁.length ≃ Fin l₂.length, ∀ i : Fin l₁.length, l₁[i] = l₂[e i] := by
  induction h with
  | nil => exact ⟨Equiv.refl _, fun i ↦ i.elim0⟩
  | @cons _ _ _ _ ih =>
    obtain ⟨e, he⟩ := ih
    exact ⟨consFinEquiv e, Fin.cases rfl fun j ↦ by simpa [consFinEquiv] using he j⟩
  | swap _ _ l =>
    refine ⟨Equiv.swap 0 1, fun i ↦ ?_⟩
    rcases i with ⟨_ | _ | k, hi⟩
    · rfl
    · rfl
    · have h0 : (⟨k + 2, hi⟩ : Fin (l.length + 2)) ≠ 0 := by simp [Fin.ext_iff]
      have h1 : (⟨k + 2, hi⟩ : Fin (l.length + 2)) ≠ 1 := by simp [Fin.ext_iff]
      have hsw : Equiv.swap (0 : Fin (l.length + 2)) 1 ⟨k + 2, hi⟩ = ⟨k + 2, hi⟩ :=
        Equiv.swap_apply_of_ne_of_ne h0 h1
      simp [hsw]
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨e₁, he₁⟩ := ih₁; obtain ⟨e₂, he₂⟩ := ih₂
    exact ⟨e₁.trans e₂, fun i ↦ (he₁ i).trans (he₂ (e₁ i))⟩

/-- Permuting the child list of a node yields a `PermEqv`-equivalent ordered tree. -/
theorem PermEqv.node_perm {a : Ω} {cs₁ cs₂ : List (OrderedTree Ω)} (h : cs₁.Perm cs₂) :
    PermEqv (.node a cs₁) (.node a cs₂) := by
  obtain ⟨e, he⟩ := exists_equiv_of_perm h
  exact permEqv_node_iff.mpr ⟨rfl, e, fun i ↦ he i ▸ PermEqv.refl _⟩

/-- Pointwise `PermEqv`-equivalent child lists with equal root labels yield `PermEqv`-equivalent
nodes. -/
theorem PermEqv.node_forall₂ {a b : Ω} {cs₁ cs₂ : List (OrderedTree Ω)} (hab : a = b)
    (h : List.Forall₂ PermEqv cs₁ cs₂) : PermEqv (.node a cs₁) (.node b cs₂) := by
  refine permEqv_node_iff.mpr ⟨hab, finCongr h.length_eq, ?_⟩
  induction h with | nil => exact fun i ↦ i.elim0 | cons hab' _ ih => exact Fin.cases hab' ih

/-- Rewrites a list-map sum over `List α` as a `Fin l.length` sum. -/
theorem sum_map_eq_sum_fin {α : Type*} (l : List α) (f : α → ℕ) :
    (l.map f).sum = ∑ i : Fin l.length, f l[i] := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, ih]
    exact (Fin.sum_univ_succ fun i : Fin (l.length + 1) ↦ f (a :: l)[i]).symm

/-- Child-permutation equivalence preserves total vertex count `OrderedTree.nodeCount`. -/
theorem PermEqv.nodeCount_eq {t₁ t₂ : OrderedTree Ω} (h : PermEqv t₁ t₂) :
    t₁.nodeCount = t₂.nodeCount := by
  induction t₁ generalizing t₂ with | node _ _ ih =>
    cases t₂ with | node _ _ =>
      obtain ⟨_, e, he⟩ := permEqv_node_iff.mp h
      simp only [nodeCount_node, sum_map_eq_sum_fin]; congr 1
      exact Fintype.sum_equiv e _ _ fun i ↦ ih _ (List.getElem_mem _) (he i)

/-- Child-permutation equivalence preserves the root label `OrderedTree.label`. -/
theorem PermEqv.label_eq {t₁ t₂ : OrderedTree Ω} (h : PermEqv t₁ t₂) :
    t₁.label = t₂.label := by cases t₁; cases t₂; exact (permEqv_node_iff.mp h).1

/-- Decision procedure for `OrderedTree.PermEqv` when `[DecidableEq Ω]`. -/
def decidePermEqv [DecidableEq Ω] (t₁ t₂ : OrderedTree Ω) : Decidable (PermEqv t₁ t₂) :=
  match t₁, t₂ with
  | .node a cs₁, .node b cs₂ =>
    let _ : ∀ (i : Fin cs₁.length) (j : Fin cs₂.length), Decidable (PermEqv cs₁[i] cs₂[j]) :=
      fun i j ↦ decidePermEqv cs₁[i] cs₂[j]
    decidable_of_iff
      (a = b ∧ ∃ e : Fin cs₁.length ≃ Fin cs₂.length, ∀ i : Fin cs₁.length,
        PermEqv cs₁[i] cs₂[e i]) permEqv_node_iff.symm
termination_by t₁.nodeCount
decreasing_by exact nodeCount_child_lt (List.getElem_mem _)

/-- Decidability of `OrderedTree.PermEqv` whenever `Ω` has decidable equality. -/
instance instDecidableRelPermEqv [DecidableEq Ω] : DecidableRel (PermEqv (Ω := Ω)) := decidePermEqv

private theorem le_sum_of_mem_nodeCount (cs : List (OrderedTree Ω)) {c : OrderedTree Ω}
    (hc : c ∈ cs) : c.nodeCount ≤ (cs.map nodeCount).sum := by
  induction cs with
  | nil => nomatch hc
  | cons _ _ ih =>
    rcases List.mem_cons.mp hc with rfl | hds
    · simp
    · exact Nat.le_trans (ih hds) (Nat.le_add_left _ _)

/-- There are finitely many ordered trees over a finite label type with `nodeCount ≤ n`. -/
instance finite_nodeCount_le [Finite Ω] (n : ℕ) :
    Finite {t : OrderedTree Ω // t.nodeCount ≤ n} := by
  induction n with
  | zero =>
    have : IsEmpty {t : OrderedTree Ω // t.nodeCount ≤ 0} :=
      ⟨fun t ↦ by have := t.1.one_le_nodeCount; have := t.2; omega⟩
    infer_instance
  | succ n ih =>
    have := ih
    let decode : Ω × (Σ k : Fin (n + 1), Fin k → {c : OrderedTree Ω // c.nodeCount ≤ n}) →
        OrderedTree Ω := fun ⟨a, ⟨_, g⟩⟩ ↦ .node a (List.ofFn fun i ↦ (g i).1)
    have hsub : {t : OrderedTree Ω | t.nodeCount ≤ n + 1} ⊆ Set.range decode := by
      intro t ht; cases t with | node a cs =>
        simp only [Set.mem_ofPred_eq, nodeCount_node] at ht
        have hlen_le_sum : cs.length ≤ (cs.map nodeCount).sum := by
          clear ht; induction cs with
          | nil => simp
          | cons c cs ihcs =>
            have hc := c.one_le_nodeCount
            simp only [List.length_cons, List.map_cons, List.sum_cons]; omega
        refine ⟨⟨a, ⟨⟨cs.length, by omega⟩, fun i ↦
          ⟨cs[i], le_trans (le_sum_of_mem_nodeCount cs (List.getElem_mem _)) (by omega)⟩⟩⟩, ?_⟩
        simp [decode]
    exact ((Set.finite_range decode).subset hsub).to_subtype

/-- Every `Fin t.nodeCount` is nonempty since `t` has at least one vertex. -/
instance instNonemptyFinNodeCount (t : OrderedTree Ω) : Nonempty (Fin t.nodeCount) :=
  Fin.pos_iff_nonempty.mp t.nodeCount_pos

end OrderedTree

/-! ### 2. Isomorphism Classes `RootedForest.Tree Ω` and `RootedForest.Forest Ω` -/

namespace RootedForest

/-- Non-planar `Ω`-decorated rooted trees, defined as the quotient of `OrderedTree Ω` by
child-permutation equivalence `OrderedTree.permSetoid Ω`. -/
abbrev Tree (Ω : Type*) : Type _ := Quotient (OrderedTree.permSetoid Ω)

/-- Non-planar `Ω`-decorated rooted forests, defined as finite multisets of
`RootedForest.Tree Ω`. -/
abbrev Forest (Ω : Type*) : Type _ := Multiset (Tree Ω)

namespace Tree
variable {Ω : Type*}

/-- Canonical quotient projection from ordered trees to non-planar rooted trees. -/
def ofOrdered (t : OrderedTree Ω) : Tree Ω := Quotient.mk (OrderedTree.permSetoid Ω) t

/-- Definitional characterization of `RootedForest.Tree.ofOrdered`. -/
theorem ofOrdered_def (t : OrderedTree Ω) :
    ofOrdered t = Quotient.mk (OrderedTree.permSetoid Ω) t := by rfl

@[simp, grind =] theorem ofOrdered_eq_iff {t₁ t₂ : OrderedTree Ω} :
    ofOrdered t₁ = ofOrdered t₂ ↔ OrderedTree.PermEqv t₁ t₂ :=
  Quotient.eq (r := OrderedTree.permSetoid Ω)

/-- Every non-planar rooted tree lifts to an ordered tree representative. -/
theorem ofOrdered_surjective : Surjective (ofOrdered (Ω := Ω)) := Quotient.mk_surjective

/-- Canonical inhabited instance for `RootedForest.Tree Ω` when `Ω` is inhabited. -/
instance instInhabited [Inhabited Ω] : Inhabited (Tree Ω) := ⟨ofOrdered default⟩

/-- Any nonempty label type `Ω` yields a nonempty type of rooted trees. -/
instance instNonempty [Nonempty Ω] : Nonempty (Tree Ω) := Nonempty.map ofOrdered inferInstance

/-- Any nonempty label type `Ω` yields at least two distinct rooted trees (1-vertex vs 2-vertex). -/
instance instNontrivial [Nonempty Ω] : Nontrivial (Tree Ω) := by
  obtain ⟨a⟩ := ‹Nonempty Ω›
  refine ⟨⟨ofOrdered (.node a []), ofOrdered (.node a [.node a []]), fun h ↦ ?_⟩⟩
  have hcnt := (ofOrdered_eq_iff.mp h).nodeCount_eq; simp at hcnt

/-- Decidable equality on `RootedForest.Tree Ω` whenever `Ω` has decidable equality. -/
instance instDecidableEq [DecidableEq Ω] : DecidableEq (Tree Ω) :=
  let _ : DecidableRel (OrderedTree.permSetoid Ω).r := OrderedTree.instDecidableRelPermEqv
  Quotient.decidableEq

/-- Auxiliary child-insertion helper adjoining `c` as the leftmost child of the root of `t`. -/
def adjoinRootChild (c t : Tree Ω) : Tree Ω :=
  Quotient.liftOn₂ c t
    (fun c' t' ↦ match t' with | .node a cs => ofOrdered (.node a (c' :: cs)))
    fun _ t₁ _ t₂ hc ht ↦ by
      cases t₁ with | node _ _ => cases t₂ with | node _ _ =>
        obtain ⟨rfl, e, he⟩ := OrderedTree.permEqv_node_iff.mp ht
        refine ofOrdered_eq_iff.mpr (OrderedTree.permEqv_node_iff.mpr
          ⟨rfl, OrderedTree.consFinEquiv e, Fin.cases hc fun j ↦ ?_⟩)
        simpa [OrderedTree.consFinEquiv] using he j

private theorem adjoinRootChild_left_comm (c₁ c₂ t : Tree Ω) :
    adjoinRootChild c₁ (adjoinRootChild c₂ t) = adjoinRootChild c₂ (adjoinRootChild c₁ t) := by
  induction c₁ using Quotient.inductionOn with | _ c₁ =>
  induction c₂ using Quotient.inductionOn with | _ c₂ =>
  induction t using Quotient.inductionOn with | _ t =>
  cases t with | node a cs =>
    change ofOrdered (.node a (c₁ :: c₂ :: cs)) = ofOrdered (.node a (c₂ :: c₁ :: cs))
    exact ofOrdered_eq_iff.mpr (OrderedTree.PermEqv.node_perm (List.Perm.swap c₂ c₁ cs))

/-- Auxiliary `List.Perm` invariance of `List.foldr adjoinRootChild`. -/
theorem foldr_adjoinRootChild_perm {l₁ l₂ : List (Tree Ω)} (h : l₁.Perm l₂) (acc : Tree Ω) :
    l₁.foldr adjoinRootChild acc = l₂.foldr adjoinRootChild acc := by
  induction h generalizing acc with
  | nil => rfl
  | cons _ _ ih => simp only [List.foldr_cons, ih]
  | swap _ _ _ => simp only [List.foldr_cons, adjoinRootChild_left_comm]
  | trans _ _ ih₁ ih₂ => exact (ih₁ acc).trans (ih₂ acc)

/-- Graft a rooted forest `f` beneath a new root decorated by `a : Ω`, yielding `B_+^a(f)`. -/
def bPlus (a : Ω) (f : Forest Ω) : Tree Ω :=
  Quotient.liftOn f (fun l ↦ l.foldr adjoinRootChild (ofOrdered (.node a [])))
    fun _ _ h ↦ foldr_adjoinRootChild_perm h _

/-- Definitional characterization of `RootedForest.Tree.bPlus`. -/
theorem bPlus_def (a : Ω) (f : Forest Ω) :
    bPlus a f = Quotient.liftOn f (fun l ↦ l.foldr adjoinRootChild (ofOrdered (.node a [])))
      (fun _ _ h ↦ foldr_adjoinRootChild_perm h _) := by rfl

/-- Applying `bPlus a` to a list of ordered trees mapped by `ofOrdered` yields
`ofOrdered (.node a cs)`. -/
theorem bPlus_ofOrdered_list (a : Ω) (cs : List (OrderedTree Ω)) :
    bPlus a (cs.map ofOrdered : Multiset (Tree Ω)) = ofOrdered (.node a cs) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    change adjoinRootChild (ofOrdered c)
      (bPlus a (cs.map ofOrdered : Multiset (Tree Ω))) = ofOrdered (.node a (c :: cs))
    rw [ih]; rfl

/-- Every rooted forest is represented as a multiset of `ofOrdered` images of ordered trees. -/
theorem exists_list_ofOrdered (f : Forest Ω) :
    ∃ cs : List (OrderedTree Ω), f = (cs.map ofOrdered : Multiset (Tree Ω)) := by
  induction f using Quotient.inductionOn with | _ l =>
    induction l with
    | nil => exact ⟨[], rfl⟩
    | cons t _ ih =>
      obtain ⟨c, rfl⟩ := ofOrdered_surjective t; obtain ⟨cs, hcs⟩ := ih
      exact ⟨c :: cs, by simpa using congrArg (ofOrdered c ::ₘ ·) hcs⟩

/-- Root label of a non-planar rooted tree. -/
def rootLabel (t : Tree Ω) : Ω :=
  Quotient.liftOn t _root_.OrderedTree.label fun _ _ h ↦ h.label_eq

/-- Definitional characterization of `RootedForest.Tree.rootLabel`. -/
theorem rootLabel_def (t : Tree Ω) :
    t.rootLabel = Quotient.liftOn t _root_.OrderedTree.label (fun _ _ h ↦ h.label_eq) := by rfl

@[simp, grind =] theorem rootLabel_ofOrdered (t : OrderedTree Ω) :
    (ofOrdered t).rootLabel = t.label := by rfl

@[simp, grind =] theorem rootLabel_bPlus (a : Ω) (f : Forest Ω) :
    (bPlus a f).rootLabel = a := by
  obtain ⟨cs, rfl⟩ := exists_list_ofOrdered f
  rw [bPlus_ofOrdered_list, rootLabel_ofOrdered, _root_.OrderedTree.label_node]

private theorem multiset_map_of_equiv {α β : Type*} {l₁ l₂ : List α} (f : α → β)
    (e : Fin l₁.length ≃ Fin l₂.length) (h : ∀ i : Fin l₁.length, f l₁[i] = f l₂[e i]) :
    (l₁.map f : Multiset β) = (l₂.map f : Multiset β) := by
  have hfin (l : List α) :
      ((Finset.univ : Finset (Fin l.length)).val.map fun i ↦ f l[i]) = (l.map f : Multiset β) := by
    change Multiset.map (fun i : Fin l.length ↦ f l[i])
      (↑(List.finRange l.length) : Multiset (Fin l.length)) = _
    rw [Multiset.map_coe]; congr 1; exact List.ext_getElem (by simp) fun j _ _ ↦ by simp
  rw [← hfin l₁, ← hfin l₂]
  have heq : (Finset.univ : Finset (Fin l₁.length)).val.map (fun i ↦ f l₁[i]) =
      (Finset.univ : Finset (Fin l₁.length)).val.map ((fun j ↦ f l₂[j]) ∘ e) :=
    Multiset.map_congr rfl fun i _ ↦ h i
  rw [heq, ← Multiset.map_map]; congr 1; exact congrArg Finset.val (Finset.map_univ_equiv e)

/-- Multiset of direct child subtrees of the root of a non-planar rooted tree. -/
def children (t : Tree Ω) : Forest Ω :=
  Quotient.liftOn t (fun t' ↦ (t'.children.map ofOrdered : Multiset (Tree Ω)))
    fun t₁ t₂ h ↦ by
      cases t₁; cases t₂; obtain ⟨_, e, he⟩ := OrderedTree.permEqv_node_iff.mp h
      simp only [_root_.OrderedTree.children_node]
      exact multiset_map_of_equiv ofOrdered e fun i ↦ ofOrdered_eq_iff.mpr (he i)

/-- Definitional characterization of `RootedForest.Tree.children`. -/
theorem children_def (t : Tree Ω) :
    t.children = Quotient.liftOn t
      (fun t' ↦ (t'.children.map ofOrdered : Multiset (Tree Ω)))
      (fun t₁ t₂ h ↦ by
        cases t₁; cases t₂; obtain ⟨_, e, he⟩ := OrderedTree.permEqv_node_iff.mp h
        simp only [_root_.OrderedTree.children_node]
        exact multiset_map_of_equiv ofOrdered e fun i ↦ ofOrdered_eq_iff.mpr (he i)) := by rfl

@[simp, grind =] theorem children_ofOrdered (t : OrderedTree Ω) :
    (ofOrdered t).children = (t.children.map ofOrdered : Multiset (Tree Ω)) := by rfl

@[simp, grind =] theorem children_bPlus (a : Ω) (f : Forest Ω) : (bPlus a f).children = f := by
  obtain ⟨cs, rfl⟩ := exists_list_ofOrdered f
  rw [bPlus_ofOrdered_list, children_ofOrdered, _root_.OrderedTree.children_node]

/-- Reconstructing a rooted tree from its root label and child forest via `bPlus` recovers the
tree. -/
@[simp] theorem bPlus_rootLabel_children (t : Tree Ω) : bPlus t.rootLabel t.children = t := by
  induction t using Quotient.inductionOn with | _ t =>
    cases t with | node a cs =>
      change bPlus (ofOrdered (.node a cs)).rootLabel (ofOrdered (.node a cs)).children =
        ofOrdered (.node a cs)
      rw [rootLabel_ofOrdered, _root_.OrderedTree.label_node, children_ofOrdered,
        _root_.OrderedTree.children_node, bPlus_ofOrdered_list]

@[simp, grind =] theorem bPlus_inj {a₁ a₂ : Ω} {f₁ f₂ : Forest Ω} :
    bPlus a₁ f₁ = bPlus a₂ f₂ ↔ a₁ = a₂ ∧ f₁ = f₂ := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, ?_⟩
  · simpa using congrArg rootLabel h
  · simpa using congrArg children h
  · rintro ⟨rfl, rfl⟩; rfl

/-- Canonical equivalence decomposing `RootedForest.Tree Ω` as `Ω × RootedForest.Forest Ω`. -/
def bPlusEquiv (Ω : Type*) : Ω × Forest Ω ≃ Tree Ω where
  toFun p := bPlus p.1 p.2
  invFun t := (t.rootLabel, t.children)
  left_inv p := by simp
  right_inv t := t.bPlus_rootLabel_children

@[simp] theorem bPlusEquiv_apply (p : Ω × Forest Ω) : bPlusEquiv Ω p = bPlus p.1 p.2 := by rfl

@[simp] theorem bPlusEquiv_symm_apply (t : Tree Ω) :
    (bPlusEquiv Ω).symm t = (t.rootLabel, t.children) := by rfl

/-- Total number of vertices in a non-planar rooted tree. -/
def vertexCount (t : Tree Ω) : ℕ :=
  Quotient.liftOn t _root_.OrderedTree.nodeCount fun _ _ h ↦ h.nodeCount_eq

/-- Definitional characterization of `RootedForest.Tree.vertexCount`. -/
theorem vertexCount_def (t : Tree Ω) :
    t.vertexCount =
      Quotient.liftOn t _root_.OrderedTree.nodeCount (fun _ _ h ↦ h.nodeCount_eq) := by rfl

@[simp, grind =] theorem vertexCount_ofOrdered (t : OrderedTree Ω) :
    (ofOrdered t).vertexCount = t.nodeCount := by rfl

/-- Every rooted tree has at least one vertex (its root). -/
theorem one_le_vertexCount (t : Tree Ω) : 1 ≤ t.vertexCount := by
  induction t using Quotient.inductionOn with | _ t => exact t.one_le_nodeCount

/-- Every rooted tree has strictly positive vertex count. -/
theorem vertexCount_pos (t : Tree Ω) : 0 < t.vertexCount := t.one_le_vertexCount

/-- Every `Fin t.vertexCount` is nonempty since `t` has at least one vertex. -/
instance instNonemptyFinVertexCount (t : Tree Ω) : Nonempty (Fin t.vertexCount) :=
  Fin.pos_iff_nonempty.mp t.vertexCount_pos

/-- Every direct child subtree has strictly fewer vertices than its parent tree. -/
theorem vertexCount_lt_of_mem_children {t c : Tree Ω} (hc : c ∈ t.children) :
    c.vertexCount < t.vertexCount := by
  induction t using Quotient.inductionOn with | _ t =>
    cases t with | node a cs =>
      simp only [← ofOrdered_def, children_ofOrdered, _root_.OrderedTree.children_node,
        Multiset.mem_coe, List.mem_map] at hc
      obtain ⟨c', hc', rfl⟩ := hc; exact _root_.OrderedTree.nodeCount_child_lt (l := a) hc'

/-- A rooted tree has vertex count `1` iff it has no children. -/
theorem vertexCount_eq_one_iff {t : Tree Ω} : t.vertexCount = 1 ↔ t.children = 0 := by
  induction t using Quotient.inductionOn with | _ t =>
    change t.nodeCount = 1 ↔ (t.children.map ofOrdered : Multiset (Tree Ω)) = 0
    rw [_root_.OrderedTree.nodeCount_eq_one_iff]; cases t.children <;> simp

/-- Structural induction principle for `RootedForest.Tree Ω` over `bPlus a f`. -/
@[elab_as_elim, induction_eliminator] theorem ind {P : Tree Ω → Prop}
    (bPlus : ∀ (a : Ω) (f : Forest Ω), (∀ c ∈ f, P c) → P (bPlus a f)) : ∀ t : Tree Ω, P t := by
  intro t
  induction h : t.vertexCount using Nat.strong_induction_on generalizing t with
  | ind n ih =>
    rw [← t.bPlus_rootLabel_children]
    refine bPlus t.rootLabel t.children fun c hc ↦ ih c.vertexCount ?_ c rfl
    rw [← h]; exact vertexCount_lt_of_mem_children hc

/-- Structural recursion principle for `RootedForest.Tree Ω` along `bPlus a f`, well-founded with
respect to `RootedForest.Tree.vertexCount`. -/
@[elab_as_elim] def recOn {motive : Tree Ω → Sort*} (t : Tree Ω)
    (bPlus : ∀ (a : Ω) (f : Forest Ω), (∀ c, c ∈ f → motive c) → motive (bPlus a f)) : motive t :=
  WellFounded.fix (InvImage.wf vertexCount Nat.lt_wfRel.wf)
    (fun s ih ↦ s.bPlus_rootLabel_children ▸
      bPlus s.rootLabel s.children fun c hc ↦ ih c (vertexCount_lt_of_mem_children hc)) t

/-- Computation equation for non-dependent `RootedForest.Tree.recOn` at `bPlus a f`. -/
theorem recOn_bPlus {β : Type*} (a : Ω) (f : Forest Ω)
    (step : Ω → (f : Forest Ω) → (∀ c, c ∈ f → β) → β) :
    (bPlus a f).recOn (motive := fun _ ↦ β) step =
      step a f fun c _ ↦ c.recOn (motive := fun _ ↦ β) step := by
  have hfix : (bPlus a f).recOn (motive := fun _ ↦ β) step =
      step (bPlus a f).rootLabel (bPlus a f).children
        fun c _ ↦ c.recOn (motive := fun _ ↦ β) step := by
    rw [recOn, WellFounded.fix_eq, eq_rec_constant]; rfl
  rw [hfix]
  have hcongr : ∀ {a₁ a₂ : Ω} {f₁ f₂ : Forest Ω}, a₁ = a₂ → f₁ = f₂ →
      step a₁ f₁ (fun c _ ↦ c.recOn (motive := fun _ ↦ β) step) =
        step a₂ f₂ (fun c _ ↦ c.recOn (motive := fun _ ↦ β) step) := by
    rintro _ _ _ _ rfl rfl; rfl
  exact hcongr (rootLabel_bPlus a f) (children_bPlus a f)

/-- Finitely many non-planar rooted trees over a finite label type have `vertexCount ≤ n`. -/
instance finite_vertexCount_le [Finite Ω] (n : ℕ) : Finite {t : Tree Ω // t.vertexCount ≤ n} := by
  let proj : {t : OrderedTree Ω // t.nodeCount ≤ n} → Tree Ω := fun t ↦ ofOrdered t.1
  have hsub : {t : Tree Ω | t.vertexCount ≤ n} ⊆ Set.range proj := fun t ht ↦ by
    obtain ⟨t₀, rfl⟩ := ofOrdered_surjective t; exact ⟨⟨t₀, ht⟩, rfl⟩
  exact ((Set.finite_range proj).subset hsub).to_subtype

/-- Finitely many non-planar rooted trees over a finite label type have `vertexCount = n`. -/
instance finite_vertexCount_eq [Finite Ω] (n : ℕ) : Finite {t : Tree Ω // t.vertexCount = n} :=
  Finite.of_injective
    (fun t ↦ (⟨t.1, t.2.le⟩ : {t : Tree Ω // t.vertexCount ≤ n}))
    fun ⟨_, _⟩ ⟨_, _⟩ h ↦ Subtype.ext (Subtype.mk.inj h)

end Tree

namespace Forest
variable {Ω : Type*}

/-- Total number of vertices in a rooted forest, summed across its tree components. -/
def vertexCount (f : Forest Ω) : ℕ := (f.map Tree.vertexCount).sum

/-- Definitional characterization of `RootedForest.Forest.vertexCount`. -/
theorem vertexCount_def (f : Forest Ω) : f.vertexCount = (f.map Tree.vertexCount).sum := by rfl

@[simp, grind =] theorem vertexCount_zero : (0 : Forest Ω).vertexCount = 0 := by rfl

@[simp, grind =] theorem vertexCount_add (f g : Forest Ω) :
    (f + g).vertexCount = f.vertexCount + g.vertexCount := by simp [vertexCount_def]

@[simp, grind =] theorem vertexCount_singleton (t : Tree Ω) :
    ({t} : Forest Ω).vertexCount = t.vertexCount := by simp [vertexCount_def]

@[simp] theorem vertexCount_cons (t : Tree Ω) (f : Forest Ω) :
    vertexCount (t ::ₘ f) = t.vertexCount + f.vertexCount := by simp [vertexCount_def]

/-- A rooted forest has zero vertices iff it is the empty forest. -/
theorem vertexCount_eq_zero_iff {f : Forest Ω} : f.vertexCount = 0 ↔ f = 0 := by
  induction f using Multiset.induction_on with
  | empty => simp
  | cons t f _ =>
    have ht := t.one_le_vertexCount; rw [vertexCount_cons]
    simp only [Multiset.cons_ne_zero, iff_false]; omega

/-- Every tree in a rooted forest has vertex count at most the total vertex count of the forest. -/
theorem vertexCount_le_of_mem {t : Tree Ω} {f : Forest Ω} (ht : t ∈ f) :
    t.vertexCount ≤ f.vertexCount := by
  obtain ⟨g, rfl⟩ := Multiset.exists_cons_of_mem ht
  rw [vertexCount_cons]; exact Nat.le_add_right _ _

/-- The number of tree components in a forest is at most its total vertex count. -/
theorem card_le_vertexCount (f : Forest Ω) : f.card ≤ f.vertexCount := by
  induction f using Multiset.induction_on with
  | empty => simp
  | cons t f ih => have ht := t.one_le_vertexCount; rw [Multiset.card_cons, vertexCount_cons]; omega

/-- Symmetry factor `∏ c ∈ f.toFinset, (f.count c)!` of a rooted forest `f`, counting the ways
to permute identical tree components within `f`. -/
noncomputable def multisetSymm (f : Forest Ω) : ℕ :=
  let _ := Classical.decEq (Tree Ω)
  ∏ c ∈ f.toFinset, Nat.factorial (f.count c)

/-- Definitional characterization of `RootedForest.Forest.multisetSymm`. -/
theorem multisetSymm_def (f : Forest Ω) :
    f.multisetSymm =
      let _ := Classical.decEq (Tree Ω)
      ∏ c ∈ f.toFinset, Nat.factorial (f.count c) := by rfl

@[simp, grind =] theorem multisetSymm_zero : (0 : Forest Ω).multisetSymm = 1 := by
  let _ := Classical.decEq (Tree Ω); rw [multisetSymm_def]; simp

@[simp, grind =] theorem multisetSymm_singleton (t : Tree Ω) :
    ({t} : Forest Ω).multisetSymm = 1 := by
  let _ := Classical.decEq (Tree Ω); rw [multisetSymm_def]; simp

/-- Every rooted forest has strictly positive symmetry factor. -/
theorem multisetSymm_pos (f : Forest Ω) : 0 < f.multisetSymm := by
  let _ := Classical.decEq (Tree Ω)
  rw [multisetSymm_def]; exact Finset.prod_pos fun c _ ↦ Nat.factorial_pos _

/-- Symmetry factor of a replicated forest `Multiset.replicate n t` is `n!`. -/
theorem multisetSymm_replicate (n : ℕ) (t : Tree Ω) :
    multisetSymm (Multiset.replicate n t) = Nat.factorial n := by
  let _ := Classical.decEq (Tree Ω)
  cases n with
  | zero => exact multisetSymm_zero
  | succ n =>
    rw [multisetSymm_def]; dsimp only
    rw [Multiset.toFinset_replicate, ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero n)),
      Finset.prod_singleton, Multiset.count_replicate_self]

/-- Adjoining a tree `t ∉ f` preserves `multisetSymm`. -/
theorem multisetSymm_cons_of_notMem {t : Tree Ω} {f : Forest Ω} (ht : t ∉ f) :
    multisetSymm (t ::ₘ f) = f.multisetSymm := by
  let _ := Classical.decEq (Tree Ω)
  rw [multisetSymm_def, multisetSymm_def]; dsimp only
  rw [Multiset.toFinset_cons, Finset.prod_insert (by simp [ht]), Multiset.count_cons_self,
    Multiset.count_eq_zero.mpr ht, Nat.zero_add, Nat.factorial_one, one_mul]
  exact Finset.prod_congr rfl fun c hc ↦
    by rw [Multiset.count_cons_of_ne (by rintro rfl; exact ht (Multiset.mem_toFinset.mp hc))]

/-- Adjoining a tree `t` multiplies `multisetSymm` by `f.count t + 1`. -/
theorem multisetSymm_cons [DecidableEq Ω] (t : Tree Ω) (f : Forest Ω) :
    multisetSymm (t ::ₘ f) = (f.count t + 1) * f.multisetSymm := by
  by_cases ht : t ∈ f
  · let _ := Classical.decEq (Tree Ω)
    have hcnt : @Multiset.count _ (Classical.decEq (Tree Ω)) t f =
        @Multiset.count _ Tree.instDecidableEq t f :=
      congrArg (fun d ↦ @Multiset.count _ d t f) (Subsingleton.elim _ _)
    rw [multisetSymm_def, multisetSymm_def]; dsimp only
    have hto : (t ::ₘ f).toFinset = f.toFinset := by ext c; simp [ht]
    rw [hto, ← Finset.mul_prod_erase f.toFinset (fun c ↦ Nat.factorial (f.count c))
        (Multiset.mem_toFinset.mpr ht),
      ← Finset.mul_prod_erase f.toFinset (fun c ↦ Nat.factorial ((t ::ₘ f).count c))
        (Multiset.mem_toFinset.mpr ht),
      Multiset.count_cons_self, Nat.factorial_succ, mul_assoc, hcnt]
    have hprod :
        (∏ c ∈ f.toFinset.erase t, Nat.factorial ((t ::ₘ f).count c)) =
          ∏ c ∈ f.toFinset.erase t, Nat.factorial (f.count c) :=
      Finset.prod_congr rfl fun c hc ↦ congrArg Nat.factorial
        (@Multiset.count_cons_of_ne _ (Classical.decEq _) _ _ (Finset.ne_of_mem_erase hc) f)
    rw [hprod]
  · rw [Multiset.count_eq_zero.mpr ht, Nat.zero_add, one_mul, multisetSymm_cons_of_notMem ht]

/-- Finitely many non-planar rooted forests over a finite label type have `vertexCount ≤ n`. -/
instance finite_vertexCount_le [Finite Ω] (n : ℕ) :
    Finite {f : Forest Ω // f.vertexCount ≤ n} := by
  let decode : (Σ k : Fin (n + 1), Fin k → {t : Tree Ω // t.vertexCount ≤ n}) → Forest Ω :=
    fun ⟨_, g⟩ ↦ (List.ofFn fun i ↦ (g i).1 : Multiset (Tree Ω))
  have hsub : {f : Forest Ω | f.vertexCount ≤ n} ⊆ Set.range decode := by
    intro f hf; simp only [Set.mem_ofPred_eq] at hf
    have ⟨l, hl⟩ := Quot.exists_rep f; change (l : Forest Ω) = f at hl; subst hl
    have hlen : l.length < n + 1 := by
      have hcard := card_le_vertexCount (l : Forest Ω)
      change l.length ≤ vertexCount (l : Forest Ω) at hcard; omega
    refine ⟨⟨⟨l.length, hlen⟩, fun i ↦ ⟨l[i], le_trans (vertexCount_le_of_mem
      (Multiset.mem_coe.mpr (List.getElem_mem _))) hf⟩⟩, ?_⟩
    simp [decode]
  exact ((Set.finite_range decode).subset hsub).to_subtype

/-- Finitely many non-planar rooted forests over a finite label type have `vertexCount = n`. -/
instance finite_vertexCount_eq [Finite Ω] (n : ℕ) :
    Finite {f : Forest Ω // f.vertexCount = n} :=
  Finite.of_injective (fun f ↦ (⟨f.1, f.2.le⟩ : {f : Forest Ω // f.vertexCount ≤ n}))
    fun ⟨_, _⟩ ⟨_, _⟩ h ↦ Subtype.ext (Subtype.mk.inj h)

end Forest

namespace Tree
variable {Ω : Type*}

@[simp, grind =] theorem vertexCount_bPlus (a : Ω) (f : Forest Ω) :
    (bPlus a f).vertexCount = 1 + f.vertexCount := by
  obtain ⟨cs, rfl⟩ := exists_list_ofOrdered f
  rw [bPlus_ofOrdered_list, vertexCount_ofOrdered, _root_.OrderedTree.nodeCount_node,
    Forest.vertexCount_def, Multiset.map_coe, Multiset.sum_coe, List.map_map]; rfl

/-- Number of leaves of a non-planar rooted tree (`1` for a single vertex, else the sum of child
leaf counts). -/
def leafCount (t : Tree Ω) : ℕ :=
  t.recOn fun _ f ih ↦ if f.card = 0 then 1 else (f.attach.map fun c ↦ ih c.1 c.2).sum

/-- Definitional characterization of `RootedForest.Tree.leafCount`. -/
theorem leafCount_def (t : Tree Ω) :
    t.leafCount =
      t.recOn (fun _ f ih ↦ if f.card = 0 then 1 else (f.attach.map fun c ↦ ih c.1 c.2).sum) := by
  rfl

/-- Leaf count evaluation of `RootedForest.Tree.bPlus a f`. -/
theorem leafCount_bPlus_eq (a : Ω) (f : Forest Ω) :
    (bPlus a f).leafCount = if f.card = 0 then 1 else (f.map leafCount).sum := by
  rw [leafCount_def, recOn_bPlus]; simp only [← leafCount_def, Multiset.attach_map_val']

@[simp, grind =] theorem leafCount_bPlus_zero (a : Ω) : (bPlus a 0).leafCount = 1 := by
  simp [leafCount_bPlus_eq]

@[simp, grind =] theorem leafCount_bPlus_of_ne_zero (a : Ω) {f : Forest Ω} (hf : f ≠ 0) :
    (bPlus a f).leafCount = (f.map leafCount).sum := by
  simp [leafCount_bPlus_eq, mt Multiset.card_eq_zero.mp hf]

/-- A grafted tree with a single child `c` has the same leaf count as `c`. -/
theorem leafCount_bPlus_singleton (a : Ω) (c : Tree Ω) :
    (bPlus a {c}).leafCount = c.leafCount := by
  simp [leafCount_bPlus_of_ne_zero a (Multiset.singleton_ne_zero c)]

/-- Every rooted tree has at least one leaf. -/
theorem one_le_leafCount (t : Tree Ω) : 1 ≤ t.leafCount := by
  induction t with | bPlus a f ih =>
    by_cases hf : f = 0
    · subst hf; simp
    · rw [leafCount_bPlus_of_ne_zero a hf]
      obtain ⟨c, hc⟩ := Multiset.exists_mem_of_ne_zero hf
      obtain ⟨g, rfl⟩ := Multiset.exists_cons_of_mem hc
      have h1 := ih c hc; simp only [Multiset.map_cons, Multiset.sum_cons]; omega

/-- Predicate asserting that a rooted tree is linear (a directed path), i.e. has `leafCount = 1`.
-/
def isLinear (t : Tree Ω) : Prop := t.leafCount = 1

/-- Definitional characterization of `RootedForest.Tree.isLinear`. -/
theorem isLinear_def (t : Tree Ω) : t.isLinear = (t.leafCount = 1) := by rfl

@[grind =] theorem isLinear_iff {t : Tree Ω} : t.isLinear ↔ t.leafCount = 1 := by rfl

@[grind =] theorem isLinear_bPlus_iff {a : Ω} {f : Forest Ω} :
    (bPlus a f).isLinear ↔ f = 0 ∨ ∃ c, f = {c} ∧ c.isLinear := by
  rw [isLinear_iff]; constructor
  · intro h; by_cases hf : f = 0
    · exact .inl hf
    · right; rw [leafCount_bPlus_of_ne_zero a hf] at h
      have hcard_pos : 0 < f.card := Nat.pos_of_ne_zero (mt Multiset.card_eq_zero.mp hf)
      have hle_sum : f.card ≤ (f.map leafCount).sum := by
        clear h hcard_pos hf; induction f using Multiset.induction_on with
        | empty => simp
        | cons c f ih =>
          have hc := c.one_le_leafCount
          simp only [Multiset.card_cons, Multiset.map_cons, Multiset.sum_cons]; omega
      obtain ⟨c, rfl⟩ := Multiset.card_eq_one.mp (le_antisymm (h ▸ hle_sum) hcard_pos)
      exact ⟨c, rfl, by simpa [isLinear_iff] using h⟩
  · rintro (rfl | ⟨c, rfl, hc⟩)
    · exact leafCount_bPlus_zero a
    · simpa [leafCount_bPlus_singleton, isLinear_iff] using hc

/-- Automorphism group cardinality of a decorated rooted tree `t : RootedForest.Tree Ω`, defined
recursively by `autCard (bPlus a f) = f.multisetSymm * ∏ c ∈ f, c.autCard`. -/
noncomputable def autCard (t : Tree Ω) : ℕ :=
  t.recOn fun _ f ih ↦ f.multisetSymm * (f.attach.map fun c ↦ ih c.1 c.2).prod

/-- Definitional characterization of `RootedForest.Tree.autCard`. -/
theorem autCard_def (t : Tree Ω) :
    t.autCard =
      t.recOn (fun _ f ih ↦ f.multisetSymm * (f.attach.map fun c ↦ ih c.1 c.2).prod) := by rfl

end Tree

namespace Forest
variable {Ω : Type*}

/-- Automorphism group cardinality of a decorated rooted forest `f : RootedForest.Forest Ω`, equal
to `f.multisetSymm * (f.map Tree.autCard).prod`. -/
noncomputable def autCard (f : Forest Ω) : ℕ :=
  f.multisetSymm * (f.map Tree.autCard).prod

/-- Definitional characterization of `RootedForest.Forest.autCard`. -/
theorem autCard_def (f : Forest Ω) :
    f.autCard = f.multisetSymm * (f.map Tree.autCard).prod := by rfl

@[simp, grind =] theorem autCard_zero : (0 : Forest Ω).autCard = 1 := by simp [autCard_def]

@[simp, grind =] theorem autCard_singleton (t : Tree Ω) : ({t} : Forest Ω).autCard = t.autCard := by
  simp [autCard_def]

/-- Automorphism cardinality of `n` identical copies of `t` is `n! * t.autCard ^ n`. -/
theorem autCard_replicate (n : ℕ) (t : Tree Ω) :
    autCard (Multiset.replicate n t) = Nat.factorial n * t.autCard ^ n := by
  rw [autCard_def, multisetSymm_replicate, Multiset.map_replicate, Multiset.prod_replicate]

end Forest

namespace Tree

private theorem multiset_prod_pos (m : Multiset ℕ) (hm : ∀ x ∈ m, 0 < x) : 0 < m.prod := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih =>
    rw [Multiset.prod_cons]
    exact Nat.mul_pos (hm a (Multiset.mem_cons_self a m))
      (ih fun x hx ↦ hm x (Multiset.mem_cons_of_mem hx))

@[simp, grind =] theorem autCard_bPlus {Ω : Type*} (a : Ω) (f : Forest Ω) :
    (bPlus a f).autCard = f.autCard := by
  rw [autCard_def, recOn_bPlus, Forest.autCard_def]
  simp only [← autCard_def, Multiset.attach_map_val']

/-- Every decorated rooted tree has strictly positive automorphism cardinality. -/
theorem autCard_pos {Ω : Type*} (t : Tree Ω) : 0 < t.autCard := by
  induction t with | bPlus a f ih =>
    rw [autCard_bPlus, Forest.autCard_def]
    refine Nat.mul_pos f.multisetSymm_pos (multiset_prod_pos _ fun x hx ↦ ?_)
    obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.mp hx; exact ih c hc

/-- A single-vertex rooted tree has automorphism cardinality `1`. -/
theorem autCard_single {Ω : Type*} (a : Ω) : (bPlus a 0).autCard = 1 := by simp

/-- A 2-vertex linear tree `bPlus a {bPlus b 0}` has automorphism cardinality `1`. -/
theorem autCard_two_linear {Ω : Type*} (a b : Ω) : (bPlus a {bPlus b 0}).autCard = 1 := by simp

/-- A symmetric binary cherry `bPlus a {bPlus b 0, bPlus b 0}` has automorphism cardinality `2`. -/
theorem autCard_cherry_same {Ω : Type*} (a b : Ω) :
    (bPlus a {bPlus b 0, bPlus b 0}).autCard = 2 := by
  have hrep : ({bPlus b 0, bPlus b 0} : Forest Ω) = Multiset.replicate 2 (bPlus b 0) := rfl
  rw [autCard_bPlus, hrep, Forest.autCard_replicate]; simp

/-- An asymmetric binary cherry `bPlus a {bPlus b 0, bPlus c 0}` (`b ≠ c`) has automorphism
cardinality `1`. -/
theorem autCard_cherry_ne {Ω : Type*} {a b c : Ω} (hbc : b ≠ c) :
    (bPlus a {bPlus b 0, bPlus c 0}).autCard = 1 := by
  have hne : bPlus b (0 : Forest Ω) ≠ bPlus c 0 := fun h ↦ hbc (bPlus_inj.mp h).1
  have hnot : bPlus b (0 : Forest Ω) ∉ ({bPlus c 0} : Forest Ω) := by simpa using hne
  have hcons : ({bPlus b 0, bPlus c 0} : Forest Ω) = bPlus b 0 ::ₘ {bPlus c 0} := rfl
  rw [autCard_bPlus, Forest.autCard_def, hcons,
    Forest.multisetSymm_cons_of_notMem hnot, Forest.multisetSymm_singleton]; simp

end Tree

/-- Every decorated rooted forest has strictly positive automorphism cardinality. -/
theorem Forest.autCard_pos {Ω : Type*} (f : Forest Ω) : 0 < f.autCard := by
  rw [autCard_def]
  refine Nat.mul_pos f.multisetSymm_pos (Tree.multiset_prod_pos _ fun x hx ↦ ?_)
  obtain ⟨c, _, rfl⟩ := Multiset.mem_map.mp hx; exact c.autCard_pos

/-! ### 3. Concrete `Nonempty` and `Nontrivial` Witnesses on `Unit` and `ℕ` -/

example :
    (Nonempty (Tree Unit) ∧ Nontrivial (Tree Unit) ∧ Nontrivial (Forest Unit)) ∧
      (Nonempty (Tree ℕ) ∧ Nontrivial (Tree ℕ) ∧ Nontrivial (Forest ℕ)) :=
  ⟨⟨inferInstance, inferInstance, ⟨⟨0, {Tree.bPlus () 0}, by simp⟩⟩⟩,
    ⟨inferInstance, inferInstance, ⟨⟨0, {Tree.bPlus 0 0}, by simp⟩⟩⟩⟩

end RootedForest

end PaperLib

end
