module

public import PaperLib.Combinatorics.LabeledTree.RootedCanonLabel
public import PaperLib.InformationTheory.Entropy.SourceCoding
public import PaperLib.InformationTheory.Entropy.Shannon
public import Mathlib.Combinatorics.Enumerative.Catalan.Tree
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import PaperLib.Combinatorics.Enumerative.CentralBinomial
import PaperLib.Combinatorics.LabeledTree.Cayley
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Combinatorics.Enumerative.Catalan

/-!
# Ordered Rooted Trees, Catalan Enumeration, and Uniform Source Entropies

This module develops combinatorial statistics on ordered rooted trees represented by
`SimpleGraph.CanonTree`, Knuth's first-child/next-sibling bijection with `BinaryTree Unit`, exact
Catalan enumeration, and exact and asymptotic base-2 Shannon entropies of uniform distributions
over ordered rooted trees and Cayley labeled trees:

1. **Ordered tree statistics (`CanonTree`)**: leaf count `PaperLib.SimpleGraph.CanonTree.numLeaves`,
   unary path predicate `PaperLib.SimpleGraph.CanonTree.IsPath`, height
   `PaperLib.SimpleGraph.CanonTree.height`,
   structural induction principle `PaperLib.SimpleGraph.CanonTree.ind`, positivity and size
   inequalities
   (`PaperLib.SimpleGraph.CanonTree.numLeaves_pos`,
   `PaperLib.SimpleGraph.CanonTree.numLeaves_le_size`,
   `PaperLib.SimpleGraph.CanonTree.height_add_numLeaves_le_size`,
   `PaperLib.SimpleGraph.CanonTree.height_lt_size`),
   and extremal characterizations (`PaperLib.SimpleGraph.CanonTree.numLeaves_eq_size_iff`,
   `PaperLib.SimpleGraph.CanonTree.numLeaves_eq_one_iff`).
2. **Knuth first-child/next-sibling bijection and Catalan enumeration**: mutually inverse maps
   `PaperLib.SimpleGraph.CanonTree.forestToBinary` and
   `PaperLib.SimpleGraph.CanonTree.binaryToForest`, node-count
   conservation (`PaperLib.SimpleGraph.CanonTree.forestToBinary_numNodes`), `Fintype` and
   emptiness/nonemptiness instances on `PaperLib.SimpleGraph.OrderedRootedTree`, the size-preserving
   equivalence `PaperLib.SimpleGraph.orderedRootedTreeEquivBinaryTree`, and Catalan enumeration
   (`PaperLib.SimpleGraph.fintypeCard_orderedRootedTree_succ`,
   `PaperLib.SimpleGraph.fintypeCard_orderedRootedTree`).
3. **Uniform source entropies and asymptotics**:
   `PaperLib.SimpleGraph.pmfEntropyBase_uniformFintype`,
   exact binary entropy of uniform ordered rooted trees
   (`PaperLib.SimpleGraph.pmfEntropyBase_uniform_orderedRootedTree`), the linear `2n`-bit upper
   bound
   (`PaperLib.SimpleGraph.pmfEntropyBase_uniform_orderedRootedTree_le`), sharp two-sided Wallis
   entropy
   bounds (`PaperLib.SimpleGraph.pmfEntropyBase_uniform_orderedRootedTree_gt`,
   `PaperLib.SimpleGraph.pmfEntropyBase_uniform_orderedRootedTree_lt`), linear `2`-bits-per-edge
   asymptotic
   entropy rate (`PaperLib.SimpleGraph.tendsto_pmfEntropyBase_uniform_orderedRootedTree_div`), and
   the
   labeled tree entropy formula `PaperLib.SimpleGraph.pmfEntropyBase_uniform_labeledTree` with `n
   log₂ n`
   asymptotic rate (`PaperLib.SimpleGraph.tendsto_pmfEntropyBase_uniform_labeledTree_div`).

## Main declarations

- `PaperLib.SimpleGraph.CanonTree.ind`, `PaperLib.SimpleGraph.CanonTree.numLeaves`,
  `PaperLib.SimpleGraph.CanonTree.IsPath`,
  `PaperLib.SimpleGraph.CanonTree.height`, `PaperLib.SimpleGraph.CanonTree.numLeaves_pos`,
  `PaperLib.SimpleGraph.CanonTree.numLeaves_le_size`,
  `PaperLib.SimpleGraph.CanonTree.numLeaves_eq_size_iff`,
  `PaperLib.SimpleGraph.CanonTree.numLeaves_eq_one_iff`,
  `PaperLib.SimpleGraph.CanonTree.height_add_numLeaves_le_size`,
  `PaperLib.SimpleGraph.CanonTree.height_lt_size`.
- `PaperLib.SimpleGraph.CanonTree.forestToBinary`, `PaperLib.SimpleGraph.CanonTree.binaryToForest`,
  `PaperLib.SimpleGraph.CanonTree.binaryToForest_forestToBinary`,
  `PaperLib.SimpleGraph.CanonTree.forestToBinary_binaryToForest`,
  `PaperLib.SimpleGraph.CanonTree.forestToBinary_numNodes`,
  `PaperLib.SimpleGraph.CanonTree.forestEquivBinaryTree`,
  `PaperLib.SimpleGraph.OrderedRootedTree`, `PaperLib.SimpleGraph.orderedRootedTreeEquivBinaryTree`,
  `PaperLib.SimpleGraph.fintypeCard_orderedRootedTree_succ`,
  `PaperLib.SimpleGraph.fintypeCard_orderedRootedTree`.
- `PaperLib.SimpleGraph.pmfEntropyBase_uniformFintype`,
  `PaperLib.SimpleGraph.pmfEntropyBase_uniform_orderedRootedTree`,
  `PaperLib.SimpleGraph.pmfEntropyBase_uniform_orderedRootedTree_le`,
  `PaperLib.SimpleGraph.pmfEntropyBase_uniform_orderedRootedTree_gt`,
  `PaperLib.SimpleGraph.pmfEntropyBase_uniform_orderedRootedTree_lt`,
  `PaperLib.SimpleGraph.tendsto_pmfEntropyBase_uniform_orderedRootedTree_div`,
  `PaperLib.SimpleGraph.pmfEntropyBase_uniform_labeledTree`,
  `PaperLib.SimpleGraph.pmfEntropyBase_uniform_labeledTree_succ`,
  `PaperLib.SimpleGraph.tendsto_pmfEntropyBase_uniform_labeledTree_div`.
- Concrete witnesses: `PaperLib.SimpleGraph.fintypeCard_orderedRootedTree_one`,
  `PaperLib.SimpleGraph.fintypeCard_orderedRootedTree_three`,
  `PaperLib.SimpleGraph.fintypeCard_orderedRootedTree_four`,
  `PaperLib.SimpleGraph.pmfEntropyBase_uniform_orderedRootedTree_two`,
  `PaperLib.SimpleGraph.pmfEntropyBase_uniform_labeledTree_three`.
## References

* P. Flajolet and A. Odlyzko, *The average height of binary trees and other simple trees*,
  J. Comput. System Sci. 25 (1982), no. 2, 171–213,
  `doi:10.1016/0022-0000(82)90004-6`.
* P. Flajolet and R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press, 2009,
  `doi:10.1017/cbo9780511801655`.
* F. Bergeron, G. Labelle, and P. Leroux, *Combinatorial Species and Tree-like Structures*,
  Cambridge University Press, 1997, `doi:10.1017/cbo9781107325913`.
* J. Riordan and N. J. A. Sloane, *The enumeration of rooted trees by total height*,
  J. Austral. Math. Soc. 10 (1969), 278–282, `doi:10.1017/s1446788700007527`.
-/

public section

open scoped Topology

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### 1. Ordered Rooted Tree Statistics: Leaves, Paths, and Height -/

section TreeStats

/-- Structural induction principle on `CanonTree` exposing a predicate on all child subtrees. -/
theorem CanonTree.ind {P : CanonTree → Prop}
    (hnode : ∀ cs : List CanonTree, (∀ c ∈ cs, P c) → P (.node cs)) (t : CanonTree) : P t := by
  suffices h : ∀ n (u : CanonTree), u.size ≤ n → P u from h t.size t le_rfl
  intro n
  induction n with
  | zero =>
    intro u hu
    have hpos := u.size_pos
    omega
  | succ n ih =>
    intro u hu
    cases u with
    | node cs =>
      refine hnode cs fun c hc ↦ ih c ?_
      rw [CanonTree.size_node] at hu
      have hle : c.size ≤ (cs.map CanonTree.size).sum :=
        List.le_sum_of_mem (List.mem_map.mpr ⟨c, hc, rfl⟩)
      omega

/-- Number of leaves of an ordered rooted tree `t : CanonTree` (`1` for a singleton node, and
the sum of child leaf counts otherwise). -/
@[expose] def CanonTree.numLeaves : CanonTree → ℕ
  | .node cs =>
    match cs with
    | [] => 1
    | _ :: _ => listLeaves cs
where
  /-- Total leaf count across a list of `CanonTree` children. -/
  listLeaves : List CanonTree → ℕ
    | [] => 0
    | c :: cs => CanonTree.numLeaves c + listLeaves cs

private lemma CanonTree.numLeaves_listLeaves_eq (cs : List CanonTree) :
    CanonTree.numLeaves.listLeaves cs = (cs.map CanonTree.numLeaves).sum := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [CanonTree.numLeaves.listLeaves, ih]

/-- Pattern-matching characterization of `CanonTree.numLeaves`. -/
theorem CanonTree.numLeaves_def (cs : List CanonTree) :
    CanonTree.numLeaves (.node cs) =
      match cs with
      | [] => 1
      | c :: cs => CanonTree.numLeaves c + (cs.map CanonTree.numLeaves).sum := by
  cases cs with
  | nil => rfl
  | cons c cs =>
    change CanonTree.numLeaves.listLeaves (c :: cs) = _
    simp [CanonTree.numLeaves.listLeaves, CanonTree.numLeaves_listLeaves_eq]

/-- A singleton node `CanonTree.node []` has `1` leaf. -/
@[simp]
theorem CanonTree.numLeaves_nil : CanonTree.numLeaves (.node []) = 1 := rfl

/-- Leaf count of `CanonTree.node (c :: cs)` equals `c.numLeaves` plus the sum of `cs`. -/
@[simp]
theorem CanonTree.numLeaves_node_cons (c : CanonTree) (cs : List CanonTree) :
    CanonTree.numLeaves (.node (c :: cs)) =
      CanonTree.numLeaves c + (cs.map CanonTree.numLeaves).sum :=
  CanonTree.numLeaves_def (c :: cs)

/-- Leaf count of `CanonTree.node cs` when `cs ≠ []` equals `(cs.map CanonTree.numLeaves).sum`. -/
theorem CanonTree.numLeaves_node_of_ne_nil {cs : List CanonTree} (hcs : cs ≠ []) :
    CanonTree.numLeaves (.node cs) = (cs.map CanonTree.numLeaves).sum := by
  cases cs with
  | nil => exact (hcs rfl).elim
  | cons c cs => simp

/-- Leaf count of a single-child node `CanonTree.node [c]` equals `c.numLeaves`. -/
theorem CanonTree.numLeaves_node_singleton (c : CanonTree) :
    CanonTree.numLeaves (.node [c]) = CanonTree.numLeaves c := by
  simp

/-- Every ordered rooted tree has at least one leaf. -/
theorem CanonTree.numLeaves_pos (t : CanonTree) : 0 < CanonTree.numLeaves t := by
  induction t using CanonTree.ind with
  | hnode cs ih =>
    cases cs with
    | nil => simp
    | cons c cs =>
      have hc : 0 < CanonTree.numLeaves c := ih c (List.mem_cons_self)
      simp only [CanonTree.numLeaves_node_cons]
      omega

private lemma list_sum_numLeaves_le (cs : List CanonTree)
    (h : ∀ c ∈ cs, CanonTree.numLeaves c ≤ c.size) :
    (cs.map CanonTree.numLeaves).sum ≤ (cs.map CanonTree.size).sum := by
  induction cs with
  | nil => simp
  | cons d ds ih =>
    have hd := h d List.mem_cons_self
    have hds := ih fun x hx ↦ h x (List.mem_cons_of_mem d hx)
    simp only [List.map_cons, List.sum_cons]
    omega

/-- Every ordered rooted tree has at most as many leaves as vertices. -/
theorem CanonTree.numLeaves_le_size (t : CanonTree) : CanonTree.numLeaves t ≤ t.size := by
  induction t using CanonTree.ind with
  | hnode cs ih =>
    cases cs with
    | nil => simp
    | cons c cs =>
      have hc : CanonTree.numLeaves c ≤ c.size := ih c List.mem_cons_self
      have hcs := list_sum_numLeaves_le cs fun d hd ↦ ih d (List.mem_cons_of_mem c hd)
      simp only [CanonTree.numLeaves_node_cons, CanonTree.size_node, List.map_cons, List.sum_cons]
      omega

/-- An ordered rooted tree satisfies `t.numLeaves = t.size` if and only if `t = .node []`. -/
theorem CanonTree.numLeaves_eq_size_iff (t : CanonTree) :
    CanonTree.numLeaves t = t.size ↔ t = .node [] := by
  constructor
  · intro heq
    cases t with
    | node cs =>
      cases cs with
      | nil => rfl
      | cons c cs =>
        have hc : CanonTree.numLeaves c ≤ c.size := CanonTree.numLeaves_le_size c
        have hcs := list_sum_numLeaves_le cs fun d _ ↦ CanonTree.numLeaves_le_size d
        simp only [CanonTree.numLeaves_node_cons, CanonTree.size_node, List.map_cons,
          List.sum_cons] at heq
        omega
  · rintro rfl
    simp

/-- Unary path predicate on `CanonTree`: every node has at most one child. -/
@[expose] def CanonTree.IsPath : CanonTree → Prop
  | .node cs => cs.length ≤ 1 ∧ listIsPath cs
where
  /-- Recursive path predicate across a list of `CanonTree` children. -/
  listIsPath : List CanonTree → Prop
    | [] => True
    | c :: cs => CanonTree.IsPath c ∧ listIsPath cs

private lemma CanonTree.listIsPath_iff_forall (cs : List CanonTree) :
    CanonTree.IsPath.listIsPath cs ↔ ∀ c ∈ cs, CanonTree.IsPath c := by
  induction cs with
  | nil => simp [CanonTree.IsPath.listIsPath]
  | cons c cs ih => simp [CanonTree.IsPath.listIsPath, ih]

/-- Definitional characterization of `CanonTree.IsPath`. -/
theorem CanonTree.isPath_def (cs : List CanonTree) :
    CanonTree.IsPath (.node cs) ↔ cs.length ≤ 1 ∧ CanonTree.IsPath.listIsPath cs :=
  Iff.rfl

/-- Characterization of `CanonTree.IsPath` on `CanonTree.node cs`. -/
@[simp]
theorem CanonTree.isPath_node {cs : List CanonTree} :
    CanonTree.IsPath (.node cs) ↔ cs.length ≤ 1 ∧ ∀ c ∈ cs, CanonTree.IsPath c := by
  rw [CanonTree.isPath_def, CanonTree.listIsPath_iff_forall]

/-- The singleton tree `CanonTree.node []` is a path tree. -/
theorem CanonTree.isPath_nil : CanonTree.IsPath (.node []) := by
  simp

/-- A single-child tree `CanonTree.node [c]` is a path tree if and only if `c` is. -/
theorem CanonTree.isPath_node_singleton {c : CanonTree} :
    CanonTree.IsPath (.node [c]) ↔ CanonTree.IsPath c := by
  simp

/-- An ordered rooted tree has exactly one leaf if and only if it is a unary path tree. -/
theorem CanonTree.numLeaves_eq_one_iff (t : CanonTree) :
    CanonTree.numLeaves t = 1 ↔ CanonTree.IsPath t := by
  induction t using CanonTree.ind with
  | hnode cs ih =>
    cases cs with
    | nil => simp
    | cons c cs =>
      cases cs with
      | nil =>
        have hc := ih c List.mem_cons_self
        simpa [CanonTree.numLeaves_node_cons, CanonTree.isPath_node] using hc
      | cons d ds =>
        have hc : 1 ≤ CanonTree.numLeaves c := CanonTree.numLeaves_pos c
        have hd : 1 ≤ CanonTree.numLeaves d := CanonTree.numLeaves_pos d
        simp only [CanonTree.numLeaves_node_cons, List.map_cons, List.sum_cons,
          CanonTree.isPath_node, List.length_cons]
        omega

/-- Node-children form of `CanonTree.numLeaves_eq_one_iff`: `(CanonTree.node cs).numLeaves = 1`
if and only if `cs = []` or `cs = [c]` for some `c` with `CanonTree.numLeaves c = 1`. -/
theorem CanonTree.numLeaves_node_eq_one_iff (cs : List CanonTree) :
    CanonTree.numLeaves (.node cs) = 1 ↔
      cs = [] ∨ ∃ c : CanonTree, cs = [c] ∧ CanonTree.numLeaves c = 1 := by
  cases cs with
  | nil => simp
  | cons c cs =>
    cases cs with
    | nil => simp
    | cons d ds =>
      have hc : 1 ≤ CanonTree.numLeaves c := CanonTree.numLeaves_pos c
      have hd : 1 ≤ CanonTree.numLeaves d := CanonTree.numLeaves_pos d
      simp only [CanonTree.numLeaves_node_cons, List.map_cons, List.sum_cons, List.cons.injEq,
        reduceCtorEq, false_or]
      constructor
      · intro h
        omega
      · rintro ⟨x, _, _⟩
        simp_all

/-- Height (maximum root-to-leaf path length in edges) of an ordered rooted tree `t : CanonTree`. -/
@[expose] def CanonTree.height : CanonTree → ℕ
  | .node cs =>
    match cs with
    | [] => 0
    | _ :: _ => 1 + listHeight cs
where
  /-- Maximum height across a list of `CanonTree` children (`0` if empty). -/
  listHeight : List CanonTree → ℕ
    | [] => 0
    | c :: cs => max (CanonTree.height c) (listHeight cs)

private lemma CanonTree.height_listHeight_eq (cs : List CanonTree) :
    CanonTree.height.listHeight cs = (cs.map CanonTree.height).foldr max 0 := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [CanonTree.height.listHeight, ih]

/-- Pattern-matching characterization of `CanonTree.height`. -/
theorem CanonTree.height_def (cs : List CanonTree) :
    CanonTree.height (.node cs) =
      match cs with
      | [] => 0
      | c :: cs => 1 + max (CanonTree.height c) ((cs.map CanonTree.height).foldr max 0) := by
  cases cs with
  | nil => rfl
  | cons c cs =>
    change 1 + CanonTree.height.listHeight (c :: cs) = _
    simp [CanonTree.height.listHeight, CanonTree.height_listHeight_eq]

/-- The singleton tree `CanonTree.node []` has height `0`. -/
@[simp]
theorem CanonTree.height_nil : CanonTree.height (.node []) = 0 := rfl

/-- Height of `CanonTree.node (c :: cs)` is
`1 + max (CanonTree.height c) ((cs.map CanonTree.height).foldr max 0)`. -/
@[simp]
theorem CanonTree.height_node_cons (c : CanonTree) (cs : List CanonTree) :
    CanonTree.height (.node (c :: cs)) =
      1 + max (CanonTree.height c) ((cs.map CanonTree.height).foldr max 0) :=
  CanonTree.height_def (c :: cs)

/-- Height of `CanonTree.node cs` when `cs ≠ []`. -/
theorem CanonTree.height_node_of_ne_nil {cs : List CanonTree} (hcs : cs ≠ []) :
    CanonTree.height (.node cs) = 1 + (cs.map CanonTree.height).foldr max 0 := by
  cases cs with
  | nil => exact (hcs rfl).elim
  | cons c cs => simp

/-- Height of a single-child node `CanonTree.node [c]` is `c.height + 1`. -/
theorem CanonTree.height_node_singleton (c : CanonTree) :
    CanonTree.height (.node [c]) = CanonTree.height c + 1 := by
  simp [Nat.add_comm]

private lemma list_foldr_max_add_sum_numLeaves_le (cs : List CanonTree)
    (ih : ∀ c ∈ cs, CanonTree.height c + CanonTree.numLeaves c ≤ c.size) :
    (cs.map CanonTree.height).foldr max 0 + (cs.map CanonTree.numLeaves).sum ≤
      (cs.map CanonTree.size).sum := by
  induction cs with
  | nil => simp
  | cons c cs ihcs =>
    have hc := ih c List.mem_cons_self
    have hrest := ihcs fun d hd ↦ ih d (List.mem_cons_of_mem c hd)
    have hcs_le : (cs.map CanonTree.numLeaves).sum ≤ (cs.map CanonTree.size).sum := by
      clear ih ihcs hrest
      induction cs with
      | nil => simp
      | cons x xs ihxs =>
        have hx := CanonTree.numLeaves_le_size x
        simp only [List.map_cons, List.sum_cons]
        omega
    have hcle := CanonTree.numLeaves_le_size c
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    rcases le_total (CanonTree.height c) ((cs.map CanonTree.height).foldr max 0) with hmax | hmax
    · rw [max_eq_right hmax]
      omega
    · rw [max_eq_left hmax]
      omega

/-- Fundamental tree trade-off inequality: `t.height + t.numLeaves ≤ t.size`. -/
theorem CanonTree.height_add_numLeaves_le_size (t : CanonTree) :
    CanonTree.height t + CanonTree.numLeaves t ≤ t.size := by
  induction t using CanonTree.ind with
  | hnode cs ih =>
    cases cs with
    | nil => simp
    | cons c cs =>
      have hlist := list_foldr_max_add_sum_numLeaves_le (c :: cs) ih
      simp only [CanonTree.height_node_cons, CanonTree.numLeaves_node_cons, CanonTree.size_node,
        List.map_cons, List.foldr_cons, List.sum_cons] at hlist ⊢
      omega

/-- The height of every ordered rooted tree is strictly smaller than its vertex count. -/
theorem CanonTree.height_lt_size (t : CanonTree) : CanonTree.height t < t.size := by
  have h1 := CanonTree.height_add_numLeaves_le_size t
  have h2 := CanonTree.numLeaves_pos t
  omega

/-- Every unary path tree satisfies `t.height + 1 = t.size`. -/
theorem CanonTree.IsPath.height_add_one_eq_size {t : CanonTree} (ht : CanonTree.IsPath t) :
    CanonTree.height t + 1 = t.size := by
  induction t using CanonTree.ind with
  | hnode cs ih =>
    cases cs with
    | nil => simp
    | cons c cs =>
      cases cs with
      | nil =>
        have hc := ih c List.mem_cons_self ((CanonTree.isPath_node_singleton).mp ht)
        simp only [CanonTree.height_node_cons, List.map_nil, List.foldr_nil, Nat.max_zero,
          CanonTree.size_node, List.map_cons, List.sum_cons, List.sum_nil, add_zero]
        omega
      | cons d ds =>
        simp only [CanonTree.isPath_node, List.length_cons] at ht
        omega

end TreeStats

/-! ### 2. Knuth First-Child / Next-Sibling Bijection and Catalan Enumeration -/

section KnuthCatalan

/-- Knuth's first-child / next-sibling encoding of an ordered forest `List CanonTree` as an
unlabeled `BinaryTree Unit`: the first tree's children become the left subtree and the remaining
siblings become the right subtree. -/
@[expose] def CanonTree.forestToBinary : List CanonTree → BinaryTree Unit
  | [] => .nil
  | .node ccs :: sibs => .node () (forestToBinary ccs) (forestToBinary sibs)
termination_by fs => (fs.map CanonTree.size).sum
decreasing_by
  · simp [CanonTree.size_node]
    omega
  · simp [CanonTree.size_node]

/-- Definitional characterization of `CanonTree.forestToBinary`. -/
theorem CanonTree.forestToBinary_def (fs : List CanonTree) :
    CanonTree.forestToBinary fs =
      match fs with
      | [] => .nil
      | .node ccs :: sibs =>
        .node () (CanonTree.forestToBinary ccs) (CanonTree.forestToBinary sibs) := by
  cases fs with
  | nil => rw [CanonTree.forestToBinary]
  | cons t sibs =>
    cases t with
    | node ccs => rw [CanonTree.forestToBinary]

/-- Encoding the empty forest gives `BinaryTree.nil`. -/
@[simp]
theorem CanonTree.forestToBinary_nil : CanonTree.forestToBinary [] = .nil :=
  CanonTree.forestToBinary_def []

/-- Encoding `.node ccs :: sibs` gives
`BinaryTree.node () (forestToBinary ccs) (forestToBinary sibs)`. -/
@[simp]
theorem CanonTree.forestToBinary_cons (ccs sibs : List CanonTree) :
    CanonTree.forestToBinary (.node ccs :: sibs) =
      .node () (CanonTree.forestToBinary ccs) (CanonTree.forestToBinary sibs) :=
  CanonTree.forestToBinary_def (.node ccs :: sibs)

/-- Knuth's inverse decoding from `BinaryTree Unit` to an ordered forest `List CanonTree`: the
left subtree decodes to the children of the first root and the right subtree decodes to its
subsequent siblings. -/
@[expose] def CanonTree.binaryToForest : BinaryTree Unit → List CanonTree
  | .nil => []
  | .node _ l r => .node (binaryToForest l) :: binaryToForest r

/-- Pattern-matching characterization of `CanonTree.binaryToForest`. -/
theorem CanonTree.binaryToForest_def (b : BinaryTree Unit) :
    CanonTree.binaryToForest b =
      match b with
      | .nil => []
      | .node _ l r =>
        .node (CanonTree.binaryToForest l) :: CanonTree.binaryToForest r := by
  cases b <;> rfl

/-- Decoding `BinaryTree.nil` gives the empty forest `[]`. -/
@[simp]
theorem CanonTree.binaryToForest_nil : CanonTree.binaryToForest .nil = [] := rfl

/-- Decoding `BinaryTree.node u l r` prepends `CanonTree.node (binaryToForest l)` to
`binaryToForest r`. -/
@[simp]
theorem CanonTree.binaryToForest_node (u : Unit) (l r : BinaryTree Unit) :
    CanonTree.binaryToForest (.node u l r) =
      .node (CanonTree.binaryToForest l) :: CanonTree.binaryToForest r := rfl

/-- Left inverse of Knuth's bijection: decoding an encoded forest recovers the forest. -/
@[simp]
theorem CanonTree.binaryToForest_forestToBinary (fs : List CanonTree) :
    CanonTree.binaryToForest (CanonTree.forestToBinary fs) = fs := by
  suffices h : ∀ n (xs : List CanonTree), (xs.map CanonTree.size).sum ≤ n →
      CanonTree.binaryToForest (CanonTree.forestToBinary xs) = xs from
    h (fs.map CanonTree.size).sum fs le_rfl
  intro n
  induction n with
  | zero =>
    intro xs hxs
    cases xs with
    | nil => simp
    | cons t sibs =>
      have hpos := t.size_pos
      simp only [List.map_cons, List.sum_cons] at hxs
      omega
  | succ n ih =>
    intro xs hxs
    cases xs with
    | nil => simp
    | cons t sibs =>
      cases t with
      | node ccs =>
        simp only [List.map_cons, List.sum_cons, CanonTree.size_node] at hxs
        have hc := ih ccs (by omega)
        have hs := ih sibs (by omega)
        simp [hc, hs]

/-- Right inverse of Knuth's bijection: encoding a decoded binary tree recovers the binary tree. -/
@[simp]
theorem CanonTree.forestToBinary_binaryToForest (b : BinaryTree Unit) :
    CanonTree.forestToBinary (CanonTree.binaryToForest b) = b := by
  induction b using BinaryTree.unitRecOn with
  | base => simp
  | ind l r ihl ihr => simp [ihl, ihr]

/-- Explicit Knuth first-child / next-sibling equivalence between ordered forests
`List CanonTree` and `BinaryTree Unit`. -/
@[expose] def CanonTree.forestEquivBinaryTree : List CanonTree ≃ BinaryTree Unit where
  toFun := CanonTree.forestToBinary
  invFun := CanonTree.binaryToForest
  left_inv := CanonTree.binaryToForest_forestToBinary
  right_inv := CanonTree.forestToBinary_binaryToForest

@[simp]
theorem CanonTree.forestEquivBinaryTree_apply (fs : List CanonTree) :
    CanonTree.forestEquivBinaryTree fs = CanonTree.forestToBinary fs := rfl

@[simp]
theorem CanonTree.forestEquivBinaryTree_symm_apply (b : BinaryTree Unit) :
    CanonTree.forestEquivBinaryTree.symm b = CanonTree.binaryToForest b := rfl

/-- Knuth's encoding turns the total vertex count of an ordered forest into `numNodes`. -/
@[simp]
theorem CanonTree.forestToBinary_numNodes (fs : List CanonTree) :
    (CanonTree.forestToBinary fs).numNodes = (fs.map CanonTree.size).sum := by
  suffices h : ∀ n (xs : List CanonTree), (xs.map CanonTree.size).sum ≤ n →
      (CanonTree.forestToBinary xs).numNodes = (xs.map CanonTree.size).sum from
    h (fs.map CanonTree.size).sum fs le_rfl
  intro n
  induction n with
  | zero =>
    intro xs hxs
    cases xs with
    | nil => simp
    | cons t sibs =>
      have hpos := t.size_pos
      simp only [List.map_cons, List.sum_cons] at hxs
      omega
  | succ n ih =>
    intro xs hxs
    cases xs with
    | nil => simp
    | cons t sibs =>
      cases t with
      | node ccs =>
        simp only [List.map_cons, List.sum_cons, CanonTree.size_node] at hxs
        have hc := ih ccs (by omega)
        have hs := ih sibs (by omega)
        simp only [CanonTree.forestToBinary_cons, BinaryTree.numNodes, List.map_cons,
          List.sum_cons, CanonTree.size_node, hc, hs]
        omega

/-- Knuth's decoding turns `b.numNodes` into the total vertex count of the forest. -/
@[simp]
theorem CanonTree.binaryToForest_sum_size (b : BinaryTree Unit) :
    ((CanonTree.binaryToForest b).map CanonTree.size).sum = b.numNodes := by
  rw [← CanonTree.forestToBinary_numNodes, CanonTree.forestToBinary_binaryToForest]

/-- Ordered rooted trees on `n` vertices, modeled as `{t : CanonTree // t.size = n}`. -/
abbrev OrderedRootedTree (n : ℕ) : Type := {t : CanonTree // t.size = n}

/-- Definitional characterization of `OrderedRootedTree`. -/
theorem OrderedRootedTree.def_eq (n : ℕ) :
    OrderedRootedTree n = {t : CanonTree // t.size = n} := rfl

/-- There are no `0`-vertex ordered rooted trees. -/
@[expose] instance instIsEmptyOrderedRootedTreeZero : IsEmpty (OrderedRootedTree 0) :=
  ⟨fun ⟨t, ht⟩ ↦ by
    have hpos := t.size_pos
    omega⟩

/-- Knuth's first-child / next-sibling equivalence between `(n + 1)`-vertex ordered rooted trees
and `n`-node binary trees `BinaryTree Unit`. -/
@[expose] def orderedRootedTreeEquivBinaryTree (n : ℕ) :
    OrderedRootedTree (n + 1) ≃ {b : BinaryTree Unit // b.numNodes = n} where
  toFun t :=
    match t with
    | ⟨.node cs, ht⟩ =>
      ⟨CanonTree.forestToBinary cs, by
        rw [CanonTree.forestToBinary_numNodes]
        rw [CanonTree.size_node] at ht
        omega⟩
  invFun b :=
    ⟨.node (CanonTree.binaryToForest b.1), by
      rw [CanonTree.size_node, CanonTree.binaryToForest_sum_size, b.2, add_comm]⟩
  left_inv t := by
    rcases t with ⟨⟨cs⟩, ht⟩
    exact Subtype.ext (congrArg CanonTree.node (CanonTree.binaryToForest_forestToBinary cs))
  right_inv b := by
    rcases b with ⟨b, hb⟩
    exact Subtype.ext (CanonTree.forestToBinary_binaryToForest b)

/-- Definitional evaluation of `orderedRootedTreeEquivBinaryTree` on `.node cs`. -/
@[simp]
theorem orderedRootedTreeEquivBinaryTree_apply_coe (n : ℕ) (cs : List CanonTree)
    (h : (CanonTree.node cs).size = n + 1) :
    (orderedRootedTreeEquivBinaryTree n ⟨.node cs, h⟩).1 = CanonTree.forestToBinary cs := rfl

/-- Definitional evaluation of `(orderedRootedTreeEquivBinaryTree n).symm`. -/
@[simp]
theorem orderedRootedTreeEquivBinaryTree_symm_apply_coe (n : ℕ)
    (b : {b : BinaryTree Unit // b.numNodes = n}) :
    ((orderedRootedTreeEquivBinaryTree n).symm b).1 =
      CanonTree.node (CanonTree.binaryToForest b.1) := rfl

/-- Equivalence between `{b : BinaryTree Unit // b.numNodes = n}` and the `Finset` subtype
`↥(BinaryTree.treesOfNumNodesEq n)`. -/
@[expose] def binaryTreeNumNodesEquivFinset (n : ℕ) :
    {b : BinaryTree Unit // b.numNodes = n} ≃ ↥(BinaryTree.treesOfNumNodesEq n) where
  toFun b := ⟨b.1, BinaryTree.mem_treesOfNumNodesEq.mpr b.2⟩
  invFun b := ⟨b.1, BinaryTree.mem_treesOfNumNodesEq.mp b.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem binaryTreeNumNodesEquivFinset_apply_coe (n : ℕ)
    (b : {b : BinaryTree Unit // b.numNodes = n}) :
    (binaryTreeNumNodesEquivFinset n b).1 = b.1 := rfl

@[simp]
theorem binaryTreeNumNodesEquivFinset_symm_apply_coe (n : ℕ)
    (b : ↥(BinaryTree.treesOfNumNodesEq n)) :
    ((binaryTreeNumNodesEquivFinset n).symm b).1 = b.1 := rfl

/-- Computable `Fintype` instance on `OrderedRootedTree n` via `BinaryTree.treesOfNumNodesEq`. -/
instance instFintypeOrderedRootedTree : ∀ n : ℕ, Fintype (OrderedRootedTree n)
  | 0 => Fintype.ofIsEmpty
  | n + 1 =>
    Fintype.ofEquiv ↥(BinaryTree.treesOfNumNodesEq n)
      ((orderedRootedTreeEquivBinaryTree n).trans (binaryTreeNumNodesEquivFinset n)).symm

/-- For every `n : ℕ`, `OrderedRootedTree (n + 1)` is inhabited (by the `n`-leaf corolla). -/
instance instNonemptyOrderedRootedTreeSucc (n : ℕ) : Nonempty (OrderedRootedTree (n + 1)) :=
  ⟨⟨.node (List.replicate n (.node [])), by
    rw [CanonTree.size_node, List.map_replicate, List.sum_replicate]
    simp [CanonTree.size_node, Nat.add_comm]⟩⟩

/-- There are `0` ordered rooted trees on `0` vertices. -/
theorem fintypeCard_orderedRootedTree_zero : Fintype.card (OrderedRootedTree 0) = 0 :=
  Fintype.card_eq_zero

/-- **Catalan enumeration of ordered rooted trees (shifted form):** there are `catalan n`
ordered rooted trees on `n + 1` vertices. -/
theorem fintypeCard_orderedRootedTree_succ (n : ℕ) :
    Fintype.card (OrderedRootedTree (n + 1)) = catalan n := by
  rw [Fintype.card_congr
    ((orderedRootedTreeEquivBinaryTree n).trans (binaryTreeNumNodesEquivFinset n)),
    Fintype.card_coe, BinaryTree.treesOfNumNodesEq_card_eq_catalan]

/-- **Catalan enumeration of ordered rooted trees:** for `1 ≤ n`, there are `catalan (n - 1)`
ordered rooted trees on `n` vertices. -/
theorem fintypeCard_orderedRootedTree (n : ℕ) (hn : 1 ≤ n) :
    Fintype.card (OrderedRootedTree n) = catalan (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  exact fintypeCard_orderedRootedTree_succ m

/-- `Nat.card` form of Catalan enumeration for `OrderedRootedTree (n + 1)`. -/
theorem natCard_orderedRootedTree_succ (n : ℕ) :
    Nat.card (OrderedRootedTree (n + 1)) = catalan n := by
  rw [Nat.card_eq_fintype_card, fintypeCard_orderedRootedTree_succ]

end KnuthCatalan

/-! ### 3. Uniform Source Entropies and Asymptotic Bit Rates -/

section TreeEntropies

private lemma catalan_pos (n : ℕ) : 0 < catalan n := by
  rw [catalan_eq_centralBinom_div]
  exact Nat.div_pos (Nat.le_of_dvd (Nat.centralBinom_pos n) (Nat.succ_dvd_centralBinom n))
    (Nat.succ_pos n)

/-- Base-`D` Shannon entropy of the uniform distribution `PMF.uniformFintype X` equals
`Real.logb D (Fintype.card X)`. -/
theorem pmfEntropyBase_uniformFintype (X : Type*) [Fintype X] [Nonempty X] (D : ℕ) :
    InformationTheory.pmfEntropyBase D (PMF.uniformFintype X) = Real.logb D (Fintype.card X) := by
  rw [InformationTheory.pmfEntropyBase_def, ← InformationTheory.pmfShannonEntropyReal_def,
    (InformationTheory.pmfShannonEntropyReal_eq_log_card_iff (PMF.uniformFintype X)).mpr rfl,
    Real.log_div_log]

/-- Exact base-2 Shannon entropy of the uniform distribution on `(n + 1)`-vertex ordered rooted
trees equals `Real.logb 2 (catalan n)`. -/
theorem pmfEntropyBase_uniform_orderedRootedTree (n : ℕ) :
    InformationTheory.pmfEntropyBase 2 (PMF.uniformFintype (OrderedRootedTree (n + 1))) =
      Real.logb 2 (catalan n) := by
  rw [pmfEntropyBase_uniformFintype, fintypeCard_orderedRootedTree_succ]
  norm_num

/-- Linear upper bound: encoding an `(n + 1)`-vertex ordered rooted tree requires at most `2 * n`
bits of entropy. -/
theorem pmfEntropyBase_uniform_orderedRootedTree_le (n : ℕ) :
    InformationTheory.pmfEntropyBase 2 (PMF.uniformFintype (OrderedRootedTree (n + 1))) ≤
      2 * (n : ℝ) := by
  rw [pmfEntropyBase_uniform_orderedRootedTree]
  have hpos : (0 : ℝ) < catalan n := Nat.cast_pos.mpr (catalan_pos n)
  have hle : (catalan n : ℝ) ≤ (2 : ℝ) ^ (2 * n) := by
    calc
      (catalan n : ℝ) ≤ (4 : ℝ) ^ n := by exact_mod_cast Nat.catalan_le_four_pow n
      _ = (2 : ℝ) ^ (2 * n) := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul]
  calc
    Real.logb 2 (catalan n) ≤ Real.logb 2 ((2 : ℝ) ^ (2 * n)) :=
      Real.logb_le_logb_of_le one_lt_two hpos hle
    _ = 2 * (n : ℝ) := by
      rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
      push_cast
      ring

private lemma real_four_pow_div_eq_two_pow (n : ℕ) :
    Real.logb 2 ((4 : ℝ) ^ n) = 2 * (n : ℝ) := by
  have h4 : (4 : ℝ) ^ n = (2 : ℝ) ^ (2 * n) := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul]
  rw [h4, Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
  push_cast
  ring

/-- Sharp Wallis lower bound on the base-2 entropy of uniform `(n + 1)`-vertex ordered rooted
trees: `2 * n - log₂ ((n + 1) √(π (n + 1/2))) < H₂(uniform(OrderedRootedTree (n + 1)))`. -/
theorem pmfEntropyBase_uniform_orderedRootedTree_gt (n : ℕ) :
    2 * (n : ℝ) - Real.logb 2 (((n : ℝ) + 1) * Real.sqrt (Real.pi * ((n : ℝ) + 1 / 2))) <
      InformationTheory.pmfEntropyBase 2 (PMF.uniformFintype (OrderedRootedTree (n + 1))) := by
  rw [pmfEntropyBase_uniform_orderedRootedTree]
  have hsucc_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hsqrt_pos : 0 < Real.sqrt (Real.pi * ((n : ℝ) + 1 / 2)) :=
    Real.sqrt_pos.mpr (mul_pos Real.pi_pos (by positivity))
  have hden_pos : 0 < ((n : ℝ) + 1) * Real.sqrt (Real.pi * ((n : ℝ) + 1 / 2)) :=
    mul_pos hsucc_pos hsqrt_pos
  have h4_pos : (0 : ℝ) < (4 : ℝ) ^ n := by positivity
  have hlow_pos : 0 < (4 : ℝ) ^ n / (((n : ℝ) + 1) * Real.sqrt (Real.pi * ((n : ℝ) + 1 / 2))) :=
    div_pos h4_pos hden_pos
  have hcb_eq : ((n : ℝ) + 1) * (catalan n : ℝ) = (n.centralBinom : ℝ) := by
    exact_mod_cast succ_mul_catalan_eq_centralBinom n
  have hlt_cb := Nat.four_pow_div_sqrt_pi_mul_lt_centralBinom n
  have hlt_cat :
      (4 : ℝ) ^ n / (((n : ℝ) + 1) * Real.sqrt (Real.pi * ((n : ℝ) + 1 / 2))) <
        (catalan n : ℝ) := by
    rw [mul_comm ((n : ℝ) + 1), ← div_div, div_lt_iff₀ hsucc_pos, mul_comm (catalan n : ℝ),
      hcb_eq]
    exact hlt_cb
  have hlog_lt := Real.logb_lt_logb one_lt_two hlow_pos hlt_cat
  rwa [Real.logb_div h4_pos.ne' hden_pos.ne', real_four_pow_div_eq_two_pow] at hlog_lt

/-- Sharp Wallis upper bound on the base-2 entropy of uniform `(n + 1)`-vertex ordered rooted
trees for `1 ≤ n`: `H₂(uniform(OrderedRootedTree (n + 1))) < 2 * n - log₂ ((n + 1) √(π n))`. -/
theorem pmfEntropyBase_uniform_orderedRootedTree_lt {n : ℕ} (hn : 1 ≤ n) :
    InformationTheory.pmfEntropyBase 2 (PMF.uniformFintype (OrderedRootedTree (n + 1))) <
      2 * (n : ℝ) - Real.logb 2 (((n : ℝ) + 1) * Real.sqrt (Real.pi * (n : ℝ))) := by
  rw [pmfEntropyBase_uniform_orderedRootedTree]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsucc_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hsqrt_pos : 0 < Real.sqrt (Real.pi * (n : ℝ)) :=
    Real.sqrt_pos.mpr (mul_pos Real.pi_pos hn_pos)
  have hden_pos : 0 < ((n : ℝ) + 1) * Real.sqrt (Real.pi * (n : ℝ)) :=
    mul_pos hsucc_pos hsqrt_pos
  have h4_pos : (0 : ℝ) < (4 : ℝ) ^ n := by positivity
  have hcat_pos : (0 : ℝ) < (catalan n : ℝ) := Nat.cast_pos.mpr (catalan_pos n)
  have hcb_eq : ((n : ℝ) + 1) * (catalan n : ℝ) = (n.centralBinom : ℝ) := by
    exact_mod_cast succ_mul_catalan_eq_centralBinom n
  have hlt_cb := Nat.centralBinom_lt_four_pow_div_sqrt_pi_mul hn
  have hcat_lt :
      (catalan n : ℝ) < (4 : ℝ) ^ n / (((n : ℝ) + 1) * Real.sqrt (Real.pi * (n : ℝ))) := by
    rw [mul_comm ((n : ℝ) + 1), ← div_div, lt_div_iff₀ hsucc_pos, mul_comm (catalan n : ℝ),
      hcb_eq]
    exact hlt_cb
  have hlog_lt := Real.logb_lt_logb one_lt_two hcat_pos hcat_lt
  rwa [Real.logb_div h4_pos.ne' hden_pos.ne', real_four_pow_div_eq_two_pow] at hlog_lt

/-- **Asymptotic entropy rate of ordered rooted trees:**
`H₂(uniform(OrderedRootedTree (n + 1))) / n` converges to `2` bits per edge as `n → ∞`. -/
theorem tendsto_pmfEntropyBase_uniform_orderedRootedTree_div :
    Filter.Tendsto
      (fun n : ℕ ↦
        InformationTheory.pmfEntropyBase 2 (PMF.uniformFintype (OrderedRootedTree (n + 1))) /
          (n : ℝ))
      Filter.atTop (𝓝 2) := by
  have hlog_pi : Filter.Tendsto (fun n : ℕ ↦ Real.logb 2 Real.pi / (n : ℝ)) Filter.atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  have hlog_n1 :
      Filter.Tendsto (fun n : ℕ ↦ Real.logb 2 ((n : ℝ) + 1) / (n : ℝ)) Filter.atTop (𝓝 0) := by
    have h1 : Filter.Tendsto (fun x : ℝ ↦ Real.logb 2 x ^ 1 / (1 * x + (-1)))
        Filter.atTop (𝓝 0) :=
      Real.tendsto_pow_logb_div_mul_add_atTop 1 (-1) 1 one_ne_zero
    have h2 : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
    refine (h1.comp h2).congr fun n ↦ ?_
    dsimp only [Function.comp_apply]
    rw [pow_one, one_mul, add_neg_cancel_right]
  have hlow_tendsto :
      Filter.Tendsto
        (fun n : ℕ ↦
          2 - (Real.logb 2 Real.pi / (n : ℝ) + 2 * (Real.logb 2 ((n : ℝ) + 1) / (n : ℝ))))
        Filter.atTop (𝓝 2) := by
    simpa using tendsto_const_nhds.sub (hlog_pi.add (tendsto_const_nhds.mul hlog_n1))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_tendsto tendsto_const_nhds ?_ ?_
  · refine Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hgt := pmfEntropyBase_uniform_orderedRootedTree_gt n
    have hpi_ge : 1 ≤ Real.pi * ((n : ℝ) + 1) := by
      have hpi2 : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
      have _hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
      nlinarith
    have hsqrt_le : Real.sqrt (Real.pi * ((n : ℝ) + 1 / 2)) ≤ Real.pi * ((n : ℝ) + 1) := by
      have hsq : Real.sqrt (Real.pi * ((n : ℝ) + 1 / 2)) ^ 2 ≤ (Real.pi * ((n : ℝ) + 1)) ^ 2 := by
        rw [Real.sq_sqrt (mul_nonneg Real.pi_pos.le (by positivity))]
        have hle1 : Real.pi * ((n : ℝ) + 1 / 2) ≤ Real.pi * ((n : ℝ) + 1) := by
          nlinarith [Real.pi_pos]
        nlinarith
      exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq
    have hden_le :
        ((n : ℝ) + 1) * Real.sqrt (Real.pi * ((n : ℝ) + 1 / 2)) ≤
          Real.pi * ((n : ℝ) + 1) ^ 2 := by
      calc
        ((n : ℝ) + 1) * Real.sqrt (Real.pi * ((n : ℝ) + 1 / 2)) ≤
            ((n : ℝ) + 1) * (Real.pi * ((n : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
        _ = Real.pi * ((n : ℝ) + 1) ^ 2 := by ring
    have hden_pos : 0 < ((n : ℝ) + 1) * Real.sqrt (Real.pi * ((n : ℝ) + 1 / 2)) :=
      mul_pos (by positivity) (Real.sqrt_pos.mpr (mul_pos Real.pi_pos (by positivity)))
    have hlog_den_le :
        Real.logb 2 (((n : ℝ) + 1) * Real.sqrt (Real.pi * ((n : ℝ) + 1 / 2))) ≤
          Real.logb 2 Real.pi + 2 * Real.logb 2 ((n : ℝ) + 1) := by
      have hle := Real.logb_le_logb_of_le one_lt_two hden_pos hden_le
      have hpow_pos : (0 : ℝ) < ((n : ℝ) + 1) ^ 2 := by positivity
      rwa [Real.logb_mul Real.pi_pos.ne' hpow_pos.ne', Real.logb_pow, Nat.cast_ofNat] at hle
    have hdiv_le :
        2 - (Real.logb 2 Real.pi / (n : ℝ) + 2 * (Real.logb 2 ((n : ℝ) + 1) / (n : ℝ))) ≤
          (2 * (n : ℝ) -
            Real.logb 2 (((n : ℝ) + 1) * Real.sqrt (Real.pi * ((n : ℝ) + 1 / 2)))) / (n : ℝ) := by
      have hid :
          2 - (Real.logb 2 Real.pi / (n : ℝ) + 2 * (Real.logb 2 ((n : ℝ) + 1) / (n : ℝ))) =
            (2 * (n : ℝ) - (Real.logb 2 Real.pi + 2 * Real.logb 2 ((n : ℝ) + 1))) / (n : ℝ) := by
        field_simp [hn_pos.ne']
      rw [hid]
      exact div_le_div_of_nonneg_right (sub_le_sub_left hlog_den_le _) hn_pos.le
    exact hdiv_le.trans (div_le_div_of_nonneg_right hgt.le hn_pos.le)
  · refine Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    exact (div_le_iff₀ hn_pos).mpr (pmfEntropyBase_uniform_orderedRootedTree_le n)

/-- `Fintype` instance on `{T : SimpleGraph V // T.IsTree}` whenever `[Fintype V]`. -/
noncomputable scoped instance instFintypeSubtypeIsTree (V : Type*) [Fintype V] :
    Fintype {T : SimpleGraph V // T.IsTree} := by
  classical exact Subtype.fintype _

/-- Whenever `n ≠ 0`, `{T : SimpleGraph (Fin n) // T.IsTree}` is nonempty (via `pathGraph n`). -/
scoped instance instNonemptySubtypeIsTreeFin (n : ℕ) [NeZero n] :
    Nonempty {T : SimpleGraph (Fin n) // T.IsTree} :=
  ⟨⟨pathGraph n, isTree_pathGraph.mpr (NeZero.ne n)⟩⟩

/-- **Uniform Cayley labeled tree entropy:** for every `n : ℕ` with `[NeZero n]`, the base-2
Shannon entropy of the uniform distribution on labeled trees on `Fin n` equals
`((n : ℝ) - 2) * Real.logb 2 n` (including `0` at `n = 1`). -/
theorem pmfEntropyBase_uniform_labeledTree (n : ℕ) [NeZero n] :
    InformationTheory.pmfEntropyBase 2
        (PMF.uniformFintype {T : SimpleGraph (Fin n) // T.IsTree}) =
      ((n : ℝ) - 2) * Real.logb 2 n := by
  rw [pmfEntropyBase_uniformFintype, fintypeCard_isTree, Fintype.card_fin]
  rcases eq_or_ne n 1 with rfl | hn1
  · simp
  · have hn2 : 2 ≤ n := by
      have hpos := NeZero.pos n
      omega
    rw [Nat.cast_pow, Real.logb_pow, Nat.cast_sub hn2]
    norm_num

/-- Shifted `(n + 1)`-vertex form of `pmfEntropyBase_uniform_labeledTree` valid for all `n : ℕ`. -/
theorem pmfEntropyBase_uniform_labeledTree_succ (n : ℕ) :
    InformationTheory.pmfEntropyBase 2
        (PMF.uniformFintype {T : SimpleGraph (Fin (n + 1)) // T.IsTree}) =
      (((n + 1 : ℕ) : ℝ) - 2) * Real.logb 2 (n + 1) := by
  simpa using pmfEntropyBase_uniform_labeledTree (n + 1)

/-- **Asymptotic entropy rate of Cayley labeled trees:** normalized by `N log₂ N` (`N = n + 1`),
the base-2 Shannon entropy of the uniform distribution on labeled trees on `Fin (n + 1)` converges
to `1` as `n → ∞`. -/
theorem tendsto_pmfEntropyBase_uniform_labeledTree_div :
    Filter.Tendsto
      (fun n : ℕ ↦
        InformationTheory.pmfEntropyBase 2
            (PMF.uniformFintype {T : SimpleGraph (Fin (n + 1)) // T.IsTree}) /
          (((n + 1 : ℕ) : ℝ) * Real.logb 2 (n + 1)))
      Filter.atTop (𝓝 1) := by
  have hlim : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) - 2 / ((n : ℝ) + 1)) Filter.atTop (𝓝 1) := by
    have h2 : Filter.Tendsto (fun n : ℕ ↦ (2 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
    simpa using tendsto_const_nhds.sub h2
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_atTop.mpr ⟨1, fun _ h ↦ h⟩] with n hn
  rw [pmfEntropyBase_uniform_labeledTree_succ]
  have h1_lt : (1 : ℝ) < (n : ℝ) + 1 := by exact_mod_cast (by omega : (1 : ℕ) < n + 1)
  have hlog_pos : 0 < Real.logb 2 ((n : ℝ) + 1) := Real.logb_pos one_lt_two h1_lt
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  push_cast
  field_simp [hlog_pos.ne', hn1_pos.ne']

end TreeEntropies

/-! ### 4. Concrete Enumeration, Separation, and Entropy Witnesses -/

section Witnesses

/-- There is a unique `1`-vertex ordered rooted tree (`C₀ = 1`). -/
theorem fintypeCard_orderedRootedTree_one : Fintype.card (OrderedRootedTree 1) = 1 := by
  rw [fintypeCard_orderedRootedTree_succ, catalan_zero]

/-- There are `C₂ = 2` ordered rooted trees on `3` vertices (the unary path and the `2`-leaf
corolla). -/
theorem fintypeCard_orderedRootedTree_three : Fintype.card (OrderedRootedTree 3) = 2 := by
  rw [fintypeCard_orderedRootedTree_succ, catalan_two]

/-- There are `C₃ = 5` ordered rooted trees on `4` vertices. -/
theorem fintypeCard_orderedRootedTree_four : Fintype.card (OrderedRootedTree 4) = 5 := by
  rw [fintypeCard_orderedRootedTree_succ, catalan_three]

/-- Separation witnesses on `CanonTree`: a `3`-vertex unary path has `numLeaves = 1 < size` and
satisfies `IsPath`, while a `3`-vertex `2`-leaf corolla has `numLeaves = 2` and `¬ IsPath`. -/
private theorem exists_orderedRootedTree_path_and_branch_witnesses :
    ∃ (p b : OrderedRootedTree 3),
      CanonTree.IsPath p.1 ∧ CanonTree.numLeaves p.1 = 1 ∧ CanonTree.height p.1 = 2 ∧
      ¬ CanonTree.IsPath b.1 ∧ CanonTree.numLeaves b.1 = 2 ∧ CanonTree.height b.1 = 1 := by
  let p : OrderedRootedTree 3 :=
    ⟨.node [.node [.node []]], by simp [CanonTree.size_node]⟩
  let b : OrderedRootedTree 3 :=
    ⟨.node [.node [], .node []], by simp [CanonTree.size_node]⟩
  refine ⟨p, b, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [p]
  · simp [p]
  · simp [p]
  · simp [b]
  · simp [b]
  · simp [b]

/-- On `OrderedRootedTree 3` (`2` elements), the uniform binary entropy is exactly `1` bit. -/
theorem pmfEntropyBase_uniform_orderedRootedTree_two :
    InformationTheory.pmfEntropyBase 2 (PMF.uniformFintype (OrderedRootedTree 3)) = 1 := by
  rw [pmfEntropyBase_uniform_orderedRootedTree 2, catalan_two, Nat.cast_ofNat,
    Real.logb_self_eq_one one_lt_two]

/-- On `{T : SimpleGraph (Fin 3) // T.IsTree}` (`3` elements), the uniform binary entropy equals
`Real.logb 2 3`. -/
theorem pmfEntropyBase_uniform_labeledTree_three :
    InformationTheory.pmfEntropyBase 2
        (PMF.uniformFintype {T : SimpleGraph (Fin 3) // T.IsTree}) =
      Real.logb 2 3 := by
  rw [pmfEntropyBase_uniform_labeledTree 3]
  norm_num

end Witnesses

end PaperLib.SimpleGraph
