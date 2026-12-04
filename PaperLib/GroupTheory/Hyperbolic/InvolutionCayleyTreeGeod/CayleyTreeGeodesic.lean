module

public import PaperLib.GroupTheory.Artin.RightAngledInvolutionWord.InvolutionNormalForm
public import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.TightGeodesic.RipsHyperbolic

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.List.Chain
import Mathlib.Data.Nat.Find
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Regular Involution Cayley Trees, Geodesics, Tripod Medians, and Translation Axes

This module develops the metric-tree geometry and isometry axis theory of the universal Coxeter
group `W_I = UniversalCoxeterWord I`:

1. **Edge-`I`-colored `|I|`-regular simplicial Cayley tree `involutionCayleyGraph I`**: defines
   adjacency `Adj x y ↔ ∃ i : I, y = x * of i`, proves unique edge-coloring, exact `|I|`-regularity
   via `involutionCayleyNeighborEquiv`, left-translation automorphisms `leftTranslationAut`,
   connectedness, acyclicity (`SimpleGraph.IsTree`), exact word-metric distance
   `dist x y = (x⁻¹ * y).length`, unique reduced-word geodesics, tripod median `treeMedian`, and
   exact Gromov `0`-hyperbolicity (`involutionCayleyTree_uniqueGeodesic_zeroHyp`).
2. **Elliptic-vs-hyperbolic isometry trichotomy and bi-infinite invariant axis**: defines vertex
   displacement, vertex and geometric translation lengths, and periodic axis vertices `axisVertex`,
   and proves `cyclicallyReduced_translationLength_axis`.

## Main declarations

- `GroupTheory.InvolutionCoxeterTree.involutionCayleyGraph`
- `GroupTheory.InvolutionCoxeterTree.involutionCayleyNeighborEquiv`
- `GroupTheory.InvolutionCoxeterTree.involutionCayleyTree_uniqueGeodesic_zeroHyp`
- `GroupTheory.InvolutionCoxeterTree.axisVertex`
- `GroupTheory.InvolutionCoxeterTree.cyclicallyReduced_translationLength_axis`

## Formalization notes

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
The compact ultrametric Cantor visual boundary `∂T_I` lives in sibling module
`CayleyTreeBoundary`.
-/

public section

namespace GroupTheory.InvolutionCoxeterTree

universe u

open UniversalCoxeterWord

/-! ### 1. Edge-`I`-Colored `|I|`-Regular Involution Cayley Tree -/

section CayleyTree

/-- Edge-`I`-colored Cayley graph `T_I` of `UniversalCoxeterWord I`: vertices `x, y` are adjacent
iff `y = x * of i` for some generator `i : I`. -/
def involutionCayleyGraph (I : Type u) : SimpleGraph (UniversalCoxeterWord I) where
  Adj x y := ∃ i : I, y = x * of i
  symm := ⟨fun _ _ ⟨i, h⟩ ↦ ⟨i, by rw [h, mul_assoc, of_mul_self, mul_one]⟩⟩
  loopless := ⟨fun _ ⟨i, h⟩ ↦ of_ne_one i (by simpa using h.symm)⟩

/-- Adjacency characterization in `involutionCayleyGraph I`. -/
theorem involutionCayleyGraph_adj {I : Type u} {x y : UniversalCoxeterWord I} :
    (involutionCayleyGraph I).Adj x y ↔ ∃ i : I, y = x * of i := Iff.rfl

/-- Right-multiplying any vertex by `of i` produces an adjacent vertex. -/
theorem involutionCayleyGraph_adj_of {I : Type u} (x : UniversalCoxeterWord I) (i : I) :
    (involutionCayleyGraph I).Adj x (x * of i) := ⟨i, rfl⟩

/-- Uniqueness of the generator color labeling an edge in `involutionCayleyGraph I`. -/
theorem involutionCayleyGraph_edgeColor_unique {I : Type u} {x y : UniversalCoxeterWord I}
    {i j : I} (hi : y = x * of i) (hj : y = x * of j) : i = j :=
  of_injective (mul_left_cancel (hi.symm.trans hj))

/-- Unique generator color labeling an adjacent pair `(x, y)` in `involutionCayleyGraph I`. -/
noncomputable def involutionCayleyEdgeColor {I : Type u} {x y : UniversalCoxeterWord I}
    (h : (involutionCayleyGraph I).Adj x y) : I := h.choose

/-- Defining relation `y = x * of (involutionCayleyEdgeColor h)` for an edge `h`. -/
theorem involutionCayleyEdgeColor_spec {I : Type u} {x y : UniversalCoxeterWord I}
    (h : (involutionCayleyGraph I).Adj x y) : y = x * of (involutionCayleyEdgeColor h) :=
  h.choose_spec

/-- The edge color of `(x, x * of i)` is `i`. -/
@[simp, grind =]
theorem involutionCayleyEdgeColor_eq_of {I : Type u} {x : UniversalCoxeterWord I} (i : I)
    (h : (involutionCayleyGraph I).Adj x (x * of i)) : involutionCayleyEdgeColor h = i :=
  involutionCayleyGraph_edgeColor_unique (involutionCayleyEdgeColor_spec h) rfl

/-- Reversing an edge preserves its involution color. -/
theorem involutionCayleyEdgeColor_symm {I : Type u} {x y : UniversalCoxeterWord I}
    (h : (involutionCayleyGraph I).Adj x y) :
    involutionCayleyEdgeColor h.symm = involutionCayleyEdgeColor h := by
  have hy := involutionCayleyEdgeColor_spec h
  have hx : x = y * of (involutionCayleyEdgeColor h) := by
    calc x = x * (of (involutionCayleyEdgeColor h) * of (involutionCayleyEdgeColor h)) := by
          rw [of_mul_self, mul_one]
      _ = y * of (involutionCayleyEdgeColor h) := by rw [← mul_assoc, ← hy]
  exact involutionCayleyGraph_edgeColor_unique (involutionCayleyEdgeColor_spec h.symm) hx

/-- Exact `|I|`-regularity bijection between neighbors of `x` in `T_I` and `I`. -/
noncomputable def involutionCayleyNeighborEquiv {I : Type u} (x : UniversalCoxeterWord I) :
    (involutionCayleyGraph I).neighborSet x ≃ I where
  toFun y := involutionCayleyEdgeColor y.2
  invFun i := ⟨x * of i, involutionCayleyGraph_adj_of x i⟩
  left_inv y := Subtype.ext (involutionCayleyEdgeColor_spec y.2).symm
  right_inv i := involutionCayleyEdgeColor_eq_of i _

/-- Forward evaluation of `involutionCayleyNeighborEquiv`. -/
@[simp, grind =] theorem involutionCayleyNeighborEquiv_apply {I : Type u}
    (x : UniversalCoxeterWord I) (y : (involutionCayleyGraph I).neighborSet x) :
    involutionCayleyNeighborEquiv x y = involutionCayleyEdgeColor y.2 := by rfl

/-- Inverse evaluation of `involutionCayleyNeighborEquiv`. -/
@[simp, grind =] theorem involutionCayleyNeighborEquiv_symm_apply {I : Type u}
    (x : UniversalCoxeterWord I) (i : I) :
    ((involutionCayleyNeighborEquiv x).symm i : UniversalCoxeterWord I) = x * of i := by rfl

/-- Every vertex of `involutionCayleyGraph I` has exact degree `Fintype.card I`. -/
theorem involutionCayleyGraph_card_neighborSet {I : Type u} [Fintype I]
    (x : UniversalCoxeterWord I) : Nat.card ((involutionCayleyGraph I).neighborSet x) =
      Fintype.card I := by
  rw [Nat.card_congr (involutionCayleyNeighborEquiv x), Nat.card_eq_fintype_card]

/-- Left multiplication by `g : UniversalCoxeterWord I` as a color-preserving graph automorphism
of `involutionCayleyGraph I`. -/
noncomputable def leftTranslationAut {I : Type u} (g : UniversalCoxeterWord I) :
    involutionCayleyGraph I ≃g involutionCayleyGraph I where
  toFun x := g * x; invFun x := g⁻¹ * x
  left_inv x := by group
  right_inv x := by group
  map_rel_iff' {x y} := by
    simp only [Equiv.coe_fn_mk, involutionCayleyGraph_adj]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, by simpa [mul_assoc] using hi⟩,
      fun ⟨i, hi⟩ ↦ ⟨i, by rw [hi, mul_assoc]⟩⟩

/-- Action of `leftTranslationAut g` on a vertex `x`. -/
@[simp, grind =] theorem leftTranslationAut_apply {I : Type u} (g x : UniversalCoxeterWord I) :
    leftTranslationAut g x = g * x := by rfl

/-- Action of `(leftTranslationAut g).symm` on a vertex `x`. -/
@[simp, grind =] theorem leftTranslationAut_symm_apply {I : Type u} (g x : UniversalCoxeterWord I) :
    (leftTranslationAut g).symm x = g⁻¹ * x := by rfl

/-- Canonical list-driven walk in `involutionCayleyGraph I` starting at `x` along letters `ω`. -/
noncomputable def listWalk {I : Type u} : ∀ (x : UniversalCoxeterWord I) (ω : List I),
    (involutionCayleyGraph I).Walk x (x * (ω.map of).prod)
  | x, [] => SimpleGraph.Walk.nil.copy rfl (by simp)
  | x, i :: tl => SimpleGraph.Walk.cons (involutionCayleyGraph_adj_of x i)
      ((listWalk (x * of i) tl).copy rfl (by simp [mul_assoc]))

/-- The length of `listWalk x ω` equals `ω.length`. -/
@[simp, grind =] theorem listWalk_length {I : Type u} (x : UniversalCoxeterWord I) (ω : List I) :
    (listWalk x ω).length = ω.length := by
  induction ω generalizing x with | nil => simp [listWalk] | cons _ _ ih => simp [listWalk, ih]

/-- Canonical reduced-word geodesic walk from `x` to `y` in `involutionCayleyGraph I`. -/
noncomputable def geodesicWalk {I : Type u} (x y : UniversalCoxeterWord I) :
    (involutionCayleyGraph I).Walk x y :=
  (listWalk x (x⁻¹ * y).toList).copy rfl (by rw [prod_map_of_toList]; group)

/-- The length of `geodesicWalk x y` equals `(x⁻¹ * y).length`. -/
@[simp, grind =] theorem geodesicWalk_length {I : Type u} (x y : UniversalCoxeterWord I) :
    (geodesicWalk x y).length = (x⁻¹ * y).length := by simp [geodesicWalk, length_def]

/-- The involution Cayley graph `involutionCayleyGraph I` is connected. -/
theorem involutionCayleyGraph_connected (I : Type u) : (involutionCayleyGraph I).Connected :=
  SimpleGraph.Connected.mk fun x y ↦ ⟨geodesicWalk x y⟩

/-- Edge-color word traced along a walk `p` in `involutionCayleyGraph I`. -/
noncomputable def walkLabels {I : Type u} :
    ∀ {x y : UniversalCoxeterWord I}, (involutionCayleyGraph I).Walk x y → List I
  | _, _, .nil => []
  | _, _, .cons h p => involutionCayleyEdgeColor h :: walkLabels p

/-- The label list `walkLabels p` has the same length as `p`. -/
@[simp] theorem walkLabels_length {I : Type u} {x y : UniversalCoxeterWord I}
    (p : (involutionCayleyGraph I).Walk x y) : (walkLabels p).length = p.length := by
  induction p with | nil => rfl | cons _ _ ih => simp [walkLabels, ih]

/-- Multiplying the start vertex by the label product along `p` reaches its endpoint. -/
theorem walkLabels_prod {I : Type u} {x y : UniversalCoxeterWord I}
    (p : (involutionCayleyGraph I).Walk x y) : x * ((walkLabels p).map of).prod = y := by
  induction p with
  | nil => simp [walkLabels]
  | cons h q ih =>
    simp only [walkLabels, List.map_cons, List.prod_cons, ← mul_assoc]
    rw [← involutionCayleyEdgeColor_spec h, ih]

/-- Every walk from `x` to `y` has length at least `(x⁻¹ * y).length`. -/
theorem length_inv_mul_le_walk_length {I : Type u} {x y : UniversalCoxeterWord I}
    (p : (involutionCayleyGraph I).Walk x y) : (x⁻¹ * y).length ≤ p.length := by
  let _ := Classical.decEq I
  have hprod : x⁻¹ * y = ofList (walkLabels p) := by
    rw [← eq_inv_mul_iff_mul_eq.mpr (walkLabels_prod p)]
    induction walkLabels p with | nil => simp | cons _ _ ih => simp [ih]
  rw [hprod, ← walkLabels_length p]; exact List.length_coxeterReduce_le _

/-- Exact word-metric distance in `involutionCayleyGraph I`: `dist x y = (x⁻¹ * y).length`. -/
@[simp, grind =]
theorem involutionCayleyGraph_dist {I : Type u} (x y : UniversalCoxeterWord I) :
    (involutionCayleyGraph I).dist x y = (x⁻¹ * y).length := by
  refine le_antisymm ?_ ?_
  · simpa [geodesicWalk_length] using SimpleGraph.dist_le (geodesicWalk x y)
  · obtain ⟨p, hp⟩ := (involutionCayleyGraph_connected I).exists_walk_length_eq_dist x y
    rw [← hp]; exact length_inv_mul_le_walk_length p

private lemma walkLabels_isChain_of_isTrail {I : Type u} {x y : UniversalCoxeterWord I}
    {p : (involutionCayleyGraph I).Walk x y} (hp : p.IsTrail) : (walkLabels p).IsChain (· ≠ ·) := by
  induction p with
  | nil => exact List.isChain_nil
  | @cons u v w h q ih =>
    have hq_trail : q.IsTrail := hp.of_cons
    cases q with
    | nil => exact List.isChain_singleton _
    | @cons _ z _ h' q' =>
      refine List.isChain_cons_cons.mpr ⟨fun heq ↦ ?_, ih hq_trail⟩
      have h1 := involutionCayleyEdgeColor_spec h'; have h2 := involutionCayleyEdgeColor_spec h
      have h3 : v * of (involutionCayleyEdgeColor h) =
          u * (of (involutionCayleyEdgeColor h) * of (involutionCayleyEdgeColor h)) := by
        rw [← mul_assoc]; exact congrArg (· * of _) h2
      have hzu : z = u := by rw [h1, ← heq, h3, of_mul_self, mul_one]
      subst hzu
      have hnd := hp.edges_nodup
      simp only [SimpleGraph.Walk.edges_cons, List.nodup_cons, List.mem_cons] at hnd
      exact hnd.1 (Or.inl Sym2.eq_swap)

/-- The involution Cayley graph `involutionCayleyGraph I` is acyclic. -/
theorem involutionCayleyGraph_isAcyclic (I : Type u) : (involutionCayleyGraph I).IsAcyclic := by
  intro v c hc
  have hchain : (walkLabels c).IsChain (· ≠ ·) := walkLabels_isChain_of_isTrail hc.isTrail
  have hne : walkLabels c ≠ [] := by
    cases c with | nil => exact absurd rfl hc.ne_nil | cons _ _ => exact List.cons_ne_nil _ _
  have hword : (⟨walkLabels c, hchain⟩ : UniversalCoxeterWord I) = 1 := by
    rw [← prod_map_of_toList ⟨walkLabels c, hchain⟩]; simpa using walkLabels_prod c
  exact hne (congrArg toList hword)

/-- The involution Cayley graph `involutionCayleyGraph I` is a tree. -/
theorem involutionCayleyGraph_isTree (I : Type u) : (involutionCayleyGraph I).IsTree :=
  ⟨involutionCayleyGraph_connected I, involutionCayleyGraph_isAcyclic I⟩

/-- The canonical reduced-word walk `geodesicWalk x y` is a geodesic. -/
theorem geodesicWalk_isGeodesic {I : Type u} (x y : UniversalCoxeterWord I) :
    (geodesicWalk x y).IsGeodesic := by
  rw [SimpleGraph.Walk.isGeodesic_iff, geodesicWalk_length, involutionCayleyGraph_dist]

/-- The canonical reduced-word walk `geodesicWalk x y` is a simple path. -/
theorem geodesicWalk_isPath {I : Type u} (x y : UniversalCoxeterWord I) :
    (geodesicWalk x y).IsPath := (geodesicWalk_isGeodesic x y).isPath

/-- Every simple path in `involutionCayleyGraph I` equals `geodesicWalk x y`. -/
theorem eq_geodesicWalk_of_isPath {I : Type u} {x y : UniversalCoxeterWord I}
    {p : (involutionCayleyGraph I).Walk x y} (hp : p.IsPath) : p = geodesicWalk x y :=
  (involutionCayleyGraph_isTree I).existsUnique_path x y |>.unique hp (geodesicWalk_isPath x y)

end CayleyTree

/-! ### 2. Longest Common Prefix, Tripod Median, and Exact Gromov `0`-Hyperbolicity -/

section ZeroHyperbolic

/-- Longest common prefix of two lists over a decidable alphabet. -/
private def lcpList {α : Type u} [DecidableEq α] : List α → List α → List α
  | a :: xs, b :: ys => if a = b then a :: lcpList xs ys else []
  | _, _ => []

private lemma lcpList_prefix_left {α : Type u} [DecidableEq α] (l₁ l₂ : List α) :
    lcpList l₁ l₂ <+: l₁ := by
  induction l₁ generalizing l₂ with
  | nil => simp [lcpList]
  | cons a xs ih =>
    cases l₂ with
    | nil => simp [lcpList]
    | cons b ys =>
      simp only [lcpList]; split_ifs
      · exact List.cons_prefix_cons.mpr ⟨rfl, ih ys⟩
      · exact List.nil_prefix

private lemma min_length_lcpList_le {α : Type u} [DecidableEq α] (l₁ l₂ l₃ : List α) :
    min (lcpList l₁ l₂).length (lcpList l₂ l₃).length ≤ (lcpList l₁ l₃).length := by
  induction l₁ generalizing l₂ l₃ with
  | nil => simp [lcpList]
  | cons a xs ih =>
    cases l₂ with
    | nil => simp [lcpList]
    | cons b ys =>
      cases l₃ with
      | nil => simp [lcpList]
      | cons c zs =>
        simp only [lcpList]
        by_cases hab : a = b
        · subst hab; by_cases hbc : a = c
          · subst hbc; simp only [↓reduceIte, List.length_cons]; have := ih ys zs; omega
          · simp [hbc]
        · simp [hab]

private lemma lcpList_split_spec {α : Type u} [DecidableEq α] (l₁ l₂ : List α) :
    ∃ t₁ t₂ : List α, l₁ = lcpList l₁ l₂ ++ t₁ ∧ l₂ = lcpList l₁ l₂ ++ t₂ ∧
      (t₁ = [] ∨ t₂ = [] ∨ t₁.head? ≠ t₂.head?) := by
  induction l₁ generalizing l₂ with
  | nil => exact ⟨[], l₂, by simp [lcpList], by simp [lcpList], Or.inl rfl⟩
  | cons a xs ih =>
    cases l₂ with
    | nil => exact ⟨a :: xs, [], by simp [lcpList], by simp [lcpList], Or.inr (Or.inl rfl)⟩
    | cons b ys =>
      simp only [lcpList]; split_ifs with h
      · subst h; obtain ⟨t₁, t₂, h1, h2, hd⟩ := ih ys
        exact ⟨t₁, t₂, by rw [List.cons_append, ← h1], by rw [List.cons_append, ← h2], hd⟩
      · exact ⟨a :: xs, b :: ys, rfl, rfl, Or.inr (Or.inr (by simp [h]))⟩

private lemma isChain_of_prefix {α : Type u} {p l : List α} (hp : p <+: l)
    (hl : l.IsChain (· ≠ ·)) : p.IsChain (· ≠ ·) := by
  obtain ⟨t, rfl⟩ := hp; exact (List.isChain_append.mp hl).1

/-- Longest common prefix word `lcpWord u v` of two reduced words `u, v`. -/
noncomputable def lcpWord {I : Type u} (u v : UniversalCoxeterWord I) : UniversalCoxeterWord I :=
  let _ := Classical.decEq I
  ⟨lcpList u.toList v.toList, isChain_of_prefix (lcpList_prefix_left _ _) u.isChain⟩

private theorem lcpWord_toList {I : Type u} (u v : UniversalCoxeterWord I) :
    let _ := Classical.decEq I
    (lcpWord u v).toList = lcpList u.toList v.toList := by rfl

/-- The reduced list of `lcpWord u v` is a prefix of `u.toList`. -/
theorem lcpWord_prefix_left {I : Type u} (u v : UniversalCoxeterWord I) :
    (lcpWord u v).toList <+: u.toList := by
  let _ := Classical.decEq I
  exact lcpList_prefix_left u.toList v.toList

/-- The reduced list of `lcpWord u v` is a prefix of `v.toList`. -/
theorem lcpWord_prefix_right {I : Type u} (u v : UniversalCoxeterWord I) :
    (lcpWord u v).toList <+: v.toList := by
  let _ := Classical.decEq I
  obtain ⟨_, t₂, _, h2, _⟩ := lcpList_split_spec u.toList v.toList
  exact ⟨t₂, h2.symm⟩

/-- Splitting characterization of `lcpWord u v`: `u.toList` and `v.toList` decompose as
`(lcpWord u v).toList ++ t₁` and `(lcpWord u v).toList ++ t₂` with diverging heads. -/
theorem lcpWord_split_spec {I : Type u} (u v : UniversalCoxeterWord I) :
    ∃ t₁ t₂ : List I, u.toList = (lcpWord u v).toList ++ t₁ ∧
      v.toList = (lcpWord u v).toList ++ t₂ ∧ (t₁ = [] ∨ t₂ = [] ∨ t₁.head? ≠ t₂.head?) := by
  let _ := Classical.decEq I
  exact lcpList_split_spec u.toList v.toList

/-- Exact length formula `2 * |lcp(u, v)| = |u| + |v| - |u⁻¹ * v|`. -/
theorem lcpWord_length_formula {I : Type u} (u v : UniversalCoxeterWord I) :
    2 * (lcpWord u v).length + (u⁻¹ * v).length = u.length + v.length := by
  let _ := Classical.decEq I
  obtain ⟨t₁, t₂, hu, hv, hdisj⟩ := lcpList_split_spec u.toList v.toList
  set p := lcpList u.toList v.toList
  have hp_len : (lcpWord u v).length = p.length := rfl
  have ht₁_chain : t₁.IsChain (· ≠ ·) := (List.isChain_append.mp (hu ▸ u.isChain)).2.1
  have ht₂_chain : t₂.IsChain (· ≠ ·) := (List.isChain_append.mp (hv ▸ v.isChain)).2.1
  have hrev_t₁ : t₁.reverse.IsChain (· ≠ ·) :=
    List.isChain_reverse.mpr (ht₁_chain.imp fun _ _ h ↦ h.symm)
  have hcat_chain : (t₁.reverse ++ t₂).IsChain (· ≠ ·) := by
    refine List.isChain_append.mpr ⟨hrev_t₁, ht₂_chain, fun a ha b hb ↦ ?_⟩
    rcases hdisj with rfl | rfl | hne
    · simp at ha
    · simp at hb
    · simp only [Option.mem_def, List.getLast?_reverse] at ha hb
      intro hab; subst hab; exact hne (ha.trans hb.symm)
  have huv_list : (u⁻¹ * v).toList = t₁.reverse ++ t₂ := by
    rw [toList_mul, toList_inv, hu, hv, List.reverse_append, List.append_assoc,
      ← List.coxeterReduce_append_coxeterReduce_right t₁.reverse (p.reverse ++ (p ++ t₂)),
      ← List.append_assoc p.reverse p t₂,
      ← List.coxeterReduce_append_coxeterReduce_left (p.reverse ++ p) t₂]
    have hpp : (p.reverse ++ p).coxeterReduce = [] := by
      have hp_chain : p.IsChain (· ≠ ·) := isChain_of_prefix (lcpList_prefix_left _ _) u.isChain
      have h1 : (⟨p, hp_chain⟩ : UniversalCoxeterWord I)⁻¹ * ⟨p, hp_chain⟩ = 1 :=
        inv_mul_cancel _
      have h2 := congrArg toList h1
      rw [toList_mul, toList_inv, toList_one] at h2
      exact h2
    rw [hpp, List.nil_append, List.coxeterReduce_append_coxeterReduce_right,
      List.coxeterReduce_eq_self_of_isChain_ne hcat_chain]
  have hlen_u : u.length = p.length + t₁.length := by rw [length_def, hu, List.length_append]
  have hlen_v : v.length = p.length + t₂.length := by rw [length_def, hv, List.length_append]
  have hlen_uv : (u⁻¹ * v).length = t₁.length + t₂.length := by
    rw [length_def, huv_list, List.length_append, List.length_reverse]
  omega

/-- Unique tripod median `m(x, y, z)` of three vertices in the Cayley tree `T_I`. -/
noncomputable def treeMedian {I : Type u} (x y z : UniversalCoxeterWord I) :
    UniversalCoxeterWord I := x * lcpWord (x⁻¹ * y) (x⁻¹ * z)

/-- Definitional unfolding of `treeMedian`. -/
theorem treeMedian_def {I : Type u} (x y z : UniversalCoxeterWord I) :
    treeMedian x y z = x * lcpWord (x⁻¹ * y) (x⁻¹ * z) := by rfl

private lemma lcpWord_dist_left {I : Type u} (u v : UniversalCoxeterWord I) :
    ((lcpWord u v)⁻¹ * u).length + (lcpWord u v).length = u.length := by
  let _ := Classical.decEq I
  obtain ⟨t₁, _, hu, _, _⟩ := lcpList_split_spec u.toList v.toList
  have ht₁_chain : t₁.IsChain (· ≠ ·) := (List.isChain_append.mp (hu ▸ u.isChain)).2.1
  have hmul : lcpWord u v * ⟨t₁, ht₁_chain⟩ = u := by
    apply ext
    rw [toList_mul, lcpWord_toList, ← hu, List.coxeterReduce_eq_self_of_isChain_ne u.isChain]
  have hinv : (lcpWord u v)⁻¹ * u = ⟨t₁, ht₁_chain⟩ := (eq_inv_mul_iff_mul_eq.mpr hmul).symm
  rw [hinv]; change t₁.length + (lcpList u.toList v.toList).length = u.toList.length
  conv_rhs => rw [hu, List.length_append]
  omega

private lemma lcpWord_dist_right {I : Type u} (u v : UniversalCoxeterWord I) :
    ((lcpWord u v)⁻¹ * v).length + (lcpWord u v).length = v.length := by
  let _ := Classical.decEq I
  obtain ⟨_, t₂, _, hv, _⟩ := lcpList_split_spec u.toList v.toList
  have ht₂_chain : t₂.IsChain (· ≠ ·) := (List.isChain_append.mp (hv ▸ v.isChain)).2.1
  have hmul : lcpWord u v * ⟨t₂, ht₂_chain⟩ = v := by
    apply ext
    rw [toList_mul, lcpWord_toList, ← hv, List.coxeterReduce_eq_self_of_isChain_ne v.isChain]
  have hinv : (lcpWord u v)⁻¹ * v = ⟨t₂, ht₂_chain⟩ := (eq_inv_mul_iff_mul_eq.mpr hmul).symm
  rw [hinv]; change t₂.length + (lcpList u.toList v.toList).length = v.toList.length
  conv_rhs => rw [hv, List.length_append]
  omega

/-- Pairwise geodesic-splitting equalities characterizing `treeMedian x y z`. -/
theorem treeMedian_dist_eq {I : Type u} (x y z : UniversalCoxeterWord I) :
    let m := treeMedian x y z
    (involutionCayleyGraph I).dist x y =
      (involutionCayleyGraph I).dist x m + (involutionCayleyGraph I).dist m y ∧
    (involutionCayleyGraph I).dist y z =
      (involutionCayleyGraph I).dist y m + (involutionCayleyGraph I).dist m z ∧
    (involutionCayleyGraph I).dist x z =
      (involutionCayleyGraph I).dist x m + (involutionCayleyGraph I).dist m z := by
  simp only [treeMedian, involutionCayleyGraph_dist]
  set u := x⁻¹ * y; set v := x⁻¹ * z
  have h1 := lcpWord_dist_left u v
  have h2 := lcpWord_dist_right u v
  have h3 := lcpWord_length_formula u v
  have hxm : x⁻¹ * (x * lcpWord u v) = lcpWord u v := by group
  have hmy : (x * lcpWord u v)⁻¹ * y = (lcpWord u v)⁻¹ * u := by simp only [u]; group
  have hmz : (x * lcpWord u v)⁻¹ * z = (lcpWord u v)⁻¹ * v := by simp only [v]; group
  have hyz : y⁻¹ * z = u⁻¹ * v := by simp only [u, v]; group
  have hym : y⁻¹ * (x * lcpWord u v) = ((lcpWord u v)⁻¹ * u)⁻¹ := by simp only [u]; group
  rw [hxm, hmy, hmz, hyz, hym, length_inv]
  exact ⟨by omega, by omega, by omega⟩

/-- Exact Gromov product `(x | y)_w = (lcpWord (w⁻¹ * x) (w⁻¹ * y)).length`. -/
theorem involutionCayleyGraph_gromovProduct {I : Type u} (w x y : UniversalCoxeterWord I) :
    @Metric.gromovProduct _ (involutionCayleyGraph_connected I).metricSpace.toPseudoMetricSpace
      w x y = ((lcpWord (w⁻¹ * x) (w⁻¹ * y)).length : ℝ) := by
  let _ : MetricSpace (UniversalCoxeterWord I) := (involutionCayleyGraph_connected I).metricSpace
  rw [Metric.gromovProduct_eq]
  simp only [SimpleGraph.Connected.metricSpace_dist_eq, involutionCayleyGraph_dist]
  have h := lcpWord_length_formula (w⁻¹ * x) (w⁻¹ * y)
  have hxy : x⁻¹ * y = (w⁻¹ * x)⁻¹ * (w⁻¹ * y) := by group
  rw [hxy]
  have hR : (2 : ℝ) * ((lcpWord (w⁻¹ * x) (w⁻¹ * y)).length : ℝ) +
      (((w⁻¹ * x)⁻¹ * (w⁻¹ * y)).length : ℝ) =
      ((w⁻¹ * x).length : ℝ) + ((w⁻¹ * y).length : ℝ) := by exact_mod_cast h
  linarith

/-- The involution Cayley tree metric space is Gromov `0`-hyperbolic. -/
theorem involutionCayleyGraph_isGromovHyperbolicWith_zero (I : Type u) :
    @Metric.IsGromovHyperbolicWith 0 _
      (involutionCayleyGraph_connected I).metricSpace.toPseudoMetricSpace := by
  let _ : MetricSpace (UniversalCoxeterWord I) := (involutionCayleyGraph_connected I).metricSpace
  rw [Metric.isGromovHyperbolicWith_iff]
  refine ⟨le_refl 0, fun w x y z ↦ ?_⟩
  simp only [sub_zero, involutionCayleyGraph_gromovProduct]
  let _ := Classical.decEq I
  have h := min_length_lcpList_le (w⁻¹ * x).toList (w⁻¹ * y).toList (w⁻¹ * z).toList
  exact_mod_cast h

/-- Exact four-point `0`-hyperbolicity inequality on `involutionCayleyGraph I`. -/
theorem involutionCayleyGraph_four_point (I : Type u) (x y z w : UniversalCoxeterWord I) :
    (involutionCayleyGraph I).dist x y + (involutionCayleyGraph I).dist z w ≤
      max ((involutionCayleyGraph I).dist x z + (involutionCayleyGraph I).dist y w)
        ((involutionCayleyGraph I).dist x w + (involutionCayleyGraph I).dist y z) := by
  let _ : MetricSpace (UniversalCoxeterWord I) := (involutionCayleyGraph_connected I).metricSpace
  have h4 := (involutionCayleyGraph_isGromovHyperbolicWith_zero I).dist_add_dist_le x y z w
  simp only [SimpleGraph.Connected.metricSpace_dist_eq, mul_zero, add_zero] at h4
  exact_mod_cast h4

private lemma walk_getVert_eq_of_geodesic {I : Type u} {x y z : UniversalCoxeterWord I}
    (h : (involutionCayleyGraph I).dist x y =
      (involutionCayleyGraph I).dist x z + (involutionCayleyGraph I).dist z y) :
    z ∈ (geodesicWalk x y).support := by
  have hp : ((geodesicWalk x z).append (geodesicWalk z y)).IsGeodesic := by
    rw [SimpleGraph.Walk.isGeodesic_iff, SimpleGraph.Walk.length_append, geodesicWalk_length,
      geodesicWalk_length, ← involutionCayleyGraph_dist, ← involutionCayleyGraph_dist, ← h]
  rw [← eq_geodesicWalk_of_isPath hp.isPath, SimpleGraph.Walk.support_append, List.mem_append]
  exact Or.inl (SimpleGraph.Walk.end_mem_support _)

/-- **Main Tree-Geometry Theorem (`T_I`)**: the Cayley graph `involutionCayleyGraph I` is an
`|I|`-regular tree with exact distance `d(x, y) = ℓ(x⁻¹ y)`, unique simple reduced-word geodesics,
exact Gromov `0`-hyperbolic four-point inequality, `0`-thin Rips triangles, and unique tripod
medians `m(x, y, z)`. -/
theorem involutionCayleyTree_uniqueGeodesic_zeroHyp (I : Type u) :
    (involutionCayleyGraph I).IsTree ∧
      (∀ x y : UniversalCoxeterWord I,
        (involutionCayleyGraph I).dist x y = (x⁻¹ * y).length ∧
        (∃! p : (involutionCayleyGraph I).Walk x y, p.IsPath) ∧
        (geodesicWalk x y).IsGeodesic) ∧
      @Metric.IsGromovHyperbolicWith 0 _
        (involutionCayleyGraph_connected I).metricSpace.toPseudoMetricSpace ∧
      (involutionCayleyGraph I).IsRipsHyperbolicWith 0 ∧
      (∀ x y z : UniversalCoxeterWord I,
        ∃! m : UniversalCoxeterWord I,
          (involutionCayleyGraph I).dist x y =
            (involutionCayleyGraph I).dist x m + (involutionCayleyGraph I).dist m y ∧
          (involutionCayleyGraph I).dist y z =
            (involutionCayleyGraph I).dist y m + (involutionCayleyGraph I).dist m z ∧
          (involutionCayleyGraph I).dist x z =
            (involutionCayleyGraph I).dist x m + (involutionCayleyGraph I).dist m z) := by
  refine ⟨involutionCayleyGraph_isTree I,
    fun x y ↦ ⟨involutionCayleyGraph_dist x y,
      (involutionCayleyGraph_isTree I).existsUnique_path x y, geodesicWalk_isGeodesic x y⟩,
    involutionCayleyGraph_isGromovHyperbolicWith_zero I,
    (by
      have h := (involutionCayleyGraph_connected I).isRipsHyperbolicWith_of_isGromovHyperbolicWith
        (involutionCayleyGraph_isGromovHyperbolicWith_zero I)
      simpa using h), fun x y z ↦ ?_⟩
  refine ⟨treeMedian x y z, treeMedian_dist_eq x y z, fun m' ⟨h1, h2, h3⟩ ↦ ?_⟩
  obtain ⟨h1m, h2m, h3m⟩ := treeMedian_dist_eq x y z
  have hdist_eq : (involutionCayleyGraph I).dist x m' =
      (involutionCayleyGraph I).dist x (treeMedian x y z) := by
    have hsym1 : (involutionCayleyGraph I).dist y m' = (involutionCayleyGraph I).dist m' y :=
      SimpleGraph.dist_comm
    have hsym2 : (involutionCayleyGraph I).dist y (treeMedian x y z) =
        (involutionCayleyGraph I).dist (treeMedian x y z) y := SimpleGraph.dist_comm
    omega
  have hm'_mem : m' ∈ (geodesicWalk x y).support := walk_getVert_eq_of_geodesic h1
  have hm_mem : treeMedian x y z ∈ (geodesicWalk x y).support := walk_getVert_eq_of_geodesic h1m
  obtain ⟨k₁, hk₁, rfl⟩ := List.mem_iff_getElem.mp (by simpa using hm'_mem)
  obtain ⟨k₂, hk₂, hm_get⟩ := List.mem_iff_getElem.mp (by simpa using hm_mem)
  have hlen_s : (geodesicWalk x y).support.length = (geodesicWalk x y).length + 1 :=
    SimpleGraph.Walk.length_support _
  have hgv₁ : (geodesicWalk x y).support[k₁]'hk₁ = (geodesicWalk x y).getVert k₁ :=
    (SimpleGraph.Walk.getVert_eq_support_getElem _ (by omega)).symm
  have hgv₂ : (geodesicWalk x y).support[k₂]'hk₂ = (geodesicWalk x y).getVert k₂ :=
    (SimpleGraph.Walk.getVert_eq_support_getElem _ (by omega)).symm
  have hd₁ : (involutionCayleyGraph I).dist x ((geodesicWalk x y).getVert k₁) = k₁ := by
    simpa [SimpleGraph.Walk.getVert_zero] using
      (geodesicWalk_isGeodesic x y).dist_getVert (Nat.zero_le k₁) (by omega)
  have hd₂ : (involutionCayleyGraph I).dist x ((geodesicWalk x y).getVert k₂) = k₂ := by
    simpa [SimpleGraph.Walk.getVert_zero] using
      (geodesicWalk_isGeodesic x y).dist_getVert (Nat.zero_le k₂) (by omega)
  rw [hgv₁] at hdist_eq ⊢; rw [← hm_get, hgv₂] at hdist_eq ⊢
  rw [hd₁, hd₂] at hdist_eq; rw [hdist_eq]

end ZeroHyperbolic

/-! ### 3. Elliptic-vs-Hyperbolic Isometry Trichotomy and Bi-Infinite Invariant Axis -/

section AxisAndTrichotomy

/-- Vertex displacement `dist x (g * x) = (x⁻¹ * g * x).length` of left translation by `g`. -/
noncomputable def vertexDisplacement {I : Type u} (g x : UniversalCoxeterWord I) : ℕ :=
  (x⁻¹ * g * x).length

/-- Definitional unfolding of `vertexDisplacement`. -/
theorem vertexDisplacement_def {I : Type u} (g x : UniversalCoxeterWord I) :
    vertexDisplacement g x = (x⁻¹ * g * x).length := by rfl

/-- Vertex displacement equals graph distance from `x` to `g * x`. -/
theorem vertexDisplacement_eq_dist {I : Type u} (g x : UniversalCoxeterWord I) :
    vertexDisplacement g x = (involutionCayleyGraph I).dist x (g * x) := by
  rw [involutionCayleyGraph_dist, vertexDisplacement, mul_assoc]

/-- Minimal vertex displacement `min_x d(x, g * x)` on the vertex set of `T_I`. -/
noncomputable def vertexTranslationLength {I : Type u} (g : UniversalCoxeterWord I) : ℕ :=
  sInf (Set.range (vertexDisplacement g))

/-- Definitional unfolding of `vertexTranslationLength`. -/
theorem vertexTranslationLength_def {I : Type u} (g : UniversalCoxeterWord I) :
    vertexTranslationLength g = sInf (Set.range (vertexDisplacement g)) := by rfl

/-- Geometric / asymptotic translation length `τ(g)` on the Cayley tree `T_I`: `0` for elliptic
elements (identity and edge-inverting reflections) and `vertexTranslationLength g ≥ 2` for
hyperbolic elements. -/
noncomputable def geometricTranslationLength {I : Type u} (g : UniversalCoxeterWord I) : ℕ := by
  classical
  exact if IsOfFinOrder g then 0 else vertexTranslationLength g

/-- Definitional unfolding of `geometricTranslationLength`. -/
theorem geometricTranslationLength_def {I : Type u} (g : UniversalCoxeterWord I) :
    geometricTranslationLength g =
      let _ := Classical.propDecidable
      if IsOfFinOrder g then 0 else vertexTranslationLength g := by
  classical
  simp [geometricTranslationLength]

/-- Any finite-order element has geometric translation length `0`. -/
theorem geometricTranslationLength_of_isOfFinOrder {I : Type u} {g : UniversalCoxeterWord I}
    (hg : IsOfFinOrder g) : geometricTranslationLength g = 0 := by
  classical
  simp [geometricTranslationLength, hg]

/-- Any infinite-order element has geometric translation length equal to
`vertexTranslationLength g`. -/
theorem geometricTranslationLength_of_not_isOfFinOrder {I : Type u} {g : UniversalCoxeterWord I}
    (hg : ¬ IsOfFinOrder g) : geometricTranslationLength g = vertexTranslationLength g := by
  classical
  simp [geometricTranslationLength, hg]

private lemma isCyclicallyReduced_conj_of_head {I : Type u} {c : UniversalCoxeterWord I}
    (hc : c.IsCyclicallyReduced) (h2 : 2 ≤ c.length) :
    let hne : c.toList ≠ [] := by intro h; simp [length_def, h] at h2
    let a := c.toList.head hne
    (of a * c * of a).IsCyclicallyReduced ∧ (of a * c * of a).length = c.length ∧
      (of a * c * of a).toList = c.toList.tail ++ [a] := by
  dsimp only
  rcases c with ⟨ω, hω⟩
  cases ω with
  | nil => simp [length_def] at h2
  | cons a tl =>
    have htl_ne : tl ≠ [] := by intro h; simp [length_def, h] at h2
    have htl_ch : tl.IsChain (· ≠ ·) := hω.tail
    have ha_ne_last : a ≠ tl.getLast htl_ne := by
      have hhl := head_ne_getLast_of_isCyclicallyReduced hc h2
      simpa [List.getLast_cons htl_ne] using hhl
    have hchain_rot : (tl ++ [a]).IsChain (· ≠ ·) := by
      refine List.isChain_append.mpr ⟨htl_ch, List.isChain_singleton a, fun u hu v hv ↦ ?_⟩
      rw [List.getLast?_eq_some_getLast htl_ne, Option.mem_some_iff] at hu
      simp only [List.head?_cons, Option.mem_some_iff] at hv
      subst hu; subst hv; exact ha_ne_last.symm
    have hmul_list : (of a * ⟨a :: tl, hω⟩ * of a).toList = tl ++ [a] := by
      let _ := Classical.decEq I
      have h1 : of a * (⟨a :: tl, hω⟩ : UniversalCoxeterWord I) = ⟨tl, htl_ch⟩ := by
        apply ext
        rw [toList_mul, toList_of, List.singleton_append, List.coxeterReduce_cons_cons_self,
          List.coxeterReduce_eq_self_of_isChain_ne htl_ch]
      rw [h1, toList_mul, toList_of]; exact List.coxeterReduce_eq_self_of_isChain_ne hchain_rot
    have hcyc' : (of a * ⟨a :: tl, hω⟩ * of a).IsCyclicallyReduced := by
      have hne' : (of a * ⟨a :: tl, hω⟩ * of a).toList ≠ [] := by rw [hmul_list]; simp
      refine isCyclicallyReduced_of_head_ne_getLast hne' ?_
      cases tl with
      | nil => exact absurd rfl htl_ne
      | cons b tl' =>
        have hab : a ≠ b := (List.isChain_cons_cons.mp hω).1
        have hhd : (of a * ⟨a :: b :: tl', hω⟩ * of a).toList.head hne' = b := by
          simp [hmul_list]
        have hlst : (of a * ⟨a :: b :: tl', hω⟩ * of a).toList.getLast hne' = a := by
          simp [hmul_list]
        rw [hhd, hlst]; exact hab.symm
    refine ⟨hcyc', ?_, hmul_list⟩
    change (of a * ⟨a :: tl, hω⟩ * of a).toList.length = (a :: tl).length
    rw [hmul_list]; simp

private lemma isCyclicallyReduced_conj_of_getLast {I : Type u} {c : UniversalCoxeterWord I}
    (hc : c.IsCyclicallyReduced) (h2 : 2 ≤ c.length) :
    let hne : c.toList ≠ [] := by intro h; simp [length_def, h] at h2
    let b := c.toList.getLast hne
    (of b * c * of b).IsCyclicallyReduced ∧ (of b * c * of b).length = c.length ∧
      (of b * c * of b).toList = b :: c.toList.dropLast := by
  have hne : c.toList ≠ [] := by intro h; simp [length_def, h] at h2
  set b := c.toList.getLast hne
  have hdl : c.toList.dropLast ++ [b] = c.toList := List.dropLast_append_getLast hne
  have hdl_ne : c.toList.dropLast ≠ [] := by
    intro h
    have h1 : c.toList = [b] := by rw [← hdl, h, List.nil_append]
    have : c.length = 1 := by rw [length_def, h1]; rfl
    omega
  have hdl_chain : c.toList.dropLast.IsChain (· ≠ ·) :=
    (List.isChain_append.mp (hdl.symm ▸ c.isChain)).1
  have hhead_dl : c.toList.dropLast.head hdl_ne = c.toList.head hne := by
    have : (c.toList.dropLast ++ [b]).head? = some (c.toList.dropLast.head hdl_ne) := by
      rw [List.head?_append, List.head?_eq_some_head hdl_ne]; rfl
    rw [hdl, List.head?_eq_some_head hne] at this
    exact (Option.some.inj this).symm
  have hlast_dl_ne : c.toList.dropLast.getLast hdl_ne ≠ b := by
    have hrel := (List.isChain_append.mp (hdl.symm ▸ c.isChain)).2.2
    exact hrel _ (by rw [List.getLast?_eq_some_getLast hdl_ne]; rfl) _ (by simp)
  have hb_ne_head : b ≠ c.toList.dropLast.head hdl_ne := by
    rw [hhead_dl]; exact (head_ne_getLast_of_isCyclicallyReduced hc h2).symm
  have hchain_rot : (b :: c.toList.dropLast).IsChain (· ≠ ·) := by
    refine List.isChain_cons.mpr ⟨fun u hu ↦ ?_, hdl_chain⟩
    rw [List.head?_eq_some_head hdl_ne, Option.mem_some_iff] at hu
    subst hu; exact hb_ne_head
  have hmul_list : (of b * c * of b).toList = b :: c.toList.dropLast := by
    let _ := Classical.decEq I
    have hcb : (c * of b).toList = c.toList.dropLast :=
      toList_mul_of_of_getLast?_eq (List.getLast?_eq_some_getLast hne)
    rw [mul_assoc, toList_mul, toList_of, hcb, List.singleton_append]
    exact List.coxeterReduce_eq_self_of_isChain_ne hchain_rot
  have hcyc' : (of b * c * of b).IsCyclicallyReduced := by
    have hne' : (of b * c * of b).toList ≠ [] := by rw [hmul_list]; simp
    refine isCyclicallyReduced_of_head_ne_getLast hne' ?_
    simp only [hmul_list, List.head_cons, List.getLast_cons hdl_ne]
    exact hlast_dl_ne.symm
  refine ⟨hcyc', ?_, hmul_list⟩
  rw [length_def, hmul_list, List.length_cons, List.length_dropLast, length_def]
  have : 1 ≤ c.toList.length := by rw [← length_def]; omega
  omega

private lemma length_conj_of_ne_head_ne_last {I : Type u} {c : UniversalCoxeterWord I}
    (hne_c : c.toList ≠ []) {a : I} {tl : List I} (hω : (a :: tl).IsChain (· ≠ ·))
    (ha_head : a ≠ c.toList.head hne_c) (ha_last : a ≠ c.toList.getLast hne_c) :
    let x' : UniversalCoxeterWord I := ⟨a :: tl, hω⟩
    (x'⁻¹ * c * x').length = 2 * x'.length + c.length := by
  dsimp only
  let x' : UniversalCoxeterWord I := ⟨a :: tl, hω⟩
  have hchain_cx : (c.toList ++ x'.toList).IsChain (· ≠ ·) := by
    refine List.isChain_append.mpr ⟨c.isChain, x'.isChain, fun u hu v hv ↦ ?_⟩
    rw [List.getLast?_eq_some_getLast hne_c, Option.mem_some_iff] at hu
    simp only [x', List.head?_cons, Option.mem_some_iff] at hv
    subst hu; subst hv; exact Ne.symm ha_last
  have hchain_all : (x'⁻¹.toList ++ (c.toList ++ x'.toList)).IsChain (· ≠ ·) := by
    refine List.isChain_append.mpr ⟨x'⁻¹.isChain, hchain_cx, fun u hu v hv ↦ ?_⟩
    rw [toList_inv, List.getLast?_reverse] at hu
    simp only [x', List.head?_cons, Option.mem_some_iff] at hu
    have hhd_app : (c.toList ++ x'.toList).head? = some (c.toList.head hne_c) := by
      rw [List.head?_append, List.head?_eq_some_head hne_c]; rfl
    rw [hhd_app, Option.mem_some_iff] at hv
    subst hu; subst hv; exact ha_head
  have hmul : (x'⁻¹ * c * x').toList = x'⁻¹.toList ++ c.toList ++ x'.toList := by
    let _ := Classical.decEq I
    rw [mul_assoc, toList_mul, toList_mul,
      List.coxeterReduce_eq_self_of_isChain_ne hchain_cx,
      List.coxeterReduce_eq_self_of_isChain_ne hchain_all, List.append_assoc]
  change (x'⁻¹ * c * x').toList.length = 2 * x'.toList.length + c.toList.length
  rw [hmul, List.length_append, List.length_append, toList_inv, List.length_reverse]; omega

/-- Every conjugate of a cyclically reduced word has length at least `c.length`. -/
theorem length_le_conj_of_isCyclicallyReduced {I : Type u} {c : UniversalCoxeterWord I}
    (hc : c.IsCyclicallyReduced) (h2 : 2 ≤ c.length) (x : UniversalCoxeterWord I) :
    c.length ≤ (x⁻¹ * c * x).length := by
  suffices H : ∀ n : ℕ, ∀ c x : UniversalCoxeterWord I,
      c.IsCyclicallyReduced → 2 ≤ c.length → x.length = n → c.length ≤ (x⁻¹ * c * x).length from
    H x.length c x hc h2 rfl
  intro n; induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro c x hc h2 hxlen
    rcases x with ⟨ω, hω⟩
    cases ω with
    | nil =>
      exact le_of_eq (by change c.length = ((1 : UniversalCoxeterWord I)⁻¹ * c * 1).length; simp)
    | cons a tl =>
      have hne_c : c.toList ≠ [] := by intro h; simp [length_def, h] at h2
      let y : UniversalCoxeterWord I := ⟨tl, hω.tail⟩
      have hxy : (⟨a :: tl, hω⟩ : UniversalCoxeterWord I) = of a * y :=
        (prod_append_of_isChain_ne (ω₁ := [a]) (ω₂ := tl) hω
          (List.isChain_singleton a) hω.tail).symm
      have hy_lt : y.length < n :=
        Nat.lt_of_succ_le (le_of_eq (show tl.length + 1 = n from hxlen))
      by_cases ha_head : a = c.toList.head hne_c
      · subst ha_head; obtain ⟨hc', hlen', _⟩ := isCyclicallyReduced_conj_of_head hc h2
        have hconj : (of (c.toList.head hne_c) * y)⁻¹ * c * (of (c.toList.head hne_c) * y) =
            y⁻¹ * (of (c.toList.head hne_c) * c * of (c.toList.head hne_c)) * y := by
          rw [mul_inv_rev, inv_of]; group
        rw [hxy, hconj, ← hlen']; exact ih y.length hy_lt _ y hc' (by omega) rfl
      · by_cases ha_last : a = c.toList.getLast hne_c
        · subst ha_last; obtain ⟨hc', hlen', _⟩ := isCyclicallyReduced_conj_of_getLast hc h2
          have hconj : (of (c.toList.getLast hne_c) * y)⁻¹ * c * (of (c.toList.getLast hne_c) * y) =
              y⁻¹ * (of (c.toList.getLast hne_c) * c * of (c.toList.getLast hne_c)) * y := by
            rw [mul_inv_rev, inv_of]; group
          rw [hxy, hconj, ← hlen']; exact ih y.length hy_lt _ y hc' (by omega) rfl
        · have hlen := length_conj_of_ne_head_ne_last hne_c hω ha_head ha_last; omega

/-- Prefix subword of length `r` of a reduced word `c`. -/
def prefixWord {I : Type u} (c : UniversalCoxeterWord I) (r : ℕ) : UniversalCoxeterWord I :=
  ⟨c.toList.take r, isChain_of_prefix (List.take_prefix r c.toList) c.isChain⟩

/-- Underlying list of `prefixWord c r`. -/
@[simp, grind =] theorem toList_prefixWord {I : Type u} (c : UniversalCoxeterWord I)
    (r : ℕ) : (prefixWord c r).toList = c.toList.take r := by rfl

/-- The length-`0` prefix of any reduced word is `1`. -/
@[simp] theorem prefixWord_zero {I : Type u} (c : UniversalCoxeterWord I) :
    prefixWord c 0 = 1 := ext rfl

/-- For `r ≤ c.length`, `prefixWord c r` has exact length `r`. -/
@[simp] theorem prefixWord_length_of_le {I : Type u} {c : UniversalCoxeterWord I} {r : ℕ}
    (hr : r ≤ c.length) : (prefixWord c r).length = r := by
  rw [length_def, prefixWord, List.length_take_of_le hr]

/-- Bi-infinite periodic geodesic axis `k : ℤ ↦ u * c^(k / |c|) * prefix(c, k % |c|)` of a
hyperbolic element `g = u * c * u⁻¹` (`c` cyclically reduced of length `≥ 2`). -/
noncomputable def axisVertex {I : Type u} (u c : UniversalCoxeterWord I) (k : ℤ) :
    UniversalCoxeterWord I :=
  if c.length = 0 then u
  else u * c ^ (k / (c.length : ℤ)) * prefixWord c (k % (c.length : ℤ)).toNat

/-- Definitional unfolding of `axisVertex` when `c.length ≠ 0`. -/
theorem axisVertex_def {I : Type u} (u c : UniversalCoxeterWord I) (k : ℤ)
    (hc : c.length ≠ 0) :
    axisVertex u c k =
      u * c ^ (k / (c.length : ℤ)) * prefixWord c (k % (c.length : ℤ)).toNat := by
  simp [axisVertex, hc]

/-- Shifting the axis index by `c.length` left-multiplies by `u * c * u⁻¹`. -/
theorem axisVertex_add_length {I : Type u} {u c : UniversalCoxeterWord I} (h2 : 2 ≤ c.length)
    (k : ℤ) : axisVertex u c (k + (c.length : ℤ)) = (u * c * u⁻¹) * axisVertex u c k := by
  have hL_ne : c.length ≠ 0 := by omega
  have hL_pos : (0 : ℤ) < (c.length : ℤ) := by omega
  simp only [axisVertex, hL_ne, ↓reduceIte]
  rw [Int.add_ediv_of_dvd_right (dvd_refl _), Int.ediv_self hL_pos.ne', Int.add_emod_right,
    zpow_add_one]
  group

private lemma ediv_emod_add_one_lt {k : ℤ} {n : ℕ} (hn : 0 < n) (h : (k % (n : ℤ)).toNat + 1 < n) :
    (k + 1) / (n : ℤ) = k / (n : ℤ) ∧ ((k + 1) % (n : ℤ)).toNat = (k % (n : ℤ)).toNat + 1 := by
  have hpos : (0 : ℤ) < n := by omega
  have hcoe : ((k % (n : ℤ)).toNat : ℤ) = k % (n : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg k hpos.ne')
  have hk : k + 1 = (k / (n : ℤ)) * (n : ℤ) + (((k % (n : ℤ)).toNat : ℤ) + 1) := by
    linarith [Int.mul_ediv_add_emod k (n : ℤ), hcoe]
  have hm : (k + 1) % (n : ℤ) = ((k % (n : ℤ)).toNat : ℤ) + 1 := by
    conv_lhs => rw [hk]
    rw [Int.mul_add_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
  refine ⟨?_, by omega⟩
  conv_lhs => rw [hk]
  rw [Int.mul_add_ediv_right _ _ hpos.ne',
    Int.ediv_eq_zero_of_lt (a := ((k % (n : ℤ)).toNat : ℤ) + 1) (by omega) (by omega), add_zero]

private lemma ediv_emod_add_one_eq {k : ℤ} {n : ℕ} (hn : 0 < n) (h : (k % (n : ℤ)).toNat + 1 = n) :
    (k + 1) / (n : ℤ) = k / (n : ℤ) + 1 ∧ ((k + 1) % (n : ℤ)).toNat = 0 := by
  have hpos : (0 : ℤ) < n := by omega
  have hcoe : ((k % (n : ℤ)).toNat : ℤ) = k % (n : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg k hpos.ne')
  have hr1 : ((k % (n : ℤ)).toNat : ℤ) + 1 = n := by omega
  have hk1 : k + 1 = (k / (n : ℤ) + 1) * (n : ℤ) := by
    linarith [Int.mul_ediv_add_emod k (n : ℤ), hcoe, hr1]
  exact ⟨by conv_lhs => rw [hk1]; exact Int.mul_ediv_cancel _ hpos.ne',
    by conv_lhs => rw [hk1]; simp [Int.mul_emod_left]⟩

private lemma ediv_emod_sub_one_zero {k : ℤ} {n : ℕ} (hn : 0 < n) (h : (k % (n : ℤ)).toNat = 0) :
    (k - 1) / (n : ℤ) = k / (n : ℤ) - 1 ∧ ((k - 1) % (n : ℤ)).toNat = n - 1 := by
  have hpos : (0 : ℤ) < n := by omega
  have h0 : k % (n : ℤ) = 0 := by rw [← Int.toNat_of_nonneg (Int.emod_nonneg k hpos.ne'), h]; rfl
  have hk1 : k - 1 = (k / (n : ℤ) - 1) * (n : ℤ) + ((n - 1 : ℕ) : ℤ) := by
    linarith [Int.mul_ediv_add_emod k (n : ℤ), h0, show ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 by omega]
  have hm : (k - 1) % (n : ℤ) = ((n - 1 : ℕ) : ℤ) := by
    conv_lhs => rw [hk1]
    rw [Int.mul_add_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
  refine ⟨?_, by omega⟩
  conv_lhs => rw [hk1]
  rw [Int.mul_add_ediv_right _ _ hpos.ne',
    Int.ediv_eq_zero_of_lt (a := ((n - 1 : ℕ) : ℤ)) (by omega) (by omega), add_zero]

private lemma ediv_emod_sub_one_succ {k : ℤ} {n r' : ℕ} (hn : 0 < n)
    (h : (k % (n : ℤ)).toNat = r' + 1) :
    (k - 1) / (n : ℤ) = k / (n : ℤ) ∧ ((k - 1) % (n : ℤ)).toNat = r' := by
  have hpos : (0 : ℤ) < n := by omega
  have hlt := Int.emod_lt_of_pos k hpos
  have hr : k % (n : ℤ) = (r' : ℤ) + 1 := by
    rw [← Int.toNat_of_nonneg (Int.emod_nonneg k hpos.ne'), h]; push_cast; rfl
  have hk1 : k - 1 = (k / (n : ℤ)) * (n : ℤ) + (r' : ℤ) := by
    linarith [Int.mul_ediv_add_emod k (n : ℤ), hr]
  have hm : (k - 1) % (n : ℤ) = (r' : ℤ) := by
    conv_lhs => rw [hk1]
    rw [Int.mul_add_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
  refine ⟨?_, by omega⟩
  conv_lhs => rw [hk1]
  rw [Int.mul_add_ediv_right _ _ hpos.ne',
    Int.ediv_eq_zero_of_lt (a := (r' : ℤ)) (by omega) (by omega), add_zero]

private lemma prefixWord_step {I : Type u} {c : UniversalCoxeterWord I} {r : ℕ}
    (hr : r < c.length) :
    prefixWord c (r + 1) = prefixWord c r * of (c.toList[r]'hr) := by
  let _ := Classical.decEq I
  have htake : c.toList.take (r + 1) = c.toList.take r ++ [c.toList[r]'hr] :=
    List.take_add_one.trans (by simp [List.getElem?_eq_getElem hr])
  apply ext; rw [toList_mul, toList_of]
  have hch : (c.toList.take r ++ [c.toList[r]'hr]).IsChain (· ≠ ·) :=
    htake ▸ (prefixWord c (r + 1)).isChain
  exact htake.trans (List.coxeterReduce_eq_self_of_isChain_ne hch).symm

/-- Consecutive vertices `axisVertex u c k` and `axisVertex u c (k + 1)` are adjacent. -/
theorem axisVertex_adj_succ {I : Type u} {u c : UniversalCoxeterWord I} (h2 : 2 ≤ c.length)
    (k : ℤ) : (involutionCayleyGraph I).Adj (axisVertex u c k) (axisVertex u c (k + 1)) := by
  have hL_ne : c.length ≠ 0 := by omega
  have hL_pos : (0 : ℤ) < (c.length : ℤ) := by omega
  let r := (k % (c.length : ℤ)).toNat
  have hr_lt : r < c.length := by
    have := Int.emod_nonneg k hL_pos.ne'; have := Int.emod_lt_of_pos k hL_pos; omega
  rw [involutionCayleyGraph_adj]
  refine ⟨c.toList[r]'hr_lt, ?_⟩
  simp only [axisVertex, hL_ne, ↓reduceIte]
  by_cases hlast : r + 1 < c.length
  · obtain ⟨hq1, hr1⟩ := ediv_emod_add_one_lt (by omega) hlast
    rw [hq1, hr1, prefixWord_step hr_lt]; group; rfl
  · have hr_eq : r + 1 = c.length := by omega
    obtain ⟨hq1, hr1⟩ := ediv_emod_add_one_eq (by omega) hr_eq
    have hc_eq : prefixWord c r * of (c.toList[r]'hr_lt) = c := by
      rw [← prefixWord_step hr_lt, hr_eq]; exact ext List.take_length
    rw [hq1, hr1, prefixWord_zero, mul_one, mul_assoc (u * c ^ _), hc_eq, zpow_add_one, mul_assoc]

private lemma axisVertex_dist_le {I : Type u} {u c : UniversalCoxeterWord I} (h2 : 2 ≤ c.length)
    (k m : ℤ) : (involutionCayleyGraph I).dist (axisVertex u c k) (axisVertex u c m) ≤
      (k - m).natAbs := by
  suffices H : ∀ d : ℕ, ∀ k : ℤ,
      (involutionCayleyGraph I).dist (axisVertex u c k) (axisVertex u c (k + d)) ≤ d by
    by_cases hkm : k ≤ m
    · rw [show m = k + ((m - k).toNat : ℤ) by omega,
        show (k - (k + ((m - k).toNat : ℤ))).natAbs = (m - k).toNat by omega]
      exact H _ k
    · rw [SimpleGraph.dist_comm, show k = m + ((k - m).toNat : ℤ) by omega,
        show (m + ((k - m).toNat : ℤ) - m).natAbs = (k - m).toNat by omega]
      exact H _ m
  intro d; induction d with
  | zero => intro k; simp
  | succ d ih =>
    intro k
    have htri := (involutionCayleyGraph_connected I).dist_triangle
      (v := axisVertex u c (k + d)) (u := axisVertex u c k) (w := axisVertex u c (k + (d + 1 : ℕ)))
    have hadj : (involutionCayleyGraph I).dist (axisVertex u c (k + d))
        (axisVertex u c (k + (d + 1 : ℕ))) ≤ 1 := by
      rw [show (k + (d + 1 : ℕ) : ℤ) = (k + d) + 1 by push_cast; ring]
      exact SimpleGraph.dist_le (SimpleGraph.Walk.cons (axisVertex_adj_succ h2 _) .nil)
    have := ih k; omega

/-- `axisVertex u c` is an isometric embedding `ℤ → T_I`. -/
theorem axisVertex_dist_eq {I : Type u} {u c : UniversalCoxeterWord I} (hc : c.IsCyclicallyReduced)
    (h2 : 2 ≤ c.length) (k m : ℤ) :
    (involutionCayleyGraph I).dist (axisVertex u c k) (axisVertex u c m) = (k - m).natAbs := by
  refine le_antisymm (axisVertex_dist_le h2 k m) ?_
  suffices H : ∀ a b : ℤ, a ≤ b →
      (b - a).toNat ≤ (involutionCayleyGraph I).dist (axisVertex u c a) (axisVertex u c b) by
    by_cases hkm : k ≤ m
    · simpa [show (k - m).natAbs = (m - k).toNat by omega] using H k m hkm
    · rw [SimpleGraph.dist_comm]
      simpa [show (k - m).natAbs = (k - m).toNat by omega] using H m k (by omega)
  intro a b hab
  let L : ℤ := (c.length : ℤ); have hL_pos : 0 < L := by omega
  let q₁ := a / L; let q₂ := b / L + 1; let A : ℤ := q₁ * L; let B : ℤ := q₂ * L
  have hA_le : A ≤ a := by
    have := Int.mul_ediv_add_emod a L; have := Int.emod_nonneg a hL_pos.ne'; nlinarith
  have hb_le : b ≤ B := by
    have := Int.mul_ediv_add_emod b L; have := Int.emod_lt_of_pos b hL_pos; nlinarith
  have hq_le : q₁ ≤ q₂ := by
    have : q₁ * L ≤ q₂ * L := le_trans hA_le (le_trans hab hb_le); nlinarith
  have hAB_dist : (involutionCayleyGraph I).dist (axisVertex u c A) (axisVertex u c B) =
      (q₂ - q₁).toNat * c.length := by
    have hL_ne : c.length ≠ 0 := by omega
    have hA_val : axisVertex u c A = u * c ^ q₁ := by
      simp [axisVertex, hL_ne, A, L, Int.mul_ediv_cancel _ hL_pos.ne', Int.mul_emod_left]
    have hB_val : axisVertex u c B = u * c ^ q₂ := by
      simp [axisVertex, hL_ne, B, L, Int.mul_ediv_cancel _ hL_pos.ne', Int.mul_emod_left]
    rw [hA_val, hB_val, involutionCayleyGraph_dist]
    have hinv : (u * c ^ q₁)⁻¹ * (u * c ^ q₂) = c ^ ((q₂ - q₁).toNat : ℕ) := by
      rw [mul_inv_rev, mul_assoc, ← mul_assoc u⁻¹, inv_mul_cancel, one_mul, ← zpow_neg,
        ← zpow_add, show -q₁ + q₂ = ((q₂ - q₁).toNat : ℤ) by omega, zpow_natCast]
    rw [hinv, length_pow_of_isCyclicallyReduced hc h2]
  have htri1 := (involutionCayleyGraph_connected I).dist_triangle
    (u := axisVertex u c A) (v := axisVertex u c a) (w := axisVertex u c B)
  have htri2 := (involutionCayleyGraph_connected I).dist_triangle
    (u := axisVertex u c a) (v := axisVertex u c b) (w := axisVertex u c B)
  have hd1 := axisVertex_dist_le (u := u) h2 A a
  have hd2 := axisVertex_dist_le (u := u) h2 b B
  have hsum : (A - a).natAbs + (b - a).toNat + (b - B).natAbs = (q₂ - q₁).toNat * c.length := by
    zify; rw [abs_of_nonpos (by omega), abs_of_nonpos (by omega),
      Int.ofNat_toNat, Int.ofNat_toNat, max_eq_left (by omega), max_eq_left (by omega)]
    dsimp only [A, B, L]; ring
  omega

/-- Every axis vertex attains the minimal displacement `c.length`. -/
theorem axisVertex_disp_eq {I : Type u} {u c : UniversalCoxeterWord I}
    (hc : c.IsCyclicallyReduced) (h2 : 2 ≤ c.length) (k : ℤ) :
    vertexDisplacement (u * c * u⁻¹) (axisVertex u c k) = c.length := by
  rw [vertexDisplacement_eq_dist, ← axisVertex_add_length h2 k, axisVertex_dist_eq hc h2]; omega

private lemma mem_axisVertex_of_disp_eq_aux {I : Type u} :
    ∀ n : ℕ, ∀ c x : UniversalCoxeterWord I, c.IsCyclicallyReduced → 2 ≤ c.length →
      x.length = n → (x⁻¹ * c * x).length = c.length → x ∈ Set.range (axisVertex 1 c) := by
  intro n; induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro c x hc h2 hxlen hdisp
    rcases x with ⟨ω, hω⟩
    cases ω with
    | nil =>
      have hL_ne : c.length ≠ 0 := by omega
      exact ⟨0, by simp [axisVertex, hL_ne]; rfl⟩
    | cons a tl =>
      have hne_c : c.toList ≠ [] := by intro h; simp [length_def, h] at h2
      let y : UniversalCoxeterWord I := ⟨tl, hω.tail⟩
      have hxy : (⟨a :: tl, hω⟩ : UniversalCoxeterWord I) = of a * y :=
        (prod_append_of_isChain_ne (ω₁ := [a]) (ω₂ := tl) hω
          (List.isChain_singleton a) hω.tail).symm
      have hy_lt : y.length < n := Nat.lt_of_succ_le (le_of_eq (show tl.length + 1 = n from hxlen))
      have hL_ne : c.length ≠ 0 := by omega
      have hL_pos : (0 : ℤ) < (c.length : ℤ) := by omega
      by_cases ha_head : a = c.toList.head hne_c
      · subst ha_head
        obtain ⟨hc', hlen', hlist'⟩ := isCyclicallyReduced_conj_of_head hc h2
        set c' := of (c.toList.head hne_c) * c * of (c.toList.head hne_c)
        have hdisp' : (y⁻¹ * c' * y).length = c'.length := by
          have : y⁻¹ * c' * y =
              (of (c.toList.head hne_c) * y)⁻¹ * c * (of (c.toList.head hne_c) * y) := by
            simp only [c', mul_inv_rev, inv_of]; group
          rw [this, ← hxy, hdisp, hlen']
        obtain ⟨k, hk⟩ := ih y.length hy_lt c' y hc' (by omega) rfl hdisp'
        refine ⟨k + 1, ?_⟩; rw [hxy, ← hk]
        simp only [axisVertex, hL_ne, ↓reduceIte, one_mul, hlen']
        let q := k / (c.length : ℤ); let r := (k % (c.length : ℤ)).toNat
        have hr_lt : r < c.length := by
          have := Int.emod_nonneg k hL_pos.ne'; have := Int.emod_lt_of_pos k hL_pos; omega
        have hpow : c' ^ q = of (c.toList.head hne_c) * c ^ q * of (c.toList.head hne_c) := by
          rw [show c' = of (c.toList.head hne_c) * c * (of (c.toList.head hne_c))⁻¹ by simp [c'],
            conj_zpow, inv_of]
        have hpref : of (c.toList.head hne_c) * prefixWord c' r = prefixWord c (r + 1) := by
          let _ := Classical.decEq I
          apply ext; rw [toList_mul, toList_of, List.singleton_append]
          have htk : c'.toList.take r = c.toList.tail.take r := by
            rw [hlist', List.take_append_of_le_length (by simp [length_def] at hr_lt ⊢; omega)]
          have hcons : c.toList.head hne_c :: c.toList.tail.take r = c.toList.take (r + 1) := by
            conv_rhs => rw [← List.cons_head_tail hne_c, List.take_succ_cons]
          change (c.toList.head hne_c :: c'.toList.take r).coxeterReduce = c.toList.take (r + 1)
          rw [htk, hcons]
          exact List.coxeterReduce_eq_self_of_isChain_ne (prefixWord c (r + 1)).isChain
        by_cases hlast : r + 1 < c.length
        · obtain ⟨hq1, hr1⟩ := ediv_emod_add_one_lt (by omega) hlast
          rw [hq1, hr1]; change c ^ q * prefixWord c (r + 1) =
            of (c.toList.head hne_c) * (c' ^ q * prefixWord c' r)
          rw [hpow, ← hpref]; group; simp [mul_assoc]
        · have hr_eq : r + 1 = c.length := by omega
          obtain ⟨hq1, hr1⟩ := ediv_emod_add_one_eq (by omega) hr_eq
          have hpref_full : prefixWord c (r + 1) = c := by rw [hr_eq]; exact ext List.take_length
          rw [hq1, hr1, prefixWord_zero, mul_one]
          change c ^ (q + 1) = of (c.toList.head hne_c) * (c' ^ q * prefixWord c' r)
          rw [hpow, zpow_add_one, ← mul_assoc (of _), ← mul_assoc (of _), ← mul_assoc (of _),
            of_mul_self, one_mul, mul_assoc, hpref, hpref_full]
      · by_cases ha_last : a = c.toList.getLast hne_c
        · subst ha_last
          obtain ⟨hc', hlen', hlist'⟩ := isCyclicallyReduced_conj_of_getLast hc h2
          set c' := of (c.toList.getLast hne_c) * c * of (c.toList.getLast hne_c)
          have hdisp' : (y⁻¹ * c' * y).length = c'.length := by
            have : y⁻¹ * c' * y =
                (of (c.toList.getLast hne_c) * y)⁻¹ * c * (of (c.toList.getLast hne_c) * y) := by
              simp only [c', mul_inv_rev, inv_of]; group
            rw [this, ← hxy, hdisp, hlen']
          obtain ⟨k, hk⟩ := ih y.length hy_lt c' y hc' (by omega) rfl hdisp'
          refine ⟨k - 1, ?_⟩; rw [hxy, ← hk]
          simp only [axisVertex, hL_ne, ↓reduceIte, one_mul, hlen']
          let q := k / (c.length : ℤ); let r := (k % (c.length : ℤ)).toNat
          have hr_lt : r < c.length := by
            have := Int.emod_nonneg k hL_pos.ne'; have := Int.emod_lt_of_pos k hL_pos; omega
          have hpow : c' ^ q =
              of (c.toList.getLast hne_c) * c ^ q * of (c.toList.getLast hne_c) := by
            rw [show c' = of (c.toList.getLast hne_c) * c * (of (c.toList.getLast hne_c))⁻¹ by
              simp [c'], conj_zpow, inv_of]
          cases hr_eq : r with
          | zero =>
            obtain ⟨hq1, hr1⟩ := ediv_emod_sub_one_zero (by omega) hr_eq
            have hdl_eq : prefixWord c (c.length - 1) = c * of (c.toList.getLast hne_c) := by
              apply ext
              rw [toList_mul_of_of_getLast?_eq (List.getLast?_eq_some_getLast hne_c), prefixWord,
                List.dropLast_eq_take, length_def]
            rw [hq1, hr1]; change c ^ (q - 1) * prefixWord c (c.length - 1) =
              of (c.toList.getLast hne_c) * (c' ^ q * prefixWord c' r)
            rw [hr_eq, prefixWord_zero, mul_one, hpow, hdl_eq, ← mul_assoc (c ^ (q - 1)),
              ← zpow_add_one, sub_add_cancel]; group; simp
          | succ r' =>
            obtain ⟨hq1, hr1⟩ := ediv_emod_sub_one_succ (by omega) hr_eq
            have hr'_lt : r' < c.toList.length := by change r' < c.length; omega
            have hpref : of (c.toList.getLast hne_c) * prefixWord c' (r' + 1) =
                prefixWord c r' := by
              let _ := Classical.decEq I
              apply ext; rw [toList_mul, toList_of, List.singleton_append]
              have htk : c'.toList.take (r' + 1) =
                  c.toList.getLast hne_c :: c.toList.dropLast.take r' := by
                rw [hlist', List.take_succ_cons]
              have hdl_tk : c.toList.dropLast.take r' = c.toList.take r' := by
                rw [List.dropLast_eq_take, List.take_take, Nat.min_eq_left (by omega)]
              change (c.toList.getLast hne_c :: c'.toList.take (r' + 1)).coxeterReduce =
                c.toList.take r'
              rw [htk, hdl_tk, List.coxeterReduce_cons_cons_self]
              exact List.coxeterReduce_eq_self_of_isChain_ne (prefixWord c r').isChain
            rw [hq1, hr1]; change c ^ q * prefixWord c r' =
              of (c.toList.getLast hne_c) * (c' ^ q * prefixWord c' r)
            rw [hr_eq, hpow, ← hpref]
            rw [← mul_assoc (of _), ← mul_assoc (of _), ← mul_assoc (of _), of_mul_self, one_mul,
              mul_assoc]
        · exfalso
          have hlen := length_conj_of_ne_head_ne_last hne_c hω ha_head ha_last
          have hx_pos : 0 < (⟨a :: tl, hω⟩ : UniversalCoxeterWord I).length := by simp [length_def]
          omega

/-- **Elliptic-vs-Hyperbolic Trichotomy, Translation Length, and Unique Invariant Axis**:
every `g : UniversalCoxeterWord I` is either:
(1) `g = 1` (fixes all vertices, `vertexTranslationLength = 0`, `geometricTranslationLength = 0`),
(2) an order-`2` reflection `g = u * of i * u⁻¹` (`geometricTranslationLength = 0`,
    `vertexTranslationLength = 1`, fixes no vertex, inverts the unique edge `{u, u * of i}`), or
(3) hyperbolic (`¬ IsOfFinOrder g`, `g = u * c * u⁻¹` with `c` cyclically reduced of length
    `L ≥ 2`, even whenever `g ∈ parityKer I`), with `vertexTranslationLength g = L`,
    `geometricTranslationLength g = L`, min-set `{x | d(x, g x) = L} = range (axisVertex u c)`,
    and unique `g`-invariant bi-infinite geodesic axis. -/
theorem cyclicallyReduced_translationLength_axis {I : Type u} (g : UniversalCoxeterWord I) :
    (g = 1 ∧ vertexTranslationLength g = 0 ∧ geometricTranslationLength g = 0 ∧
      ∀ x : UniversalCoxeterWord I, g * x = x) ∨
    (IsOfFinOrder g ∧ g ≠ 1 ∧ vertexTranslationLength g = 1 ∧ geometricTranslationLength g = 0 ∧
      (∀ x : UniversalCoxeterWord I, g * x ≠ x) ∧
      ∃ (u : UniversalCoxeterWord I) (i : I), g = u * of i * u⁻¹ ∧
        g * u = u * of i ∧ g * (u * of i) = u ∧
        (∀ x : UniversalCoxeterWord I, vertexDisplacement g x = 1 ↔ x = u ∨ x = u * of i)) ∨
    (¬ IsOfFinOrder g ∧
      ∃ (u c : UniversalCoxeterWord I), c.IsCyclicallyReduced ∧ 2 ≤ c.length ∧
        g = u * c * u⁻¹ ∧
        (g ∈ parityKer I → Even c.length) ∧
        vertexTranslationLength g = c.length ∧
        geometricTranslationLength g = c.length ∧
        (∀ k m : ℤ,
          (involutionCayleyGraph I).dist (axisVertex u c k) (axisVertex u c m) = (k - m).natAbs) ∧
        (∀ k : ℤ, axisVertex u c (k + (c.length : ℤ)) = g * axisVertex u c k) ∧
        (∀ x : UniversalCoxeterWord I,
          vertexDisplacement g x = c.length ↔ x ∈ Set.range (axisVertex u c))) := by
  obtain ⟨u, c, hc, hg_eq, hlist⟩ := g.exists_conj_isCyclicallyReduced
  by_cases h1 : g = 1
  · left
    have hv : vertexTranslationLength g = 0 := by
      rw [vertexTranslationLength, Nat.sInf_eq_zero]
      exact Or.inl ⟨1, by simp [h1, vertexDisplacement]⟩
    exact ⟨h1, hv, by classical simp [geometricTranslationLength, h1, IsOfFinOrder.one],
      fun _ ↦ by simp [h1]⟩
  · by_cases hfin : IsOfFinOrder g
    · right; left
      have hlt2 : ¬ 2 ≤ c.length := fun h2 ↦
        not_isOfFinOrder_of_isCyclicallyReduced_two_le hc h2
          ((isConj_iff.mpr ⟨u⁻¹, by rw [hg_eq]; group⟩).isOfFinOrder hfin)
      rcases hc_l : c.toList with _ | ⟨i, tl⟩
      · exact absurd (by simp [hg_eq, (ext hc_l : c = 1)]) h1
      · have htl : tl = [] := by
          have hclen : c.toList.length < 2 := by rw [← length_def]; omega
          rw [hc_l, List.length_cons] at hclen; exact List.length_eq_zero_iff.mp (by omega)
        subst htl; have hci : c = of i := ext hc_l; have hgu : g = u * of i * u⁻¹ := hci ▸ hg_eq
        have hdisp_ge : ∀ x, 1 ≤ vertexDisplacement g x := fun x ↦ by
          by_contra h0; push Not at h0
          have hx1 : x⁻¹ * g * x = 1 := length_eq_zero_iff.mp (Nat.lt_one_iff.mp h0)
          exact h1 (by calc g = x * (x⁻¹ * g * x) * x⁻¹ := by group
            _ = 1 := by rw [hx1]; group)
        have hdisp_u : vertexDisplacement g u = 1 := by
          rw [vertexDisplacement, hgu]; simp [show u⁻¹ * (u * of i * u⁻¹) * u = of i by group]
        have hv : vertexTranslationLength g = 1 :=
          le_antisymm (Nat.sInf_le ⟨u, hdisp_u⟩)
            (le_csInf ⟨1, u, hdisp_u⟩ fun d ⟨x, hx⟩ ↦ hx ▸ hdisp_ge x)
        refine ⟨hfin, h1, hv, by classical simp [geometricTranslationLength, hfin],
          fun x hx ↦ h1 (by simpa using hx), u, i, hgu, by rw [hgu]; group,
          by rw [hgu]; simp [mul_assoc], fun x ↦ ⟨fun hx1 ↦ ?_, ?_⟩⟩
        · have hx_ne : x⁻¹ * g * x ≠ 1 := fun h0 ↦ h1 (by
            calc g = x * (x⁻¹ * g * x) * x⁻¹ := by group
              _ = 1 := by rw [h0]; group)
          rcases hxl : (x⁻¹ * g * x).toList with _ | ⟨j, tl'⟩
          · exact absurd (ext hxl) hx_ne
          · have htl' : tl' = [] := by
              simpa [hxl] using (show (x⁻¹ * g * x).toList.length = 1 from hx1)
            subst htl'; have hconj_j : x⁻¹ * g * x = of j := ext hxl
            have hji : j = i := by
              by_contra hne
              have hpar := congrArg (subsetParityHom ({i} : Set I))
                (show (u⁻¹ * x) * of j * (u⁻¹ * x)⁻¹ = of i by rw [← hconj_j, hgu]; group)
              simp only [map_mul, map_inv] at hpar
              rw [mul_right_comm, mul_inv_cancel, one_mul] at hpar
              classical simp [hne] at hpar; exact absurd hpar.symm (by decide)
            subst j
            have hcent : u⁻¹ * x ∈ Subgroup.centralizer {of i} :=
              Subgroup.mem_centralizer_iff.mpr fun _ h ↦ by
                rcases Set.mem_singleton_iff.mp h with rfl
                calc of i * (u⁻¹ * x) = (u⁻¹ * x) * (x⁻¹ * g * x) := by rw [hgu]; group
                  _ = (u⁻¹ * x) * of i := by rw [hconj_j]
            obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (centralizer_of_eq_zpowers i ▸ hcent)
            rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
            · left; have hpow : (of i) ^ (m + m) = 1 := by
                rw [← two_mul, zpow_mul, zpow_two, of_mul_self, one_zpow]
              rw [hpow] at hk; calc x = u * (u⁻¹ * x) := by group
                _ = u := by rw [← hk, mul_one]
            · right; have hpow : (of i) ^ (2 * m + 1) = of i := by
                rw [zpow_add, zpow_mul, zpow_two, of_mul_self, one_zpow, one_mul, zpow_one]
              rw [hpow] at hk; calc x = u * (u⁻¹ * x) := by group
                _ = u * of i := by rw [← hk]
        · rintro (rfl | rfl)
          · exact hdisp_u
          · rw [vertexDisplacement, hgu, show (u * of i)⁻¹ * (u * of i * u⁻¹) * (u * of i) = of i
              by rw [mul_inv_rev, inv_of]; group; rw [of_mul_self, one_mul], length_of]
    · right; right
      have h2 : 2 ≤ c.length := by
        by_contra hlt; push Not at hlt; apply hfin
        rcases hc_l : c.toList with _ | ⟨i, tl⟩
        · rw [hg_eq, (ext hc_l : c = 1)]; simp [IsOfFinOrder.one]
        · have htl : tl = [] := by
            have hclen : c.toList.length < 2 := by rw [← length_def]; omega
            rw [hc_l, List.length_cons] at hclen; exact List.length_eq_zero_iff.mp (by omega)
          subst htl
          rw [isOfFinOrder_iff_sq_eq_one, hg_eq, (ext hc_l : c = of i), conj_pow, of_sq, mul_one,
            mul_inv_cancel]
      have hge : ∀ x, c.length ≤ vertexDisplacement g x := fun x ↦ by
        rw [vertexDisplacement, hg_eq,
          show x⁻¹ * (u * c * u⁻¹) * x = (u⁻¹ * x)⁻¹ * c * (u⁻¹ * x) by group]
        exact length_le_conj_of_isCyclicallyReduced hc h2 (u⁻¹ * x)
      have hdu : vertexDisplacement g u = c.length := by
        rw [vertexDisplacement, hg_eq, show u⁻¹ * (u * c * u⁻¹) * u = c by group]
      have hv : vertexTranslationLength g = c.length :=
        le_antisymm (Nat.sInf_le ⟨u, hdu⟩)
          (le_csInf ⟨c.length, u, hdu⟩ fun d ⟨x, hx⟩ ↦ hx ▸ hge x)
      have hpar_c : g ∈ parityKer I → Even c.length := fun hgp ↦ by
        obtain ⟨k, hk⟩ := mem_parityKer_iff_even_length.mp hgp
        have hlen_g : g.length = 2 * u.length + c.length := by
          rw [length_def, hlist]; simp [length_def]; omega
        exact ⟨k - u.length, by omega⟩
      refine ⟨hfin, u, c, hc, h2, hg_eq, hpar_c, hv,
        by classical simp [geometricTranslationLength, hfin, hv], axisVertex_dist_eq hc h2,
        fun k ↦ hg_eq ▸ axisVertex_add_length h2 k, fun x ↦ ⟨fun hx ↦ ?_, ?_⟩⟩
      · have hdisp_ux : ((u⁻¹ * x)⁻¹ * c * (u⁻¹ * x)).length = c.length := by
          rw [show (u⁻¹ * x)⁻¹ * c * (u⁻¹ * x) = x⁻¹ * g * x by rw [hg_eq]; group]; exact hx
        obtain ⟨k, hk⟩ :=
          mem_axisVertex_of_disp_eq_aux (u⁻¹ * x).length c (u⁻¹ * x) hc h2 rfl hdisp_ux
        refine ⟨k, ?_⟩
        rw [show axisVertex u c k = u * axisVertex 1 c k by
          simp [axisVertex, show c.length ≠ 0 by omega, mul_assoc], hk]; group
      · rintro ⟨k, rfl⟩; rw [hg_eq]; exact axisVertex_disp_eq hc h2 k

end AxisAndTrichotomy

end GroupTheory.InvolutionCoxeterTree
