/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.ModelTheory.Fraisse.NesetrilRodl
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FinCases

/-!
# Colored Linearly Ordered Graphs and Unrestricted Structural Ramsey

This module defines the relational first-order language and structures for `c`-colored linearly
ordered graphs (`PaperLib.SimpleGraph.coloredOrderedGraphLang`,
`PaperLib.SimpleGraph.IsColoredOrderedGraph`), irreducible (complete) patterns, forbidden ordered
colored cliques (`PaperLib.SimpleGraph.IsColoredCliqueFree`), the edge-adjoined graph extension
(`PaperLib.SimpleGraph.adjoinEdgeGraph`), and the unrestricted Nešetřil–Rödl structural Ramsey
theorem for `c`-colored linearly ordered graphs
(`PaperLib.SimpleGraph.exists_coloredOrderedGraph_ramsey`) under standard Lean axioms.
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph _root_.FirstOrder _root_.FirstOrder.Language
  _root_.FirstOrder.Language.Structure PaperLib.FirstOrder.Language

/-! ### 1. Language and Structures for Colored Linearly Ordered Graphs -/

section LanguageDefs

/-- Binary relation symbols for colored linearly ordered graphs: strict order and adjacency. -/
inductive ColoredOrderedGraphBinaryRel : Type
  | lt
  | adj
  deriving DecidableEq

/-- Relational language for `c`-colored linearly ordered graphs (`Fin c` colors, `lt`, `adj`). -/
@[expose] def coloredOrderedGraphLang (c : ℕ) : FirstOrder.Language.{0, 0} where
  Functions _ := Empty
  Relations
    | 1 => Fin c
    | 2 => ColoredOrderedGraphBinaryRel
    | _ => Empty

/-- `coloredOrderedGraphLang c` is purely relational. -/
instance instIsRelationalColoredOrderedGraphLang (c : ℕ) :
    (coloredOrderedGraphLang c).IsRelational := fun _ ↦ inferInstanceAs (IsEmpty Empty)

/-- Strict linear order symbol in `coloredOrderedGraphLang c`. -/
@[expose] def coloredOrderedGraphLt (c : ℕ) : (coloredOrderedGraphLang c).Relations 2 :=
  ColoredOrderedGraphBinaryRel.lt

/-- Graph adjacency symbol in `coloredOrderedGraphLang c`. -/
@[expose] def coloredOrderedGraphAdj (c : ℕ) : (coloredOrderedGraphLang c).Relations 2 :=
  ColoredOrderedGraphBinaryRel.adj

/-- Vertex color `k : Fin c` symbol in `coloredOrderedGraphLang c`. -/
@[expose] def coloredOrderedGraphCol (c : ℕ) (k : Fin c) :
    (coloredOrderedGraphLang c).Relations 1 := k

/-- Validity predicate for a `c`-colored linearly ordered graph structure. -/
class IsColoredOrderedGraph (c : ℕ) (M : Type*)
    [(coloredOrderedGraphLang c).Structure M] : Prop where
  /-- The binary relation `lt` is a strict linear order. -/
  isLinearlyOrderedRel : IsLinearlyOrderedRel (coloredOrderedGraphLt c) M
  /-- The binary relation `adj` is irreflexive. -/
  adj_irrefl : ∀ x : M, ¬ RelMap (coloredOrderedGraphAdj c) ![x, x]
  /-- The binary relation `adj` is symmetric. -/
  adj_symm : ∀ x y : M, RelMap (coloredOrderedGraphAdj c) ![x, y] →
    RelMap (coloredOrderedGraphAdj c) ![y, x]
  /-- Every vertex satisfies a unique unary color relation. -/
  unique_color : ∀ x : M, ∃! k : Fin c, RelMap (coloredOrderedGraphCol c k) ![x]

/-- Unfolding characterization of `PaperLib.SimpleGraph.IsColoredOrderedGraph`. -/
@[grind =]
lemma isColoredOrderedGraph_iff {c : ℕ} {M : Type*}
    [(coloredOrderedGraphLang c).Structure M] :
    IsColoredOrderedGraph c M ↔
      IsLinearlyOrderedRel (coloredOrderedGraphLt c) M ∧
        (∀ x : M, ¬ RelMap (coloredOrderedGraphAdj c) ![x, x]) ∧
        (∀ x y : M, RelMap (coloredOrderedGraphAdj c) ![x, y] →
          RelMap (coloredOrderedGraphAdj c) ![y, x]) ∧
        (∀ x : M, ∃! k : Fin c, RelMap (coloredOrderedGraphCol c k) ![x]) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4⟩, fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

/-- Underlying `SimpleGraph` of a valid `c`-colored ordered graph. -/
def IsColoredOrderedGraph.toSimpleGraph {c : ℕ} {M : Type*}
    [(coloredOrderedGraphLang c).Structure M] (hM : IsColoredOrderedGraph c M) :
    _root_.SimpleGraph M where
  Adj x y := RelMap (coloredOrderedGraphAdj c) ![x, y]
  symm := ⟨fun _ _ h ↦ hM.adj_symm _ _ h⟩
  loopless := ⟨fun x h ↦ hM.adj_irrefl x h⟩

/-- Adjacency in `IsColoredOrderedGraph.toSimpleGraph`. -/
@[simp]
lemma IsColoredOrderedGraph.toSimpleGraph_adj {c : ℕ} {M : Type*}
    [(coloredOrderedGraphLang c).Structure M] (hM : IsColoredOrderedGraph c M) (x y : M) :
    hM.toSimpleGraph.Adj x y ↔ RelMap (coloredOrderedGraphAdj c) ![x, y] := Iff.rfl

/-- Unique vertex color of `x : M` in a valid `c`-colored ordered graph. -/
noncomputable def IsColoredOrderedGraph.vertexColor {c : ℕ} {M : Type*}
    [(coloredOrderedGraphLang c).Structure M] (hM : IsColoredOrderedGraph c M) (x : M) :
    Fin c := (hM.unique_color x).exists.choose

/-- Every vertex satisfies the unary relation of its `vertexColor`. -/
lemma IsColoredOrderedGraph.relMap_col_vertexColor {c : ℕ} {M : Type*}
    [(coloredOrderedGraphLang c).Structure M] (hM : IsColoredOrderedGraph c M) (x : M) :
    RelMap (coloredOrderedGraphCol c (hM.vertexColor x)) ![x] :=
  (hM.unique_color x).exists.choose_spec

/-- A vertex `x` satisfies color relation `k` iff `k = hM.vertexColor x`. -/
@[simp]
lemma IsColoredOrderedGraph.relMap_col_iff {c : ℕ} {M : Type*}
    [(coloredOrderedGraphLang c).Structure M] (hM : IsColoredOrderedGraph c M) (x : M)
    (k : Fin c) : RelMap (coloredOrderedGraphCol c k) ![x] ↔ k = hM.vertexColor x :=
  ⟨fun hk ↦ (hM.unique_color x).unique hk (hM.relMap_col_vertexColor x),
    fun hk ↦ hk ▸ hM.relMap_col_vertexColor x⟩

/-- Canonical `coloredOrderedGraphLang c`-structure from a linear order, graph, and coloring. -/
@[instance_reducible]
def mkColoredOrderedGraphStruct {c : ℕ} {M : Type*} [LinearOrder M]
    (G : _root_.SimpleGraph M) (col : M → Fin c) : (coloredOrderedGraphLang c).Structure M where
  funMap := fun {_} ↦ isEmptyElim
  RelMap {n} R x :=
    match n, R, x with
    | 0, r, _ => Empty.elim r
    | 1, k, x => col (x 0) = k
    | 2, .lt, x => x 0 < x 1
    | 2, .adj, x => G.Adj (x 0) (x 1)
    | _ + 3, r, _ => Empty.elim r

/-- Interpretation of `coloredOrderedGraphLt` in `mkColoredOrderedGraphStruct`. -/
@[simp]
lemma mkColoredOrderedGraphStruct_relMap_lt {c : ℕ} {M : Type*} [LinearOrder M]
    (G : _root_.SimpleGraph M) (col : M → Fin c) (x y : M) :
    (mkColoredOrderedGraphStruct G col).RelMap (coloredOrderedGraphLt c) ![x, y] ↔ x < y :=
  Iff.rfl

/-- Interpretation of `coloredOrderedGraphAdj` in `mkColoredOrderedGraphStruct`. -/
@[simp]
lemma mkColoredOrderedGraphStruct_relMap_adj {c : ℕ} {M : Type*} [LinearOrder M]
    (G : _root_.SimpleGraph M) (col : M → Fin c) (x y : M) :
    (mkColoredOrderedGraphStruct G col).RelMap (coloredOrderedGraphAdj c) ![x, y] ↔ G.Adj x y :=
  Iff.rfl

/-- Interpretation of `coloredOrderedGraphCol` in `mkColoredOrderedGraphStruct`. -/
@[simp]
lemma mkColoredOrderedGraphStruct_relMap_col {c : ℕ} {M : Type*} [LinearOrder M]
    (G : _root_.SimpleGraph M) (col : M → Fin c) (k : Fin c) (x : M) :
    (mkColoredOrderedGraphStruct G col).RelMap (coloredOrderedGraphCol c k) ![x] ↔ col x = k :=
  Iff.rfl

/-- `mkColoredOrderedGraphStruct G col` satisfies `IsColoredOrderedGraph`. -/
lemma isColoredOrderedGraph_mk {c : ℕ} {M : Type*} [LinearOrder M]
    (G : _root_.SimpleGraph M) (col : M → Fin c) :
    @IsColoredOrderedGraph c M (mkColoredOrderedGraphStruct G col) := by
  let _ := mkColoredOrderedGraphStruct G col
  rw [isColoredOrderedGraph_iff]
  refine ⟨?_, fun x ↦ G.loopless.irrefl x, fun _ _ h ↦ h.symm,
    fun x ↦ ⟨col x, rfl, fun _ hk ↦ hk.symm⟩⟩
  rw [isLinearlyOrderedRel_iff]
  exact ⟨fun x h ↦ lt_irrefl x h, fun _ _ _ h1 h2 ↦ lt_trans h1 h2,
    fun _ _ hne ↦ lt_or_gt_of_ne hne⟩

/-- The underlying `SimpleGraph` of `mkColoredOrderedGraphStruct G col` is `G`. -/
@[simp]
lemma toSimpleGraph_mk {c : ℕ} {M : Type*} [LinearOrder M]
    (G : _root_.SimpleGraph M) (col : M → Fin c) :
    @IsColoredOrderedGraph.toSimpleGraph c M (mkColoredOrderedGraphStruct G col)
      (isColoredOrderedGraph_mk G col) = G := by ext x y; rfl

/-- The vertex coloring of `mkColoredOrderedGraphStruct G col` is `col`. -/
@[simp]
lemma vertexColor_mk {c : ℕ} {M : Type*} [LinearOrder M]
    (G : _root_.SimpleGraph M) (col : M → Fin c) (x : M) :
    @IsColoredOrderedGraph.vertexColor c M (mkColoredOrderedGraphStruct G col)
      (isColoredOrderedGraph_mk G col) x = col x :=
  (@IsColoredOrderedGraph.relMap_col_vertexColor c M (mkColoredOrderedGraphStruct G col)
    (isColoredOrderedGraph_mk G col) x).symm

end LanguageDefs

/-! ### 2. Irreducible Graphs and Forbidden Colored Cliques -/

section ForbiddenColoredCliques

/-- A valid `c`-colored linearly ordered graph is irreducible when all distinct vertices are
adjacent (equivalently, its underlying graph is complete). -/
@[expose] def IsColoredOrderedGraph.IsIrreducible {c : ℕ} {M : Type*}
    [(coloredOrderedGraphLang c).Structure M] (hM : IsColoredOrderedGraph c M) : Prop :=
  ∀ x y : M, x ≠ y → hM.toSimpleGraph.Adj x y

/-- Characterization of `PaperLib.SimpleGraph.IsColoredOrderedGraph.IsIrreducible`. -/
@[grind =]
lemma IsColoredOrderedGraph.isIrreducible_iff {c : ℕ} {M : Type*}
    [(coloredOrderedGraphLang c).Structure M] (hM : IsColoredOrderedGraph c M) :
    hM.IsIrreducible ↔ ∀ x y : M, x ≠ y → hM.toSimpleGraph.Adj x y :=
  Iff.rfl

/-- A valid `c`-colored ordered graph is irreducible iff `hM.toSimpleGraph = ⊤`. -/
lemma IsColoredOrderedGraph.isIrreducible_iff_toSimpleGraph_eq_top {c : ℕ} {M : Type*}
    [(coloredOrderedGraphLang c).Structure M] (hM : IsColoredOrderedGraph c M) :
    hM.IsIrreducible ↔ hM.toSimpleGraph = ⊤ := by
  refine ⟨fun h ↦ ?_, fun h x y hxy ↦ h ▸ hxy⟩
  ext x y; refine ⟨fun hxy ↦ hM.toSimpleGraph.ne_of_adj hxy, fun hxy ↦ h x y hxy⟩

/-- `IsColoredCliqueFree Forb hM` states that `M` contains no strictly `lt`-increasing, pairwise
adjacent tuple `f : Fin k → M` whose ordered vertex color profile belongs to `Forb k`. -/
@[expose] def IsColoredCliqueFree {c : ℕ} (Forb : (k : ℕ) → (Fin k → Fin c) → Prop)
    {M : Type*} [(coloredOrderedGraphLang c).Structure M]
    (hM : IsColoredOrderedGraph c M) : Prop :=
  ∀ (k : ℕ) (f : Fin k → M),
    (∀ i j : Fin k, i < j → RelMap (coloredOrderedGraphLt c) ![f i, f j]) →
    (∀ i j : Fin k, i ≠ j → hM.toSimpleGraph.Adj (f i) (f j)) →
    ¬ Forb k (fun i ↦ hM.vertexColor (f i))

/-- Characterization of `PaperLib.SimpleGraph.IsColoredCliqueFree`. -/
@[grind =]
lemma isColoredCliqueFree_iff {c : ℕ} (Forb : (k : ℕ) → (Fin k → Fin c) → Prop)
    {M : Type*} [(coloredOrderedGraphLang c).Structure M] (hM : IsColoredOrderedGraph c M) :
    IsColoredCliqueFree Forb hM ↔
      ∀ (k : ℕ) (f : Fin k → M),
        (∀ i j : Fin k, i < j → RelMap (coloredOrderedGraphLt c) ![f i, f j]) →
        (∀ i j : Fin k, i ≠ j → hM.toSimpleGraph.Adj (f i) (f j)) →
        ¬ Forb k (fun i ↦ hM.vertexColor (f i)) :=
  Iff.rfl

/-- Forbidding all color profiles of length `n` is equivalent to `hM.toSimpleGraph.CliqueFree n`. -/
theorem isColoredCliqueFree_const_iff {c n : ℕ} {M : Type*}
    [(coloredOrderedGraphLang c).Structure M] (hM : IsColoredOrderedGraph c M) :
    IsColoredCliqueFree (fun k _ ↦ k = n) hM ↔ hM.toSimpleGraph.CliqueFree n := by
  classical
  refine ⟨fun hcf s hs ↦ ?_, fun hcf k f hlt hadj hk ↦ ?_⟩
  · let _ : LinearOrder M :=
      @linearOrderOfSTO M (fun x y ↦ RelMap (coloredOrderedGraphLt c) ![x, y])
        hM.isLinearlyOrderedRel (Classical.decRel _)
    let e := s.orderIsoOfFin hs.card_eq
    refine hcf n (fun i ↦ (e i).1) (fun i j hij ↦ e.strictMono hij) (fun i j hij ↦ ?_) rfl
    exact hs.1 (e i).2 (e j).2 (fun h ↦ hij (e.injective (Subtype.ext h)))
  · subst hk
    have hfinj : Function.Injective f := fun i j hij ↦ by
      rcases lt_trichotomy i j with h | rfl | h
      · exact (hM.isLinearlyOrderedRel.irrefl (f j) (hij ▸ hlt i j h)).elim
      · rfl
      · exact (hM.isLinearlyOrderedRel.irrefl (f i) (hij ▸ hlt j i h)).elim
    refine hcf (Finset.univ.image f) ⟨?_, by rw [Finset.card_image_of_injective _ hfinj,
      Finset.card_fin]⟩
    intro x hx y hy hxy
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
    exact hadj i j (fun h ↦ hxy (congrArg f h))

/-- An irreducible finite `c`-colored ordered graph whose ordered color profile lies in `Forb`
cannot embed into an `IsColoredCliqueFree Forb` structure. -/
theorem no_embedding_of_isColoredCliqueFree {c : ℕ}
    {Forb : (k : ℕ) → (Fin k → Fin c) → Prop}
    {F M : Type*}
    [(coloredOrderedGraphLang c).Structure F] [(coloredOrderedGraphLang c).Structure M]
    (hF : IsColoredOrderedGraph c F) (hM : IsColoredOrderedGraph c M)
    (hF_irr : hF.IsIrreducible) (hM_cf : IsColoredCliqueFree Forb hM)
    {k : ℕ} (f : Fin k → F)
    (hlt : ∀ i j : Fin k, i < j → RelMap (coloredOrderedGraphLt c) ![f i, f j])
    (hforb : Forb k (fun i ↦ hF.vertexColor (f i))) :
    IsEmpty (F ↪[coloredOrderedGraphLang c] M) := by
  refine ⟨fun g ↦ ?_⟩
  have hcol : (fun i ↦ hM.vertexColor (g (f i))) = fun i ↦ hF.vertexColor (f i) :=
    funext fun i ↦ by
      have h1 : g ∘ ![f i] = ![g (f i)] := funext fun j ↦ by fin_cases j; rfl
      have h2 : RelMap (coloredOrderedGraphCol c (hF.vertexColor (f i))) ![g (f i)] := by
        rw [← h1]
        exact (g.map_rel (coloredOrderedGraphCol c (hF.vertexColor (f i))) ![f i]).mpr
          (hF.relMap_col_vertexColor (f i))
      exact ((hM.relMap_col_iff (g (f i)) _).mp h2).symm
  refine hM_cf k (g ∘ f) (fun i j hij ↦ ?_) (fun i j hij ↦ ?_) (hcol ▸ hforb)
  · have h1 : g ∘ ![f i, f j] = ![g (f i), g (f j)] := funext fun a ↦ by fin_cases a <;> rfl
    rw [Function.comp_apply, Function.comp_apply, ← h1]
    exact (g.map_rel (coloredOrderedGraphLt c) ![f i, f j]).mpr (hlt i j hij)
  · have h1 : g ∘ ![f i, f j] = ![g (f i), g (f j)] := funext fun a ↦ by fin_cases a <;> rfl
    rw [IsColoredOrderedGraph.toSimpleGraph_adj, Function.comp_apply, Function.comp_apply, ← h1]
    refine (g.map_rel (coloredOrderedGraphAdj c) ![f i, f j]).mpr ?_
    refine hF_irr (f i) (f j) fun heq ↦ ?_
    rcases lt_trichotomy i j with h | rfl | h
    · exact hF.isLinearlyOrderedRel.irrefl (f j) (heq ▸ hlt i j h)
    · exact hij rfl
    · exact hF.isLinearlyOrderedRel.irrefl (f i) (heq ▸ hlt j i h)

end ForbiddenColoredCliques

/-! ### 3. Edge-Adjoined Graph Extension -/

section AdjoinEdge

/-- Graph on `Bool ⊕ M` obtained from `(G, col)` by adjoining edge `{a, b}` where `a`
(`Sum.inl false`) joins colors `{1, 3}` and `b` (`Sum.inl true`) joins colors `{2, 3}`. -/
def adjoinEdgeGraph {M : Type*} (G : _root_.SimpleGraph M) (col : M → Fin 4) :
    _root_.SimpleGraph (Bool ⊕ M) where
  Adj u v :=
    match u, v with
    | Sum.inl a, Sum.inl b => a ≠ b
    | Sum.inl false, Sum.inr x | Sum.inr x, Sum.inl false => col x = 1 ∨ col x = 3
    | Sum.inl true, Sum.inr x | Sum.inr x, Sum.inl true => col x = 2 ∨ col x = 3
    | Sum.inr x, Sum.inr y => G.Adj x y
  symm := ⟨fun u v h ↦ by
    cases u with
    | inl a => cases v with | inl _ => exact h.symm | inr _ => cases a <;> exact h
    | inr _ => cases v with | inl b => cases b <;> exact h | inr _ => exact h.symm⟩
  loopless := ⟨fun u h ↦ by
    cases u with | inl _ => exact h rfl | inr x => exact G.loopless.irrefl x h⟩

/-- Adjacency between the two adjoined vertices in `adjoinEdgeGraph`. -/
@[simp] lemma adjoinEdgeGraph_adj_inl_inl {M : Type*} (G : _root_.SimpleGraph M)
    (col : M → Fin 4) (a b : Bool) :
    (adjoinEdgeGraph G col).Adj (Sum.inl a) (Sum.inl b) ↔ a ≠ b := Iff.rfl

/-- Adjacency between `Sum.inl false` and `Sum.inr x` in `adjoinEdgeGraph`. -/
@[simp] lemma adjoinEdgeGraph_adj_inl_false_inr {M : Type*} (G : _root_.SimpleGraph M)
    (col : M → Fin 4) (x : M) :
    (adjoinEdgeGraph G col).Adj (Sum.inl false) (Sum.inr x) ↔ col x = 1 ∨ col x = 3 := Iff.rfl

/-- Adjacency between `Sum.inl true` and `Sum.inr x` in `adjoinEdgeGraph`. -/
@[simp] lemma adjoinEdgeGraph_adj_inl_true_inr {M : Type*} (G : _root_.SimpleGraph M)
    (col : M → Fin 4) (x : M) :
    (adjoinEdgeGraph G col).Adj (Sum.inl true) (Sum.inr x) ↔ col x = 2 ∨ col x = 3 := Iff.rfl

/-- Adjacency between `Sum.inr x` and `Sum.inl false` in `adjoinEdgeGraph`. -/
@[simp] lemma adjoinEdgeGraph_adj_inr_inl_false {M : Type*} (G : _root_.SimpleGraph M)
    (col : M → Fin 4) (x : M) :
    (adjoinEdgeGraph G col).Adj (Sum.inr x) (Sum.inl false) ↔ col x = 1 ∨ col x = 3 := Iff.rfl

/-- Adjacency between `Sum.inr x` and `Sum.inl true` in `adjoinEdgeGraph`. -/
@[simp] lemma adjoinEdgeGraph_adj_inr_inl_true {M : Type*} (G : _root_.SimpleGraph M)
    (col : M → Fin 4) (x : M) :
    (adjoinEdgeGraph G col).Adj (Sum.inr x) (Sum.inl true) ↔ col x = 2 ∨ col x = 3 := Iff.rfl

/-- Adjacency between two vertices of `M` in `adjoinEdgeGraph`. -/
@[simp] lemma adjoinEdgeGraph_adj_inr_inr {M : Type*} (G : _root_.SimpleGraph M)
    (col : M → Fin 4) (x y : M) :
    (adjoinEdgeGraph G col).Adj (Sum.inr x) (Sum.inr y) ↔ G.Adj x y := Iff.rfl

/-- Forbidden `4`-colored ordered clique profiles equivalent to `K_n`-freeness of
`adjoinEdgeGraph` for `n ≥ 3`. -/
@[expose] def adjoinEdgeForb (n : ℕ) (k : ℕ) (col : Fin k → Fin 4) : Prop :=
  k = n ∨
  (k = n - 1 ∧ ∀ i : Fin k, col i = 1 ∨ col i = 3) ∨
  (k = n - 1 ∧ ∀ i : Fin k, col i = 2 ∨ col i = 3) ∨
  (k = n - 2 ∧ ∀ i : Fin k, col i = 3)

/-- Characterization of `PaperLib.SimpleGraph.adjoinEdgeForb`. -/
@[grind =]
lemma adjoinEdgeForb_iff (n k : ℕ) (col : Fin k → Fin 4) :
    adjoinEdgeForb n k col ↔
      k = n ∨
      (k = n - 1 ∧ ∀ i : Fin k, col i = 1 ∨ col i = 3) ∨
      (k = n - 1 ∧ ∀ i : Fin k, col i = 2 ∨ col i = 3) ∨
      (k = n - 2 ∧ ∀ i : Fin k, col i = 3) :=
  Iff.rfl

/-- For `n ≥ 3`, `IsColoredCliqueFree (adjoinEdgeForb n) hM` is equivalent to `K_n`-freeness of
`adjoinEdgeGraph hM.toSimpleGraph hM.vertexColor`. -/
theorem isColoredCliqueFree_adjoinEdgeForb_iff {n : ℕ} (hn : 3 ≤ n) {M : Type*}
    [(coloredOrderedGraphLang 4).Structure M] (hM : IsColoredOrderedGraph 4 M) :
    IsColoredCliqueFree (adjoinEdgeForb n) hM ↔
      (adjoinEdgeGraph hM.toSimpleGraph hM.vertexColor).CliqueFree n := by
  classical
  refine ⟨fun hcf t ht ↦ ?_, fun hcf k f hlt hadj hforb ↦ ?_⟩
  · let _ : LinearOrder M :=
      @linearOrderOfSTO M (fun x y ↦ RelMap (coloredOrderedGraphLt 4) ![x, y])
        hM.isLinearlyOrderedRel (Classical.decRel _)
    let s : Finset M := t.preimage Sum.inr (fun _ _ _ _ h ↦ Sum.inr.inj h)
    have hs_sub : ∀ x ∈ s, Sum.inr x ∈ t := fun _ hx ↦ Finset.mem_preimage.mp hx
    have hs_clique : hM.toSimpleGraph.IsClique s := fun x hx y hy hxy ↦
      (adjoinEdgeGraph_adj_inr_inr _ _ x y).mp
        (ht.1 (hs_sub x hx) (hs_sub y hy) (fun h ↦ hxy (Sum.inr.inj h)))
    have ht_eq : t =
        (if Sum.inl false ∈ t then {Sum.inl false} else ∅) ∪
        ((if Sum.inl true ∈ t then {Sum.inl true} else ∅) ∪ s.image Sum.inr) := by
      ext u; cases u with
      | inl a => cases a <;> by_cases h0 : Sum.inl false ∈ t <;> by_cases h1 : Sum.inl true ∈ t <;>
          simp [h0, h1]
      | inr x => by_cases h0 : Sum.inl false ∈ t <;> by_cases h1 : Sum.inl true ∈ t <;>
          simp [s, h0, h1]
    have hcard_sum :
        t.card = (if Sum.inl false ∈ t then 1 else 0) +
          (if Sum.inl true ∈ t then 1 else 0) + s.card := by
      rw [ht_eq, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint]
      · by_cases h0 : Sum.inl false ∈ t <;> by_cases h1 : Sum.inl true ∈ t <;>
          simp [h0, h1, Finset.card_image_of_injective _ Sum.inr_injective]; omega
      · by_cases h1 : Sum.inl true ∈ t <;> simp [h1, Finset.disjoint_left]
      · by_cases h0 : Sum.inl false ∈ t <;> by_cases h1 : Sum.inl true ∈ t <;>
          simp [h0, h1, Finset.disjoint_left]
    let e := s.orderIsoOfFin rfl
    let f : Fin s.card → M := fun i ↦ (e i).1
    have hflt : ∀ i j : Fin s.card, i < j →
        RelMap (coloredOrderedGraphLt 4) ![f i, f j] := fun i j hij ↦ e.strictMono hij
    have hfadj : ∀ i j : Fin s.card, i ≠ j → hM.toSimpleGraph.Adj (f i) (f j) :=
      fun i j hij ↦ hs_clique (e i).2 (e j).2 (fun h ↦ hij (e.injective (Subtype.ext h)))
    have hnf := hcf s.card f hflt hfadj
    by_cases hf : Sum.inl false ∈ t <;> by_cases htr : Sum.inl true ∈ t
    · simp only [hf, htr, ite_true] at hcard_sum
      refine hnf (Or.inr (Or.inr (Or.inr ⟨by have := ht.card_eq; omega, fun i ↦ ?_⟩)))
      have h1 := (adjoinEdgeGraph_adj_inl_false_inr _ _ (f i)).mp
        (ht.1 hf (hs_sub (f i) (e i).2) (by simp))
      have h2 := (adjoinEdgeGraph_adj_inl_true_inr _ _ (f i)).mp
        (ht.1 htr (hs_sub (f i) (e i).2) (by simp))
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exact absurd (h1.symm.trans h2) (by decide)
      · exact h2
      · exact h1
      · exact h1
    · simp only [hf, htr, ite_true, ite_false] at hcard_sum
      refine hnf (Or.inr (Or.inl ⟨by have := ht.card_eq; omega, fun i ↦ ?_⟩))
      exact (adjoinEdgeGraph_adj_inl_false_inr _ _ (f i)).mp
        (ht.1 hf (hs_sub (f i) (e i).2) (by simp))
    · simp only [hf, htr, ite_false, ite_true] at hcard_sum
      refine hnf (Or.inr (Or.inr (Or.inl ⟨by have := ht.card_eq; omega, fun i ↦ ?_⟩)))
      exact (adjoinEdgeGraph_adj_inl_true_inr _ _ (f i)).mp
        (ht.1 htr (hs_sub (f i) (e i).2) (by simp))
    · simp only [hf, htr, ite_false] at hcard_sum
      exact hnf (Or.inl (by have := ht.card_eq; omega))
  · have hfinj : Function.Injective f := fun i j hij ↦ by
      rcases lt_trichotomy i j with h | rfl | h
      · exact (hM.isLinearlyOrderedRel.irrefl (f j) (hij ▸ hlt i j h)).elim
      · rfl
      · exact (hM.isLinearlyOrderedRel.irrefl (f i) (hij ▸ hlt j i h)).elim
    let s : Finset (Bool ⊕ M) := Finset.univ.image (Sum.inr ∘ f)
    have hsinj : Function.Injective ((Sum.inr : M → Bool ⊕ M) ∘ f) :=
      Sum.inr_injective.comp hfinj
    have hscard : s.card = k := by rw [Finset.card_image_of_injective _ hsinj, Finset.card_fin]
    have hsclique : (adjoinEdgeGraph hM.toSimpleGraph hM.vertexColor).IsClique s := by
      intro x hx y hy hxy
      rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
      exact (adjoinEdgeGraph_adj_inr_inr _ _ _ _).mpr
        (hadj i j fun h ↦ hxy (congrArg (Sum.inr ∘ f) h))
    have hnot_s : ∀ a : Bool, Sum.inl a ∉ s := fun a h ↦ by
      rcases Finset.mem_image.mp h with ⟨i, _, hi⟩
      exact Sum.inr_ne_inl hi
    rcases hforb with rfl | ⟨rfl, hc⟩ | ⟨rfl, hc⟩ | ⟨rfl, hc⟩
    · exact hcf s ⟨hsclique, hscard⟩
    · refine hcf (insert (Sum.inl false) s)
        ⟨?_, by rw [Finset.card_insert_of_notMem (hnot_s false), hscard]; omega⟩
      intro x hx y hy hxy
      rcases Finset.mem_insert.mp hx with rfl | hx' <;>
        rcases Finset.mem_insert.mp hy with rfl | hy'
      · exact (hxy rfl).elim
      · rcases Finset.mem_image.mp hy' with ⟨j, _, rfl⟩
        exact (adjoinEdgeGraph_adj_inl_false_inr _ _ _).mpr (hc j)
      · rcases Finset.mem_image.mp hx' with ⟨i, _, rfl⟩
        exact (adjoinEdgeGraph_adj_inr_inl_false _ _ _).mpr (hc i)
      · exact hsclique hx' hy' hxy
    · refine hcf (insert (Sum.inl true) s)
        ⟨?_, by rw [Finset.card_insert_of_notMem (hnot_s true), hscard]; omega⟩
      intro x hx y hy hxy
      rcases Finset.mem_insert.mp hx with rfl | hx' <;>
        rcases Finset.mem_insert.mp hy with rfl | hy'
      · exact (hxy rfl).elim
      · rcases Finset.mem_image.mp hy' with ⟨j, _, rfl⟩
        exact (adjoinEdgeGraph_adj_inl_true_inr _ _ _).mpr (hc j)
      · rcases Finset.mem_image.mp hx' with ⟨i, _, rfl⟩
        exact (adjoinEdgeGraph_adj_inr_inl_true _ _ _).mpr (hc i)
      · exact hsclique hx' hy' hxy
    · refine hcf (insert (Sum.inl false) (insert (Sum.inl true) s)) ⟨?_, ?_⟩
      · intro x hx y hy hxy
        rcases Finset.mem_insert.mp hx with rfl | hx1 <;>
          rcases Finset.mem_insert.mp hy with rfl | hy1
        · exact (hxy rfl).elim
        · rcases Finset.mem_insert.mp hy1 with rfl | hy2
          · exact (adjoinEdgeGraph_adj_inl_inl _ _ _ _).mpr (by decide)
          · rcases Finset.mem_image.mp hy2 with ⟨j, _, rfl⟩
            exact (adjoinEdgeGraph_adj_inl_false_inr _ _ _).mpr (Or.inr (hc j))
        · rcases Finset.mem_insert.mp hx1 with rfl | hx2
          · exact (adjoinEdgeGraph_adj_inl_inl _ _ _ _).mpr (by decide)
          · rcases Finset.mem_image.mp hx2 with ⟨i, _, rfl⟩
            exact (adjoinEdgeGraph_adj_inr_inl_false _ _ _).mpr (Or.inr (hc i))
        · rcases Finset.mem_insert.mp hx1 with rfl | hx2 <;>
            rcases Finset.mem_insert.mp hy1 with rfl | hy2
          · exact (hxy rfl).elim
          · rcases Finset.mem_image.mp hy2 with ⟨j, _, rfl⟩
            exact (adjoinEdgeGraph_adj_inl_true_inr _ _ _).mpr (Or.inr (hc j))
          · rcases Finset.mem_image.mp hx2 with ⟨i, _, rfl⟩
            exact (adjoinEdgeGraph_adj_inr_inl_true _ _ _).mpr (Or.inr (hc i))
          · exact hsclique hx2 hy2 hxy
      · rw [Finset.card_insert_of_notMem (by simp [hnot_s]),
          Finset.card_insert_of_notMem (hnot_s true), hscard]
        omega

end AdjoinEdge

/-! ### 4. Unrestricted Nešetřil–Rödl for Colored Ordered Graphs -/

section UnrestrictedRamsey

private lemma fun_fin1_eq {α : Type*} (x : Fin 1 → α) : x = ![x 0] :=
  funext fun i ↦ by fin_cases i; rfl

private lemma fun_fin2_eq {α : Type*} (x : Fin 2 → α) : x = ![x 0, x 1] :=
  funext fun i ↦ by fin_cases i <;> rfl

private lemma map_rel_unary {c : ℕ} {M N : Type*}
    [(coloredOrderedGraphLang c).Structure M] [(coloredOrderedGraphLang c).Structure N]
    (f : M ↪[coloredOrderedGraphLang c] N) (k : Fin c) (x : M) :
    RelMap (coloredOrderedGraphCol c k) ![f x] ↔ RelMap (coloredOrderedGraphCol c k) ![x] := by
  have hc : f ∘ ![x] = ![f x] := funext fun i ↦ by fin_cases i; rfl
  rw [← hc]; exact f.map_rel (coloredOrderedGraphCol c k) ![x]

private lemma map_rel_pair {c : ℕ} {M N : Type*}
    [(coloredOrderedGraphLang c).Structure M] [(coloredOrderedGraphLang c).Structure N]
    (f : M ↪[coloredOrderedGraphLang c] N) (R : (coloredOrderedGraphLang c).Relations 2)
    (x y : M) : RelMap R ![f x, f y] ↔ RelMap R ![x, y] := by
  have hc : f ∘ ![x, y] = ![f x, f y] := funext fun i ↦ by fin_cases i <;> rfl
  rw [← hc]; exact f.map_rel R ![x, y]

/-- Unrestricted Nešetřil–Rödl structural Ramsey theorem for `c`-colored linearly ordered
graphs (`IsColoredOrderedGraph c`). -/
theorem exists_coloredOrderedGraph_ramsey {c : ℕ}
    (A B : Type*) [Finite A] [Finite B]
    [(coloredOrderedGraphLang c).Structure A]
    [(coloredOrderedGraphLang c).Structure B]
    (hA : IsColoredOrderedGraph c A) (hB : IsColoredOrderedGraph c B)
    (r : ℕ) :
    ∃ (C : Type) (_ : Fintype C) (_ : (coloredOrderedGraphLang c).Structure C)
      (_ : IsColoredOrderedGraph c C),
      RelPartitionArrow (coloredOrderedGraphLang c) A B C r := by
  classical
  let L := coloredOrderedGraphLang c
  by_cases hr : r = 0
  · subst hr
    have : Fintype B := Fintype.ofFinite B
    let eB := Fintype.equivFin B
    let instB0 : L.Structure (Fin (Fintype.card B)) :=
      { funMap := fun {_} ↦ isEmptyElim
        RelMap := fun R x ↦ RelMap R (eB.symm ∘ x) }
    let eqB : @Language.Equiv L B (Fin (Fintype.card B)) _ instB0 :=
      let _ := instB0
      { toEquiv := eB, map_fun' := fun {_} ↦ isEmptyElim
        map_rel' := fun R x ↦ by
          change RelMap R (eB.symm ∘ (eB ∘ x)) ↔ RelMap R x
          rw [show eB.symm ∘ (eB ∘ x) = x from funext fun i ↦ eB.symm_apply_apply (x i)] }
    have hB0 : @IsColoredOrderedGraph c (Fin (Fintype.card B)) instB0 := by
      let _ := instB0
      refine ⟨(IsLinearlyOrderedRel.equiv_iff eqB).mp hB.1, ?_, ?_, ?_⟩
      · intro y h
        have h1 : eB.symm ∘ ![y, y] = ![eB.symm y, eB.symm y] := by
          funext i; fin_cases i <;> rfl
        change RelMap (coloredOrderedGraphAdj c) (eB.symm ∘ ![y, y]) at h
        rw [h1] at h
        exact hB.adj_irrefl (eB.symm y) h
      · intro y₁ y₂ h
        have h1 : eB.symm ∘ ![y₁, y₂] = ![eB.symm y₁, eB.symm y₂] := by
          funext i; fin_cases i <;> rfl
        have h2 : eB.symm ∘ ![y₂, y₁] = ![eB.symm y₂, eB.symm y₁] := by
          funext i; fin_cases i <;> rfl
        change RelMap (coloredOrderedGraphAdj c) (eB.symm ∘ ![y₁, y₂]) at h
        rw [h1] at h
        change RelMap (coloredOrderedGraphAdj c) (eB.symm ∘ ![y₂, y₁])
        rw [h2]
        exact hB.adj_symm _ _ h
      · intro y
        obtain ⟨k, hk, huniq⟩ := hB.unique_color (eB.symm y)
        have h1 : eB.symm ∘ ![y] = ![eB.symm y] := by funext i; fin_cases i; rfl
        refine ⟨k, ?_, fun k' hk' ↦ ?_⟩
        · change RelMap (coloredOrderedGraphCol c k) (eB.symm ∘ ![y]); rwa [h1]
        · change RelMap (coloredOrderedGraphCol c k') (eB.symm ∘ ![y]) at hk'
          rw [h1] at hk'; exact huniq k' hk'
    exact ⟨Fin (Fintype.card B), inferInstance, instB0, hB0,
      @relPartitionArrow_zero L A B (Fin (Fintype.card B)) _ _ instB0 ⟨eqB.toEmbedding⟩⟩
  have hrpos : 0 < r := Nat.pos_of_ne_zero hr
  obtain ⟨C₀, hC₀fin, instC₀, hC₀lt, hC₀arrow⟩ :=
    nesetrilRodl_relational (coloredOrderedGraphLt c) A B hA.1 hB.1 r
  let C : Type := {x : C₀ // ∃! k : Fin c, instC₀.RelMap (coloredOrderedGraphCol c k) ![x]}
  let instC : L.Structure C :=
    { funMap := fun {_} ↦ isEmptyElim
      RelMap := fun {k} R x ↦
        match k, R, x with
        | 0, r, _ => Empty.elim r
        | 1, col, x => instC₀.RelMap (coloredOrderedGraphCol c col) ![(x 0).1]
        | 2, .lt, x => instC₀.RelMap (coloredOrderedGraphLt c) ![(x 0).1, (x 1).1]
        | 2, .adj, x =>
          instC₀.RelMap (coloredOrderedGraphAdj c) ![(x 0).1, (x 1).1] ∧
          instC₀.RelMap (coloredOrderedGraphAdj c) ![(x 1).1, (x 0).1] ∧
          (x 0).1 ≠ (x 1).1
        | _ + 3, r, _ => Empty.elim r }
  have hC : @IsColoredOrderedGraph c C instC := by
    let _ := instC
    refine ⟨(@isLinearlyOrderedRel_iff L (coloredOrderedGraphLt c) C instC).mpr ⟨?_, ?_, ?_⟩,
      fun x h ↦ h.2.2 rfl, fun _ _ ⟨h1, h2, h3⟩ ↦ ⟨h2, h1, h3.symm⟩, fun x ↦ x.2⟩
    · intro x h; exact hC₀lt.irrefl x.1 h
    · intro x y z h1 h2; exact hC₀lt.trans h1 h2
    · intro x y hne
      exact (isLinearlyOrderedRel_iff.mp hC₀lt).2.2 x.1 y.1 (fun h ↦ hne (Subtype.ext h))
  refine ⟨C, inferInstance, instC, hC, ?_⟩
  rw [@relPartitionArrow_iff L A B C _ _ instC r]
  rw [@relPartitionArrow_iff L A B C₀ _ _ instC₀ r] at hC₀arrow
  intro χ
  let χ₀ : (@Language.Embedding L A C₀ _ instC₀) → Fin r := fun f ↦
    if h : ∃ f' : @Language.Embedding L A C _ instC, ∀ a : A, (f' a).1 = f a then
      χ h.choose else ⟨0, hrpos⟩
  obtain ⟨g₀, hg₀⟩ := hC₀arrow χ₀
  have hg₀_mem : ∀ b : B, ∃! k : Fin c, instC₀.RelMap (coloredOrderedGraphCol c k) ![g₀ b] :=
    fun b ↦ by
    obtain ⟨k, hk, huniq⟩ := hB.unique_color b
    refine ⟨k, (@map_rel_unary c B C₀ _ instC₀ g₀ k b).mpr hk, fun k' hk' ↦ ?_⟩
    exact huniq k' ((@map_rel_unary c B C₀ _ instC₀ g₀ k' b).mp hk')
  let g : @Language.Embedding L B C _ instC :=
    { toFun := fun b ↦ ⟨g₀ b, hg₀_mem b⟩
      inj' := fun _ _ h ↦ g₀.injective (congrArg Subtype.val h)
      map_fun' := fun {_} fn ↦ isEmptyElim fn
      map_rel' := fun {k} R x ↦ by
        match k, R with
        | 0, r => exact Empty.elim r
        | 1, col =>
          rw [fun_fin1_eq x]
          exact @map_rel_unary c B C₀ _ instC₀ g₀ col (x 0)
        | 2, .lt =>
          rw [fun_fin2_eq x]
          exact @map_rel_pair c B C₀ _ instC₀ g₀ (coloredOrderedGraphLt c) (x 0) (x 1)
        | 2, .adj =>
          rw [fun_fin2_eq x]
          change (instC₀.RelMap (coloredOrderedGraphAdj c) ![g₀ (x 0), g₀ (x 1)] ∧
            instC₀.RelMap (coloredOrderedGraphAdj c) ![g₀ (x 1), g₀ (x 0)] ∧
            g₀ (x 0) ≠ g₀ (x 1)) ↔ RelMap (coloredOrderedGraphAdj c) ![x 0, x 1]
          refine ⟨fun ⟨h1, _, _⟩ ↦ (@map_rel_pair c B C₀ _ instC₀ g₀
            (coloredOrderedGraphAdj c) (x 0) (x 1)).mp h1, fun h ↦ ?_⟩
          refine ⟨(@map_rel_pair c B C₀ _ instC₀ g₀ (coloredOrderedGraphAdj c) (x 0) (x 1)).mpr
            h, (@map_rel_pair c B C₀ _ instC₀ g₀ (coloredOrderedGraphAdj c) (x 1) (x 0)).mpr
            (hB.adj_symm _ _ h), fun hEq ↦ ?_⟩
          rw [g₀.injective hEq] at h
          exact hB.adj_irrefl (x 1) h
        | _ + 3, r => exact Empty.elim r }
  refine ⟨g, fun f₁ f₂ ↦ ?_⟩
  have hval : ∀ f : A ↪[L] B, χ (g.comp f) = χ₀ (g₀.comp f) := fun f ↦ by
    have hex : ∃ f' : @Language.Embedding L A C _ instC,
        ∀ a : A, (f' a).1 = (g₀.comp f) a := ⟨g.comp f, fun _ ↦ rfl⟩
    have huniq : hex.choose = g.comp f :=
      Language.Embedding.ext fun a ↦ Subtype.ext (hex.choose_spec a)
    simp only [χ₀, hex, dite_true, huniq]
  rw [hval f₁, hval f₂]
  exact hg₀ f₁ f₂

end UnrestrictedRamsey

end PaperLib.SimpleGraph
