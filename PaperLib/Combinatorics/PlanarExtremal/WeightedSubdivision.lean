module

public import PaperLib.Combinatorics.StructuralDecomposition.PlanarCircumference
public import PaperLib.Combinatorics.StructuralDecomposition.PlanarRotation
public import Mathlib.Combinatorics.SimpleGraph.Girth

import PaperLib.Combinatorics.StructuralDecomposition.PlanarColoring
import TauCeti.GroupTheory.Perm.Basic
import TauCeti.GroupTheory.Perm.OrbitCount.Basic
import TauCeti.GroupTheory.Perm.SumCongr
import TauCeti.GroupTheory.Perm.SwapFactors

/-!
# Weighted Edge Subdivisions of Simple Graphs and Planar Rotations

Constructs the canonical weighted edge subdivision `SimpleGraph.weightedSubdivide` of a simple
graph `G : SimpleGraph V` with edge weights `w : Sym2 V → ℕ`, replacing each edge `e` by a path of
length `w e` (introducing `w e - 1` internal degree-`2` vertices). Proves exact vertex and edge
counts, degree preservation at original vertices, connectivity preservation, canonical lifting of
genus-zero `PlanarRotation` systems (and hence topological planarity), and exact cycle-length and
girth correspondence with weighted cycles in `G`.

## Main declarations

* `SimpleGraph.WeightedSubdivideVert`, `SimpleGraph.WeightedSubdivideAdj`,
  `SimpleGraph.weightedSubdivide`, `SimpleGraph.weightedSubdivide_def`,
  `SimpleGraph.weightedSubdivide_adj`, `SimpleGraph.weightedSubdivide_adj_inl_inl`,
  `SimpleGraph.weightedSubdivide_adj_inl_inr`, `SimpleGraph.weightedSubdivide_adj_inr_inl`,
  `SimpleGraph.weightedSubdivide_adj_inr_inr`: canonical carrier and adjacency API.
* `SimpleGraph.card_weightedSubdivideVert`, `SimpleGraph.ncard_edgeSet_weightedSubdivide`,
  `SimpleGraph.degree_weightedSubdivide_inl`, `SimpleGraph.degree_weightedSubdivide_inr`,
  `SimpleGraph.Connected.weightedSubdivide`: order, size, degree, and connectivity invariants.
* `SimpleGraph.PlanarRotation.weightedSubdivide`,
  `SimpleGraph.PlanarRotation.isTopologicallyPlanar_weightedSubdivide`:
  canonical planar rotation lift and topological planarity preservation.
* `SimpleGraph.HasCycleOfLength.weightedSubdivide_of_cycle`,
  `SimpleGraph.exists_cycle_length_eq_sum_weights_of_weightedSubdivide`,
  `SimpleGraph.girth_weightedSubdivide_eq`:
  exact bijection between cycle lengths of `G.weightedSubdivide w` and `w`-weighted cycle lengths
  in `G`, yielding exact girth determination.
-/

public section

namespace SimpleGraph

open Set

section WeightedSubdivide

variable {V : Type*}

/-- Canonical vertex type of the weighted edge subdivision of `G : SimpleGraph V` with edge
subdivision weights `w : Sym2 V → ℕ`: original vertices `Sum.inl v` together with `w e.1 - 1`
internal subdivision vertices `Sum.inr ⟨e, i⟩` along each edge `e : G.edgeSet`. -/
abbrev WeightedSubdivideVert (G : SimpleGraph V) (w : Sym2 V → ℕ) : Type _ :=
  V ⊕ Σ e : G.edgeSet, Fin (w e.1 - 1)

/-- Explicit adjacency relation of the weighted edge subdivision `G.weightedSubdivide w`.
Each edge `e : G.edgeSet` of weight `w e.1 = 1` remains a direct edge between its endpoints,
while each edge `e` of weight `w e.1 ≥ 2` with canonical endpoints `(e.1.out.1, e.1.out.2)` is
replaced by the path
`Sum.inl e.1.out.1 -- Sum.inr ⟨e, 0⟩ -- ⋯ -- Sum.inr ⟨e, w e.1 - 2⟩ -- Sum.inl e.1.out.2`. -/
@[expose] def WeightedSubdivideAdj (G : SimpleGraph V) (w : Sym2 V → ℕ) :
    WeightedSubdivideVert G w → WeightedSubdivideVert G w → Prop
  | .inl u, .inl v => G.Adj u v ∧ w s(u, v) = 1
  | .inl u, .inr ⟨e, i⟩ =>
      (u = e.1.out.1 ∧ i.1 = 0) ∨ (u = e.1.out.2 ∧ i.1 + 1 = w e.1 - 1)
  | .inr ⟨e, i⟩, .inl u =>
      (u = e.1.out.1 ∧ i.1 = 0) ∨ (u = e.1.out.2 ∧ i.1 + 1 = w e.1 - 1)
  | .inr ⟨e₁, i₁⟩, .inr ⟨e₂, i₂⟩ =>
      e₁ = e₂ ∧ (i₁.1 + 1 = i₂.1 ∨ i₂.1 + 1 = i₁.1)

/-- The canonical weighted edge subdivision of a simple graph `G : SimpleGraph V` with edge
weights `w : Sym2 V → ℕ`. -/
@[expose] def weightedSubdivide (G : SimpleGraph V) (w : Sym2 V → ℕ) :
    SimpleGraph (WeightedSubdivideVert G w) where
  Adj := WeightedSubdivideAdj G w
  symm := ⟨by
    rintro (u | ⟨e₁, i₁⟩) (v | ⟨e₂, i₂⟩) h
    · exact ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩
    · exact h
    · exact h
    · exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨by
    rintro (u | ⟨e, i⟩) h
    · exact G.loopless.irrefl u h.1
    · rcases h.2 with h1 | h2 <;> omega⟩

/-- Definitional expansion of `SimpleGraph.weightedSubdivide`. -/
theorem weightedSubdivide_def (G : SimpleGraph V) (w : Sym2 V → ℕ) :
    (G.weightedSubdivide w).Adj = WeightedSubdivideAdj G w := rfl

/-- Adjacency characterization for `SimpleGraph.weightedSubdivide`. -/
@[grind =]
theorem weightedSubdivide_adj {G : SimpleGraph V} {w : Sym2 V → ℕ}
    {x y : WeightedSubdivideVert G w} :
    (G.weightedSubdivide w).Adj x y ↔ WeightedSubdivideAdj G w x y := Iff.rfl

@[simp]
theorem weightedSubdivide_adj_inl_inl {G : SimpleGraph V} {w : Sym2 V → ℕ} {u v : V} :
    (G.weightedSubdivide w).Adj (.inl u) (.inl v) ↔ G.Adj u v ∧ w s(u, v) = 1 := Iff.rfl

@[simp]
theorem weightedSubdivide_adj_inl_inr {G : SimpleGraph V} {w : Sym2 V → ℕ} {u : V}
    {e : G.edgeSet} {i : Fin (w e.1 - 1)} :
    (G.weightedSubdivide w).Adj (.inl u) (.inr ⟨e, i⟩) ↔
      (u = e.1.out.1 ∧ i.1 = 0) ∨ (u = e.1.out.2 ∧ i.1 + 1 = w e.1 - 1) := Iff.rfl

@[simp]
theorem weightedSubdivide_adj_inr_inl {G : SimpleGraph V} {w : Sym2 V → ℕ} {u : V}
    {e : G.edgeSet} {i : Fin (w e.1 - 1)} :
    (G.weightedSubdivide w).Adj (.inr ⟨e, i⟩) (.inl u) ↔
      (u = e.1.out.1 ∧ i.1 = 0) ∨ (u = e.1.out.2 ∧ i.1 + 1 = w e.1 - 1) := Iff.rfl

@[simp]
theorem weightedSubdivide_adj_inr_inr {G : SimpleGraph V} {w : Sym2 V → ℕ}
    {e₁ e₂ : G.edgeSet} {i₁ : Fin (w e₁.1 - 1)} {i₂ : Fin (w e₂.1 - 1)} :
    (G.weightedSubdivide w).Adj (.inr ⟨e₁, i₁⟩) (.inr ⟨e₂, i₂⟩) ↔
      e₁ = e₂ ∧ (i₁.1 + 1 = i₂.1 ∨ i₂.1 + 1 = i₁.1) := Iff.rfl

private lemma out_adj_of_edge {G : SimpleGraph V} (e : G.edgeSet) :
    G.Adj e.1.out.1 e.1.out.2 := by
  have he : s(e.1.out.1, e.1.out.2) ∈ G.edgeSet := by rw [Sym2.mk_fst_out_snd_out]; exact e.2
  exact he

private lemma out_fst_ne_snd_of_edge {G : SimpleGraph V} (e : G.edgeSet) :
    e.1.out.1 ≠ e.1.out.2 :=
  (out_adj_of_edge e).ne

private noncomputable def outDart {G : SimpleGraph V} (e : G.edgeSet) : G.Dart :=
  ⟨(e.1.out.1, e.1.out.2), out_adj_of_edge e⟩

private lemma outDart_edge {G : SimpleGraph V} (e : G.edgeSet) :
    (outDart e).edge = e.1 :=
  Sym2.mk_fst_out_snd_out e.1

/-- Parameterized vertex `x_j` (`0 ≤ j ≤ w e.1`) along the subdivided path of `e : G.edgeSet`. -/
private noncomputable def edgeNode {G : SimpleGraph V} {w : Sym2 V → ℕ} (e : G.edgeSet) (j : ℕ) :
    WeightedSubdivideVert G w :=
  if _ : j = 0 then .inl e.1.out.1
  else if hj1 : j - 1 < w e.1 - 1 then .inr ⟨e, ⟨j - 1, hj1⟩⟩
  else .inl e.1.out.2

private lemma edgeNode_zero {G : SimpleGraph V} {w : Sym2 V → ℕ} (e : G.edgeSet) :
    edgeNode (w := w) e 0 = .inl e.1.out.1 := rfl

private lemma edgeNode_last {G : SimpleGraph V} {w : Sym2 V → ℕ} (e : G.edgeSet)
    (hw : 1 ≤ w e.1) : edgeNode (w := w) e (w e.1) = .inl e.1.out.2 := by
  dsimp [edgeNode]; split_ifs <;> first | omega | rfl

private lemma edgeNode_pos_lt {G : SimpleGraph V} {w : Sym2 V → ℕ} (e : G.edgeSet) {j : ℕ}
    (hj0 : 0 < j) (hj : j < w e.1) :
    edgeNode (w := w) e j = .inr ⟨e, ⟨j - 1, by omega⟩⟩ := by
  dsimp [edgeNode]; split_ifs <;> first | omega | rfl

private lemma adj_edgeNode_succ {G : SimpleGraph V} {w : Sym2 V → ℕ} (e : G.edgeSet) {k : ℕ}
    (hk : k < w e.1) :
    (G.weightedSubdivide w).Adj (edgeNode (w := w) e k) (edgeNode (w := w) e (k + 1)) := by
  by_cases hk0 : k = 0
  · subst hk0; rw [edgeNode_zero]
    by_cases hw1 : w e.1 = 1
    · have h1 : edgeNode (w := w) e 1 = .inl e.1.out.2 := by
        simpa [hw1] using edgeNode_last (w := w) e (by omega)
      rw [h1, weightedSubdivide_adj_inl_inl, Sym2.mk_fst_out_snd_out]
      exact ⟨out_adj_of_edge e, hw1⟩
    · rw [edgeNode_pos_lt e (by omega) (by omega), weightedSubdivide_adj_inl_inr]
      exact Or.inl ⟨rfl, rfl⟩
  · rw [edgeNode_pos_lt e (by omega) hk]
    by_cases hlast : k + 1 = w e.1
    · rw [hlast, edgeNode_last e (by omega), weightedSubdivide_adj_inr_inl]
      exact Or.inr ⟨rfl, by simp; omega⟩
    · rw [edgeNode_pos_lt e (by omega) (by omega), weightedSubdivide_adj_inr_inr]
      exact ⟨rfl, Or.inl (by simp; omega)⟩

private lemma edgeNode_injOn {G : SimpleGraph V} {w : Sym2 V → ℕ} (e : G.edgeSet)
    {j₁ j₂ : ℕ} (hj₁ : j₁ ≤ w e.1) (hj₂ : j₂ ≤ w e.1)
    (heq : edgeNode (w := w) e j₁ = edgeNode (w := w) e j₂) : j₁ = j₂ := by
  dsimp [edgeNode] at heq
  split_ifs at heq
  all_goals first
    | omega
    | exact (out_fst_ne_snd_of_edge e (Sum.inl.inj heq)).elim
    | exact (out_fst_ne_snd_of_edge e (Sum.inl.inj heq).symm).elim
    | (injection heq with hsig
       have hval : j₁ - 1 = j₂ - 1 := congrArg Fin.val (eq_of_heq (Sigma.ext_iff.mp hsig).2)
       omega)

private lemma adj_edgeNode_cases {G : SimpleGraph V} {w : Sym2 V → ℕ} (e : G.edgeSet)
    {m : ℕ} (hm0 : 0 < m) (hm : m < w e.1) {y : WeightedSubdivideVert G w}
    (hy : (G.weightedSubdivide w).Adj (edgeNode (w := w) e m) y) :
    y = edgeNode (w := w) e (m - 1) ∨ y = edgeNode (w := w) e (m + 1) := by
  rw [edgeNode_pos_lt e hm0 hm] at hy
  rcases y with u | ⟨e', j⟩
  · rcases weightedSubdivide_adj_inr_inl.mp hy with ⟨rfl, h0⟩ | ⟨rfl, hlast⟩
    · left; dsimp at h0; have hm1 : m - 1 = 0 := by omega
      rw [hm1, edgeNode_zero]
    · right; dsimp at hlast; have hmw : m + 1 = w e.1 := by omega
      rw [hmw, edgeNode_last e (by omega)]
  · obtain ⟨rfl, hstep⟩ := weightedSubdivide_adj_inr_inr.mp hy
    dsimp at hstep; have hj := j.2
    rcases hstep with hij | hji
    · right; rw [edgeNode_pos_lt e (by omega) (by omega)]; congr 2; exact Fin.ext (by dsimp; omega)
    · left; rw [edgeNode_pos_lt e (by omega) (by omega)]; congr 2; exact Fin.ext (by dsimp; omega)

/-- Parameterized vertex `y_j` (`0 ≤ j ≤ w d.edge`) along the directed subdivided path of a dart
`d : G.Dart` from `Sum.inl d.fst` (`j = 0`) to `Sum.inl d.snd` (`j = w d.edge`). -/
private noncomputable def dartNode {G : SimpleGraph V} {w : Sym2 V → ℕ} (d : G.Dart) (j : ℕ) :
    WeightedSubdivideVert G w := by
  classical
  exact if d.fst = d.edge.out.1 then edgeNode (w := w) ⟨d.edge, d.edge_mem⟩ j
    else edgeNode (w := w) ⟨d.edge, d.edge_mem⟩ (w d.edge - j)

private lemma dart_out_cases {G : SimpleGraph V} (d : G.Dart) :
    (d.fst = d.edge.out.1 ∧ d.snd = d.edge.out.2) ∨
      (d.fst = d.edge.out.2 ∧ d.snd = d.edge.out.1) :=
  dart_edge_eq_mk'_iff'.mp (Sym2.mk_fst_out_snd_out d.edge).symm

private lemma dart_snd_eq_of_fst_eq_out_fst {G : SimpleGraph V} {d : G.Dart}
    (h : d.fst = d.edge.out.1) : d.snd = d.edge.out.2 := by
  rcases dart_out_cases d with ⟨_, h2⟩ | ⟨h1, _⟩
  · exact h2
  · exact (out_fst_ne_snd_of_edge ⟨d.edge, d.edge_mem⟩ (h.symm.trans h1)).elim

private lemma dart_fst_eq_out_snd_of_ne {G : SimpleGraph V} {d : G.Dart}
    (h : d.fst ≠ d.edge.out.1) : d.fst = d.edge.out.2 ∧ d.snd = d.edge.out.1 :=
  (dart_out_cases d).resolve_left fun h1 ↦ h h1.1

private lemma dart_symm_fst_eq_out_fst_iff {G : SimpleGraph V} (d : G.Dart) :
    d.symm.fst = d.symm.edge.out.1 ↔ d.fst ≠ d.edge.out.1 := by
  rw [Dart.fst_symm, Dart.edge_symm]
  exact ⟨fun hs heq ↦ d.fst_ne_snd (heq.trans hs.symm), fun hne ↦ (dart_fst_eq_out_snd_of_ne hne).2⟩

private lemma dartNode_of_fst_eq {G : SimpleGraph V} {w : Sym2 V → ℕ} {d : G.Dart}
    (h : d.fst = d.edge.out.1) (j : ℕ) :
    dartNode (w := w) d j = edgeNode (w := w) ⟨d.edge, d.edge_mem⟩ j := by
  simp only [dartNode, h, ↓reduceIte]

private lemma dartNode_of_fst_ne {G : SimpleGraph V} {w : Sym2 V → ℕ} {d : G.Dart}
    (h : d.fst ≠ d.edge.out.1) (j : ℕ) :
    dartNode (w := w) d j = edgeNode (w := w) ⟨d.edge, d.edge_mem⟩ (w d.edge - j) := by
  simp only [dartNode, h, ↓reduceIte]

private lemma dartNode_zero {G : SimpleGraph V} {w : Sym2 V → ℕ} (d : G.Dart)
    (hw : 1 ≤ w d.edge) : dartNode (w := w) d 0 = .inl d.fst := by
  by_cases h : d.fst = d.edge.out.1
  · rw [dartNode_of_fst_eq h, edgeNode_zero, h]
  · rw [dartNode_of_fst_ne h, Nat.sub_zero, edgeNode_last ⟨d.edge, d.edge_mem⟩ hw,
      (dart_fst_eq_out_snd_of_ne h).1]

private lemma dartNode_last {G : SimpleGraph V} {w : Sym2 V → ℕ} (d : G.Dart)
    (hw : 1 ≤ w d.edge) : dartNode (w := w) d (w d.edge) = .inl d.snd := by
  by_cases h : d.fst = d.edge.out.1
  · rw [dartNode_of_fst_eq h, edgeNode_last ⟨d.edge, d.edge_mem⟩ hw,
      dart_snd_eq_of_fst_eq_out_fst h]
  · rw [dartNode_of_fst_ne h, Nat.sub_self, edgeNode_zero, (dart_fst_eq_out_snd_of_ne h).2]

private lemma dartNode_symm {G : SimpleGraph V} {w : Sym2 V → ℕ} (d : G.Dart) {j : ℕ}
    (hj : j ≤ w d.edge) : dartNode (w := w) d.symm j = dartNode (w := w) d (w d.edge - j) := by
  have hedge_sub : (⟨d.symm.edge, d.symm.edge_mem⟩ : G.edgeSet) = ⟨d.edge, d.edge_mem⟩ :=
    Subtype.ext d.edge_symm
  by_cases h : d.fst = d.edge.out.1
  · have hsymm : d.symm.fst ≠ d.symm.edge.out.1 :=
      mt (dart_symm_fst_eq_out_fst_iff d).mp (not_not.mpr h)
    rw [dartNode_of_fst_ne hsymm, dartNode_of_fst_eq h, hedge_sub, Dart.edge_symm]
  · have hsymm : d.symm.fst = d.symm.edge.out.1 := (dart_symm_fst_eq_out_fst_iff d).mpr h
    rw [dartNode_of_fst_eq hsymm, dartNode_of_fst_ne h, hedge_sub, Nat.sub_sub_self hj]

private lemma dartNode_outDart {G : SimpleGraph V} {w : Sym2 V → ℕ} (e : G.edgeSet) (j : ℕ) :
    dartNode (w := w) (outDart e) j = edgeNode (w := w) e j := by
  have hfst : (outDart e).fst = (outDart e).edge.out.1 := by simp [outDart, Sym2.mk_fst_out_snd_out]
  rw [dartNode_of_fst_eq hfst]
  exact congrArg (fun e' ↦ edgeNode (w := w) e' j) (Subtype.ext (outDart_edge e))

private lemma dartNode_outDart_symm {G : SimpleGraph V} {w : Sym2 V → ℕ} (e : G.edgeSet) {j : ℕ}
    (hj : j ≤ w e.1) : dartNode (w := w) (outDart e).symm j = edgeNode (w := w) e (w e.1 - j) := by
  rw [dartNode_symm (outDart e) (by rw [outDart_edge]; exact hj), outDart_edge, dartNode_outDart]

private lemma dartNode_pos_lt_is_inr {G : SimpleGraph V} (w : Sym2 V → ℕ) (d : G.Dart) {j : ℕ}
    (hj0 : 0 < j) (hj : j < w d.edge) :
    ∃ i : Fin (w d.edge - 1), dartNode (w := w) d j = .inr ⟨⟨d.edge, d.edge_mem⟩, i⟩ := by
  let ed : G.edgeSet := ⟨d.edge, d.edge_mem⟩
  have hed : w ed.1 = w d.edge := rfl
  by_cases h : d.fst = d.edge.out.1
  · exact ⟨⟨j - 1, by omega⟩, by rw [dartNode_of_fst_eq h]; exact edgeNode_pos_lt ed hj0 (by omega)⟩
  · refine ⟨⟨w d.edge - 1 - j, by omega⟩, ?_⟩
    rw [dartNode_of_fst_ne h, edgeNode_pos_lt ed (by omega) (by omega)]
    congr 2; exact Fin.ext (by simp; omega)

private lemma adj_dartNode_succ {G : SimpleGraph V} {w : Sym2 V → ℕ} (d : G.Dart) {j : ℕ}
    (hj : j < w d.edge) :
    (G.weightedSubdivide w).Adj (dartNode (w := w) d j) (dartNode (w := w) d (j + 1)) := by
  let ed : G.edgeSet := ⟨d.edge, d.edge_mem⟩
  have hed : w ed.1 = w d.edge := rfl
  by_cases h : d.fst = d.edge.out.1
  · rw [dartNode_of_fst_eq h, dartNode_of_fst_eq h]; exact adj_edgeNode_succ ed (by omega)
  · rw [dartNode_of_fst_ne h, dartNode_of_fst_ne h]
    have hstep : w d.edge - j = (w d.edge - (j + 1)) + 1 := by omega
    rw [hstep]; exact (adj_edgeNode_succ ed (by omega)).symm

private lemma dartNode_injOn {G : SimpleGraph V} {w : Sym2 V → ℕ} (d : G.Dart)
    {j₁ j₂ : ℕ} (hj₁ : j₁ ≤ w d.edge) (hj₂ : j₂ ≤ w d.edge)
    (heq : dartNode (w := w) d j₁ = dartNode (w := w) d j₂) : j₁ = j₂ := by
  let ed : G.edgeSet := ⟨d.edge, d.edge_mem⟩
  have hed : w ed.1 = w d.edge := rfl
  by_cases h : d.fst = d.edge.out.1
  · rw [dartNode_of_fst_eq h, dartNode_of_fst_eq h] at heq
    exact edgeNode_injOn ed (by omega) (by omega) heq
  · rw [dartNode_of_fst_ne h, dartNode_of_fst_ne h] at heq
    have := edgeNode_injOn ed (by omega) (by omega) heq; omega

private lemma adj_dartNode_cases {G : SimpleGraph V} {w : Sym2 V → ℕ} (d : G.Dart)
    {k : ℕ} (hk0 : 0 < k) (hk : k < w d.edge) {y : WeightedSubdivideVert G w}
    (hy : (G.weightedSubdivide w).Adj (dartNode (w := w) d k) y) :
    y = dartNode (w := w) d (k - 1) ∨ y = dartNode (w := w) d (k + 1) := by
  let ed : G.edgeSet := ⟨d.edge, d.edge_mem⟩
  have hed : w ed.1 = w d.edge := rfl
  by_cases h : d.fst = d.edge.out.1
  · rw [dartNode_of_fst_eq h] at hy; rw [dartNode_of_fst_eq h, dartNode_of_fst_eq h]
    exact adj_edgeNode_cases ed hk0 (by omega) hy
  · rw [dartNode_of_fst_ne h] at hy; rw [dartNode_of_fst_ne h, dartNode_of_fst_ne h]
    rcases adj_edgeNode_cases ed (by omega) (by omega) hy with h1 | h2
    · right; exact h1.trans (congrArg (edgeNode (w := w) ed) (by omega))
    · left; exact h2.trans (congrArg (edgeNode (w := w) ed) (by omega))

private lemma sigma_dart_fin_ext {G : SimpleGraph V} {w : Sym2 V → ℕ}
    {a b : Σ d : G.Dart, Fin (w d.edge)} (hd : a.1 = b.1) (hi : a.2.1 = b.2.1) : a = b := by
  rcases a with ⟨d₁, i₁⟩; rcases b with ⟨d₂, i₂⟩
  dsimp at hd hi; subst hd; exact Sigma.ext rfl (heq_of_eq (Fin.ext hi))

/-- Canonical bijection between `Σ d : G.Dart, Fin (w d.edge)` and
`(G.weightedSubdivide w).Dart`. -/
private noncomputable def subdivideDartEquiv {G : SimpleGraph V} {w : Sym2 V → ℕ}
    (hw : ∀ e ∈ G.edgeSet, 1 ≤ w e) :
    (Σ d : G.Dart, Fin (w d.edge)) ≃ (G.weightedSubdivide w).Dart := by
  let toF : (Σ d : G.Dart, Fin (w d.edge)) → (G.weightedSubdivide w).Dart :=
    fun ⟨d, i⟩ ↦ ⟨(dartNode (w := w) d i.1, dartNode (w := w) d (i.1 + 1)),
      adj_dartNode_succ d i.2⟩
  refine Equiv.ofBijective toF ⟨?_, ?_⟩
  · rintro ⟨d₁, i₁⟩ ⟨d₂, i₂⟩ hEq
    have hfst : dartNode (w := w) d₁ i₁.1 = dartNode (w := w) d₂ i₂.1 :=
      congrArg (fun d' : (G.weightedSubdivide w).Dart ↦ d'.fst) hEq
    have hsnd : dartNode (w := w) d₁ (i₁.1 + 1) = dartNode (w := w) d₂ (i₂.1 + 1) :=
      congrArg (fun d' : (G.weightedSubdivide w).Dart ↦ d'.snd) hEq
    have hw1 : 1 ≤ w d₁.edge := hw d₁.edge d₁.edge_mem
    have hw2 : 1 ≤ w d₂.edge := hw d₂.edge d₂.edge_mem
    by_cases hi₁0 : i₁.1 = 0
    · have hi₂0 : i₂.1 = 0 := by
        by_contra hne
        obtain ⟨j, hj⟩ := dartNode_pos_lt_is_inr w d₂ (by omega) i₂.2
        rw [hi₁0, dartNode_zero d₁ hw1, hj] at hfst; exact Sum.inl_ne_inr hfst
      have hdfst : d₁.fst = d₂.fst := by
        rw [hi₁0, hi₂0, dartNode_zero d₁ hw1, dartNode_zero d₂ hw2] at hfst
        exact Sum.inl.inj hfst
      have hd_eq : d₁ = d₂ := by
        by_cases h1 : w d₁.edge = 1
        · have hs1 : dartNode (w := w) d₁ (i₁.1 + 1) = .inl d₁.snd := by
            have : i₁.1 + 1 = w d₁.edge := by omega
            rw [this, dartNode_last d₁ hw1]
          have h2 : w d₂.edge = 1 := by
            by_contra hne
            obtain ⟨j, hj⟩ := dartNode_pos_lt_is_inr w d₂ (j := 1) (by omega) (by omega)
            rw [hs1, hi₂0, zero_add, hj] at hsnd; exact Sum.inl_ne_inr hsnd
          have hs2 : dartNode (w := w) d₂ (i₂.1 + 1) = .inl d₂.snd := by
            have : i₂.1 + 1 = w d₂.edge := by omega
            rw [this, dartNode_last d₂ hw2]
          rw [hs1, hs2] at hsnd; ext <;> [exact hdfst; exact Sum.inl.inj hsnd]
        · obtain ⟨j₁, hj₁⟩ := dartNode_pos_lt_is_inr w d₁ (j := 1) (by omega) (by omega)
          have h2 : 1 < w d₂.edge := by
            by_contra hle
            have hs2 : dartNode (w := w) d₂ (i₂.1 + 1) = .inl d₂.snd := by
              have : i₂.1 + 1 = w d₂.edge := by omega
              rw [this, dartNode_last d₂ hw2]
            rw [hi₁0, zero_add, hj₁, hs2] at hsnd; exact Sum.inr_ne_inl hsnd
          obtain ⟨j₂, hj₂⟩ := dartNode_pos_lt_is_inr w d₂ (j := 1) (by omega) h2
          simp only [hi₁0, hi₂0, zero_add, hj₁, hj₂] at hsnd
          injection hsnd with hsig
          have hedge : d₁.edge = d₂.edge := congrArg Subtype.val (Sigma.ext_iff.mp hsig).1
          rcases (dart_edge_eq_iff d₁ d₂).mp hedge with rfl | rfl
          · rfl
          · exact (d₂.fst_ne_snd hdfst.symm).elim
      exact sigma_dart_fin_ext hd_eq (by dsimp; omega)
    · have hi₂0 : i₂.1 ≠ 0 := by
        intro hz; obtain ⟨j, hj⟩ := dartNode_pos_lt_is_inr w d₁ (by omega) i₁.2
        rw [hj, hz, dartNode_zero d₂ hw2] at hfst; exact Sum.inr_ne_inl hfst
      obtain ⟨j₁, hj₁⟩ := dartNode_pos_lt_is_inr w d₁ (by omega) i₁.2
      obtain ⟨j₂, hj₂⟩ := dartNode_pos_lt_is_inr w d₂ (by omega) i₂.2
      have hfst' := hfst; rw [hj₁, hj₂] at hfst'; injection hfst' with hsig
      have hedge : d₁.edge = d₂.edge := congrArg Subtype.val (Sigma.ext_iff.mp hsig).1
      rcases (dart_edge_eq_iff d₁ d₂).mp hedge with rfl | rfl
      · exact sigma_dart_fin_ext rfl (dartNode_injOn d₁ (le_of_lt i₁.2) (le_of_lt i₂.2) hfst)
      · have hle1 : i₁.1 + 1 ≤ w d₂.edge := by
          have hi1 := i₁.2; have he : w d₂.symm.edge = w d₂.edge := congrArg w d₂.edge_symm; omega
        have h1 : w d₂.edge - i₁.1 = i₂.1 :=
          dartNode_injOn d₂ (Nat.sub_le _ _) (le_of_lt i₂.2)
            ((dartNode_symm d₂ (by omega)).symm.trans hfst)
        have h2 : w d₂.edge - (i₁.1 + 1) = i₂.1 + 1 :=
          dartNode_injOn d₂ (Nat.sub_le _ _) i₂.2 ((dartNode_symm d₂ hle1).symm.trans hsnd)
        omega
  · rintro ⟨⟨x, y⟩, hadj⟩
    have hpair : ∃ (e : G.edgeSet) (j : ℕ), j < w e.1 ∧
        ((x = edgeNode (w := w) e j ∧ y = edgeNode (w := w) e (j + 1)) ∨
          (x = edgeNode (w := w) e (j + 1) ∧ y = edgeNode (w := w) e j)) := by
      rcases x with u | ⟨e₁, i₁⟩ <;> rcases y with v | ⟨e₂, i₂⟩
      · obtain ⟨huv, hw1⟩ := weightedSubdivide_adj_inl_inl.mp hadj
        let e : G.edgeSet := ⟨s(u, v), huv⟩; have hwe : w e.1 = 1 := hw1
        have h1 : edgeNode (w := w) e 1 = .inl e.1.out.2 := by
          simpa [hwe] using edgeNode_last (w := w) e (by omega)
        refine ⟨e, 0, by omega, ?_⟩
        rcases dart_out_cases (⟨(u, v), huv⟩ : G.Dart) with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
        · exact Or.inl ⟨by rw [edgeNode_zero]; exact congrArg Sum.inl h1',
            by rw [h1]; exact congrArg Sum.inl h2'⟩
        · exact Or.inr ⟨by rw [h1]; exact congrArg Sum.inl h1',
            by rw [edgeNode_zero]; exact congrArg Sum.inl h2'⟩
      · rcases weightedSubdivide_adj_inl_inr.mp hadj with ⟨rfl, hi0⟩ | ⟨rfl, hilast⟩
        · refine ⟨e₂, 0, by have := i₂.2; omega, Or.inl ⟨rfl, ?_⟩⟩
          rw [edgeNode_pos_lt e₂ (by omega) (by have := i₂.2; omega)]
          congr 2; exact Fin.ext hi0
        · refine ⟨e₂, w e₂.1 - 1, by have := i₂.2; omega, Or.inr ⟨?_, ?_⟩⟩
          · have hlast : w e₂.1 - 1 + 1 = w e₂.1 := by have := i₂.2; omega
            rw [hlast, edgeNode_last e₂ (by have := i₂.2; omega)]
          · rw [edgeNode_pos_lt e₂ (by have := i₂.2; omega) (by have := i₂.2; omega)]
            congr 2; exact Fin.ext (by dsimp; omega)
      · rcases weightedSubdivide_adj_inr_inl.mp hadj with ⟨rfl, hi0⟩ | ⟨rfl, hilast⟩
        · refine ⟨e₁, 0, by have := i₁.2; omega, Or.inr ⟨?_, rfl⟩⟩
          rw [edgeNode_pos_lt e₁ (by omega) (by have := i₁.2; omega)]
          congr 2; exact Fin.ext hi0
        · refine ⟨e₁, w e₁.1 - 1, by have := i₁.2; omega, Or.inl ⟨?_, ?_⟩⟩
          · rw [edgeNode_pos_lt e₁ (by have := i₁.2; omega) (by have := i₁.2; omega)]
            congr 2; exact Fin.ext (by dsimp; omega)
          · have hlast : w e₁.1 - 1 + 1 = w e₁.1 := by have := i₁.2; omega
            rw [hlast, edgeNode_last e₁ (by have := i₁.2; omega)]
      · obtain ⟨rfl, hstep⟩ := weightedSubdivide_adj_inr_inr.mp hadj
        rcases hstep with h12 | h21
        · refine ⟨e₁, i₁.1 + 1, by have := i₂.2; omega, Or.inl ⟨?_, ?_⟩⟩
          · rw [edgeNode_pos_lt e₁ (by omega) (by have := i₁.2; omega)]; simp
          · rw [edgeNode_pos_lt e₁ (by omega) (by have := i₂.2; omega)]
            congr 2; exact Fin.ext (by dsimp; omega)
        · refine ⟨e₁, i₂.1 + 1, by have := i₁.2; omega, Or.inr ⟨?_, ?_⟩⟩
          · rw [edgeNode_pos_lt e₁ (by omega) (by have := i₁.2; omega)]
            congr 2; exact Fin.ext (by dsimp; omega)
          · rw [edgeNode_pos_lt e₁ (by omega) (by have := i₂.2; omega)]; simp
    obtain ⟨e, j, hj, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hpair
    · refine ⟨⟨outDart e, ⟨j, by rw [outDart_edge]; exact hj⟩⟩, ?_⟩
      ext <;> simp [toF, dartNode_outDart]
    · refine ⟨⟨(outDart e).symm,
        ⟨w e.1 - 1 - j, by rw [Dart.edge_symm, outDart_edge]; omega⟩⟩, ?_⟩
      ext
      · change dartNode (w := w) (outDart e).symm (w e.1 - 1 - j) = edgeNode (w := w) e (j + 1)
        rw [dartNode_outDart_symm e (by omega)]; congr 1; omega
      · change dartNode (w := w) (outDart e).symm (w e.1 - 1 - j + 1) = edgeNode (w := w) e j
        rw [dartNode_outDart_symm e (by omega)]; congr 1; omega

private lemma exists_dart_of_adj_inl {G : SimpleGraph V} {w : Sym2 V → ℕ}
    (hw : ∀ e ∈ G.edgeSet, 1 ≤ w e) {u : V} {y : WeightedSubdivideVert G w}
    (h : (G.weightedSubdivide w).Adj (.inl u) y) :
    ∃ d : G.Dart, d.fst = u ∧ dartNode (w := w) d 1 = y := by
  obtain ⟨⟨d, i⟩, hdi⟩ := (subdivideDartEquiv hw).surjective ⟨(.inl u, y), h⟩
  have hfst_eq : dartNode (w := w) d i.1 = .inl u :=
    congrArg (fun x : (G.weightedSubdivide w).Dart ↦ x.fst) hdi
  have hi0 : i.1 = 0 := by
    by_contra hne
    obtain ⟨j, hj⟩ := dartNode_pos_lt_is_inr w d (by omega) i.2
    rw [hj] at hfst_eq; exact Sum.inr_ne_inl hfst_eq
  have hdfst : d.fst = u := by
    rw [hi0, dartNode_zero d (hw d.edge d.edge_mem)] at hfst_eq; exact Sum.inl.inj hfst_eq
  have hsnd_eq : dartNode (w := w) d (i.1 + 1) = y :=
    congrArg (fun x : (G.weightedSubdivide w).Dart ↦ x.snd) hdi
  exact ⟨d, hdfst, by simpa [hi0] using hsnd_eq⟩

private lemma card_sigma_dart_fin_eq_two_mul_sum [Finite V] (G : SimpleGraph V) [Fintype G.edgeSet]
    (f : Sym2 V → ℕ) :
    Nat.card (Σ d : G.Dart, Fin (f d.edge)) = 2 * ∑ e : G.edgeSet, f e.1 := by
  cases nonempty_fintype V
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp only [Fintype.card_fin]
  have h1 : ∑ d : G.Dart, f d.edge =
      ∑ e ∈ G.edgeFinset, (Finset.univ.filter fun d : G.Dart ↦ d.edge = e).card * f e := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun d : G.Dart ↦ d.edge) (t := G.edgeFinset)
      (fun d _ ↦ mem_edgeFinset.mpr d.edge_mem)]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [Finset.sum_congr rfl (fun d hd ↦ by rw [(Finset.mem_filter.mp hd).2]), Finset.sum_const,
      smul_eq_mul]
  have hcard2 : ∀ e ∈ G.edgeFinset,
      (Finset.univ.filter fun d : G.Dart ↦ d.edge = e).card = 2 := by
    intro e he
    let d₀ : G.Dart := outDart ⟨e, mem_edgeFinset.mp he⟩
    have hd₀ : d₀.edge = e := outDart_edge ⟨e, mem_edgeFinset.mp he⟩
    have hset : (Finset.univ.filter fun d : G.Dart ↦ d.edge = e) = {d₀, d₀.symm} := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, ← hd₀, dart_edge_eq_iff]
    rw [hset, Finset.card_pair d₀.symm_ne.symm]
  have h2 : ∑ e ∈ G.edgeFinset, 2 * f e = 2 * ∑ e : G.edgeSet, f e.1 := by
    rw [← Finset.mul_sum]; congr 1
    exact Finset.sum_bij (fun e he ↦ (⟨e, mem_edgeFinset.mp he⟩ : G.edgeSet))
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun ⟨e, he⟩ _ ↦ ⟨e, mem_edgeFinset.mpr he, rfl⟩) (fun _ _ ↦ rfl)
  calc
    ∑ d : G.Dart, f d.edge
      = ∑ e ∈ G.edgeFinset, (Finset.univ.filter fun d : G.Dart ↦ d.edge = e).card * f e := h1
    _ = ∑ e ∈ G.edgeFinset, 2 * f e := Finset.sum_congr rfl fun e he ↦ by rw [hcard2 e he]
    _ = 2 * ∑ e : G.edgeSet, f e.1 := h2

/-- Vertex count of `WeightedSubdivideVert G w`:
`Nat.card (WeightedSubdivideVert G w) = Nat.card V + ∑ e : G.edgeSet, (w e.1 - 1)`. -/
theorem card_weightedSubdivideVert [Finite V] (G : SimpleGraph V) [Fintype G.edgeSet]
    (w : Sym2 V → ℕ) :
    Nat.card (WeightedSubdivideVert G w) = Nat.card V + ∑ e : G.edgeSet, (w e.1 - 1) := by
  cases nonempty_fintype V
  rw [Nat.card_eq_fintype_card, Fintype.card_sum, Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp only [Fintype.card_fin]

/-- Edge count of `G.weightedSubdivide w`: when every edge `e ∈ G.edgeSet` satisfies `1 ≤ w e`,
`(G.weightedSubdivide w).edgeSet.ncard = ∑ e : G.edgeSet, w e.1`. -/
theorem ncard_edgeSet_weightedSubdivide [Finite V] {G : SimpleGraph V} [Fintype G.edgeSet]
    {w : Sym2 V → ℕ} (hw : ∀ e ∈ G.edgeSet, 1 ≤ w e) :
    (G.weightedSubdivide w).edgeSet.ncard = ∑ e : G.edgeSet, w e.1 := by
  have hfin : Finite (WeightedSubdivideVert G w) := by cases nonempty_fintype V; infer_instance
  cases nonempty_fintype (WeightedSubdivideVert G w)
  classical
  have hdart : Nat.card (G.weightedSubdivide w).Dart =
      2 * (G.weightedSubdivide w).edgeSet.ncard := by
    rw [Nat.card_eq_fintype_card, ← (G.weightedSubdivide w).coe_edgeFinset, Set.ncard_coe_finset]
    exact (G.weightedSubdivide w).dart_card_eq_twice_card_edges
  have heq : Nat.card (G.weightedSubdivide w).Dart = 2 * ∑ e : G.edgeSet, w e.1 := by
    rw [← Nat.card_congr (subdivideDartEquiv hw), card_sigma_dart_fin_eq_two_mul_sum G w]
  omega

/-- Original vertices keep their exact degree under `G.weightedSubdivide w` whenever every edge
has positive weight `1 ≤ w e`. -/
theorem degree_weightedSubdivide_inl {G : SimpleGraph V} {w : Sym2 V → ℕ}
    (hw : ∀ e ∈ G.edgeSet, 1 ≤ w e) (v : V) [Fintype (G.neighborSet v)]
    [Fintype ((G.weightedSubdivide w).neighborSet (.inl v))] :
    (G.weightedSubdivide w).degree (.inl v) = G.degree v := by
  classical
  rw [← card_neighborSet_eq_degree, ← card_neighborSet_eq_degree]
  let ψ : G.neighborSet v → (G.weightedSubdivide w).neighborSet (.inl v) := fun u ↦
    let d : G.Dart := ⟨(v, u.1), u.2⟩
    ⟨dartNode (w := w) d 1, by
      have h0 : dartNode (w := w) d 0 = .inl v := dartNode_zero d (hw d.edge d.edge_mem)
      rw [mem_neighborSet, ← h0]; exact adj_dartNode_succ d (hw d.edge d.edge_mem)⟩
  have hinj : Function.Injective ψ := by
    rintro ⟨u₁, h₁⟩ ⟨u₂, h₂⟩ hEq
    let d₁ : G.Dart := ⟨(v, u₁), h₁⟩; let d₂ : G.Dart := ⟨(v, u₂), h₂⟩
    have hd_eq : subdivideDartEquiv hw ⟨d₁, ⟨0, hw d₁.edge d₁.edge_mem⟩⟩ =
        subdivideDartEquiv hw ⟨d₂, ⟨0, hw d₂.edge d₂.edge_mem⟩⟩ := by
      ext
      · change dartNode (w := w) d₁ 0 = dartNode (w := w) d₂ 0
        rw [dartNode_zero d₁ (hw d₁.edge d₁.edge_mem), dartNode_zero d₂ (hw d₂.edge d₂.edge_mem)]
      · exact congrArg Subtype.val hEq
    exact Subtype.ext (congrArg (fun d : G.Dart ↦ d.snd)
      (congrArg Sigma.fst ((subdivideDartEquiv hw).injective hd_eq)))
  have hsurj : Function.Surjective ψ := by
    rintro ⟨y, hy⟩
    obtain ⟨d, hdfst, hy1⟩ := exists_dart_of_adj_inl hw hy
    refine ⟨⟨d.snd, by rw [mem_neighborSet, ← hdfst]; exact d.adj⟩, Subtype.ext ?_⟩
    have hd_mk : (⟨(v, d.snd), hdfst ▸ d.adj⟩ : G.Dart) = d := by ext <;> simp [hdfst]
    change dartNode (w := w) ⟨(v, d.snd), hdfst ▸ d.adj⟩ 1 = y
    rw [hd_mk]; exact hy1
  exact (Fintype.card_congr (Equiv.ofBijective ψ ⟨hinj, hsurj⟩)).symm

/-- Every internal subdivision vertex `Sum.inr p` in `G.weightedSubdivide w` has degree `2`. -/
theorem degree_weightedSubdivide_inr {G : SimpleGraph V} {w : Sym2 V → ℕ}
    (p : Σ e : G.edgeSet, Fin (w e.1 - 1))
    [Fintype ((G.weightedSubdivide w).neighborSet (.inr p))] :
    (G.weightedSubdivide w).degree (.inr p) = 2 := by
  classical
  rw [← card_neighborSet_eq_degree]
  rcases p with ⟨e, i⟩
  let a : WeightedSubdivideVert G w := edgeNode (w := w) e i.1
  let b : WeightedSubdivideVert G w := edgeNode (w := w) e (i.1 + 2)
  have hmid : edgeNode (w := w) e (i.1 + 1) = .inr ⟨e, i⟩ := by
    rw [edgeNode_pos_lt e (by omega) (by omega)]; simp
  have hadj_a : (G.weightedSubdivide w).Adj (.inr ⟨e, i⟩) a := by
    rw [← hmid]; exact (adj_edgeNode_succ e (by omega)).symm
  have hadj_b : (G.weightedSubdivide w).Adj (.inr ⟨e, i⟩) b := by
    rw [← hmid]; exact adj_edgeNode_succ e (by omega)
  have hab_ne : a ≠ b := fun h ↦ by have := edgeNode_injOn e (by omega) (by omega) h; omega
  have hset : (G.weightedSubdivide w).neighborSet (.inr ⟨e, i⟩) = {a, b} := by
    ext y; simp only [mem_neighborSet, mem_insert_iff, mem_singleton_iff]
    refine ⟨fun hy ↦ ?_, fun hy ↦ hy.elim (fun h ↦ h ▸ hadj_a) (fun h ↦ h ▸ hadj_b)⟩
    rw [← hmid] at hy; simpa [a, b] using adj_edgeNode_cases e (by omega) (by omega) hy
  have hcard : ((G.weightedSubdivide w).neighborSet (.inr ⟨e, i⟩)).ncard = 2 := by
    rw [hset, Set.ncard_pair hab_ne]
  rwa [Set.ncard_eq_toFinset_card', Set.toFinset_card] at hcard

private lemma reachable_edgeNode_zero {G : SimpleGraph V} {w : Sym2 V → ℕ} (e : G.edgeSet) :
    ∀ k : ℕ, k ≤ w e.1 →
      (G.weightedSubdivide w).Reachable (.inl e.1.out.1) (edgeNode (w := w) e k)
  | 0, _ => Reachable.refl _
  | k + 1, hk =>
    (reachable_edgeNode_zero e k (by omega)).trans (adj_edgeNode_succ e (by omega)).reachable

/-- Connectivity is preserved under `G.weightedSubdivide w` whenever every edge `e ∈ G.edgeSet`
has positive weight `1 ≤ w e`. -/
theorem Connected.weightedSubdivide {G : SimpleGraph V} {w : Sym2 V → ℕ}
    (hconn : G.Connected) (hw : ∀ e ∈ G.edgeSet, 1 ≤ w e) :
    (G.weightedSubdivide w).Connected := by
  have hreach_adj : ∀ {u v : V}, G.Adj u v →
      (G.weightedSubdivide w).Reachable (.inl u) (.inl v) := by
    intro u v huv; let d : G.Dart := ⟨(u, v), huv⟩
    have hr := reachable_edgeNode_zero (w := w) ⟨d.edge, d.edge_mem⟩ (w d.edge) le_rfl
    rw [edgeNode_last ⟨d.edge, d.edge_mem⟩ (hw d.edge d.edge_mem)] at hr
    rcases dart_out_cases d with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rwa [← h1, ← h2] at hr
    · rw [← h1, ← h2] at hr; exact hr.symm
  have hreach_inl : ∀ u v : V, (G.weightedSubdivide w).Reachable (.inl u) (.inl v) := by
    intro u v; obtain ⟨p⟩ := hconn.preconnected u v
    induction p with
    | nil => exact Reachable.refl _
    | cons hadj _ ih => exact (hreach_adj hadj).trans ih
  have hto_inl : ∀ x : WeightedSubdivideVert G w,
      ∃ u : V, (G.weightedSubdivide w).Reachable x (.inl u) := by
    rintro (u | ⟨e, i⟩)
    · exact ⟨u, Reachable.refl _⟩
    · refine ⟨e.1.out.1, ?_⟩
      have hr := reachable_edgeNode_zero (w := w) e (i.1 + 1) (by omega)
      rw [edgeNode_pos_lt e (by omega) (by omega)] at hr
      have hi : (⟨i.1 + 1 - 1, by omega⟩ : Fin (w e.1 - 1)) = i := Fin.ext (by simp)
      rw [hi] at hr; exact hr.symm
  have _ : Nonempty (WeightedSubdivideVert G w) := ⟨.inl hconn.nonempty.some⟩
  refine SimpleGraph.Connected.mk fun x y ↦ ?_
  obtain ⟨u, hxu⟩ := hto_inl x; obtain ⟨v, hyv⟩ := hto_inl y
  exact hxu.trans ((hreach_inl u v).trans hyv.symm)

private def subdivideModelRev {G : SimpleGraph V} {w : Sym2 V → ℕ} :
    Equiv.Perm (Σ d : G.Dart, Fin (w d.edge)) where
  toFun := fun ⟨d, i⟩ ↦ ⟨d.symm, ⟨w d.edge - 1 - i.1, by rw [Dart.edge_symm]; omega⟩⟩
  invFun := fun ⟨d, i⟩ ↦ ⟨d.symm, ⟨w d.edge - 1 - i.1, by rw [Dart.edge_symm]; omega⟩⟩
  left_inv := fun ⟨d, i⟩ ↦
    sigma_dart_fin_ext d.symm_symm (by dsimp; rw [Dart.edge_symm]; omega)
  right_inv := fun ⟨d, i⟩ ↦
    sigma_dart_fin_ext d.symm_symm (by dsimp; rw [Dart.edge_symm]; omega)

private def subdivideModelRotFun {G : SimpleGraph V} {w : Sym2 V → ℕ} (σ : Equiv.Perm G.Dart)
    (hw : ∀ e ∈ G.edgeSet, 1 ≤ w e) (x : Σ d : G.Dart, Fin (w d.edge)) :
    Σ d : G.Dart, Fin (w d.edge) :=
  if h : x.2.1 = 0 then ⟨σ x.1, ⟨0, hw (σ x.1).edge (σ x.1).edge_mem⟩⟩
  else ⟨x.1.symm, ⟨w x.1.edge - x.2.1, by rw [Dart.edge_symm]; have := x.2.2; omega⟩⟩

private lemma subdivideModelRotFun_zero {G : SimpleGraph V} {w : Sym2 V → ℕ}
    (σ : Equiv.Perm G.Dart) (hw : ∀ e ∈ G.edgeSet, 1 ≤ w e) (d : G.Dart) (i : Fin (w d.edge))
    (hi0 : i.1 = 0) :
    subdivideModelRotFun σ hw ⟨d, i⟩ = ⟨σ d, ⟨0, hw (σ d).edge (σ d).edge_mem⟩⟩ := by
  simp [subdivideModelRotFun, hi0]

private lemma subdivideModelRotFun_ne_zero {G : SimpleGraph V} {w : Sym2 V → ℕ}
    (σ : Equiv.Perm G.Dart) (hw : ∀ e ∈ G.edgeSet, 1 ≤ w e) (d : G.Dart) (i : Fin (w d.edge))
    (hi0 : i.1 ≠ 0) :
    subdivideModelRotFun σ hw ⟨d, i⟩ =
      ⟨d.symm, ⟨w d.edge - i.1, by rw [Dart.edge_symm]; have := i.2; omega⟩⟩ := by
  simp [subdivideModelRotFun, hi0]

private def subdivideModelRot {G : SimpleGraph V} {w : Sym2 V → ℕ} (P : G.PlanarRotation)
    (hw : ∀ e ∈ G.edgeSet, 1 ≤ w e) :
    Equiv.Perm (Σ d : G.Dart, Fin (w d.edge)) where
  toFun := subdivideModelRotFun P.rot hw
  invFun := subdivideModelRotFun P.rot.symm hw
  left_inv := by
    rintro ⟨d, i⟩
    by_cases hi0 : i.1 = 0
    · rw [subdivideModelRotFun_zero _ _ _ _ hi0, subdivideModelRotFun_zero _ _ _ _ rfl]
      exact sigma_dart_fin_ext (P.rot.symm_apply_apply d) hi0.symm
    · have hne : w d.edge - i.1 ≠ 0 := by have := i.2; omega
      rw [subdivideModelRotFun_ne_zero _ _ _ _ hi0, subdivideModelRotFun_ne_zero _ _ _ _ hne]
      exact sigma_dart_fin_ext d.symm_symm (by dsimp; rw [Dart.edge_symm]; have := i.2; omega)
  right_inv := by
    rintro ⟨d, i⟩
    by_cases hi0 : i.1 = 0
    · rw [subdivideModelRotFun_zero _ _ _ _ hi0, subdivideModelRotFun_zero _ _ _ _ rfl]
      exact sigma_dart_fin_ext (P.rot.apply_symm_apply d) hi0.symm
    · have hne : w d.edge - i.1 ≠ 0 := by have := i.2; omega
      rw [subdivideModelRotFun_ne_zero _ _ _ _ hi0, subdivideModelRotFun_ne_zero _ _ _ _ hne]
      exact sigma_dart_fin_ext d.symm_symm (by dsimp; rw [Dart.edge_symm]; have := i.2; omega)

private lemma subdivideModelRot_zpow_zero {G : SimpleGraph V} {w : Sym2 V → ℕ}
    (P : G.PlanarRotation) (hw : ∀ e ∈ G.edgeSet, 1 ≤ w e) (k : ℤ) (d : G.Dart) :
    (subdivideModelRot P hw ^ k) ⟨d, ⟨0, hw d.edge d.edge_mem⟩⟩ =
      ⟨(P.rot ^ k) d, ⟨0, hw ((P.rot ^ k) d).edge ((P.rot ^ k) d).edge_mem⟩⟩ := by
  have hconj : Function.Semiconj
      (fun d' : G.Dart ↦ (⟨d', ⟨0, hw d'.edge d'.edge_mem⟩⟩ : Σ d' : G.Dart, Fin (w d'.edge)))
      P.rot (subdivideModelRot P hw) := fun _ ↦ rfl
  exact (hconj.perm_zpow_right k d).symm

private lemma orbitCount_subdivideModelRot [Finite V] {G : SimpleGraph V} {w : Sym2 V → ℕ}
    [Fintype G.edgeSet] (P : G.PlanarRotation) (hw : ∀ e ∈ G.edgeSet, 1 ≤ w e) :
    TauCeti.orbitCount (subdivideModelRot P hw) =
      TauCeti.orbitCount P.rot + ∑ e : G.edgeSet, (w e.1 - 1) := by
  cases nonempty_fintype V
  classical
  let β := Σ d : G.Dart, Fin (w d.edge - 1)
  let τ : Equiv.Perm β :=
    { toFun := fun ⟨d, j⟩ ↦ ⟨d.symm, ⟨w d.edge - 2 - j.1, by rw [Dart.edge_symm]; omega⟩⟩
      invFun := fun ⟨d, j⟩ ↦ ⟨d.symm, ⟨w d.edge - 2 - j.1, by rw [Dart.edge_symm]; omega⟩⟩
      left_inv := fun ⟨d, j⟩ ↦
        sigma_dart_fin_ext (w := fun e ↦ w e - 1) d.symm_symm
          (by dsimp; rw [Dart.edge_symm]; have := j.2; omega)
      right_inv := fun ⟨d, j⟩ ↦
        sigma_dart_fin_ext (w := fun e ↦ w e - 1) d.symm_symm
          (by dsimp; rw [Dart.edge_symm]; have := j.2; omega) }
  let esplit : (G.Dart ⊕ β) ≃ Σ d : G.Dart, Fin (w d.edge) :=
    { toFun := fun
        | .inl d => ⟨d, ⟨0, hw d.edge d.edge_mem⟩⟩
        | .inr ⟨d, j⟩ => ⟨d, ⟨j.1 + 1, by have := j.2; omega⟩⟩
      invFun := fun ⟨d, i⟩ ↦
        if hi0 : i.1 = 0 then .inl d
        else .inr ⟨d, ⟨i.1 - 1, by have := i.2; omega⟩⟩
      left_inv := by rintro (d | ⟨d, j⟩) <;> simp
      right_inv := by
        rintro ⟨d, i⟩
        by_cases hi0 : i.1 = 0
        · dsimp; simp only [hi0, ↓reduceDIte]; exact sigma_dart_fin_ext rfl hi0.symm
        · dsimp; simp only [hi0, ↓reduceDIte]; exact sigma_dart_fin_ext rfl (by dsimp; omega) }
  have hconj_eq : esplit.permCongr (Equiv.Perm.sumCongr P.rot τ) = subdivideModelRot P hw := by
    apply Equiv.ext; intro x
    obtain ⟨z, rfl⟩ := esplit.surjective x
    rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
    rcases z with d | ⟨d, j⟩
    · rfl
    · have hne : j.1 + 1 ≠ 0 := by omega
      change esplit (.inr (τ ⟨d, j⟩)) = subdivideModelRotFun P.rot hw ⟨d, ⟨j.1 + 1, _⟩⟩
      rw [subdivideModelRotFun_ne_zero _ _ _ _ hne]
      exact sigma_dart_fin_ext rfl (by dsimp [τ, esplit]; have := j.2; omega)
  have hpm_τ : TauCeti.IsPerfectMatching τ := by
    rw [TauCeti.isPerfectMatching_iff]
    exact ⟨τ.left_inv, fun ⟨d, j⟩ hfix ↦ d.symm_ne (congrArg Sigma.fst hfix)⟩
  have hcard_β : Nat.card β = 2 * ∑ e : G.edgeSet, (w e.1 - 1) :=
    card_sigma_dart_fin_eq_two_mul_sum G (fun z ↦ w z - 1)
  have hτ_orb := hpm_τ.two_mul_orbitCount
  rw [← hconj_eq, Equiv.orbitCount_permCongr, Equiv.Perm.orbitCount_sumCongr]
  omega

private lemma orbitCount_subdivideModelFace {G : SimpleGraph V} {w : Sym2 V → ℕ}
    (P : G.PlanarRotation) (hw : ∀ e ∈ G.edgeSet, 1 ≤ w e) :
    TauCeti.orbitCount (subdivideModelRev * subdivideModelRot P hw) =
      TauCeti.orbitCount P.facePerm := by
  let φ : Equiv.Perm (Σ d : G.Dart, Fin (w d.edge)) :=
    subdivideModelRev * subdivideModelRot P hw
  let z0 : G.Dart → Σ d : G.Dart, Fin (w d.edge) := fun d ↦ ⟨d, ⟨0, hw d.edge d.edge_mem⟩⟩
  have hφ_zero : ∀ d : G.Dart,
      φ (z0 d) = ⟨P.facePerm d, ⟨w (P.facePerm d).edge - 1, by
          have := hw (P.facePerm d).edge (P.facePerm d).edge_mem; omega⟩⟩ := fun d ↦
    sigma_dart_fin_ext rfl (by
      dsimp [φ, z0, subdivideModelRev, subdivideModelRot, subdivideModelRotFun]
      rw [Dart.edge_symm])
  have hφ_pos : ∀ (d : G.Dart) (i : Fin (w d.edge)), i.1 ≠ 0 →
      φ ⟨d, i⟩ = ⟨d, ⟨i.1 - 1, by have := i.2; omega⟩⟩ := by
    intro d i hi0
    change subdivideModelRev (subdivideModelRotFun P.rot hw ⟨d, i⟩) = _
    rw [subdivideModelRotFun_ne_zero _ _ _ _ hi0]
    exact sigma_dart_fin_ext d.symm_symm
      (by dsimp [subdivideModelRev]; rw [Dart.edge_symm]; have := i.2; omega)
  have hiter : ∀ (k : ℕ) (d : G.Dart) (hk : k < w d.edge), (φ ^ k) ⟨d, ⟨k, hk⟩⟩ = z0 d := by
    intro k; induction k with
    | zero => intro _ _; rfl
    | succ k ih =>
      intro d hk
      rw [pow_add, pow_one, Equiv.Perm.mul_apply, hφ_pos d ⟨k + 1, hk⟩ (Nat.succ_ne_zero k)]
      exact ih d (Nat.lt_of_succ_lt hk)
  have hsc_to_zero : ∀ x : Σ d : G.Dart, Fin (w d.edge), φ.SameCycle x (z0 x.1) :=
    fun ⟨d, i⟩ ↦ ⟨(i.1 : ℤ), by simpa only [zpow_natCast] using hiter i.1 d i.2⟩
  have hsc_step : ∀ d : G.Dart, φ.SameCycle (z0 d) (z0 (P.facePerm d)) := fun d ↦ by
    have h1 : φ.SameCycle (z0 d) (φ (z0 d)) := ⟨1, by simp⟩
    rw [hφ_zero d] at h1; exact h1.trans (hsc_to_zero _)
  have hsc_iff : ∀ x y : Σ d : G.Dart, Fin (w d.edge),
      φ.SameCycle x y ↔ P.facePerm.SameCycle x.1 y.1 := by
    intro x y; constructor
    · intro hxy
      let π : (Σ d : G.Dart, Fin (w d.edge)) →
          Quotient (Equiv.Perm.SameCycle.setoid P.facePerm) := fun z ↦ ⟦z.1⟧
      have hπ : ∀ z, π (φ z) = π z := by
        rintro ⟨d, i⟩
        by_cases hi0 : i.1 = 0
        · have hz : (⟨d, i⟩ : Σ d : G.Dart, Fin (w d.edge)) = z0 d := sigma_dart_fin_ext rfl hi0
          rw [hz, hφ_zero d]
          exact Quotient.sound ⟨-1, by
            change P.facePerm.symm (P.facePerm d) = d; exact P.facePerm.symm_apply_apply d⟩
        · rw [hφ_pos d i hi0]
      exact Quotient.exact (hxy.apply_eq_of_apply_eq (f := π) hπ)
    · rintro ⟨k, hk⟩
      have hmid_all : ∀ m : ℤ, φ.SameCycle (z0 x.1) (z0 ((P.facePerm ^ m) x.1)) := by
        intro m; induction m using Int.induction_on with
        | zero => exact Equiv.Perm.SameCycle.refl _ _
        | succ m ih =>
          have hmul : P.facePerm ((P.facePerm ^ (m : ℤ)) x.1) = (P.facePerm ^ ((m : ℤ) + 1)) x.1 :=
            by rw [add_comm (m : ℤ) 1, zpow_one_add, Equiv.Perm.mul_apply]
          exact ih.trans (hmul ▸ hsc_step ((P.facePerm ^ (m : ℤ)) x.1))
        | pred m ih =>
          have hmul : P.facePerm ((P.facePerm ^ (-(m : ℤ) - 1)) x.1) =
              (P.facePerm ^ (-(m : ℤ))) x.1 := by
            rw [← Equiv.Perm.mul_apply, ← zpow_one_add]; congr 2; omega
          exact ih.trans (hmul ▸ hsc_step ((P.facePerm ^ (-(m : ℤ) - 1)) x.1)).symm
      exact (hsc_to_zero x).trans ((hk ▸ hmid_all k).trans (hsc_to_zero y).symm)
  let equot : Quotient (Equiv.Perm.SameCycle.setoid φ) ≃
      Quotient (Equiv.Perm.SameCycle.setoid P.facePerm) :=
    { toFun := Quotient.lift (fun x ↦ ⟦x.1⟧) fun x y h ↦ Quotient.sound ((hsc_iff x y).mp h)
      invFun := Quotient.lift (fun d ↦ ⟦z0 d⟧) fun _ _ h ↦ Quotient.sound ((hsc_iff _ _).mpr h)
      left_inv := fun q ↦ Quotient.inductionOn q fun _ ↦
        Quotient.sound ((hsc_iff _ _).mpr (Equiv.Perm.SameCycle.refl _ _))
      right_inv := fun q ↦ Quotient.inductionOn q fun _ ↦ rfl }
  rw [TauCeti.orbitCount_def, TauCeti.orbitCount_def]
  exact Nat.card_congr equot

/-- Canonical lift of a genus-zero rotation system `P : G.PlanarRotation` to the weighted edge
subdivision `G.weightedSubdivide w` whenever every edge `e ∈ G.edgeSet` satisfies `1 ≤ w e`. -/
noncomputable def PlanarRotation.weightedSubdivide [Finite V] {G : SimpleGraph V}
    {w : Sym2 V → ℕ} (P : G.PlanarRotation) (hw : ∀ e ∈ G.edgeSet, 1 ≤ w e) :
    (G.weightedSubdivide w).PlanarRotation := by
  let ed := subdivideDartEquiv hw
  have hrev : ed.permCongr subdivideModelRev = dartRev (G.weightedSubdivide w) := by
    apply Equiv.ext; intro d'
    obtain ⟨⟨d, i⟩, rfl⟩ := ed.surjective d'
    rw [Equiv.permCongr_apply, ed.symm_apply_apply]
    ext
    · change dartNode (w := w) d.symm (w d.edge - 1 - i.1) = dartNode (w := w) d (i.1 + 1)
      rw [dartNode_symm d (by omega)]; congr 1; have := i.2; omega
    · change dartNode (w := w) d.symm (w d.edge - 1 - i.1 + 1) = dartNode (w := w) d i.1
      rw [dartNode_symm d (by have := i.2; omega)]; congr 1; have := i.2; omega
  refine
    { rot := ed.permCongr (subdivideModelRot P hw)
      fst_rot := fun d' ↦ by
        obtain ⟨⟨d, i⟩, rfl⟩ := ed.surjective d'
        rw [Equiv.permCongr_apply, ed.symm_apply_apply]
        by_cases hi0 : i.1 = 0
        · change (ed (subdivideModelRotFun P.rot hw ⟨d, i⟩)).fst = (ed ⟨d, i⟩).fst
          rw [subdivideModelRotFun_zero _ _ _ _ hi0]
          change dartNode (w := w) (P.rot d) 0 = dartNode (w := w) d i.1
          rw [hi0, dartNode_zero (P.rot d) (hw _ (P.rot d).edge_mem),
            dartNode_zero d (hw d.edge d.edge_mem), P.fst_rot]
        · change (ed (subdivideModelRotFun P.rot hw ⟨d, i⟩)).fst = (ed ⟨d, i⟩).fst
          rw [subdivideModelRotFun_ne_zero _ _ _ _ hi0]
          change dartNode (w := w) d.symm (w d.edge - i.1) = dartNode (w := w) d i.1
          rw [dartNode_symm d (by omega)]; congr 1; have := i.2; omega
      sameCycle_of_fst_eq := fun d₁' d₂' hfst ↦ by
        obtain ⟨⟨d₁, i₁⟩, rfl⟩ := ed.surjective d₁'
        obtain ⟨⟨d₂, i₂⟩, rfl⟩ := ed.surjective d₂'
        have hnode : dartNode (w := w) d₁ i₁.1 = dartNode (w := w) d₂ i₂.1 := hfst
        suffices hsc : (subdivideModelRot P hw).SameCycle ⟨d₁, i₁⟩ ⟨d₂, i₂⟩ by
          obtain ⟨k, hk⟩ := hsc; refine ⟨k, ?_⟩
          have hz : ed.permCongr (subdivideModelRot P hw ^ k) =
              (ed.permCongr (subdivideModelRot P hw)) ^ k := by
            simpa only [Equiv.permCongrHom_coe] using
              map_zpow ed.permCongrHom (subdivideModelRot P hw) k
          rw [← hz, Equiv.permCongr_apply, ed.symm_apply_apply, hk]
        by_cases hi₁0 : i₁.1 = 0
        · have hi₂0 : i₂.1 = 0 := by
            by_contra hne; obtain ⟨j₂, hj₂⟩ := dartNode_pos_lt_is_inr w d₂ (by omega) i₂.2
            rw [hi₁0, dartNode_zero d₁ (hw d₁.edge d₁.edge_mem), hj₂] at hnode
            exact Sum.inl_ne_inr hnode
          have hdfst : d₁.fst = d₂.fst := by
            rw [hi₁0, hi₂0, dartNode_zero d₁ (hw d₁.edge d₁.edge_mem),
              dartNode_zero d₂ (hw d₂.edge d₂.edge_mem)] at hnode
            exact Sum.inl.inj hnode
          obtain ⟨k, hk⟩ := P.sameCycle_of_fst_eq d₁ d₂ hdfst
          refine ⟨k, ?_⟩
          have hx1 : (⟨d₁, i₁⟩ : Σ d : G.Dart, Fin (w d.edge)) =
              ⟨d₁, ⟨0, hw d₁.edge d₁.edge_mem⟩⟩ := sigma_dart_fin_ext rfl hi₁0
          have hx2 : (⟨d₂, i₂⟩ : Σ d : G.Dart, Fin (w d.edge)) =
              ⟨d₂, ⟨0, hw d₂.edge d₂.edge_mem⟩⟩ := sigma_dart_fin_ext rfl hi₂0
          rw [hx1, hx2, subdivideModelRot_zpow_zero]; exact sigma_dart_fin_ext hk rfl
        · have hi₂0 : i₂.1 ≠ 0 := by
            intro hz; obtain ⟨j₁, hj₁⟩ := dartNode_pos_lt_is_inr w d₁ (by omega) i₁.2
            rw [hj₁, hz, dartNode_zero d₂ (hw d₂.edge d₂.edge_mem)] at hnode
            exact Sum.inr_ne_inl hnode
          obtain ⟨j₁, hj₁⟩ := dartNode_pos_lt_is_inr w d₁ (by omega) i₁.2
          obtain ⟨j₂, hj₂⟩ := dartNode_pos_lt_is_inr w d₂ (by omega) i₂.2
          have hnode' := hnode; rw [hj₁, hj₂] at hnode'; injection hnode' with hsig
          have hedge_eq : d₁.edge = d₂.edge := congrArg Subtype.val (Sigma.ext_iff.mp hsig).1
          rcases (dart_edge_eq_iff d₁ d₂).mp hedge_eq with rfl | rfl
          · refine ⟨0, ?_⟩; simp only [zpow_zero, Equiv.Perm.one_apply]
            exact sigma_dart_fin_ext rfl (dartNode_injOn d₁ (le_of_lt i₁.2) (le_of_lt i₂.2) hnode)
          · refine ⟨1, ?_⟩; simp only [zpow_one]
            change subdivideModelRotFun P.rot hw ⟨d₂.symm, i₁⟩ = ⟨d₂, i₂⟩
            rw [subdivideModelRotFun_ne_zero _ _ _ _ hi₁0]
            have hle1 : i₁.1 ≤ w d₂.edge := by
              have hi1 := i₁.2
              have he : w d₂.symm.edge = w d₂.edge := congrArg w d₂.edge_symm
              omega
            have hi_eq : w d₂.edge - i₁.1 = i₂.1 :=
              dartNode_injOn d₂ (Nat.sub_le _ _) (le_of_lt i₂.2)
                ((dartNode_symm d₂ hle1).symm.trans hnode)
            have hw_eq : w d₂.symm.edge - i₁.1 = i₂.1 := by
              have he : w d₂.symm.edge = w d₂.edge := congrArg w d₂.edge_symm
              omega
            exact sigma_dart_fin_ext d₂.symm_symm hw_eq
      euler_eq_two := ?_ }
  rw [← hrev, ← Equiv.permCongr_mul, Equiv.orbitCount_permCongr, Equiv.orbitCount_permCongr,
    Equiv.orbitCount_permCongr, ← Nat.card_congr ed]
  cases nonempty_fintype V
  classical
  have hrot_orb := orbitCount_subdivideModelRot P hw
  have hface_orb := orbitCount_subdivideModelFace P hw
  have hpm_rev : TauCeti.IsPerfectMatching (subdivideModelRev (G := G) (w := w)) := by
    rw [TauCeti.isPerfectMatching_iff]
    exact ⟨(subdivideModelRev (G := G) (w := w)).left_inv,
      fun ⟨d, _⟩ hfix ↦ d.symm_ne (congrArg Sigma.fst hfix)⟩
  have hrev_orb := hpm_rev.two_mul_orbitCount
  have hcard_X : Nat.card (Σ d : G.Dart, Fin (w d.edge)) = 2 * ∑ e : G.edgeSet, w e.1 :=
    card_sigma_dart_fin_eq_two_mul_sum G w
  have hpm_G := (dartRev_isPerfectMatching G).two_mul_orbitCount
  have hcard_G : Nat.card G.Dart = 2 * ∑ _e : G.edgeSet, 1 := by
    rw [← Nat.card_congr (Equiv.sigmaUnique G.Dart (fun _ ↦ Fin 1))]
    exact card_sigma_dart_fin_eq_two_mul_sum G (fun _ ↦ 1)
  have hsum_w : ∑ e : G.edgeSet, (w e.1 - 1) + ∑ _e : G.edgeSet, 1 = ∑ e : G.edgeSet, w e.1 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun e _ ↦ by have := hw e.1 e.2; omega
  have heu : (TauCeti.orbitCount P.rot : ℤ) + TauCeti.orbitCount (dartRev G) +
      TauCeti.orbitCount P.facePerm = (Nat.card G.Dart : ℤ) + 2 := P.euler_eq_two
  rw [hrot_orb, hface_orb, Nat.cast_add]
  omega

/-- Every connected finite graph admitting a `PlanarRotation` (with at least one edge) has a
topologically planar weighted edge subdivision for all positive weights `1 ≤ w e`. -/
theorem PlanarRotation.isTopologicallyPlanar_weightedSubdivide [Finite V] {G : SimpleGraph V}
    {w : Sym2 V → ℕ} (P : G.PlanarRotation) (hconn : G.Connected) (hne : Nonempty G.Dart)
    (hw : ∀ e ∈ G.edgeSet, 1 ≤ w e) :
    (G.weightedSubdivide w).IsTopologicallyPlanar := by
  have hfin : Finite (WeightedSubdivideVert G w) := by cases nonempty_fintype V; infer_instance
  obtain ⟨d₀⟩ := hne
  have hne' : Nonempty (G.weightedSubdivide w).Dart :=
    ⟨subdivideDartEquiv hw ⟨d₀, ⟨0, hw d₀.edge d₀.edge_mem⟩⟩⟩
  exact (isTopologicallyPlanar_iff_isWagnerPlanar (G.weightedSubdivide w)).mpr
    ((P.weightedSubdivide hw).isWagnerPlanar (hconn.weightedSubdivide hw) hne')

/-! ### Weighted Cycle-Length and Girth Correspondence -/

private lemma walk_support_eq_cons {W : Type*} {H : SimpleGraph W} {a b : W} (q : H.Walk a b) :
    q.support = a :: q.support.tail := by
  cases q <;> rfl

private lemma support_tail_append {W : Type*} {H : SimpleGraph W} {a b c : W}
    (p : H.Walk a b) (q : H.Walk b c) :
    (p.append q).support.tail = p.support.tail ++ q.support.tail := by
  cases p <;> simp [Walk.support_append]

private noncomputable def dartWalkTo {G : SimpleGraph V} {w : Sym2 V → ℕ} (d : G.Dart) :
    ∀ (k : ℕ), k ≤ w d.edge →
      (G.weightedSubdivide w).Walk (dartNode (w := w) d (w d.edge - k))
        (dartNode (w := w) d (w d.edge))
  | 0, _ => .nil
  | k + 1, hk =>
    have hadj : (G.weightedSubdivide w).Adj (dartNode (w := w) d (w d.edge - (k + 1)))
        (dartNode (w := w) d (w d.edge - k)) := by
      have hstep : w d.edge - (k + 1) + 1 = w d.edge - k := by omega
      rw [← hstep]; exact adj_dartNode_succ d (by omega)
    .cons hadj (dartWalkTo d k (by omega))

private lemma dartWalkTo_length {G : SimpleGraph V} {w : Sym2 V → ℕ} (d : G.Dart) :
    ∀ (k : ℕ) (hk : k ≤ w d.edge), (dartWalkTo (w := w) d k hk).length = k
  | 0, _ => rfl
  | k + 1, hk => by simp [dartWalkTo, dartWalkTo_length (w := w) d k (by omega)]

private lemma mem_support_dartWalkTo {G : SimpleGraph V} {w : Sym2 V → ℕ} (d : G.Dart) :
    ∀ (k : ℕ) (hk : k ≤ w d.edge) {x : WeightedSubdivideVert G w},
      x ∈ (dartWalkTo (w := w) d k hk).support →
        ∃ j, w d.edge - k ≤ j ∧ j ≤ w d.edge ∧ x = dartNode (w := w) d j
  | 0, _, _, hx => by
    simp only [dartWalkTo, Walk.support_nil, List.mem_singleton] at hx
    exact ⟨w d.edge, by omega, le_rfl, hx⟩
  | k + 1, hk, _, hx => by
    simp only [dartWalkTo, Walk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact ⟨w d.edge - (k + 1), le_rfl, Nat.sub_le _ _, rfl⟩
    · obtain ⟨j, hj1, hj2, rfl⟩ := mem_support_dartWalkTo d k (by omega) hx
      exact ⟨j, by omega, hj2, rfl⟩

private lemma nodup_support_dartWalkTo {G : SimpleGraph V} {w : Sym2 V → ℕ} (d : G.Dart) :
    ∀ (k : ℕ) (hk : k ≤ w d.edge), (dartWalkTo (w := w) d k hk).support.Nodup
  | 0, _ => List.nodup_singleton _
  | k + 1, hk => by
    simp only [dartWalkTo, Walk.support_cons, List.nodup_cons]
    refine ⟨fun hmem ↦ ?_, nodup_support_dartWalkTo d k (by omega)⟩
    obtain ⟨j, hj1, hj2, heq⟩ := mem_support_dartWalkTo d k (by omega) hmem
    have := dartNode_injOn d (Nat.sub_le _ _) hj2 heq; omega

private noncomputable def dartWalk {G : SimpleGraph V} {w : Sym2 V → ℕ}
    (hw : ∀ e ∈ G.edgeSet, 1 ≤ w e) (d : G.Dart) :
    (G.weightedSubdivide w).Walk (.inl d.fst) (.inl d.snd) :=
  (dartWalkTo (w := w) d (w d.edge) le_rfl).copy
    (by rw [Nat.sub_self, dartNode_zero d (hw d.edge d.edge_mem)])
    (dartNode_last d (hw d.edge d.edge_mem))

private lemma mem_support_tail_dartWalkTo {G : SimpleGraph V} {w : Sym2 V → ℕ} (d : G.Dart) :
    ∀ (k : ℕ) (hk : k ≤ w d.edge) {x : WeightedSubdivideVert G w},
      x ∈ (dartWalkTo (w := w) d k hk).support.tail →
        ∃ j, w d.edge - k < j ∧ j ≤ w d.edge ∧ x = dartNode (w := w) d j
  | 0, _, _, hx => by simp [dartWalkTo] at hx
  | k + 1, hk, _, hx => by
    simp only [dartWalkTo, Walk.support_cons, List.tail_cons] at hx
    obtain ⟨j, hj1, hj2, rfl⟩ := mem_support_dartWalkTo d k (by omega) hx
    exact ⟨j, by omega, hj2, rfl⟩

private lemma mem_support_tail_dartWalk {G : SimpleGraph V} {w : Sym2 V → ℕ}
    (hw : ∀ e ∈ G.edgeSet, 1 ≤ w e) (d : G.Dart) {x : WeightedSubdivideVert G w}
    (hx : x ∈ (dartWalk hw d).support.tail) :
    x = .inl d.snd ∨ ∃ i : Fin (w d.edge - 1), x = .inr ⟨⟨d.edge, d.edge_mem⟩, i⟩ := by
  rw [dartWalk, Walk.support_copy] at hx
  obtain ⟨j, hj1, hj2, rfl⟩ := mem_support_tail_dartWalkTo d (w d.edge) le_rfl hx
  rw [Nat.sub_self] at hj1
  by_cases hlast : j = w d.edge
  · left; rw [hlast, dartNode_last d (hw d.edge d.edge_mem)]
  · right; exact dartNode_pos_lt_is_inr w d hj1 (by omega)

private noncomputable def subdivideWalk {G : SimpleGraph V} {w : Sym2 V → ℕ}
    (hw : ∀ e ∈ G.edgeSet, 1 ≤ w e) :
    ∀ {u v : V}, G.Walk u v → (G.weightedSubdivide w).Walk (.inl u) (.inl v)
  | _, _, .nil => .nil
  | u, _, .cons h p => (dartWalk hw ⟨(u, _), h⟩).append (subdivideWalk hw p)

private lemma subdivideWalk_length {G : SimpleGraph V} {w : Sym2 V → ℕ}
    (hw : ∀ e ∈ G.edgeSet, 1 ≤ w e) :
    ∀ {u v : V} (p : G.Walk u v), (subdivideWalk hw p).length = (p.edges.map w).sum
  | _, _, .nil => rfl
  | _, _, .cons h q => by
    simp only [subdivideWalk, Walk.length_append, Walk.edges_cons, List.map_cons, List.sum_cons,
      subdivideWalk_length hw q]
    rw [dartWalk, Walk.length_copy, dartWalkTo_length]
    rfl

private lemma inl_mem_support_tail_subdivideWalk {G : SimpleGraph V} {w : Sym2 V → ℕ}
    (hw : ∀ e ∈ G.edgeSet, 1 ≤ w e) :
    ∀ {u v : V} (p : G.Walk u v) {z : V},
      .inl z ∈ (subdivideWalk hw p).support.tail → z ∈ p.support.tail
  | _, _, .nil, _, hx => by simp [subdivideWalk] at hx
  | _, _, .cons h q, z, hx => by
    rw [subdivideWalk, support_tail_append, List.mem_append] at hx
    rcases hx with h1 | h2
    · rcases mem_support_tail_dartWalk hw _ h1 with heq | ⟨_, heq⟩
      · cases Sum.inl.inj heq; exact q.start_mem_support
      · exact (Sum.inl_ne_inr heq).elim
    · exact List.mem_of_mem_tail (inl_mem_support_tail_subdivideWalk hw q h2)

private lemma inr_mem_support_tail_subdivideWalk {G : SimpleGraph V} {w : Sym2 V → ℕ}
    (hw : ∀ e ∈ G.edgeSet, 1 ≤ w e) :
    ∀ {u v : V} (p : G.Walk u v) {e : G.edgeSet} {i : Fin (w e.1 - 1)},
      .inr ⟨e, i⟩ ∈ (subdivideWalk hw p).support.tail → e.1 ∈ p.edges
  | _, _, .nil, _, _, hx => by simp [subdivideWalk] at hx
  | _, _, .cons h q, e, i, hx => by
    rw [subdivideWalk, support_tail_append, List.mem_append] at hx
    rcases hx with h1 | h2
    · rcases mem_support_tail_dartWalk hw _ h1 with heq | ⟨_, heq⟩
      · exact (Sum.inr_ne_inl heq).elim
      · injection heq with hsig
        rw [Walk.edges_cons, List.mem_cons]
        exact Or.inl (congrArg Subtype.val (Sigma.ext_iff.mp hsig).1)
    · rw [Walk.edges_cons, List.mem_cons]
      exact Or.inr (inr_mem_support_tail_subdivideWalk hw q h2)

private lemma nodup_support_tail_subdivideWalk {G : SimpleGraph V} {w : Sym2 V → ℕ}
    (hw : ∀ e ∈ G.edgeSet, 1 ≤ w e) :
    ∀ {u v : V} {p : G.Walk u v}, p.support.tail.Nodup → p.edges.Nodup →
      (subdivideWalk hw p).support.tail.Nodup
  | _, _, .nil, _, _ => List.nodup_nil
  | u, _, .cons h q, hsupp, hedges => by
    rw [Walk.support_cons, List.tail_cons, walk_support_eq_cons q, List.nodup_cons] at hsupp
    rw [Walk.edges_cons, List.nodup_cons] at hedges
    rw [subdivideWalk, support_tail_append, List.nodup_append]
    have hd_nodup : (dartWalk hw ⟨(u, _), h⟩).support.tail.Nodup := by
      have hsup : (dartWalk hw ⟨(u, _), h⟩).support.Nodup := by
        rw [dartWalk, Walk.support_copy]
        exact nodup_support_dartWalkTo _ _ le_rfl
      exact hsup.sublist (List.tail_sublist _)
    refine ⟨hd_nodup, nodup_support_tail_subdivideWalk hw hsupp.2 hedges.2, ?_⟩
    intro x hx1 y hy2 hxy; subst hxy
    rcases mem_support_tail_dartWalk hw _ hx1 with rfl | ⟨_, rfl⟩
    · exact hsupp.1 (inl_mem_support_tail_subdivideWalk hw q hy2)
    · exact hedges.1 (inr_mem_support_tail_subdivideWalk hw q hy2)

private lemma length_le_sum_map_weights {G : SimpleGraph V} {w : Sym2 V → ℕ}
    (hw : ∀ e ∈ G.edgeSet, 1 ≤ w e) {u v : V} (p : G.Walk u v) :
    p.length ≤ (p.edges.map w).sum := by
  induction p with
  | nil => simp
  | cons h _ ih =>
    have h1 : 1 ≤ w s(_, _) := hw _ h
    simp only [Walk.length_cons, Walk.edges_cons, List.map_cons, List.sum_cons]; omega

/-- Forward cycle-length correspondence: every cycle `c` in `G` lifts to a cycle of length
`(c.edges.map w).sum` in `G.weightedSubdivide w` whenever all edge weights satisfy `1 ≤ w e`. -/
theorem HasCycleOfLength.weightedSubdivide_of_cycle {G : SimpleGraph V} {w : Sym2 V → ℕ}
    (hw : ∀ e ∈ G.edgeSet, 1 ≤ w e) {v : V} {c : G.Walk v v} (hc : c.IsCycle) :
    (G.weightedSubdivide w).HasCycleOfLength (c.edges.map w).sum := by
  refine ⟨.inl v, subdivideWalk hw c, ?_, subdivideWalk_length hw c⟩
  rw [Walk.isCycle_iff_isPath_tail_and_le_length]
  have hlen3 : 3 ≤ (subdivideWalk hw c).length := by
    rw [subdivideWalk_length]
    exact hc.three_le_length.trans (length_le_sum_map_weights hw c)
  have hnodup : (subdivideWalk hw c).support.tail.Nodup :=
    nodup_support_tail_subdivideWalk hw hc.support_nodup hc.edges_nodup
  refine ⟨?_, hlen3⟩
  cases hsw : subdivideWalk hw c with
  | nil => rw [hsw] at hlen3; simp at hlen3
  | cons hadj r =>
    rw [hsw, Walk.support_cons, List.tail_cons] at hnodup
    simpa [Walk.isPath_def] using hnodup

private lemma exists_inl_mem_support_of_isCycle {G : SimpleGraph V} {w : Sym2 V → ℕ}
    {x : WeightedSubdivideVert G w} {c' : (G.weightedSubdivide w).Walk x x} (hc' : c'.IsCycle) :
    ∃ v : V, Sum.inl v ∈ c'.support := by
  classical
  by_contra hno; push Not at hno
  let idx : WeightedSubdivideVert G w → ℕ | .inl _ => 0 | .inr p => p.2.1
  have hne_fin : c'.support.toFinset.Nonempty := ⟨x, List.mem_toFinset.mpr c'.start_mem_support⟩
  obtain ⟨y₀, hy₀_fin, hy₀_min⟩ := Finset.exists_min_image c'.support.toFinset idx hne_fin
  have hy₀_mem : y₀ ∈ c'.support := List.mem_toFinset.mp hy₀_fin
  rcases y₀ with v | ⟨e, i⟩
  · exact hno v hy₀_mem
  · let c₁ := c'.rotate (.inr ⟨e, i⟩) hy₀_mem
    have hc₁ : c₁.IsCycle := hc'.rotate hy₀_mem
    have hlen3 : 3 ≤ c₁.length := hc₁.three_le_length
    let a := c₁.getVert 1; let b := c₁.getVert (c₁.length - 1)
    have ha_mem : a ∈ c'.support :=
      (c'.mem_support_rotate_iff _ hy₀_mem).mp (c₁.getVert_mem_support 1)
    have hb_mem : b ∈ c'.support :=
      (c'.mem_support_rotate_iff _ hy₀_mem).mp (c₁.getVert_mem_support (c₁.length - 1))
    have hadj_a : (G.weightedSubdivide w).Adj (.inr ⟨e, i⟩) a := by
      simpa [a] using c₁.adj_getVert_succ (i := 0) (by omega)
    have hadj_b : (G.weightedSubdivide w).Adj (.inr ⟨e, i⟩) b := by
      have hba := c₁.adj_getVert_succ (i := c₁.length - 1) (by omega)
      rw [Nat.sub_add_cancel (by omega), Walk.getVert_length] at hba
      exact hba.symm
    rcases ha_eq : a with va | ⟨ea, ia⟩
    · exact hno va (ha_eq ▸ ha_mem)
    rcases hb_eq : b with vb | ⟨eb, ib⟩
    · exact hno vb (hb_eq ▸ hb_mem)
    have hmin_a : i.1 ≤ ia.1 := by simpa [idx, ha_eq] using hy₀_min a (List.mem_toFinset.mpr ha_mem)
    have hmin_b : i.1 ≤ ib.1 := by simpa [idx, hb_eq] using hy₀_min b (List.mem_toFinset.mpr hb_mem)
    rw [ha_eq] at hadj_a; rw [hb_eq] at hadj_b
    obtain ⟨rfl, ha_step⟩ := weightedSubdivide_adj_inr_inr.mp hadj_a
    obtain ⟨rfl, hb_step⟩ := weightedSubdivide_adj_inr_inr.mp hadj_b
    have hab : a = b := by rw [ha_eq, hb_eq]; congr 2; exact Fin.ext (by omega)
    have h1 := hc₁.getVert_injOn' (x₁ := 1) (x₂ := c₁.length - 1)
      (by simp; omega) (by simp) hab
    omega

private lemma drop_dart_of_isTrail {G : SimpleGraph V} {w : Sym2 V → ℕ}
    (hw : ∀ e ∈ G.edgeSet, 1 ≤ w e) (d : G.Dart) (v : V) :
    ∀ (m k : ℕ) (hkm : k + 1 + m = w d.edge)
      (r : (G.weightedSubdivide w).Walk (dartNode (w := w) d (k + 1)) (.inl v)),
      (Walk.cons (adj_dartNode_succ d (by omega)) r).IsTrail →
      ∃ (r' : (G.weightedSubdivide w).Walk (.inl d.snd) (.inl v))
        (L : List (Sym2 (WeightedSubdivideVert G w))),
        r.edges = L ++ r'.edges ∧
        r.length = m + r'.length ∧
        List.Sublist r'.support r.support ∧
        ∀ j, k + 1 ≤ j → j < w d.edge →
          s(dartNode (w := w) d j, dartNode (w := w) d (j + 1)) ∈ L
  | 0, k, hkm, r, _ => by
    have hkw : k + 1 = w d.edge := by omega
    refine ⟨r.copy (by rw [hkw, dartNode_last d (hw d.edge d.edge_mem)]) rfl, [], by simp,
      by simp, by simp, fun _ _ _ ↦ by omega⟩
  | m + 1, k, hkm, r, htr => by
    have hk_lt : k + 1 < w d.edge := by omega
    have hnot_nil : ∀ {a b : WeightedSubdivideVert G w} (r₀ : (G.weightedSubdivide w).Walk a b)
        (ha : a = dartNode (w := w) d (k + 1)) (hb : b = .inl v),
        ∃ (y : WeightedSubdivideVert G w)
          (h₂ : (G.weightedSubdivide w).Adj (dartNode (w := w) d (k + 1)) y)
          (r₁ : (G.weightedSubdivide w).Walk y (.inl v)),
          r₀.copy ha hb = .cons h₂ r₁ := by
      intro a b r₀ ha hb
      cases r₀ with
      | nil =>
        obtain ⟨_, hj⟩ := dartNode_pos_lt_is_inr w d (by omega) hk_lt
        exact (Sum.inr_ne_inl (hj.symm.trans (ha.symm.trans hb))).elim
      | @cons _ y _ h₂ r₁ =>
        subst ha; subst hb
        exact ⟨y, h₂, r₁, rfl⟩
    obtain ⟨y, h₂, r₁, hr_eq⟩ := hnot_nil r rfl rfl
    rw [Walk.copy_rfl_rfl] at hr_eq
    subst hr_eq
    have hnodup := htr.edges_nodup
    rw [Walk.edges_cons, Walk.edges_cons, List.nodup_cons] at hnodup
    have hne_edge : s(dartNode (w := w) d k, dartNode (w := w) d (k + 1)) ≠
        s(dartNode (w := w) d (k + 1), y) := fun heq ↦ hnodup.1 (List.mem_cons.mpr (Or.inl heq))
    have hy_eq : y = dartNode (w := w) d (k + 2) := by
      rcases adj_dartNode_cases d (by omega) hk_lt h₂ with hy1 | hy2
      · exfalso; apply hne_edge; rw [hy1, Nat.add_sub_cancel, Sym2.eq_swap]
      · exact hy2
    subst hy_eq
    have htr₁ : (Walk.cons (adj_dartNode_succ d (j := k + 1) (by omega)) r₁).IsTrail :=
      ⟨by rw [Walk.edges_cons]; exact hnodup.2⟩
    obtain ⟨r', L₁, hedges₁, hlen₁, hsub₁, hmem₁⟩ :=
      drop_dart_of_isTrail hw d v m (k + 1) (by omega) r₁ htr₁
    refine ⟨r', s(dartNode (w := w) d (k + 1), dartNode (w := w) d (k + 2)) :: L₁,
      by simp [hedges₁], by simp only [Walk.length_cons, hlen₁]; omega,
      hsub₁.trans (List.sublist_cons_self _ _), fun j hj1 hj2 ↦ ?_⟩
    rw [List.mem_cons]
    by_cases hjk : j = k + 1
    · exact Or.inl (by subst hjk; rfl)
    · exact Or.inr (hmem₁ j (by omega) hj2)

private lemma firstEdge_mem_of_forall_dart_edges {G : SimpleGraph V} {w : Sym2 V → ℕ}
    (d : G.Dart) (hw : 1 ≤ w d.edge) {L : List (Sym2 (WeightedSubdivideVert G w))}
    (hL : ∀ j < w d.edge, s(dartNode (w := w) d j, dartNode (w := w) d (j + 1)) ∈ L) :
    s(edgeNode (w := w) ⟨d.edge, d.edge_mem⟩ 0, edgeNode (w := w) ⟨d.edge, d.edge_mem⟩ 1) ∈ L := by
  by_cases h : d.fst = d.edge.out.1
  · simpa [dartNode_of_fst_eq h] using hL 0 (by omega)
  · have hlast := hL (w d.edge - 1) (by omega)
    rw [dartNode_of_fst_ne h, dartNode_of_fst_ne h] at hlast
    have h1 : w d.edge - (w d.edge - 1) = 1 := by omega
    have h2 : w d.edge - (w d.edge - 1 + 1) = 0 := by omega
    rwa [h1, h2, Sym2.eq_swap] at hlast

private lemma contract_trail_weightedSubdivide {G : SimpleGraph V} {w : Sym2 V → ℕ}
    (hw : ∀ e ∈ G.edgeSet, 1 ≤ w e) :
    ∀ (n : ℕ) {u v : V} (p : (G.weightedSubdivide w).Walk (.inl u) (.inl v)),
      p.length = n → p.IsTrail →
      ∃ q : G.Walk u v,
        p.length = (q.edges.map w).sum ∧
        List.Sublist (q.support.tail.map Sum.inl) p.support.tail ∧
        q.IsTrail ∧
        ∀ e (he : e ∈ G.edgeSet), e ∈ q.edges →
          s(edgeNode (w := w) ⟨e, he⟩ 0, edgeNode (w := w) ⟨e, he⟩ 1) ∈ p.edges := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro u v p hpn hp
    cases p with
    | nil =>
      exact ⟨.nil, rfl, List.Sublist.slnil, Walk.IsTrail.nil, fun _ _ he ↦ by simp at he⟩
    | @cons _ y _ h₁ r =>
      obtain ⟨d, hdfst, hy⟩ := exists_dart_of_adj_inl hw h₁
      subst hdfst; subst hy
      have hwd : 1 ≤ w d.edge := hw d.edge d.edge_mem
      have htr_d : (Walk.cons (adj_dartNode_succ d (j := 0) (by omega)) r).IsTrail := by
        refine ⟨?_⟩
        have hp_nodup := hp.edges_nodup
        simpa [dartNode_zero d hwd] using hp_nodup
      obtain ⟨r', L, hr_edges, hr_len, hr_sub, hr_mem⟩ :=
        drop_dart_of_isTrail hw d v (w d.edge - 1) 0 (by omega) r htr_d
      let L_full := s(dartNode (w := w) d 0, dartNode (w := w) d 1) :: L
      have hp_edges : (Walk.cons h₁ r).edges = L_full ++ r'.edges := by
        simp only [L_full, Walk.edges_cons, List.cons_append, hr_edges, dartNode_zero d hwd]
      have hnodup_app := hp.edges_nodup
      rw [hp_edges, List.nodup_append] at hnodup_app
      have hlt : r'.length < n := by rw [← hpn, Walk.length_cons, hr_len]; omega
      obtain ⟨q', hq'_len, hq'_sub, hq'_trail, hq'_rep⟩ :=
        ih r'.length hlt r' rfl ⟨hnodup_app.2.1⟩
      have hrep_d : s(edgeNode (w := w) ⟨d.edge, d.edge_mem⟩ 0,
          edgeNode (w := w) ⟨d.edge, d.edge_mem⟩ 1) ∈ L_full := by
        refine firstEdge_mem_of_forall_dart_edges d hwd fun j hj ↦ ?_
        rw [List.mem_cons]
        by_cases hj0 : j = 0
        · exact Or.inl (by subst hj0; rfl)
        · exact Or.inr (hr_mem j (by omega) hj)
      have hd_not_mem : d.edge ∉ q'.edges := fun hmem ↦
        hnodup_app.2.2 _ hrep_d _ (hq'_rep d.edge d.edge_mem hmem) rfl
      refine ⟨.cons d.adj q', ?_, ?_, ⟨List.nodup_cons.mpr ⟨hd_not_mem, hq'_trail.edges_nodup⟩⟩, ?_⟩
      · simp only [Walk.length_cons, Walk.edges_cons, List.map_cons, List.sum_cons, hr_len, hq'_len]
        have hedge : s(d.fst, d.snd) = d.edge := rfl
        rw [hedge]; omega
      · rw [Walk.support_cons, List.tail_cons, walk_support_eq_cons q', List.map_cons,
          Walk.support_cons, List.tail_cons]
        have hr'_eq : .inl d.snd :: r'.support.tail = r'.support := (walk_support_eq_cons r').symm
        exact (hq'_sub.cons_cons (.inl d.snd)).trans (hr'_eq.symm ▸ hr_sub)
      · intro e he hmem
        rw [hp_edges, List.mem_append]; rw [Walk.edges_cons, List.mem_cons] at hmem
        rcases hmem with rfl | hmem'
        · exact Or.inl hrep_d
        · exact Or.inr (hq'_rep e he hmem')

/-- Reverse cycle-length correspondence: every cycle `c'` in `G.weightedSubdivide w` has length
equal to the `w`-weighted edge sum `(c.edges.map w).sum` of some cycle `c` in `G` whenever every
edge `e ∈ G.edgeSet` satisfies `1 ≤ w e`. -/
theorem exists_cycle_length_eq_sum_weights_of_weightedSubdivide {G : SimpleGraph V}
    {w : Sym2 V → ℕ} (hw : ∀ e ∈ G.edgeSet, 1 ≤ w e) {x : WeightedSubdivideVert G w}
    {c' : (G.weightedSubdivide w).Walk x x} (hc' : c'.IsCycle) :
    ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c'.length = (c.edges.map w).sum := by
  classical
  obtain ⟨v, hv⟩ := exists_inl_mem_support_of_isCycle hc'
  let c₁ := c'.rotate (.inl v) hv
  have hc₁ : c₁.IsCycle := hc'.rotate hv
  obtain ⟨q, hlen, hsub, htrail, _⟩ :=
    contract_trail_weightedSubdivide hw c₁.length c₁ rfl hc₁.isTrail
  have hne : q ≠ .nil := by
    intro hnil; subst hnil
    simp only [Walk.edges_nil, List.map_nil, List.sum_nil] at hlen
    have := hc₁.three_le_length; omega
  have hnodup : q.support.tail.Nodup := (hc₁.support_nodup.sublist hsub).of_map Sum.inl
  refine ⟨v, q, (Walk.isCycle_def q).mpr ⟨htrail, hne, hnodup⟩, ?_⟩
  rw [← c'.length_rotate (.inl v) hv]; exact hlen

/-- Exact girth formula for `G.weightedSubdivide w`: if every edge has positive weight `1 ≤ w e`,
every cycle of `G` has `w`-weighted length at least `g`, and some cycle of `G` attains `w`-weighted
length `g`, then `(G.weightedSubdivide w).girth = g`. -/
theorem girth_weightedSubdivide_eq {G : SimpleGraph V} {w : Sym2 V → ℕ} {g : ℕ}
    (hw : ∀ e ∈ G.edgeSet, 1 ≤ w e)
    (hge : ∀ (v : V) (c : G.Walk v v), c.IsCycle → g ≤ (c.edges.map w).sum)
    (hex : ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ (c.edges.map w).sum = g) :
    (G.weightedSubdivide w).girth = g := by
  obtain ⟨v₀, c₀, hc₀, hsum₀⟩ := hex
  obtain ⟨x₀, c₀', hc₀', hlen₀⟩ := HasCycleOfLength.weightedSubdivide_of_cycle hw hc₀
  have hle : (G.weightedSubdivide w).girth ≤ g := by
    rw [← hsum₀, ← hlen₀]; exact hc₀'.girth_le_length
  have hnot_acyc : ¬ (G.weightedSubdivide w).IsAcyclic :=
    not_isAcyclic_iff_exists_isCycle.mpr ⟨x₀, c₀', hc₀'⟩
  obtain ⟨x₁, c₁', hc₁', hgirth⟩ := exists_girth_eq_length.mpr hnot_acyc
  obtain ⟨v₁, c₁, hc₁, hlen₁⟩ := exists_cycle_length_eq_sum_weights_of_weightedSubdivide hw hc₁'
  have hge' : g ≤ (G.weightedSubdivide w).girth := by rw [hgirth, hlen₁]; exact hge v₁ c₁ hc₁
  exact le_antisymm hle hge'

end WeightedSubdivide

end SimpleGraph
