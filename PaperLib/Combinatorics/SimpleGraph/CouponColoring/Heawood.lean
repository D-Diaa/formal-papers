module

public import PaperLib.Combinatorics.Configuration.LeviGraph
public import PaperLib.Combinatorics.TotalDomination.Basic
public import PaperLib.NumberTheory.PseudoCographsPolar.PseudoCograph

/-!
# The Heawood `(3, 6)`-Cage, Vertex-Transitivity, and Coupon-Coloring Obstructions

This module develops the 14-vertex Heawood graph `PaperLib.SimpleGraph.heawoodGraph` on
`PaperLib.SimpleGraph.HeawoodVertex` (realized as the Levi incidence graph of the cyclic Fano
plane `(ZMod 7, Configuration.FanoCyclicLine)`), establishes its structural cage invariants,
constructs explicit cyclic-translation and polarity automorphisms witnessing vertex-transitivity
and bridge-free edge-deletion connectivity, and proves the Desormeaux–Haynes–Henning bad-vertex
lower bounds showing `PaperLib.SimpleGraph.couponColoringNumber heawoodGraph = 1` together with
the edge-deleted neighbor-monochromaticity lemma for graphs isomorphic to
`PaperLib.SimpleGraph.heawoodGraph`.

## Main definitions

- `PaperLib.SimpleGraph.HeawoodVertex`: vertex type `ZMod 7 ⊕ Configuration.FanoCyclicLine` of
  the 14-vertex Heawood graph.
- `PaperLib.SimpleGraph.heawoodGraph`: the 14-vertex Heawood graph realized as the Levi incidence
  graph of the cyclic Fano plane.
- `PaperLib.SimpleGraph.heawoodShiftAut`: cyclic translation automorphism shifting points and
  lines by `t : ZMod 7`.
- `PaperLib.SimpleGraph.heawoodPolarityAut`: polarity involution exchanging point and line
  vertices via `Configuration.fanoPolarity`.

## Main results

- **Structural cage invariants**: `PaperLib.SimpleGraph.card_heawoodVertex`,
  `PaperLib.SimpleGraph.natCard_heawoodVertex`,
  `PaperLib.SimpleGraph.card_heawoodVertex_eq_mooreBound`,
  `PaperLib.SimpleGraph.heawoodGraph_isRegularOfDegree`,
  `PaperLib.SimpleGraph.heawoodGraph_connected`,
  `PaperLib.SimpleGraph.heawoodGraph_hasNoIsolatedVertices`,
  `PaperLib.SimpleGraph.heawoodGraph_isBipartite`, `PaperLib.SimpleGraph.heawoodGraph_egirth`,
  `PaperLib.SimpleGraph.heawoodGraph_girth`, `PaperLib.SimpleGraph.heawoodGraph_ediam`,
  `PaperLib.SimpleGraph.heawoodGraph_diam`, and `PaperLib.SimpleGraph.heawoodGraph_moore_cage`.
- **Automorphisms, vertex-transitivity, and edge-deletion connectivity**:
  `PaperLib.SimpleGraph.heawoodGraph_isVertexTransitive`,
  `PaperLib.SimpleGraph.not_isBridge_heawoodGraph`, and
  `PaperLib.SimpleGraph.connected_heawoodGraph_deleteEdges_singleton`.
- **Fano monochromaticity, bad-vertex lower bounds, and edge-deleted forcing**:
  `PaperLib.SimpleGraph.exists_monochromatic_fanoCyclicLine`,
  `PaperLib.SimpleGraph.heawoodGraph_two_coloring_exists_bad_inr`,
  `PaperLib.SimpleGraph.heawoodGraph_two_coloring_exists_bad_inl`,
  `PaperLib.SimpleGraph.heawoodGraph_two_coloring_two_le_bad_ncard`,
  `PaperLib.SimpleGraph.not_hasCouponColoring_two_heawoodGraph`,
  `PaperLib.SimpleGraph.not_exists_partition_isTotalDominatingSet_heawoodGraph`,
  `PaperLib.SimpleGraph.couponColoringNumber_heawoodGraph`,
  `PaperLib.SimpleGraph.couponColoringNumber_heawoodGraph_deleteEdges_singleton`,
  `PaperLib.SimpleGraph.exists_bad_of_two_coloring_heawoodGraph_deleteEdges`, and
  `PaperLib.SimpleGraph.eq_of_hasCouponProperty_deleteEdges_of_iso_heawoodGraph`.

## References

- B. Chen, J. H. Kim, M. Tait, and J. Verstraete, *On coupon colorings of graphs*,
  Discrete Applied Mathematics **193** (2015), 94–101,
  DOI: `10.1016/j.dam.2015.04.026`.
- M. A. Henning, *A survey of selected recent results on total domination in graphs*,
  Discrete Mathematics **309** (2009), no. 1, 32–63,
  DOI: `10.1016/j.disc.2007.12.044`.
- Y. Shi, M. Wei, J. Yue, and Y. Zhao, *Coupon coloring of some special graphs*,
  Journal of Combinatorial Optimization **33** (2017), no. 1, 156–164,
  DOI: `10.1007/s10878-015-9942-2`.
- R. Diestel, *Graph Theory*, 6th ed., Graduate Texts in Mathematics **173**, Springer, 2025.
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### 1. Heawood Graph Carrier and Structural Cage Invariants -/

section Structure

/-- Vertex type of the 14-vertex Heawood graph, comprising the 7 points `ZMod 7` and 7 lines
`Configuration.FanoCyclicLine` of the cyclic Fano plane. -/
abbrev HeawoodVertex : Type := ZMod 7 ⊕ Configuration.FanoCyclicLine

/-- The 14-vertex **Heawood graph**, realized as the Levi incidence graph of the cyclic Fano
plane `(ZMod 7, Configuration.FanoCyclicLine)`. -/
@[expose]
def heawoodGraph : SimpleGraph HeawoodVertex :=
  Configuration.leviGraph (ZMod 7) Configuration.FanoCyclicLine

/-- Definitional expansion of `PaperLib.SimpleGraph.heawoodGraph`. -/
lemma heawoodGraph_def :
    heawoodGraph = Configuration.leviGraph (ZMod 7) Configuration.FanoCyclicLine := rfl

/-- A point vertex `.inl p` and a line vertex `.inr l` are adjacent in `heawoodGraph` iff
`p ∈ l`. -/
@[simp, grind =]
lemma heawoodGraph_adj_inl_inr (p : ZMod 7) (l : Configuration.FanoCyclicLine) :
    heawoodGraph.Adj (.inl p) (.inr l) ↔ p ∈ l := Iff.rfl

/-- A line vertex `.inr l` and a point vertex `.inl p` are adjacent in `heawoodGraph` iff
`p ∈ l`. -/
@[simp, grind =]
lemma heawoodGraph_adj_inr_inl (l : Configuration.FanoCyclicLine) (p : ZMod 7) :
    heawoodGraph.Adj (.inr l) (.inl p) ↔ p ∈ l := Iff.rfl

/-- No two point vertices are adjacent in `heawoodGraph`. -/
@[simp]
lemma not_heawoodGraph_adj_inl_inl (p₁ p₂ : ZMod 7) :
    ¬ heawoodGraph.Adj (.inl p₁) (.inl p₂) := id

/-- No two line vertices are adjacent in `heawoodGraph`. -/
@[simp]
lemma not_heawoodGraph_adj_inr_inr (l₁ l₂ : Configuration.FanoCyclicLine) :
    ¬ heawoodGraph.Adj (.inr l₁) (.inr l₂) := id

/-- Explicit characterization of adjacency in `PaperLib.SimpleGraph.heawoodGraph`. -/
lemma heawoodGraph_adj_iff {u v : HeawoodVertex} :
    heawoodGraph.Adj u v ↔
      (∃ (p : ZMod 7) (l : Configuration.FanoCyclicLine), u = .inl p ∧ v = .inr l ∧ p ∈ l) ∨
      (∃ (l : Configuration.FanoCyclicLine) (p : ZMod 7), u = .inr l ∧ v = .inl p ∧ p ∈ l) := by
  cases u <;> cases v <;> simp

/-- Decidable adjacency relation on `PaperLib.SimpleGraph.heawoodGraph`. -/
instance instDecidableRelHeawoodGraphAdj : DecidableRel heawoodGraph.Adj :=
  inferInstanceAs
    (DecidableRel (Configuration.leviGraph (ZMod 7) Configuration.FanoCyclicLine).Adj)

/-- The Heawood graph has `Fintype.card HeawoodVertex = 14` vertices. -/
@[grind =]
theorem card_heawoodVertex : Fintype.card HeawoodVertex = 14 :=
  Configuration.heawoodGraph_isRegular_and_mooreBound.2.2.2.2.1

/-- The Heawood graph has `Nat.card HeawoodVertex = 14` vertices. -/
@[grind =]
theorem natCard_heawoodVertex : Nat.card HeawoodVertex = 14 := by
  rw [Nat.card_eq_fintype_card, card_heawoodVertex]

/-- The order `14` of the Heawood graph equals the girth-six cubic Moore bound
`2 * (3 ^ 2 - 3 + 1)`. -/
lemma card_heawoodVertex_eq_mooreBound :
    Fintype.card HeawoodVertex = 2 * (3 ^ 2 - 3 + 1) :=
  Configuration.heawoodGraph_isRegular_and_mooreBound.2.2.2.2.2

/-- The Heawood graph is `3`-regular (cubic). -/
theorem heawoodGraph_isRegularOfDegree : heawoodGraph.IsRegularOfDegree 3 := by
  intro v
  have h := Configuration.heawoodGraph_isRegular_and_mooreBound.1 v
  rw [← heawoodGraph.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card]
  rw [← (Configuration.leviGraph (ZMod 7) Configuration.FanoCyclicLine).card_neighborSet_eq_degree,
    ← Nat.card_eq_fintype_card] at h
  exact h

/-- The Heawood graph is connected. -/
theorem heawoodGraph_connected : heawoodGraph.Connected :=
  Configuration.heawoodGraph_isRegular_and_mooreBound.2.1

/-- The Heawood graph has no isolated vertices. -/
theorem heawoodGraph_hasNoIsolatedVertices : heawoodGraph.HasNoIsolatedVertices :=
  heawoodGraph.hasNoIsolatedVertices_iff.mpr fun v ↦
    heawoodGraph.degree_pos_iff_nonempty.mp (by rw [heawoodGraph_isRegularOfDegree v]; decide)

/-- The Heawood graph is bipartite. -/
theorem heawoodGraph_isBipartite : heawoodGraph.IsBipartite :=
  Configuration.isBipartite_leviGraph (ZMod 7) Configuration.FanoCyclicLine

/-- The Heawood graph has extended girth `6`. -/
@[simp, grind =]
theorem heawoodGraph_egirth : heawoodGraph.egirth = 6 :=
  Configuration.heawoodGraph_isRegular_and_mooreBound.2.2.1

/-- The Heawood graph has `ℕ`-valued girth `6`. -/
@[simp, grind =]
theorem heawoodGraph_girth : heawoodGraph.girth = 6 := by
  rw [heawoodGraph_def]
  exact Configuration.ProjectivePlane.girth_leviGraph

/-- The Heawood graph has extended diameter `3`. -/
@[simp, grind =]
theorem heawoodGraph_ediam : heawoodGraph.ediam = 3 :=
  Configuration.heawoodGraph_isRegular_and_mooreBound.2.2.2.1

/-- The Heawood graph has `ℕ`-valued diameter `3`. -/
@[simp, grind =]
theorem heawoodGraph_diam : heawoodGraph.diam = 3 := by
  rw [heawoodGraph_def]
  exact Configuration.ProjectivePlane.diam_leviGraph

/-- **Moore `(3, 6)`-cage optimality.** Any nonempty finite `3`-regular simple graph with extended
girth at least `6` has at least `Fintype.card HeawoodVertex` (`14`) vertices. -/
theorem heawoodGraph_moore_cage {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V}
    [G.LocallyFinite] (hreg : G.IsRegularOfDegree 3) (hgirth : 6 ≤ G.egirth) :
    Fintype.card HeawoodVertex ≤ Fintype.card V := by
  rw [card_heawoodVertex_eq_mooreBound]
  exact moore_bound_of_six_le_egirth hreg (by decide) hgirth

end Structure

/-! ### 2. Automorphisms, Vertex-Transitivity, and Edge-Deletion Connectivity -/

section AutomorphismsAndConnectivity

/-- Cyclic translation automorphism of `heawoodGraph` shifting both points and line parameters by
`t : ZMod 7`. -/
@[expose]
def heawoodShiftAut (t : ZMod 7) : heawoodGraph ≃g heawoodGraph where
  toFun
    | .inl p => .inl (p + t)
    | .inr l => .inr ⟨l.shift + t⟩
  invFun
    | .inl p => .inl (p - t)
    | .inr l => .inr ⟨l.shift - t⟩
  left_inv x := by rcases x with p | ⟨s⟩ <;> simp
  right_inv x := by rcases x with p | ⟨s⟩ <;> simp
  map_rel_iff' {u v} := by
    rcases u with p | l <;> rcases v with q | m <;>
      simp [Configuration.CyclicLine.mem_iff]

/-- Definitional characterization of `PaperLib.SimpleGraph.heawoodShiftAut`. -/
lemma heawoodShiftAut_def (t : ZMod 7) :
    (heawoodShiftAut t : HeawoodVertex → HeawoodVertex) = fun
      | .inl p => .inl (p + t)
      | .inr l => .inr ⟨l.shift + t⟩ := rfl

/-- Evaluation of `heawoodShiftAut t` on a point vertex `.inl p`. -/
@[simp, grind =]
lemma heawoodShiftAut_inl (t p : ZMod 7) :
    heawoodShiftAut t (.inl p) = .inl (p + t) := rfl

/-- Evaluation of `heawoodShiftAut t` on a line vertex `.inr l`. -/
@[simp, grind =]
lemma heawoodShiftAut_inr (t : ZMod 7) (l : Configuration.FanoCyclicLine) :
    heawoodShiftAut t (.inr l) = .inr ⟨l.shift + t⟩ := rfl

/-- Shifting by `0` is the identity automorphism of `heawoodGraph`. -/
@[simp]
lemma heawoodShiftAut_zero : heawoodShiftAut 0 = _root_.SimpleGraph.Iso.refl := by
  ext x
  rcases x with p | ⟨s⟩ <;> simp

/-- The inverse of `heawoodShiftAut t` is `heawoodShiftAut (-t)`. -/
@[simp]
lemma heawoodShiftAut_symm (t : ZMod 7) :
    (heawoodShiftAut t).symm = heawoodShiftAut (-t) := by
  ext x
  rw [RelIso.symm_apply_eq]
  rcases x with p | ⟨s⟩ <;> simp

/-- Composition of cyclic shift automorphisms adds their shift parameters. -/
lemma heawoodShiftAut_trans (s t : ZMod 7) :
    (heawoodShiftAut s).trans (heawoodShiftAut t) = heawoodShiftAut (s + t) := by
  ext x
  rcases x with p | ⟨r⟩ <;> simp [add_assoc]

/-- Polarity involution of `heawoodGraph` induced by `Configuration.fanoPolarity` via
`Configuration.Iso.leviGraphIso` and `Configuration.leviGraphDualIso`. -/
@[expose]
def heawoodPolarityAut : heawoodGraph ≃g heawoodGraph :=
  Configuration.fanoPolarity.leviGraphIso.trans
    (Configuration.leviGraphDualIso (ZMod 7) Configuration.FanoCyclicLine).symm

/-- Definitional expansion of `PaperLib.SimpleGraph.heawoodPolarityAut`. -/
lemma heawoodPolarityAut_def :
    heawoodPolarityAut =
      Configuration.fanoPolarity.leviGraphIso.trans
        (Configuration.leviGraphDualIso (ZMod 7) Configuration.FanoCyclicLine).symm := rfl

/-- Evaluation of `heawoodPolarityAut` on a point vertex `.inl p`. -/
@[simp, grind =]
lemma heawoodPolarityAut_inl (p : ZMod 7) :
    heawoodPolarityAut (.inl p) = .inr ⟨-p⟩ := rfl

/-- Evaluation of `heawoodPolarityAut` on a line vertex `.inr l`. -/
@[simp, grind =]
lemma heawoodPolarityAut_inr (l : Configuration.FanoCyclicLine) :
    heawoodPolarityAut (.inr l) = .inl (-l.shift) := rfl

/-- `heawoodPolarityAut` is self-inverse. -/
@[simp]
lemma heawoodPolarityAut_symm : heawoodPolarityAut.symm = heawoodPolarityAut := by
  ext x
  rw [RelIso.symm_apply_eq]
  rcases x with p | ⟨s⟩ <;> simp

/-- Applying `heawoodPolarityAut` twice returns every vertex to itself. -/
lemma heawoodPolarityAut_involutive (x : HeawoodVertex) :
    heawoodPolarityAut (heawoodPolarityAut x) = x := by
  rcases x with p | ⟨s⟩ <;> simp

/-- The Heawood graph is vertex-transitive under the group generated by `heawoodShiftAut` and
`heawoodPolarityAut`. -/
theorem heawoodGraph_isVertexTransitive : heawoodGraph.IsVertexTransitive := by
  rw [isVertexTransitive_iff]
  rintro (p | l) (q | m)
  · exact ⟨heawoodShiftAut (q - p), by simp⟩
  · refine ⟨heawoodPolarityAut.trans (heawoodShiftAut (m.shift + p)), ?_⟩
    simp
  · refine ⟨heawoodPolarityAut.trans (heawoodShiftAut (q + l.shift)), ?_⟩
    simp
  · exact ⟨heawoodShiftAut (m.shift - l.shift), by simp⟩

private def isoDeleteEdgesSingleton {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (u v : V) :
    G.deleteEdges {s(u, v)} ≃g H.deleteEdges {s(e u, e v)} where
  toEquiv := e.toEquiv
  map_rel_iff' {x y} := by
    change (H.deleteEdges {s(e u, e v)}).Adj (e x) (e y) ↔ (G.deleteEdges {s(u, v)}).Adj x y
    simp only [deleteEdges_adj, Set.mem_singleton_iff, e.map_adj_iff]
    refine and_congr_right fun _ ↦ not_congr ?_
    simp only [Sym2.eq_iff, e.injective.eq_iff]

private lemma reachable_deleteEdges_singleton_of_iso {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) {u v : V} {u' v' : W} (hu : e u = u') (hv : e v = v')
    (h : (H.deleteEdges {s(u', v')}).Reachable u' v') :
    (G.deleteEdges {s(u, v)}).Reachable u v := by
  subst hu
  subst hv
  obtain ⟨w⟩ := h
  exact ⟨(w.map (isoDeleteEdgesSingleton e u v).symm.toHom).copy
    (by change e.symm (e u) = u; exact e.symm_apply_apply u)
    (by change e.symm (e v) = v; exact e.symm_apply_apply v)⟩

private lemma reachable_deleteEdges_five_path {u v₁ v₂ v₃ v₄ w : HeawoodVertex}
    (h0 : heawoodGraph.Adj u v₁ ∧ s(u, v₁) ≠ s(u, w))
    (h1 : heawoodGraph.Adj v₁ v₂ ∧ s(v₁, v₂) ≠ s(u, w))
    (h2 : heawoodGraph.Adj v₂ v₃ ∧ s(v₂, v₃) ≠ s(u, w))
    (h3 : heawoodGraph.Adj v₃ v₄ ∧ s(v₃, v₄) ≠ s(u, w))
    (h4 : heawoodGraph.Adj v₄ w ∧ s(v₄, w) ≠ s(u, w)) :
    (heawoodGraph.deleteEdges {s(u, w)}).Reachable u w :=
  ⟨.cons (deleteEdges_adj.mpr ⟨h0.1, by simpa using h0.2⟩)
    (.cons (deleteEdges_adj.mpr ⟨h1.1, by simpa using h1.2⟩)
      (.cons (deleteEdges_adj.mpr ⟨h2.1, by simpa using h2.2⟩)
        (.cons (deleteEdges_adj.mpr ⟨h3.1, by simpa using h3.2⟩)
          (.cons (deleteEdges_adj.mpr ⟨h4.1, by simpa using h4.2⟩) .nil))))⟩

/-- No edge of `heawoodGraph` is a bridge: every edge lies on a `6`-cycle. -/
theorem not_isBridge_heawoodGraph {u v : HeawoodVertex} (huv : heawoodGraph.Adj u v) :
    ¬ heawoodGraph.IsBridge s(u, v) := by
  rw [isBridge_iff, not_not]
  obtain ⟨φ, hφu⟩ := heawoodGraph_isVertexTransitive u (.inl 0)
  have hadj0 : heawoodGraph.Adj (.inl 0) (φ v) := by
    simpa only [hφu] using φ.map_adj_iff.mpr huv
  have hreach0 : (heawoodGraph.deleteEdges {s(.inl 0, φ v)}).Reachable (.inl 0) (φ v) := by
    rcases hv0 : φ v with p | l
    · rw [hv0] at hadj0
      exact absurd hadj0 (not_heawoodGraph_adj_inl_inl 0 p)
    · obtain ⟨s⟩ := l
      rw [hv0, heawoodGraph_adj_inl_inr, Configuration.CyclicLine.mem_iff] at hadj0
      have hadj0' : (0 - s : ZMod 7) ∈ ({0, 1, 3} : Finset (ZMod 7)) :=
        Configuration.fanoDiffSet_def ▸ hadj0
      have hs : s = 0 ∨ s = 6 ∨ s = 4 :=
        (by decide :
          ∀ t : ZMod 7, 0 - t ∈ ({0, 1, 3} : Finset (ZMod 7)) → t = 0 ∨ t = 6 ∨ t = 4) s hadj0'
      rcases hs with rfl | rfl | rfl
      · exact reachable_deleteEdges_five_path (v₁ := .inr ⟨4⟩) (v₂ := .inl 5) (v₃ := .inr ⟨5⟩)
          (v₄ := .inl 1) (by decide) (by decide) (by decide) (by decide) (by decide)
      · exact reachable_deleteEdges_five_path (v₁ := .inr ⟨0⟩) (v₂ := .inl 3) (v₃ := .inr ⟨3⟩)
          (v₄ := .inl 6) (by decide) (by decide) (by decide) (by decide) (by decide)
      · exact reachable_deleteEdges_five_path (v₁ := .inr ⟨0⟩) (v₂ := .inl 1) (v₃ := .inr ⟨5⟩)
          (v₄ := .inl 5) (by decide) (by decide) (by decide) (by decide) (by decide)
  exact reachable_deleteEdges_singleton_of_iso φ hφu rfl hreach0

/-- Deleting any single edge of `heawoodGraph` preserves connectedness. -/
theorem connected_heawoodGraph_deleteEdges_singleton {u v : HeawoodVertex}
    (huv : heawoodGraph.Adj u v) : (heawoodGraph.deleteEdges {s(u, v)}).Connected :=
  heawoodGraph_connected.preconnected.connected_deleteEdges_of_not_isBridge
    (not_isBridge_heawoodGraph huv)

end AutomorphismsAndConnectivity

/-! ### 3. Fano Monochromaticity, Bad-Vertex Bounds, and Edge-Deleted Forcing -/

section CouponColoringObstructions

private lemma finTwo_eq_zero_or_eq_one (x : Fin 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> simp

private lemma exists_monochromatic_of_filter_card_le_three (f : ZMod 7 → Fin 2)
    {a b : Fin 2} (hab : a ≠ b)
    (hT : (Finset.univ.filter (fun p : ZMod 7 ↦ f p = b)).card ≤ 3) :
    ∃ l : Configuration.FanoCyclicLine, ∀ p ∈ l, f p = f l.shift := by
  set T : Finset (ZMod 7) := Finset.univ.filter (fun p : ZMod 7 ↦ f p = b)
  let L : ZMod 7 → Finset Configuration.FanoCyclicLine :=
    fun p ↦ Finset.univ.filter (fun l ↦ p ∈ l)
  have hL_card : ∀ p : ZMod 7, (L p).card = 3 := fun p ↦ by
    have h :=
      Configuration.IsPointRegular.lineCount_eq (L := Configuration.FanoCyclicLine) (r := 3) p
    rwa [Configuration.lineCount, Nat.card_eq_fintype_card, Fintype.card_subtype] at h
  have hshift_mem : ∀ l : Configuration.FanoCyclicLine, l.shift ∈ l := fun l ↦ by
    rw [Configuration.CyclicLine.mem_iff, sub_self, Configuration.fanoDiffSet_def]
    decide
  have hnot_mem_T : ∀ p : ZMod 7, p ∉ T → f p = a := fun p hp ↦ by
    have hne : f p ≠ b := by simpa [T] using hp
    rcases finTwo_eq_zero_or_eq_one a with ha0 | ha1 <;>
      rcases finTwo_eq_zero_or_eq_one b with hb0 | hb1 <;>
      rcases finTwo_eq_zero_or_eq_one (f p) with hfp0 | hfp1 <;> simp_all
  have hfrom_avoid : ∀ U : Finset Configuration.FanoCyclicLine, U.card < 7 →
      (∀ t ∈ T, ∀ l, t ∈ l → l ∈ U) →
      ∃ l : Configuration.FanoCyclicLine, ∀ p ∈ l, f p = f l.shift := by
    intro U hU hcov
    have hsub : U.card < (Finset.univ : Finset Configuration.FanoCyclicLine).card := by
      simpa [Configuration.CyclicLine.fintypeCard_eq] using hU
    obtain ⟨l, _, hlU⟩ := Finset.exists_mem_notMem_of_card_lt_card hsub
    refine ⟨l, fun p hp ↦ ?_⟩
    have hpT : p ∉ T := fun hpt ↦ hlU (hcov p hpt l hp)
    have hsT : l.shift ∉ T := fun hst ↦ hlU (hcov l.shift hst l (hshift_mem l))
    exact (hnot_mem_T p hpT).trans (hnot_mem_T l.shift hsT).symm
  rcases Nat.lt_or_eq_of_le hT with hT2 | hT3
  · refine hfrom_avoid (T.biUnion L) ?_ (fun t ht l htl ↦ Finset.mem_biUnion.mpr ⟨t, ht, by
      simpa [L] using htl⟩)
    calc (T.biUnion L).card
        ≤ ∑ t ∈ T, (L t).card := Finset.card_biUnion_le
      _ = T.card * 3 := by simp [hL_card]
      _ < 7 := by omega
  · obtain ⟨x, y, z, hxy, hxz, hyz, hTeq⟩ := Finset.card_eq_three.mp hT3
    by_cases hcol : ∃ l : Configuration.FanoCyclicLine, x ∈ l ∧ y ∈ l ∧ z ∈ l
    · obtain ⟨l, hxl, hyl, hzl⟩ := hcol
      let P_l : Finset (ZMod 7) := Finset.univ.filter (fun p ↦ p ∈ l)
      have hPl_card : P_l.card = 3 := by
        have h := Configuration.IsLineRegular.pointCount_eq (P := ZMod 7) (k := 3) l
        rwa [Configuration.pointCount, Nat.card_eq_fintype_card, Fintype.card_subtype] at h
      have hsub : T ⊆ P_l := by
        intro p hp
        rw [hTeq] at hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxl⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyl⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzl⟩
      have hPl_eq : P_l = T :=
        (Finset.eq_of_subset_of_card_le hsub (by rw [hPl_card, hT3])).symm
      refine ⟨l, fun p hp ↦ ?_⟩
      have hpT : p ∈ T := hPl_eq ▸ (by simpa [P_l] using hp)
      have hsT : l.shift ∈ T := hPl_eq ▸ (by simpa [P_l] using hshift_mem l)
      have hfp : f p = b := (Finset.mem_filter.mp hpT).2
      have hfs : f l.shift = b := (Finset.mem_filter.mp hsT).2
      exact hfp.trans hfs.symm
    · obtain ⟨lxy, hxy₁, hxy₂⟩ := Configuration.card_fanoCyclic_eq_bound.2 x y hxy
      obtain ⟨lxz, hxz₁, hxz₂⟩ := Configuration.card_fanoCyclic_eq_bound.2 x z hxz
      obtain ⟨lyz, hyz₁, hyz₂⟩ := Configuration.card_fanoCyclic_eq_bound.2 y z hyz
      have hl_ne : lxz ≠ lyz := fun h ↦ hcol ⟨lxz, hxz₁, h ▸ hyz₁, hxz₂⟩
      have h1 : 1 ≤ (L x ∩ L y).card :=
        Finset.card_pos.mpr ⟨lxy, Finset.mem_inter.mpr ⟨by simpa [L] using hxy₁,
          by simpa [L] using hxy₂⟩⟩
      have hxy_u : (L x ∪ L y).card ≤ 5 := by
        have := Finset.card_union_add_card_inter (L x) (L y)
        rw [hL_card x, hL_card y] at this
        omega
      have h2 : 2 ≤ ((L x ∪ L y) ∩ L z).card := by
        refine Finset.one_lt_card.mpr ⟨lxz, ?_, lyz, ?_, hl_ne⟩
        · exact Finset.mem_inter.mpr ⟨Finset.mem_union_left _ (by simpa [L] using hxz₁),
            by simpa [L] using hxz₂⟩
        · exact Finset.mem_inter.mpr ⟨Finset.mem_union_right _ (by simpa [L] using hyz₁),
            by simpa [L] using hyz₂⟩
      have hxyz_u : (L x ∪ L y ∪ L z).card < 7 := by
        have := Finset.card_union_add_card_inter (L x ∪ L y) (L z)
        rw [hL_card z] at this
        omega
      refine hfrom_avoid (L x ∪ L y ∪ L z) hxyz_u fun t ht l htl ↦ ?_
      rw [hTeq] at ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (by simpa [L] using htl))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (by simpa [L] using htl))
      · exact Finset.mem_union_right _ (by simpa [L] using htl)

/-- Every `2`-coloring of the points `ZMod 7` of the cyclic Fano plane leaves at least one
`Configuration.FanoCyclicLine` monochromatic. -/
theorem exists_monochromatic_fanoCyclicLine (f : ZMod 7 → Fin 2) :
    ∃ l : Configuration.FanoCyclicLine, ∀ p ∈ l, f p = f l.shift := by
  set S₀ : Finset (ZMod 7) := Finset.univ.filter (fun p : ZMod 7 ↦ f p = 0)
  set S₁ : Finset (ZMod 7) := Finset.univ.filter (fun p : ZMod 7 ↦ f p = 1)
  have hdisj : Disjoint S₀ S₁ := Finset.disjoint_left.mpr fun p hp₀ hp₁ ↦ by
    have h0 := (Finset.mem_filter.mp hp₀).2
    have h1 := (Finset.mem_filter.mp hp₁).2
    exact absurd (h0.symm.trans h1) (by decide)
  have huniv : S₀ ∪ S₁ = Finset.univ := by
    ext p
    simp only [S₀, S₁, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact finTwo_eq_zero_or_eq_one (f p)
  have hsum : S₀.card + S₁.card = 7 := by
    rw [← Finset.card_union_of_disjoint hdisj, huniv, Finset.card_univ, ZMod.card]
  rcases le_or_gt S₀.card 3 with h0 | h0
  · exact exists_monochromatic_of_filter_card_le_three f (a := 1) (b := 0) (by decide) h0
  · have h1 : S₁.card ≤ 3 := by omega
    exact exists_monochromatic_of_filter_card_le_three f (a := 0) (b := 1) (by decide) h1

/-- Every `2`-coloring of `heawoodGraph` has at least one bad line vertex `.inr l`. -/
theorem heawoodGraph_two_coloring_exists_bad_inr (c : HeawoodVertex → Fin 2) :
    ∃ l : Configuration.FanoCyclicLine, ¬ HasCouponProperty heawoodGraph c (.inr l) := by
  obtain ⟨l, hl⟩ := exists_monochromatic_fanoCyclicLine (fun p ↦ c (.inl p))
  refine ⟨l, fun hc ↦ ?_⟩
  let a : Fin 2 := if c (.inl l.shift) = 0 then 1 else 0
  have ha : a ≠ c (.inl l.shift) := by
    dsimp only [a]
    split_ifs with h0
    · simp [h0]
    · exact Ne.symm h0
  obtain ⟨w, hadj, hcw⟩ := hc a
  rcases w with p | m
  · rw [heawoodGraph_adj_inr_inl] at hadj
    exact ha (hcw.symm.trans (hl p hadj))
  · exact not_heawoodGraph_adj_inr_inr l m hadj

private lemma hasCouponProperty_comp_iso_iff {V W α : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (c : W → α) (v : V) :
    HasCouponProperty G (c ∘ e) v ↔ HasCouponProperty H c (e v) := by
  simp only [hasCouponProperty_iff, Function.comp_apply]
  refine ⟨fun h a ↦ ?_, fun h a ↦ ?_⟩
  · obtain ⟨w, hadj, hcw⟩ := h a
    exact ⟨e w, e.map_adj_iff.mpr hadj, hcw⟩
  · obtain ⟨w, hadj, hcw⟩ := h a
    exact ⟨e.symm w, e.map_adj_iff.mp (by simpa using hadj), by simp [hcw]⟩

/-- Every `2`-coloring of `heawoodGraph` has at least one bad point vertex `.inl p`. -/
theorem heawoodGraph_two_coloring_exists_bad_inl (c : HeawoodVertex → Fin 2) :
    ∃ p : ZMod 7, ¬ HasCouponProperty heawoodGraph c (.inl p) := by
  obtain ⟨l, hl⟩ := heawoodGraph_two_coloring_exists_bad_inr (c ∘ heawoodPolarityAut)
  refine ⟨-l.shift, fun hc ↦ hl ?_⟩
  rw [hasCouponProperty_comp_iso_iff heawoodPolarityAut c (.inr l), heawoodPolarityAut_inr]
  exact hc

/-- Every `2`-coloring of `heawoodGraph` leaves at least two bad vertices
(Desormeaux–Haynes–Henning bound). -/
theorem heawoodGraph_two_coloring_two_le_bad_ncard (c : HeawoodVertex → Fin 2) :
    2 ≤ ({v : HeawoodVertex | ¬ HasCouponProperty heawoodGraph c v}).ncard := by
  obtain ⟨l, hl⟩ := heawoodGraph_two_coloring_exists_bad_inr c
  obtain ⟨p, hp⟩ := heawoodGraph_two_coloring_exists_bad_inl c
  calc 2
      = ({(.inl p : HeawoodVertex), .inr l} : Set HeawoodVertex).ncard :=
          (Set.ncard_pair Sum.inl_ne_inr).symm
    _ ≤ ({v : HeawoodVertex | ¬ HasCouponProperty heawoodGraph c v}).ncard :=
          Set.ncard_le_ncard (Set.pair_subset hp hl)

/-- The Heawood graph admits no `2`-coupon coloring. -/
theorem not_hasCouponColoring_two_heawoodGraph : ¬ HasCouponColoring heawoodGraph 2 := by
  rintro ⟨_, c, hc⟩
  obtain ⟨l, hl⟩ := heawoodGraph_two_coloring_exists_bad_inr c
  exact hl (hc (.inr l))

/-- The vertex set of `heawoodGraph` cannot be partitioned into two disjoint total dominating
sets. -/
theorem not_exists_partition_isTotalDominatingSet_heawoodGraph :
    ¬ ∃ S₀ S₁ : Set HeawoodVertex, Disjoint S₀ S₁ ∧ S₀ ∪ S₁ = Set.univ ∧
      IsTotalDominatingSet heawoodGraph S₀ ∧ IsTotalDominatingSet heawoodGraph S₁ :=
  mt (hasCouponColoring_two_iff_partition_of_nonempty heawoodGraph).mpr
    not_hasCouponColoring_two_heawoodGraph

/-- The coupon coloring number of the Heawood graph is `1`. -/
theorem couponColoringNumber_heawoodGraph : couponColoringNumber heawoodGraph = 1 := by
  have h1 : 1 ≤ couponColoringNumber heawoodGraph :=
    (one_le_couponColoringNumber_iff heawoodGraph).mpr
      ⟨inferInstance, heawoodGraph_hasNoIsolatedVertices⟩
  have hdeg : couponColoringNumber heawoodGraph ≤ 3 := by
    calc couponColoringNumber heawoodGraph
        ≤ heawoodGraph.degree (.inl 0) := couponColoringNumber_le_degree heawoodGraph (.inl 0)
      _ = 3 := heawoodGraph_isRegularOfDegree (.inl 0)
  have hlt2 : couponColoringNumber heawoodGraph < 2 := by
    by_contra h2
    exact not_hasCouponColoring_two_heawoodGraph
      (hasCouponColoring_of_le_couponColoringNumber (by decide) (by omega))
  omega

/-- Deleting any single edge from `heawoodGraph` yields a graph with coupon coloring number `1`. -/
theorem couponColoringNumber_heawoodGraph_deleteEdges_singleton {u v : HeawoodVertex}
    (huv : heawoodGraph.Adj u v) :
    couponColoringNumber (heawoodGraph.deleteEdges {s(u, v)}) = 1 := by
  have hconn := connected_heawoodGraph_deleteEdges_singleton huv
  have hno : (heawoodGraph.deleteEdges {s(u, v)}).HasNoIsolatedVertices :=
    hasNoIsolatedVertices_iff.mpr fun x ↦ by
      let y : HeawoodVertex := if x = .inl 0 then .inl 1 else .inl 0
      have hxy : x ≠ y := by
        dsimp only [y]
        split_ifs with h
        · rw [h]; decide
        · exact h
      exact (hconn x y).nonempty_neighborSet_left hxy
  have h1 : 1 ≤ couponColoringNumber (heawoodGraph.deleteEdges {s(u, v)}) :=
    (one_le_couponColoringNumber_iff (heawoodGraph.deleteEdges {s(u, v)})).mpr ⟨⟨u⟩, hno⟩
  have hle : couponColoringNumber (heawoodGraph.deleteEdges {s(u, v)}) ≤
      couponColoringNumber heawoodGraph :=
    couponColoringNumber_mono (deleteEdges_le _)
  rw [couponColoringNumber_heawoodGraph] at hle
  omega

/-- If a `2`-coloring of `heawoodGraph \ {s(u, v)}` makes every vertex other than `u` and `v`
good, then all remaining neighbors of `v` in `heawoodGraph \ {s(u, v)}` receive the same color as
`u`. -/
theorem exists_bad_of_two_coloring_heawoodGraph_deleteEdges (c : HeawoodVertex → Fin 2)
    {u v : HeawoodVertex} (huv : heawoodGraph.Adj u v)
    (hgood : ∀ w : HeawoodVertex, w ≠ u → w ≠ v →
      HasCouponProperty (heawoodGraph.deleteEdges {s(u, v)}) c w) :
    ∀ w ∈ (heawoodGraph.deleteEdges {s(u, v)}).neighborSet v, c w = c u := by
  intro w hw
  by_contra hne
  have hv_good : HasCouponProperty heawoodGraph c v := by
    rw [hasCouponProperty_iff]
    intro a
    have ha : a = c u ∨ a = c w := by
      rcases finTwo_eq_zero_or_eq_one a with ha0 | ha1 <;>
        rcases finTwo_eq_zero_or_eq_one (c u) with hu0 | hu1 <;>
        rcases finTwo_eq_zero_or_eq_one (c w) with hw0 | hw1 <;> simp_all
    rcases ha with rfl | rfl
    · exact ⟨u, huv.symm, rfl⟩
    · exact ⟨w, deleteEdges_le _ hw, rfl⟩
  have hsub : {x : HeawoodVertex | ¬ HasCouponProperty heawoodGraph c x} ⊆ {u} := by
    intro x hx
    rw [Set.mem_singleton_iff]
    by_contra hxu
    have hxv : x ≠ v := fun heq ↦ hx (heq ▸ hv_good)
    exact hx ((hgood x hxu hxv).mono (deleteEdges_le _))
  have hle : ({x : HeawoodVertex | ¬ HasCouponProperty heawoodGraph c x}).ncard ≤ 1 := by
    calc ({x : HeawoodVertex | ¬ HasCouponProperty heawoodGraph c x}).ncard
        ≤ ({u} : Set HeawoodVertex).ncard := Set.ncard_le_ncard hsub
      _ = 1 := Set.ncard_singleton u
  have hge := heawoodGraph_two_coloring_two_le_bad_ncard c
  omega

/-- **Edge-deleted Heawood neighbor-monochromaticity lemma.** For any graph `H` isomorphic to
`heawoodGraph` and any `2`-coloring `c` of `H` such that every vertex outside `{u, v}` has the
coupon property in `H \ {s(u, v)}`, every neighbor of `v` in `H \ {s(u, v)}` receives color `c u`.
-/
theorem eq_of_hasCouponProperty_deleteEdges_of_iso_heawoodGraph {V : Type*}
    {H : SimpleGraph V} (e : H ≃g heawoodGraph) {u v : V} (huv : H.Adj u v)
    {c : V → Fin 2}
    (hgood : ∀ x : V, x ≠ u → x ≠ v → HasCouponProperty (H.deleteEdges {s(u, v)}) c x) :
    ∀ w ∈ (H.deleteEdges {s(u, v)}).neighborSet v, c w = c u := by
  let φ := isoDeleteEdgesSingleton e u v
  let c' : HeawoodVertex → Fin 2 := c ∘ e.symm
  have hc_comp : c = c' ∘ φ := by
    ext x
    simp [c', φ, isoDeleteEdgesSingleton]
  have hgood' : ∀ y : HeawoodVertex, y ≠ e u → y ≠ e v →
      HasCouponProperty (heawoodGraph.deleteEdges {s(e u, e v)}) c' y := by
    intro y hyu hyv
    have hx := hgood (e.symm y) (fun h ↦ hyu (by simp [← h])) (fun h ↦ hyv (by simp [← h]))
    rw [hc_comp, hasCouponProperty_comp_iso_iff φ c' (e.symm y)] at hx
    simpa [φ, isoDeleteEdgesSingleton] using hx
  intro w hw
  have hw' : e w ∈ (heawoodGraph.deleteEdges {s(e u, e v)}).neighborSet (e v) :=
    φ.apply_mem_neighborSet_iff.mpr hw
  have heq := exists_bad_of_two_coloring_heawoodGraph_deleteEdges c' (e.map_adj_iff.mpr huv) hgood'
    (e w) hw'
  simpa [c'] using heq

end CouponColoringObstructions

end PaperLib.SimpleGraph
