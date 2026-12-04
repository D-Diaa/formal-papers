module

public import PaperLib.Analysis.OperatorAlgebras.NoncommutativeGeometry.ConnesGraphMetric.Defs
public import PaperLib.Combinatorics.WeightedGraph.Metric

import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Graph Dirac Operators, Geodesic Walk Distance, and Compactness Attainment

This module specializes Connes' spectral distance to weighted simple graphs, introducing compatible
Dirac matrices, strict graph Dirac operators, extended geodesic walk distances, connected-component
finiteness, compactness attainment of normalized real maximizers, and two-vertex benchmarks.

## Main declarations

* `SimpleGraph.IsCompatibleDirac`, `SimpleGraph.IsDiracOperator`, `SimpleGraph.diracOfWeight`:
  compatible and strict graph Dirac operators, canonical realization from positive symmetric edge
  weights, and closure under edge deletion and induced subgraphs.
* `SimpleGraph.Walk.diracLength`, `SimpleGraph.geodesicDist`,
  `SimpleGraph.geodesicDist_eq_top_iff_not_reachable`,
  `SimpleGraph.IsDiracOperator.geodesicDist_eq_ofReal_weightedDist`,
  `SimpleGraph.geodesicDist_diracOfWeight_eq_ofReal_weightedDist`: extended Dirac walk length and
  geodesic walk distance in `ℝ≥0∞`, pseudometric properties, and agreement with
  `SimpleGraph.weightedDist` on reachable pairs.
* `SimpleGraph.IsCompatibleDirac.connesDist_eq_top_of_not_reachable`,
  `SimpleGraph.IsDiracOperator.connesDist_lt_top_of_reachable`,
  `SimpleGraph.IsDiracOperator.connesDist_eq_top_iff_not_reachable`,
  `SimpleGraph.IsDiracOperator.exists_isAdmissibleDiag_real_eq_connesDist`: connected-component
  characterization of finiteness and compactness attainment of a real admissible maximizer.
* `SimpleGraph.connesDist_top_finTwo_unit`, `SimpleGraph.connesDist_bot_finTwo_unit`: two-vertex
  complete and empty benchmark witnesses.

## Source correspondence

Corresponds to `ConnesGraphMetric/GraphDirac.tex` (`\label{sec:cgm-graph-dirac}`):
* `\label{def:cgm-graph-dirac}`: `SimpleGraph.IsCompatibleDirac`, `SimpleGraph.IsDiracOperator`,
  `SimpleGraph.diracOfWeight`, `SimpleGraph.Walk.diracLength`, `SimpleGraph.geodesicDist`.
* `\label{lem:cgm-graph-dirac-closure}`: `SimpleGraph.IsDiracOperator.isCompatibleDirac`,
  `SimpleGraph.IsCompatibleDirac.deleteEdge`, `SimpleGraph.IsDiracOperator.deleteEdge`,
  `SimpleGraph.IsCompatibleDirac.induce`, `SimpleGraph.IsDiracOperator.induce`,
  `SimpleGraph.isDiracOperator_diracOfWeight`.
* `\label{prop:cgm-graph-attainment}`: `SimpleGraph.Walk.diracLength_reverse`,
  `SimpleGraph.IsDiracOperator.diracLength_eq_ofReal_weight`, `SimpleGraph.geodesicDist_self`,
  `SimpleGraph.geodesicDist_symm`, `SimpleGraph.geodesicDist_triangle`,
  `SimpleGraph.geodesicDist_eq_top_iff_not_reachable`,
  `SimpleGraph.IsDiracOperator.geodesicDist_eq_ofReal_weightedDist`,
  `SimpleGraph.geodesicDist_diracOfWeight_eq_ofReal_weightedDist`,
  `SimpleGraph.IsCompatibleDirac.connesDist_eq_top_of_not_reachable`,
  `SimpleGraph.IsDiracOperator.abs_sub_le_weight_of_isAdmissibleDiag`,
  `SimpleGraph.IsDiracOperator.connesDist_lt_top_of_reachable`,
  `SimpleGraph.IsDiracOperator.connesDist_eq_top_iff_not_reachable`,
  `SimpleGraph.IsDiracOperator.exists_isAdmissibleDiag_real_eq_connesDist`.
* `\label{ex:cgm-two-vertex}`: `SimpleGraph.connesDist_top_finTwo_unit`,
  `SimpleGraph.connesDist_bot_finTwo_unit`.
-/

public section

open scoped Matrix Matrix.Norms.L2Operator ENNReal

namespace SimpleGraph

/-! ### Compatible Dirac matrices and strict graph Dirac operators -/

section DiracOperators
variable {V : Type*}

/-- A real matrix `D : Matrix V V ℝ` is *compatible* with a simple graph `G` if `D` is symmetric,
entrywise nonnegative, and vanishes at every distinct non-adjacent pair `i ≠ j`, `¬ G.Adj i j`. -/
def IsCompatibleDirac (G : SimpleGraph V) (D : Matrix V V ℝ) : Prop :=
  D.IsSymm ∧ (∀ i j, 0 ≤ D i j) ∧ ∀ i j, i ≠ j → ¬ G.Adj i j → D i j = 0

/-- Definitional unfolding of `SimpleGraph.IsCompatibleDirac`. -/
theorem isCompatibleDirac_def (G : SimpleGraph V) (D : Matrix V V ℝ) :
    G.IsCompatibleDirac D =
      (D.IsSymm ∧ (∀ i j, 0 ≤ D i j) ∧ ∀ i j, i ≠ j → ¬ G.Adj i j → D i j = 0) := by rfl

@[simp, grind =] theorem isCompatibleDirac_iff {G : SimpleGraph V} {D : Matrix V V ℝ} :
    G.IsCompatibleDirac D ↔
      D.IsSymm ∧ (∀ i j, 0 ≤ D i j) ∧ ∀ i j, i ≠ j → ¬ G.Adj i j → D i j = 0 := Iff.rfl

/-- Symmetry projection of `SimpleGraph.IsCompatibleDirac`. -/
theorem IsCompatibleDirac.isSymm {G : SimpleGraph V} {D : Matrix V V ℝ}
    (hD : G.IsCompatibleDirac D) : D.IsSymm := hD.1

/-- Entrywise nonnegativity projection of `SimpleGraph.IsCompatibleDirac`. -/
theorem IsCompatibleDirac.nonneg {G : SimpleGraph V} {D : Matrix V V ℝ}
    (hD : G.IsCompatibleDirac D) (i j : V) : 0 ≤ D i j := hD.2.1 i j

/-- Off-diagonal non-edge vanishing of `SimpleGraph.IsCompatibleDirac`. -/
theorem IsCompatibleDirac.eq_zero_of_not_adj {G : SimpleGraph V} {D : Matrix V V ℝ}
    (hD : G.IsCompatibleDirac D) {i j : V} (hij : i ≠ j) (hadj : ¬ G.Adj i j) :
    D i j = 0 := hD.2.2 i j hij hadj

/-- A real matrix `D : Matrix V V ℝ` is a *strict graph Dirac operator* on `G` if `D` is symmetric,
entrywise nonnegative, and for distinct vertices `i ≠ j`, `G.Adj i j ↔ 0 < D i j`. -/
def IsDiracOperator (G : SimpleGraph V) (D : Matrix V V ℝ) : Prop :=
  D.IsSymm ∧ (∀ i j, 0 ≤ D i j) ∧ ∀ i j, i ≠ j → (G.Adj i j ↔ 0 < D i j)

/-- Definitional unfolding of `SimpleGraph.IsDiracOperator`. -/
theorem isDiracOperator_def (G : SimpleGraph V) (D : Matrix V V ℝ) :
    G.IsDiracOperator D =
      (D.IsSymm ∧ (∀ i j, 0 ≤ D i j) ∧ ∀ i j, i ≠ j → (G.Adj i j ↔ 0 < D i j)) := by rfl

@[simp, grind =] theorem isDiracOperator_iff {G : SimpleGraph V} {D : Matrix V V ℝ} :
    G.IsDiracOperator D ↔
      D.IsSymm ∧ (∀ i j, 0 ≤ D i j) ∧ ∀ i j, i ≠ j → (G.Adj i j ↔ 0 < D i j) := Iff.rfl

/-- Symmetry projection of `SimpleGraph.IsDiracOperator`. -/
theorem IsDiracOperator.isSymm {G : SimpleGraph V} {D : Matrix V V ℝ}
    (hD : G.IsDiracOperator D) : D.IsSymm := hD.1

/-- Entrywise nonnegativity projection of `SimpleGraph.IsDiracOperator`. -/
theorem IsDiracOperator.nonneg {G : SimpleGraph V} {D : Matrix V V ℝ}
    (hD : G.IsDiracOperator D) (i j : V) : 0 ≤ D i j := hD.2.1 i j

/-- Off-diagonal adjacency-iff-positivity characterization of `SimpleGraph.IsDiracOperator`. -/
theorem IsDiracOperator.adj_iff_pos {G : SimpleGraph V} {D : Matrix V V ℝ}
    (hD : G.IsDiracOperator D) {i j : V} (hij : i ≠ j) : G.Adj i j ↔ 0 < D i j := hD.2.2 i j hij

/-- Strict positivity of `D i j` on adjacent vertices `G.Adj i j`. -/
theorem IsDiracOperator.pos_of_adj {G : SimpleGraph V} {D : Matrix V V ℝ}
    (hD : G.IsDiracOperator D) {i j : V} (hadj : G.Adj i j) : 0 < D i j :=
  (hD.adj_iff_pos hadj.ne).mp hadj

/-- Every strict graph Dirac operator on `G` is a compatible Dirac matrix on `G`. -/
theorem IsDiracOperator.isCompatibleDirac {G : SimpleGraph V} {D : Matrix V V ℝ}
    (hD : G.IsDiracOperator D) : G.IsCompatibleDirac D :=
  ⟨hD.isSymm, hD.nonneg, fun i j hij hadj ↦
    le_antisymm (not_lt.mp (mt (hD.adj_iff_pos hij).mpr hadj)) (hD.nonneg i j)⟩

/-- Edge deletion preserves `SimpleGraph.IsCompatibleDirac`. -/
theorem IsCompatibleDirac.deleteEdge [DecidableEq V] {G : SimpleGraph V} {D : Matrix V V ℝ}
    (hD : G.IsCompatibleDirac D) (e : Sym2 V) :
    (G.deleteEdges {e}).IsCompatibleDirac (D.deleteEdge e) := by
  refine ⟨hD.isSymm.deleteEdge e, fun i j ↦ ?_, fun i j hij hadj ↦ ?_⟩
  · simp only [Matrix.deleteEdge_apply]; split_ifs <;> [exact le_rfl; exact hD.nonneg i j]
  · simp only [Matrix.deleteEdge_apply]; split_ifs with h
    · rfl
    · refine hD.eq_zero_of_not_adj hij fun hGadj ↦ hadj ?_
      rw [deleteEdges_adj, Set.mem_singleton_iff]; exact ⟨hGadj, fun heq ↦ h ⟨hij, heq⟩⟩

/-- Edge deletion preserves `SimpleGraph.IsDiracOperator`. -/
theorem IsDiracOperator.deleteEdge [DecidableEq V] {G : SimpleGraph V} {D : Matrix V V ℝ}
    (hD : G.IsDiracOperator D) (e : Sym2 V) :
    (G.deleteEdges {e}).IsDiracOperator (D.deleteEdge e) := by
  refine ⟨hD.isSymm.deleteEdge e, fun i j ↦ ?_, fun i j hij ↦ ?_⟩
  · simp only [Matrix.deleteEdge_apply]; split_ifs <;> [exact le_rfl; exact hD.nonneg i j]
  · by_cases he : s(i, j) = e <;>
      simp [deleteEdges_adj, Matrix.deleteEdge_apply, hij, he, hD.adj_iff_pos hij]

/-- Inducing on a vertex subset `S : Set V` preserves `SimpleGraph.IsCompatibleDirac`. -/
theorem IsCompatibleDirac.induce {G : SimpleGraph V} {D : Matrix V V ℝ}
    (hD : G.IsCompatibleDirac D) (S : Set V) :
    (G.induce S).IsCompatibleDirac (D.induceVerts S) :=
  ⟨hD.isSymm.induceVerts S,
    fun i j ↦ by rw [Matrix.induceVerts_apply]; exact hD.nonneg i.1 j.1,
    fun i j hij hadj ↦ by
      rw [Matrix.induceVerts_apply]
      exact hD.eq_zero_of_not_adj (Subtype.coe_ne_coe.mpr hij) hadj⟩

/-- Inducing on a vertex subset `S : Set V` preserves `SimpleGraph.IsDiracOperator`. -/
theorem IsDiracOperator.induce {G : SimpleGraph V} {D : Matrix V V ℝ}
    (hD : G.IsDiracOperator D) (S : Set V) :
    (G.induce S).IsDiracOperator (D.induceVerts S) :=
  ⟨hD.isSymm.induceVerts S,
    fun i j ↦ by rw [Matrix.induceVerts_apply]; exact hD.nonneg i.1 j.1,
    fun i j hij ↦ by
      rw [Matrix.induceVerts_apply]
      exact hD.adj_iff_pos (Subtype.coe_ne_coe.mpr hij)⟩

/-- Canonical graph Dirac matrix `G.diracOfWeight w` associated to an edge-weight function
`w : V → V → ℝ`, with off-diagonal edge entries `(w i j)⁻¹` where `G.Adj i j` and `0` elsewhere. -/
noncomputable def diracOfWeight (G : SimpleGraph V) (w : V → V → ℝ) : Matrix V V ℝ := by
  classical exact Matrix.of fun i j ↦ if G.Adj i j then (w i j)⁻¹ else 0

/-- Indicator characterization of `SimpleGraph.diracOfWeight`. -/
theorem diracOfWeight_def (G : SimpleGraph V) (w : V → V → ℝ) :
    G.diracOfWeight w = Matrix.of fun i j ↦
      {p : V × V | G.Adj p.1 p.2}.indicator (fun p ↦ (w p.1 p.2)⁻¹) (i, j) := by
  classical ext i j; simp [diracOfWeight, Set.indicator_apply]

@[simp, grind =] theorem diracOfWeight_apply (G : SimpleGraph V) (w : V → V → ℝ) (i j : V)
    [Decidable (G.Adj i j)] : G.diracOfWeight w i j = if G.Adj i j then (w i j)⁻¹ else 0 := by
  by_cases h : G.Adj i j <;> simp [diracOfWeight, h]

/-- Evaluation of `G.diracOfWeight w` on an adjacent pair. -/
theorem diracOfWeight_apply_of_adj {G : SimpleGraph V} (w : V → V → ℝ) {i j : V}
    (hadj : G.Adj i j) : G.diracOfWeight w i j = (w i j)⁻¹ := by classical simp [hadj]

/-- Evaluation of `G.diracOfWeight w` on a non-adjacent pair. -/
theorem diracOfWeight_apply_of_not_adj {G : SimpleGraph V} (w : V → V → ℝ) {i j : V}
    (hadj : ¬ G.Adj i j) : G.diracOfWeight w i j = 0 := by classical simp [hadj]

/-- When `w` is a positive symmetric edge weight on `G`, `G.diracOfWeight w` is a strict graph
Dirac operator on `G`. -/
theorem isDiracOperator_diracOfWeight {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : G.IsPosEdgeWeight w) : G.IsDiracOperator (G.diracOfWeight w) := by
  classical
  refine ⟨?_, fun i j ↦ ?_, fun i j _ ↦ ?_⟩
  · ext i j; simp only [Matrix.transpose_apply, diracOfWeight_apply, adj_comm, hw.symm j i]
  · simp only [diracOfWeight_apply]
    split_ifs with hadj <;> [exact inv_nonneg.mpr (hw.nonneg hadj); exact le_rfl]
  · simp only [diracOfWeight_apply]
    split_ifs with hadj
    · exact ⟨fun _ ↦ inv_pos.mpr (hw.pos hadj), fun _ ↦ hadj⟩
    · exact ⟨fun h ↦ (hadj h).elim, fun h ↦ (lt_irrefl (0 : ℝ) h).elim⟩

end DiracOperators

/-! ### Dirac walk lengths and extended geodesic walk distance -/

section GeodesicDist
variable {V : Type*}

/-- Extended Dirac walk length `p.diracLength D ∈ ℝ≥0∞` along a walk `p : G.Walk u v`, summing
`D.edgeWeight` across the edges of `p`. -/
noncomputable def Walk.diracLength {G : SimpleGraph V} (D : Matrix V V ℝ) :
    ∀ {u v : V}, G.Walk u v → ℝ≥0∞
  | _, _, .nil => 0
  | u, _, .cons (v := v) _ p => D.edgeWeight u v + p.diracLength D

@[simp, grind =] theorem Walk.diracLength_nil {G : SimpleGraph V} (D : Matrix V V ℝ) (u : V) :
    (Walk.nil : G.Walk u u).diracLength D = 0 := by rfl

@[simp, grind =] theorem Walk.diracLength_cons {G : SimpleGraph V} (D : Matrix V V ℝ) {u v z : V}
    (h : G.Adj u v) (p : G.Walk v z) :
    (Walk.cons h p).diracLength D = D.edgeWeight u v + p.diracLength D := by rfl

@[simp, grind =] theorem Walk.diracLength_append {G : SimpleGraph V} (D : Matrix V V ℝ)
    {u v z : V} (p : G.Walk u v) (q : G.Walk v z) :
    (p.append q).diracLength D = p.diracLength D + q.diracLength D := by
  induction p <;> simp [*, add_assoc]

/-- Reversing a walk preserves `Walk.diracLength` whenever `D` is symmetric. -/
theorem Walk.diracLength_reverse {G : SimpleGraph V} {D : Matrix V V ℝ} (hD : D.IsSymm)
    {u v : V} (p : G.Walk u v) : p.reverse.diracLength D = p.diracLength D := by
  induction p with
  | nil => simp
  | cons h p ih =>
    rw [Walk.reverse_cons, Walk.diracLength_append, ih, Walk.diracLength_cons, Walk.diracLength_nil,
      add_zero, Walk.diracLength_cons, hD.edgeWeight_symm, add_comm]

/-- For a strict graph Dirac operator `D`, the extended walk length `p.diracLength D` equals
`ENNReal.ofReal (p.weight (fun i j ↦ (D i j)⁻¹))`. -/
theorem IsDiracOperator.diracLength_eq_ofReal_weight {G : SimpleGraph V} {D : Matrix V V ℝ}
    (hD : G.IsDiracOperator D) {u v : V} (p : G.Walk u v) :
    p.diracLength D = ENNReal.ofReal (p.weight (fun i j ↦ (D i j)⁻¹)) := by
  induction p with
  | nil => simp
  | cons hadj p ih =>
    have hpos : 0 < D _ _ := hD.pos_of_adj hadj
    have hwnn : 0 ≤ p.weight (fun i j ↦ (D i j)⁻¹) :=
      p.weight_nonneg fun _ _ h ↦ inv_nonneg.mpr (hD.pos_of_adj h).le
    rw [Walk.diracLength_cons, ih, Matrix.edgeWeight_of_pos hpos, Walk.weight_cons,
      ENNReal.ofReal_add (inv_nonneg.mpr hpos.le) hwnn]

/-- Extended geodesic walk distance `G.geodesicDist D x y ∈ ℝ≥0∞` induced by `D`, defined as the
infimum of `p.diracLength D` over all walks `p : G.Walk x y` (hence `⊤` when no walk exists). -/
noncomputable def geodesicDist (G : SimpleGraph V) (D : Matrix V V ℝ) (x y : V) : ℝ≥0∞ :=
  ⨅ p : G.Walk x y, p.diracLength D

/-- Definitional unfolding of `SimpleGraph.geodesicDist`. -/
theorem geodesicDist_def (G : SimpleGraph V) (D : Matrix V V ℝ) (x y : V) :
    G.geodesicDist D x y = ⨅ p : G.Walk x y, p.diracLength D := by rfl

/-- `G.geodesicDist D x y` is bounded above by the length of any walk from `x` to `y`. -/
theorem geodesicDist_le_diracLength {G : SimpleGraph V} (D : Matrix V V ℝ) {x y : V}
    (p : G.Walk x y) : G.geodesicDist D x y ≤ p.diracLength D := iInf_le _ p

/-- The geodesic walk distance from any vertex to itself is `0`. -/
@[simp, grind =] theorem geodesicDist_self (G : SimpleGraph V) (D : Matrix V V ℝ) (x : V) :
    G.geodesicDist D x x = 0 :=
  le_antisymm ((geodesicDist_le_diracLength D Walk.nil).trans_eq (Walk.diracLength_nil D x)) bot_le

/-- Symmetry of `SimpleGraph.geodesicDist` when `D` is symmetric. -/
theorem geodesicDist_symm {G : SimpleGraph V} {D : Matrix V V ℝ} (hD : D.IsSymm) (x y : V) :
    G.geodesicDist D x y = G.geodesicDist D y x := by
  refine le_antisymm (le_iInf fun q ↦ ?_) (le_iInf fun p ↦ ?_)
  · exact (geodesicDist_le_diracLength D q.reverse).trans_eq (q.diracLength_reverse hD)
  · exact (geodesicDist_le_diracLength D p.reverse).trans_eq (p.diracLength_reverse hD)

/-- Triangle inequality for `SimpleGraph.geodesicDist` in `ℝ≥0∞`. -/
theorem geodesicDist_triangle (G : SimpleGraph V) (D : Matrix V V ℝ) (x y z : V) :
    G.geodesicDist D x z ≤ G.geodesicDist D x y + G.geodesicDist D y z := by
  rw [geodesicDist_def G D x y, geodesicDist_def G D y z, ENNReal.iInf_add]
  refine le_iInf fun p ↦ ?_; rw [ENNReal.add_iInf]; refine le_iInf fun q ↦ ?_
  rw [← Walk.diracLength_append]; exact geodesicDist_le_diracLength D (p.append q)

/-- For a strict graph Dirac operator `D` on `G`, `G.geodesicDist D x y = ⊤` if and only if `x` and
`y` are not reachable in `G`. -/
theorem geodesicDist_eq_top_iff_not_reachable {G : SimpleGraph V} {D : Matrix V V ℝ}
    (hD : G.IsDiracOperator D) {x y : V} : G.geodesicDist D x y = ⊤ ↔ ¬ G.Reachable x y := by
  refine ⟨fun htop ⟨p⟩ ↦ ?_, fun hnot ↦ ?_⟩
  · have hlt : G.geodesicDist D x y < ⊤ := (geodesicDist_le_diracLength D p).trans_lt
      (by rw [hD.diracLength_eq_ofReal_weight p]; exact ENNReal.ofReal_lt_top)
    exact hlt.ne htop
  · have : IsEmpty (G.Walk x y) := ⟨fun p ↦ hnot ⟨p⟩⟩
    simp [geodesicDist_def]

/-- When `D` is a strict graph Dirac operator on `G` and `G.Reachable x y`, `G.geodesicDist D x y`
agrees with `ENNReal.ofReal (G.weightedDist (fun i j ↦ (D i j)⁻¹) x y)`. -/
theorem IsDiracOperator.geodesicDist_eq_ofReal_weightedDist {G : SimpleGraph V} {D : Matrix V V ℝ}
    (hD : G.IsDiracOperator D) {x y : V} (hxy : G.Reachable x y) :
    G.geodesicDist D x y = ENNReal.ofReal (G.weightedDist (fun i j ↦ (D i j)⁻¹) x y) := by
  let w : V → V → ℝ := fun i j ↦ (D i j)⁻¹
  have hw : ∀ ⦃u v : V⦄, G.Adj u v → 0 ≤ w u v :=
    fun _ _ h ↦ inv_nonneg.mpr (hD.pos_of_adj h).le
  refine le_antisymm ?_ ?_
  · have ⟨p₀⟩ := hxy
    have hne : {r : ℝ | ∃ p : G.Walk x y, p.weight w = r}.Nonempty := ⟨p₀.weight w, p₀, rfl⟩
    have hfin : G.geodesicDist D x y ≠ ⊤ := fun htop ↦
      (geodesicDist_eq_top_iff_not_reachable hD).mp htop hxy
    have hle_wt : (G.geodesicDist D x y).toReal ≤ G.weightedDist w x y := by
      rw [weightedDist_def]; refine le_csInf hne ?_; rintro _ ⟨p, rfl⟩
      have hp := geodesicDist_le_diracLength D p
      rw [hD.diracLength_eq_ofReal_weight p] at hp
      exact ENNReal.toReal_le_of_le_ofReal (p.weight_nonneg hw) hp
    calc G.geodesicDist D x y = ENNReal.ofReal (G.geodesicDist D x y).toReal :=
          (ENNReal.ofReal_toReal hfin).symm
      _ ≤ ENNReal.ofReal (G.weightedDist w x y) := ENNReal.ofReal_le_ofReal hle_wt
  · refine le_iInf fun p ↦ ?_
    rw [hD.diracLength_eq_ofReal_weight p]
    exact ENNReal.ofReal_le_ofReal (weightedDist_le_weight hw p)

/-- For a positive symmetric edge weight `w`, `G.geodesicDist (G.diracOfWeight w) x y` equals
`ENNReal.ofReal (G.weightedDist w x y)` whenever `G.Reachable x y`. -/
theorem geodesicDist_diracOfWeight_eq_ofReal_weightedDist {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : G.IsPosEdgeWeight w) {x y : V} (hxy : G.Reachable x y) :
    G.geodesicDist (G.diracOfWeight w) x y = ENNReal.ofReal (G.weightedDist w x y) := by
  rw [(isDiracOperator_diracOfWeight hw).geodesicDist_eq_ofReal_weightedDist hxy]
  have hwalk_eq : ∀ {u v : V} (p : G.Walk u v),
      p.weight (fun i j ↦ (G.diracOfWeight w i j)⁻¹) = p.weight w := by
    intro u v p; induction p with
    | nil => rfl
    | cons hadj p ih =>
      rw [Walk.weight_cons, Walk.weight_cons, ih, diracOfWeight_apply_of_adj w hadj, inv_inv]
  rw [weightedDist_def, weightedDist_def]; congr 2; ext r
  exact ⟨fun ⟨p, hp⟩ ↦ ⟨p, (hwalk_eq p).symm.trans hp⟩,
    fun ⟨p, hp⟩ ↦ ⟨p, (hwalk_eq p).trans hp⟩⟩

end GeodesicDist

/-! ### Component finiteness, compactness attainment, and two-vertex benchmarks -/

section AttainmentAndComponents
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- If `D` is compatible with `G` and `x, y` lie in distinct connected components
(`¬ G.Reachable x y`), then `D.connesDist x y = ⊤`. -/
theorem IsCompatibleDirac.connesDist_eq_top_of_not_reachable {G : SimpleGraph V}
    {D : Matrix V V ℝ} (hD : G.IsCompatibleDirac D) {x y : V} (hxy : ¬ G.Reachable x y) :
    D.connesDist x y = ⊤ := by
  classical
  refine ENNReal.eq_top_of_forall_nnreal_le fun r ↦ ?_
  let b : V → ℝ := fun u ↦ if G.Reachable x u then (r : ℝ) else 0
  have hcomm : ⁅Matrix.diagonal b, D⁆ = 0 := by
    ext i j; rw [Matrix.commutator_diagonal_apply, Matrix.zero_apply]
    by_cases hij : i = j
    · subst hij; simp
    · by_cases hadj : G.Adj i j
      · have hiff : G.Reachable x i ↔ G.Reachable x j :=
          ⟨fun h ↦ h.trans hadj.reachable, fun h ↦ h.trans hadj.symm.reachable⟩
        simp [b, hiff]
      · rw [hD.eq_zero_of_not_adj hij hadj, mul_zero]
  have hb : D.IsAdmissibleDiag b := by
    rw [Matrix.isAdmissibleDiag_real_iff, hcomm, norm_zero]; exact zero_le_one
  have hle := Matrix.le_connesDist_of_isAdmissibleDiag_real hb x y
  simpa [b, Reachable.rfl, hxy, abs_of_nonneg r.coe_nonneg] using hle

/-- Along any walk `p : G.Walk u v` of a strict graph Dirac operator `D`, every real `D`-admissible
diagonal `a` satisfies `|a u - a v| ≤ p.weight (fun i j ↦ (D i j)⁻¹)`. -/
theorem IsDiracOperator.abs_sub_le_weight_of_isAdmissibleDiag {G : SimpleGraph V}
    {D : Matrix V V ℝ} (hD : G.IsDiracOperator D) {a : V → ℝ} (ha : D.IsAdmissibleDiag a)
    {u v : V} (p : G.Walk u v) : |a u - a v| ≤ p.weight (fun i j ↦ (D i j)⁻¹) := by
  have hnorm : ‖⁅Matrix.diagonal a, D⁆‖ ≤ 1 := Matrix.isAdmissibleDiag_real_iff.mp ha
  induction p with
  | nil => simp
  | cons hadj q ih =>
    rename_i u₀ w₀ v₀
    have hpos : 0 < D u₀ w₀ := hD.pos_of_adj hadj
    have hentry : ‖(⁅Matrix.diagonal a, D⁆) u₀ w₀‖ ≤ 1 :=
      (Matrix.norm_apply_le_l2_opNorm (⁅Matrix.diagonal a, D⁆) u₀ w₀).trans hnorm
    rw [Matrix.commutator_diagonal_apply, Real.norm_eq_abs, abs_mul, abs_of_pos hpos] at hentry
    have hstep : |a u₀ - a w₀| ≤ (D u₀ w₀)⁻¹ := by
      rw [← one_div]; exact (le_div_iff₀ hpos).mpr hentry
    rw [Walk.weight_cons]; exact (abs_sub_le (a u₀) (a w₀) (a v₀)).trans (add_le_add hstep ih)

/-- If `D` is a strict graph Dirac operator on `G` and `G.Reachable x y`, then
`D.connesDist x y < ⊤`. -/
theorem IsDiracOperator.connesDist_lt_top_of_reachable {G : SimpleGraph V} {D : Matrix V V ℝ}
    (hD : G.IsDiracOperator D) {x y : V} (hxy : G.Reachable x y) : D.connesDist x y < ⊤ := by
  obtain ⟨p⟩ := hxy
  have hle : D.connesDist x y ≤ ENNReal.ofReal (p.weight (fun i j ↦ (D i j)⁻¹)) := by
    rw [Matrix.connesDist_le_iff_real]; intro a ha
    exact ENNReal.ofReal_le_ofReal (hD.abs_sub_le_weight_of_isAdmissibleDiag ha p)
  exact hle.trans_lt ENNReal.ofReal_lt_top

/-- For a strict graph Dirac operator `D` on `G`, `D.connesDist x y = ⊤` if and only if `x` and `y`
lie in distinct connected components (`¬ G.Reachable x y`). -/
theorem IsDiracOperator.connesDist_eq_top_iff_not_reachable {G : SimpleGraph V}
    {D : Matrix V V ℝ} (hD : G.IsDiracOperator D) {x y : V} :
    D.connesDist x y = ⊤ ↔ ¬ G.Reachable x y :=
  ⟨fun htop hxy ↦ (hD.connesDist_lt_top_of_reachable hxy).ne htop,
    hD.isCompatibleDirac.connesDist_eq_top_of_not_reachable⟩

/-- **Compactness attainment for Connes spectral distance**: if `D` is a strict graph Dirac operator
on a finite graph `G` and `G.Reachable x y`, there exists a real `D`-admissible diagonal `a : V → ℝ`
normalized by `a y = 0` and `0 ≤ a x` such that `ENNReal.ofReal (a x - a y) = D.connesDist x y`. -/
theorem IsDiracOperator.exists_isAdmissibleDiag_real_eq_connesDist {G : SimpleGraph V}
    {D : Matrix V V ℝ} (hD : G.IsDiracOperator D) {x y : V} (hxy : G.Reachable x y) :
    ∃ a : V → ℝ, D.IsAdmissibleDiag a ∧ a y = 0 ∧ 0 ≤ a x ∧
      ENNReal.ofReal (a x - a y) = D.connesDist x y := by
  classical
  let w : V → V → ℝ := fun i j ↦ (D i j)⁻¹
  have hw : ∀ ⦃u v : V⦄, G.Adj u v → 0 ≤ w u v :=
    fun _ _ h ↦ inv_nonneg.mpr (hD.pos_of_adj h).le
  let R : V → ℝ := fun u ↦ if h : G.Reachable y u then h.some.weight w else 0
  have hR_nonneg (u : V) : 0 ≤ R u := by
    dsimp only [R]; split_ifs with h <;> [exact h.some.weight_nonneg hw; exact le_rfl]
  let box : Set (V → ℝ) := Set.pi Set.univ fun u ↦ Set.Icc (-R u) (R u)
  let admSet : Set (V → ℝ) := {a : V → ℝ | D.IsAdmissibleDiag a ∧ a y = 0 ∧ 0 ≤ a x}
  let Kset : Set (V → ℝ) := box ∩ admSet
  have hcont_comm : Continuous (fun a : V → ℝ ↦ ⁅Matrix.diagonal a, D⁆) := by
    refine continuous_matrix fun i j ↦ ?_; simp only [Matrix.commutator_diagonal_apply]
    exact ((continuous_apply i).sub (continuous_apply j)).mul continuous_const
  have hadm_closed : IsClosed admSet := by
    have h1 : IsClosed {a : V → ℝ | D.IsAdmissibleDiag a} := by
      simp_rw [Matrix.isAdmissibleDiag_real_iff]
      exact isClosed_le (continuous_norm.comp hcont_comm) continuous_const
    exact h1.inter ((isClosed_eq (continuous_apply y) continuous_const).inter
      (isClosed_le continuous_const (continuous_apply x)))
  have hK_compact : IsCompact Kset :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).inter_right hadm_closed
  have h0_mem : (0 : V → ℝ) ∈ Kset :=
    ⟨fun u _ ↦ ⟨by simp [hR_nonneg u], by simp [hR_nonneg u]⟩,
      Matrix.isAdmissibleDiag_zero D, rfl, le_rfl⟩
  obtain ⟨a, haK, hamax⟩ := hK_compact.exists_isMaxOn ⟨0, h0_mem⟩ (continuous_apply x).continuousOn
  refine ⟨a, haK.2.1, haK.2.2.1, haK.2.2.2, ?_⟩
  rw [haK.2.2.1, sub_zero]; refine le_antisymm ?_ ?_
  · have hle := Matrix.le_connesDist_of_isAdmissibleDiag_real haK.2.1 x y
    rwa [haK.2.2.1, sub_zero, abs_of_nonneg haK.2.2.2] at hle
  · rw [Matrix.connesDist_le_iff_real]; intro b hb
    let ε : ℝ := if b y ≤ b x then 1 else -1
    let b' : V → ℝ := fun u ↦ if G.Reachable y u then ε * (b u - b y) else 0
    have hε_abs : |ε| = 1 := by dsimp only [ε]; split_ifs <;> norm_num
    let P : Matrix V V ℝ := Matrix.diagonal fun u ↦ if G.Reachable y u then (1 : ℝ) else 0
    have hP_norm : ‖P‖ ≤ 1 := by
      rw [Matrix.l2_opNorm_diagonal]
      exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun u ↦ by split_ifs <;> simp
    have hcomm_eq : ⁅Matrix.diagonal b', D⁆ = ε • (P * ⁅Matrix.diagonal b, D⁆ * P) := by
      ext i j
      simp only [P, Matrix.commutator_diagonal_apply, Matrix.smul_apply, Matrix.mul_diagonal,
        Matrix.diagonal_mul, smul_eq_mul]
      by_cases hij : i = j
      · subst hij; simp
      · by_cases hi : G.Reachable y i <;> by_cases hj : G.Reachable y j
        · simp only [b', hi, hj, ↓reduceIte]; ring
        · simp [b', hi, hj, hD.isCompatibleDirac.eq_zero_of_not_adj hij
            (fun hadj ↦ hj (hi.trans hadj.reachable))]
        · simp [b', hi, hj, hD.isCompatibleDirac.eq_zero_of_not_adj hij
            (fun hadj ↦ hi (hj.trans hadj.symm.reachable))]
        · simp [b', hi, hj]
    have hb'_adm : D.IsAdmissibleDiag b' := by
      rw [Matrix.isAdmissibleDiag_real_iff, hcomm_eq, norm_smul, Real.norm_eq_abs, hε_abs, one_mul]
      have hb_norm : ‖⁅Matrix.diagonal b, D⁆‖ ≤ 1 := Matrix.isAdmissibleDiag_real_iff.mp hb
      have hPM : ‖P * ⁅Matrix.diagonal b, D⁆‖ ≤ 1 := (Matrix.l2_opNorm_mul _ _).trans
        ((mul_le_mul hP_norm hb_norm (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))
      exact (Matrix.l2_opNorm_mul _ _).trans
        ((mul_le_mul hPM hP_norm (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))
    have hb'_x : b' x = |b x - b y| := by
      simp only [b', hxy.symm, ↓reduceIte, ε]; split_ifs with hle
      · rw [one_mul, abs_of_nonneg (sub_nonneg.mpr hle)]
      · rw [neg_one_mul, abs_of_neg (sub_neg.mpr (not_le.mp hle))]
    have hb'_mem : b' ∈ Kset := by
      refine ⟨fun u _ ↦ ?_, hb'_adm, by simp [b', Reachable.rfl], hb'_x ▸ abs_nonneg _⟩
      rw [Set.mem_Icc, ← abs_le]; dsimp only [b', R]; split_ifs with hu
      · rw [abs_mul, hε_abs, one_mul, abs_sub_comm]
        exact hD.abs_sub_le_weight_of_isAdmissibleDiag hb hu.some
      · simp
    exact hb'_x ▸ ENNReal.ofReal_le_ofReal (isMaxOn_iff.mp hamax b' hb'_mem)

/-- Positive benchmark witness: on the two-vertex complete graph `(⊤ : SimpleGraph (Fin 2))` with
unit edge weight `1`, the Connes spectral distance between `0` and `1` equals `1`. -/
theorem connesDist_top_finTwo_unit :
    ((⊤ : SimpleGraph (Fin 2)).diracOfWeight (fun _ _ ↦ 1)).connesDist 0 1 = 1 := by
  let G : SimpleGraph (Fin 2) := ⊤
  let D : Matrix (Fin 2) (Fin 2) ℝ := G.diracOfWeight (fun _ _ ↦ 1)
  have hD : G.IsDiracOperator D := isDiracOperator_diracOfWeight (isPosEdgeWeight_const G one_pos)
  have hadj01 : G.Adj 0 1 := by simp [G]
  refine le_antisymm ?_ ?_
  · rw [Matrix.connesDist_le_iff_real]; intro a ha
    have hw := hD.abs_sub_le_weight_of_isAdmissibleDiag ha (Walk.cons hadj01 Walk.nil)
    simp only [Walk.weight_cons, Walk.weight_nil, add_zero, D,
      diracOfWeight_apply_of_adj _ hadj01, inv_one] at hw
    exact (ENNReal.ofReal_le_ofReal hw).trans_eq ENNReal.ofReal_one
  · let a : Fin 2 → ℝ := ![1, 0]
    let M : Matrix (Fin 2) (Fin 2) ℝ := ⁅Matrix.diagonal a, D⁆
    have hMM : Mᴴ * M = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [M, D, G, a, Matrix.mul_apply, Fin.sum_univ_two, Matrix.commutator_diagonal_apply]
    have hM_sq : ‖M‖ * ‖M‖ ≤ 1 := by
      rw [← Matrix.l2_opNorm_conjTranspose_mul_self M, hMM]; exact Matrix.l2_opNorm_one_le
    have ha : D.IsAdmissibleDiag a :=
      Matrix.isAdmissibleDiag_real_iff.mpr (by nlinarith [norm_nonneg M])
    simpa [a] using Matrix.le_connesDist_of_isAdmissibleDiag_real ha 0 1

/-- Negative (disconnected) benchmark witness: on the two-vertex empty graph
`(⊥ : SimpleGraph (Fin 2))` with unit weight, the Connes spectral distance between `0` and `1` is
`⊤`. -/
theorem connesDist_bot_finTwo_unit :
    ((⊥ : SimpleGraph (Fin 2)).diracOfWeight (fun _ _ ↦ 1)).connesDist 0 1 = ⊤ :=
  (isDiracOperator_diracOfWeight (isPosEdgeWeight_const _ one_pos)).isCompatibleDirac
    |>.connesDist_eq_top_of_not_reachable (by simp)

end AttainmentAndComponents

end SimpleGraph
