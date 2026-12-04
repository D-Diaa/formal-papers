/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.KnotTheory.Alternating.TaitGraphSpanningTreeDet.CheckerboardTaitGraph
public import PaperLib.KnotTheory.Alternating.TaitGraphSpanningTreeDet.ReducedAlexanderDet

import PaperLib.KnotTheory.Alternating.TaitGraphSpanningTreeDet.MultigraphMatrixTree
import PaperLib.KnotTheory.PDCode.Alternating
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Combinatorics.Graph.Basic
import Mathlib.Combinatorics.Graph.Subgraph
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Polynomial.Laurent.Basic
import TauCeti.Combinatorics.Graph.Connectivity.Isomorphism
import TauCeti.GroupTheory.Perm.OrbitCount.Basic
import TauCeti.KnotTheory.PDCode.Planar

/-!
# Alternating Tait Multigraphs, Planar Spanning-Tree Duality, and Knot Determinants

Building on `MultigraphMatrixTree`, `CheckerboardTaitGraph`, and `ReducedAlexanderDet`, this
module proves the main structural theorems linking reduced alternating knot diagrams, their
checkerboard Tait multigraphs `G_B(D)` and `G_W(D)`, and the Fox/Alexander knot determinant, all
under standard Lean axioms:

1. **Reduced alternating characterization** (`isReducedAlternating_noIsthmusNoLoop_iff`,
   `isReducedAlternating_noIsthmusNoLoop_white_iff`): an alternating connected planar diagram is
   reduced iff every edge of `G_B(D)` (or `G_W(D)`) is neither a self-loop nor a bridge.
2. **Kirchhoff matrix--tree identity for knot determinants**
   (`spanningTreeCount_blackTaitMultigraph_eq_foxDeterminant`,
   `taitCheckerboardGraph_spanningTree_knotDet`): `τ(G_B(D)) = τ(G_W(D)) = foxDeterminant D`,
   and `τ(G_B(O.toPDCode)) = |laurentEval (-1) (normalizedAlexanderPoly O)|` on single-component
   knots.
3. **Crossing-number lower bound** (`crossingCount_le_spanningTreeCount_of_reducedAlternating`,
   `crossingCount_le_foxDeterminant_of_reducedAlternating`): `n ≤ τ(G_B(D)) = foxDeterminant D`.
4. **`4`-regular crossing multigraph** (`PDEdge`, `overHalf`, `underHalf`, `crossGraph`,
   `connected_crossGraph`, `connected_crossGraph_deleteEdges`).
-/

public section

namespace KnotTheory.AlternatingKauffmanAlex

open Set Matrix TauCeti TauCeti.PDCode
open scoped Graph LaurentPolynomial

/-! ### 1. Reduced Alternating Characterization -/

section ReducedAlternating

/-- **Reduced alternating characterization (black Tait multigraph)**: for a connected planar
alternating diagram `D : PDCode n` with `1 ≤ n`, `D` is reduced iff every edge of
`blackTaitMultigraph D hAlt` is neither a self-loop nor a bridge (isthmus). -/
theorem isReducedAlternating_noIsthmusNoLoop_iff {n : ℕ} (D : PDCode n) (hAlt : D.IsAlternating)
    (hPlan : D.IsPlanar) (hConn : D.toPermutationTriple.IsConnected) (hn : 1 ≤ n) :
    D.IsReduced ↔ ∀ i : Fin n,
      ¬ IsLoop (blackTaitMultigraph D hAlt) i ∧ ¬ (blackTaitMultigraph D hAlt).IsBridge i := by
  rw [isReduced_iff_forall_not_isLoop_black_white D hAlt]
  refine forall_congr' fun i ↦ and_congr_right fun _ ↦ ?_
  rw [← isBridge_blackTaitMultigraph_iff_isLoop_white D hAlt hPlan hConn hn i]

/-- **Reduced alternating characterization (white Tait multigraph)**: `D` is reduced iff every edge
of `whiteTaitMultigraph D hAlt` is neither a self-loop nor a bridge (isthmus). -/
theorem isReducedAlternating_noIsthmusNoLoop_white_iff {n : ℕ} (D : PDCode n)
    (hAlt : D.IsAlternating) (hPlan : D.IsPlanar) (hConn : D.toPermutationTriple.IsConnected)
    (hn : 1 ≤ n) :
    D.IsReduced ↔ ∀ i : Fin n,
      ¬ IsLoop (whiteTaitMultigraph D hAlt) i ∧ ¬ (whiteTaitMultigraph D hAlt).IsBridge i := by
  rw [isReduced_iff_forall_not_isLoop_black_white D hAlt]
  refine forall_congr' fun i ↦ ?_
  rw [← isBridge_whiteTaitMultigraph_iff_isLoop_black D hAlt hPlan hConn hn i, and_comm]

end ReducedAlternating


/-! ### 2. Diagram Edges and the `4`-Regular Crossing Multigraph -/

section CrossingMultigraph

private lemma exists_overHalf {n : ℕ} (D : PDCode n) (hAlt : D.IsAlternating) (e : PDEdge D) :
    ∃ h : Fin (4 * n), pdEdge D h = e ∧ D.halfEdgeIsOver h = true := by
  obtain ⟨h, rfl⟩ := pdEdge_surjective D e
  cases hb : D.halfEdgeIsOver h
  · exact ⟨D.edgePair.val h, pdEdge_edgePair D h,
      by rw [(PDCode.isAlternating_iff.mp hAlt) h, hb]; rfl⟩
  · exact ⟨h, rfl, hb⟩

/-- Unique over-half-edge of `e : PDEdge D` in an alternating diagram. -/
noncomputable def overHalf {n : ℕ} (D : PDCode n) (hAlt : D.IsAlternating) (e : PDEdge D) :
    Fin (4 * n) :=
  Classical.choose (exists_overHalf D hAlt e)

theorem pdEdge_overHalf {n : ℕ} (D : PDCode n) (hAlt : D.IsAlternating) (e : PDEdge D) :
    pdEdge D (overHalf D hAlt e) = e :=
  (Classical.choose_spec (exists_overHalf D hAlt e)).1

theorem halfEdgeIsOver_overHalf {n : ℕ} (D : PDCode n) (hAlt : D.IsAlternating)
    (e : PDEdge D) : D.halfEdgeIsOver (overHalf D hAlt e) = true :=
  (Classical.choose_spec (exists_overHalf D hAlt e)).2

/-- Unique under-half-edge of `e : PDEdge D` in an alternating diagram. -/
noncomputable def underHalf {n : ℕ} (D : PDCode n) (hAlt : D.IsAlternating) (e : PDEdge D) :
    Fin (4 * n) :=
  D.edgePair.val (overHalf D hAlt e)

theorem underHalf_def {n : ℕ} (D : PDCode n) (hAlt : D.IsAlternating) (e : PDEdge D) :
    underHalf D hAlt e = D.edgePair.val (overHalf D hAlt e) := by rfl

theorem pdEdge_underHalf {n : ℕ} (D : PDCode n) (hAlt : D.IsAlternating) (e : PDEdge D) :
    pdEdge D (underHalf D hAlt e) = e := by
  rw [underHalf, pdEdge_edgePair, pdEdge_overHalf]

theorem halfEdgeIsOver_underHalf {n : ℕ} (D : PDCode n) (hAlt : D.IsAlternating)
    (e : PDEdge D) : D.halfEdgeIsOver (underHalf D hAlt e) = false := by
  rw [underHalf, (PDCode.isAlternating_iff.mp hAlt), halfEdgeIsOver_overHalf]; rfl

theorem overHalf_eq_of {n : ℕ} (D : PDCode n) (hAlt : D.IsAlternating) {e : PDEdge D}
    {h : Fin (4 * n)} (he : pdEdge D h = e) (ho : D.halfEdgeIsOver h = true) :
    overHalf D hAlt e = h := by
  rcases (pdEdge_eq_edge_iff D _ _).mp ((pdEdge_overHalf D hAlt e).trans he.symm) with h1 | h2
  · exact h1
  · have h3 := halfEdgeIsOver_overHalf D hAlt e
    rw [h2, (PDCode.isAlternating_iff.mp hAlt) h, ho] at h3; exact (Bool.false_ne_true h3).elim

theorem underHalf_eq_of {n : ℕ} (D : PDCode n) (hAlt : D.IsAlternating) {e : PDEdge D}
    {h : Fin (4 * n)} (he : pdEdge D h = e) (hu : D.halfEdgeIsOver h = false) :
    underHalf D hAlt e = h := by
  have h1 := overHalf_eq_of D hAlt (by rw [pdEdge_edgePair, he])
    (by rw [(PDCode.isAlternating_iff.mp hAlt) h, hu]; rfl)
  rw [underHalf, h1, D.edgePair.prop.involutive]

/-- The crossing index incident to half-edge `h : Fin (4 * n)`. -/
def halfCrossing {n : ℕ} (D : PDCode n) (h : Fin (4 * n)) : Fin n :=
  ((PDCode.crossingSlotEquiv n).symm (D.halfEdge.symm h)).1

theorem halfCrossing_def {n : ℕ} (D : PDCode n) (h : Fin (4 * n)) :
    halfCrossing D h = ((PDCode.crossingSlotEquiv n).symm (D.halfEdge.symm h)).1 := by rfl

theorem halfCrossing_crossing {n : ℕ} (D : PDCode n) (i : Fin n) (s : Fin 4) :
    halfCrossing D (D.crossing i s) = i := by simp [halfCrossing, PDCode.crossing_apply]

@[simp] theorem halfCrossing_crossingRotation {n : ℕ} (D : PDCode n) (h : Fin (4 * n)) :
    halfCrossing D (D.crossingRotation h) = halfCrossing D h := by
  obtain ⟨⟨i, s⟩, hs_eq⟩ := ((PDCode.crossingSlotEquiv n).trans D.halfEdge).surjective h
  have hEqC : D.crossing i s = h := (D.crossing_apply i s).trans hs_eq
  subst hEqC
  have hcr : D.crossingRotation (D.crossing i s) = D.crossing i (s + 1) := by
    rw [D.crossing_apply]; exact D.crossingRotation_crossing i s
  rw [hcr, halfCrossing_crossing, halfCrossing_crossing]

/-- The crossing at the over-end of `e : PDEdge D`. -/
noncomputable def overCrossing {n : ℕ} (D : PDCode n) (hAlt : D.IsAlternating)
    (e : PDEdge D) : Fin n :=
  halfCrossing D (overHalf D hAlt e)

theorem overCrossing_def {n : ℕ} (D : PDCode n) (hAlt : D.IsAlternating) (e : PDEdge D) :
    overCrossing D hAlt e = halfCrossing D (overHalf D hAlt e) := by rfl

theorem overCrossing_pdEdge_crossing_of_isOver {n : ℕ} (D : PDCode n) (hAlt : D.IsAlternating)
    (i : Fin n) (s : Fin 4) (ho : D.isOver i s = true) :
    overCrossing D hAlt (pdEdge D (D.crossing i s)) = i := by
  rw [overCrossing_def, overHalf_eq_of D hAlt rfl (by rw [D.halfEdgeIsOver_crossing, ho]),
    halfCrossing_crossing]

/-- The crossing at the under-end of `e : PDEdge D`. -/
noncomputable def underCrossing {n : ℕ} (D : PDCode n) (hAlt : D.IsAlternating)
    (e : PDEdge D) : Fin n :=
  halfCrossing D (underHalf D hAlt e)

theorem underCrossing_def {n : ℕ} (D : PDCode n) (hAlt : D.IsAlternating) (e : PDEdge D) :
    underCrossing D hAlt e = halfCrossing D (underHalf D hAlt e) := by rfl

theorem underCrossing_pdEdge_crossing_of_not_isOver {n : ℕ} (D : PDCode n)
    (hAlt : D.IsAlternating) (i : Fin n) (s : Fin 4) (hu : D.isOver i s = false) :
    underCrossing D hAlt (pdEdge D (D.crossing i s)) = i := by
  rw [underCrossing_def, underHalf_eq_of D hAlt rfl (by rw [D.halfEdgeIsOver_crossing, hu]),
    halfCrossing_crossing]

/-- The black face incident to `e : PDEdge D`. -/
noncomputable def blackOfEdge {n : ℕ} (D : PDCode n) (hAlt : D.IsAlternating)
    (e : PDEdge D) : BlackFace D hAlt :=
  ⟨D.face (overHalf D hAlt e), by rw [faceIsOver_face D hAlt, halfEdgeIsOver_overHalf]⟩

@[simp] theorem blackOfEdge_val {n : ℕ} (D : PDCode n) (hAlt : D.IsAlternating) (e : PDEdge D) :
    (blackOfEdge D hAlt e).1 = D.face (overHalf D hAlt e) := by rfl

/-- The white face incident to `e : PDEdge D`. -/
noncomputable def whiteOfEdge {n : ℕ} (D : PDCode n) (hAlt : D.IsAlternating)
    (e : PDEdge D) : WhiteFace D hAlt :=
  ⟨D.face (underHalf D hAlt e), by rw [faceIsOver_face D hAlt, halfEdgeIsOver_underHalf]⟩

@[simp] theorem whiteOfEdge_val {n : ℕ} (D : PDCode n) (hAlt : D.IsAlternating) (e : PDEdge D) :
    (whiteOfEdge D hAlt e).1 = D.face (underHalf D hAlt e) := by rfl

theorem blackOfEdge_crossing {n : ℕ} (D : PDCode n) (hAlt : D.IsAlternating)
    (i : Fin n) (s : Fin 4) :
    (blackOfEdge D hAlt (pdEdge D (D.crossing i s))).1 =
      if D.isOver i s then D.face (D.crossing i s) else D.face (D.crossing i (s - 1)) := by
  cases hs : D.isOver i s
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hoh := overHalf_eq_of D hAlt (pdEdge_edgePair D _)
      (by rw [(PDCode.isAlternating_iff.mp hAlt), D.halfEdgeIsOver_crossing, hs]; rfl)
    change D.face (overHalf D hAlt (pdEdge D (D.crossing i s))) = _
    rw [hoh]
    have hfp : D.facePerm (D.crossing i (s - 1)) = D.edgePair.val (D.crossing i s) := by
      rw [PDCode.facePerm_apply]; simp [sub_add_cancel]
    rw [← hfp, D.face_facePerm]
  · simp only [↓reduceIte]
    have hoh := overHalf_eq_of D hAlt rfl (by rw [D.halfEdgeIsOver_crossing, hs])
    change D.face (overHalf D hAlt (pdEdge D (D.crossing i s))) = _
    rw [hoh]

theorem whiteOfEdge_crossing {n : ℕ} (D : PDCode n) (hAlt : D.IsAlternating)
    (i : Fin n) (s : Fin 4) :
    (whiteOfEdge D hAlt (pdEdge D (D.crossing i s))).1 =
      if D.isOver i s then D.face (D.crossing i (s - 1)) else D.face (D.crossing i s) := by
  cases hs : D.isOver i s
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have huh := underHalf_eq_of D hAlt rfl (by rw [D.halfEdgeIsOver_crossing, hs])
    change D.face (underHalf D hAlt (pdEdge D (D.crossing i s))) = _
    rw [huh]
  · simp only [↓reduceIte]
    have huh := underHalf_eq_of D hAlt (pdEdge_edgePair D _)
      (by rw [(PDCode.isAlternating_iff.mp hAlt), D.halfEdgeIsOver_crossing, hs]; rfl)
    change D.face (underHalf D hAlt (pdEdge D (D.crossing i s))) = _
    rw [huh]
    have hfp : D.facePerm (D.crossing i (s - 1)) = D.edgePair.val (D.crossing i s) := by
      rw [PDCode.facePerm_apply]; simp [sub_add_cancel]
    rw [← hfp, D.face_facePerm]

/-- The `4`-regular crossing multigraph of an alternating diagram `D : PDCode n`. -/
noncomputable def crossGraph {n : ℕ} (D : PDCode n) (hAlt : D.IsAlternating) :
    Graph (Fin n) (PDEdge D) :=
  mkGraphOfSym2 (fun e : PDEdge D ↦ s(overCrossing D hAlt e, underCrossing D hAlt e))

theorem crossGraph_def {n : ℕ} (D : PDCode n) (hAlt : D.IsAlternating) :
    crossGraph D hAlt =
      mkGraphOfSym2 (fun e : PDEdge D ↦ s(overCrossing D hAlt e, underCrossing D hAlt e)) := by rfl

@[simp] theorem crossGraph_vertexSet {n : ℕ} (D : PDCode n) (hAlt : D.IsAlternating) :
    V(crossGraph D hAlt) = Set.univ := mkGraphOfSym2_vertexSet _

@[simp] theorem crossGraph_edgeSet {n : ℕ} (D : PDCode n) (hAlt : D.IsAlternating) :
    E(crossGraph D hAlt) = Set.univ := mkGraphOfSym2_edgeSet _

@[simp] theorem crossGraph_isLink_iff {n : ℕ} (D : PDCode n) (hAlt : D.IsAlternating)
    (e : PDEdge D) (u v : Fin n) :
    (crossGraph D hAlt).IsLink e u v ↔
      s(overCrossing D hAlt e, underCrossing D hAlt e) = s(u, v) :=
  mkGraphOfSym2_isLink_iff _ _ _ _

/-- Connectedness of `crossGraph D hAlt` when `1 ≤ n` and `D.toPermutationTriple.IsConnected`. -/
theorem connected_crossGraph {n : ℕ} (D : PDCode n) (hAlt : D.IsAlternating)
    (hn : 1 ≤ n) (hConn : D.toPermutationTriple.IsConnected) :
    (crossGraph D hAlt).Connected := by
  rw [Graph.connected_iff_forall_reachable]
  refine ⟨⟨⟨0, hn⟩, crossGraph_vertexSet D hAlt ▸ Set.mem_univ _⟩, fun u v _ _ ↦ ?_⟩
  rw [← halfCrossing_crossing D u 0, ← halfCrossing_crossing D v 0]
  refine monodromy_reachable D hConn (crossGraph_vertexSet D hAlt) (halfCrossing D)
    (fun x ↦ by
      rw [halfCrossing_crossingRotation]
      exact Graph.Reachable.refl (crossGraph_vertexSet D hAlt ▸ Set.mem_univ _))
    (fun x ↦ ?_) _ _
  have hlk : (crossGraph D hAlt).IsLink (pdEdge D x) (halfCrossing D x)
      (halfCrossing D (D.edgePair.val x)) := by
    rw [crossGraph_isLink_iff]
    cases hb : D.halfEdgeIsOver x
    · have h1 := underHalf_eq_of D hAlt rfl hb
      have h2 := overHalf_eq_of D hAlt (pdEdge_edgePair D x)
        (by rw [(PDCode.isAlternating_iff.mp hAlt), hb]; rfl)
      simp [overCrossing, underCrossing, h1, h2, Sym2.eq_swap]
    · have h1 := overHalf_eq_of D hAlt rfl hb
      have h2 := underHalf_eq_of D hAlt (pdEdge_edgePair D x)
        (by rw [(PDCode.isAlternating_iff.mp hAlt), hb]; rfl)
      simp [overCrossing, underCrossing, h1, h2]
  exact hlk.reachable

/-- Deleting any single edge `e₀` from the connected `4`-regular crossing multigraph of an
alternating diagram preserves connectedness. -/
theorem connected_crossGraph_deleteEdges {n : ℕ} (D : PDCode n) (hAlt : D.IsAlternating)
    (hn : 1 ≤ n) (hConn : D.toPermutationTriple.IsConnected) (e₀ : PDEdge D) :
    ((crossGraph D hAlt).deleteEdges {e₀}).Connected := by
  have hG := connected_crossGraph D hAlt hn hConn
  have hnb : ¬ (crossGraph D hAlt).IsBridge e₀ := by
    have hlk₀ : (crossGraph D hAlt).IsLink e₀ (overCrossing D hAlt e₀) (underCrossing D hAlt e₀) :=
      (crossGraph_isLink_iff D hAlt _ _ _).mpr rfl
    rw [hlk₀.isBridge_iff_not_reachable_deleteEdges, not_not]
    let h₀ := overHalf D hAlt e₀; let φ := D.facePerm
    have hex : ∃ m : ℕ, 0 < m ∧ (φ ^ m) h₀ = h₀ :=
      ⟨orderOf φ, orderOf_pos_iff.mpr (isOfFinOrder_of_finite φ), by rw [pow_orderOf_eq_one]; rfl⟩
    classical
    let m := Nat.find hex
    have hm_pos : 0 < m := (Nat.find_spec hex).1
    have hm_eq : (φ ^ m) h₀ = h₀ := (Nat.find_spec hex).2
    have hm_min : ∀ k, 0 < k → k < m → (φ ^ k) h₀ ≠ h₀ := fun k hk hkm hEq ↦
      Nat.find_min hex hkm ⟨hk, hEq⟩
    have hover_pow : ∀ k : ℕ, D.halfEdgeIsOver ((φ ^ k) h₀) = true := fun k ↦ by
      induction k with
      | zero => exact halfEdgeIsOver_overHalf D hAlt e₀
      | succ k ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        exact (hAlt.halfEdgeIsOver_facePerm _).trans ih
    have hwalk : ∀ j : ℕ, j ≤ m - 1 →
        ((crossGraph D hAlt).deleteEdges {e₀}).Reachable
          (halfCrossing D h₀) (halfCrossing D ((φ ^ j) h₀)) := fun j ↦ by
      induction j with
      | zero =>
        intro _
        exact Graph.Reachable.refl (by simp [Graph.vertexSet_deleteEdges])
      | succ j ih =>
        intro hj
        let hj0 := (φ ^ j) h₀; let hj1 := (φ ^ (j + 1)) h₀
        let ej := pdEdge D (D.crossingRotation hj0)
        have hpair : D.edgePair.val (D.crossingRotation hj0) = hj1 := by
          rw [← PDCode.facePerm_apply]
          change φ ((φ ^ j) h₀) = (φ ^ (j + 1)) h₀
          rw [pow_succ', Equiv.Perm.mul_apply]
        have hej_over : overHalf D hAlt ej = hj1 :=
          overHalf_eq_of D hAlt (by rw [← hpair, pdEdge_edgePair]) (hover_pow (j + 1))
        have hej_under : underHalf D hAlt ej = D.crossingRotation hj0 := by
          rw [underHalf, hej_over, ← hpair, D.edgePair.prop.involutive]
        have hej_ne : ej ≠ e₀ := fun hEq ↦
          hm_min (j + 1) (by omega) (by omega) (by simpa [hj1, h₀, hEq] using hej_over.symm)
        have hlkj : ((crossGraph D hAlt).deleteEdges {e₀}).IsLink ej
            (halfCrossing D hj0) (halfCrossing D hj1) := by
          refine ⟨?_, hej_ne⟩
          rw [crossGraph_isLink_iff, overCrossing, underCrossing, hej_over, hej_under,
            halfCrossing_crossingRotation, Sym2.eq_swap]
        exact (ih (by omega)).trans hlkj.reachable
    have hrot_last : D.crossingRotation ((φ ^ (m - 1)) h₀) = underHalf D hAlt e₀ := by
      apply D.edgePair.val.injective
      rw [← PDCode.facePerm_apply, underHalf, D.edgePair.prop.involutive]
      have hsucc : m - 1 + 1 = m := by omega
      calc φ ((φ ^ (m - 1)) h₀) = (φ ^ (m - 1 + 1)) h₀ := by rw [pow_succ', Equiv.Perm.mul_apply]
        _ = h₀ := by rw [hsucc, hm_eq]
    have hc_last : halfCrossing D ((φ ^ (m - 1)) h₀) = underCrossing D hAlt e₀ := by
      rw [← halfCrossing_crossingRotation, hrot_last]; rfl
    simpa [hc_last, overCrossing, h₀] using hwalk (m - 1) le_rfl
  exact not_not.mp ((isBridge_iff_not_connected_deleteEdges hG e₀).not.mp hnb)

end CrossingMultigraph

/-! ### 3. Kirchhoff Matrix--Tree Identity for Knot Determinants -/

section KnotDeterminantIdentity

private lemma det_sq_eq_det_transpose_mul {α R : Type*} [Fintype α] [DecidableEq α] [CommRing R]
    (M : Matrix α α R) : M.det ^ 2 = (Mᵀ * M).det := by
  rw [Matrix.det_mul, Matrix.det_transpose, sq]

private lemma gram_submatrix_reindex {α β γ R : Type*} [Fintype β] [Fintype γ]
    [NonUnitalNonAssocSemiring R] (e : β ≃ γ) (M : Matrix γ α R) :
    (M.submatrix e id)ᵀ * (M.submatrix e id) = Mᵀ * M := by
  ext i j; simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq]
  exact Fintype.sum_equiv e (fun k ↦ M (e k) i * M (e k) j) (fun k ↦ M k i * M k j) fun _ ↦ rfl

private noncomputable def edgeOverCross {n : ℕ} (D : PDCode n) (hAlt : D.IsAlternating)
    (e : PDEdge D) : Fin n := halfCrossing D (overHalf D hAlt e)

private noncomputable def edgeUnderCross {n : ℕ} (D : PDCode n) (hAlt : D.IsAlternating)
    (e : PDEdge D) : Fin n := halfCrossing D (underHalf D hAlt e)

private noncomputable def pdBlack {n : ℕ} (D : PDCode n) (hAlt : D.IsAlternating)
    (e : PDEdge D) : BlackFace D hAlt := blackOfEdge D hAlt e

private noncomputable def pdWhite {n : ℕ} (D : PDCode n) (hAlt : D.IsAlternating)
    (e : PDEdge D) : WhiteFace D hAlt := whiteOfEdge D hAlt e

private lemma pdBlack_crossing {n : ℕ} (D : PDCode n) (hAlt : D.IsAlternating) (i : Fin n)
    (s : Fin 4) :
    (pdBlack D hAlt (pdEdge D (D.crossing i s))).1 =
      if D.isOver i s then D.face (D.crossing i s) else D.face (D.crossing i (s - 1)) :=
  blackOfEdge_crossing D hAlt i s

private lemma pdWhite_crossing {n : ℕ} (D : PDCode n) (hAlt : D.IsAlternating) (i : Fin n)
    (s : Fin 4) :
    (pdWhite D hAlt (pdEdge D (D.crossing i s))).1 =
      if D.isOver i s then D.face (D.crossing i (s - 1)) else D.face (D.crossing i s) :=
  whiteOfEdge_crossing D hAlt i s

private lemma edgeHalfIndicator_eq_sum {n : ℕ} (D : PDCode n) (hAlt : D.IsAlternating)
    (b : Bool) (e : PDEdge D) (i : Fin n) :
    (if (if b then edgeOverCross D hAlt e else edgeUnderCross D hAlt e) = i
      then (1 : ℤ) else 0) =
      ∑ s : Fin 4, (if e = pdEdge D (D.crossing i s) then (1 : ℤ) else 0) *
        (if D.isOver i s = b then 1 else 0) := by
  let h : Fin (4 * n) := if b then overHalf D hAlt e else underHalf D hAlt e
  have hhtgt : halfCrossing D h =
      if b then edgeOverCross D hAlt e else edgeUnderCross D hAlt e := by cases b <;> rfl
  have hhalf_over : D.halfEdgeIsOver h = b := by
    cases b <;> [exact halfEdgeIsOver_underHalf D hAlt e; exact halfEdgeIsOver_overHalf D hAlt e]
  have hedge_half : pdEdge D h = e := by
    cases b <;> [exact pdEdge_underHalf D hAlt e; exact pdEdge_overHalf D hAlt e]
  have huniq : ∀ s : Fin 4, e = pdEdge D (D.crossing i s) → D.isOver i s = b →
      h = D.crossing i s := fun s hse hsb ↦ by
    cases b
    · exact underHalf_eq_of D hAlt hse.symm (by rw [D.halfEdgeIsOver_crossing, hsb])
    · exact overHalf_eq_of D hAlt hse.symm (by rw [D.halfEdgeIsOver_crossing, hsb])
  rw [← hhtgt]
  by_cases hc : halfCrossing D h = i
  · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hc hn), eq_comm]
    obtain ⟨⟨i', s'⟩, hs_eq⟩ := ((PDCode.crossingSlotEquiv n).trans D.halfEdge).surjective h
    have hEq : D.crossing i' s' = h := (D.crossing_apply i' s').trans hs_eq
    have hi' : i' = i := by rw [← hEq, halfCrossing_crossing] at hc; exact hc
    subst hi'
    have hov : D.isOver i' s' = b := by rw [← D.halfEdgeIsOver_crossing, hEq]; exact hhalf_over
    have hed : e = pdEdge D (D.crossing i' s') := by rw [hEq]; exact hedge_half.symm
    refine (Finset.sum_eq_single s' (fun s _ hs ↦ ?_)
      (fun hn ↦ (hn (Finset.mem_univ _)).elim)).trans (by simp [hed, hov])
    by_cases hsed : e = pdEdge D (D.crossing i' s)
    · by_cases hsov : D.isOver i' s = b
      · exact (hs ((D.crossing_eq_crossing_iff).mp ((huniq s hsed hsov).symm.trans
          (huniq s' hed hov))).2).elim
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hsov, mul_zero]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hsed, zero_mul]
  · rw [ite_eq_right_iff.mpr (fun hm ↦ absurd hm hc), eq_comm]
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    by_cases hsed : e = pdEdge D (D.crossing i s)
    · by_cases hsov : D.isOver i s = b
      · have hEq := congrArg (halfCrossing D) (huniq s hsed hsov)
        rw [halfCrossing_crossing] at hEq; exact (hc hEq).elim
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hsov, mul_zero]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hsed, zero_mul]

private lemma foxCrossingVec_eq_edgeDiff {n : ℕ} (D : PDCode n) (hAlt : D.IsAlternating)
    (i : Fin n) (e : PDEdge D) :
    foxCrossingVec D i e = (if D.overPair i then (-1 : ℤ) else 1) *
      ((if edgeOverCross D hAlt e = i then (1 : ℤ) else 0) -
        (if edgeUnderCross D hAlt e = i then 1 else 0)) := by
  have h1 := edgeHalfIndicator_eq_sum D hAlt true e i
  have h2 := edgeHalfIndicator_eq_sum D hAlt false e i
  simp only [↓reduceIte, Bool.false_eq_true] at h1 h2
  have h_eq : ((if edgeOverCross D hAlt e = i then (1 : ℤ) else 0) -
      (if edgeUnderCross D hAlt e = i then 1 else 0)) =
      ∑ s : Fin 4, (if D.isOver i s then (1 : ℤ) else -1) *
        (if e = pdEdge D (D.crossing i s) then (1 : ℤ) else 0) := by
    rw [h1, h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    by_cases he : e = pdEdge D (D.crossing i s)
    · rw [ite_eq_left_iff.mpr fun hn ↦ absurd he hn]; cases D.isOver i s <;> simp
    · rw [ite_eq_right_iff.mpr fun hm ↦ absurd hm he]; cases D.isOver i s <;> simp
  rw [h_eq, foxCrossingVec_def]
  simp only [Fin.sum_univ_four, Pi.sub_apply, Pi.add_apply, Pi.single_apply, PDCode.isOver_def]
  cases ho : D.overPair i <;>
    simp only [Bool.true_beq, Bool.false_beq, Bool.decide_true, ↓reduceIte, Bool.false_eq_true,
      Fin.reduceEq, decide_false, or_self, or_true, true_or, Bool.not_false, Bool.not_true,
      eq_comm (a := e)] <;> ring

private lemma over_whiteOfEdge_face_pair {n : ℕ} (D : PDCode n) (hAlt : D.IsAlternating)
    (h : Fin (4 * n)) :
    if D.halfEdgeIsOver h then (pdBlack D hAlt (pdEdge D h)).1 = D.face h ∧
        (pdWhite D hAlt (pdEdge D h)).1 = D.face (D.edgePair.val h)
      else (pdWhite D hAlt (pdEdge D h)).1 = D.face h ∧
        (pdBlack D hAlt (pdEdge D h)).1 = D.face (D.edgePair.val h) := by
  obtain ⟨⟨i, s⟩, hs_eq⟩ := ((PDCode.crossingSlotEquiv n).trans D.halfEdge).surjective h
  have hEq : D.crossing i s = h := (D.crossing_apply i s).trans hs_eq; subst hEq
  have hb := pdBlack_crossing D hAlt i s; have hw := pdWhite_crossing D hAlt i s
  have hfp : D.face (D.crossing i (s - 1)) = D.face (D.edgePair.val (D.crossing i s)) := by
    have hfp' : D.facePerm (D.crossing i (s - 1)) = D.edgePair.val (D.crossing i s) := by
      rw [PDCode.facePerm_apply]; simp [PDCode.crossing_apply, sub_add_cancel]
    rw [← hfp', D.face_facePerm]
  rw [D.halfEdgeIsOver_crossing]
  cases hov : D.isOver i s
  · simp only [hov, Bool.false_eq_true, ↓reduceIte] at hb hw ⊢; exact ⟨hw, hb.trans hfp⟩
  · simp only [hov, ↓reduceIte] at hb hw ⊢; exact ⟨hb, hw.trans hfp⟩

private lemma sum_pdEdge_face_ind {α : Type*} [DecidableEq α] {n : ℕ} (D : PDCode n)
    (e₀ : PDEdge D) (φ : PDEdge D → α) {a : α} (ha : a ≠ φ e₀) (c : ℤ) (h : Fin (4 * n)) :
    (∑ e : {e : PDEdge D // e ≠ e₀},
      (if e.1 = pdEdge D h then (1 : ℤ) else 0) * (if φ e.1 = a then c else 0)) =
      if φ (pdEdge D h) = a then c else 0 := by
  by_cases he : pdEdge D h = e₀
  · rw [ite_eq_right_iff.mpr fun hEq ↦ (ha (hEq.symm.trans (congrArg φ he))).elim]
    exact Finset.sum_eq_zero fun e _ ↦ by
      rw [ite_eq_right_iff.mpr fun h0 ↦ (e.2 (h0.trans he)).elim, zero_mul]
  · refine (Finset.sum_eq_single ⟨pdEdge D h, he⟩ (fun e _ hne ↦ ?_)
      (fun hn ↦ (hn (Finset.mem_univ _)).elim)).trans (by simp)
    rw [ite_eq_right_iff.mpr fun h0 ↦ (hne (Subtype.ext h0)).elim, zero_mul]

private lemma sum_edgeDiff_face_ind {α : Type*} [DecidableEq α] {n : ℕ} (D : PDCode n)
    (hAlt : D.IsAlternating) (e₀ : PDEdge D) (i : Fin n) (ψ : PDEdge D → α) {a : α}
    (ha : a ≠ ψ e₀) (c : ℤ) :
    (∑ e : {e : PDEdge D // e ≠ e₀},
      ((if edgeOverCross D hAlt e.1 = i then (1 : ℤ) else 0) -
        (if edgeUnderCross D hAlt e.1 = i then 1 else 0)) * (if ψ e.1 = a then c else 0)) =
      ∑ s : Fin 4, (if D.isOver i s then (1 : ℤ) else -1) *
        (if ψ (pdEdge D (D.crossing i s)) = a then c else 0) := by
  have h1 (e : PDEdge D) := edgeHalfIndicator_eq_sum D hAlt true e i
  have h2 (e : PDEdge D) := edgeHalfIndicator_eq_sum D hAlt false e i
  simp only [↓reduceIte, Bool.false_eq_true] at h1 h2
  have hsum : ∀ e : {e : PDEdge D // e ≠ e₀},
      ((if edgeOverCross D hAlt e.1 = i then (1 : ℤ) else 0) -
        (if edgeUnderCross D hAlt e.1 = i then 1 else 0)) * (if ψ e.1 = a then c else 0) =
      ∑ s : Fin 4, (if D.isOver i s then (1 : ℤ) else -1) *
        ((if e.1 = pdEdge D (D.crossing i s) then (1 : ℤ) else 0) *
          if ψ e.1 = a then c else 0) := fun e ↦ by
    rw [h1 e.1, h2 e.1, ← Finset.sum_sub_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    by_cases he : e.1 = pdEdge D (D.crossing i s)
    · rw [ite_eq_left_iff.mpr fun hn ↦ absurd he hn]; cases D.isOver i s <;> simp
    · rw [ite_eq_right_iff.mpr fun hm ↦ absurd hm he]; cases D.isOver i s <;> simp
  simp_rw [hsum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [← Finset.mul_sum, sum_pdEdge_face_ind D e₀ ψ ha c]

private lemma signed_crossing_mul_face_eq_zero {n : ℕ} (D : PDCode n) (hAlt : D.IsAlternating)
    (e₀ : PDEdge D) (v₀ : Fin n) :
    let b₀ := pdBlack D hAlt e₀; let w₀ := pdWhite D hAlt e₀
    let E' := {e : PDEdge D // e ≠ e₀}; let V' := {i : Fin n // i ≠ v₀}
    let F' := {b : BlackFace D hAlt // b ≠ b₀} ⊕ {w : WhiteFace D hAlt // w ≠ w₀}
    let M₁ : Matrix V' E' ℤ := Matrix.of fun i e ↦
      (if edgeOverCross D hAlt e.1 = i.1 then (1 : ℤ) else 0) -
        (if edgeUnderCross D hAlt e.1 = i.1 then 1 else 0)
    let Nsigned : Matrix F' E' ℤ := Matrix.of fun f e ↦ match f with
      | .inl b => if pdBlack D hAlt e.1 = b.1 then 1 else 0
      | .inr w => if pdWhite D hAlt e.1 = w.1 then -1 else 0
    M₁ * Nsignedᵀ = 0 := by
  classical
  intro b₀ w₀ E' V' F' M₁ Nsigned; ext i f
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply, M₁, Nsigned,
    Matrix.of_apply]
  rcases f with b | w
  · dsimp only; rw [sum_edgeDiff_face_ind D hAlt e₀ i.1 (pdBlack D hAlt) b.2 1]
    simp_rw [show ∀ s : Fin 4, (if pdBlack D hAlt (pdEdge D (D.crossing i.1 s)) = b.1 then
      (1 : ℤ) else 0) =
        if (pdBlack D hAlt (pdEdge D (D.crossing i.1 s))).1 = b.1.1 then 1 else 0 from
      fun _ ↦ if_congr Subtype.ext_iff rfl rfl, pdBlack_crossing]
    rw [Fin.sum_univ_four]
    cases ho : D.overPair i.1 <;>
      simp only [PDCode.isOver_def, ho, Bool.true_beq, Bool.false_beq, Bool.decide_true,
        ↓reduceIte, Bool.false_eq_true, Fin.reduceEq, decide_false, or_self, or_true, true_or,
        Bool.not_false, Bool.not_true, show (0 - 1 : Fin 4) = 3 from rfl,
        show (1 - 1 : Fin 4) = 0 from rfl, show (2 - 1 : Fin 4) = 1 from rfl,
        show (3 - 1 : Fin 4) = 2 from rfl] <;> ring
  · dsimp only; rw [sum_edgeDiff_face_ind D hAlt e₀ i.1 (pdWhite D hAlt) w.2 (-1)]
    simp_rw [show ∀ s : Fin 4, (if pdWhite D hAlt (pdEdge D (D.crossing i.1 s)) = w.1 then
      (-1 : ℤ) else 0) =
        if (pdWhite D hAlt (pdEdge D (D.crossing i.1 s))).1 = w.1.1 then -1 else 0 from
      fun _ ↦ if_congr Subtype.ext_iff rfl rfl, pdWhite_crossing]
    rw [Fin.sum_univ_four]
    cases ho : D.overPair i.1 <;>
      simp only [PDCode.isOver_def, ho, Bool.true_beq, Bool.false_beq, Bool.decide_true,
        ↓reduceIte, Bool.false_eq_true, Fin.reduceEq, decide_false, or_self, or_true, true_or,
        Bool.not_false, Bool.not_true, show (0 - 1 : Fin 4) = 3 from rfl,
        show (1 - 1 : Fin 4) = 0 from rfl, show (2 - 1 : Fin 4) = 1 from rfl,
        show (3 - 1 : Fin 4) = 2 from rfl] <;> ring

private lemma sum_foxOver_face_ind {α : Type*} [DecidableEq α] {n : ℕ} (D : PDCode n)
    (e₀ : PDEdge D) (i : Fin n) (ψ : PDEdge D → α) {a : α} (ha : a ≠ ψ e₀) (c : ℤ) :
    let s₁ : Fin 4 := if D.overPair i then 1 else 0
    let s₂ : Fin 4 := if D.overPair i then 3 else 2
    (∑ e : {e : PDEdge D // e ≠ e₀}, foxOverVec D i e.1 * (if ψ e.1 = a then c else 0)) =
      (if ψ (pdEdge D (D.crossing i s₁)) = a then c else 0) -
        (if ψ (pdEdge D (D.crossing i s₂)) = a then c else 0) := by
  intro s₁ s₂
  have hfox (e : {e : PDEdge D // e ≠ e₀}) : foxOverVec D i e.1 =
      (if e.1 = pdEdge D (D.crossing i s₁) then (1 : ℤ) else 0) -
        (if e.1 = pdEdge D (D.crossing i s₂) then 1 else 0) := by
    cases ho : D.overPair i <;>
      simp only [foxOverVec_def, ho, Bool.false_eq_true, ↓reduceIte, Pi.sub_apply,
        Pi.single_apply, eq_comm (a := e.1), s₁, s₂]
  have hsum : ∀ e : {e : PDEdge D // e ≠ e₀}, foxOverVec D i e.1 * (if ψ e.1 = a then c else 0) =
      (if e.1 = pdEdge D (D.crossing i s₁) then (1 : ℤ) else 0) * (if ψ e.1 = a then c else 0) -
        (if e.1 = pdEdge D (D.crossing i s₂) then (1 : ℤ) else 0) *
          (if ψ e.1 = a then c else 0) := fun e ↦ by rw [hfox e, sub_mul]
  simp_rw [hsum, Finset.sum_sub_distrib, sum_pdEdge_face_ind D e₀ ψ ha c]

private lemma foxOver_mul_face_eq_Bw {n : ℕ} (D : PDCode n) (hAlt : D.IsAlternating)
    (e₀ : PDEdge D) :
    let b₀ := pdBlack D hAlt e₀; let w₀ := pdWhite D hAlt e₀
    let E' := {e : PDEdge D // e ≠ e₀}
    let F' := {b : BlackFace D hAlt // b ≠ b₀} ⊕ {w : WhiteFace D hAlt // w ≠ w₀}
    let M₂ : Matrix (Fin n) E' ℤ := Matrix.of fun i e ↦ foxOverVec D i e.1
    let Nsigned : Matrix F' E' ℤ := Matrix.of fun f e ↦ match f with
      | .inl b => if pdBlack D hAlt e.1 = b.1 then 1 else 0
      | .inr w => if pdWhite D hAlt e.1 = w.1 then -1 else 0
    let Bw : Matrix (Fin n) F' ℤ := Matrix.of fun i f ↦ match f with
      | .inl b => blackTaitIncidence D hAlt i b.1
      | .inr w => -whiteTaitIncidence D hAlt i w.1
    M₂ * Nsignedᵀ = Bw := by
  classical
  intro b₀ w₀ E' F' M₂ Nsigned Bw; ext i f
  simp only [Matrix.mul_apply, Matrix.transpose_apply, M₂, Nsigned, Bw, Matrix.of_apply]
  have hb_over (s : Fin 4) (hs : D.isOver i s = true) :
      (pdBlack D hAlt (pdEdge D (D.crossing i s))).1 = D.face (D.crossing i s) := by
    rw [pdBlack_crossing, hs]; rfl
  have hw_over (s : Fin 4) (hs : D.isOver i s = true) :
      (pdWhite D hAlt (pdEdge D (D.crossing i s))).1 = D.face (D.crossing i (s - 1)) := by
    rw [pdWhite_crossing, hs]; rfl
  rcases f with b | w
  · dsimp only; rw [sum_foxOver_face_ind D e₀ i (pdBlack D hAlt) b.2 1]
    have hsub (x : BlackFace D hAlt) :
        (if x = b.1 then (1 : ℤ) else 0) = if b.1.1 = x.1 then 1 else 0 := by
      congr 1; exact propext (Subtype.ext_iff.trans eq_comm)
    rw [hsub, hsub, blackTaitIncidence_def, Matrix.of_apply]
    cases ho : D.overPair i
    · simp only [Bool.false_eq_true, ↓reduceIte,
        hb_over 0 (by simp [PDCode.isOver_def, ho]), hb_over 2 (by simp [PDCode.isOver_def, ho])]
    · simp only [↓reduceIte,
        hb_over 1 (by simp [PDCode.isOver_def, ho]), hb_over 3 (by simp [PDCode.isOver_def, ho])]
  · dsimp only; rw [sum_foxOver_face_ind D e₀ i (pdWhite D hAlt) w.2 (-1)]
    have hsub (x : WhiteFace D hAlt) :
        (if x = w.1 then (-1 : ℤ) else 0) = -(if w.1.1 = x.1 then 1 else 0) := by
      by_cases h : x = w.1
      · subst h; simp
      · have hne : w.1.1 ≠ x.1 := fun h' ↦ h (Subtype.ext h'.symm)
        simp [h, hne]
    rw [hsub, hsub, whiteTaitIncidence_def, Matrix.of_apply]
    cases ho : D.overPair i
    · simp only [Bool.false_eq_true, ↓reduceIte,
        hw_over 0 (by simp [PDCode.isOver_def, ho]), hw_over 2 (by simp [PDCode.isOver_def, ho]),
        show (0 - 1 : Fin 4) = 3 from rfl, show (2 - 1 : Fin 4) = 1 from rfl]; ring
    · simp only [↓reduceIte,
        hw_over 1 (by simp [PDCode.isOver_def, ho]), hw_over 3 (by simp [PDCode.isOver_def, ho]),
        show (1 - 1 : Fin 4) = 0 from rfl, show (3 - 1 : Fin 4) = 2 from rfl]; ring

private noncomputable def faceOpt {n : ℕ} {D : PDCode n} {hAlt : D.IsAlternating}
    (b₀ : BlackFace D hAlt) (w₀ : WhiteFace D hAlt) :
    BlackFace D hAlt ⊕ WhiteFace D hAlt →
      Option ({b : BlackFace D hAlt // b ≠ b₀} ⊕ {w : WhiteFace D hAlt // w ≠ w₀})
  | .inl b => by classical exact if h : b = b₀ then none else some (.inl ⟨b, h⟩)
  | .inr w => by classical exact if h : w = w₀ then none else some (.inr ⟨w, h⟩)

private lemma faceOpt_diff_eq {n : ℕ} {D : PDCode n} {hAlt : D.IsAlternating}
    (b₀ : BlackFace D hAlt) (w₀ : WhiteFace D hAlt)
    (f : {b : BlackFace D hAlt // b ≠ b₀} ⊕ {w : WhiteFace D hAlt // w ≠ w₀})
    (b' : BlackFace D hAlt) (w' : WhiteFace D hAlt) :
    ((if some f = faceOpt b₀ w₀ (.inl b') then (1 : ℤ) else 0) -
      if some f = faceOpt b₀ w₀ (.inr w') then 1 else 0) =
      match f with
      | .inl b => if b' = b.1 then 1 else 0
      | .inr w => if w' = w.1 then -1 else 0 := by
  classical
  rcases f with ⟨b, hb⟩ | ⟨w, hw⟩
  · have hno : some (.inl ⟨b, hb⟩ : {b // b ≠ b₀} ⊕ {w // w ≠ w₀}) ≠
        faceOpt b₀ w₀ (.inr w') := by by_cases hw' : w' = w₀ <;> simp [faceOpt, hw']
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hno, sub_zero]
    by_cases h' : b' = b₀
    · subst h'; simp [faceOpt, hb.symm]
    · by_cases hb1 : b' = b
      · subst hb1; simp [faceOpt, h']
      · have hne : some (.inl ⟨b, hb⟩ : {b // b ≠ b₀} ⊕ {w // w ≠ w₀}) ≠
            some (.inl ⟨b', h'⟩) :=
          fun h ↦ hb1 (congrArg Subtype.val (Sum.inl.inj (Option.some.inj h))).symm
        simp [faceOpt, h', hb1, hne]
  · have hno : some (.inr ⟨w, hw⟩ : {b // b ≠ b₀} ⊕ {w // w ≠ w₀}) ≠
        faceOpt b₀ w₀ (.inl b') := by by_cases hb' : b' = b₀ <;> simp [faceOpt, hb']
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hno, zero_sub]
    by_cases h' : w' = w₀
    · subst h'; simp [faceOpt, hw.symm]
    · by_cases hw1 : w' = w
      · subst hw1; simp [faceOpt, h']
      · have hne : some (.inr ⟨w, hw⟩ : {b // b ≠ b₀} ⊕ {w // w ≠ w₀}) ≠
            some (.inr ⟨w', h'⟩) :=
          fun h ↦ hw1 (congrArg Subtype.val (Sum.inr.inj (Option.some.inj h))).symm
        simp [faceOpt, h', hw1, hne]

private lemma connected_dualFaceGraph {n : ℕ} (D : PDCode n) (hAlt : D.IsAlternating)
    (hConn : D.toPermutationTriple.IsConnected) (e₀ : PDEdge D) :
    let b₀ := pdBlack D hAlt e₀; let w₀ := pdWhite D hAlt e₀
    let E' := {e : PDEdge D // e ≠ e₀}
    let u₂ : E' → Option ({b : BlackFace D hAlt // b ≠ b₀} ⊕
      {w : WhiteFace D hAlt // w ≠ w₀}) := fun e ↦ faceOpt b₀ w₀ (.inl (pdBlack D hAlt e.1))
    let v₂ : E' → Option ({b : BlackFace D hAlt // b ≠ b₀} ⊕
      {w : WhiteFace D hAlt // w ≠ w₀}) := fun e ↦ faceOpt b₀ w₀ (.inr (pdWhite D hAlt e.1))
    (mkGraphOfSym2 (fun e : E' ↦ s(u₂ e, v₂ e))).Connected := by
  classical
  intro b₀ w₀ E' u₂ v₂
  let F' := {b : BlackFace D hAlt // b ≠ b₀} ⊕ {w : WhiteFace D hAlt // w ≠ w₀}
  let G₂ := mkGraphOfSym2 (fun e : E' ↦ s(u₂ e, v₂ e))
  let φ : Fin (4 * n) → Option F' := fun h ↦
    if hb : D.halfEdgeIsOver h = true then
      faceOpt b₀ w₀ (.inl ⟨D.face h, by rw [faceIsOver_face D hAlt h, hb]⟩)
    else faceOpt b₀ w₀ (.inr ⟨D.face h, by rw [faceIsOver_face D hAlt h, Bool.eq_false_iff.mpr hb]⟩)
  have hφ_link : ∀ h : Fin (4 * n), ∀ he : pdEdge D h ≠ e₀,
      G₂.IsLink ⟨pdEdge D h, he⟩ (φ h) (φ (D.edgePair.val h)) := fun h he ↦ by
    rw [mkGraphOfSym2_isLink_iff]
    have hbw := over_whiteOfEdge_face_pair D hAlt h
    have hp : D.halfEdgeIsOver (D.edgePair.val h) = !D.halfEdgeIsOver h :=
      (PDCode.isAlternating_iff.mp hAlt) h
    cases hb : D.halfEdgeIsOver h <;> simp only [hb, Bool.false_eq_true, ↓reduceIte] at hbw
    · have hwf : (⟨D.face h, by rw [faceIsOver_face D hAlt h, hb]⟩ : WhiteFace D hAlt) =
          pdWhite D hAlt (pdEdge D h) := Subtype.ext hbw.1.symm
      have hbf : (⟨D.face (D.edgePair.val h), by rw [faceIsOver_face D hAlt, hp, hb]; rfl⟩ :
          BlackFace D hAlt) = pdBlack D hAlt (pdEdge D h) := Subtype.ext hbw.2.symm
      simp only [φ, hb, hp, Bool.false_eq_true, Bool.not_false, ↓reduceDIte]
      rw [hwf, hbf]; exact Sym2.eq_swap
    · have hbf : (⟨D.face h, by rw [faceIsOver_face D hAlt h, hb]⟩ : BlackFace D hAlt) =
          pdBlack D hAlt (pdEdge D h) := Subtype.ext hbw.1.symm
      have hwf : (⟨D.face (D.edgePair.val h), by rw [faceIsOver_face D hAlt, hp, hb]; rfl⟩ :
          WhiteFace D hAlt) = pdWhite D hAlt (pdEdge D h) := Subtype.ext hbw.2.symm
      simp only [φ, hb, hp, Bool.not_true, Bool.false_eq_true, ↓reduceDIte]; rw [hbf, hwf]
  have hφ_e0 : ∀ h : Fin (4 * n), pdEdge D h = e₀ → φ h = none := fun h he ↦ by
    have hbw := over_whiteOfEdge_face_pair D hAlt h
    cases hb : D.halfEdgeIsOver h <;> simp only [hb, Bool.false_eq_true, ↓reduceIte, he] at hbw
    · have hw : (⟨D.face h, by rw [faceIsOver_face D hAlt h, hb]⟩ : WhiteFace D hAlt) = w₀ :=
        Subtype.ext hbw.1.symm
      simp [φ, hb, faceOpt, hw]
    · have hbf : (⟨D.face h, by rw [faceIsOver_face D hAlt h, hb]⟩ : BlackFace D hAlt) = b₀ :=
        Subtype.ext hbw.1.symm
      simp [φ, hb, faceOpt, hbf]
  have hφ_ep : ∀ x : Fin (4 * n), G₂.Reachable (φ x) (φ (D.edgePair.val x)) := fun x ↦ by
    by_cases hx : pdEdge D x = e₀
    · rw [hφ_e0 x hx, hφ_e0 _ ((pdEdge_edgePair D x).trans hx)]
      exact Graph.Reachable.refl (mkGraphOfSym2_vertexSet _ ▸ Set.mem_univ _)
    · exact (hφ_link x hx).reachable
  have hφ_rot : ∀ x : Fin (4 * n), G₂.Reachable (φ x) (φ (D.crossingRotation x)) := fun x ↦ by
    have hface : D.face x = D.face (D.edgePair.val (D.crossingRotation x)) := by
      rw [← PDCode.facePerm_apply, D.face_facePerm]
    have hov : D.halfEdgeIsOver x = D.halfEdgeIsOver (D.edgePair.val (D.crossingRotation x)) := by
      rw [← PDCode.facePerm_apply, hAlt.halfEdgeIsOver_facePerm]
    have hφeq : φ x = φ (D.edgePair.val (D.crossingRotation x)) := by
      cases hx : D.halfEdgeIsOver x <;> simp only [φ, hx, ← hov, hface]
    rw [hφeq]; exact (hφ_ep (D.crossingRotation x)).symm
  rw [Graph.connected_iff_forall_reachable]
  refine ⟨⟨none, mkGraphOfSym2_vertexSet _ ▸ Set.mem_univ _⟩, fun x y _ _ ↦ ?_⟩
  have hsurj : ∀ z : Option F', ∃ h : Fin (4 * n), φ h = z := fun z ↦ by
    rcases z with _ | f
    · obtain ⟨h, hh⟩ := pdEdge_surjective D e₀; exact ⟨h, hφ_e0 h hh⟩
    · rcases f with ⟨b, hb⟩ | ⟨w, hw⟩
      · obtain ⟨h, hh⟩ := D.face_surjective b.1
        have hov : D.halfEdgeIsOver h = true := by rw [← faceIsOver_face D hAlt, hh]; exact b.2
        refine ⟨h, ?_⟩; simp only [φ, hov, ↓reduceDIte]
        rw [show (⟨D.face h, _⟩ : BlackFace D hAlt) = b from Subtype.ext hh]; simp [faceOpt, hb]
      · obtain ⟨h, hh⟩ := D.face_surjective w.1
        have hun : D.halfEdgeIsOver h = false := by rw [← faceIsOver_face D hAlt, hh]; exact w.2
        refine ⟨h, ?_⟩; simp only [φ, hun, Bool.false_eq_true, ↓reduceDIte]
        rw [show (⟨D.face h, _⟩ : WhiteFace D hAlt) = w from Subtype.ext hh]; simp [faceOpt, hw]
  obtain ⟨hx, rfl⟩ := hsurj x; obtain ⟨hy, rfl⟩ := hsurj y
  exact monodromy_reachable D hConn (mkGraphOfSym2_vertexSet _) φ hφ_rot hφ_ep hx hy

private lemma connected_crossingDel {n : ℕ} (D : PDCode n) (hAlt : D.IsAlternating)
    (hn : 1 ≤ n) (hConn : D.toPermutationTriple.IsConnected) (e₀ : PDEdge D) :
    let E' := {e : PDEdge D // e ≠ e₀}
    (mkGraphOfSym2 (fun e : E' ↦ s(edgeOverCross D hAlt e.1, edgeUnderCross D hAlt e.1))).Connected
    := by
  let E' := {e : PDEdge D // e ≠ e₀}
  let G₁ := mkGraphOfSym2 (fun e : E' ↦ s(edgeOverCross D hAlt e.1, edgeUnderCross D hAlt e.1))
  have hdel : ((crossGraph D hAlt).deleteEdges {e₀}).Connected :=
    connected_crossGraph_deleteEdges D hAlt hn hConn e₀
  let iso : Graph.Iso ((crossGraph D hAlt).deleteEdges {e₀}) G₁ :=
    { vertexEquiv :=
        { toFun := fun v ↦ ⟨v.1, mkGraphOfSym2_vertexSet _ ▸ Set.mem_univ _⟩
          invFun := fun v ↦ ⟨v.1, by simp [Graph.vertexSet_deleteEdges]⟩
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
      edgeEquiv :=
        { toFun := fun e ↦
            ⟨⟨e.1, by
                have h := e.2
                simp only [Graph.edgeSet_deleteEdges, Set.mem_sdiff] at h
                exact h.2⟩,
              mkGraphOfSym2_edgeSet _ ▸ Set.mem_univ _⟩
          invFun := fun e ↦
            ⟨e.1.1, by
              rw [Graph.edgeSet_deleteEdges, crossGraph_edgeSet]
              exact ⟨Set.mem_univ _, e.1.2⟩⟩
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
      map_isLink_iff := fun e x y ↦ by
        have hne : e.1 ∉ ({e₀} : Set (PDEdge D)) := by
          have h := e.2; simp only [Graph.edgeSet_deleteEdges, Set.mem_sdiff] at h; exact h.2
        rw [mkGraphOfSym2_isLink_iff, Graph.deleteEdges_isLink, crossGraph_isLink_iff]
        exact ⟨fun h ↦ ⟨h, hne⟩, fun h ↦ h.1⟩ }
  exact iso.connected_iff.mpr hdel

private lemma fullEdge_cotree_face_det_sq {n : ℕ} (D : PDCode n) (hAlt : D.IsAlternating)
    (hConn : D.toPermutationTriple.IsConnected) (e₀ : PDEdge D) (v₀ : Fin n)
    (T : Set {e : PDEdge D // e ≠ e₀})
    (hcardF : Fintype.card ({b : BlackFace D hAlt // b ≠ pdBlack D hAlt e₀} ⊕
      {w : WhiteFace D hAlt // w ≠ pdWhite D hAlt e₀}) = n)
    (hT_mem1 : T ∈ spanningTreeSets (mkGraphOfSym2 (fun e : {e : PDEdge D // e ≠ e₀} ↦
      s(edgeOverCross D hAlt e.1, edgeUnderCross D hAlt e.1))))
    (eTc : ({b : BlackFace D hAlt // b ≠ pdBlack D hAlt e₀} ⊕
      {w : WhiteFace D hAlt // w ≠ pdWhite D hAlt e₀}) ≃
        ↥(Tᶜ : Set {e : PDEdge D // e ≠ e₀})) :
    let b₀ := pdBlack D hAlt e₀; let w₀ := pdWhite D hAlt e₀
    let E' := {e : PDEdge D // e ≠ e₀}
    let F' := {b : BlackFace D hAlt // b ≠ b₀} ⊕ {w : WhiteFace D hAlt // w ≠ w₀}
    let Nsigned : Matrix F' E' ℤ := Matrix.of fun f e ↦ match f with
      | .inl b => if pdBlack D hAlt e.1 = b.1 then 1 else 0
      | .inr w => if pdWhite D hAlt e.1 = w.1 then -1 else 0
    ((Nsignedᵀ.submatrix (fun f : F' ↦ (eTc f).1) id)).det ^ 2 = 1 := by
  classical
  intro b₀ w₀ E' F' Nsigned
  let u₁ : E' → Fin n := fun e ↦ edgeOverCross D hAlt e.1
  let v₁ : E' → Fin n := fun e ↦ edgeUnderCross D hAlt e.1
  let V' := {i : Fin n // i ≠ v₀}
  let M₁ : Matrix V' E' ℤ := Matrix.of fun i e ↦
    (if u₁ e = i.1 then (1 : ℤ) else 0) - (if v₁ e = i.1 then 1 else 0)
  have hM₁_Nsigned : M₁ * Nsignedᵀ = 0 := signed_crossing_mul_face_eq_zero D hAlt e₀ v₀
  let u₂ : E' → Option F' := fun e ↦ faceOpt b₀ w₀ (.inl (pdBlack D hAlt e.1))
  let v₂ : E' → Option F' := fun e ↦ faceOpt b₀ w₀ (.inr (pdWhite D hAlt e.1))
  have hOrth :
      (Matrix.of fun (e : E') (x : V') ↦
        (if x.1 = u₁ e then (1 : ℤ) else 0) - (if x.1 = v₁ e then 1 else 0))ᵀ *
      (Matrix.of fun (e : E') (x : {x : Option F' // x ≠ none}) ↦
        (if x.1 = u₂ e then (1 : ℤ) else 0) - (if x.1 = v₂ e then 1 else 0)) = 0 := by
    ext i y; rcases y with ⟨_ | f, hy⟩
    · exact (hy rfl).elim
    · have h0 := congrFun (congrFun hM₁_Nsigned i) f
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply, M₁, Nsigned,
        Matrix.of_apply] at h0 ⊢
      refine (Finset.sum_congr rfl fun e _ ↦ ?_).trans h0
      simp only [eq_comm (a := i.1)]
      rw [faceOpt_diff_eq b₀ w₀ f (pdBlack D hAlt e.1) (pdWhite D hAlt e.1)]; rfl
  have hCard2 : Fintype.card (Fin n) + Fintype.card (Option F') = Fintype.card E' + 2 := by
    rw [Fintype.card_fin, Fintype.card_option, hcardF, card_subtype_pdEdge_ne]
    have hpos : 0 < n := by have := v₀.isLt; omega
    omega
  have hTc_mem2 : Tᶜ ∈ spanningTreeSets (mkGraphOfSym2 (fun e : E' ↦ s(u₂ e, v₂ e))) :=
    orthogonal_dual_spanningTree u₁ v₁ u₂ v₂ v₀ none hCard2
      (connected_dualFaceGraph D hAlt hConn e₀) hOrth hT_mem1
  have hdet2 := det_reduced_incidence_restrict u₂ v₂ none Tᶜ
  dsimp only at hdet2; rw [spanningTreeCount_restrict_of_mem hTc_mem2] at hdet2
  let eSome : F' ≃ {x : Option F' // x ≠ none} :=
    ⟨fun f ↦ ⟨some f, Option.some_ne_none f⟩,
      fun ⟨x, hx⟩ ↦ match x with | some f => f | none => (hx rfl).elim,
      fun _ ↦ rfl, fun ⟨x, hx⟩ ↦ by cases x with | none => exact (hx rfl).elim | some f => rfl⟩
  let B₂sub : Matrix ↥(Tᶜ : Set E') {x : Option F' // x ≠ none} ℤ := Matrix.of fun e x ↦
    (if x.1 = u₂ e.1 then (1 : ℤ) else 0) - (if x.1 = v₂ e.1 then 1 else 0)
  let M₂' := B₂sub.submatrix (fun f : {x : Option F' // x ≠ none} ↦ eTc (eSome.symm f)) id
  have hN_eq : (Nsignedᵀ.submatrix (fun f : F' ↦ (eTc f).1) id).submatrix
      eSome.symm eSome.symm = M₂' := by
    ext x y; rcases y with ⟨_ | g, hy⟩
    · exact (hy rfl).elim
    · simp only [Matrix.submatrix_apply, id_eq, Matrix.transpose_apply, Nsigned, M₂', B₂sub,
        Matrix.of_apply, show eSome.symm ⟨some g, hy⟩ = g from rfl]
      exact (faceOpt_diff_eq b₀ w₀ g _ _).symm
  rw [← Matrix.det_submatrix_equiv_self eSome.symm, hN_eq, det_sq_eq_det_transpose_mul,
    show M₂' = B₂sub.submatrix (eSome.symm.trans eTc) id from rfl,
    gram_submatrix_reindex (eSome.symm.trans eTc) B₂sub, hdet2]; norm_num

private lemma gram_Bw_eq_blockLaplacian {n : ℕ} (D : PDCode n) (hAlt : D.IsAlternating)
    (hPlan : D.IsPlanar) (hConn : D.toPermutationTriple.IsConnected) (hn : 1 ≤ n)
    (e₀ : PDEdge D)
    (hcardF : Fintype.card ({b : BlackFace D hAlt // b ≠ pdBlack D hAlt e₀} ⊕
      {w : WhiteFace D hAlt // w ≠ pdWhite D hAlt e₀}) = Fintype.card (Fin n)) :
    let b₀ := pdBlack D hAlt e₀; let w₀ := pdWhite D hAlt e₀
    let F' := {b : BlackFace D hAlt // b ≠ b₀} ⊕ {w : WhiteFace D hAlt // w ≠ w₀}
    let Bw : Matrix (Fin n) F' ℤ := Matrix.of fun i f ↦ match f with
      | .inl b => blackTaitIncidence D hAlt i b.1
      | .inr w => -whiteTaitIncidence D hAlt i w.1
    (Bw.submatrix id (Fintype.equivOfCardEq hcardF).symm).det ^ 2 =
      (spanningTreeCount (blackTaitMultigraph D hAlt) : ℤ) ^ 2 := by
  classical
  intro b₀ w₀ F' Bw; let eF := Fintype.equivOfCardEq hcardF
  have hBB := blackTaitIncidence_transpose_mul_self D hAlt
  have hWW := whiteTaitIncidence_transpose_mul_self D hAlt
  have hBW := blackTaitIncidence_transpose_mul_whiteTaitIncidence D hAlt
  let b₀' : V(blackTaitMultigraph D hAlt) :=
    ⟨b₀, blackTaitMultigraph_vertexSet D hAlt ▸ Set.mem_univ _⟩
  let w₀' : V(whiteTaitMultigraph D hAlt) :=
    ⟨w₀, whiteTaitMultigraph_vertexSet D hAlt ▸ Set.mem_univ _⟩
  let eB : {b : BlackFace D hAlt // b ≠ b₀} ≃ {x : V(blackTaitMultigraph D hAlt) // x ≠ b₀'} :=
    ⟨fun b ↦ ⟨⟨b.1, blackTaitMultigraph_vertexSet D hAlt ▸ Set.mem_univ _⟩,
      fun h ↦ b.2 (congrArg Subtype.val h)⟩,
      fun x ↦ ⟨x.1.1, fun h ↦ x.2 (Subtype.ext h)⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let eW : {w : WhiteFace D hAlt // w ≠ w₀} ≃ {x : V(whiteTaitMultigraph D hAlt) // x ≠ w₀'} :=
    ⟨fun w ↦ ⟨⟨w.1, whiteTaitMultigraph_vertexSet D hAlt ▸ Set.mem_univ _⟩,
      fun h ↦ w.2 (congrArg Subtype.val h)⟩,
      fun x ↦ ⟨x.1.1, fun h ↦ x.2 (Subtype.ext h)⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hBw_gram : Bwᵀ * Bw = Matrix.fromBlocks
      ((reducedLaplacian (blackTaitMultigraph D hAlt) (fun _ ↦ (1 : ℤ)) b₀').submatrix eB eB) 0 0
      ((reducedLaplacian (whiteTaitMultigraph D hAlt) (fun _ ↦ (1 : ℤ)) w₀').submatrix eW eW) := by
    ext (b₁ | w₁) (b₂ | w₂) <;>
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Bw, Matrix.of_apply,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, reducedLaplacian_apply, Matrix.submatrix_apply]
    · exact congrFun (congrFun hBB ⟨b₁.1, _⟩) ⟨b₂.1, _⟩
    · simpa [Matrix.mul_apply, Matrix.transpose_apply, mul_neg, Finset.sum_neg_distrib] using
        congrFun (congrFun hBW b₁.1) w₂.1
    · simpa [Matrix.mul_apply, Matrix.transpose_apply, neg_mul, Finset.sum_neg_distrib,
        mul_comm] using congrFun (congrFun hBW b₂.1) w₁.1
    · simp_rw [neg_mul_neg]; exact congrFun (congrFun hWW ⟨w₁.1, _⟩) ⟨w₂.1, _⟩
  let M : Matrix (Fin n) (Fin n) ℤ := Bw.submatrix id eF.symm
  have hM_mul : Mᵀ * M = (Bwᵀ * Bw).submatrix eF.symm eF.symm := by
    ext i j; simp only [M, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq]
  rw [det_sq_eq_det_transpose_mul, hM_mul, Matrix.det_submatrix_equiv_self eF.symm, hBw_gram,
    Matrix.det_fromBlocks_zero₁₂, Matrix.det_submatrix_equiv_self eB,
    Matrix.det_submatrix_equiv_self eW, det_reducedLaplacian_one, det_reducedLaplacian_one,
    spanningTreeCount_blackTaitMultigraph_eq_white D hAlt hPlan hConn hn, sq]

private lemma fullEdge_incidence_det_abs_eq {n : ℕ} (D : PDCode n) (hAlt : D.IsAlternating)
    (hPlan : D.IsPlanar) (hConn : D.toPermutationTriple.IsConnected) (hn : 1 ≤ n)
    (e₀ : PDEdge D) (v₀ : Fin n) :
    (foxColoringMatrix D e₀ v₀).det.natAbs = spanningTreeCount (blackTaitMultigraph D hAlt) := by
  classical
  let E' := {e : PDEdge D // e ≠ e₀}; let V' := {i : Fin n // i ≠ v₀}
  let b₀ := pdBlack D hAlt e₀; let w₀ := pdWhite D hAlt e₀
  let F' := {b : BlackFace D hAlt // b ≠ b₀} ⊕ {w : WhiteFace D hAlt // w ≠ w₀}
  let M₁ : Matrix V' E' ℤ := Matrix.of fun i e ↦
    (if edgeOverCross D hAlt e.1 = i.1 then (1 : ℤ) else 0) -
      (if edgeUnderCross D hAlt e.1 = i.1 then 1 else 0)
  let M₂ : Matrix (Fin n) E' ℤ := Matrix.of fun i e ↦ foxOverVec D i e.1
  let Nsigned : Matrix F' E' ℤ := Matrix.of fun f e ↦ match f with
    | .inl b => if pdBlack D hAlt e.1 = b.1 then 1 else 0
    | .inr w => if pdWhite D hAlt e.1 = w.1 then -1 else 0
  let eE := reducedEdgeEquiv D e₀; let eR := reducedRowEquiv v₀
  let Fmat : Matrix (Fin (2 * n - 1)) (Fin (2 * n - 1)) ℤ :=
    (Matrix.of fun (r : V' ⊕ Fin n) (e : E') ↦
      match r with | .inl i => M₁ i e | .inr i => M₂ i e).submatrix eR.symm eE.symm
  have hfox_abs : (foxColoringMatrix D e₀ v₀).det.natAbs = Fmat.det.natAbs := by
    let sgn : V' ⊕ Fin n → ℤ := fun r ↦ match r with
      | .inl i => if D.overPair i.1 then -1 else 1 | .inr _ => 1
    have hfox : foxColoringMatrix D e₀ v₀ = Matrix.diagonal (fun k ↦ sgn (eR.symm k)) * Fmat := by
      ext k l; rw [foxColoringMatrix_def, Matrix.diagonal_mul]
      simp only [Matrix.submatrix_apply, Matrix.of_apply, Fmat]
      rcases eR.symm k with i | i
      · exact foxCrossingVec_eq_edgeDiff D hAlt i.1 _
      · dsimp [sgn, M₂]; ring
    have hprod_unit : (∏ k : Fin (2 * n - 1), sgn (eR.symm k)).natAbs = 1 := by
      rw [Int.natAbs_prod]; exact Finset.prod_eq_one fun k _ ↦ by
        rcases eR.symm k with i | i <;> [ (dsimp [sgn]; cases D.overPair i.1 <;> rfl); rfl ]
    rw [hfox, Matrix.det_mul, Matrix.det_diagonal, Int.natAbs_mul, hprod_unit, one_mul]
  rw [hfox_abs]
  have hcardF_fn : Fintype.card F' = Fintype.card (Fin n) := by
    have hc := card_blackFace_add_card_whiteFace D hAlt hPlan hConn
    have h1 := Fintype.card_subtype_compl (p := (· = b₀))
    have h2 := Fintype.card_subtype_compl (p := (· = w₀))
    simp only [Fintype.card_subtype_eq] at h1 h2
    have hbpos : 0 < Fintype.card (BlackFace D hAlt) := Fintype.card_pos_iff.mpr ⟨b₀⟩
    have hwpos : 0 < Fintype.card (WhiteFace D hAlt) := Fintype.card_pos_iff.mpr ⟨w₀⟩
    rw [Fintype.card_sum, h1, h2, Fintype.card_fin]; omega
  have hcardF : Fintype.card F' = n := hcardF_fn.trans (Fintype.card_fin n)
  let u₁ : E' → Fin n := fun e ↦ edgeOverCross D hAlt e.1
  let v₁ : E' → Fin n := fun e ↦ edgeUnderCross D hAlt e.1
  let G₁ := mkGraphOfSym2 (fun e : E' ↦ s(u₁ e, v₁ e))
  have hfinVG : Finite V(G₁) := by rw [mkGraphOfSym2_vertexSet]; infer_instance
  have hfinEG : Finite E(G₁) := by rw [mkGraphOfSym2_edgeSet]; infer_instance
  have htau₁_pos : 0 < spanningTreeCount G₁ :=
    @spanningTreeCount_pos_of_connected _ _ G₁ hfinVG hfinEG
      (connected_crossingDel D hAlt hn hConn e₀)
  obtain ⟨T, hT_mem1⟩ :=
    (Set.ncard_pos (finite_spanningTreeSets G₁)).mp (by rwa [← spanningTreeCount_def])
  obtain ⟨_, _, _, _, hT_card⟩ := mem_spanningTreeSets_iff.mp hT_mem1
  have hT_ncard : T.ncard = n - 1 := by
    rw [mkGraphOfSym2_vertexSet, Set.ncard_univ, Nat.card_eq_fintype_card,
      Fintype.card_fin] at hT_card; omega
  have hTc_ncard : Tᶜ.ncard = n := by
    have hadd := Set.ncard_add_ncard_compl T
    rw [Nat.card_eq_fintype_card, card_subtype_pdEdge_ne D e₀] at hadd; omega
  let eT : V' ≃ T := (Fintype.equivOfCardEq (by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hT_ncard, Fintype.card_subtype_compl,
      Fintype.card_subtype_eq, Fintype.card_fin])).symm
  let eTc : F' ≃ ↥(Tᶜ : Set E') := (Fintype.equivOfCardEq (by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hTc_ncard, hcardF])).symm
  have hM₁_T_sq : ((M₁ᵀ.submatrix (fun v : V' ↦ (eT v).1) id)).det ^ 2 = 1 := by
    have hdet1 := det_reduced_incidence_restrict u₁ v₁ v₀ T
    dsimp only at hdet1; rw [spanningTreeCount_restrict_of_mem hT_mem1] at hdet1
    have hsubM : M₁ᵀ.submatrix (Subtype.val : T → E') id = Matrix.of fun (e : T) (x : V') ↦
        (if x.1 = u₁ e.1 then (1 : ℤ) else 0) - (if x.1 = v₁ e.1 then 1 else 0) := by
      ext e x; simp [M₁, u₁, v₁, eq_comm]
    rw [det_sq_eq_det_transpose_mul,
      show M₁ᵀ.submatrix (fun v : V' ↦ (eT v).1) id = (M₁ᵀ.submatrix Subtype.val id).submatrix eT id
        from rfl, gram_submatrix_reindex eT (M₁ᵀ.submatrix Subtype.val id), hsubM]; exact hdet1
  let Bw : Matrix (Fin n) F' ℤ := Matrix.of fun i f ↦ match f with
    | .inl b => blackTaitIncidence D hAlt i b.1 | .inr w => -whiteTaitIncidence D hAlt i w.1
  let ePerm : (V' ⊕ F') ≃ E' := (Equiv.sumCongr eT eTc).trans (Equiv.Set.sumCompl T)
  let F_raw : Matrix (V' ⊕ Fin n) E' ℤ := Matrix.fromRows M₁ M₂
  let M₁_T : Matrix V' V' ℤ := M₁.submatrix id (fun v : V' ↦ (eT v).1)
  let M₂_T : Matrix (Fin n) V' ℤ := M₂.submatrix id (fun v : V' ↦ (eT v).1)
  let J_T : Matrix E' V' ℤ := Matrix.of fun e v ↦ if e = (eT v).1 then 1 else 0
  let P_raw : Matrix E' (V' ⊕ F') ℤ := Matrix.fromCols J_T Nsignedᵀ
  have hP_sub : P_raw.submatrix ePerm id = Matrix.fromBlocks (1 : Matrix V' V' ℤ)
      (Nsignedᵀ.submatrix (fun v : V' ↦ (eT v).1) id) 0
      (Nsignedᵀ.submatrix (fun f : F' ↦ (eTc f).1) id) := by
    ext (v | f) (v' | f')
    · simp only [P_raw, Matrix.submatrix_apply, id_eq, Matrix.fromCols_apply_inl, J_T,
        Matrix.of_apply, Matrix.fromBlocks_apply₁₁, Matrix.one_apply,
        show ePerm (.inl v) = (eT v).1 from rfl]
      by_cases hvv' : v = v'
      · subst hvv'; simp
      · simp [hvv', show (eT v).1 ≠ (eT v').1 from fun h ↦ hvv' (eT.injective (Subtype.ext h))]
    · rfl
    · simp only [P_raw, Matrix.submatrix_apply, id_eq, Matrix.fromCols_apply_inl, J_T,
        Matrix.of_apply, Matrix.fromBlocks_apply₂₁, show ePerm (.inr f) = (eTc f).1 from rfl]
      exact ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ (eT v').2) (eTc f).2
    · rfl
  have hP_sq : (P_raw.submatrix ePerm id).det ^ 2 = 1 := by
    rw [hP_sub, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul]
    exact fullEdge_cotree_face_det_sq D hAlt hConn e₀ v₀ T hcardF hT_mem1 eTc
  have hF_mul_P : F_raw * P_raw = Matrix.fromBlocks M₁_T 0 M₂_T Bw := by
    have h1 : M₁ * J_T = M₁_T := by ext i j; simp [Matrix.mul_apply, J_T, M₁_T]
    have h2 : M₂ * J_T = M₂_T := by ext i j; simp [Matrix.mul_apply, J_T, M₂_T]
    rw [show F_raw = Matrix.fromRows M₁ M₂ from rfl, show P_raw = Matrix.fromCols J_T Nsignedᵀ
      from rfl, Matrix.fromRows_mul_fromCols, h1, signed_crossing_mul_face_eq_zero D hAlt e₀ v₀,
      h2, foxOver_mul_face_eq_Bw D hAlt e₀]
  let eF := Fintype.equivOfCardEq hcardF_fn
  let eVF : (V' ⊕ F') ≃ (V' ⊕ Fin n) := Equiv.sumCongr (Equiv.refl V') eF
  let ePF : (V' ⊕ Fin n) ≃ E' := eVF.symm.trans ePerm
  have hF_sub_sq : (F_raw.submatrix id ePF).det ^ 2 = (Bw.submatrix id eF.symm).det ^ 2 := by
    have hmul : F_raw.submatrix id ePF * P_raw.submatrix ePF id =
        Matrix.fromBlocks M₁_T 0 M₂_T Bw := by
      rw [← hF_mul_P]; ext i j; simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq]
      exact Fintype.sum_equiv ePF _ _ fun _ ↦ rfl
    have hdet := congrArg (fun M : Matrix (V' ⊕ Fin n) (V' ⊕ Fin n) ℤ ↦ M.det ^ 2)
      (congrArg (fun M : Matrix (V' ⊕ Fin n) (V' ⊕ F') ℤ ↦ M.submatrix id eVF.symm) hmul)
    have h_lhs : (F_raw.submatrix id ePF * P_raw.submatrix ePF id).submatrix id eVF.symm =
        F_raw.submatrix id ePF * ((P_raw.submatrix ePerm id).submatrix eVF.symm eVF.symm) := by
      ext i j; simp only [Matrix.submatrix_apply, Matrix.mul_apply, id_eq, ePF, Equiv.trans_apply]
    have h_rhs : (Matrix.fromBlocks M₁_T (0 : Matrix V' F' ℤ) M₂_T Bw).submatrix id eVF.symm =
        Matrix.fromBlocks M₁_T (0 : Matrix V' (Fin n) ℤ) M₂_T (Bw.submatrix id eF.symm) := by
      ext (v | i) (v' | j) <;> rfl
    rw [h_lhs, h_rhs, Matrix.det_mul, mul_pow, Matrix.det_submatrix_equiv_self eVF.symm, hP_sq,
      mul_one, Matrix.det_fromBlocks_zero₁₂, mul_pow,
      show M₁_T = (M₁ᵀ.submatrix (fun v : V' ↦ (eT v).1) id)ᵀ from by ext i j; rfl,
      Matrix.det_transpose, hM₁_T_sq, one_mul] at hdet
    exact hdet
  have hFmat_sq : Fmat.det ^ 2 = (Bw.submatrix id eF.symm).det ^ 2 := by
    let eCol : Fin (2 * n - 1) ≃ V' ⊕ Fin n := eE.symm.trans ePF.symm
    have hsub_eq : (F_raw.submatrix id ePF).submatrix eR.symm eCol = Fmat := by
      ext i j; simp only [Fmat, F_raw, Matrix.submatrix_apply, eCol, Equiv.trans_apply]
      rw [ePF.apply_symm_apply]; rcases eR.symm i with v | v <;> rfl
    have ha := Matrix.abs_det_submatrix_equiv_equiv eR.symm eCol (F_raw.submatrix id ePF)
    rw [hsub_eq] at ha; rw [← sq_abs Fmat.det, ha, sq_abs]; exact hF_sub_sq
  have hFsq : (Fmat.det.natAbs : ℤ) ^ 2 =
      (spanningTreeCount (blackTaitMultigraph D hAlt) : ℤ) ^ 2 := by
    rw [Int.natAbs_sq, hFmat_sq]
    exact gram_Bw_eq_blockLaplacian D hAlt hPlan hConn hn e₀ hcardF_fn
  exact Int.ofNat.inj ((sq_eq_sq₀ (Int.natCast_nonneg _) (Int.natCast_nonneg _)).mp hFsq)

/-- **Kirchhoff matrix--tree identity for Fox determinants**: for every connected planar alternating
diagram `D : PDCode n` with `1 ≤ n`,
`τ(G_B(D)) = τ(G_W(D)) = foxDeterminant D`. -/
theorem spanningTreeCount_blackTaitMultigraph_eq_foxDeterminant {n : ℕ} (D : PDCode n)
    (hAlt : D.IsAlternating) (hPlan : D.IsPlanar) (hConn : D.toPermutationTriple.IsConnected)
    (hn : 1 ≤ n) :
    spanningTreeCount (blackTaitMultigraph D hAlt) = foxDeterminant D := by
  simp only [foxDeterminant_def, hn, ↓reduceDIte]
  exact (fullEdge_incidence_det_abs_eq D hAlt hPlan hConn hn
    (pdEdge D ⟨0, by omega⟩) ⟨0, hn⟩).symm

/-- **Checkerboard Tait spanning-tree / knot-determinant theorem**: for a connected planar
alternating diagram `D : PDCode n` (`1 ≤ n`),
`τ(G_B(D)) = τ(G_W(D)) = foxDeterminant D`, and for any single-component oriented lift `O`,
`τ(G_B(D)) = |laurentEval (-1 : ℤˣ) (normalizedAlexanderPoly O)|`. -/
theorem taitCheckerboardGraph_spanningTree_knotDet {n : ℕ} (D : PDCode n)
    (hAlt : D.IsAlternating) (hPlan : D.IsPlanar) (hConn : D.toPermutationTriple.IsConnected)
    (hn : 1 ≤ n) :
    spanningTreeCount (blackTaitMultigraph D hAlt) =
        spanningTreeCount (whiteTaitMultigraph D hAlt) ∧
      spanningTreeCount (blackTaitMultigraph D hAlt) = foxDeterminant D ∧
      ∀ (O : OrientedPDCode n), O.toPDCode = D → O.componentCount = 1 →
        spanningTreeCount (blackTaitMultigraph D hAlt) =
          (laurentEval (-1 : ℤˣ) (normalizedAlexanderPoly O)).natAbs := by
  refine ⟨spanningTreeCount_blackTaitMultigraph_eq_white D hAlt hPlan hConn hn,
    spanningTreeCount_blackTaitMultigraph_eq_foxDeterminant D hAlt hPlan hConn hn,
    fun O hO hcomp ↦ ?_⟩
  subst hO
  rw [spanningTreeCount_blackTaitMultigraph_eq_foxDeterminant O.toPDCode hAlt hPlan hConn hn,
    foxDeterminant_eq_natAbs_evalNegOne_normalizedAlexanderPoly O hPlan hcomp]

end KnotDeterminantIdentity

/-! ### 4. Crossing-Number Lower Bound -/

section CrossingLowerBound

/-- **Crossing-number lower bound via Tait spanning trees**: for every connected planar reduced
alternating diagram `D : PDCode n` with `1 ≤ n`, `n ≤ τ(G_B(D))`. -/
theorem crossingCount_le_spanningTreeCount_of_reducedAlternating {n : ℕ} (D : PDCode n)
    (hAlt : D.IsAlternating) (hRed : D.IsReduced) (hPlan : D.IsPlanar)
    (hConn : D.toPermutationTriple.IsConnected) (hn : 1 ≤ n) :
    n ≤ spanningTreeCount (blackTaitMultigraph D hAlt) := by
  have hConnB := connected_blackTaitMultigraph D hAlt hn hConn
  have hfinV : Finite V(blackTaitMultigraph D hAlt) := by
    rw [blackTaitMultigraph_vertexSet]; infer_instance
  have hfinE : Finite E(blackTaitMultigraph D hAlt) := by
    rw [blackTaitMultigraph_edgeSet]; infer_instance
  have hno := (isReducedAlternating_noIsthmusNoLoop_iff D hAlt hPlan hConn hn).mp hRed
  have hset : nonLoopNonBridgeEdges (blackTaitMultigraph D hAlt) = Set.univ := by
    ext i; simp only [mem_nonLoopNonBridgeEdges_iff, blackTaitMultigraph_edgeSet, Set.mem_univ,
      true_and, iff_true]; exact hno i
  have hle := ncard_nonLoopNonBridgeEdges_le_spanningTreeCount hConnB
  rwa [hset, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] at hle

/-- **Crossing-number lower bound via Fox determinant**: for every connected planar reduced
alternating diagram `D : PDCode n` with `1 ≤ n`, `n ≤ foxDeterminant D`. -/
theorem crossingCount_le_foxDeterminant_of_reducedAlternating {n : ℕ} (D : PDCode n)
    (hAlt : D.IsAlternating) (hRed : D.IsReduced) (hPlan : D.IsPlanar)
    (hConn : D.toPermutationTriple.IsConnected) (hn : 1 ≤ n) :
    n ≤ foxDeterminant D := by
  rw [← spanningTreeCount_blackTaitMultigraph_eq_foxDeterminant D hAlt hPlan hConn hn]
  exact crossingCount_le_spanningTreeCount_of_reducedAlternating D hAlt hRed hPlan hConn hn

end CrossingLowerBound


end KnotTheory.AlternatingKauffmanAlex
