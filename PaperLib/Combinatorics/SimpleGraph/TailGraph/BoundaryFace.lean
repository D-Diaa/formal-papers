module

public import PaperLib.Combinatorics.Graph.Tree
public import PaperLib.Combinatorics.SimpleGraph.RibbonGraph.CleanMap.Basic
public import PaperLib.Combinatorics.SimpleGraph.TailGraph.Basic
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Data.List.Cycle
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import TauCeti.Combinatorics.Graph.Serre.Cycle.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.Graph.Connectivity.Bridge.Basic
import TauCeti.Combinatorics.Graph.Connectivity.Isomorphism
import TauCeti.Combinatorics.Graph.Serre.Cycle.Basis
import TauCeti.GroupTheory.Perm.Basic

/-!
# Multigraph Bridges, First Betti Number, Boundary Faces, and Broken-Face Cycles

This module develops multigraph bridges, loop counting, one-particle irreducibility, boundary
faces, Euler characteristic, broken-face cyclic words, isomorphisms, and the vacuum ribbon-graph
bridge for `PaperLib.TailGraph` and `PaperLib.RibbonTailGraph`.

## Main definitions

* `PaperLib.TailGraph.toInternalGraph`, `PaperLib.TailGraph.toOrdinaryGraph`: internal and
  tail-leaf multigraph bridges.
* `PaperLib.TailGraph.firstBetti`, `PaperLib.TailGraph.IsOneLoop`, `PaperLib.TailGraph.IsOnePI`:
  loop number, one-loop, and one-particle-irreducible (1PI) invariants.
* `PaperLib.RibbonTailGraph.facePerm`, `PaperLib.RibbonTailGraph.Face`,
  `PaperLib.RibbonTailGraph.faceOf`, `PaperLib.RibbonTailGraph.faceDegree`,
  `PaperLib.RibbonTailGraph.faceCycleEquiv`, `PaperLib.RibbonTailGraph.IsBrokenFace`,
  `PaperLib.RibbonTailGraph.IsUnbrokenFace`, `PaperLib.RibbonTailGraph.eulerChar`: face orbits,
  broken/unbroken faces, and Euler characteristic.
* `PaperLib.RibbonTailGraph.orbitList`, `PaperLib.RibbonTailGraph.brokenFaceCycle`,
  `PaperLib.RibbonTailGraph.externalLegMultiset`: cyclic boundary leg words and external-leg
  multiset.
* `PaperLib.TailGraph.Iso`, `PaperLib.RibbonTailGraph.Iso`,
  `PaperLib.RibbonTailGraph.toTauCetiRibbonGraph`: isomorphisms and the vacuum bridge to
  `PaperLib.RibbonGraph`.

## Main results

* `PaperLib.TailGraph.toInternalGraph_connected_iff`,
  `PaperLib.TailGraph.toOrdinaryGraph_isLeaf_tail`,
  `PaperLib.TailGraph.toOrdinaryGraph_degree_tail`: connectedness and tail-leaf degree theorems.
* `PaperLib.TailGraph.firstBetti_eq_ordinary`,
  `PaperLib.TailGraph.finrank_ker_incidenceBoundary_eq_firstBetti`,
  `PaperLib.TailGraph.IsOnePI.loopless_of_two_vert_two_edge`: tail-leaf invariance, Serre cycle
  dimension bridge, and 1PI structural properties.
* `PaperLib.RibbonTailGraph.sum_faceDegree`, `PaperLib.RibbonTailGraph.eulerChar_add_firstBetti`,
  `PaperLib.RibbonTailGraph.brokenFaceCycle_eq_nil_iff`,
  `PaperLib.RibbonTailGraph.eulerChar_toTauCetiRibbonGraph`: face-degree sum, Euler-Betti
  identity, broken-face word characterization, and vacuum Euler-characteristic agreement.

## References

* Sergei K. Lando and Alexander K. Zvonkin, *Graphs on Surfaces and Their Applications*,
  Springer (2004), doi:`10.1007/978-3-540-38361-1`.
* Joanna A. Ellis-Monaghan and Iain Moffatt, *Graphs on Surfaces*,
  Springer (2013), doi:`10.1007/978-1-4614-6971-1`.
* C. Paul Bonnington and Charles H. C. Little, *The Foundations of Topological Graph Theory*,
  Springer (1995), doi:`10.1007/978-1-4612-2540-9`.
* Sergei Chmutov, *Generalized duality for graphs on surfaces and the signed Bollobás–Riordan
  polynomial*, Journal of Combinatorial Theory, Series B **99** (2009), 617–638,
  doi:`10.1016/j.jctb.2008.09.007`.
* Alexander Stoimenow, *Enumeration of Chord Diagrams and an Upper Bound for Vassiliev Invariants*,
  Journal of Knot Theory and Its Ramifications **7** (1998), 93–114,
  doi:`10.1142/s0218216598000073`.
* Vladimir Hinich and Arkady Vaintrob, *Cyclic operads and algebra of chord diagrams*,
  Selecta Mathematica **8** (2002), 237–282, doi:`10.1007/s00029-002-8106-2`.
-/

public section

open scoped Graph

namespace PaperLib

namespace TailGraph

/-! ### Multigraph bridges -/

section MultigraphBridges
variable {V H : Type*} (G : TailGraph V H)

/-- The internal multigraph of `G`, with vertices `V` and edges `{e | G.IsInternalEdge e}`. -/
def toInternalGraph : Graph V G.Edge where
  vertexSet := Set.univ
  edgeSet := {e | G.IsInternalEdge e}
  IsLink e u v :=
    ∃ h, G.toEdge h = e ∧ G.IsInternalHalfEdge h ∧ G.src h = u ∧ G.src (G.inv h) = v
  isLink_symm _ _ :=
    { symm := by
        rintro _ _ ⟨h, he, hi, hu, hv⟩
        exact ⟨G.inv h, (G.toEdge_inv h).trans he, (G.isInternalHalfEdge_inv_iff h).mpr hi,
          hv, by rw [G.inv_inv, hu]⟩ }
  eq_or_eq_of_isLink_of_isLink := by
    rintro e x y v w ⟨h₁, he₁, _, hx, _⟩ ⟨h₂, he₂, _, hv, hw⟩
    rcases G.toEdge_eq_iff.mp (he₁.trans he₂.symm) with rfl | hinv
    · exact Or.inl (hx.symm.trans hv)
    · exact Or.inr (by rw [← hx, ← hw, ← hinv, G.inv_inv])
  edge_mem_iff_exists_isLink e :=
    ⟨fun ⟨h, he, hi⟩ ↦ ⟨G.src h, G.src (G.inv h), h, he, hi, rfl, rfl⟩,
     fun ⟨_, _, h, he, hi, _, _⟩ ↦ ⟨h, he, hi⟩⟩
  left_mem_of_isLink _ _ _ _ := Set.mem_univ _

/-- The vertex set of `G.toInternalGraph` is `Set.univ`. -/
@[simp, grind =] theorem toInternalGraph_vertexSet : V(G.toInternalGraph) = Set.univ := by
  exact Set.ext fun _ ↦ Iff.rfl

/-- The edge set of `G.toInternalGraph` is `{e | G.IsInternalEdge e}`. -/
@[simp, grind =] theorem toInternalGraph_edgeSet :
    E(G.toInternalGraph) = {e | G.IsInternalEdge e} := by exact Set.ext fun _ ↦ Iff.rfl

/-- Characterization of links in `G.toInternalGraph`. -/
theorem toInternalGraph_isLink (e : G.Edge) (u v : V) :
    G.toInternalGraph.IsLink e u v ↔
      ∃ h, G.toEdge h = e ∧ G.IsInternalHalfEdge h ∧ G.src h = u ∧ G.src (G.inv h) = v := by
  rfl

/-- Characterization of adjacency in `G.toInternalGraph`. -/
theorem toInternalGraph_adj (u v : V) :
    G.toInternalGraph.Adj u v ↔
      ∃ h, G.IsInternalHalfEdge h ∧ G.src h = u ∧ G.src (G.inv h) = v := by
  exact ⟨fun ⟨_, h, _, hi, hu, hv⟩ ↦ ⟨h, hi, hu, hv⟩, fun ⟨h, hi, hu, hv⟩ ↦ ⟨_, h, rfl, hi, hu, hv⟩⟩

/-- Reachability in `G.toInternalGraph` coincides with chains of internal half-edges. -/
theorem toInternalGraph_reachable_iff (u v : V) :
    G.toInternalGraph.Reachable u v ↔
      Relation.ReflTransGen
        (fun a b ↦ ∃ h, G.inv h ≠ h ∧ G.src h = a ∧ G.src (G.inv h) = b) u v := by
  constructor
  · intro hr
    rw [Graph.reachable_def] at hr; rcases hr with ⟨hu, ⟨p⟩⟩; clear hu
    induction p with
    | nil => exact Relation.ReflTransGen.refl
    | @cons a b c e hlink _ ih =>
      obtain ⟨h, _, hi, ha, hb⟩ := (G.toInternalGraph_isLink e a b).mp hlink
      exact Relation.ReflTransGen.head ⟨h, hi, ha, hb⟩ ih
  · intro hrt
    induction hrt with
    | refl => exact Graph.Reachable.refl (Set.mem_univ u)
    | tail _ hstep ih =>
      obtain ⟨h, hi, ha, hb⟩ := hstep
      exact ih.trans (Graph.IsLink.reachable ⟨h, rfl, hi, ha, hb⟩)

/-- Multigraph connectedness of `G.toInternalGraph` agrees with `G.IsConnected`. -/
theorem toInternalGraph_connected_iff : G.toInternalGraph.Connected ↔ G.IsConnected := by
  rw [Graph.connected_iff_forall_reachable, G.isConnected_iff, toInternalGraph_vertexSet]
  refine and_congr ⟨fun ⟨x, _⟩ ↦ ⟨x⟩, fun ⟨x⟩ ↦ ⟨x, Set.mem_univ _⟩⟩ ⟨fun h u v ↦ ?_,
    fun h u v _ _ ↦ ?_⟩
  · exact (G.toInternalGraph_reachable_iff u v).mp (h (Set.mem_univ u) (Set.mem_univ v))
  · exact (G.toInternalGraph_reachable_iff u v).mpr (h u v)

/-- The ordinary multigraph obtained from `G` by attaching a degree-`1` leaf vertex
`Sum.inr ⟨h, ht⟩` to each boundary tail `h` and retaining all internal edges on `Sum.inl`. -/
def toOrdinaryGraph : Graph (V ⊕ {h : H // G.IsTail h}) G.Edge where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink e x y :=
    (∃ h, G.toEdge h = e ∧ G.IsInternalHalfEdge h ∧
      x = Sum.inl (G.src h) ∧ y = Sum.inl (G.src (G.inv h))) ∨
    (∃ (h : H) (ht : G.IsTail h), G.toEdge h = e ∧
      ((x = Sum.inl (G.src h) ∧ y = Sum.inr ⟨h, ht⟩) ∨
       (x = Sum.inr ⟨h, ht⟩ ∧ y = Sum.inl (G.src h))))
  isLink_symm _ _ :=
    { symm := by
        rintro _ _ (⟨h, he, hi, hx, hy⟩ | ⟨h, ht, he, hxy⟩)
        · exact Or.inl ⟨G.inv h, (G.toEdge_inv h).trans he,
            (G.isInternalHalfEdge_inv_iff h).mpr hi, hy, by rw [G.inv_inv, hx]⟩
        · exact Or.inr ⟨h, ht, he, hxy.elim (fun ⟨ha, hb⟩ ↦ Or.inr ⟨hb, ha⟩)
            (fun ⟨ha, hb⟩ ↦ Or.inl ⟨hb, ha⟩)⟩ }
  eq_or_eq_of_isLink_of_isLink := by
    rintro e x y v w
      (⟨h₁, he₁, hi₁, hx, _⟩ | ⟨h₁, ht₁, he₁, hx⟩)
      (⟨h₂, he₂, hi₂, hv, hw⟩ | ⟨h₂, ht₂, he₂, hv⟩)
    · rcases G.toEdge_eq_iff.mp (he₁.trans he₂.symm) with rfl | hinv
      · exact Or.inl (hx.trans hv.symm)
      · exact Or.inr (by rw [hx, hw, ← hinv, G.inv_inv])
    · exact absurd ht₂ ((G.isInternalEdge_toEdge_iff h₂).mp
        (he₂ ▸ he₁ ▸ (G.isInternalEdge_toEdge_iff h₁).mpr hi₁))
    · exact absurd ht₁ ((G.isInternalEdge_toEdge_iff h₁).mp
        (he₁ ▸ he₂ ▸ (G.isInternalEdge_toEdge_iff h₂).mpr hi₂))
    · have h12 : h₁ = h₂ := (G.toEdge_eq_iff.mp (he₁.trans he₂.symm)).elim id (ht₁ ▸ ·)
      subst h12
      rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        first | exact Or.inl rfl | exact Or.inr rfl
  edge_mem_iff_exists_isLink e :=
    ⟨fun _ ↦ by
      obtain ⟨h, rfl⟩ := G.toEdge_surjective e
      by_cases ht : G.IsTail h
      · exact ⟨Sum.inl (G.src h), Sum.inr ⟨h, ht⟩, Or.inr ⟨h, ht, rfl, Or.inl ⟨rfl, rfl⟩⟩⟩
      · exact ⟨Sum.inl (G.src h), Sum.inl (G.src (G.inv h)), Or.inl ⟨h, rfl, ht, rfl, rfl⟩⟩,
     fun _ ↦ Set.mem_univ e⟩
  left_mem_of_isLink _ _ _ _ := Set.mem_univ _

/-- The vertex set of `G.toOrdinaryGraph` is `Set.univ`. -/
@[simp, grind =] theorem toOrdinaryGraph_vertexSet : V(G.toOrdinaryGraph) = Set.univ := by rfl

/-- The edge set of `G.toOrdinaryGraph` is `Set.univ`. -/
@[simp, grind =] theorem toOrdinaryGraph_edgeSet : E(G.toOrdinaryGraph) = Set.univ := by rfl

/-- Characterization of links in `G.toOrdinaryGraph`. -/
theorem toOrdinaryGraph_isLink (e : G.Edge) (x y : V ⊕ {h : H // G.IsTail h}) :
    G.toOrdinaryGraph.IsLink e x y ↔
      (∃ h, G.toEdge h = e ∧ G.IsInternalHalfEdge h ∧
        x = Sum.inl (G.src h) ∧ y = Sum.inl (G.src (G.inv h))) ∨
      (∃ (h : H) (ht : G.IsTail h), G.toEdge h = e ∧
        ((x = Sum.inl (G.src h) ∧ y = Sum.inr ⟨h, ht⟩) ∨
         (x = Sum.inr ⟨h, ht⟩ ∧ y = Sum.inl (G.src h)))) := by
  rfl

/-- Every internal half-edge `h` yields an internal link in `G.toOrdinaryGraph`. -/
theorem toOrdinaryGraph_isLink_internal {h : H} (hi : G.IsInternalHalfEdge h) :
    G.toOrdinaryGraph.IsLink (G.toEdge h) (Sum.inl (G.src h)) (Sum.inl (G.src (G.inv h))) := by
  exact Or.inl ⟨h, rfl, hi, rfl, rfl⟩

/-- Every boundary tail `h` links `Sum.inl (G.src h)` to its leaf `Sum.inr ⟨h, ht⟩`. -/
theorem toOrdinaryGraph_isLink_tail {h : H} (ht : G.IsTail h) :
    G.toOrdinaryGraph.IsLink (G.toEdge h) (Sum.inl (G.src h)) (Sum.inr ⟨h, ht⟩) := by
  exact Or.inr ⟨h, ht, rfl, Or.inl ⟨rfl, rfl⟩⟩

/-- In `G.toOrdinaryGraph`, a tail leaf vertex is incident solely to `G.toEdge h`. -/
theorem toOrdinaryGraph_inc_tail_iff {h : H} (ht : G.IsTail h) (e : G.Edge) :
    G.toOrdinaryGraph.Inc e (Sum.inr ⟨h, ht⟩) ↔ e = G.toEdge h := by
  refine ⟨?_, fun he ↦ he ▸ (G.toOrdinaryGraph_isLink_tail ht).inc_right⟩
  rintro ⟨y, ⟨_, _, _, hbad, _⟩ | ⟨h', ht', he, (⟨hbad, _⟩ | ⟨hinj, _⟩)⟩⟩
  · cases hbad
  · cases hbad
  · obtain rfl := congrArg Subtype.val (Sum.inr.inj hinj).symm; exact he.symm

/-- No edge of `G.toOrdinaryGraph` forms a loop at a tail leaf vertex. -/
theorem toOrdinaryGraph_not_isLoopAt_tail {h : H} (ht : G.IsTail h) (e : G.Edge) :
    ¬ G.toOrdinaryGraph.IsLoopAt e (Sum.inr ⟨h, ht⟩) := by
  rintro (⟨_, _, _, hbad, _⟩ | ⟨_, _, _, (⟨hbad, _⟩ | ⟨_, hbad⟩)⟩) <;> cases hbad

/-- Every tail leaf vertex `Sum.inr ⟨h, ht⟩` is a leaf in `G.toOrdinaryGraph`. -/
theorem toOrdinaryGraph_isLeaf_tail {h : H} (ht : G.IsTail h) :
    G.toOrdinaryGraph.IsLeaf (Sum.inr ⟨h, ht⟩) := by
  rw [Graph.isLeaf_iff_existsUnique_inc_and_not_isLoopAt]
  exact ⟨⟨G.toEdge h, (G.toOrdinaryGraph_inc_tail_iff ht _).mpr rfl,
    fun e he ↦ (G.toOrdinaryGraph_inc_tail_iff ht e).mp he⟩,
    G.toOrdinaryGraph_not_isLoopAt_tail ht⟩

/-- Every tail leaf vertex `Sum.inr ⟨h, ht⟩` has degree `1` in `G.toOrdinaryGraph`. -/
theorem toOrdinaryGraph_degree_tail {h : H} (ht : G.IsTail h) :
    G.toOrdinaryGraph.degree (Sum.inr ⟨h, ht⟩) = 1 := by
  have hset : G.toOrdinaryGraph.incidenceSet (Sum.inr ⟨h, ht⟩) = {G.toEdge h} := by
    ext e; rw [Graph.mem_incidenceSet, Set.mem_singleton_iff]
    exact G.toOrdinaryGraph_inc_tail_iff ht e
  have hfin : (G.toOrdinaryGraph.incidenceSet (Sum.inr ⟨h, ht⟩)).Finite := by
    rw [hset]; exact Set.finite_singleton (G.toEdge h)
  exact (Graph.isLeaf_iff_degree_eq_one hfin).mp (G.toOrdinaryGraph_isLeaf_tail ht)

end MultigraphBridges

/-! ### First Betti number, Serre-cycle bridge, one-loop, and 1PI -/

section BettiAndOnePI
variable {V H : Type*} (G : TailGraph V H)

/-- The first Betti (loop) number `|E_int| - |V| + 1` of a finite tail graph. -/
def firstBetti [Fintype V] [Fintype H] [DecidableEq H] : ℤ :=
  (Fintype.card {e : G.Edge // G.IsInternalEdge e} : ℤ) - Fintype.card V + 1

/-- Definitional characterization of `TailGraph.firstBetti`. -/
theorem firstBetti_def [Fintype V] [Fintype H] [DecidableEq H] :
    G.firstBetti = (Fintype.card {e : G.Edge // G.IsInternalEdge e} : ℤ) - Fintype.card V + 1 := by
  rfl

/-- Attaching one leaf vertex per boundary tail leaves the first Betti number unchanged. -/
theorem firstBetti_eq_ordinary [Fintype V] [Fintype H] [DecidableEq H] :
    G.firstBetti =
      (Fintype.card G.Edge : ℤ) - Fintype.card (V ⊕ {h : H // G.IsTail h}) + 1 := by
  rw [firstBetti_def]
  have hE := G.card_edge_eq_card_tail_add_card_internalEdge
  have hV : Fintype.card (V ⊕ {h : H // G.IsTail h}) =
      Fintype.card V + Fintype.card {h : H // G.IsTail h} := Fintype.card_sum
  omega

/-- **Serre-cycle bridge.** For a finite connected tail graph `G` and any orientation `O` of
`G.toInternalSerreGraph`, the rational cycle space has dimension `G.firstBetti`. -/
theorem finrank_ker_incidenceBoundary_eq_firstBetti
    [Fintype V] [Fintype H] [DecidableEq H]
    (hconn : G.IsConnected) {O : Set G.toInternalSerreGraph.E}
    (hO : G.toInternalSerreGraph.IsOrientation O) :
    (Module.finrank ℚ (G.toInternalSerreGraph.incidenceBoundary O ℚ).ker : ℤ) =
      G.firstBetti := by
  classical
  have hFV : Fintype G.toInternalSerreGraph.V := ‹Fintype V›
  have hFinV : Finite G.toInternalSerreGraph.V := hFV.finite
  have hFinE : Finite G.toInternalSerreGraph.E := @Subtype.finite H ‹Fintype H›.finite _
  have hserre := @TauCeti.SerreGraph.finrank_ker_incidenceBoundary_add_card
    G.toInternalSerreGraph O ℚ _ _ hFinV (@Subtype.finite _ hFinE _)
  have hO_equiv : O ≃ {e : G.Edge // G.IsInternalEdge e} :=
    Equiv.ofBijective
      (fun d ↦ ⟨G.toEdge d.1.1, (G.isInternalEdge_toEdge_iff d.1.1).mpr d.1.2⟩)
      ⟨by
        rintro ⟨⟨h₁, hi₁⟩, hh₁⟩ ⟨⟨h₂, hi₂⟩, hh₂⟩ heq
        rcases G.toEdge_eq_iff.mp (congrArg Subtype.val heq) with rfl | hinv
        · rfl
        · let d₁ : G.toInternalSerreGraph.E := ⟨h₁, hi₁⟩
          have hrev : G.toInternalSerreGraph.rev d₁ = ⟨h₂, hi₂⟩ := Subtype.ext hinv
          exact absurd (hrev ▸ hh₂)
            (TauCeti.SerreGraph.IsOrientation.rev_notMem_of_mem _ hO d₁ hh₁),
       by
        rintro ⟨e, h, rfl, hi⟩
        let d : G.toInternalSerreGraph.E := ⟨h, hi⟩
        by_cases hmem : d ∈ O
        · exact ⟨⟨d, hmem⟩, rfl⟩
        · exact ⟨⟨G.toInternalSerreGraph.rev d,
            (TauCeti.SerreGraph.IsOrientation.mem_rev_iff _ hO d).mpr hmem⟩,
            Subtype.ext (G.toEdge_inv h)⟩⟩
  have hcardO : Nat.card O = Fintype.card {e : G.Edge // G.IsInternalEdge e} := by
    rw [Nat.card_congr hO_equiv, Nat.card_eq_fintype_card]
  have hsup_conn : (G.toInternalSerreGraph.supportGraph O).Connected := by
    rw [G.isConnected_iff] at hconn
    rw [SimpleGraph.connected_iff]
    refine ⟨fun u v ↦ ?_, hconn.1⟩
    induction hconn.2 u v with
    | refl => exact SimpleGraph.Reachable.rfl
    | @tail b c _ hstep ih =>
      obtain ⟨h, hi, hb, hc⟩ := hstep
      by_cases hbc : b = c
      · exact hbc ▸ ih
      · refine ih.trans (SimpleGraph.Adj.reachable ?_)
        rw [TauCeti.SerreGraph.supportGraph_adj]; refine ⟨hbc, ?_⟩
        let d : G.toInternalSerreGraph.E := ⟨h, hi⟩
        by_cases hmem : d ∈ O
        · exact Or.inl ⟨d, hmem, hb, hc⟩
        · exact Or.inr ⟨G.toInternalSerreGraph.rev d,
            (TauCeti.SerreGraph.IsOrientation.mem_rev_iff _ hO d).mpr hmem, hc, by
            rw [TauCeti.SerreGraph.tgt_def, toInternalSerreGraph_src,
              toInternalSerreGraph_rev_val, toInternalSerreGraph_rev_val, G.inv_inv]
            exact hb⟩
  have hcomp : Nat.card (G.toInternalSerreGraph.supportGraph O).ConnectedComponent = 1 :=
    SimpleGraph.card_connectedComponent_eq_one_iff.mpr hsup_conn
  have hcardV : Nat.card G.toInternalSerreGraph.V = Fintype.card V :=
    Nat.card_eq_fintype_card (α := V)
  rw [hcardV, hcardO, hcomp] at hserre; rw [firstBetti_def]; omega

/-- A finite tail graph is *one-loop* if it is connected and has first Betti number `1`. -/
def IsOneLoop [Fintype V] [Fintype H] [DecidableEq H] : Prop :=
  G.IsConnected ∧ G.firstBetti = 1

/-- Characterization of `TailGraph.IsOneLoop`. -/
theorem isOneLoop_iff [Fintype V] [Fintype H] [DecidableEq H] :
    G.IsOneLoop ↔ G.IsConnected ∧ G.firstBetti = 1 := by rfl

/-- A finite tail graph is one-loop iff it is connected and `|E_int| = |V|`. -/
theorem isOneLoop_iff_card_internalEdge_eq_card_vert
    [Fintype V] [Fintype H] [DecidableEq H] :
    G.IsOneLoop ↔
      G.IsConnected ∧ Fintype.card {e : G.Edge // G.IsInternalEdge e} = Fintype.card V := by
  rw [isOneLoop_iff, firstBetti_def]
  exact ⟨fun ⟨h1, _⟩ ↦ ⟨h1, by omega⟩, fun ⟨h1, _⟩ ↦ ⟨h1, by omega⟩⟩

/-- A tail graph is *one-particle irreducible* (`IsOnePI`) if its internal multigraph is
connected, not a forest, and bridge-free. -/
def IsOnePI : Prop :=
  G.toInternalGraph.Connected ∧ ¬ G.toInternalGraph.IsForest ∧ ∀ e, ¬ G.toInternalGraph.IsBridge e

/-- Characterization of `TailGraph.IsOnePI`. -/
theorem isOnePI_iff :
    G.IsOnePI ↔ G.toInternalGraph.Connected ∧ ¬ G.toInternalGraph.IsForest ∧
      ∀ e, ¬ G.toInternalGraph.IsBridge e := by rfl

/-- Constructs `G.IsOnePI` from connectedness, non-acyclicity, and absence of bridges. -/
theorem isOnePI_of_connected_not_forest_no_bridge (hconn : G.IsConnected)
    (hnf : ¬ G.toInternalGraph.IsForest) (hnb : ∀ e, ¬ G.toInternalGraph.IsBridge e) :
    G.IsOnePI := by exact ⟨G.toInternalGraph_connected_iff.mpr hconn, hnf, hnb⟩

variable {G}
/-- Every 1PI tail graph is connected. -/
theorem IsOnePI.isConnected (h : G.IsOnePI) : G.IsConnected := by
  exact G.toInternalGraph_connected_iff.mp h.1

/-- Every 1PI tail graph contains at least one internal edge. -/
theorem IsOnePI.exists_internalEdge (h : G.IsOnePI) : ∃ e : G.Edge, G.IsInternalEdge e := by
  by_contra hno; push Not at hno
  exact h.2.1 (Graph.isForest_iff_forall_isBridge.mpr fun e he ↦ (hno e he).elim)

/-- The internal multigraph of a 1PI tail graph is never a tree. -/
theorem IsOnePI.not_isTree (h : G.IsOnePI) : ¬ G.toInternalGraph.IsTree := by
  exact fun htree ↦ h.2.1 htree.isForest

/-- On two vertices, a 1PI tail graph cannot have exactly one internal edge. -/
theorem IsOnePI.not_isTree_two_vert [Fintype V] [Fintype H] [DecidableEq H]
    (hV : Fintype.card V = 2) (h : G.IsOnePI) :
    Fintype.card {e : G.Edge // G.IsInternalEdge e} ≠ 1 := by
  intro hE
  have hVcard : V(G.toInternalGraph).ncard = 2 := by
    rw [toInternalGraph_vertexSet, Set.ncard_univ, Nat.card_eq_fintype_card, hV]
  have hEcard : E(G.toInternalGraph).ncard = 1 := by
    rw [toInternalGraph_edgeSet, ← Nat.card_coe_set_eq]
    exact (Nat.card_eq_fintype_card (α := {e : G.Edge // G.IsInternalEdge e})).trans hE
  exact h.not_isTree (Graph.isTree_iff_connected_and_ncard_vertexSet_eq.mpr ⟨h.1, by omega⟩)

/-- On two vertices, a 1PI tail graph has strictly more than one internal edge. -/
theorem IsOnePI.card_internalEdge_gt_one_of_two_vert [Fintype V] [Fintype H] [DecidableEq H]
    (hV : Fintype.card V = 2) (h : G.IsOnePI) :
    1 < Fintype.card {e : G.Edge // G.IsInternalEdge e} := by
  have hVcard : V(G.toInternalGraph).ncard = 2 := by
    rw [toInternalGraph_vertexSet, Set.ncard_univ, Nat.card_eq_fintype_card, hV]
  have hEcard : E(G.toInternalGraph).ncard = Fintype.card {e : G.Edge // G.IsInternalEdge e} := by
    rw [toInternalGraph_edgeSet, ← Nat.card_coe_set_eq]
    exact Nat.card_eq_fintype_card (α := {e : G.Edge // G.IsInternalEdge e})
  have hcomp : G.toInternalGraph.componentCount = 1 := Graph.componentCount_eq_one_iff.mpr h.1
  have hle := G.toInternalGraph.ncard_vertexSet_le_ncard_edgeSet_add_componentCount
  have hne := h.not_isTree_two_vert hV; omega

/-- On two vertices with two internal edges, every internal half-edge of a 1PI tail graph links
the two distinct vertices (no self-loops). -/
theorem IsOnePI.src_ne_src_inv_of_two_vert_two_edge [Fintype V] [Fintype H] [DecidableEq H]
    (hV : Fintype.card V = 2) (hE : Fintype.card {e : G.Edge // G.IsInternalEdge e} = 2)
    (h : G.IsOnePI) {k : H} (hk : G.IsInternalHalfEdge k) : G.src k ≠ G.src (G.inv k) := by
  classical
  intro hloop
  let e₀ : G.Edge := G.toEdge k
  have he₀ : G.IsInternalEdge e₀ := (G.isInternalEdge_toEdge_iff k).mpr hk
  have he₀_loop : G.toInternalGraph.IsLoopAt e₀ (G.src k) := ⟨k, rfl, hk, rfl, hloop.symm⟩
  obtain ⟨w, hw⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card V) (G.src k)
  obtain ⟨e₁, he₁⟩ := (h.1.reachable (Set.mem_univ (G.src k)) (Set.mem_univ w)).edgeCut_nonempty
    (S := {G.src k}) rfl hw
  obtain ⟨x, y, hlink, _, hy⟩ := Graph.mem_edgeCut_iff.mp he₁
  have hne01 : (⟨e₀, he₀⟩ : {e : G.Edge // G.IsInternalEdge e}) ≠ ⟨e₁, hlink.edge_mem⟩ := by
    intro heq
    have hval : e₀ = e₁ := congrArg Subtype.val heq
    exact he₀_loop.notMem_edgeCut (hval ▸ he₁)
  have huniv :
      ({⟨e₀, he₀⟩, ⟨e₁, hlink.edge_mem⟩} : Finset {e : G.Edge // G.IsInternalEdge e}) =
        Finset.univ := Finset.eq_univ_of_card _ (by rw [Finset.card_pair hne01, hE])
  have hcut : G.toInternalGraph.edgeCut {G.src k} = {e₁} := by
    ext f
    refine ⟨fun hf ↦ ?_, fun hf ↦ (Set.mem_singleton_iff.mp hf) ▸ he₁⟩
    obtain ⟨_, _, hfl, _, _⟩ := Graph.mem_edgeCut_iff.mp hf
    have hmem : (⟨f, hfl.edge_mem⟩ : {e : G.Edge // G.IsInternalEdge e}) ∈
        ({⟨e₀, he₀⟩, ⟨e₁, hlink.edge_mem⟩} : Finset {e : G.Edge // G.IsInternalEdge e}) :=
      huniv ▸ Finset.mem_univ _
    simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff] at hmem
    rcases hmem with rfl | rfl
    · exact absurd hf he₀_loop.notMem_edgeCut
    · exact Set.mem_singleton f
  have hnr : ¬ (G.toInternalGraph.deleteEdges {e₁}).Reachable x y := by
    rw [← hcut]; exact G.toInternalGraph.not_reachable_deleteEdges_edgeCut (by assumption) hy
  exact h.2.2 e₁ (hlink.isBridge_iff_not_reachable_deleteEdges.mpr hnr)

/-- On two vertices with two internal edges, `G.toInternalGraph` is loopless. -/
theorem IsOnePI.loopless_of_two_vert_two_edge [Fintype V] [Fintype H] [DecidableEq H]
    (hV : Fintype.card V = 2) (hE : Fintype.card {e : G.Edge // G.IsInternalEdge e} = 2)
    (h : G.IsOnePI) : G.toInternalGraph.Loopless where
  not_isLoopAt e v hv := by
    obtain ⟨k, _, hk, hsrc, hinv⟩ := hv
    exact h.src_ne_src_inv_of_two_vert_two_edge hV hE hk (hsrc.trans hinv.symm)

end BettiAndOnePI

/-! ### Isomorphisms of half-edge tail graphs -/

section Iso
variable {V₁ H₁ V₂ H₂ V₃ H₃ : Type*}

/-- An isomorphism between two half-edge tail graphs intertwining `src` and `inv`. -/
@[ext] structure Iso (G₁ : TailGraph V₁ H₁) (G₂ : TailGraph V₂ H₂) where
  /-- The bijection on vertices. -/
  equivV : V₁ ≃ V₂
  /-- The bijection on half-edges. -/
  equivH : H₁ ≃ H₂
  /-- Preservation of vertex incidence. -/
  map_src : ∀ h, G₂.src (equivH h) = equivV (G₁.src h)
  /-- Preservation of the pairing involution. -/
  map_inv : ∀ h, equivH (G₁.inv h) = G₂.inv (equivH h)

namespace Iso
/-- The identity isomorphism on a tail graph. -/
@[refl] def refl (G : TailGraph V₁ H₁) : G.Iso G where
  equivV := Equiv.refl V₁; equivH := Equiv.refl H₁; map_src _ := rfl; map_inv _ := rfl

/-- The inverse of a tail-graph isomorphism. -/
@[symm] def symm {G₁ : TailGraph V₁ H₁} {G₂ : TailGraph V₂ H₂} (φ : G₁.Iso G₂) : G₂.Iso G₁ where
  equivV := φ.equivV.symm; equivH := φ.equivH.symm
  map_src h := φ.equivV.injective
    (by rw [Equiv.apply_symm_apply, ← φ.map_src, Equiv.apply_symm_apply])
  map_inv h := φ.equivH.injective
    (by rw [Equiv.apply_symm_apply, φ.map_inv, Equiv.apply_symm_apply])

/-- Composition of tail-graph isomorphisms. -/
@[trans] def trans {G₁ : TailGraph V₁ H₁} {G₂ : TailGraph V₂ H₂} {G₃ : TailGraph V₃ H₃}
    (φ : G₁.Iso G₂) (ψ : G₂.Iso G₃) : G₁.Iso G₃ where
  equivV := φ.equivV.trans ψ.equivV; equivH := φ.equivH.trans ψ.equivH
  map_src h := by simp only [Equiv.trans_apply, ψ.map_src, φ.map_src]
  map_inv h := by simp only [Equiv.trans_apply, φ.map_inv, ψ.map_inv]

variable {G₁ : TailGraph V₁ H₁} {G₂ : TailGraph V₂ H₂}

/-- The induced bijection on edges of a tail-graph isomorphism. -/
def edgeEquiv (φ : G₁.Iso G₂) : G₁.Edge ≃ G₂.Edge where
  toFun := G₁.liftEdge (fun h ↦ G₂.toEdge (φ.equivH h)) fun h ↦ by rw [φ.map_inv, G₂.toEdge_inv]
  invFun := G₂.liftEdge (fun h ↦ G₁.toEdge (φ.equivH.symm h)) fun h ↦ by
    rw [show φ.equivH.symm (G₂.inv h) = G₁.inv (φ.equivH.symm h) from φ.symm.map_inv h,
      G₁.toEdge_inv]
  left_inv e := by
    obtain ⟨h, rfl⟩ := G₁.toEdge_surjective e; simp only [liftEdge_toEdge, Equiv.symm_apply_apply]
  right_inv e := by
    obtain ⟨h, rfl⟩ := G₂.toEdge_surjective e; simp only [liftEdge_toEdge, Equiv.apply_symm_apply]

/-- Evaluation of `edgeEquiv` on `G₁.toEdge h`. -/
@[simp, grind =] theorem edgeEquiv_toEdge (φ : G₁.Iso G₂) (h : H₁) :
    φ.edgeEquiv (G₁.toEdge h) = G₂.toEdge (φ.equivH h) := by simp [edgeEquiv]

/-- Evaluation of `edgeEquiv.symm` on `G₂.toEdge h`. -/
@[simp, grind =] theorem edgeEquiv_symm_toEdge (φ : G₁.Iso G₂) (h : H₂) :
    φ.edgeEquiv.symm (G₂.toEdge h) = G₁.toEdge (φ.equivH.symm h) := by simp [edgeEquiv]

/-- Tail-graph isomorphisms preserve and reflect boundary tails. -/
@[grind =] theorem map_isTail_iff (φ : G₁.Iso G₂) (h : H₁) :
    G₂.IsTail (φ.equivH h) ↔ G₁.IsTail h := by
  simp only [isTail_iff, ← φ.map_inv, Equiv.apply_eq_iff_eq]

/-- Tail-graph isomorphisms preserve and reflect internal half-edges. -/
@[grind =] theorem map_isInternalHalfEdge_iff (φ : G₁.Iso G₂) (h : H₁) :
    G₂.IsInternalHalfEdge (φ.equivH h) ↔ G₁.IsInternalHalfEdge h := by
  simp only [← not_isTail_iff, φ.map_isTail_iff]

/-- Tail-graph isomorphisms preserve and reflect internal edges. -/
@[simp] theorem map_isInternalEdge_iff (φ : G₁.Iso G₂) (e : G₁.Edge) :
    G₂.IsInternalEdge (φ.edgeEquiv e) ↔ G₁.IsInternalEdge e := by
  obtain ⟨h, rfl⟩ := G₁.toEdge_surjective e
  simp only [edgeEquiv_toEdge, isInternalEdge_toEdge_iff]; exact φ.map_isInternalHalfEdge_iff h

/-- The induced equivalence on internal edges of a tail-graph isomorphism. -/
def internalEdgeEquiv (φ : G₁.Iso G₂) :
    {e : G₁.Edge // G₁.IsInternalEdge e} ≃ {e : G₂.Edge // G₂.IsInternalEdge e} where
  toFun e := ⟨φ.edgeEquiv e.1, (φ.map_isInternalEdge_iff e.1).mpr e.2⟩
  invFun e := ⟨φ.edgeEquiv.symm e.1, (φ.map_isInternalEdge_iff (φ.edgeEquiv.symm e.1)).mp
    (by rw [Equiv.apply_symm_apply]; exact e.2)⟩
  left_inv e := Subtype.ext (φ.edgeEquiv.symm_apply_apply e.1)
  right_inv e := Subtype.ext (φ.edgeEquiv.apply_symm_apply e.1)

/-- Coercion of `φ.internalEdgeEquiv e` equals `φ.edgeEquiv e.1`. -/
@[simp, grind =] theorem internalEdgeEquiv_apply_coe (φ : G₁.Iso G₂)
    (e : {e : G₁.Edge // G₁.IsInternalEdge e}) :
    (φ.internalEdgeEquiv e).1 = φ.edgeEquiv e.1 := by rfl

/-- Coercion of `φ.internalEdgeEquiv.symm e` equals `φ.edgeEquiv.symm e.1`. -/
@[simp, grind =] theorem internalEdgeEquiv_symm_apply_coe (φ : G₁.Iso G₂)
    (e : {e : G₂.Edge // G₂.IsInternalEdge e}) :
    (φ.internalEdgeEquiv.symm e).1 = φ.edgeEquiv.symm e.1 := by rfl

/-- The induced multigraph isomorphism between internal multigraphs. -/
def toInternalGraphIso (φ : G₁.Iso G₂) : G₁.toInternalGraph.Iso G₂.toInternalGraph where
  vertexEquiv :=
    { toFun := fun v ↦ ⟨φ.equivV v.1, Set.mem_univ _⟩
      invFun := fun v ↦ ⟨φ.equivV.symm v.1, Set.mem_univ _⟩
      left_inv := fun v ↦ Subtype.ext (φ.equivV.symm_apply_apply v.1)
      right_inv := fun v ↦ Subtype.ext (φ.equivV.apply_symm_apply v.1) }
  edgeEquiv := φ.internalEdgeEquiv
  map_isLink_iff e x y := by
    constructor
    · rintro ⟨h₂, he₂, hi₂, hx, hy⟩
      refine ⟨φ.equivH.symm h₂, φ.edgeEquiv.injective ?_,
        (φ.map_isInternalHalfEdge_iff _).mp (by rw [Equiv.apply_symm_apply]; exact hi₂), ?_, ?_⟩
      · rw [edgeEquiv_toEdge, Equiv.apply_symm_apply]; exact he₂
      · exact φ.equivV.injective (by rw [← φ.map_src, Equiv.apply_symm_apply]; exact hx)
      · exact φ.equivV.injective
          (by rw [← φ.map_src, φ.map_inv, Equiv.apply_symm_apply]; exact hy)
    · rintro ⟨h₁, he₁, hi₁, hx, hy⟩
      refine ⟨φ.equivH h₁, ?_, (φ.map_isInternalHalfEdge_iff h₁).mpr hi₁, ?_, ?_⟩
      · change G₂.toEdge (φ.equivH h₁) = φ.edgeEquiv e.1; rw [← he₁, edgeEquiv_toEdge]
      · simp only [Equiv.coe_fn_mk, φ.map_src, hx]
      · simp only [Equiv.coe_fn_mk, ← φ.map_inv, φ.map_src, hy]

/-- Coercion of `φ.toInternalGraphIso.vertexEquiv v` equals `φ.equivV v.1`. -/
@[simp, grind =] theorem toInternalGraphIso_vertexEquiv_apply (φ : G₁.Iso G₂)
    (v : V(G₁.toInternalGraph)) :
    (φ.toInternalGraphIso.vertexEquiv v).1 = φ.equivV v.1 := by rfl

/-- Coercion of `φ.toInternalGraphIso.vertexEquiv.symm v` equals `φ.equivV.symm v.1`. -/
@[simp, grind =] theorem toInternalGraphIso_vertexEquiv_symm_apply (φ : G₁.Iso G₂)
    (v : V(G₂.toInternalGraph)) :
    (φ.toInternalGraphIso.vertexEquiv.symm v).1 = φ.equivV.symm v.1 := by rfl

/-- Coercion of `φ.toInternalGraphIso.edgeEquiv e` equals `φ.edgeEquiv e.1`. -/
@[simp, grind =] theorem toInternalGraphIso_edgeEquiv_apply (φ : G₁.Iso G₂)
    (e : E(G₁.toInternalGraph)) :
    (φ.toInternalGraphIso.edgeEquiv e).1 = φ.edgeEquiv e.1 := by rfl

/-- Coercion of `φ.toInternalGraphIso.edgeEquiv.symm e` equals `φ.edgeEquiv.symm e.1`. -/
@[simp, grind =] theorem toInternalGraphIso_edgeEquiv_symm_apply (φ : G₁.Iso G₂)
    (e : E(G₂.toInternalGraph)) :
    (φ.toInternalGraphIso.edgeEquiv.symm e).1 = φ.edgeEquiv.symm e.1 := by rfl

/-- Tail-graph isomorphisms preserve and reflect connectedness. -/
theorem isConnected_iff (φ : G₁.Iso G₂) : G₁.IsConnected ↔ G₂.IsConnected := by
  rw [← G₁.toInternalGraph_connected_iff, ← G₂.toInternalGraph_connected_iff]
  exact φ.toInternalGraphIso.connected_iff.symm

/-- Tail-graph isomorphisms preserve and reflect `IsOnePI`. -/
theorem isOnePI_iff (φ : G₁.Iso G₂) : G₁.IsOnePI ↔ G₂.IsOnePI := by
  rw [G₁.isOnePI_iff, G₂.isOnePI_iff]
  refine and_congr φ.toInternalGraphIso.connected_iff.symm
    (and_congr (not_congr φ.toInternalGraphIso.isForest_iff.symm)
      ⟨fun h e₂ hb₂ ↦ h _ ((φ.toInternalGraphIso.isBridge_edgeEquiv_iff
          (φ.toInternalGraphIso.edgeEquiv.symm ⟨e₂, hb₂.mem_edgeSet⟩)).mp
        (by rw [Equiv.apply_symm_apply]; exact hb₂)),
       fun h e₁ hb₁ ↦ h _ ((φ.toInternalGraphIso.isBridge_edgeEquiv_iff
          ⟨e₁, hb₁.mem_edgeSet⟩).mpr hb₁)⟩)

/-- Tail-graph isomorphisms preserve the first Betti number. -/
theorem firstBetti_eq [Fintype V₁] [Fintype H₁] [DecidableEq H₁]
    [Fintype V₂] [Fintype H₂] [DecidableEq H₂] (φ : G₁.Iso G₂) :
    G₁.firstBetti = G₂.firstBetti := by
  rw [G₁.firstBetti_def, G₂.firstBetti_def, Fintype.card_congr φ.internalEdgeEquiv,
    Fintype.card_congr φ.equivV]

/-- Tail-graph isomorphisms preserve and reflect the one-loop property. -/
theorem isOneLoop_iff [Fintype V₁] [Fintype H₁] [DecidableEq H₁]
    [Fintype V₂] [Fintype H₂] [DecidableEq H₂] (φ : G₁.Iso G₂) :
    G₁.IsOneLoop ↔ G₂.IsOneLoop := by
  rw [G₁.isOneLoop_iff, G₂.isOneLoop_iff, φ.isConnected_iff, φ.firstBetti_eq]

end Iso
end Iso
end TailGraph

/-! ### Boundary faces, Euler characteristic, cyclic words, and vacuum bridge -/

namespace RibbonTailGraph

section FacesAndEuler
variable {V H : Type*} (R : RibbonTailGraph V H)

/-- The face permutation `R.rot * R.inv` tracing boundary faces of `R`. -/
@[expose] def facePerm : Equiv.Perm H := R.rot * R.inv

/-- Definitional characterization of `RibbonTailGraph.facePerm`. -/
theorem facePerm_def : R.facePerm = R.rot * R.inv := rfl

/-- Applying `R.facePerm` to `h` yields `R.rot (R.inv h)`. -/
@[simp, grind =] theorem facePerm_apply (h : H) : R.facePerm h = R.rot (R.inv h) := rfl

/-- The type of boundary faces (orbits of `R.facePerm`) of `R`. -/
@[expose] def Face : Type _ := Quotient (Equiv.Perm.SameCycle.setoid R.facePerm)

/-- Computable finiteness of `R.Face`. -/
instance instFintypeFace [Fintype H] [DecidableEq H] : Fintype R.Face :=
  @Quotient.fintype _ _ _ (inferInstanceAs (DecidableRel (Equiv.Perm.SameCycle R.facePerm)))

/-- Computable decidable equality on `R.Face`. -/
instance instDecidableEqFace [Fintype H] [DecidableEq H] : DecidableEq R.Face :=
  @Quotient.decidableEq _ _ (inferInstanceAs (DecidableRel (Equiv.Perm.SameCycle R.facePerm)))

/-- The boundary face containing a half-edge `h`. -/
@[expose] def faceOf (h : H) : R.Face := Quotient.mk (Equiv.Perm.SameCycle.setoid R.facePerm) h

/-- Definitional characterization of `RibbonTailGraph.faceOf`. -/
theorem faceOf_def (h : H) :
    R.faceOf h = Quotient.mk (Equiv.Perm.SameCycle.setoid R.facePerm) h := rfl

/-- Every face of `R` is represented by at least one half-edge. -/
theorem faceOf_surjective : Function.Surjective R.faceOf := Quotient.mk_surjective

/-- Stepping along `R.rot (R.inv h)` preserves the face of a half-edge. -/
@[simp] theorem faceOf_rot_inv (h : H) : R.faceOf (R.rot (R.inv h)) = R.faceOf h :=
  Quotient.sound (Equiv.Perm.sameCycle_apply_left.mpr (Equiv.Perm.SameCycle.refl R.facePerm h))

/-- Stepping along `R.facePerm` preserves the face of a half-edge. -/
@[grind =] theorem faceOf_facePerm (h : H) : R.faceOf (R.facePerm h) = R.faceOf h :=
  R.faceOf_rot_inv h

/-- Two half-edges lie on the same face iff they lie in the same cycle of `R.facePerm`. -/
theorem faceOf_eq_iff {h₁ h₂ : H} : R.faceOf h₁ = R.faceOf h₂ ↔ R.facePerm.SameCycle h₁ h₂ :=
  Quotient.eq

/-- The degree (number of half-edges) of a boundary face `f : R.Face`. -/
def faceDegree [Fintype H] [DecidableEq H] (f : R.Face) : ℕ :=
  Fintype.card {h : H // R.faceOf h = f}

/-- Definitional characterization of `RibbonTailGraph.faceDegree`. -/
theorem faceDegree_def [Fintype H] [DecidableEq H] (f : R.Face) :
    R.faceDegree f = Fintype.card {h : H // R.faceOf h = f} := by rfl

/-- Every boundary face has strictly positive degree. -/
theorem faceDegree_pos [Fintype H] [DecidableEq H] (f : R.Face) : 0 < R.faceDegree f := by
  obtain ⟨h, rfl⟩ := R.faceOf_surjective f; exact Fintype.card_pos_iff.mpr ⟨⟨h, rfl⟩⟩

/-- Every boundary face has degree at least `1`. -/
theorem one_le_faceDegree [Fintype H] [DecidableEq H] (f : R.Face) : 1 ≤ R.faceDegree f :=
  Nat.one_le_of_lt (R.faceDegree_pos f)

/-- Nonzero instance for `R.faceDegree f`. -/
instance instNeZeroFaceDegree [Fintype H] [DecidableEq H] (f : R.Face) :
    NeZero (R.faceDegree f) := ⟨(R.faceDegree_pos f).ne'⟩

/-- The degree of `R.faceOf h` equals the minimal period of `h` under `R.facePerm`. -/
theorem faceDegree_faceOf_eq_minimalPeriod [Fintype H] [DecidableEq H] (h : H) :
    R.faceDegree (R.faceOf h) = Function.minimalPeriod R.facePerm h := by
  rw [faceDegree_def, ← Nat.card_eq_fintype_card,
    Nat.card_congr
      (Equiv.subtypeEquivRight fun x ↦ R.faceOf_eq_iff.trans Equiv.Perm.sameCycle_comm),
    ← Set.ncard_ofPred, R.facePerm.ncard_setOf_sameCycle h]

/-- Iterating `R.facePerm` `R.faceDegree (R.faceOf h)` times returns `h`. -/
@[simp] theorem facePerm_pow_faceDegree [Fintype H] [DecidableEq H] (h : H) :
    (R.facePerm ^ R.faceDegree (R.faceOf h)) h = h := by
  rw [Equiv.Perm.coe_pow, R.faceDegree_faceOf_eq_minimalPeriod]
  exact Function.iterate_minimalPeriod

/-- Cyclic enumeration of half-edges around the face of `h₀`, sending `i` to
`(R.facePerm ^ i.1) h₀`. -/
noncomputable def faceCycleEquiv [Fintype H] [DecidableEq H] (h₀ : H) :
    Fin (R.faceDegree (R.faceOf h₀)) ≃ {h : H // R.faceOf h = R.faceOf h₀} :=
  have hdeg : R.faceDegree (R.faceOf h₀) = Function.minimalPeriod R.facePerm h₀ :=
    R.faceDegree_faceOf_eq_minimalPeriod h₀
  Equiv.ofBijective
    (fun i ↦ ⟨(R.facePerm ^ i.1) h₀,
      R.faceOf_eq_iff.mpr ((Equiv.Perm.SameCycle.refl _ h₀).trans ⟨(i.1 : ℤ), by simp⟩).symm⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun i j hij ↦ by
        have hval : (R.facePerm^[i.1]) h₀ = (R.facePerm^[j.1]) h₀ := by
          simpa [Equiv.Perm.coe_pow] using congrArg Subtype.val hij
        exact Fin.ext (Function.iterate_injOn_Iio_minimalPeriod (hdeg ▸ i.2) (hdeg ▸ j.2) hval),
       by rw [Fintype.card_fin, faceDegree_def]⟩)

/-- Evaluation of `R.faceCycleEquiv h₀` at `i`. -/
@[simp, grind =] theorem faceCycleEquiv_apply_val [Fintype H] [DecidableEq H] (h₀ : H)
    (i : Fin (R.faceDegree (R.faceOf h₀))) :
    (R.faceCycleEquiv h₀ i).1 = (R.facePerm ^ i.1) h₀ := by rfl

/-- Advancing the cyclic index by `1` in `R.faceCycleEquiv h₀` applies `R.facePerm`. -/
theorem faceCycleEquiv_add_one [Fintype H] [DecidableEq H] (h₀ : H)
    (i : Fin (R.faceDegree (R.faceOf h₀))) :
    (R.faceCycleEquiv h₀ (i + 1)).1 = R.facePerm (R.faceCycleEquiv h₀ i).1 := by
  simp only [faceCycleEquiv_apply_val, Equiv.Perm.coe_pow]
  have h1 : (i + 1).1 = (i.1 + 1) % Function.minimalPeriod R.facePerm h₀ := by
    rw [← R.faceDegree_faceOf_eq_minimalPeriod, Fin.val_add, Fin.val_one']; simp
  rw [h1, Function.iterate_mod_minimalPeriod_eq, Function.iterate_succ_apply']

/-- The sum of all face degrees equals `Fintype.card H`. -/
theorem sum_faceDegree [Fintype H] [DecidableEq H] :
    ∑ f : R.Face, R.faceDegree f = Fintype.card H := by
  simp only [faceDegree_def]; rw [← Fintype.card_sigma]
  exact Fintype.card_congr (Equiv.sigmaFiberEquiv R.faceOf)

/-- A face `f : R.Face` is *broken* if it contains at least one boundary tail. -/
@[expose] def IsBrokenFace (f : R.Face) : Prop := ∃ h, R.IsTail h ∧ R.faceOf h = f

/-- Characterization of `RibbonTailGraph.IsBrokenFace`. -/
theorem isBrokenFace_iff (f : R.Face) : R.IsBrokenFace f ↔ ∃ h, R.IsTail h ∧ R.faceOf h = f :=
  Iff.rfl

/-- Any boundary tail makes its incident face broken. -/
theorem isBrokenFace_faceOf_of_isTail {h : H} (ht : R.IsTail h) :
    R.IsBrokenFace (R.faceOf h) := ⟨h, ht, rfl⟩

/-- Decidability of `R.IsBrokenFace`. -/
instance instDecidablePredIsBrokenFace [Fintype H] [DecidableEq H] :
    DecidablePred R.IsBrokenFace := fun _ ↦ Fintype.decidableExistsFintype

/-- A face `f : R.Face` is *unbroken* if it contains no boundary tail. -/
@[expose] def IsUnbrokenFace (f : R.Face) : Prop := ¬ R.IsBrokenFace f

/-- Characterization of `RibbonTailGraph.IsUnbrokenFace`. -/
theorem isUnbrokenFace_iff (f : R.Face) : R.IsUnbrokenFace f ↔ ¬ R.IsBrokenFace f := Iff.rfl

/-- Decidability of `R.IsUnbrokenFace`. -/
instance instDecidablePredIsUnbrokenFace [Fintype H] [DecidableEq H] :
    DecidablePred R.IsUnbrokenFace := fun f ↦ inferInstanceAs (Decidable (¬ R.IsBrokenFace f))

/-- A face is unbroken if none of its incident half-edges is a boundary tail. -/
theorem isUnbrokenFace_of_forall_not_isTail {f : R.Face}
    (hf : ∀ h, R.faceOf h = f → ¬ R.IsTail h) : R.IsUnbrokenFace f :=
  fun ⟨h, ht, heq⟩ ↦ hf h heq ht

/-- Characterization of `R.IsUnbrokenFace` via universal quantification over half-edges. -/
theorem isUnbrokenFace_iff_forall_not_isTail (f : R.Face) :
    R.IsUnbrokenFace f ↔ ∀ h, R.faceOf h = f → ¬ R.IsTail h :=
  ⟨fun hn h heq ht ↦ hn ⟨h, ht, heq⟩, R.isUnbrokenFace_of_forall_not_isTail⟩

/-- The ribbon Euler characteristic `|V| - |E_int| + |Face|` of a finite ribbon tail graph. -/
def eulerChar [Fintype V] [Fintype H] [DecidableEq H] : ℤ :=
  (Fintype.card V : ℤ) - Fintype.card {e : R.Edge // R.IsInternalEdge e} + Fintype.card R.Face

/-- Definitional characterization of `RibbonTailGraph.eulerChar`. -/
theorem eulerChar_def [Fintype V] [Fintype H] [DecidableEq H] :
    R.eulerChar =
      (Fintype.card V : ℤ) - Fintype.card {e : R.Edge // R.IsInternalEdge e} +
        Fintype.card R.Face := by rfl

/-- Relation `eulerChar + firstBetti = |Face| + 1`. -/
theorem eulerChar_add_firstBetti [Fintype V] [Fintype H] [DecidableEq H] :
    R.eulerChar + R.toTailGraph.firstBetti = (Fintype.card R.Face : ℤ) + 1 := by
  rw [R.eulerChar_def, R.toTailGraph.firstBetti_def]; omega

end FacesAndEuler

/-! ### Broken-face cyclic words and external-leg multiset -/

section BoundaryWords
variable {V H : Type*} (R : RibbonTailGraph V H)

/-- The cyclic list of half-edges along the face of `h`. -/
def orbitList [Fintype H] [DecidableEq H] (h : H) : List H :=
  List.ofFn fun i : Fin (R.faceDegree (R.faceOf h)) ↦ (R.facePerm ^ i.1) h

/-- Definitional characterization of `RibbonTailGraph.orbitList`. -/
theorem orbitList_def [Fintype H] [DecidableEq H] (h : H) :
    R.orbitList h =
      List.ofFn fun i : Fin (R.faceDegree (R.faceOf h)) ↦ (R.facePerm ^ i.1) h := by rfl

/-- The length of `R.orbitList h` equals `R.faceDegree (R.faceOf h)`. -/
@[simp, grind =] theorem length_orbitList [Fintype H] [DecidableEq H] (h : H) :
    (R.orbitList h).length = R.faceDegree (R.faceOf h) := by rw [orbitList_def, List.length_ofFn]

/-- Membership in `R.orbitList h` characterizes half-edges lying on `R.faceOf h`. -/
theorem mem_orbitList_iff [Fintype H] [DecidableEq H] (h x : H) :
    x ∈ R.orbitList h ↔ R.faceOf x = R.faceOf h := by
  rw [orbitList_def, List.mem_ofFn]
  refine ⟨fun ⟨i, hi⟩ ↦ hi ▸ (R.faceCycleEquiv h i).2, fun hx ↦ ?_⟩
  exact ⟨(R.faceCycleEquiv h).symm ⟨x, hx⟩,
    congrArg Subtype.val ((R.faceCycleEquiv h).apply_symm_apply ⟨x, hx⟩)⟩

/-- `R.orbitList h` contains no duplicate half-edges. -/
theorem orbitList_nodup [Fintype H] [DecidableEq H] (h : H) : (R.orbitList h).Nodup := by
  rw [orbitList_def, List.nodup_ofFn]
  exact fun _ _ hij ↦ (R.faceCycleEquiv h).injective (Subtype.ext hij)

/-- Half-edges in the same `R.facePerm`-cycle produce cyclically rotated orbit lists. -/
theorem orbitList_isRotated_of_sameCycle [Fintype H] [DecidableEq H] {h₁ h₂ : H}
    (hsame : R.facePerm.SameCycle h₁ h₂) : R.orbitList h₁ ~r R.orbitList h₂ := by
  have hface : R.faceOf h₁ = R.faceOf h₂ := R.faceOf_eq_iff.mpr hsame
  let k : Fin (R.faceDegree (R.faceOf h₁)) := (R.faceCycleEquiv h₁).symm ⟨h₂, hface.symm⟩
  have hk0 : (R.facePerm ^ k.1) h₁ = h₂ :=
    congrArg Subtype.val ((R.faceCycleEquiv h₁).apply_symm_apply ⟨h₂, hface.symm⟩)
  have hk : (R.facePerm^[k.1]) h₁ = h₂ := by rw [← Equiv.Perm.coe_pow]; exact hk0
  have hpow_mod : ∀ n : ℕ,
      (R.facePerm^[n % R.faceDegree (R.faceOf h₁)]) h₁ = (R.facePerm^[n]) h₁ := fun n ↦ by
    rw [R.faceDegree_faceOf_eq_minimalPeriod h₁, Function.iterate_mod_minimalPeriod_eq]
  refine ⟨k.1, List.ext_getElem
    (by rw [List.length_rotate, R.length_orbitList, R.length_orbitList, hface]) ?_⟩
  intro i hi₁ _
  rw [List.getElem_rotate]
  simp only [orbitList_def, List.length_ofFn, List.getElem_ofFn, Equiv.Perm.coe_pow]
  rw [hpow_mod (i + k.1), Function.iterate_add_apply, hk]

/-- The cyclic word of `color`-values read along the boundary tails lying on a face `f`. -/
def brokenFaceCycle [Fintype H] [DecidableEq H] {α : Type*} (color : H → α) (f : R.Face) :
    Cycle α :=
  Quotient.lift
    (fun h ↦ (((R.orbitList h).filter (fun x ↦ decide (R.inv x = x))).map color : Cycle α))
    (fun h₁ h₂ hsame ↦ by
      have hfilt : ∀ (p : H → Bool) (l₁ l₂ : List H), l₁ ~r l₂ → l₁.filter p ~r l₂.filter p := by
        intro p l₁ l₂ ⟨n, hrot⟩; subst hrot
        induction n generalizing l₁ with
        | zero => rw [List.rotate_zero]
        | succ n ih =>
          rw [Nat.add_comm n 1, ← List.rotate_rotate]
          refine List.IsRotated.trans ?_ (ih (l₁.rotate 1))
          cases l₁ with
          | nil => simp [List.IsRotated.refl]
          | cons a tl =>
            rw [List.rotate_cons_succ, List.rotate_zero, List.filter_cons, List.filter_append]
            by_cases hp : p a
            · simp [hp, List.IsRotated.cons_append_singleton]
            · simp [hp, List.IsRotated.refl]
      exact Cycle.coe_eq_coe.mpr
        ((hfilt _ _ _ (R.orbitList_isRotated_of_sameCycle hsame)).map color))
    f

/-- Evaluation of `brokenFaceCycle` on `R.faceOf h`. -/
@[simp] theorem brokenFaceCycle_faceOf [Fintype H] [DecidableEq H] {α : Type*} (color : H → α)
    (h : H) :
    R.brokenFaceCycle color (R.faceOf h) =
      (((R.orbitList h).filter (fun x ↦ decide (R.inv x = x))).map color : Cycle α) := by rfl

/-- An unbroken face carries the empty cyclic boundary word `Cycle.nil`. -/
theorem brokenFaceCycle_of_isUnbroken [Fintype H] [DecidableEq H] {α : Type*}
    {f : R.Face} (hf : R.IsUnbrokenFace f) (color : H → α) :
    R.brokenFaceCycle color f = Cycle.nil := by
  obtain ⟨h, rfl⟩ := R.faceOf_surjective f
  rw [brokenFaceCycle_faceOf, Cycle.coe_eq_nil, List.map_eq_nil_iff, List.filter_eq_nil_iff]
  exact fun x hx hdec ↦ hf ⟨x, of_decide_eq_true hdec, (R.mem_orbitList_iff h x).mp hx⟩

/-- A face has empty cyclic boundary word iff it is unbroken. -/
theorem brokenFaceCycle_eq_nil_iff [Fintype H] [DecidableEq H] {α : Type*}
    (color : H → α) (f : R.Face) :
    R.brokenFaceCycle color f = Cycle.nil ↔ R.IsUnbrokenFace f := by
  refine ⟨fun hnil hbrk ↦ ?_, fun hu ↦ R.brokenFaceCycle_of_isUnbroken hu color⟩
  obtain ⟨h, ht, rfl⟩ := hbrk
  rw [brokenFaceCycle_faceOf, Cycle.coe_eq_nil, List.map_eq_nil_iff,
    List.filter_eq_nil_iff] at hnil
  exact hnil h ((R.mem_orbitList_iff h h).mpr rfl) (decide_eq_true ht)

/-- The multiset of cyclic boundary words over all broken faces of `R`. -/
def externalLegMultiset [Fintype H] [DecidableEq H] {α : Type*} (color : H → α) :
    Multiset (Cycle α) :=
  (Finset.univ.filter (fun f : R.Face ↦ R.IsBrokenFace f)).val.map (R.brokenFaceCycle color)

/-- Definitional characterization of `RibbonTailGraph.externalLegMultiset`. -/
theorem externalLegMultiset_def [Fintype H] [DecidableEq H] {α : Type*} (color : H → α) :
    R.externalLegMultiset color =
      (Finset.univ.filter (fun f : R.Face ↦ R.IsBrokenFace f)).val.map
        (R.brokenFaceCycle color) := by rfl

/-- The cardinality of `R.externalLegMultiset color` equals the number of broken faces. -/
theorem card_externalLegMultiset [Fintype H] [DecidableEq H] {α : Type*} (color : H → α) :
    (R.externalLegMultiset color).card =
      (Finset.univ.filter (fun f : R.Face ↦ R.IsBrokenFace f)).card := by
  rw [externalLegMultiset_def, Multiset.card_map, Finset.card_def]

/-- Membership characterization for `R.externalLegMultiset color`. -/
theorem mem_externalLegMultiset_iff [Fintype H] [DecidableEq H] {α : Type*}
    (color : H → α) (c : Cycle α) :
    c ∈ R.externalLegMultiset color ↔
      ∃ f : R.Face, R.IsBrokenFace f ∧ R.brokenFaceCycle color f = c := by
  simp only [externalLegMultiset_def, Multiset.mem_map, Finset.mem_val, Finset.mem_filter,
    Finset.mem_univ, true_and]

/-- A ribbon tail graph without tails has empty external-leg multiset. -/
theorem externalLegMultiset_eq_zero_of_forall_not_isTail [Fintype H] [DecidableEq H]
    {α : Type*} (color : H → α) (hvac : ∀ h, ¬ R.IsTail h) :
    R.externalLegMultiset color = 0 := by
  have hempty : Finset.univ.filter (fun f : R.Face ↦ R.IsBrokenFace f) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun _ _ ⟨h, ht, _⟩ ↦ hvac h ht
  rw [externalLegMultiset_def, hempty, Finset.empty_val, Multiset.map_zero]

end BoundaryWords

/-! ### Ribbon tail-graph isomorphisms and invariant preservation -/

section RibbonIso
variable {V₁ H₁ V₂ H₂ V₃ H₃ : Type*}

/-- An isomorphism between ribbon tail graphs extending `TailGraph.Iso` and intertwining `rot`. -/
@[ext] structure Iso (R₁ : RibbonTailGraph V₁ H₁) (R₂ : RibbonTailGraph V₂ H₂)
    extends R₁.toTailGraph.Iso R₂.toTailGraph where
  /-- Preservation of the cyclic rotation `rot`. -/
  map_rot : ∀ h, equivH (R₁.rot h) = R₂.rot (equivH h)

namespace Iso
/-- The identity isomorphism on a ribbon tail graph. -/
@[refl] def refl (R : RibbonTailGraph V₁ H₁) : R.Iso R where
  toIso := TailGraph.Iso.refl R.toTailGraph; map_rot _ := rfl

/-- The inverse of a ribbon-tail-graph isomorphism. -/
@[symm] def symm {R₁ : RibbonTailGraph V₁ H₁} {R₂ : RibbonTailGraph V₂ H₂} (φ : R₁.Iso R₂) :
    R₂.Iso R₁ where
  toIso := φ.toIso.symm
  map_rot h := φ.equivH.injective (by
    change φ.equivH (φ.equivH.symm (R₂.rot h)) = φ.equivH (R₁.rot (φ.equivH.symm h))
    rw [Equiv.apply_symm_apply, φ.map_rot, Equiv.apply_symm_apply])

/-- Composition of ribbon-tail-graph isomorphisms. -/
@[trans] def trans {R₁ : RibbonTailGraph V₁ H₁} {R₂ : RibbonTailGraph V₂ H₂}
    {R₃ : RibbonTailGraph V₃ H₃} (φ : R₁.Iso R₂) (ψ : R₂.Iso R₃) : R₁.Iso R₃ where
  toIso := φ.toIso.trans ψ.toIso
  map_rot h := by simp only [TailGraph.Iso.trans, Equiv.trans_apply, φ.map_rot, ψ.map_rot]

variable {R₁ : RibbonTailGraph V₁ H₁} {R₂ : RibbonTailGraph V₂ H₂}

/-- The induced equivalence on edge sets. -/
def edgeEquiv (φ : R₁.Iso R₂) : R₁.Edge ≃ R₂.Edge := φ.toIso.edgeEquiv

/-- Evaluation of `edgeEquiv` on `R₁.toEdge h`. -/
@[simp, grind =] theorem edgeEquiv_toEdge (φ : R₁.Iso R₂) (h : H₁) :
    φ.edgeEquiv (R₁.toEdge h) = R₂.toEdge (φ.equivH h) := by simp [edgeEquiv]

/-- Evaluation of `edgeEquiv.symm` on `R₂.toEdge h`. -/
@[simp, grind =] theorem edgeEquiv_symm_toEdge (φ : R₁.Iso R₂) (h : H₂) :
    φ.edgeEquiv.symm (R₂.toEdge h) = R₁.toEdge (φ.equivH.symm h) := by simp [edgeEquiv]

/-- The induced equivalence on internal edges. -/
def internalEdgeEquiv (φ : R₁.Iso R₂) :
    {e : R₁.Edge // R₁.IsInternalEdge e} ≃ {e : R₂.Edge // R₂.IsInternalEdge e} :=
  φ.toIso.internalEdgeEquiv

/-- Coercion of `φ.internalEdgeEquiv e` equals `φ.edgeEquiv e.1`. -/
@[simp, grind =] theorem internalEdgeEquiv_apply_coe (φ : R₁.Iso R₂)
    (e : {e : R₁.Edge // R₁.IsInternalEdge e}) :
    (φ.internalEdgeEquiv e).1 = φ.edgeEquiv e.1 := by rfl

/-- Coercion of `φ.internalEdgeEquiv.symm e` equals `φ.edgeEquiv.symm e.1`. -/
@[simp, grind =] theorem internalEdgeEquiv_symm_apply_coe (φ : R₁.Iso R₂)
    (e : {e : R₂.Edge // R₂.IsInternalEdge e}) :
    (φ.internalEdgeEquiv.symm e).1 = φ.edgeEquiv.symm e.1 := by rfl

/-- A ribbon-tail-graph isomorphism intertwines `facePerm`. -/
@[grind =] theorem map_facePerm (φ : R₁.Iso R₂) (h : H₁) :
    φ.equivH (R₁.facePerm h) = R₂.facePerm (φ.equivH h) := by
  simp only [facePerm_apply, φ.map_inv, φ.map_rot]

/-- Conjugating `R₁.facePerm` by `φ.equivH` yields `R₂.facePerm`. -/
theorem permCongr_facePerm (φ : R₁.Iso R₂) :
    φ.equivH.permCongr R₁.facePerm = R₂.facePerm := by
  ext h; rw [Equiv.permCongr_apply, φ.map_facePerm, Equiv.apply_symm_apply]

/-- The induced bijection on boundary faces. -/
def faceEquiv (φ : R₁.Iso R₂) : R₁.Face ≃ R₂.Face :=
  Quotient.congr φ.equivH fun _ _ ↦ by
    rw [← φ.permCongr_facePerm]; exact (Equiv.Perm.sameCycle_permCongr R₁.facePerm φ.equivH).symm

/-- `faceEquiv` maps `R₁.faceOf h` to `R₂.faceOf (φ.equivH h)`. -/
@[simp] theorem faceEquiv_faceOf (φ : R₁.Iso R₂) (h : H₁) :
    φ.faceEquiv (R₁.faceOf h) = R₂.faceOf (φ.equivH h) := by rfl

/-- `faceEquiv.symm` maps `R₂.faceOf h` to `R₁.faceOf (φ.equivH.symm h)`. -/
@[simp] theorem faceEquiv_symm_faceOf (φ : R₁.Iso R₂) (h : H₂) :
    φ.faceEquiv.symm (R₂.faceOf h) = R₁.faceOf (φ.equivH.symm h) := by rfl

/-- Ribbon-tail-graph isomorphisms preserve connectedness. -/
theorem isConnected_iff (φ : R₁.Iso R₂) : R₁.IsConnected ↔ R₂.IsConnected :=
  φ.toIso.isConnected_iff

/-- Ribbon-tail-graph isomorphisms preserve `IsOnePI`. -/
theorem isOnePI_iff (φ : R₁.Iso R₂) : R₁.IsOnePI ↔ R₂.IsOnePI := φ.toIso.isOnePI_iff

/-- Ribbon-tail-graph isomorphisms preserve the first Betti number. -/
theorem firstBetti_eq [Fintype V₁] [Fintype H₁] [DecidableEq H₁]
    [Fintype V₂] [Fintype H₂] [DecidableEq H₂] (φ : R₁.Iso R₂) :
    R₁.toTailGraph.firstBetti = R₂.toTailGraph.firstBetti := φ.toIso.firstBetti_eq

/-- Ribbon-tail-graph isomorphisms preserve the one-loop property. -/
theorem isOneLoop_iff [Fintype V₁] [Fintype H₁] [DecidableEq H₁]
    [Fintype V₂] [Fintype H₂] [DecidableEq H₂] (φ : R₁.Iso R₂) :
    R₁.toTailGraph.IsOneLoop ↔ R₂.toTailGraph.IsOneLoop := φ.toIso.isOneLoop_iff

/-- Ribbon-tail-graph isomorphisms preserve the Euler characteristic. -/
theorem eulerChar_eq [Fintype V₁] [Fintype H₁] [DecidableEq H₁]
    [Fintype V₂] [Fintype H₂] [DecidableEq H₂] (φ : R₁.Iso R₂) :
    R₁.eulerChar = R₂.eulerChar := by
  rw [R₁.eulerChar_def, R₂.eulerChar_def, Fintype.card_congr φ.equivV,
    Fintype.card_congr φ.internalEdgeEquiv, Fintype.card_congr φ.faceEquiv]

/-- Ribbon-tail-graph isomorphisms preserve and reflect broken faces. -/
@[simp] theorem isBrokenFace_iff (φ : R₁.Iso R₂) (f : R₁.Face) :
    R₂.IsBrokenFace (φ.faceEquiv f) ↔ R₁.IsBrokenFace f := by
  constructor
  · rintro ⟨h₂, ht₂, hf₂⟩
    refine ⟨φ.equivH.symm h₂, (φ.toIso.map_isTail_iff (φ.equivH.symm h₂)).mp ?_,
      φ.faceEquiv.injective ?_⟩
    · rw [Equiv.apply_symm_apply]; exact ht₂
    · rw [faceEquiv_faceOf, Equiv.apply_symm_apply]; exact hf₂
  · rintro ⟨h₁, ht₁, rfl⟩; exact ⟨φ.equivH h₁, (φ.toIso.map_isTail_iff h₁).mpr ht₁, rfl⟩

/-- Ribbon-tail-graph isomorphisms preserve and reflect unbroken faces. -/
@[simp] theorem isUnbrokenFace_iff (φ : R₁.Iso R₂) (f : R₁.Face) :
    R₂.IsUnbrokenFace (φ.faceEquiv f) ↔ R₁.IsUnbrokenFace f := by
  rw [RibbonTailGraph.isUnbrokenFace_iff, RibbonTailGraph.isUnbrokenFace_iff, φ.isBrokenFace_iff]

/-- Ribbon-tail-graph isomorphisms preserve face degrees. -/
theorem faceDegree_faceEquiv [Fintype H₁] [DecidableEq H₁] [Fintype H₂] [DecidableEq H₂]
    (φ : R₁.Iso R₂) (f : R₁.Face) : R₂.faceDegree (φ.faceEquiv f) = R₁.faceDegree f := by
  rw [faceDegree_def, faceDegree_def]
  exact Fintype.card_congr
    { toFun := fun ⟨h₂, hh₂⟩ ↦ ⟨φ.equivH.symm h₂, φ.faceEquiv.injective (by
        rw [faceEquiv_faceOf, Equiv.apply_symm_apply]; exact hh₂)⟩
      invFun := fun ⟨h₁, hh₁⟩ ↦ ⟨φ.equivH h₁, hh₁ ▸ (φ.faceEquiv_faceOf h₁).symm⟩
      left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (Equiv.apply_symm_apply _ _)
      right_inv := fun ⟨_, _⟩ ↦ Subtype.ext (Equiv.symm_apply_apply _ _) }

/-- Orbit lists transform functorially under ribbon-tail-graph isomorphisms. -/
theorem orbitList_equivH [Fintype H₁] [DecidableEq H₁] [Fintype H₂] [DecidableEq H₂]
    (φ : R₁.Iso R₂) (h : H₁) : R₂.orbitList (φ.equivH h) = (R₁.orbitList h).map φ.equivH := by
  have hdeg : R₂.faceDegree (R₂.faceOf (φ.equivH h)) = R₁.faceDegree (R₁.faceOf h) := by
    rw [← φ.faceEquiv_faceOf h, φ.faceDegree_faceEquiv]
  have hpow : ∀ n : ℕ,
      (R₂.facePerm ^ n) (φ.equivH h) = φ.equivH ((R₁.facePerm ^ n) h) := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih, ← φ.map_facePerm, ← Equiv.Perm.mul_apply,
        ← pow_succ']
  apply List.ext_getElem
  · rw [R₂.length_orbitList, List.length_map, R₁.length_orbitList, hdeg]
  · intro i _ _; simp only [orbitList_def, List.getElem_map, List.getElem_ofFn, hpow]

/-- Ribbon-tail-graph isomorphisms transport broken-face cyclic words. -/
theorem brokenFaceCycle_faceEquiv [Fintype H₁] [DecidableEq H₁] [Fintype H₂] [DecidableEq H₂]
    {α : Type*} (φ : R₁.Iso R₂) (color : H₂ → α) (f : R₁.Face) :
    R₂.brokenFaceCycle color (φ.faceEquiv f) = R₁.brokenFaceCycle (color ∘ φ.equivH) f := by
  obtain ⟨h, rfl⟩ := R₁.faceOf_surjective f
  rw [faceEquiv_faceOf, brokenFaceCycle_faceOf, brokenFaceCycle_faceOf, φ.orbitList_equivH,
    List.filter_map, List.map_map]
  have hpred : (fun x ↦ decide (R₂.inv x = x)) ∘ φ.equivH =
      fun x ↦ decide (R₁.inv x = x) := funext fun x ↦ by
    simp only [Function.comp_apply, decide_eq_decide]; exact φ.toIso.map_isTail_iff x
  rw [hpred]

/-- Ribbon-tail-graph isomorphisms preserve the external-leg multiset. -/
theorem externalLegMultiset_eq [Fintype H₁] [DecidableEq H₁] [Fintype H₂] [DecidableEq H₂]
    {α : Type*} (φ : R₁.Iso R₂) (color : H₂ → α) :
    R₂.externalLegMultiset color = R₁.externalLegMultiset (color ∘ φ.equivH) := by
  rw [R₂.externalLegMultiset_def, R₁.externalLegMultiset_def]
  have hfin : Finset.univ.filter (fun f : R₂.Face ↦ R₂.IsBrokenFace f) =
      (Finset.univ.filter (fun f : R₁.Face ↦ R₁.IsBrokenFace f)).map φ.faceEquiv.toEmbedding := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Equiv.coe_toEmbedding]
    refine ⟨fun hf ↦ ⟨φ.faceEquiv.symm f, (φ.isBrokenFace_iff _).mp ?_,
      Equiv.apply_symm_apply _ _⟩, fun ⟨_, hf₁, hf₂⟩ ↦ hf₂ ▸ (φ.isBrokenFace_iff _).mpr hf₁⟩
    rw [Equiv.apply_symm_apply]; exact hf
  rw [hfin, Finset.map_val, Multiset.map_map]
  exact Multiset.map_congr rfl fun f _ ↦ φ.brokenFaceCycle_faceEquiv color f

end Iso
end RibbonIso

/-! ### Vacuum bridge to `PaperLib.RibbonGraph` -/

section VacuumBridge
universe u
variable {V : Type*} {H : Type u} [Fintype H] [DecidableEq H] (R : RibbonTailGraph V H)

/-- A tail-free (`∀ h, R.inv h ≠ h`) finite ribbon tail graph defines a
`PaperLib.RibbonGraph.{u}`. -/
@[expose] def toTauCetiRibbonGraph (hvac : ∀ h, R.inv h ≠ h) : PaperLib.RibbonGraph.{u} where
  D := H; fintypeD := inferInstance; decidableEqD := inferInstance
  rot := R.rot; edgeRev := R.inv
  isPerfectMatching_edgeRev := TauCeti.isPerfectMatching_iff.mpr ⟨R.inv_inv, hvac⟩

/-- The vertex rotation of `R.toTauCetiRibbonGraph hvac` is `R.rot`. -/
theorem toTauCetiRibbonGraph_rot (hvac : ∀ h, R.inv h ≠ h) :
    (R.toTauCetiRibbonGraph hvac).rot = R.rot := rfl

/-- The edge reversal of `R.toTauCetiRibbonGraph hvac` is `R.inv`. -/
theorem toTauCetiRibbonGraph_edgeRev (hvac : ∀ h, R.inv h ≠ h) :
    (R.toTauCetiRibbonGraph hvac).edgeRev = R.inv := rfl

/-- Conjugating `R.facePerm⁻¹` by `R.inv` yields `(R.toTauCetiRibbonGraph hvac).facePerm`. -/
theorem permCongr_facePerm_inv_toTauCetiRibbonGraph (hvac : ∀ h, R.inv h ≠ h) :
    R.inv.permCongr R.facePerm⁻¹ = (R.toTauCetiRibbonGraph hvac).facePerm := by
  rw [PaperLib.RibbonGraph.facePerm_eq_rot_inv_mul_edgeRev]
  change R.inv.permCongr R.facePerm⁻¹ = R.rot⁻¹ * R.inv
  rw [R.facePerm_def, Equiv.permCongr_eq_mul, R.inv_inv_eq, mul_inv_rev, R.inv_inv_eq,
    ← mul_assoc, R.inv_mul_self, one_mul]

/-- Canonical bijection between `R.Face` and `(R.toTauCetiRibbonGraph hvac).Face`. -/
def faceEquivToTauCetiRibbonGraph (hvac : ∀ h, R.inv h ≠ h) :
    R.Face ≃ (R.toTauCetiRibbonGraph hvac).Face :=
  Quotient.congr R.inv fun x y ↦ by
    have hconj : (R.inv.permCongr R.facePerm⁻¹).SameCycle (R.inv x) (R.inv y) ↔
        R.facePerm⁻¹.SameCycle x y := Equiv.Perm.sameCycle_permCongr R.facePerm⁻¹ R.inv
    rw [R.permCongr_facePerm_inv_toTauCetiRibbonGraph hvac] at hconj
    exact Equiv.Perm.sameCycle_inv.symm.trans hconj.symm

/-- `faceEquivToTauCetiRibbonGraph` sends `R.faceOf h` to `faceOf (R.inv h)`. -/
@[simp] theorem faceEquivToTauCetiRibbonGraph_faceOf (hvac : ∀ h, R.inv h ≠ h) (h : H) :
    R.faceEquivToTauCetiRibbonGraph hvac (R.faceOf h) =
      (R.toTauCetiRibbonGraph hvac).faceOf (R.inv h) := by rfl

/-- `faceEquivToTauCetiRibbonGraph.symm` sends `faceOf h` to `R.faceOf (R.inv h)`. -/
@[simp] theorem faceEquivToTauCetiRibbonGraph_symm_faceOf
    (hvac : ∀ h, R.inv h ≠ h) (h : H) :
    (R.faceEquivToTauCetiRibbonGraph hvac).symm
      ((R.toTauCetiRibbonGraph hvac).faceOf h) = R.faceOf (R.inv h) := by
  change R.faceOf (R.inv.symm h) = R.faceOf (R.inv h)
  rw [R.inv_symm_eq]

/-- When `R.src` is surjective, `V` is in bijection with
`(R.toTauCetiRibbonGraph hvac).Vertex`. -/
noncomputable def vertexEquivToTauCetiRibbonGraph (hvac : ∀ h, R.inv h ≠ h)
    (hsurj : Function.Surjective R.src) : V ≃ (R.toTauCetiRibbonGraph hvac).Vertex :=
  let pick : V → H := fun v ↦ Exists.choose (hsurj v)
  have hpick : ∀ v, R.src (pick v) = v := fun v ↦ Exists.choose_spec (hsurj v)
  have hveq : ∀ {d₁ d₂ : H}, (R.toTauCetiRibbonGraph hvac).vertexOf d₁ =
      (R.toTauCetiRibbonGraph hvac).vertexOf d₂ ↔ R.src d₁ = R.src d₂ := fun {d₁ d₂} ↦
    (PaperLib.RibbonGraph.vertexOf_eq_vertexOf_iff (M := R.toTauCetiRibbonGraph hvac)
      (d := d₁) (d' := d₂)).trans R.sameCycle_iff_src_eq
  Equiv.ofBijective (fun v ↦ (R.toTauCetiRibbonGraph hvac).vertexOf (pick v))
    ⟨fun v₁ v₂ heq ↦ by rwa [hveq, hpick v₁, hpick v₂] at heq, fun v ↦ by
      obtain ⟨h, rfl⟩ := (R.toTauCetiRibbonGraph hvac).vertexOf_surjective v
      exact ⟨R.src h, hveq.mpr (hpick (R.src h))⟩⟩

/-- `vertexEquivToTauCetiRibbonGraph` sends `R.src h` to
`(R.toTauCetiRibbonGraph hvac).vertexOf h`. -/
@[simp] theorem vertexEquivToTauCetiRibbonGraph_src
    (hvac : ∀ h, R.inv h ≠ h) (hsurj : Function.Surjective R.src) (h : H) :
    R.vertexEquivToTauCetiRibbonGraph hvac hsurj (R.src h) =
      (R.toTauCetiRibbonGraph hvac).vertexOf h := by
  change (R.toTauCetiRibbonGraph hvac).vertexOf (Exists.choose (hsurj (R.src h))) =
    (R.toTauCetiRibbonGraph hvac).vertexOf h
  exact (PaperLib.RibbonGraph.vertexOf_eq_vertexOf_iff
    (M := R.toTauCetiRibbonGraph hvac)).mpr
    (R.sameCycle_iff_src_eq.mpr (Exists.choose_spec (hsurj (R.src h))))

/-- `vertexEquivToTauCetiRibbonGraph.symm` sends
`(R.toTauCetiRibbonGraph hvac).vertexOf h` to `R.src h`. -/
@[simp] theorem vertexEquivToTauCetiRibbonGraph_symm_vertexOf
    (hvac : ∀ h, R.inv h ≠ h) (hsurj : Function.Surjective R.src) (h : H) :
    (R.vertexEquivToTauCetiRibbonGraph hvac hsurj).symm
      ((R.toTauCetiRibbonGraph hvac).vertexOf h) = R.src h := by
  rw [Equiv.symm_apply_eq]
  exact (R.vertexEquivToTauCetiRibbonGraph_src hvac hsurj h).symm

/-- When `R.src` is surjective and `hvac` holds, `R.toTauCetiRibbonGraph hvac` has the same
Euler characteristic as `R`. -/
theorem eulerChar_toTauCetiRibbonGraph [Fintype V]
    (hvac : ∀ h, R.inv h ≠ h) (hsurj : Function.Surjective R.src) :
    (R.toTauCetiRibbonGraph hvac).eulerChar = R.eulerChar := by
  have hV : (R.toTauCetiRibbonGraph hvac).vertexCount = Fintype.card V :=
    (Fintype.card_congr (R.vertexEquivToTauCetiRibbonGraph hvac hsurj)).symm
  have hT : Fintype.card {h : H // R.IsTail h} = 0 :=
    Fintype.card_eq_zero_iff.mpr ⟨fun ⟨h, ht⟩ ↦ hvac h ht⟩
  have hE1 : 2 * (R.toTauCetiRibbonGraph hvac).edgeCount = Fintype.card H :=
    (R.toTauCetiRibbonGraph hvac).two_mul_edgeCount
  have hE2 := R.toTailGraph.card_tail_add_two_mul_card_internalEdge_eq_card_halfEdges
  have hE : (R.toTauCetiRibbonGraph hvac).edgeCount =
      Fintype.card {e : R.Edge // R.IsInternalEdge e} := by omega
  have hF : (R.toTauCetiRibbonGraph hvac).faceCount = Fintype.card R.Face :=
    (Fintype.card_congr (R.faceEquivToTauCetiRibbonGraph hvac)).symm
  rw [PaperLib.RibbonGraph.eulerChar_def, R.eulerChar_def, hV, hE, hF]

end VacuumBridge

/-! ### Non-vacuity and concrete surface witnesses -/

section Witnesses

private theorem not_sameCycle_of_invariant {α : Type*} (σ : Equiv.Perm α) (S : α → Prop)
    (hS : ∀ a, S a → S (σ a)) (hSinv : ∀ a, S a → S (σ⁻¹ a)) {x y : α}
    (hx : S x) (hy : ¬ S y) : ¬ σ.SameCycle x y := by
  rintro ⟨k, rfl⟩
  have hmem : ∀ m : ℤ, S ((σ ^ m) x) := fun m ↦ by
    induction m using Int.induction_on with
    | zero => simpa using hx
    | succ n ih => rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply]; exact hS _ ih
    | pred n ih =>
      rw [show -(n : ℤ) - 1 = (-1) + -(n : ℤ) by ring, zpow_add, zpow_neg_one,
        Equiv.Perm.mul_apply]
      exact hSinv _ ih
  exact hy (hmem k)

private theorem card_internalEdge_of_card_tail {V : Type*} {n : ℕ}
    (R : RibbonTailGraph V (Fin n)) {t : ℕ}
    (ht : (Finset.univ.filter fun h : Fin n ↦ R.inv h = h).card = t) :
    Fintype.card {e : R.Edge // R.IsInternalEdge e} = (n - t) / 2 := by
  have hT : Fintype.card {h : Fin n // R.IsTail h} = t := by rw [Fintype.card_subtype]; exact ht
  have h2 := R.toTailGraph.card_tail_add_two_mul_card_internalEdge_eq_card_halfEdges
  rw [hT, Fintype.card_fin] at h2; omega

/-- `threeTailStar` has first Betti number `0` (it is a tree). -/
theorem firstBetti_threeTailStar : threeTailStar.toTailGraph.firstBetti = 0 := by
  have hE := card_internalEdge_of_card_tail threeTailStar (t := 3) (by decide)
  rw [TailGraph.firstBetti_def, hE, Fintype.card_fin]; norm_num

/-- `threeTailStar` is not 1PI. -/
theorem not_isOnePI_threeTailStar : ¬ threeTailStar.IsOnePI := fun h ↦ by
  obtain ⟨_, h', _, hi⟩ := h.exists_internalEdge; fin_cases h' <;> exact absurd rfl hi

/-- `threeTailStar` has `1` face and Euler characteristic `2`. -/
theorem eulerChar_threeTailStar : threeTailStar.eulerChar = 2 := by
  have hE := card_internalEdge_of_card_tail threeTailStar (t := 3) (by decide)
  have hF : Fintype.card threeTailStar.Face = 1 := by
    refine Fintype.card_eq_one_iff.mpr ⟨threeTailStar.faceOf 0, fun f ↦ ?_⟩
    obtain ⟨h, rfl⟩ := threeTailStar.faceOf_surjective f; rw [faceOf_eq_iff]
    fin_cases h; exacts [Equiv.Perm.SameCycle.refl _ _, ⟨2, by decide⟩, ⟨1, by decide⟩]
  rw [eulerChar_def, hE, hF, Fintype.card_fin]; norm_num

/-- Every face of `threeTailStar` is broken. -/
theorem isBrokenFace_threeTailStar (f : threeTailStar.Face) : threeTailStar.IsBrokenFace f := by
  obtain ⟨h, rfl⟩ := threeTailStar.faceOf_surjective f
  exact threeTailStar.isBrokenFace_faceOf_of_isTail rfl

/-- `oneHoledTorusRibbon` has first Betti number `1`. -/
theorem firstBetti_oneHoledTorusRibbon : oneHoledTorusRibbon.toTailGraph.firstBetti = 1 := by
  have hE := card_internalEdge_of_card_tail oneHoledTorusRibbon (t := 1) (by decide)
  rw [TailGraph.firstBetti_def, hE, Fintype.card_fin]; norm_num

/-- `oneHoledTorusRibbon` is one-loop. -/
theorem isOneLoop_oneHoledTorusRibbon : oneHoledTorusRibbon.toTailGraph.IsOneLoop := by
  refine ⟨oneHoledTorusRibbon.toTailGraph.isConnected_iff.mpr ⟨⟨0⟩, fun u v ↦ ?_⟩,
    firstBetti_oneHoledTorusRibbon⟩
  fin_cases u; fin_cases v; exact Relation.ReflTransGen.refl

/-- `oneHoledTorusRibbon` is 1PI (a single vertex with one self-loop). -/
theorem isOnePI_oneHoledTorusRibbon : oneHoledTorusRibbon.IsOnePI := by
  refine TailGraph.isOnePI_of_connected_not_forest_no_bridge _
    isOneLoop_oneHoledTorusRibbon.1 ?_ ?_
  · exact fun hf ↦ hf.loopless.not_isLoopAt _ 0 ⟨0, rfl, by decide, rfl, rfl⟩
  · intro e hb; obtain ⟨h, rfl, hi⟩ := hb.mem_edgeSet
    have h0 : oneHoledTorusRibbon.toEdge h = oneHoledTorusRibbon.toEdge 0 := by
      rw [TailGraph.toEdge_eq_iff]
      fin_cases h; exacts [Or.inl rfl, Or.inr (by decide), absurd rfl hi]
    have hloop : oneHoledTorusRibbon.toInternalGraph.IsLoopAt
        (oneHoledTorusRibbon.toEdge 0) 0 := ⟨0, rfl, by decide, rfl, rfl⟩
    rw [h0] at hb; exact hloop.not_isBridge hb

/-- `oneHoledTorusRibbon` has `2` faces and Euler characteristic `2`. -/
theorem eulerChar_oneHoledTorusRibbon : oneHoledTorusRibbon.eulerChar = 2 := by
  have hE := card_internalEdge_of_card_tail oneHoledTorusRibbon (t := 1) (by decide)
  have h01 : oneHoledTorusRibbon.faceOf 0 ≠ oneHoledTorusRibbon.faceOf 1 := fun h ↦
    not_sameCycle_of_invariant oneHoledTorusRibbon.facePerm (fun x : Fin 3 ↦ x = 0 ∨ x = 2)
      (by decide) (by decide) (Or.inl rfl) (by decide) (oneHoledTorusRibbon.faceOf_eq_iff.mp h)
  have hF : Fintype.card oneHoledTorusRibbon.Face = 2 := by
    have huniv : ({oneHoledTorusRibbon.faceOf 0, oneHoledTorusRibbon.faceOf 1} :
        Finset oneHoledTorusRibbon.Face) = Finset.univ := by
      refine Finset.eq_univ_iff_forall.mpr fun f ↦ ?_
      obtain ⟨h, rfl⟩ := oneHoledTorusRibbon.faceOf_surjective f
      simp only [Finset.mem_insert, Finset.mem_singleton, faceOf_eq_iff]
      fin_cases h; exacts [Or.inl (Equiv.Perm.SameCycle.refl _ _),
        Or.inr (Equiv.Perm.SameCycle.refl _ _), Or.inl ⟨1, by decide⟩]
    rw [← Finset.card_univ, ← huniv, Finset.card_pair h01]
  rw [eulerChar_def, hE, hF, Fintype.card_fin]; norm_num

/-- `oneHoledTorusRibbon.faceOf 2` is broken (by tail `2`). -/
theorem isBrokenFace_oneHoledTorusRibbon :
    oneHoledTorusRibbon.IsBrokenFace (oneHoledTorusRibbon.faceOf 2) :=
  oneHoledTorusRibbon.isBrokenFace_faceOf_of_isTail (by decide)

/-- `oneHoledTorusRibbon.faceOf 1` is unbroken. -/
theorem isUnbrokenFace_oneHoledTorusRibbon :
    oneHoledTorusRibbon.IsUnbrokenFace (oneHoledTorusRibbon.faceOf 1) := by
  apply oneHoledTorusRibbon.isUnbrokenFace_of_forall_not_isTail; intro h heq ht
  have htail : h = 2 := by fin_cases h <;> first | exact rfl | exact absurd ht (by decide)
  subst htail; rw [faceOf_eq_iff] at heq
  exact not_sameCycle_of_invariant oneHoledTorusRibbon.facePerm (fun x : Fin 3 ↦ x = 0 ∨ x = 2)
    (by decide) (by decide) (Or.inr rfl) (by decide) heq

/-- `fourHoledSphereRibbon` has first Betti number `0`. -/
theorem firstBetti_fourHoledSphereRibbon : fourHoledSphereRibbon.toTailGraph.firstBetti = 0 := by
  have hE := card_internalEdge_of_card_tail fourHoledSphereRibbon (t := 4) (by decide)
  rw [TailGraph.firstBetti_def, hE, Fintype.card_fin]; norm_num

/-- `fourHoledSphereRibbon` is not 1PI (its unique internal edge is a bridge). -/
theorem not_isOnePI_fourHoledSphereRibbon : ¬ fourHoledSphereRibbon.IsOnePI := fun h ↦ by
  have hgt := h.card_internalEdge_gt_one_of_two_vert (Fintype.card_fin 2)
  have hE := card_internalEdge_of_card_tail fourHoledSphereRibbon (t := 4) (by decide); omega

/-- `fourHoledSphereRibbon` has `1` broken face and Euler characteristic `2`. -/
theorem eulerChar_fourHoledSphereRibbon : fourHoledSphereRibbon.eulerChar = 2 := by
  have hE := card_internalEdge_of_card_tail fourHoledSphereRibbon (t := 4) (by decide)
  have hF : Fintype.card fourHoledSphereRibbon.Face = 1 := by
    refine Fintype.card_eq_one_iff.mpr ⟨fourHoledSphereRibbon.faceOf 0, fun f ↦ ?_⟩
    obtain ⟨h, rfl⟩ := fourHoledSphereRibbon.faceOf_surjective f; rw [faceOf_eq_iff]
    fin_cases h; exacts [Equiv.Perm.SameCycle.refl _ _, ⟨5, by decide⟩, ⟨4, by decide⟩,
      ⟨1, by decide⟩, ⟨3, by decide⟩, ⟨2, by decide⟩]
  rw [eulerChar_def, hE, hF, Fintype.card_fin]; norm_num

/-- The single face of `fourHoledSphereRibbon` is broken. -/
theorem isBrokenFace_fourHoledSphereRibbon (f : fourHoledSphereRibbon.Face) :
    fourHoledSphereRibbon.IsBrokenFace f := by
  obtain ⟨h, rfl⟩ := fourHoledSphereRibbon.faceOf_surjective f
  have hsame : fourHoledSphereRibbon.faceOf h = fourHoledSphereRibbon.faceOf 0 := by
    rw [faceOf_eq_iff]; fin_cases h; exacts [Equiv.Perm.SameCycle.refl _ _, ⟨5, by decide⟩,
      ⟨4, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩, ⟨2, by decide⟩]
  exact hsame ▸ fourHoledSphereRibbon.isBrokenFace_faceOf_of_isTail (by decide)

/-- `dumbbellRibbon` has first Betti number `2`. -/
theorem firstBetti_dumbbellRibbon : dumbbellRibbon.toTailGraph.firstBetti = 2 := by
  have hE := card_internalEdge_of_card_tail dumbbellRibbon (t := 0) (by decide)
  rw [TailGraph.firstBetti_def, hE, Fintype.card_fin]; norm_num

/-- `dumbbellRibbon` is not 1PI (its waist edge `(2,3)` is a bridge). -/
theorem not_isOnePI_dumbbellRibbon : ¬ dumbbellRibbon.IsOnePI := by
  intro h
  have hlink : dumbbellRibbon.toInternalGraph.IsLink (dumbbellRibbon.toEdge 2) 0 1 :=
    ⟨2, rfl, by decide, by decide, by decide⟩
  have hcut : dumbbellRibbon.toInternalGraph.edgeCut {0} = {dumbbellRibbon.toEdge 2} := by
    ext e
    simp only [Graph.mem_edgeCut_iff, Set.mem_singleton_iff, TailGraph.toInternalGraph_isLink]
    refine ⟨?_, fun he ↦ he ▸ ⟨0, 1, ⟨2, rfl, by decide, by decide, by decide⟩, rfl, by decide⟩⟩
    rintro ⟨a, b, ⟨k, rfl, _, ha, hb⟩, ha0, hb0⟩; rcases ha0 with rfl
    have h0 : dumbbellRibbon.src k = 0 := ha
    have h1 : dumbbellRibbon.src (dumbbellRibbon.inv k) ≠ 0 := fun heq ↦ hb0 (hb.symm.trans heq)
    have hcases := (by decide : ∀ x : Fin 6,
      x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5) k
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [absurd h1 (by decide), absurd h1 (by decide), rfl,
      absurd h0 (by decide), absurd h0 (by decide), absurd h0 (by decide)]
  have hnr : ¬ (dumbbellRibbon.toInternalGraph.deleteEdges
      {dumbbellRibbon.toEdge 2}).Reachable 0 1 := by
    rw [← hcut]
    exact dumbbellRibbon.toInternalGraph.not_reachable_deleteEdges_edgeCut rfl (by decide)
  exact h.2.2 (dumbbellRibbon.toEdge 2) (hlink.isBridge_iff_not_reachable_deleteEdges.mpr hnr)

/-- `dumbbellRibbon` is tail-free (every face is unbroken). -/
theorem isUnbrokenFace_dumbbellRibbon (f : dumbbellRibbon.Face) :
    dumbbellRibbon.IsUnbrokenFace f :=
  dumbbellRibbon.isUnbrokenFace_of_forall_not_isTail fun h _ ht ↦ by
    fin_cases h <;> exact absurd ht (by decide)

/-- `dumbbellRibbon` has `3` faces and Euler characteristic `2`. -/
theorem eulerChar_dumbbellRibbon : dumbbellRibbon.eulerChar = 2 := by
  have h15 : dumbbellRibbon.faceOf 1 ≠ dumbbellRibbon.faceOf 5 := fun h ↦
    not_sameCycle_of_invariant dumbbellRibbon.facePerm (· = 1) (by decide) (by decide) rfl
      (by decide) (dumbbellRibbon.faceOf_eq_iff.mp h)
  have h01 : dumbbellRibbon.faceOf 0 ≠ dumbbellRibbon.faceOf 1 := fun h ↦
    not_sameCycle_of_invariant dumbbellRibbon.facePerm (· ≠ 1) (by decide) (by decide)
      (by decide) (by decide) (dumbbellRibbon.faceOf_eq_iff.mp h)
  have h05 : dumbbellRibbon.faceOf 0 ≠ dumbbellRibbon.faceOf 5 := fun h ↦
    not_sameCycle_of_invariant dumbbellRibbon.facePerm (· ≠ 5) (by decide) (by decide)
      (by decide) (by decide) (dumbbellRibbon.faceOf_eq_iff.mp h)
  have hF : Fintype.card dumbbellRibbon.Face = 3 := by
    have huniv : ({dumbbellRibbon.faceOf 0, dumbbellRibbon.faceOf 1, dumbbellRibbon.faceOf 5} :
        Finset dumbbellRibbon.Face) = Finset.univ := by
      refine Finset.eq_univ_iff_forall.mpr fun f ↦ ?_
      obtain ⟨h, rfl⟩ := dumbbellRibbon.faceOf_surjective f
      simp only [Finset.mem_insert, Finset.mem_singleton, faceOf_eq_iff]
      fin_cases h; exacts [Or.inl (Equiv.Perm.SameCycle.refl _ _),
        Or.inr (Or.inl (Equiv.Perm.SameCycle.refl _ _)), Or.inl ⟨3, by decide⟩,
        Or.inl ⟨1, by decide⟩, Or.inl ⟨2, by decide⟩,
        Or.inr (Or.inr (Equiv.Perm.SameCycle.refl _ _))]
    rw [← Finset.card_univ, ← huniv, Finset.card_insert_of_notMem, Finset.card_pair h15]
    simp [h01, h05]
  have hE := card_internalEdge_of_card_tail dumbbellRibbon (t := 0) (by decide)
  rw [eulerChar_def, hE, hF, Fintype.card_fin]; norm_num

/-- Two-vertex, two-tail 1PI one-loop bubble ribbon graph on `Fin 2` and `Fin 6`: edges `(0,3)`
and `(1,4)` link vertex `0` to vertex `1`, with boundary tails `2` and `5`. -/
@[expose] def bubbleTwoTailRibbon : RibbonTailGraph (Fin 2) (Fin 6) where
  src h := if h.1 < 3 then 0 else 1
  inv := Equiv.swap (0 : Fin 6) 3 * Equiv.swap 1 4
  inv_inv := by decide
  rot := fin6PairRot
  src_rot := by decide
  sameCycle_of_src_eq := fin6PairRot_sameCycle

/-- `bubbleTwoTailRibbon` is connected, 1PI, and one-loop. -/
theorem isOnePI_and_isOneLoop_bubbleTwoTailRibbon :
    bubbleTwoTailRibbon.IsOnePI ∧ bubbleTwoTailRibbon.toTailGraph.IsOneLoop := by
  have hconn : bubbleTwoTailRibbon.IsConnected := by
    rw [bubbleTwoTailRibbon.toTailGraph.isConnected_iff]
    refine ⟨⟨0⟩, fun u v ↦ ?_⟩
    fin_cases u <;> fin_cases v <;> first | exact Relation.ReflTransGen.refl |
      exact Relation.ReflTransGen.single ⟨0, by decide, by decide, by decide⟩ |
      exact Relation.ReflTransGen.single ⟨3, by decide, by decide, by decide⟩
  have hlink0 : bubbleTwoTailRibbon.toInternalGraph.IsLink
      (bubbleTwoTailRibbon.toEdge 0) 0 1 := ⟨0, rfl, by decide, by decide, by decide⟩
  have hlink1 : bubbleTwoTailRibbon.toInternalGraph.IsLink
      (bubbleTwoTailRibbon.toEdge 1) 0 1 := ⟨1, rfl, by decide, by decide, by decide⟩
  have hne01 : bubbleTwoTailRibbon.toEdge 0 ≠ bubbleTwoTailRibbon.toEdge 1 := by
    rw [ne_eq, TailGraph.toEdge_eq_iff]; decide
  have h1pi : bubbleTwoTailRibbon.IsOnePI := by
    refine TailGraph.isOnePI_of_connected_not_forest_no_bridge _ hconn
      (fun hf ↦ hne01 (hf.eq_of_isLink hlink1 hlink0)) fun e hb ↦ ?_
    obtain ⟨h, rfl, hi⟩ := hb.mem_edgeSet
    have he3 : bubbleTwoTailRibbon.toEdge 3 = bubbleTwoTailRibbon.toEdge 0 := by
      rw [TailGraph.toEdge_eq_iff]; exact Or.inr (by decide)
    have he4 : bubbleTwoTailRibbon.toEdge 4 = bubbleTwoTailRibbon.toEdge 1 := by
      rw [TailGraph.toEdge_eq_iff]; exact Or.inr (by decide)
    have hcases := (by decide : ∀ x : Fin 6,
      x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5) h
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hlink0.not_isBridge_of_isLink_of_ne hlink1 hne01.symm hb
    · exact hlink1.not_isBridge_of_isLink_of_ne hlink0 hne01 hb
    · exact absurd rfl hi
    · rw [he3] at hb; exact hlink0.not_isBridge_of_isLink_of_ne hlink1 hne01.symm hb
    · rw [he4] at hb; exact hlink1.not_isBridge_of_isLink_of_ne hlink0 hne01 hb
    · exact absurd rfl hi
  have hE := card_internalEdge_of_card_tail bubbleTwoTailRibbon (t := 2) (by decide)
  exact ⟨h1pi, (bubbleTwoTailRibbon.toTailGraph.isOneLoop_iff_card_internalEdge_eq_card_vert).mpr
    ⟨hconn, by rw [hE, Fintype.card_fin]⟩⟩

end Witnesses

end RibbonTailGraph

end PaperLib
