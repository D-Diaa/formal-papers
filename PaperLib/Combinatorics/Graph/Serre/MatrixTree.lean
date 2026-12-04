module

public import PaperLib.Combinatorics.Graph.Serre.Laplacian
public import PaperLib.Combinatorics.MatrixTree.Laplacian
public import TauCeti.Combinatorics.Graph.Serre.SpanningTree

/-!
# Spanning-Tree Counts and Kirchhoff's Matrix-Tree Theorem for Serre Multigraphs

For a Serre multigraph `Γ : TauCeti.SerreGraph` (permitting undirected loops and parallel edges),
this module develops under standard Lean axioms:
1. **Spanning-tree counts (`spanningTreeCount`) and isomorphism invariance**: restriction of
   isomorphisms `Iso.restrict`, tree/acyclicity invariance `Iso.isAcyclic_iff` and
   `Iso.isTree_iff`, spanning-tree equivalence `Iso.spanningTreeEquiv` and
   `Iso.spanningTreeCount_eq`, finiteness `instFiniteSpanningTree`, connectivity dichotomy
   (`spanningTreeCount_eq_zero_of_not_connected`, `spanningTreeCount_pos_of_connected`,
   `spanningTreeCount_pos_iff`), and `IsTree.spanningTreeCount_eq_one`.
2. **Simple support, weighted Laplacian identification, and fiber decomposition**: `simpleSupport`,
   weighted Laplacian bridges `laplacianMatrix_eq_weightedLapMatrix` and
   `laplacianMatrix_eq_weightedLapMatrix_dartCountBetween`, absence of parallel edges in a Serre
   spanning tree `SpanningTree.edge_eq_of_edgeEnds_eq`, canonical fiber equivalences
   `spanningTreeFiberEquivSet` and `spanningTreeFiberEquiv`, and the multiplicity-product formula
   `spanningTreeCount_eq_sum_simpleSupport`.
3. **Kirchhoff's Matrix-Tree Theorem and multigraph benchmarks**: over arbitrary commutative rings,
   the adjugate cofactor formula `adjugate_laplacianMatrix_eq_spanningTreeCount` and principal
   deleted-minor formula `det_submatrix_laplacianMatrix_eq_spanningTreeCount`, together with
   `parallelDipole` and spanning-tree benchmarks on `rose`, `point`, `segment`, and
   `parallelDipole`.

## Main declarations

- `spanningTreeCount`, `Iso.restrict`, `Iso.isAcyclic_iff`, `Iso.isTree_iff`,
  `Iso.spanningTreeEquiv`, `Iso.spanningTreeCount_eq`, `instFiniteSpanningTree`,
  `spanningTreeCount_eq_zero_of_not_connected`, `spanningTreeCount_pos_of_connected`,
  `spanningTreeCount_pos_iff`, `IsTree.spanningTreeCount_eq_one`
- `simpleSupport`, `laplacianMatrix_eq_weightedLapMatrix`,
  `laplacianMatrix_eq_weightedLapMatrix_dartCountBetween`, `SpanningTree.edge_eq_of_edgeEnds_eq`,
  `spanningTreeFiberEquivSet`, `spanningTreeFiberEquiv`, `spanningTreeCount_eq_sum_simpleSupport`
- `adjugate_laplacianMatrix_eq_spanningTreeCount`,
  `det_submatrix_laplacianMatrix_eq_spanningTreeCount`
- `parallelDipole`, `spanningTreeCount_rose`, `spanningTreeCount_point`,
  `spanningTreeCount_segment`, `spanningTreeCount_parallelDipole`,
  `spanningTreeCount_parallelDipole_fin`
-/

@[expose] public section

open Matrix
open scoped BigOperators Matrix

universe u v w x

namespace TauCeti.SerreGraph

/-! ### 1. Spanning Trees (`kappa`), Simple Support, and Weighted Laplacian Bridge -/

section SpanningTreeCount

/-- The number `κ(Γ)` of spanning trees of a Serre graph `Γ` (`0` if infinite). -/
noncomputable def spanningTreeCount (Γ : SerreGraph.{u, v}) : ℕ := Nat.card Γ.SpanningTree

/-- Definitional expansion of `TauCeti.SerreGraph.spanningTreeCount`. -/
theorem spanningTreeCount_def (Γ : SerreGraph.{u, v}) :
    Γ.spanningTreeCount = Nat.card Γ.SpanningTree := rfl

namespace Iso

/-- Restrict `φ : Γ.Iso Δ` to a reversal-closed dart subset `S` and its image `φ.equivE '' S`. -/
def restrict {Γ : SerreGraph.{u, v}} {Δ : SerreGraph.{w, x}} (φ : Γ.Iso Δ)
    (S : Set Γ.E) (hS : ∀ e ∈ S, Γ.rev e ∈ S) :
    (Γ.restrict S hS).Iso (Δ.restrict (φ.equivE '' S) (by
      rintro _ ⟨e, he, rfl⟩; exact ⟨Γ.rev e, hS e he, φ.map_rev e⟩)) where
  equivV := φ.equivV
  equivE :=
    ⟨fun e ↦ ⟨φ.equivE e.1, ⟨e.1, e.2, rfl⟩⟩,
     fun d ↦ ⟨φ.equivE.symm d.1, by
      rcases d.2 with ⟨e, he, heq⟩
      have : φ.equivE.symm d.1 = e := by rw [← heq, φ.equivE.symm_apply_apply]
      rwa [this]⟩,
     fun e ↦ Subtype.ext (φ.equivE.symm_apply_apply e.1),
     fun d ↦ Subtype.ext (φ.equivE.apply_symm_apply d.1)⟩
  map_src e := φ.map_src e.1
  map_rev e := Subtype.ext (φ.map_rev e.1)

/-- Equivalence between spanning trees induced by a Serre-graph isomorphism `φ : Γ.Iso Δ`. -/
def spanningTreeEquiv {Γ : SerreGraph.{u, v}} {Δ : SerreGraph.{w, x}} (φ : Γ.Iso Δ) :
    Γ.SpanningTree ≃ Δ.SpanningTree where
  toFun T := ⟨φ.equivE '' T.darts,
    by rintro _ ⟨e, he, rfl⟩; exact ⟨Γ.rev e, T.rev_mem e he, φ.map_rev e⟩,
    (φ.restrict T.darts T.rev_mem).isTree_iff.mp T.isTree⟩
  invFun T := ⟨φ.equivE.symm '' T.darts,
    by rintro _ ⟨d, hd, rfl⟩; exact ⟨Δ.rev d, T.rev_mem d hd, φ.symm.map_rev d⟩,
    (φ.symm.restrict T.darts T.rev_mem).isTree_iff.mp T.isTree⟩
  left_inv T := by
    ext e; simp only [Set.mem_image]
    refine ⟨fun ⟨_, ⟨e', he', rfl⟩, h⟩ ↦ ?_,
      fun he ↦ ⟨φ.equivE e, ⟨e, he, rfl⟩, φ.equivE.symm_apply_apply e⟩⟩
    rw [φ.equivE.symm_apply_apply] at h; exact h ▸ he'
  right_inv T := by
    ext d; simp only [Set.mem_image]
    refine ⟨fun ⟨_, ⟨d', hd', rfl⟩, h⟩ ↦ ?_,
      fun hd ↦ ⟨φ.equivE.symm d, ⟨d, hd, rfl⟩, φ.equivE.apply_symm_apply d⟩⟩
    rw [φ.equivE.apply_symm_apply] at h; exact h ▸ hd'

@[simp, grind =] theorem spanningTreeEquiv_darts {Γ : SerreGraph.{u, v}} {Δ : SerreGraph.{w, x}}
    (φ : Γ.Iso Δ) (T : Γ.SpanningTree) : (φ.spanningTreeEquiv T).darts = φ.equivE '' T.darts := rfl

@[simp, grind =] theorem spanningTreeEquiv_symm {Γ : SerreGraph.{u, v}} {Δ : SerreGraph.{w, x}}
    (φ : Γ.Iso Δ) : φ.spanningTreeEquiv.symm = φ.symm.spanningTreeEquiv := by ext T d; rfl

/-- Isomorphic Serre graphs have the same spanning-tree count. -/
theorem spanningTreeCount_eq {Γ : SerreGraph.{u, v}} {Δ : SerreGraph.{w, x}} (φ : Γ.Iso Δ) :
    Γ.spanningTreeCount = Δ.spanningTreeCount := Nat.card_congr φ.spanningTreeEquiv

end Iso

/-- A Serre graph with finitely many darts has finitely many spanning trees. -/
scoped instance instFiniteSpanningTree (Γ : SerreGraph.{u, v}) [Finite Γ.E] :
    Finite Γ.SpanningTree :=
  Finite.of_injective SpanningTree.darts fun _ _ ↦ SpanningTree.ext

/-- A disconnected Serre graph has `0` spanning trees. -/
theorem spanningTreeCount_eq_zero_of_not_connected {Γ : SerreGraph.{u, v}} (hΓ : ¬ Γ.Connected) :
    Γ.spanningTreeCount = 0 :=
  @Nat.card_of_isEmpty Γ.SpanningTree (not_nonempty_iff.mp (hΓ ∘ Γ.nonempty_spanningTree_iff.mp))

/-- A connected Serre graph with finitely many darts satisfies `0 < Γ.spanningTreeCount`. -/
theorem spanningTreeCount_pos_of_connected {Γ : SerreGraph.{u, v}} [Finite Γ.E]
    (hΓ : Γ.Connected) : 0 < Γ.spanningTreeCount := by
  have _ : Nonempty Γ.SpanningTree := Γ.exists_spanningTree hΓ; exact Nat.card_pos

/-- For a Serre graph with finitely many darts, `0 < Γ.spanningTreeCount` iff `Γ.Connected`. -/
theorem spanningTreeCount_pos_iff (Γ : SerreGraph.{u, v}) [Finite Γ.E] :
    0 < Γ.spanningTreeCount ↔ Γ.Connected :=
  ⟨fun hpos ↦ by_contra fun hnc ↦ by
    rw [spanningTreeCount_eq_zero_of_not_connected hnc] at hpos; exact lt_irrefl 0 hpos,
    spanningTreeCount_pos_of_connected⟩

/-- Every Serre tree has a unique spanning tree (`Set.univ`), so `Γ.spanningTreeCount = 1`. -/
theorem IsTree.spanningTreeCount_eq_one {Γ : SerreGraph.{u, v}} (hΓ : Γ.IsTree) :
    Γ.spanningTreeCount = 1 := by
  have isoUniv : Γ.Iso (Γ.restrict Set.univ fun _ _ ↦ trivial) :=
    ⟨Equiv.refl Γ.V, (Equiv.Set.univ Γ.E).symm, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let T₀ : Γ.SpanningTree := ⟨Set.univ, fun _ _ ↦ trivial, isoUniv.isTree_iff.mp hΓ⟩
  have _ : Unique Γ.SpanningTree := ⟨⟨T₀⟩, fun T ↦ by
    ext e; simp only [T₀, Set.mem_univ, iff_true]
    obtain ⟨p, hp_red, hpT⟩ := T.exists_path (Γ.src e) (Γ.tgt e)
    rw [hΓ.isAcyclic.eq_of_isReduced hp_red (Path.isReduced_toPath Γ _)] at hpT
    exact hpT e (by rw [Path.darts_toPath, Γ.dart_val, List.mem_singleton])⟩
  exact Nat.card_unique

/-- The underlying simple support graph of `Γ`, forgetting loops and collapsing parallel darts. -/
def simpleSupport (Γ : SerreGraph.{u, v}) : SimpleGraph Γ.V where
  Adj u v := u ≠ v ∧ ∃ e : Γ.E, Γ.src e = u ∧ Γ.tgt e = v
  symm := ⟨fun _ _ ⟨huv, e, hs, ht⟩ ↦
    ⟨huv.symm, Γ.rev e, (Γ.src_rev e).trans ht, (Γ.tgt_rev e).trans hs⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional expansion of `TauCeti.SerreGraph.simpleSupport`. -/
theorem simpleSupport_def (Γ : SerreGraph.{u, v}) (u v : Γ.V) :
    Γ.simpleSupport.Adj u v = (u ≠ v ∧ ∃ e : Γ.E, Γ.src e = u ∧ Γ.tgt e = v) := rfl

@[simp, grind =] theorem simpleSupport_adj (Γ : SerreGraph.{u, v}) (u v : Γ.V) :
    Γ.simpleSupport.Adj u v ↔ u ≠ v ∧ ∃ e : Γ.E, Γ.src e = u ∧ Γ.tgt e = v := Iff.rfl

/-- For finite `Γ.E`, `Γ.simpleSupport.Adj u v` holds iff `u ≠ v ∧ 0 < Γ.dartCountBetween u v`. -/
theorem simpleSupport_adj_iff_dartCountBetween_pos (Γ : SerreGraph.{u, v}) [Finite Γ.E]
    (u v : Γ.V) : Γ.simpleSupport.Adj u v ↔ u ≠ v ∧ 0 < Γ.dartCountBetween u v := by
  rw [simpleSupport_adj, Γ.dartCountBetween_pos_iff]

/-- **Laplacian bridge (`weightedLapMatrix` with off-diagonal weights)**: on any finite Serre
graph, `Γ.combLaplacianMatrix R` equals `SimpleGraph.weightedLapMatrix` of `Γ.simpleSupport` with
edge weight `if u = v then 0 else (Γ.dartCountBetween u v : R)`. -/
theorem combLaplacianMatrix_eq_weightedLapMatrix (Γ : SerreGraph.{u, v}) [Fintype Γ.V]
    [DecidableEq Γ.V] [Finite Γ.E] (R : Type*) [Ring R] :
    Γ.combLaplacianMatrix R = SimpleGraph.weightedLapMatrix Γ.simpleSupport
      (fun u v ↦ if u = v then 0 else (Γ.dartCountBetween u v : R)) := by
  let _ : DecidableRel Γ.simpleSupport.Adj := Classical.decRel _
  ext u v; by_cases huv : u = v
  · subst huv
    rw [Γ.combLaplacianMatrix_apply_same R u, SimpleGraph.weightedLapMatrix_apply_same,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ u),
      show (if Γ.simpleSupport.Adj u u then
          if u = u then (0 : R) else (Γ.dartCountBetween u u : R) else 0) = 0 by simp, zero_add]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hku : k ≠ u := Finset.ne_of_mem_erase hk
    rw [Γ.dartCountBetween_comm u k]; by_cases hpos : 0 < Γ.dartCountBetween k u
    · have hadj := (Γ.simpleSupport_adj_iff_dartCountBetween_pos k u).mpr ⟨hku, hpos⟩
      simp only [hadj, hku, ↓reduceIte]
    · have hnadj : ¬ Γ.simpleSupport.Adj k u := fun hadj ↦
        hpos ((Γ.simpleSupport_adj_iff_dartCountBetween_pos k u).mp hadj).2
      simp only [Nat.eq_zero_of_not_pos hpos, hnadj, ↓reduceIte, Nat.cast_zero]
  · rw [Γ.combLaplacianMatrix_apply_of_ne R huv, SimpleGraph.weightedLapMatrix_apply_of_ne _ _ huv]
    by_cases hpos : 0 < Γ.dartCountBetween u v
    · have hadj := (Γ.simpleSupport_adj_iff_dartCountBetween_pos u v).mpr ⟨huv, hpos⟩
      simp only [hadj, huv, ↓reduceIte]
    · have hnadj : ¬ Γ.simpleSupport.Adj u v := fun hadj ↦
        hpos ((Γ.simpleSupport_adj_iff_dartCountBetween_pos u v).mp hadj).2
      simp only [Nat.eq_zero_of_not_pos hpos, hnadj, ↓reduceIte, Nat.cast_zero, neg_zero]

/-- Unconditional-weight form of `combLaplacianMatrix_eq_weightedLapMatrix`. -/
theorem combLaplacianMatrix_eq_weightedLapMatrix_dartCountBetween (Γ : SerreGraph.{u, v})
    [Fintype Γ.V] [DecidableEq Γ.V] [Finite Γ.E] (R : Type*) [Ring R] :
    Γ.combLaplacianMatrix R =
      SimpleGraph.weightedLapMatrix Γ.simpleSupport (fun u v ↦ (Γ.dartCountBetween u v : R)) := by
  let _ : DecidableRel Γ.simpleSupport.Adj := Classical.decRel _
  rw [Γ.combLaplacianMatrix_eq_weightedLapMatrix R]; ext u v; by_cases huv : u = v
  · subst huv
    rw [SimpleGraph.weightedLapMatrix_apply_same, SimpleGraph.weightedLapMatrix_apply_same]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hadj : Γ.simpleSupport.Adj k u
    · simp only [hadj, hadj.ne, ↓reduceIte]
    · simp only [hadj, ↓reduceIte]
  · rw [SimpleGraph.weightedLapMatrix_apply_of_ne _ _ huv,
      SimpleGraph.weightedLapMatrix_apply_of_ne _ _ huv]; simp only [huv, ↓reduceIte]

/-! ### 2. Fiber Decomposition and Kirchhoff's Matrix-Tree Theorem -/

/-- No two distinct parallel geometric edges belong to the same Serre spanning tree. -/
theorem SpanningTree.edge_eq_of_edgeEnds_eq {Γ : SerreGraph.{u, v}} (T : Γ.SpanningTree)
    {e₁ e₂ : Γ.E} (he₁ : e₁ ∈ T.darts) (he₂ : e₂ ∈ T.darts)
    (hends : Γ.edgeEnds (Γ.edge e₁) = Γ.edgeEnds (Γ.edge e₂)) : Γ.edge e₁ = Γ.edge e₂ := by
  have sameDir : ∀ {d₁ d₂ : Γ.E}, d₁ ∈ T.darts → d₂ ∈ T.darts →
      Γ.src d₁ = Γ.src d₂ → Γ.tgt d₁ = Γ.tgt d₂ → d₁ = d₂ := fun hd₁ hd₂ hs ht ↦ by
    let f : Quiver.Hom (Γ.src _) (Γ.tgt _) := ⟨_, hs.symm, ht.symm⟩
    have hf := T.eq_path (Path.isReduced_toPath Γ f) (by simpa [f] using hd₂)
    simpa [f] using (congrArg (Path.darts Γ) (hf.trans (T.path_src_tgt hd₁))).symm
  rw [edgeEnds_edge, edgeEnds_edge, Sym2.eq_iff] at hends
  rcases hends with ⟨hs, ht⟩ | ⟨hs, ht⟩
  · exact congrArg Γ.edge (sameDir he₁ he₂ hs ht)
  · rw [sameDir he₁ (T.rev_mem e₂ he₂) (hs.trans (Γ.src_rev e₂).symm)
      (ht.trans (Γ.tgt_rev e₂).symm), Γ.edge_rev]

/-- The underlying simple graph on `Γ.V` of a Serre spanning tree `T : Γ.SpanningTree`. -/
def SpanningTree.toSimpleGraph {Γ : SerreGraph.{u, v}} (T : Γ.SpanningTree) : SimpleGraph Γ.V where
  Adj a b := ∃ d ∈ T.darts, Γ.src d = a ∧ Γ.tgt d = b
  symm := ⟨fun _ _ ⟨d, hd, hs, ht⟩ ↦
    ⟨Γ.rev d, T.rev_mem d hd, (Γ.src_rev d).trans ht, (Γ.tgt_rev d).trans hs⟩⟩
  loopless := ⟨fun _ ⟨_, hd, hs, ht⟩ ↦ T.src_ne_tgt hd (hs.trans ht.symm)⟩

@[simp, grind =] theorem SpanningTree.toSimpleGraph_adj {Γ : SerreGraph.{u, v}}
    (T : Γ.SpanningTree) (a b : Γ.V) :
    T.toSimpleGraph.Adj a b ↔ ∃ d ∈ T.darts, Γ.src d = a ∧ Γ.tgt d = b := Iff.rfl

/-- `T.toSimpleGraph` is a spanning subgraph of `Γ.simpleSupport`. -/
theorem SpanningTree.toSimpleGraph_le_simpleSupport {Γ : SerreGraph.{u, v}}
    (T : Γ.SpanningTree) : T.toSimpleGraph ≤ Γ.simpleSupport :=
  fun _ _ ⟨d, hd, hs, ht⟩ ↦ ⟨hs ▸ ht ▸ T.src_ne_tgt hd, d, hs, ht⟩

private noncomputable def liftSimpleTreeWalk {Γ : SerreGraph.{u, v}} (T : Γ.SpanningTree) :
    ∀ {a b : Γ.V}, T.toSimpleGraph.Walk a b → Γ.Path a b
  | _, _, .nil => .nil
  | a, _, @SimpleGraph.Walk.cons _ _ _ y _ hab w =>
      Quiver.Path.comp
        (Quiver.Hom.toPath (⟨hab.choose, hab.choose_spec.2.1, hab.choose_spec.2.2⟩ : a ⟶ y))
        (liftSimpleTreeWalk T w)

private lemma liftSimpleTreeWalk_props {Γ : SerreGraph.{u, v}} (T : Γ.SpanningTree)
    {a b : Γ.V} (w : T.toSimpleGraph.Walk a b) :
    (∀ d ∈ Path.darts Γ (liftSimpleTreeWalk T w), d ∈ T.darts) ∧
    (Path.darts Γ (liftSimpleTreeWalk T w)).map (fun d ↦ s(Γ.src d, Γ.tgt d)) = w.edges ∧
    (liftSimpleTreeWalk T w).length = w.length := by
  induction w with
  | nil => simp [liftSimpleTreeWalk]
  | @cons x y z hab w ih =>
    let f : x ⟶ y := ⟨hab.choose, hab.choose_spec.2.1, hab.choose_spec.2.2⟩
    simp only [liftSimpleTreeWalk, Path.darts_comp, Path.darts_toPath, List.singleton_append,
      List.mem_cons, List.map_cons, SimpleGraph.Walk.edges_cons, Quiver.Path.length_comp,
      SimpleGraph.Walk.length_cons]
    have h1 : f.toPath.length = 1 := by
      rw [← Path.length_darts, Path.darts_toPath, List.length_singleton]
    exact ⟨by rintro d (rfl | hd); exacts [hab.choose_spec.1, ih.1 d hd],
      by rw [hab.choose_spec.2.1, hab.choose_spec.2.2, ih.2.1], by rw [h1, ih.2.2, add_comm]⟩

private lemma isChain_not_rev_of_nodup_ends {Γ : SerreGraph.{u, v}} :
    ∀ L : List Γ.E, (L.map fun d ↦ s(Γ.src d, Γ.tgt d)).Nodup →
      L.IsChain (fun d₁ d₂ ↦ d₂ ≠ Γ.rev d₁)
  | [], _ => List.isChain_nil
  | [_], _ => List.isChain_singleton _
  | d₁ :: d₂ :: rest, hnd => by
    rw [List.map_cons, List.map_cons, List.nodup_cons] at hnd
    refine List.isChain_cons_cons.mpr ⟨fun h ↦ ?_, isChain_not_rev_of_nodup_ends (d₂ :: rest) hnd.2⟩
    subst h
    exact hnd.1 (List.mem_cons.mpr (Or.inl (by rw [Γ.src_rev, Γ.tgt_rev]; exact Sym2.eq_swap)))

/-- For every Serre spanning tree `T : Γ.SpanningTree`, `T.toSimpleGraph` is a simple tree. -/
theorem SpanningTree.isTree_toSimpleGraph {Γ : SerreGraph.{u, v}} (T : Γ.SpanningTree) :
    T.toSimpleGraph.IsTree := by
  refine ⟨?_, SimpleGraph.isAcyclic_iff_forall_not_isCycle.mpr fun u c hc ↦ ?_⟩
  · have _ : Nonempty Γ.V := ((Γ.restrict T.darts T.rev_mem).connected_iff.mp T.isTree.connected).1
    have reachOfPath : ∀ {x y : Γ.V} (p : Γ.Path x y),
        (∀ d ∈ Path.darts Γ p, d ∈ T.darts) → T.toSimpleGraph.Reachable x y := by
      intro x y p hp; induction p with
      | nil => exact SimpleGraph.Reachable.rfl
      | cons p f ih =>
        exact (ih fun d hd ↦ hp d (by simp [hd])).trans
          (SimpleGraph.Adj.reachable ⟨f.1, hp f.1 (by simp), f.2.1, f.2.2⟩)
    exact ⟨fun a b ↦ reachOfPath (T.path a b) fun _ ↦ T.mem_of_mem_darts_path⟩
  · obtain ⟨hmem, hmap, hlen⟩ := liftSimpleTreeWalk_props T c
    have hred := (Path.isReduced_iff_isChain Γ _).mpr
      (isChain_not_rev_of_nodup_ends _ (hmap.symm ▸ hc.edges_nodup))
    have hnil := ((Γ.isAcyclic_restrict_iff T.darts T.rev_mem).mp T.isTree.isAcyclic) u _ hred hmem
    have hc0 : c.length = 0 := by rw [← hlen, hnil]; rfl
    cases c with | nil => exact hc.ne_nil rfl | cons _ _ => simp at hc0

/-- Bundled `Γ.simpleSupport.SpanningTree` underlying `T : Γ.SpanningTree`. -/
def SpanningTree.toSimpleSpanningTree {Γ : SerreGraph.{u, v}} (T : Γ.SpanningTree) :
    Γ.simpleSupport.SpanningTree :=
  ⟨T.toSimpleGraph, T.toSimpleGraph_le_simpleSupport, T.isTree_toSimpleGraph⟩

/-- Above each `e ∈ T.toSimpleGraph.edgeSet` of `T`, there is a unique geometric edge in `T`. -/
theorem SpanningTree.existsUnique_edge_of_mem_edgeSet {Γ : SerreGraph.{u, v}}
    (T : Γ.SpanningTree) {e : Sym2 Γ.V} (he : e ∈ T.toSimpleGraph.edgeSet) :
    ∃! q : Γ.Edge, (∃ d ∈ T.darts, Γ.edge d = q) ∧ Γ.edgeEnds q = e := by
  induction e using Sym2.ind with | _ a b =>
    rw [SimpleGraph.mem_edgeSet] at he; obtain ⟨d, hd, hs, ht⟩ := he
    refine ⟨Γ.edge d, ⟨⟨d, hd, rfl⟩, by rw [edgeEnds_edge, hs, ht]⟩, ?_⟩
    rintro q ⟨⟨d', hd', rfl⟩, hq⟩
    exact T.edge_eq_of_edgeEnds_eq hd' hd (by rw [hq, edgeEnds_edge, hs, ht])

/-- The unique geometric edge of `Γ` carried by `T` above `e : T.toSimpleGraph.edgeSet`. -/
noncomputable def SpanningTree.edgeAbove {Γ : SerreGraph.{u, v}} (T : Γ.SpanningTree)
    (e : T.toSimpleGraph.edgeSet) : {q : Γ.Edge // Γ.edgeEnds q = e.1} :=
  ⟨(T.existsUnique_edge_of_mem_edgeSet e.2).choose,
    (T.existsUnique_edge_of_mem_edgeSet e.2).choose_spec.1.2⟩

/-- `T.edgeAbove e` is represented by a dart in `T.darts`. -/
theorem SpanningTree.edgeAbove_mem {Γ : SerreGraph.{u, v}} (T : Γ.SpanningTree)
    (e : T.toSimpleGraph.edgeSet) : ∃ d ∈ T.darts, Γ.edge d = (T.edgeAbove e).1 :=
  (T.existsUnique_edge_of_mem_edgeSet e.2).choose_spec.1.1

/-- Uniqueness characterization of `T.edgeAbove e`. -/
theorem SpanningTree.edgeAbove_eq_iff {Γ : SerreGraph.{u, v}} (T : Γ.SpanningTree)
    (e : T.toSimpleGraph.edgeSet) (q : Γ.Edge) :
    (T.edgeAbove e).1 = q ↔ (∃ d ∈ T.darts, Γ.edge d = q) ∧ Γ.edgeEnds q = e.1 :=
  ⟨fun h ↦ h ▸ ⟨T.edgeAbove_mem e, (T.edgeAbove e).2⟩,
    fun hq ↦ ((T.existsUnique_edge_of_mem_edgeSet e.2).choose_spec.2 q hq).symm⟩

private def pathToSimpleWalk {Γ : SerreGraph.{u, v}} {H : SimpleGraph Γ.V} {S : Set Γ.E}
    (hS : ∀ d ∈ S, H.Adj (Γ.src d) (Γ.tgt d)) :
    ∀ {a b : Γ.V} (p : Γ.Path a b), (∀ d ∈ Path.darts Γ p, d ∈ S) → H.Walk a b
  | _, _, .nil, _ => .nil
  | _, c, @Quiver.Path.cons _ _ _ b _ p f, hp =>
    have hadj : H.Adj b c := by have h0 := hS f.1 (hp f.1 (by simp)); rwa [f.2.1, f.2.2] at h0
    (pathToSimpleWalk hS p fun d hd ↦ hp d (by simp [hd])).append (SimpleGraph.Walk.cons hadj .nil)

private lemma pathToSimpleWalk_edges {Γ : SerreGraph.{u, v}} {H : SimpleGraph Γ.V} {S : Set Γ.E}
    (hS : ∀ d ∈ S, H.Adj (Γ.src d) (Γ.tgt d)) {a b : Γ.V} (p : Γ.Path a b)
    (hp : ∀ d ∈ Path.darts Γ p, d ∈ S) :
    (pathToSimpleWalk hS p hp).edges = (Path.darts Γ p).map (fun d ↦ s(Γ.src d, Γ.tgt d)) ∧
    (pathToSimpleWalk hS p hp).length = p.length := by
  induction p with
  | nil => simp [pathToSimpleWalk]
  | @cons x y p f ih =>
    have hp' : ∀ d ∈ Path.darts Γ p, d ∈ S := fun d hd ↦ hp d (by simp [hd])
    simp only [pathToSimpleWalk, SimpleGraph.Walk.edges_append, SimpleGraph.Walk.edges_cons,
      SimpleGraph.Walk.edges_nil, Path.darts_cons, List.map_append, List.map_singleton,
      SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil,
      Quiver.Path.length_cons]
    rw [(ih hp').1, (ih hp').2, f.2.1, f.2.2]; exact ⟨rfl, rfl⟩

private lemma isChain_ends_of_isReduced_section {Γ : SerreGraph.{u, v}}
    {T_sim : Γ.simpleSupport.SpanningTree}
    (σ : (e : T_sim.toSimpleGraph.edgeSet) → {q : Γ.Edge // Γ.edgeEnds q = e.1})
    (hadjS : ∀ d : Γ.E, (∃ e : T_sim.toSimpleGraph.edgeSet, Γ.edge d = (σ e).1) →
      T_sim.toSimpleGraph.Adj (Γ.src d) (Γ.tgt d)) :
    ∀ {a b : Γ.V} (p : Γ.Path a b), Path.IsReduced Γ p →
      (∀ d ∈ Path.darts Γ p, ∃ e : T_sim.toSimpleGraph.edgeSet, Γ.edge d = (σ e).1) →
      List.IsChain (· ≠ ·) ((Path.darts Γ p).map fun d ↦ s(Γ.src d, Γ.tgt d)) := by
  intro a b p hp hpS; induction p with
  | nil => simp
  | @cons y z q f ih =>
    cases q with
    | nil => simp
    | @cons x _ r g =>
      obtain ⟨hred_prev, hne_rev⟩ := (Path.isReduced_cons_cons Γ r g f).mp hp
      have hpS_prev : ∀ d ∈ Path.darts Γ (r.cons g),
          ∃ e : T_sim.toSimpleGraph.edgeSet, Γ.edge d = (σ e).1 :=
        fun d hd ↦ hpS d (by rw [Path.darts_cons, List.mem_append]; exact Or.inl hd)
      rw [Path.darts_cons Γ (r.cons g) f, List.map_append, List.map_singleton, List.isChain_append]
      refine ⟨ih hred_prev hpS_prev, List.isChain_singleton _, fun s₁ hs₁ s₂ hs₂ hends ↦ ?_⟩
      rw [Path.darts_cons Γ r g, List.map_append, List.map_singleton] at hs₁
      simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or, Option.mem_def,
        Option.some.injEq, List.head?_cons] at hs₁ hs₂; subst hs₁; subst hs₂
      obtain ⟨e₁, he₁⟩ := hpS g.1 (by simp); obtain ⟨e₂, he₂⟩ := hpS f.1 (by simp)
      have he₁₂ : e₁ = e₂ := Subtype.ext <| by
        rw [← (σ e₁).2, ← he₁, edgeEnds_edge, hends, ← edgeEnds_edge, he₂, (σ e₂).2]
      rcases (Γ.edge_eq_iff g.1 f.1).mp (he₁.trans (he₁₂ ▸ he₂.symm)) with hsame | hrev_eq
      · exact (hadjS g.1 ⟨e₁, he₁⟩).ne ((congrArg Γ.src hsame).trans (f.2.1.trans g.2.2.symm))
      · exact hne_rev (by rw [hrev_eq, Γ.rev_rev])

/-- Choosing one geometric edge `σ e` of `Γ` above each edge `e` of `T_sim` gives a Serre
spanning tree of `Γ`. -/
def spanningTreeOfSimple (Γ : SerreGraph.{u, v}) (T_sim : Γ.simpleSupport.SpanningTree)
    (σ : (e : T_sim.toSimpleGraph.edgeSet) → {q : Γ.Edge // Γ.edgeEnds q = e.1}) :
    Γ.SpanningTree :=
  let S : Set Γ.E := {d : Γ.E | ∃ e : T_sim.toSimpleGraph.edgeSet, Γ.edge d = (σ e).1}
  have hrev : ∀ d ∈ S, Γ.rev d ∈ S := fun d ⟨e, he⟩ ↦ ⟨e, (Γ.edge_rev d).trans he⟩
  have hadjS : ∀ d ∈ S, T_sim.toSimpleGraph.Adj (Γ.src d) (Γ.tgt d) := fun d ⟨e, hd⟩ ↦ by
    have hmem : s(Γ.src d, Γ.tgt d) ∈ T_sim.toSimpleGraph.edgeSet := by
      rw [← edgeEnds_edge, hd, (σ e).2]; exact e.2
    rwa [SimpleGraph.mem_edgeSet] at hmem
  have hconn : (Γ.restrict S hrev).Connected := by
    refine (connected_iff _).mpr
      ⟨T_sim.nonempty, (Γ.preconnected_restrict_iff S hrev).mpr fun a b ↦ ?_⟩
    obtain ⟨w⟩ := T_sim.isTree.connected a b; induction w with
    | nil => exact ⟨.nil, by simp⟩
    | @cons x y z hxy _ ih =>
      obtain ⟨q, hq⟩ := ih
      let e : T_sim.toSimpleGraph.edgeSet := ⟨s(x, y), by rwa [SimpleGraph.mem_edgeSet]⟩
      obtain ⟨f, hf⟩ := Γ.exists_hom_of_toGraph_isLink ((Γ.toGraph_isLink _ x y).mpr (σ e).2)
      refine ⟨f.toPath.comp q, ?_⟩
      simp only [Path.darts_comp, Path.darts_toPath, List.singleton_append, List.mem_cons]
      rintro d (rfl | hd); exacts [⟨e, hf⟩, hq d hd]
  have hacyc : (Γ.restrict S hrev).IsAcyclic := by
    rw [Γ.isAcyclic_restrict_iff S hrev]; intro u p hp hpS
    obtain ⟨hedges, hlen⟩ := pathToSimpleWalk_edges hadjS p hpS
    have hw_path : (pathToSimpleWalk hadjS p hpS).IsPath :=
      (T_sim.isTree.isAcyclic.isPath_iff_isChain _).mpr
        (hedges ▸ isChain_ends_of_isReduced_section σ hadjS p hp hpS)
    have hw_eq : (⟨pathToSimpleWalk hadjS p hpS, hw_path⟩ : T_sim.toSimpleGraph.Path u u) =
        ⟨SimpleGraph.Walk.nil, SimpleGraph.Walk.IsPath.nil⟩ :=
      (T_sim.isTree.isAcyclic.subsingleton_path u u).elim _ _
    have hw_nil : pathToSimpleWalk hadjS p hpS = SimpleGraph.Walk.nil := congrArg Subtype.val hw_eq
    exact Quiver.Path.eq_nil_of_length_zero p (by rw [← hlen, hw_nil]; rfl)
  ⟨S, hrev, (isTree_iff _).mpr ⟨hconn, hacyc⟩⟩

@[simp, grind =] theorem mem_spanningTreeOfSimple_darts (Γ : SerreGraph.{u, v})
    (T_sim : Γ.simpleSupport.SpanningTree)
    (σ : (e : T_sim.toSimpleGraph.edgeSet) → {q : Γ.Edge // Γ.edgeEnds q = e.1}) (d : Γ.E) :
    d ∈ (Γ.spanningTreeOfSimple T_sim σ).darts ↔
      ∃ e : T_sim.toSimpleGraph.edgeSet, Γ.edge d = (σ e).1 := Iff.rfl

private lemma subtype_val_eq_of_heq {α : Type*} {s₁ s₂ : Set α} (hs : s₁ = s₂)
    {x : s₁} {y : s₂} (h : HEq x y) : x.1 = y.1 := by subst hs; cases h; rfl

private lemma subtype_heq_of_val_eq {α : Type*} {p q : α → Prop} (hpq : p = q)
    {x : Subtype p} {y : Subtype q} (h : x.1 = y.1) : HEq x y := by
  subst hpq; cases Subtype.ext h; rfl

private lemma spanningTreeOfSimple_edgeAbove_eq {Γ : SerreGraph.{u, v}}
    (T_sim : Γ.simpleSupport.SpanningTree)
    (σ : (e : T_sim.toSimpleGraph.edgeSet) → {q : Γ.Edge // Γ.edgeEnds q = e.1})
    (e₁ : (Γ.spanningTreeOfSimple T_sim σ).toSimpleGraph.edgeSet)
    (e₂ : T_sim.toSimpleGraph.edgeSet) (he_val : e₁.1 = e₂.1) :
    ((Γ.spanningTreeOfSimple T_sim σ).edgeAbove e₁).1 = (σ e₂).1 := by
  rw [SpanningTree.edgeAbove_eq_iff]; refine ⟨?_, (σ e₂).2.trans he_val.symm⟩
  rcases e₂ with ⟨e_val, he₂⟩; induction e_val using Sym2.ind with | _ a b =>
    obtain ⟨f, hf⟩ := Γ.exists_hom_of_toGraph_isLink
      ((Γ.toGraph_isLink _ a b).mpr (σ ⟨s(a, b), he₂⟩).2)
    exact ⟨f.1, (Γ.mem_spanningTreeOfSimple_darts T_sim σ f.1).mpr ⟨⟨s(a, b), he₂⟩, hf⟩, hf⟩

/-- **Set-indexed fiber decomposition of `Γ.SpanningTree`** (no finiteness hypotheses). -/
noncomputable def spanningTreeFiberEquivSet (Γ : SerreGraph.{u, v}) :
    Γ.SpanningTree ≃ (T_sim : Γ.simpleSupport.SpanningTree) ×
      ((e : T_sim.toSimpleGraph.edgeSet) → {q : Γ.Edge // Γ.edgeEnds q = e.1}) where
  toFun T := ⟨T.toSimpleSpanningTree, T.edgeAbove⟩
  invFun p := Γ.spanningTreeOfSimple p.1 p.2
  left_inv T := by
    ext d; rw [mem_spanningTreeOfSimple_darts]; refine ⟨?_, fun hd ↦ ?_⟩
    · rintro ⟨e, hd⟩; obtain ⟨d₀, hd₀, h₀⟩ := T.edgeAbove_mem e
      rcases (Γ.edge_eq_iff d d₀).mp (hd.trans h₀.symm) with rfl | rfl
      exacts [hd₀, T.rev_mem d₀ hd₀]
    · have hmem : s(Γ.src d, Γ.tgt d) ∈ T.toSimpleGraph.edgeSet := by
        rw [SimpleGraph.mem_edgeSet]; exact ⟨d, hd, rfl, rfl⟩
      let e : T.toSimpleGraph.edgeSet := ⟨s(Γ.src d, Γ.tgt d), hmem⟩
      exact ⟨e, ((T.edgeAbove_eq_iff e (Γ.edge d)).mpr ⟨⟨d, hd, rfl⟩, edgeEnds_edge Γ d⟩).symm⟩
  right_inv := fun ⟨T_sim, σ⟩ ↦ by
    dsimp only; let T := Γ.spanningTreeOfSimple T_sim σ
    have hGraph : T.toSimpleGraph = T_sim.toSimpleGraph := by
      ext a b; rw [SpanningTree.toSimpleGraph_adj]; refine ⟨?_, fun hab ↦ ?_⟩
      · rintro ⟨d, hd, hs, ht⟩; obtain ⟨e, he⟩ := (Γ.mem_spanningTreeOfSimple_darts T_sim σ d).mp hd
        have hmem : s(a, b) ∈ T_sim.toSimpleGraph.edgeSet := by
          rw [← hs, ← ht, ← edgeEnds_edge, he, (σ e).2]; exact e.2
        rwa [SimpleGraph.mem_edgeSet] at hmem
      · have hmem : s(a, b) ∈ T_sim.toSimpleGraph.edgeSet := by rwa [SimpleGraph.mem_edgeSet]
        let e : T_sim.toSimpleGraph.edgeSet := ⟨s(a, b), hmem⟩
        obtain ⟨f, hf⟩ := Γ.exists_hom_of_toGraph_isLink ((Γ.toGraph_isLink _ a b).mpr (σ e).2)
        exact ⟨f.1, (Γ.mem_spanningTreeOfSimple_darts T_sim σ f.1).mpr ⟨e, hf⟩, f.2.1, f.2.2⟩
    refine Sigma.ext (SimpleGraph.SpanningTree.ext hGraph) (Function.hfunext
      (congrArg (fun S : SimpleGraph Γ.V ↦ ↥S.edgeSet) hGraph) fun e₁ e₂ he ↦ ?_)
    have he_val : e₁.1 = e₂.1 := subtype_val_eq_of_heq (congrArg SimpleGraph.edgeSet hGraph) he
    exact subtype_heq_of_val_eq (by rw [he_val])
      (spanningTreeOfSimple_edgeAbove_eq T_sim σ e₁ e₂ he_val)

/-- **`edgeFinsetClassical`-indexed fiber decomposition of `Γ.SpanningTree`** on finite vertices. -/
noncomputable def spanningTreeFiberEquiv (Γ : SerreGraph.{u, v}) [Fintype Γ.V] :
    Γ.SpanningTree ≃ (T_sim : Γ.simpleSupport.SpanningTree) ×
      ((e : T_sim.toSimpleGraph.edgeFinsetClassical) → {q : Γ.Edge // Γ.edgeEnds q = e.1}) :=
  (Γ.spanningTreeFiberEquivSet).trans <| Equiv.sigmaCongrRight fun T_sim ↦
    ⟨fun f e ↦ f ⟨e.1, (SimpleGraph.mem_edgeFinsetClassical T_sim.toSimpleGraph e.1).mp e.2⟩,
     fun f e ↦ f ⟨e.1, (SimpleGraph.mem_edgeFinsetClassical T_sim.toSimpleGraph e.1).mpr e.2⟩,
     fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- **Multiplicity-product formula for `spanningTreeCount`** on a finite Serre multigraph `Γ`. -/
theorem spanningTreeCount_eq_sum_simpleSupport (Γ : SerreGraph.{u, v}) [Fintype Γ.V]
    [Finite Γ.E] :
    Γ.spanningTreeCount = ∑ T_sim : Γ.simpleSupport.SpanningTree,
      ∏ e ∈ T_sim.toSimpleGraph.edgeFinsetClassical,
        SimpleGraph.sym2Weight (fun x y ↦ Γ.dartCountBetween x y) e := by
  classical
  have _ : Finite Γ.Edge := Finite.of_surjective Γ.edge Γ.edge_surjective
  let _ : ∀ (e : Sym2 Γ.V), Fintype {q : Γ.Edge // Γ.edgeEnds q = e} := fun _ ↦ Fintype.ofFinite _
  let _ : Fintype Γ.SpanningTree := Fintype.ofFinite _
  rw [spanningTreeCount_def, Nat.card_congr Γ.spanningTreeFiberEquiv, Nat.card_eq_fintype_card,
    Fintype.card_sigma]
  refine Finset.sum_congr rfl fun T_sim _ ↦ ?_
  rw [Fintype.card_pi, ← Finset.prod_coe_sort T_sim.toSimpleGraph.edgeFinsetClassical]
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  have he : e.1 ∈ T_sim.toSimpleGraph.edgeSet :=
    (SimpleGraph.mem_edgeFinsetClassical _ _).mp e.2
  rcases e with ⟨e_val, _⟩; induction e_val using Sym2.ind with | _ x y =>
    rw [SimpleGraph.mem_edgeSet] at he
    rw [← Nat.card_eq_fintype_card, ← Γ.dartCountBetween_eq_card_edges_of_ne he.ne,
      SimpleGraph.sym2Weight_mk_of_symm (Γ.dartCountBetween_comm) x y]

/-- **Kirchhoff's Matrix-Tree Theorem for Serre Multigraphs (Adjugate Cofactor Form)**: over any
commutative ring `R`, every entry `(Γ.combLaplacianMatrix R).adjugate u v` equals
`(Γ.spanningTreeCount : R)`. -/
theorem adjugate_combLaplacianMatrix_eq_spanningTreeCount (Γ : SerreGraph.{u, v}) [Fintype Γ.V]
    [DecidableEq Γ.V] [Finite Γ.E] (R : Type*) [CommRing R] (u v : Γ.V) :
    (Γ.combLaplacianMatrix R).adjugate u v = (Γ.spanningTreeCount : R) := by
  have hw : ∀ x y : Γ.V, (Γ.dartCountBetween x y : R) = (Γ.dartCountBetween y x : R) :=
    fun x y ↦ congrArg Nat.cast (Γ.dartCountBetween_comm x y)
  rw [Γ.combLaplacianMatrix_eq_weightedLapMatrix_dartCountBetween R,
    SimpleGraph.adjugate_weightedLapMatrix_eq_sum_spanningTree Γ.simpleSupport hw u v,
    Γ.spanningTreeCount_eq_sum_simpleSupport, Nat.cast_sum]
  exact Finset.sum_congr rfl fun T_sim _ ↦ by
    rw [Nat.cast_prod]; exact Finset.prod_congr rfl fun _ _ ↦ rfl

private lemma det_submatrix_ne_eq_adjugate_self {V R : Type*} [Fintype V] [DecidableEq V]
    [CommRing R] (M : Matrix V V R) (v₀ : V) :
    (M.submatrix (Subtype.val : {v : V // v ≠ v₀} → V) Subtype.val).det = M.adjugate v₀ v₀ := by
  let n := Fintype.card {v : V // v ≠ v₀}
  let φ : Fin n ≃ {v : V // v ≠ v₀} := (Fintype.equivFin {v : V // v ≠ v₀}).symm
  let e : Fin n.succ ≃ V :=
    ⟨Fin.cases v₀ (fun i ↦ (φ i).1), fun v ↦ if hv : v = v₀ then 0 else (φ.symm ⟨v, hv⟩).succ,
     fun k ↦ Fin.cases (by simp) (fun i ↦ by simp [(φ i).2]) k,
     fun v ↦ by by_cases hv : v = v₀ <;> simp [hv]⟩
  have hadj : M.adjugate v₀ v₀ = (M.submatrix e e).adjugate 0 0 := by
    simpa [e] using (congrFun (congrFun (Matrix.adjugate_submatrix_equiv_self e M) 0) 0).symm
  have hsub : (M.submatrix e e).submatrix (Fin.succAbove 0) (Fin.succAbove 0) =
      (M.submatrix (Subtype.val : {v : V // v ≠ v₀} → V) Subtype.val).submatrix φ φ := by
    ext i j; simp [e]
  rw [hadj, Matrix.adjugate_fin_succ_eq_det_submatrix, hsub, Matrix.det_submatrix_equiv_self φ]
  simp

/-- **Kirchhoff's Matrix-Tree Theorem for Serre Multigraphs (Deleted Principal Minor Form)**: over
any commutative ring `R` and for any root vertex `v₀ : Γ.V`, the determinant of the principal minor
deleting row and column `v₀` of `Γ.combLaplacianMatrix R` equals `(Γ.spanningTreeCount : R)`. -/
theorem det_submatrix_combLaplacianMatrix_eq_spanningTreeCount (Γ : SerreGraph.{u, v}) [Fintype Γ.V]
    [DecidableEq Γ.V] [Finite Γ.E] (R : Type*) [CommRing R] (v₀ : Γ.V) :
    ((Γ.combLaplacianMatrix R).submatrix
      (Subtype.val : {v : Γ.V // v ≠ v₀} → Γ.V) Subtype.val).det =
      (Γ.spanningTreeCount : R) := by
  rw [det_submatrix_ne_eq_adjugate_self,
    Γ.adjugate_combLaplacianMatrix_eq_spanningTreeCount R v₀ v₀]

end SpanningTreeCount

/-! ### 3. Canonical Multigraph Benchmarks (`rose`, `point`, `segment`, `parallelDipole`) -/

section Benchmarks

/-- Every bouquet `rose α` has `spanningTreeCount = 1`, regardless of the loop-petal type `α`. -/
@[simp, grind =] theorem spanningTreeCount_rose (α : Type w) : (rose α).spanningTreeCount = 1 :=
  Nat.card_unique

/-- The single-vertex edgeless Serre graph `noEdge PUnit` has `spanningTreeCount = 1`. -/
@[simp, grind =] theorem spanningTreeCount_point : (noEdge.{u, v} PUnit).spanningTreeCount = 1 :=
  single_vertex_isTree.spanningTreeCount_eq_one

/-- The two-vertex single-edge Serre graph `segment` has `spanningTreeCount = 1`. -/
@[simp, grind =] theorem spanningTreeCount_segment : segment.spanningTreeCount = 1 :=
  segment_isTree.spanningTreeCount_eq_one

/-- The two-vertex loopless dipole Serre multigraph on `Bool` with `α`-indexed parallel edges. -/
def parallelDipole (α : Type w) : SerreGraph.{0, w} where
  V := Bool; E := α × Bool; src e := e.2; rev e := (e.1, !e.2)
  rev_rev := fun ⟨_, b⟩ ↦ by cases b <;> rfl
  rev_ne := fun ⟨_, b⟩ h ↦ by cases b <;> simp at h

@[simp, grind =] theorem parallelDipole_src (α : Type w) (e : α × Bool) :
    (parallelDipole α).src e = e.2 := rfl

@[simp, grind =] theorem parallelDipole_rev (α : Type w) (e : α × Bool) :
    (parallelDipole α).rev e = (e.1, !e.2) := rfl

@[simp, grind =] theorem parallelDipole_tgt (α : Type w) (e : α × Bool) :
    (parallelDipole α).tgt e = !e.2 := rfl

/-- Finiteness of `(parallelDipole α).V`. -/
instance instFiniteParallelDipoleV (α : Type w) : Finite (parallelDipole α).V :=
  inferInstanceAs (Finite Bool)

/-- `Fintype` instance on `(parallelDipole α).V`. -/
instance instFintypeParallelDipoleV (α : Type w) : Fintype (parallelDipole α).V :=
  inferInstanceAs (Fintype Bool)

/-- `DecidableEq` instance on `(parallelDipole α).V`. -/
instance instDecidableEqParallelDipoleV (α : Type w) : DecidableEq (parallelDipole α).V :=
  inferInstanceAs (DecidableEq Bool)

/-- Finiteness of `(parallelDipole α).E` when `α` is finite. -/
instance instFiniteParallelDipoleE (α : Type w) [Finite α] : Finite (parallelDipole α).E :=
  inferInstanceAs (Finite (α × Bool))

/-- `parallelDipole α` is loopless (`dartCountBetween u u = 0`). -/
@[simp, grind =] theorem dartCountBetween_parallelDipole_self (α : Type w)
    (u : (parallelDipole α).V) : (parallelDipole α).dartCountBetween u u = 0 := by
  rw [dartCountBetween_def]
  exact @Nat.card_of_isEmpty _ ⟨fun ⟨e, hs, ht⟩ ↦ Bool.not_ne_self e.2 (ht.trans hs.symm)⟩

/-- Between distinct vertices `u ≠ v` in `parallelDipole α`, `dartCountBetween u v = Nat.card α`. -/
theorem dartCountBetween_parallelDipole_of_ne (α : Type w) {u v : (parallelDipole α).V}
    (huv : u ≠ v) : (parallelDipole α).dartCountBetween u v = Nat.card α := by
  rw [dartCountBetween_def]
  have hvu : ∀ a : α, (parallelDipole α).tgt (a, u) = v := fun _ ↦ by
    change (!(u : Bool)) = (v : Bool); cases u <;> cases v <;> first | exact absurd rfl huv | rfl
  exact Nat.card_congr ⟨fun e ↦ e.1.1, fun a ↦ ⟨(a, u), rfl, hvu a⟩,
    fun ⟨⟨_, _⟩, hs, _⟩ ↦ Subtype.ext (Prod.ext rfl hs.symm), fun _ ↦ rfl⟩

/-- **Parallel-edge dipole benchmark**: for any finite index type `α`, `parallelDipole α` has
`Nat.card α` spanning trees (verified via Kirchhoff's Matrix-Tree Theorem over `ℤ`). -/
theorem spanningTreeCount_parallelDipole (α : Type w) [Finite α] :
    (parallelDipole α).spanningTreeCount = Nat.card α := by
  let eqv : Fin 2 ≃ (parallelDipole α).V := finTwoEquiv
  have hadj :=
    (parallelDipole α).adjugate_combLaplacianMatrix_eq_spanningTreeCount ℤ (eqv 0) (eqv 0)
  have hre : (((parallelDipole α).combLaplacianMatrix ℤ).submatrix eqv eqv).adjugate 0 0 =
      ((parallelDipole α).combLaplacianMatrix ℤ).adjugate (eqv 0) (eqv 0) :=
    congrFun (congrFun (Matrix.adjugate_submatrix_equiv_self eqv _) 0) 0
  have hfin2 : (((parallelDipole α).combLaplacianMatrix ℤ).submatrix eqv eqv).adjugate 0 0 =
      ((parallelDipole α).combLaplacianMatrix ℤ) (eqv 1) (eqv 1) := by
    rw [Matrix.adjugate_fin_two]; rfl
  have h11 : ((parallelDipole α).combLaplacianMatrix ℤ) (eqv 1) (eqv 1) = (Nat.card α : ℤ) := by
    rw [(parallelDipole α).combLaplacianMatrix_apply_diag ℤ (eqv 1),
      dartCountBetween_parallelDipole_self, Nat.cast_zero, sub_zero]
    exact congrArg Nat.cast (Nat.card_congr ⟨fun e ↦ e.1.1, fun a ↦ ⟨(a, eqv 1), rfl⟩,
      fun ⟨⟨_, _⟩, hs⟩ ↦ Subtype.ext (Prod.ext rfl hs.symm), fun _ ↦ rfl⟩)
  exact Nat.cast_injective (hadj.symm.trans (hre.symm.trans (hfin2.trans h11)))

/-- On `Fin m`, the parallel-edge dipole `parallelDipole (Fin m)` has `m` spanning trees. -/
@[simp, grind =] theorem spanningTreeCount_parallelDipole_fin (m : ℕ) :
    (parallelDipole (Fin m)).spanningTreeCount = m := by
  rw [spanningTreeCount_parallelDipole, Nat.card_eq_fintype_card, Fintype.card_fin]

end Benchmarks

end TauCeti.SerreGraph
