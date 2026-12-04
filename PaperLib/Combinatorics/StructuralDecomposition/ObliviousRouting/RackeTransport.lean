module

public import PaperLib.Combinatorics.ObliviousRouting.RackeConstructions

/-!
# Connected Clusters and Isomorphism Transport for Räcke Decompositions

This module develops connected-cluster invariants and graph-isomorphism transport for
`SimpleGraph.RackeDecomposition` under standard Lean axioms:

1. **Connected-cluster invariants (under standard Lean axioms)**:
   - Connected-cluster predicate `PaperLib.SimpleGraph.RackeDecomposition.HasConnectedClusters`
     (`G[S]` is connected for every `S ∈ R.clusters`), verified for complete graphs
     (`PaperLib.SimpleGraph.completeGraphRackeDecomposition_hasConnectedClusters`) and contiguous
     intervals on supergraphs of `pathGraph n`
     (`PaperLib.SimpleGraph.connected_induce_finInterval_of_pathGraph_le`).
2. **Graph-isomorphism transport (under standard Lean axioms)**:
   - Canonical pushforward `PaperLib.SimpleGraph.ObliviousRouting.map` and
     `PaperLib.SimpleGraph.RackeDecomposition.map` along `iso : G ≃g G'`, preserving `clusters`,
     `congestion`, `routing`, `height`, `IsRatioBalanced`, `lca`, `IsLCALocal`,
     `HasHubFlowDecomposition`, `HasConnectedClusters`, `HasRackeDecomposition`, and
     `AdmitsHHRRackeRouting`.

## Main definitions

- `PaperLib.SimpleGraph.RackeDecomposition.HasConnectedClusters`: every cluster `S ∈ R.clusters`
  induces a connected subgraph `G[S]`.
- `PaperLib.SimpleGraph.ObliviousRouting.map`: canonical graph-isomorphism transport of an
  oblivious routing along `iso : G ≃g G'`.
- `PaperLib.SimpleGraph.RackeDecomposition.map`: canonical graph-isomorphism transport of a
  Räcke decomposition along `iso : G ≃g G'`.

## Main results

- `PaperLib.SimpleGraph.RackeDecomposition.HasConnectedClusters.connected_induce`,
  `PaperLib.SimpleGraph.completeGraphRackeDecomposition_hasConnectedClusters`,
  `PaperLib.SimpleGraph.connected_induce_finInterval_of_pathGraph_le`.
- `PaperLib.SimpleGraph.ObliviousRouting.map_flow`,
  `PaperLib.SimpleGraph.RackeDecomposition.map_clusters`,
  `PaperLib.SimpleGraph.RackeDecomposition.map_congestion`,
  `PaperLib.SimpleGraph.RackeDecomposition.map_routing`,
  `PaperLib.SimpleGraph.RackeDecomposition.map_height`,
  `PaperLib.SimpleGraph.RackeDecomposition.map_lca`.
- `PaperLib.SimpleGraph.RackeDecomposition.IsRatioBalanced.map`,
  `PaperLib.SimpleGraph.RackeDecomposition.IsLCALocal.map`,
  `PaperLib.SimpleGraph.RackeDecomposition.HasHubFlowDecomposition.map`,
  `PaperLib.SimpleGraph.RackeDecomposition.HasConnectedClusters.map`,
  `PaperLib.SimpleGraph.Iso.hasRackeDecomposition_iff`,
  `PaperLib.SimpleGraph.Iso.admitsHHRRackeRouting_iff`.

## References

- H. Räcke, *Minimizing congestion in general networks*, Proc. 43rd Annual IEEE Symposium on
  Foundations of Computer Science (FOCS), 2002, pp. 43–52.
- H. Räcke, *Optimal hierarchical decompositions for congestion minimization in networks*, Proc.
  40th Annual ACM Symposium on Theory of Computing (STOC), 2008, pp. 255–264.
-/

public section

namespace PaperLib.SimpleGraph

open Finset Function
open _root_.SimpleGraph
open scoped BigOperators

section ConnectedClusters

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Every cluster `S ∈ R.clusters` induces a connected subgraph `G[S]`. -/
@[expose] def RackeDecomposition.HasConnectedClusters {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : G.RackeDecomposition) : Prop :=
  ∀ S ∈ R.clusters, (G.induce (S : Set V)).Connected

/-- Every cluster `S ∈ R.clusters` of a decomposition with connected clusters induces a connected
subgraph `G[S]`. -/
theorem RackeDecomposition.HasConnectedClusters.connected_induce {G : SimpleGraph V}
    [DecidableRel G.Adj] {R : G.RackeDecomposition}
    (hconn : RackeDecomposition.HasConnectedClusters R) {S : Finset V} (hS : S ∈ R.clusters) :
    (G.induce (S : Set V)).Connected :=
  hconn S hS

/-- Every cluster of `completeGraphRackeDecomposition` induces a connected subgraph of `⊤`. -/
theorem completeGraphRackeDecomposition_hasConnectedClusters (hcard : 2 ≤ Fintype.card V) :
    RackeDecomposition.HasConnectedClusters (completeGraphRackeDecomposition hcard) := by
  intro S hS
  have : Nonempty S :=
    ((completeGraphRackeDecomposition hcard).nonempty_of_mem S hS).to_subtype
  refine ⟨fun u v ↦ ?_⟩
  by_cases huv : u = v
  · subst huv; exact Reachable.refl _
  · exact Adj.reachable (Subtype.coe_ne_coe.mpr huv)

/-- Every contiguous interval `finInterval n p q` (`p < q ≤ n`) induces a connected subgraph of any
graph `G` containing `pathGraph n`. -/
theorem connected_induce_finInterval_of_pathGraph_le {n p q : ℕ} (hpq : p < q) (hq : q ≤ n)
    {G : SimpleGraph (Fin n)} (hlo : pathGraph n ≤ G) :
    (G.induce ((finInterval n p q : Finset (Fin n)) : Set (Fin n))).Connected := by
  let v₀ : (finInterval n p q : Set (Fin n)) :=
    ⟨⟨p, lt_of_lt_of_le hpq hq⟩, mem_finInterval.mpr ⟨le_rfl, hpq⟩⟩
  have : Nonempty (finInterval n p q : Set (Fin n)) := ⟨v₀⟩
  have hreach : ∀ k : ℕ, (hk : p + k < q) →
      (G.induce ((finInterval n p q : Finset (Fin n)) : Set (Fin n))).Reachable v₀
        ⟨⟨p + k, lt_of_lt_of_le hk hq⟩, mem_finInterval.mpr ⟨Nat.le_add_right p k, hk⟩⟩ := by
    intro k
    induction k with
    | zero => intro _; exact Reachable.refl v₀
    | succ k ih =>
      intro hk
      have hk' : p + k < q := Nat.lt_of_succ_lt hk
      exact (ih hk').trans (Adj.reachable (hlo (pathGraph_adj.mpr (Or.inl rfl))))
  refine ⟨fun u v ↦ ?_⟩
  rcases mem_finInterval.mp u.2 with ⟨hpu, huq⟩
  rcases mem_finInterval.mp v.2 with ⟨hpv, hvq⟩
  have hu_hk : p + (u.1.val - p) < q := by omega
  have hv_hk : p + (v.1.val - p) < q := by omega
  have hu : u = ⟨⟨p + (u.1.val - p), lt_of_lt_of_le hu_hk hq⟩,
      mem_finInterval.mpr ⟨Nat.le_add_right _ _, hu_hk⟩⟩ :=
    Subtype.ext (Fin.ext (Nat.add_sub_of_le hpu).symm)
  have hv : v = ⟨⟨p + (v.1.val - p), lt_of_lt_of_le hv_hk hq⟩,
      mem_finInterval.mpr ⟨Nat.le_add_right _ _, hv_hk⟩⟩ :=
    Subtype.ext (Fin.ext (Nat.add_sub_of_le hpv).symm)
  rw [hu, hv]
  exact (hreach (u.1.val - p) hu_hk).symm.trans (hreach (v.1.val - p) hv_hk)

end ConnectedClusters

section IsoTransport

private lemma flowDiv_comp_equiv {V W : Type*} [Fintype V] [Fintype W] (e : V ≃ W)
    (f : V → V → ℝ) (x : W) :
    flowDiv (fun a b ↦ f (e.symm a) (e.symm b)) x = flowDiv f (e.symm x) := by
  simp only [flowDiv_def]
  exact e.symm.sum_comp (fun y ↦ f (e.symm x) y)

private lemma map_symm_map_eq {V W : Type*} (e : V ≃ W) (C : Finset V) :
    (C.map e.toEmbedding).map e.symm.toEmbedding = C := by
  ext v
  simp only [Finset.mem_map_equiv]
  exact ⟨fun h ↦ by simpa using h, fun h ↦ by simpa using h⟩

private lemma map_map_symm_eq {V W : Type*} (e : V ≃ W) (C' : Finset W) :
    (C'.map e.symm.toEmbedding).map e.toEmbedding = C' := by
  ext w
  simp only [Finset.mem_map_equiv]
  exact ⟨fun h ↦ by simpa using h, fun h ↦ by simpa using h⟩

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

private lemma cutDemand_map (e : V ≃ W) (D : W → W → ℝ) (C : Finset V) :
    cutDemand D (C.map e.toEmbedding) = cutDemand (fun u v ↦ D (e u) (e v)) C := by
  have hcompl : (C.map e.toEmbedding)ᶜ = Cᶜ.map e.toEmbedding := by
    ext w
    simp only [Finset.mem_compl, Finset.mem_map_equiv]
  rw [cutDemand_def, hcompl, Finset.sum_map, cutDemand_def]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Finset.sum_map]
  rfl

private lemma card_edgeBoundaryFinset_map {G : SimpleGraph V} {G' : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel G'.Adj] (iso : G ≃g G') (C : Finset V) :
    (G'.edgeBoundaryFinset (C.map iso.toEquiv.toEmbedding)).card =
      (G.edgeBoundaryFinset C).card := by
  rw [card_edgeBoundaryFinset_eq_sum_card_neighborFinset_sdiff,
    card_edgeBoundaryFinset_eq_sum_card_neighborFinset_sdiff, Finset.sum_map]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  refine Finset.card_bij (fun w _ ↦ iso.symm w) (fun w hw ↦ ?_) (fun a _ b _ hab ↦ ?_)
    (fun v hv ↦ ⟨iso v, ?_, iso.symm_apply_apply v⟩)
  · simp only [Finset.mem_sdiff, mem_neighborFinset, Finset.mem_map_equiv] at hw ⊢
    exact ⟨(iso.map_rel_iff (a := u) (b := iso.symm w)).mp (by simpa using hw.1), hw.2⟩
  · exact iso.symm.injective hab
  · simp only [Finset.mem_sdiff, mem_neighborFinset, Finset.mem_map_equiv] at hv ⊢
    refine ⟨iso.map_rel_iff.mpr hv.1, ?_⟩
    rw [show iso.toEquiv.symm (iso v) = v from iso.symm_apply_apply v]
    exact hv.2

/-- Transport an `ObliviousRouting` across a graph isomorphism `iso : G ≃g G'`. -/
@[expose] def ObliviousRouting.map {G : SimpleGraph V} {G' : SimpleGraph W}
    (iso : G ≃g G') (R : G.ObliviousRouting) : G'.ObliviousRouting where
  flow u v x y := R.flow (iso.symm u) (iso.symm v) (iso.symm x) (iso.symm y)
  isUnitFlow u v := by
    refine ⟨⟨fun x y ↦ R.flow_skew _ _ _ _, fun x y hnot ↦ ?_⟩, fun x ↦ ?_⟩
    · exact (R.isGraphFlow _ _).eq_zero_of_not_adj fun hadj ↦
        hnot ((iso.symm.map_rel_iff).mp hadj)
    · change flowDiv (fun a b ↦ R.flow (iso.symm u) (iso.symm v)
        (iso.toEquiv.symm a) (iso.toEquiv.symm b)) x = _
      rw [flowDiv_comp_equiv iso.toEquiv (R.flow (iso.symm u) (iso.symm v)) x, R.flowDiv_flow]
      have h1 : (iso.toEquiv.symm x = iso.symm u) ↔ (x = u) :=
        iso.symm.toEquiv.apply_eq_iff_eq
      have h2 : (iso.toEquiv.symm x = iso.symm v) ↔ (x = v) :=
        iso.symm.toEquiv.apply_eq_iff_eq
      simp only [h1, h2]
  flow_self u := by
    ext x y
    change R.flow (iso.symm u) (iso.symm u) (iso.symm x) (iso.symm y) = 0
    rw [R.flow_self]; rfl
  flow_swap u v := by
    ext x y
    change R.flow (iso.symm v) (iso.symm u) (iso.symm x) (iso.symm y) =
      -R.flow (iso.symm u) (iso.symm v) (iso.symm x) (iso.symm y)
    rw [R.flow_swap]; rfl

/-- Evaluation of `ObliviousRouting.map` on vertex arguments. -/
@[simp] theorem ObliviousRouting.map_flow {G : SimpleGraph V} {G' : SimpleGraph W}
    (iso : G ≃g G') (R : G.ObliviousRouting) (u v x y : W) :
    (ObliviousRouting.map iso R).flow u v x y =
      R.flow (iso.symm u) (iso.symm v) (iso.symm x) (iso.symm y) := rfl

private lemma ObliviousRouting.edgeLoad_map {G : SimpleGraph V} {G' : SimpleGraph W}
    (iso : G ≃g G') (R : G.ObliviousRouting) (D : W → W → ℝ) (x y : W) :
    (ObliviousRouting.map iso R).edgeLoad D x y =
      R.edgeLoad (fun u v ↦ D (iso u) (iso v)) (iso.symm x) (iso.symm y) := by
  simp only [_root_.SimpleGraph.ObliviousRouting.edgeLoad_def, ObliviousRouting.map_flow]
  rw [← iso.toEquiv.sum_comp]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [← iso.toEquiv.sum_comp]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have hu : iso.symm (iso.toEquiv u) = u := iso.symm_apply_apply u
  have hv : iso.symm (iso.toEquiv v) = v := iso.symm_apply_apply v
  rw [hu, hv]; rfl

/-- Transport a `RackeDecomposition` across a graph isomorphism `iso : G ≃g G'`. -/
@[expose] def RackeDecomposition.map {G : SimpleGraph V} {G' : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel G'.Adj] (iso : G ≃g G') (R : G.RackeDecomposition) :
    G'.RackeDecomposition where
  clusters := R.clusters.image fun C ↦ C.map iso.toEquiv.toEmbedding
  nonempty_of_mem C' hC' := by
    rcases Finset.mem_image.mp hC' with ⟨C, hC, rfl⟩
    exact (R.nonempty_of_mem C hC).map
  univ_mem hne := by
    rcases hne with ⟨w, -⟩
    refine Finset.mem_image.mpr ⟨Finset.univ, R.univ_mem ⟨iso.symm w, Finset.mem_univ _⟩, ?_⟩
    ext x; simp
  singleton_mem w := by
    refine Finset.mem_image.mpr ⟨{iso.symm w}, R.singleton_mem _, ?_⟩
    ext x
    simp only [Finset.mem_map_equiv, Finset.mem_singleton]
    exact iso.symm.toEquiv.apply_eq_iff_eq
  laminar C₁' h₁ C₂' h₂ := by
    rcases Finset.mem_image.mp h₁ with ⟨C₁, hC₁, rfl⟩
    rcases Finset.mem_image.mp h₂ with ⟨C₂, hC₂, rfl⟩
    rcases R.laminar C₁ hC₁ C₂ hC₂ with hdisj | hsub | hsup
    · left
      rw [Finset.disjoint_left] at hdisj ⊢
      intro w hw₁ hw₂
      rw [Finset.mem_map_equiv] at hw₁ hw₂
      exact hdisj hw₁ hw₂
    · exact Or.inr (Or.inl (Finset.map_subset_map.mpr hsub))
    · exact Or.inr (Or.inr (Finset.map_subset_map.mpr hsup))
  routing := ObliviousRouting.map iso R.routing
  congestion := R.congestion
  congestion_nonneg := R.congestion_nonneg
  edgeLoad_le D L hD hL hcut x y := by
    rw [ObliviousRouting.edgeLoad_map]
    refine R.edgeLoad_le (fun u v ↦ D (iso u) (iso v)) L (fun u v ↦ hD _ _) hL
      (fun C hC ↦ ?_) (iso.symm x) (iso.symm y)
    have hc := hcut (C.map iso.toEquiv.toEmbedding) (Finset.mem_image_of_mem _ hC)
    rwa [cutDemand_map, card_edgeBoundaryFinset_map] at hc

/-- Isomorphism transport maps `.clusters` by vertex-subset pushforward. -/
@[simp] theorem RackeDecomposition.map_clusters {G : SimpleGraph V} {G' : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel G'.Adj] (iso : G ≃g G') (R : G.RackeDecomposition) :
    (RackeDecomposition.map iso R).clusters =
      R.clusters.image fun C ↦ C.map iso.toEquiv.toEmbedding := rfl

/-- Isomorphism transport preserves `congestion`. -/
@[simp] theorem RackeDecomposition.map_congestion {G : SimpleGraph V} {G' : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel G'.Adj] (iso : G ≃g G') (R : G.RackeDecomposition) :
    (RackeDecomposition.map iso R).congestion = R.congestion := rfl

/-- Isomorphism transport commutes with `.routing`. -/
@[simp] theorem RackeDecomposition.map_routing {G : SimpleGraph V} {G' : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel G'.Adj] (iso : G ≃g G') (R : G.RackeDecomposition) :
    (RackeDecomposition.map iso R).routing = ObliviousRouting.map iso R.routing := rfl

private lemma RackeDecomposition.map_clusterDepth {G : SimpleGraph V} {G' : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel G'.Adj] (iso : G ≃g G') (R : G.RackeDecomposition)
    (C : Finset V) :
    (RackeDecomposition.map iso R).clusterDepth (C.map iso.toEquiv.toEmbedding) =
      R.clusterDepth C := by
  simp only [_root_.SimpleGraph.RackeDecomposition.clusterDepth_def,
    RackeDecomposition.map_clusters]
  refine Finset.card_bij (fun A' _ ↦ A'.map iso.symm.toEquiv.toEmbedding)
    (fun A' hA' ↦ ?_) (fun A₁ _ A₂ _ h ↦ ?_)
    (fun A hA ↦ ⟨A.map iso.toEquiv.toEmbedding, ?_, map_symm_map_eq iso.toEquiv A⟩)
  · simp only [Finset.mem_filter, Finset.mem_image] at hA' ⊢
    rcases hA'.1 with ⟨A, hA, rfl⟩
    rw [show (A.map iso.toEquiv.toEmbedding).map iso.symm.toEquiv.toEmbedding = A from
      map_symm_map_eq iso.toEquiv A]
    exact ⟨hA, Finset.map_ssubset_map.mp hA'.2⟩
  · have := congrArg (fun S ↦ S.map iso.toEquiv.toEmbedding) h
    simpa [map_map_symm_eq iso.toEquiv] using this
  · simp only [Finset.mem_filter] at hA ⊢
    exact ⟨Finset.mem_image_of_mem _ hA.1, Finset.map_ssubset_map.mpr hA.2⟩

/-- Isomorphism transport preserves `height`. -/
@[simp] theorem RackeDecomposition.map_height {G : SimpleGraph V} {G' : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel G'.Adj] (iso : G ≃g G') (R : G.RackeDecomposition) :
    (RackeDecomposition.map iso R).height = R.height := by
  simp only [_root_.SimpleGraph.RackeDecomposition.height_def, RackeDecomposition.map_clusters]
  rw [Finset.sup_image]
  refine Finset.sup_congr rfl fun C _ ↦ RackeDecomposition.map_clusterDepth iso R C

/-- Isomorphism transport preserves `IsRatioBalanced r`. -/
theorem RackeDecomposition.IsRatioBalanced.map {G : SimpleGraph V} {G' : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel G'.Adj] {R : G.RackeDecomposition} {r : ℝ}
    (hbal : R.IsRatioBalanced r) (iso : G ≃g G') :
    (RackeDecomposition.map iso R).IsRatioBalanced r := by
  intro C₁' h₁ C₂' h₂ hsub
  rw [RackeDecomposition.map_clusters] at h₁ h₂
  rcases Finset.mem_image.mp h₁ with ⟨C₁, hC₁, rfl⟩
  rcases Finset.mem_image.mp h₂ with ⟨C₂, hC₂, rfl⟩
  simp only [Finset.card_map]
  exact hbal C₁ hC₁ C₂ hC₂ (Finset.map_ssubset_map.mp hsub)

/-- Isomorphism transport commutes with `.lca`. -/
@[simp] theorem RackeDecomposition.map_lca {G : SimpleGraph V} {G' : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel G'.Adj] (iso : G ≃g G') (R : G.RackeDecomposition)
    (u v : W) :
    (RackeDecomposition.map iso R).lca u v =
      (R.lca (iso.symm u) (iso.symm v)).map iso.toEquiv.toEmbedding := by
  have hmem : (R.lca (iso.symm u) (iso.symm v)).map iso.toEquiv.toEmbedding ∈
      (RackeDecomposition.map iso R).clusters := by
    rw [RackeDecomposition.map_clusters]
    exact Finset.mem_image_of_mem _ (R.lca_mem _ _)
  have hu : u ∈ (R.lca (iso.symm u) (iso.symm v)).map iso.toEquiv.toEmbedding :=
    Finset.mem_map_equiv.mpr (R.left_mem_lca (iso.symm u) (iso.symm v))
  have hv : v ∈ (R.lca (iso.symm u) (iso.symm v)).map iso.toEquiv.toEmbedding :=
    Finset.mem_map_equiv.mpr (R.right_mem_lca (iso.symm u) (iso.symm v))
  have hsub₁ := (RackeDecomposition.map iso R).lca_subset hmem hu hv
  have hmem' := (RackeDecomposition.map iso R).lca_mem u v
  rw [RackeDecomposition.map_clusters] at hmem'
  rcases Finset.mem_image.mp hmem' with ⟨L, hL, hLeq⟩
  have huL : iso.symm u ∈ L :=
    Finset.mem_map_equiv.mp (hLeq ▸ (RackeDecomposition.map iso R).left_mem_lca u v)
  have hvL : iso.symm v ∈ L :=
    Finset.mem_map_equiv.mp (hLeq ▸ (RackeDecomposition.map iso R).right_mem_lca u v)
  have hsub₂ : (R.lca (iso.symm u) (iso.symm v)).map iso.toEquiv.toEmbedding ⊆
      (RackeDecomposition.map iso R).lca u v :=
    hLeq ▸ Finset.map_subset_map.mpr (R.lca_subset hL huL hvL)
  exact Finset.Subset.antisymm hsub₁ hsub₂

/-- Isomorphism transport preserves `IsLCALocal`. -/
theorem RackeDecomposition.IsLCALocal.map {G : SimpleGraph V} {G' : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel G'.Adj] {R : G.RackeDecomposition}
    (hloc : R.IsLCALocal) (iso : G ≃g G') :
    (RackeDecomposition.map iso R).IsLCALocal := by
  intro u v x y hne
  rw [RackeDecomposition.map_routing, ObliviousRouting.map_flow] at hne
  rw [RackeDecomposition.map_lca iso R u v]
  obtain ⟨hx, hy⟩ := hloc (iso.symm u) (iso.symm v) (iso.symm x) (iso.symm y) hne
  exact ⟨Finset.mem_map_equiv.mpr hx, Finset.mem_map_equiv.mpr hy⟩

/-- Isomorphism transport preserves `HasHubFlowDecomposition`. -/
theorem RackeDecomposition.HasHubFlowDecomposition.map {G : SimpleGraph V} {G' : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel G'.Adj] {R : G.RackeDecomposition}
    (hhub : R.HasHubFlowDecomposition) (iso : G ≃g G') :
    (RackeDecomposition.map iso R).HasHubFlowDecomposition := by
  rcases hhub with ⟨hub, hhub⟩
  refine ⟨fun w C' x y ↦
    hub (iso.symm w) (C'.map iso.symm.toEquiv.toEmbedding) (iso.symm x) (iso.symm y),
    fun u v ↦ ?_⟩
  ext x y
  rw [RackeDecomposition.map_lca iso R u v, RackeDecomposition.map_routing,
    ObliviousRouting.map_flow, Pi.sub_apply]
  have heq : ((R.lca (iso.symm u) (iso.symm v)).map iso.toEquiv.toEmbedding).map
      iso.symm.toEquiv.toEmbedding = R.lca (iso.symm u) (iso.symm v) :=
    map_symm_map_eq iso.toEquiv _
  dsimp only
  rw [heq]
  exact congrFun (congrFun (hhub (iso.symm u) (iso.symm v)) (iso.symm x)) (iso.symm y)

/-- Isomorphism transport preserves `HasConnectedClusters`. -/
theorem RackeDecomposition.HasConnectedClusters.map {G : SimpleGraph V} {G' : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel G'.Adj] {R : G.RackeDecomposition}
    (hconn : RackeDecomposition.HasConnectedClusters R) (iso : G ≃g G') :
    RackeDecomposition.HasConnectedClusters (RackeDecomposition.map iso R) := by
  intro S' hS'
  rw [RackeDecomposition.map_clusters] at hS'
  rcases Finset.mem_image.mp hS' with ⟨S, hS, rfl⟩
  let S' : Finset W := S.map iso.toEquiv.toEmbedding
  have hc := hconn S hS
  let subIso : G.induce (S : Set V) ≃g G'.induce (S' : Set W) :=
    { toEquiv :=
        { toFun := fun x ↦ ⟨iso x.1, Finset.mem_coe.mpr (Finset.mem_map.mpr
            ⟨x.1, Finset.mem_coe.mp x.2, rfl⟩)⟩
          invFun := fun y ↦ ⟨iso.symm y.1,
            Finset.mem_coe.mpr (Finset.mem_map_equiv.mp (Finset.mem_coe.mp y.2))⟩
          left_inv := fun x ↦ Subtype.ext (iso.symm_apply_apply x.1)
          right_inv := fun y ↦ Subtype.ext (iso.apply_symm_apply y.1) }
      map_rel_iff' := fun {a b} ↦ iso.map_rel_iff }
  exact subIso.connected_iff.mp hc

/-- `HasRackeDecomposition h α` is invariant under graph isomorphism. -/
theorem Iso.hasRackeDecomposition_iff {G : SimpleGraph V} {G' : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel G'.Adj] (iso : G ≃g G') (h : ℕ) (α : ℝ) :
    G.HasRackeDecomposition h α ↔ G'.HasRackeDecomposition h α :=
  ⟨fun ⟨R, hh, hα⟩ ↦ ⟨RackeDecomposition.map iso R, by simpa using hh, by simpa using hα⟩,
   fun ⟨R', hh, hα⟩ ↦
     ⟨RackeDecomposition.map iso.symm R', by simpa using hh, by simpa using hα⟩⟩

/-- `AdmitsHHRRackeRouting C` is invariant under graph isomorphism. -/
theorem Iso.admitsHHRRackeRouting_iff {G : SimpleGraph V} {G' : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel G'.Adj] (iso : G ≃g G') (C : ℝ) :
    G.AdmitsHHRRackeRouting C ↔ G'.AdmitsHHRRackeRouting C := by
  have hcard : Fintype.card V = Fintype.card W := Fintype.card_congr iso.toEquiv
  refine ⟨fun ⟨hC, R, hbal, hloc, hh, hcong⟩ ↦
      ⟨hC, RackeDecomposition.map iso R, RackeDecomposition.IsRatioBalanced.map hbal iso,
        RackeDecomposition.IsLCALocal.map hloc iso, ?_, ?_⟩,
    fun ⟨hC, R', hbal, hloc, hh, hcong⟩ ↦
      ⟨hC, RackeDecomposition.map iso.symm R',
        RackeDecomposition.IsRatioBalanced.map hbal iso.symm,
        RackeDecomposition.IsLCALocal.map hloc iso.symm, ?_, ?_⟩⟩
  · simpa [hcard] using hh
  · simpa [hcard] using hcong
  · simpa [hcard] using hh
  · simpa [hcard] using hcong

end IsoTransport

end PaperLib.SimpleGraph
