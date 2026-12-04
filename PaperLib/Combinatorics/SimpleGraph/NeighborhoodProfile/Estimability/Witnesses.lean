module

public import PaperLib.Combinatorics.SimpleGraph.NeighborhoodProfile.Estimability.Elek

import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Concrete Estimability and Benjamini–Schramm Convergence Witnesses

Non-degenerate `[Nontrivial]` witnesses for deterministic Benjamini–Schramm convergence and
Elek's estimability characterization:
- `PaperLib.SimpleGraph.biInfiniteLineGraph` and `PaperLib.SimpleGraph.biInfiniteLineRootedClass`,
  with deterministic convergence `PaperLib.SimpleGraph.FiniteGraph.bsConvergesToDet_pathGraph` of
  finite path graphs.
- `PaperLib.SimpleGraph.FiniteGraph.edgeDensity`, proved estimable on `Δ`-bounded-degree finite
  graphs in `PaperLib.SimpleGraph.FiniteGraph.isEstimableOn_edgeDensity`.
- `PaperLib.SimpleGraph.FiniteGraph.cardParity`, proved non-estimable on `Δ`-bounded-degree finite
  graphs in `PaperLib.SimpleGraph.FiniteGraph.not_isEstimableOn_cardParity` and even on connected
  `[Nontrivial]` `Δ`-bounded-degree (`2 ≤ Δ`) graphs in
  `PaperLib.SimpleGraph.FiniteGraph.not_isEstimableOn_cardParity_connected_nontrivial`.

## Main declarations

- `PaperLib.SimpleGraph.biInfiniteLineGraph`, `PaperLib.SimpleGraph.biInfiniteLineGraph_adj`,
  `PaperLib.SimpleGraph.biInfiniteLineGraph_connected`,
  `PaperLib.SimpleGraph.biInfiniteLineGraph_isLocallyFinite`,
  `PaperLib.SimpleGraph.biInfiniteLineRootedClass`,
  `PaperLib.SimpleGraph.FiniteGraph.bsConvergesToDet_pathGraph`.
- `PaperLib.SimpleGraph.FiniteGraph.edgeDensity`,
  `PaperLib.SimpleGraph.FiniteGraph.isGraphParameter_edgeDensity`,
  `PaperLib.SimpleGraph.FiniteGraph.isBoundedOn_edgeDensity`,
  `PaperLib.SimpleGraph.FiniteGraph.isEstimableOn_edgeDensity`.
- `PaperLib.SimpleGraph.FiniteGraph.cardParity`,
  `PaperLib.SimpleGraph.FiniteGraph.isGraphParameter_cardParity`,
  `PaperLib.SimpleGraph.FiniteGraph.isBoundedOn_cardParity`,
  `PaperLib.SimpleGraph.FiniteGraph.not_isEstimableOn_cardParity`,
  `PaperLib.SimpleGraph.FiniteGraph.not_isEstimableOn_cardParity_connected_nontrivial`.
-/

public section

namespace PaperLib.SimpleGraph
open _root_.SimpleGraph

/-! ### Positive and Negative `[Nontrivial]` Witnesses -/

/-- The bi-infinite line simple graph on `ℤ` (`m ~ n ↔ |m - n| = 1`). -/
@[expose] def biInfiniteLineGraph : SimpleGraph ℤ where
  Adj m n := Int.natAbs (m - n) = 1
  symm := ⟨fun _ _ h ↦ by rwa [← Int.natAbs_neg, neg_sub]⟩
  loopless := ⟨fun _ h ↦ by simp at h⟩

/-- Adjacency in `biInfiniteLineGraph` holds iff `|m - n| = 1`. -/
@[simp, grind =] theorem biInfiniteLineGraph_adj (m n : ℤ) :
    biInfiniteLineGraph.Adj m n ↔ Int.natAbs (m - n) = 1 := Iff.rfl

/-- `biInfiniteLineGraph` is connected. -/
theorem biInfiniteLineGraph_connected : biInfiniteLineGraph.Connected := by
  refine { preconnected := fun a b ↦ ?_, nonempty := ⟨0⟩ }
  suffices h : ∀ n : ℕ, ∀ m : ℤ, biInfiniteLineGraph.Reachable m (m + n) by
    rcases le_total a b with hab | hba
    · obtain ⟨n, _⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hab)
      exact (show b = a + n by omega) ▸ h n a
    · obtain ⟨n, _⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hba)
      exact (show a = b + n by omega) ▸ (h n b).symm
  intro n; induction n with
  | zero => intro m; simp
  | succ n ih =>
    intro m; refine (ih m).trans (Adj.reachable ?_)
    change Int.natAbs ((m + n) - (m + (n + 1 : ℕ))) = 1
    rw [show (m + n : ℤ) - (m + (n + 1 : ℕ)) = -1 by push_cast; ring]; rfl

/-- `biInfiniteLineGraph` is locally finite (every vertex has degree `2`). -/
theorem biInfiniteLineGraph_isLocallyFinite : biInfiniteLineGraph.IsLocallyFinite := fun m ↦
  ((Set.finite_singleton (m - 1)).insert (m + 1)).subset fun n hn ↦ by
    rcases Int.natAbs_eq_iff.mp hn with h | h
    · right; change n = m - 1; omega
    · left; omega

/-- The bi-infinite line graph on `ℤ` rooted at `0`, as a `LocallyFiniteRootedClass`. -/
@[expose] noncomputable def biInfiniteLineRootedClass : LocallyFiniteRootedClass :=
  let x := RootedCountableGraph.ofCountable biInfiniteLineGraph biInfiniteLineGraph_connected 0
  let e := RootedCountableGraph.ofCountablePointedIso biInfiniteLineGraph
    biInfiniteLineGraph_connected 0
  ⟨RootedCountableClass.mk x, e.toIso.isLocallyFinite_iff.mp biInfiniteLineGraph_isLocallyFinite⟩

private lemma pathGraph_isBoundedDegree (n : ℕ) :
    (⟨Fin (n + 2), pathGraph (n + 2)⟩ : FiniteGraph).IsBoundedDegree 2 := by
  classical
  refine ⟨⟨0⟩, fun v ↦ ?_⟩
  have hsub : (pathGraph (n + 2)).neighborFinset v ⊆
      ({⟨v.1 - 1, by omega⟩, ⟨min (v.1 + 1) (n + 1), by omega⟩} : Finset (Fin (n + 2))) := by
    intro w hw; rw [mem_neighborFinset, pathGraph_adj] at hw
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; rcases hw with h | h <;> omega
  calc (pathGraph (n + 2)).degree v
      = ((pathGraph (n + 2)).neighborFinset v).card := (card_neighborFinset_eq_degree _ _).symm
    _ ≤ ({⟨v.1 - 1, by omega⟩, ⟨min (v.1 + 1) (n + 1), by omega⟩} :
          Finset (Fin (n + 2))).card := Finset.card_le_card hsub
    _ ≤ 2 := Finset.card_le_two

private lemma mem_closedBallSet_biInfiniteLineGraph {r : ℕ} {z : ℤ} :
    z ∈ biInfiniteLineGraph.closedBallSet 0 r ↔ Int.natAbs z ≤ r := by
  have hwalk : ∀ (k : ℕ) (a : ℤ), biInfiniteLineGraph.edist a (a + k) ≤ k := fun k ↦ by
    induction k with
    | zero => intro a; simp
    | succ k ih =>
      intro a
      have hadj : biInfiniteLineGraph.Adj (a + k) (a + (k + 1 : ℕ)) := by
        change Int.natAbs ((a + k) - (a + (k + 1 : ℕ))) = 1
        rw [show (a + k : ℤ) - (a + (k + 1 : ℕ)) = -1 by push_cast; ring]; rfl
      calc biInfiniteLineGraph.edist a (a + (k + 1 : ℕ))
          ≤ biInfiniteLineGraph.edist a (a + k) +
              biInfiniteLineGraph.edist (a + k) (a + (k + 1 : ℕ)) :=
            biInfiniteLineGraph.edist_triangle
        _ ≤ k + 1 := add_le_add (ih a) (edist_eq_one_iff_adj.mpr hadj).le
        _ = ((k + 1 : ℕ) : ℕ∞) := by push_cast; rfl
  have hlen : ∀ {a b : ℤ} (p : biInfiniteLineGraph.Walk a b), Int.natAbs (a - b) ≤ p.length := by
    intro a b p; induction p with
    | nil => simp
    | @cons a c b hadj q ih =>
      have hstep : Int.natAbs (a - c) = 1 := hadj; rw [Walk.length_cons]; omega
  rw [mem_closedBallSet]
  refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
  · obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top (ne_top_of_le_ne_top (ENat.natCast_ne_top r) hz)
    have hp_le : p.length ≤ r := Nat.cast_le.mp (hp.trans_le hz)
    have hnat := hlen p; rw [zero_sub, Int.natAbs_neg] at hnat; exact hnat.trans hp_le
  · rcases le_total 0 z with hz0 | hz0
    · obtain ⟨k, _⟩ := Int.eq_ofNat_of_zero_le hz0
      exact (show z = (0 : ℤ) + k by omega) ▸ (hwalk k 0).trans (Nat.cast_le.mpr (by omega))
    · obtain ⟨k, _⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.mpr hz0)
      rw [edist_comm]
      exact (show (0 : ℤ) = z + k by omega) ▸ (hwalk k z).trans (Nat.cast_le.mpr (by omega))

private lemma biInfiniteLine_ballClass_eq_pathCenter (r : ℕ) :
    let G₀ : FiniteGraph := ⟨Fin (2 * r + 1), pathGraph (2 * r + 1)⟩
    let x₀ : G₀.V := ⟨r, by omega⟩
    (G₀.rootedBallClass r x₀).toCountable = biInfiniteLineRootedClass.1.ballClass r := by
  intro G₀ x₀
  rw [FiniteGraph.rootedBallClass_toCountable]
  let eLine := RootedCountableGraph.ofCountablePointedIso biInfiniteLineGraph
    biInfiniteLineGraph_connected 0
  let xLine := RootedCountableGraph.ofCountable biInfiniteLineGraph biInfiniteLineGraph_connected 0
  have hball_eq : biInfiniteLineRootedClass.1.ballClass r =
      RootedCountableClass.mk (xLine.closedBall r) := by
    dsimp [biInfiniteLineRootedClass]
  rw [hball_eq, RootedCountableClass.mk_eq_iff, RootedCountableGraph.isIso_iff]
  have eBall := RootedCountableGraph.ofCountablePointedIso (G₀.graph.closedBallGraph x₀ r)
    (G₀.graph.connected_closedBallGraph x₀ r) (G₀.graph.closedBallRoot x₀ r)
  have hmem_path : ∀ u : Fin (2 * r + 1), u ∈ (pathGraph (2 * r + 1)).closedBallSet x₀ r :=
    fun u ↦ by rw [mem_closedBallSet, edist_pathGraph]; exact Nat.cast_le.mpr (by dsimp [x₀]; omega)
  let φ : PointedIso (G₀.graph.closedBallGraph x₀ r) (G₀.graph.closedBallRoot x₀ r)
      (biInfiniteLineGraph.closedBallGraph 0 r) (biInfiniteLineGraph.closedBallRoot 0 r) :=
    { toIso :=
        { toFun := fun u ↦ ⟨(u.1.1 : ℤ) - r, mem_closedBallSet_biInfiniteLineGraph.mpr (by
            have h : (pathGraph (2 * r + 1)).edist x₀ u.1 ≤ r := mem_closedBallSet.mp u.2
            rw [edist_pathGraph] at h
            have h' : Int.natAbs ((r : ℤ) - (u.1.1 : ℤ)) ≤ r := Nat.cast_le.mp h; omega)⟩
          invFun := fun z ↦ ⟨⟨Int.toNat (z.1 + r), by
            have hz := mem_closedBallSet_biInfiniteLineGraph.mp z.2; omega⟩, hmem_path _⟩
          left_inv := fun u ↦ Subtype.ext (Fin.ext (by dsimp; omega))
          right_inv := fun z ↦ Subtype.ext (by
            have hz := mem_closedBallSet_biInfiniteLineGraph.mp z.2; dsimp; omega)
          map_rel_iff' := by
            intro u v
            change Int.natAbs (((u.1.1 : ℤ) - r) - ((v.1.1 : ℤ) - r)) = 1 ↔
              (pathGraph (2 * r + 1)).Adj u.1 v.1
            rw [pathGraph_adj]; omega }
      map_root' := Subtype.ext (by change ((x₀.1 : ℤ) - r) = 0; simp [x₀]) }
  exact ⟨eBall.symm.trans (φ.trans ((eLine.restrictClosedBall r).trans
    (xLine.closedBallPointedIso r).symm))⟩

private lemma pathGraph_rootedBallClass_interior {n r : ℕ}
    (x : Fin (n + 2)) (hx1 : r ≤ x.1) (hx2 : x.1 + r ≤ n + 1) :
    (⟨Fin (n + 2), pathGraph (n + 2)⟩ : FiniteGraph).rootedBallClass r x =
      (⟨Fin (2 * r + 1), pathGraph (2 * r + 1)⟩ : FiniteGraph).rootedBallClass r
        ⟨r, by omega⟩ := by
  let G : FiniteGraph := ⟨Fin (n + 2), pathGraph (n + 2)⟩
  let G₀ : FiniteGraph := ⟨Fin (2 * r + 1), pathGraph (2 * r + 1)⟩
  change G.rootedBallClass r x = G₀.rootedBallClass r ⟨r, by omega⟩
  rw [FiniteGraph.rootedBallClass_eq_iff, RootedGraph.isIso_iff]
  refine ⟨{
    toIso :=
      { toFun := fun u ↦ ⟨⟨u.1.1 + r - x.1, by
            have hu := mem_closedBallFinset_pathGraph.mp u.2; omega⟩,
          mem_closedBallFinset_pathGraph.mpr (by
            have hu := mem_closedBallFinset_pathGraph.mp u.2; dsimp; omega)⟩
        invFun := fun v ↦ ⟨⟨v.1.1 + x.1 - r, by
            have hv := mem_closedBallFinset_pathGraph.mp v.2; omega⟩,
          mem_closedBallFinset_pathGraph.mpr (by
            have hv := mem_closedBallFinset_pathGraph.mp v.2; dsimp; omega)⟩
        left_inv := fun u ↦ Subtype.ext (Fin.ext (by
          have hu := mem_closedBallFinset_pathGraph.mp u.2; dsimp; omega))
        right_inv := fun v ↦ Subtype.ext (Fin.ext (by
          have hv := mem_closedBallFinset_pathGraph.mp v.2; dsimp; omega))
        map_rel_iff' := by
          intro u v
          have hu := mem_closedBallFinset_pathGraph.mp u.2
          have hv := mem_closedBallFinset_pathGraph.mp v.2
          change (pathGraph (2 * r + 1)).Adj ⟨u.1.1 + r - x.1, _⟩ ⟨v.1.1 + r - x.1, _⟩ ↔
            (pathGraph (n + 2)).Adj u.1 v.1
          rw [pathGraph_adj, pathGraph_adj]; dsimp; omega }
    map_root' := Subtype.ext (Fin.ext (by simp)) }⟩

namespace FiniteGraph

/-- **Positive `[Nontrivial]` `BSConvergesToDet` witness**: the finite path graphs
`pathGraph (n + 2)` have uniformly bounded degree `2`, `Nontrivial` vertex types, and converge
deterministically in Benjamini–Schramm sense to `biInfiniteLineRootedClass`. -/
theorem bsConvergesToDet_pathGraph :
    (∀ n : ℕ, Nontrivial (⟨Fin (n + 2), pathGraph (n + 2)⟩ : FiniteGraph).V ∧
      (⟨Fin (n + 2), pathGraph (n + 2)⟩ : FiniteGraph).IsBoundedDegree 2) ∧
    BSConvergesToDet (fun n ↦ (⟨Fin (n + 2), pathGraph (n + 2)⟩ : FiniteGraph))
      biInfiniteLineRootedClass := by
  refine ⟨fun n ↦ ⟨inferInstance, pathGraph_isBoundedDegree n⟩, ?_⟩
  rw [bsConvergesToDet_iff_tendsto_one]
  refine ⟨⟨2, pathGraph_isBoundedDegree⟩, fun r ↦ ?_⟩
  let G₀ : FiniteGraph := ⟨Fin (2 * r + 1), pathGraph (2 * r + 1)⟩
  let x₀ : G₀.V := ⟨r, by omega⟩
  refine ⟨G₀, x₀, biInfiniteLine_ballClass_eq_pathCenter r, ?_⟩
  let α := G₀.rootedBallClass r x₀
  have hbd_lower : ∀ n ≥ 2 * r,
      ((n + 2 - 2 * r : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ) ≤
        (⟨Fin (n + 2), pathGraph (n + 2)⟩ : FiniteGraph).neighborhoodDist r α := fun n hn ↦ by
    let Gn : FiniteGraph := ⟨Fin (n + 2), pathGraph (n + 2)⟩
    classical
    change _ ≤ Gn.neighborhoodDist r α
    rw [neighborhoodDist_def, card_def]; change _ ≤ _ / (Fintype.card (Fin (n + 2)) : ℝ)
    rw [Fintype.card_fin]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    let f : Fin (n + 2 - 2 * r) → Fin (n + 2) := fun i ↦ ⟨i.1 + r, by omega⟩
    have hcard : n + 2 - 2 * r ≤
        (Finset.univ.filter fun x : Fin (n + 2) ↦ Gn.rootedBallClass r x = α).card := by
      have hle : (Finset.univ : Finset (Fin (n + 2 - 2 * r))).card ≤
          (Finset.univ.filter fun x : Fin (n + 2) ↦ Gn.rootedBallClass r x = α).card :=
        Finset.card_le_card_of_injOn f
          (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            pathGraph_rootedBallClass_interior (r := r) (f i)
              (by dsimp [f]; omega) (by dsimp [f]; omega)⟩)
          (fun i _ j _ hij ↦ Fin.ext
            (by have := congrArg Fin.val hij; dsimp [f] at this; omega))
      simpa using hle
    exact_mod_cast hcard
  have ht_lower : Filter.Tendsto
      (fun n : ℕ ↦ ((n + 2 - 2 * r : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ)) Filter.atTop (nhds 1) := by
    rw [Metric.tendsto_atTop]
    intro ε hε; obtain ⟨N, hN⟩ := exists_nat_gt ((2 * r : ℝ) / ε)
    refine ⟨max (2 * r) N, fun n hn ↦ ?_⟩
    have hn2r : 2 * r ≤ n := (le_max_left _ _).trans hn
    have hnN : N ≤ n := (le_max_right _ _).trans hn
    have hden : (0 : ℝ) < (n + 2 : ℕ) := by positivity
    have heq : ((n + 2 - 2 * r : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ) - 1 =
        -(2 * (r : ℝ)) / ((n + 2 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 2 * r ≤ n + 2)]; push_cast; field_simp [hden.ne']; ring
    rw [Real.dist_eq, heq, abs_div, abs_neg, abs_of_nonneg (by positivity), abs_of_pos hden]
    have hlt : (2 * r : ℝ) < ε * ((n + 2 : ℕ) : ℝ) := by
      have h2 : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnN
      have h3 : (n : ℝ) < ((n + 2 : ℕ) : ℝ) := by push_cast; linarith
      calc (2 * r : ℝ) = ε * ((2 * r : ℝ) / ε) := by field_simp [hε.ne']
        _ < ε * (N : ℝ) := mul_lt_mul_of_pos_left hN hε
        _ ≤ ε * ((n + 2 : ℕ) : ℝ) := mul_le_mul_of_nonneg_left (h2.trans h3.le) hε.le
    exact (div_lt_iff₀ hden).mpr hlt
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' ht_lower tendsto_const_nhds
    (Filter.eventually_atTop.mpr ⟨2 * r, hbd_lower⟩)
    (Filter.Eventually.of_forall fun n ↦
      (⟨Fin (n + 2), pathGraph (n + 2)⟩ : FiniteGraph).neighborhoodDist_le_one r α)

/-- Normalized edge density `|E(G)| / |V(G)|` on `FiniteGraph`. -/
@[expose] noncomputable def edgeDensity (G : FiniteGraph) : ℝ :=
  (G.graph.edgeFinset.card : ℝ) / (G.card : ℝ)

theorem edgeDensity_def (G : FiniteGraph) :
    edgeDensity G = (G.graph.edgeFinset.card : ℝ) / (G.card : ℝ) := rfl

/-- Normalized edge density of an edgeless finite graph is `0`. -/
theorem edgeDensity_bot (V : Type) [Fintype V] [DecidableEq V] :
    edgeDensity ⟨V, (⊥ : SimpleGraph V)⟩ = 0 := by simp [edgeDensity]

private noncomputable def rootDegreeClass : RootedGraphClass → ℕ :=
  RootedGraphClass.lift (fun H ↦ H.base.graph.degree H.root) fun H₁ H₂ ⟨e⟩ ↦ by
    rw [← e.map_root]; exact (e.toIso.degree_eq H₁.root).symm

private lemma rootDegreeClass_rootedBallClass_one (G : FiniteGraph) (x : G.V) :
    rootDegreeClass (G.rootedBallClass 1 x) = G.graph.degree x := by
  rw [rootedBallClass_def, rootDegreeClass, RootedGraphClass.lift_mk]
  let H := G.rootedBall 1 x
  change H.base.graph.degree H.root = G.graph.degree x
  let f : G.graph.neighborFinset x → H.base.graph.neighborFinset H.root := fun y ↦
    ⟨⟨y.1, mem_closedBallFinset.mpr
        (edist_eq_one_iff_adj.mpr ((mem_neighborFinset G.graph x y.1).mp y.2)).le⟩,
      (mem_neighborFinset H.base.graph H.root _).mpr ((mem_neighborFinset G.graph x y.1).mp y.2)⟩
  have hbij : Function.Bijective f := by
    refine ⟨fun y₁ y₂ h ↦ Subtype.ext
        (congrArg (fun z : H.base.graph.neighborFinset H.root ↦ z.1.1) h), fun z ↦ ?_⟩
    have hz : G.graph.Adj x z.1.1 := (mem_neighborFinset H.base.graph H.root z.1).mp z.2
    exact ⟨⟨z.1.1, (mem_neighborFinset G.graph x z.1.1).mpr hz⟩, Subtype.ext (Subtype.ext rfl)⟩
  have hcard : (G.graph.neighborFinset x).card = (H.base.graph.neighborFinset H.root).card := by
    rw [← Fintype.card_coe (G.graph.neighborFinset x),
      ← Fintype.card_coe (H.base.graph.neighborFinset H.root)]
    exact Fintype.card_of_bijective hbij
  simpa [card_neighborFinset_eq_degree] using hcard.symm

/-- `edgeDensity` is an isomorphism-invariant graph parameter. -/
theorem isGraphParameter_edgeDensity : IsGraphParameter edgeDensity := by
  rw [isGraphParameter_iff]
  intro G₁ G₂ ⟨e⟩
  have hcard : G₁.card = G₂.card := IsIso.card_eq ⟨e⟩
  have hedges : G₁.graph.edgeFinset.card = G₂.graph.edgeFinset.card := by
    have h1 := G₁.graph.sum_degrees_eq_twice_card_edges
    have h2 := G₂.graph.sum_degrees_eq_twice_card_edges
    have hsum : ∑ v : G₁.V, G₁.graph.degree v = ∑ w : G₂.V, G₂.graph.degree w :=
      Fintype.sum_equiv e.toEquiv _ _ fun v ↦ (e.degree_eq v).symm
    omega
  simp [edgeDensity, hcard, hedges]

/-- On `Δ`-bounded-degree graphs, `edgeDensity` is uniformly bounded by `Δ / 2`. -/
theorem isBoundedOn_edgeDensity (Δ : ℕ) :
    IsBoundedOn {G : FiniteGraph | G.IsBoundedDegree Δ} edgeDensity := by
  rw [isBoundedOn_iff]
  refine ⟨(Δ : ℝ) / 2, fun G hG ↦ ?_⟩
  rw [abs_of_nonneg (by dsimp [edgeDensity]; positivity)]
  have hsum : ∑ v : G.V, G.graph.degree v ≤ G.card * Δ :=
    (Finset.sum_le_sum fun v _ ↦ hG.degree_le v).trans_eq (by simp [card_def])
  have hedge : 2 * G.graph.edgeFinset.card ≤ G.card * Δ := by
    simpa [G.graph.sum_degrees_eq_twice_card_edges] using hsum
  have hcast : (2 : ℝ) * (G.graph.edgeFinset.card : ℝ) ≤ (G.card : ℝ) * (Δ : ℝ) := by
    exact_mod_cast hedge
  have hGpos : (0 : ℝ) < (G.card : ℝ) := by exact_mod_cast hG.card_pos
  dsimp [edgeDensity]; rw [div_le_div_iff₀ hGpos zero_lt_two]; linarith

/-- **Positive estimability witness**: normalized edge density `edgeDensity` is estimable on the
class of `Δ`-bounded-degree finite graphs for every `Δ : ℕ`. -/
theorem isEstimableOn_edgeDensity (Δ : ℕ) :
    IsEstimableOn {G : FiniteGraph | G.IsBoundedDegree Δ} edgeDensity := by
  refine (isEstimableOn_iff_forall_isBSConvergent (Δ := Δ) (fun _ h ↦ h)
    isGraphParameter_edgeDensity (isBoundedOn_edgeDensity Δ)).mpr fun G hG hconv ↦ ?_
  let S := ballCoverFinset Δ 1
  have hform : ∀ n : ℕ, edgeDensity (G n) =
      (1 / 2) * ∑ α ∈ S, (G n).neighborhoodDist 1 α * (rootDegreeClass α : ℝ) := fun n ↦ by
    rw [(G n).sum_neighborhoodDist_mul_eq 1 S
      (fun x ↦ mem_ballCoverFinset_of_isBoundedDegree (hG n) x) (fun α ↦ (rootDegreeClass α : ℝ))]
    have hdeg : (∑ x : (G n).V, (rootDegreeClass ((G n).rootedBallClass 1 x) : ℝ)) =
        2 * ((G n).graph.edgeFinset.card : ℝ) := by
      simp_rw [rootDegreeClass_rootedBallClass_one]
      exact_mod_cast (G n).graph.sum_degrees_eq_twice_card_edges
    rw [hdeg]; dsimp [edgeDensity]; ring
  have hp : ∀ α : RootedGraphClass, ∃ l : ℝ,
      Filter.Tendsto (fun n ↦ (G n).neighborhoodDist 1 α) Filter.atTop (nhds l) :=
    fun α ↦ (isBSConvergent_iff.mp hconv).2 1 α
  choose l hl using hp
  refine ⟨(1 / 2) * ∑ α ∈ S, l α * (rootDegreeClass α : ℝ), ?_⟩
  simp_rw [hform]
  exact tendsto_const_nhds.mul (tendsto_finsetSum S fun α _ ↦ (hl α).mul tendsto_const_nhds)

/-- Vertex-count parity `|G| mod 2` viewed as a real-valued graph function. -/
@[expose] noncomputable def cardParity (G : FiniteGraph) : ℝ := ((G.card % 2 : ℕ) : ℝ)

theorem cardParity_def (G : FiniteGraph) : cardParity G = ((G.card % 2 : ℕ) : ℝ) := rfl

/-- The disjoint union of a finite graph with itself has even vertex count (`cardParity = 0`). -/
@[simp] theorem cardParity_disjUnion_self (G : FiniteGraph) :
    cardParity (G.disjUnion G) = 0 := by
  simp [cardParity, card_disjUnion, ← two_mul]

/-- `cardParity` is an isomorphism-invariant graph parameter. -/
theorem isGraphParameter_cardParity : IsGraphParameter cardParity := by
  rw [isGraphParameter_iff]
  intro _ _ h
  simp [cardParity, h.card_eq]

/-- `cardParity` is uniformly bounded by `1` on every graph family `ℱ`. -/
theorem isBoundedOn_cardParity (ℱ : Set FiniteGraph) : IsBoundedOn ℱ cardParity := by
  rw [isBoundedOn_iff]
  refine ⟨1, fun G _ ↦ ?_⟩
  dsimp [cardParity]; rw [abs_of_nonneg (by positivity)]
  exact_mod_cast Nat.lt_succ_iff.mp (Nat.mod_lt G.card (by decide))

private lemma not_tendsto_alternating_parity {f : ℕ → ℝ}
    (h0 : ∀ k, f (2 * k) = 0) (h1 : ∀ k, f (2 * k + 1) = 1) {L : ℝ} :
    ¬ Filter.Tendsto f Filter.atTop (nhds L) := fun hL ↦ by
  have heven : Filter.Tendsto (fun k : ℕ ↦ f (2 * k)) Filter.atTop (nhds L) :=
    hL.comp (Filter.tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun k hk ↦ by omega⟩)
  have hodd : Filter.Tendsto (fun k : ℕ ↦ f (2 * k + 1)) Filter.atTop (nhds L) :=
    hL.comp (Filter.tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun k hk ↦ by omega⟩)
  simp_rw [h0] at heven; simp_rw [h1] at hodd
  linarith [tendsto_nhds_unique tendsto_const_nhds heven,
    tendsto_nhds_unique tendsto_const_nhds hodd]

/-- **Negative non-estimability witness**: vertex-count parity `cardParity` is a bounded graph
parameter that is not estimable on `Δ`-bounded-degree finite graphs for any `Δ : ℕ`. -/
theorem not_isEstimableOn_cardParity (Δ : ℕ) :
    ¬ IsEstimableOn {G : FiniteGraph | G.IsBoundedDegree Δ} cardParity := by
  intro hest
  let G : ℕ → FiniteGraph := fun n ↦ ⟨Fin (n + 2), (⊥ : SimpleGraph (Fin (n + 2)))⟩
  have hG_mem : ∀ n : ℕ, G n ∈ {G : FiniteGraph | G.IsBoundedDegree Δ} := fun n ↦
    ⟨⟨0⟩, fun v ↦ by simp [G]⟩
  have hG_conv : IsBSConvergent G := by
    refine isBSConvergent_iff.mpr ⟨⟨Δ, hG_mem⟩, fun r α ↦ ?_⟩
    classical
    refine ⟨if α = rootFiniteBallClass then 1 else 0, ?_⟩
    have hconst : ∀ n : ℕ, (G n).neighborhoodDist r α =
        if α = rootFiniteBallClass then 1 else 0 := fun n ↦ by
      have h0 : ∀ x : (G n).V, (G n).rootedBallClass r x = rootFiniteBallClass := fun x ↦ by
        have _ : Subsingleton ((G n).rootedBall r x).base.V := ⟨fun u v ↦ Subtype.ext (by
          have hbot : ∀ w : ((G n).rootedBall r x).base.V, w.1 = x := fun w ↦ by
            by_contra hne
            have hmem := mem_closedBallFinset.mp w.2
            have hnotreach : ¬ (G n).graph.Reachable x w.1 := fun ⟨p⟩ ↦ by
              have hstep : ∀ y : (G n).V, (G n).graph.Walk x y → x = y := fun y q ↦ by
                cases q with | nil => rfl | cons hadj _ => simp [G] at hadj
              exact hne (hstep w.1 p).symm
            have hetop : (G n).graph.edist x w.1 = ⊤ :=
              edist_eq_top_of_not_reachable hnotreach
            simp [hetop] at hmem
          exact (hbot u).trans (hbot v).symm)⟩
        exact (G n).rootedBallClass_eq_rootFiniteBallClass_of_subsingleton r x
      split_ifs with hα
      · subst hα; rw [neighborhoodDist_def]
        have hfilt : (Finset.univ.filter fun x : (G n).V ↦
            (G n).rootedBallClass r x = rootFiniteBallClass) = Finset.univ := by
          ext x; simp [h0 x]
        rw [hfilt, Finset.card_univ, ← card_def]
        exact div_self (Nat.cast_ne_zero.mpr (hG_mem n).card_pos.ne')
      · exact (G n).neighborhoodDist_eq_zero_of_forall_ne r fun x ↦ by rw [h0 x]; exact Ne.symm hα
    simp_rw [hconst]; exact tendsto_const_nhds
  obtain ⟨L, hL⟩ := hest.tendsto_of_isBSConvergent (Δ := Δ) (fun _ h ↦ h) hG_mem hG_conv
  exact not_tendsto_alternating_parity (fun k ↦ by simp [cardParity, G, card_def])
    (fun k ↦ by simp [cardParity, G, card_def]) hL

/-- **Connected `[Nontrivial]` negative witness**: even when restricted to connected graphs with
`Nontrivial` vertex types and degree at most `Δ` (`2 ≤ Δ`), `cardParity` is not estimable. -/
theorem not_isEstimableOn_cardParity_connected_nontrivial {Δ : ℕ} (hΔ : 2 ≤ Δ) :
    ¬ IsEstimableOn
        {G : FiniteGraph | G.graph.Connected ∧ Nontrivial G.V ∧ G.IsBoundedDegree Δ}
        cardParity := by
  intro hest
  let G : ℕ → FiniteGraph := fun n ↦ ⟨Fin (n + 2), pathGraph (n + 2)⟩
  obtain ⟨L, hL⟩ := hest.tendsto_of_isBSConvergent (Δ := Δ)
    (fun _ (h : _root_.SimpleGraph.Connected _ ∧ Nontrivial _ ∧ IsBoundedDegree Δ _) ↦ h.2.2)
    (fun n ↦ ⟨connected_pathGraph_add_one (n + 1), (bsConvergesToDet_pathGraph.1 n).1,
      (bsConvergesToDet_pathGraph.1 n).2.mono hΔ⟩)
    bsConvergesToDet_pathGraph.2.isBSConvergent
  exact not_tendsto_alternating_parity (fun k ↦ by simp [cardParity, card_def])
    (fun k ↦ by simp [cardParity, card_def]) hL

end FiniteGraph

end PaperLib.SimpleGraph
