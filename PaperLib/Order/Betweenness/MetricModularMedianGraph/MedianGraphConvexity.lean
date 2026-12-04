module

public import PaperLib.Combinatorics.SimpleGraph.SquareComplex.Median
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Prod

import PaperLib.Order.Betweenness.MedianAlgebra.Basic
import PaperLib.Order.Betweenness.MedianAlgebra.Gate
import PaperLib.Order.Betweenness.MedianAlgebra.Separation
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Quotient
import Mathlib.Data.Nat.Find
import Mathlib.Data.Set.Card
import Mathlib.Data.Sym.Sym2
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic.FinCases

/-!
# Metric Betweenness, Median Graphs, Chepoi Convexity, and Isometric Hypercube Embeddings

Foundational metric-betweenness theory of median graphs (Avann, Mulder, Bandelt--Hedlíková,
Bandelt--van de Vel, Chepoi) on Mathlib's `SimpleGraph` carrier under standard Lean axioms:

1. **Metric intervals and median graphs**: geodesic intervals `metricInterval G u v`, strict
   metric betweenness laws, `IsMedianGraph G` (equivalent to `PaperLib.SimpleGraph.IsMedianGraph`),
   canonical `median`, bipartiteness, triangle-freeness, `K_{2,3}`-freeness, and the quadrangle
   condition.
2. **Products, trees, grids, and hypercubes**: `metricInterval_boxProd`, `IsMedianGraph.boxProd`,
   arbitrary trees (`IsMedianGraph.of_isTree`), grids, and finite hypercubes `hypercubeGraph ι`.
3. **Geodesic convexity, gated sets, and gated amalgamation**: `IsGeodesicallyConvex`, `IsGate`,
   `IsGated`, `gateProj`, and `isMedianGraph_of_gatedAmalgamation`.
4. **Edge half-spaces, median-algebra distributivity, and Djoković--Winkler `Θ`-classes**:
   geodesic convexity of `halfspaceLeft G a b`, five-variable distributivity `median_distrib`,
   gatedness of intervals, and the equivalence relation `DjokovicWinklerTheta` (`thetaSetoid`).
5. **Kakutani separation and isometric hypercube embedding `Q_{|E/Θ|}`**: separation of disjoint
   convex sets and gated-vs-convex pairs (`medianGraph_gatedConvexHalfspace_separation`), and the
   exact Hamming isometry `thetaCubeEmbed` into `Q_{|E/Θ|}`.
6. **Witnesses**: `pathGraph 3`, `cycleGraph 4` (median), `completeGraph (Fin 3)`, `cycleGraph 6`,
   and `completeBipartiteGraph (Fin 2) (Fin 3)` (non-median).
-/

public section

namespace PaperLib.Order.MedianBrunsLakserRPO

open _root_.SimpleGraph

/-! ### Section 1: Metric Intervals, Strict Metric Betweenness, and Median Graphs -/
section MetricInterval
variable {V : Type*} {G : SimpleGraph V}
/-- The geodesic metric interval `I(u, v)` in `G`: vertices on a shortest walk between `u` and `v`
(requiring reachability so disconnected pairs have empty interval). -/
@[expose] def metricInterval (G : SimpleGraph V) (u v : V) : Set V :=
  {w : V | G.Reachable u v ∧ G.Reachable u w ∧ G.Reachable w v ∧
    G.dist u w + G.dist w v = G.dist u v}
lemma metricInterval_def (G : SimpleGraph V) (u v : V) :
    metricInterval G u v = {w : V | G.Reachable u v ∧ G.Reachable u w ∧ G.Reachable w v ∧
      G.dist u w + G.dist w v = G.dist u v} := rfl
@[grind =] lemma mem_metricInterval_iff {u v w : V} :
    w ∈ metricInterval G u v ↔ G.Reachable u v ∧ G.Reachable u w ∧ G.Reachable w v ∧
      G.dist u w + G.dist w v = G.dist u v := Iff.rfl
theorem mem_metricInterval_iff_edist {u v w : V} :
    w ∈ metricInterval G u v ↔ G.edist u v ≠ ⊤ ∧ G.edist u w + G.edist w v = G.edist u v := by
  constructor
  · rintro ⟨huv, huw, hwv, hdist⟩
    refine ⟨edist_ne_top_iff_reachable.mpr huv, ?_⟩
    rw [← huw.coe_dist_eq_edist, ← hwv.coe_dist_eq_edist, ← huv.coe_dist_eq_edist,
      ← Nat.cast_add, hdist]
  · rintro ⟨htop, hedist⟩
    have huv := edist_ne_top_iff_reachable.mp htop
    have huw : G.Reachable u w :=
      edist_ne_top_iff_reachable.mp fun h ↦ htop (by rw [h, top_add] at hedist; exact hedist.symm)
    have hwv : G.Reachable w v :=
      edist_ne_top_iff_reachable.mp fun h ↦ htop (by rw [h, add_top] at hedist; exact hedist.symm)
    rw [← huw.coe_dist_eq_edist, ← hwv.coe_dist_eq_edist, ← huv.coe_dist_eq_edist,
      ← Nat.cast_add] at hedist
    exact ⟨huv, huw, hwv, Nat.cast_injective hedist⟩
theorem mem_metricInterval_iff_of_connected (hG : G.Connected) {u v w : V} :
    w ∈ metricInterval G u v ↔ G.dist u w + G.dist w v = G.dist u v := by
  simp only [mem_metricInterval_iff, hG u v, hG u w, hG w v, true_and]
theorem metricInterval_comm (G : SimpleGraph V) (u v : V) :
    metricInterval G u v = metricInterval G v u := by
  ext w; simp only [mem_metricInterval_iff]
  constructor <;> rintro ⟨huv, huw, hwv, hd⟩ <;> refine ⟨huv.symm, hwv.symm, huw.symm, ?_⟩ <;>
    simp only [dist_comm] at hd ⊢ <;> omega
@[simp] theorem metricInterval_self (G : SimpleGraph V) (u : V) :
    metricInterval G u u = {u} := by
  ext w; simp only [mem_metricInterval_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨_, huw, _,
    hd⟩ ↦ by rw [dist_self] at hd; exact (huw.dist_eq_zero_iff.mp (by omega)).symm,
    fun h ↦ h ▸ ⟨.refl w, .refl w, .refl w, by simp⟩⟩
theorem left_mem_metricInterval {u v : V} (huv : G.Reachable u v) : u ∈ metricInterval G u v :=
  ⟨huv, .refl u, huv, by simp⟩
theorem right_mem_metricInterval {u v : V} (huv : G.Reachable u v) : v ∈ metricInterval G u v :=
  ⟨huv, huv, .refl v, by simp⟩
theorem metricInterval_subset_of_mem {u v w : V} (hw : w ∈ metricInterval G u v) :
    metricInterval G u w ⊆ metricInterval G u v := fun x hx ↦ by
  rcases hw with ⟨huv, _, hwv, hdw⟩; rcases hx with ⟨_, hux, hxw, hdx⟩
  have := hxw.dist_triangle_left v; have := hux.dist_triangle_left v
  exact ⟨huv, hux, hxw.trans hwv, by omega⟩
theorem mem_metricInterval_right_of_mem_left {u v w x : V}
    (hw : w ∈ metricInterval G u v) (hx : x ∈ metricInterval G u w) :
    w ∈ metricInterval G x v := by
  rcases hw with ⟨_, _, hwv, hdw⟩; rcases hx with ⟨_, hux, hxw, hdx⟩
  have := hxw.dist_triangle_left v; have := hux.dist_triangle_left v
  exact ⟨hxw.trans hwv, hxw, hwv, by omega⟩
theorem metricInterval_inter_eq_singleton_of_mem {u v w : V} (hw : w ∈ metricInterval G u v) :
    metricInterval G u w ∩ metricInterval G w v = {w} := by
  ext x; simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨⟨_, hux, hxw, hdx₁⟩, ⟨_, _, _, hdx₂⟩⟩ ↦ ?_,
    fun h ↦ h.symm ▸ ⟨right_mem_metricInterval hw.2.1, left_mem_metricInterval hw.2.2.1⟩⟩
  rcases hw with ⟨_, _, _, hdw⟩; have := hux.dist_triangle_left v
  rw [dist_comm (u := w) (v := x)] at hdx₂; exact hxw.dist_eq_zero_iff.mp (by omega)
/-- Strict geodesic betweenness `B_G(u, w, v)` on a graph `G`. -/
@[expose] def strictMetricBetween (G : SimpleGraph V) (u w v : V) : Prop :=
  u ≠ w ∧ w ≠ v ∧ u ≠ v ∧ w ∈ metricInterval G u v
lemma strictMetricBetween_def (G : SimpleGraph V) (u w v : V) :
    strictMetricBetween G u w v = (u ≠ w ∧ w ≠ v ∧ u ≠ v ∧ w ∈ metricInterval G u v) := rfl
@[grind =] lemma strictMetricBetween_iff {u w v : V} :
    strictMetricBetween G u w v ↔ u ≠ w ∧ w ≠ v ∧ u ≠ v ∧ w ∈ metricInterval G u v := Iff.rfl
theorem strictMetricBetween_symm {u w v : V} (h : strictMetricBetween G u w v) :
    strictMetricBetween G v w u :=
  ⟨h.2.1.symm, h.1.symm, h.2.2.1.symm, by rw [metricInterval_comm]; exact h.2.2.2⟩
theorem strictMetricBetween_right_asymm {u w v : V} (h : strictMetricBetween G u w v) :
    ¬ strictMetricBetween G u v w := fun ⟨_, _, _, ⟨_, _, _, hd₂⟩⟩ ↦ by
  rcases h with ⟨_, hwv, _, ⟨_, _, hwv_r, hd₁⟩⟩
  rw [dist_comm (u := v) (v := w)] at hd₂; exact hwv (hwv_r.dist_eq_zero_iff.mp (by omega))
theorem strictMetricBetween_innerRightTrans {a b c d : V}
    (h₁ : strictMetricBetween G a b c) (h₂ : strictMetricBetween G a c d) :
    strictMetricBetween G a b d := by
  rcases h₁ with ⟨hab, hbc, hac, hmb⟩; rcases h₂ with ⟨_, hcd, had, hmc⟩
  refine ⟨hab, fun h ↦ ?_, had, metricInterval_subset_of_mem hmc hmb⟩
  subst h; exact strictMetricBetween_right_asymm ⟨hab, hbc, hac, hmb⟩ ⟨hac, hbc.symm, hab, hmc⟩
theorem strictMetricBetween_innerMidTrans {a b c d : V}
    (h₁ : strictMetricBetween G a b c) (h₂ : strictMetricBetween G a c d) :
    strictMetricBetween G b c d :=
  ⟨h₁.2.1, h₂.2.1, (strictMetricBetween_innerRightTrans h₁ h₂).2.1,
    mem_metricInterval_right_of_mem_left h₂.2.2.2 h₁.2.2.2⟩
end MetricInterval
section MedianGraphDefs
variable {V : Type*} {G : SimpleGraph V}
/-- A connected graph `G` is a **median graph** if every triple of vertices has a unique common
element in their three pairwise metric intervals. -/
@[expose] def IsMedianGraph (G : SimpleGraph V) : Prop :=
  G.Connected ∧ ∀ u v w : V,
    ∃! m : V, m ∈ metricInterval G u v ∩ metricInterval G v w ∩ metricInterval G w u
lemma isMedianGraph_def (G : SimpleGraph V) :
    IsMedianGraph G = (G.Connected ∧ ∀ u v w : V,
      ∃! m : V, m ∈ metricInterval G u v ∩ metricInterval G v w ∩ metricInterval G w u) := rfl
@[grind =] lemma isMedianGraph_iff :
    IsMedianGraph G ↔ G.Connected ∧ ∀ u v w : V,
      ∃! m : V, m ∈ metricInterval G u v ∩ metricInterval G v w ∩ metricInterval G w u := Iff.rfl
theorem isMedianGraph_iff_simpleGraphIsMedianGraph :
    IsMedianGraph G ↔ PaperLib.SimpleGraph.IsMedianGraph G := by
  rw [isMedianGraph_iff, PaperLib.SimpleGraph.isMedianGraph_iff]
  refine and_congr_right fun hconn ↦ forall₃_congr fun u v w ↦ existsUnique_congr fun m ↦ ?_
  simp only [Set.mem_inter_iff, mem_metricInterval_iff_of_connected hconn,
    PaperLib.SimpleGraph.isMedian_iff, eq_comm, and_assoc]
lemma IsMedianGraph.connected (hG : IsMedianGraph G) : G.Connected := hG.1
lemma IsMedianGraph.toSimpleGraph (hG : IsMedianGraph G) : PaperLib.SimpleGraph.IsMedianGraph G :=
  isMedianGraph_iff_simpleGraphIsMedianGraph.mp hG
lemma IsMedianGraph.existsUnique_median (hG : IsMedianGraph G) (u v w : V) :
    ∃! m : V, m ∈ metricInterval G u v ∩ metricInterval G v w ∩ metricInterval G w u := hG.2 u v w
/-- The canonical ternary median operation on a median graph `G`. -/
noncomputable def IsMedianGraph.median (hG : IsMedianGraph G) (u v w : V) : V :=
  (hG.existsUnique_median u v w).choose
lemma IsMedianGraph.median_mem_inter (hG : IsMedianGraph G) (u v w : V) :
    hG.median u v w ∈ metricInterval G u v ∩ metricInterval G v w ∩ metricInterval G w u :=
  (hG.existsUnique_median u v w).choose_spec.1
lemma IsMedianGraph.median_mem_left (hG : IsMedianGraph G) (u v w : V) :
    hG.median u v w ∈ metricInterval G u v := (hG.median_mem_inter u v w).1.1
lemma IsMedianGraph.median_mem_mid (hG : IsMedianGraph G) (u v w : V) :
    hG.median u v w ∈ metricInterval G v w := (hG.median_mem_inter u v w).1.2
lemma IsMedianGraph.median_mem_right (hG : IsMedianGraph G) (u v w : V) :
    hG.median u v w ∈ metricInterval G w u := (hG.median_mem_inter u v w).2
lemma IsMedianGraph.eq_median_of_mem_inter (hG : IsMedianGraph G) {u v w m : V}
    (hm : m ∈ metricInterval G u v ∩ metricInterval G v w ∩ metricInterval G w u) :
    m = hG.median u v w := (hG.existsUnique_median u v w).choose_spec.2 m hm
lemma IsMedianGraph.median_eq_of_mem_inter (hG : IsMedianGraph G) {u v w m : V}
    (hm : m ∈ metricInterval G u v ∩ metricInterval G v w ∩ metricInterval G w u) :
    hG.median u v w = m := (hG.eq_median_of_mem_inter hm).symm
theorem IsMedianGraph.median_comm_left (hG : IsMedianGraph G) (u v w : V) :
    hG.median u v w = hG.median v u w :=
  hG.eq_median_of_mem_inter ⟨⟨by rw [metricInterval_comm]; exact hG.median_mem_left u v w,
    by rw [metricInterval_comm]; exact hG.median_mem_right u v w⟩,
    by rw [metricInterval_comm]; exact hG.median_mem_mid u v w⟩
theorem IsMedianGraph.median_comm_right (hG : IsMedianGraph G) (u v w : V) :
    hG.median u v w = hG.median u w v :=
  hG.eq_median_of_mem_inter ⟨⟨by rw [metricInterval_comm]; exact hG.median_mem_right u v w,
    by rw [metricInterval_comm]; exact hG.median_mem_mid u v w⟩,
    by rw [metricInterval_comm]; exact hG.median_mem_left u v w⟩
theorem IsMedianGraph.median_rotate (hG : IsMedianGraph G) (u v w : V) :
    hG.median u v w = hG.median v w u :=
  (hG.median_comm_left u v w).trans (hG.median_comm_right v u w)
@[simp] theorem IsMedianGraph.median_self_left (hG : IsMedianGraph G) (u v : V) :
    hG.median u u v = u :=
  hG.median_eq_of_mem_inter ⟨⟨left_mem_metricInterval (hG.connected u u),
    left_mem_metricInterval (hG.connected u v)⟩, right_mem_metricInterval (hG.connected v u)⟩
@[simp] theorem IsMedianGraph.median_self_right (hG : IsMedianGraph G) (u v : V) :
    hG.median u v v = v := by rw [hG.median_rotate, hG.median_self_left]
@[simp] theorem IsMedianGraph.median_self_mid (hG : IsMedianGraph G) (u v : V) :
    hG.median u v u = u := by rw [hG.median_comm_right, hG.median_self_left]
theorem IsMedianGraph.mem_metricInterval_iff_median_eq (hG : IsMedianGraph G) {u v w : V} :
    w ∈ metricInterval G u v ↔ hG.median u v w = w :=
  ⟨fun hw ↦ hG.median_eq_of_mem_inter ⟨⟨hw, right_mem_metricInterval (hG.connected v w)⟩,
      left_mem_metricInterval (hG.connected w u)⟩, fun h ↦ h ▸ hG.median_mem_left u v w⟩
theorem IsMedianGraph.mem_metricInterval_iff_inter_eq (hG : IsMedianGraph G) {u v w : V} :
    w ∈ metricInterval G u v ↔ metricInterval G u w ∩ metricInterval G w v = {w} := by
  refine ⟨metricInterval_inter_eq_singleton_of_mem, fun heq ↦ ?_⟩
  have hm : hG.median u v w ∈ metricInterval G u w ∩ metricInterval G w v :=
    ⟨by rw [metricInterval_comm]; exact hG.median_mem_right u v w,
     by rw [metricInterval_comm]; exact hG.median_mem_mid u v w⟩
  rw [heq, Set.mem_singleton_iff] at hm; exact hG.mem_metricInterval_iff_median_eq.mpr hm
theorem IsMedianGraph.isMedianGraph_of_iso {W : Type*} {H : SimpleGraph W}
    (e : G ≃g H) (hG : IsMedianGraph G) : IsMedianGraph H := by
  rw [isMedianGraph_iff_simpleGraphIsMedianGraph, PaperLib.SimpleGraph.isMedianGraph_iff] at hG ⊢
  have : Nonempty W := ⟨e hG.1.nonempty.some⟩
  refine ⟨Connected.mk fun x y ↦ let ⟨p⟩ := hG.1 (e.symm x) (e.symm y)
    ⟨(p.map e.toHom).copy (e.apply_symm_apply x) (e.apply_symm_apply y)⟩, fun x y z ↦ ?_⟩
  rcases hG.2 (e.symm x) (e.symm y) (e.symm z) with ⟨m, hm, huniq⟩
  refine ⟨e m, ?_, fun m' hm' ↦ ?_⟩
  · rw [PaperLib.SimpleGraph.isMedian_iff] at hm ⊢
    simp only [← e.symm.dist_eq, RelIso.symm_apply_apply]; exact hm
  · dsimp only at hm'; rw [PaperLib.SimpleGraph.isMedian_iff] at hm'
    have hme : PaperLib.SimpleGraph.IsMedian G (e.symm x) (e.symm y) (e.symm z) (e.symm m') := by
      rw [PaperLib.SimpleGraph.isMedian_iff]; simp only [e.symm.dist_eq]; exact hm'
    exact (e.apply_symm_apply m').symm.trans (congrArg e (huniq (e.symm m') hme))
theorem IsMedianGraph.isBipartite (hG : IsMedianGraph G) : G.IsBipartite := by
  obtain ⟨c, hc⟩ := hG.toSimpleGraph.isBipartite
  rw [isBipartite_iff_exists_isBipartiteWith]
  refine ⟨{v | c v = false}, {v | c v = true},
    Set.disjoint_left.mpr fun _ h1 h2 ↦ Bool.false_ne_true (h1.symm.trans h2), fun u v huv ↦ ?_⟩
  cases hcu : c u <;> cases hcv : c v
  exacts [absurd (hcu.trans hcv.symm) (hc huv), Or.inl ⟨hcu, hcv⟩,
    Or.inr ⟨hcu, hcv⟩, absurd (hcu.trans hcv.symm) (hc huv)]
theorem IsMedianGraph.triangle_free (hG : IsMedianGraph G) : G.CliqueFree 3 := by
  classical
  intro s hs; rw [isNClique_iff] at hs
  obtain ⟨a, b, c, hab, hac, hbc, hseq⟩ := Finset.card_eq_three.mp hs.2; subst hseq
  exact hG.toSimpleGraph.triangle_free (hs.1 (by simp) (by simp) hab)
    (hs.1 (by simp) (by simp) hbc) (hs.1 (by simp) (by simp) hac.symm)
theorem IsMedianGraph.no_k23 (hG : IsMedianGraph G)
    {u₁ u₂ v₁ v₂ v₃ : V} (hu : u₁ ≠ u₂) (h12 : v₁ ≠ v₂) (h23 : v₂ ≠ v₃) (h31 : v₃ ≠ v₁)
    (ha₁ : G.Adj u₁ v₁) (ha₂ : G.Adj u₁ v₂) (ha₃ : G.Adj u₁ v₃)
    (hb₁ : G.Adj u₂ v₁) (hb₂ : G.Adj u₂ v₂) (hb₃ : G.Adj u₂ v₃) : False :=
  hG.toSimpleGraph.no_k23 hu h12 h23 h31 ha₁ ha₂ ha₃ hb₁ hb₂ hb₃
theorem IsMedianGraph.quadrangle_condition (hG : IsMedianGraph G)
    {x y z w : V} {k : ℕ} (hyz : y ≠ z) (hwy : G.Adj w y) (hwz : G.Adj w z)
    (hxy : G.dist x y = k) (hxz : G.dist x z = k) :
    ∃ m : V, G.Adj m y ∧ G.Adj m z ∧ G.dist x m + 1 = k :=
  hG.toSimpleGraph.quadrangle_condition hyz hwy hwz hxy hxz
end MedianGraphDefs

/-! ### Section 2: Cartesian Products, Trees, Grids, and Hypercubes -/
section ProductsTreesHypercubes
private lemma dist_boxProd {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {x y : V × W} (hG : G.Reachable x.1 y.1) (hH : H.Reachable x.2 y.2) :
    (G □ H).dist x y = G.dist x.1 y.1 + H.dist x.2 y.2 := by
  have he := edist_boxProd (G := G) (H := H) x y
  rw [← (reachable_boxProd.mpr ⟨hG, hH⟩).coe_dist_eq_edist,
    ← hG.coe_dist_eq_edist, ← hH.coe_dist_eq_edist, ← Nat.cast_add] at he
  exact Nat.cast_injective he
theorem metricInterval_boxProd {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W)
    (x y : V × W) :
    metricInterval (G □ H) x y = metricInterval G x.1 y.1 ×ˢ metricInterval H x.2 y.2 := by
  ext z; simp only [mem_metricInterval_iff, Set.mem_prod, reachable_boxProd]
  refine ⟨fun ⟨⟨hGxy, hHxy⟩, ⟨hGxz, hHxz⟩, ⟨hGzy, hHzy⟩, hd⟩ ↦ ?_,
    fun ⟨⟨hGxy, hGxz, hGzy, hdG⟩, ⟨hHxy, hHxz, hHzy, hdH⟩⟩ ↦ ⟨⟨hGxy, hHxy⟩, ⟨hGxz, hHxz⟩,
      ⟨hGzy, hHzy⟩, by rw [dist_boxProd hGxz hHxz, dist_boxProd hGzy hHzy,
        dist_boxProd hGxy hHxy]; omega⟩⟩
  rw [dist_boxProd hGxz hHxz, dist_boxProd hGzy hHzy, dist_boxProd hGxy hHxy] at hd
  have := hGxz.dist_triangle_left y.1; have := hHxz.dist_triangle_left y.2
  exact ⟨⟨hGxy, hGxz, hGzy, by omega⟩, ⟨hHxy, hHxz, hHzy, by omega⟩⟩
theorem IsMedianGraph.boxProd {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : IsMedianGraph G) (hH : IsMedianGraph H) : IsMedianGraph (G □ H) := by
  refine ⟨hG.connected.boxProd hH.connected, fun u v w ↦
    ⟨(hG.median u.1 v.1 w.1, hH.median u.2 v.2 w.2), ?_, fun m hm ↦ ?_⟩⟩
  · simp only [Set.mem_inter_iff, metricInterval_boxProd, Set.mem_prod]
    exact ⟨⟨⟨hG.median_mem_left _ _ _, hH.median_mem_left _ _ _⟩,
      ⟨hG.median_mem_mid _ _ _, hH.median_mem_mid _ _ _⟩⟩,
      ⟨hG.median_mem_right _ _ _, hH.median_mem_right _ _ _⟩⟩
  · simp only [Set.mem_inter_iff, metricInterval_boxProd, Set.mem_prod] at hm
    exact Prod.ext (hG.eq_median_of_mem_inter ⟨⟨hm.1.1.1, hm.1.2.1⟩, hm.2.1⟩)
      (hH.eq_median_of_mem_inter ⟨⟨hm.1.1.2, hm.1.2.2⟩, hm.2.2⟩)
private lemma isTree_dist_eq_path_length {V : Type*} {G : SimpleGraph V} (hT : G.IsTree)
    {u v : V} (p : G.Walk u v) (hp : p.IsPath) : p.length = G.dist u v := by
  obtain ⟨q, hq, hlen⟩ := hT.connected.exists_path_of_dist u v
  rw [(hT.existsUnique_path u v).unique hp hq, hlen]
private lemma isTree_mem_metricInterval_iff_mem_support {V : Type*} {G : SimpleGraph V}
    (hT : G.IsTree) {u v w : V} (p : G.Walk u v) (hp : p.IsPath) :
    w ∈ metricInterval G u v ↔ w ∈ p.support := by
  classical
  rw [mem_metricInterval_iff_of_connected hT.connected]
  refine ⟨fun hd ↦ ?_, fun hw ↦ ?_⟩
  · obtain ⟨p₁, _, hlen₁⟩ := hT.connected.exists_path_of_dist u w
    obtain ⟨p₂, _, hlen₂⟩ := hT.connected.exists_path_of_dist w v
    have hq := (p₁.append p₂).isPath_of_length_eq_dist (by simp [hlen₁, hlen₂, hd])
    rw [← (hT.existsUnique_path u v).unique hq hp, Walk.support_append]
    exact List.mem_append_left _ p₁.end_mem_support
  · rw [← isTree_dist_eq_path_length hT _ (hp.takeUntil hw),
      ← isTree_dist_eq_path_length hT _ (hp.dropUntil hw), ← isTree_dist_eq_path_length hT p hp,
      ← Walk.length_append, p.take_spec hw]
private lemma walk_append_isPath_of_inter_eq {V : Type*} {G : SimpleGraph V}
    {u m w : V} {p : G.Walk u m} {q : G.Walk m w}
    (hp : p.IsPath) (hq : q.IsPath) (hdisj : ∀ x, x ∈ p.support → x ∈ q.support → x = m) :
    (p.append q).IsPath := by
  rw [Walk.isPath_def, Walk.support_append]
  refine List.nodup_append.mpr ⟨hp.support_nodup, hq.support_nodup.tail, fun x hxp y hyq hxy ↦ ?_⟩
  subst hxy; have hxm := hdisj x hxp (List.mem_of_mem_tail hyq); subst hxm
  cases q with
  | nil => simp at hyq
  | cons _ _ =>
    have hnd := hq.support_nodup
    simp only [Walk.support_cons, List.nodup_cons, List.tail_cons] at hnd hyq; exact hnd.1 hyq
private lemma exists_min_dist_in_list {V : Type*} (G : SimpleGraph V) (w : V) :
    ∀ (l : List V), l ≠ [] → ∃ m ∈ l, ∀ x ∈ l, G.dist m w ≤ G.dist x w
  | [], h => absurd rfl h
  | [a], _ => ⟨a, by simp, fun x hx ↦ by simp only [List.mem_singleton] at hx; rw [hx]⟩
  | a :: b :: t, _ => by
    obtain ⟨m, hm, hmin⟩ := exists_min_dist_in_list G w (b :: t) (List.cons_ne_nil _ _)
    by_cases hle : G.dist a w ≤ G.dist m w
    · exact ⟨a, List.mem_cons_self, fun x hx ↦
        (List.mem_cons.mp hx).elim (fun h ↦ h ▸ le_rfl) fun h ↦ hle.trans (hmin x h)⟩
    · exact ⟨m, List.mem_cons_of_mem a hm, fun x hx ↦
        (List.mem_cons.mp hx).elim (fun h ↦ h ▸ by omega) (hmin x)⟩
/-- Every tree (finite or infinite) is a median graph. -/
theorem IsMedianGraph.of_isTree {V : Type*} {G : SimpleGraph V} (hT : G.IsTree) :
    IsMedianGraph G := by
  classical
  refine ⟨hT.connected, fun u v w ↦ ?_⟩
  obtain ⟨p, hp, _⟩ := hT.connected.exists_path_of_dist u v
  obtain ⟨m, hm_mem, hmin⟩ := exists_min_dist_in_list G w p.support (Walk.support_ne_nil p)
  obtain ⟨r, hr, _⟩ := hT.connected.exists_path_of_dist m w
  let p₁ := p.takeUntil m hm_mem; let p₂ := p.dropUntil m hm_mem
  have hdisj : ∀ {x : V}, x ∈ p.support → x ∈ r.support → x = m := fun hxp hxr ↦ by
    have hle := hmin _ hxp
    have hmw := (mem_metricInterval_iff_of_connected hT.connected).mp
      ((isTree_mem_metricInterval_iff_mem_support hT r hr).mpr hxr)
    exact (hT.connected.dist_eq_zero_iff.mp (by omega)).symm
  have hq₁ := walk_append_isPath_of_inter_eq (hp.takeUntil hm_mem) hr fun _ h1 h2 ↦
    hdisj (p.support_takeUntil_subset_support hm_mem h1) h2
  have hq₂ := walk_append_isPath_of_inter_eq (hp.dropUntil hm_mem).reverse hr fun _ h1 h2 ↦ by
    rw [Walk.support_reverse, List.mem_reverse] at h1
    exact hdisj (p.support_dropUntil_subset_support hm_mem h1) h2
  have hm_uv := (isTree_mem_metricInterval_iff_mem_support hT p hp).mpr hm_mem
  have hm_uw := (isTree_mem_metricInterval_iff_mem_support hT (p₁.append r) hq₁).mpr
    (by rw [Walk.support_append]; exact List.mem_append_left _ p₁.end_mem_support)
  have hm_vw := (isTree_mem_metricInterval_iff_mem_support hT (p₂.reverse.append r) hq₂).mpr
    (by rw [Walk.support_append]; exact List.mem_append_left _ p₂.reverse.end_mem_support)
  refine ⟨m, ⟨⟨hm_uv, hm_vw⟩, by rwa [metricInterval_comm]⟩, fun m' ⟨⟨hm'_uv, hm'_vw⟩, hm'_wu⟩ ↦ ?_⟩
  have hm'_mem := (isTree_mem_metricInterval_iff_mem_support hT p hp).mp hm'_uv
  rw [mem_metricInterval_iff_of_connected hT.connected] at hm_uv hm_uw hm_vw hm'_uv hm'_vw hm'_wu
  rw [dist_comm (u := v) (v := m)] at hm_vw; rw [dist_comm (u := v) (v := m')] at hm'_vw
  rw [dist_comm (u := w) (v := m'), dist_comm (u := m') (v := u), dist_comm (u := w) (v :=
    u)] at hm'_wu
  have hdeq : G.dist u m' = G.dist u m := by omega
  calc m' = p.getVert (p.takeUntil m' hm'_mem).length := (p.getVert_length_takeUntil hm'_mem).symm
    _ = p.getVert (p.takeUntil m hm_mem).length := by
      rw [isTree_dist_eq_path_length hT _ (hp.takeUntil hm'_mem),
        isTree_dist_eq_path_length hT _ (hp.takeUntil hm_mem), hdeq]
    _ = m := p.getVert_length_takeUntil hm_mem
theorem isMedianGraph_pathGraph {n : ℕ} (hn : 1 ≤ n) : IsMedianGraph (SimpleGraph.pathGraph n) :=
  IsMedianGraph.of_isTree (isTree_pathGraph.mpr (by omega))
theorem isMedianGraph_gridGraph {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    IsMedianGraph (SimpleGraph.pathGraph m □ SimpleGraph.pathGraph n) :=
  (isMedianGraph_pathGraph hm).boxProd (isMedianGraph_pathGraph hn)
/-- The hypercube graph `Q_ι` on Boolean functions `ι → Bool`, where two vertices are adjacent
iff they differ in a unique coordinate. -/
@[expose] def hypercubeGraph (ι : Type*) : SimpleGraph (ι → Bool) :=
  { Adj := fun x y ↦ ∃! i : ι, x i ≠ y i
    symm := ⟨fun _ _ ⟨i, hi, hu⟩ ↦ ⟨i, hi.symm, fun j hj ↦ hu j hj.symm⟩⟩
    loopless := ⟨fun _ ⟨_, hi, _⟩ ↦ hi rfl⟩ }
lemma hypercubeGraph_adj_iff {ι : Type*} {x y : ι → Bool} :
    (hypercubeGraph ι).Adj x y ↔ ∃! i : ι, x i ≠ y i := Iff.rfl
private lemma hypercubeGraph_adj_iff_hammingDist_eq_one {ι : Type*} [Fintype ι]
    {x y : ι → Bool} : (hypercubeGraph ι).Adj x y ↔ hammingDist x y = 1 := by
  classical
  rw [hypercubeGraph_adj_iff, hammingDist, Finset.card_eq_one]
  refine ⟨fun ⟨i, hi, hu⟩ ↦ ⟨i, by ext j; simp only [ne_eq, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_singleton]; exact ⟨hu j, fun h ↦ h ▸ hi⟩⟩,
    fun ⟨i, hs⟩ ↦ ⟨i, by simpa using (hs ▸ Finset.mem_singleton_self i :
      i ∈ Finset.univ.filter (fun j ↦ x j ≠ y j)), fun j hj ↦ by
        have : j ∈ Finset.univ.filter (fun k ↦ x k ≠ y k) := by simpa using hj
        rwa [hs, Finset.mem_singleton] at this⟩⟩
private lemma hammingDist_le_walk_length {ι : Type*} [Fintype ι]
    {x y : ι → Bool} (p : (hypercubeGraph ι).Walk x y) : hammingDist x y ≤ p.length := by
  induction p with
  | nil => simp
  | @cons a b c hab _ ih =>
    have := hypercubeGraph_adj_iff_hammingDist_eq_one.mp hab
    have := hammingDist_triangle a b c; simp only [Walk.length_cons]; omega
private lemma exists_hypercubeWalk_of_hammingDist {ι : Type*} [Fintype ι] :
    ∀ n : ℕ, ∀ x y : ι → Bool, hammingDist x y = n →
      ∃ p : (hypercubeGraph ι).Walk x y, p.length = n
  | 0, x, y, h => by have hxy := eq_of_hammingDist_eq_zero h; subst hxy; exact ⟨Walk.nil, rfl⟩
  | n + 1, x, y, h => by
    classical
    obtain ⟨i, hi⟩ := Finset.card_pos.mp
      (show 0 < (Finset.univ.filter (fun i ↦ x i ≠ y i)).card by rw [← hammingDist]; omega)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    let x' := Function.update x i (y i)
    have hadj : (hypercubeGraph ι).Adj x x' :=
      ⟨i, by simp [x', hi], fun j hj ↦ by_contra fun hne ↦ by simp [x', hne] at hj⟩
    have hfilt : Finset.univ.filter (fun j ↦ x' j ≠ y j) =
        (Finset.univ.filter (fun j ↦ x j ≠ y j)).erase i := by
      ext j; by_cases hji : j = i <;> simp [x', hji]
    obtain ⟨q, hq⟩ := exists_hypercubeWalk_of_hammingDist n x' y (by
      rw [hammingDist, hfilt,
        Finset.card_erase_of_mem (by simp [hi])]; rw [hammingDist] at h; omega)
    exact ⟨Walk.cons hadj q, by simp [hq]⟩
theorem hypercubeGraph_connected (ι : Type*) [Finite ι] : (hypercubeGraph ι).Connected := by
  let _ : Fintype ι := Fintype.ofFinite ι; have : Nonempty (ι → Bool) := ⟨fun _ ↦ false⟩
  exact Connected.mk fun x y ↦
    ⟨(exists_hypercubeWalk_of_hammingDist (hammingDist x y) x y rfl).choose⟩
theorem hypercubeGraph_dist_eq_hammingDist {ι : Type*} [Fintype ι] (x y : ι → Bool) :
    (hypercubeGraph ι).dist x y = hammingDist x y := le_antisymm
  (let ⟨p, hp⟩ := exists_hypercubeWalk_of_hammingDist (hammingDist x y) x y rfl
   (dist_le p).trans (le_of_eq hp))
  (let ⟨p, hp⟩ := (hypercubeGraph_connected ι).exists_walk_length_eq_dist x y
   (hammingDist_le_walk_length p).trans (le_of_eq hp))
theorem isMedianGraph_hypercubeGraph (ι : Type*) [Finite ι] :
    IsMedianGraph (hypercubeGraph ι) := by
  let _ : Fintype ι := Fintype.ofFinite ι; have hconn := hypercubeGraph_connected ι
  refine ⟨hconn, fun x y z ↦ ⟨Subcube.median x y z, ?_, fun m hm ↦ ?_⟩⟩
  · have hmem := (Subcube.mem_hammingInterval_inter_iff_eq_median x y z _).mpr rfl
    simp only [Set.mem_inter_iff, mem_metricInterval_iff_of_connected hconn,
      hypercubeGraph_dist_eq_hammingDist]; simp only [Subcube.mem_hammingInterval_iff] at hmem
    exact ⟨⟨hmem.1.symm, hmem.2.1.symm⟩, hmem.2.2.symm⟩
  · simp only [Set.mem_inter_iff, mem_metricInterval_iff_of_connected hconn,
      hypercubeGraph_dist_eq_hammingDist] at hm
    exact (Subcube.mem_hammingInterval_inter_iff_eq_median x y z m).mp
      ⟨hm.1.1.symm, hm.1.2.symm, hm.2.symm⟩
/-- Trees (finite or infinite), finite grids, and finite hypercubes are all median graphs. -/
theorem tree_and_hypercube_isMedianGraph :
    (∀ {V : Type*} {T : SimpleGraph V}, T.IsTree → IsMedianGraph T) ∧
    (∀ {m n : ℕ}, 1 ≤ m → 1 ≤ n →
      IsMedianGraph (SimpleGraph.pathGraph m □ SimpleGraph.pathGraph n)) ∧
    (∀ (ι : Type*) [Finite ι], IsMedianGraph (hypercubeGraph ι)) :=
  ⟨fun hT ↦ IsMedianGraph.of_isTree hT, fun hm hn ↦ isMedianGraph_gridGraph hm hn,
   fun ι _ ↦ isMedianGraph_hypercubeGraph ι⟩
end ProductsTreesHypercubes

/-! ### Section 3: Geodesic Convexity, Gated Sets, and Gated Amalgamation -/
section GeodesicConvexityGated
variable {V : Type*} {G : SimpleGraph V}
/-- A vertex subset `S` is **geodesically convex** if it contains every metric interval between
pairs of its vertices. -/
@[expose] def IsGeodesicallyConvex (G : SimpleGraph V) (S : Set V) : Prop :=
  ∀ ⦃u : V⦄, u ∈ S → ∀ ⦃v : V⦄, v ∈ S → metricInterval G u v ⊆ S
lemma isGeodesicallyConvex_def (G : SimpleGraph V) (S : Set V) :
    IsGeodesicallyConvex G S =
      (∀ ⦃u : V⦄, u ∈ S → ∀ ⦃v : V⦄, v ∈ S → metricInterval G u v ⊆ S) := rfl
@[grind =] lemma isGeodesicallyConvex_iff {S : Set V} :
    IsGeodesicallyConvex G S ↔
      ∀ ⦃u : V⦄, u ∈ S → ∀ ⦃v : V⦄, v ∈ S → metricInterval G u v ⊆ S := Iff.rfl
theorem isGeodesicallyConvex_empty (G : SimpleGraph V) : IsGeodesicallyConvex G ∅ :=
  fun _ hu ↦ False.elim hu
theorem isGeodesicallyConvex_singleton (G : SimpleGraph V) (u : V) :
    IsGeodesicallyConvex G {u} := fun _ ha _ hb _ hw ↦ by
  rw [Set.mem_singleton_iff] at ha hb; subst ha; subst hb; simpa only [metricInterval_self] using hw
theorem isGeodesicallyConvex_univ (G : SimpleGraph V) : IsGeodesicallyConvex G Set.univ :=
  fun _ _ _ _ _ _ ↦ trivial
theorem IsGeodesicallyConvex.inter {S T : Set V}
    (hS : IsGeodesicallyConvex G S) (hT : IsGeodesicallyConvex G T) :
    IsGeodesicallyConvex G (S ∩ T) := fun _ hu _ hv _ hw ↦ ⟨hS hu.1 hv.1 hw, hT hu.2 hv.2 hw⟩
theorem IsGeodesicallyConvex.sInter {ℭ : Set (Set V)}
    (hℭ : ∀ S ∈ ℭ, IsGeodesicallyConvex G S) : IsGeodesicallyConvex G (⋂₀ ℭ) :=
  fun _ hu _ hv _ hw S hS ↦ hℭ S hS (hu S hS) (hv S hS) hw
/-- A vertex `g ∈ S` is a **gate** of `x` in `S` if `g ∈ metricInterval G x y` for all `y ∈ S`. -/
@[expose] def IsGate (G : SimpleGraph V) (S : Set V) (x g : V) : Prop :=
  g ∈ S ∧ ∀ y ∈ S, g ∈ metricInterval G x y
lemma isGate_def (G : SimpleGraph V) (S : Set V) (x g : V) :
    IsGate G S x g = (g ∈ S ∧ ∀ y ∈ S, g ∈ metricInterval G x y) := rfl
@[grind =] lemma isGate_iff {S : Set V} {x g : V} :
    IsGate G S x g ↔ g ∈ S ∧ ∀ y ∈ S, g ∈ metricInterval G x y := Iff.rfl
theorem IsGate.unique {S : Set V} {x g₁ g₂ : V}
    (h₁ : IsGate G S x g₁) (h₂ : IsGate G S x g₂) : g₁ = g₂ := by
  rcases h₁.2 g₂ h₂.1 with ⟨_, _, hg₁₂, hd₁⟩; rcases h₂.2 g₁ h₁.1 with ⟨_, _, _, hd₂⟩
  rw [dist_comm (u := g₂) (v := g₁)] at hd₂; exact (hg₁₂.dist_eq_zero_iff).mp (by omega)
theorem isGate_of_mem {S : Set V} {x : V} (hG : G.Connected) (hx : x ∈ S) : IsGate G S x x :=
  ⟨hx, fun y _ ↦ left_mem_metricInterval (hG x y)⟩
/-- A subset `S` is **gated** in `G` if every vertex `x` admits a gate in `S`. -/
@[expose] def IsGated (G : SimpleGraph V) (S : Set V) : Prop := ∀ x : V, ∃ g : V, IsGate G S x g
lemma isGated_def (G : SimpleGraph V) (S : Set V) :
    IsGated G S = (∀ x : V, ∃ g : V, IsGate G S x g) := rfl
@[grind =] lemma isGated_iff {S : Set V} :
    IsGated G S ↔ ∀ x : V, ∃ g : V, IsGate G S x g := Iff.rfl
theorem IsGated.nonempty [Nonempty V] {S : Set V} (hS : IsGated G S) : S.Nonempty :=
  let ⟨g, hg, _⟩ := hS (Classical.arbitrary V); ⟨g, hg⟩
theorem IsGated.isGeodesicallyConvex {S : Set V} (hS : IsGated G S) :
    IsGeodesicallyConvex G S := by
  intro u hu v hv w hw; obtain ⟨g, hgS, hgate⟩ := hS w
  rcases hw with ⟨_, _, _, hdw⟩; rcases hgate u hu with ⟨_, hwg, hgu, hdu⟩
  rcases hgate v hv with ⟨_, _, _, hdv⟩; have htri := hgu.symm.dist_triangle_left v
  rw [dist_comm (u := u) (v := w)] at hdw; rw [dist_comm (u := u) (v := g)] at htri
  exact ((hwg.dist_eq_zero_iff).mp (by omega)) ▸ hgS
/-- The canonical gate projection onto a gated subset `S` of `G`. -/
@[expose] noncomputable def gateProj (G : SimpleGraph V) (S : Set V) (hS : IsGated G S)
    (x : V) : V := (hS x).choose
lemma gateProj_def (G : SimpleGraph V) (S : Set V) (hS : IsGated G S) :
    gateProj G S hS = fun x ↦ (hS x).choose := rfl
theorem isGate_gateProj (G : SimpleGraph V) (S : Set V) (hS : IsGated G S) (x : V) :
    IsGate G S x (gateProj G S hS x) := (hS x).choose_spec
theorem gateProj_mem (G : SimpleGraph V) (S : Set V) (hS : IsGated G S) (x : V) :
    gateProj G S hS x ∈ S := (isGate_gateProj G S hS x).1
theorem gateProj_of_mem {S : Set V} (hG : G.Connected) (hS : IsGated G S) {x : V} (hx : x ∈ S) :
    gateProj G S hS x = x := (isGate_gateProj G S hS x).unique (isGate_of_mem hG hx)
theorem gateProj_idem {S : Set V} (hG : G.Connected) (hS : IsGated G S) (x : V) :
    gateProj G S hS (gateProj G S hS x) = gateProj G S hS x :=
  gateProj_of_mem hG hS (gateProj_mem G S hS x)
theorem eq_gateProj_iff {S : Set V} (hS : IsGated G S) {x g : V} :
    g = gateProj G S hS x ↔ IsGate G S x g :=
  ⟨fun h ↦ h ▸ isGate_gateProj G S hS x, fun h ↦ h.unique (isGate_gateProj G S hS x)⟩
theorem isGated_singleton (hG : G.Connected) (u : V) : IsGated G {u} :=
  fun x ↦ ⟨u, Set.mem_singleton u, fun y hy ↦ by
    rw [Set.mem_singleton_iff] at hy; rw [hy]; exact right_mem_metricInterval (hG x u)⟩
theorem isGated_univ (hG : G.Connected) : IsGated G Set.univ :=
  fun x ↦ ⟨x, trivial, fun y _ ↦ left_mem_metricInterval (hG x y)⟩
section GatedAmalgamation
private def walkMapInduce {G : SimpleGraph V} {A : Set V} {u v : A}
    (p : (G.induce A).Walk u v) : G.Walk u.1 v.1 := p.map (Embedding.induce A).toHom
private lemma walkMapInduce_length {G : SimpleGraph V} {A : Set V} {u v : A}
    (p : (G.induce A).Walk u v) : (walkMapInduce p).length = p.length := Walk.length_map _ _
private lemma walkMapInduce_support {G : SimpleGraph V} {A : Set V} {u v : A}
    (p : (G.induce A).Walk u v) : (walkMapInduce p).support = p.support.map Subtype.val :=
  Walk.support_map _ _
private lemma walk_induce_of_subset {G : SimpleGraph V} {A : Set V} {u v : V}
    (hu : u ∈ A) (hv : v ∈ A) (p : G.Walk u v) (hp : ∀ x ∈ p.support, x ∈ A) :
    ∃ q : (G.induce A).Walk ⟨u, hu⟩ ⟨v, hv⟩, q.length = p.length := by
  induction p with
  | nil => exact ⟨Walk.nil, rfl⟩
  | @cons a b c hab q ih =>
    have hb : b ∈ A := hp b (by simp)
    obtain ⟨q', hq'⟩ := ih hb hv (fun x hx ↦ hp x (List.mem_cons_of_mem a hx))
    exact ⟨Walk.cons (show (G.induce A).Adj ⟨a, hu⟩ ⟨b, hb⟩ from hab) q', by simp [hq']⟩
private lemma induce_dist_le_of_isGated_inter {G : SimpleGraph V} {A B : Set V}
    (hB : (G.induce B).Connected) (hGateB : IsGated (G.induce B) {x : B | (x : V) ∈ A})
    {u v : V} (huA : u ∈ A) (huB : u ∈ B) (hvA : v ∈ A) (hvB : v ∈ B) :
    (G.induce A).dist ⟨u, huA⟩ ⟨v, hvA⟩ ≤ (G.induce B).dist ⟨u, huB⟩ ⟨v, hvB⟩ := by
  classical
  obtain ⟨p, hp⟩ := hB.exists_walk_length_eq_dist ⟨u, huB⟩ ⟨v, hvB⟩
  obtain ⟨q, hq⟩ := walk_induce_of_subset huA hvA (walkMapInduce p) (fun x hx ↦ by
    rw [walkMapInduce_support, List.mem_map] at hx; rcases hx with ⟨y, hy, rfl⟩
    refine hGateB.isGeodesicallyConvex (show (⟨u, huB⟩ : B) ∈ {x : B | (x : V) ∈ A} from huA)
      (show (⟨v, hvB⟩ : B) ∈ {x : B | (x : V) ∈ A} from hvA)
      ((mem_metricInterval_iff_of_connected hB).mpr ?_)
    have := length_eq_dist_of_subwalk hp (p.isSubwalk_takeUntil hy)
    have := length_eq_dist_of_subwalk hp (p.isSubwalk_dropUntil hy)
    have hsp := congrArg Walk.length (p.take_spec hy); rw [Walk.length_append] at hsp; omega)
  calc (G.induce A).dist ⟨u, huA⟩ ⟨v, hvA⟩ ≤ q.length := dist_le q
    _ = (G.induce B).dist ⟨u, huB⟩ ⟨v, hvB⟩ := by rw [hq, walkMapInduce_length, hp]
private lemma gatedAmalgamation_structure {G : SimpleGraph V} {A B : Set V}
    (hUnion : A ∪ B = Set.univ) (hInter : (A ∩ B).Nonempty)
    (hNoCross : ∀ ⦃a b : V⦄, a ∈ A \ B → b ∈ B \ A → ¬ G.Adj a b)
    (hA : (G.induce A).Connected) (hB : (G.induce B).Connected)
    (hGateA : IsGated (G.induce A) {x : A | (x : V) ∈ B})
    (hGateB : IsGated (G.induce B) {x : B | (x : V) ∈ A}) :
    G.Connected ∧ IsGated G A ∧
      ∀ {x y : V} (hx : x ∈ A) (hy : y ∈ A), G.dist x y = (G.induce A).dist ⟨x, hx⟩ ⟨y, hy⟩ := by
  classical
  have hmemAB : ∀ x : V, x ∈ A ∨ x ∈ B := fun x ↦ by
    have : x ∈ A ∪ B := hUnion.symm ▸ Set.mem_univ x; exact this
  let πB := gateProj (G.induce B) {x : B | (x : V) ∈ A} hGateB
  have hπB_A : ∀ y : B, (πB y : V) ∈ A := fun y ↦ gateProj_mem _ _ hGateB y
  let πBA : B → A := fun y ↦ ⟨(πB y : V), hπB_A y⟩
  have hπB_d : ∀ (y c : B), (c : V) ∈ A →
      (G.induce B).dist y (πB y) + (G.induce B).dist (πB y) c = (G.induce B).dist y c :=
    fun y c hc ↦ (mem_metricInterval_iff_of_connected hB).mp ((isGate_gateProj _ _ hGateB y).2 c hc)
  have hdistC : ∀ (u v : V) (huA : u ∈ A) (huB : u ∈ B) (hvA : v ∈ A) (hvB : v ∈ B),
      (G.induce A).dist ⟨u, huA⟩ ⟨v, hvA⟩ = (G.induce B).dist ⟨u, huB⟩ ⟨v, hvB⟩ :=
    fun u v huA huB hvA hvB ↦ le_antisymm
      (induce_dist_le_of_isGated_inter hB hGateB huA huB hvA hvB)
      (induce_dist_le_of_isGated_inter hA hGateA huB huA hvB hvA)
  have hdistπ : ∀ x y : B, (G.induce A).dist (πBA x) (πBA y) = (G.induce B).dist (πB x) (πB y) :=
    fun x y ↦ by simpa only [Subtype.eta] using hdistC _ _ (hπB_A x) (πB x).2 (hπB_A y) (πB y).2
  let δ : V → V → ℕ := fun x y ↦
    if hx : x ∈ A then
      if hy : y ∈ A then (G.induce A).dist ⟨x, hx⟩ ⟨y, hy⟩
      else (G.induce A).dist ⟨x, hx⟩ (πBA ⟨y, (hmemAB y).resolve_left hy⟩) +
        (G.induce B).dist (πB ⟨y, (hmemAB y).resolve_left hy⟩) ⟨y, (hmemAB y).resolve_left hy⟩
    else if hy : y ∈ B then (G.induce B).dist ⟨x, (hmemAB x).resolve_left hx⟩ ⟨y, hy⟩
    else (G.induce B).dist ⟨x, (hmemAB x).resolve_left hx⟩ (πB ⟨x, (hmemAB x).resolve_left hx⟩) +
      (G.induce A).dist (πBA ⟨x, (hmemAB x).resolve_left hx⟩) ⟨y, (hmemAB y).resolve_right hy⟩
  have hδ_AA : ∀ {x y : V} (hx : x ∈ A) (hy : y ∈ A), δ x y = (G.induce A).dist ⟨x, hx⟩ ⟨y, hy⟩ :=
    fun hx hy ↦ by simp [δ, hx, hy]
  have hδ_AB : ∀ {x y : V} (hx : x ∈ A) (hy : y ∈ B),
      δ x y = (G.induce A).dist ⟨x, hx⟩ (πBA ⟨y, hy⟩) + (G.induce B).dist (πB ⟨y, hy⟩) ⟨y, hy⟩ := by
    intro x y hx hy; by_cases hyA : y ∈ A
    · have hfix : πB ⟨y, hy⟩ = ⟨y, hy⟩ :=
        gateProj_of_mem hB hGateB (show (⟨y, hy⟩ : B) ∈ {z : B | (z : V) ∈ A} from hyA)
      have hfix' : πBA ⟨y, hy⟩ = ⟨y, hyA⟩ :=
        Subtype.ext (show ((πB ⟨y, hy⟩ : B) : V) = y from congrArg Subtype.val hfix)
      rw [hδ_AA hx hyA, hfix', hfix]; simp
    · simp [δ, hx, hyA]
  have hδ_BB : ∀ {x y : V} (hx : x ∈ B) (hy : y ∈ B),
      δ x y = (G.induce B).dist ⟨x, hx⟩ ⟨y, hy⟩ := by
    intro x y hx hy; by_cases hxA : x ∈ A
    · rw [hδ_AB hxA hy]; have h1 := hπB_d ⟨y, hy⟩ ⟨x, hx⟩ hxA
      have h2 := hdistC x (πB ⟨y, hy⟩ : V) hxA hx (hπB_A ⟨y, hy⟩) (πB ⟨y, hy⟩).2
      simp only [Subtype.eta] at h2; dsimp only [πBA]
      rw [dist_comm (u := (⟨y, hy⟩ : B)) (v := (⟨x, hx⟩ : B)),
        dist_comm (u := (⟨y, hy⟩ : B)) (v := πB ⟨y, hy⟩),
        dist_comm (u := πB ⟨y, hy⟩) (v := (⟨x, hx⟩ : B))] at h1; omega
    · simp [δ, hxA, hy]
  have hδ_BA : ∀ {x y : V} (hx : x ∈ B) (hy : y ∈ A),
      δ x y = (G.induce B).dist ⟨x, hx⟩ (πB ⟨x, hx⟩) + (G.induce A).dist (πBA ⟨x, hx⟩) ⟨y, hy⟩ := by
    intro x y hx hy; by_cases hxA : x ∈ A
    · have hfix : πB ⟨x, hx⟩ = ⟨x, hx⟩ :=
        gateProj_of_mem hB hGateB (show (⟨x, hx⟩ : B) ∈ {z : B | (z : V) ∈ A} from hxA)
      have hfix' : πBA ⟨x, hx⟩ = ⟨x, hxA⟩ :=
        Subtype.ext (show ((πB ⟨x, hx⟩ : B) : V) = x from congrArg Subtype.val hfix)
      rw [hδ_AA hxA hy, hfix', hfix]; simp
    · by_cases hyB : y ∈ B
      · rw [hδ_BB hx hyB]; have h1 := hπB_d ⟨x, hx⟩ ⟨y, hyB⟩ hy
        have h2 := hdistC (πB ⟨x, hx⟩ : V) y (hπB_A ⟨x, hx⟩) (πB ⟨x, hx⟩).2 hy hyB
        simp only [Subtype.eta] at h2; dsimp only [πBA]; omega
      · simp [δ, hxA, hyB]
  have hδ_tri : ∀ x y z : V, δ x z ≤ δ x y + δ y z := by
    intro x y z; rcases hmemAB x with hxA | hxB <;> rcases hmemAB y with hyA | hyB <;>
      rcases hmemAB z with hzA | hzB
    · rw [hδ_AA hxA hzA, hδ_AA hxA hyA, hδ_AA hyA hzA]; exact hA.dist_triangle
    · rw [hδ_AB hxA hzB, hδ_AA hxA hyA, hδ_AB hyA hzB]
      have := hA.dist_triangle (u := ⟨x, hxA⟩) (v := ⟨y, hyA⟩) (w := πBA ⟨z, hzB⟩); omega
    · rw [hδ_AA hxA hzA, hδ_AB hxA hyB, hδ_BA hyB hzA]
      have := hA.dist_triangle (u := ⟨x, hxA⟩) (v := πBA ⟨y, hyB⟩) (w := ⟨z, hzA⟩); omega
    · rw [hδ_AB hxA hzB, hδ_AB hxA hyB, hδ_BB hyB hzB]
      have h1 := hπB_d ⟨z, hzB⟩ (πB ⟨y, hyB⟩) (hπB_A ⟨y, hyB⟩); have := hdistπ ⟨y, hyB⟩ ⟨z, hzB⟩
      have := hA.dist_triangle (u := ⟨x, hxA⟩) (v := πBA ⟨y, hyB⟩) (w := πBA ⟨z, hzB⟩)
      have := hB.dist_triangle (u := πB ⟨y, hyB⟩) (v := ⟨y, hyB⟩) (w := ⟨z, hzB⟩)
      rw [dist_comm (u := ⟨z, hzB⟩) (v := πB ⟨z, hzB⟩),
        dist_comm (u := πB ⟨z, hzB⟩) (v := πB ⟨y, hyB⟩),
        dist_comm (u := ⟨z, hzB⟩) (v := πB ⟨y, hyB⟩)] at h1; omega
    · rw [hδ_BA hxB hzA, hδ_BA hxB hyA, hδ_AA hyA hzA]
      have := hA.dist_triangle (u := πBA ⟨x, hxB⟩) (v := ⟨y, hyA⟩) (w := ⟨z, hzA⟩); omega
    · rw [hδ_BB hxB hzB, hδ_BA hxB hyA, hδ_AB hyA hzB]; have := hdistπ ⟨x, hxB⟩ ⟨z, hzB⟩
      have := hA.dist_triangle (u := πBA ⟨x, hxB⟩) (v := ⟨y, hyA⟩) (w := πBA ⟨z, hzB⟩)
      have := hB.dist_triangle (u := ⟨x, hxB⟩) (v := πB ⟨x, hxB⟩) (w := ⟨z, hzB⟩)
      have := hB.dist_triangle (u := πB ⟨x, hxB⟩) (v := πB ⟨z, hzB⟩) (w := ⟨z, hzB⟩); omega
    · rw [hδ_BA hxB hzA, hδ_BB hxB hyB, hδ_BA hyB hzA]
      have := hπB_d ⟨x, hxB⟩ (πB ⟨y, hyB⟩) (hπB_A ⟨y, hyB⟩); have := hdistπ ⟨x, hxB⟩ ⟨y, hyB⟩
      have := hA.dist_triangle (u := πBA ⟨x, hxB⟩) (v := πBA ⟨y, hyB⟩) (w := ⟨z, hzA⟩)
      have := hB.dist_triangle (u := ⟨x, hxB⟩) (v := ⟨y, hyB⟩) (w := πB ⟨y, hyB⟩); omega
    · rw [hδ_BB hxB hzB, hδ_BB hxB hyB, hδ_BB hyB hzB]; exact hB.dist_triangle
  have hδ_adj : ∀ {u v : V}, G.Adj u v → δ u v ≤ 1 := fun {u v} huv ↦ by
    by_cases huA : u ∈ A <;> by_cases hvA : v ∈ A
    · rw [hδ_AA huA hvA]; exact le_of_eq (dist_eq_one_iff_adj.mpr huv)
    · by_cases huB : u ∈ B
      · rw [hδ_BB huB ((hmemAB v).resolve_left hvA)]; exact le_of_eq (dist_eq_one_iff_adj.mpr huv)
      · exact False.elim (hNoCross ⟨huA, huB⟩ ⟨(hmemAB v).resolve_left hvA, hvA⟩ huv)
    · by_cases hvB : v ∈ B
      · rw [hδ_BB ((hmemAB u).resolve_left huA) hvB]; exact le_of_eq (dist_eq_one_iff_adj.mpr huv)
      · exact False.elim (hNoCross ⟨hvA, hvB⟩ ⟨(hmemAB u).resolve_left huA, huA⟩ huv.symm)
    · rw [hδ_BB ((hmemAB u).resolve_left huA) ((hmemAB v).resolve_left hvA)]
      exact le_of_eq (dist_eq_one_iff_adj.mpr huv)
  have hδ_le_walk : ∀ {x y : V} (p : G.Walk x y), δ x y ≤ p.length := fun p ↦ by
    induction p with
    | @nil a => rcases hmemAB a with h | h <;> simp [hδ_AA, hδ_BB, h]
    | @cons a b c hab _ ih => have := hδ_adj hab; have := hδ_tri a b c; simp; omega
  have hexists_walk : ∀ x y : V, ∃ p : G.Walk x y, p.length = δ x y := fun x y ↦ by
    rcases hmemAB x with hxA | hxB <;> rcases hmemAB y with hyA | hyB
    · obtain ⟨p, hp⟩ := hA.exists_walk_length_eq_dist ⟨x, hxA⟩ ⟨y, hyA⟩
      exact ⟨walkMapInduce p, by rw [walkMapInduce_length, hp, hδ_AA hxA hyA]⟩
    · obtain ⟨p₁, hp₁⟩ := hA.exists_walk_length_eq_dist ⟨x, hxA⟩ (πBA ⟨y, hyB⟩)
      obtain ⟨p₂, hp₂⟩ := hB.exists_walk_length_eq_dist (πB ⟨y, hyB⟩) ⟨y, hyB⟩
      exact ⟨(walkMapInduce p₁).append (walkMapInduce p₂), by
        rw [Walk.length_append, walkMapInduce_length, walkMapInduce_length, hp₁, hp₂,
          hδ_AB hxA hyB]⟩
    · obtain ⟨p₁, hp₁⟩ := hB.exists_walk_length_eq_dist ⟨x, hxB⟩ (πB ⟨x, hxB⟩)
      obtain ⟨p₂, hp₂⟩ := hA.exists_walk_length_eq_dist (πBA ⟨x, hxB⟩) ⟨y, hyA⟩
      exact ⟨(walkMapInduce p₁).append (walkMapInduce p₂), by
        rw [Walk.length_append, walkMapInduce_length, walkMapInduce_length, hp₁, hp₂,
          hδ_BA hxB hyA]⟩
    · obtain ⟨p, hp⟩ := hB.exists_walk_length_eq_dist ⟨x, hxB⟩ ⟨y, hyB⟩
      exact ⟨walkMapInduce p, by rw [walkMapInduce_length, hp, hδ_BB hxB hyB]⟩
  have : Nonempty V := ⟨hInter.some⟩
  have hconn : G.Connected := Connected.mk fun x y ↦ ⟨(hexists_walk x y).choose⟩
  have hdist_eq : ∀ x y : V, G.dist x y = δ x y := fun x y ↦ le_antisymm
    (let ⟨p, hp⟩ := hexists_walk x y; (dist_le p).trans (le_of_eq hp))
    (let ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist x y; (hδ_le_walk p).trans (le_of_eq hp))
  refine ⟨hconn, fun x ↦ ?_, fun hx hy ↦ (hdist_eq _ _).trans (hδ_AA hx hy)⟩
  rcases hmemAB x with hxA | hxB
  · exact ⟨x, isGate_of_mem hconn hxA⟩
  · exact ⟨(πB ⟨x, hxB⟩ : V), hπB_A ⟨x, hxB⟩, fun a ha ↦ by
      rw [mem_metricInterval_iff_of_connected hconn, hdist_eq, hdist_eq, hdist_eq,
        hδ_BB hxB (πB ⟨x, hxB⟩).2, hδ_AA (hπB_A ⟨x, hxB⟩) ha, hδ_BA hxB ha]⟩
private lemma existsUnique_median_of_isGated_isometric {G : SimpleGraph V} {A : Set V}
    (hconn : G.Connected) (hA : IsMedianGraph (G.induce A)) (hGate : IsGated G A)
    (hiso : ∀ {x y : V} (hx : x ∈ A) (hy : y ∈ A), G.dist x y = (G.induce A).dist ⟨x, hx⟩ ⟨y, hy⟩)
    {u v w : V} (hu : u ∈ A) (hv : v ∈ A) :
    ∃! m : V, m ∈ metricInterval G u v ∩ metricInterval G v w ∩ metricInterval G w u := by
  let g : A := ⟨gateProj G A hGate w, gateProj_mem G A hGate w⟩
  have hgw : ∀ a : A, G.dist a.1 w = (G.induce A).dist a g + G.dist g.1 w := fun a ↦ by
    have h1 := (mem_metricInterval_iff_of_connected hconn).mp
      ((isGate_gateProj G A hGate w).2 a.1 a.2)
    rw [dist_comm (u := w) (v := g.1), dist_comm (u := w) (v := a.1),
      dist_comm (u := g.1) (v := a.1)] at h1
    rw [← h1, hiso a.2 g.2]; simp only [Subtype.eta]; omega
  have hiff : ∀ m : A, (m.1 ∈ metricInterval G u v ∩ metricInterval G v w ∩ metricInterval G w u) ↔
      (m ∈ metricInterval (G.induce A) ⟨u, hu⟩ ⟨v, hv⟩ ∩
        metricInterval (G.induce A) ⟨v, hv⟩ g ∩ metricInterval (G.induce A) g ⟨u, hu⟩) := fun m ↦ by
    simp only [Set.mem_inter_iff, mem_metricInterval_iff_of_connected hconn,
      mem_metricInterval_iff_of_connected hA.connected]
    rw [dist_comm (u := w) (v := m.1), dist_comm (u := w) (v := u), dist_comm (u := g) (v := m),
      dist_comm (u := g) (v := ⟨u, hu⟩), hiso hu m.2, hiso m.2 hv, hiso hu hv, hiso hv m.2,
      hiso m.2 hu, hgw m, hgw ⟨v, hv⟩, hgw ⟨u, hu⟩, dist_comm (u := m) (v := ⟨u, hu⟩)]
    simp only [Subtype.eta]; omega
  obtain ⟨m₀, hm₀, huniq⟩ := hA.existsUnique_median ⟨u, hu⟩ ⟨v, hv⟩ g
  exact ⟨m₀.1, (hiff m₀).mpr hm₀, fun m hm ↦ congrArg Subtype.val
    (huniq ⟨m, hGate.isGeodesicallyConvex hu hv hm.1.1⟩
      ((hiff ⟨m, hGate.isGeodesicallyConvex hu hv hm.1.1⟩).mp hm))⟩
/-- **Gated Amalgamation Theorem**: if `V = A ∪ B` with `(A ∩ B).Nonempty`, no edges between
`A \ B` and `B \ A`, both induced subgraphs `G.induce A` and `G.induce B` are median graphs, and
`A ∩ B` is gated in both induced subgraphs, then `G` is a median graph. -/
theorem isMedianGraph_of_gatedAmalgamation {A B : Set V}
    (hUnion : A ∪ B = Set.univ) (hInter : (A ∩ B).Nonempty)
    (hNoCross : ∀ ⦃a b : V⦄, a ∈ A \ B → b ∈ B \ A → ¬ G.Adj a b)
    (hA : IsMedianGraph (G.induce A)) (hB : IsMedianGraph (G.induce B))
    (hGateA : IsGated (G.induce A) {x : A | (x : V) ∈ B})
    (hGateB : IsGated (G.induce B) {x : B | (x : V) ∈ A}) :
    IsMedianGraph G := by
  obtain ⟨hconn, hGateA_G, hisoA⟩ :=
    gatedAmalgamation_structure hUnion hInter hNoCross hA.connected hB.connected hGateA hGateB
  obtain ⟨_, hGateB_G, hisoB⟩ :=
    gatedAmalgamation_structure (Set.union_comm A B ▸ hUnion) (Set.inter_comm A B ▸ hInter)
      (fun a b ha hb hadj ↦ hNoCross hb ha hadj.symm) hB.connected hA.connected hGateB hGateA
  have hmemAB : ∀ x : V, x ∈ A ∨ x ∈ B := fun x ↦ by
    have : x ∈ A ∪ B := hUnion.symm ▸ Set.mem_univ x; exact this
  have hrot : ∀ {a b c : V},
      (∃! m, m ∈ metricInterval G a b ∩ metricInterval G b c ∩ metricInterval G c a) →
      (∃! m, m ∈ metricInterval G b c ∩ metricInterval G c a ∩ metricInterval G a b) :=
    fun ⟨m, hm, hu⟩ ↦ ⟨m, ⟨⟨hm.1.2, hm.2⟩, hm.1.1⟩, fun m' hm' ↦ hu m' ⟨⟨hm'.2, hm'.1.1⟩, hm'.1.2⟩⟩
  refine ⟨hconn, fun u v w ↦ ?_⟩
  rcases hmemAB u with huA | huB <;> rcases hmemAB v with hvA | hvB <;>
    rcases hmemAB w with hwA | hwB
  exacts [existsUnique_median_of_isGated_isometric hconn hA hGateA_G hisoA huA hvA,
    existsUnique_median_of_isGated_isometric hconn hA hGateA_G hisoA huA hvA,
    hrot (existsUnique_median_of_isGated_isometric hconn hA hGateA_G hisoA hwA huA),
    hrot (hrot (existsUnique_median_of_isGated_isometric hconn hB hGateB_G hisoB hvB hwB)),
    hrot (hrot (existsUnique_median_of_isGated_isometric hconn hA hGateA_G hisoA hvA hwA)),
    hrot (existsUnique_median_of_isGated_isometric hconn hB hGateB_G hisoB hwB huB),
    existsUnique_median_of_isGated_isometric hconn hB hGateB_G hisoB huB hvB,
    existsUnique_median_of_isGated_isometric hconn hB hGateB_G hisoB huB hvB]
end GatedAmalgamation
end GeodesicConvexityGated

/-! ### Section 4: Edge Half-Spaces, Distributivity, and Djoković--Winkler `Θ`-Classes -/
section HalfspaceAndTheta
variable {V : Type*} {G : SimpleGraph V}
/-- The left open half-space `W_{a, b} = {x | d(x, a) < d(x, b)}` for `(a, b)`. -/
@[expose] def halfspaceLeft (G : SimpleGraph V) (a b : V) : Set V :=
  {x : V | G.dist x a < G.dist x b}
lemma halfspaceLeft_def (G : SimpleGraph V) (a b : V) :
    halfspaceLeft G a b = {x : V | G.dist x a < G.dist x b} := rfl
@[simp, grind =] lemma mem_halfspaceLeft_iff {a b x : V} :
    x ∈ halfspaceLeft G a b ↔ G.dist x a < G.dist x b := Iff.rfl
private lemma exists_adj_dist_sub_one (hG : G.Connected) {u v : V} (huv : u ≠ v) :
    ∃ w : V, G.Adj u w ∧ G.dist w v + 1 = G.dist u v := by
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist u v
  cases p with
  | nil => exact absurd rfl huv
  | @cons _ w _ hadj q =>
    refine ⟨w, hadj, ?_⟩
    have := dist_le q; have := hG.dist_triangle (u := u) (v := w) (w := v)
    have := dist_eq_one_iff_adj.mpr hadj; simp only [Walk.length_cons] at hp; omega
theorem IsMedianGraph.dist_adj_dichotomy (hG : IsMedianGraph G) {a b : V} (hab : G.Adj a b)
    (x : V) : G.dist x b = G.dist x a + 1 ∨ G.dist x a = G.dist x b + 1 := by
  let m := hG.median x a b
  have h1 : G.dist a m + G.dist m b = G.dist a b :=
    (mem_metricInterval_iff_of_connected hG.connected).mp (hG.median_mem_mid x a b)
  have h2 : G.dist x m + G.dist m a = G.dist x a :=
    (mem_metricInterval_iff_of_connected hG.connected).mp (hG.median_mem_left x a b)
  have h3 : G.dist b m + G.dist m x = G.dist b x :=
    (mem_metricInterval_iff_of_connected hG.connected).mp (hG.median_mem_right x a b)
  rw [dist_eq_one_iff_adj.mpr hab] at h1
  by_cases ham : G.dist a m = 0
  · rw [← (hG.connected.dist_eq_zero_iff).mp ham, dist_comm (u := b) (v := x),
      dist_comm (u := b) (v := a), dist_comm (u := a) (v := x), dist_eq_one_iff_adj.mpr hab] at h3
    left; omega
  · rw [(hG.connected.dist_eq_zero_iff).mp (by omega : G.dist m b = 0), dist_comm (u := b) (v := a),
      dist_eq_one_iff_adj.mpr hab] at h2; right; omega
theorem IsMedianGraph.mem_halfspaceLeft_iff_dist_eq (hG : IsMedianGraph G)
    {a b : V} (hab : G.Adj a b) {x : V} :
    x ∈ halfspaceLeft G a b ↔ G.dist x b = G.dist x a + 1 := by
  rcases hG.dist_adj_dichotomy hab x with h | h
  · simp [h]
  · simp only [mem_halfspaceLeft_iff, h]; omega
theorem IsMedianGraph.halfspaceLeft_compl (hG : IsMedianGraph G) {a b : V} (hab : G.Adj a b) :
    (halfspaceLeft G a b)ᶜ = halfspaceLeft G b a := by
  ext x; simp only [Set.mem_compl_iff, hG.mem_halfspaceLeft_iff_dist_eq hab,
    hG.mem_halfspaceLeft_iff_dist_eq hab.symm]
  rcases hG.dist_adj_dichotomy hab x with h | h <;> omega
private lemma median_eq_of_mem_halfspaceLeft (hG : IsMedianGraph G) {a b x y : V}
    (hab : G.Adj a b) (hx : x ∈ halfspaceLeft G a b) (hy : y ∈ halfspaceLeft G a b) :
    hG.median x y a = hG.median x y b ∧ hG.median x y a ∈ halfspaceLeft G a b := by
  rw [hG.mem_halfspaceLeft_iff_dist_eq hab] at hx hy
  let m₁ := hG.median x y a; let m₂ := hG.median x y b
  have h1a : G.dist x m₁ + G.dist m₁ y = G.dist x y :=
    (mem_metricInterval_iff_of_connected hG.connected).mp (hG.median_mem_left x y a)
  have h1b : G.dist y m₁ + G.dist m₁ a = G.dist y a :=
    (mem_metricInterval_iff_of_connected hG.connected).mp (hG.median_mem_mid x y a)
  have h1c : G.dist a m₁ + G.dist m₁ x = G.dist a x :=
    (mem_metricInterval_iff_of_connected hG.connected).mp (hG.median_mem_right x y a)
  have h2a : G.dist x m₂ + G.dist m₂ y = G.dist x y :=
    (mem_metricInterval_iff_of_connected hG.connected).mp (hG.median_mem_left x y b)
  have h2b : G.dist y m₂ + G.dist m₂ b = G.dist y b :=
    (mem_metricInterval_iff_of_connected hG.connected).mp (hG.median_mem_mid x y b)
  have h2c : G.dist b m₂ + G.dist m₂ x = G.dist b x :=
    (mem_metricInterval_iff_of_connected hG.connected).mp (hG.median_mem_right x y b)
  rw [dist_comm (u := a) (v := x), dist_comm (u := a) (v := m₁), dist_comm (u := m₁) (v :=
    x)] at h1c
  rw [dist_comm (u := b) (v := x), dist_comm (u := b) (v := m₂), dist_comm (u := m₂) (v :=
    x)] at h2c
  rw [dist_comm (u := y) (v := m₁)] at h1b; rw [dist_comm (u := y) (v := m₂)] at h2b
  have hbm₁ := hG.connected.dist_triangle (u := m₁) (v := a) (w := b)
  rw [dist_eq_one_iff_adj.mpr hab] at hbm₁
  have htx := hG.connected.dist_triangle (u := x) (v := m₁) (w := b)
  have hty := hG.connected.dist_triangle (u := y) (v := m₁) (w := b)
  rw [dist_comm (u := y) (v := m₁)] at hty
  have heq : m₁ = m₂ := hG.eq_median_of_mem_inter (by
    simp only [Set.mem_inter_iff, mem_metricInterval_iff_of_connected hG.connected]
    rw [dist_comm (u := y) (v := m₁), dist_comm (u := b) (v := m₁),
      dist_comm (u := m₁) (v := x), dist_comm (u := b) (v := x)]; omega)
  refine ⟨heq, (hG.mem_halfspaceLeft_iff_dist_eq hab).mpr ?_⟩
  change G.dist m₁ b = G.dist m₁ a + 1; rw [heq] at h1a h1b h1c ⊢; omega
private lemma halfspaceLeft_convex_dist_two (hG : IsMedianGraph G) {a b x y z : V}
    (hab : G.Adj a b) (hx : x ∈ halfspaceLeft G a b) (hy : y ∈ halfspaceLeft G a b)
    (hz : z ∈ metricInterval G x y) (hdist : G.dist x y = 2) : z ∈ halfspaceLeft G a b := by
  by_contra hzn
  have hzb : z ∈ halfspaceLeft G b a := by rwa [← hG.halfspaceLeft_compl hab]
  rw [hG.mem_halfspaceLeft_iff_dist_eq hab] at hx hy
  rw [hG.mem_halfspaceLeft_iff_dist_eq hab.symm] at hzb
  rw [mem_metricInterval_iff_of_connected hG.connected] at hz
  by_cases hzx : z = x; · subst hzx; omega
  by_cases hzy : z = y; · subst hzy; omega
  have hdxz : G.dist x z = 1 := by
    have := hG.connected.pos_dist_of_ne (Ne.symm hzx); have :=
      hG.connected.pos_dist_of_ne hzy; omega
  have hdzy : G.dist z y = 1 := by omega
  have hxz := dist_eq_one_iff_adj.mp hdxz; have hzy_adj := dist_eq_one_iff_adj.mp hdzy
  have t1 := hG.connected.dist_triangle (u := x) (v := z) (w := a)
  have t2 := hG.connected.dist_triangle (u := z) (v := x) (w := a)
  have t3 := hG.connected.dist_triangle (u := x) (v := z) (w := b)
  have t4 := hG.connected.dist_triangle (u := z) (v := x) (w := b)
  have t5 := hG.connected.dist_triangle (u := y) (v := z) (w := a)
  have t6 := hG.connected.dist_triangle (u := z) (v := y) (w := a)
  have t7 := hG.connected.dist_triangle (u := y) (v := z) (w := b)
  have t8 := hG.connected.dist_triangle (u := z) (v := y) (w := b)
  rw [dist_comm (u := z) (v := x), hdxz] at t2 t4; rw [hdxz] at t1 t3
  rw [dist_comm (u := y) (v := z), hdzy] at t5 t7; rw [hdzy] at t6 t8
  obtain ⟨m, hmx, hmy, ham⟩ := hG.quadrangle_condition (fun h ↦ by subst h; simp at hdist)
    hxz.symm hzy_adj (by rw [dist_comm]; omega : G.dist a x = G.dist z b)
    (by rw [dist_comm]; omega : G.dist a y = G.dist z b)
  have hbm_le := hG.connected.dist_triangle (u := b) (v := a) (w := m)
  rw [dist_eq_one_iff_adj.mpr hab.symm] at hbm_le
  have hbx_le := hG.connected.dist_triangle (u := b) (v := m) (w := x)
  rw [dist_eq_one_iff_adj.mpr hmx, dist_comm (u := b) (v := x)] at hbx_le
  have hmz : m = z := (hG.eq_median_of_mem_inter (u := b) (v := x) (w := y) (by
    simp only [Set.mem_inter_iff, mem_metricInterval_iff_of_connected hG.connected,
      dist_eq_one_iff_adj.mpr hmx, dist_eq_one_iff_adj.mpr hmy,
      dist_eq_one_iff_adj.mpr hmx.symm, dist_eq_one_iff_adj.mpr hmy.symm]
    rw [dist_comm (u := b) (v := x), dist_comm (u := m) (v := b)]; omega)).trans
    (hG.eq_median_of_mem_inter (u := b) (v := x) (w := y) (by
      simp only [Set.mem_inter_iff, mem_metricInterval_iff_of_connected hG.connected,
        dist_eq_one_iff_adj.mpr hxz, dist_eq_one_iff_adj.mpr hzy_adj,
        dist_eq_one_iff_adj.mpr hxz.symm, dist_eq_one_iff_adj.mpr hzy_adj.symm]
      rw [dist_comm (u := b) (v := x), dist_comm (u := b) (v := z)]; omega)).symm
  subst hmz; rw [dist_comm (u := a) (v := m)] at ham; omega
/-- Every edge half-space `halfspaceLeft G a b` in a median graph is geodesically convex. -/
theorem IsMedianGraph.isGeodesicallyConvex_halfspaceLeft (hG : IsMedianGraph G)
    {a b : V} (hab : G.Adj a b) : IsGeodesicallyConvex G (halfspaceLeft G a b) := by
  suffices ∀ n : ℕ, ∀ x y z : V, G.dist x y = n → x ∈ halfspaceLeft G a b →
      y ∈ halfspaceLeft G a b → z ∈ metricInterval G x y → z ∈ halfspaceLeft G a b from
    fun x hx y hy z hz ↦ this (G.dist x y) x y z rfl hx hy hz
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro x y z hxy hx hy hz
    by_cases hzx : z = x; · exact hzx ▸ hx
    by_cases hzy : z = y; · exact hzy ▸ hy
    have hz_d := (mem_metricInterval_iff_of_connected hG.connected).mp hz
    have := hG.connected.pos_dist_of_ne (Ne.symm hzx); have := hG.connected.pos_dist_of_ne hzy
    by_cases hn2 : n = 2; · exact halfspaceLeft_convex_dist_two hG hab hx hy hz (hxy.trans hn2)
    let m₁ := hG.median x y a
    obtain ⟨hm₁_eq, hm₁_W⟩ := median_eq_of_mem_halfspaceLeft hG hab hx hy
    have hm₁_xy : G.dist x m₁ + G.dist m₁ y = G.dist x y :=
      (mem_metricInterval_iff_of_connected hG.connected).mp (hG.median_mem_left x y a)
    have hside : ∀ {p q : V}, p ∈ halfspaceLeft G a b → q ∈ halfspaceLeft G a b →
        z ∈ metricInterval G p q → hG.median p q a = p → z ∈ halfspaceLeft G a b := by
      intro p q hp hq hz' hmp
      have hm_qa : G.dist q p + G.dist p a = G.dist q a := hmp ▸
        (mem_metricInterval_iff_of_connected hG.connected).mp (hG.median_mem_mid p q a)
      have hm_qb : G.dist q p + G.dist p b = G.dist q b := by
        have h1 := (median_eq_of_mem_halfspaceLeft hG hab hp hq).1.symm.trans hmp
        exact h1 ▸ (mem_metricInterval_iff_of_connected hG.connected).mp (hG.median_mem_mid p q b)
      have := (mem_metricInterval_iff_of_connected hG.connected).mp hz'
      have := hG.connected.dist_triangle (u := q) (v := z) (w := a)
      have := hG.connected.dist_triangle (u := q) (v := z) (w := b)
      have hza' := hG.connected.dist_triangle (u := z) (v := p) (w := a)
      have hzb' := hG.connected.dist_triangle (u := z) (v := p) (w := b)
      rw [hG.mem_halfspaceLeft_iff_dist_eq hab] at hp hq ⊢
      rw [dist_comm (u := q) (v := p), dist_comm (u := q) (v := z)] at *
      rw [dist_comm (u := z) (v := p)] at hza' hzb'; omega
    by_cases hmx : m₁ = x; · exact hside hx hy hz hmx
    by_cases hmy : m₁ = y
    · exact hside hy hx (by rwa [metricInterval_comm]) ((hG.median_comm_left y x a).trans hmy)
    have := hG.connected.pos_dist_of_ne (Ne.symm hmx); have := hG.connected.pos_dist_of_ne hmy
    let u := hG.median x z m₁; let v := hG.median y z m₁
    have hu_W := ih (G.dist x m₁) (by omega) x m₁ u rfl hx hm₁_W (by
      rw [metricInterval_comm]; exact hG.median_mem_right x z m₁)
    have hv_W := ih (G.dist m₁ y) (by omega) m₁ y v rfl hm₁_W hy (hG.median_mem_right y z m₁)
    have hu_xz : G.dist x u + G.dist u z = G.dist x z :=
      (mem_metricInterval_iff_of_connected hG.connected).mp (hG.median_mem_left x z m₁)
    have hv_yz : G.dist y v + G.dist v z = G.dist y z :=
      (mem_metricInterval_iff_of_connected hG.connected).mp (hG.median_mem_left y z m₁)
    have := hG.connected.dist_triangle (u := u) (v := z) (w := v)
    have := hG.connected.dist_triangle (u := x) (v := u) (w := y)
    have := hG.connected.dist_triangle (u := u) (v := v) (w := y)
    rw [dist_comm (u := y) (v := v), dist_comm (u := y) (v := z), dist_comm (u := v) (v :=
      z)] at hv_yz
    have hz_uv : z ∈ metricInterval G u v :=
      (mem_metricInterval_iff_of_connected hG.connected).mpr (by omega)
    by_cases hux : u ≠ x
    · have := hG.connected.pos_dist_of_ne (Ne.symm hux)
      exact ih (G.dist u v) (by omega) u v z rfl hu_W hv_W hz_uv
    by_cases hvy : v ≠ y
    · have := hG.connected.pos_dist_of_ne hvy
      exact ih (G.dist u v) (by omega) u v z rfl hu_W hv_W hz_uv
    push Not at hux hvy
    have hstep : ∀ {p q r : V}, G.dist p q = n → p ∈ halfspaceLeft G a b →
        q ∈ halfspaceLeft G a b → r ∈ metricInterval G p q → m₁ ∈ metricInterval G p q →
        m₁ ≠ p → m₁ ≠ q → p ∈ metricInterval G r m₁ → 2 ≤ G.dist r q →
        r ∈ halfspaceLeft G a b := by
      intro p q r hpq hpW hqW hr_pq hm₁_pq hmp hmq hp_rm h2
      have hr_d := (mem_metricInterval_iff_of_connected hG.connected).mp hr_pq
      have hm₁_d := (mem_metricInterval_iff_of_connected hG.connected).mp hm₁_pq
      have hp_d := (mem_metricInterval_iff_of_connected hG.connected).mp hp_rm
      obtain ⟨p', hpp', hdp'm⟩ := exists_adj_dist_sub_one hG.connected hmp.symm
      have hp'_pm : p' ∈ metricInterval G p m₁ :=
        (mem_metricInterval_iff_of_connected hG.connected).mpr (by
          rw [dist_eq_one_iff_adj.mpr hpp']; omega)
      have hp'_W := ih (G.dist p m₁) (by have := hG.connected.pos_dist_of_ne hmq; omega)
        p m₁ p' rfl hpW hm₁_W hp'_pm
      have hp'_d := (mem_metricInterval_iff_of_connected hG.connected).mp
        (metricInterval_subset_of_mem hm₁_pq hp'_pm)
      rw [dist_eq_one_iff_adj.mpr hpp'] at hp'_d
      have hrp' : G.dist r p' = G.dist r p + 1 := by
        have t1 := hG.connected.dist_triangle (u := r) (v := p) (w := p')
        have := hG.connected.dist_triangle (u := r) (v := p') (w := m₁)
        rw [dist_eq_one_iff_adj.mpr hpp'] at t1; omega
      let w := hG.median p' q r
      have hw_W := ih (G.dist p' q) (by omega) p' q w rfl hp'_W hqW (hG.median_mem_left p' q r)
      have hw1 : G.dist p' w + G.dist w q = G.dist p' q :=
        (mem_metricInterval_iff_of_connected hG.connected).mp (hG.median_mem_left p' q r)
      have hw2 : G.dist q w + G.dist w r = G.dist q r :=
        (mem_metricInterval_iff_of_connected hG.connected).mp (hG.median_mem_mid p' q r)
      have hw3 : G.dist r w + G.dist w p' = G.dist r p' :=
        (mem_metricInterval_iff_of_connected hG.connected).mp (hG.median_mem_right p' q r)
      rw [dist_comm (u := p') (v := w)] at hw1; rw [dist_comm (u := p) (v := r)] at hr_d
      rw [dist_comm (u := q) (v := w), dist_comm (u := q) (v := r),
        dist_comm (u := w) (v := r)] at hw2
      have hpw_le := hG.connected.dist_triangle (u := p) (v := p') (w := w)
      rw [dist_eq_one_iff_adj.mpr hpp', dist_comm (u := p') (v := w)] at hpw_le
      have := hG.connected.dist_triangle (u := p) (v := w) (w := q)
      have hr_pw : r ∈ metricInterval G p w :=
        (mem_metricInterval_iff_of_connected hG.connected).mpr
        (by rw [dist_comm (u := p) (v := r)]; omega)
      exact ih (G.dist p w) (by omega) p w r rfl hpW hw_W hr_pw
    by_cases hzy2 : 2 ≤ G.dist z y
    · exact hstep hxy hx hy hz (hG.median_mem_left x y a) hmx hmy
        (hux ▸ hG.median_mem_mid x z m₁) hzy2
    · exact hstep (dist_comm.trans hxy) hy hx (by rwa [metricInterval_comm])
        (by rw [metricInterval_comm]; exact hG.median_mem_left x y a) hmy hmx
        (hvy ▸ hG.median_mem_mid y z m₁) (by rw [dist_comm]; omega)
private lemma median_mem_halfspaceLeft_iff (hG : IsMedianGraph G) {a b : V} (hab : G.Adj a b)
    (x y z : V) :
    let _ := Classical.propDecidable
    decide (hG.median x y z ∈ halfspaceLeft G a b) =
      Bool.median3 (decide (x ∈ halfspaceLeft G a b)) (decide (y ∈ halfspaceLeft G a b))
        (decide (z ∈ halfspaceLeft G a b)) := by
  classical
  have h1 := hG.isGeodesicallyConvex_halfspaceLeft hab
  have h2 : IsGeodesicallyConvex G (halfspaceLeft G a b)ᶜ := by
    rw [hG.halfspaceLeft_compl hab]; exact hG.isGeodesicallyConvex_halfspaceLeft hab.symm
  by_cases hx : x ∈ halfspaceLeft G a b <;> by_cases hy : y ∈ halfspaceLeft G a b <;>
    by_cases hz : z ∈ halfspaceLeft G a b <;>
    simp only [hx, hy, hz, decide_true, decide_false, Bool.median3_def, Bool.and_true,
      Bool.and_false, Bool.or_true, Bool.or_false, decide_eq_true_eq, decide_eq_false_iff_not]
  exacts [h1 hx hy (hG.median_mem_left _ _ _), h1 hx hy (hG.median_mem_left _ _ _),
    h1 hz hx (hG.median_mem_right _ _ _), h2 hy hz (hG.median_mem_mid _ _ _),
    h1 hy hz (hG.median_mem_mid _ _ _), h2 hz hx (hG.median_mem_right _ _ _),
    h2 hx hy (hG.median_mem_left _ _ _), h2 hx hy (hG.median_mem_left _ _ _)]
private lemma exists_halfspaceLeft_separating (hG : IsMedianGraph G) {u v : V} (huv : u ≠ v) :
    ∃ a b : V, G.Adj a b ∧ u ∈ halfspaceLeft G a b ∧ v ∉ halfspaceLeft G a b := by
  obtain ⟨w, huw, _⟩ := exists_adj_dist_sub_one hG.connected huv
  refine ⟨u, w, huw, by simp [dist_eq_one_iff_adj.mpr huw], ?_⟩
  simp only [mem_halfspaceLeft_iff, not_lt, dist_comm (u := v)]; omega
/-- **Five-variable distributivity**: the metric median on any median graph satisfies the median
algebra distributivity law. -/
theorem IsMedianGraph.median_distrib (hG : IsMedianGraph G) (x y z u v : V) :
    hG.median (hG.median x y z) u v = hG.median x (hG.median y u v) (hG.median z u v) := by
  classical
  by_contra hne
  obtain ⟨a, b, hab, hL, hR⟩ := exists_halfspaceLeft_separating hG hne
  have hdec : decide (hG.median (hG.median x y z) u v ∈ halfspaceLeft G a b) =
      decide (hG.median x (hG.median y u v) (hG.median z u v) ∈ halfspaceLeft G a b) := by
    simp only [median_mem_halfspaceLeft_iff hG hab]
    cases decide (x ∈ halfspaceLeft G a b) <;> cases decide (y ∈ halfspaceLeft G a b) <;>
      cases decide (z ∈ halfspaceLeft G a b) <;> cases decide (u ∈ halfspaceLeft G a b) <;>
      cases decide (v ∈ halfspaceLeft G a b) <;> rfl
  simp [hL, hR] at hdec
@[instance_reducible]
private noncomputable def medianAlgebraOfIsMedianGraph (hG : IsMedianGraph G)
    : MedianAlgebra V where
  median := hG.median; median_comm_right := hG.median_comm_right
  median_comm_left := hG.median_comm_left; median_self_left := hG.median_self_left
  median_distrib := hG.median_distrib
private lemma medianAlgebra_interval_eq (hG : IsMedianGraph G) (u v : V) :
    @MedianAlgebra.interval V (medianAlgebraOfIsMedianGraph hG) u v = metricInterval G u v := by
  ext w; exact (hG.mem_metricInterval_iff_median_eq).symm
private lemma medianAlgebra_isConvex_iff (hG : IsMedianGraph G) (S : Set V) :
    @MedianAlgebra.IsConvex V (medianAlgebraOfIsMedianGraph hG) S ↔ IsGeodesicallyConvex G S := by
  simp only [MedianAlgebra.isConvex_iff, isGeodesicallyConvex_iff, medianAlgebra_interval_eq]
theorem IsMedianGraph.isGate_metricInterval (hG : IsMedianGraph G) (u v x : V) :
    IsGate G (metricInterval G u v) x (hG.median u v x) := by
  let _ : MedianAlgebra V := medianAlgebraOfIsMedianGraph hG
  have h := @MedianAlgebra.isGate_interval V (medianAlgebraOfIsMedianGraph hG) u v x
  rw [MedianAlgebra.isGate_iff, medianAlgebra_interval_eq] at h
  exact ⟨h.1, fun y hy ↦ by have := h.2 y hy; rwa [medianAlgebra_interval_eq] at this⟩
theorem IsMedianGraph.isGated_metricInterval (hG : IsMedianGraph G) (u v : V) :
    IsGated G (metricInterval G u v) := fun x ↦ ⟨hG.median u v x, hG.isGate_metricInterval u v x⟩
theorem IsMedianGraph.isGeodesicallyConvex_metricInterval (hG : IsMedianGraph G) (u v : V) :
    IsGeodesicallyConvex G (metricInterval G u v) :=
  (hG.isGated_metricInterval u v).isGeodesicallyConvex
/-- The Djoković--Winkler relation `Θ` on `Sym2 V`. -/
@[expose] def DjokovicWinklerTheta (G : SimpleGraph V) (e₁ e₂ : Sym2 V) : Prop :=
  e₁ ∈ G.edgeSet ∧ e₂ ∈ G.edgeSet ∧
    ∃ a b c d : V, e₁ = s(a, b) ∧ e₂ = s(c, d) ∧ G.dist a c + G.dist b d ≠ G.dist a d + G.dist b c
lemma djokovicWinklerTheta_def (G : SimpleGraph V) (e₁ e₂ : Sym2 V) :
    DjokovicWinklerTheta G e₁ e₂ = (e₁ ∈ G.edgeSet ∧ e₂ ∈ G.edgeSet ∧
      ∃ a b c d : V, e₁ = s(a, b) ∧ e₂ = s(c, d) ∧
        G.dist a c + G.dist b d ≠ G.dist a d + G.dist b c) := rfl
theorem djokovicWinklerTheta_mk_iff {a b c d : V} (hab : G.Adj a b) (hcd : G.Adj c d) :
    DjokovicWinklerTheta G s(a, b) s(c, d) ↔
      G.dist a c + G.dist b d ≠ G.dist a d + G.dist b c := by
  refine ⟨fun ⟨_, _, _, _, _, _, h1, h2, hne⟩ ↦ ?_,
    fun hne ↦ ⟨hab, hcd, a, b, c, d, rfl, rfl, hne⟩⟩
  rw [Sym2.eq_iff] at h1 h2
  rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
private lemma halfspaceLeft_subset_of_mem_opposite (hG : IsMedianGraph G) {a b c d : V}
    (hab : G.Adj a b) (hcd : G.Adj c d)
    (hc : c ∈ halfspaceLeft G a b) (hd : d ∈ halfspaceLeft G b a) :
    halfspaceLeft G a b ⊆ halfspaceLeft G c d := by
  rw [hG.mem_halfspaceLeft_iff_dist_eq hab] at hc
  rw [hG.mem_halfspaceLeft_iff_dist_eq hab.symm] at hd
  have t1 := hG.connected.dist_triangle (u := c) (v := d) (w := a)
  have t2 := hG.connected.dist_triangle (u := d) (v := c) (w := a)
  have t3 := hG.connected.dist_triangle (u := c) (v := d) (w := b)
  have t4 := hG.connected.dist_triangle (u := d) (v := c) (w := b)
  rw [dist_eq_one_iff_adj.mpr hcd] at t1 t3; rw [dist_eq_one_iff_adj.mpr hcd.symm] at t2 t4
  have hb_Wdc : b ∈ halfspaceLeft G d c := by
    rw [hG.mem_halfspaceLeft_iff_dist_eq hcd.symm, dist_comm (u := b) (v := c),
      dist_comm (u := b) (v := d)]; omega
  intro x hx; by_contra hxn
  have hx_dc : x ∈ halfspaceLeft G d c := by rwa [← hG.halfspaceLeft_compl hcd]
  let m := hG.median x c b
  have hm_ab : m ∈ halfspaceLeft G a b := hG.isGeodesicallyConvex_halfspaceLeft hab hx
    ((hG.mem_halfspaceLeft_iff_dist_eq hab).mpr hc) (hG.median_mem_left x c b)
  have hm_dc : G.dist m c = G.dist m d + 1 := (hG.mem_halfspaceLeft_iff_dist_eq hcd.symm).mp
    (hG.isGeodesicallyConvex_halfspaceLeft hcd.symm hx_dc hb_Wdc
      (by rw [metricInterval_comm]; exact hG.median_mem_right x c b))
  have hm_cb : G.dist c m + G.dist m b = G.dist c b :=
    (mem_metricInterval_iff_of_connected hG.connected).mp (hG.median_mem_mid x c b)
  rw [dist_comm (u := m) (v := c)] at hm_dc
  have hm_db : m ∈ metricInterval G d b := (mem_metricInterval_iff_of_connected hG.connected).mpr
    (by rw [dist_comm (u := d) (v := m)]; omega)
  have hm_ba := hG.isGeodesicallyConvex_halfspaceLeft hab.symm
    ((hG.mem_halfspaceLeft_iff_dist_eq hab.symm).mpr hd)
    (by simp [dist_eq_one_iff_adj.mpr hab.symm]) hm_db
  rw [← hG.halfspaceLeft_compl hab] at hm_ba; exact hm_ba hm_ab
theorem IsMedianGraph.halfspaceLeft_eq_of_mem_opposite (hG : IsMedianGraph G) {a b c d : V}
    (hab : G.Adj a b) (hcd : G.Adj c d)
    (hc : c ∈ halfspaceLeft G a b) (hd : d ∈ halfspaceLeft G b a) :
    halfspaceLeft G a b = halfspaceLeft G c d := by
  have h1 := halfspaceLeft_subset_of_mem_opposite hG hab hcd hc hd
  exact Set.Subset.antisymm h1 (halfspaceLeft_subset_of_mem_opposite hG hcd hab
    (h1 (by simp [dist_eq_one_iff_adj.mpr hab]))
    (halfspaceLeft_subset_of_mem_opposite hG hab.symm hcd.symm hd hc
      (by simp [dist_eq_one_iff_adj.mpr hab.symm])))
theorem IsMedianGraph.djokovicWinklerTheta_iff_opposite (hG : IsMedianGraph G)
    {a b c d : V} (hab : G.Adj a b) (hcd : G.Adj c d) :
    DjokovicWinklerTheta G s(a, b) s(c, d) ↔
      (c ∈ halfspaceLeft G a b ∧ d ∈ halfspaceLeft G b a) ∨
      (c ∈ halfspaceLeft G b a ∧ d ∈ halfspaceLeft G a b) := by
  rw [djokovicWinklerTheta_mk_iff hab hcd]
  rcases hG.dist_adj_dichotomy hab c with hc | hc <;>
    rcases hG.dist_adj_dichotomy hab d with hd | hd <;>
    simp only [hG.mem_halfspaceLeft_iff_dist_eq hab, hG.mem_halfspaceLeft_iff_dist_eq hab.symm] <;>
    rw [dist_comm (u := a) (v := c), dist_comm (u := b) (v := d),
      dist_comm (u := a) (v := d), dist_comm (u := b) (v := c)] <;> omega
theorem IsMedianGraph.djokovicWinklerTheta_iff_halfspaceLeft_eq (hG : IsMedianGraph G)
    {a b c d : V} (hab : G.Adj a b) (hcd : G.Adj c d) :
    DjokovicWinklerTheta G s(a, b) s(c, d) ↔
      halfspaceLeft G a b = halfspaceLeft G c d ∨ halfspaceLeft G a b = halfspaceLeft G d c := by
  rw [hG.djokovicWinklerTheta_iff_opposite hab hcd]
  refine ⟨fun h ↦ h.elim (fun ⟨hc, hd⟩ ↦ Or.inl (hG.halfspaceLeft_eq_of_mem_opposite hab hcd hc hd))
      (fun ⟨hc, hd⟩ ↦ Or.inr (hG.halfspaceLeft_eq_of_mem_opposite hab hcd.symm hd hc)), ?_⟩
  rintro (heq | heq)
  · refine Or.inl ⟨heq ▸ (by simp [dist_eq_one_iff_adj.mpr hcd]), ?_⟩
    rw [← hG.halfspaceLeft_compl hab, heq, hG.halfspaceLeft_compl hcd]
    simp [dist_eq_one_iff_adj.mpr hcd.symm]
  · refine Or.inr ⟨?_, heq ▸ (by simp [dist_eq_one_iff_adj.mpr hcd.symm])⟩
    rw [← hG.halfspaceLeft_compl hab, heq, hG.halfspaceLeft_compl hcd.symm]
    simp [dist_eq_one_iff_adj.mpr hcd]
theorem IsMedianGraph.djokovicWinklerTheta_equivalence (hG : IsMedianGraph G) :
    Equivalence (fun e₁ e₂ : G.edgeSet ↦ DjokovicWinklerTheta G e₁.1 e₂.1) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨e, he⟩; induction e using Sym2.ind with | _ a b =>
    exact (hG.djokovicWinklerTheta_iff_halfspaceLeft_eq he he).mpr (Or.inl rfl)
  · rintro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ h
    induction e₁ using Sym2.ind with | _ a b => induction e₂ using Sym2.ind with | _ c d =>
    change G.Adj a b at he₁; change G.Adj c d at he₂
    change DjokovicWinklerTheta G s(a, b) s(c, d) at h
    change DjokovicWinklerTheta G s(c, d) s(a, b)
    rw [djokovicWinklerTheta_mk_iff he₁ he₂] at h; rw [djokovicWinklerTheta_mk_iff he₂ he₁]
    rw [dist_comm (u := c) (v := a), dist_comm (u := d) (v := b),
      dist_comm (u := c) (v := b), dist_comm (u := d) (v := a)]; omega
  · rintro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ⟨e₃, he₃⟩ h12 h23
    induction e₁ using Sym2.ind with | _ a b => induction e₂ using Sym2.ind with | _ c d =>
    induction e₃ using Sym2.ind with | _ p q =>
    rw [hG.djokovicWinklerTheta_iff_halfspaceLeft_eq he₁ he₂] at h12
    rw [hG.djokovicWinklerTheta_iff_halfspaceLeft_eq he₂ he₃] at h23
    rw [hG.djokovicWinklerTheta_iff_halfspaceLeft_eq he₁ he₃]
    have hcomp : ∀ {u v w z : V}, G.Adj u v → G.Adj w z →
        halfspaceLeft G u v = halfspaceLeft G w z → halfspaceLeft G v u = halfspaceLeft G z w :=
      fun huv hwz h ↦ by rw [← hG.halfspaceLeft_compl huv, ← hG.halfspaceLeft_compl hwz, h]
    rcases h12 with h1 | h1 <;> rcases h23 with h2 | h2
    exacts [Or.inl (h1.trans h2), Or.inr (h1.trans h2),
      Or.inr (h1.trans (hcomp he₂ he₃ h2)), Or.inl (h1.trans (hcomp he₂ he₃.symm h2))]
/-- The setoid of Djoković--Winkler `Θ`-classes on the edge set of a median graph. -/
@[expose] def thetaSetoid (G : SimpleGraph V) (hG : IsMedianGraph G) : Setoid G.edgeSet where
  r e₁ e₂ := DjokovicWinklerTheta G e₁.1 e₂.1
  iseqv := hG.djokovicWinklerTheta_equivalence
end HalfspaceAndTheta

/-! ### Section 5: Kakutani Separation and Isometric Embedding into `Q_{|E/Θ|}` -/
section SeparationAndEmbedding
variable {V : Type*} {G : SimpleGraph V}
/-- A **geodesically convex half-space** of `G`: a nonempty proper subset `H` with both `H` and
`Hᶜ` geodesically convex. -/
@[expose] def IsConvexHalfspace (G : SimpleGraph V) (H : Set V) : Prop :=
  H.Nonempty ∧ Hᶜ.Nonempty ∧ IsGeodesicallyConvex G H ∧ IsGeodesicallyConvex G Hᶜ
lemma isConvexHalfspace_def (G : SimpleGraph V) (H : Set V) :
    IsConvexHalfspace G H =
      (H.Nonempty ∧ Hᶜ.Nonempty ∧ IsGeodesicallyConvex G H ∧ IsGeodesicallyConvex G Hᶜ) := rfl
@[grind =] lemma isConvexHalfspace_iff {H : Set V} :
    IsConvexHalfspace G H ↔
      H.Nonempty ∧ Hᶜ.Nonempty ∧ IsGeodesicallyConvex G H ∧ IsGeodesicallyConvex G Hᶜ := Iff.rfl
theorem IsMedianGraph.isConvexHalfspace_halfspaceLeft (hG : IsMedianGraph G)
    {a b : V} (hab : G.Adj a b) : IsConvexHalfspace G (halfspaceLeft G a b) :=
  ⟨⟨a, by simp [dist_eq_one_iff_adj.mpr hab]⟩,
   ⟨b, by rw [hG.halfspaceLeft_compl hab]; simp [dist_eq_one_iff_adj.mpr hab.symm]⟩,
   hG.isGeodesicallyConvex_halfspaceLeft hab,
   by rw [hG.halfspaceLeft_compl hab]; exact hG.isGeodesicallyConvex_halfspaceLeft hab.symm⟩
/-- **Kakutani Half-Space Separation**: any two nonempty disjoint geodesically convex subsets of a
median graph are separated by complementary geodesically convex half-spaces. -/
theorem IsMedianGraph.exists_convexHalfspace_separating (hG : IsMedianGraph G)
    {A B : Set V} (hA : IsGeodesicallyConvex G A) (hB : IsGeodesicallyConvex G B)
    (hAne : A.Nonempty) (hBne : B.Nonempty) (hdisj : Disjoint A B) :
    ∃ H : Set V, IsConvexHalfspace G H ∧ A ⊆ H ∧ B ⊆ Hᶜ := by
  let _ : MedianAlgebra V := medianAlgebraOfIsMedianGraph hG
  obtain ⟨H, hsep⟩ := MedianAlgebra.nonempty_sepHalfSpaces_of_disjoint
    ((medianAlgebra_isConvex_iff hG A).mpr hA) ((medianAlgebra_isConvex_iff hG B).mpr hB)
    hAne hBne hdisj
  rw [MedianAlgebra.mem_sepHalfSpaces_iff, MedianAlgebra.separates_iff] at hsep
  exact ⟨(H : Set V), ⟨H.nonempty, H.compl_nonempty,
    (medianAlgebra_isConvex_iff hG _).mp H.isConvex,
    (medianAlgebra_isConvex_iff hG _).mp H.compl_isConvex⟩, hsep.1, hsep.2⟩
/-- Explicit `Θ`-edge half-space separation for a gated set `A` and disjoint convex set `B`. -/
theorem IsMedianGraph.exists_edgeHalfspace_separating_of_isGated (hG : IsMedianGraph G)
    {A B : Set V} (hA : IsGated G A) (hB : IsGeodesicallyConvex G B)
    (hBne : B.Nonempty) (hdisj : Disjoint A B) :
    ∃ a b : V, G.Adj a b ∧ A ⊆ halfspaceLeft G a b ∧ B ⊆ halfspaceLeft G b a := by
  classical
  have hex : ∃ k : ℕ, ∃ b ∈ B, G.dist b (gateProj G A hA b) = k :=
    let ⟨b₀, hb₀⟩ := hBne; ⟨_, b₀, hb₀, rfl⟩
  set d := Nat.find hex
  obtain ⟨bstar, hbstarB, hdb⟩ := Nat.find_spec hex
  set astar := gateProj G A hA bstar
  have hastarA : astar ∈ A := gateProj_mem G A hA bstar
  have hne : astar ≠ bstar := fun h ↦ Set.disjoint_left.mp hdisj hastarA (h ▸ hbstarB)
  obtain ⟨c, hac, hcb⟩ := exists_adj_dist_sub_one hG.connected hne
  refine ⟨astar, c, hac, fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · have hgate : G.dist bstar astar + G.dist astar a = G.dist bstar a :=
      (mem_metricInterval_iff_of_connected hG.connected).mp ((isGate_gateProj G A hA bstar).2 a ha)
    have htri := hG.connected.dist_triangle (u := bstar) (v := c) (w := a)
    rw [dist_comm (u := bstar) (v := c)] at htri; rw [dist_comm (u := bstar) (v := astar)] at hgate
    rw [mem_halfspaceLeft_iff, dist_comm (u := a) (v := astar), dist_comm (u := a) (v := c)]; omega
  · rw [← hG.halfspaceLeft_compl hac]; intro hbW
    let m := hG.median b bstar astar
    have hastarW : astar ∈ halfspaceLeft G astar c := by simp [dist_eq_one_iff_adj.mpr hac]
    have hmW : m ∈ halfspaceLeft G astar c := hG.isGeodesicallyConvex_halfspaceLeft hac hbW hastarW
      (by rw [metricInterval_comm]; exact hG.median_mem_right b bstar astar)
    have hm_ne : m ≠ bstar := fun h ↦ by
      have hbW' : bstar ∈ halfspaceLeft G astar c := h ▸ hmW
      rw [mem_halfspaceLeft_iff, dist_comm (u := bstar) (v := c),
        dist_comm (u := bstar) (v := astar)] at hbW'; omega
    have hm_mid : G.dist bstar m + G.dist m astar = G.dist bstar astar :=
      (mem_metricInterval_iff_of_connected hG.connected).mp (hG.median_mem_mid b bstar astar)
    have := hG.connected.pos_dist_of_ne hm_ne.symm
    have := (mem_metricInterval_iff_of_connected hG.connected).mp
      ((isGate_gateProj G A hA m).2 astar hastarA)
    exact Nat.find_min hex (show G.dist m (gateProj G A hA m) < d by omega)
      ⟨m, hB hb hbstarB (hG.median_mem_left b bstar astar), rfl⟩
/-- **Chepoi--Kakutani Half-Space Separation for Median Graphs**. -/
theorem medianGraph_gatedConvexHalfspace_separation {V : Type*} {G : SimpleGraph V}
    (hG : IsMedianGraph G) :
    (∀ {A B : Set V}, IsGeodesicallyConvex G A → IsGeodesicallyConvex G B →
      A.Nonempty → B.Nonempty → Disjoint A B →
      ∃ H : Set V, IsConvexHalfspace G H ∧ A ⊆ H ∧ B ⊆ Hᶜ) ∧
    (∀ {A B : Set V}, IsGated G A → IsGeodesicallyConvex G B →
      B.Nonempty → Disjoint A B →
      ∃ a b : V, G.Adj a b ∧ A ⊆ halfspaceLeft G a b ∧ B ⊆ halfspaceLeft G b a) :=
  ⟨fun hA hB hAne hBne hd ↦ hG.exists_convexHalfspace_separating hA hB hAne hBne hd,
   fun hA hB hBne hd ↦ hG.exists_edgeHalfspace_separating_of_isGated hA hB hBne hd⟩
private lemma exists_adj_of_mem_edgeSet {e : Sym2 V} (he : e ∈ G.edgeSet) :
    ∃ p : V × V, e = s(p.1, p.2) ∧ G.Adj p.1 p.2 := by
  induction e using Sym2.ind with | _ a b => exact ⟨(a, b), rfl, he⟩
/-- Choice of one canonical half-space for each Djoković--Winkler `Θ`-class of a median graph. -/
noncomputable def thetaHalfspace (G : SimpleGraph V) (hG : IsMedianGraph G)
    (q : Quotient (thetaSetoid G hG)) : Set V :=
  let p := (exists_adj_of_mem_edgeSet (Quotient.out q).2).choose
  halfspaceLeft G p.1 p.2
/-- The canonical isometric hypercube embedding `V → (E/Θ → Bool)`. -/
noncomputable def thetaCubeEmbed (G : SimpleGraph V) (hG : IsMedianGraph G)
    (u : V) (q : Quotient (thetaSetoid G hG)) : Bool :=
  @decide (u ∈ thetaHalfspace G hG q) (Classical.propDecidable _)
/-- Evaluation of `thetaCubeEmbed` at a vertex and `Θ`-class. -/
lemma thetaCubeEmbed_apply (G : SimpleGraph V) (hG : IsMedianGraph G)
    (u : V) (q : Quotient (thetaSetoid G hG)) :
    thetaCubeEmbed G hG u q = @decide (u ∈ thetaHalfspace G hG q) (Classical.propDecidable _) := by
  rfl
private lemma thetaHalfspace_eq_edge (hG : IsMedianGraph G)
    (q : Quotient (thetaSetoid G hG)) :
    ∃ (a b : V) (hab : G.Adj a b), Quotient.mk (thetaSetoid G hG) ⟨s(a, b), hab⟩ = q ∧
      thetaHalfspace G hG q = halfspaceLeft G a b := by
  let e := Quotient.out q; have hs := (exists_adj_of_mem_edgeSet e.2).choose_spec
  let p := (exists_adj_of_mem_edgeSet e.2).choose
  refine ⟨p.1, p.2, hs.2, ?_, rfl⟩
  rw [show (⟨s(p.1, p.2), hs.2⟩ : G.edgeSet) = e from Subtype.ext hs.1.symm, Quotient.out_eq]
theorem thetaCubeEmbed_adj_ne_iff (hG : IsMedianGraph G) {a b : V} (hab : G.Adj a b)
    (q : Quotient (thetaSetoid G hG)) :
    thetaCubeEmbed G hG a q ≠ thetaCubeEmbed G hG b q ↔
      Quotient.mk (thetaSetoid G hG) ⟨s(a, b), hab⟩ = q := by
  classical
  obtain ⟨c, d, hcd, hqmk, hH⟩ := thetaHalfspace_eq_edge hG q
  simp only [thetaCubeEmbed, hH]; rw [← hqmk, Quotient.eq]
  change (decide (a ∈ halfspaceLeft G c d) ≠ decide (b ∈ halfspaceLeft G c d)) ↔
    DjokovicWinklerTheta G s(a, b) s(c, d)
  have hsym : DjokovicWinklerTheta G s(a, b) s(c, d) ↔ DjokovicWinklerTheta G s(c, d) s(a, b) :=
    ⟨fun h ↦ hG.djokovicWinklerTheta_equivalence.symm (x := ⟨s(a, b), hab⟩) (y := ⟨s(c, d), hcd⟩) h,
     fun h ↦ hG.djokovicWinklerTheta_equivalence.symm (x := ⟨s(c, d), hcd⟩) (y := ⟨s(a, b), hab⟩) h⟩
  rw [hsym, hG.djokovicWinklerTheta_iff_opposite hcd hab]
  by_cases ha : a ∈ halfspaceLeft G c d <;> by_cases hb : b ∈ halfspaceLeft G c d <;>
    simp [ha, hb, ← hG.halfspaceLeft_compl hcd]
/-- `thetaCubeEmbed` is a graph homomorphism from `G` to `hypercubeGraph (E/Θ)`. -/
noncomputable def thetaCubeEmbedHom (G : SimpleGraph V) (hG : IsMedianGraph G) :
    G →g hypercubeGraph (Quotient (thetaSetoid G hG)) where
  toFun := thetaCubeEmbed G hG
  map_rel' := fun {a b} hab ↦ ⟨Quotient.mk (thetaSetoid G hG) ⟨s(a, b), hab⟩,
    (thetaCubeEmbed_adj_ne_iff hG hab _).mpr rfl,
    fun q hq ↦ ((thetaCubeEmbed_adj_ne_iff hG hab q).mp hq).symm⟩
/-- Evaluation of `thetaCubeEmbedHom` at a vertex. -/
lemma thetaCubeEmbedHom_apply (G : SimpleGraph V) (hG : IsMedianGraph G) (u : V) :
    thetaCubeEmbedHom G hG u = thetaCubeEmbed G hG u := by
  rfl
private lemma thetaCubeEmbed_diff_finite_and_ncard (hG : IsMedianGraph G) :
    ∀ {u v : V} (p : G.Walk u v), p.length = G.dist u v →
      let S := {q : Quotient (thetaSetoid G hG) | thetaCubeEmbed G hG u q ≠ thetaCubeEmbed G hG v q}
      S.Finite ∧ S.ncard = p.length := by
  intro u v p hp; induction p with
  | @nil a =>
    have hS : {q : Quotient (thetaSetoid G hG) |
        thetaCubeEmbed G hG a q ≠ thetaCubeEmbed G hG a q} = ∅ := by ext q; simp
    simp only [hS, Set.finite_empty, Set.ncard_empty, Walk.length_nil, and_self]
  | @cons a b c hab q ih =>
    have hq_dist : q.length = G.dist b c := by
      have := dist_le q; have h2 := hG.connected.dist_triangle (u := a) (v := b) (w := c)
      rw [dist_eq_one_iff_adj.mpr hab] at h2; simp only [Walk.length_cons] at hp; omega
    obtain ⟨hfin, hcard⟩ := ih hq_dist
    let q₀ : Quotient (thetaSetoid G hG) := Quotient.mk (thetaSetoid G hG) ⟨s(a, b), hab⟩
    obtain ⟨x, y, hxy, hqmk, hH⟩ := thetaHalfspace_eq_edge hG q₀
    have hH_eq := (hG.djokovicWinklerTheta_iff_halfspaceLeft_eq hab hxy).mp
      (Quotient.exact (show q₀ = Quotient.mk (thetaSetoid G hG) ⟨s(x, y), hxy⟩ from hqmk.symm))
    have hb_ba : b ∈ halfspaceLeft G b a := by simp [dist_eq_one_iff_adj.mpr hab.symm]
    have hc_ba : c ∈ halfspaceLeft G b a := by
      simp only [mem_halfspaceLeft_iff, dist_comm (u := c)]
      simp only [Walk.length_cons] at hp; omega
    have hbc_eq : thetaCubeEmbed G hG b q₀ = thetaCubeEmbed G hG c q₀ := by
      classical
      simp only [thetaCubeEmbed, hH]
      rcases hH_eq with h1 | h1
      · have hnot : ∀ w ∈ halfspaceLeft G b a, w ∉ halfspaceLeft G x y := fun w hw ↦ by
          rw [← h1, ← Set.mem_compl_iff, hG.halfspaceLeft_compl hab]; exact hw
        simp [hnot b hb_ba, hnot c hc_ba]
      · have hmem : ∀ w ∈ halfspaceLeft G b a, w ∈ halfspaceLeft G x y := fun w hw ↦ by
          rw [← hG.halfspaceLeft_compl hxy.symm, ← h1, hG.halfspaceLeft_compl hab]; exact hw
        simp [hmem b hb_ba, hmem c hc_ba]
    have hset_eq : {r | thetaCubeEmbed G hG a r ≠ thetaCubeEmbed G hG c r} =
        insert q₀ {r | thetaCubeEmbed G hG b r ≠ thetaCubeEmbed G hG c r} := by
      ext r; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff]
      by_cases hr : r = q₀
      · subst hr; simp only [true_or, iff_true, ← hbc_eq]
        exact (thetaCubeEmbed_adj_ne_iff hG hab q₀).mpr rfl
      · have heq : thetaCubeEmbed G hG a r = thetaCubeEmbed G hG b r :=
          by_contra fun hne ↦ hr ((thetaCubeEmbed_adj_ne_iff hG hab r).mp hne).symm
        simp [hr, heq]
    rw [hset_eq]
    exact ⟨hfin.insert q₀, by
      rw [Set.ncard_insert_of_notMem (by simp [hbc_eq]) hfin, hcard, Walk.length_cons]⟩
theorem thetaCubeEmbed_dist_eq_ncard (hG : IsMedianGraph G) (u v : V) :
    G.dist u v =
      {q : Quotient (thetaSetoid G hG) |
        thetaCubeEmbed G hG u q ≠ thetaCubeEmbed G hG v q}.ncard := by
  obtain ⟨p, hp⟩ := hG.connected.exists_walk_length_eq_dist u v
  exact hp.symm.trans (thetaCubeEmbed_diff_finite_and_ncard hG p hp).2.symm
/-- **Isometric Hypercube Embedding (`Q_{|E/Θ|}`)**: `thetaCubeEmbed` is an exact Hamming isometry
into the hypercube indexed by the Djoković--Winkler `Θ`-classes. -/
theorem thetaCubeEmbed_isometry (hG : IsMedianGraph G)
    [Fintype (Quotient (thetaSetoid G hG))] (u v : V) :
    hammingDist (thetaCubeEmbed G hG u) (thetaCubeEmbed G hG v) = G.dist u v := by
  classical
  rw [thetaCubeEmbed_dist_eq_ncard hG u v, hammingDist, Set.ncard_eq_toFinset_card']
  congr 1; ext q; simp
/-- Every finite median graph embeds isometrically into `Q_{|E/Θ|}` on
`Fin (Nat.card (E/Θ)) → Bool`. -/
theorem exists_fin_hypercube_isometry [Finite V] (hG : IsMedianGraph G) :
    ∃ f : G →g hypercubeGraph (Fin (Nat.card (Quotient (thetaSetoid G hG)))),
      ∀ u v : V, hammingDist (f u) (f v) = G.dist u v := by
  let _ : Fintype (Quotient (thetaSetoid G hG)) := Fintype.ofFinite _
  let e : Quotient (thetaSetoid G hG) ≃ Fin (Nat.card (Quotient (thetaSetoid G hG))) :=
    (Fintype.equivFin _).trans (finCongr Nat.card_eq_fintype_card.symm)
  refine ⟨⟨fun u i ↦ thetaCubeEmbed G hG u (e.symm i), fun {a b} hab ↦ by
    let q : Quotient (thetaSetoid G hG) := Quotient.mk (thetaSetoid G hG) ⟨s(a, b), hab⟩
    exact ⟨e q, by simpa using (thetaCubeEmbed_adj_ne_iff hG hab q).mpr rfl, fun i hi ↦ by
      have hqi : q = e.symm i := (thetaCubeEmbed_adj_ne_iff hG hab (e.symm i)).mp hi
      rw [hqi, e.apply_symm_apply]⟩⟩, fun u v ↦ ?_⟩
  rw [← thetaCubeEmbed_isometry hG u v]
  classical
  change (Finset.univ.filter fun i ↦ thetaCubeEmbed G hG u (e.symm i) ≠
      thetaCubeEmbed G hG v (e.symm i)).card =
    (Finset.univ.filter fun q ↦ thetaCubeEmbed G hG u q ≠ thetaCubeEmbed G hG v q).card
  exact Finset.card_bij (fun i _ ↦ e.symm i) (fun i hi ↦ by simpa using hi)
    (fun _ _ _ _ h ↦ e.symm.injective h) (fun q hq ↦ ⟨e q, by simpa using hq, by simp⟩)
end SeparationAndEmbedding

/-! ### Section 6: Non-Vacuity and Sharpness Witnesses -/
section Witnesses
theorem isMedianGraph_pathGraph_three : IsMedianGraph (SimpleGraph.pathGraph 3) :=
  isMedianGraph_pathGraph (by omega)
theorem isMedianGraph_cycleGraph_four : IsMedianGraph (SimpleGraph.cycleGraph 4) := by
  let toF : Fin 2 × Fin 2 → Fin 4 | (0, 0) => 0 | (1, 0) => 1 | (1, 1) => 2 | (0, 1) => 3
  let invF : Fin 4 → Fin 2 × Fin 2 | 0 => (0, 0) | 1 => (1, 0) | 2 => (1, 1) | 3 => (0, 1)
  exact (isMedianGraph_gridGraph (m := 2) (n := 2) (by omega) (by omega)).isMedianGraph_of_iso
    { toFun := toF, invFun := invF
      left_inv := fun ⟨a, b⟩ ↦ by fin_cases a <;> fin_cases b <;> rfl
      right_inv := fun x ↦ by fin_cases x <;> rfl
      map_rel_iff' := fun {p₁ p₂} ↦ by
        rcases p₁ with ⟨a₁, b₁⟩; rcases p₂ with ⟨a₂, b₂⟩
        fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;>
          (simp only [Equiv.coe_fn_mk, toF, boxProd_adj, pathGraph_adj, cycleGraph_adj]; decide) }
theorem not_isMedianGraph_completeGraph_three :
    ¬ IsMedianGraph (SimpleGraph.completeGraph (Fin 3)) := fun hG ↦
  hG.toSimpleGraph.triangle_free (x := (0 : Fin 3)) (y := (1 : Fin 3)) (z := (2 : Fin 3))
    (by decide) (by decide) (by decide)
theorem not_isMedianGraph_cycleGraph_six : ¬ IsMedianGraph (SimpleGraph.cycleGraph 6) := by
  intro hG
  have hd2 : ∀ (a b c : Fin 6), (cycleGraph 6).Adj a b → (cycleGraph 6).Adj b c →
      a ≠ c → ¬ (cycleGraph 6).Adj a c → (cycleGraph 6).dist a c = 2 := fun a b c h1 h2 hne hna ↦
    le_antisymm (dist_le (Walk.cons h1 (Walk.cons h2 Walk.nil)))
      (hG.connected.one_lt_dist_of_ne_of_not_adj hne hna)
  have hd02 := hd2 0 1 2 (by rw [cycleGraph_adj]; decide) (by rw [cycleGraph_adj]; decide)
    (by decide) (by rw [cycleGraph_adj]; decide)
  have hd24 := hd2 2 3 4 (by rw [cycleGraph_adj]; decide) (by rw [cycleGraph_adj]; decide)
    (by decide) (by rw [cycleGraph_adj]; decide)
  have hd40 := hd2 4 5 0 (by rw [cycleGraph_adj]; decide) (by rw [cycleGraph_adj]; decide)
    (by decide) (by rw [cycleGraph_adj]; decide)
  obtain ⟨m, ⟨⟨hm1, hm2⟩, hm3⟩, _⟩ := hG.existsUnique_median 0 2 4
  rw [mem_metricInterval_iff_of_connected hG.connected, hd02, dist_comm (u := m) (v := 2)] at hm1
  rw [mem_metricInterval_iff_of_connected hG.connected, hd24, dist_comm (u := m) (v := 4)] at hm2
  rw [mem_metricInterval_iff_of_connected hG.connected, hd40, dist_comm (u := m) (v := 0)] at hm3
  have h0m : (cycleGraph 6).dist 0 m = 1 := by omega
  have h2m : (cycleGraph 6).dist 2 m = 1 := by omega
  have h4m : (cycleGraph 6).dist 4 m = 1 := by omega
  rw [dist_eq_one_iff_adj, cycleGraph_adj] at h0m h2m h4m
  fin_cases m <;> revert h0m h2m h4m <;> decide
theorem not_isMedianGraph_completeBipartiteGraph_two_three :
    ¬ IsMedianGraph (_root_.completeBipartiteGraph (Fin 2) (Fin 3)) := fun hG ↦
  hG.no_k23 (u₁ := Sum.inl 0) (u₂ := Sum.inl 1)
    (v₁ := Sum.inr 0) (v₂ := Sum.inr 1) (v₃ := Sum.inr 2)
    (by decide) (by decide) (by decide) (by decide)
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
end Witnesses

end PaperLib.Order.MedianBrunsLakserRPO
