module

public import PaperLib.Probability.Percolation.InhomogeneousRusso
public import PaperLib.Probability.Percolation.SiteCutset

import PaperLib.Combinatorics.Grid.IntLattice
import PaperLib.Probability.Percolation.BernoulliProduct
import PaperLib.Probability.Percolation.PhaseDichotomy
import PaperLib.Probability.Percolation.PivotalRusso
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Supercritical Differential Inequality and Site Cutset Characterization

This module establishes the supercritical Margulis–Russo differential inequality and the exact
cutset characterization of the site percolation critical threshold on infinite, connected, locally
finite simple graphs `SimpleGraph V`:

1. **Finite graph-metric balls and finite-ball crossing events**:
   `SimpleGraph.siteBallFinset`, `SimpleGraph.siteBallCrossEvent`, and
   `SimpleGraph.siteBallDiscSet`, together with graph-metric characterization
   `SimpleGraph.mem_siteBallFinset_iff_dist_le`, upper-set monotonicity, finite-coordinate
   dependence `SimpleGraph.dependsOn_siteBallCrossEvent`, measurability, and the monotone
   intersection identity `SimpleGraph.iInter_siteBallCrossEvent_eq_siteInfClusterEvent`.
2. **Supercritical Margulis–Russo differential inequality**:
   `SimpleGraph.one_sub_rpow_le_siteTheta_of_siteCutsetPhi_gt`, proving
   $1 - ((1 - p) / (1 - p_1))^{1 - \varepsilon_1} \le \theta_G^{\mathrm{site}}(p, w)$ whenever
   $\varphi_q^{\mathrm{site}}(w, S) > 1 - \varepsilon_1$ for all $q \in [p_1, p]$ and finite
   $S$ with $w \in \mathrm{int}_G(S)$.
3. **Cutset characterization of $p_c^{\mathrm{site}}(G)$**:
   `SimpleGraph.exists_witness_siteCutsetPhi_gt_of_siteCutsetCritProb_lt`,
   `SimpleGraph.siteMeasure_real_siteGlobalInfEvent_eq_one_of_siteCutsetCritProb_lt`,
   `SimpleGraph.siteCritProb_eq_siteCutsetCritProb`, and
   `SimpleGraph.siteGlobalCritProb_eq_siteCutsetCritProb`, establishing
   $\mathbb{P}_{G, p}^{\mathrm{site}}(\mathcal{I}_G^{\mathrm{site}}) = 1$ for every
   $p > \tilde{p}_c^{\mathrm{site}}(G)$ and $p_c^{\mathrm{site}}(G, v) =
   p_c^{\mathrm{site}}(G) = \tilde{p}_c^{\mathrm{site}}(G)$.
4. **Concrete sharpness witnesses**:
   `SimpleGraph.siteCritProb_intLatticeGraph_one` (exact threshold $1$ on $\mathbb{Z}^1$) and
   `SimpleGraph.exists_nontrivial_siteSharpness_witness` (positive intermediate-threshold
   witness on the infinite binary tree together with negative one-dimensional witness).

## Main declarations

- `SimpleGraph.siteBallFinset`, `SimpleGraph.siteBallCrossEvent`,
  `SimpleGraph.siteBallDiscSet`: recursive graph-metric balls, finite-ball crossing events, and
  boundary-disconnected vertex sets.
- `SimpleGraph.one_sub_rpow_le_siteTheta_of_siteCutsetPhi_gt`: supercritical Margulis–Russo
  differential lower bound for $\theta_G^{\mathrm{site}}(p, w)$.
- `SimpleGraph.exists_witness_siteCutsetPhi_gt_of_siteCutsetCritProb_lt`,
  `SimpleGraph.siteMeasure_real_siteGlobalInfEvent_eq_one_of_siteCutsetCritProb_lt`,
  `SimpleGraph.siteCritProb_eq_siteCutsetCritProb`,
  `SimpleGraph.siteGlobalCritProb_eq_siteCutsetCritProb`: supercritical phase characterization
  and equality $p_c^{\mathrm{site}}(G, v) = p_c^{\mathrm{site}}(G) =
  \tilde{p}_c^{\mathrm{site}}(G)$.
- `SimpleGraph.siteCritProb_intLatticeGraph_one`,
  `SimpleGraph.exists_nontrivial_siteSharpness_witness`: concrete witnesses on $\mathbb{Z}^1$ and
  the infinite binary tree.
-/

@[expose] public section

namespace SimpleGraph

open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-! ### Finite graph-metric balls and finite-ball crossing events -/

section BallCrossingEvents

private lemma siteOpenWalkIn_self {V : Type*} {G : SimpleGraph V} {σ : V → Bool} {U : Set V}
    {v : V} : G.siteOpenWalkIn σ U v v ↔ σ v = true ∧ v ∈ U := by
  rw [siteOpenWalkIn_iff_exists_walk]
  refine ⟨fun ⟨w, hw⟩ ↦ hw v (Walk.start_mem_support w), fun ⟨hσ, hv⟩ ↦ ⟨.nil, fun x hx ↦ ?_⟩⟩
  rw [Walk.support_nil, List.mem_singleton] at hx
  exact hx ▸ ⟨hσ, hv⟩

private lemma siteOpenWalkIn_cons {V : Type*} {G : SimpleGraph V} {σ : V → Bool} {U : Set V}
    {u v w : V} (huv : G.Adj u v) (hσu : σ u = true) (huU : u ∈ U)
    (hvw : G.siteOpenWalkIn σ U v w) : G.siteOpenWalkIn σ U u w := by
  rw [siteOpenWalkIn_iff_exists_walk] at hvw ⊢
  obtain ⟨p, hp⟩ := hvw
  refine ⟨Walk.cons huv p, fun z hz ↦ ?_⟩
  rcases List.mem_cons.mp (Walk.support_cons huv p ▸ hz) with rfl | hz'
  · exact ⟨hσu, huU⟩
  · exact hp z hz'

private lemma exists_first_exit_walk {V : Type*} {G : SimpleGraph V} {S : Set V} :
    ∀ {u v : V} (p : G.Walk u v), u ∈ S → v ∉ S →
      ∃ (x : S) (y : (Sᶜ : Set V)) (hxy : G.Adj x.1 y.1)
        (p₁ : G.Walk u x.1) (p₂ : G.Walk y.1 v),
        (∀ z ∈ p₁.support, z ∈ S) ∧ p = p₁.append (Walk.cons hxy p₂)
  | _, _, .nil, hu, hv => False.elim (hv hu)
  | u, _, @Walk.cons _ _ _ w _ h q, hu, hv => by
      by_cases hw : w ∈ S
      · obtain ⟨x, y, hxy, q₁, p₂, hq₁S, rfl⟩ := exists_first_exit_walk q hw hv
        refine ⟨x, y, hxy, Walk.cons h q₁, p₂, fun z hz ↦ ?_, rfl⟩
        rcases List.mem_cons.mp (Walk.support_cons h q₁ ▸ hz) with rfl | hz'
        · exact hu
        · exact hq₁S z hz'
      · exact ⟨⟨u, hu⟩, ⟨w, hw⟩, h, Walk.nil, q,
          fun z hz ↦ (List.mem_singleton.mp hz) ▸ hu, rfl⟩

/-- Recursive finite graph-metric ball around $w \in V$ of radius $n \in \mathbb{N}$ in a locally
finite simple graph $G$. -/
def siteBallFinset {V : Type*} (G : SimpleGraph V) [DecidableEq V] [G.LocallyFinite]
    (w : V) : ℕ → Finset V
  | 0 => {w}
  | n + 1 =>
      G.siteBallFinset w n ∪ (G.siteBallFinset w n).biUnion fun u ↦ G.neighborFinset u

/-- Radius-$0$ `siteBallFinset` is the singleton `{w}`. -/
@[simp]
theorem siteBallFinset_zero {V : Type*} (G : SimpleGraph V) [DecidableEq V] [G.LocallyFinite]
    (w : V) : G.siteBallFinset w 0 = {w} := rfl

/-- Step recursion for `siteBallFinset` at radius $n + 1$. -/
theorem siteBallFinset_succ {V : Type*} (G : SimpleGraph V) [DecidableEq V] [G.LocallyFinite]
    (w : V) (n : ℕ) :
    G.siteBallFinset w (n + 1) =
      G.siteBallFinset w n ∪ (G.siteBallFinset w n).biUnion fun u ↦ G.neighborFinset u := rfl

/-- Every center belongs to its own `siteBallFinset`. -/
theorem self_mem_siteBallFinset {V : Type*} (G : SimpleGraph V) [DecidableEq V] [G.LocallyFinite]
    (w : V) (n : ℕ) : w ∈ G.siteBallFinset w n := by
  induction n with
  | zero => simp
  | succ n ih => exact Finset.mem_union_left _ ih

/-- `G.siteBallFinset w n` is contained in `G.siteBallFinset w (n + 1)`. -/
theorem siteBallFinset_subset_succ {V : Type*} (G : SimpleGraph V) [DecidableEq V]
    [G.LocallyFinite] (w : V) (n : ℕ) :
    G.siteBallFinset w n ⊆ G.siteBallFinset w (n + 1) :=
  Finset.subset_union_left

/-- Every vertex in `G.siteBallFinset w n` lies in the vertex interior of
`G.siteBallFinset w (n + 1)`. -/
theorem siteBallFinset_subset_vertexInterior_succ {V : Type*} (G : SimpleGraph V)
    [DecidableEq V] [G.LocallyFinite] (w : V) (n : ℕ) :
    (G.siteBallFinset w n : Set V) ⊆ G.vertexInterior (G.siteBallFinset w (n + 1) : Set V) := by
  intro u hu
  refine ⟨Finset.mem_coe.mpr (G.siteBallFinset_subset_succ w n hu), fun v huv ↦ ?_⟩
  rw [Finset.mem_coe, siteBallFinset_succ]
  exact Finset.mem_union_right _
    (Finset.mem_biUnion.mpr ⟨u, Finset.mem_coe.mp hu, (G.mem_neighborFinset u v).mpr huv⟩)

private lemma graph_dist_triangle {V : Type*} (G : SimpleGraph V) (hconn : G.Connected)
    (u v w : V) : G.dist u w ≤ G.dist u v + G.dist v w := by
  obtain ⟨p₁, hp₁⟩ := (hconn u v).exists_walk_length_eq_dist
  obtain ⟨p₂, hp₂⟩ := (hconn v w).exists_walk_length_eq_dist
  exact (G.dist_le (p₁.append p₂)).trans (by simp [hp₁, hp₂])

/-- Graph-metric characterization of `G.siteBallFinset`: on a connected locally finite graph,
$x \in B_n(w)$ iff $\mathrm{dist}_G(w, x) \le n$. -/
theorem mem_siteBallFinset_iff_dist_le {V : Type*} (G : SimpleGraph V)
    [DecidableEq V] [G.LocallyFinite] (hconn : G.Connected) {w x : V} {n : ℕ} :
    x ∈ G.siteBallFinset w n ↔ G.dist w x ≤ n := by
  induction n generalizing x with
  | zero =>
    rw [siteBallFinset_zero, Finset.mem_singleton, Nat.le_zero, (hconn w x).dist_eq_zero_iff,
      eq_comm]
  | succ n ih =>
    rw [siteBallFinset_succ, Finset.mem_union, Finset.mem_biUnion]
    constructor
    · rintro (hx | ⟨u, hu, hux⟩)
      · exact (ih.mp hx).trans (Nat.le_succ n)
      · exact (G.graph_dist_triangle hconn w u x).trans
          (add_le_add (ih.mp hu) (G.dist_le ((G.mem_neighborFinset u x).mp hux).toWalk))
    · intro hle
      rcases le_or_gt (G.dist w x) n with hle_n | hgt_n
      · exact Or.inl (ih.mpr hle_n)
      · have hdist_eq : G.dist w x = n + 1 := by omega
        obtain ⟨p, hp⟩ := (hconn w x).exists_walk_length_eq_dist
        rw [hdist_eq] at hp
        have hrev_len : p.reverse.length = n + 1 := by simp [hp]
        cases hrev : p.reverse with
        | nil => simp [hrev] at hrev_len
        | @cons _ u _ hxu q =>
          rw [hrev, Walk.length_cons, Nat.add_right_cancel_iff] at hrev_len
          have hwu : G.dist w u ≤ n := (G.dist_le q.reverse).trans (by simp [hrev_len])
          exact Or.inr ⟨u, ih.mpr hwu, (G.mem_neighborFinset u x).mpr hxu.symm⟩

/-- Finite-ball site-percolation crossing event: configurations $\sigma$ in which $w$ reaches
some vertex of $\partial_{\mathrm{int}}(B_n(w))$ via an open site walk inside $B_n(w)$. -/
def siteBallCrossEvent {V : Type*} (G : SimpleGraph V) [DecidableEq V] [G.LocallyFinite]
    (w : V) (n : ℕ) : Set (V → Bool) :=
  {σ | ∃ u ∈ G.internalBoundary (G.siteBallFinset w n),
    G.siteOpenWalkIn σ (G.siteBallFinset w n : Set V) w u}

/-- Definitional expansion of `SimpleGraph.siteBallCrossEvent`. -/
theorem siteBallCrossEvent_def {V : Type*} (G : SimpleGraph V) [DecidableEq V] [G.LocallyFinite]
    (w : V) (n : ℕ) :
    G.siteBallCrossEvent w n =
      {σ | ∃ u ∈ G.internalBoundary (G.siteBallFinset w n),
        G.siteOpenWalkIn σ (G.siteBallFinset w n : Set V) w u} := rfl

/-- Membership characterization of `SimpleGraph.siteBallCrossEvent`. -/
@[simp, grind =]
theorem mem_siteBallCrossEvent {V : Type*} (G : SimpleGraph V) [DecidableEq V] [G.LocallyFinite]
    {w : V} {n : ℕ} {σ : V → Bool} :
    σ ∈ G.siteBallCrossEvent w n ↔
      ∃ u ∈ G.internalBoundary (G.siteBallFinset w n),
        G.siteOpenWalkIn σ (G.siteBallFinset w n : Set V) w u := Iff.rfl

/-- `SimpleGraph.siteBallCrossEvent` is an increasing (upper) event on `V → Bool`. -/
theorem isUpperSet_siteBallCrossEvent {V : Type*} (G : SimpleGraph V)
    [DecidableEq V] [G.LocallyFinite] (w : V) (n : ℕ) :
    IsUpperSet (G.siteBallCrossEvent w n) :=
  fun _ _ hle ⟨u, hu, hw⟩ ↦ ⟨u, hu, G.siteOpenWalkIn_mono_config hle _ w u hw⟩

/-- `G.siteBallCrossEvent w n` depends only on coordinates in `G.siteBallFinset w n`. -/
theorem dependsOn_siteBallCrossEvent {V : Type*} (G : SimpleGraph V)
    [DecidableEq V] [G.LocallyFinite] (w : V) (n : ℕ) :
    DependsOn (G.siteBallCrossEvent w n) (G.siteBallFinset w n) := by
  suffices h : ∀ σ₁ σ₂ : V → Bool, (∀ x ∈ G.siteBallFinset w n, σ₁ x = σ₂ x) →
      σ₁ ∈ G.siteBallCrossEvent w n → σ₂ ∈ G.siteBallCrossEvent w n from
    fun σ₁ σ₂ hEq ↦ ⟨h σ₁ σ₂ hEq, h σ₂ σ₁ fun x hx ↦ (hEq x hx).symm⟩
  rintro σ₁ σ₂ hEq ⟨u, hu, hwalk⟩
  rw [siteOpenWalkIn_iff_exists_walk] at hwalk
  obtain ⟨p, hp⟩ := hwalk
  exact ⟨u, hu, (G.siteOpenWalkIn_iff_exists_walk σ₂ (G.siteBallFinset w n : Set V) w u).mpr
    ⟨p, fun x hx ↦ ⟨(hEq x (Finset.mem_coe.mp (hp x hx).2)) ▸ (hp x hx).1, (hp x hx).2⟩⟩⟩

/-- `G.siteBallCrossEvent w n` is measurable on `V → Bool`. -/
theorem measurableSet_siteBallCrossEvent {V : Type*} (G : SimpleGraph V)
    [DecidableEq V] [G.LocallyFinite] (w : V) (n : ℕ) :
    MeasurableSet (G.siteBallCrossEvent w n) :=
  measurableSet_of_dependsOn (G.dependsOn_siteBallCrossEvent w n)

private lemma dist_eq_of_mem_internalBoundary_siteBallFinset {V : Type*} (G : SimpleGraph V)
    [DecidableEq V] [G.LocallyFinite] (hconn : G.Connected) {w u : V} {n : ℕ}
    (hu : u ∈ G.internalBoundary (G.siteBallFinset w n)) : G.dist w u = n := by
  rw [mem_internalBoundary] at hu
  rcases hu with ⟨huB, y, huy, hyB⟩
  have hwu : G.dist w u ≤ n := (G.mem_siteBallFinset_iff_dist_le hconn).mp huB
  have hwy : ¬ G.dist w y ≤ n := fun hle ↦ hyB ((G.mem_siteBallFinset_iff_dist_le hconn).mpr hle)
  have htri : G.dist w y ≤ G.dist w u + 1 :=
    (G.graph_dist_triangle hconn w u y).trans (add_le_add le_rfl (G.dist_le huy.toWalk))
  omega

private lemma siteBallCrossEvent_anti {V : Type*} (G : SimpleGraph V)
    [DecidableEq V] [G.LocallyFinite] (hconn : G.Connected) (w : V) :
    Antitone (G.siteBallCrossEvent w) := by
  intro n m hnm σ ⟨u, huB, hwalk⟩
  rcases eq_or_lt_of_le hnm with rfl | hlt
  · exact ⟨u, huB, hwalk⟩
  · rw [siteOpenWalkIn_iff_exists_walk] at hwalk
    obtain ⟨p, hp⟩ := hwalk
    have hu_not : u ∉ (G.siteBallFinset w n : Set V) := by
      rw [Finset.mem_coe, G.mem_siteBallFinset_iff_dist_le hconn,
        G.dist_eq_of_mem_internalBoundary_siteBallFinset hconn huB]
      omega
    obtain ⟨⟨x, hxB⟩, ⟨y, hyB⟩, hxy, p₁, p₂, hp₁B, rfl⟩ :=
      exists_first_exit_walk p (Finset.mem_coe.mpr (G.self_mem_siteBallFinset w n)) hu_not
    refine ⟨x, mem_internalBoundary.mpr ⟨Finset.mem_coe.mp hxB, y, hxy, by simpa using hyB⟩,
      (G.siteOpenWalkIn_iff_exists_walk σ (G.siteBallFinset w n : Set V) w x).mpr
        ⟨p₁, fun z hz ↦ ⟨(hp z (Walk.support_append p₁ (Walk.cons hxy p₂) ▸
          List.mem_append_left _ hz)).1, hp₁B z hz⟩⟩⟩

/-- Decreasing intersection of finite-ball crossing events `G.siteBallCrossEvent w (n + 1)` equals
the infinite open site cluster event `G.siteInfClusterEvent w`. -/
theorem iInter_siteBallCrossEvent_eq_siteInfClusterEvent {V : Type*} (G : SimpleGraph V)
    [DecidableEq V] (hconn : G.Connected) [G.LocallyFinite] (w : V) :
    (⋂ n : ℕ, G.siteBallCrossEvent w (n + 1)) = G.siteInfClusterEvent w := by
  ext σ
  simp only [Set.mem_iInter, mem_siteInfClusterEvent]
  constructor
  · intro hAll hfin
    obtain ⟨u₀, _, hw₀⟩ := hAll 0
    have hw_cl : w ∈ G.siteCluster σ w := ⟨hw₀.1, Reachable.refl w⟩
    let M : ℕ := hfin.toFinset.sup (G.dist w)
    obtain ⟨u, huB, hwalk⟩ := hAll M
    have hu_cl : u ∈ G.siteCluster σ w :=
      (G.siteOpenWalkIn_univ_iff σ w u).mp
        (G.siteOpenWalkIn_mono_set σ (Set.subset_univ _) w u hwalk)
    have hle : G.dist w u ≤ M :=
      Finset.le_sup (f := G.dist w) ((Set.Finite.mem_toFinset hfin).mpr hu_cl)
    have heq : G.dist w u = M + 1 := G.dist_eq_of_mem_internalBoundary_siteBallFinset hconn huB
    omega
  · intro hinf n
    have hnot_sub : ¬ G.siteCluster σ w ⊆ (G.siteBallFinset w (n + 1) : Set V) := fun hsub ↦
      hinf ((G.siteBallFinset w (n + 1)).finite_toSet.subset hsub)
    obtain ⟨z, hz_cl, hz_not⟩ := Set.not_subset.mp hnot_sub
    obtain ⟨p, hp⟩ := (G.mem_siteCluster_iff_exists_walk σ w z).mp hz_cl
    obtain ⟨⟨x, hxB⟩, ⟨y, hyB⟩, hxy, p₁, p₂, hp₁B, rfl⟩ :=
      exists_first_exit_walk p (Finset.mem_coe.mpr (G.self_mem_siteBallFinset w (n + 1))) hz_not
    refine ⟨x,
      mem_internalBoundary.mpr ⟨Finset.mem_coe.mp hxB, y, hxy, by simpa using hyB⟩,
      (G.siteOpenWalkIn_iff_exists_walk σ (G.siteBallFinset w (n + 1) : Set V) w x).mpr
        ⟨p₁, fun v hv ↦ ⟨hp v (Walk.support_append p₁ (Walk.cons hxy p₂) ▸
          List.mem_append_left _ hv), hp₁B v hv⟩⟩⟩

/-- Boundary-disconnected subset of `G.siteBallFinset w n`: vertices in $B_n(w)$ having no open
site walk inside $B_n(w)$ to $\partial_{\mathrm{int}}(B_n(w))$. -/
noncomputable def siteBallDiscSet {V : Type*} (G : SimpleGraph V) [DecidableEq V]
    [G.LocallyFinite] (w : V) (n : ℕ) (σ : V → Bool) : Finset V := by
  classical
  exact (G.siteBallFinset w n).filter fun x ↦
    ¬ ∃ u ∈ G.internalBoundary (G.siteBallFinset w n),
      G.siteOpenWalkIn σ (G.siteBallFinset w n : Set V) x u

/-- Membership characterization of `SimpleGraph.siteBallDiscSet`. -/
@[simp, grind =]
theorem mem_siteBallDiscSet {V : Type*} (G : SimpleGraph V) [DecidableEq V] [G.LocallyFinite]
    {w : V} {n : ℕ} {σ : V → Bool} {x : V} :
    x ∈ G.siteBallDiscSet w n σ ↔
      x ∈ G.siteBallFinset w n ∧
        ¬ ∃ u ∈ G.internalBoundary (G.siteBallFinset w n),
          G.siteOpenWalkIn σ (G.siteBallFinset w n : Set V) x u := by
  classical simp [siteBallDiscSet]

end BallCrossingEvents

/-! ### Supercritical Margulis–Russo differential inequality -/

section DifferentialInequality

private lemma siteBallDiscSet_subset {V : Type*} (G : SimpleGraph V) [DecidableEq V]
    [G.LocallyFinite] (w : V) (n : ℕ) (σ : V → Bool) :
    G.siteBallDiscSet w n σ ⊆ G.siteBallFinset w n := by
  classical exact Finset.filter_subset _ _

private lemma self_mem_siteBallDiscSet_iff {V : Type*} (G : SimpleGraph V) [DecidableEq V]
    [G.LocallyFinite] {w : V} {n : ℕ} {σ : V → Bool} :
    w ∈ G.siteBallDiscSet w n σ ↔ σ ∉ G.siteBallCrossEvent w n := by
  simp [G.self_mem_siteBallFinset w n]

private lemma siteBallDiscSet_dependsOn {V : Type*} (G : SimpleGraph V) [DecidableEq V]
    [G.LocallyFinite] (w : V) (n : ℕ) (S : Finset V) :
    DependsOn {σ : V → Bool | G.siteBallDiscSet w n σ = S} (G.siteBallFinset w n) := by
  have heq : ∀ σ₁ σ₂ : V → Bool, (∀ z ∈ G.siteBallFinset w n, σ₁ z = σ₂ z) →
      G.siteBallDiscSet w n σ₁ = G.siteBallDiscSet w n σ₂ := by
    intro σ₁ σ₂ hAgree
    ext x
    simp only [mem_siteBallDiscSet]
    refine and_congr_right fun _ ↦ not_congr <| exists_congr fun u ↦ and_congr_right fun _ ↦ ?_
    simp only [siteOpenWalkIn_iff_exists_walk]
    refine exists_congr fun p ↦ forall₂_congr fun z _ ↦ and_congr_left fun hzB ↦ ?_
    rw [hAgree z (Finset.mem_coe.mp hzB)]
  intro σ₁ σ₂ hAgree
  simp only [Set.mem_ofPred_eq, heq σ₁ σ₂ hAgree]

private lemma siteBallDiscSet_eq_iff {V : Type*} (G : SimpleGraph V) [DecidableEq V]
    [G.LocallyFinite] (w : V) (n : ℕ) (S : Finset V) (σ : V → Bool) :
    G.siteBallDiscSet w n σ = S ↔
      S ⊆ G.siteBallFinset w n ∧
      (∀ y ∈ G.internalBoundary S, σ y = false) ∧
      (∀ x ∈ G.siteBallFinset w n \ S, ∃ u ∈ G.internalBoundary (G.siteBallFinset w n),
        G.siteOpenWalkIn σ ((G.siteBallFinset w n \ S : Finset V) : Set V) x u) := by
  let B := G.siteBallFinset w n
  constructor
  · intro hEq
    subst hEq
    refine ⟨G.siteBallDiscSet_subset w n σ, fun y hy ↦ ?_, fun x hx ↦ ?_⟩
    · obtain ⟨hyS, z, hyz, hzS⟩ := mem_internalBoundary.mp hy
      obtain ⟨hyB, hyNo⟩ := (G.mem_siteBallDiscSet).mp hyS
      cases hσy : σ y
      · rfl
      · exfalso
        by_cases hzB : z ∈ B
        · obtain ⟨hzB', hzEx⟩ : z ∈ B ∧ ∃ u ∈ G.internalBoundary B,
              G.siteOpenWalkIn σ (B : Set V) z u := by
            by_contra hnot
            exact hzS ((G.mem_siteBallDiscSet).mpr ⟨hzB, fun hEx ↦ hnot ⟨hzB, hEx⟩⟩)
          obtain ⟨u, huB, hwalk⟩ := hzEx
          exact hyNo ⟨u, huB, siteOpenWalkIn_cons hyz hσy (Finset.mem_coe.mpr hyB) hwalk⟩
        · exact hyNo ⟨y, mem_internalBoundary.mpr ⟨hyB, z, hyz, hzB⟩,
            siteOpenWalkIn_self.mpr ⟨hσy, Finset.mem_coe.mpr hyB⟩⟩
    · obtain ⟨hxB, hxS⟩ := Finset.mem_sdiff.mp hx
      have hxEx : ∃ u ∈ G.internalBoundary B, G.siteOpenWalkIn σ (B : Set V) x u := by
        by_contra hnot
        exact hxS ((G.mem_siteBallDiscSet).mpr ⟨hxB, hnot⟩)
      obtain ⟨u, huB, hwalk⟩ := hxEx
      rw [siteOpenWalkIn_iff_exists_walk] at hwalk
      obtain ⟨p, hp⟩ := hwalk
      refine ⟨u, huB, (G.siteOpenWalkIn_iff_exists_walk σ
        ((B \ G.siteBallDiscSet w n σ : Finset V) : Set V) x u).mpr
        ⟨p, fun q hq ↦ ⟨(hp q hq).1, Finset.mem_coe.mpr (Finset.mem_sdiff.mpr
          ⟨Finset.mem_coe.mp (hp q hq).2, fun hqS ↦ ?_⟩)⟩⟩⟩
      obtain ⟨_, hqNo⟩ := (G.mem_siteBallDiscSet).mp hqS
      exact hqNo ⟨u, huB, (G.siteOpenWalkIn_iff_exists_walk σ (B : Set V) q u).mpr
        ⟨p.dropUntil q hq, fun r hr ↦ hp r (p.support_dropUntil_subset_support hq hr)⟩⟩
  · rintro ⟨hSB, hBdry, hOut⟩
    ext x
    rw [mem_siteBallDiscSet]
    constructor
    · rintro ⟨hxB, hxNo⟩
      by_contra hxS
      obtain ⟨u, huB, hwalk⟩ := hOut x (Finset.mem_sdiff.mpr ⟨hxB, hxS⟩)
      exact hxNo ⟨u, huB, G.siteOpenWalkIn_mono_set σ (Finset.coe_subset.mpr Finset.sdiff_subset)
        x u hwalk⟩
    · intro hxS
      refine ⟨hSB hxS, ?_⟩
      rintro ⟨u, huB, hwalk⟩
      rw [siteOpenWalkIn_iff_exists_walk] at hwalk
      obtain ⟨p, hp⟩ := hwalk
      have huS : u ∉ S := by
        intro huS
        obtain ⟨_, z, huz, hzB⟩ := mem_internalBoundary.mp huB
        have hzS : z ∉ S := fun hzS ↦ hzB (hSB hzS)
        have hfalse := hBdry u (mem_internalBoundary.mpr ⟨huS, z, huz, hzS⟩)
        have htrue := (hp u p.end_mem_support).1
        simp [hfalse] at htrue
      obtain ⟨⟨a, haS⟩, ⟨b, hbS⟩, hab, p₁, p₂, _, rfl⟩ := exists_first_exit_walk p hxS huS
      have hfalse := hBdry a (mem_internalBoundary.mpr ⟨haS, b, hab, hbS⟩)
      have ha_supp : a ∈ (p₁.append (Walk.cons hab p₂)).support :=
        Walk.support_append p₁ (Walk.cons hab p₂) ▸ List.mem_append_left _ p₁.end_mem_support
      have htrue := (hp a ha_supp).1
      simp [hfalse] at htrue

private lemma siteBallDiscSet_dep_compl_vertexInterior {V : Type*} (G : SimpleGraph V)
    [DecidableEq V] [G.LocallyFinite] (w : V) (n : ℕ) (S : Finset V) :
    ∀ σ₁ σ₂ : V → Bool, (∀ z ∉ G.vertexInterior (S : Set V), σ₁ z = σ₂ z) →
      (G.siteBallDiscSet w n σ₁ = S ↔ G.siteBallDiscSet w n σ₂ = S) := by
  suffices h : ∀ σ₁ σ₂ : V → Bool, (∀ z ∉ G.vertexInterior (S : Set V), σ₁ z = σ₂ z) →
      G.siteBallDiscSet w n σ₁ = S → G.siteBallDiscSet w n σ₂ = S from
    fun σ₁ σ₂ hAgree ↦ ⟨h σ₁ σ₂ hAgree, h σ₂ σ₁ fun z hz ↦ (hAgree z hz).symm⟩
  intro σ₁ σ₂ hAgree hEq
  rw [siteBallDiscSet_eq_iff] at hEq ⊢
  rcases hEq with ⟨hSB, hBdry, hOut⟩
  refine ⟨hSB, fun y hy ↦ ?_, fun x hx ↦ ?_⟩
  · have hy_not : y ∉ G.vertexInterior (S : Set V) := by
      obtain ⟨_, z, hyz, hzS⟩ := mem_internalBoundary.mp hy
      exact fun hyInt ↦ hzS (Finset.mem_coe.mp (hyInt.2 z hyz))
    exact (hAgree y hy_not).symm.trans (hBdry y hy)
  · obtain ⟨u, huB, hwalk⟩ := hOut x hx
    rw [siteOpenWalkIn_iff_exists_walk] at hwalk
    obtain ⟨p, hp⟩ := hwalk
    refine ⟨u, huB, (G.siteOpenWalkIn_iff_exists_walk σ₂
        ((G.siteBallFinset w n \ S : Finset V) : Set V) x u).mpr ⟨p, fun q hq ↦ ?_⟩⟩
    have hqNotS : q ∉ (S : Set V) := by
      simpa using (Finset.mem_sdiff.mp (Finset.mem_coe.mp (hp q hq).2)).2
    have hqNotInt : q ∉ G.vertexInterior (S : Set V) := fun hInt ↦
      hqNotS (G.vertexInterior_subset (S : Set V) hInt)
    exact ⟨(hAgree q hqNotInt).symm.trans (hp q hq).1, (hp q hq).2⟩

private lemma exists_prefix_before_visit {V : Type*} {G : SimpleGraph V} {y : V} :
    ∀ {a b : V} (p : G.Walk a b), a ≠ y → y ∈ p.support →
      ∃ (x : V) (_hxy : G.Adj x y) (q : G.Walk a x),
        ∀ z ∈ q.support, z ∈ p.support ∧ z ≠ y
  | a, _, .nil, hay, hy => by
    rw [Walk.support_nil, List.mem_singleton] at hy
    exact False.elim (hay hy.symm)
  | a, _, .cons (v := c) hac r, hay, hy => by
    by_cases hcy : c = y
    · subst hcy
      exact ⟨a, hac, .nil, fun z hz ↦ by
        rw [Walk.support_nil, List.mem_singleton] at hz
        subst hz
        exact ⟨Walk.start_mem_support _, hay⟩⟩
    · rw [Walk.support_cons, List.mem_cons] at hy
      obtain ⟨x, hxy, q, hq⟩ := exists_prefix_before_visit r hcy (hy.resolve_left (Ne.symm hay))
      refine ⟨x, hxy, .cons hac q, fun z hz ↦ ?_⟩
      rw [Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | hz'
      · exact ⟨Walk.start_mem_support _, hay⟩
      · exact ⟨List.mem_cons_of_mem _ (hq z hz').1, (hq z hz').2⟩

private lemma mem_disc_inter_pivotal_iff_reach {V : Type*} (G : SimpleGraph V)
    [DecidableEq V] [G.LocallyFinite] {w : V} {n : ℕ} {S : Finset V}
    (hw : w ∈ G.vertexInterior (S : Set V)) {y : V} (hy : y ∈ G.internalBoundary S)
    (σ : V → Bool) :
    (G.siteBallDiscSet w n σ = S ∧
      σ ∈ pivotalSet (G.siteBallCrossEvent w n) y ∧ σ y = false) ↔
    (G.siteBallDiscSet w n σ = S ∧
      σ ∈ G.siteCutsetReachEvent (S : Set V) w (G.neighborSet y)) := by
  let B := G.siteBallFinset w n
  refine and_congr_right fun hEq ↦ ?_
  obtain ⟨hSB, hBdry, hOut⟩ := (G.siteBallDiscSet_eq_iff w n S σ).mp hEq
  have hy_false : σ y = false := hBdry y hy
  have hw_not_cross : σ ∉ G.siteBallCrossEvent w n :=
    G.self_mem_siteBallDiscSet_iff.mp (hEq ▸ G.vertexInterior_subset (S : Set V) hw)
  constructor
  · rintro ⟨⟨hopen, _⟩, _⟩
    obtain ⟨u, huB, hwalk⟩ := hopen
    rw [siteOpenWalkIn_iff_exists_walk] at hwalk
    obtain ⟨p, hp⟩ := hwalk
    have hyp : y ∈ p.support := by
      by_contra hyNot
      refine hw_not_cross ⟨u, huB, (G.siteOpenWalkIn_iff_exists_walk σ (B : Set V) w u).mpr
        ⟨p, fun z hz ↦ ?_⟩⟩
      have hzy : z ≠ y := fun h ↦ hyNot (h ▸ hz)
      exact ⟨(setCoord_of_ne σ true hzy) ▸ (hp z hz).1, (hp z hz).2⟩
    have hwy : w ≠ y := by
      rintro rfl
      obtain ⟨_, z, hyz, hzS⟩ := mem_internalBoundary.mp hy
      exact hzS (Finset.mem_coe.mp (hw.2 z hyz))
    obtain ⟨x, hxy, q, hq⟩ := exists_prefix_before_visit p hwy hyp
    have hq_open : ∀ z ∈ q.support, σ z = true := fun z hz ↦ by
      have hzy : z ≠ y := (hq z hz).2
      exact (setCoord_of_ne σ true hzy) ▸ (hp z (hq z hz).1).1
    have hqS : ∀ z ∈ q.support, z ∈ (S : Set V) := by
      intro z hz
      by_contra hzS
      obtain ⟨⟨a, haS⟩, ⟨b, hbS⟩, hab, p₁, p₂, _, hq_eq⟩ :=
        exists_first_exit_walk (q.takeUntil z hz) (G.vertexInterior_subset (S : Set V) hw) hzS
      have ha_supp : a ∈ q.support := by
        refine q.support_takeUntil_subset_support hz ?_
        rw [hq_eq, Walk.support_append]
        exact List.mem_append_left _ p₁.end_mem_support
      have hfalse := hBdry a (mem_internalBoundary.mpr ⟨haS, b, hab, hbS⟩)
      have htrue := hq_open a ha_supp
      simp [hfalse] at htrue
    have hqInt : ∀ z ∈ q.support, z ∈ G.vertexInterior (S : Set V) := by
      intro z hz
      refine ⟨hqS z hz, fun b hzb ↦ ?_⟩
      by_contra hbS
      have hfalse := hBdry z (mem_internalBoundary.mpr ⟨Finset.mem_coe.mp (hqS z hz), b, hzb, hbS⟩)
      have htrue := hq_open z hz
      simp [hfalse] at htrue
    exact ⟨x, hxy.symm, (G.siteOpenWalkIn_iff_exists_walk σ
      (G.vertexInterior (S : Set V)) w x).mpr ⟨q, fun z hz ↦ ⟨hq_open z hz, hqInt z hz⟩⟩⟩
  · rintro ⟨x, hyx, hwalk⟩
    refine ⟨⟨?_, ?_⟩, hy_false⟩
    · rw [siteOpenWalkIn_iff_exists_walk] at hwalk
      obtain ⟨p₁, hp₁⟩ := hwalk
      obtain ⟨hyS, z, hyz, hzS⟩ := mem_internalBoundary.mp hy
      have hyB : y ∈ (B : Set V) := Finset.mem_coe.mpr (hSB hyS)
      have hle : σ ≤ setCoord σ y true := le_setCoord_true σ y
      by_cases hzB : z ∈ B
      · obtain ⟨u, huB, hwalk₂⟩ := hOut z (Finset.mem_sdiff.mpr ⟨hzB, hzS⟩)
        rw [siteOpenWalkIn_iff_exists_walk] at hwalk₂
        obtain ⟨p₂, hp₂⟩ := hwalk₂
        refine ⟨u, huB, (G.siteOpenWalkIn_iff_exists_walk (setCoord σ y true)
          (B : Set V) w u).mpr ⟨p₁.append (Walk.cons hyx.symm (Walk.cons hyz p₂)), fun r hr ↦ ?_⟩⟩
        simp only [Walk.support_append, Walk.support_cons, List.tail_cons] at hr
        rcases List.mem_append.mp hr with hr₁ | hr₂
        · exact ⟨Bool.le_iff_imp.mp (hle r) (hp₁ r hr₁).1,
            Finset.mem_coe.mpr (hSB (G.vertexInterior_subset (S : Set V) (hp₁ r hr₁).2))⟩
        · rcases List.mem_cons.mp hr₂ with hry | hr₃
          · rw [hry]
            exact ⟨setCoord_same σ y true, hyB⟩
          · exact ⟨Bool.le_iff_imp.mp (hle r) (hp₂ r hr₃).1,
              Finset.mem_coe.mpr (Finset.mem_sdiff.mp (Finset.mem_coe.mp (hp₂ r hr₃).2)).1⟩
      · refine ⟨y, mem_internalBoundary.mpr ⟨hSB hyS, z, hyz, hzB⟩,
          (G.siteOpenWalkIn_iff_exists_walk (setCoord σ y true) (B : Set V) w y).mpr
            ⟨p₁.concat hyx.symm, fun r hr ↦ ?_⟩⟩
        rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hr
        rcases hr with hr₁ | hr₂
        · exact ⟨Bool.le_iff_imp.mp (hle r) (hp₁ r hr₁).1,
            Finset.mem_coe.mpr (hSB (G.vertexInterior_subset (S : Set V) (hp₁ r hr₁).2))⟩
        · rw [hr₂]
          exact ⟨setCoord_same σ y true, hyB⟩
    · rwa [show setCoord σ y false = σ by rw [← hy_false, setCoord_self]]

private lemma not_mem_vertexInterior_disc_pivotal {V : Type*} (G : SimpleGraph V)
    [DecidableEq V] [G.LocallyFinite] {w : V} {n : ℕ} {S : Finset V}
    (hwS : w ∈ S) (hwNot : w ∉ G.vertexInterior (S : Set V)) {σ : V → Bool}
    (hEq : G.siteBallDiscSet w (n + 1) σ = S) :
    σ ∈ pivotalSet (G.siteBallCrossEvent w (n + 1)) w ∧ σ w = false := by
  let B := G.siteBallFinset w (n + 1)
  obtain ⟨hSB, _, hOut⟩ := (G.siteBallDiscSet_eq_iff w (n + 1) S σ).mp hEq
  have hvEx : ∃ v : V, G.Adj w v ∧ v ∉ (S : Set V) := by
    by_contra hno
    apply hwNot
    refine ⟨Finset.mem_coe.mpr hwS, fun v hwv ↦ ?_⟩
    by_contra hvS
    exact hno ⟨v, hwv, hvS⟩
  obtain ⟨v, hwv, hvS⟩ := hvEx
  have hvB : v ∈ B :=
    Finset.mem_coe.mp ((G.siteBallFinset_subset_vertexInterior_succ w n
      (G.self_mem_siteBallFinset w n)).2 v hwv)
  obtain ⟨u, huB, hwalk⟩ := hOut v (Finset.mem_sdiff.mpr ⟨hvB, by simpa using hvS⟩)
  have hwNo : ¬ ∃ u' ∈ G.internalBoundary B, G.siteOpenWalkIn σ (B : Set V) w u' :=
    ((G.mem_siteBallDiscSet).mp (hEq ▸ hwS)).2
  have hw_false : σ w = false := by
    cases hσw : σ w
    · rfl
    · exact False.elim (hwNo ⟨u, huB, siteOpenWalkIn_cons hwv hσw
        (Finset.mem_coe.mpr (G.self_mem_siteBallFinset w (n + 1)))
        (G.siteOpenWalkIn_mono_set σ (Finset.coe_subset.mpr Finset.sdiff_subset) v u hwalk)⟩)
  refine ⟨⟨?_, ?_⟩, hw_false⟩
  · have hwalk' := G.siteOpenWalkIn_mono_config (le_setCoord_true σ w)
      ((B \ S : Finset V) : Set V) v u hwalk
    exact ⟨u, huB, siteOpenWalkIn_cons hwv (setCoord_same σ w true)
      (Finset.mem_coe.mpr (G.self_mem_siteBallFinset w (n + 1)))
      (G.siteOpenWalkIn_mono_set _ (Finset.coe_subset.mpr Finset.sdiff_subset) v u hwalk')⟩
  · rwa [show setCoord σ w false = σ by rw [← hw_false, setCoord_self]]

private lemma measurable_joinSetConfig_left_const {ι : Type*} (U : Set ι) (b : Bool) :
    Measurable (fun η : (Uᶜ : Set ι) → Bool ↦ joinSetConfig U (fun _ ↦ b, η)) := by
  refine Measurable.of_eval fun q ↦ ?_
  by_cases hq : q ∈ U
  · have heq : (fun η : (Uᶜ : Set ι) → Bool ↦ joinSetConfig U (fun _ ↦ b, η) q) =
        fun _ ↦ b := funext fun η ↦ joinSetConfig_of_mem U _ hq
    rw [heq]; exact measurable_const
  · have heq : (fun η : (Uᶜ : Set ι) → Bool ↦ joinSetConfig U (fun _ ↦ b, η) q) =
        fun η ↦ η ⟨q, hq⟩ := funext fun η ↦ joinSetConfig_of_notMem U _ hq
    rw [heq]; exact measurable_pi_apply (⟨q, hq⟩ : (Uᶜ : Set ι))

private lemma measurable_joinSetConfig_right_const {ι : Type*} (U : Set ι) (b : Bool) :
    Measurable (fun η : U → Bool ↦ joinSetConfig U (η, fun _ ↦ b)) := by
  refine Measurable.of_eval fun q ↦ ?_
  by_cases hq : q ∈ U
  · have heq : (fun η : U → Bool ↦ joinSetConfig U (η, fun _ ↦ b) q) =
        fun η ↦ η ⟨q, hq⟩ := funext fun η ↦ joinSetConfig_of_mem U _ hq
    rw [heq]; exact measurable_pi_apply (⟨q, hq⟩ : U)
  · have heq : (fun η : U → Bool ↦ joinSetConfig U (η, fun _ ↦ b) q) =
        fun _ ↦ b := funext fun η ↦ joinSetConfig_of_notMem U _ hq
    rw [heq]; exact measurable_const

private lemma indepSet_siteMeasure_of_compl_dep {V : Type*} (G : SimpleGraph V)
    (q : unitInterval) (U : Set V) {A B : Set (V → Bool)}
    (hmA : MeasurableSet A) (hmB : MeasurableSet B)
    (hA : ∀ σ₁ σ₂ : V → Bool, (∀ z ∉ U, σ₁ z = σ₂ z) → (σ₁ ∈ A ↔ σ₂ ∈ A))
    (hB : ∀ σ₁ σ₂ : V → Bool, (∀ z ∈ U, σ₁ z = σ₂ z) → (σ₁ ∈ B ↔ σ₂ ∈ B)) :
    IndepSet A B (G.siteMeasure q) := by
  have hpreA : A = (Uᶜ : Set V).domRestrict ⁻¹'
      {η : (Uᶜ : Set V) → Bool | joinSetConfig U (fun _ ↦ false, η) ∈ A} := by
    ext σ; simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    exact hA σ _ fun z hz ↦ (joinSetConfig_of_notMem U (fun _ ↦ false, Uᶜ.domRestrict σ) hz).symm
  have hpreB : B = U.domRestrict ⁻¹'
      {η : U → Bool | joinSetConfig U (η, fun _ ↦ false) ∈ B} := by
    ext σ; simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    exact hB σ _ fun z hz ↦ (joinSetConfig_of_mem U (U.domRestrict σ, fun _ ↦ false) hz).symm
  rw [siteMeasure_def, bernoulliHomMeasure_def]
  refine (indep_comap_domRestrict_bernoulliProdMeasure (fun _ ↦ q)
    (disjoint_compl_left : Disjoint Uᶜ U)).indepSet_of_measurableSet ?_ ?_
  · exact ⟨_, hmA.preimage (measurable_joinSetConfig_left_const U false), hpreA.symm⟩
  · exact ⟨_, hmB.preimage (measurable_joinSetConfig_right_const U false), hpreB.symm⟩

private lemma siteCutsetPhi_eq_sum_internalBoundary {V : Type*} (G : SimpleGraph V)
    [DecidableEq V] [G.LocallyFinite] (q : unitInterval) (w : V) (S : Finset V)
    (hw : w ∈ G.vertexInterior (S : Set V)) :
    G.siteCutsetPhi q w (S : Set V) =
      ∑ y ∈ G.internalBoundary S,
        (G.siteMeasure q).real (G.siteCutsetReachEvent (S : Set V) w (G.neighborSet y)) := by
  rw [G.siteCutsetPhi_of_mem_vertexInterior q hw]
  let Bdy := {y : V // y ∈ (S : Set V) ∧ ∃ z ∉ (S : Set V), G.Adj y z}
  let e : G.internalBoundary S ≃ Bdy :=
    { toFun := fun y ↦ ⟨y.1, Finset.mem_coe.mp (mem_internalBoundary.mp y.2).1,
        let ⟨z, hyz, hz⟩ := (mem_internalBoundary.mp y.2).2
        ⟨z, by simpa using hz, hyz⟩⟩
      invFun := fun y ↦ ⟨y.1, mem_internalBoundary.mpr ⟨Finset.mem_coe.mpr y.2.1,
        let ⟨z, hz, hyz⟩ := y.2.2
        ⟨z, hyz, by simpa using hz⟩⟩⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext rfl }
  rw [← Equiv.tsum_eq e, tsum_fintype, ← Finset.sum_coe_sort (G.internalBoundary S)]
  rfl

private lemma one_sub_mul_one_sub_measure_le_one_sub_mul_sum_pivotal
    {V : Type*} (G : SimpleGraph V) [DecidableEq V] [G.LocallyFinite]
    (w : V) (n : ℕ) (q : unitInterval) {ε₁ : ℝ} (hε₁ : 0 < ε₁)
    (hphi : ∀ S : Set V, S.Finite → w ∈ G.vertexInterior S →
      1 - ε₁ < G.siteCutsetPhi q w S) :
    (1 - ε₁) * (1 - (G.siteMeasure q).real (G.siteBallCrossEvent w (n + 1))) ≤
      (1 - (q : ℝ)) * ∑ y ∈ G.siteBallFinset w (n + 1),
        (G.siteMeasure q).real (pivotalSet (G.siteBallCrossEvent w (n + 1)) y) := by
  let B := G.siteBallFinset w (n + 1)
  let E := G.siteBallCrossEvent w (n + 1)
  have hmE : MeasurableSet E := G.measurableSet_siteBallCrossEvent w (n + 1)
  let P_ev : V → Set (V → Bool) := fun y ↦ pivotalSet E y ∩ {σ | σ y = false}
  have hmP : ∀ y : V, MeasurableSet (P_ev y) := fun y ↦
    (measurableSet_pivotalSet hmE y).inter
      ((measurableSet_singleton false).preimage (measurable_pi_apply y))
  have hPiv_prob : ∀ y : V,
      (1 - (q : ℝ)) * (G.siteMeasure q).real (pivotalSet E y) =
        (G.siteMeasure q).real (P_ev y) := fun y ↦ by
    have hpart : pivotalSet E y = (pivotalSet E y ∩ {σ | σ y = true}) ∪ P_ev y := by
      ext σ; cases h : σ y <;> simp [P_ev, h]
    have hdisj : Disjoint (pivotalSet E y ∩ {σ | σ y = true}) (P_ev y) :=
      Set.disjoint_left.mpr fun σ ⟨_, h1⟩ ⟨_, h0⟩ ↦ Bool.false_ne_true (h0.symm.trans h1)
    have htrue : (G.siteMeasure q).real (pivotalSet E y ∩ {σ | σ y = true}) =
        (q : ℝ) * (G.siteMeasure q).real (pivotalSet E y) := by
      rw [Set.inter_comm, ← inter_pivotalSet_eq_eval_true_inter, siteMeasure_def,
        bernoulliHomMeasure_def, bernoulliProdMeasure_real_inter_pivotalSet (fun _ ↦ q) hmE y]
    have hunion : (G.siteMeasure q).real (pivotalSet E y) =
        (q : ℝ) * (G.siteMeasure q).real (pivotalSet E y) + (G.siteMeasure q).real (P_ev y) := by
      conv_lhs => rw [hpart]
      rw [measureReal_union hdisj (hmP y) (measure_ne_top _ _), htrue]
    linarith
  rw [Finset.mul_sum, Finset.sum_congr rfl fun y _ ↦ hPiv_prob y]
  let candidates : Finset (Finset V) := B.powerset.filter fun S ↦ w ∈ S
  let D_ev : Finset V → Set (V → Bool) := fun S ↦ {σ | G.siteBallDiscSet w (n + 1) σ = S}
  have hmD : ∀ S : Finset V, MeasurableSet (D_ev S) :=
    fun S ↦ measurableSet_of_dependsOn (G.siteBallDiscSet_dependsOn w (n + 1) S)
  have hdisj_S : (candidates : Set (Finset V)).PairwiseDisjoint D_ev :=
    fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hne (h₁.symm.trans h₂)
  have hpart_compl : Eᶜ = ⋃ S ∈ candidates, D_ev S := by
    ext σ
    simp only [Set.mem_compl_iff, Set.mem_iUnion, Set.mem_ofPred_eq, candidates,
      Finset.mem_filter, Finset.mem_powerset, D_ev]
    exact ⟨fun hnot ↦ ⟨G.siteBallDiscSet w (n + 1) σ,
        ⟨G.siteBallDiscSet_subset w (n + 1) σ, G.self_mem_siteBallDiscSet_iff.mpr hnot⟩, rfl⟩,
      fun ⟨_, ⟨_, hwS⟩, hEq⟩ ↦ G.self_mem_siteBallDiscSet_iff.mp (hEq.symm ▸ hwS)⟩
  have h1_sub : 1 - (G.siteMeasure q).real E =
      ∑ S ∈ candidates, (G.siteMeasure q).real (D_ev S) := by
    rw [← probReal_compl_eq_one_sub hmE, hpart_compl,
      measureReal_biUnion_finset hdisj_S (fun S _ ↦ hmD S)]
  have hP_split : ∀ y : V, (G.siteMeasure q).real (P_ev y) =
      ∑ S ∈ candidates, (G.siteMeasure q).real (D_ev S ∩ P_ev y) := fun y ↦ by
    have hsub : P_ev y ⊆ Eᶜ := fun σ ⟨⟨_, hfalse⟩, hσy⟩ ↦ by
      rwa [show setCoord σ y false = σ by rw [← hσy, setCoord_self]] at hfalse
    have hu : P_ev y = ⋃ S ∈ candidates, D_ev S ∩ P_ev y := by
      rw [← Set.iUnion₂_inter, ← hpart_compl, Set.inter_eq_self_of_subset_right hsub]
    conv_lhs => rw [hu]
    exact measureReal_biUnion_finset
      (fun _ h₁ _ h₂ hne ↦ (hdisj_S h₁ h₂ hne).mono Set.inter_subset_left Set.inter_subset_left)
      (fun S _ ↦ (hmD S).inter (hmP y)) (fun S _ ↦ measure_ne_top (G.siteMeasure q) _)
  simp_rw [hP_split]
  rw [Finset.sum_comm, h1_sub, Finset.mul_sum]
  refine Finset.sum_le_sum fun S hScand ↦ ?_
  obtain ⟨hSpow, hwS⟩ := Finset.mem_filter.mp hScand
  have hSB : S ⊆ B := Finset.mem_powerset.mp hSpow
  by_cases hw_int : w ∈ G.vertexInterior (S : Set V)
  · have hterm_eq : ∀ y ∈ G.internalBoundary S,
        (G.siteMeasure q).real (D_ev S ∩ P_ev y) =
          (G.siteMeasure q).real (D_ev S) *
            (G.siteMeasure q).real (G.siteCutsetReachEvent (S : Set V) w (G.neighborSet y)) := by
      intro y hy
      have hinter : D_ev S ∩ P_ev y =
          D_ev S ∩ G.siteCutsetReachEvent (S : Set V) w (G.neighborSet y) := by
        ext σ; exact G.mem_disc_inter_pivotal_iff_reach hw_int hy σ
      rw [hinter]
      have hind : IndepSet (D_ev S) (G.siteCutsetReachEvent (S : Set V) w (G.neighborSet y))
          (G.siteMeasure q) := by
        refine G.indepSet_siteMeasure_of_compl_dep q (G.vertexInterior (S : Set V))
          (hmD S) (G.measurableSet_siteCutsetReachEvent_of_finite S.finite_toSet w _)
          (G.siteBallDiscSet_dep_compl_vertexInterior w (n + 1) S) ?_
        intro σ₁ σ₂ hAgree
        suffices hdir : ∀ η₁ η₂ : V → Bool, (∀ z ∈ G.vertexInterior (S : Set V), η₁ z = η₂ z) →
            η₁ ∈ G.siteCutsetReachEvent (S : Set V) w (G.neighborSet y) →
            η₂ ∈ G.siteCutsetReachEvent (S : Set V) w (G.neighborSet y) from
          ⟨hdir σ₁ σ₂ hAgree, hdir σ₂ σ₁ fun z hz ↦ (hAgree z hz).symm⟩
        rintro η₁ η₂ hη ⟨x, hxN, hwalk⟩
        rw [siteOpenWalkIn_iff_exists_walk] at hwalk
        obtain ⟨p, hp⟩ := hwalk
        exact ⟨x, hxN, (G.siteOpenWalkIn_iff_exists_walk η₂
          (G.vertexInterior (S : Set V)) w x).mpr
            ⟨p, fun z hz ↦ ⟨(hη z (hp z hz).2) ▸ (hp z hz).1, (hp z hz).2⟩⟩⟩
      rw [measureReal_def, hind.measure_inter_eq_mul, ENNReal.toReal_mul]
      rfl
    have hphi_lt := hphi (S : Set V) S.finite_toSet hw_int
    rw [G.siteCutsetPhi_eq_sum_internalBoundary q w S hw_int] at hphi_lt
    calc
      (1 - ε₁) * (G.siteMeasure q).real (D_ev S)
        ≤ (G.siteMeasure q).real (D_ev S) *
            ∑ y ∈ G.internalBoundary S,
              (G.siteMeasure q).real (G.siteCutsetReachEvent (S : Set V) w (G.neighborSet y)) := by
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_left hphi_lt.le measureReal_nonneg
      _ = ∑ y ∈ G.internalBoundary S, (G.siteMeasure q).real (D_ev S ∩ P_ev y) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun y hy ↦ (hterm_eq y hy).symm
      _ ≤ ∑ y ∈ B, (G.siteMeasure q).real (D_ev S ∩ P_ev y) :=
          Finset.sum_le_sum_of_subset_of_nonneg
            ((G.internalBoundary_subset S).trans hSB) fun _ _ _ ↦ measureReal_nonneg
  · have hsub_w : D_ev S ⊆ D_ev S ∩ P_ev w := fun σ hσ ↦
      ⟨hσ, not_mem_vertexInterior_disc_pivotal G hwS hw_int hσ⟩
    calc
      (1 - ε₁) * (G.siteMeasure q).real (D_ev S)
        ≤ 1 * (G.siteMeasure q).real (D_ev S) :=
          mul_le_mul_of_nonneg_right (by linarith) measureReal_nonneg
      _ = (G.siteMeasure q).real (D_ev S) := one_mul _
      _ ≤ (G.siteMeasure q).real (D_ev S ∩ P_ev w) := measureReal_mono hsub_w
      _ ≤ ∑ y ∈ B, (G.siteMeasure q).real (D_ev S ∩ P_ev y) :=
          Finset.single_le_sum (f := fun y ↦ (G.siteMeasure q).real (D_ev S ∩ P_ev y))
            (fun _ _ ↦ measureReal_nonneg) (G.self_mem_siteBallFinset w (n + 1))

private lemma one_sub_rpow_le_ballCrossEvent {V : Type*} (G : SimpleGraph V)
    [DecidableEq V] [G.LocallyFinite] {p : unitInterval} (hp1 : (p : ℝ) < 1)
    {p₁ : unitInterval} (hp₁ : (p₁ : ℝ) ≤ (p : ℝ)) {ε₁ : ℝ} (hε₁ : 0 < ε₁) (hε₁_lt : ε₁ < 1)
    (w : V)
    (hphi : ∀ q : unitInterval, (p₁ : ℝ) ≤ (q : ℝ) → ∀ S : Set V, S.Finite →
      w ∈ G.vertexInterior S → 1 - ε₁ < G.siteCutsetPhi q w S)
    (n : ℕ) :
    1 - ((1 - (p : ℝ)) / (1 - (p₁ : ℝ))) ^ (1 - ε₁) ≤
      (G.siteMeasure p).real (G.siteBallCrossEvent w (n + 1)) := by
  classical
  let B := G.siteBallFinset w (n + 1)
  let E := G.siteBallCrossEvent w (n + 1)
  have hE_up : IsUpperSet E := G.isUpperSet_siteBallCrossEvent w (n + 1)
  have hE_dep : DependsOn E B := G.dependsOn_siteBallCrossEvent w (n + 1)
  have hprob_eq : ∀ q : unitInterval,
      (G.siteMeasure q).real E = multilinearExt (restrictEvent E B) (fun _ ↦ (q : ℝ)) := fun q ↦ by
    rw [multilinearExt_const_coe_eq_bernoulliHomMeasure_real, siteMeasure_def,
      bernoulliHomMeasure_def, bernoulliProdMeasure_real_eq_restrictEvent (fun _ : V ↦ q) hE_dep]
    rfl
  let θ : ℝ → ℝ := fun s ↦ multilinearExt (restrictEvent E B) (fun _ ↦ s)
  let α : ℝ := 1 - ε₁
  have hα_pos : 0 < α := sub_pos.mpr hε₁_lt
  let g : ℝ → ℝ := fun s ↦ (1 - θ s) / (1 - s) ^ α
  have hθ_cont : Continuous θ :=
    (ContDiff.comp (contDiff_multilinearExt _) (contDiff_pi.mpr fun _ ↦ contDiff_id)).continuous
  have hIcc_pos : ∀ s ∈ Set.Icc (p₁ : ℝ) (p : ℝ), 0 < 1 - s :=
    fun _ hs ↦ sub_pos.mpr (lt_of_le_of_lt hs.2 hp1)
  have hg_cont : ContinuousOn g (Set.Icc (p₁ : ℝ) (p : ℝ)) :=
    (continuousOn_const.sub hθ_cont.continuousOn).div
      ((continuousOn_const.sub continuousOn_id).rpow_const fun s hs ↦
        Or.inl (hIcc_pos s hs).ne')
      fun s hs ↦ (Real.rpow_pos_of_pos (hIcc_pos s hs) α).ne'
  have hg_deriv : ∀ s ∈ Set.Icc (p₁ : ℝ) (p : ℝ), ∃ g' : ℝ, HasDerivAt g g' s ∧ g' ≤ 0 := by
    intro s hs
    let qs : unitInterval := ⟨s, p₁.2.1.trans hs.1, (lt_of_le_of_lt hs.2 hp1).le⟩
    have hθ_hd : HasDerivAt θ
        (∑ y : B, (bernoulliHomMeasure B qs).real (pivotalSet (restrictEvent E B) y)) s :=
      hasDerivAt_multilinearExt_const_of_isUpperSet (isUpperSet_restrictEvent hE_up B) qs
    have hnum_hd : HasDerivAt (fun t : ℝ ↦ 1 - θ t)
        (-(∑ y : B, (bernoulliHomMeasure B qs).real (pivotalSet (restrictEvent E B) y))) s :=
      hθ_hd.const_sub 1
    have h1ms_pos : 0 < 1 - s := hIcc_pos s hs
    have hden_hd : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ α) (α * (1 - s) ^ (α - 1) * (-1)) s :=
      (((hasDerivAt_id s).const_sub (1 : ℝ)).rpow_const (Or.inl h1ms_pos.ne')).congr_deriv
        (by dsimp; ring)
    refine ⟨_, hnum_hd.div hden_hd (Real.rpow_pos_of_pos h1ms_pos α).ne', ?_⟩
    refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg ((1 - s) ^ α))
    have hsum_piv : (∑ y : B, (bernoulliHomMeasure B qs).real (pivotalSet (restrictEvent E B) y)) =
        ∑ y ∈ B, (G.siteMeasure qs).real (pivotalSet E y) := by
      rw [← Finset.sum_attach B]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [siteMeasure_def, bernoulliHomMeasure_def]
      exact (bernoulliProdMeasure_real_pivotalSet_eq_restrictEvent
        (fun _ : V ↦ qs) hE_dep y.2).symm
    have hineq := one_sub_mul_one_sub_measure_le_one_sub_mul_sum_pivotal G w n qs hε₁
      (fun S hS hwInt ↦ hphi qs hs.1 S hS hwInt)
    have hθ_qs : θ s = (G.siteMeasure qs).real (G.siteBallCrossEvent w (n + 1)) :=
      (hprob_eq qs).symm
    have hpow_split : (1 - s) ^ α = (1 - s) * (1 - s) ^ (α - 1) := by
      conv_lhs => rw [show α = 1 + (α - 1) by ring, Real.rpow_add h1ms_pos, Real.rpow_one]
    have hpow_nn : 0 ≤ (1 - s) ^ (α - 1) := (Real.rpow_pos_of_pos h1ms_pos (α - 1)).le
    rw [← hθ_qs] at hineq
    have hnum_eq :
        (-(∑ y ∈ B, (G.siteMeasure qs).real (pivotalSet E y))) * (1 - s) ^ α -
          (1 - θ s) * (α * (1 - s) ^ (α - 1) * (-1)) =
        (1 - s) ^ (α - 1) *
          (α * (1 - θ s) - (1 - s) * ∑ y ∈ B, (G.siteMeasure qs).real (pivotalSet E y)) := by
      rw [hpow_split]; ring
    rw [hsum_piv, hnum_eq]
    exact mul_nonpos_of_nonneg_of_nonpos hpow_nn (by dsimp [qs, α, B, E] at hineq ⊢; linarith)
  have hg_anti : AntitoneOn g (Set.Icc (p₁ : ℝ) (p : ℝ)) :=
    antitoneOn_of_deriv_nonpos (convex_Icc (p₁ : ℝ) (p : ℝ)) hg_cont
      (fun s hs ↦
        (hg_deriv s (interior_subset hs)).choose_spec.1.differentiableAt.differentiableWithinAt)
      (fun s hs ↦ by
        obtain ⟨g', hg', hle0⟩ := hg_deriv s (interior_subset hs)
        rwa [hg'.deriv])
  have hgp_le : g (p : ℝ) ≤ g (p₁ : ℝ) := hg_anti ⟨le_rfl, hp₁⟩ ⟨hp₁, le_rfl⟩ hp₁
  have h1p_pos : 0 < 1 - (p : ℝ) := sub_pos.mpr hp1
  have h1p₁_pos : 0 < 1 - (p₁ : ℝ) := sub_pos.mpr (lt_of_le_of_lt hp₁ hp1)
  have hθp₁_nn : 0 ≤ θ (p₁ : ℝ) := by
    change 0 ≤ multilinearExt (restrictEvent E B) (fun _ ↦ (p₁ : ℝ))
    rw [← hprob_eq p₁]; exact measureReal_nonneg
  have hstep : (1 - θ (p : ℝ)) / (1 - (p : ℝ)) ^ α ≤ 1 / (1 - (p₁ : ℝ)) ^ α :=
    hgp_le.trans (div_le_div_of_nonneg_right (by linarith)
      (Real.rpow_pos_of_pos h1p₁_pos α).le)
  have hstep' : 1 - θ (p : ℝ) ≤ ((1 - (p : ℝ)) / (1 - (p₁ : ℝ))) ^ α := by
    rw [div_le_iff₀ (Real.rpow_pos_of_pos h1p_pos α)] at hstep
    rw [Real.div_rpow h1p_pos.le h1p₁_pos.le]
    simpa [div_eq_mul_inv, mul_comm] using hstep
  rw [hprob_eq p]
  change 1 - ((1 - (p : ℝ)) / (1 - (p₁ : ℝ))) ^ α ≤ θ (p : ℝ)
  linarith

/-- **Supercritical Margulis–Russo differential inequality for site percolation** (Li 2025):
if $p_1 \le p < 1$, $\varepsilon_1 > 0$, and $\varphi_q^{\mathrm{site}}(w, S) > 1 - \varepsilon_1$
for every $q \in [p_1, p]$ and every finite set $S$ with $w \in \mathrm{int}_G(S)$, then
$1 - \bigl(\frac{1 - p}{1 - p_1}\bigr)^{1 - \varepsilon_1} \le
\theta_G^{\mathrm{site}}(p, w)$. -/
theorem one_sub_rpow_le_siteTheta_of_siteCutsetPhi_gt
    {V : Type*} (G : SimpleGraph V) (hconn : G.Connected) [G.LocallyFinite]
    {p : unitInterval} (hp1 : (p : ℝ) < 1) {p₁ : unitInterval} (hp₁ : (p₁ : ℝ) ≤ (p : ℝ))
    {ε₁ : ℝ} (hε₁ : 0 < ε₁) (w : V)
    (hphi : ∀ q : unitInterval, (p₁ : ℝ) ≤ (q : ℝ) → ∀ S : Set V, S.Finite →
      w ∈ G.vertexInterior S → 1 - ε₁ < G.siteCutsetPhi q w S) :
    1 - ((1 - (p : ℝ)) / (1 - (p₁ : ℝ))) ^ (1 - ε₁) ≤ G.siteTheta p w := by
  by_cases hε₁_lt : ε₁ < 1
  · classical
    have htend_enn : Filter.Tendsto
        (fun n : ℕ ↦ G.siteMeasure p (G.siteBallCrossEvent w (n + 1))) Filter.atTop
        (nhds (G.siteMeasure p (⋂ n : ℕ, G.siteBallCrossEvent w (n + 1)))) :=
      tendsto_measure_iInter_atTop
        (fun n ↦ (G.measurableSet_siteBallCrossEvent w (n + 1)).nullMeasurableSet)
        (fun n m hnm ↦ G.siteBallCrossEvent_anti hconn w (Nat.succ_le_succ hnm))
        ⟨0, measure_ne_top _ _⟩
    have htend : Filter.Tendsto
        (fun n : ℕ ↦ (G.siteMeasure p).real (G.siteBallCrossEvent w (n + 1))) Filter.atTop
        (nhds ((G.siteMeasure p).real (⋂ n : ℕ, G.siteBallCrossEvent w (n + 1)))) :=
      (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp htend_enn
    rw [siteTheta_def, ← G.iInter_siteBallCrossEvent_eq_siteInfClusterEvent hconn w]
    exact ge_of_tendsto htend (Filter.Eventually.of_forall fun n ↦
      one_sub_rpow_le_ballCrossEvent G hp1 hp₁ hε₁ hε₁_lt w hphi n)
  · have h1p_pos : 0 < 1 - (p : ℝ) := sub_pos.mpr hp1
    have h1p₁_pos : 0 < 1 - (p₁ : ℝ) := sub_pos.mpr (lt_of_le_of_lt hp₁ hp1)
    have hratio_pos : 0 < (1 - (p : ℝ)) / (1 - (p₁ : ℝ)) := div_pos h1p_pos h1p₁_pos
    have hratio_le : (1 - (p : ℝ)) / (1 - (p₁ : ℝ)) ≤ 1 :=
      (div_le_one h1p₁_pos).mpr (by linarith)
    have hexp_nonpos : 1 - ε₁ ≤ 0 := by linarith
    have hone_le_rpow : 1 ≤ ((1 - (p : ℝ)) / (1 - (p₁ : ℝ))) ^ (1 - ε₁) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hratio_pos hratio_le hexp_nonpos
    exact le_trans (by linarith) (measureReal_nonneg : 0 ≤ G.siteTheta p w)

end DifferentialInequality

/-! ### Cutset characterization of the site percolation critical probability -/

section CutsetCharacterization

/-- Above $\tilde{p}_c^{\mathrm{site}}(G)$, there exists a witness triple $(p_1, \varepsilon_1, w)$
with $\tilde{p}_c^{\mathrm{site}}(G) < p_1 < p$, $0 < \varepsilon_1 < \varepsilon$, tightened
exponent ratio, and uniform cutset lower bound $\varphi_q^{\mathrm{site}}(w, S) > 1 - \varepsilon_1$
for all $q \ge p_1$ and finite $S$ with $w \in \mathrm{int}_G(S)$. -/
theorem exists_witness_siteCutsetPhi_gt_of_siteCutsetCritProb_lt
    {V : Type*} (G : SimpleGraph V) {p : unitInterval}
    (hpc : G.siteCutsetCritProb < (p : ℝ)) (hp1 : (p : ℝ) < 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ (p₁ : unitInterval) (ε₁ : ℝ) (w : V),
      G.siteCutsetCritProb < (p₁ : ℝ) ∧ (p₁ : ℝ) < (p : ℝ) ∧
      0 < ε₁ ∧ ε₁ < ε ∧
      ((1 - (p : ℝ)) / (1 - (p₁ : ℝ))) ^ (1 - ε₁) <
        ((1 - (p : ℝ)) / (1 - G.siteCutsetCritProb)) ^ (1 - ε) ∧
      ∀ q : unitInterval, (p₁ : ℝ) ≤ (q : ℝ) → ∀ S : Set V, S.Finite →
        w ∈ G.vertexInterior S → 1 - ε₁ < G.siteCutsetPhi q w S := by
  let ε₁ : ℝ := ε / 2
  have hε₁ : 0 < ε₁ := half_pos hε
  have hε₁_lt : ε₁ < ε := half_lt_self hε
  let t₀ : ℝ := G.siteCutsetCritProb
  have ht₀_nonneg : 0 ≤ t₀ := G.siteCutsetCritProb_mem_Icc.1
  have h1mp_pos : 0 < 1 - (p : ℝ) := sub_pos.mpr hp1
  have h1mt₀_pos : 0 < 1 - t₀ := sub_pos.mpr (lt_trans hpc hp1)
  let b : ℝ := (1 - (p : ℝ)) / (1 - t₀)
  have hb_pos : 0 < b := div_pos h1mp_pos h1mt₀_pos
  have hb_lt : b < 1 := (div_lt_one h1mt₀_pos).mpr (by linarith [hpc])
  have hrpow_lt : b ^ (1 - ε₁) < b ^ (1 - ε) :=
    Real.rpow_lt_rpow_of_exponent_gt hb_pos hb_lt (by linarith)
  let h : ℝ → ℝ := fun t ↦ ((1 - (p : ℝ)) / (1 - t)) ^ (1 - ε₁)
  have hcont : ContinuousAt h t₀ :=
    (continuousAt_const.div (continuousAt_const.sub continuousAt_id) h1mt₀_pos.ne').rpow_const
      (Or.inl hb_pos.ne')
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp
    (hcont.tendsto.eventually (eventually_lt_nhds hrpow_lt))
  let r : ℝ := t₀ + min δ ((p : ℝ) - t₀) / 2
  have hmin_pos : 0 < min δ ((p : ℝ) - t₀) := lt_min hδ_pos (sub_pos.mpr hpc)
  have ht₀_lt_r : t₀ < r := by dsimp [r]; linarith
  have hr_lt_p : r < (p : ℝ) := by
    have : min δ ((p : ℝ) - t₀) ≤ (p : ℝ) - t₀ := min_le_right _ _
    dsimp [r]; linarith
  let p₁ : unitInterval := ⟨r, ht₀_nonneg.trans ht₀_lt_r.le, hr_lt_p.le.trans p.2.2⟩
  have hdist_lt : Dist.dist (p₁ : ℝ) t₀ < δ := by
    have hle : min δ ((p : ℝ) - t₀) ≤ δ := min_le_left _ _
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht₀_lt_r)]
    dsimp [p₁, r]; linarith
  have hnot_mem : p₁ ∉ {q : unitInterval | ∃ ε₀ > (0 : ℝ), ∀ v : V, ∃ S : Set V,
      S.Finite ∧ v ∈ G.vertexInterior S ∧ G.siteCutsetPhi q v S ≤ 1 - ε₀} := by
    intro hmem
    have hle : (p₁ : ℝ) ≤ G.siteCutsetCritProb :=
      le_csSup (bddAbove_Icc.mono (Subtype.coe_image_subset _ _)) ⟨p₁, hmem, rfl⟩
    exact ht₀_lt_r.not_ge hle
  simp only [Set.mem_ofPred_eq, not_exists, not_and, not_forall, not_le] at hnot_mem
  obtain ⟨w, hw⟩ := hnot_mem ε₁ hε₁
  refine ⟨p₁, ε₁, w, ht₀_lt_r, hr_lt_p, hε₁, hε₁_lt, hδ hdist_lt, fun q hqp₁ S hS hwInt ↦ ?_⟩
  exact (hw S hS hwInt).trans_le (G.siteCutsetPhi_mono w hS (Subtype.mk_le_mk.mpr hqp₁))

private lemma siteTheta_pos_of_siteCutsetCritProb_lt
    {V : Type*} (G : SimpleGraph V) [Infinite V] (hconn : G.Connected) [G.LocallyFinite]
    {p : unitInterval} (hpc : G.siteCutsetCritProb < (p : ℝ)) (v : V) :
    0 < G.siteTheta p v := by
  have : Countable V := G.countable_of_connected_locallyFinite hconn
  by_cases hp1 : (p : ℝ) = 1
  · have hp_eq : p = 1 := Subtype.ext hp1
    subst hp_eq
    rw [G.siteTheta_one_of_infinite (Set.infinite_univ.mono fun u _ ↦ hconn v u)]
    exact zero_lt_one
  · have hp_lt : (p : ℝ) < 1 := lt_of_le_of_ne p.2.2 hp1
    obtain ⟨p₁, ε₁, w, _, hp₁p, hε₁, hε₁_lt, _, hphi⟩ :=
      G.exists_witness_siteCutsetPhi_gt_of_siteCutsetCritProb_lt hpc hp_lt zero_lt_one
    have hlow := G.one_sub_rpow_le_siteTheta_of_siteCutsetPhi_gt hconn hp_lt hp₁p.le hε₁ w hphi
    have h1mp_pos : 0 < 1 - (p : ℝ) := sub_pos.mpr hp_lt
    have h1mp₁_pos : 0 < 1 - (p₁ : ℝ) := sub_pos.mpr (lt_trans hp₁p hp_lt)
    have hrpow_lt_one : ((1 - (p : ℝ)) / (1 - (p₁ : ℝ))) ^ (1 - ε₁) < 1 :=
      Real.rpow_lt_one (div_pos h1mp_pos h1mp₁_pos).le
        ((div_lt_one h1mp₁_pos).mpr (by linarith)) (sub_pos.mpr hε₁_lt)
    have hw_pos : 0 < G.siteTheta p w := (sub_pos.mpr hrpow_lt_one).trans_le hlow
    exact (G.siteTheta_pos_iff_of_locallyFinite hconn p v w).mpr hw_pos

/-- **Almost-sure existence of an infinite open site cluster above
$\tilde{p}_c^{\mathrm{site}}(G)$** (Li 2025): on any infinite, connected, locally finite simple
graph $G$, for every $p > \tilde{p}_c^{\mathrm{site}}(G)$,
$\mathbb{P}_{G, p}^{\mathrm{site}}(\mathcal{I}_G^{\mathrm{site}}) = 1$. -/
theorem siteMeasure_real_siteGlobalInfEvent_eq_one_of_siteCutsetCritProb_lt
    {V : Type*} (G : SimpleGraph V) [Infinite V] (hconn : G.Connected) [G.LocallyFinite]
    {p : unitInterval} (hpc : G.siteCutsetCritProb < (p : ℝ)) :
    (G.siteMeasure p).real G.siteGlobalInfEvent = 1 := by
  have : Countable V := G.countable_of_connected_locallyFinite hconn
  obtain ⟨v⟩ := hconn.nonempty
  have hpos : 0 < (G.siteMeasure p).real G.siteGlobalInfEvent :=
    lt_of_lt_of_le (G.siteTheta_pos_of_siteCutsetCritProb_lt hconn hpc v)
      (measureReal_mono (show G.siteInfClusterEvent v ⊆ G.siteGlobalInfEvent from
        fun _ hσ ↦ ⟨v, hσ⟩))
  exact (G.siteMeasure_real_siteGlobalInfEvent_eq_zero_or_one_of_locallyFinite p).resolve_left
    hpos.ne'

/-- **Equality of vertex and cutset critical probabilities for site percolation** (Li 2025): on any
infinite, connected, locally finite simple graph $G$ and for every $v \in V$,
$p_c^{\mathrm{site}}(G, v) = \tilde{p}_c^{\mathrm{site}}(G)$. -/
theorem siteCritProb_eq_siteCutsetCritProb
    {V : Type*} (G : SimpleGraph V) [Infinite V] (hconn : G.Connected) [G.LocallyFinite]
    (v : V) :
    G.siteCritProb v = G.siteCutsetCritProb := by
  refine le_antisymm (csSup_le ((G.nonempty_siteTheta_eq_zero v).image _) ?_)
    (G.siteCutsetCritProb_le_siteCritProb hconn v)
  rintro _ ⟨q, hq0, rfl⟩
  by_contra! hlt
  exact (G.siteTheta_pos_of_siteCutsetCritProb_lt hconn hlt v).ne' hq0

/-- **Equality of global and cutset critical probabilities for site percolation** (Li 2025): on any
infinite, connected, locally finite simple graph $G$,
$p_c^{\mathrm{site}}(G) = \tilde{p}_c^{\mathrm{site}}(G)$. -/
theorem siteGlobalCritProb_eq_siteCutsetCritProb
    {V : Type*} (G : SimpleGraph V) [Infinite V] (hconn : G.Connected) [G.LocallyFinite] :
    G.siteGlobalCritProb = G.siteCutsetCritProb := by
  obtain ⟨v⟩ := hconn.nonempty
  rw [← G.siteCritProb_eq_siteGlobalCritProb_of_locallyFinite hconn v]
  exact G.siteCritProb_eq_siteCutsetCritProb hconn v

end CutsetCharacterization

/-! ### Concrete sharpness witnesses -/

section ConcreteWitnesses

open Combinatorics.Grid

private lemma exists_mem_support_of_walk_intLatticeGraph_one :
    ∀ {a b : Fin 1 → ℤ} (w : (intLatticeGraph 1).Walk a b) (k : ℤ),
      (a 0 ≤ k ∧ k ≤ b 0) ∨ (b 0 ≤ k ∧ k ≤ a 0) →
      ∃ z ∈ w.support, z 0 = k
  | a, _, .nil, k, hk => ⟨a, Walk.start_mem_support _, by omega⟩
  | a, b, .cons (v := c) hac q, k, hk => by
    have hadj : |a 0 - c 0| = 1 := by simpa [intLatticeGraph_adj] using hac
    by_cases hak : a 0 = k
    · exact ⟨a, Walk.start_mem_support _, hak⟩
    · have hk' : (c 0 ≤ k ∧ k ≤ b 0) ∨ (b 0 ≤ k ∧ k ≤ c 0) := by
        rcases abs_eq (by decide : (0 : ℤ) ≤ 1) |>.mp hadj with h | h <;>
          rcases hk with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
      obtain ⟨z, hz, hzk⟩ := exists_mem_support_of_walk_intLatticeGraph_one q k hk'
      exact ⟨z, List.mem_cons_of_mem _ hz, hzk⟩

private lemma siteMeasure_real_all_open_fin {V : Type*} (G : SimpleGraph V) (p : unitInterval)
    {m : ℕ} (f : Fin m → V) (hf : Function.Injective f) :
    (G.siteMeasure p).real {σ : V → Bool | ∀ k : Fin m, σ (f k) = true} = (p : ℝ) ^ m := by
  let pull : (V → Bool) → (Fin m → Bool) := fun σ k ↦ σ (f k)
  have hpull_meas : Measurable pull := Measurable.of_eval fun k ↦ measurable_pi_apply (f k)
  have hmap : (G.siteMeasure p).map pull = bernoulliHomMeasure (Fin m) p := by
    change (bernoulliHomMeasure V p).map pull = bernoulliHomMeasure (Fin m) p
    exact map_precomp_bernoulliHomMeasure hf p
  have hpre : pull ⁻¹' {fun _ : Fin m ↦ true} =
      {σ : V → Bool | ∀ k : Fin m, σ (f k) = true} := by
    ext σ; simp [pull, funext_iff]
  rw [← hpre, ← map_measureReal_apply hpull_meas (measurableSet_singleton _), hmap,
    bernoulliHomMeasure_def, bernoulliProdMeasure_real_singleton]
  simp

private lemma siteTheta_intLatticeGraph_one_eq_zero_of_lt_one {p : unitInterval}
    (hp : (p : ℝ) < 1) : (intLatticeGraph 1).siteTheta p 0 = 0 := by
  let pt : ℤ → Fin 1 → ℤ := fun k _ ↦ k
  have hpt_inj : Function.Injective pt := fun _ _ h ↦ congr_fun h 0
  have hbound : ∀ N : ℕ, (intLatticeGraph 1).siteTheta p 0 ≤
      (p : ℝ) ^ (N + 1) + (p : ℝ) ^ (N + 1) := by
    intro N
    let Epos : Set ((Fin 1 → ℤ) → Bool) := {σ | ∀ k : Fin (N + 1), σ (pt k) = true}
    let Eneg : Set ((Fin 1 → ℤ) → Bool) := {σ | ∀ k : Fin (N + 1), σ (pt (-k)) = true}
    have hsub : (intLatticeGraph 1).siteInfClusterEvent 0 ⊆ Epos ∪ Eneg := by
      intro σ hinf
      let box : Finset (Fin 1 → ℤ) := (Finset.Icc (-(N : ℤ)) (N : ℤ)).image pt
      have hnot_sub : ¬ (intLatticeGraph 1).siteCluster σ 0 ⊆ (box : Set (Fin 1 → ℤ)) :=
        fun hsub ↦ hinf (box.finite_toSet.subset hsub)
      obtain ⟨x, hx_cl, hx_not⟩ := Set.not_subset.mp hnot_sub
      obtain ⟨w, hw⟩ := ((intLatticeGraph 1).mem_siteCluster_iff_exists_walk σ 0 x).mp hx_cl
      have hx_out : (N : ℤ) < x 0 ∨ x 0 < -(N : ℤ) := by
        by_contra hle
        exact hx_not (Finset.mem_coe.mpr (Finset.mem_image.mpr
          ⟨x 0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by ext i; fin_cases i; rfl⟩))
      rcases hx_out with hpos | hneg
      · refine Or.inl fun k ↦ ?_
        obtain ⟨z, hz, hzk⟩ := exists_mem_support_of_walk_intLatticeGraph_one w k
          (Or.inl ⟨by simp, by omega⟩)
        have hz_eq : z = pt k := by ext i; fin_cases i; exact hzk
        exact hz_eq ▸ hw z hz
      · refine Or.inr fun k ↦ ?_
        obtain ⟨z, hz, hzk⟩ := exists_mem_support_of_walk_intLatticeGraph_one w (-k)
          (Or.inr ⟨by omega, by simp⟩)
        have hz_eq : z = pt (-k) := by ext i; fin_cases i; exact hzk
        exact hz_eq ▸ hw z hz
    have hpos_eq : ((intLatticeGraph 1).siteMeasure p).real Epos = (p : ℝ) ^ (N + 1) :=
      siteMeasure_real_all_open_fin (intLatticeGraph 1) p (fun k : Fin (N + 1) ↦ pt k)
        fun a b h ↦ Fin.ext (by exact_mod_cast hpt_inj h)
    have hneg_eq : ((intLatticeGraph 1).siteMeasure p).real Eneg = (p : ℝ) ^ (N + 1) :=
      siteMeasure_real_all_open_fin (intLatticeGraph 1) p (fun k : Fin (N + 1) ↦ pt (-k))
        fun a b h ↦ Fin.ext (by exact_mod_cast neg_inj.mp (hpt_inj h))
    exact (measureReal_mono hsub).trans ((measureReal_union_le Epos Eneg).trans
      (by rw [hpos_eq, hneg_eq]))
  have htend : Filter.Tendsto (fun N : ℕ ↦ (p : ℝ) ^ (N + 1) + (p : ℝ) ^ (N + 1))
      Filter.atTop (nhds (0 + 0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one p.2.1 hp).comp (Filter.tendsto_add_atTop_nat 1)
      |>.add ((tendsto_pow_atTop_nhds_zero_of_lt_one p.2.1 hp).comp
        (Filter.tendsto_add_atTop_nat 1))
  rw [add_zero] at htend
  exact le_antisymm (ge_of_tendsto htend (Filter.Eventually.of_forall hbound)) measureReal_nonneg

/-- **Exact critical threshold of 1D site percolation**:
$p_c^{\mathrm{site}}(\mathbb{Z}^1, 0) = \tilde{p}_c^{\mathrm{site}}(\mathbb{Z}^1) = 1$. -/
theorem siteCritProb_intLatticeGraph_one :
    (intLatticeGraph 1).siteCritProb 0 = 1 ∧ (intLatticeGraph 1).siteCutsetCritProb = 1 := by
  have _ : Infinite (Fin 1 → ℤ) :=
    Infinite.of_injective (fun (n : ℤ) (_ : Fin 1) ↦ n) fun _ _ h ↦ congr_fun h 0
  have hcrit : (intLatticeGraph 1).siteCritProb 0 = 1 := by
    refine le_antisymm ((intLatticeGraph 1).siteCritProb_mem_Icc 0).2 ?_
    by_contra! hlt
    have h0 : 0 ≤ (intLatticeGraph 1).siteCritProb 0 :=
      ((intLatticeGraph 1).siteCritProb_mem_Icc 0).1
    set m : ℝ := ((intLatticeGraph 1).siteCritProb 0 + 1) / 2 with hm
    let pm : unitInterval := ⟨m, ⟨by linarith [hm], by linarith [hm]⟩⟩
    have hm_lt : (pm : ℝ) < 1 := by change m < 1; linarith [hm]
    have hle : m ≤ (intLatticeGraph 1).siteCritProb 0 :=
      le_csSup ((intLatticeGraph 1).bddAbove_image_siteTheta_eq_zero 0)
        ⟨pm, siteTheta_intLatticeGraph_one_eq_zero_of_lt_one hm_lt, rfl⟩
    linarith [hm]
  have hcut : (intLatticeGraph 1).siteCutsetCritProb = 1 := by
    rw [← (intLatticeGraph 1).siteCritProb_eq_siteCutsetCritProb (connected_intLatticeGraph 1) 0]
    exact hcrit
  exact ⟨hcrit, hcut⟩

private def binaryTreeGraph : SimpleGraph (List Bool) where
  Adj x y := y = false :: x ∨ y = true :: x ∨ x = false :: y ∨ x = true :: y
  symm.symm _ _ h := by rcases h with rfl | rfl | rfl | rfl <;> simp
  loopless.irrefl x h := by
    rcases h with h | h | h | h <;> have hlen := congrArg List.length h <;> simp at hlen

private instance : DecidableRel binaryTreeGraph.Adj :=
  fun x y ↦ inferInstanceAs
    (Decidable (y = false :: x ∨ y = true :: x ∨ x = false :: y ∨ x = true :: y))

private def binaryTreeNeighbors (x : List Bool) : Finset (List Bool) :=
  {false :: x, true :: x} ∪ match x with | [] => ∅ | _ :: xs => {xs}

private lemma mem_binaryTreeNeighbors (x y : List Bool) :
    y ∈ binaryTreeNeighbors x ↔ binaryTreeGraph.Adj x y := by
  cases x with
  | nil => simp [binaryTreeNeighbors, binaryTreeGraph]
  | cons b xs =>
    cases b <;> simp [binaryTreeNeighbors, binaryTreeGraph] <;> tauto

private instance (x : List Bool) : Fintype (binaryTreeGraph.neighborSet x) :=
  Fintype.ofFinset (binaryTreeNeighbors x) fun y ↦ mem_binaryTreeNeighbors x y

private lemma card_binaryTreeNeighbors_le (x : List Bool) :
    (binaryTreeGraph.neighborFinset x).card ≤ 3 := by
  have heq : binaryTreeGraph.neighborFinset x = binaryTreeNeighbors x := by
    ext y; simp [mem_binaryTreeNeighbors]
  rw [heq]
  cases x with
  | nil =>
    simp only [binaryTreeNeighbors, Finset.union_empty]
    exact (Finset.card_insert_le _ _).trans (by simp)
  | cons b xs =>
    refine (Finset.card_union_le _ _).trans ?_
    have h1 : ({false :: b :: xs, true :: b :: xs} : Finset (List Bool)).card ≤ 2 :=
      (Finset.card_insert_le _ _).trans (by simp)
    simp only [Finset.card_singleton]
    omega

private lemma connected_binaryTreeGraph : binaryTreeGraph.Connected := by
  have hroot : ∀ x : List Bool, binaryTreeGraph.Reachable x [] := by
    intro x
    induction x with
    | nil => exact Reachable.refl []
    | cons b xs ih =>
      have hadj : binaryTreeGraph.Adj (b :: xs) xs := by cases b <;> simp [binaryTreeGraph]
      exact hadj.reachable.trans ih
  exact Connected.mk fun x y ↦ (hroot x).trans (hroot y).symm

private lemma one_third_le_binaryTreeGraph_siteCutsetCritProb :
    (1 : ℝ) / 3 ≤ binaryTreeGraph.siteCutsetCritProb := by
  by_contra! hlt
  have h0 : 0 ≤ binaryTreeGraph.siteCutsetCritProb := binaryTreeGraph.siteCutsetCritProb_mem_Icc.1
  set q : ℝ := (binaryTreeGraph.siteCutsetCritProb + 1 / 3) / 2 with hq_def
  have hq_lt : q < 1 / 3 := by linarith [hq_def]
  let pq : unitInterval := ⟨q, ⟨by linarith [hq_def], by linarith [hq_def]⟩⟩
  let ε₀ : ℝ := 1 - 3 * q
  have hε₀ : 0 < ε₀ := by dsimp [ε₀]; linarith
  have hmem : pq ∈ {p : unitInterval | ∃ ε₀ > (0 : ℝ), ∀ v : List Bool, ∃ S : Set (List Bool),
      S.Finite ∧ v ∈ binaryTreeGraph.vertexInterior S ∧
      binaryTreeGraph.siteCutsetPhi p v S ≤ 1 - ε₀} := by
    refine ⟨ε₀, hε₀, fun v ↦ ⟨(binaryTreeGraph.siteBallFinset v 1 : Set (List Bool)),
      (binaryTreeGraph.siteBallFinset v 1).finite_toSet,
      binaryTreeGraph.siteBallFinset_subset_vertexInterior_succ v 0
        (binaryTreeGraph.self_mem_siteBallFinset v 0), ?_⟩⟩
    have hvInt : v ∈ binaryTreeGraph.vertexInterior
        (binaryTreeGraph.siteBallFinset v 1 : Set (List Bool)) :=
      binaryTreeGraph.siteBallFinset_subset_vertexInterior_succ v 0
        (binaryTreeGraph.self_mem_siteBallFinset v 0)
    rw [binaryTreeGraph.siteCutsetPhi_eq_sum_internalBoundary pq v
      (binaryTreeGraph.siteBallFinset v 1) hvInt]
    have hbd_sub : binaryTreeGraph.internalBoundary (binaryTreeGraph.siteBallFinset v 1) ⊆
        binaryTreeGraph.neighborFinset v := by
      intro y hy
      have hdist : binaryTreeGraph.dist v y = 1 :=
        binaryTreeGraph.dist_eq_of_mem_internalBoundary_siteBallFinset connected_binaryTreeGraph hy
      rw [mem_neighborFinset, ← dist_eq_one_iff_adj]
      exact hdist
    have hterm : ∀ y ∈ binaryTreeGraph.internalBoundary (binaryTreeGraph.siteBallFinset v 1),
        (binaryTreeGraph.siteMeasure pq).real (binaryTreeGraph.siteCutsetReachEvent
          (binaryTreeGraph.siteBallFinset v 1 : Set (List Bool))
          v (binaryTreeGraph.neighborSet y)) = (pq : ℝ) := by
      intro y hy
      have hadj : binaryTreeGraph.Adj v y := (mem_neighborFinset _ _ _).mp (hbd_sub hy)
      have hev : binaryTreeGraph.siteCutsetReachEvent
          (binaryTreeGraph.siteBallFinset v 1 : Set (List Bool)) v
          (binaryTreeGraph.neighborSet y) = {σ : List Bool → Bool | σ v = true} := by
        ext σ
        simp only [mem_siteCutsetReachEvent, mem_neighborSet, Set.mem_ofPred_eq]
        exact ⟨fun ⟨_, _, hw⟩ ↦ hw.1, fun hσv ↦
          ⟨v, hadj.symm, siteOpenWalkIn_self.mpr ⟨hσv, hvInt⟩⟩⟩
      rw [hev, siteMeasure_def, bernoulliHomMeasure_def, bernoulliProdMeasure_real_eval_true]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    have hcard :
        ((binaryTreeGraph.internalBoundary (binaryTreeGraph.siteBallFinset v 1)).card : ℝ) ≤ 3 :=
      by exact_mod_cast (Finset.card_le_card hbd_sub).trans (card_binaryTreeNeighbors_le v)
    calc
      ((binaryTreeGraph.internalBoundary (binaryTreeGraph.siteBallFinset v 1)).card : ℝ) * (pq : ℝ)
        ≤ 3 * (pq : ℝ) := mul_le_mul_of_nonneg_right hcard pq.2.1
      _ = 1 - ε₀ := by dsimp [pq, ε₀]; ring
  have hle : q ≤ binaryTreeGraph.siteCutsetCritProb :=
    le_csSup (bddAbove_Icc.mono (Subtype.coe_image_subset _ _)) ⟨pq, hmem, rfl⟩
  linarith [hq_def]

private def treeArm (σ : List Bool → Bool) : ℕ → List Bool → Prop
  | 0, x => σ x = true
  | n + 1, x => σ x = true ∧ (treeArm σ n (false :: x) ∨ treeArm σ n (true :: x))

private lemma measurableSet_treeArm :
    ∀ (n : ℕ) (x : List Bool), MeasurableSet {σ : List Bool → Bool | treeArm σ n x}
  | 0, x => (measurableSet_singleton true).preimage (measurable_pi_apply x)
  | n + 1, x =>
    ((measurableSet_singleton true).preimage (measurable_pi_apply x)).inter
      ((measurableSet_treeArm n (false :: x)).union (measurableSet_treeArm n (true :: x)))

private lemma treeArm_succ_imp :
    ∀ (n : ℕ) (x : List Bool) (σ : List Bool → Bool), treeArm σ (n + 1) x → treeArm σ n x
  | 0, _, _, ⟨hx, _⟩ => hx
  | n + 1, x, σ, ⟨hx, Or.inl hL⟩ => ⟨hx, Or.inl (treeArm_succ_imp n (false :: x) σ hL)⟩
  | n + 1, x, σ, ⟨hx, Or.inr hR⟩ => ⟨hx, Or.inr (treeArm_succ_imp n (true :: x) σ hR)⟩

private lemma treeArm_dependsOn_suffix :
    ∀ (n : ℕ) (x : List Bool) (σ₁ σ₂ : List Bool → Bool),
      (∀ w : List Bool, (∃ u : List Bool, w = u ++ x) → σ₁ w = σ₂ w) →
      (treeArm σ₁ n x ↔ treeArm σ₂ n x)
  | 0, x, σ₁, σ₂, h => by simp [treeArm, h x ⟨[], rfl⟩]
  | n + 1, x, σ₁, σ₂, h => by
    simp only [treeArm]
    refine and_congr (by rw [h x ⟨[], rfl⟩]) (or_congr ?_ ?_)
    · exact treeArm_dependsOn_suffix n (false :: x) σ₁ σ₂
        fun w ⟨u, hw⟩ ↦ h w ⟨u ++ [false], by simpa [List.append_assoc] using hw⟩
    · exact treeArm_dependsOn_suffix n (true :: x) σ₁ σ₂
        fun w ⟨u, hw⟩ ↦ h w ⟨u ++ [true], by simpa [List.append_assoc] using hw⟩

private lemma treeArm_shift_iff :
    ∀ (n : ℕ) (x : List Bool) (σ : List Bool → Bool),
      treeArm σ n x ↔ treeArm (fun u ↦ σ (u ++ x)) n []
  | 0, x, σ => by simp [treeArm]
  | n + 1, x, σ => by
    simp only [treeArm]
    refine and_congr Iff.rfl (or_congr ?_ ?_)
    · rw [treeArm_shift_iff n (false :: x) σ, treeArm_shift_iff n [false] (fun u ↦ σ (u ++ x))]
      simp [List.append_assoc]
    · rw [treeArm_shift_iff n (true :: x) σ, treeArm_shift_iff n [true] (fun u ↦ σ (u ++ x))]
      simp [List.append_assoc]

private lemma prob_treeArm_shift_eq (p : unitInterval) (n : ℕ) (x : List Bool) :
    (binaryTreeGraph.siteMeasure p).real {σ | treeArm σ n x} =
      (binaryTreeGraph.siteMeasure p).real {σ | treeArm σ n []} := by
  let pull : (List Bool → Bool) → (List Bool → Bool) := fun σ u ↦ σ (u ++ x)
  have hinj : Function.Injective (fun u : List Bool ↦ u ++ x) :=
    fun _ _ h ↦ List.append_cancel_right h
  have hpull_meas : Measurable pull := Measurable.of_eval fun u ↦ measurable_pi_apply (u ++ x)
  have hmap : (binaryTreeGraph.siteMeasure p).map pull = binaryTreeGraph.siteMeasure p := by
    change (bernoulliHomMeasure (List Bool) p).map pull = bernoulliHomMeasure (List Bool) p
    exact map_precomp_bernoulliHomMeasure hinj p
  have hpre : pull ⁻¹' {σ | treeArm σ n []} = {σ | treeArm σ n x} := by
    ext σ; exact (treeArm_shift_iff n x σ).symm
  rw [← hpre, ← map_measureReal_apply hpull_meas (measurableSet_treeArm n []), hmap]

private lemma exists_walk_of_treeArm {σ : List Bool → Bool} :
    ∀ (n : ℕ) (x : List Bool), treeArm σ n x →
      ∃ y : List Bool, y.length = x.length + n ∧
        binaryTreeGraph.siteOpenWalkIn σ Set.univ x y
  | 0, x, hx => ⟨x, rfl, siteOpenWalkIn_self.mpr ⟨hx, Set.mem_univ x⟩⟩
  | n + 1, x, ⟨hx, Or.inl hL⟩ => by
    obtain ⟨y, hy_len, hy_walk⟩ := exists_walk_of_treeArm n (false :: x) hL
    exact ⟨y, by simp [hy_len]; omega,
      siteOpenWalkIn_cons (by simp [binaryTreeGraph]) hx (Set.mem_univ x) hy_walk⟩
  | n + 1, x, ⟨hx, Or.inr hR⟩ => by
    obtain ⟨y, hy_len, hy_walk⟩ := exists_walk_of_treeArm n (true :: x) hR
    exact ⟨y, by simp [hy_len]; omega,
      siteOpenWalkIn_cons (by simp [binaryTreeGraph]) hx (Set.mem_univ x) hy_walk⟩

private lemma two_thirds_le_binaryTreeGraph_siteTheta_three_quarters :
    (2 : ℝ) / 3 ≤ binaryTreeGraph.siteTheta ⟨3 / 4, by norm_num, by norm_num⟩ [] := by
  let p : unitInterval := ⟨3 / 4, by norm_num, by norm_num⟩
  let a : ℕ → ℝ := fun n ↦ (binaryTreeGraph.siteMeasure p).real {σ | treeArm σ n []}
  have hrec : ∀ n : ℕ, a (n + 1) = (p : ℝ) * (1 - (1 - a n) ^ 2) := by
    intro n
    let A₀ : Set (List Bool → Bool) := {σ | σ [] = true}
    let L : Set (List Bool → Bool) := {σ | treeArm σ n [false]}
    let R : Set (List Bool → Bool) := {σ | treeArm σ n [true]}
    have hsplit : {σ | treeArm σ (n + 1) []} = A₀ ∩ (L ∪ R) := rfl
    have hmA₀ : MeasurableSet A₀ := measurableSet_treeArm 0 []
    have hmL : MeasurableSet L := measurableSet_treeArm n [false]
    have hmR : MeasurableSet R := measurableSet_treeArm n [true]
    have hind₀₁ : IndepSet (L ∪ R) A₀ (binaryTreeGraph.siteMeasure p) := by
      refine binaryTreeGraph.indepSet_siteMeasure_of_compl_dep p {[]} (hmL.union hmR) hmA₀
        (fun σ₁ σ₂ h ↦ by
          refine or_congr (treeArm_dependsOn_suffix n [false] σ₁ σ₂ ?_)
            (treeArm_dependsOn_suffix n [true] σ₁ σ₂ ?_) <;>
          · rintro w ⟨u, rfl⟩
            exact h _ (by simp))
        (fun σ₁ σ₂ h ↦ by simp [A₀, h [] (Set.mem_singleton _)])
    let SF : Set (List Bool) := {w | ∃ u, w = u ++ [false]}
    have hindLR : IndepSet R L (binaryTreeGraph.siteMeasure p) := by
      refine binaryTreeGraph.indepSet_siteMeasure_of_compl_dep p SF hmR hmL
        (fun σ₁ σ₂ h ↦ treeArm_dependsOn_suffix n [true] σ₁ σ₂ fun w ⟨u₂, hw₂⟩ ↦
          h w fun ⟨u₁, hw₁⟩ ↦ by
            have hlast := congrArg List.getLast? (hw₁.symm.trans hw₂)
            simp at hlast)
        (fun σ₁ σ₂ h ↦ treeArm_dependsOn_suffix n [false] σ₁ σ₂ fun w hw ↦ h w hw)
    have hA₀_prob : (binaryTreeGraph.siteMeasure p).real A₀ = (p : ℝ) := by
      rw [siteMeasure_def, bernoulliHomMeasure_def, bernoulliProdMeasure_real_eval_true]
    have hL_prob : (binaryTreeGraph.siteMeasure p).real L = a n := prob_treeArm_shift_eq p n [false]
    have hR_prob : (binaryTreeGraph.siteMeasure p).real R = a n := prob_treeArm_shift_eq p n [true]
    have hLR_inter : (binaryTreeGraph.siteMeasure p).real (L ∩ R) = a n * a n := by
      rw [Set.inter_comm, measureReal_def, hindLR.measure_inter_eq_mul, ENNReal.toReal_mul]
      change (binaryTreeGraph.siteMeasure p).real R * (binaryTreeGraph.siteMeasure p).real L = _
      rw [hR_prob, hL_prob]
    have hLR_union : (binaryTreeGraph.siteMeasure p).real (L ∪ R) = 1 - (1 - a n) ^ 2 := by
      have hu : (binaryTreeGraph.siteMeasure p).real (L ∪ R) +
          (binaryTreeGraph.siteMeasure p).real (L ∩ R) =
          (binaryTreeGraph.siteMeasure p).real L + (binaryTreeGraph.siteMeasure p).real R :=
        measureReal_union_add_inter hmR
      rw [hL_prob, hR_prob, hLR_inter] at hu
      linarith
    change (binaryTreeGraph.siteMeasure p).real {σ | treeArm σ (n + 1) []} = _
    rw [hsplit, Set.inter_comm, measureReal_def, hind₀₁.measure_inter_eq_mul, ENNReal.toReal_mul]
    change (binaryTreeGraph.siteMeasure p).real (L ∪ R) *
      (binaryTreeGraph.siteMeasure p).real A₀ = _
    rw [hLR_union, hA₀_prob]
    ring
  have ha_bounds : ∀ n : ℕ, 2 / 3 ≤ a n ∧ a n ≤ 1 := by
    intro n
    induction n with
    | zero =>
      have ha0 : a 0 = 3 / 4 := by
        change (binaryTreeGraph.siteMeasure p).real {σ | σ [] = true} = 3 / 4
        rw [siteMeasure_def, bernoulliHomMeasure_def, bernoulliProdMeasure_real_eval_true]
      rw [ha0]; constructor <;> norm_num
    | succ n ih =>
      rw [hrec n]
      have hp_eq : (p : ℝ) = 3 / 4 := rfl
      rw [hp_eq]
      rcases ih with ⟨hlo, hhi⟩
      constructor <;> nlinarith
  have hanti : Antitone (fun n : ℕ ↦ {σ : List Bool → Bool | treeArm σ n []}) :=
    antitone_nat_of_succ_le fun n σ hσ ↦ treeArm_succ_imp n [] σ hσ
  have htend_enn : Filter.Tendsto
      (fun n : ℕ ↦ binaryTreeGraph.siteMeasure p {σ | treeArm σ n []}) Filter.atTop
      (nhds (binaryTreeGraph.siteMeasure p (⋂ n : ℕ, {σ | treeArm σ n []}))) :=
    tendsto_measure_iInter_atTop (fun n ↦ (measurableSet_treeArm n []).nullMeasurableSet)
      hanti ⟨0, measure_ne_top _ _⟩
  have htend : Filter.Tendsto a Filter.atTop
      (nhds ((binaryTreeGraph.siteMeasure p).real (⋂ n : ℕ, {σ | treeArm σ n []}))) :=
    (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp htend_enn
  have hinter_le : (2 : ℝ) / 3 ≤
      (binaryTreeGraph.siteMeasure p).real (⋂ n : ℕ, {σ | treeArm σ n []}) :=
    ge_of_tendsto htend (Filter.Eventually.of_forall fun n ↦ (ha_bounds n).1)
  have hsub_inf : (⋂ n : ℕ, {σ : List Bool → Bool | treeArm σ n []}) ⊆
      binaryTreeGraph.siteInfClusterEvent [] := by
    intro σ hAll hfin
    let M : ℕ := hfin.toFinset.sup List.length
    obtain ⟨y, hy_len, hy_walk⟩ :=
      exists_walk_of_treeArm (M + 1) [] (Set.mem_iInter.mp hAll (M + 1))
    have hy_cl : y ∈ binaryTreeGraph.siteCluster σ [] :=
      (binaryTreeGraph.siteOpenWalkIn_univ_iff σ [] y).mp hy_walk
    have hle : y.length ≤ M :=
      Finset.le_sup (f := List.length) ((Set.Finite.mem_toFinset hfin).mpr hy_cl)
    simp only [List.length_nil, zero_add] at hy_len
    omega
  exact hinter_le.trans (measureReal_mono hsub_inf)

/-- **Combined positive and negative site sharpness witnesses**:
1. On the infinite binary tree (`List Bool`), $\frac{1}{3} \le \tilde{p}_c^{\mathrm{site}} =
   p_c^{\mathrm{site}} \le \frac{3}{4} < 1$, with $\theta(1/4, \varepsilon) = 0$ in the
   subcritical regime and $\theta(4/5, \varepsilon) \ge \frac{2}{3} > 0$,
   $\mathbb{P}_{4/5}^{\mathrm{site}}(\mathcal{I}^{\mathrm{site}}) = 1$ in the supercritical
   regime.
2. On $\mathbb{Z}^1$, $p_c^{\mathrm{site}}(\mathbb{Z}^1, 0) =
   \tilde{p}_c^{\mathrm{site}}(\mathbb{Z}^1) = 1$, with $\theta_{\mathbb{Z}^1}^{\mathrm{site}}(q, 0)
   = 0$ for every $q < 1$. -/
theorem exists_nontrivial_siteSharpness_witness :
    (∃ (V : Type) (G : SimpleGraph V) (_ : Infinite V) (_ : G.LocallyFinite) (v₀ : V),
      G.Connected ∧
      (1 : ℝ) / 3 ≤ G.siteCutsetCritProb ∧
      G.siteCutsetCritProb ≤ 3 / 4 ∧
      G.siteCritProb v₀ = G.siteCutsetCritProb ∧
      G.siteGlobalCritProb = G.siteCutsetCritProb ∧
      G.siteTheta ⟨1 / 4, by norm_num, by norm_num⟩ v₀ = 0 ∧
      (2 : ℝ) / 3 ≤ G.siteTheta ⟨4 / 5, by norm_num, by norm_num⟩ v₀ ∧
      (G.siteMeasure ⟨4 / 5, by norm_num, by norm_num⟩).real G.siteGlobalInfEvent = 1) ∧
    ((intLatticeGraph 1).siteCritProb 0 = 1 ∧
      (intLatticeGraph 1).siteCutsetCritProb = 1 ∧
      ∀ q : unitInterval, (q : ℝ) < 1 → (intLatticeGraph 1).siteTheta q 0 = 0) := by
  have hinf : Infinite (List Bool) :=
    Infinite.of_injective (fun n : ℕ ↦ List.replicate n true)
      (fun _ _ h ↦ by simpa using congrArg List.length h)
  have hconn : binaryTreeGraph.Connected := connected_binaryTreeGraph
  let p₃₄ : unitInterval := ⟨3 / 4, by norm_num, by norm_num⟩
  let p₄₅ : unitInterval := ⟨4 / 5, by norm_num, by norm_num⟩
  let p₁₄ : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩
  have hcut_lb : (1 : ℝ) / 3 ≤ binaryTreeGraph.siteCutsetCritProb :=
    one_third_le_binaryTreeGraph_siteCutsetCritProb
  have hθ_p₃₄ : (2 : ℝ) / 3 ≤ binaryTreeGraph.siteTheta p₃₄ [] :=
    two_thirds_le_binaryTreeGraph_siteTheta_three_quarters
  have hcrit_eq : binaryTreeGraph.siteCritProb [] = binaryTreeGraph.siteCutsetCritProb :=
    binaryTreeGraph.siteCritProb_eq_siteCutsetCritProb hconn []
  have hglob_eq : binaryTreeGraph.siteGlobalCritProb = binaryTreeGraph.siteCutsetCritProb :=
    binaryTreeGraph.siteGlobalCritProb_eq_siteCutsetCritProb hconn
  have hcut_ub : binaryTreeGraph.siteCutsetCritProb ≤ 3 / 4 := by
    rw [← hcrit_eq]
    by_contra! hlt
    obtain ⟨_, ⟨q, hq0, rfl⟩, hlt_q⟩ :=
      exists_lt_of_lt_csSup ((binaryTreeGraph.nonempty_siteTheta_eq_zero []).image _) hlt
    dsimp only [Set.mem_ofPred_eq] at hq0
    have hle : binaryTreeGraph.siteTheta p₃₄ [] ≤ binaryTreeGraph.siteTheta q [] :=
      binaryTreeGraph.siteTheta_mono (Subtype.mk_le_mk.mpr hlt_q.le) []
    linarith
  have hsub : binaryTreeGraph.siteTheta p₁₄ [] = 0 :=
    binaryTreeGraph.siteTheta_eq_zero_of_lt_siteCutsetCritProb hconn
      (by change (1 : ℝ) / 4 < _; linarith) []
  have hθ_p₄₅ : (2 : ℝ) / 3 ≤ binaryTreeGraph.siteTheta p₄₅ [] :=
    hθ_p₃₄.trans (binaryTreeGraph.siteTheta_mono (by norm_num [p₃₄, p₄₅]) [])
  have hglob_one : (binaryTreeGraph.siteMeasure p₄₅).real binaryTreeGraph.siteGlobalInfEvent = 1 :=
    binaryTreeGraph.siteMeasure_real_siteGlobalInfEvent_eq_one_of_siteCutsetCritProb_lt hconn
      (by change _ < (4 : ℝ) / 5; linarith)
  exact ⟨⟨List Bool, binaryTreeGraph, hinf, inferInstance, [], hconn, hcut_lb, hcut_ub, hcrit_eq,
      hglob_eq, hsub, hθ_p₄₅, hglob_one⟩,
    siteCritProb_intLatticeGraph_one.1, siteCritProb_intLatticeGraph_one.2,
    fun _ hq ↦ siteTheta_intLatticeGraph_one_eq_zero_of_lt_one hq⟩

end ConcreteWitnesses

end SimpleGraph
