module

public import PaperLib.Dynamics.Torus.HausdorffDimension
public import PaperLib.Probability.PointProcess.PoissonConfigMeasure
public import PaperLib.Probability.StochasticGeometry.BooleanPercolation.Subcritical
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Set.Card

/-!
# $k$-Cluster Subgraphs and Torus Geometric Connectivity Threshold Conjecture

For an undirected simple graph $G = (V, E)$ and an integer threshold $k \in \mathbb{N}$, the
$k$-cluster subgraph of $G$ is the induced subgraph on all vertices whose connected component in $G$
has cardinality at least $k$. This subgraph is connected if and only if $G$ has exactly one
connected component of cardinality at least $k$.

In stochastic geometry, for the homogeneous Poisson random geometric graph on the $d$-dimensional
flat torus $\mathbb{T}^d$ with intensity $n$ and connection radius $r_n$, the expected number of
isolated connected components of size $k$ vanishes at expected degree
$\Lambda_n = n \omega_d r_n^d = \log n - (d - 1)(k - 1) \log \log n + w(n)$ whenever
$w(n) \to \infty$ with $w(n) = o(\log \log n)$. The open $k$-cluster connectivity threshold
conjecture asserts that the $k$-cluster subgraph is asymptotically almost surely connected in this
regime (for $d \ge 2$).

## Main declarations

- `SimpleGraph.kClusterSubgraph`, `SimpleGraph.kClusterSubgraph_def`,
  `SimpleGraph.kClusterSubgraph_adj`, `SimpleGraph.kClusterSubgraph_reachable_iff`,
  `SimpleGraph.kClusterSubgraph_connected_iff_ncard_eq_one`,
  `SimpleGraph.kClusterSubgraph_zero_connected_iff`,
  `SimpleGraph.kClusterSubgraph_one_connected_iff`,
  `SimpleGraph.kClusterSubgraph_top_connected`,
  `SimpleGraph.not_kClusterSubgraph_bot_connected`: the $k$-cluster induced subgraph and its
  connectivity characterizations.
- `ProbabilityTheory.TorusGeometricKClusterConjecture`,
  `ProbabilityTheory.torusGeometricKClusterConjecture_def`,
  `ProbabilityTheory.torusGeometricKClusterConjecture_iff`,
  `ProbabilityTheory.TorusGeometricKClusterConjecture.tendsto_connected_one`: canonical statement of
  the $k$-cluster connectivity threshold conjecture for Poisson random geometric graphs on the flat
  torus $\mathbb{T}^d$.
-/

public section

namespace SimpleGraph

section KClusterSubgraph

variable {V : Type*}

/-- The $k$-cluster subgraph of a simple graph `G`: the induced subgraph on all vertices whose
connected component in `G` has cardinality at least `k`. -/
def kClusterSubgraph (G : SimpleGraph V) (k : ℕ) :
    SimpleGraph {v : V // k ≤ (G.connectedComponentMk v).supp.ncard} :=
  G.induce {v : V | k ≤ (G.connectedComponentMk v).supp.ncard}

/-- Defining equation for `SimpleGraph.kClusterSubgraph`. -/
theorem kClusterSubgraph_def (G : SimpleGraph V) (k : ℕ) :
    G.kClusterSubgraph k = G.induce {v : V | k ≤ (G.connectedComponentMk v).supp.ncard} := by
  rfl

/-- Adjacency in `G.kClusterSubgraph k` coincides with adjacency in `G`. -/
@[simp]
theorem kClusterSubgraph_adj (G : SimpleGraph V) (k : ℕ)
    (u v : {v : V // k ≤ (G.connectedComponentMk v).supp.ncard}) :
    (G.kClusterSubgraph k).Adj u v ↔ G.Adj u.1 v.1 := by
  rfl

private lemma walk_lift_kClusterSubgraph {G : SimpleGraph V} {k : ℕ} {a b : V}
    (w : G.Walk a b) (ha : k ≤ (G.connectedComponentMk a).supp.ncard)
    (hb : k ≤ (G.connectedComponentMk b).supp.ncard) :
    (G.kClusterSubgraph k).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
  induction w with
  | nil => exact Reachable.refl _
  | @cons u v c huv _ ih =>
    have hv : k ≤ (G.connectedComponentMk v).supp.ncard := by
      have hcomp : G.connectedComponentMk v = G.connectedComponentMk u :=
        ConnectedComponent.eq.mpr huv.symm.reachable
      rw [hcomp]
      exact ha
    exact ((kClusterSubgraph_adj G k ⟨u, ha⟩ ⟨v, hv⟩).mpr huv).reachable.trans (ih hv hb)

/-- Reachability in `G.kClusterSubgraph k` coincides with reachability in `G`. -/
theorem kClusterSubgraph_reachable_iff (G : SimpleGraph V) (k : ℕ)
    (u v : {v : V // k ≤ (G.connectedComponentMk v).supp.ncard}) :
    (G.kClusterSubgraph k).Reachable u v ↔ G.Reachable u.1 v.1 := by
  constructor
  · rintro ⟨w⟩
    induction w with
    | nil => exact Reachable.refl _
    | cons h _ ih => exact ((kClusterSubgraph_adj G k _ _).mp h).reachable.trans ih
  · rintro ⟨w⟩
    exact walk_lift_kClusterSubgraph w u.2 v.2

/-- A simple graph's $k$-cluster subgraph is connected if and only if the graph has exactly one
connected component of cardinality at least `k`. -/
theorem kClusterSubgraph_connected_iff_ncard_eq_one (G : SimpleGraph V) (k : ℕ) :
    (G.kClusterSubgraph k).Connected ↔
      {C : G.ConnectedComponent | k ≤ C.supp.ncard}.ncard = 1 := by
  rw [Set.ncard_eq_one]
  constructor
  · intro hconn
    obtain ⟨v₀⟩ := hconn.nonempty
    refine ⟨G.connectedComponentMk v₀.1, Set.ext fun C ↦ ?_⟩
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · intro hCk
      induction C using ConnectedComponent.ind with
      | h u =>
        exact ConnectedComponent.eq.mpr
          ((kClusterSubgraph_reachable_iff G k ⟨u, hCk⟩ v₀).mp (hconn.preconnected ⟨u, hCk⟩ v₀))
    · rintro rfl
      exact v₀.2
  · rintro ⟨C₀, hC₀⟩
    have hC₀_mem : k ≤ C₀.supp.ncard := by
      have hm : C₀ ∈ {C : G.ConnectedComponent | k ≤ C.supp.ncard} := by
        rw [hC₀]
        exact Set.mem_singleton C₀
      exact hm
    induction C₀ using ConnectedComponent.ind with
    | h v₀ =>
      have : Nonempty {v : V // k ≤ (G.connectedComponentMk v).supp.ncard} := ⟨⟨v₀, hC₀_mem⟩⟩
      refine ⟨fun u v ↦ (kClusterSubgraph_reachable_iff G k u v).mpr ?_⟩
      have huC : G.connectedComponentMk u.1 = G.connectedComponentMk v₀ := by
        have hmem : G.connectedComponentMk u.1 ∈ {C : G.ConnectedComponent | k ≤ C.supp.ncard} :=
          u.2
        rw [hC₀] at hmem
        exact Set.mem_singleton_iff.mp hmem
      have hvC : G.connectedComponentMk v.1 = G.connectedComponentMk v₀ := by
        have hmem : G.connectedComponentMk v.1 ∈ {C : G.ConnectedComponent | k ≤ C.supp.ncard} :=
          v.2
        rw [hC₀] at hmem
        exact Set.mem_singleton_iff.mp hmem
      exact ConnectedComponent.eq.mp (huC.trans hvC.symm)

/-- For `k = 0`, connectivity of `G.kClusterSubgraph 0` is equivalent to connectivity of `G`. -/
theorem kClusterSubgraph_zero_connected_iff (G : SimpleGraph V) :
    (G.kClusterSubgraph 0).Connected ↔ G.Connected := by
  constructor
  · intro hconn
    obtain ⟨v₀⟩ := hconn.nonempty
    have : Nonempty V := ⟨v₀.1⟩
    exact ⟨fun u v ↦ (kClusterSubgraph_reachable_iff G 0 ⟨u, Nat.zero_le _⟩
      ⟨v, Nat.zero_le _⟩).mp (hconn.preconnected ⟨u, Nat.zero_le _⟩ ⟨v, Nat.zero_le _⟩)⟩
  · intro hconn
    obtain ⟨v₀⟩ := hconn.nonempty
    have : Nonempty {v : V // 0 ≤ (G.connectedComponentMk v).supp.ncard} :=
      ⟨⟨v₀, Nat.zero_le _⟩⟩
    exact ⟨fun u v ↦ (kClusterSubgraph_reachable_iff G 0 u v).mpr (hconn.preconnected u.1 v.1)⟩

/-- On a finite vertex type, connectivity of `G.kClusterSubgraph 1` coincides with connectivity
of `G`. -/
theorem kClusterSubgraph_one_connected_iff [Finite V] (G : SimpleGraph V) :
    (G.kClusterSubgraph 1).Connected ↔ G.Connected := by
  have hge1 (v : V) : 1 ≤ (G.connectedComponentMk v).supp.ncard := by
    have hne : (G.connectedComponentMk v).supp.Nonempty :=
      ⟨v, by rw [ConnectedComponent.mem_supp_iff]⟩
    exact Nat.succ_le_of_lt ((Set.ncard_pos (Set.toFinite _)).mpr hne)
  constructor
  · intro hconn
    obtain ⟨v₀⟩ := hconn.nonempty
    have : Nonempty V := ⟨v₀.1⟩
    exact ⟨fun u v ↦ (kClusterSubgraph_reachable_iff G 1 ⟨u, hge1 u⟩ ⟨v, hge1 v⟩).mp
      (hconn.preconnected ⟨u, hge1 u⟩ ⟨v, hge1 v⟩)⟩
  · intro hconn
    obtain ⟨v₀⟩ := hconn.nonempty
    have : Nonempty {v : V // 1 ≤ (G.connectedComponentMk v).supp.ncard} := ⟨⟨v₀, hge1 v₀⟩⟩
    exact ⟨fun u v ↦ (kClusterSubgraph_reachable_iff G 1 u v).mpr (hconn.preconnected u.1 v.1)⟩

/-- The $k$-cluster subgraph of the complete graph on `Fin n` is connected whenever `1 ≤ n` and
`k ≤ n`. -/
theorem kClusterSubgraph_top_connected {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n) :
    ((⊤ : SimpleGraph (Fin n)).kClusterSubgraph k).Connected := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hv₀ : k ≤ ((⊤ : SimpleGraph (Fin n)).connectedComponentMk ⟨0, hn⟩).supp.ncard := by
    have hsupp : ((⊤ : SimpleGraph (Fin n)).connectedComponentMk ⟨0, hn⟩).supp = Set.univ := by
      ext v
      simp only [ConnectedComponent.mem_supp_iff, Set.mem_univ, iff_true]
      exact ConnectedComponent.eq.mpr ((connected_top (V := Fin n)).preconnected v ⟨0, hn⟩)
    rw [hsupp, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
    exact hk
  have : Nonempty {v : Fin n //
      k ≤ ((⊤ : SimpleGraph (Fin n)).connectedComponentMk v).supp.ncard} :=
    ⟨⟨⟨0, hn⟩, hv₀⟩⟩
  exact ⟨fun u v ↦ (kClusterSubgraph_reachable_iff ⊤ k u v).mpr
    ((connected_top (V := Fin n)).preconnected u.1 v.1)⟩

/-- For `2 ≤ k`, the $k$-cluster subgraph of the empty graph `⊥` has no vertices and is therefore
disconnected. -/
theorem not_kClusterSubgraph_bot_connected {k : ℕ} (hk : 2 ≤ k) :
    ¬ ((⊥ : SimpleGraph V).kClusterSubgraph k).Connected := by
  intro hconn
  obtain ⟨⟨v, hv⟩⟩ := hconn.nonempty
  have hsupp : ((⊥ : SimpleGraph V).connectedComponentMk v).supp = {v} := by
    ext u
    simp only [ConnectedComponent.mem_supp_iff, Set.mem_singleton_iff, ConnectedComponent.eq]
    constructor
    · rintro ⟨w⟩
      cases w with
      | nil => rfl
      | cons h _ => exact False.elim h
    · intro huv
      rw [huv]
  rw [hsupp, Set.ncard_singleton] at hv
  omega

end KClusterSubgraph

end SimpleGraph

namespace ProbabilityTheory

open Filter MeasureTheory
open scoped NNReal Topology

section TorusKClusterConjecture

/-- **Torus Geometric $k$-Cluster Connectivity Threshold Conjecture**: for the homogeneous Poisson
random geometric graph of intensity `n` and connection radius `r n` on the `d`-dimensional flat
torus $\mathbb{T}^d$, if the expected degree satisfies
$\Lambda_n = n \omega_d r_n^d = \log n - (d - 1)(k - 1) \log \log n + w(n)$ with $w(n) \to \infty$
and $w(n) = o(\log \log n)$, then the probability that the $k$-cluster subgraph is connected
converges to `1` as $n \to \infty$.

For $d \ge 2$ and $k = 1$ this reduces to Penrose's classical connectivity threshold for random
geometric graphs (1997); for $d \ge 2$ and $k \ge 2$ it is an open conjecture; for $d = 1$ and
every $k \ge 1$ the statement is false. -/
def TorusGeometricKClusterConjecture (d k : ℕ) : Prop :=
  ∀ ⦃w : ℕ → ℝ⦄, Tendsto w atTop atTop →
    Tendsto (fun n : ℕ ↦ w n / Real.log (Real.log (n : ℝ))) atTop (𝓝 0) →
    ∀ ⦃r : ℕ → ℝ≥0⦄,
      (∀ᶠ n : ℕ in atTop,
        (n : ℝ) * unitBallVolume d * (r n : ℝ) ^ d =
          Real.log (n : ℝ) - ((d : ℝ) - 1) * ((k : ℝ) - 1) *
            Real.log (Real.log (n : ℝ)) + w n) →
      Tendsto (fun n : ℕ ↦
        (poissonConfigMeasure (n : ℝ≥0) (Dynamics.flatTorusHaarMeasure d)).real
          {ω | ((gilbertConfigGraph (r n : ℝ) ω).kClusterSubgraph k).Connected})
        atTop (𝓝 1)

/-- Defining equation for `ProbabilityTheory.TorusGeometricKClusterConjecture`. -/
theorem torusGeometricKClusterConjecture_def (d k : ℕ) :
    TorusGeometricKClusterConjecture d k =
      (∀ ⦃w : ℕ → ℝ⦄, Tendsto w atTop atTop →
        Tendsto (fun n : ℕ ↦ w n / Real.log (Real.log (n : ℝ))) atTop (𝓝 0) →
        ∀ ⦃r : ℕ → ℝ≥0⦄,
          (∀ᶠ n : ℕ in atTop,
            (n : ℝ) * unitBallVolume d * (r n : ℝ) ^ d =
              Real.log (n : ℝ) - ((d : ℝ) - 1) * ((k : ℝ) - 1) *
                Real.log (Real.log (n : ℝ)) + w n) →
          Tendsto (fun n : ℕ ↦
            (poissonConfigMeasure (n : ℝ≥0) (Dynamics.flatTorusHaarMeasure d)).real
              {ω | ((gilbertConfigGraph (r n : ℝ) ω).kClusterSubgraph k).Connected})
            atTop (𝓝 1)) := by
  rfl

/-- Characterization of `ProbabilityTheory.TorusGeometricKClusterConjecture`. -/
@[simp]
theorem torusGeometricKClusterConjecture_iff (d k : ℕ) :
    TorusGeometricKClusterConjecture d k ↔
      ∀ ⦃w : ℕ → ℝ⦄, Tendsto w atTop atTop →
        Tendsto (fun n : ℕ ↦ w n / Real.log (Real.log (n : ℝ))) atTop (𝓝 0) →
        ∀ ⦃r : ℕ → ℝ≥0⦄,
          (∀ᶠ n : ℕ in atTop,
            (n : ℝ) * unitBallVolume d * (r n : ℝ) ^ d =
              Real.log (n : ℝ) - ((d : ℝ) - 1) * ((k : ℝ) - 1) *
                Real.log (Real.log (n : ℝ)) + w n) →
          Tendsto (fun n : ℕ ↦
            (poissonConfigMeasure (n : ℝ≥0) (Dynamics.flatTorusHaarMeasure d)).real
              {ω | ((gilbertConfigGraph (r n : ℝ) ω).kClusterSubgraph k).Connected})
            atTop (𝓝 1) := by
  rfl

/-- Direct specialization of `TorusGeometricKClusterConjecture` to an explicit sequence `(w, r)`. -/
theorem TorusGeometricKClusterConjecture.tendsto_connected_one {d k : ℕ}
    (hconj : TorusGeometricKClusterConjecture d k) {w : ℕ → ℝ} (hw_top : Tendsto w atTop atTop)
    (hw_o : Tendsto (fun n : ℕ ↦ w n / Real.log (Real.log (n : ℝ))) atTop (𝓝 0))
    {r : ℕ → ℝ≥0}
    (hr : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) * unitBallVolume d * (r n : ℝ) ^ d =
        Real.log (n : ℝ) - ((d : ℝ) - 1) * ((k : ℝ) - 1) *
          Real.log (Real.log (n : ℝ)) + w n) :
    Tendsto (fun n : ℕ ↦
      (poissonConfigMeasure (n : ℝ≥0) (Dynamics.flatTorusHaarMeasure d)).real
        {ω | ((gilbertConfigGraph (r n : ℝ) ω).kClusterSubgraph k).Connected})
      atTop (𝓝 1) := by
  exact hconj hw_top hw_o hr

end TorusKClusterConjecture

end ProbabilityTheory
