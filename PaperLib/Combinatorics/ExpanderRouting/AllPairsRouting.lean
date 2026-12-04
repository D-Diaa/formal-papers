module

public import PaperLib.Combinatorics.ExpanderRouting.FlowRounding
public import PaperLib.Combinatorics.ExpanderRouting.MetricEmbedding
public import PaperLib.Combinatorics.SimpleGraph.HammingGraph

/-!
# Unconditional Integral Expander Routing, Hypercube Expansion, and Sharpness Witnesses

This module combines Bourgain's cut-metric distortion inequalities with soft-max multicommodity flow
duality and Raghavan--Thompson exponential-moment integral rounding to establish unconditional
standard Lean axioms simple-path routing bounds on finite $\beta$-edge-expanders, together with
explicit
combinatorial benchmark witnesses on complete graphs $K_n$, $K_2$, and $d$-dimensional hypercubes
$Q_d$, as well as a large-expansion sharpness counterexample showing that $\beta$ cannot exceed
$O(1)$ in $O((\ln n)^2 / \beta)$ partial-matching congestion bounds without clamping to
$\min(\beta, 1)$:

1. **Unconditional integral all-pairs and partial-matching routing**: proves
   `SimpleGraph.IsEdgeExpander.exists_allPairs_paths_edgeLoad_le` ($770 n \ln n / \beta$ integral
   edge congestion for all ordered pairs with trivial self-paths),
   `SimpleGraph.IsEdgeExpander.exists_partialMatching_multiPaths_edgeLoad_le`
   ($384 k \ln n / \beta + 2 \ln n$ total edge congestion for $k$ simple paths per matching pair),
   and its $k = \lceil \ln n \rceil$ specializations
   `SimpleGraph.IsEdgeExpander.exists_partialMatching_ceilLog_paths_edgeLoad_le` and
   `SimpleGraph.IsEdgeExpander.exists_partialMatching_ceilLog_paths_edgeLoad_le_of_le_one`.
2. **Direct BFU routing on $K_n$ and exact routing on $K_2$**: proves
   `SimpleGraph.exists_direct_bfu_paths_top` and `SimpleGraph.exists_direct_bfu_paths_top_real`
   ($1$-hop routing within natural or real participation $s \ge 0$ and the Broder--Frieze--Upfal
   congestion profile on complete graphs of order $n \ge 3$),
   `SimpleGraph.exists_exact_allPairs_paths_top_fin_two`, and
   `SimpleGraph.exists_exact_matching_paths_top_fin_two`.
3. **Hypercube $1$-edge-expansion, bit-fixing paths, and $Q_3$ uniform load $8$**: proves
   `SimpleGraph.hypercubeGraph_ne_top`, coordinate-slice $1$-edge-expansion
   `SimpleGraph.isEdgeExpander_hypercubeGraph_one`, canonical dimension-ordered bit-fixing simple
   paths `SimpleGraph.hypercubeBitFixingPath` of exact length `hammingDist u v` and exact uniform
   all-pairs edge congestion $2^n$ (`SimpleGraph.sum_allPairs_count_edges_hypercubeBitFixingPath`),
   and the $Q_3$ benchmark `SimpleGraph.hypercubeGraph_three_benchmark`.
4. **Large-expansion sharpness for partial-matching congestion**: proves
   `SimpleGraph.exists_nat_not_partialMatching_paths_edgeLoad_le_div_half_card`, showing that on
   $K_n$ ($\beta = n / 2$), no nonempty partial matching admits integral simple-path routing of
   total edge congestion at most $C (\ln n)^2 / (n / 2)$ for sufficiently large $n$.

## Main declarations

- **Unconditional integral expander routing**:
  `SimpleGraph.IsEdgeExpander.exists_allPairs_paths_edgeLoad_le`,
  `SimpleGraph.IsEdgeExpander.exists_partialMatching_multiPaths_edgeLoad_le`,
  `SimpleGraph.IsEdgeExpander.exists_partialMatching_ceilLog_paths_edgeLoad_le`,
  `SimpleGraph.IsEdgeExpander.exists_partialMatching_ceilLog_paths_edgeLoad_le_of_le_one`.
- **Complete-graph BFU and $K_2$ witnesses**: `SimpleGraph.exists_direct_bfu_paths_top`,
  `SimpleGraph.exists_direct_bfu_paths_top_real`,
  `SimpleGraph.exists_exact_allPairs_paths_top_fin_two`,
  `SimpleGraph.exists_exact_matching_paths_top_fin_two`.
- **Hypercube expansion, bit-fixing routing, and $Q_3$ witness**:
  `SimpleGraph.hypercubeGraph_ne_top`, `SimpleGraph.isEdgeExpander_hypercubeGraph_one`,
  `SimpleGraph.hypercubeBitFixingVertex`, `SimpleGraph.hypercubeBitFixingVertex_def`,
  `SimpleGraph.hypercubeBitFixingVertex_apply`, `SimpleGraph.hypercubeBitFixingVertex_zero`,
  `SimpleGraph.hypercubeBitFixingVertex_self`, `SimpleGraph.hypercubeBitFixingVertex_succ_of_eq`,
  `SimpleGraph.adj_hypercubeBitFixingVertex_succ`, `SimpleGraph.hypercubeBitFixingWalkFrom`,
  `SimpleGraph.hypercubeBitFixingWalk`, `SimpleGraph.hypercubeBitFixingWalk_def`,
  `SimpleGraph.length_hypercubeBitFixingWalk`, `SimpleGraph.hypercubeBitFixingPath`,
  `SimpleGraph.hypercubeBitFixingPath_def`, `SimpleGraph.length_hypercubeBitFixingPath`,
  `SimpleGraph.length_hypercubeBitFixingPath_le`, `SimpleGraph.hypercubeBitFixingPath_self`,
  `SimpleGraph.mem_edges_hypercubeBitFixingPath_iff`,
  `SimpleGraph.sum_allPairs_count_edges_hypercubeBitFixingPath`,
  `SimpleGraph.hypercubeGraph_three_benchmark`.
- **Large-expansion sharpness counterexample**:
  `SimpleGraph.exists_nat_not_partialMatching_paths_edgeLoad_le_div_half_card`.
-/

@[expose] public section

open Finset
open scoped BigOperators

namespace SimpleGraph

/-! ### 1. Unconditional Integral All-Pairs and Partial-Matching Routing -/

section UnconditionalRouting

/-- **Unconditional Integral All-Pairs Routing on `β`-Edge-Expanders**: on any finite
`β`-edge-expander `G` with `0 < β` and `2 ≤ Fintype.card V`, there exists a family of simple paths
`P u v : G.Path u v` routing all ordered vertex pairs `(u, v) ∈ V × V` with `P v v = Path.nil` for
every `v : V` and integral edge congestion at most
`770 * (Fintype.card V : ℝ) * Real.log (Fintype.card V : ℝ) / β` on every edge
`e ∈ G.edgeFinset`. -/
theorem IsEdgeExpander.exists_allPairs_paths_edgeLoad_le
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {β : ℝ} (hexp : G.IsEdgeExpander β) (hβ : 0 < β) (hn : 2 ≤ Fintype.card V) :
    ∃ P : ∀ u v : V, G.Path u v,
      (∀ v : V, P v v = Path.nil) ∧
      ∀ e ∈ G.edgeFinset,
        ((∑ u : V, ∑ v : V, (P u v).1.edges.count e : ℕ) : ℝ) ≤
          770 * (Fintype.card V : ℝ) * Real.log (Fintype.card V : ℝ) / β := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hconn : G.Connected := hexp.connected hβ
  let nR : ℝ := (Fintype.card V : ℝ)
  have hn2 : (2 : ℝ) ≤ nR := by
    dsimp only [nR]
    exact_mod_cast hn
  have hn_pos : 0 < nR := by linarith
  have hlog_pos : 0 < Real.log nR := Real.log_pos (by linarith)
  let γ : ℝ := 192 * nR * Real.log nR / β
  have hγ : 0 < γ := by positivity
  have hdual : ∀ w : Sym2 V → ℝ, (∀ e ∈ G.edgeFinset, 0 ≤ w e) →
      ∃ Q : ∀ p : V × V, G.Path p.1 p.2,
        (∑ p : V × V, ((Q p).1.edges.map w).sum) ≤ γ * ∑ e ∈ G.edgeFinset, w e := fun w hw ↦ by
    choose Q hQ using fun p : V × V ↦ hconn.exists_path_weightedPathDist_eq w p.1 p.2
    refine ⟨Q, ?_⟩
    simp_rw [hQ]
    rw [Fintype.sum_prod_type fun p : V × V ↦ G.weightedPathDist w p.1 p.2]
    exact hexp.sum_allPairs_weightedPathDist_le hβ hn w hw
  obtain ⟨P₀, hP₀⟩ := exists_paths_edgeLoad_le_of_dual_weight_bound G hn
    (src := Prod.fst) (dst := Prod.snd) (fun p ↦ hconn p.1 p.2) hγ hdual
  refine ⟨fun u v ↦ P₀ (u, v), fun v ↦ (P₀ (v, v)).loop_eq, fun e he ↦ ?_⟩
  have hsum_eq : (∑ u : V, ∑ v : V, (P₀ (u, v)).1.edges.count e) =
      ∑ p : V × V, (P₀ p).1.edges.count e :=
    (Fintype.sum_prod_type fun p : V × V ↦ (P₀ p).1.edges.count e).symm
  rw [hsum_eq]
  have h2log : 2 * Real.log nR ≤ 2 * nR * Real.log nR / β := by
    rw [le_div_iff₀ hβ]
    nlinarith [hexp.lt_card hn]
  have hbound : 4 * γ + 2 * Real.log nR ≤ 770 * nR * Real.log nR / β :=
    (add_le_add (le_rfl : 4 * γ ≤ 4 * γ) h2log).trans_eq
      (show 4 * γ + 2 * nR * Real.log nR / β = 770 * nR * Real.log nR / β by dsimp only [γ]; ring)
  exact (hP₀ e he).trans hbound

/-- **Unconditional Multi-Path Partial-Matching Routing on `β`-Edge-Expanders**: on any finite
`β`-edge-expander `G` with `0 < β` and `2 ≤ Fintype.card V`, for every partial matching `M` on `V`
and every `1 ≤ k`, there exist `k` simple paths `P p j : G.Path p.1.1 p.1.2` per pair `p ∈ M` whose
total integral edge congestion on every `e ∈ G.edgeFinset` is at most
`384 * (k : ℝ) * Real.log (Fintype.card V : ℝ) / β + 2 * Real.log (Fintype.card V : ℝ)`. -/
theorem IsEdgeExpander.exists_partialMatching_multiPaths_edgeLoad_le
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {β : ℝ} (hexp : G.IsEdgeExpander β) (hβ : 0 < β) (hn : 2 ≤ Fintype.card V)
    {M : Finset (V × V)} (hM : IsPartialMatching M) {k : ℕ} (hk : 1 ≤ k) :
    ∃ P : (p : M) → Fin k → G.Path p.1.1 p.1.2,
      ∀ e ∈ G.edgeFinset,
        ((∑ p : M, ∑ j : Fin k, (P p j).1.edges.count e : ℕ) : ℝ) ≤
          384 * (k : ℝ) * Real.log (Fintype.card V : ℝ) / β +
            2 * Real.log (Fintype.card V : ℝ) := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hconn : G.Connected := hexp.connected hβ
  let nR : ℝ := (Fintype.card V : ℝ)
  have hn2 : (2 : ℝ) ≤ nR := by
    dsimp only [nR]
    exact_mod_cast hn
  have hlog_pos : 0 < Real.log nR := Real.log_pos (by linarith)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  let γ : ℝ := 96 * (k : ℝ) * Real.log nR / β
  have hγ : 0 < γ := by positivity
  have hdual : ∀ w : Sym2 V → ℝ, (∀ e ∈ G.edgeFinset, 0 ≤ w e) →
      ∃ Q : ∀ q : M × Fin k, G.Path q.1.1.1 q.1.1.2,
        (∑ q : M × Fin k, ((Q q).1.edges.map w).sum) ≤ γ * ∑ e ∈ G.edgeFinset, w e := fun w hw ↦ by
    choose Q₀ hQ₀ using fun p : M ↦ hconn.exists_path_weightedPathDist_eq w p.1.1 p.1.2
    refine ⟨fun q ↦ Q₀ q.1, ?_⟩
    calc
      (∑ q : M × Fin k, ((Q₀ q.1).1.edges.map w).sum)
        = ∑ p : M, ∑ _j : Fin k, G.weightedPathDist w p.1.1 p.1.2 := by
            rw [Fintype.sum_prod_type fun q : M × Fin k ↦ ((Q₀ q.1).1.edges.map w).sum]
            simp_rw [hQ₀]
      _ = (k : ℝ) * ∑ p ∈ M, G.weightedPathDist w p.1 p.2 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            rw [← Finset.mul_sum, Finset.sum_coe_sort M (fun p ↦ G.weightedPathDist w p.1 p.2)]
      _ ≤ (k : ℝ) * ((96 * Real.log nR / β) * ∑ e ∈ G.edgeFinset, w e) :=
            mul_le_mul_of_nonneg_left (hexp.sum_partialMatching_weightedPathDist_le hβ hn w hw hM)
              hk_pos.le
      _ = γ * ∑ e ∈ G.edgeFinset, w e := by dsimp only [γ]; ring
  obtain ⟨P₀, hP₀⟩ := exists_paths_edgeLoad_le_of_dual_weight_bound G hn
    (src := fun q : M × Fin k ↦ q.1.1.1) (dst := fun q : M × Fin k ↦ q.1.1.2)
    (fun q ↦ hconn q.1.1.1 q.1.1.2) hγ hdual
  refine ⟨fun p j ↦ P₀ (p, j), fun e he ↦ ?_⟩
  have hsum_eq : (∑ p : M, ∑ j : Fin k, (P₀ (p, j)).1.edges.count e) =
      ∑ q : M × Fin k, (P₀ q).1.edges.count e :=
    (Fintype.sum_prod_type fun q : M × Fin k ↦ (P₀ q).1.edges.count e).symm
  rw [hsum_eq]
  exact (hP₀ e he).trans_eq (by dsimp only [γ, nR]; ring)

/-- **Unconditional `⌈log |V|⌉₊`-Path Partial-Matching Routing (General `0 < β`)**: on any finite
`β`-edge-expander `G` with `0 < β` and `2 ≤ Fintype.card V`, every partial matching `M` on `V`
admits `⌈Real.log |V|⌉₊` simple paths per pair `p ∈ M` with total integral edge congestion at most
`1156 * (Real.log |V|) ^ 2 / min β 1` on every `e ∈ G.edgeFinset`. -/
theorem IsEdgeExpander.exists_partialMatching_ceilLog_paths_edgeLoad_le
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {β : ℝ} (hexp : G.IsEdgeExpander β) (hβ : 0 < β) (hn : 2 ≤ Fintype.card V)
    {M : Finset (V × V)} (hM : IsPartialMatching M) :
    ∃ P : (p : M) → Fin ⌈Real.log (Fintype.card V : ℝ)⌉₊ → G.Path p.1.1 p.1.2,
      ∀ e ∈ G.edgeFinset,
        ((∑ p : M, ∑ j : Fin ⌈Real.log (Fintype.card V : ℝ)⌉₊,
          (P p j).1.edges.count e : ℕ) : ℝ) ≤
          1156 * (Real.log (Fintype.card V : ℝ)) ^ 2 / min β 1 := by
  let L : ℝ := Real.log (Fintype.card V : ℝ)
  have hL_half : (1 : ℝ) / 2 ≤ L :=
    half_le_log_two.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hn))
  have hL_pos : 0 < L := by linarith
  have hk : 1 ≤ ⌈L⌉₊ := Nat.ceil_pos.mpr hL_pos
  have hk_le : (⌈L⌉₊ : ℝ) ≤ 3 * L := by
    have hlt : (⌈L⌉₊ : ℝ) < L + 1 := Nat.ceil_lt_add_one hL_pos.le
    linarith
  let β' : ℝ := min β 1
  have hβ'_pos : 0 < β' := lt_min hβ zero_lt_one
  have hβ'_le1 : β' ≤ 1 := min_le_right β 1
  have hexp' : G.IsEdgeExpander β' := hexp.mono (min_le_left β 1)
  obtain ⟨P, hP⟩ := hexp'.exists_partialMatching_multiPaths_edgeLoad_le hβ'_pos hn hM hk
  refine ⟨P, fun e he ↦ (hP e he).trans ?_⟩
  have hterm1 : 384 * (⌈L⌉₊ : ℝ) * L / β' ≤ 1152 * L ^ 2 / β' := by
    rw [div_le_div_iff_of_pos_right hβ'_pos]
    nlinarith
  have hterm2 : 2 * L ≤ 4 * L ^ 2 / β' := by
    rw [le_div_iff₀ hβ'_pos]
    have h2L : 2 * L ≤ 4 * L ^ 2 := by nlinarith
    have hmul : 2 * L * β' ≤ 2 * L * 1 := mul_le_mul_of_nonneg_left hβ'_le1 (by positivity)
    linarith
  exact (add_le_add hterm1 hterm2).trans_eq (by ring)

/-- **Unconditional `⌈log |V|⌉₊`-Path Partial-Matching Routing (`0 < β ≤ 1`)**: when `β ≤ 1`,
`min β 1 = β` yields `⌈Real.log |V|⌉₊` simple paths per pair `p ∈ M` with total integral edge
congestion at most `1156 * (Real.log |V|) ^ 2 / β`. -/
theorem IsEdgeExpander.exists_partialMatching_ceilLog_paths_edgeLoad_le_of_le_one
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {β : ℝ} (hexp : G.IsEdgeExpander β) (hβ : 0 < β) (hβ1 : β ≤ 1)
    (hn : 2 ≤ Fintype.card V) {M : Finset (V × V)} (hM : IsPartialMatching M) :
    ∃ P : (p : M) → Fin ⌈Real.log (Fintype.card V : ℝ)⌉₊ → G.Path p.1.1 p.1.2,
      ∀ e ∈ G.edgeFinset,
        ((∑ p : M, ∑ j : Fin ⌈Real.log (Fintype.card V : ℝ)⌉₊,
          (P p j).1.edges.count e : ℕ) : ℝ) ≤
          1156 * (Real.log (Fintype.card V : ℝ)) ^ 2 / β := by
  simpa only [min_eq_left hβ1] using
    hexp.exists_partialMatching_ceilLog_paths_edgeLoad_le hβ hn hM

end UnconditionalRouting

/-! ### 2. Direct BFU Routing on Complete Graphs and Exact Routing on $K_2$ -/

section CompleteGraphWitnesses

private def topDirectPath {V : Type*} [DecidableEq V] (u v : V) :
    (⊤ : SimpleGraph V).Path u v :=
  if h : u = v then h ▸ Path.nil else Path.singleton (by rwa [top_adj])

private lemma topDirectPath_self {V : Type*} [DecidableEq V] (v : V) :
    topDirectPath v v = Path.nil :=
  (topDirectPath v v).loop_eq

private lemma length_topDirectPath_le {V : Type*} [DecidableEq V] (u v : V) :
    (topDirectPath u v).1.length ≤ 1 := by
  rcases eq_or_ne u v with rfl | hne
  · rw [topDirectPath_self]
    simp
  · simp [topDirectPath, hne, Path.singleton]

private lemma count_edges_topDirectPath_le {V : Type*} [DecidableEq V] (u v x y : V) :
    (topDirectPath u v).1.edges.count s(x, y) ≤
      (if u = x then 1 else 0) + (if v = x then 1 else 0) := by
  rcases eq_or_ne u v with rfl | huv
  · rw [topDirectPath_self]
    simp
  · simp only [topDirectPath, huv, ↓reduceDIte, Path.singleton, Walk.edges_cons, Walk.edges_nil]
    by_cases heq : s(u, v) = s(x, y)
    · rw [heq, List.count_singleton_self]
      rcases Sym2.eq_iff.mp heq with ⟨rfl, -⟩ | ⟨-, rfl⟩ <;> simp
    · rw [List.count_cons_of_ne heq, List.count_nil]
      omega

/-- **Direct `1`-Edge BFU Routing on Complete Graphs (`|V| ≥ 3`)**: on `⊤ : SimpleGraph V` with
`3 ≤ Fintype.card V`, any nonempty demand list `(a i, b i)` (`i : Fin K`, `1 ≤ K`) with endpoint
participation bounded by `s` is routed by `0`- or `1`-edge simple paths of hop length
`≤ 1 < Real.log |V|` and maximum integral edge load at most `s`, hence at most
`bfuEdgeCongestionBound |V| (K * log |V| / |V|) s`. -/
theorem exists_direct_bfu_paths_top
    {V : Type*} [Fintype V] [DecidableEq V] (hn : 3 ≤ Fintype.card V)
    {K : ℕ} (hK : 1 ≤ K) (s : ℕ) (a b : Fin K → V)
    (hs : ∀ v : V, vertexPairParticipation a b v ≤ s) :
    ∃ P : ∀ i : Fin K, (⊤ : SimpleGraph V).Path (a i) (b i),
      (∀ i : Fin K,
        (P i).1.length ≤ 1 ∧ ((P i).1.length : ℝ) < Real.log (Fintype.card V : ℝ)) ∧
      (∀ e ∈ (⊤ : SimpleGraph V).edgeFinset,
        (∑ i : Fin K, (P i).1.edges.count e) ≤ s) ∧
      ∀ e ∈ (⊤ : SimpleGraph V).edgeFinset,
        ((∑ i : Fin K, (P i).1.edges.count e : ℕ) : ℝ) ≤
          bfuEdgeCongestionBound (Fintype.card V)
            ((K : ℝ) * Real.log (Fintype.card V : ℝ) / (Fintype.card V : ℝ)) s := by
  let P : ∀ i : Fin K, (⊤ : SimpleGraph V).Path (a i) (b i) := fun i ↦ topDirectPath (a i) (b i)
  have hlog : 1 < Real.log (Fintype.card V : ℝ) := one_lt_log_of_three_le hn
  have hlen : ∀ i : Fin K, (P i).1.length ≤ 1 := fun i ↦ length_topDirectPath_le (a i) (b i)
  have hload : ∀ e ∈ (⊤ : SimpleGraph V).edgeFinset,
      (∑ i : Fin K, (P i).1.edges.count e) ≤ s := fun e _ ↦ by
    induction e using Sym2.inductionOn with
    | _ x y =>
      calc
        (∑ i : Fin K, (P i).1.edges.count s(x, y))
          ≤ ∑ i : Fin K, ((if a i = x then 1 else 0) + (if b i = x then 1 else 0)) :=
            Finset.sum_le_sum fun i _ ↦ count_edges_topDirectPath_le (a i) (b i) x y
        _ = vertexPairParticipation a b x := by
            rw [Finset.sum_add_distrib, ← Finset.card_filter, ← Finset.card_filter,
              vertexPairParticipation_def]
        _ ≤ s := hs x
  have hα : 0 < (K : ℝ) * Real.log (Fintype.card V : ℝ) / (Fintype.card V : ℝ) := by
    have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
    have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by
      exact_mod_cast lt_of_lt_of_le (by decide : 0 < 3) hn
    positivity
  refine ⟨P, fun i ↦ ⟨hlen i, (Nat.cast_le.mpr (hlen i)).trans_lt (by simpa using hlog)⟩,
    hload, fun e he ↦ ?_⟩
  exact (Nat.cast_le.mpr (hload e he)).trans (bfuEdgeCongestionBound_ge_s hn hα s)

/-- **Direct `1`-Edge BFU Routing on Complete Graphs with Real Participation (`|V| ≥ 3`)**: on
`⊤ : SimpleGraph V` with `3 ≤ Fintype.card V`, any nonempty demand list `(a i, b i)` (`i : Fin K`,
`1 ≤ K`) with real participation bound `0 ≤ s` satisfying
`∀ v : V, (vertexPairParticipation a b v : ℝ) ≤ s` is routed by `0`- or `1`-edge simple paths of
hop length `≤ 1 < Real.log |V|` and maximum integral edge load at most `s`, hence at most
`bfuRealCongestionBound |V| (K * log |V| / |V|) s`. -/
theorem exists_direct_bfu_paths_top_real
    {V : Type*} [Fintype V] [DecidableEq V] (hn : 3 ≤ Fintype.card V)
    {K : ℕ} (hK : 1 ≤ K) {s : ℝ} (hs0 : 0 ≤ s) (a b : Fin K → V)
    (hs : ∀ v : V, (vertexPairParticipation a b v : ℝ) ≤ s) :
    ∃ P : ∀ i : Fin K, (⊤ : SimpleGraph V).Path (a i) (b i),
      (∀ i : Fin K,
        (P i).1.length ≤ 1 ∧ ((P i).1.length : ℝ) < Real.log (Fintype.card V : ℝ)) ∧
      (∀ e ∈ (⊤ : SimpleGraph V).edgeFinset,
        ((∑ i : Fin K, (P i).1.edges.count e : ℕ) : ℝ) ≤ s) ∧
      ∀ e ∈ (⊤ : SimpleGraph V).edgeFinset,
        ((∑ i : Fin K, (P i).1.edges.count e : ℕ) : ℝ) ≤
          bfuRealCongestionBound (Fintype.card V)
            ((K : ℝ) * Real.log (Fintype.card V : ℝ) / (Fintype.card V : ℝ)) s := by
  have hfloor_le : (⌊s⌋₊ : ℝ) ≤ s := Nat.floor_le hs0
  obtain ⟨P, hlen, hload, hbfu⟩ :=
    exists_direct_bfu_paths_top hn hK ⌊s⌋₊ a b fun v ↦ Nat.le_floor (hs v)
  refine ⟨P, hlen, fun e he ↦ (Nat.cast_le.mpr (hload e he)).trans hfloor_le, fun e he ↦ ?_⟩
  exact (hbfu e he).trans
    (by simpa using bfuRealCongestionBound_mono_right (Fintype.card V) _ hfloor_le)

/-- **Exact All-Pairs Routing on $K_2$**: `⊤ : SimpleGraph (Fin 2)` is `1`-regular and a
`1`-edge-expander, and direct `0`- or `1`-edge paths route all ordered pairs with trivial
self-paths, hop length `≤ 1`, and exact edge load `2` on every edge of `K_2`. -/
theorem exists_exact_allPairs_paths_top_fin_two :
    (⊤ : SimpleGraph (Fin 2)).IsRegularOfDegree 1 ∧
      (⊤ : SimpleGraph (Fin 2)).IsEdgeExpander 1 ∧
      ∃ P : ∀ u v : Fin 2, (⊤ : SimpleGraph (Fin 2)).Path u v,
        (∀ v : Fin 2, P v v = Path.nil) ∧
        (∀ u v : Fin 2, (P u v).1.length ≤ 1) ∧
        ∀ e ∈ (⊤ : SimpleGraph (Fin 2)).edgeFinset,
          (∑ u : Fin 2, ∑ v : Fin 2, (P u v).1.edges.count e) = 2 := by
  refine ⟨fun v ↦ by simp, isEdgeExpander_top_one (by simp),
    topDirectPath, topDirectPath_self, length_topDirectPath_le, fun e he ↦ ?_⟩
  induction e using Sym2.inductionOn with
  | _ x y =>
    have hxy : x ≠ y := by simpa using he
    simp only [Fin.sum_univ_two, topDirectPath, Path.singleton]
    fin_cases x <;> fin_cases y <;> simp_all [Sym2.eq_swap]

/-- **Exact Partial-Matching Routing on $K_2$**: for every nonempty partial matching `M` on `Fin 2`,
direct `1`-edge simple paths route `M` in `⊤ : SimpleGraph (Fin 2)` with exact hop length `1` and
exact edge load `1` on every edge of `K_2`. -/
theorem exists_exact_matching_paths_top_fin_two
    {M : Finset (Fin 2 × Fin 2)} (hM : IsPartialMatching M) (hne : M.Nonempty) :
    ∃ P : (p : M) → (⊤ : SimpleGraph (Fin 2)).Path p.1.1 p.1.2,
      (∀ p : M, (P p).1.length = 1) ∧
      ∀ e ∈ (⊤ : SimpleGraph (Fin 2)).edgeFinset,
        (∑ p : M, (P p).1.edges.count e) = 1 := by
  have hcard_le : 2 * #M ≤ 2 := by simpa using hM.two_mul_card_le
  have hcard_pos : 1 ≤ #M := Finset.card_pos.mpr hne
  obtain ⟨⟨a, b⟩, rfl⟩ := Finset.card_eq_one.mp (by omega : #M = 1)
  have hdiag := ((isPartialMatching_iff_pairwise_disjoint {(a, b)}).mp hM).1
  have hab : a ≠ b := hdiag (a, b) (Finset.mem_singleton_self _)
  let P : (p : ({(a, b)} : Finset (Fin 2 × Fin 2))) →
      (⊤ : SimpleGraph (Fin 2)).Path p.1.1 p.1.2 :=
    fun p ↦ Path.singleton (by rw [top_adj]; exact hdiag p.1 p.2)
  refine ⟨P, fun p ↦ by simp [P, Path.singleton], fun e he ↦ ?_⟩
  have hcnt : (∑ p : ({(a, b)} : Finset (Fin 2 × Fin 2)), (P p).1.edges.count e) =
      [s(a, b)].count e := by
    have hstep : ∀ p : ({(a, b)} : Finset (Fin 2 × Fin 2)),
        (P p).1.edges.count e = [s(p.1.1, p.1.2)].count e := fun _ ↦ rfl
    simp_rw [hstep]
    rw [Finset.sum_coe_sort {(a, b)} (fun q : Fin 2 × Fin 2 ↦ [s(q.1, q.2)].count e),
      Finset.sum_singleton]
  rw [hcnt]
  induction e using Sym2.inductionOn with
  | _ x y =>
    have hxy : x ≠ y := by simpa using he
    fin_cases a <;> fin_cases b <;> fin_cases x <;> fin_cases y <;>
      simp_all [Sym2.eq_swap]

end CompleteGraphWitnesses

/-! ### 3. Hypercube $1$-Edge-Expansion, Bit-Fixing Paths, and $Q_3$ Uniform Load $8$ -/

section HypercubeRouting

/-- For `n ≥ 2`, the `n`-dimensional hypercube graph `hypercubeGraph n` is not complete. -/
theorem hypercubeGraph_ne_top {n : ℕ} (hn : 2 ≤ n) : hypercubeGraph n ≠ ⊤ := by
  intro h
  let u : Fin n → Bool := fun _ ↦ false
  let v : Fin n → Bool := fun _ ↦ true
  have hadj : (hypercubeGraph n).Adj u v := by
    rw [h, top_adj]
    exact fun huv ↦ Bool.false_ne_true (congrFun huv ⟨0, by omega⟩)
  rw [hypercubeGraph_adj_iff_hammingDist_eq_one] at hadj
  have hdist : hammingDist u v = n := by
    simp [hammingDist, u, v]
  omega

private def flipBit {n : ℕ} (u : Fin n → Bool) (i : Fin n) : Fin n → Bool :=
  Function.update u i (!u i)

private lemma flipBit_injective {n : ℕ} (u : Fin n → Bool) : Function.Injective (flipBit u) :=
  fun i j h ↦ by
    by_contra hij
    have hv := congrFun h i
    cases hx : u i <;> simp [flipBit, hx, Function.update_of_ne hij] at hv

private lemma neighborFinset_hypercubeGraph_eq_map {n : ℕ} (u : Fin n → Bool) :
    (hypercubeGraph n).neighborFinset u = univ.map ⟨flipBit u, flipBit_injective u⟩ := by
  ext y
  simp only [mem_neighborFinset, hypercubeGraph_adj_iff_exists_update_not, Finset.mem_map,
    Finset.mem_univ, true_and, Function.Embedding.coeFn_mk, flipBit]
  exact ⟨fun ⟨i, hy⟩ ↦ ⟨i, hy.symm⟩, fun ⟨i, hy⟩ ↦ ⟨i, hy.symm⟩⟩

private lemma card_edgeBoundaryFinset_hypercubeGraph {n : ℕ} (S : Finset (Fin n → Bool)) :
    #((hypercubeGraph n).edgeBoundaryFinset S) =
      ∑ u ∈ S, ∑ i : Fin n, if flipBit u i ∈ S then 0 else 1 := by
  rw [card_edgeBoundaryFinset_eq_sum_card_neighborFinset_sdiff]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  let e : Fin n ↪ (Fin n → Bool) := ⟨flipBit u, flipBit_injective u⟩
  have hsdiff : (univ.map e) \ S = (univ.filter fun i : Fin n ↦ e i ∉ S).map e := by
    ext y
    simp only [Finset.mem_sdiff, Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_filter]
    exact ⟨fun ⟨⟨a, hay⟩, hy⟩ ↦ ⟨a, hay.symm ▸ hy, hay⟩,
      fun ⟨a, ha, hay⟩ ↦ ⟨⟨a, hay⟩, hay ▸ ha⟩⟩
  rw [neighborFinset_hypercubeGraph_eq_map, hsdiff, Finset.card_map, Finset.card_filter]
  exact Finset.sum_congr rfl fun i _ ↦ by by_cases h : flipBit u i ∈ S <;> simp [e, h]

private lemma sum_hypercubeSlice {m : ℕ} (S : Finset (Fin (m + 1) → Bool))
    (f : (Fin (m + 1) → Bool) → ℕ) :
    ∑ u ∈ S, f u = (∑ x ∈ univ.filter (fun x ↦ Fin.cons false x ∈ S), f (Fin.cons false x)) +
      ∑ x ∈ univ.filter (fun x ↦ Fin.cons true x ∈ S), f (Fin.cons true x) := by
  have hS : ∑ u ∈ S, f u = ∑ u : Fin (m + 1) → Bool, if u ∈ S then f u else 0 := by
    rw [← Finset.sum_filter]; congr 1; ext u; simp
  rw [hS, ← (Fin.consEquiv fun _ : Fin (m + 1) ↦ Bool).sum_comp, Fintype.sum_prod_type,
    Fintype.sum_bool, add_comm]
  simp only [Fin.consEquiv_apply, Finset.sum_filter]; rfl

private lemma card_edgeBoundaryFinset_hypercube_succ {m : ℕ} (S : Finset (Fin (m + 1) → Bool)) :
    let S₀ := univ.filter fun x : Fin m → Bool ↦ Fin.cons false x ∈ S
    let S₁ := univ.filter fun x : Fin m → Bool ↦ Fin.cons true x ∈ S
    #((hypercubeGraph (m + 1)).edgeBoundaryFinset S) =
      #((hypercubeGraph m).edgeBoundaryFinset S₀) +
        #((hypercubeGraph m).edgeBoundaryFinset S₁) +
        #(S₀ \ S₁) + #(S₁ \ S₀) := by
  dsimp only
  let Sl : Bool → Finset (Fin m → Bool) := fun b ↦
    univ.filter fun x : Fin m → Bool ↦ Fin.cons b x ∈ S
  have hf0 : ∀ (b : Bool) (x : Fin m → Bool),
      flipBit (Fin.cons b x) 0 = Fin.cons (!b) x := fun b x ↦ by
    ext k
    cases k using Fin.cases <;> simp [flipBit]
  have hfs : ∀ (b : Bool) (x : Fin m → Bool) (j : Fin m),
      flipBit (Fin.cons b x) j.succ = Fin.cons b (flipBit x j) := fun b x j ↦ by
    ext k
    cases k using Fin.cases with
    | zero => simp [flipBit, (Fin.succ_ne_zero j).symm]
    | succ l => by_cases hlj : l = j <;> simp [flipBit, hlj, Fin.succ_inj]
  have hpart : ∀ b : Bool,
      (∑ x ∈ Sl b, ∑ i : Fin (m + 1), if flipBit (Fin.cons b x) i ∈ S then 0 else 1) =
        #(Sl b \ Sl (!b)) + #((hypercubeGraph m).edgeBoundaryFinset (Sl b)) := fun b ↦ by
    have hinner : ∀ x ∈ Sl b,
        (∑ i : Fin (m + 1), if flipBit (Fin.cons b x) i ∈ S then 0 else 1) =
          (if x ∈ Sl (!b) then 0 else 1) +
            ∑ j : Fin m, if flipBit x j ∈ Sl b then 0 else 1 := fun x _ ↦ by
      rw [Fin.sum_univ_succ, hf0]
      simp only [hfs, Sl, Finset.mem_filter, Finset.mem_univ, true_and]
    have hsdiff : (∑ x ∈ Sl b, if x ∈ Sl (!b) then 0 else 1) = #(Sl b \ Sl (!b)) := by
      have hEq : Sl b \ Sl (!b) = (Sl b).filter (· ∉ Sl (!b)) := by ext x; simp [Finset.mem_sdiff]
      rw [hEq, Finset.card_filter]
      exact Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> rfl
    rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, hsdiff,
      card_edgeBoundaryFinset_hypercubeGraph]
  rw [card_edgeBoundaryFinset_hypercubeGraph, sum_hypercubeSlice]
  change (∑ x ∈ Sl false, _) + (∑ x ∈ Sl true, _) = _
  rw [hpart false, hpart true, Bool.not_false, Bool.not_true]; dsimp only [Sl]; omega

private lemma card_le_card_edgeBoundaryFinset_hypercubeGraph :
    ∀ {n : ℕ}, 1 ≤ n → ∀ S : Finset (Fin n → Bool), 2 * #S ≤ 2 ^ n →
      #S ≤ #((hypercubeGraph n).edgeBoundaryFinset S) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    intro S hS
    rcases (by omega : #S = 0 ∨ #S = 1) with h0 | h1
    · omega
    · obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp h1
      rw [Finset.card_singleton, card_edgeBoundaryFinset_singleton, degree_hypercubeGraph]
  | succ m _ ih =>
    intro S hS
    let S₀ := univ.filter fun x : Fin m → Bool ↦ Fin.cons false x ∈ S
    let S₁ := univ.filter fun x : Fin m → Bool ↦ Fin.cons true x ∈ S
    have hbd : #((hypercubeGraph (m + 1)).edgeBoundaryFinset S) =
        #((hypercubeGraph m).edgeBoundaryFinset S₀) +
          #((hypercubeGraph m).edgeBoundaryFinset S₁) +
          #(S₀ \ S₁) + #(S₁ \ S₀) := card_edgeBoundaryFinset_hypercube_succ S
    have hcard : #S = #S₀ + #S₁ := by simpa [S₀, S₁] using sum_hypercubeSlice S (fun _ ↦ 1)
    have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := pow_succ' 2 m
    have hc₀ : #S₀ + #S₀ᶜ = 2 ^ m :=
      (Finset.card_add_card_compl S₀).trans (by simp [Fintype.card_pi])
    have hc₁ : #S₁ + #S₁ᶜ = 2 ^ m :=
      (Finset.card_add_card_compl S₁).trans (by simp [Fintype.card_pi])
    have hd₀ : #S₀ - #S₁ ≤ #(S₀ \ S₁) := Finset.le_card_sdiff S₁ S₀
    have hd₁ : #S₁ - #S₀ ≤ #(S₁ \ S₀) := Finset.le_card_sdiff S₀ S₁
    by_cases hle₀ : 2 * #S₀ ≤ 2 ^ m
    · by_cases hle₁ : 2 * #S₁ ≤ 2 ^ m
      · have ih₀ := ih S₀ hle₀; have ih₁ := ih S₁ hle₁; omega
      · have ih₀ := ih S₀ hle₀; have ih₁ := ih S₁ᶜ (by omega)
        rw [edgeBoundaryFinset_compl] at ih₁; omega
    · have ih₀ := ih S₀ᶜ (by omega); rw [edgeBoundaryFinset_compl] at ih₀
      have ih₁ := ih S₁ (by omega); omega

/-- For every `n ≥ 1`, the `n`-dimensional hypercube graph `hypercubeGraph n` is a
`1`-edge-expander. -/
theorem isEdgeExpander_hypercubeGraph_one {n : ℕ} (hn : 1 ≤ n) :
    (hypercubeGraph n).IsEdgeExpander 1 := by
  rw [isEdgeExpander_iff]
  intro S _ hS2
  rw [one_mul]
  have hcard : Fintype.card (Fin n → Bool) = 2 ^ n := by simp
  exact_mod_cast card_le_card_edgeBoundaryFinset_hypercubeGraph hn S (hcard ▸ hS2)

/-- The `k`-th prefix-updated vertex between `u` and `v` in `{0, 1}^n`, agreeing with `v` on
coordinates `i < k` and with `u` on coordinates `i ≥ k`. -/
def hypercubeBitFixingVertex {n : ℕ} (u v : Fin n → Bool) (k : ℕ) : Fin n → Bool :=
  fun i ↦ if i.1 < k then v i else u i

/-- Definitional expansion of `SimpleGraph.hypercubeBitFixingVertex`. -/
theorem hypercubeBitFixingVertex_def {n : ℕ} (u v : Fin n → Bool) (k : ℕ) :
    hypercubeBitFixingVertex u v k = fun i ↦ if i.1 < k then v i else u i := rfl

@[simp, grind =]
theorem hypercubeBitFixingVertex_apply {n : ℕ} (u v : Fin n → Bool) (k : ℕ) (i : Fin n) :
    hypercubeBitFixingVertex u v k i = if i.1 < k then v i else u i := rfl

@[simp]
theorem hypercubeBitFixingVertex_zero {n : ℕ} (u v : Fin n → Bool) :
    hypercubeBitFixingVertex u v 0 = u := by ext i; simp

@[simp]
theorem hypercubeBitFixingVertex_self {n : ℕ} (u v : Fin n → Bool) :
    hypercubeBitFixingVertex u v n = v := by ext i; simp [i.2]

/-- If `u` and `v` agree at coordinate `k`, `hypercubeBitFixingVertex u v k` equals
`hypercubeBitFixingVertex u v (k + 1)`. -/
theorem hypercubeBitFixingVertex_succ_of_eq {n : ℕ} (u v : Fin n → Bool) {k : ℕ}
    (hk : k < n) (heq : u ⟨k, hk⟩ = v ⟨k, hk⟩) :
    hypercubeBitFixingVertex u v k = hypercubeBitFixingVertex u v (k + 1) := by
  ext ⟨i, hi⟩; simp only [hypercubeBitFixingVertex_apply]
  by_cases hik : i = k
  · subst hik; simp [heq]
  · simp [show (i < k) ↔ (i < k + 1) by omega]

/-- If `u` and `v` differ at coordinate `k`, `hypercubeBitFixingVertex u v k` and
`hypercubeBitFixingVertex u v (k + 1)` are adjacent in `hypercubeGraph n`. -/
theorem adj_hypercubeBitFixingVertex_succ {n : ℕ} (u v : Fin n → Bool)
    {k : ℕ} (hk : k < n) (hne : u ⟨k, hk⟩ ≠ v ⟨k, hk⟩) :
    (hypercubeGraph n).Adj
      (hypercubeBitFixingVertex u v k) (hypercubeBitFixingVertex u v (k + 1)) := by
  rw [hypercubeGraph_adj]
  refine ⟨⟨k, hk⟩, by simpa using hne, fun ⟨j, hj⟩ hjne ↦ ?_⟩
  have hjk : j ≠ k := fun h ↦ hjne (Fin.ext h)
  have hiff : (j < k) ↔ (j < k + 1) := by omega
  simp [hiff]

/-- Suffix bit-fixing walk in `hypercubeGraph n` from `hypercubeBitFixingVertex u v k` to `v`,
flipping differing coordinates in `k, …, n - 1`. -/
def hypercubeBitFixingWalkFrom {n : ℕ} (u v : Fin n → Bool) (k : ℕ) (hk : k ≤ n) :
    (hypercubeGraph n).Walk (hypercubeBitFixingVertex u v k) v :=
  if hlt : k < n then
    if heq : u ⟨k, hlt⟩ = v ⟨k, hlt⟩ then
      (hypercubeBitFixingWalkFrom u v (k + 1) hlt).copy
        (hypercubeBitFixingVertex_succ_of_eq u v hlt heq).symm rfl
    else
      Walk.cons (adj_hypercubeBitFixingVertex_succ u v hlt heq)
        (hypercubeBitFixingWalkFrom u v (k + 1) hlt)
  else
    Walk.nil.copy (by rw [show k = n by omega, hypercubeBitFixingVertex_self]) rfl
termination_by n - k
decreasing_by all_goals omega

private lemma length_hypercubeBitFixingWalkFrom {n : ℕ} (u v : Fin n → Bool) (k : ℕ)
    (hk : k ≤ n) :
    (hypercubeBitFixingWalkFrom u v k hk).length =
      #(univ.filter fun i : Fin n ↦ k ≤ i.1 ∧ u i ≠ v i) := by
  unfold hypercubeBitFixingWalkFrom
  split_ifs with hlt heq
  · rw [Walk.length_copy, length_hypercubeBitFixingWalkFrom u v (k + 1) hlt]
    congr 1; ext ⟨i, hi⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hik : i = k
    · subst hik; simp [heq]
    · simp [show (k ≤ i) ↔ (k + 1 ≤ i) by omega]
  · rw [Walk.length_cons, length_hypercubeBitFixingWalkFrom u v (k + 1) hlt]
    have hmem : (⟨k, hlt⟩ : Fin n) ∈ univ.filter (fun i : Fin n ↦ k ≤ i.1 ∧ u i ≠ v i) := by
      simp [heq]
    rw [← Finset.insert_erase hmem, Finset.card_insert_of_notMem (Finset.notMem_erase _ _)]
    refine congrArg (· + 1) (congrArg Finset.card ?_)
    ext ⟨i, hi⟩
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, Fin.ext_iff]
    have hiff : (k + 1 ≤ i) ↔ (i ≠ k ∧ k ≤ i) := by omega
    tauto
  · rw [Walk.length_copy, Walk.length_nil]; symm
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro ⟨i, hi⟩ _; simp only [not_and]; omega
termination_by n - k
decreasing_by all_goals omega

private lemma mem_edges_hypercubeBitFixingWalkFrom_iff {n : ℕ} (u v : Fin n → Bool) (k : ℕ)
    (hk : k ≤ n) (e : Sym2 (Fin n → Bool)) :
    e ∈ (hypercubeBitFixingWalkFrom u v k hk).edges ↔
      ∃ r : Fin n, k ≤ r.1 ∧ u r ≠ v r ∧
        e = s(hypercubeBitFixingVertex u v r.1, hypercubeBitFixingVertex u v (r.1 + 1)) := by
  unfold hypercubeBitFixingWalkFrom
  split_ifs with hlt heq
  · rw [Walk.edges_copy, mem_edges_hypercubeBitFixingWalkFrom_iff u v (k + 1) hlt e]
    refine ⟨fun ⟨r, hrk, hne, he⟩ ↦ ⟨r, by omega, hne, he⟩, fun ⟨r, hrk, hne, he⟩ ↦ ?_⟩
    have hrne : r.1 ≠ k := fun h ↦ hne (by
      have hfin : r = ⟨k, hlt⟩ := Fin.ext h
      rwa [hfin])
    exact ⟨r, by omega, hne, he⟩
  · rw [Walk.edges_cons, List.mem_cons, mem_edges_hypercubeBitFixingWalkFrom_iff u v (k + 1) hlt e]
    refine ⟨?_, fun ⟨r, hrk, hne, he⟩ ↦ ?_⟩
    · rintro (he | ⟨r, hrk, hne, he⟩)
      · exact ⟨⟨k, hlt⟩, le_rfl, heq, he⟩
      · exact ⟨r, by omega, hne, he⟩
    · rcases eq_or_lt_of_le hrk with hr_eq | hr_lt
      · exact Or.inl (by simpa [← hr_eq] using he)
      · exact Or.inr ⟨r, hr_lt, hne, he⟩
  · rw [Walk.edges_copy, Walk.edges_nil]
    simp only [List.not_mem_nil, false_iff, not_exists, not_and]
    intro r hrk _ _
    omega
termination_by n - k
decreasing_by all_goals omega

/-- The canonical dimension-ordered bit-fixing walk between `u` and `v` in `hypercubeGraph n`. -/
def hypercubeBitFixingWalk {n : ℕ} (u v : Fin n → Bool) : (hypercubeGraph n).Walk u v :=
  (hypercubeBitFixingWalkFrom u v 0 (Nat.zero_le n)).copy (hypercubeBitFixingVertex_zero u v) rfl

/-- Definitional expansion of `SimpleGraph.hypercubeBitFixingWalk`. -/
theorem hypercubeBitFixingWalk_def {n : ℕ} (u v : Fin n → Bool) :
    hypercubeBitFixingWalk u v =
      (hypercubeBitFixingWalkFrom u v 0 (Nat.zero_le n)).copy
        (hypercubeBitFixingVertex_zero u v) rfl :=
  rfl

@[simp]
theorem length_hypercubeBitFixingWalk {n : ℕ} (u v : Fin n → Bool) :
    (hypercubeBitFixingWalk u v).length = hammingDist u v := by
  rw [hypercubeBitFixingWalk_def, Walk.length_copy, length_hypercubeBitFixingWalkFrom]
  simp [hammingDist]

/-- The canonical dimension-ordered bit-fixing simple path between `u` and `v` in
`SimpleGraph.hypercubeGraph n`, flipping differing coordinates in increasing order `0, …, n - 1`. -/
def hypercubeBitFixingPath {n : ℕ} (u v : Fin n → Bool) : (hypercubeGraph n).Path u v :=
  ⟨hypercubeBitFixingWalk u v, (hypercubeBitFixingWalk u v).isPath_of_length_eq_dist
    ((length_hypercubeBitFixingWalk u v).trans (dist_hypercubeGraph u v).symm)⟩

/-- The underlying walk of `hypercubeBitFixingPath u v` is `hypercubeBitFixingWalk u v`. -/
theorem hypercubeBitFixingPath_def {n : ℕ} (u v : Fin n → Bool) :
    (hypercubeBitFixingPath u v).1 = hypercubeBitFixingWalk u v :=
  rfl

/-- Every bit-fixing simple path in `hypercubeGraph n` has exact hop length `hammingDist u v`. -/
@[simp, grind =]
theorem length_hypercubeBitFixingPath {n : ℕ} (u v : Fin n → Bool) :
    (hypercubeBitFixingPath u v).1.length = hammingDist u v :=
  length_hypercubeBitFixingWalk u v

/-- Every bit-fixing simple path in `hypercubeGraph n` has hop length at most `n`. -/
theorem length_hypercubeBitFixingPath_le {n : ℕ} (u v : Fin n → Bool) :
    (hypercubeBitFixingPath u v).1.length ≤ n := by
  simpa using hammingDist_le_card_fintype (x := u) (y := v)

@[simp]
theorem hypercubeBitFixingPath_self {n : ℕ} (u : Fin n → Bool) :
    hypercubeBitFixingPath u u = Path.nil :=
  (hypercubeBitFixingPath u u).loop_eq

/-- Exact edge-membership characterization for `SimpleGraph.hypercubeBitFixingPath`. -/
theorem mem_edges_hypercubeBitFixingPath_iff {n : ℕ} (u v : Fin n → Bool)
    (e : Sym2 (Fin n → Bool)) :
    e ∈ (hypercubeBitFixingPath u v).1.edges ↔
      ∃ r : Fin n, u r ≠ v r ∧
        e = s(hypercubeBitFixingVertex u v r.1, hypercubeBitFixingVertex u v (r.1 + 1)) := by
  rw [hypercubeBitFixingPath_def, hypercubeBitFixingWalk_def, Walk.edges_copy,
    mem_edges_hypercubeBitFixingWalkFrom_iff]
  simp

private lemma mem_edges_hypercubeBitFixingPath_update_iff {n : ℕ} (x : Fin n → Bool)
    (r₀ : Fin n) (u v : Fin n → Bool) :
    s(x, Function.update x r₀ (!x r₀)) ∈ (hypercubeBitFixingPath u v).1.edges ↔
      (∀ i : Fin n, i < r₀ → v i = x i) ∧
        (∀ i : Fin n, r₀ < i → u i = x i) ∧
        u r₀ ≠ v r₀ := by
  rw [mem_edges_hypercubeBitFixingPath_iff]
  let y : Fin n → Bool := Function.update x r₀ (!x r₀)
  change (∃ r : Fin n, u r ≠ v r ∧
      s(x, y) = s(hypercubeBitFixingVertex u v r.1, hypercubeBitFixingVertex u v (r.1 + 1))) ↔ _
  constructor
  · rintro ⟨r, hur, hEq⟩
    let a := hypercubeBitFixingVertex u v r.1
    let b := hypercubeBitFixingVertex u v (r.1 + 1)
    have hxy_ab : (x = a ∧ y = b) ∨ (x = b ∧ y = a) := Sym2.eq_iff.mp hEq
    have hrr₀ : r = r₀ := by
      by_contra hne
      have hxy_r : x r = y r := by simp [y, Function.update_of_ne hne]
      have har : a r = u r := by simp [a]
      have hbr : b r = v r := by simp [b]
      rcases hxy_ab with ⟨rfl, h2⟩ | ⟨rfl, h2⟩
      · exact hur (har.symm.trans (hxy_r.trans (congrFun h2 r |>.trans hbr)))
      · exact hur (har.symm.trans ((congrFun h2 r).symm.trans (hxy_r.symm.trans hbr)))
    subst hrr₀
    refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_, hur⟩
    · have hai : a i = v i := by simp [a, show i.1 < r.1 from hi]
      have hbi : b i = v i := by have hlt : i.1 < r.1 := hi; simp [b, show i.1 < r.1 + 1 by omega]
      rcases hxy_ab with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp_all
    · have hai : a i = u i := by
        have hgt : r.1 < i.1 := hi; simp [a, show ¬ (i.1 < r.1) by omega]
      have hbi : b i = u i := by
        have hgt : r.1 < i.1 := hi; simp [b, show ¬ (i.1 < r.1 + 1) by omega]
      rcases hxy_ab with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp_all
  · rintro ⟨hv_lt, hu_gt, hur₀⟩
    refine ⟨r₀, hur₀, ?_⟩
    have hmk : ∀ (k : ℕ) (b₀ : Bool), (k = r₀.1 ∨ k = r₀.1 + 1) →
        (if r₀.1 < k then v r₀ else u r₀) = b₀ →
        Function.update x r₀ b₀ = hypercubeBitFixingVertex u v k :=
      fun k b₀ hk hb₀ ↦ funext fun i ↦ by
        rcases lt_trichotomy i r₀ with hlt | rfl | hgt
        · have hlt' : i.1 < r₀.1 := hlt
          simp [Function.update_of_ne hlt.ne, show i.1 < k by omega, hv_lt i hlt]
        · simpa using hb₀.symm
        · have hgt' : r₀.1 < i.1 := hgt
          simp [Function.update_of_ne hgt.ne', show ¬ (i.1 < k) by omega, hu_gt i hgt]
    have hcases : (u r₀ = x r₀ ∧ v r₀ = !x r₀) ∨ (u r₀ = !x r₀ ∧ v r₀ = x r₀) := by
      cases hu : u r₀ <;> cases hv : v r₀ <;> cases hx : x r₀ <;> simp_all
    rcases hcases with ⟨hu0, hv0⟩ | ⟨hu0, hv0⟩
    · exact Sym2.eq_iff.mpr (Or.inl
        ⟨by simpa using hmk r₀.1 (x r₀) (Or.inl rfl) (by simp [hu0]),
         hmk (r₀.1 + 1) (!x r₀) (Or.inr rfl) (by simp [hv0])⟩)
    · exact Sym2.eq_iff.mpr (Or.inr
        ⟨by simpa using hmk (r₀.1 + 1) (x r₀) (Or.inr rfl) (by simp [hv0]),
         hmk r₀.1 (!x r₀) (Or.inl rfl) (by simp [hu0])⟩)

/-- **Exact Uniform All-Pairs Edge Congestion of Hypercube Bit-Fixing Routing**: for every `n : ℕ`
and every edge `e ∈ (hypercubeGraph n).edgeFinset`, exactly `2 ^ n` of the `4 ^ n` ordered vertex
pairs `(u, v)` traverse `e` along `hypercubeBitFixingPath u v`. -/
theorem sum_allPairs_count_edges_hypercubeBitFixingPath {n : ℕ} {e : Sym2 (Fin n → Bool)}
    (he : e ∈ (hypercubeGraph n).edgeFinset) :
    (∑ u : Fin n → Bool, ∑ v : Fin n → Bool, (hypercubeBitFixingPath u v).1.edges.count e) =
      2 ^ n := by
  have hcount_ite : ∀ u v : Fin n → Bool,
      (hypercubeBitFixingPath u v).1.edges.count e =
        if e ∈ (hypercubeBitFixingPath u v).1.edges then 1 else 0 := fun u v ↦ by
    split_ifs with hmem
    · exact le_antisymm ((hypercubeBitFixingPath u v).2.isTrail.count_edges_le_one e)
        (List.count_pos_iff.mpr hmem)
    · exact List.count_eq_zero.mpr hmem
  simp_rw [hcount_ite]
  rw [← Fintype.sum_prod_type (fun p : (Fin n → Bool) × (Fin n → Bool) ↦
    if e ∈ (hypercubeBitFixingPath p.1 p.2).1.edges then 1 else 0), ← Finset.card_filter]
  induction e using Sym2.inductionOn with
  | _ x y =>
    have hadj : (hypercubeGraph n).Adj x y := by simpa using he
    obtain ⟨r₀, rfl⟩ := hypercubeGraph_adj_iff_exists_update_not.mp hadj
    let φ : (Fin n → Bool) → (Fin n → Bool) × (Fin n → Bool) := fun w ↦
      (fun i ↦ if r₀ < i then x i else w i,
       fun i ↦ if i < r₀ then x i else if i = r₀ then !w i else w i)
    have hbij : #(univ.filter fun p : (Fin n → Bool) × (Fin n → Bool) ↦
          s(x, Function.update x r₀ (!x r₀)) ∈ (hypercubeBitFixingPath p.1 p.2).1.edges) =
        #(Finset.univ : Finset (Fin n → Bool)) := by
      symm
      refine Finset.card_bij (fun w _ ↦ φ w) ?_ ?_ ?_
      · intro w _
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, (mem_edges_hypercubeBitFixingPath_update_iff x r₀ _ _).mpr ?_⟩
        refine ⟨fun i hi ↦ by simp [φ, hi], fun i hi ↦ by simp [φ, hi], ?_⟩
        simp [φ]
      · intro w₁ _ w₂ _ hEq
        have h1 := congrArg Prod.fst hEq
        have h2 := congrArg Prod.snd hEq
        ext i
        by_cases hgt : r₀ < i
        · have hv := congrFun h2 i
          have hnot_lt : ¬ (i < r₀) := not_lt_of_gt hgt
          have hne : i ≠ r₀ := hgt.ne'
          simpa [φ, hnot_lt, hne] using hv
        · have hu := congrFun h1 i
          simpa [φ, hgt] using hu
      · rintro ⟨u, v⟩ hp
        obtain ⟨hv_lt, hu_gt, hur₀⟩ :=
          (mem_edges_hypercubeBitFixingPath_update_iff x r₀ u v).mp (Finset.mem_filter.mp hp).2
        let w : Fin n → Bool := fun i ↦ if r₀ < i then v i else u i
        refine ⟨w, Finset.mem_univ w, Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)⟩
        · by_cases hgt : r₀ < i
          · simp [φ, hgt, hu_gt i hgt]
          · simp [φ, w, hgt]
        · rcases lt_trichotomy i r₀ with hlt | hik | hgt
          · simp [φ, hlt, hv_lt i hlt]
          · subst hik
            cases hu : u i <;> cases hv : v i <;> simp_all [φ, w]
          · simp [φ, w, not_lt_of_gt hgt, hgt.ne', hgt]
    rw [hbij, Finset.card_univ]
    simp

/-- **$Q_3$ Benchmark Witness**: the `3`-dimensional hypercube `hypercubeGraph 3` is non-complete,
`3`-regular, and a `1`-edge-expander, and dimension-ordered bit-fixing simple paths route all `64`
ordered vertex pairs with hop length at most `3` and exact uniform edge load `8` on all `12` edges
of `Q_3`. -/
theorem hypercubeGraph_three_benchmark :
    hypercubeGraph 3 ≠ ⊤ ∧
      (hypercubeGraph 3).IsRegularOfDegree 3 ∧
      (hypercubeGraph 3).IsEdgeExpander 1 ∧
      (∀ u v : Fin 3 → Bool, (hypercubeBitFixingPath u v).1.length ≤ 3) ∧
      ∀ e ∈ (hypercubeGraph 3).edgeFinset,
        (∑ u : Fin 3 → Bool, ∑ v : Fin 3 → Bool,
          (hypercubeBitFixingPath u v).1.edges.count e) = 8 :=
  ⟨hypercubeGraph_ne_top (by decide),
   isRegularOfDegree_hypercubeGraph 3,
   isEdgeExpander_hypercubeGraph_one (by decide),
   length_hypercubeBitFixingPath_le,
   fun _ he ↦ (sum_allPairs_count_edges_hypercubeBitFixingPath he).trans (by norm_num)⟩

end HypercubeRouting

/-! ### 4. Large-Expansion Sharpness Counterexample for Partial-Matching Congestion -/

section LargeExpansionSharpness

private lemma exists_mem_edgeFinset_count_pos_of_ne {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V} (hne : u ≠ v) (W : G.Walk u v) :
    ∃ e ∈ G.edgeFinset, 1 ≤ W.edges.count e := by
  cases W with
  | nil => exact (hne rfl).elim
  | @cons _ b _ hadj q =>
    refine ⟨s(u, b), G.mem_edgeFinset.mpr hadj, ?_⟩
    rw [Walk.edges_cons, List.count_cons_self]
    omega

/-- **Large-Expansion Sharpness Counterexample**: for every `C > 0`, there exists `N₀ ≥ 2` such that
for every `n ≥ N₀`, the complete graph `⊤ : SimpleGraph (Fin n)` is an `(n / 2)`-edge-expander with
`0 < (n : ℝ) / 2`, yet no nonempty partial matching `M` on `Fin n` and `1 ≤ k` admits `k` simple
paths per pair in `M` with total integral edge congestion at most
`C * (Real.log n) ^ 2 / ((n : ℝ) / 2)`. -/
theorem exists_nat_not_partialMatching_paths_edgeLoad_le_div_half_card
    {C : ℝ} (hC : 0 < C) :
    ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ ⦃n : ℕ⦄, N₀ ≤ n →
      (⊤ : SimpleGraph (Fin n)).IsEdgeExpander ((n : ℝ) / 2) ∧
      0 < (n : ℝ) / 2 ∧
      ∀ {M : Finset (Fin n × Fin n)}, IsPartialMatching M → M.Nonempty →
        ∀ {k : ℕ}, 1 ≤ k →
          ¬ ∃ P : (p : M) → Fin k → (⊤ : SimpleGraph (Fin n)).Path p.1.1 p.1.2,
            ∀ e ∈ (⊤ : SimpleGraph (Fin n)).edgeFinset,
              ((∑ p : M, ∑ j : Fin k, (P p j).1.edges.count e : ℕ) : ℝ) ≤
                C * (Real.log (n : ℝ)) ^ 2 / ((n : ℝ) / 2) := by
  refine ⟨max 2 (⌈288 * C ^ 3⌉₊ + 1), le_max_left _ _, fun n hn ↦ ?_⟩
  have hn2 : 2 ≤ n := (le_max_left _ _).trans hn
  have hn_ceil : ⌈288 * C ^ 3⌉₊ + 1 ≤ n := (le_max_right _ _).trans hn
  have hn_real2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hCn : 288 * C ^ 3 < (n : ℝ) := by
    have hle1 : 288 * C ^ 3 ≤ (⌈288 * C ^ 3⌉₊ : ℝ) := Nat.le_ceil _
    have hle2 : (⌈288 * C ^ 3⌉₊ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn_ceil
    linarith
  refine ⟨by simpa using isEdgeExpander_top (V := Fin n) (by simpa using hn2), by positivity, ?_⟩
  intro M hM hne k hk ⟨P, hP⟩
  let u : ℝ := Real.log (n : ℝ)
  have hu_nn : 0 ≤ u := Real.log_nonneg (by linarith)
  have hu3_le : u ^ 3 ≤ 6 * (n : ℝ) := by
    have hsum := Real.sum_le_exp_of_nonneg hu_nn 4
    rw [show u = Real.log (n : ℝ) from rfl, Real.exp_log hn_pos] at hsum
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hsum
    norm_num at hsum
    nlinarith [sq_nonneg u]
  have hu6_le : u ^ 6 ≤ 36 * (n : ℝ) ^ 2 := by
    have hsq : (u ^ 3) ^ 2 ≤ (6 * (n : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (pow_nonneg hu_nn 3) hu3_le 2
    linarith [show (u ^ 3) ^ 2 = u ^ 6 by ring, show (6 * (n : ℝ)) ^ 2 = 36 * (n : ℝ) ^ 2 by ring]
  have hcube_lt : (2 * C * u ^ 2) ^ 3 < (n : ℝ) ^ 3 := by
    calc
      (2 * C * u ^ 2) ^ 3
        = 8 * C ^ 3 * u ^ 6 := by ring
      _ ≤ 8 * C ^ 3 * (36 * (n : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hu6_le (by positivity)
      _ = (288 * C ^ 3) * (n : ℝ) ^ 2 := by ring
      _ < (n : ℝ) * (n : ℝ) ^ 2 := mul_lt_mul_of_pos_right hCn (by positivity)
      _ = (n : ℝ) ^ 3 := by ring
  have h2Cu2_lt : 2 * C * u ^ 2 < (n : ℝ) := by
    by_contra hge
    push Not at hge
    exact not_le_of_gt hcube_lt (pow_le_pow_left₀ hn_pos.le hge 3)
  have hbound_lt_one : C * u ^ 2 / ((n : ℝ) / 2) < 1 := by
    rw [show C * u ^ 2 / ((n : ℝ) / 2) = 2 * C * u ^ 2 / (n : ℝ) by ring]
    exact (div_lt_one hn_pos).mpr h2Cu2_lt
  obtain ⟨p₀_val, hp₀_mem⟩ := hne
  let p₀ : M := ⟨p₀_val, hp₀_mem⟩
  let j₀ : Fin k := ⟨0, hk⟩
  have hp₀_ne : p₀.1.1 ≠ p₀.1.2 := ((isPartialMatching_iff_pairwise_disjoint M).mp hM).1 p₀.1 p₀.2
  obtain ⟨e₀, he₀_edge, he₀_cnt⟩ := exists_mem_edgeFinset_count_pos_of_ne hp₀_ne (P p₀ j₀).1
  have hcnt_tot : 1 ≤ ∑ p : M, ∑ j : Fin k, (P p j).1.edges.count e₀ := by
    have hj : (P p₀ j₀).1.edges.count e₀ ≤ ∑ j : Fin k, (P p₀ j).1.edges.count e₀ :=
      Finset.single_le_sum (f := fun j : Fin k ↦ (P p₀ j).1.edges.count e₀)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j₀)
    have hp : (∑ j : Fin k, (P p₀ j).1.edges.count e₀) ≤
        ∑ p : M, ∑ j : Fin k, (P p j).1.edges.count e₀ :=
      Finset.single_le_sum (f := fun p : M ↦ ∑ j : Fin k, (P p j).1.edges.count e₀)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ p₀)
    exact he₀_cnt.trans (hj.trans hp)
  have hload_ge_one : (1 : ℝ) ≤ ((∑ p : M, ∑ j : Fin k, (P p j).1.edges.count e₀ : ℕ) : ℝ) := by
    exact_mod_cast hcnt_tot
  linarith [hP e₀ he₀_edge]

end LargeExpansionSharpness

end SimpleGraph
