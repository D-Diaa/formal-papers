module

public import PaperLib.Combinatorics.Hypergraph.CopyPacking
public import PaperLib.Combinatorics.Hypergraph.Uniform
public import PaperLib.Optimization.IntegerProgramming.Farkas

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Fractional Matchings, Strong LP Duality, $d$-Degrees, and Threshold Hypergraphs

This module develops fractional matchings, fractional vertex covers, strong linear-programming
duality, minimum $d$-degrees, maximum pair codegrees, link hypergraphs, and vertex-weighted
threshold hypergraphs on `TauCeti.UniformHypergraph`.

## Main declarations

- `TauCeti.UniformHypergraph.IsMatching`, `TauCeti.UniformHypergraph.matchingVerts`,
  `TauCeti.UniformHypergraph.IsPerfectMatching`, `TauCeti.UniformHypergraph.matchingNum`:
  edge matchings, covered vertices, perfect matchings, and maximum matching size $\nu(H)$.
- `TauCeti.UniformHypergraph.IsVertexCover`, `TauCeti.UniformHypergraph.vertexCoverNum`:
  finite vertex covers and minimum vertex-cover size $\tau(H)$.
- `TauCeti.UniformHypergraph.IsFracMatching`, `TauCeti.UniformHypergraph.fracMatchingSize`,
  `TauCeti.UniformHypergraph.IsPerfectFracMatching`,
  `TauCeti.UniformHypergraph.fracMatchingNum`: fractional matchings, perfect fractional matchings,
  and maximum fractional matching size $\nu^*(H)$.
- `TauCeti.UniformHypergraph.IsFracVertexCover`, `TauCeti.UniformHypergraph.fracVertexCoverSize`,
  `TauCeti.UniformHypergraph.fracVertexCoverNum`: fractional vertex covers and minimum fractional
  vertex-cover weight $\tau^*(H)$.
- `TauCeti.UniformHypergraph.matchingNum_le_fracMatchingNum`,
  `TauCeti.UniformHypergraph.fracMatchingNum_eq_fracVertexCoverNum`,
  `TauCeti.UniformHypergraph.fracVertexCoverNum_le_vertexCoverNum`: strong linear-programming
  duality chain $\nu(H) \le \nu^*(H) = \tau^*(H) \le \tau(H)$.
- `TauCeti.UniformHypergraph.minDDegree`, `TauCeti.UniformHypergraph.maxPairCodegree`,
  `TauCeti.UniformHypergraph.linkHypergraph`, `TauCeti.UniformHypergraph.thresholdHypergraph`:
  minimum $d$-degree $\delta_d(H)$, downward degree-density monotonicity, maximum pair codegree
  $\Delta_2(H)$, neighborhood link $(k - |L|)$-hypergraph $H(L)$, and threshold hypergraph $H_w$.
-/

@[expose] public section

open Finset
open scoped Matrix

namespace TauCeti.UniformHypergraph

private lemma continuous_sum_finset {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert i t hit ih =>
      simp_rw [Finset.sum_insert hit]
      exact (hf i (mem_insert_self i t)).add
        (ih fun j hj ↦ hf j (mem_insert_of_mem hj))

/-! ### 1. Integral matchings and vertex covers -/

section IntegralMatchings

variable {k : ℕ} {V : Type*}

/-- A finset of hyperedges `M` is an edge matching in `H` if `M ⊆ H.edges` and distinct hyperedges
in `M` are disjoint. -/
def IsMatching (H : UniformHypergraph k V) (M : Finset (Finset V)) : Prop :=
  M ⊆ H.edges ∧ (M : Set (Finset V)).PairwiseDisjoint id

/-- Definitional unfolding of `IsMatching`. -/
lemma isMatching_def (H : UniformHypergraph k V) (M : Finset (Finset V)) :
    H.IsMatching M ↔ M ⊆ H.edges ∧ (M : Set (Finset V)).PairwiseDisjoint id := Iff.rfl

/-- The empty edge set is always a matching. -/
@[simp]
theorem isMatching_empty (H : UniformHypergraph k V) : H.IsMatching ∅ :=
  ⟨empty_subset _, by simp⟩

/-- The set of vertices covered by an edge family `M`. -/
def matchingVerts [DecidableEq V] (M : Finset (Finset V)) : Finset V :=
  M.biUnion id

/-- Definitional unfolding of `matchingVerts`. -/
lemma matchingVerts_def [DecidableEq V] (M : Finset (Finset V)) :
    matchingVerts M = M.biUnion id := rfl

@[simp]
theorem mem_matchingVerts_iff [DecidableEq V] {M : Finset (Finset V)} {v : V} :
    v ∈ matchingVerts M ↔ ∃ e ∈ M, v ∈ e := by
  simp [matchingVerts_def]

@[simp]
theorem matchingVerts_empty [DecidableEq V] : matchingVerts (∅ : Finset (Finset V)) = ∅ := by
  simp [matchingVerts_def]

/-- In a `k`-uniform hypergraph, a matching `M` covers exactly `#M * k` vertices. -/
theorem IsMatching.card_matchingVerts [DecidableEq V] {H : UniformHypergraph k V}
    {M : Finset (Finset V)} (hM : H.IsMatching M) :
    #(matchingVerts M) = #M * k := by
  rw [matchingVerts_def, card_biUnion hM.2]
  have hcard : ∀ e ∈ M, #(id e) = k := fun e he ↦ H.edge_card e (hM.1 he)
  rw [sum_congr rfl hcard, sum_const, smul_eq_mul]

/-- In a `k`-uniform hypergraph (`1 ≤ k`) on a finite type `V`, any matching has size at most
`|V| / k`. -/
theorem IsMatching.card_le_div [Fintype V] {H : UniformHypergraph k V}
    {M : Finset (Finset V)} (hk : 1 ≤ k) (hM : H.IsMatching M) :
    #M ≤ Fintype.card V / k := by
  classical
  have hle : #(matchingVerts M) ≤ Fintype.card V := card_le_univ _
  rw [hM.card_matchingVerts] at hle
  exact (Nat.le_div_iff_mul_le hk).mpr hle

/-- A matching `M` in `H` is perfect if every vertex of `V` is covered by `M`. -/
def IsPerfectMatching [Fintype V] [DecidableEq V] (H : UniformHypergraph k V)
    (M : Finset (Finset V)) : Prop :=
  H.IsMatching M ∧ matchingVerts M = univ

/-- Definitional unfolding of `IsPerfectMatching`. -/
lemma isPerfectMatching_def [Fintype V] [DecidableEq V] (H : UniformHypergraph k V)
    (M : Finset (Finset V)) :
    H.IsPerfectMatching M ↔ H.IsMatching M ∧ matchingVerts M = univ := Iff.rfl

/-- Characterization of perfect matchings by matching cardinality `#M * k = |V|`. -/
theorem isPerfectMatching_iff_card_mul_eq [Fintype V] [DecidableEq V]
    {H : UniformHypergraph k V} {M : Finset (Finset V)} :
    H.IsPerfectMatching M ↔ H.IsMatching M ∧ #M * k = Fintype.card V := by
  rw [isPerfectMatching_def]
  refine and_congr_right fun hM ↦ ?_
  rw [← hM.card_matchingVerts, ← card_univ]
  exact ⟨fun h ↦ congrArg card h, fun h ↦ eq_of_subset_of_card_le (subset_univ _) h.ge⟩

/-- Maximum matching size $\nu(H)$ of a uniform hypergraph `H`. -/
noncomputable def matchingNum (H : UniformHypergraph k V) : ℕ := by
  classical
  exact ((H.edges.powerset.filter H.IsMatching).image card).max'
    (Nonempty.image ⟨∅, mem_filter.mpr ⟨empty_mem_powerset _, H.isMatching_empty⟩⟩ _)

/-- Every matching in `H` has cardinality at most `H.matchingNum`. -/
theorem IsMatching.card_le_matchingNum {H : UniformHypergraph k V} {M : Finset (Finset V)}
    (hM : H.IsMatching M) : #M ≤ H.matchingNum := by
  classical
  unfold matchingNum
  exact le_max' _ _ (mem_image_of_mem card (mem_filter.mpr ⟨mem_powerset.mpr hM.1, hM⟩))

/-- `H` contains a matching attaining `H.matchingNum`. -/
theorem exists_isMatching_card_eq_matchingNum (H : UniformHypergraph k V) :
    ∃ M : Finset (Finset V), H.IsMatching M ∧ #M = H.matchingNum := by
  classical
  have hmem := max'_mem ((H.edges.powerset.filter H.IsMatching).image card)
    (Nonempty.image ⟨∅, mem_filter.mpr ⟨empty_mem_powerset _, H.isMatching_empty⟩⟩ _)
  rcases mem_image.mp hmem with ⟨M, hMf, hEq⟩
  exact ⟨M, (mem_filter.mp hMf).2, hEq⟩

/-- `s ≤ H.matchingNum` if and only if `H` has a matching of size at least `s`. -/
theorem le_matchingNum_iff {H : UniformHypergraph k V} {s : ℕ} :
    s ≤ H.matchingNum ↔ ∃ M : Finset (Finset V), H.IsMatching M ∧ s ≤ #M := by
  refine ⟨fun hs ↦ ?_, fun ⟨M, hM, hs⟩ ↦ hs.trans hM.card_le_matchingNum⟩
  rcases H.exists_isMatching_card_eq_matchingNum with ⟨M, hM, hEq⟩
  exact ⟨M, hM, hEq ▸ hs⟩

/-- When `k ∣ |V|` and `1 ≤ k`, `H` has a perfect matching if and only if
`|V| / k ≤ H.matchingNum`. -/
theorem exists_isPerfectMatching_iff_div_le_matchingNum [Fintype V] [DecidableEq V]
    {H : UniformHypergraph k V} (hk : 1 ≤ k) (hdvd : k ∣ Fintype.card V) :
    (∃ M, H.IsPerfectMatching M) ↔ Fintype.card V / k ≤ H.matchingNum := by
  rw [le_matchingNum_iff]
  refine ⟨fun ⟨M, hM⟩ ↦ ?_, fun ⟨M, hM, hle⟩ ↦ ?_⟩
  · rw [isPerfectMatching_iff_card_mul_eq] at hM
    exact ⟨M, hM.1, by rw [← hM.2, Nat.mul_div_cancel _ (by omega)]⟩
  · have hle' := hM.card_le_div hk
    have hEq : #M = Fintype.card V / k := le_antisymm hle' hle
    refine ⟨M, isPerfectMatching_iff_card_mul_eq.mpr ⟨hM, ?_⟩⟩
    rw [hEq, Nat.div_mul_cancel hdvd]

/-- A finite subset `T : Finset V` is a vertex cover (transversal) of `H` if every edge of `H`
meets `T`. -/
def IsVertexCover [DecidableEq V] (H : UniformHypergraph k V) (T : Finset V) : Prop :=
  ∀ e ∈ H.edges, (e ∩ T).Nonempty

/-- Definitional unfolding of `IsVertexCover`. -/
lemma isVertexCover_def [DecidableEq V] (H : UniformHypergraph k V) (T : Finset V) :
    H.IsVertexCover T ↔ ∀ e ∈ H.edges, (e ∩ T).Nonempty := Iff.rfl

/-- For `1 ≤ k`, the full vertex finset `univ` is a vertex cover of `H`. -/
theorem isVertexCover_univ [Fintype V] [DecidableEq V] (H : UniformHypergraph k V) (hk : 1 ≤ k) :
    H.IsVertexCover univ := fun e he ↦ by
  rw [inter_univ]
  exact card_pos.mp (by rw [H.edge_card e he]; omega)

/-- Minimum vertex-cover cardinality $\tau(H)$ on a finite vertex type `V` (`0` if no vertex cover
exists). -/
noncomputable def vertexCoverNum [DecidableEq V] (H : UniformHypergraph k V) : ℕ :=
  sInf {n : ℕ | ∃ T : Finset V, H.IsVertexCover T ∧ #T = n}

/-- Every vertex cover of `H` has cardinality at least `H.vertexCoverNum`. -/
theorem IsVertexCover.vertexCoverNum_le [DecidableEq V]
    {H : UniformHypergraph k V} {T : Finset V} (hT : H.IsVertexCover T) :
    H.vertexCoverNum ≤ #T :=
  Nat.sInf_le ⟨T, hT, rfl⟩

/-- For `1 ≤ k`, `H` admits a finite vertex cover of size `H.vertexCoverNum`. -/
theorem exists_isVertexCover_card_eq [DecidableEq V] (H : UniformHypergraph k V)
    (hk : 1 ≤ k) : ∃ T : Finset V, H.IsVertexCover T ∧ #T = H.vertexCoverNum := by
  have hcov : H.IsVertexCover (H.edges.biUnion id) := fun e he ↦ by
    rcases card_pos.mp (by rw [H.edge_card e he]; omega) with ⟨v, hve⟩
    exact ⟨v, mem_inter.mpr ⟨hve, mem_biUnion.mpr ⟨e, he, hve⟩⟩⟩
  rcases Nat.sInf_mem (s := {n : ℕ | ∃ T : Finset V, H.IsVertexCover T ∧ #T = n})
    ⟨#(H.edges.biUnion id), H.edges.biUnion id, hcov, rfl⟩ with ⟨T, hT, hEq⟩
  exact ⟨T, hT, hEq⟩

end IntegralMatchings

/-! ### 2. Fractional matchings, fractional vertex covers, and strong LP duality -/

section FractionalDuality

variable {k : ℕ} {V : Type*}

/-- A fractional matching on `H` is an edge weight `w : Finset V → ℝ` taking values in `[0, 1]` on
`H.edges` such that at every vertex `v`, the sum of weights of incident edges is at most `1`. -/
def IsFracMatching [DecidableEq V] (H : UniformHypergraph k V) (w : Finset V → ℝ) : Prop :=
  (∀ e ∈ H.edges, 0 ≤ w e ∧ w e ≤ 1) ∧ ∀ v : V, ∑ e ∈ H.incEdges v, w e ≤ 1

/-- Definitional unfolding of `IsFracMatching`. -/
lemma isFracMatching_def [DecidableEq V] (H : UniformHypergraph k V) (w : Finset V → ℝ) :
    H.IsFracMatching w ↔
      (∀ e ∈ H.edges, 0 ≤ w e ∧ w e ≤ 1) ∧ ∀ v : V, ∑ e ∈ H.incEdges v, w e ≤ 1 := Iff.rfl

/-- Total size $\sum_{e \in E(H)} w(e)$ of a fractional matching `w`. -/
def fracMatchingSize (H : UniformHypergraph k V) (w : Finset V → ℝ) : ℝ :=
  ∑ e ∈ H.edges, w e

/-- Definitional unfolding of `fracMatchingSize`. -/
lemma fracMatchingSize_def (H : UniformHypergraph k V) (w : Finset V → ℝ) :
    H.fracMatchingSize w = ∑ e ∈ H.edges, w e := rfl

/-- The identically zero weight is always a fractional matching of size `0`. -/
theorem isFracMatching_zero [DecidableEq V] (H : UniformHypergraph k V) :
    H.IsFracMatching (fun _ ↦ 0) :=
  ⟨fun _ _ ↦ ⟨le_rfl, zero_le_one⟩, fun _ ↦ by simp⟩

@[simp]
theorem fracMatchingSize_zero (H : UniformHypergraph k V) :
    H.fracMatchingSize (fun _ ↦ 0) = 0 := by
  simp [fracMatchingSize_def]

/-- Every fractional matching has nonnegative size. -/
theorem IsFracMatching.fracMatchingSize_nonneg [DecidableEq V] {H : UniformHypergraph k V}
    {w : Finset V → ℝ} (hw : H.IsFracMatching w) : 0 ≤ H.fracMatchingSize w :=
  sum_nonneg fun e he ↦ (hw.1 e he).1

/-- Double-counting vertex-edge incidences for edge weights:
`k * ∑_{e ∈ E(H)} w(e) = ∑_{v ∈ V} ∑_{e ∈ incEdges(v)} w(e)`. -/
theorem mul_fracMatchingSize_eq_sum_incEdges [Fintype V] [DecidableEq V]
    (H : UniformHypergraph k V) (w : Finset V → ℝ) :
    (k : ℝ) * H.fracMatchingSize w = ∑ v : V, ∑ e ∈ H.incEdges v, w e := by
  rw [fracMatchingSize_def, mul_sum]
  have hlhs : (∑ e ∈ H.edges, (k : ℝ) * w e) =
      ∑ e ∈ H.edges, ∑ v : V, if v ∈ e then w e else 0 := by
    refine sum_congr rfl fun e he ↦ ?_
    rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, H.edge_card e he]
  rw [hlhs, sum_comm]
  refine sum_congr rfl fun v _ ↦ ?_
  rw [incEdges_def, sum_filter]

/-- For `1 ≤ k`, every fractional matching on a finite type `V` has size at most `|V| / k`. -/
theorem IsFracMatching.fracMatchingSize_le_div [Fintype V] [DecidableEq V]
    {H : UniformHypergraph k V} {w : Finset V → ℝ} (hk : 1 ≤ k) (hw : H.IsFracMatching w) :
    H.fracMatchingSize w ≤ (Fintype.card V : ℝ) / (k : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  rw [le_div_iff₀ hk_pos, mul_comm, H.mul_fracMatchingSize_eq_sum_incEdges w]
  calc ∑ v : V, ∑ e ∈ H.incEdges v, w e
      ≤ ∑ _v : V, (1 : ℝ) := sum_le_sum fun v _ ↦ hw.2 v
    _ = (Fintype.card V : ℝ) := by simp

/-- A fractional matching `w` is perfect if every vertex has incident weight sum equal to `1`. -/
def IsPerfectFracMatching [DecidableEq V] (H : UniformHypergraph k V) (w : Finset V → ℝ) : Prop :=
  H.IsFracMatching w ∧ ∀ v : V, ∑ e ∈ H.incEdges v, w e = 1

/-- Definitional unfolding of `IsPerfectFracMatching`. -/
lemma isPerfectFracMatching_def [DecidableEq V] (H : UniformHypergraph k V) (w : Finset V → ℝ) :
    H.IsPerfectFracMatching w ↔ H.IsFracMatching w ∧ ∀ v : V, ∑ e ∈ H.incEdges v, w e = 1 :=
  Iff.rfl

/-- For `1 ≤ k`, a fractional matching `w` on `H` is perfect if and only if its size equals
`|V| / k`. -/
theorem isPerfectFracMatching_iff_fracMatchingSize_eq [Fintype V] [DecidableEq V]
    {H : UniformHypergraph k V} {w : Finset V → ℝ} (hk : 1 ≤ k) (hw : H.IsFracMatching w) :
    H.IsPerfectFracMatching w ↔ H.fracMatchingSize w = (Fintype.card V : ℝ) / (k : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  rw [isPerfectFracMatching_def, and_iff_right hw, eq_div_iff hk_pos.ne', mul_comm,
    H.mul_fracMatchingSize_eq_sum_incEdges w]
  refine ⟨fun hall ↦ ?_, fun hsum v ↦ ?_⟩
  · have hsum1 : ∑ v : V, ∑ e ∈ H.incEdges v, w e = ∑ _v : V, (1 : ℝ) :=
      sum_congr rfl fun v _ ↦ hall v
    rw [hsum1, sum_const, card_univ, nsmul_eq_mul, mul_one]
  · by_contra hne
    have hlt : ∑ e ∈ H.incEdges v, w e < 1 := lt_of_le_of_ne (hw.2 v) hne
    have hstrict : ∑ u : V, ∑ e ∈ H.incEdges u, w e < ∑ _u : V, (1 : ℝ) :=
      sum_lt_sum (fun u _ ↦ hw.2 u) ⟨v, mem_univ v, hlt⟩
    simp only [sum_const, card_univ, nsmul_eq_mul, mul_one] at hstrict
    linarith

/-- A fractional vertex cover of `H` is a vertex weight `w : V → ℝ` with values in `[0, 1]` such
that every edge `e ∈ H.edges` has total weight `∑ v ∈ e, w v ≥ 1`. -/
def IsFracVertexCover (H : UniformHypergraph k V) (w : V → ℝ) : Prop :=
  (∀ v : V, 0 ≤ w v ∧ w v ≤ 1) ∧ ∀ e ∈ H.edges, 1 ≤ ∑ v ∈ e, w v

/-- Definitional unfolding of `IsFracVertexCover`. -/
lemma isFracVertexCover_def (H : UniformHypergraph k V) (w : V → ℝ) :
    H.IsFracVertexCover w ↔
      (∀ v : V, 0 ≤ w v ∧ w v ≤ 1) ∧ ∀ e ∈ H.edges, 1 ≤ ∑ v ∈ e, w v := Iff.rfl

/-- Total cost $\sum_{v \in V} w(v)$ of a fractional vertex cover `w`. -/
def fracVertexCoverSize [Fintype V] (w : V → ℝ) : ℝ :=
  ∑ v : V, w v

/-- Definitional unfolding of `fracVertexCoverSize`. -/
lemma fracVertexCoverSize_def [Fintype V] (w : V → ℝ) :
    fracVertexCoverSize w = ∑ v : V, w v := rfl

/-- For `1 ≤ k`, the constant weight `1` is a fractional vertex cover of cost `|V|`. -/
theorem isFracVertexCover_one (H : UniformHypergraph k V) (hk : 1 ≤ k) :
    H.IsFracVertexCover (fun _ ↦ 1) := by
  refine ⟨fun _ ↦ ⟨zero_le_one, le_rfl⟩, fun e he ↦ ?_⟩
  rw [sum_const, nsmul_eq_mul, mul_one, H.edge_card e he]
  exact_mod_cast hk

/-- Weak LP duality: for every fractional matching `w` and fractional vertex cover `c` on `H`,
`H.fracMatchingSize w ≤ fracVertexCoverSize c`. -/
theorem IsFracMatching.fracMatchingSize_le_fracVertexCoverSize [Fintype V] [DecidableEq V]
    {H : UniformHypergraph k V} {w : Finset V → ℝ} {c : V → ℝ}
    (hw : H.IsFracMatching w) (hc : H.IsFracVertexCover c) :
    H.fracMatchingSize w ≤ fracVertexCoverSize c := by
  calc H.fracMatchingSize w
      = ∑ e ∈ H.edges, w e * 1 := by simp [fracMatchingSize_def]
    _ ≤ ∑ e ∈ H.edges, w e * (∑ v ∈ e, c v) :=
        sum_le_sum fun e he ↦ mul_le_mul_of_nonneg_left (hc.2 e he) (hw.1 e he).1
    _ = ∑ e ∈ H.edges, ∑ v : V, if v ∈ e then w e * c v else 0 := by
        refine sum_congr rfl fun e _ ↦ ?_
        rw [mul_sum, sum_ite_mem, univ_inter]
    _ = ∑ v : V, c v * (∑ e ∈ H.incEdges v, w e) := by
        rw [sum_comm]
        refine sum_congr rfl fun v _ ↦ ?_
        rw [incEdges_def, sum_filter, mul_sum]
        exact sum_congr rfl fun e _ ↦ by split_ifs <;> ring
    _ ≤ ∑ v : V, c v * 1 :=
        sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_left (hw.2 v) (hc.1 v).1
    _ = fracVertexCoverSize c := by simp [fracVertexCoverSize_def]

/-- Fractional matching number $\nu^*(H) = \sup \{ \sum_{e \in E(H)} w(e) : w \text{ fractional
matching} \}$. -/
noncomputable def fracMatchingNum [DecidableEq V] (H : UniformHypergraph k V) : ℝ :=
  sSup {s : ℝ | ∃ w : Finset V → ℝ, H.IsFracMatching w ∧ H.fracMatchingSize w = s}

/-- Definitional unfolding of `fracMatchingNum`. -/
lemma fracMatchingNum_def [DecidableEq V] (H : UniformHypergraph k V) :
    H.fracMatchingNum =
      sSup {s : ℝ | ∃ w : Finset V → ℝ, H.IsFracMatching w ∧ H.fracMatchingSize w = s} := rfl

/-- Fractional vertex-cover number $\tau^*(H) = \inf \{ \sum_{v \in V} c(v) : c \text{ fractional
vertex cover} \}$. -/
noncomputable def fracVertexCoverNum [Fintype V] (H : UniformHypergraph k V) : ℝ :=
  sInf {s : ℝ | ∃ c : V → ℝ, H.IsFracVertexCover c ∧ fracVertexCoverSize c = s}

/-- Definitional unfolding of `fracVertexCoverNum`. -/
lemma fracVertexCoverNum_def [Fintype V] (H : UniformHypergraph k V) :
    H.fracVertexCoverNum =
      sInf {s : ℝ | ∃ c : V → ℝ, H.IsFracVertexCover c ∧ fracVertexCoverSize c = s} := rfl

/-- The set of fractional matching sizes of `H` is bounded above by `#H.edges`. -/
theorem bddAbove_fracMatchingSize_set [DecidableEq V] (H : UniformHypergraph k V) :
    BddAbove {s : ℝ | ∃ w : Finset V → ℝ, H.IsFracMatching w ∧ H.fracMatchingSize w = s} := by
  refine ⟨(#H.edges : ℝ), ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  calc H.fracMatchingSize w
      ≤ ∑ _e ∈ H.edges, (1 : ℝ) := sum_le_sum fun e he ↦ (hw.1 e he).2
    _ = (#H.edges : ℝ) := by simp

/-- The set of fractional vertex-cover sizes of `H` is bounded below by `0`. -/
theorem bddBelow_fracVertexCoverSize_set [Fintype V] (H : UniformHypergraph k V) :
    BddBelow {s : ℝ | ∃ c : V → ℝ, H.IsFracVertexCover c ∧ fracVertexCoverSize c = s} := by
  refine ⟨0, ?_⟩
  rintro _ ⟨c, hc, rfl⟩
  exact sum_nonneg fun v _ ↦ (hc.1 v).1

/-- Every fractional matching has size at most `H.fracMatchingNum`. -/
theorem IsFracMatching.fracMatchingSize_le_fracMatchingNum [DecidableEq V]
    {H : UniformHypergraph k V} {w : Finset V → ℝ} (hw : H.IsFracMatching w) :
    H.fracMatchingSize w ≤ H.fracMatchingNum :=
  le_csSup H.bddAbove_fracMatchingSize_set ⟨w, hw, rfl⟩

/-- Every fractional vertex cover has cost at least `H.fracVertexCoverNum`. -/
theorem IsFracVertexCover.fracVertexCoverNum_le_fracVertexCoverSize [Fintype V]
    {H : UniformHypergraph k V} {c : V → ℝ} (hc : H.IsFracVertexCover c) :
    H.fracVertexCoverNum ≤ fracVertexCoverSize c :=
  csInf_le H.bddBelow_fracVertexCoverSize_set ⟨c, hc, rfl⟩

/-- `0 ≤ H.fracMatchingNum` holds for every uniform hypergraph `H`. -/
theorem fracMatchingNum_nonneg [DecidableEq V] (H : UniformHypergraph k V) :
    0 ≤ H.fracMatchingNum := by
  simpa using H.isFracMatching_zero.fracMatchingSize_le_fracMatchingNum

/-- Compactness attainment: there exists a fractional matching `w` attaining `H.fracMatchingNum`. -/
theorem exists_isFracMatching_eq_fracMatchingNum [DecidableEq V] (H : UniformHypergraph k V) :
    ∃ w : Finset V → ℝ, H.IsFracMatching w ∧ H.fracMatchingSize w = H.fracMatchingNum := by
  let E := {e // e ∈ H.edges}
  let K : Set (E → ℝ) :=
    (Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1) ∩
      ⋂ v : V, {x : E → ℝ | (∑ e : E, if v ∈ e.1 then x e else 0) ≤ 1}
  have hK_comp : IsCompact K := by
    refine (isCompact_univ_pi fun _ ↦ isCompact_Icc).inter_right ?_
    exact isClosed_iInter fun v ↦ isClosed_le
      (continuous_sum_finset univ fun e _ ↦ by
        by_cases hv : v ∈ e.1 <;> simp [hv, continuous_apply, continuous_const])
      continuous_const
  have hK_ne : K.Nonempty := ⟨0, ⟨fun _ _ ↦ ⟨le_rfl, zero_le_one⟩,
    Set.mem_iInter.mpr fun v ↦ by simp⟩⟩
  let obj : (E → ℝ) → ℝ := fun x ↦ ∑ e : E, x e
  have hobj_cont : Continuous obj := continuous_sum_finset univ fun e _ ↦ continuous_apply e
  rcases hK_comp.exists_isMaxOn hK_ne hobj_cont.continuousOn with ⟨x, hxK, hmax⟩
  let w : Finset V → ℝ := fun e ↦ if he : e ∈ H.edges then x ⟨e, he⟩ else 0
  have hw_inc : ∀ v : V, ∑ e ∈ H.incEdges v, w e = ∑ e : E, if v ∈ e.1 then x e else 0 := by
    intro v
    rw [incEdges_def, sum_filter, ← sum_attach H.edges]
    refine sum_congr rfl fun e _ ↦ ?_
    simp [w, e.2]
  have hw : H.IsFracMatching w := by
    refine ⟨fun e he ↦ ?_, fun v ↦ ?_⟩
    · simp only [w, he, ↓reduceDIte]
      exact hxK.1 ⟨e, he⟩ trivial
    · rw [hw_inc v]
      exact Set.mem_iInter.mp hxK.2 v
  have hsize : H.fracMatchingSize w = obj x := by
    rw [fracMatchingSize_def, ← sum_attach H.edges]
    exact sum_congr rfl fun e _ ↦ by simp [w, e.2]
  refine ⟨w, hw, le_antisymm hw.fracMatchingSize_le_fracMatchingNum ?_⟩
  refine csSup_le ⟨0, fun _ ↦ 0, H.isFracMatching_zero, H.fracMatchingSize_zero⟩ ?_
  rintro _ ⟨w', hw', rfl⟩
  let x' : E → ℝ := fun e ↦ w' e.1
  have hx'K : x' ∈ K := by
    refine ⟨fun e _ ↦ hw'.1 e.1 e.2, Set.mem_iInter.mpr fun v ↦ ?_⟩
    change (∑ e : E, if v ∈ e.1 then x' e else 0) ≤ 1
    have hsum : (∑ e : E, if v ∈ e.1 then x' e else 0) = ∑ e ∈ H.incEdges v, w' e := by
      rw [incEdges_def, sum_filter, ← sum_attach H.edges]; rfl
    rw [hsum]; exact hw'.2 v
  have hle : obj x' ≤ obj x := hmax hx'K
  have hsize' : H.fracMatchingSize w' = obj x' := by
    rw [fracMatchingSize_def, ← sum_attach H.edges]; rfl
  linarith

/-- Compactness attainment: for `1 ≤ k`, there exists a fractional vertex cover `c` attaining
`H.fracVertexCoverNum`. -/
theorem exists_isFracVertexCover_eq_fracVertexCoverNum [Fintype V] (H : UniformHypergraph k V)
    (hk : 1 ≤ k) :
    ∃ c : V → ℝ, H.IsFracVertexCover c ∧ fracVertexCoverSize c = H.fracVertexCoverNum := by
  let K : Set (V → ℝ) :=
    (Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1) ∩
      ⋂ e ∈ H.edges, {c : V → ℝ | 1 ≤ ∑ v ∈ e, c v}
  have hK_comp : IsCompact K := by
    refine (isCompact_univ_pi fun _ ↦ isCompact_Icc).inter_right ?_
    exact isClosed_biInter fun e _ ↦
      isClosed_le continuous_const (continuous_sum_finset e fun v _ ↦ continuous_apply v)
  have h1 : (fun _ : V ↦ (1 : ℝ)) ∈ K := by
    have hc1 := H.isFracVertexCover_one hk
    exact ⟨fun v _ ↦ hc1.1 v, Set.mem_iInter₂.mpr fun e he ↦ hc1.2 e he⟩
  have hcont : Continuous (fracVertexCoverSize (V := V)) :=
    continuous_sum_finset univ fun v _ ↦ continuous_apply v
  rcases hK_comp.exists_isMinOn ⟨_, h1⟩ hcont.continuousOn with ⟨c, hcK, hmin⟩
  have hc : H.IsFracVertexCover c :=
    ⟨fun v ↦ hcK.1 v trivial, fun e he ↦ Set.mem_iInter₂.mp hcK.2 e he⟩
  refine ⟨c, hc, le_antisymm ?_ hc.fracVertexCoverNum_le_fracVertexCoverSize⟩
  refine le_csInf ⟨fracVertexCoverSize (fun _ ↦ 1), _, H.isFracVertexCover_one hk, rfl⟩ ?_
  rintro _ ⟨c', hc', rfl⟩
  exact hmin ⟨fun v _ ↦ hc'.1 v, Set.mem_iInter₂.mpr fun e he ↦ hc'.2 e he⟩

/-- Integral-to-fractional matching inequality $\nu(H) \le \nu^*(H)$. -/
theorem matchingNum_le_fracMatchingNum [DecidableEq V] (H : UniformHypergraph k V) :
    (H.matchingNum : ℝ) ≤ H.fracMatchingNum := by
  rcases H.exists_isMatching_card_eq_matchingNum with ⟨M, hM, hEq⟩
  let w : Finset V → ℝ := fun e ↦ if e ∈ M then 1 else 0
  have hw : H.IsFracMatching w := by
    refine ⟨fun e _ ↦ by dsimp only [w]; split_ifs <;> norm_num, fun v ↦ ?_⟩
    have hle1 : #(H.incEdges v ∩ M) ≤ 1 := by
      refine card_le_one.mpr fun e₁ he₁ e₂ he₂ ↦ ?_
      rcases mem_inter.mp he₁ with ⟨hinc₁, he₁M⟩
      rcases mem_inter.mp he₂ with ⟨hinc₂, he₂M⟩
      by_contra hne
      exact Finset.disjoint_left.mp (hM.2 he₁M he₂M hne)
        (mem_incEdges_iff.mp hinc₁).2 (mem_incEdges_iff.mp hinc₂).2
    have hsum : ∑ e ∈ H.incEdges v, w e = (#(H.incEdges v ∩ M) : ℝ) := by
      simp [w, sum_ite_mem]
    rw [hsum]; exact_mod_cast hle1
  have hsize : H.fracMatchingSize w = (#M : ℝ) := by
    rw [fracMatchingSize_def]
    simp [w, sum_ite_mem, inter_eq_right.mpr hM.1]
  rw [← hEq, ← hsize]
  exact hw.fracMatchingSize_le_fracMatchingNum

/-- Fractional-to-integral vertex-cover inequality $\tau^*(H) \le \tau(H)$ (`1 ≤ k`). -/
theorem fracVertexCoverNum_le_vertexCoverNum [Fintype V] [DecidableEq V]
    (H : UniformHypergraph k V) (hk : 1 ≤ k) :
    H.fracVertexCoverNum ≤ (H.vertexCoverNum : ℝ) := by
  rcases H.exists_isVertexCover_card_eq hk with ⟨T, hT, hEq⟩
  let c : V → ℝ := fun v ↦ if v ∈ T then 1 else 0
  have hc : H.IsFracVertexCover c := by
    refine ⟨fun v ↦ by dsimp only [c]; split_ifs <;> norm_num, fun e he ↦ ?_⟩
    rcases hT e he with ⟨v, hv⟩
    rcases mem_inter.mp hv with ⟨hve, hvT⟩
    calc (1 : ℝ) = c v := by simp [c, hvT]
      _ ≤ ∑ u ∈ e, c u := single_le_sum (fun u _ ↦ by dsimp only [c]; split_ifs <;> norm_num) hve
  have hsize : fracVertexCoverSize c = (#T : ℝ) := by
    simp [fracVertexCoverSize_def, c]
  rw [← hEq, ← hsize]
  exact hc.fracVertexCoverNum_le_fracVertexCoverSize

/-- Farkas feasibility characterization: for `1 ≤ k` and `s : ℝ`, `H` admits a fractional matching
of size at least `s` if and only if every fractional vertex cover of `H` has cost at least `s`. -/
theorem exists_isFracMatching_le_iff [Fintype V] [DecidableEq V]
    {H : UniformHypergraph k V} (hk : 1 ≤ k) (s : ℝ) :
    (∃ w : Finset V → ℝ, H.IsFracMatching w ∧ s ≤ H.fracMatchingSize w) ↔
      ∀ c : V → ℝ, H.IsFracVertexCover c → s ≤ fracVertexCoverSize c := by
  refine ⟨fun ⟨w, hw, hs⟩ c hc ↦ hs.trans (hw.fracMatchingSize_le_fracVertexCoverSize hc),
    fun hdual ↦ ?_⟩
  let E := {e // e ∈ H.edges}
  let A : Matrix (V ⊕ Unit) E ℝ :=
    Matrix.of fun r e ↦ Sum.elim (fun v ↦ if v ∈ e.1 then (1 : ℝ) else 0) (fun _ ↦ (-1 : ℝ)) r
  let b : V ⊕ Unit → ℝ := Sum.elim (fun _ ↦ (1 : ℝ)) (fun _ ↦ -s)
  have hfarkas : ∃ x : E → ℝ, 0 ≤ x ∧ A *ᵥ x ≤ b := by
    rw [A.exists_nonneg_mulVec_le_iff b]
    intro y hy0 hAy
    have hy_unit : 0 ≤ y (Sum.inr ()) := hy0 (Sum.inr ())
    have hdot : b ⬝ᵥ y = (∑ v : V, y (Sum.inl v)) - s * y (Sum.inr ()) := by
      simp [b, dotProduct, Fintype.sum_sum_type, sub_eq_add_neg]
    rw [hdot]
    rcases eq_or_lt_of_le hy_unit with ht0 | ht_pos
    · rw [← ht0, mul_zero, sub_zero]
      exact sum_nonneg fun v _ ↦ hy0 (Sum.inl v)
    · let t : ℝ := y (Sum.inr ())
      let c : V → ℝ := fun v ↦ min 1 (y (Sum.inl v) / t)
      have hc01 : ∀ v : V, 0 ≤ c v ∧ c v ≤ 1 := fun v ↦
        ⟨le_min zero_le_one (div_nonneg (hy0 (Sum.inl v)) ht_pos.le), min_le_left _ _⟩
      have hc_cov : H.IsFracVertexCover c := by
        refine ⟨hc01, fun e he ↦ ?_⟩
        by_cases hex : ∃ v ∈ e, 1 ≤ y (Sum.inl v) / t
        · rcases hex with ⟨v, hve, hv1⟩
          have hcv : c v = 1 := min_eq_left hv1
          calc (1 : ℝ) = c v := hcv.symm
            _ ≤ ∑ u ∈ e, c u := single_le_sum (fun u _ ↦ (hc01 u).1) hve
        · push Not at hex
          have hsum_eq : ∑ u ∈ e, c u = (∑ u ∈ e, y (Sum.inl u)) / t := by
            rw [sum_div]
            exact sum_congr rfl fun u hu ↦ min_eq_right (hex u hu).le
          rw [hsum_eq, one_le_div ht_pos]
          have hAe : 0 ≤ (Aᵀ *ᵥ y) ⟨e, he⟩ := hAy ⟨e, he⟩
          have hAe_eval : (Aᵀ *ᵥ y) ⟨e, he⟩ = (∑ u ∈ e, y (Sum.inl u)) - t := by
            simp [A, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fintype.sum_sum_type,
              sum_ite_mem, t, sub_eq_add_neg]
          linarith
      have hsc : s ≤ ∑ v : V, c v := hdual c hc_cov
      have hcle : ∑ v : V, c v ≤ (∑ v : V, y (Sum.inl v)) / t := by
        rw [sum_div]
        exact sum_le_sum fun v _ ↦ min_le_right _ _
      have hst : s ≤ (∑ v : V, y (Sum.inl v)) / t := hsc.trans hcle
      have hmul := (le_div_iff₀ ht_pos).mp hst
      linarith
  rcases hfarkas with ⟨x, hx0, hAx⟩
  let w : Finset V → ℝ := fun e ↦ if he : e ∈ H.edges then x ⟨e, he⟩ else 0
  have hw_nonneg : ∀ e ∈ H.edges, 0 ≤ w e := fun e he ↦ by
    simp only [w, he, ↓reduceDIte]
    exact hx0 ⟨e, he⟩
  have hw_inc : ∀ v : V, ∑ e ∈ H.incEdges v, w e ≤ 1 := fun v ↦ by
    have hv := hAx (Sum.inl v)
    have heval : (A *ᵥ x) (Sum.inl v) = ∑ e ∈ H.incEdges v, w e := by
      rw [incEdges_def, sum_filter, ← sum_attach H.edges]
      simp [A, w, E, Matrix.mulVec, dotProduct, univ_eq_attach]
    simpa [b, heval] using hv
  have hw : H.IsFracMatching w := by
    refine ⟨fun e he ↦ ⟨hw_nonneg e he, ?_⟩, hw_inc⟩
    rcases card_pos.mp (by rw [H.edge_card e he]; omega : 0 < #e) with ⟨v, hve⟩
    have hle1 : w e ≤ ∑ f ∈ H.incEdges v, w f :=
      single_le_sum (fun f hf ↦ hw_nonneg f (mem_incEdges_iff.mp hf).1)
        (mem_incEdges_iff.mpr ⟨he, hve⟩)
    exact hle1.trans (hw_inc v)
  have hs_le : s ≤ H.fracMatchingSize w := by
    have hu := hAx (Sum.inr ())
    have heval : (A *ᵥ x) (Sum.inr ()) = -H.fracMatchingSize w := by
      rw [fracMatchingSize_def, ← sum_attach H.edges]
      simp [A, w, E, Matrix.mulVec, dotProduct, univ_eq_attach]
    simpa [b, heval] using hu
  exact ⟨w, hw, hs_le⟩

/-- **Strong Linear Programming Duality**: for every `k`-uniform hypergraph `H`
(`1 ≤ k`) on a finite vertex type `V`, $\nu^*(H) = \tau^*(H)$. -/
theorem fracMatchingNum_eq_fracVertexCoverNum [Fintype V] [DecidableEq V]
    (H : UniformHypergraph k V) (hk : 1 ≤ k) :
    H.fracMatchingNum = H.fracVertexCoverNum := by
  rcases H.exists_isFracMatching_eq_fracMatchingNum with ⟨w, hw, hw_eq⟩
  rcases H.exists_isFracVertexCover_eq_fracVertexCoverNum hk with ⟨c, hc, hc_eq⟩
  apply le_antisymm
  · rw [← hw_eq, ← hc_eq]
    exact hw.fracMatchingSize_le_fracVertexCoverSize hc
  · rcases (H.exists_isFracMatching_le_iff hk H.fracVertexCoverNum).mpr
      (fun c' hc' ↦ hc'.fracVertexCoverNum_le_fracVertexCoverSize) with ⟨w', hw', hle⟩
    exact hle.trans hw'.fracMatchingSize_le_fracMatchingNum

end FractionalDuality

/-! ### 3. Minimum $d$-degree, maximum pair codegree, links, and threshold hypergraphs -/

section DegreesAndLinks

variable {k : ℕ} {V : Type*}

/-- Minimum $d$-degree $\delta_d(H) = \min_{S \in \binom{V}{d}} \deg_H(S)$ on a finite vertex type
`V` (`0` when `|V| < d`). -/
def minDDegree [Fintype V] [DecidableEq V] (d : ℕ) (H : UniformHypergraph k V) : ℕ :=
  if h : ((univ : Finset V).powersetCard d).Nonempty then
    (((univ : Finset V).powersetCard d).image H.codegree).min' (h.image _)
  else 0

/-- When `|V| < d`, `H.minDDegree d = 0`. -/
theorem minDDegree_eq_zero_of_not_le [Fintype V] [DecidableEq V] {d : ℕ}
    (H : UniformHypergraph k V) (hd : ¬ d ≤ Fintype.card V) :
    H.minDDegree d = 0 := by
  unfold minDDegree
  have hU : ¬ ((univ : Finset V).powersetCard d).Nonempty := by
    rw [powersetCard_nonempty, card_univ]; exact hd
  exact dite_eq_right_of_eq_false (eq_false hU)

/-- At `d = 0`, $\delta_0(H) = |E(H)|$. -/
@[simp]
theorem minDDegree_zero [Fintype V] [DecidableEq V] (H : UniformHypergraph k V) :
    H.minDDegree 0 = #H.edges := by
  unfold minDDegree
  have hpow : (univ : Finset V).powersetCard 0 = {∅} := powersetCard_zero _
  simp [hpow]

/-- At `d = 1` on a nonempty finite vertex type `V`, $\delta_1(H) = \delta(H)$. -/
theorem minDDegree_one [Fintype V] [DecidableEq V] [Nonempty V] (H : UniformHypergraph k V) :
    H.minDDegree 1 = H.minDegree := by
  unfold minDDegree
  have hne : ((univ : Finset V).powersetCard 1).Nonempty := by
    let ⟨v⟩ := ‹Nonempty V›
    exact ⟨{v}, mem_powersetCard.mpr ⟨subset_univ _, card_singleton v⟩⟩
  rw [dite_eq_left_of_eq_true (eq_true hne), minDegree_def]
  congr 1
  ext m
  simp only [mem_image, mem_powersetCard, subset_univ, true_and, mem_univ]
  constructor
  · rintro ⟨S, hS1, rfl⟩
    rcases card_eq_one.mp hS1 with ⟨v, rfl⟩
    exact ⟨v, by simp⟩
  · rintro ⟨v, rfl⟩
    exact ⟨{v}, card_singleton v, by simp⟩

/-- Every `d`-element subset `S : Finset V` has codegree at least `H.minDDegree d`. -/
theorem minDDegree_le_codegree [Fintype V] [DecidableEq V] {d : ℕ} (H : UniformHypergraph k V)
    {S : Finset V} (hS : #S = d) : H.minDDegree d ≤ H.codegree S := by
  have hmem : S ∈ (univ : Finset V).powersetCard d := mem_powersetCard.mpr ⟨subset_univ S, hS⟩
  have hne : ((univ : Finset V).powersetCard d).Nonempty := ⟨S, hmem⟩
  unfold minDDegree
  rw [dite_eq_left_of_eq_true (eq_true hne)]
  exact min'_le _ _ (mem_image_of_mem H.codegree hmem)

/-- When `d ≤ |V|`, there exists a `d`-subset `S` attaining `H.codegree S = H.minDDegree d`. -/
theorem exists_card_eq_and_codegree_eq_minDDegree [Fintype V] [DecidableEq V] {d : ℕ}
    (H : UniformHypergraph k V) (hd : d ≤ Fintype.card V) :
    ∃ S : Finset V, #S = d ∧ H.codegree S = H.minDDegree d := by
  have hne : ((univ : Finset V).powersetCard d).Nonempty :=
    powersetCard_nonempty.mpr (by simpa using hd)
  have hmem := min'_mem (((univ : Finset V).powersetCard d).image H.codegree) (hne.image _)
  rcases mem_image.mp hmem with ⟨S, hSp, hEq⟩
  refine ⟨S, (mem_powersetCard.mp hSp).2, ?_⟩
  unfold minDDegree
  rw [dite_eq_left_of_eq_true (eq_true hne), hEq]

/-- When `d ≤ |V|`, `m ≤ H.minDDegree d` iff every `d`-subset has codegree at least `m`. -/
theorem le_minDDegree_iff [Fintype V] [DecidableEq V] {d m : ℕ} {H : UniformHypergraph k V}
    (hd : d ≤ Fintype.card V) :
    m ≤ H.minDDegree d ↔ ∀ S : Finset V, #S = d → m ≤ H.codegree S := by
  refine ⟨fun hm S hS ↦ hm.trans (H.minDDegree_le_codegree hS), fun hall ↦ ?_⟩
  rcases H.exists_card_eq_and_codegree_eq_minDDegree hd with ⟨S, hS, hEq⟩
  exact hEq ▸ hall S hS

/-- Subset-superset codegree double counting: for any `S₁ : Finset V` of size `d₁` with
`d₁ ≤ d₂ ≤ k`, summing `H.codegree S₂` over all `d₂`-subsets `S₂ ⊇ S₁` equals
`((k - d₁).choose (d₂ - d₁)) * H.codegree S₁`. -/
theorem sum_codegree_superset_eq [Fintype V] [DecidableEq V] {d₁ d₂ : ℕ}
    (H : UniformHypergraph k V) {S₁ : Finset V} (hS₁ : #S₁ = d₁)
    (hd₁₂ : d₁ ≤ d₂) :
    ∑ S₂ ∈ ((univ : Finset V).powersetCard d₂).filter (S₁ ⊆ ·), H.codegree S₂ =
      (k - d₁).choose (d₂ - d₁) * H.codegree S₁ := by
  let P := ((univ : Finset V).powersetCard d₂).filter (S₁ ⊆ ·)
  have hlhs : ∑ S₂ ∈ P, H.codegree S₂ = ∑ S₂ ∈ P, ∑ e ∈ H.edges, if S₂ ⊆ e then 1 else 0 :=
    sum_congr rfl fun S₂ _ ↦ by rw [codegree_def, card_eq_sum_ones, sum_filter]
  have hrhs : ∑ e ∈ H.edges, ∑ S₂ ∈ P, (if S₂ ⊆ e then 1 else 0) =
      ∑ e ∈ H.edges.filter (S₁ ⊆ ·), #(P.filter (· ⊆ e)) := by
    rw [sum_filter]
    refine sum_congr rfl fun e _ ↦ ?_
    split_ifs with hS₁e
    · rw [card_eq_sum_ones]
      exact (sum_filter (s := P) (p := (· ⊆ e)) (f := fun _ ↦ 1)).symm
    · refine sum_eq_zero fun S₂ hS₂ ↦ ?_
      have hsub := (mem_filter.mp hS₂).2
      exact ite_eq_right_of_eq_false _ _ (eq_false fun hS₂e ↦ hS₁e (hsub.trans hS₂e))
  rw [hlhs, sum_comm, hrhs]
  have hfiber : ∀ e ∈ H.edges.filter (S₁ ⊆ ·),
      #(P.filter (· ⊆ e)) = (k - d₁).choose (d₂ - d₁) := by
    intro e he
    rcases mem_filter.mp he with ⟨heH, hS₁e⟩
    have hek : #e = k := H.edge_card e heH
    have hbij : #(P.filter (· ⊆ e)) = #((e \ S₁).powersetCard (d₂ - d₁)) := by
      refine card_bij (fun S₂ _ ↦ S₂ \ S₁) ?_ ?_ ?_
      · intro S₂ hS₂
        rcases mem_filter.mp hS₂ with ⟨hS₂', hS₂e⟩
        rcases mem_filter.mp hS₂' with ⟨hS₂p, hS₁S₂⟩
        exact mem_powersetCard.mpr ⟨sdiff_subset_sdiff hS₂e Subset.rfl, by
          rw [card_sdiff_of_subset hS₁S₂, (mem_powersetCard.mp hS₂p).2, hS₁]⟩
      · intro A hA B hB hEq
        have hA₁ := (mem_filter.mp (mem_filter.mp hA).1).2
        have hB₁ := (mem_filter.mp (mem_filter.mp hB).1).2
        rw [← sdiff_union_of_subset hA₁, ← sdiff_union_of_subset hB₁, hEq]
      · intro T hT
        rcases mem_powersetCard.mp hT with ⟨hTe, hTcard⟩
        have hdisj : Disjoint T S₁ := disjoint_of_subset_left hTe sdiff_disjoint
        refine ⟨T ∪ S₁, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr
          ⟨subset_univ _, ?_⟩, subset_union_right⟩,
          union_subset (hTe.trans sdiff_subset) hS₁e⟩, ?_⟩
        · rw [card_union_of_disjoint hdisj, hTcard, hS₁]; omega
        · exact union_sdiff_cancel_right hdisj
    rw [hbij, card_powersetCard, card_sdiff_of_subset hS₁e, hek, hS₁]
  rw [sum_congr rfl hfiber, sum_const, smul_eq_mul, mul_comm, codegree_def]

/-- **Downward $d$-degree inequality**: for `d₁ ≤ d₂ ≤ k ≤ |V|`,
`(|V| - d₁).choose (d₂ - d₁) * H.minDDegree d₂ ≤ (k - d₁).choose (d₂ - d₁) * H.minDDegree d₁`,
so $\delta_{d_1}(H) / \binom{|V|-d_1}{k-d_1} \ge \delta_{d_2}(H) / \binom{|V|-d_2}{k-d_2}$. -/
theorem choose_mul_minDDegree_le_choose_mul_minDDegree [Fintype V] [DecidableEq V] {d₁ d₂ : ℕ}
    (H : UniformHypergraph k V) (hd₁₂ : d₁ ≤ d₂) (hd₂k : d₂ ≤ k) (hkV : k ≤ Fintype.card V) :
    (Fintype.card V - d₁).choose (d₂ - d₁) * H.minDDegree d₂ ≤
      (k - d₁).choose (d₂ - d₁) * H.minDDegree d₁ := by
  rcases H.exists_card_eq_and_codegree_eq_minDDegree (hd₁₂.trans (hd₂k.trans hkV)) with
    ⟨S₁, hS₁, hEq₁⟩
  rw [← hEq₁, ← H.sum_codegree_superset_eq hS₁ hd₁₂]
  have hcard_sup : #(((univ : Finset V).powersetCard d₂).filter (S₁ ⊆ ·)) =
      (Fintype.card V - d₁).choose (d₂ - d₁) := by
    have hbij : #(((univ : Finset V).powersetCard d₂).filter (S₁ ⊆ ·)) =
        #(((univ : Finset V) \ S₁).powersetCard (d₂ - d₁)) := by
      refine card_bij (fun S₂ _ ↦ S₂ \ S₁) ?_ ?_ ?_
      · intro S₂ hS₂
        rcases mem_filter.mp hS₂ with ⟨hS₂p, hS₁S₂⟩
        exact mem_powersetCard.mpr ⟨sdiff_subset_sdiff (subset_univ _) Subset.rfl, by
          rw [card_sdiff_of_subset hS₁S₂, (mem_powersetCard.mp hS₂p).2, hS₁]⟩
      · intro A hA B hB hEq
        rw [← sdiff_union_of_subset (mem_filter.mp hA).2,
          ← sdiff_union_of_subset (mem_filter.mp hB).2, hEq]
      · intro T hT
        rcases mem_powersetCard.mp hT with ⟨hTu, hTcard⟩
        have hdisj : Disjoint T S₁ := disjoint_of_subset_left hTu sdiff_disjoint
        refine ⟨T ∪ S₁, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩,
          subset_union_right⟩, union_sdiff_cancel_right hdisj⟩
        rw [card_union_of_disjoint hdisj, hTcard, hS₁]; omega
    rw [hbij, card_powersetCard, card_sdiff_of_subset (subset_univ _), card_univ, hS₁]
  calc (Fintype.card V - d₁).choose (d₂ - d₁) * H.minDDegree d₂
      = ∑ _S₂ ∈ ((univ : Finset V).powersetCard d₂).filter (S₁ ⊆ ·), H.minDDegree d₂ := by
          rw [sum_const, smul_eq_mul, hcard_sup]
    _ ≤ ∑ S₂ ∈ ((univ : Finset V).powersetCard d₂).filter (S₁ ⊆ ·), H.codegree S₂ :=
          sum_le_sum fun S₂ hS₂ ↦
            H.minDDegree_le_codegree (mem_powersetCard.mp (mem_filter.mp hS₂).1).2

/-- Real density form of downward $d$-degree monotonicity: for `d₁ ≤ d₂ ≤ k ≤ |V|`,
`α * (|V| - d₂).choose (k - d₂) ≤ H.minDDegree d₂` implies
`α * (|V| - d₁).choose (k - d₁) ≤ H.minDDegree d₁`. -/
theorem minDDegree_ge_mul_choose_of_ge [Fintype V] [DecidableEq V] {d₁ d₂ : ℕ} {α : ℝ}
    (H : UniformHypergraph k V) (hd₁₂ : d₁ ≤ d₂) (hd₂k : d₂ ≤ k) (hkV : k ≤ Fintype.card V)
    (h : α * ((Fintype.card V - d₂).choose (k - d₂) : ℝ) ≤ (H.minDDegree d₂ : ℝ)) :
    α * ((Fintype.card V - d₁).choose (k - d₁) : ℝ) ≤ (H.minDDegree d₁ : ℝ) := by
  have hbinom : (Fintype.card V - d₁).choose (k - d₁) * (k - d₁).choose (d₂ - d₁) =
      (Fintype.card V - d₁).choose (d₂ - d₁) * (Fintype.card V - d₂).choose (k - d₂) := by
    have h1 := Nat.choose_mul (n := Fintype.card V - d₁) (k := k - d₁) (s := d₂ - d₁)
      (Nat.sub_le_sub_right hd₂k d₁)
    have hsub : Fintype.card V - d₁ - (d₂ - d₁) = Fintype.card V - d₂ := by omega
    have hsub2 : k - d₁ - (d₂ - d₁) = k - d₂ := by omega
    rw [hsub, hsub2] at h1
    exact h1
  have hc_pos : 0 < (k - d₁).choose (d₂ - d₁) :=
    Nat.choose_pos (Nat.sub_le_sub_right hd₂k d₁)
  have hc_rpos : (0 : ℝ) < ((k - d₁).choose (d₂ - d₁) : ℝ) := by exact_mod_cast hc_pos
  have hineq : (((Fintype.card V - d₁).choose (d₂ - d₁) : ℝ) * (H.minDDegree d₂ : ℝ)) ≤
      (((k - d₁).choose (d₂ - d₁) : ℝ) * (H.minDDegree d₁ : ℝ)) := by
    exact_mod_cast H.choose_mul_minDDegree_le_choose_mul_minDDegree hd₁₂ hd₂k hkV
  have hbinom_r : (((Fintype.card V - d₁).choose (k - d₁) : ℝ) *
      ((k - d₁).choose (d₂ - d₁) : ℝ)) =
      (((Fintype.card V - d₁).choose (d₂ - d₁) : ℝ) *
        ((Fintype.card V - d₂).choose (k - d₂) : ℝ)) := by exact_mod_cast hbinom
  have hstep : α * (((Fintype.card V - d₁).choose (k - d₁) : ℝ) *
      ((k - d₁).choose (d₂ - d₁) : ℝ)) ≤
      ((k - d₁).choose (d₂ - d₁) : ℝ) * (H.minDDegree d₁ : ℝ) := by
    rw [hbinom_r]
    calc α * (((Fintype.card V - d₁).choose (d₂ - d₁) : ℝ) *
            ((Fintype.card V - d₂).choose (k - d₂) : ℝ))
        = ((Fintype.card V - d₁).choose (d₂ - d₁) : ℝ) *
            (α * ((Fintype.card V - d₂).choose (k - d₂) : ℝ)) := by ring
      _ ≤ ((Fintype.card V - d₁).choose (d₂ - d₁) : ℝ) * (H.minDDegree d₂ : ℝ) :=
          mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
      _ ≤ ((k - d₁).choose (d₂ - d₁) : ℝ) * (H.minDDegree d₁ : ℝ) := hineq
  refine le_of_mul_le_mul_right ?_ hc_rpos
  linarith

/-- Maximum pair codegree $\Delta_2(H) = \max_{\{u, v\} \in \binom{V}{2}} \deg_H(\{u, v\})$ (`0` if
`|V| < 2`). -/
def maxPairCodegree [Fintype V] [DecidableEq V] (H : UniformHypergraph k V) : ℕ :=
  if h : ((univ : Finset V).powersetCard 2).Nonempty then
    (((univ : Finset V).powersetCard 2).image H.codegree).max' (h.image _)
  else 0

/-- For any two distinct vertices `u ≠ v`, `H.codegree {u, v} ≤ H.maxPairCodegree`. -/
theorem codegree_pair_le_maxPairCodegree [Fintype V] [DecidableEq V]
    (H : UniformHypergraph k V) {u v : V} (huv : u ≠ v) :
    H.codegree {u, v} ≤ H.maxPairCodegree := by
  have hmem : ({u, v} : Finset V) ∈ (univ : Finset V).powersetCard 2 :=
    mem_powersetCard.mpr ⟨subset_univ _, card_pair huv⟩
  have hne : ((univ : Finset V).powersetCard 2).Nonempty := ⟨{u, v}, hmem⟩
  unfold maxPairCodegree
  rw [dite_eq_left_of_eq_true (eq_true hne)]
  exact le_max' _ _ (mem_image_of_mem H.codegree hmem)

/-- `H.maxPairCodegree ≤ m` if and only if every distinct pair `u ≠ v` has
`H.codegree {u, v} ≤ m`. -/
theorem maxPairCodegree_le_iff [Fintype V] [DecidableEq V] {H : UniformHypergraph k V} {m : ℕ} :
    H.maxPairCodegree ≤ m ↔ ∀ u v : V, u ≠ v → H.codegree {u, v} ≤ m := by
  constructor
  · intro hm u v huv
    exact (H.codegree_pair_le_maxPairCodegree huv).trans hm
  · intro hall
    unfold maxPairCodegree
    split_ifs with hne
    · refine max'_le _ _ m fun c hc ↦ ?_
      rcases mem_image.mp hc with ⟨p, hp, rfl⟩
      rcases card_eq_two.mp (mem_powersetCard.mp hp).2 with ⟨u, v, huv, rfl⟩
      exact hall u v huv
    · exact Nat.zero_le m

/-- Link $(k - |L|)$-hypergraph $H(L)$ on `{v : V // v ∉ L}` for `L : Finset V`, with edges
`{S ⊆ V \ L : |S| = k - |L| ∧ S ∪ L ∈ E(H)}`. -/
def linkHypergraph [DecidableEq V] (H : UniformHypergraph k V) (L : Finset V) :
    UniformHypergraph (k - #L) {v : V // v ∉ L} where
  edges := (H.edges.filter (L ⊆ ·)).image fun e ↦ (e \ L).subtype (· ∉ L)
  edge_card _ he := by
    rcases mem_image.mp he with ⟨f, hf, rfl⟩
    rcases mem_filter.mp hf with ⟨hfH, hLf⟩
    have hmap : ((f \ L).subtype (· ∉ L)).map (Function.Embedding.subtype _) = f \ L := by
      ext x; simp
    rw [← card_map (Function.Embedding.subtype _), hmap, card_sdiff_of_subset hLf,
      H.edge_card f hfH]

@[simp]
theorem mem_edges_linkHypergraph_iff [DecidableEq V] {H : UniformHypergraph k V}
    {L : Finset V} {S : Finset {v : V // v ∉ L}} :
    S ∈ (H.linkHypergraph L).edges ↔
      S.map (Function.Embedding.subtype _) ∪ L ∈ H.edges := by
  simp only [linkHypergraph, mem_image, mem_filter]
  constructor
  · rintro ⟨f, ⟨hfH, hLf⟩, rfl⟩
    have hmap : ((f \ L).subtype (· ∉ L)).map (Function.Embedding.subtype _) = f \ L := by
      ext x; simp
    rw [hmap, sdiff_union_of_subset hLf]
    exact hfH
  · intro hmem
    refine ⟨S.map (Function.Embedding.subtype _) ∪ L, ⟨hmem, subset_union_right⟩, ?_⟩
    have hdisj : Disjoint (S.map (Function.Embedding.subtype _)) L := by
      rw [Finset.disjoint_left]
      intro x hx hxL
      rcases mem_map.mp hx with ⟨y, _, rfl⟩
      exact y.2 hxL
    rw [union_sdiff_cancel_right hdisj]
    ext ⟨x, hx⟩
    simp [hx]

/-- The number of edges in `H.linkHypergraph L` equals `H.codegree L`. -/
theorem card_edges_linkHypergraph [DecidableEq V] (H : UniformHypergraph k V) (L : Finset V) :
    #(H.linkHypergraph L).edges = H.codegree L := by
  simp only [linkHypergraph, codegree_def]
  refine card_image_of_injOn fun e₁ he₁ e₂ he₂ hEq ↦ ?_
  have hm : ∀ e : Finset V,
      ((e \ L).subtype (· ∉ L)).map (Function.Embedding.subtype _) = e \ L :=
    fun e ↦ by ext x; simp
  have hsub₁ : e₁ \ L = e₂ \ L := by
    have h := congrArg (Finset.map (Function.Embedding.subtype (· ∉ L))) hEq
    rwa [hm, hm] at h
  rw [← sdiff_union_of_subset (mem_filter.mp he₁).2,
    ← sdiff_union_of_subset (mem_filter.mp he₂).2, hsub₁]

/-- Threshold `k`-uniform hypergraph $H_w = \{e \in \binom{V}{k} : \sum_{v \in e} w(v) \ge 1\}$
determined by a vertex weight function `w : V → ℝ`. -/
noncomputable def thresholdHypergraph [Fintype V] (k : ℕ) (w : V → ℝ) : UniformHypergraph k V := by
  classical
  exact
    { edges := ((univ : Finset V).powersetCard k).filter fun e ↦ 1 ≤ ∑ v ∈ e, w v
      edge_card := fun _ he ↦ (mem_powersetCard.mp (mem_filter.mp he).1).2 }

@[simp]
theorem mem_edges_thresholdHypergraph_iff [Fintype V] {k : ℕ} {w : V → ℝ} {e : Finset V} :
    e ∈ (thresholdHypergraph k w).edges ↔ #e = k ∧ 1 ≤ ∑ v ∈ e, w v := by
  classical
  simp [thresholdHypergraph, mem_powersetCard]

/-- If `w` is a fractional vertex cover of `H`, then every edge of `H` is an edge of
`thresholdHypergraph k w`. -/
theorem edges_subset_thresholdHypergraph_of_isFracVertexCover [Fintype V]
    {H : UniformHypergraph k V} {w : V → ℝ} (hw : H.IsFracVertexCover w) :
    H.edges ⊆ (thresholdHypergraph k w).edges := fun e he ↦
  mem_edges_thresholdHypergraph_iff.mpr ⟨H.edge_card e he, hw.2 e he⟩

/-- On `thresholdHypergraph k w`, if `L` is a `d`-subset consisting of `d` vertices of smallest
weight (`∀ u ∈ L, ∀ v ∉ L, w u ≤ w v`), then `L` achieves the minimum `d`-degree of
`thresholdHypergraph k w`. -/
theorem minDDegree_thresholdHypergraph_eq_codegree [Fintype V] [DecidableEq V]
    {k d : ℕ} (w : V → ℝ) {L : Finset V} (hL : #L = d)
    (hmin : ∀ u ∈ L, ∀ v ∉ L, w u ≤ w v) :
    (thresholdHypergraph k w).minDDegree d = (thresholdHypergraph k w).codegree L := by
  have hdV : d ≤ Fintype.card V := hL ▸ card_le_univ L
  refine le_antisymm ((thresholdHypergraph k w).minDDegree_le_codegree hL) ?_
  rw [le_minDDegree_iff hdV]
  intro S hS
  have hcard_eq : #(L \ S) = #(S \ L) := by
    have h1 := card_sdiff_add_card_inter L S
    have h2 := card_sdiff_add_card_inter S L
    rw [inter_comm] at h2
    omega
  let φ : ↥(L \ S) ≃ ↥(S \ L) :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe (L \ S))).trans
      (Fintype.equivFinOfCardEq ((Fintype.card_coe (S \ L)).trans hcard_eq.symm)).symm
  let σ : V ≃ V :=
    { toFun := fun x ↦
        if hx1 : x ∈ L \ S then (φ ⟨x, hx1⟩).1
        else if hx2 : x ∈ S \ L then (φ.symm ⟨x, hx2⟩).1
        else x
      invFun := fun x ↦
        if hx1 : x ∈ L \ S then (φ ⟨x, hx1⟩).1
        else if hx2 : x ∈ S \ L then (φ.symm ⟨x, hx2⟩).1
        else x
      left_inv := fun x ↦ by
        by_cases hx1 : x ∈ L \ S
        · have hy2 : (φ ⟨x, hx1⟩).1 ∈ S \ L := (φ ⟨x, hx1⟩).2
          have hy1 : (φ ⟨x, hx1⟩).1 ∉ L \ S := fun h ↦
            (mem_sdiff.mp h).2 (mem_sdiff.mp hy2).1
          simp [hx1, hy1, hy2]
        · by_cases hx2 : x ∈ S \ L
          · have hy1 : (φ.symm ⟨x, hx2⟩).1 ∈ L \ S := (φ.symm ⟨x, hx2⟩).2
            simp [hx1, hx2, hy1]
          · simp [hx1, hx2]
      right_inv := fun x ↦ by
        by_cases hx1 : x ∈ L \ S
        · have hy2 : (φ ⟨x, hx1⟩).1 ∈ S \ L := (φ ⟨x, hx1⟩).2
          have hy1 : (φ ⟨x, hx1⟩).1 ∉ L \ S := fun h ↦
            (mem_sdiff.mp h).2 (mem_sdiff.mp hy2).1
          simp [hx1, hy1, hy2]
        · by_cases hx2 : x ∈ S \ L
          · have hy1 : (φ.symm ⟨x, hx2⟩).1 ∈ L \ S := (φ.symm ⟨x, hx2⟩).2
            simp [hx1, hx2, hy1]
          · simp [hx1, hx2] }
  have hσ_invol : ∀ x : V, σ (σ x) = x := σ.left_inv
  have hσ_pos1 : ∀ (x : V) (hx : x ∈ L \ S), σ x = (φ ⟨x, hx⟩).1 := fun x hx ↦ by
    change (if h1 : x ∈ L \ S then (φ ⟨x, h1⟩).1 else _) = (φ ⟨x, hx⟩).1
    rw [dite_eq_left_of_eq_true (eq_true hx)]
  have hσ_pos2 : ∀ (x : V) (hx : x ∈ S \ L), σ x = (φ.symm ⟨x, hx⟩).1 := fun x hx ↦ by
    have hx1 : x ∉ L \ S := fun h ↦ (mem_sdiff.mp h).2 (mem_sdiff.mp hx).1
    change (if h1 : x ∈ L \ S then (φ ⟨x, h1⟩).1
      else if h2 : x ∈ S \ L then (φ.symm ⟨x, h2⟩).1 else x) = (φ.symm ⟨x, hx⟩).1
    rw [dite_eq_right_of_eq_false (eq_false hx1), dite_eq_left_of_eq_true (eq_true hx)]
  have hσ_fix : ∀ x : V, x ∉ L \ S → x ∉ S \ L → σ x = x := fun x hx1 hx2 ↦ by
    change (if h1 : x ∈ L \ S then (φ ⟨x, h1⟩).1
      else if h2 : x ∈ S \ L then (φ.symm ⟨x, h2⟩).1 else x) = x
    rw [dite_eq_right_of_eq_false (eq_false hx1), dite_eq_right_of_eq_false (eq_false hx2)]
  simp only [codegree_def]
  refine card_le_card_of_injOn (fun e : Finset V ↦ e.map σ.toEmbedding) ?_ ?_
  · intro e he
    rcases mem_filter.mp he with ⟨heH, hLe⟩
    rcases mem_edges_thresholdHypergraph_iff.mp heH with ⟨hek, hew⟩
    refine mem_filter.mpr ⟨mem_edges_thresholdHypergraph_iff.mpr ⟨by simpa using hek, ?_⟩, ?_⟩
    · rw [sum_map]
      -- Partition `e` into `{x ∈ e | σ x ∈ e}` (preserved by the involution `σ`) and
      -- `{x ∈ e | σ x ∉ e}` (which lies in `L \ S`, so `w x ≤ w (σ x)`).
      have hsplit_lhs : ∑ x ∈ e, w x =
          (∑ x ∈ e.filter (fun x ↦ σ x ∈ e), w x) +
            ∑ x ∈ e.filter (fun x ↦ σ x ∉ e), w x :=
        (sum_filter_add_sum_filter_not e (fun x ↦ σ x ∈ e) w).symm
      have hsplit_rhs : (∑ x ∈ e, w (σ.toEmbedding x)) =
          (∑ x ∈ e.filter (fun x ↦ σ x ∈ e), w (σ x)) +
            ∑ x ∈ e.filter (fun x ↦ σ x ∉ e), w (σ x) :=
        (sum_filter_add_sum_filter_not e (fun x ↦ σ x ∈ e) (fun x ↦ w (σ x))).symm
      have heq1 : (∑ x ∈ e.filter (fun x ↦ σ x ∈ e), w x) =
          ∑ x ∈ e.filter (fun x ↦ σ x ∈ e), w (σ x) := by
        refine sum_bij (fun x _ ↦ σ x) ?_ ?_ ?_ ?_
        · intro x hx
          rcases mem_filter.mp hx with ⟨hxe, hσxe⟩
          exact mem_filter.mpr ⟨hσxe, by rwa [hσ_invol x]⟩
        · intro x₁ _ x₂ _ hEq; exact σ.injective hEq
        · intro y hy
          rcases mem_filter.mp hy with ⟨hye, hσye⟩
          exact ⟨σ y, mem_filter.mpr ⟨hσye, by rwa [hσ_invol y]⟩, hσ_invol y⟩
        · intro x _; rw [hσ_invol x]
      have hle2 : (∑ x ∈ e.filter (fun x ↦ σ x ∉ e), w x) ≤
          ∑ x ∈ e.filter (fun x ↦ σ x ∉ e), w (σ x) := by
        refine sum_le_sum fun x hx ↦ ?_
        rcases mem_filter.mp hx with ⟨hxe, hσx_not⟩
        by_cases hx1 : x ∈ L \ S
        · rw [hσ_pos1 x hx1]
          exact hmin x (mem_sdiff.mp hx1).1 _ (mem_sdiff.mp (φ ⟨x, hx1⟩).2).2
        · by_cases hx2 : x ∈ S \ L
          · exfalso
            apply hσx_not
            rw [hσ_pos2 x hx2]
            exact hLe (mem_sdiff.mp (φ.symm ⟨x, hx2⟩).2).1
          · exfalso
            apply hσx_not
            rw [hσ_fix x hx1 hx2]
            exact hxe
      linarith
    · intro y hyS
      by_cases hyL : y ∈ L
      · have hyn1 : y ∉ L \ S := fun h ↦ (mem_sdiff.mp h).2 hyS
        have hyn2 : y ∉ S \ L := fun h ↦ (mem_sdiff.mp h).2 hyL
        exact mem_map.mpr ⟨y, hLe hyL, hσ_fix y hyn1 hyn2⟩
      · have hy2 : y ∈ S \ L := mem_sdiff.mpr ⟨hyS, hyL⟩
        let x := (φ.symm ⟨y, hy2⟩).1
        have hx1 : x ∈ L \ S := (φ.symm ⟨y, hy2⟩).2
        have hσx : σ x = y := by
          rw [hσ_pos1 x hx1]
          exact congrArg Subtype.val (φ.apply_symm_apply ⟨y, hy2⟩)
        exact mem_map.mpr ⟨x, hLe (mem_sdiff.mp hx1).1, hσx⟩
  · intro e₁ _ e₂ _ hEq
    exact map_injective σ.toEmbedding hEq

end DegreesAndLinks

end TauCeti.UniformHypergraph
