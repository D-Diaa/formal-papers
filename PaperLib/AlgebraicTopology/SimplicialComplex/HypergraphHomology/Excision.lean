module

public import PaperLib.AlgebraicTopology.SimplicialComplex.HypergraphHomology.ChainComplex

/-!
# Cube Closure Geometry, Localization, and Excision for Hypergraph Homology

This module establishes the Hamming-ball characterization of iterated closures in the test
hypercubes `gammaCube` and `boxCube`, Hamming-step chain existence, unified cubical localization
for `timesCube`, `gammaCube`, and `boxCube`, and the resulting excision and excision-like
isomorphisms for cubical hypergraph homology.

## Main definitions

- **Excision isomorphisms**: `PaperLib.Hypergraph.timesExcisionCoverEquiv`,
  `PaperLib.Hypergraph.timesExcisionEquiv`, `PaperLib.Hypergraph.timesExcisionIterCoverEquiv`,
  `PaperLib.Hypergraph.timesExcisionIterEquiv`, `PaperLib.Hypergraph.gammaExcisionOneCoverEquiv`,
  `PaperLib.Hypergraph.gammaExcisionOneEquiv`, `PaperLib.Hypergraph.gammaExcisionIterCoverEquiv`,
  `PaperLib.Hypergraph.gammaExcisionIterEquiv`, `PaperLib.Hypergraph.boxExcisionOneCoverEquiv`,
  `PaperLib.Hypergraph.boxExcisionOneEquiv`, `PaperLib.Hypergraph.boxExcisionIterCoverEquiv`,
  `PaperLib.Hypergraph.boxExcisionIterEquiv`, `PaperLib.Hypergraph.boxExcisionIterCoverSuccEquiv`,
  and `PaperLib.Hypergraph.boxExcisionIterSuccEquiv`.

## Main results

- **Cube closure geometry**: `PaperLib.Hypergraph.trace_univ_of_hasNonemptyEdges`,
  `PaperLib.Hypergraph.gammaCube_mem_closedNeighborhood_iff_hammingDist`,
  `PaperLib.Hypergraph.gammaCube_closureSet_singleton_eq_cubeBall`,
  `PaperLib.Hypergraph.gammaCube_flip_two_mem_closureSet`,
  `PaperLib.Hypergraph.gammaCube_flip_two_mem_closedNeighborhood`,
  `PaperLib.Hypergraph.gammaCube_iterClosureSet_singleton`,
  `PaperLib.Hypergraph.gammaCube_iterClosureSet_eq_univ`,
  `PaperLib.Hypergraph.gammaCube_iterClosureSub_eq_self`,
  `PaperLib.Hypergraph.gammaCube_two_mul_iterClosureSet_singleton`,
  `PaperLib.Hypergraph.gammaCube_two_mul_iterClosureSub`,
  `PaperLib.Hypergraph.boxCube_adj_iff_hammingDist_le_one`,
  `PaperLib.Hypergraph.boxCube_closureSet_singleton_eq_cubeBall`,
  `PaperLib.Hypergraph.boxCube_iterClosureSet_singleton`,
  `PaperLib.Hypergraph.boxCube_iterClosureSet_eq_univ`,
  `PaperLib.Hypergraph.boxCube_iterClosureSub_eq_self`.
- **Hamming chains and cubical localization**: `PaperLib.Hypergraph.exists_hammingDist_step_le`,
  `PaperLib.Hypergraph.exists_chain_adj_gammaCube`, `PaperLib.Hypergraph.exists_chain_adj_boxCube`,
  `PaperLib.Hypergraph.exists_chain_adj_timesCube`,
  `PaperLib.Hypergraph.exists_chain_adj_of_hammingDist_le`,
  `PaperLib.Hypergraph.cube_rangeVertices_subset_of_union_iterInteriorSet`,
  `PaperLib.Hypergraph.times_localization`, `PaperLib.Hypergraph.times_localization_iter`,
  `PaperLib.Hypergraph.gamma_localization_one`, `PaperLib.Hypergraph.gamma_localization_iter`,
  `PaperLib.Hypergraph.box_localization_one`, `PaperLib.Hypergraph.box_localization_iter`,
  `PaperLib.Hypergraph.chain_eq_sup_of_cube_cover`,
  `PaperLib.Hypergraph.chain_eq_sup_of_union_iterInteriorSet`,
  `PaperLib.Hypergraph.union_interiorSet_of_closureSet_subset`,
  `PaperLib.Hypergraph.union_iterInteriorSet_of_iterClosureSet_subset`.

## References

- H. Barcelo, V. Capraro, J. A. White, *Discrete homology theory for metric spaces*,
  Bull. Lond. Math. Soc. **46** (2014), no. 5, 889–905, `doi:10.1112/blms/bdu043`.
- S. Eilenberg, N. E. Steenrod, *Foundations of Algebraic Topology*,
  Princeton University Press (1952), `doi:10.1515/9781400877492`.
- A. Hatcher, *Algebraic Topology*, Cambridge University Press (2002), ISBN `0-521-79540-0`.
- W. S. Massey, *A Basic Course in Algebraic Topology*, GTM 127, Springer (1991),
  `doi:10.1007/978-1-4939-9063-4`.
-/

public section

namespace PaperLib.Hypergraph

open _root_.Hypergraph
open scoped Finset

section CubeClosureGeometry

private lemma exists_hammingDist_le_add_le {n : ℕ} {α : Type*} [DecidableEq α]
    {u v : Fin n → α} {a b : ℕ} (h : hammingDist u v ≤ a + b) :
    ∃ w : Fin n → α, hammingDist u w ≤ a ∧ hammingDist w v ≤ b := by
  let S : Finset (Fin n) := Finset.univ.filter (fun j ↦ u j ≠ v j)
  have hS : S.card = hammingDist u v := rfl
  by_cases ha : S.card ≤ a
  · exact ⟨v, hS ▸ ha, by simp⟩
  · obtain ⟨T, hTS, hTa⟩ := Finset.exists_subset_card_eq (Nat.le_of_not_ge ha)
    let w : Fin n → α := fun j ↦ if j ∈ T then v j else u j
    have huw : Finset.univ.filter (fun j ↦ u j ≠ w j) = T := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, w]
      by_cases hj : j ∈ T
      · simp [hj, (Finset.mem_filter.mp (hTS hj)).2]
      · simp [hj]
    have hwv : Finset.univ.filter (fun j ↦ w j ≠ v j) = S \ T := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, S, w]
      by_cases hj : j ∈ T <;> simp [hj]
    refine ⟨w, ?_, ?_⟩
    · change (Finset.univ.filter (fun j ↦ u j ≠ w j)).card ≤ a; rw [huw, hTa]
    · change (Finset.univ.filter (fun j ↦ w j ≠ v j)).card ≤ b
      rw [hwv, Finset.card_sdiff_of_subset hTS, hTa, hS]; omega

/-- Taking the trace on `Set.univ` preserves any hypergraph with nonempty hyperedges. -/
theorem trace_univ_of_hasNonemptyEdges {V : Type*} {G : _root_.Hypergraph V}
    (hG : G.HasNonemptyEdges) : G.trace Set.univ = G := by
  ext x
  · simp
  · simp only [mem_trace_edgeSet_iff, Set.inter_univ]
    exact ⟨fun ⟨_, he, _, h⟩ ↦ h ▸ he, fun hx ↦ ⟨x, hx, hG x hx, rfl⟩⟩

/-- Membership in `closedNeighborhood (gammaCube n) x` holds iff `hammingDist x y ≤ 2`. -/
theorem gammaCube_mem_closedNeighborhood_iff_hammingDist {n : ℕ} {x y : Fin n → Fin 2} :
    y ∈ closedNeighborhood (gammaCube n) x ↔ hammingDist x y ≤ 2 := by
  simp [mem_closedNeighborhood_iff, gammaCube_adj_iff_hammingDist]

/-- Single-step closure of `{x}` in `gammaCube n` equals `cubeBall n x 2`. -/
theorem gammaCube_closureSet_singleton_eq_cubeBall (n : ℕ) (x : Fin n → Fin 2) :
    closureSet (gammaCube n) {x} = cubeBall n x 2 := by
  ext y
  rw [closureSet_singleton_eq_closedNeighborhood,
    gammaCube_mem_closedNeighborhood_iff_hammingDist, mem_cubeBall_iff, hammingDist_comm]

/-- Flipping two coordinates (`hammingDist x x' = 2`) places `x'` in
`closureSet (gammaCube n) {x}`. -/
theorem gammaCube_flip_two_mem_closureSet {n : ℕ} {x x' : Fin n → Fin 2}
    (h : hammingDist x x' = 2) : x' ∈ closureSet (gammaCube n) {x} := by
  rw [gammaCube_closureSet_singleton_eq_cubeBall, mem_cubeBall_iff, hammingDist_comm]; exact h.le

/-- Flipping two coordinates (`hammingDist x x' = 2`) places `x'` in
`closedNeighborhood (gammaCube n) x`. -/
theorem gammaCube_flip_two_mem_closedNeighborhood {n : ℕ} {x x' : Fin n → Fin 2}
    (h : hammingDist x x' = 2) : x' ∈ closedNeighborhood (gammaCube n) x :=
  gammaCube_mem_closedNeighborhood_iff_hammingDist.mpr h.le

/-- For all `m k : ℕ` and `x : Fin m → Fin 2`, `iterClosureSet (gammaCube m) k {x}` equals the
Hamming ball `cubeBall m x (2 * k)`. -/
@[simp] theorem gammaCube_iterClosureSet_singleton (m k : ℕ) (x : Fin m → Fin 2) :
    iterClosureSet (gammaCube m) k {x} = cubeBall m x (2 * k) := by
  induction k with
  | zero => ext z; simp [hammingDist_eq_zero]
  | succ k ih =>
    rw [iterClosureSet_succ_right, ih]; ext z
    rw [mem_closureSet_iff, mem_cubeBall_iff]
    constructor
    · rintro ⟨-, e, he, hze, y, hye, hyx⟩
      have hzy : hammingDist z y ≤ 2 := gammaCube_adj_iff_hammingDist.mp ⟨e, he, hze, hye⟩
      rw [mem_cubeBall_iff] at hyx
      exact (hammingDist_triangle z y x).trans (by omega)
    · intro hzx
      obtain ⟨y, hzy, hyx⟩ := exists_hammingDist_le_add_le (by omega : hammingDist z x ≤ 2 + 2 * k)
      obtain ⟨e, he, hze, hye⟩ := gammaCube_adj_iff_hammingDist.mpr hzy
      exact ⟨Set.mem_univ _, e, he, hze, y, hye, mem_cubeBall_iff.mpr hyx⟩

/-- When `m ≤ 2 * k`, `iterClosureSet (gammaCube m) k {x}` covers all vertices of `gammaCube m`. -/
theorem gammaCube_iterClosureSet_eq_univ {m k : ℕ} (hmk : m ≤ 2 * k) (x : Fin m → Fin 2) :
    iterClosureSet (gammaCube m) k {x} = Set.univ := by
  rw [gammaCube_iterClosureSet_singleton]
  exact Set.eq_univ_of_forall fun z ↦
    ((hammingDist_le_card_fintype (x := z) (y := x)).trans_eq (Fintype.card_fin m)).trans hmk

/-- When `m ≤ 2 * k`, `iterClosureSub (gammaCube m) k {x}` equals `gammaCube m`. -/
theorem gammaCube_iterClosureSub_eq_self {m k : ℕ} (hmk : m ≤ 2 * k) (x : Fin m → Fin 2) :
    iterClosureSub (gammaCube m) k {x} = gammaCube m := by
  rw [iterClosureSub_def, gammaCube_iterClosureSet_eq_univ hmk x]
  exact trace_univ_of_hasNonemptyEdges (hasNonemptyEdges_cube .gamma m)

/-- In `gammaCube (2 * n)`, the `n`-fold closure set of `{x}` is all of `Set.univ`. -/
theorem gammaCube_two_mul_iterClosureSet_singleton (n : ℕ) (x : Fin (2 * n) → Fin 2) :
    iterClosureSet (gammaCube (2 * n)) n {x} = Set.univ :=
  gammaCube_iterClosureSet_eq_univ le_rfl x

/-- In `gammaCube (2 * n)`, the `n`-fold closure subhypergraph of `{x}` equals `gammaCube (2 * n)`.
-/
theorem gammaCube_two_mul_iterClosureSub (n : ℕ) (x : Fin (2 * n) → Fin 2) :
    iterClosureSub (gammaCube (2 * n)) n {x} = gammaCube (2 * n) :=
  gammaCube_iterClosureSub_eq_self le_rfl x

/-- For every `n : ℕ`, adjacency in `boxCube n` holds iff `hammingDist u v ≤ 1`. -/
theorem boxCube_adj_iff_hammingDist_le_one {n : ℕ} {u v : Fin n → Fin 2} :
    (boxCube n).Adj u v ↔ hammingDist u v ≤ 1 := by
  cases n with
  | zero =>
    have he : Set.univ ∈ E(boxCube 0) := by
      have h0 : E(cube .box 0) = {Set.univ} := cube_zero_edgeSet .box
      rw [cube_box] at h0; rw [h0]; exact Set.mem_singleton _
    refine ⟨fun _ ↦ by rw [Subsingleton.elim u v, hammingDist_self]; decide,
      fun _ ↦ ⟨Set.univ, he, Set.mem_univ _, Set.mem_univ _⟩⟩
  | succ n => exact boxCube_adj_iff_hammingDist (Nat.succ_pos n)

/-- Single-step closure of `{x}` in `boxCube n` equals `cubeBall n x 1`. -/
theorem boxCube_closureSet_singleton_eq_cubeBall (n : ℕ) (x : Fin n → Fin 2) :
    closureSet (boxCube n) {x} = cubeBall n x 1 := by
  ext y
  rw [closureSet_singleton_eq_closedNeighborhood, mem_closedNeighborhood_iff, boxCube_vertexSet,
    boxCube_adj_iff_hammingDist_le_one, mem_cubeBall_iff, hammingDist_comm]
  simp

/-- For all `m k : ℕ` and `x : Fin m → Fin 2`, `iterClosureSet (boxCube m) k {x}` equals the
Hamming ball `cubeBall m x k`. -/
@[simp] theorem boxCube_iterClosureSet_singleton (m k : ℕ) (x : Fin m → Fin 2) :
    iterClosureSet (boxCube m) k {x} = cubeBall m x k := by
  induction k with
  | zero => ext z; simp [hammingDist_eq_zero]
  | succ k ih =>
    rw [iterClosureSet_succ_right, ih]; ext z
    rw [mem_closureSet_iff, mem_cubeBall_iff]
    constructor
    · rintro ⟨-, e, he, hze, y, hye, hyx⟩
      have hzy : hammingDist z y ≤ 1 := boxCube_adj_iff_hammingDist_le_one.mp ⟨e, he, hze, hye⟩
      rw [mem_cubeBall_iff] at hyx
      exact (hammingDist_triangle z y x).trans (by omega)
    · intro hzx
      obtain ⟨y, hzy, hyx⟩ := exists_hammingDist_le_add_le (by omega : hammingDist z x ≤ 1 + k)
      obtain ⟨e, he, hze, hye⟩ := boxCube_adj_iff_hammingDist_le_one.mpr hzy
      exact ⟨Set.mem_univ _, e, he, hze, y, hye, mem_cubeBall_iff.mpr hyx⟩

/-- When `m ≤ k`, `iterClosureSet (boxCube m) k {x}` covers all vertices of `boxCube m`. -/
theorem boxCube_iterClosureSet_eq_univ {m k : ℕ} (hmk : m ≤ k) (x : Fin m → Fin 2) :
    iterClosureSet (boxCube m) k {x} = Set.univ := by
  rw [boxCube_iterClosureSet_singleton]
  exact Set.eq_univ_of_forall fun z ↦
    ((hammingDist_le_card_fintype (x := z) (y := x)).trans_eq (Fintype.card_fin m)).trans hmk

/-- When `m ≤ k`, `iterClosureSub (boxCube m) k {x}` equals `boxCube m`. -/
theorem boxCube_iterClosureSub_eq_self {m k : ℕ} (hmk : m ≤ k) (x : Fin m → Fin 2) :
    iterClosureSub (boxCube m) k {x} = boxCube m := by
  rw [iterClosureSub_def, boxCube_iterClosureSet_eq_univ hmk x]
  exact trace_univ_of_hasNonemptyEdges (hasNonemptyEdges_cube .box m)

end CubeClosureGeometry

section Localization

/-- If `hammingDist u v ≤ t * r`, there is a `t`-step sequence from `u` to `v` with consecutive
Hamming distances at most `r`. -/
theorem exists_hammingDist_step_le {n t r : ℕ} {u v : Fin n → Fin 2}
    (h : hammingDist u v ≤ t * r) :
    ∃ p : Fin (t + 1) → Fin n → Fin 2,
      p 0 = u ∧ p (Fin.last t) = v ∧
        ∀ s : Fin t, hammingDist (p s.castSucc) (p s.succ) ≤ r := by
  induction t generalizing u with
  | zero =>
    have huv : u = v := hammingDist_eq_zero.mp (Nat.le_zero.mp (by simpa using h))
    exact ⟨fun _ ↦ u, rfl, huv, fun s ↦ Fin.elim0 s⟩
  | succ t ih =>
    have h' : hammingDist u v ≤ r + t * r := by simpa [Nat.succ_mul, Nat.add_comm] using h
    obtain ⟨w, huw, hwv⟩ := exists_hammingDist_le_add_le h'
    obtain ⟨q, hq0, hqlast, hqstep⟩ := ih hwv
    refine ⟨Fin.cons u q, by simp, ?_, fun s ↦ ?_⟩
    · rw [Fin.cons_last, hqlast]
    · cases s using Fin.cases with
      | zero => simpa [hq0] using huw
      | succ s' => simpa using hqstep s'

/-- If `hammingDist u v ≤ 2 * t`, there exists a `t`-step `(gammaCube n)`-adjacent sequence from `u`
to `v`. -/
theorem exists_chain_adj_gammaCube {n t : ℕ} {u v : Fin n → Fin 2}
    (h : hammingDist u v ≤ 2 * t) :
    ∃ p : Fin (t + 1) → Fin n → Fin 2,
      p 0 = u ∧ p (Fin.last t) = v ∧
        ∀ s : Fin t, (gammaCube n).Adj (p s.castSucc) (p s.succ) := by
  obtain ⟨p, hp0, hplast, hpstep⟩ := exists_hammingDist_step_le (by omega : hammingDist u v ≤ t * 2)
  exact ⟨p, hp0, hplast, fun s ↦ gammaCube_adj_iff_hammingDist.mpr (hpstep s)⟩

/-- If `hammingDist u v ≤ t`, there exists a `t`-step `(boxCube n)`-adjacent sequence from `u` to
`v`. -/
theorem exists_chain_adj_boxCube {n t : ℕ} {u v : Fin n → Fin 2}
    (h : hammingDist u v ≤ t) :
    ∃ p : Fin (t + 1) → Fin n → Fin 2,
      p 0 = u ∧ p (Fin.last t) = v ∧
        ∀ s : Fin t, (boxCube n).Adj (p s.castSucc) (p s.succ) := by
  obtain ⟨p, hp0, hplast, hpstep⟩ := exists_hammingDist_step_le (r := 1) (by simpa using h)
  exact ⟨p, hp0, hplast, fun s ↦ boxCube_adj_iff_hammingDist_le_one.mpr (hpstep s)⟩

/-- For `1 ≤ t` and any `u v : Fin n → Fin 2`, there exists a `t`-step `(timesCube n)`-adjacent
sequence from `u` to `v`. -/
theorem exists_chain_adj_timesCube {n t : ℕ} (ht : 1 ≤ t) (u v : Fin n → Fin 2) :
    ∃ p : Fin (t + 1) → Fin n → Fin 2,
      p 0 = u ∧ p (Fin.last t) = v ∧
        ∀ s : Fin t, (timesCube n).Adj (p s.castSucc) (p s.succ) := by
  refine ⟨fun s ↦ if s = 0 then u else v, by simp, ?_, fun s ↦ timesCube_adj n _ _⟩
  exact ite_eq_right_iff.mpr fun h0 ↦ absurd (congrArg Fin.val h0) (by simp; omega)

/-- Unified existence of a `t`-step adjacent sequence in `cube k n` from `u` to `v`. -/
theorem exists_chain_adj_of_hammingDist_le {k : CubeKind} {n t : ℕ} {u v : Fin n → Fin 2}
    (h : match k with
      | .times => 1 ≤ t
      | .gamma => hammingDist u v ≤ 2 * t
      | .box => hammingDist u v ≤ t) :
    ∃ p : Fin (t + 1) → Fin n → Fin 2,
      p 0 = u ∧ p (Fin.last t) = v ∧
        ∀ s : Fin t, (cube k n).Adj (p s.castSucc) (p s.succ) := by
  cases k with
  | times => exact exists_chain_adj_timesCube h u v
  | gamma => exact exists_chain_adj_gammaCube h
  | box => exact exists_chain_adj_boxCube h

private lemma mem_iterClosureSet_of_adj_chain {V : Type*} {G : _root_.Hypergraph V} {k : CubeKind}
    {n t r : ℕ} {S : Set V} (σ : SingularCube k n G) (p : Fin (t + 1) → Fin n → Fin 2)
    (hp : ∀ s : Fin t, (cube k n).Adj (p s.castSucc) (p s.succ))
    (h0 : (σ ⟨p 0, by simp⟩ : V) ∈ iterClosureSet G r S) :
    (σ ⟨p (Fin.last t), by simp⟩ : V) ∈ iterClosureSet G (r + t) S := by
  have key : ∀ (s : ℕ) (hs : s < t + 1),
      (σ ⟨p ⟨s, hs⟩, by simp⟩ : V) ∈ iterClosureSet G (r + s) S := by
    intro s; induction s with
    | zero => intro _; simpa using h0
    | succ s ih =>
      intro hs; have hs0 : s < t := Nat.lt_of_succ_lt_succ hs
      have ihs := ih (Nat.lt_trans hs0 (Nat.lt_succ_self t))
      let sFin : Fin t := ⟨s, hs0⟩
      obtain ⟨e, he, hprev, hnext⟩ := σ.map_adj (hp sFin) (by simp) (by simp)
      rw [show r + (s + 1) = (r + s) + 1 by omega, iterClosureSet_succ_right]
      exact mem_closureSet_iff.mpr
        ⟨(σ ⟨p sFin.succ, by simp⟩).2, e, he, hnext, (σ ⟨p sFin.castSucc, by simp⟩ : V),
          hprev, ihs⟩
  exact key t (Nat.lt_succ_self t)

private lemma mem_iterInteriorSet_of_adj_chain {V : Type*} {G : _root_.Hypergraph V} {k : CubeKind}
    {n t r : ℕ} {B : Set V} (σ : SingularCube k n G) (p : Fin (t + 1) → Fin n → Fin 2)
    (hp : ∀ s : Fin t, (cube k n).Adj (p s.castSucc) (p s.succ))
    (h0 : (σ ⟨p 0, by simp⟩ : V) ∈ iterInteriorSet G (r + t) B) :
    (σ ⟨p (Fin.last t), by simp⟩ : V) ∈ iterInteriorSet G r B := by
  have key : ∀ (s : ℕ) (hs : s < t + 1),
      (σ ⟨p ⟨s, hs⟩, by simp⟩ : V) ∈ iterInteriorSet G (r + (t - s)) B := by
    intro s; induction s with
    | zero => intro _; simpa using h0
    | succ s ih =>
      intro hs; have hs0 : s < t := Nat.lt_of_succ_lt_succ hs
      have ihs := ih (Nat.lt_trans hs0 (Nat.lt_succ_self t))
      rw [show r + (t - s) = (r + (t - (s + 1))) + 1 by omega] at ihs
      exact σ.mem_iterInteriorSet_of_adj (hp ⟨s, hs0⟩) (by simp) (by simp) ihs
  have hlast := key t (Nat.lt_succ_self t)
  rwa [Nat.sub_self, Nat.add_zero] at hlast

private lemma not_mem_contr_of_midpoint_chains {V : Type*} {G : _root_.Hypergraph V} {k : CubeKind}
    {A B : Set V} {i n : ℕ} (hcov : iterInteriorSet G i A ∪ iterInteriorSet G i B = V(G))
    (σ : SingularCube k n G) {u m v : Fin n → Fin 2}
    (huA : (σ ⟨u, by simp⟩ : V) ∉ A) (hvB : (σ ⟨v, by simp⟩ : V) ∉ B)
    (hp1 : ∃ p : Fin (i + 1) → Fin n → Fin 2, p 0 = u ∧ p (Fin.last i) = m ∧
      ∀ s : Fin i, (cube k n).Adj (p s.castSucc) (p s.succ))
    (hp2 : ∃ p : Fin (i + 1) → Fin n → Fin 2, p 0 = m ∧ p (Fin.last i) = v ∧
      ∀ s : Fin i, (cube k n).Adj (p s.castSucc) (p s.succ)) :
    False := by
  obtain ⟨p1, hp10, hp1last, hp1adj⟩ := hp1
  obtain ⟨p2, hp20, hp2last, hp2adj⟩ := hp2
  have hucl : (σ ⟨p1 0, by simp⟩ : V) ∈ iterClosureSet G 0 (V(G) \ A) := by
    rw [iterClosureSet_zero, hp10]; exact ⟨(σ ⟨u, by simp⟩).2, (σ ⟨u, by simp⟩).2, huA⟩
  have hmcl : (σ ⟨m, by simp⟩ : V) ∈ iterClosureSet G i (V(G) \ A) := by
    have h := mem_iterClosureSet_of_adj_chain σ p1 hp1adj hucl
    rwa [Nat.zero_add, hp1last] at h
  have hcov' : iterInteriorSet G i B ∪ iterInteriorSet G i A = V(G) := Set.union_comm _ _ ▸ hcov
  have hmint : (σ ⟨m, by simp⟩ : V) ∈ iterInteriorSet G i B :=
    ((union_iterInteriorSet_eq_iff G i B A).mp hcov') hmcl
  have hvint : (σ ⟨v, by simp⟩ : V) ∈ iterInteriorSet G 0 B := by
    have h := mem_iterInteriorSet_of_adj_chain (r := 0) σ p2 hp2adj
      (by simpa [hp20, Nat.zero_add] using hmint)
    rwa [hp2last] at h
  rw [iterInteriorSet_zero] at hvint; exact hvB hvint.2

/-- **Unified cubical localization**: if `iterInteriorSet G i A ∪ iterInteriorSet G i B = V(G)` and
either `(k = .times ∧ (1 ≤ i ∨ n = 0))`, `(k = .gamma ∧ n ≤ 4 * i)`, or `(k = .box ∧ n ≤ 2 * i)`,
then every singular cube `σ : SingularCube k n G` satisfies `σ.rangeVertices ⊆ A ∨ σ.rangeVertices
⊆ B`. -/
theorem cube_rangeVertices_subset_of_union_iterInteriorSet {V : Type*} {G : _root_.Hypergraph V}
    {A B : Set V} {i n : ℕ}
    (hcov : iterInteriorSet G i A ∪ iterInteriorSet G i B = V(G)) {k : CubeKind}
    (hk : (k = .times ∧ (1 ≤ i ∨ n = 0)) ∨ (k = .gamma ∧ n ≤ 4 * i) ∨ (k = .box ∧ n ≤ 2 * i))
    (σ : SingularCube k n G) :
    σ.rangeVertices ⊆ A ∨ σ.rangeVertices ⊆ B := by
  by_cases hn0 : n = 0
  · subst hn0
    let x0 : V(cube k 0) := ⟨Fin.elim0, by simp⟩
    have hmem : (σ x0 : V) ∈ iterInteriorSet G i A ∪ iterInteriorSet G i B := by
      rw [hcov]; exact (σ x0).2
    have hpt : (σ x0 : V) ∈ A ∨ (σ x0 : V) ∈ B := by
      cases i with
      | zero =>
        rcases hmem with hA | hB
        · rw [iterInteriorSet_zero] at hA; exact Or.inl hA.2
        · rw [iterInteriorSet_zero] at hB; exact Or.inr hB.2
      | succ i =>
        obtain ⟨e, he, hxe⟩ :=
          (noIsolatedVertices_iff_exists_mem_edgeSet.mp (noIsolatedVertices_cube k 0))
            x0.1 (by simp)
        obtain ⟨e', he', hsub⟩ := σ.map_edge he
        have hx0e' : (σ x0 : V) ∈ e' := hsub (mem_mapVertexSet_iff.mpr ⟨x0, hxe, rfl⟩)
        rcases hmem with hA | hB
        · have h1 := iterInteriorSet_antitone_index_of_pos G le_rfl (Nat.succ_pos i) A hA
          rw [iterInteriorSet_one] at h1
          exact Or.inl ((mem_interiorSet_iff.mp h1).2 e' he' hx0e' hx0e')
        · have h1 := iterInteriorSet_antitone_index_of_pos G le_rfl (Nat.succ_pos i) B hB
          rw [iterInteriorSet_one] at h1
          exact Or.inr ((mem_interiorSet_iff.mp h1).2 e' he' hx0e' hx0e')
    refine hpt.elim (fun hA ↦ Or.inl ?_) (fun hB ↦ Or.inr ?_) <;>
    · intro w hw; obtain ⟨v, rfl⟩ := Hom.mem_rangeVertices_iff.mp hw
      rwa [show v = x0 from Subtype.ext (Subsingleton.elim _ _)]
  · by_contra hnot; rw [not_or] at hnot
    obtain ⟨u, hu, huA⟩ : ∃ u : Fin n → Fin 2, u ∈ V(cube k n) ∧ (σ ⟨u, by simp⟩ : V) ∉ A := by
      obtain ⟨w, hw, hwA⟩ := Set.not_subset.mp hnot.1
      obtain ⟨u, rfl⟩ := Hom.mem_rangeVertices_iff.mp hw; exact ⟨u.1, u.2, hwA⟩
    obtain ⟨v, hv, hvB⟩ : ∃ v : Fin n → Fin 2, v ∈ V(cube k n) ∧ (σ ⟨v, by simp⟩ : V) ∉ B := by
      obtain ⟨w, hw, hwB⟩ := Set.not_subset.mp hnot.2
      obtain ⟨v, rfl⟩ := Hom.mem_rangeVertices_iff.mp hw; exact ⟨v.1, v.2, hwB⟩
    rcases hk with ⟨rfl, hi | hn_zero⟩ | ⟨rfl, hni⟩ | ⟨rfl, hni⟩
    · have hA1 := iterInteriorSet_antitone_index_of_pos G le_rfl hi A
      have hB1 := iterInteriorSet_antitone_index_of_pos G le_rfl hi B
      rw [iterInteriorSet_one] at hA1 hB1
      have hcov1 : interiorSet G A ∪ interiorSet G B = V(G) :=
        Set.Subset.antisymm
          (Set.union_subset (interiorSet_subset_vertexSet G A) (interiorSet_subset_vertexSet G B))
          (hcov ▸ Set.union_subset_union hA1 hB1)
      have huV : (σ ⟨u, hu⟩ : V) ∈ interiorSet G A ∪ interiorSet G B := by
        rw [hcov1]; exact (σ ⟨u, hu⟩).2
      rcases huV with huA_int | huB_int
      · obtain ⟨e, he, hue⟩ :=
          (noIsolatedVertices_iff_exists_mem_edgeSet.mp (noIsolatedVertices_cube .times n)) u hu
        obtain ⟨e', he', hsub⟩ := σ.map_edge he
        have hue' : (σ ⟨u, hu⟩ : V) ∈ e' := hsub (mem_mapVertexSet_iff.mpr ⟨⟨u, hu⟩, hue, rfl⟩)
        exact huA ((mem_interiorSet_iff.mp huA_int).2 e' he' hue' hue')
      · rw [← iterInteriorSet_one] at huB_int
        have hvB' := σ.mem_iterInteriorSet_of_adj (timesCube_adj n u v) hu hv huB_int
        rw [iterInteriorSet_zero] at hvB'; exact hvB hvB'.2
    · exact hn0 hn_zero
    · have huv : hammingDist u v ≤ 2 * i + 2 * i :=
        ((hammingDist_le_card_fintype (x := u) (y := v)).trans_eq (Fintype.card_fin n)).trans
          (by omega)
      obtain ⟨m, hum, hmv⟩ := exists_hammingDist_le_add_le huv
      exact not_mem_contr_of_midpoint_chains hcov σ huA hvB
        (exists_chain_adj_gammaCube hum) (exists_chain_adj_gammaCube hmv)
    · have huv : hammingDist u v ≤ i + i :=
        ((hammingDist_le_card_fintype (x := u) (y := v)).trans_eq (Fintype.card_fin n)).trans
          (by omega)
      obtain ⟨m, hum, hmv⟩ := exists_hammingDist_le_add_le huv
      exact not_mem_contr_of_midpoint_chains hcov σ huA hvB
        (exists_chain_adj_boxCube hum) (exists_chain_adj_boxCube hmv)

/-- Localization for `×`-cubes under a `1`-level interior cover (all dimensions `n`). -/
theorem times_localization {V : Type*} {G : _root_.Hypergraph V} {A B : Set V}
    (hcov : interiorSet G A ∪ interiorSet G B = V(G)) (n : ℕ) (σ : SingularCube .times n G) :
    σ.rangeVertices ⊆ A ∨ σ.rangeVertices ⊆ B :=
  cube_rangeVertices_subset_of_union_iterInteriorSet (i := 1) (by simpa using hcov)
    (Or.inl ⟨rfl, Or.inl le_rfl⟩) σ

/-- Localization for `×`-cubes under an `i`-level interior cover (`1 ≤ i`, all dimensions `n`). -/
theorem times_localization_iter {V : Type*} {G : _root_.Hypergraph V} {A B : Set V} {i : ℕ}
    (hi : 1 ≤ i) (hcov : iterInteriorSet G i A ∪ iterInteriorSet G i B = V(G)) (n : ℕ)
    (σ : SingularCube .times n G) : σ.rangeVertices ⊆ A ∨ σ.rangeVertices ⊆ B :=
  cube_rangeVertices_subset_of_union_iterInteriorSet hcov (Or.inl ⟨rfl, Or.inl hi⟩) σ

/-- Localization for `Γ`-cubes under a `1`-level interior cover (`n ≤ 4`). -/
theorem gamma_localization_one {V : Type*} {G : _root_.Hypergraph V} {A B : Set V}
    (hcov : interiorSet G A ∪ interiorSet G B = V(G)) {n : ℕ} (hn : n ≤ 4)
    (σ : SingularCube .gamma n G) : σ.rangeVertices ⊆ A ∨ σ.rangeVertices ⊆ B :=
  cube_rangeVertices_subset_of_union_iterInteriorSet (i := 1) (by simpa using hcov)
    (Or.inr (Or.inl ⟨rfl, by omega⟩)) σ

/-- Localization for `Γ`-cubes under an `i`-level interior cover (`n ≤ 4 * i`). -/
theorem gamma_localization_iter {V : Type*} {G : _root_.Hypergraph V} {A B : Set V} {i : ℕ}
    (hcov : iterInteriorSet G i A ∪ iterInteriorSet G i B = V(G)) {n : ℕ} (hn : n ≤ 4 * i)
    (σ : SingularCube .gamma n G) : σ.rangeVertices ⊆ A ∨ σ.rangeVertices ⊆ B :=
  cube_rangeVertices_subset_of_union_iterInteriorSet hcov (Or.inr (Or.inl ⟨rfl, hn⟩)) σ

/-- Localization for `□`-cubes under a `1`-level interior cover (`n ≤ 2`). -/
theorem box_localization_one {V : Type*} {G : _root_.Hypergraph V} {A B : Set V}
    (hcov : interiorSet G A ∪ interiorSet G B = V(G)) {n : ℕ} (hn : n ≤ 2)
    (σ : SingularCube .box n G) : σ.rangeVertices ⊆ A ∨ σ.rangeVertices ⊆ B :=
  cube_rangeVertices_subset_of_union_iterInteriorSet (i := 1) (by simpa using hcov)
    (Or.inr (Or.inr ⟨rfl, by omega⟩)) σ

/-- Localization for `□`-cubes under an `i`-level interior cover (`n ≤ 2 * i`). -/
theorem box_localization_iter {V : Type*} {G : _root_.Hypergraph V} {A B : Set V} {i : ℕ}
    (hcov : iterInteriorSet G i A ∪ iterInteriorSet G i B = V(G)) {n : ℕ} (hn : n ≤ 2 * i)
    (σ : SingularCube .box n G) : σ.rangeVertices ⊆ A ∨ σ.rangeVertices ⊆ B :=
  cube_rangeVertices_subset_of_union_iterInteriorSet hcov (Or.inr (Or.inr ⟨rfl, hn⟩)) σ

/-- If every singular `(n, k)`-cube of `G` maps into `A` or `B`, then the subchain groups
`C_n^*(G|_A)` and `C_n^*(G|_B)` generate `C_n^*(G)`. -/
theorem chain_eq_sup_of_cube_cover {V : Type*} {G : _root_.Hypergraph V} {A B : Set V}
    {k : CubeKind} {n : ℕ}
    (hcov : ∀ σ : SingularCube k n G, σ.rangeVertices ⊆ A ∨ σ.rangeVertices ⊆ B) :
    (chainMap k n (traceInclusion G A)).range ⊔ (chainMap k n (traceInclusion G B)).range = ⊤ := by
  classical
  rw [← relSubchain_def, ← relSubchain_def, eq_top_iff]
  intro c _
  set f := chainEquivNondeg k n G c
  let cA := (chainEquivNondeg k n G).symm (f.filter fun τ ↦ τ.1.rangeVertices ⊆ A)
  let cB := (chainEquivNondeg k n G).symm (f.filter fun τ ↦ ¬ τ.1.rangeVertices ⊆ A)
  have hc : cA + cB = c := by
    apply (chainEquivNondeg k n G).injective
    simp [cA, cB, f, Finsupp.filter_add_filter_not]
  have hcA : cA ∈ relSubchain k n G A := by
    rw [mem_relSubchain_iff]; intro τ hτ
    have h1 : f.filter (fun σ ↦ σ.1.rangeVertices ⊆ A) τ ≠ 0 := by simpa [cA] using hτ
    by_contra hnot; exact h1 (Finsupp.filter_apply_neg _ _ hnot)
  have hcB : cB ∈ relSubchain k n G B := by
    rw [mem_relSubchain_iff]; intro τ hτ
    have h1 : f.filter (fun σ ↦ ¬ σ.1.rangeVertices ⊆ A) τ ≠ 0 := by simpa [cB] using hτ
    have hnot : ¬ τ.1.rangeVertices ⊆ A :=
      fun hA ↦ h1 (Finsupp.filter_apply_neg _ _ (not_not.mpr hA))
    exact (hcov τ.1).resolve_left hnot
  exact hc ▸ add_mem (AddSubgroup.mem_sup_left hcA) (AddSubgroup.mem_sup_right hcB)

/-- Chain-group localization under an `i`-level interior cover: `C_n^*(G|_A) ⊔ C_n^*(G|_B) = ⊤`. -/
theorem chain_eq_sup_of_union_iterInteriorSet {V : Type*} {G : _root_.Hypergraph V} {A B : Set V}
    {i n : ℕ} (hcov : iterInteriorSet G i A ∪ iterInteriorSet G i B = V(G)) {k : CubeKind}
    (hk : (k = .times ∧ (1 ≤ i ∨ n = 0)) ∨ (k = .gamma ∧ n ≤ 4 * i) ∨ (k = .box ∧ n ≤ 2 * i)) :
    (chainMap k n (traceInclusion G A)).range ⊔ (chainMap k n (traceInclusion G B)).range = ⊤ :=
  chain_eq_sup_of_cube_cover fun σ ↦
    cube_rangeVertices_subset_of_union_iterInteriorSet hcov hk σ

end Localization

section ExcisionIsomorphisms

/-- Closure-in-interior containment `cl(S₁) ⊆ int(S₂)` yields an interior cover
`int(S₂) ∪ int(V(G) \ S₁) = V(G)`. -/
theorem union_interiorSet_of_closureSet_subset {V : Type*} {G : _root_.Hypergraph V}
    {S₁ S₂ : Set V} (hS₁ : S₁ ⊆ V(G)) (hcl : closureSet G S₁ ⊆ interiorSet G S₂) :
    interiorSet G S₂ ∪ interiorSet G (V(G) \ S₁) = V(G) := by
  rw [union_interiorSet_eq_iff G S₂ (V(G) \ S₁), sdiff_sdiff_eq_self hS₁]; exact hcl

/-- Iterated closure-in-interior containment `cl^i(S₁) ⊆ int^i(S₂)` yields an `i`-level interior
cover `int^i(S₂) ∪ int^i(V(G) \ S₁) = V(G)`. -/
theorem union_iterInteriorSet_of_iterClosureSet_subset {V : Type*} {G : _root_.Hypergraph V}
    {i : ℕ} {S₁ S₂ : Set V} (hS₁ : S₁ ⊆ V(G))
    (hcl : iterClosureSet G i S₁ ⊆ iterInteriorSet G i S₂) :
    iterInteriorSet G i S₂ ∪ iterInteriorSet G i (V(G) \ S₁) = V(G) := by
  rw [union_iterInteriorSet_eq_iff G i S₂ (V(G) \ S₁), sdiff_sdiff_eq_self hS₁]; exact hcl

/-- **Full excision for `×`-homology (interior-cover form)** in every degree `n : ℕ`. -/
@[expose] noncomputable def timesExcisionCoverEquiv {V : Type*} {G : _root_.Hypergraph V}
    {A B : Set V} (hcov : interiorSet G A ∪ interiorSet G B = V(G)) (n : ℕ) :
    RelHomology .times n (G.trace B) (V(G.trace B) ∩ A) ≃+ RelHomology .times n G A :=
  AddEquiv.ofBijective _
    (relHomologyMap_traceInclusion_bijective fun m _ ↦ times_localization hcov m)

/-- Evaluating `timesExcisionCoverEquiv` agrees with `relHomologyMap`. -/
theorem timesExcisionCoverEquiv_apply {V : Type*} {G : _root_.Hypergraph V} {A B : Set V}
    (hcov : interiorSet G A ∪ interiorSet G B = V(G)) (n : ℕ)
    (x : RelHomology .times n (G.trace B) (V(G.trace B) ∩ A)) :
    timesExcisionCoverEquiv hcov n x =
      relHomologyMap .times n (traceInclusion G B)
        (mapVertexSet_traceInclusion_inter_subset G A B) x := rfl

/-- **Full excision for `×`-homology (excised-subset form)** in every degree `n : ℕ`. -/
@[expose] noncomputable def timesExcisionEquiv {V : Type*} {G : _root_.Hypergraph V}
    {S₁ S₂ : Set V} (hS₁ : S₁ ⊆ V(G)) (hcl : closureSet G S₁ ⊆ interiorSet G S₂) (n : ℕ) :
    RelHomology .times n (G.trace (V(G) \ S₁)) (V(G.trace (V(G) \ S₁)) ∩ S₂) ≃+
      RelHomology .times n G S₂ :=
  timesExcisionCoverEquiv (union_interiorSet_of_closureSet_subset hS₁ hcl) n

/-- Evaluating `timesExcisionEquiv` agrees with `relHomologyMap`. -/
theorem timesExcisionEquiv_apply {V : Type*} {G : _root_.Hypergraph V} {S₁ S₂ : Set V}
    (hS₁ : S₁ ⊆ V(G)) (hcl : closureSet G S₁ ⊆ interiorSet G S₂) (n : ℕ)
    (x : RelHomology .times n (G.trace (V(G) \ S₁)) (V(G.trace (V(G) \ S₁)) ∩ S₂)) :
    timesExcisionEquiv hS₁ hcl n x =
      relHomologyMap .times n (traceInclusion G (V(G) \ S₁))
        (mapVertexSet_traceInclusion_inter_subset G S₂ (V(G) \ S₁)) x := rfl

/-- Full excision for `×`-homology under an `i`-level interior cover (`1 ≤ i`). -/
@[expose] noncomputable def timesExcisionIterCoverEquiv {V : Type*} {G : _root_.Hypergraph V}
    {A B : Set V} {i : ℕ} (hi : 1 ≤ i)
    (hcov : iterInteriorSet G i A ∪ iterInteriorSet G i B = V(G)) (n : ℕ) :
    RelHomology .times n (G.trace B) (V(G.trace B) ∩ A) ≃+ RelHomology .times n G A :=
  AddEquiv.ofBijective _
    (relHomologyMap_traceInclusion_bijective fun m _ ↦ times_localization_iter hi hcov m)

/-- Evaluating `timesExcisionIterCoverEquiv` agrees with `relHomologyMap`. -/
theorem timesExcisionIterCoverEquiv_apply {V : Type*} {G : _root_.Hypergraph V} {A B : Set V}
    {i : ℕ} (hi : 1 ≤ i) (hcov : iterInteriorSet G i A ∪ iterInteriorSet G i B = V(G)) (n : ℕ)
    (x : RelHomology .times n (G.trace B) (V(G.trace B) ∩ A)) :
    timesExcisionIterCoverEquiv hi hcov n x =
      relHomologyMap .times n (traceInclusion G B)
        (mapVertexSet_traceInclusion_inter_subset G A B) x := rfl

/-- Full excision for `×`-homology under an `i`-level closure-interior condition (`1 ≤ i`). -/
@[expose] noncomputable def timesExcisionIterEquiv {V : Type*} {G : _root_.Hypergraph V} {i : ℕ}
    {S₁ S₂ : Set V} (hi : 1 ≤ i) (hS₁ : S₁ ⊆ V(G))
    (hcl : iterClosureSet G i S₁ ⊆ iterInteriorSet G i S₂) (n : ℕ) :
    RelHomology .times n (G.trace (V(G) \ S₁)) (V(G.trace (V(G) \ S₁)) ∩ S₂) ≃+
      RelHomology .times n G S₂ :=
  timesExcisionIterCoverEquiv hi (union_iterInteriorSet_of_iterClosureSet_subset hS₁ hcl) n

/-- Evaluating `timesExcisionIterEquiv` agrees with `relHomologyMap`. -/
theorem timesExcisionIterEquiv_apply {V : Type*} {G : _root_.Hypergraph V} {i : ℕ} {S₁ S₂ : Set V}
    (hi : 1 ≤ i) (hS₁ : S₁ ⊆ V(G)) (hcl : iterClosureSet G i S₁ ⊆ iterInteriorSet G i S₂) (n : ℕ)
    (x : RelHomology .times n (G.trace (V(G) \ S₁)) (V(G.trace (V(G) \ S₁)) ∩ S₂)) :
    timesExcisionIterEquiv hi hS₁ hcl n x =
      relHomologyMap .times n (traceInclusion G (V(G) \ S₁))
        (mapVertexSet_traceInclusion_inter_subset G S₂ (V(G) \ S₁)) x := rfl

/-- **Excision-like isomorphism for `Γ`-homology (1-level interior-cover form)** for `n < 4`. -/
@[expose] noncomputable def gammaExcisionOneCoverEquiv {V : Type*} {G : _root_.Hypergraph V}
    {A B : Set V} (hcov : interiorSet G A ∪ interiorSet G B = V(G)) {n : ℕ} (hn : n < 4) :
    RelHomology .gamma n (G.trace B) (V(G.trace B) ∩ A) ≃+ RelHomology .gamma n G A :=
  AddEquiv.ofBijective _ (relHomologyMap_traceInclusion_bijective fun m hm ↦
    gamma_localization_one hcov (by rcases hm with rfl | rfl <;> omega))

/-- Evaluating `gammaExcisionOneCoverEquiv` agrees with `relHomologyMap`. -/
theorem gammaExcisionOneCoverEquiv_apply {V : Type*} {G : _root_.Hypergraph V} {A B : Set V}
    (hcov : interiorSet G A ∪ interiorSet G B = V(G)) {n : ℕ} (hn : n < 4)
    (x : RelHomology .gamma n (G.trace B) (V(G.trace B) ∩ A)) :
    gammaExcisionOneCoverEquiv hcov hn x =
      relHomologyMap .gamma n (traceInclusion G B)
        (mapVertexSet_traceInclusion_inter_subset G A B) x := rfl

/-- **Excision-like isomorphism for `Γ`-homology (1-level excised-subset form)** for `n < 4`. -/
@[expose] noncomputable def gammaExcisionOneEquiv {V : Type*} {G : _root_.Hypergraph V}
    {S₁ S₂ : Set V} (hS₁ : S₁ ⊆ V(G)) (hcl : closureSet G S₁ ⊆ interiorSet G S₂) {n : ℕ}
    (hn : n < 4) :
    RelHomology .gamma n (G.trace (V(G) \ S₁)) (V(G.trace (V(G) \ S₁)) ∩ S₂) ≃+
      RelHomology .gamma n G S₂ :=
  gammaExcisionOneCoverEquiv (union_interiorSet_of_closureSet_subset hS₁ hcl) hn

/-- Evaluating `gammaExcisionOneEquiv` agrees with `relHomologyMap`. -/
theorem gammaExcisionOneEquiv_apply {V : Type*} {G : _root_.Hypergraph V} {S₁ S₂ : Set V}
    (hS₁ : S₁ ⊆ V(G)) (hcl : closureSet G S₁ ⊆ interiorSet G S₂) {n : ℕ} (hn : n < 4)
    (x : RelHomology .gamma n (G.trace (V(G) \ S₁)) (V(G.trace (V(G) \ S₁)) ∩ S₂)) :
    gammaExcisionOneEquiv hS₁ hcl hn x =
      relHomologyMap .gamma n (traceInclusion G (V(G) \ S₁))
        (mapVertexSet_traceInclusion_inter_subset G S₂ (V(G) \ S₁)) x := rfl

/-- **Excision-like isomorphism for `Γ`-homology (`i`-level interior-cover form)** for `n < 4 * i`.
-/
@[expose] noncomputable def gammaExcisionIterCoverEquiv {V : Type*} {G : _root_.Hypergraph V}
    {A B : Set V} {i : ℕ} (hcov : iterInteriorSet G i A ∪ iterInteriorSet G i B = V(G)) {n : ℕ}
    (hn : n < 4 * i) :
    RelHomology .gamma n (G.trace B) (V(G.trace B) ∩ A) ≃+ RelHomology .gamma n G A :=
  AddEquiv.ofBijective _ (relHomologyMap_traceInclusion_bijective fun m hm ↦
    gamma_localization_iter hcov (by rcases hm with rfl | rfl <;> omega))

/-- Evaluating `gammaExcisionIterCoverEquiv` agrees with `relHomologyMap`. -/
theorem gammaExcisionIterCoverEquiv_apply {V : Type*} {G : _root_.Hypergraph V} {A B : Set V}
    {i : ℕ} (hcov : iterInteriorSet G i A ∪ iterInteriorSet G i B = V(G)) {n : ℕ}
    (hn : n < 4 * i) (x : RelHomology .gamma n (G.trace B) (V(G.trace B) ∩ A)) :
    gammaExcisionIterCoverEquiv hcov hn x =
      relHomologyMap .gamma n (traceInclusion G B)
        (mapVertexSet_traceInclusion_inter_subset G A B) x := rfl

/-- **Excision-like isomorphism for `Γ`-homology (`i`-level excised-subset form)** for `n < 4 * i`.
-/
@[expose] noncomputable def gammaExcisionIterEquiv {V : Type*} {G : _root_.Hypergraph V} {i : ℕ}
    {S₁ S₂ : Set V} (hS₁ : S₁ ⊆ V(G)) (hcl : iterClosureSet G i S₁ ⊆ iterInteriorSet G i S₂)
    {n : ℕ} (hn : n < 4 * i) :
    RelHomology .gamma n (G.trace (V(G) \ S₁)) (V(G.trace (V(G) \ S₁)) ∩ S₂) ≃+
      RelHomology .gamma n G S₂ :=
  gammaExcisionIterCoverEquiv (union_iterInteriorSet_of_iterClosureSet_subset hS₁ hcl) hn

/-- Evaluating `gammaExcisionIterEquiv` agrees with `relHomologyMap`. -/
theorem gammaExcisionIterEquiv_apply {V : Type*} {G : _root_.Hypergraph V} {i : ℕ} {S₁ S₂ : Set V}
    (hS₁ : S₁ ⊆ V(G)) (hcl : iterClosureSet G i S₁ ⊆ iterInteriorSet G i S₂) {n : ℕ}
    (hn : n < 4 * i)
    (x : RelHomology .gamma n (G.trace (V(G) \ S₁)) (V(G.trace (V(G) \ S₁)) ∩ S₂)) :
    gammaExcisionIterEquiv hS₁ hcl hn x =
      relHomologyMap .gamma n (traceInclusion G (V(G) \ S₁))
        (mapVertexSet_traceInclusion_inter_subset G S₂ (V(G) \ S₁)) x := rfl

/-- **Excision-like isomorphism for `□`-homology (1-level interior-cover form)** for `n < 2`. -/
@[expose] noncomputable def boxExcisionOneCoverEquiv {V : Type*} {G : _root_.Hypergraph V}
    {A B : Set V} (hcov : interiorSet G A ∪ interiorSet G B = V(G)) {n : ℕ} (hn : n < 2) :
    RelHomology .box n (G.trace B) (V(G.trace B) ∩ A) ≃+ RelHomology .box n G A :=
  AddEquiv.ofBijective _ (relHomologyMap_traceInclusion_bijective fun m hm ↦
    box_localization_one hcov (by rcases hm with rfl | rfl <;> omega))

/-- Evaluating `boxExcisionOneCoverEquiv` agrees with `relHomologyMap`. -/
theorem boxExcisionOneCoverEquiv_apply {V : Type*} {G : _root_.Hypergraph V} {A B : Set V}
    (hcov : interiorSet G A ∪ interiorSet G B = V(G)) {n : ℕ} (hn : n < 2)
    (x : RelHomology .box n (G.trace B) (V(G.trace B) ∩ A)) :
    boxExcisionOneCoverEquiv hcov hn x =
      relHomologyMap .box n (traceInclusion G B)
        (mapVertexSet_traceInclusion_inter_subset G A B) x := rfl

/-- **Excision-like isomorphism for `□`-homology (1-level excised-subset form)** for `n < 2`. -/
@[expose] noncomputable def boxExcisionOneEquiv {V : Type*} {G : _root_.Hypergraph V}
    {S₁ S₂ : Set V} (hS₁ : S₁ ⊆ V(G)) (hcl : closureSet G S₁ ⊆ interiorSet G S₂) {n : ℕ}
    (hn : n < 2) :
    RelHomology .box n (G.trace (V(G) \ S₁)) (V(G.trace (V(G) \ S₁)) ∩ S₂) ≃+
      RelHomology .box n G S₂ :=
  boxExcisionOneCoverEquiv (union_interiorSet_of_closureSet_subset hS₁ hcl) hn

/-- Evaluating `boxExcisionOneEquiv` agrees with `relHomologyMap`. -/
theorem boxExcisionOneEquiv_apply {V : Type*} {G : _root_.Hypergraph V} {S₁ S₂ : Set V}
    (hS₁ : S₁ ⊆ V(G)) (hcl : closureSet G S₁ ⊆ interiorSet G S₂) {n : ℕ} (hn : n < 2)
    (x : RelHomology .box n (G.trace (V(G) \ S₁)) (V(G.trace (V(G) \ S₁)) ∩ S₂)) :
    boxExcisionOneEquiv hS₁ hcl hn x =
      relHomologyMap .box n (traceInclusion G (V(G) \ S₁))
        (mapVertexSet_traceInclusion_inter_subset G S₂ (V(G) \ S₁)) x := rfl

/-- **Excision-like isomorphism for `□`-homology (`i`-level interior-cover form)** for `n < 2 * i`.
-/
@[expose] noncomputable def boxExcisionIterCoverEquiv {V : Type*} {G : _root_.Hypergraph V}
    {A B : Set V} {i : ℕ} (hcov : iterInteriorSet G i A ∪ iterInteriorSet G i B = V(G)) {n : ℕ}
    (hn : n < 2 * i) :
    RelHomology .box n (G.trace B) (V(G.trace B) ∩ A) ≃+ RelHomology .box n G A :=
  AddEquiv.ofBijective _ (relHomologyMap_traceInclusion_bijective fun m hm ↦
    box_localization_iter hcov (by rcases hm with rfl | rfl <;> omega))

/-- Evaluating `boxExcisionIterCoverEquiv` agrees with `relHomologyMap`. -/
theorem boxExcisionIterCoverEquiv_apply {V : Type*} {G : _root_.Hypergraph V} {A B : Set V}
    {i : ℕ} (hcov : iterInteriorSet G i A ∪ iterInteriorSet G i B = V(G)) {n : ℕ}
    (hn : n < 2 * i) (x : RelHomology .box n (G.trace B) (V(G.trace B) ∩ A)) :
    boxExcisionIterCoverEquiv hcov hn x =
      relHomologyMap .box n (traceInclusion G B)
        (mapVertexSet_traceInclusion_inter_subset G A B) x := rfl

/-- **Excision-like isomorphism for `□`-homology (`i`-level excised-subset form)** for `n < 2 * i`.
-/
@[expose] noncomputable def boxExcisionIterEquiv {V : Type*} {G : _root_.Hypergraph V} {i : ℕ}
    {S₁ S₂ : Set V} (hS₁ : S₁ ⊆ V(G)) (hcl : iterClosureSet G i S₁ ⊆ iterInteriorSet G i S₂)
    {n : ℕ} (hn : n < 2 * i) :
    RelHomology .box n (G.trace (V(G) \ S₁)) (V(G.trace (V(G) \ S₁)) ∩ S₂) ≃+
      RelHomology .box n G S₂ :=
  boxExcisionIterCoverEquiv (union_iterInteriorSet_of_iterClosureSet_subset hS₁ hcl) hn

/-- Evaluating `boxExcisionIterEquiv` agrees with `relHomologyMap`. -/
theorem boxExcisionIterEquiv_apply {V : Type*} {G : _root_.Hypergraph V} {i : ℕ} {S₁ S₂ : Set V}
    (hS₁ : S₁ ⊆ V(G)) (hcl : iterClosureSet G i S₁ ⊆ iterInteriorSet G i S₂) {n : ℕ}
    (hn : n < 2 * i)
    (x : RelHomology .box n (G.trace (V(G) \ S₁)) (V(G.trace (V(G) \ S₁)) ∩ S₂)) :
    boxExcisionIterEquiv hS₁ hcl hn x =
      relHomologyMap .box n (traceInclusion G (V(G) \ S₁))
        (mapVertexSet_traceInclusion_inter_subset G S₂ (V(G) \ S₁)) x := rfl

/-- Corollary of `boxExcisionIterCoverEquiv`: for `1 ≤ i` and `n < i + 1`, `□`-homology satisfies
the interior-cover excision-like isomorphism. -/
@[expose] noncomputable def boxExcisionIterCoverSuccEquiv {V : Type*} {G : _root_.Hypergraph V}
    {A B : Set V} {i : ℕ} (hi : 1 ≤ i)
    (hcov : iterInteriorSet G i A ∪ iterInteriorSet G i B = V(G)) {n : ℕ} (hn : n < i + 1) :
    RelHomology .box n (G.trace B) (V(G.trace B) ∩ A) ≃+ RelHomology .box n G A :=
  boxExcisionIterCoverEquiv hcov (by omega)

/-- Evaluating `boxExcisionIterCoverSuccEquiv` agrees with `relHomologyMap`. -/
theorem boxExcisionIterCoverSuccEquiv_apply {V : Type*} {G : _root_.Hypergraph V} {A B : Set V}
    {i : ℕ} (hi : 1 ≤ i) (hcov : iterInteriorSet G i A ∪ iterInteriorSet G i B = V(G)) {n : ℕ}
    (hn : n < i + 1) (x : RelHomology .box n (G.trace B) (V(G.trace B) ∩ A)) :
    boxExcisionIterCoverSuccEquiv hi hcov hn x =
      relHomologyMap .box n (traceInclusion G B)
        (mapVertexSet_traceInclusion_inter_subset G A B) x := rfl

/-- Corollary of `boxExcisionIterEquiv`: for `1 ≤ i` and `n < i + 1`, `□`-homology satisfies the
excised-subset excision-like isomorphism. -/
@[expose] noncomputable def boxExcisionIterSuccEquiv {V : Type*} {G : _root_.Hypergraph V} {i : ℕ}
    {S₁ S₂ : Set V} (hi : 1 ≤ i) (hS₁ : S₁ ⊆ V(G))
    (hcl : iterClosureSet G i S₁ ⊆ iterInteriorSet G i S₂) {n : ℕ} (hn : n < i + 1) :
    RelHomology .box n (G.trace (V(G) \ S₁)) (V(G.trace (V(G) \ S₁)) ∩ S₂) ≃+
      RelHomology .box n G S₂ :=
  boxExcisionIterEquiv hS₁ hcl (by omega)

/-- Evaluating `boxExcisionIterSuccEquiv` agrees with `relHomologyMap`. -/
theorem boxExcisionIterSuccEquiv_apply {V : Type*} {G : _root_.Hypergraph V} {i : ℕ}
    {S₁ S₂ : Set V} (hi : 1 ≤ i) (hS₁ : S₁ ⊆ V(G))
    (hcl : iterClosureSet G i S₁ ⊆ iterInteriorSet G i S₂) {n : ℕ} (hn : n < i + 1)
    (x : RelHomology .box n (G.trace (V(G) \ S₁)) (V(G.trace (V(G) \ S₁)) ∩ S₂)) :
    boxExcisionIterSuccEquiv hi hS₁ hcl hn x =
      relHomologyMap .box n (traceInclusion G (V(G) \ S₁))
        (mapVertexSet_traceInclusion_inter_subset G S₂ (V(G) \ S₁)) x := rfl

end ExcisionIsomorphisms

end PaperLib.Hypergraph
