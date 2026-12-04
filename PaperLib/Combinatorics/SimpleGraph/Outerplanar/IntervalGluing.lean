/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SimpleGraph.Outerplanar.IntervalBase

/-!
# Interval Separator Gluing, Separator Geometry, and Neighbor-Count Bounds

Provides general neighborhood cardinality bounds, sub-interval degree preservation and external
degree bounds, separator existence, chordless transfer, and two-piece interval coloring gluing on
`SimpleGraph` and `Fin m` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
1. Universe-polymorphic `Finset` and strictly monotone neighbor-count lower bounds
   (`PaperLib.SimpleGraph.card_le_ncard_neighborSet`,
   `PaperLib.SimpleGraph.le_ncard_neighborSet_of_strictMono`), sub-interval degree monotonicity,
   preservation, and external-neighbor degree bounds
   (`PaperLib.SimpleGraph.ncard_neighborSet_comap_finSubinterval_add_card_le`,
   `PaperLib.SimpleGraph.ncard_neighborSet_comap_finSubinterval_add_le_of_strictMono`).
2. Existence of maximum and minimum interior separators in non-crossing interval graphs and general
   chordless transfer from suffix sub-intervals
   (`PaperLib.SimpleGraph.isChordlessInterval_of_comap_finSubinterval_one`).
3. General two-piece interval coloring gluing
   (`PaperLib.SimpleGraph.isIntervalExtensionColoring_glue`) across any interior separator `s`
   without non-root cross-edges, together with endpoint and interior unique-neighbor-color lemmas.

All public declarations live in `namespace PaperLib.SimpleGraph`.

## Main declarations

- **Neighbor-count and sub-interval degree bounds**:
  `PaperLib.SimpleGraph.ncard_neighborSet_comap_finSubinterval_le`,
  `PaperLib.SimpleGraph.ncard_neighborSet_comap_finSubinterval_eq_of_subset`,
  `PaperLib.SimpleGraph.card_le_ncard_neighborSet`,
  `PaperLib.SimpleGraph.le_ncard_neighborSet_of_strictMono`,
  `PaperLib.SimpleGraph.ncard_neighborSet_comap_finSubinterval_add_card_le`,
  `PaperLib.SimpleGraph.ncard_neighborSet_comap_finSubinterval_add_le_of_strictMono`.
- **Separator geometry and chordless transfer**:
  `PaperLib.SimpleGraph.IsNoncrossingInterval.exists_max_interior_neighbor_zero`,
  `PaperLib.SimpleGraph.IsNoncrossingInterval.exists_min_left_neighbor`,
  `PaperLib.SimpleGraph.isChordlessInterval_of_comap_finSubinterval_one`.
- **Interval separator gluing**:
  `PaperLib.SimpleGraph.glueFinColoring`,
  `PaperLib.SimpleGraph.glueFinColoring_of_le`,
  `PaperLib.SimpleGraph.glueFinColoring_of_ge`,
  `PaperLib.SimpleGraph.isIntervalExtensionColoring_glue`,
  `PaperLib.SimpleGraph.unique_neighbor_at_zero`,
  `PaperLib.SimpleGraph.unique_neighbor_at_last`,
  `PaperLib.SimpleGraph.unique_neighbor_at_interior_left`,
  `PaperLib.SimpleGraph.unique_neighbor_at_interior_right`.

## References

* H. Whitney (1932), *Non-Separable and Planar Graphs*, Transactions of the American Mathematical
  Society, doi:10.1090/s0002-9947-1932-1501641-2.
* M. M. Sysło (1979), *Characterizations of outerplanar graphs*, Discrete Mathematics **26**,
  no. 1, 47–53, doi:10.1016/0012-365x(79)90060-8.
* C. Thomassen (1994), *Every Planar Graph Is 5-Choosable*, Journal of Combinatorial Theory,
  Series B, doi:10.1006/jctb.1994.1062.
* J. A. Bondy and U. S. R. Murty (2007), *Graph Theory*, Graduate Texts in Mathematics **244**,
  Springer, doi:10.1007/978-1-84628-970-5.
* R. Diestel (2017), *Graph Theory*, 5th ed., Graduate Texts in Mathematics **173**, Springer,
  doi:10.1007/978-3-662-53622-3.

## Tags

simple graph, outerplanar graph, non-crossing interval, separator gluing, conflict-free coloring
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### 1. Neighbor-Count and Sub-Interval Degree Bounds -/

section NeighborAndSubintervalBounds

/-- Degree monotonic inequality when restricting to a contiguous sub-interval. -/
theorem ncard_neighborSet_comap_finSubinterval_le {m a k : ℕ} (H : SimpleGraph (Fin m))
    (hak : a + k ≤ m) (t : Fin k) :
    ((H.comap (finSubintervalOrderEmb hak).toEmbedding).neighborSet t).ncard ≤
      (H.neighborSet (finSubintervalOrderEmb hak t)).ncard := by
  have hsub : (finSubintervalOrderEmb hak) ''
      ((H.comap (finSubintervalOrderEmb hak).toEmbedding).neighborSet t) ⊆
      H.neighborSet (finSubintervalOrderEmb hak t) := by
    rintro _ ⟨u, hu, rfl⟩
    exact hu
  rw [← Set.ncard_image_of_injective _ (finSubintervalOrderEmb hak).injective]
  exact Set.ncard_le_ncard hsub (Set.toFinite _)

/-- Degree equality on a sub-interval when all neighbors of `finSubintervalOrderEmb hak t` in `H`
lie inside `[a, a + k - 1]`. -/
theorem ncard_neighborSet_comap_finSubinterval_eq_of_subset {m a k : ℕ} (H : SimpleGraph (Fin m))
    (hak : a + k ≤ m) (t : Fin k)
    (hsub : ∀ u : Fin m, H.Adj (finSubintervalOrderEmb hak t) u → a ≤ u.val ∧ u.val < a + k) :
    ((H.comap (finSubintervalOrderEmb hak).toEmbedding).neighborSet t).ncard =
      (H.neighborSet (finSubintervalOrderEmb hak t)).ncard := by
  have himg : (finSubintervalOrderEmb hak) ''
      ((H.comap (finSubintervalOrderEmb hak).toEmbedding).neighborSet t) =
      H.neighborSet (finSubintervalOrderEmb hak t) := by
    ext u
    simp only [Set.mem_image, mem_neighborSet, comap_adj]
    refine ⟨fun ⟨x, hx, hxu⟩ ↦ hxu ▸ hx, fun hu ↦ ?_⟩
    obtain ⟨hau, hult⟩ := hsub u hu
    refine ⟨⟨u.val - a, by omega⟩, ?_, Fin.ext (by simp [finSubintervalOrderEmb_val]; omega)⟩
    change H.Adj (finSubintervalOrderEmb hak t) (finSubintervalOrderEmb hak ⟨u.val - a, by omega⟩)
    have heq : finSubintervalOrderEmb hak ⟨u.val - a, by omega⟩ = u :=
      Fin.ext (by simp [finSubintervalOrderEmb_val]; omega)
    rwa [heq]
  rw [← Set.ncard_image_of_injective _ (finSubintervalOrderEmb hak).injective, himg]

/-- Any finite set `S` of neighbors of `v` in `G` has cardinality at most
`(G.neighborSet v).ncard` whenever `G.neighborSet v` is finite. -/
theorem card_le_ncard_neighborSet {V : Type*} {G : SimpleGraph V} {v : V} {S : Finset V}
    (hS : ∀ u ∈ S, G.Adj v u) [Finite (G.neighborSet v)] :
    S.card ≤ (G.neighborSet v).ncard := by
  rw [← Set.ncard_coe_finset]
  exact Set.ncard_le_ncard (fun u hu ↦ hS u (Finset.mem_coe.mp hu)) (Set.toFinite _)

/-- Any strictly monotone family `f : Fin r → V` of neighbors of `v` in `G` witnesses
`r ≤ (G.neighborSet v).ncard` whenever `G.neighborSet v` is finite. -/
theorem le_ncard_neighborSet_of_strictMono {V : Type*} [Preorder V] {G : SimpleGraph V}
    {v : V} {r : ℕ} (f : Fin r → V) (hf : StrictMono f)
    (hadj : ∀ i : Fin r, G.Adj v (f i)) [Finite (G.neighborSet v)] :
    r ≤ (G.neighborSet v).ncard := by
  let emb : Fin r ↪ V := ⟨f, hf.injective⟩
  have hcard : (Finset.univ.map emb).card = r := by
    rw [Finset.card_map, Finset.card_fin]
  rw [← hcard]
  refine card_le_ncard_neighborSet fun u hu ↦ ?_
  obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hu
  exact hadj i

/-- External neighbors `T` of `finSubintervalOrderEmb hak t` outside `[a, a + k - 1]` add at least
`T.card` to the sub-interval degree of `t`. -/
theorem ncard_neighborSet_comap_finSubinterval_add_card_le {m a k : ℕ} (H : SimpleGraph (Fin m))
    (hak : a + k ≤ m) (t : Fin k) (T : Finset (Fin m))
    (hT_out : ∀ u ∈ T, u.val < a ∨ a + k ≤ u.val)
    (hT_adj : ∀ u ∈ T, H.Adj (finSubintervalOrderEmb hak t) u) :
    ((H.comap (finSubintervalOrderEmb hak).toEmbedding).neighborSet t).ncard + T.card ≤
      (H.neighborSet (finSubintervalOrderEmb hak t)).ncard := by
  let emb := finSubintervalOrderEmb hak
  let A : Set (Fin m) := emb '' ((H.comap emb.toEmbedding).neighborSet t)
  let B : Set (Fin m) := (T : Set (Fin m))
  have hdisj : Disjoint A B := by
    refine Set.disjoint_left.mpr ?_
    rintro z ⟨x, _, rfl⟩ hzB
    have hx_lt : x.val < k := x.isLt
    have hzx : (emb x).val = a + x.val := finSubintervalOrderEmb_val hak x
    rcases hT_out (emb x) (Finset.mem_coe.mp hzB) with hlt | hge <;> omega
  have hsub : A ∪ B ⊆ H.neighborSet (emb t) := by
    rintro z (⟨x, hx, rfl⟩ | hzB)
    · exact hx
    · exact hT_adj z (Finset.mem_coe.mp hzB)
  have hA : A.ncard = ((H.comap emb.toEmbedding).neighborSet t).ncard :=
    Set.ncard_image_of_injective _ emb.injective
  have hB : B.ncard = T.card := by
    dsimp [B]
    rw [Set.ncard_coe_finset]
  have hunion : (A ∪ B).ncard = A.ncard + B.ncard :=
    Set.ncard_union_eq hdisj (Set.toFinite A) (Set.toFinite B)
  have hle : (A ∪ B).ncard ≤ (H.neighborSet (emb t)).ncard :=
    Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [hunion, hA, hB] at hle
  exact hle

/-- Strictly monotone external neighbors `f : Fin r → Fin m` of `finSubintervalOrderEmb hak t`
outside `[a, a + k - 1]` add at least `r` to the sub-interval degree of `t`. -/
theorem ncard_neighborSet_comap_finSubinterval_add_le_of_strictMono {m a k r : ℕ}
    (H : SimpleGraph (Fin m)) (hak : a + k ≤ m) (t : Fin k) (f : Fin r → Fin m)
    (hf : StrictMono f) (hf_out : ∀ i : Fin r, (f i).val < a ∨ a + k ≤ (f i).val)
    (hf_adj : ∀ i : Fin r, H.Adj (finSubintervalOrderEmb hak t) (f i)) :
    ((H.comap (finSubintervalOrderEmb hak).toEmbedding).neighborSet t).ncard + r ≤
      (H.neighborSet (finSubintervalOrderEmb hak t)).ncard := by
  let emb : Fin r ↪ Fin m := ⟨f, hf.injective⟩
  have hcard : (Finset.univ.map emb).card = r := by
    rw [Finset.card_map, Finset.card_fin]
  rw [← hcard]
  refine ncard_neighborSet_comap_finSubinterval_add_card_le H hak t (Finset.univ.map emb) ?_ ?_
  · intro u hu
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hu
    exact hf_out i
  · intro u hu
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hu
    exact hf_adj i

end NeighborAndSubintervalBounds

/-! ### 2. Separator Geometry and Chordless Transfer -/

section SeparatorGeometry

/-- **Maximum interior neighbor of `0`**: for $m \ge 4$ and a non-crossing interval graph `H` on
`Fin m`, there exists an interior vertex `s` ($1 \le s \le m - 2$) adjacent to `0` such that `0`
has no neighbor in $\{s + 1, \dots, m - 2\}$ and no non-root edge of `H` crosses `s`. -/
theorem IsNoncrossingInterval.exists_max_interior_neighbor_zero {m : ℕ} (hm : 4 ≤ m)
    {H : SimpleGraph (Fin m)} (hH : H.IsNoncrossingInterval) :
    ∃ s : Fin m, 1 ≤ s.val ∧ s.val + 2 ≤ m ∧ H.Adj ⟨0, by omega⟩ s ∧
      (∀ y : Fin m, s.val < y.val → y.val + 1 < m → ¬ H.Adj ⟨0, by omega⟩ y) ∧
      (∀ x y : Fin m, x.val < s.val → s.val < y.val →
        ¬ (x.val = 0 ∧ y.val + 1 = m) → ¬ H.Adj x y) := by
  classical
  let S : Finset (Fin m) := Finset.univ.filter fun y : Fin m ↦
    1 ≤ y.val ∧ y.val + 2 ≤ m ∧ H.Adj ⟨0, by omega⟩ y
  have h1S : (⟨1, by omega⟩ : Fin m) ∈ S := by
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, le_rfl, by dsimp; omega,
      hH.adj_succ ⟨0, by omega⟩ (by simp; omega)⟩
  let s : Fin m := S.max' ⟨⟨1, by omega⟩, h1S⟩
  have hsS : s ∈ S := Finset.max'_mem S _
  obtain ⟨_, hs_ge1, hs_le, hs_adj⟩ := Finset.mem_filter.mp hsS
  have hmax : ∀ y : Fin m, s.val < y.val → y.val + 1 < m → ¬ H.Adj ⟨0, by omega⟩ y := by
    intro y hsy hym hadj
    have hyS : y ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, by omega, hadj⟩
    have hle : y ≤ s := Finset.le_max' S y hyS
    rw [Fin.le_def] at hle
    omega
  refine ⟨s, hs_ge1, hs_le, hs_adj, hmax, fun x y hxs hsy hnot hadj ↦ ?_⟩
  by_cases hx0 : x.val = 0
  · have hx_eq : x = ⟨0, by omega⟩ := Fin.ext hx0
    rw [hx_eq] at hadj
    exact hmax y hsy (by have := y.isLt; omega) hadj
  · exact hH.hasNoncrossingEdges.not_adj_of_lt
      (show (⟨0, by omega⟩ : Fin m) < x by rw [Fin.lt_def]; dsimp; omega)
      (by rwa [Fin.lt_def]) (by rwa [Fin.lt_def]) hs_adj hadj

/-- **Minimum interior neighbor of `s` in `[1, s - 1]`**: for a non-crossing interval graph `H` on
`Fin m` and an interior vertex `s` with $2 \le s$, there exists `q` ($1 \le q < s$) adjacent to `s`
such that `s` has no neighbor in $\{1, \dots, q - 1\}$ and `q` is a non-root separator of the left
sub-interval `H[0..s]`. -/
theorem IsNoncrossingInterval.exists_min_left_neighbor {m : ℕ} {H : SimpleGraph (Fin m)}
    (hH : H.IsNoncrossingInterval) (s : Fin m) (hs : 2 ≤ s.val) :
    ∃ q : Fin m, 1 ≤ q.val ∧ q.val < s.val ∧ H.Adj q s ∧
      (∀ x : Fin m, 0 < x.val → x.val < q.val → ¬ H.Adj x s) ∧
      (∀ x y : Fin (s.val + 1), x.val < q.val → q.val < y.val →
        ¬ (x.val = 0 ∧ y.val + 1 = s.val + 1) →
        ¬ (H.comap (finSubintervalOrderEmb
            (show 0 + (s.val + 1) ≤ m by have := s.isLt; omega)).toEmbedding).Adj x y) := by
  classical
  let S : Finset (Fin m) := Finset.univ.filter fun x : Fin m ↦
    1 ≤ x.val ∧ x.val < s.val ∧ H.Adj x s
  have hpred : (⟨s.val - 1, by have := s.isLt; omega⟩ : Fin m) ∈ S := by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega, ?_⟩
    have hstep := hH.adj_succ ⟨s.val - 1, by have := s.isLt; omega⟩
      (by dsimp; have := s.isLt; omega)
    have heq : (⟨s.val - 1 + 1, by have := s.isLt; omega⟩ : Fin m) = s :=
      Fin.ext (by dsimp; omega)
    rwa [heq] at hstep
  have hneS : S.Nonempty := ⟨_, hpred⟩
  let q : Fin m := S.min' hneS
  obtain ⟨_, hq_ge1, hq_lt, hq_adj⟩ := Finset.mem_filter.mp (Finset.min'_mem S hneS)
  have hmin : ∀ x : Fin m, 0 < x.val → x.val < q.val → ¬ H.Adj x s := by
    intro x hx0 hxq hadj
    have hxS : x ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hx0, by omega, hadj⟩
    have hle : q ≤ x := Finset.min'_le S x hxS
    rw [Fin.le_def] at hle
    omega
  refine ⟨q, hq_ge1, hq_lt, hq_adj, hmin, fun x y hxq hqy hnot hadj ↦ ?_⟩
  have hadj_xy : H.Adj ⟨x.val, by have := x.isLt; have := s.isLt; omega⟩
      ⟨y.val, by have := y.isLt; have := s.isLt; omega⟩ := by
    let emb := finSubintervalOrderEmb (show 0 + (s.val + 1) ≤ m by have := s.isLt; omega)
    have hx' : emb x = ⟨x.val, by have := x.isLt; have := s.isLt; omega⟩ :=
      Fin.ext (by simp [emb, finSubintervalOrderEmb_val])
    have hy' : emb y = ⟨y.val, by have := y.isLt; have := s.isLt; omega⟩ :=
      Fin.ext (by simp [emb, finSubintervalOrderEmb_val])
    have hxy' : H.Adj (emb x) (emb y) := hadj
    rwa [hx', hy'] at hxy'
  by_cases hys : y.val = s.val
  · have hy_eq : (⟨y.val, by have := y.isLt; have := s.isLt; omega⟩ : Fin m) = s := Fin.ext hys
    rw [hy_eq] at hadj_xy
    exact hmin ⟨x.val, by have := x.isLt; have := s.isLt; omega⟩ (by dsimp; omega) hxq hadj_xy
  · have hlt_ys : y.val < s.val := by have := y.isLt; omega
    exact hH.hasNoncrossingEdges.not_adj_of_lt
      (i := ⟨x.val, by have := x.isLt; have := s.isLt; omega⟩) (j := q)
      (k := ⟨y.val, by have := y.isLt; have := s.isLt; omega⟩) (l := s)
      (by rwa [Fin.lt_def]) (by rwa [Fin.lt_def]) (by rwa [Fin.lt_def]) hadj_xy hq_adj

/-- If `4 ≤ m`, vertex `0` has no neighbor in `{2, ..., m - 2}`, `¬ H.Adj ⟨1, _⟩ ⟨m - 1, _⟩`,
and the suffix sub-interval `H[1..m - 1]` is chordless, then `H` is chordless. -/
theorem isChordlessInterval_of_comap_finSubinterval_one {m : ℕ} (hm : 4 ≤ m)
    {H : SimpleGraph (Fin m)}
    (hzero : ∀ y : Fin m, 1 < y.val → y.val + 1 < m → ¬ H.Adj ⟨0, by omega⟩ y)
    (hadj1m : ¬ H.Adj ⟨1, by omega⟩ ⟨m - 1, by omega⟩)
    (hsub : (H.comap (finSubintervalOrderEmb (a := 1) (k := m - 1)
      (by omega)).toEmbedding).IsChordlessInterval) :
    H.IsChordlessInterval := by
  rw [isChordlessInterval_iff]
  intro i j hij hnot hadj
  have hi := i.isLt
  have hj := j.isLt
  by_cases hi0 : i.val = 0
  · have hi' : i = ⟨0, by omega⟩ := Fin.ext hi0
    rw [hi'] at hadj
    exact hzero j (by omega) (by omega) hadj
  · by_cases hij1m : i.val = 1 ∧ j.val + 1 = m
    · have hi' : i = ⟨1, by omega⟩ := Fin.ext hij1m.left
      have hj' : j = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      exact hadj1m (hi' ▸ hj' ▸ hadj)
    · let emb := finSubintervalOrderEmb (a := 1) (k := m - 1) (show 1 + (m - 1) ≤ m by omega)
      let i' : Fin (m - 1) := ⟨i.val - 1, by omega⟩
      let j' : Fin (m - 1) := ⟨j.val - 1, by omega⟩
      have heqi : emb i' = i := Fin.ext (by dsimp [emb, i']; omega)
      have heqj : emb j' = j := Fin.ext (by dsimp [emb, j']; omega)
      have hadj' : (H.comap (finSubintervalOrderEmb (a := 1) (k := m - 1)
          (by omega)).toEmbedding).Adj i' j' := by
        change H.Adj (emb i') (emb j')
        rwa [heqi, heqj]
      exact (isChordlessInterval_iff _).mp hsub i' j'
        (by dsimp [i', j']; omega) (by dsimp [i', j']; omega) hadj'

end SeparatorGeometry

/-! ### 3. Two-Piece Interval Separator Gluing and Unique-Neighbor-Color Helpers -/

section IntervalGluing

variable {C : Type*}

/-- Glues `cL : Fin (s + 1) → C` on `[0..s]` and `cR : Fin (m - s) → C` on `[s..m - 1]` into a
coloring `Fin m → C`. -/
@[expose] def glueFinColoring {m s : ℕ} (hsL : s + 1 ≤ m)
    (cL : Fin (s + 1) → C) (cR : Fin (m - s) → C) (x : Fin m) : C :=
  if hx : x.val ≤ s then cL ⟨x.val, by omega⟩ else cR ⟨x.val - s, by have := x.isLt; omega⟩

/-- Evaluation of `glueFinColoring` on the left sub-interval `[0..s]`. -/
@[simp]
lemma glueFinColoring_of_le {m s : ℕ} (hsL : s + 1 ≤ m)
    (cL : Fin (s + 1) → C) (cR : Fin (m - s) → C) {x : Fin m} (hx : x.val ≤ s) :
    glueFinColoring hsL cL cR x = cL ⟨x.val, by omega⟩ :=
  dite_eq_left hx

/-- Evaluation of `glueFinColoring` on the right sub-interval `[s..m - 1]` under boundary agreement
at `s`. -/
lemma glueFinColoring_of_ge {m s : ℕ} (hsL : s + 1 ≤ m)
    (cL : Fin (s + 1) → C) (cR : Fin (m - s) → C)
    (hagree : cL ⟨s, by omega⟩ = cR ⟨0, by have := hsL; omega⟩) {x : Fin m} (hx : s ≤ x.val) :
    glueFinColoring hsL cL cR x = cR ⟨x.val - s, by have := x.isLt; omega⟩ := by
  by_cases hxs : x.val ≤ s
  · have heq : x.val = s := by omega
    rw [glueFinColoring_of_le hsL cL cR hxs]
    have h1 : (⟨x.val, by omega⟩ : Fin (s + 1)) = ⟨s, by omega⟩ := Fin.ext heq
    have h2 : (⟨x.val - s, by have := x.isLt; omega⟩ : Fin (m - s)) = ⟨0, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [h1, h2, hagree]
  · exact dite_eq_right hxs

private lemma left_half_endpoints {m s : ℕ} (hs1 : 1 ≤ s) (hsm : s + 2 ≤ m)
    {H : SimpleGraph (Fin m)} {L : Fin m → Finset C} {a γ ξ ηL : C} {cL : Fin (s + 1) → C}
    (hcL : (s = 1 ∧ cL ⟨0, by omega⟩ = a ∧ cL ⟨1, by omega⟩ = γ) ∨
      IsIntervalExtensionColoring
        (H.comap (finSubintervalOrderEmb (show 0 + (s + 1) ≤ m by omega)).toEmbedding)
        (L ∘ finSubintervalOrderEmb (show 0 + (s + 1) ≤ m by omega)) a γ ξ ηL cL) :
    cL ⟨0, by omega⟩ = a ∧ cL ⟨s, by omega⟩ = γ := by
  rcases hcL with ⟨rfl, h0, h1⟩ | h
  · exact ⟨h0, h1⟩
  · exact ⟨(isIntervalExtensionColoring_iff_existsUnique.mp h).2.1 ⟨0, by omega⟩ rfl,
      (isIntervalExtensionColoring_iff_existsUnique.mp h).2.2.1 ⟨s, by omega⟩ rfl⟩

private lemma right_half_endpoints {m s : ℕ} (hsm : s + 2 ≤ m)
    {H : SimpleGraph (Fin m)} {L : Fin m → Finset C} {γ b ξR η : C} {cR : Fin (m - s) → C}
    (hcR : (s + 2 = m ∧ cR ⟨0, by omega⟩ = γ ∧ cR ⟨1, by omega⟩ = b) ∨
      IsIntervalExtensionColoring
        (H.comap (finSubintervalOrderEmb (show s + (m - s) ≤ m by omega)).toEmbedding)
        (L ∘ finSubintervalOrderEmb (show s + (m - s) ≤ m by omega)) γ b ξR η cR) :
    cR ⟨0, by omega⟩ = γ ∧ cR ⟨m - 1 - s, by omega⟩ = b := by
  rcases hcR with ⟨hsm2, h0, h1⟩ | h
  · have heq : (⟨m - 1 - s, by omega⟩ : Fin (m - s)) = ⟨1, by omega⟩ := Fin.ext (by dsimp; omega)
    exact ⟨h0, heq.symm ▸ h1⟩
  · exact ⟨(isIntervalExtensionColoring_iff_existsUnique.mp h).2.1 ⟨0, by omega⟩ rfl,
      (isIntervalExtensionColoring_iff_existsUnique.mp h).2.2.1
        ⟨m - 1 - s, by omega⟩ (by dsimp; omega)⟩

/-- **General 2-piece interval separator gluing**: glues a left coloring `cL` on `[0..s]` and a
right coloring `cR` on `[s..m - 1]` across an interior separator `s` ($1 \le s \le m - 2$) without
non-root cross-edges. -/
theorem isIntervalExtensionColoring_glue {m s : ℕ} (hm : 4 ≤ m) (hs1 : 1 ≤ s) (hsm : s + 2 ≤ m)
    {H : SimpleGraph (Fin m)}
    (hsep : ∀ x y : Fin m, x.val < s → s < y.val → ¬ (x.val = 0 ∧ y.val + 1 = m) → ¬ H.Adj x y)
    {L : Fin m → Finset C} {a b γ ξ η ηL ξR : C}
    {cL : Fin (s + 1) → C} {cR : Fin (m - s) → C}
    (hcL : (s = 1 ∧ cL ⟨0, by omega⟩ = a ∧ cL ⟨1, by omega⟩ = γ) ∨
      IsIntervalExtensionColoring
        (H.comap (finSubintervalOrderEmb (show 0 + (s + 1) ≤ m by omega)).toEmbedding)
        (L ∘ finSubintervalOrderEmb (show 0 + (s + 1) ≤ m by omega)) a γ ξ ηL cL)
    (hcR : (s + 2 = m ∧ cR ⟨0, by omega⟩ = γ ∧ cR ⟨1, by omega⟩ = b) ∨
      IsIntervalExtensionColoring
        (H.comap (finSubintervalOrderEmb (show s + (m - s) ≤ m by omega)).toEmbedding)
        (L ∘ finSubintervalOrderEmb (show s + (m - s) ≤ m by omega)) γ b ξR η cR)
    (hγL : γ ∈ L ⟨s, by omega⟩)
    (hγ0 : H.Adj ⟨0, by omega⟩ ⟨s, by omega⟩ → γ ≠ a ∧ γ ≠ ξ)
    (hγm : H.Adj ⟨m - 1, by omega⟩ ⟨s, by omega⟩ → γ ≠ b ∧ γ ≠ η)
    (huniq_s : ∃ α : C, ∃! u : Fin m, H.Adj ⟨s, by omega⟩ u ∧
      glueFinColoring (by omega) cL cR u = α) :
    H.IsIntervalExtensionColoring L a b ξ η (glueFinColoring (by omega) cL cR) := by
  obtain ⟨hcL0, hcLs⟩ := left_half_endpoints hs1 hsm hcL
  obtain ⟨hcR0, hcRm⟩ := right_half_endpoints hsm hcR
  have hagree : cL ⟨s, by omega⟩ = cR ⟨0, by omega⟩ := hcLs.trans hcR0.symm
  let c := glueFinColoring (show s + 1 ≤ m by omega) cL cR
  have hc_le : ∀ x : Fin m, (hx : x.val ≤ s) → c x = cL ⟨x.val, by omega⟩ :=
    fun x hx ↦ glueFinColoring_of_le _ cL cR hx
  have hc_ge : ∀ x : Fin m, (hx : s ≤ x.val) → c x = cR ⟨x.val - s, by have := x.isLt; omega⟩ :=
    fun x hx ↦ glueFinColoring_of_ge _ cL cR hagree hx
  have hc_s : c ⟨s, by omega⟩ = γ := by rw [hc_le ⟨s, by omega⟩ le_rfl, hcLs]
  change H.IsIntervalExtensionColoring L a b ξ η c
  refine isIntervalExtensionColoring_iff_existsUnique.mpr ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp0
    rw [hc_le p (by omega)]
    have heq : (⟨p.val, by omega⟩ : Fin (s + 1)) = ⟨0, by omega⟩ := Fin.ext hp0
    rw [heq]; exact hcL0
  · intro p hpm
    rw [hc_ge p (by omega)]
    have heq : (⟨p.val - s, by have := p.isLt; omega⟩ : Fin (m - s)) = ⟨m - 1 - s, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [heq]; exact hcRm
  · intro p hp0 hpm
    rcases lt_trichotomy p.val s with hlt | heq | hgt
    · rcases hcL with ⟨rfl, _⟩ | hcL'
      · omega
      · rw [hc_le p (by omega)]
        have hmem := (isIntervalExtensionColoring_iff_existsUnique.mp hcL').2.2.2.1
          ⟨p.val, by omega⟩ hp0 (by dsimp; omega)
        have hemb : finSubintervalOrderEmb (show 0 + (s + 1) ≤ m by omega) ⟨p.val, by omega⟩ = p :=
          Fin.ext (by simp [finSubintervalOrderEmb_val])
        simpa [hemb] using hmem
    · have hp_eq : p = ⟨s, by omega⟩ := Fin.ext heq
      rw [hp_eq, hc_s]; exact hγL
    · rcases hcR with ⟨hsm2, _⟩ | hcR'
      · omega
      · rw [hc_ge p (by omega)]
        have hmem := (isIntervalExtensionColoring_iff_existsUnique.mp hcR').2.2.2.1
          ⟨p.val - s, by omega⟩ (by dsimp; omega) (by dsimp; omega)
        have hemb : finSubintervalOrderEmb (show s + (m - s) ≤ m by omega)
            ⟨p.val - s, by omega⟩ = p := Fin.ext (by simp [finSubintervalOrderEmb_val]; omega)
        simpa [hemb] using hmem
  · have prop_lt : ∀ x y : Fin m, x.val < y.val → H.Adj x y →
        ¬ (x.val = 0 ∧ y.val + 1 = m) → c x ≠ c y := by
      intro x y hxy hadj hnot
      by_cases hys : y.val ≤ s
      · by_cases hys_eq : y.val = s ∧ x.val = 0
        · have hx0 : x = ⟨0, by omega⟩ := Fin.ext hys_eq.2
          have hy_s : y = ⟨s, by omega⟩ := Fin.ext hys_eq.1
          have hadj' : H.Adj ⟨0, by omega⟩ ⟨s, by omega⟩ := hx0 ▸ hy_s ▸ hadj
          have hcx : c x = a := by rw [congrArg c hx0, hc_le ⟨0, by omega⟩ (by dsimp; omega), hcL0]
          have hcy : c y = γ := (congrArg c hy_s).trans hc_s
          rw [hcx, hcy]
          exact (hγ0 hadj').1.symm
        · rcases hcL with ⟨rfl, _⟩ | hcL'
          · omega
          · rw [hc_le x (by omega), hc_le y hys]
            refine (isIntervalExtensionColoring_iff_existsUnique.mp hcL').2.2.2.2.1
              ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ ?_ (by dsimp; omega) (by dsimp; omega)
            change H.Adj ⟨0 + x.val, _⟩ ⟨0 + y.val, _⟩
            simpa using hadj
      · by_cases hxs : s ≤ x.val
        · by_cases hxm_eq : x.val = s ∧ y.val + 1 = m
          · have hx_s : x = ⟨s, by omega⟩ := Fin.ext hxm_eq.1
            have hym : y = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp; omega)
            have hadj' : H.Adj ⟨s, by omega⟩ ⟨m - 1, by omega⟩ := hx_s ▸ hym ▸ hadj
            have hcx : c x = γ := (congrArg c hx_s).trans hc_s
            have hcy : c y = b := by
              rw [congrArg c hym, hc_ge ⟨m - 1, by omega⟩ (by dsimp; omega), hcRm]
            rw [hcx, hcy]
            exact (hγm hadj'.symm).1
          · rcases hcR with ⟨hsm2, _⟩ | hcR'
            · have := y.isLt; omega
            · rw [hc_ge x hxs, hc_ge y (by omega)]
              refine (isIntervalExtensionColoring_iff_existsUnique.mp hcR').2.2.2.2.1
                ⟨x.val - s, by have := x.isLt; omega⟩ ⟨y.val - s, by have := y.isLt; omega⟩
                ?_ (by dsimp; omega) (by dsimp; omega)
              change H.Adj ⟨s + (x.val - s), _⟩ ⟨s + (y.val - s), _⟩
              have heqx : (⟨s + (x.val - s), by have := x.isLt; omega⟩ : Fin m) = x :=
                Fin.ext (by dsimp; omega)
              have heqy : (⟨s + (y.val - s), by have := y.isLt; omega⟩ : Fin m) = y :=
                Fin.ext (by dsimp; omega)
              rwa [heqx, heqy]
        · exact False.elim (hsep x y (by omega) (by omega) hnot hadj)
    intro x y hadj hn1 hn2
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hadj.ne) with hlt | hlt
    · exact prop_lt x y hlt hadj hn1
    · exact (prop_lt y x hlt hadj.symm hn2).symm
  · intro p hp0 hpm ⟨u, hpu⟩
    rcases lt_trichotomy p.val s with hlt | heq | hgt
    · rcases hcL with ⟨rfl, _⟩ | hcL'
      · omega
      · have hu_le : ∀ z : Fin m, H.Adj p z → z.val ≤ s := fun z hpz ↦ by
          by_contra hgt_z
          exact hsep p z hlt (by omega) (by omega) hpz
        have hpuL : (H.comap (finSubintervalOrderEmb
            (show 0 + (s + 1) ≤ m by omega)).toEmbedding).Adj
            ⟨p.val, by omega⟩ ⟨u.val, by have := hu_le u hpu; omega⟩ := by
          change H.Adj ⟨0 + p.val, _⟩ ⟨0 + u.val, _⟩; simpa using hpu
        obtain ⟨α, w, ⟨hpw, hcw⟩, hw_uniq⟩ :=
          (isIntervalExtensionColoring_iff_existsUnique.mp hcL').2.2.2.2.2.1
            ⟨p.val, by omega⟩ hp0 (by dsimp; omega) ⟨_, hpuL⟩
        refine ⟨α, ⟨w.val, by omega⟩, ⟨?_, ?_⟩, ?_⟩
        · let emb := finSubintervalOrderEmb (show 0 + (s + 1) ≤ m by omega)
          have hp' : emb ⟨p.val, by omega⟩ = p :=
            Fin.ext (by simp [emb, finSubintervalOrderEmb_val])
          have hw' : emb w = ⟨w.val, by omega⟩ :=
            Fin.ext (by simp [emb, finSubintervalOrderEmb_val])
          have hpw' : H.Adj (emb ⟨p.val, by omega⟩) (emb w) := hpw
          rwa [hp', hw'] at hpw'
        · rw [hc_le ⟨w.val, by omega⟩ (by dsimp; omega)]
          exact hcw
        · intro y ⟨hpy, hcy⟩
          have hy_le := hu_le y hpy
          rw [hc_le y hy_le] at hcy
          have hpyL : (H.comap (finSubintervalOrderEmb
              (show 0 + (s + 1) ≤ m by omega)).toEmbedding).Adj
              ⟨p.val, by omega⟩ ⟨y.val, by omega⟩ := by
            change H.Adj ⟨0 + p.val, _⟩ ⟨0 + y.val, _⟩; simpa using hpy
          have heq_w := hw_uniq ⟨y.val, by omega⟩ ⟨hpyL, hcy⟩
          exact Fin.ext (by have hv := congrArg Fin.val heq_w; dsimp at hv ⊢; omega)
    · have hp_eq : p = ⟨s, by omega⟩ := Fin.ext heq
      rw [hp_eq]
      exact huniq_s
    · rcases hcR with ⟨hsm2, _⟩ | hcR'
      · omega
      · have hu_ge : ∀ z : Fin m, H.Adj p z → s ≤ z.val := fun z hpz ↦ by
          by_contra hlt_z
          exact hsep z p (by omega) hgt (by omega) hpz.symm
        have hpuR : (H.comap (finSubintervalOrderEmb
            (show s + (m - s) ≤ m by omega)).toEmbedding).Adj
            ⟨p.val - s, by omega⟩ ⟨u.val - s, by have := hu_ge u hpu; have := u.isLt; omega⟩ := by
          change H.Adj ⟨s + (p.val - s), _⟩ ⟨s + (u.val - s), _⟩
          have hp' : (⟨s + (p.val - s), by omega⟩ : Fin m) = p := Fin.ext (by dsimp; omega)
          have hu' : (⟨s + (u.val - s), by have := hu_ge u hpu; have := u.isLt; omega⟩ : Fin m) =
              u := Fin.ext (by have := hu_ge u hpu; dsimp; omega)
          rwa [hp', hu']
        obtain ⟨α, w, ⟨hpw, hcw⟩, hw_uniq⟩ :=
          (isIntervalExtensionColoring_iff_existsUnique.mp hcR').2.2.2.2.2.1
            ⟨p.val - s, by omega⟩ (by dsimp; omega) (by dsimp; omega) ⟨_, hpuR⟩
        refine ⟨α, ⟨s + w.val, by omega⟩, ⟨?_, ?_⟩, ?_⟩
        · change H.Adj p ⟨s + w.val, by omega⟩
          have hp' : (⟨s + (p.val - s), by omega⟩ : Fin m) = p := Fin.ext (by dsimp; omega)
          rw [← hp']
          exact hpw
        · rw [hc_ge ⟨s + w.val, by omega⟩ (by dsimp; omega)]
          have hw' : (⟨s + w.val - s, by omega⟩ : Fin (m - s)) = w := Fin.ext (by dsimp; omega)
          rw [hw']
          exact hcw
        · intro y ⟨hpy, hcy⟩
          have hy_ge := hu_ge y hpy
          rw [hc_ge y hy_ge] at hcy
          have hpyR : (H.comap (finSubintervalOrderEmb
              (show s + (m - s) ≤ m by omega)).toEmbedding).Adj
              ⟨p.val - s, by omega⟩ ⟨y.val - s, by have := y.isLt; omega⟩ := by
            change H.Adj ⟨s + (p.val - s), _⟩ ⟨s + (y.val - s), _⟩
            have hp' : (⟨s + (p.val - s), by omega⟩ : Fin m) = p := Fin.ext (by dsimp; omega)
            have hy' : (⟨s + (y.val - s), by have := y.isLt; omega⟩ : Fin m) = y :=
              Fin.ext (by dsimp; omega)
            rwa [hp', hy']
          have heq_w := hw_uniq ⟨y.val - s, by have := y.isLt; omega⟩ ⟨hpyR, hcy⟩
          exact Fin.ext (by have hv := congrArg Fin.val heq_w; dsimp at hv ⊢; omega)
  · intro z p hz0 hp0 hpm hzp
    have hz_eq : z = ⟨0, by omega⟩ := Fin.ext hz0
    rcases lt_trichotomy p.val s with hlt | heq | hgt
    · rcases hcL with ⟨rfl, _⟩ | hcL'
      · omega
      · rw [hc_le p (by omega)]
        refine (isIntervalExtensionColoring_iff_existsUnique.mp hcL').2.2.2.2.2.2.1
          ⟨0, by omega⟩ ⟨p.val, by omega⟩ rfl hp0 (by dsimp; omega) ?_
        change H.Adj ⟨0, by omega⟩ ⟨0 + p.val, _⟩
        rw [hz_eq] at hzp; simpa using hzp
    · have hp_eq : p = ⟨s, by omega⟩ := Fin.ext heq
      have hzp' : H.Adj ⟨0, by omega⟩ ⟨s, by omega⟩ := hz_eq ▸ hp_eq ▸ hzp
      rw [hp_eq, hc_s]
      exact (hγ0 hzp').2
    · exact False.elim (hsep z p (by omega) hgt (by omega) hzp)
  · intro z p hzm hp0 hpm hzp
    have hz_eq : z = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp; omega)
    rcases lt_trichotomy p.val s with hlt | heq | hgt
    · exact False.elim (hsep p z hlt (by omega) (by omega) hzp.symm)
    · have hp_eq : p = ⟨s, by omega⟩ := Fin.ext heq
      have hzp' : H.Adj ⟨m - 1, by omega⟩ ⟨s, by omega⟩ := hz_eq ▸ hp_eq ▸ hzp
      rw [hp_eq, hc_s]
      exact (hγm hzp').2
    · rcases hcR with ⟨hsm2, _⟩ | hcR'
      · omega
      · rw [hc_ge p (by omega)]
        refine (isIntervalExtensionColoring_iff_existsUnique.mp hcR').2.2.2.2.2.2.2
          ⟨m - 1 - s, by omega⟩ ⟨p.val - s, by omega⟩ (by dsimp; omega) (by dsimp; omega)
          (by dsimp; omega) ?_
        change H.Adj ⟨s + (m - 1 - s), _⟩ ⟨s + (p.val - s), _⟩
        have hz' : (⟨s + (m - 1 - s), by omega⟩ : Fin m) = z := Fin.ext (by dsimp; omega)
        have hp' : (⟨s + (p.val - s), by omega⟩ : Fin m) = p := Fin.ext (by dsimp; omega)
        rwa [hz', hp']

private lemma right_half_zero_neighbor_ne {m s : ℕ} (hsm : s + 2 ≤ m)
    {H : SimpleGraph (Fin m)} {L : Fin m → Finset C} {γ b ξR η : C} {cR : Fin (m - s) → C}
    (hcR' : IsIntervalExtensionColoring
      (H.comap (finSubintervalOrderEmb (show s + (m - s) ≤ m by omega)).toEmbedding)
      (L ∘ finSubintervalOrderEmb (show s + (m - s) ≤ m by omega)) γ b ξR η cR)
    {u : Fin m} (hgt : s < u.val) (hum : u.val + 1 ≠ m)
    (hsu : H.Adj ⟨s, by omega⟩ u) :
    cR ⟨u.val - s, by have := u.isLt; omega⟩ ≠ ξR := by
  refine (isIntervalExtensionColoring_iff_existsUnique.mp hcR').2.2.2.2.2.2.1
    ⟨0, by omega⟩ ⟨u.val - s, by have := u.isLt; omega⟩ rfl (by dsimp; omega)
    (by have := u.isLt; dsimp; omega) ?_
  change H.Adj ⟨s + 0, _⟩ ⟨s + (u.val - s), _⟩
  have hu' : (⟨s + (u.val - s), by have := u.isLt; omega⟩ : Fin m) = u := Fin.ext (by dsimp; omega)
  simpa [hu'] using hsu

/-- **Left endpoint anchor (`0` of color `a`)**: if `0 ~ s`, all interior neighbors of `s` in
`[0..s]` and `[s..m - 1]` avoid `a`, and `s ~ m - 1 → b ≠ a`, then `0` is the unique neighbor of
`s` with color `a`. -/
theorem unique_neighbor_at_zero {m s : ℕ} (hm : 4 ≤ m) (hs1 : 1 ≤ s) (hsm : s + 2 ≤ m)
    {H : SimpleGraph (Fin m)} {L : Fin m → Finset C} {a b γ ξ η : C}
    {cL : Fin (s + 1) → C} {cR : Fin (m - s) → C}
    (hcL : (s = 1 ∧ cL ⟨0, by omega⟩ = a ∧ cL ⟨1, by omega⟩ = γ) ∨
      IsIntervalExtensionColoring
        (H.comap (finSubintervalOrderEmb (show 0 + (s + 1) ≤ m by omega)).toEmbedding)
        (L ∘ finSubintervalOrderEmb (show 0 + (s + 1) ≤ m by omega)) a γ ξ a cL)
    (hcR : (s + 2 = m ∧ cR ⟨0, by omega⟩ = γ ∧ cR ⟨1, by omega⟩ = b) ∨
      IsIntervalExtensionColoring
        (H.comap (finSubintervalOrderEmb (show s + (m - s) ≤ m by omega)).toEmbedding)
        (L ∘ finSubintervalOrderEmb (show s + (m - s) ≤ m by omega)) γ b a η cR)
    (hadj0 : H.Adj ⟨0, by omega⟩ ⟨s, by omega⟩)
    (hba : H.Adj ⟨s, by omega⟩ ⟨m - 1, by omega⟩ → b ≠ a) :
    ∃ α : C, ∃! u : Fin m, H.Adj ⟨s, by omega⟩ u ∧
      glueFinColoring (by omega) cL cR u = α := by
  obtain ⟨hcL0, hcLs⟩ := left_half_endpoints hs1 hsm hcL
  obtain ⟨hcR0, hcRm⟩ := right_half_endpoints hsm hcR
  have hagree : cL ⟨s, by omega⟩ = cR ⟨0, by omega⟩ := hcLs.trans hcR0.symm
  refine ⟨a, ⟨0, by omega⟩,
    ⟨hadj0.symm, by rw [glueFinColoring_of_le _ cL cR (by dsimp; omega), hcL0]⟩,
    fun u ⟨hsu, hcu⟩ ↦ ?_⟩
  by_cases hu0 : u.val = 0
  · exact Fin.ext hu0
  · have hus_ne : u.val ≠ s := fun heq ↦ hsu.ne (Fin.ext heq.symm)
    rcases lt_or_gt_of_ne hus_ne with hlt | hgt
    · rcases hcL with ⟨rfl, _⟩ | hcL'
      · omega
      · rw [glueFinColoring_of_le _ cL cR (by omega)] at hcu
        have hnot := (isIntervalExtensionColoring_iff_existsUnique.mp hcL').2.2.2.2.2.2.2
          ⟨s, by omega⟩ ⟨u.val, by omega⟩ (by dsimp) (by dsimp; omega) (by dsimp; omega)
          (by change H.Adj ⟨0 + s, _⟩ ⟨0 + u.val, _⟩; simpa using hsu)
        exact False.elim (hnot hcu)
    · by_cases hum : u.val + 1 = m
      · have hu_eq : u = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hu_eq] at hsu hcu
        rw [glueFinColoring_of_ge _ cL cR hagree (by dsimp; omega), hcRm] at hcu
        exact False.elim (hba hsu hcu)
      · rcases hcR with ⟨hsm2, _⟩ | hcR'
        · have := u.isLt; omega
        · rw [glueFinColoring_of_ge _ cL cR hagree (by omega)] at hcu
          exact False.elim (right_half_zero_neighbor_ne hsm hcR' hgt hum hsu hcu)

/-- **Right endpoint anchor (`m - 1` of color `b`)**: symmetric to `unique_neighbor_at_zero`
with `s ~ m - 1`, interior neighbors avoiding `b`, and `0 ~ s → a ≠ b`. -/
theorem unique_neighbor_at_last {m s : ℕ} (hm : 4 ≤ m) (hs1 : 1 ≤ s) (hsm : s + 2 ≤ m)
    {H : SimpleGraph (Fin m)} {L : Fin m → Finset C} {a b γ ξ η : C}
    {cL : Fin (s + 1) → C} {cR : Fin (m - s) → C}
    (hcL : (s = 1 ∧ cL ⟨0, by omega⟩ = a ∧ cL ⟨1, by omega⟩ = γ) ∨
      IsIntervalExtensionColoring
        (H.comap (finSubintervalOrderEmb (show 0 + (s + 1) ≤ m by omega)).toEmbedding)
        (L ∘ finSubintervalOrderEmb (show 0 + (s + 1) ≤ m by omega)) a γ ξ b cL)
    (hcR : (s + 2 = m ∧ cR ⟨0, by omega⟩ = γ ∧ cR ⟨1, by omega⟩ = b) ∨
      IsIntervalExtensionColoring
        (H.comap (finSubintervalOrderEmb (show s + (m - s) ≤ m by omega)).toEmbedding)
        (L ∘ finSubintervalOrderEmb (show s + (m - s) ≤ m by omega)) γ b b η cR)
    (hadjm : H.Adj ⟨s, by omega⟩ ⟨m - 1, by omega⟩)
    (hab : H.Adj ⟨0, by omega⟩ ⟨s, by omega⟩ → a ≠ b) :
    ∃ α : C, ∃! u : Fin m, H.Adj ⟨s, by omega⟩ u ∧
      glueFinColoring (by omega) cL cR u = α := by
  obtain ⟨hcL0, hcLs⟩ := left_half_endpoints hs1 hsm hcL
  obtain ⟨hcR0, hcRm⟩ := right_half_endpoints hsm hcR
  have hagree : cL ⟨s, by omega⟩ = cR ⟨0, by omega⟩ := hcLs.trans hcR0.symm
  refine ⟨b, ⟨m - 1, by omega⟩,
    ⟨hadjm, by rw [glueFinColoring_of_ge _ cL cR hagree (by dsimp; omega), hcRm]⟩,
    fun u ⟨hsu, hcu⟩ ↦ ?_⟩
  by_cases hum : u.val + 1 = m
  · exact Fin.ext (by dsimp; omega)
  · have hus_ne : u.val ≠ s := fun heq ↦ hsu.ne (Fin.ext heq.symm)
    rcases lt_or_gt_of_ne hus_ne with hlt | hgt
    · by_cases hu0 : u.val = 0
      · have hu_eq : u = ⟨0, by omega⟩ := Fin.ext hu0
        rw [hu_eq] at hsu hcu
        rw [glueFinColoring_of_le _ cL cR (by dsimp; omega), hcL0] at hcu
        exact False.elim (hab hsu.symm hcu)
      · rcases hcL with ⟨rfl, _⟩ | hcL'
        · omega
        · rw [glueFinColoring_of_le _ cL cR (by omega)] at hcu
          have hnot := (isIntervalExtensionColoring_iff_existsUnique.mp hcL').2.2.2.2.2.2.2
            ⟨s, by omega⟩ ⟨u.val, by omega⟩ (by dsimp) (by dsimp; omega) (by dsimp; omega)
            (by change H.Adj ⟨0 + s, _⟩ ⟨0 + u.val, _⟩; simpa using hsu)
          exact False.elim (hnot hcu)
    · rcases hcR with ⟨hsm2, _⟩ | hcR'
      · have := u.isLt; omega
      · rw [glueFinColoring_of_ge _ cL cR hagree (by omega)] at hcu
        exact False.elim (right_half_zero_neighbor_ne hsm hcR' hgt hum hsu hcu)

/-- **Left interior anchor (`u₀` with `0 < u₀ < s` of color `α`)**: if `u₀` is the unique
neighbor of `s` in `{1, ..., s - 1}` of color `α`, `0 ~ s → cL 0 ≠ α`, `s ~ m - 1 → b ≠ α`, and
interior neighbors of `s` in `[s..m - 1]` avoid `α`, then `u₀` is the unique neighbor of `s` in `H`
of color `α`. -/
theorem unique_neighbor_at_interior_left {m s : ℕ} (hm : 4 ≤ m) (hs2 : 2 ≤ s) (hsm : s + 2 ≤ m)
    {H : SimpleGraph (Fin m)} {L : Fin m → Finset C} {γ b η α : C}
    {cL : Fin (s + 1) → C} {cR : Fin (m - s) → C}
    (hcLs : cL ⟨s, by omega⟩ = γ)
    (hcR : (s + 2 = m ∧ cR ⟨0, by omega⟩ = γ ∧ cR ⟨1, by omega⟩ = b) ∨
      IsIntervalExtensionColoring
        (H.comap (finSubintervalOrderEmb (show s + (m - s) ≤ m by omega)).toEmbedding)
        (L ∘ finSubintervalOrderEmb (show s + (m - s) ≤ m by omega)) γ b α η cR)
    {u₀ : Fin (s + 1)} (hu₀s : u₀.val < s)
    (hadj_u₀ : H.Adj ⟨s, by omega⟩ ⟨u₀.val, by omega⟩) (hcu₀ : cL u₀ = α)
    (huniq_L : ∀ x : Fin (s + 1), 0 < x.val → x.val < s →
      H.Adj ⟨s, by omega⟩ ⟨x.val, by omega⟩ → cL x = α → x = u₀)
    (h0_ne : H.Adj ⟨0, by omega⟩ ⟨s, by omega⟩ → cL ⟨0, by omega⟩ ≠ α)
    (hm_ne : H.Adj ⟨s, by omega⟩ ⟨m - 1, by omega⟩ → b ≠ α) :
    ∃ β : C, ∃! u : Fin m, H.Adj ⟨s, by omega⟩ u ∧
      glueFinColoring (by omega) cL cR u = β := by
  obtain ⟨hcR0, hcRm⟩ := right_half_endpoints hsm hcR
  have hagree : cL ⟨s, by omega⟩ = cR ⟨0, by omega⟩ := hcLs.trans hcR0.symm
  refine ⟨α, ⟨u₀.val, by omega⟩, ⟨hadj_u₀, ?_⟩, fun u ⟨hsu, hcu⟩ ↦ ?_⟩
  · rw [glueFinColoring_of_le _ cL cR (by dsimp; omega)]
    exact hcu₀
  · have hus_ne : u.val ≠ s := fun heq ↦ hsu.ne (Fin.ext heq.symm)
    rcases lt_or_gt_of_ne hus_ne with hlt | hgt
    · rw [glueFinColoring_of_le _ cL cR (by omega)] at hcu
      by_cases hu0 : u.val = 0
      · have hu_eq : u = ⟨0, by omega⟩ := Fin.ext hu0
        rw [hu_eq] at hsu
        have h0' : (⟨u.val, by omega⟩ : Fin (s + 1)) = ⟨0, by omega⟩ := Fin.ext hu0
        rw [h0'] at hcu
        exact False.elim (h0_ne hsu.symm hcu)
      · have hx := huniq_L ⟨u.val, by omega⟩ (by dsimp; omega) hlt hsu hcu
        exact Fin.ext (by have hv := congrArg Fin.val hx; dsimp at hv ⊢; omega)
    · by_cases hum : u.val + 1 = m
      · have hu_eq : u = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hu_eq] at hsu hcu
        rw [glueFinColoring_of_ge _ cL cR hagree (by dsimp; omega), hcRm] at hcu
        exact False.elim (hm_ne hsu hcu)
      · rcases hcR with ⟨hsm2, _⟩ | hcR'
        · have := u.isLt; omega
        · rw [glueFinColoring_of_ge _ cL cR hagree (by omega)] at hcu
          exact False.elim (right_half_zero_neighbor_ne hsm hcR' hgt hum hsu hcu)

/-- **Right interior anchor (`u₀` with `s < u₀ < m - 1` of color `α`)**: symmetric right interior
anchor when `u₀` is the unique neighbor of `s` in `{s + 1, ..., m - 2}` of color `α` and all
neighbors of `s` in `{0, ..., s - 1} ∪ {m - 1}` avoid `α`. -/
theorem unique_neighbor_at_interior_right {m s : ℕ} (hm : 4 ≤ m) (hsm : s + 3 ≤ m)
    {H : SimpleGraph (Fin m)} {γ b α : C}
    {cL : Fin (s + 1) → C} {cR : Fin (m - s) → C}
    (hcLs : cL ⟨s, by omega⟩ = γ) (hcR0 : cR ⟨0, by omega⟩ = γ)
    (hcRm : cR ⟨m - 1 - s, by omega⟩ = b)
    {u₀ : Fin (m - s)} (hu₀0 : 0 < u₀.val) (hu₀m : u₀.val + 1 < m - s)
    (hadj_u₀ : H.Adj ⟨s, by omega⟩ ⟨s + u₀.val, by omega⟩) (hcu₀ : cR u₀ = α)
    (huniq_R : ∀ y : Fin (m - s), 0 < y.val → y.val + 1 < m - s →
      H.Adj ⟨s, by omega⟩ ⟨s + y.val, by omega⟩ → cR y = α → y = u₀)
    (hL_ne : ∀ x : Fin (s + 1), x.val < s → H.Adj ⟨s, by omega⟩ ⟨x.val, by omega⟩ → cL x ≠ α)
    (hm_ne : H.Adj ⟨s, by omega⟩ ⟨m - 1, by omega⟩ → b ≠ α) :
    ∃ β : C, ∃! u : Fin m, H.Adj ⟨s, by omega⟩ u ∧
      glueFinColoring (by omega) cL cR u = β := by
  have hagree : cL ⟨s, by omega⟩ = cR ⟨0, by omega⟩ := hcLs.trans hcR0.symm
  refine ⟨α, ⟨s + u₀.val, by omega⟩, ⟨hadj_u₀, ?_⟩, fun u ⟨hsu, hcu⟩ ↦ ?_⟩
  · rw [glueFinColoring_of_ge _ cL cR hagree (by dsimp; omega)]
    have hw' : (⟨s + u₀.val - s, by omega⟩ : Fin (m - s)) = u₀ := Fin.ext (by dsimp; omega)
    rw [hw']; exact hcu₀
  · have hus_ne : u.val ≠ s := fun heq ↦ hsu.ne (Fin.ext heq.symm)
    rcases lt_or_gt_of_ne hus_ne with hlt | hgt
    · rw [glueFinColoring_of_le _ cL cR (by omega)] at hcu
      exact False.elim (hL_ne ⟨u.val, by omega⟩ hlt hsu hcu)
    · by_cases hum : u.val + 1 = m
      · have hu_eq : u = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hu_eq] at hsu hcu
        rw [glueFinColoring_of_ge _ cL cR hagree (by dsimp; omega), hcRm] at hcu
        exact False.elim (hm_ne hsu hcu)
      · rw [glueFinColoring_of_ge _ cL cR hagree (by omega)] at hcu
        have hu' : (⟨s + (u.val - s), by have := u.isLt; omega⟩ : Fin m) = u :=
          Fin.ext (by dsimp; omega)
        have hy := huniq_R ⟨u.val - s, by have := u.isLt; omega⟩ (by dsimp; omega)
          (by have := u.isLt; dsimp; omega) (by rwa [hu']) hcu
        exact Fin.ext (by have hv := congrArg Fin.val hy; dsimp at hv ⊢; omega)

end IntervalGluing

end PaperLib.SimpleGraph

end
