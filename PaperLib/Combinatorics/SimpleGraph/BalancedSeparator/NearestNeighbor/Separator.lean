/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.Combinatorics.SimpleGraph.BalancedSeparator.NearestNeighbor.BallSeparator

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import PaperLib.Geometry.Euclidean.DirectionalCone
import PaperLib.Geometry.Sphere.ConeCovering

/-!
# Miller–Teng–Thurston–Vavasis Nearest-Neighbor Graph Separator Theorem

This module proves the bounded-degree and sublinear vertex-separator theorems for finite
`k`-nearest-neighbor digraphs embedded in `d`-dimensional Euclidean space `ℝ^d` (`d ≥ 1`) under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Definitions (`PaperLib.SimpleGraph.IsNearestNeighborEmbedding`, `nnRadius`, `nnBall`)**:
   `d`-dimensional `k`-nearest-neighbor embeddings of finite loopless digraphs, nearest-neighbor
   radii `r_v`, and open nearest-neighbor balls `B_v = B(φ v, r_v)`.
2. **Acute-cone geometry and bounds
   (`PaperLib.SimpleGraph.norm_sub_lt_of_mem_directionalCone_pi_div_eight`,
   `PaperLib.SimpleGraph.inDegree_le_of_isNearestNeighborEmbedding`,
   `PaperLib.SimpleGraph.degree_toSimpleGraphInclusive_le_of_isNearestNeighborEmbedding`,
   `PaperLib.SimpleGraph.hasBallPly_nnRadius_of_isNearestNeighborEmbedding`)**:
   in-degree bound `k * 7 ^ d`, undirected simple-graph degree bound `k * (7 ^ d + 1)`, and
   ball-ply bound `1 + (k + 1) * 7 ^ d` via `π / 8`-directional cone coverings.
3. **Main separator theorem
   (`PaperLib.SimpleGraph.isNearestNeighborEmbedding_degree_and_separator`,
   `PaperLib.SimpleGraph.exists_separator_of_isNearestNeighborEmbedding`)**:
   for `d ≥ 1` and `k ≥ 0`, every vertex of the underlying undirected simple graph `G₀` has degree
   at most `C(k, d)` and every nonempty subgraph `H` of `G₀` has a vertex separator `S` of size
   `|S| ≤ C(k, d) * |V(H)| ^ (1 - 1 / d)` splitting `H - S` into components of size at most
   `((d + 1) / (d + 2)) * |V(H)|`.
4. **Non-vacuity witnesses
   (`PaperLib.SimpleGraph.completeLooplessDigraph_isNearestNeighborEmbedding`,
   `PaperLib.SimpleGraph.botDigraph_isNearestNeighborEmbedding`)**:
   explicit realizations on `ℝ^d` for `d ≥ 1`, `k ≥ 1` and `k = 0`.

## Main declarations

* `PaperLib.SimpleGraph.IsNearestNeighborEmbedding`,
  `PaperLib.SimpleGraph.nnRadius`, `PaperLib.SimpleGraph.nnBall`: nearest-neighbor embedding
  definitions and radius/ball accessors.
* `PaperLib.SimpleGraph.norm_sub_lt_of_mem_directionalCone_pi_div_eight`: acute-cone distance
  contraction lemma.
* `PaperLib.SimpleGraph.inDegree_le_of_isNearestNeighborEmbedding`,
  `PaperLib.SimpleGraph.degree_toSimpleGraphInclusive_le_of_isNearestNeighborEmbedding`,
  `PaperLib.SimpleGraph.hasBallPly_nnRadius_of_isNearestNeighborEmbedding`: degree and ball-ply
  bounds for nearest-neighbor embeddings.
* `PaperLib.SimpleGraph.nnGraphSeparatorConst`,
  `PaperLib.SimpleGraph.isNearestNeighborEmbedding_degree_and_separator`,
  `PaperLib.SimpleGraph.exists_separator_of_isNearestNeighborEmbedding`: Miller–Teng–Thurston–
  Vavasis (1997) Theorem 3.2.2 and Corollary 3.2.3.
* `PaperLib.SimpleGraph.completeLooplessDigraph_isNearestNeighborEmbedding`,
  `PaperLib.SimpleGraph.botDigraph_isNearestNeighborEmbedding`: non-vacuity witnesses.

## References

* G. L. Miller, S.-H. Teng, W. P. Thurston, and S. A. Vavasis, "Separators for sphere-packings
  and nearest neighbor graphs", *Journal of the ACM* **44** (1997), no. 1, 1–29,
  `doi:10.1145/256292.256294` (Theorem 3.2.2 and Corollary 3.2.3).
-/

public section

open scoped BigOperators Finset InnerProductSpace

namespace PaperLib.SimpleGraph

/-! ### 1. Nearest-Neighbor Digraphs, Cone Contraction, and Degree/Ply Bounds -/

section ConeAndDegreePly

/-- A finite loopless digraph `G` with an injective Euclidean embedding `φ : V → ℝ^d` is a
`d`-dimensional `k`-nearest-neighbor embedding (`def:bs_nn_digraph`) if every vertex has
out-degree at most `k` and every arc `(v, u)` is strictly shorter in `ℝ^d` than every non-arc
`(v, u')` among pairwise distinct vertices `v, u, u'`. -/
@[expose] def IsNearestNeighborEmbedding {d : ℕ} {V : Type*} [Fintype V]
    (G : Digraph V) (φ : V → EuclideanSpace ℝ (Fin d)) (k : ℕ) : Prop :=
  G.IsLoopless ∧ Function.Injective φ ∧ (∀ v : V, G.outDegree v ≤ k) ∧
    ∀ ⦃v u u' : V⦄, v ≠ u → v ≠ u' → u ≠ u' → G.Adj v u → ¬ G.Adj v u' → ‖φ v - φ u‖ < ‖φ v - φ u'‖

/-- Definitional unfolding of `PaperLib.SimpleGraph.IsNearestNeighborEmbedding`. -/
lemma isNearestNeighborEmbedding_def {d : ℕ} {V : Type*} [Fintype V]
    (G : Digraph V) (φ : V → EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    IsNearestNeighborEmbedding G φ k =
      (G.IsLoopless ∧ Function.Injective φ ∧ (∀ v : V, G.outDegree v ≤ k) ∧
        ∀ ⦃v u u' : V⦄, v ≠ u → v ≠ u' → u ≠ u' → G.Adj v u → ¬ G.Adj v u' →
          ‖φ v - φ u‖ < ‖φ v - φ u'‖) :=
  rfl

/-- Characterization of `PaperLib.SimpleGraph.IsNearestNeighborEmbedding`. -/
theorem isNearestNeighborEmbedding_iff {d : ℕ} {V : Type*} [Fintype V]
    (G : Digraph V) (φ : V → EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    IsNearestNeighborEmbedding G φ k ↔
      G.IsLoopless ∧ Function.Injective φ ∧ (∀ v : V, G.outDegree v ≤ k) ∧
        ∀ ⦃v u u' : V⦄, v ≠ u → v ≠ u' → u ≠ u' → G.Adj v u → ¬ G.Adj v u' →
          ‖φ v - φ u‖ < ‖φ v - φ u'‖ :=
  Iff.rfl

/-- The nearest-neighbor radius `r_v = max ({0} ∪ {‖φ v - φ u‖ | G.Adj v u})` at vertex `v`
(`def:bs_nn_digraph`). -/
@[expose] noncomputable def nnRadius {d : ℕ} {V : Type*} [Fintype V]
    (G : Digraph V) (φ : V → EuclideanSpace ℝ (Fin d)) (v : V) : ℝ := by
  classical
  exact (insert (0 : ℝ) ((Finset.univ.filter (G.Adj v)).image (fun u ↦ ‖φ v - φ u‖))).max'
    (Finset.insert_nonempty _ _)

/-- Definitional unfolding of `PaperLib.SimpleGraph.nnRadius`. -/
lemma nnRadius_def {d : ℕ} {V : Type*} [Fintype V]
    (G : Digraph V) (φ : V → EuclideanSpace ℝ (Fin d)) (v : V) :
    nnRadius G φ v =
      @Finset.max' ℝ _
        (insert (0 : ℝ)
          ((@Finset.filter V (G.Adj v) (Classical.decPred _) Finset.univ).image
            (fun u ↦ ‖φ v - φ u‖)))
        (Finset.insert_nonempty _ _) := by
  classical
  rfl

/-- Every nearest-neighbor radius `nnRadius G φ v` is nonnegative. -/
theorem nnRadius_nonneg {d : ℕ} {V : Type*} [Fintype V]
    (G : Digraph V) (φ : V → EuclideanSpace ℝ (Fin d)) (v : V) :
    0 ≤ nnRadius G φ v := by
  classical
  exact Finset.le_max' _ 0 (Finset.mem_insert_self _ _)

/-- For every outgoing arc `(v, u)` of `G`, `‖φ v - φ u‖ ≤ nnRadius G φ v`. -/
theorem norm_sub_le_nnRadius_of_adj {d : ℕ} {V : Type*} [Fintype V]
    (G : Digraph V) (φ : V → EuclideanSpace ℝ (Fin d)) {v u : V} (hadj : G.Adj v u) :
    ‖φ v - φ u‖ ≤ nnRadius G φ v := by
  classical
  refine Finset.le_max' _ _ (Finset.mem_insert_of_mem ?_)
  exact Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, rfl⟩

/-- If `0 < nnRadius G φ v`, there exists an out-neighbor `u` of `v` realizing `nnRadius G φ v`. -/
theorem exists_adj_norm_sub_eq_nnRadius_of_pos {d : ℕ} {V : Type*} [Fintype V]
    {G : Digraph V} {φ : V → EuclideanSpace ℝ (Fin d)} {v : V} (hpos : 0 < nnRadius G φ v) :
    ∃ u : V, G.Adj v u ∧ ‖φ v - φ u‖ = nnRadius G φ v := by
  classical
  have hmem := Finset.max'_mem
    (insert (0 : ℝ) ((Finset.univ.filter (G.Adj v)).image (fun u ↦ ‖φ v - φ u‖)))
    (Finset.insert_nonempty _ _)
  rcases Finset.mem_insert.mp hmem with h0 | himg
  · exact (hpos.ne' h0).elim
  · rcases Finset.mem_image.mp himg with ⟨u, hu, heq⟩
    exact ⟨u, (Finset.mem_filter.mp hu).2, heq⟩

/-- The open nearest-neighbor ball `B_v = Metric.ball (φ v) (nnRadius G φ v)` in `ℝ^d`. -/
@[expose] noncomputable def nnBall {d : ℕ} {V : Type*} [Fintype V]
    (G : Digraph V) (φ : V → EuclideanSpace ℝ (Fin d)) (v : V) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  Metric.ball (φ v) (nnRadius G φ v)

/-- Definitional unfolding of `PaperLib.SimpleGraph.nnBall`. -/
lemma nnBall_def {d : ℕ} {V : Type*} [Fintype V]
    (G : Digraph V) (φ : V → EuclideanSpace ℝ (Fin d)) (v : V) :
    nnBall G φ v = Metric.ball (φ v) (nnRadius G φ v) :=
  rfl

/-- Membership characterization for `PaperLib.SimpleGraph.nnBall`. -/
@[simp] theorem mem_nnBall_iff {d : ℕ} {V : Type*} [Fintype V]
    (G : Digraph V) (φ : V → EuclideanSpace ℝ (Fin d)) (v : V)
    (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ nnBall G φ v ↔ ‖x - φ v‖ < nnRadius G φ v := by
  rw [nnBall, Metric.mem_ball, dist_eq_norm]

/-- **Acute-cone distance contraction** (`lem:bs_nn_cone_contraction`): if `e` is a unit vector and
`a, b ∈ ℝ^d` satisfy `0 < ‖a‖ ≤ ‖b‖` and lie in the closed directional cone of half-angle `π / 8`
around `e`, then `‖b - a‖ < ‖b‖`. -/
theorem norm_sub_lt_of_mem_directionalCone_pi_div_eight {d : ℕ}
    {e a b : EuclideanSpace ℝ (Fin d)} (he : ‖e‖ = 1)
    (ha_pos : 0 < ‖a‖) (hab : ‖a‖ ≤ ‖b‖)
    (ha_cone : ‖a‖ * Real.cos (Real.pi / 8) ≤ ⟪e, a⟫_ℝ)
    (hb_cone : ‖b‖ * Real.cos (Real.pi / 8) ≤ ⟪e, b⟫_ℝ) :
    ‖b - a‖ < ‖b‖ := by
  have hθ : Real.pi / 8 ∈ Set.Icc (0 : ℝ) (Real.pi / 2) :=
    ⟨by positivity, by linarith [Real.pi_pos]⟩
  have ha_mem : a ∈ EuclideanGeometry.directionalCone 0 e (Real.pi / 8) := by
    rw [EuclideanGeometry.mem_directionalCone_iff, sub_zero]
    exact ha_cone
  have hb_mem : b ∈ EuclideanGeometry.directionalCone 0 e (Real.pi / 8) := by
    rw [EuclideanGeometry.mem_directionalCone_iff, sub_zero]
    exact hb_cone
  have hinner_ge : ‖a‖ * ‖b‖ * Real.cos (2 * (Real.pi / 8)) ≤ ⟪a, b⟫_ℝ :=
    EuclideanGeometry.norm_mul_norm_mul_cos_two_mul_le_inner he hθ ha_mem hb_mem
  have hcos_gt : (1 / 2 : ℝ) < Real.cos (2 * (Real.pi / 8)) := by
    rw [show 2 * (Real.pi / 8) = Real.pi / 4 by ring, Real.cos_pi_div_four]
    have hsqrt2 : (1 : ℝ) < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
    linarith
  have hb_pos : 0 < ‖b‖ := lt_of_lt_of_le ha_pos hab
  have hmul_pos : 0 < ‖a‖ * ‖b‖ := mul_pos ha_pos hb_pos
  have hinner_gt : ‖a‖ * ‖b‖ * (1 / 2) < ⟪b, a⟫_ℝ := by
    rw [real_inner_comm]
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_left hcos_gt hmul_pos) hinner_ge
  have hsq_lt : ‖b - a‖ ^ 2 < ‖b‖ ^ 2 := by
    rw [norm_sub_sq_real]
    have hmul_le : ‖a‖ ^ 2 ≤ ‖a‖ * ‖b‖ := by nlinarith
    linarith
  exact lt_of_pow_lt_pow_left₀ 2 hb_pos.le hsq_lt

/-- Every vertex of a `d`-dimensional `k`-nearest-neighbor embedding (`d ≥ 1`) has in-degree at
most `k * 7 ^ d` (`prop:bs_nn_degree_and_ply` (1)). -/
theorem inDegree_le_of_isNearestNeighborEmbedding {d k : ℕ} (hd : 1 ≤ d)
    {V : Type*} [Fintype V] {G : Digraph V} {φ : V → EuclideanSpace ℝ (Fin d)}
    (hnn : IsNearestNeighborEmbedding G φ k) (v : V) :
    G.inDegree v ≤ k * 7 ^ d := by
  classical
  rcases hnn with ⟨hloop, hinj, hout, hstrict⟩
  by_cases hk0 : k = 0
  · subst hk0
    have hin0 : G.inDegree v = 0 := by
      rw [G.inDegree_eq_zero_iff]
      intro u hadj
      have hu0 : G.outDegree u = 0 := Nat.eq_zero_of_le_zero (hout u)
      exact (G.outDegree_eq_zero_iff.mp hu0 v) hadj
    simp [hin0]
  · obtain ⟨C, hC_unit, _, hC_cov, hC_card⟩ :=
      Metric.exists_finset_directionalCone_cover_pi_div_eight hd
    let inNbrs : Finset V := Finset.univ.filter (fun w ↦ G.Adj w v)
    let coneInNbrs : EuclideanSpace ℝ (Fin d) → Finset V := fun e ↦
      inNbrs.filter (fun w ↦ ‖φ w - φ v‖ * Real.cos (Real.pi / 8) ≤ ⟪e, φ w - φ v⟫_ℝ)
    have hsub_biUnion : inNbrs ⊆ C.biUnion coneInNbrs := by
      intro w hw
      have hcov_w : φ w ∈ ⋃ e ∈ C, EuclideanGeometry.directionalCone (φ v) e (Real.pi / 8) := by
        rw [hC_cov (φ v)]
        exact Set.mem_univ _
      rcases Set.mem_iUnion₂.mp hcov_w with ⟨e, heC, hw_cone⟩
      rw [EuclideanGeometry.mem_directionalCone_iff] at hw_cone
      exact Finset.mem_biUnion.mpr ⟨e, heC, Finset.mem_filter.mpr ⟨hw, hw_cone⟩⟩
    have hcone_card : ∀ e ∈ C, (coneInNbrs e).card ≤ k := by
      intro e heC
      by_cases hne : (coneInNbrs e).Nonempty
      · obtain ⟨wstar, hwstar_mem, hwstar_max⟩ :=
          Finset.exists_max_image (coneInNbrs e) (fun w ↦ ‖φ w - φ v‖) hne
        have hwstar_in : G.Adj wstar v :=
          (Finset.mem_filter.mp (Finset.mem_filter.mp hwstar_mem).1).2
        have hwstar_cone : ‖φ wstar - φ v‖ * Real.cos (Real.pi / 8) ≤ ⟪e, φ wstar - φ v⟫_ℝ :=
          (Finset.mem_filter.mp hwstar_mem).2
        have hwstar_ne_v : wstar ≠ v := hloop.ne_of_adj hwstar_in
        have hsub_out : insert v ((coneInNbrs e).erase wstar) ⊆
            Finset.univ.filter (fun u ↦ G.Adj wstar u) := by
          intro w hw
          rcases Finset.mem_insert.mp hw with rfl | hw_erase
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwstar_in⟩
          · have hw_ne_wstar : w ≠ wstar := (Finset.mem_erase.mp hw_erase).1
            have hw_mem := (Finset.mem_erase.mp hw_erase).2
            have hw_in : G.Adj w v := (Finset.mem_filter.mp (Finset.mem_filter.mp hw_mem).1).2
            have hw_ne_v : w ≠ v := hloop.ne_of_adj hw_in
            have hw_cone : ‖φ w - φ v‖ * Real.cos (Real.pi / 8) ≤ ⟪e, φ w - φ v⟫_ℝ :=
              (Finset.mem_filter.mp hw_mem).2
            have hnorm_pos : 0 < ‖φ w - φ v‖ :=
              norm_pos_iff.mpr (sub_ne_zero.mpr (hinj.ne hw_ne_v))
            have hnorm_le : ‖φ w - φ v‖ ≤ ‖φ wstar - φ v‖ := hwstar_max w hw_mem
            have hcontract : ‖(φ wstar - φ v) - (φ w - φ v)‖ < ‖φ wstar - φ v‖ :=
              norm_sub_lt_of_mem_directionalCone_pi_div_eight (hC_unit e heC) hnorm_pos hnorm_le
                hw_cone hwstar_cone
            have hdist_lt : ‖φ wstar - φ w‖ < ‖φ wstar - φ v‖ := by
              simpa [sub_sub_sub_cancel_right] using hcontract
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            by_contra hnot_adj
            have hlt_opp :=
              hstrict hwstar_ne_v (Ne.symm hw_ne_wstar) hw_ne_v.symm hwstar_in hnot_adj
            linarith
        have hv_not_mem : v ∉ (coneInNbrs e).erase wstar := by
          intro hv
          have hv_adj := (Finset.mem_filter.mp (Finset.mem_filter.mp
            (Finset.mem_erase.mp hv).2).1).2
          exact hloop v hv_adj
        have hcard_ins : (insert v ((coneInNbrs e).erase wstar)).card ≤ k := by
          calc (insert v ((coneInNbrs e).erase wstar)).card
              ≤ (Finset.univ.filter (fun u ↦ G.Adj wstar u)).card := Finset.card_le_card hsub_out
            _ = G.outDegree wstar := (G.outDegree_eq_card_filter wstar).symm
            _ ≤ k := hout wstar
        rw [Finset.card_insert_of_notMem hv_not_mem,
          Finset.card_erase_of_mem hwstar_mem] at hcard_ins
        have hpos_card : 1 ≤ (coneInNbrs e).card := Finset.card_pos.mpr hne
        omega
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        rw [hne, Finset.card_empty]
        exact Nat.zero_le k
    calc G.inDegree v
        = inNbrs.card := G.inDegree_eq_card_filter v
      _ ≤ (C.biUnion coneInNbrs).card := Finset.card_le_card hsub_biUnion
      _ ≤ ∑ e ∈ C, (coneInNbrs e).card := Finset.card_biUnion_le
      _ ≤ ∑ _e ∈ C, k := Finset.sum_le_sum fun e heC ↦ hcone_card e heC
      _ = C.card * k := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ 7 ^ d * k := Nat.mul_le_mul_right k hC_card
      _ = k * 7 ^ d := Nat.mul_comm _ _

/-- Every vertex in the underlying undirected simple graph `G.toSimpleGraphInclusive` of a
`d`-dimensional `k`-nearest-neighbor embedding (`d ≥ 1`) has degree at most `k * (7 ^ d + 1)`
(`prop:bs_nn_degree_and_ply` (1)). -/
theorem degree_toSimpleGraphInclusive_le_of_isNearestNeighborEmbedding {d k : ℕ} (hd : 1 ≤ d)
    {V : Type*} [Fintype V] {G : Digraph V} {φ : V → EuclideanSpace ℝ (Fin d)}
    (hnn : IsNearestNeighborEmbedding G φ k) (v : V)
    [Fintype (G.toSimpleGraphInclusive.neighborSet v)] :
    (G.toSimpleGraphInclusive).degree v ≤ k * (7 ^ d + 1) := by
  classical
  have hin : G.inDegree v ≤ k * 7 ^ d := inDegree_le_of_isNearestNeighborEmbedding hd hnn v
  have hout : G.outDegree v ≤ k := hnn.2.2.1 v
  have hsub : (G.toSimpleGraphInclusive).neighborFinset v ⊆
      Finset.univ.filter (fun u ↦ G.Adj v u) ∪ Finset.univ.filter (fun u ↦ G.Adj u v) := by
    intro u hu
    rw [SimpleGraph.mem_neighborFinset] at hu
    change (G.toSimpleGraphInclusive).Adj v u at hu
    simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj] at hu
    rcases hu.2 with huv | hvu
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvu⟩)
  calc (G.toSimpleGraphInclusive).degree v
      = ((G.toSimpleGraphInclusive).neighborFinset v).card := rfl
    _ ≤ (Finset.univ.filter (fun u ↦ G.Adj v u) ∪
          Finset.univ.filter (fun u ↦ G.Adj u v)).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ.filter (fun u ↦ G.Adj v u)).card +
          (Finset.univ.filter (fun u ↦ G.Adj u v)).card := Finset.card_union_le _ _
    _ = G.outDegree v + G.inDegree v := by
        rw [G.outDegree_eq_card_filter v, G.inDegree_eq_card_filter v]
    _ ≤ k + k * 7 ^ d := add_le_add hout hin
    _ = k * (7 ^ d + 1) := by ring

/-- The nearest-neighbor open ball family `{B_v = B(φ v, r_v)}_{v ∈ V}` of a `d`-dimensional
`k`-nearest-neighbor embedding (`d ≥ 1`) has ply at most `1 + (k + 1) * 7 ^ d` in `ℝ^d`
(`prop:bs_nn_degree_and_ply` (2)). -/
theorem hasBallPly_nnRadius_of_isNearestNeighborEmbedding {d k : ℕ} (hd : 1 ≤ d)
    {V : Type*} [Fintype V] {G : Digraph V} {φ : V → EuclideanSpace ℝ (Fin d)}
    (hnn : IsNearestNeighborEmbedding G φ k) :
    HasBallPly φ (nnRadius G φ) (1 + (k + 1) * 7 ^ d) := by
  classical
  rcases hnn with ⟨hloop, hinj, hout, hstrict⟩
  rw [hasBallPly_iff_card_filter]
  intro x
  obtain ⟨C, hC_unit, _, hC_cov, hC_card⟩ :=
    Metric.exists_finset_directionalCone_cover_pi_div_eight hd
  let W : Finset V := Finset.univ.filter (fun v ↦ x ∈ Metric.ball (φ v) (nnRadius G φ v))
  let W0 : Finset V := W.filter (fun v ↦ φ v = x)
  let W' : Finset V := W.filter (fun v ↦ φ v ≠ x)
  have hW_sub : W ⊆ W0 ∪ W' := by
    intro v hv
    by_cases hvx : φ v = x
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hv, hvx⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hv, hvx⟩)
  have hW0_card : W0.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro v₁ hv₁ v₂ hv₂
    exact hinj (((Finset.mem_filter.mp hv₁).2).trans ((Finset.mem_filter.mp hv₂).2).symm)
  let coneW' : EuclideanSpace ℝ (Fin d) → Finset V := fun e ↦
    W'.filter (fun v ↦ ‖φ v - x‖ * Real.cos (Real.pi / 8) ≤ ⟪e, φ v - x⟫_ℝ)
  have hW'_sub : W' ⊆ C.biUnion coneW' := by
    intro v hv
    have hcov_v : φ v ∈ ⋃ e ∈ C, EuclideanGeometry.directionalCone x e (Real.pi / 8) := by
      rw [hC_cov x]
      exact Set.mem_univ _
    rcases Set.mem_iUnion₂.mp hcov_v with ⟨e, heC, hv_cone⟩
    rw [EuclideanGeometry.mem_directionalCone_iff] at hv_cone
    exact Finset.mem_biUnion.mpr ⟨e, heC, Finset.mem_filter.mpr ⟨hv, hv_cone⟩⟩
  have hcone_card : ∀ e ∈ C, (coneW' e).card ≤ k + 1 := by
    intro e heC
    by_cases hne : (coneW' e).Nonempty
    · obtain ⟨vstar, hvstar_mem, hvstar_max⟩ :=
        Finset.exists_max_image (coneW' e) (fun v ↦ ‖φ v - x‖) hne
      have hvstar_W' := (Finset.mem_filter.mp hvstar_mem).1
      have hvstar_W := (Finset.mem_filter.mp hvstar_W').1
      have hvstar_ball : x ∈ Metric.ball (φ vstar) (nnRadius G φ vstar) :=
        (Finset.mem_filter.mp hvstar_W).2
      have hvstar_cone : ‖φ vstar - x‖ * Real.cos (Real.pi / 8) ≤ ⟪e, φ vstar - x⟫_ℝ :=
        (Finset.mem_filter.mp hvstar_mem).2
      have hdist_lt_r : ‖x - φ vstar‖ < nnRadius G φ vstar := by
        simpa [Metric.mem_ball, dist_eq_norm] using hvstar_ball
      have hr_pos : 0 < nnRadius G φ vstar := lt_of_le_of_lt (norm_nonneg _) hdist_lt_r
      obtain ⟨ustar, hustar_adj, hustar_eq⟩ := exists_adj_norm_sub_eq_nnRadius_of_pos hr_pos
      have hustar_ne : vstar ≠ ustar := hloop.ne_of_adj hustar_adj
      have hsub_out : (coneW' e).erase vstar ⊆ Finset.univ.filter (fun v ↦ G.Adj vstar v) := by
        intro v hv
        have hv_ne_vstar : v ≠ vstar := (Finset.mem_erase.mp hv).1
        have hv_mem := (Finset.mem_erase.mp hv).2
        have hv_W' := (Finset.mem_filter.mp hv_mem).1
        have hv_ne_x : φ v ≠ x := (Finset.mem_filter.mp hv_W').2
        have hv_cone : ‖φ v - x‖ * Real.cos (Real.pi / 8) ≤ ⟪e, φ v - x⟫_ℝ :=
          (Finset.mem_filter.mp hv_mem).2
        have ha_pos : 0 < ‖φ v - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hv_ne_x)
        have ha_le : ‖φ v - x‖ ≤ ‖φ vstar - x‖ := hvstar_max v hv_mem
        have hcontract : ‖(φ vstar - x) - (φ v - x)‖ < ‖φ vstar - x‖ :=
          norm_sub_lt_of_mem_directionalCone_pi_div_eight (hC_unit e heC) ha_pos ha_le
            hv_cone hvstar_cone
        have hdist_chain : ‖φ vstar - φ v‖ < ‖φ vstar - φ ustar‖ := by
          calc ‖φ vstar - φ v‖
              = ‖(φ vstar - x) - (φ v - x)‖ := by rw [sub_sub_sub_cancel_right]
            _ < ‖φ vstar - x‖ := hcontract
            _ = ‖x - φ vstar‖ := norm_sub_rev _ _
            _ < nnRadius G φ vstar := hdist_lt_r
            _ = ‖φ vstar - φ ustar‖ := hustar_eq.symm
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        by_cases hvu : v = ustar
        · rwa [hvu]
        · by_contra hnot_adj
          have hlt_opp := hstrict hustar_ne hv_ne_vstar.symm (Ne.symm hvu) hustar_adj hnot_adj
          linarith
      have herase_le : ((coneW' e).erase vstar).card ≤ k := by
        calc ((coneW' e).erase vstar).card
            ≤ (Finset.univ.filter (fun v ↦ G.Adj vstar v)).card := Finset.card_le_card hsub_out
          _ = G.outDegree vstar := (G.outDegree_eq_card_filter vstar).symm
          _ ≤ k := hout vstar
      have hcard_ins : (coneW' e).card = ((coneW' e).erase vstar).card + 1 := by
        rw [Finset.card_erase_of_mem hvstar_mem]
        have hpos_card : 1 ≤ (coneW' e).card := Finset.card_pos.mpr hne
        omega
      omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [hne, Finset.card_empty]
      exact Nat.zero_le _
  have hW'_card : W'.card ≤ (k + 1) * 7 ^ d := by
    calc W'.card
        ≤ (C.biUnion coneW').card := Finset.card_le_card hW'_sub
      _ ≤ ∑ e ∈ C, (coneW' e).card := Finset.card_biUnion_le
      _ ≤ ∑ _e ∈ C, (k + 1) := Finset.sum_le_sum fun e heC ↦ hcone_card e heC
      _ = C.card * (k + 1) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ 7 ^ d * (k + 1) := Nat.mul_le_mul_right (k + 1) hC_card
      _ = (k + 1) * 7 ^ d := Nat.mul_comm _ _
  calc W.card
      ≤ (W0 ∪ W').card := Finset.card_le_card hW_sub
    _ ≤ W0.card + W'.card := Finset.card_union_le _ _
    _ ≤ 1 + (k + 1) * 7 ^ d := add_le_add hW0_card hW'_card

end ConeAndDegreePly

/-! ### 2. Main Separator Theorem and Non-Vacuity Witnesses -/

section MainTheorem

/-- Explicit constant `C(k, d) = ballSeparatorConst (1 + (k + 1) * 7 ^ d) d` in the
Miller–Teng–Thurston–Vavasis Nearest-Neighbor Graph Separator Theorem (`thm:bs_nn_separator`). -/
@[expose] noncomputable def nnGraphSeparatorConst (k d : ℕ) : ℝ :=
  ballSeparatorConst (1 + (k + 1) * 7 ^ d) d

/-- Definitional unfolding of `PaperLib.SimpleGraph.nnGraphSeparatorConst`. -/
lemma nnGraphSeparatorConst_def (k d : ℕ) :
    nnGraphSeparatorConst k d = ballSeparatorConst (1 + (k + 1) * 7 ^ d) d :=
  rfl

/-- Strict positivity of `PaperLib.SimpleGraph.nnGraphSeparatorConst k d`. -/
theorem nnGraphSeparatorConst_pos (k d : ℕ) : 0 < nnGraphSeparatorConst k d :=
  ballSeparatorConst_pos (1 + (k + 1) * 7 ^ d) d

/-- Explicit-constant form of the **Miller–Teng–Thurston–Vavasis Nearest-Neighbor Graph Separator
Theorem** (`Theorem 3.2.2` and `Corollary 3.2.3` / `thm:bs_nn_separator`). -/
theorem isNearestNeighborEmbedding_degree_and_separator {d k : ℕ} (hd : 1 ≤ d)
    {V : Type*} [Fintype V] {G : Digraph V} {φ : V → EuclideanSpace ℝ (Fin d)}
    (hnn : IsNearestNeighborEmbedding G φ k) :
    (∀ (v : V) [Fintype (G.toSimpleGraphInclusive.neighborSet v)],
      ((G.toSimpleGraphInclusive).degree v : ℝ) ≤ nnGraphSeparatorConst k d) ∧
    (∀ H : G.toSimpleGraphInclusive.Subgraph, 1 ≤ H.verts.ncard →
      ∃ S : Set H.verts,
        (S.ncard : ℝ) ≤ nnGraphSeparatorConst k d * (H.verts.ncard : ℝ) ^ (1 - 1 / (d : ℝ)) ∧
        ∀ C : (H.coe.induce Sᶜ).ConnectedComponent,
          (C.supp.ncard : ℝ) ≤ ((d : ℝ) + 1) / ((d : ℝ) + 2) * (H.verts.ncard : ℝ)) := by
  classical
  let K : ℕ := 1 + (k + 1) * 7 ^ d
  have hK : 1 ≤ K := Nat.le_add_right 1 _
  have hdeg : ∀ (v : V) [Fintype (G.toSimpleGraphInclusive.neighborSet v)],
      ((G.toSimpleGraphInclusive).degree v : ℝ) ≤ nnGraphSeparatorConst k d := by
    intro v _inst
    have h7pow : 1 ≤ 7 ^ d := Nat.one_le_pow d 7 (by norm_num)
    have hdeg_nat : (G.toSimpleGraphInclusive).degree v ≤ 2 * K := by
      have h1 := degree_toSimpleGraphInclusive_le_of_isNearestNeighborEmbedding hd hnn v
      have h2 : k * (7 ^ d + 1) = k * 7 ^ d + k := by ring
      have h3 : k ≤ k * 7 ^ d := Nat.le_mul_of_pos_right k h7pow
      have h4 : k * 7 ^ d ≤ (k + 1) * 7 ^ d := Nat.mul_le_mul_right _ (Nat.le_succ k)
      have h5 : 2 * (k * 7 ^ d) ≤ 2 * K := by
        dsimp only [K]
        omega
      omega
    have hdeg_real : ((G.toSimpleGraphInclusive).degree v : ℝ) ≤ 2 * (K : ℝ) := by
      exact_mod_cast hdeg_nat
    exact hdeg_real.trans (le_trans (le_max_left _ _) (le_max_right _ _))
  have hsep : ∀ H : G.toSimpleGraphInclusive.Subgraph, 1 ≤ H.verts.ncard →
      ∃ S : Set H.verts,
        (S.ncard : ℝ) ≤ nnGraphSeparatorConst k d * (H.verts.ncard : ℝ) ^ (1 - 1 / (d : ℝ)) ∧
        ∀ C : (H.coe.induce Sᶜ).ConnectedComponent,
          (C.supp.ncard : ℝ) ≤ ((d : ℝ) + 1) / ((d : ℝ) + 2) * (H.verts.ncard : ℝ) := by
    intro H hH_card
    have hH_ne : H.verts.Nonempty := by
      rw [← Set.ncard_pos H.verts.toFinite]
      exact hH_card
    have : Nonempty H.verts := hH_ne.to_subtype
    let f : H.verts → EuclideanSpace ℝ (Fin d) := fun v ↦ φ v.1
    let r : H.verts → ℝ := fun v ↦ nnRadius G φ v.1
    have hf_inj : Function.Injective f := fun _ _ h ↦ Subtype.ext (hnn.2.1 h)
    have hr_nonneg : ∀ v : H.verts, 0 ≤ r v := fun v ↦ nnRadius_nonneg G φ v.1
    have hply_full : HasBallPly φ (nnRadius G φ) K :=
      hasBallPly_nnRadius_of_isNearestNeighborEmbedding hd hnn
    have hply_sub : HasBallPly f r K :=
      HasBallPly.comp_injective hply_full Subtype.val_injective
    obtain ⟨I_pos, I_neg, S_fin, _, _, _, hcov, hpos_card, hneg_card, hS_card, hball_sep⟩ :=
      exists_ball_separator_of_hasBallPly hd hK hf_inj hr_nonneg hply_sub
    have hcard_eq : Fintype.card H.verts = H.verts.ncard := by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    refine ⟨(S_fin : Set H.verts), ?_, ?_⟩
    · rw [Set.ncard_coe_finset]
      simpa only [hcard_eq, nnGraphSeparatorConst] using hS_card
    · intro C
      let x₀ : ↥((S_fin : Set H.verts)ᶜ) := Quot.out C
      have hx₀_supp : x₀ ∈ C.supp := by
        change (H.coe.induce (S_fin : Set H.verts)ᶜ).connectedComponentMk (Quot.out C) = C
        exact Quot.out_eq C
      have hwalk_side : ∀ (I_side I_other : Finset H.verts),
          (∀ u : H.verts, u ∉ S_fin → u ∈ I_side ∨ u ∈ I_other) →
          (∀ u ∈ I_side, ∀ v ∈ I_other, max (r u) (r v) < ‖f u - f v‖) →
          x₀.1 ∈ I_side → ∀ y ∈ C.supp, y.1 ∈ I_side := by
        intro I_side I_other hside_cov hside hx₀_side y hy_supp
        have hreach : (H.coe.induce (S_fin : Set H.verts)ᶜ).Reachable x₀ y := by
          apply SimpleGraph.ConnectedComponent.exact
          have h1 : (H.coe.induce (S_fin : Set H.verts)ᶜ).connectedComponentMk x₀ = C := hx₀_supp
          have h2 : (H.coe.induce (S_fin : Set H.verts)ᶜ).connectedComponentMk y = C := hy_supp
          exact h1.trans h2.symm
        obtain ⟨p⟩ := hreach
        have hwalk : ∀ {a b : ↥((S_fin : Set H.verts)ᶜ)}
            (q : (H.coe.induce (S_fin : Set H.verts)ᶜ).Walk a b),
            a.1 ∈ I_side → b.1 ∈ I_side := by
          intro a b q
          induction q with
          | nil => exact id
          | @cons a b c hadj _ ih =>
            intro ha_side
            apply ih
            have hadj_G0 : G.toSimpleGraphInclusive.Adj a.1.1 b.1.1 := H.adj_sub hadj
            have hdist_le : ‖f a.1 - f b.1‖ ≤ max (r a.1) (r b.1) := by
              simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj] at hadj_G0
              rcases hadj_G0.2 with hab | hba
              · exact le_trans (norm_sub_le_nnRadius_of_adj G φ hab) (le_max_left _ _)
              · rw [norm_sub_rev]
                exact le_trans (norm_sub_le_nnRadius_of_adj G φ hba) (le_max_right _ _)
            rcases hside_cov b.1 b.2 with hb_side | hb_other
            · exact hb_side
            · exact absurd (hside a.1 ha_side b.1 hb_other) (not_lt.mpr hdist_le)
        exact hwalk p hx₀_side
      have hcard_le_finset : ∀ (I_side : Finset H.verts),
          (∀ y ∈ C.supp, y.1 ∈ I_side) → C.supp.ncard ≤ I_side.card := by
        intro I_side hsub
        have hsub_img : Subtype.val '' C.supp ⊆ (I_side : Set H.verts) := by
          rintro v ⟨y, hy, rfl⟩
          exact hsub y hy
        calc C.supp.ncard
            = (Subtype.val '' C.supp).ncard :=
              (Set.ncard_image_of_injective C.supp Subtype.val_injective).symm
          _ ≤ (I_side : Set H.verts).ncard :=
              Set.ncard_le_ncard hsub_img (Set.toFinite _)
          _ = I_side.card := Set.ncard_coe_finset _
      rcases hcov x₀.1 with hx₀_pos | hx₀_neg | hx₀_S
      · have hsub_pos : ∀ y ∈ C.supp, y.1 ∈ I_pos := by
          refine hwalk_side I_pos I_neg ?_ hball_sep hx₀_pos
          intro u hu
          rcases hcov u with h1 | h2 | h3
          · exact Or.inl h1
          · exact Or.inr h2
          · exact (hu h3).elim
        have hnc : (C.supp.ncard : ℝ) ≤ (I_pos.card : ℝ) := by
          exact_mod_cast hcard_le_finset I_pos hsub_pos
        exact hnc.trans (by simpa only [hcard_eq] using hpos_card)
      · have hsub_neg : ∀ y ∈ C.supp, y.1 ∈ I_neg := by
          refine hwalk_side I_neg I_pos ?_ ?_ hx₀_neg
          · intro u hu
            rcases hcov u with h1 | h2 | h3
            · exact Or.inr h1
            · exact Or.inl h2
            · exact (hu h3).elim
          · intro u hu v hv
            rw [max_comm, norm_sub_rev]
            exact hball_sep v hv u hu
        have hnc : (C.supp.ncard : ℝ) ≤ (I_neg.card : ℝ) := by
          exact_mod_cast hcard_le_finset I_neg hsub_neg
        exact hnc.trans (by simpa only [hcard_eq] using hneg_card)
      · exact (x₀.2 hx₀_S).elim
  exact ⟨hdeg, hsep⟩

/-- **Miller–Teng–Thurston–Vavasis Nearest-Neighbor Graph Separator Theorem**
(`Theorem 3.2.2` and `Corollary 3.2.3` / `thm:bs_nn_separator`): for every integer dimension
`d ≥ 1` and integer `k ≥ 0`, there exists a constant `C(k, d) > 0` such that whenever `G` is a
finite loopless directed graph of out-degree at most `k` admitting an injective Euclidean
nearest-neighbor embedding `φ : V → ℝ^d`, every vertex of `G₀ = G.toSimpleGraphInclusive` has
degree at most `C(k, d)`, and every nonempty subgraph `H` of `G₀` admits a vertex separator
`S ⊆ V(H)` of size `|S| ≤ C(k, d) * |V(H)| ^ (1 - 1 / d)` whose complementary components in
`H - S` each have at most `((d + 1) / (d + 2)) * |V(H)|` vertices. -/
theorem exists_separator_of_isNearestNeighborEmbedding (d k : ℕ) (hd : 1 ≤ d) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {V : Type*} [Fintype V] (G : Digraph V) (φ : V → EuclideanSpace ℝ (Fin d)),
        IsNearestNeighborEmbedding G φ k →
          (∀ (v : V) [Fintype (G.toSimpleGraphInclusive.neighborSet v)],
            ((G.toSimpleGraphInclusive).degree v : ℝ) ≤ C) ∧
          (∀ H : G.toSimpleGraphInclusive.Subgraph, 1 ≤ H.verts.ncard →
            ∃ S : Set H.verts,
              (S.ncard : ℝ) ≤ C * (H.verts.ncard : ℝ) ^ (1 - 1 / (d : ℝ)) ∧
              ∀ Ccomp : (H.coe.induce Sᶜ).ConnectedComponent,
                (Ccomp.supp.ncard : ℝ) ≤
                  ((d : ℝ) + 1) / ((d : ℝ) + 2) * (H.verts.ncard : ℝ)) :=
  ⟨nnGraphSeparatorConst k d, nnGraphSeparatorConst_pos k d,
    fun _ _ hnn ↦ isNearestNeighborEmbedding_degree_and_separator hd hnn⟩

/-- **Non-vacuity witness on `ℝ^d` (`prop:bs_nn_witness`)**: for `d ≥ 1` and `k ≥ 1`, the loopless
complete digraph `(⊤ : Digraph (Fin (k + 1))).loopless` embedded linearly along the first
coordinate axis `i ↦ i • e₁` is a `d`-dimensional `k`-nearest-neighbor embedding whose underlying
undirected simple graph is the complete graph `⊤ : SimpleGraph (Fin (k + 1))`. -/
theorem completeLooplessDigraph_isNearestNeighborEmbedding {d k : ℕ} (hd : 1 ≤ d) (_hk : 1 ≤ k) :
    let G : Digraph (Fin (k + 1)) := (⊤ : Digraph (Fin (k + 1))).loopless
    let φ : Fin (k + 1) → EuclideanSpace ℝ (Fin d) :=
      fun i ↦ (i : ℝ) • EuclideanSpace.single ⟨0, hd⟩ 1
    IsNearestNeighborEmbedding G φ k ∧ G.toSimpleGraphInclusive = ⊤ := by
  classical
  intro G φ
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro v hv
    exact hv.2 rfl
  · intro i j hij
    have hcoord := congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ x ⟨0, hd⟩) hij
    simp only [φ, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, ↓reduceIte,
      mul_one] at hcoord
    exact Fin.ext (Nat.cast_injective hcoord)
  · intro v
    rw [G.outDegree_eq_card_filter v]
    have hfilt : Finset.univ.filter (fun u : Fin (k + 1) ↦ G.Adj v u) = Finset.univ.erase v := by
      ext u
      simp [G, Digraph.loopless_adj, ne_comm]
    rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_fin]
    omega
  · intro v u u' _ hvu' _ _ hnot
    exfalso
    exact hnot ⟨trivial, hvu'⟩
  · ext i j
    simp only [G, Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, Digraph.loopless_adj,
      Digraph.top_adj, SimpleGraph.top_adj]
    tauto

/-- Non-vacuity witness for `k = 0`: for every `d ≥ 1`, the empty digraph on `Fin 2` with
distinct collinear embeddings is a `d`-dimensional `0`-nearest-neighbor embedding. -/
theorem botDigraph_isNearestNeighborEmbedding {d : ℕ} (hd : 1 ≤ d) :
    let G : Digraph (Fin 2) := ⊥
    let φ : Fin 2 → EuclideanSpace ℝ (Fin d) :=
      fun i ↦ (i : ℝ) • EuclideanSpace.single ⟨0, hd⟩ 1
    IsNearestNeighborEmbedding G φ 0 := by
  intro G φ
  refine ⟨fun _ h ↦ h, ?_, fun v ↦ by simp [G], ?_⟩
  · intro i j hij
    have hcoord := congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ x ⟨0, hd⟩) hij
    simp only [φ, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, ↓reduceIte,
      mul_one] at hcoord
    exact Fin.ext (Nat.cast_injective hcoord)
  · intro _ _ _ _ _ _ h
    exact h.elim

end MainTheorem

end SimpleGraph

end PaperLib

