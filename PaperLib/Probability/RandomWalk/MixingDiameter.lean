/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.MarkovChain.FiniteMixing
public import PaperLib.Probability.RandomWalk.GraphGreenKernel
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Diam

import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Diameter Lower Bounds on Markov Mixing Times and Lazy Random Walks

This module establishes the graph-theoretic support-ball lower bound on total-variation mixing
times of Markov chains adapted to finite simple graphs, applies it unconditionally to the
$\frac{1}{2}$-lazy simple random walk on any finite nontrivial connected graph with stationary
degree distribution, and exhibits concrete positive, sharpness, and disconnected examples. All
results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `PaperLib.SimpleGraph.degStationary`: degree-proportional stationary weight vector
  $\pi_G(v) = \deg_G(v) / (2 |E(G)|)$ on a finite locally finite simple graph.

## Main results

* `PaperLib.Matrix.half_le_maxTvDist_of_exists_disjoint_rows`: total-variation lower bound
  $d(t) \ge 1/2$ from two starting states whose $t$-step laws have disjoint support.
* `PaperLib.SimpleGraph.edist_le_of_matrixPow_ne_zero`,
  `PaperLib.SimpleGraph.reachable_of_matrixPow_ne_zero`,
  `PaperLib.SimpleGraph.dist_le_of_matrixPow_ne_zero`: support-ball containment for graphs
  respecting a transition matrix $P$.
* `PaperLib.SimpleGraph.half_le_maxTvDist_of_two_mul_lt_dist`: antipodal total-variation lower
  bound $1/2 \le P.\mathrm{maxTvDist}\,\pi\,t$ whenever $2t < G.\mathrm{dist}\,x\,y$.
* `PaperLib.SimpleGraph.diam_le_two_mul_mixingTime`,
  `PaperLib.SimpleGraph.coe_diam_le_two_mul_mixingTime`: diameter lower bound
  $G.\mathrm{diam} \le 2\,P.\mathrm{mixingTime}\,\pi\,\varepsilon$ for connected finite graphs and
  thresholds $\varepsilon < 1/2$.
* `PaperLib.SimpleGraph.isProbDist_degStationary`,
  `PaperLib.SimpleGraph.isReversibleMeasure_srwMatrix_degStationary`,
  `PaperLib.SimpleGraph.isIrreducible_srwMatrix_of_connected`,
  `PaperLib.SimpleGraph.isPrimitive_lazyChain_srwMatrix_of_connected`: degree stationary
  distribution and lazy simple random walk bridge on finite nontrivial connected simple graphs.
* `PaperLib.SimpleGraph.diam_le_two_mul_mixingTime_lazySrw`,
  `PaperLib.SimpleGraph.diam_le_two_mul_mixingTime_lazySrw_quarter`: unconditional diameter lower
  bound for the $\frac{1}{2}$-lazy simple random walk.
* Concrete examples on `SimpleGraph.cycleGraph 4`, `(⊥ : SimpleGraph (Fin 2))`, and
  `(⊤ : SimpleGraph (Fin 2))`.

## References

* D. A. Levin, Y. Peres, and E. L. Wilmer, *Markov Chains and Mixing Times*, American Mathematical
  Society, 2008, `doi:10.1090/mbk/058`.
* P. Diaconis and D. Stroock, *Geometric Bounds for Eigenvalues of Markov Chains*, Ann. Appl.
  Probab. **1** (1991), 36–61, `doi:10.1214/aoap/1177005980`.
* L. Saloff-Coste, *Lectures on finite Markov chains*, Lectures on Probability Theory and
  Statistics, Springer, 1997, `doi:10.1007/bfb0092621`.

## Tags

Markov chain, mixing time, diameter lower bound, lazy simple random walk, simple graph
-/

public section

namespace PaperLib

open Finset _root_.ProbabilityTheory
open scoped BigOperators Matrix

namespace Matrix

open _root_.Matrix

/-! ### 1. Disjoint-support total-variation lower bound -/

/-- If two starting states $x, y \in S$ have disjoint $t$-step supports under a row-stochastic
matrix $P$, then `P.maxTvDist π t ≥ 1 / 2` for every probability distribution $\pi$. -/
theorem half_le_maxTvDist_of_exists_disjoint_rows {S : Type*} [Fintype S] [DecidableEq S]
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) {π : S → ℝ} (hπ : IsProbDist π) {t : ℕ}
    (hdisj : ∃ x y : S, ∀ z : S, (P ^ t) x z = 0 ∨ (P ^ t) y z = 0) :
    (1 / 2 : ℝ) ≤ P.maxTvDist π t := by
  obtain ⟨x, y, hxy⟩ := hdisj
  have : Nonempty S := ⟨x⟩
  let A : Finset S := univ.filter fun z ↦ (P ^ t) x z ≠ 0
  have hPt := hP.pow t
  have hsum_x : ∑ z ∈ A, (P ^ t) x z = 1 := by
    calc ∑ z ∈ A, (P ^ t) x z
        = ∑ z : S, (P ^ t) x z := by
          refine Finset.sum_subset (subset_univ A) fun z _ hz ↦ ?_
          simpa [A] using hz
      _ = 1 := hPt.row_sum x
  have hsum_y : ∑ z ∈ A, (P ^ t) y z = 0 := by
    refine Finset.sum_eq_zero fun z hz ↦ ?_
    have hzx : (P ^ t) x z ≠ 0 := (Finset.mem_filter.mp hz).2
    exact (hxy z).resolve_left hzx
  have heq_x : ∑ z : S, (P ^ t) x z = ∑ z : S, π z := by rw [hPt.row_sum x, hπ.sum_eq_one]
  have heq_y : ∑ z : S, (P ^ t) y z = ∑ z : S, π z := by rw [hPt.row_sum y, hπ.sum_eq_one]
  have htv_x : |∑ z ∈ A, ((P ^ t) x z - π z)| ≤ tvDistVec ((P ^ t) x) π :=
    abs_sum_sub_le_tvDistVec heq_x A
  have htv_y : |∑ z ∈ A, ((P ^ t) y z - π z)| ≤ tvDistVec ((P ^ t) y) π :=
    abs_sum_sub_le_tvDistVec heq_y A
  have hdiff : (1 : ℝ) =
      |(∑ z ∈ A, ((P ^ t) x z - π z)) - (∑ z ∈ A, ((P ^ t) y z - π z))| := by
    have hs : (∑ z ∈ A, ((P ^ t) x z - π z)) - (∑ z ∈ A, ((P ^ t) y z - π z)) = 1 := by
      simp only [Finset.sum_sub_distrib, hsum_x, hsum_y]; ring
    rw [hs, abs_one]
  have htri : (1 : ℝ) ≤ tvDistVec ((P ^ t) x) π + tvDistVec ((P ^ t) y) π :=
    hdiff.le.trans ((abs_sub _ _).trans (add_le_add htv_x htv_y))
  have hmax (v : S) : tvDistVec ((P ^ t) v) π ≤ P.maxTvDist π t := by
    rw [maxTvDist_eq_sup']
    exact le_sup' (f := fun u : S ↦ tvDistVec ((P ^ t) u) π) (mem_univ v)
  linarith [hmax x, hmax y]

end Matrix

namespace SimpleGraph

open _root_.SimpleGraph

/-! ### 2. Graph support balls and general mixing-time diameter lower bound -/

section GeneralDiameterBound

variable {S : Type*} [Fintype S] [DecidableEq S] (G : SimpleGraph S)

/-- If every nonzero entry of $P$ corresponds to staying put or traversing an edge of $G$, then
$(P^t)_{x,y} \ne 0$ implies $d_G(x, y) \le t$ in $\mathbb{N}\cup\{\infty\}$. -/
theorem edist_le_of_matrixPow_ne_zero {P : Matrix S S ℝ}
    (hgraph : ∀ x y, P x y ≠ 0 → x = y ∨ G.Adj x y) :
    ∀ {t : ℕ} {x y : S}, (P ^ t) x y ≠ 0 → G.edist x y ≤ t
  | 0, x, y, hxy => by
    rw [pow_zero, Matrix.one_apply] at hxy
    have heq : x = y := by
      by_contra hne
      exact hxy (ite_eq_right_iff.mpr fun h ↦ absurd h hne)
    subst heq
    simp
  | t + 1, x, y, hxy => by
    rw [pow_succ, Matrix.mul_apply] at hxy
    obtain ⟨z, _, hzx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hxy
    have hxz : (P ^ t) x z ≠ 0 := left_ne_zero_of_mul hzx
    have hzy : P z y ≠ 0 := right_ne_zero_of_mul hzx
    have hdxz : G.edist x z ≤ t := edist_le_of_matrixPow_ne_zero hgraph hxz
    have hdzy : G.edist z y ≤ 1 := by
      rcases hgraph z y hzy with rfl | hadj
      · simp
      · exact (G.edist_eq_one_iff_adj.mpr hadj).le
    calc G.edist x y
        ≤ G.edist x z + G.edist z y := G.edist_triangle
      _ ≤ (t : ℕ∞) + 1 := add_le_add hdxz hdzy
      _ = ((t + 1 : ℕ) : ℕ∞) := by push_cast; rfl

/-- Under the graph-adaptation condition on $P$, $(P^t)_{x,y} \ne 0$ implies reachability in $G$. -/
theorem reachable_of_matrixPow_ne_zero {P : Matrix S S ℝ}
    (hgraph : ∀ x y, P x y ≠ 0 → x = y ∨ G.Adj x y) {t : ℕ} {x y : S}
    (hxy : (P ^ t) x y ≠ 0) : G.Reachable x y :=
  G.reachable_of_edist_ne_top
    (ne_top_of_le_ne_top (ENat.natCast_ne_top t) (edist_le_of_matrixPow_ne_zero G hgraph hxy))

/-- Under the graph-adaptation condition on $P$, $(P^t)_{x,y} \ne 0$ implies $G.\mathrm{dist}\,x\,y
\le t$. -/
theorem dist_le_of_matrixPow_ne_zero {P : Matrix S S ℝ}
    (hgraph : ∀ x y, P x y ≠ 0 → x = y ∨ G.Adj x y) {t : ℕ} {x y : S}
    (hxy : (P ^ t) x y ≠ 0) : G.dist x y ≤ t :=
  ENat.toNat_le_of_le_natCast (edist_le_of_matrixPow_ne_zero G hgraph hxy)

/-- Contrapositive support-ball vanishing: if $t < G.\mathrm{edist}\,x\,y$, then $(P^t)_{x,y} = 0$.
-/
theorem matrixPow_eq_zero_of_lt_edist {P : Matrix S S ℝ}
    (hgraph : ∀ x y, P x y ≠ 0 → x = y ∨ G.Adj x y) {t : ℕ} {x y : S}
    (ht : (t : ℕ∞) < G.edist x y) : (P ^ t) x y = 0 := by
  by_contra hne
  exact absurd (edist_le_of_matrixPow_ne_zero G hgraph hne) (not_le_of_gt ht)

/-- Contrapositive support-ball vanishing for finite graph distance. -/
theorem matrixPow_eq_zero_of_lt_dist {P : Matrix S S ℝ}
    (hgraph : ∀ x y, P x y ≠ 0 → x = y ∨ G.Adj x y) {t : ℕ} {x y : S}
    (hreach : G.Reachable x y) (ht : t < G.dist x y) : (P ^ t) x y = 0 := by
  apply matrixPow_eq_zero_of_lt_edist G hgraph
  rw [← hreach.coe_dist_eq_edist]
  exact Nat.cast_lt.mpr ht

/-- **Antipodal total-variation lower bound**: if $P$ is row-stochastic and respects $G$, $\pi$ is a
probability distribution, and $x, y$ are reachable with $2t < G.\mathrm{dist}\,x\,y$, then
$1/2 \le P.\mathrm{maxTvDist}\,\pi\,t$. -/
theorem half_le_maxTvDist_of_two_mul_lt_dist {P : Matrix S S ℝ} (hP : IsStochasticMatrix P)
    (hgraph : ∀ x y, P x y ≠ 0 → x = y ∨ G.Adj x y) {π : S → ℝ} (hπ : IsProbDist π)
    {t : ℕ} {x y : S} (hreach : G.Reachable x y) (hdist : 2 * t < G.dist x y) :
    (1 / 2 : ℝ) ≤ P.maxTvDist π t := by
  refine PaperLib.Matrix.half_le_maxTvDist_of_exists_disjoint_rows hP hπ ⟨x, y, fun z ↦ ?_⟩
  by_contra! hne
  have hdxz : G.edist x z ≤ t := edist_le_of_matrixPow_ne_zero G hgraph hne.1
  have hdyz : G.edist y z ≤ t := edist_le_of_matrixPow_ne_zero G hgraph hne.2
  have hzy : G.edist z y = G.edist y z := edist_comm
  have hdxy : G.edist x y ≤ ((2 * t : ℕ) : ℕ∞) := by
    calc G.edist x y
        ≤ G.edist x z + G.edist z y := G.edist_triangle
      _ = G.edist x z + G.edist y z := by rw [hzy]
      _ ≤ (t : ℕ∞) + (t : ℕ∞) := add_le_add hdxz hdyz
      _ = ((2 * t : ℕ) : ℕ∞) := by push_cast; ring
  rw [← hreach.coe_dist_eq_edist, Nat.cast_le] at hdxy
  omega

/-- **Diameter lower bound on mixing time**: on a finite connected graph $G$, for any
graph-adapted row-stochastic matrix $P$, probability distribution $\pi$, and threshold
$\varepsilon < 1/2$ attained by $P.\mathrm{maxTvDist}\,\pi$, one has
$G.\mathrm{diam} \le 2\,P.\mathrm{mixingTime}\,\pi\,\varepsilon$. -/
theorem diam_le_two_mul_mixingTime (hconn : G.Connected) {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) (hgraph : ∀ x y, P x y ≠ 0 → x = y ∨ G.Adj x y)
    {π : S → ℝ} (hπ : IsProbDist π) {ε : ℝ} (hε : ε < 1 / 2)
    (hmix : ∃ t : ℕ, P.maxTvDist π t ≤ ε) :
    G.diam ≤ 2 * P.mixingTime π ε := by
  have : Nonempty S := hconn.nonempty
  obtain ⟨x, y, hxy⟩ := G.exists_dist_eq_diam
  by_contra! hlt
  have htv : (1 / 2 : ℝ) ≤ P.maxTvDist π (P.mixingTime π ε) :=
    half_le_maxTvDist_of_two_mul_lt_dist G hP hgraph hπ (hconn x y) (hxy ▸ hlt)
  linarith [Matrix.maxTvDist_mixingTime_le hmix]

/-- Real-valued version of `PaperLib.SimpleGraph.diam_le_two_mul_mixingTime`. -/
theorem coe_diam_le_two_mul_mixingTime (hconn : G.Connected) {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) (hgraph : ∀ x y, P x y ≠ 0 → x = y ∨ G.Adj x y)
    {π : S → ℝ} (hπ : IsProbDist π) {ε : ℝ} (hε : ε < 1 / 2)
    (hmix : ∃ t : ℕ, P.maxTvDist π t ≤ ε) :
    (G.diam : ℝ) ≤ 2 * (P.mixingTime π ε : ℝ) := by
  exact_mod_cast diam_le_two_mul_mixingTime G hconn hP hgraph hπ hε hmix

end GeneralDiameterBound

/-! ### 3. Degree stationary distribution and lazy simple random walk -/

section LazySimpleRandomWalk

/-- A connected simple graph on a nontrivial vertex type has at least one edge. -/
theorem card_edgeFinset_pos_of_connected {V : Type*} (G : SimpleGraph V) [Fintype G.edgeSet]
    [Nontrivial V] (hconn : G.Connected) : 0 < G.edgeFinset.card := by
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  obtain ⟨w⟩ := hconn u v
  cases w with
  | nil => exact absurd rfl huv
  | @cons _ b _ hadj _ => exact Finset.card_pos.mpr ⟨s(u, b), G.mem_edgeFinset.mpr hadj⟩

/-- Every entry of `G.srwMatrix` nonzero at `(x, y)` implies `G.Adj x y`. -/
theorem srwMatrix_ne_zero_imp_adj {V : Type*} (G : SimpleGraph V) [G.LocallyFinite] {x y : V}
    (h : G.srwMatrix x y ≠ 0) : G.Adj x y := by
  by_contra hnot
  exact h (G.srwMatrix_of_not_adj hnot)

/-- The lazy simple random walk only assigns positive probability to self-loops and edges of `G`.
-/
theorem lazyChain_srwMatrix_ne_zero_imp {V : Type*} (G : SimpleGraph V) [DecidableEq V]
    [G.LocallyFinite] {x y : V} (h : (Matrix.of G.srwMatrix).lazyChain x y ≠ 0) :
    x = y ∨ G.Adj x y := by
  by_contra! hnot
  apply h
  rw [Matrix.lazyChain_apply, ite_eq_right hnot.1, Matrix.of_apply,
    G.srwMatrix_of_not_adj hnot.2]
  norm_num

/-- On a nontrivial connected locally finite graph, `Matrix.of G.srwMatrix` is irreducible. -/
theorem isIrreducible_srwMatrix_of_connected {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    [Nontrivial V] (hconn : G.Connected) :
    Matrix.IsIrreducible (Matrix.of G.srwMatrix) := by
  let _ : Quiver V := Matrix.toQuiver (Matrix.of G.srwMatrix)
  have hwalk : ∀ {x y : V} (w : G.Walk x y), ∃ p : Quiver.Path x y, p.length = w.length := by
    intro x y w
    induction w with
    | nil => exact ⟨.nil, rfl⟩
    | @cons u v z huv q ih =>
      obtain ⟨p, hp⟩ := ih
      have he : u ⟶ v := PLift.up (by
        change 0 < (Matrix.of G.srwMatrix) u v
        rw [Matrix.of_apply, G.srwMatrix_of_adj huv]
        exact inv_pos.mpr (Nat.cast_pos.mpr huv.degree_pos_left))
      exact ⟨(Quiver.Path.nil.cons he).comp p, by
        rw [Quiver.Path.length_comp, hp, Quiver.Path.length_cons, Quiver.Path.length_nil,
          Walk.length_cons, Nat.add_comm]⟩
  refine ⟨fun x y ↦ G.srwMatrix_nonneg x y, fun x y ↦ ?_⟩
  rcases eq_or_ne x y with rfl | hne
  · obtain ⟨z, hxz⟩ := (G.degree_pos_iff_exists_adj x).mp
      (hconn.preconnected.degree_pos_of_nontrivial x)
    let w : G.Walk x x := .cons hxz (.cons hxz.symm .nil)
    obtain ⟨p, hp⟩ := hwalk w
    exact ⟨p, by rw [hp]; simp [w]⟩
  · obtain ⟨w⟩ := hconn x y
    obtain ⟨p, hp⟩ := hwalk w
    have hpos : 0 < w.length := by
      cases w with
      | nil => exact absurd rfl hne
      | cons _ _ => simp
    exact ⟨p, hp ▸ hpos⟩

section FiniteSrw

variable {V : Type*} (G : SimpleGraph V) [Fintype V] [G.LocallyFinite]

/-- The degree-weighted stationary probability distribution on a finite locally finite simple graph
$G$: $\pi_G(v) = \deg_G(v) / (2 |E(G)|)$. -/
@[expose] noncomputable def degStationary (v : V) : ℝ := by
  classical
  exact (G.degree v : ℝ) / (2 * (G.edgeFinset.card : ℝ))

/-- Definitional expansion of `PaperLib.SimpleGraph.degStationary`. -/
theorem degStationary_def [Fintype G.edgeSet] :
    degStationary G = fun v ↦ (G.degree v : ℝ) / (2 * (G.edgeFinset.card : ℝ)) := by
  classical
  funext v
  simp only [degStationary, _root_.SimpleGraph.edgeFinset_card, Set.fintypeCard_eq_ncard]

/-- Pointwise formula for `PaperLib.SimpleGraph.degStationary`. -/
@[simp, grind =]
theorem degStationary_apply [Fintype G.edgeSet] (v : V) :
    degStationary G v = (G.degree v : ℝ) / (2 * (G.edgeFinset.card : ℝ)) :=
  congrFun (degStationary_def G) v

/-- Instance-free formula for `PaperLib.SimpleGraph.degStationary` using `Set.ncard`. -/
theorem degStationary_eq_div_ncard (v : V) :
    degStationary G v = (G.degree v : ℝ) / (2 * (G.edgeSet.ncard : ℝ)) := by
  classical
  rw [degStationary_apply, _root_.SimpleGraph.edgeFinset_card, Set.fintypeCard_eq_ncard]

/-- On a finite nontrivial connected graph, `degStationary G` is a probability distribution. -/
theorem isProbDist_degStationary [Nontrivial V] (hconn : G.Connected) :
    IsProbDist (degStationary G) := by
  classical
  refine isProbDist_iff.mpr ⟨fun v ↦ ?_, ?_⟩
  · rw [degStationary_apply]
    positivity
  · have hpos : (0 : ℝ) < G.edgeFinset.card :=
      Nat.cast_pos.mpr (card_edgeFinset_pos_of_connected G hconn)
    have hsum_nat : ∑ v : V, G.degree v = 2 * G.edgeFinset.card := by
      convert G.sum_degrees_eq_twice_card_edges
    have hsum : (∑ v : V, (G.degree v : ℝ)) = 2 * (G.edgeFinset.card : ℝ) := by
      exact_mod_cast hsum_nat
    simp_rw [degStationary_apply]
    rw [← Finset.sum_div, hsum, div_self (by positivity)]

/-- Detailed balance of `Matrix.of G.srwMatrix` with respect to `degStationary G`. -/
theorem isReversibleMeasure_srwMatrix_degStationary :
    IsReversibleMeasure (Matrix.of G.srwMatrix) (degStationary G) := by
  intro x y
  simp only [Matrix.of_apply, degStationary_eq_div_ncard, div_mul_eq_mul_div,
    G.degree_mul_srwMatrix_symm x y]

/-- On a finite nontrivial connected graph, `Matrix.of G.srwMatrix` is row-stochastic. -/
theorem isStochasticMatrix_srwMatrix_matrix [Nontrivial V] (hconn : G.Connected) :
    IsStochasticMatrix (Matrix.of G.srwMatrix) := by
  rw [isStochasticMatrix_iff]
  refine ⟨fun x y ↦ G.srwMatrix_nonneg x y, fun x ↦ ?_⟩
  have htsum := (G.isStochasticMatrix_srwMatrix_of_connected hconn).tsum_eq_one x
  rwa [tsum_fintype] at htsum

/-- Stationarity of `degStationary G` for `Matrix.of G.srwMatrix`. -/
theorem isStationaryMeasure_srwMatrix_degStationary [Nontrivial V] (hconn : G.Connected) :
    IsStationaryMeasure (Matrix.of G.srwMatrix) (degStationary G) :=
  (isReversibleMeasure_srwMatrix_degStationary G).isStationaryMeasure
    (isStochasticMatrix_srwMatrix_matrix G hconn)

section DecidableVert

variable [DecidableEq V]

/-- Detailed balance of the lazy simple random walk with respect to `degStationary G`. -/
theorem isReversibleMeasure_lazyChain_srwMatrix_degStationary :
    IsReversibleMeasure (Matrix.of G.srwMatrix).lazyChain (degStationary G) :=
  Matrix.isReversibleMeasure_lazyChain (isReversibleMeasure_srwMatrix_degStationary G)

/-- Row-stochasticity of the lazy simple random walk on a finite nontrivial connected graph. -/
theorem isStochasticMatrix_lazyChain_srwMatrix [Nontrivial V] (hconn : G.Connected) :
    IsStochasticMatrix (Matrix.of G.srwMatrix).lazyChain :=
  Matrix.isStochasticMatrix_lazyChain (isStochasticMatrix_srwMatrix_matrix G hconn)

/-- Stationarity of `degStationary G` for the lazy simple random walk. -/
theorem isStationaryMeasure_lazyChain_srwMatrix_degStationary [Nontrivial V]
    (hconn : G.Connected) :
    IsStationaryMeasure (Matrix.of G.srwMatrix).lazyChain (degStationary G) :=
  Matrix.isStationaryMeasure_lazyChain_iff.mpr
    (isStationaryMeasure_srwMatrix_degStationary G hconn)

/-- On a finite nontrivial connected graph, `(Matrix.of G.srwMatrix).lazyChain` is primitive. -/
theorem isPrimitive_lazyChain_srwMatrix_of_connected [Nontrivial V] (hconn : G.Connected) :
    Matrix.IsPrimitive (Matrix.of G.srwMatrix).lazyChain :=
  Matrix.isPrimitive_lazyChain_of_isIrreducible (isIrreducible_srwMatrix_of_connected G hconn)

/-- **Unconditional diameter lower bound for lazy simple random walks**: on any finite nontrivial
connected simple graph $G$, for every $\varepsilon \in (0, 1/2)$,
$G.\mathrm{diam} \le 2\,((\mathrm{of}\,G.\mathrm{srwMatrix}).\mathrm{lazyChain}.\mathrm{mixingTime}
\,(\mathrm{degStationary}\,G)\,\varepsilon)$. -/
theorem diam_le_two_mul_mixingTime_lazySrw [Nontrivial V] (hconn : G.Connected) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    G.diam ≤ 2 * (Matrix.of G.srwMatrix).lazyChain.mixingTime (degStationary G) ε := by
  have hP := isStochasticMatrix_lazyChain_srwMatrix G hconn
  have hPrim := isPrimitive_lazyChain_srwMatrix_of_connected G hconn
  have hstat := isStationaryMeasure_lazyChain_srwMatrix_degStationary G hconn
  have hπ := isProbDist_degStationary G hconn
  have hmix : ∃ t : ℕ, (Matrix.of G.srwMatrix).lazyChain.maxTvDist (degStationary G) t ≤ ε := by
    obtain ⟨t, ht⟩ := hPrim.exists_forall_tvDistVec_vecMul_pow_le hP hstat hπ hε0
    exact ⟨t, Matrix.maxTvDist_le_of_forall hε0.le ht⟩
  exact diam_le_two_mul_mixingTime G hconn hP (fun _ _ ↦ lazyChain_srwMatrix_ne_zero_imp G)
    hπ hε1 hmix

/-- Real-valued version of `PaperLib.SimpleGraph.diam_le_two_mul_mixingTime_lazySrw`. -/
theorem coe_diam_le_two_mul_mixingTime_lazySrw [Nontrivial V] (hconn : G.Connected) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    (G.diam : ℝ) ≤
      2 * ((Matrix.of G.srwMatrix).lazyChain.mixingTime (degStationary G) ε : ℝ) := by
  exact_mod_cast diam_le_two_mul_mixingTime_lazySrw G hconn hε0 hε1

/-- Standard $\varepsilon = 1/4$ specialization of the lazy simple random walk diameter bound. -/
theorem diam_le_two_mul_mixingTime_lazySrw_quarter [Nontrivial V] (hconn : G.Connected) :
    G.diam ≤ 2 * (Matrix.of G.srwMatrix).lazyChain.mixingTime (degStationary G) (1 / 4) :=
  diam_le_two_mul_mixingTime_lazySrw G hconn (by norm_num) (by norm_num)

end DecidableVert

end FiniteSrw

end LazySimpleRandomWalk

/-! ### 4. Concrete positive, sharpness, and disconnected witnesses -/

section Witnesses

/-- On the $4$-cycle `cycleGraph 4`, the degree stationary distribution is uniform: `1 / 4`. -/
theorem degStationary_cycleGraph_four :
    degStationary (cycleGraph 4) = fun _ : Fin 4 ↦ (1 / 4 : ℝ) := by
  have hsum := (cycleGraph 4).sum_degrees_eq_twice_card_edges
  have hdeg : ∀ v : Fin 4, (cycleGraph 4).degree v = 2 := fun v ↦
    cycleGraph_degree_three_le (n := 1) (v := v)
  have hcard : (cycleGraph 4).edgeFinset.card = 4 := by
    simp only [hdeg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
    omega
  funext v
  rw [degStationary_apply (cycleGraph 4) v, hdeg v, hcard]
  norm_num

private lemma diam_cycleGraph_four : (cycleGraph 4).diam = 2 := by
  have hconn : (cycleGraph 4).Connected := connected_cycleGraph_add_one (n := 3)
  have hediam : (cycleGraph 4).ediam ≠ ⊤ := connected_iff_ediam_ne_top.mp hconn
  have hadj_le : ∀ {u v : Fin 4}, (cycleGraph 4).Adj u v → (cycleGraph 4).edist u v ≤ 2 :=
    fun h ↦ (edist_eq_one_iff_adj.mpr h).le.trans (by decide)
  have h2 : ∀ {a b c : Fin 4}, (cycleGraph 4).Adj a b → (cycleGraph 4).Adj b c →
      (cycleGraph 4).edist a c ≤ 2 :=
    fun h1 h2 ↦ (Walk.cons h1 (Walk.cons h2 .nil)).edist_le
  have hle : (cycleGraph 4).diam ≤ 2 := by
    rw [diam]
    refine ENat.toNat_le_of_le_natCast (ediam_le_of_edist_le fun u v ↦ ?_)
    fin_cases u <;> fin_cases v
    all_goals first
      | (simp; done)
      | exact hadj_le (by decide)
      | exact h2 (by decide : (cycleGraph 4).Adj 0 1) (by decide)
      | exact h2 (by decide : (cycleGraph 4).Adj 1 2) (by decide)
      | exact h2 (by decide : (cycleGraph 4).Adj 2 1) (by decide)
      | exact h2 (by decide : (cycleGraph 4).Adj 3 2) (by decide)
  have hge : 2 ≤ (cycleGraph 4).diam := by
    have h1lt : 1 < (cycleGraph 4).dist 0 2 :=
      hconn.one_lt_dist_of_ne_of_not_adj (by decide) (by decide)
    exact (Nat.succ_le_of_lt h1lt).trans (dist_le_diam hediam)
  omega

/-- Positive witness on `cycleGraph 4`: the diameter bound yields mixing time at least `1`. -/
theorem one_le_mixingTime_lazySrw_cycleGraph_four_quarter :
    1 ≤ (Matrix.of (cycleGraph 4).srwMatrix).lazyChain.mixingTime
      (degStationary (cycleGraph 4)) (1 / 4) := by
  have h := diam_le_two_mul_mixingTime_lazySrw_quarter (cycleGraph 4)
    (connected_cycleGraph_add_one (n := 3))
  rw [diam_cycleGraph_four] at h
  omega

private lemma cycleGraph_four_adj_iff (a b : Fin 4) :
    (cycleGraph 4).Adj a b ↔ a.val + 1 = b.val ∨ b.val + 1 = a.val ∨
      (a.val = 0 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 0) := by
  fin_cases a <;> fin_cases b <;> decide

/-- Exact equality witness on `cycleGraph 4`: the lazy walk mixes in `1` step at $\varepsilon =
1/4$, matching `diam / 2 = 1`. -/
theorem mixingTime_lazySrw_cycleGraph_four_quarter :
    (Matrix.of (cycleGraph 4).srwMatrix).lazyChain.mixingTime
      (degStationary (cycleGraph 4)) (1 / 4) = 1 := by
  refine le_antisymm ?_ one_le_mixingTime_lazySrw_cycleGraph_four_quarter
  refine Matrix.mixingTime_le_of_le ?_
  rw [Matrix.maxTvDist_eq_sup', Finset.sup'_le_iff]
  intro x _
  rw [pow_one, degStationary_cycleGraph_four, tvDistVec_apply]
  have hrow : ∀ a b : Fin 4,
      (Matrix.of (cycleGraph 4).srwMatrix).lazyChain a b =
        if a = b then (1 / 2 : ℝ) else if (cycleGraph 4).Adj a b then (1 / 4 : ℝ) else 0 := by
    intro a b
    by_cases h1 : a = b
    · subst h1
      simp only [Matrix.lazyChain_apply, ↓reduceIte, Matrix.of_apply,
        (cycleGraph 4).srwMatrix_self, add_zero, mul_one]
    · by_cases h2 : (cycleGraph 4).Adj a b
      · simp only [Matrix.lazyChain_apply, h1, ↓reduceIte, Matrix.of_apply, h2,
          (cycleGraph 4).srwMatrix_of_adj h2, cycleGraph_degree_three_le (n := 1) (v := a)]
        norm_num
      · simp only [Matrix.lazyChain_apply, h1, ↓reduceIte, Matrix.of_apply, h2,
          (cycleGraph 4).srwMatrix_of_not_adj h2, add_zero, mul_zero]
  fin_cases x <;>
    simp only [Fin.sum_univ_four, hrow, cycleGraph_four_adj_iff, Fin.ext_iff] <;>
    norm_num

/-- Negative witness: `(⊥ : SimpleGraph (Fin 2))` is disconnected. -/
theorem not_connected_bot_fin_two : ¬ (⊥ : SimpleGraph (Fin 2)).Connected :=
  not_connected_bot

/-- Negative witness: `degStationary (⊥ : SimpleGraph (Fin 2))` is not a probability
distribution. -/
theorem not_isProbDist_degStationary_bot_fin_two :
    ¬ IsProbDist (degStationary (⊥ : SimpleGraph (Fin 2))) := by
  intro h
  have hsum := h.sum_eq_one
  simp at hsum

/-- Negative witness: `Matrix.of (⊥ : SimpleGraph (Fin 2)).srwMatrix` is not row-stochastic. -/
theorem not_isStochasticMatrix_srwMatrix_bot_fin_two :
    ¬ IsStochasticMatrix (Matrix.of (⊥ : SimpleGraph (Fin 2)).srwMatrix) := by
  intro h
  have h0 := h.row_sum 0
  simp at h0

/-- Negative witness: `Matrix.of (⊥ : SimpleGraph (Fin 2)).srwMatrix` is not irreducible. -/
theorem not_isIrreducible_srwMatrix_bot_fin_two :
    ¬ Matrix.IsIrreducible (Matrix.of (⊥ : SimpleGraph (Fin 2)).srwMatrix) := by
  intro h
  obtain ⟨j, hj⟩ := h.exists_pos 0
  have hzero : Matrix.of (⊥ : SimpleGraph (Fin 2)).srwMatrix 0 j = 0 := by
    rw [Matrix.of_apply, (⊥ : SimpleGraph (Fin 2)).srwMatrix_of_not_adj (by simp)]
  linarith

/-- Negative witness: the lazy chain of `(⊥ : SimpleGraph (Fin 2))` is also not irreducible. -/
theorem not_isIrreducible_lazyChain_srwMatrix_bot_fin_two :
    ¬ Matrix.IsIrreducible (Matrix.of (⊥ : SimpleGraph (Fin 2)).srwMatrix).lazyChain := by
  intro h
  have hmat : (Matrix.of (⊥ : SimpleGraph (Fin 2)).srwMatrix).lazyChain =
      (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext x y
    rw [Matrix.lazyChain_apply, Matrix.of_apply,
      (⊥ : SimpleGraph (Fin 2)).srwMatrix_of_not_adj (by simp),
      add_zero, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  have hnn : ∀ x y : Fin 2,
      0 ≤ (Matrix.of (⊥ : SimpleGraph (Fin 2)).srwMatrix).lazyChain x y := by
    intro x y
    rw [hmat, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
    split_ifs <;> norm_num
  obtain ⟨k, _, hk⟩ := (Matrix.isIrreducible_iff_exists_pow_pos hnn).mp h 0 1
  rw [hmat, smul_pow, one_pow, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
    ite_eq_right (by decide), mul_zero] at hk
  exact lt_irrefl 0 hk

/-- On `(⊤ : SimpleGraph (Fin 2))`, the degree stationary distribution is uniform: `1 / 2`. -/
theorem degStationary_top_fin_two :
    degStationary (⊤ : SimpleGraph (Fin 2)) = fun _ : Fin 2 ↦ (1 / 2 : ℝ) := by
  funext v
  rw [degStationary_apply (⊤ : SimpleGraph (Fin 2)) v, complete_graph_degree,
    card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
  norm_num

private lemma lazyChain_srwMatrix_top_fin_two_eq (x y : Fin 2) :
    (Matrix.of (⊤ : SimpleGraph (Fin 2)).srwMatrix).lazyChain x y = (1 / 2 : ℝ) := by
  rw [Matrix.lazyChain_apply, Matrix.of_apply]
  by_cases hxy : x = y
  · subst hxy; simp
  · have hadj : (⊤ : SimpleGraph (Fin 2)).Adj x y := hxy
    simp [hxy, hadj, complete_graph_degree, Fintype.card_fin]

/-- At step `0`, `maxTvDist` for the lazy walk on `⊤ : SimpleGraph (Fin 2)` equals `1 / 2`. -/
theorem maxTvDist_lazySrw_top_fin_two_zero :
    (Matrix.of (⊤ : SimpleGraph (Fin 2)).srwMatrix).lazyChain.maxTvDist
      (degStationary (⊤ : SimpleGraph (Fin 2))) 0 = 1 / 2 := by
  rw [Matrix.maxTvDist_eq_sup', degStationary_top_fin_two, pow_zero]
  refine le_antisymm (Finset.sup'_le _ _ fun x _ ↦ ?_) ?_
  · fin_cases x <;>
      simp [tvDistVec_apply, Matrix.one_apply, Fin.sum_univ_two] <;>
      norm_num
  · refine le_trans ?_ (Finset.le_sup' (f := fun x : Fin 2 ↦
      tvDistVec ((1 : Matrix (Fin 2) (Fin 2) ℝ) x) (fun _ ↦ (1 / 2 : ℝ))) (Finset.mem_univ 0))
    simp [tvDistVec_apply, Matrix.one_apply, Fin.sum_univ_two]
    norm_num

/-- At step `1`, `maxTvDist` for the lazy walk on `⊤ : SimpleGraph (Fin 2)` equals `0`. -/
theorem maxTvDist_lazySrw_top_fin_two_one :
    (Matrix.of (⊤ : SimpleGraph (Fin 2)).srwMatrix).lazyChain.maxTvDist
      (degStationary (⊤ : SimpleGraph (Fin 2))) 1 = 0 := by
  rw [Matrix.maxTvDist_eq_sup', degStationary_top_fin_two, pow_one]
  refine le_antisymm (Finset.sup'_le _ _ fun x _ ↦ ?_) ?_
  · rw [tvDistVec_apply]
    simp only [lazyChain_srwMatrix_top_fin_two_eq, sub_self, abs_zero, Finset.sum_const_zero,
      mul_zero, le_rfl]
  · exact le_trans (tvDistVec_nonneg _ _) (Finset.le_sup' (f := fun x : Fin 2 ↦
      tvDistVec ((Matrix.of (⊤ : SimpleGraph (Fin 2)).srwMatrix).lazyChain x)
        (fun _ ↦ (1 / 2 : ℝ))) (Finset.mem_univ 0))

/-- For `ε = 1 / 4 < 1 / 2`, the lazy walk on `⊤ : SimpleGraph (Fin 2)` mixes in `1` step. -/
theorem mixingTime_lazySrw_top_fin_two_quarter :
    (Matrix.of (⊤ : SimpleGraph (Fin 2)).srwMatrix).lazyChain.mixingTime
      (degStationary (⊤ : SimpleGraph (Fin 2))) (1 / 4) = 1 := by
  have hle : (Matrix.of (⊤ : SimpleGraph (Fin 2)).srwMatrix).lazyChain.mixingTime
      (degStationary (⊤ : SimpleGraph (Fin 2))) (1 / 4) ≤ 1 :=
    Matrix.mixingTime_le_of_le (by rw [maxTvDist_lazySrw_top_fin_two_one]; norm_num)
  have hne : (Matrix.of (⊤ : SimpleGraph (Fin 2)).srwMatrix).lazyChain.mixingTime
      (degStationary (⊤ : SimpleGraph (Fin 2))) (1 / 4) ≠ 0 := by
    intro h0
    have hmem := Matrix.maxTvDist_mixingTime_le (ε := (1 / 4 : ℝ))
      ⟨1, by rw [maxTvDist_lazySrw_top_fin_two_one]; norm_num⟩
    rw [h0, maxTvDist_lazySrw_top_fin_two_zero] at hmem
    norm_num at hmem
  omega

/-- Sharpness witness: at the boundary `ε = 1 / 2`, the lazy walk on `⊤ : SimpleGraph (Fin 2)`
has mixing time `0`. -/
theorem mixingTime_lazySrw_top_fin_two_half :
    (Matrix.of (⊤ : SimpleGraph (Fin 2)).srwMatrix).lazyChain.mixingTime
      (degStationary (⊤ : SimpleGraph (Fin 2))) (1 / 2) = 0 :=
  Nat.eq_zero_of_le_zero
    (Matrix.mixingTime_le_of_le (by rw [maxTvDist_lazySrw_top_fin_two_zero]))

/-- Sharpness of `ε < 1 / 2`: at `ε = 1 / 2`, `diam ≤ 2 * mixingTime` fails on
`⊤ : SimpleGraph (Fin 2)`. -/
theorem not_diam_le_two_mul_mixingTime_lazySrw_top_fin_two_half :
    ¬ ((⊤ : SimpleGraph (Fin 2)).diam ≤
      2 * (Matrix.of (⊤ : SimpleGraph (Fin 2)).srwMatrix).lazyChain.mixingTime
        (degStationary (⊤ : SimpleGraph (Fin 2))) (1 / 2)) := by
  rw [diam_top, mixingTime_lazySrw_top_fin_two_half]
  decide

end Witnesses

end SimpleGraph

end PaperLib
