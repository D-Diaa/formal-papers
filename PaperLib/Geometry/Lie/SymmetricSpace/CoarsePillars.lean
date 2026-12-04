/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.CoarseWiring.DiestelLeader
public import PaperLib.Combinatorics.SimpleGraph.SeparationProfile.Defs
public import PaperLib.Combinatorics.SimpleGraph.SeparationProfile.Examples
public import PaperLib.Geometry.Lie.SymmetricSpace.Basic
public import PaperLib.Geometry.Lie.SymmetricSpace.RankOne
public import PaperLib.Geometry.Riemannian.CoveringAverage
public import PaperLib.Geometry.Hyperbolic.UpperHalfSpace
public import PaperLib.Meta.Megatheorem

import PaperLib.Geometry.Riemannian.Hadamard.HyperbolicTrig
import PaperLib.Geometry.Riemannian.VolumeGrowth
import PaperLib.Topology.MetricSpace.SeparatedSet
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.HopfRinow
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Minimizing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Coarse-Geometry Pillars of Symmetric Spaces and Geodesic Delone Nets

Bridges Riemannian symmetric spaces (`PaperLib.Geometry.Lie.SymmetricSpace.{Basic,RankOne}`,
`PaperLib.Geometry.Hyperbolic.UpperHalfSpace`, `PaperLib.Geometry.Riemannian.VolumeGrowth`) with
asymptotic graph separation profiles (`PaperLib.Combinatorics.SimpleGraph.SeparationProfile`,
`DiestelLeader`).

## Main definitions

No new public data definitions; operates on `PaperLib.SymmetricSpace.IsRiemannianSymmetricSpace`,
`PaperLib.SymmetricSpace.HasNonCompactFactorRankAtLeastTwo`,
`PaperLib.SymmetricSpace.RankOneHyperbolicType`, `PaperLib.Manifold.IsRiemannianGaloisCovering`,
`SimpleGraph.diestelLeaderTwo`, and `PaperLib.SimpleGraph.separationProfile`.

## Main results

* **Geodesic Delone Net Graph, Homothety, and Dimension Bridges (standard Lean axioms)**:
  * `PaperLib.SymmetricSpace.exists_boundedDegree_graph_quasiIsometric_of_ballMeasureBounds`,
    `PaperLib.SymmetricSpace.exists_boundedDegree_graph_quasiIsometric_of_controlledGrowth`
  * `PaperLib.SymmetricSpace.isQuasiIsometric_realRankOneSpace_upperHalfSpace`
  * `PaperLib.SymmetricSpace.isQuasiIsometric_prod_snd_of_compact`,
    `PaperLib.SymmetricSpace.isQuasiIsometric_compact_prod_snd`
  * `PaperLib.SymmetricSpace.exists_boundedDegree_graph_quasiIsometric_rankOneProd`
  * `PaperLib.SymmetricSpace.three_le_finrank_of_hasNonCompactFactorRankAtLeastTwo`
* **Canonical Megatheorem Pillars** (`megatheorem`):
  * `PaperLib.SymmetricSpace.borel_exists_compact_riemannianGaloisCovering`
  * `PaperLib.SymmetricSpace.humeMackayTessera_higherRank_dl22_embedding`
  * `PaperLib.SymmetricSpace.humeMackayTessera_higherRank_separation`
  * `PaperLib.SymmetricSpace.humeMackayTessera_rankOne_separation`
* **Megatheorem Corollaries** (`@[megatheorem_corollary]`):
  * `PaperLib.SymmetricSpace.exists_dl22_quasiIsometricEmbedding_of_higherRank`,
    `PaperLib.SymmetricSpace.separationProfile_higherRank_asympEquiv`,
    `PaperLib.SymmetricSpace.separationProfile_rankOne_compactProd_asympEquiv_eq_one`,
    `PaperLib.SymmetricSpace.separationProfile_rankOne_compactProd_asympEquiv_two_le`,
    `PaperLib.SymmetricSpace.separationProfile_upperHalfSpace_two_asympEquiv`
* **Base Cases & Sharpness Witnesses (standard Lean axioms)**:
  * `PaperLib.SymmetricSpace.borel_baseCase_euclideanZero`,
    `PaperLib.SymmetricSpace.not_asympEquiv_separationProfile_intGridGraph_two_higherRank`

## References

* A. Borel, *Compact Clifford--Klein forms of symmetric spaces*, Topology **2** (1963), 111–122,
  DOI `10.1016/0040-9383(63)90026-0`.
* I. Benjamini, O. Schramm, and Á. Timár, *On the separation profile of infinite graphs*,
  Groups Geom. Dyn. **6** (2012), 639–658, DOI `10.4171/ggd/168`.
* D. Hume, J. M. Mackay, and R. Tessera, *Poincaré profiles of groups and spaces*, Rev. Math.
  Iberoam. **36** (2020), 1835–1886, DOI `10.4171/rmi/1184`.
* D. Hume, J. M. Mackay, and R. Tessera, *Poincaré profiles of Lie groups and a coarse geometric
  dichotomy*, Geom. Funct. Anal. **32** (2022), 1063–1133, DOI `10.1007/s00039-022-00617-4`.
* M. R. Bridson and A. Haefliger, *Metric Spaces of Non-Positive Curvature*, Springer, 1999,
  DOI `10.1007/978-3-662-12494-9`.
* M. S. Raghunathan, *Discrete Subgroups of Lie Groups*, Springer, 1972,
  DOI `10.1007/978-3-642-86426-1`.
-/

public section

open Bundle Function Manifold MeasureTheory Metric Set TopologicalSpace TauCeti
open PaperLib.Manifold (IsRiemannianGaloisCovering isRiemannianGaloisCovering_id)
open PaperLib.Riemannian
open scoped Bundle ContDiff ENNReal InnerProductSpace Manifold NNReal TauCeti Topology
open scoped PaperLib.Hyperbolic.UpperHalfSpace

noncomputable section

namespace PaperLib.SymmetricSpace

/-! ### 1. Geodesic Delone Net Graph, Homothety, and Dimension Bridges (standard Lean axioms) -/

section DeloneNetGraph

private lemma mem_Icc_nat_div_of_le {k N : ℕ} (hk : k ≤ N) :
    ((k : ℝ) / (N : ℝ)) ∈ Icc (0 : ℝ) 1 := by
  refine ⟨by positivity, ?_⟩
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · rw [div_le_one (by positivity)]; exact_mod_cast hk

private lemma dist_le_three_mul_walk_length {M : Type*} [PseudoMetricSpace M] {S : Set M}
    {Y : SimpleGraph S} (hY : ∀ u v : S, Y.Adj u v → dist (u : M) (v : M) ≤ 3) :
    ∀ {u v : S} (w : Y.Walk u v), dist (u : M) (v : M) ≤ 3 * (w.length : ℝ)
  | _, _, .nil => by simp
  | u, v, .cons (v := m) hadj w => by
    have ih := dist_le_three_mul_walk_length hY w
    simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
    linarith [dist_triangle (u : M) (m : M) (v : M), hY u m hadj]

private lemma finset_card_le_of_ball_measure_bounds {M : Type*} [PseudoMetricSpace M]
    [MeasurableSpace M] [OpensMeasurableSpace M] (μ : Measure M)
    {c : ℝ≥0∞} (hc0 : 0 < c) (hctop : c < ⊤) {C : ℝ≥0∞} (hCtop : C < ⊤)
    {S : Set M} (hsep : Metric.IsSeparatedBy 1 S)
    (hc : ∀ x : M, c ≤ μ (Metric.ball x (1 / 2))) (hC : ∀ x : M, μ (Metric.ball x 4) ≤ C)
    {Y : SimpleGraph S} (hY : ∀ a b : S, Y.Adj a b → dist (a : M) (b : M) ≤ 3) :
    Y.HasMaxDegreeLE (Nat.floor (C / c).toReal) := by
  intro a
  set Δ : ℕ := Nat.floor (C / c).toReal
  by_contra hlt; rw [not_le] at hlt
  obtain ⟨F, hFsub, hFcard⟩ :=
    Set.exists_subset_encard_eq (by simpa using Order.add_one_le_of_lt hlt)
  have hFfin : F.Finite := Set.finite_of_encard_eq_coe hFcard
  let Fs : Finset S := hFfin.toFinset
  have hFs_card : Fs.card = Δ + 1 := by
    have h1 : (Fs.card : ℕ∞) = F.encard := by
      rw [← Set.encard_coe_eq_coe_finsetCard]; congr 1; exact hFfin.coe_toFinset
    rw [hFcard] at h1; exact Nat.cast_injective h1
  have hdisj : (Fs : Set S).PairwiseDisjoint (fun b ↦ Metric.ball (b : M) (1 / 2)) :=
    fun b₁ _ b₂ _ hne ↦ hsep.disjoint_ball b₁.2 b₂.2 (fun h ↦ hne (Subtype.ext h)) (by norm_num)
  have hsub4 : (⋃ b ∈ Fs, Metric.ball (b : M) (1 / 2)) ⊆ Metric.ball (a : M) 4 := by
    intro z hz
    rcases mem_iUnion₂.mp hz with ⟨b, hbFs, hzb⟩
    rw [mem_ball] at hzb ⊢
    have hab : dist (b : M) (a : M) ≤ 3 := by
      rw [dist_comm]; exact hY a b (hFsub (hFfin.mem_toFinset.mp hbFs))
    linarith [dist_triangle z (b : M) (a : M)]
  have hsum : (Fs.card : ℝ≥0∞) * c ≤ C := calc
    (Fs.card : ℝ≥0∞) * c = ∑ _b ∈ Fs, c := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ b ∈ Fs, μ (Metric.ball (b : M) (1 / 2)) := Finset.sum_le_sum fun b _ ↦ hc (b : M)
    _ = μ (⋃ b ∈ Fs, Metric.ball (b : M) (1 / 2)) :=
        (measure_biUnion_finset hdisj fun _ _ ↦ isOpen_ball.measurableSet).symm
    _ ≤ μ (Metric.ball (a : M) 4) := measure_mono hsub4
    _ ≤ C := hC (a : M)
  have hratio : (Fs.card : ℝ≥0∞) ≤ C / c :=
    (ENNReal.le_div_iff_mul_le (Or.inl hc0.ne') (Or.inl hctop.ne)).mpr hsum
  have hreal : (Fs.card : ℝ) ≤ (C / c).toReal := by
    simpa using ENNReal.toReal_mono (ENNReal.div_ne_top hCtop.ne hc0.ne') hratio
  have hlt_floor : (C / c).toReal < (Δ + 1 : ℝ) := by
    simpa [Δ] using Nat.lt_floor_add_one (C / c).toReal
  have hcard_lt : (Fs.card : ℝ) < (Δ + 1 : ℝ) := hreal.trans_lt hlt_floor
  rw [hFs_card] at hcard_lt; push_cast at hcard_lt; linarith

/-- Every nonempty complete smooth finite-dimensional boundaryless Riemannian manifold `M` with a
Borel measure satisfying uniform positive lower bounds on `(1/2)`-balls and finite upper bounds on
`4`-balls admits a connected bounded-degree graph `Y` on a maximal `1`-separated net quasi-isometric
to `M`. -/
theorem exists_boundedDegree_graph_quasiIsometric_of_ballMeasureBounds
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (M : Type*) [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M] [CompleteSpace M] [Nonempty M]
    [MeasurableSpace M] [BorelSpace M] (μ : Measure M)
    (hc : ∃ c : ℝ≥0∞, 0 < c ∧ ∀ x : M, c ≤ μ (Metric.ball x (1 / 2)))
    (hC : ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ x : M, μ (Metric.ball x 4) ≤ C) :
    ∃ (S : Set M) (Y : SimpleGraph S) (_ : Fact Y.Connected) (Δ : ℕ),
      Y.HasMaxDegreeLE Δ ∧ Metric.IsQuasiIsometric Y.WithGraphDist M := by
  classical
  have _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  obtain ⟨S, -, hsep, hcov, hSne⟩ :=
    Metric.exists_maximal_isSeparatedBy (C := (Set.univ : Set M)) (s := (1 : ℝ)) zero_lt_one
  have hS_ne : S.Nonempty := hSne Set.univ_nonempty
  let _ : Nonempty S := ⟨⟨hS_ne.some, hS_ne.some_mem⟩⟩
  let Y : SimpleGraph S :=
    { Adj := fun u v ↦ u ≠ v ∧ dist (u : M) (v : M) ≤ 3
      symm := ⟨fun _ _ ⟨hne, hd⟩ ↦ ⟨hne.symm, by rwa [dist_comm]⟩⟩
      loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ }
  have hexp_univ : ∀ x : M, TauCeti.Manifold.expDomain I M x = univ :=
    fun x ↦ TauCeti.Manifold.expDomain_eq_univ_of_completeSpace (I := I) x
  have hgeo_chain : ∀ u v : S,
      Y.Reachable u v ∧ (Y.dist u v : ℝ) ≤ dist (u : M) (v : M) + 1 := by
    intro u v
    set d := dist (u : M) (v : M)
    obtain ⟨w, hwv, hwnorm⟩ :=
      TauCeti.Manifold.exists_riemannianExp_eq_and_norm_eq_dist (hexp_univ (u : M)) (v : M)
    have hmin : ‖w‖ ≤ dist (u : M) (TauCeti.Manifold.riemannianExp I M (u : M) w) := by
      rw [hwv, hwnorm]
    set N : ℕ := Nat.floor d + 1
    have hN_pos : 0 < N := Nat.succ_pos _
    have hN_real : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
    have hd_lt_N : d < (N : ℝ) := by push_cast [N]; exact Nat.lt_floor_add_one d
    let p : ℕ → M := fun k ↦
      TauCeti.Manifold.riemannianExp I M (u : M) (((k : ℝ) / (N : ℝ)) • w)
    have hp0 : p 0 = (u : M) := by simp [p]
    have hpN : p N = (v : M) := by simp [p, hN_real.ne', hwv]
    have hp_step : ∀ k < N, dist (p k) (p (k + 1)) < 1 := fun k hk ↦ by
      have hdist := TauCeti.Manifold.dist_riemannianExp_smul_riemannianExp_smul hmin
        (mem_Icc_nat_div_of_le hk.le) (mem_Icc_nat_div_of_le hk)
      change dist (p k) (p (k + 1)) =
        |(k : ℝ) / (N : ℝ) - ((k + 1 : ℕ) : ℝ) / (N : ℝ)| * ‖w‖ at hdist
      rw [hdist, hwnorm, abs_sub_comm, abs_of_nonneg (by
        push_cast; rw [← sub_div]; exact div_nonneg (by linarith) hN_real.le)]
      have hdiff : ((k + 1 : ℕ) : ℝ) / (N : ℝ) - (k : ℝ) / (N : ℝ) = ((N : ℝ))⁻¹ := by
        push_cast; field_simp [hN_real.ne']; ring
      rw [hdiff, inv_mul_lt_one₀ hN_real]; exact hd_lt_N
    have hsnap : ∀ x : M, ∃ s : S, dist x (s : M) < 1 := fun x ↦ by
      rcases mem_iUnion₂.mp (hcov (mem_univ x)) with ⟨s, hs, hxs⟩
      exact ⟨⟨s, hs⟩, by rwa [mem_ball] at hxs⟩
    let q : ℕ → S := fun k ↦
      if k = 0 then u else if k = N then v else (hsnap (p k)).choose
    have hq_dist : ∀ k ≤ N, dist (p k) (q k : M) < 1 := fun k hk ↦ by
      dsimp only [q]
      split_ifs with h0 hN
      · subst h0; rw [hp0, dist_self]; exact zero_lt_one
      · subst hN; rw [hpN, dist_self]; exact zero_lt_one
      · exact (hsnap (p k)).choose_spec
    have hq_step : ∀ k < N, ∃ wk : Y.Walk (q k) (q (k + 1)), wk.length ≤ 1 := by
      intro k hk
      have htri : dist (q k : M) (q (k + 1) : M) ≤
          dist (q k : M) (p k) + dist (p k) (p (k + 1)) + dist (p (k + 1)) (q (k + 1) : M) :=
        dist_triangle4 _ _ _ _
      have hd1 : dist (q k : M) (p k) < 1 := by rw [dist_comm]; exact hq_dist k hk.le
      have hd2 : dist (p k) (p (k + 1)) < 1 := hp_step k hk
      have hd3 : dist (p (k + 1)) (q (k + 1) : M) < 1 := hq_dist (k + 1) hk
      by_cases heq : q k = q (k + 1)
      · rw [heq]; exact ⟨.nil, by simp⟩
      · exact ⟨SimpleGraph.Adj.toWalk ⟨heq, by linarith⟩, by simp⟩
    have hwalk_le : ∀ k ≤ N, ∃ wk : Y.Walk u (q k), wk.length ≤ k := fun k hk ↦ by
      induction k with
      | zero => simp [q]
      | succ k ih =>
        obtain ⟨wk, hwk⟩ := ih (Nat.le_of_succ_le hk)
        obtain ⟨ws, hws⟩ := hq_step k hk
        exact ⟨wk.append ws, by simp only [SimpleGraph.Walk.length_append]; omega⟩
    obtain ⟨wN, hwN⟩ := hwalk_le N le_rfl
    have hqN : q N = v := by simp [q, hN_pos.ne']
    refine ⟨(hqN ▸ wN).reachable, ?_⟩
    have hdN : Y.dist u v ≤ N := by
      have h1 : Y.dist u (q N) ≤ N := (SimpleGraph.dist_le wN).trans hwN
      rwa [hqN] at h1
    have hdN' : (Y.dist u v : ℝ) ≤ (N : ℝ) := by exact_mod_cast hdN
    have hfl : (Nat.floor d : ℝ) ≤ d := Nat.floor_le dist_nonneg
    dsimp only [N] at hdN'; push_cast at hdN'; linarith
  have hconn : Y.Connected := ⟨fun u v ↦ (hgeo_chain u v).1⟩
  let _ : Fact Y.Connected := ⟨hconn⟩
  obtain ⟨c, hc0, hclow⟩ := hc
  obtain ⟨C, hCtop, hCupp⟩ := hC
  let c' : ℝ≥0∞ := min c 1
  have hdeg : Y.HasMaxDegreeLE (Nat.floor (C / c').toReal) :=
    finset_card_le_of_ball_measure_bounds μ (lt_min hc0 zero_lt_one)
      ((min_le_right c 1).trans_lt ENNReal.one_lt_top) hCtop hsep
      (fun x ↦ (min_le_left c 1).trans (hclow x)) hCupp fun (_ _ : S) (h : Y.Adj _ _) ↦ h.2
  refine ⟨S, Y, ⟨hconn⟩, Nat.floor (C / c').toReal, hdeg, 3, 1,
    fun x ↦ (x.toVert : M), ⟨⟨by norm_num, zero_le_one, fun u v ↦ ?_⟩, fun y ↦ ?_⟩⟩
  · have hlo := (hgeo_chain u.toVert v.toVert).2
    obtain ⟨w, hw⟩ := hconn.exists_walk_length_eq_dist u.toVert v.toVert
    have hhi := (dist_le_three_mul_walk_length (fun (_ _ : S) (h : Y.Adj _ _) ↦ h.2) w).trans_eq
      (by rw [hw])
    rw [SimpleGraph.dist_withGraphDist, SimpleGraph.realDist_def]
    exact ⟨by linarith [Nat.cast_nonneg (α := ℝ) (Y.dist u.toVert v.toVert)], by linarith⟩
  · rcases mem_iUnion₂.mp (hcov (mem_univ y)) with ⟨s, hs, hys⟩
    rw [mem_ball, dist_comm] at hys; exact ⟨.ofVert ⟨s, hs⟩, hys.le⟩

/-- **Geodesic Delone Net Graph (Riemannian volume form)**: every nonempty complete connected
smooth finite-dimensional boundaryless Riemannian manifold with uniform positive lower and finite
upper bounds on geodesic `r`-ball volumes admits a connected bounded-degree graph quasi-isometric
to it. -/
theorem exists_boundedDegree_graph_quasiIsometric_of_controlledGrowth
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (M : Type*) [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M] [CompleteSpace M] [ConnectedSpace M]
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    (hvol : ∀ r : ℝ, 0 < r →
      (∃ c : ℝ≥0∞, 0 < c ∧ ∀ x : M, c ≤ riemannianVolume I M (Metric.ball x r)) ∧
      (∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ x : M, riemannianVolume I M (Metric.ball x r) ≤ C)) :
    ∃ (S : Set M) (Y : SimpleGraph S) (_ : Fact Y.Connected) (Δ : ℕ),
      Y.HasMaxDegreeLE Δ ∧ Metric.IsQuasiIsometric Y.WithGraphDist M :=
  exists_boundedDegree_graph_quasiIsometric_of_ballMeasureBounds I M (riemannianVolume I M)
    (hvol (1 / 2) (by norm_num)).1 (hvol 4 (by norm_num)).2

end DeloneNetGraph

section HomothetyAndProducts

private def halfSpaceHomothety {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (B : V →L[ℝ] V →L[ℝ] PUnit) (q : DamekRicciHalfSpace V PUnit (fun x y ↦ B x y)) :
    UpperHalfSpace V :=
  UpperHalfSpace.mk (WithLp.toLp 2 (q.v, 2 * Real.exp (q.logHeight / 2)))
    (by rw [WithLp.toLp_snd]; exact mul_pos two_pos (Real.exp_pos _))

private def halfSpaceHomothetyInv {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (B : V →L[ℝ] V →L[ℝ] PUnit) (y : UpperHalfSpace V) :
    DamekRicciHalfSpace V PUnit (fun x y ↦ B x y) :=
  DamekRicciHalfSpace.mk B (y : WithLp 2 (V × ℝ)).fst ()
    (2 * Real.log (UpperHalfSpace.height y / 2))

private lemma mfderiv_halfSpaceHomothety {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (B : V →L[ℝ] V →L[ℝ] PUnit) (p : DamekRicciHalfSpace V PUnit (fun x y ↦ B x y))
    (ξ : TangentSpace 𝓘(ℝ, (V × PUnit) × ℝ) p) :
    tangentSpaceCastModel 𝓘(ℝ, WithLp 2 (V × ℝ)) (halfSpaceHomothety B p)
      (mfderiv 𝓘(ℝ, (V × PUnit) × ℝ) 𝓘(ℝ, WithLp 2 (V × ℝ)) (halfSpaceHomothety B) p ξ) =
      WithLp.toLp 2
        ((tangentSpaceCastModel 𝓘(ℝ, (V × PUnit) × ℝ) p ξ).1.1,
          Real.exp (p.logHeight / 2) *
            (tangentSpaceCastModel 𝓘(ℝ, (V × PUnit) × ℝ) p ξ).2) := by
  let p₀ : (V × PUnit) × ℝ := DamekRicciHalfSpace.toProd B p
  let vL' : ((V × PUnit) × ℝ) →L[ℝ] V :=
    (ContinuousLinearMap.fst ℝ V PUnit).comp (ContinuousLinearMap.fst ℝ (V × PUnit) ℝ)
  let uL' : ((V × PUnit) × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ (V × PUnit) ℝ
  let g : ((V × PUnit) × ℝ) → WithLp 2 (V × ℝ) :=
    fun q ↦ WithLp.toLp 2 (q.1.1, 2 * Real.exp (q.2 / 2))
  let L_exp : ((V × PUnit) × ℝ) →L[ℝ] ℝ := (Real.exp (p.logHeight / 2)) • uL'
  let L : ((V × PUnit) × ℝ) →L[ℝ] WithLp 2 (V × ℝ) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ V ℝ).symm.toContinuousLinearMap.comp (vL'.prod L_exp)
  have hg_fderiv : HasFDerivAt g L p₀ := by
    have harg : HasFDerivAt (fun q : (V × PUnit) × ℝ ↦ q.2 / 2) ((1 / 2 : ℝ) • uL') p₀ := by
      simpa [div_eq_mul_inv, mul_comm, uL'] using (uL'.hasFDerivAt (x := p₀)).const_mul (1 / 2 : ℝ)
    have hexp : HasFDerivAt (fun q : (V × PUnit) × ℝ ↦ 2 * Real.exp (q.2 / 2)) L_exp p₀ := by
      refine (((Real.hasDerivAt_exp (p₀.2 / 2)).comp_hasFDerivAt p₀ harg).const_mul
        2).congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
      change 2 * (Real.exp (p₀.2 / 2) * ((1 / 2 : ℝ) * uL' w)) = L_exp w
      simp only [smul_apply, smul_eq_mul, L_exp, p₀, DamekRicciHalfSpace.toProd_snd_eq_logHeight]
      ring
    exact (WithLp.prodContinuousLinearEquiv 2 ℝ V ℝ).symm.hasFDerivAt.comp p₀
      (vL'.hasFDerivAt.prodMk hexp)
  have hcoe_eq : ∀ q : DamekRicciHalfSpace V PUnit (fun x y ↦ B x y),
      UpperHalfSpace.coe (halfSpaceHomothety B q) = g (DamekRicciHalfSpace.toProd B q) :=
    fun q ↦ by dsimp only [halfSpaceHomothety, g]; rw [UpperHalfSpace.coe_mk]; rfl
  have hΦ_cont : ContinuousAt (halfSpaceHomothety B) p :=
    PaperLib.Hyperbolic.UpperHalfSpace.isEmbedding_coe.continuousAt_iff.mpr
      (hg_fderiv.continuousAt.congr (Filter.Eventually.of_forall fun q ↦ (hcoe_eq q).symm))
  have hev : writtenInExtChartAt 𝓘(ℝ, (V × PUnit) × ℝ) 𝓘(ℝ, WithLp 2 (V × ℝ)) p
      (halfSpaceHomothety B) =ᶠ[𝓝 p₀] g := by
    refine Filter.Eventually.of_forall fun q ↦ ?_
    change (extChartAt 𝓘(ℝ, WithLp 2 (V × ℝ)) (halfSpaceHomothety B p))
      (halfSpaceHomothety B ((extChartAt 𝓘(ℝ, (V × PUnit) × ℝ) p).symm q)) = g q
    have h1 : (extChartAt 𝓘(ℝ, (V × PUnit) × ℝ) p).symm q =
        (DamekRicciHalfSpace.toProd B).symm q := rfl
    have h2 : ∀ y : UpperHalfSpace V,
        extChartAt 𝓘(ℝ, WithLp 2 (V × ℝ)) (halfSpaceHomothety B p) y =
          (y : WithLp 2 (V × ℝ)) := fun y ↦ UpperHalfSpace.chartAt_apply _ y
    rw [h1, h2, hcoe_eq]; rfl
  have hmf : HasMFDerivAt 𝓘(ℝ, (V × PUnit) × ℝ) 𝓘(ℝ, WithLp 2 (V × ℝ))
      (halfSpaceHomothety B) p L :=
    ⟨hΦ_cont, (hg_fderiv.congr_of_eventuallyEq hev).hasFDerivWithinAt⟩
  exact (DFunLike.congr_fun hmf.mfderiv ξ).trans (WithLp.ext_iff 2 |>.2 (Prod.ext rfl rfl))

private lemma norm_mfderiv_halfSpaceHomothety {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (B : V →L[ℝ] V →L[ℝ] PUnit)
    (p : DamekRicciHalfSpace V PUnit (fun x y ↦ B x y))
    (ξ : TangentSpace 𝓘(ℝ, (V × PUnit) × ℝ) p) :
    ‖mfderiv 𝓘(ℝ, (V × PUnit) × ℝ) 𝓘(ℝ, WithLp 2 (V × ℝ)) (halfSpaceHomothety B) p ξ‖ =
      (1 / 2 : ℝ) * ‖ξ‖ := by
  have hsq : ‖mfderiv 𝓘(ℝ, (V × PUnit) × ℝ) 𝓘(ℝ, WithLp 2 (V × ℝ))
      (halfSpaceHomothety B) p ξ‖ ^ 2 = ((1 / 2 : ℝ) * ‖ξ‖) ^ 2 := by
    rw [UpperHalfSpace.norm_def, div_pow, mul_pow, ← real_inner_self_eq_norm_sq ξ,
      DamekRicciHalfSpace.inner_def, mfderiv_halfSpaceHomothety]
    set ξ₀ := tangentSpaceCastModel 𝓘(ℝ, (V × PUnit) × ℝ) p ξ
    have hL2 : ‖WithLp.toLp 2 (ξ₀.1.1, Real.exp (p.logHeight / 2) * ξ₀.2)‖ ^ 2 =
        ‖ξ₀.1.1‖ ^ 2 + (Real.exp (p.logHeight / 2) * ξ₀.2) ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]; simp [Real.norm_eq_abs, mul_pow, sq_abs]
    have hpunit : inner ℝ ξ₀.1.2 ξ₀.1.2 = 0 := by
      rw [Subsingleton.elim ξ₀.1.2 (0 : PUnit), inner_zero_left]
    have hht : UpperHalfSpace.height (halfSpaceHomothety B p) =
        2 * Real.exp (p.logHeight / 2) := by
      dsimp only [halfSpaceHomothety]; rw [UpperHalfSpace.height_mk, WithLp.toLp_snd]
    have hexp_sq : Real.exp (p.logHeight / 2) ^ 2 = Real.exp p.logHeight := by
      rw [sq, ← Real.exp_add]; ring_nf
    rw [hL2, hht, hpunit, mul_zero, add_zero, real_inner_self_eq_norm_sq, Real.exp_neg]
    have hne : Real.exp (p.logHeight / 2) ≠ 0 := (Real.exp_pos _).ne'
    field_simp [hne]; rw [hexp_sq]; ring
  nlinarith [norm_nonneg (mfderiv 𝓘(ℝ, (V × PUnit) × ℝ) 𝓘(ℝ, WithLp 2 (V × ℝ))
      (halfSpaceHomothety B) p ξ), norm_nonneg ξ]

private lemma riemannianEDist_le_mul_of_norm_mfderiv
    {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    {H₁ : Type*} [TopologicalSpace H₁] (I₁ : ModelWithCorners ℝ E₁ H₁)
    {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
    [RiemannianBundle (fun x : M₁ ↦ TangentSpace I₁ x)]
    {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {H₂ : Type*} [TopologicalSpace H₂] (I₂ : ModelWithCorners ℝ E₂ H₂)
    {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂]
    [RiemannianBundle (fun y : M₂ ↦ TangentSpace I₂ y)]
    {f : M₁ → M₂} {c : ℝ} (hc : 0 < c)
    (hf_cd : ContMDiff I₁ I₂ (∞ : ℕ∞ω) f)
    (hf_norm : ∀ x (v : TangentSpace I₁ x), ‖mfderiv I₁ I₂ f x v‖ = c * ‖v‖) (p q : M₁) :
    Manifold.riemannianEDist I₂ (f p) (f q) ≤
      ENNReal.ofReal c * Manifold.riemannianEDist I₁ p q := by
  have hdiv : Manifold.riemannianEDist I₂ (f p) (f q) / ENNReal.ofReal c ≤
      Manifold.riemannianEDist I₁ p q := by
    refine Manifold.le_riemannianEDist_of_forall_le_pathELength fun γ h0 h1 hγ ↦ ?_
    have hγ' : ContMDiffOn 𝓘(ℝ) I₂ 1 (f ∘ γ) (Icc 0 1) :=
      (hf_cd.of_le (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).comp_contMDiffOn hγ
    have hle := Manifold.riemannianEDist_le_pathELength hγ'
      (show (f ∘ γ) 0 = f p by simp [h0]) (show (f ∘ γ) 1 = f q by simp [h1]) zero_le_one
    have hlen : Manifold.pathELength I₂ (f ∘ γ) 0 1 =
        ENNReal.ofReal c * Manifold.pathELength I₁ γ 0 1 := by
      rw [Manifold.pathELength_eq_lintegral_mfderiv_Ioo,
        Manifold.pathELength_eq_lintegral_mfderiv_Ioo,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      have hγt : MDifferentiableAt 𝓘(ℝ) I₁ γ t :=
        ((hγ t (Ioo_subset_Icc_self ht)).contMDiffAt
          (Icc_mem_nhds ht.1 ht.2)).mdifferentiableAt one_ne_zero
      have hder := mfderiv_comp_apply t ((hf_cd (γ t)).mdifferentiableAt (by simp)) hγt (1 : ℝ)
      change ‖mfderiv 𝓘(ℝ) I₂ (f ∘ γ) t (1 : ℝ)‖ₑ =
        ENNReal.ofReal c * ‖mfderiv 𝓘(ℝ) I₁ γ t (1 : ℝ)‖ₑ
      rw [hder, ← ofReal_norm, ← ofReal_norm, hf_norm (γ t), ENNReal.ofReal_mul hc.le]
    rw [hlen] at hle
    exact ENNReal.div_le_of_le_mul' hle
  calc Manifold.riemannianEDist I₂ (f p) (f q)
      = ENNReal.ofReal c *
          (Manifold.riemannianEDist I₂ (f p) (f q) / ENNReal.ofReal c) :=
        (ENNReal.mul_div_cancel (ENNReal.ofReal_pos.mpr hc).ne' ENNReal.ofReal_ne_top).symm
    _ ≤ ENNReal.ofReal c * Manifold.riemannianEDist I₁ p q := by gcongr

/-- **Homothety bridge (under standard Lean axioms)**: for every `q ≥ 2`,
`(RankOneHyperbolicType.real q hq).Space` is quasi-isometric (`(2, 0)`-bi-Lipschitz) to
`UpperHalfSpace (EuclideanSpace ℝ (Fin (q - 1)))` via `(v, (), s) ↦ (v, 2 * Real.exp (s / 2))`. -/
theorem isQuasiIsometric_realRankOneSpace_upperHalfSpace (q : ℕ) (hq : 2 ≤ q) :
    let T := RankOneHyperbolicType.real q hq
    let _ : MetricSpace T.Space :=
      MetricSpace.ofRiemannianMetric 𝓘(ℝ, (T.HorizSpace × T.CenterSpace) × ℝ) T.Space
    let _ : MetricSpace (UpperHalfSpace (EuclideanSpace ℝ (Fin (q - 1)))) :=
      MetricSpace.ofRiemannianMetric
        𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin (q - 1)) × ℝ))
        (UpperHalfSpace (EuclideanSpace ℝ (Fin (q - 1))))
    Metric.IsQuasiIsometric T.Space (UpperHalfSpace (EuclideanSpace ℝ (Fin (q - 1)))) := by
  intro T _ _
  let V := EuclideanSpace ℝ (Fin (q - 1))
  let I_dr := 𝓘(ℝ, (V × PUnit) × ℝ)
  let I_uhs := 𝓘(ℝ, WithLp 2 (V × ℝ))
  let Φ : T.Space → UpperHalfSpace V := halfSpaceHomothety T.bracket
  let Ψ : UpperHalfSpace V → T.Space := halfSpaceHomothetyInv T.bracket
  have hΦΨ : ∀ y : UpperHalfSpace V, Φ (Ψ y) = y := fun y ↦ by
    apply UpperHalfSpace.ext_fst_height <;>
      dsimp only [Φ, Ψ, halfSpaceHomothety, halfSpaceHomothetyInv]
    · rw [UpperHalfSpace.coe_mk, WithLp.toLp_fst, DamekRicciHalfSpace.v_mk]
    · rw [UpperHalfSpace.height_mk, WithLp.toLp_snd, DamekRicciHalfSpace.logHeight_mk,
        show (2 * Real.log (UpperHalfSpace.height y / 2)) / 2 =
          Real.log (UpperHalfSpace.height y / 2) by ring,
        Real.exp_log (half_pos (UpperHalfSpace.height_pos y))]; ring
  have hΨΦ : ∀ p : T.Space, Ψ (Φ p) = p := fun p ↦ by
    apply DamekRicciHalfSpace.ext
    · dsimp only [Φ, Ψ, halfSpaceHomothety, halfSpaceHomothetyInv]
      rw [DamekRicciHalfSpace.v_mk, UpperHalfSpace.coe_mk, WithLp.toLp_fst]
    · exact Subsingleton.elim _ _
    · dsimp only [Φ, Ψ, halfSpaceHomothety, halfSpaceHomothetyInv]
      rw [DamekRicciHalfSpace.logHeight_mk, UpperHalfSpace.height_mk, WithLp.toLp_snd,
        show 2 * Real.exp (p.logHeight / 2) / 2 = Real.exp (p.logHeight / 2) by ring,
        Real.log_exp]; ring
  have hΦ_cd : ContMDiff I_dr I_uhs (∞ : ℕ∞ω) Φ := by
    let gΦ : (V × PUnit) × ℝ → UpperHalfSpace V := Φ ∘ (DamekRicciHalfSpace.toProd T.bracket).symm
    change ContMDiff 𝓘(ℝ, (V × PUnit) × ℝ) 𝓘(ℝ, WithLp 2 (V × ℝ)) (∞ : ℕ∞ω) gΦ
    rw [← UpperHalfSpace.contMDiff_coe_comp_iff, contMDiff_iff_contDiff]
    have hcoe : UpperHalfSpace.coe ∘ gΦ = fun p : (V × PUnit) × ℝ ↦
        WithLp.toLp 2 (p.1.1, 2 * Real.exp (p.2 / 2)) := by
      ext p : 1; dsimp only [Function.comp_apply, gΦ, Φ, halfSpaceHomothety]
      rw [UpperHalfSpace.coe_mk]; rfl
    rw [hcoe]
    exact (WithLp.prodContinuousLinearEquiv 2 ℝ V ℝ).symm.contDiff.comp
      (((ContinuousLinearMap.fst ℝ V PUnit).comp
        (ContinuousLinearMap.fst ℝ (V × PUnit) ℝ)).contDiff.prodMk
        (contDiff_const.mul ((contDiff_id.div_const 2).exp.comp
          (ContinuousLinearMap.snd ℝ (V × PUnit) ℝ).contDiff)))
  have hΨ_cd : ContMDiff I_uhs I_dr (∞ : ℕ∞ω) Ψ := by
    let g_inv : WithLp 2 (V × ℝ) → (V × PUnit) × ℝ := fun z ↦
      ((z.fst, ()), 2 * Real.log (z.snd / 2))
    rw [show Ψ = g_inv ∘ UpperHalfSpace.coe from funext fun y ↦ by
      dsimp only [Ψ, halfSpaceHomothetyInv, g_inv, Function.comp_apply]
      rw [UpperHalfSpace.snd_coe]; rfl]
    intro y
    have hne0 : (y : WithLp 2 (V × ℝ)).snd / 2 ≠ 0 := by
      rw [UpperHalfSpace.snd_coe]; exact (half_pos (UpperHalfSpace.height_pos y)).ne'
    have hg_inv : ContDiffAt ℝ (∞ : ℕ∞ω) g_inv (y : WithLp 2 (V × ℝ)) :=
      (((WithLp.fstL 2 ℝ V ℝ).contDiff.contDiffAt.prodMk contDiffAt_const).prodMk
        (contDiffAt_const.mul (((WithLp.sndL 2 ℝ V ℝ).contDiff.contDiffAt.div_const 2).log hne0)))
    exact hg_inv.contMDiffAt.comp y
      ((UpperHalfSpace.contMDiff_coe (E := V)).of_le le_top).contMDiffAt
  have hΨ_norm : ∀ (y : UpperHalfSpace V) (w : TangentSpace I_uhs y),
      ‖mfderiv I_uhs I_dr Ψ y w‖ = 2 * ‖w‖ := fun y w ↦ by
    have hcomp := mfderiv_comp y ((hΦ_cd (Ψ y)).mdifferentiableAt (by simp))
      ((hΨ_cd y).mdifferentiableAt (by simp))
    rw [show Φ ∘ Ψ = id from funext hΦΨ, mfderiv_id] at hcomp
    have happ : mfderiv I_dr I_uhs Φ (Ψ y) (mfderiv I_uhs I_dr Ψ y w) = w :=
      DFunLike.congr_fun hcomp.symm w
    have hnorm_w : ‖mfderiv I_dr I_uhs Φ (Ψ y) (mfderiv I_uhs I_dr Ψ y w)‖ = ‖w‖ := by
      rw [UpperHalfSpace.norm_def, UpperHalfSpace.norm_def]
      have hcast : tangentSpaceCastModel I_uhs (Φ (Ψ y))
          (mfderiv I_dr I_uhs Φ (Ψ y) (mfderiv I_uhs I_dr Ψ y w)) =
          tangentSpaceCastModel I_uhs y w := happ
      rw [hcast, hΦΨ y]
    have hn := norm_mfderiv_halfSpaceHomothety T.bracket (Ψ y) (mfderiv I_uhs I_dr Ψ y w)
    change ‖mfderiv I_dr I_uhs Φ (Ψ y) (mfderiv I_uhs I_dr Ψ y w)‖ =
      (1 / 2 : ℝ) * ‖mfderiv I_uhs I_dr Ψ y w‖ at hn
    rw [hnorm_w] at hn; linarith
  have hed_le : ∀ p q : T.Space, Manifold.riemannianEDist I_uhs (Φ p) (Φ q) ≤
      ENNReal.ofReal (1 / 2 : ℝ) * Manifold.riemannianEDist I_dr p q :=
    riemannianEDist_le_mul_of_norm_mfderiv I_dr I_uhs (by norm_num) hΦ_cd
      (norm_mfderiv_halfSpaceHomothety T.bracket)
  have hed_ge : ∀ p q : T.Space, Manifold.riemannianEDist I_dr p q ≤
      ENNReal.ofReal (2 : ℝ) * Manifold.riemannianEDist I_uhs (Φ p) (Φ q) := fun p q ↦ by
    simpa [hΨΦ] using riemannianEDist_le_mul_of_norm_mfderiv I_uhs I_dr (by norm_num) hΨ_cd
      hΨ_norm (Φ p) (Φ q)
  refine ⟨2, 0, Φ, ⟨⟨by norm_num, le_rfl, fun p q ↦ ?_⟩, fun y ↦ ⟨Ψ y, by simp [hΦΨ]⟩⟩⟩
  have hd_hi : dist (Φ p) (Φ q) ≤ (1 / 2 : ℝ) * dist p q := by
    change (Manifold.riemannianEDist I_uhs (Φ p) (Φ q)).toReal ≤
      (1 / 2 : ℝ) * (Manifold.riemannianEDist I_dr p q).toReal
    simpa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2)] using
      ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (Manifold.riemannianEDist_ne_top I_dr p q)) (hed_le p q)
  have hd_lo : dist p q ≤ 2 * dist (Φ p) (Φ q) := by
    change (Manifold.riemannianEDist I_dr p q).toReal ≤
      2 * (Manifold.riemannianEDist I_uhs (Φ p) (Φ q)).toReal
    simpa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2)] using
      ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (Manifold.riemannianEDist_ne_top I_uhs (Φ p) (Φ q))) (hed_ge p q)
  norm_num; constructor <;> linarith [dist_nonneg (x := p) (y := q)]

/-- **Compact product projection (under standard Lean axioms)**: for any compact nonempty metric
space `K` and any metric space `M`, if `K × M` is equipped with any metric satisfying
`dist p.2 q.2 ≤ dist p q ≤ dist p.1 q.1 + dist p.2 q.2`, then `Prod.snd : K × M → M` is a
quasi-isometry. -/
theorem isQuasiIsometric_prod_snd_of_compact
    (K : Type*) [PseudoMetricSpace K] [CompactSpace K] [Nonempty K]
    (M : Type*) [PseudoMetricSpace M] (mProd : PseudoMetricSpace (K × M))
    (hge : ∀ p q : K × M, dist p.2 q.2 ≤ @dist (K × M) mProd.toDist p q)
    (hle : ∀ p q : K × M, @dist (K × M) mProd.toDist p q ≤ dist p.1 q.1 + dist p.2 q.2) :
    @Metric.IsQuasiIsometric (K × M) M mProd inferInstance := by
  obtain ⟨C, hC⟩ := Metric.isBounded_iff.mp (isCompact_univ (X := K)).isBounded
  let C' : ℝ := max C 0
  have hC'_nn : 0 ≤ C' := le_max_right _ _
  refine ⟨1, C', Prod.snd, ⟨⟨le_rfl, hC'_nn, fun p q ↦ ?_⟩, fun y ↦ ?_⟩⟩
  · have hK : dist p.1 q.1 ≤ C' := (hC (mem_univ p.1) (mem_univ q.1)).trans (le_max_left C 0)
    rw [inv_one, one_mul]; exact ⟨by linarith [hle p q], by linarith [hge p q]⟩
  · exact ⟨(Classical.arbitrary K, y), by simp [hC'_nn]⟩

/-- **Riemannian compact product projection (under standard Lean axioms)**: for any compact nonempty
Riemannian manifold `K` and any preconnected Riemannian manifold `M`, `Prod.snd : K × M → M` is a
quasi-isometry for `MetricSpace.ofRiemannianMetric (I.prod J) (K × M)`. -/
theorem isQuasiIsometric_compact_prod_snd
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    (K : Type*) [MetricSpace K] [ChartedSpace H K] [IsManifold I 1 K]
    [RiemannianBundle (fun x : K ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : K ↦ TangentSpace I x)]
    [IsRiemannianManifold I K] [CompactSpace K] [PreconnectedSpace K] [Nonempty K]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
    (M : Type*) [MetricSpace M] [ChartedSpace G M] [IsManifold J 1 M]
    [RiemannianBundle (fun y : M ↦ TangentSpace J y)]
    [IsContinuousRiemannianBundle F (fun y : M ↦ TangentSpace J y)]
    [IsRiemannianManifold J M] [PreconnectedSpace M] :
    @Metric.IsQuasiIsometric (K × M) M
      (MetricSpace.ofRiemannianMetric (I.prod J) (K × M)).toPseudoMetricSpace inferInstance := by
  let mProd : MetricSpace (K × M) := MetricSpace.ofRiemannianMetric (I.prod J) (K × M)
  have hmProd := isRiemannianManifold_prod_ofRiemannianMetric (I := I) (J := J) (M := K) (N := M)
  dsimp only at hmProd
  refine isQuasiIsometric_prod_snd_of_compact K M mProd.toPseudoMetricSpace
    (fun p q ↦ ?_) (fun p q ↦ ?_)
  · rw [IsRiemannianManifold.dist_eq_toReal_riemannianEDist (I := J),
      @dist_edist (K × M) mProd.toPseudoMetricSpace p q, hmProd.out p q]
    exact ENNReal.toReal_mono (Manifold.riemannianEDist_ne_top _ p q)
      (riemannianEDist_prod_ge_snd p q)
  · rw [@dist_edist (K × M) mProd.toPseudoMetricSpace p q, hmProd.out p q,
      IsRiemannianManifold.dist_eq_toReal_riemannianEDist (I := I),
      IsRiemannianManifold.dist_eq_toReal_riemannianEDist (I := J),
      ← ENNReal.toReal_add (Manifold.riemannianEDist_ne_top I p.1 q.1)
        (Manifold.riemannianEDist_ne_top J p.2 q.2)]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.2
        ⟨Manifold.riemannianEDist_ne_top I p.1 q.1,
          Manifold.riemannianEDist_ne_top J p.2 q.2⟩)
      (riemannianEDist_prod_le_add p q)

private lemma exists_boundedDegree_graph_quasiIsometric_of_ballMeasureBounds'.{u}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (M : Type u) (mM : MetricSpace M) [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (hmM : @IsRiemannianManifold _ _ _ _ _ I M _ mM.toPseudoEMetricSpace _ _)
    (hcomp : @CompleteSpace M mM.toPseudoMetricSpace.toUniformSpace)
    [Nonempty M] [MeasurableSpace M] [BorelSpace M] (μ : Measure M)
    (hc : ∃ c : ℝ≥0∞, 0 < c ∧ ∀ x : M, c ≤ μ (@Metric.ball M mM.toPseudoMetricSpace x (1 / 2)))
    (hC : ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ x : M, μ (@Metric.ball M mM.toPseudoMetricSpace x 4) ≤ C) :
    ∃ (S : Type u) (Y : SimpleGraph S) (_ : Fact Y.Connected) (Δ : ℕ),
      Y.HasMaxDegreeLE Δ ∧
        @Metric.IsQuasiIsometric Y.WithGraphDist M inferInstance mM.toPseudoMetricSpace := by
  let _ : MetricSpace M := mM; have _ : IsRiemannianManifold I M := hmM
  have _ : CompleteSpace M := hcomp
  obtain ⟨S, Y, hconn, Δ, hdeg, hqi⟩ :=
    exists_boundedDegree_graph_quasiIsometric_of_ballMeasureBounds I M μ hc hC
  exact ⟨S, Y, hconn, Δ, hdeg, hqi⟩

private lemma isQuasiIsometric_compact_prod_snd'
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    (K : Type*) [MetricSpace K] [ChartedSpace H K] [IsManifold I 1 K]
    [RiemannianBundle (fun x : K ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : K ↦ TangentSpace I x)]
    [IsRiemannianManifold I K] [CompactSpace K] [PreconnectedSpace K] [Nonempty K]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
    (M : Type*) (mM : MetricSpace M) [ChartedSpace G M] [IsManifold J 1 M]
    [RiemannianBundle (fun y : M ↦ TangentSpace J y)]
    [IsContinuousRiemannianBundle F (fun y : M ↦ TangentSpace J y)]
    (hmM : @IsRiemannianManifold _ _ _ _ _ J M _ mM.toPseudoEMetricSpace _ _)
    [PreconnectedSpace M] :
    @Metric.IsQuasiIsometric (K × M) M
      (@MetricSpace.ofRiemannianMetric _ _ _ _ _ (I.prod J) (K × M) _ _ _ _
        (TauCeti.Manifold.instIsContinuousRiemannianBundleProd) _ _).toPseudoMetricSpace
      mM.toPseudoMetricSpace := by
  let _ : MetricSpace M := mM; have _ : IsRiemannianManifold J M := hmM
  exact isQuasiIsometric_compact_prod_snd K M

/-- **Rank-One Product Delone Graph (under standard Lean axioms)**: for every compact connected
smooth Riemannian manifold `K`, `r : ℕ`, and `T : RankOneHyperbolicType`, `K × ℝ^r × T.Space`
admits a connected bounded-degree graph quasi-isometric to it. -/
theorem exists_boundedDegree_graph_quasiIsometric_rankOneProd
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    (K : Type*) [MetricSpace K] [ChartedSpace H K] [IsManifold I 1 K]
    [RiemannianBundle (fun x : K ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : K ↦ TangentSpace I x)]
    [IsRiemannianManifold I K] [CompactSpace K] [ConnectedSpace K]
    (r : ℕ) (T : RankOneHyperbolicType) :
    let I_rk := 𝓘(ℝ, EuclideanSpace ℝ (Fin r)).prod 𝓘(ℝ, (T.HorizSpace × T.CenterSpace) × ℝ)
    let _ : MetricSpace (K × (EuclideanSpace ℝ (Fin r) × T.Space)) :=
      MetricSpace.ofRiemannianMetric (I.prod I_rk) (K × (EuclideanSpace ℝ (Fin r) × T.Space))
    ∃ (S : Type) (Y : SimpleGraph S) (_ : Fact Y.Connected) (Δ : ℕ),
      Y.HasMaxDegreeLE Δ ∧
        Metric.IsQuasiIsometric Y.WithGraphDist (K × (EuclideanSpace ℝ (Fin r) × T.Space)) := by
  intro I_rk mKM
  let M₀ := EuclideanSpace ℝ (Fin r) × T.Space
  let I_T := 𝓘(ℝ, (T.HorizSpace × T.CenterSpace) × ℝ)
  let mT : MetricSpace T.Space := MetricSpace.ofRiemannianMetric I_T T.Space
  let mM₀ : MetricSpace M₀ := MetricSpace.ofRiemannianMetric I_rk M₀
  have hmM₀ : @IsRiemannianManifold _ _ _ _ _ I_rk M₀ _ mM₀.toPseudoEMetricSpace _ _ :=
    isRiemannianManifold_prod_ofRiemannianMetric
      (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin r))) (J := I_T) (M := EuclideanSpace ℝ (Fin r))
      (N := T.Space)
  have hcomp₀ : @CompleteSpace M₀ mM₀.toPseudoMetricSpace.toUniformSpace := by
    let _ : MetricSpace T.Space := mT
    have _ : CompleteSpace T.Space := DamekRicciHalfSpace.completeSpace_ofRiemannianMetric T.bracket
    exact completeSpace_prod_ofRiemannianMetric
      (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin r))) (J := I_T) (M := EuclideanSpace ℝ (Fin r))
      (N := T.Space)
  let _ : MeasurableSpace T.Space := borel T.Space
  have _ : BorelSpace T.Space := ⟨rfl⟩
  let _ : MeasurableSpace M₀ :=
    inferInstanceAs (MeasurableSpace (EuclideanSpace ℝ (Fin r) × T.Space))
  have _ : BorelSpace M₀ := inferInstance
  let μ : Measure M₀ :=
    (volume : Measure (EuclideanSpace ℝ (Fin r))).prod (riemannianVolume I_T T.Space)
  have _ : IsLocallyFiniteMeasure (riemannianVolume I_T T.Space) :=
    isLocallyFiniteMeasure_riemannianVolume
  have _ : SFinite (riemannianVolume I_T T.Space) := inferInstance
  have hcomp_dist : ∀ p q : M₀,
      1 * max (dist p.1 q.1) (@dist T.Space mT.toDist p.2 q.2) ≤ @dist M₀ mM₀.toDist p q ∧
      @dist M₀ mM₀.toDist p q ≤ 1 * (dist p.1 q.1 + @dist T.Space mT.toDist p.2 q.2) := by
    intro p q; rw [one_mul, one_mul]
    have h1 : dist p.1 q.1 ≤ @dist M₀ mM₀.toDist p q := by
      rw [IsRiemannianManifold.dist_eq_toReal_riemannianEDist (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin r))),
        @dist_edist M₀ mM₀.toPseudoMetricSpace p q, hmM₀.out p q]
      exact ENNReal.toReal_mono (Manifold.riemannianEDist_ne_top _ p q)
        (riemannianEDist_prod_ge_fst p q)
    have h2 : @dist T.Space mT.toDist p.2 q.2 ≤ @dist M₀ mM₀.toDist p q := by
      let _ : MetricSpace T.Space := mT
      rw [IsRiemannianManifold.dist_eq_toReal_riemannianEDist (I := I_T),
        @dist_edist M₀ mM₀.toPseudoMetricSpace p q, hmM₀.out p q]
      exact ENNReal.toReal_mono (Manifold.riemannianEDist_ne_top _ p q)
        (riemannianEDist_prod_ge_snd p q)
    have h3 : @dist M₀ mM₀.toDist p q ≤ dist p.1 q.1 + @dist T.Space mT.toDist p.2 q.2 := by
      let _ : MetricSpace T.Space := mT
      rw [@dist_edist M₀ mM₀.toPseudoMetricSpace p q, hmM₀.out p q,
        IsRiemannianManifold.dist_eq_toReal_riemannianEDist (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin r))),
        IsRiemannianManifold.dist_eq_toReal_riemannianEDist (I := I_T),
        ← ENNReal.toReal_add (Manifold.riemannianEDist_ne_top _ p.1 q.1)
          (Manifold.riemannianEDist_ne_top _ p.2 q.2)]
      exact ENNReal.toReal_mono (ENNReal.add_ne_top.2
          ⟨Manifold.riemannianEDist_ne_top _ p.1 q.1,
            Manifold.riemannianEDist_ne_top _ p.2 q.2⟩)
        (riemannianEDist_prod_le_add p q)
    exact ⟨max_le h1 h2, h3⟩
  have hbounds : ∀ (ρ : ℝ), 0 < ρ →
      (∃ c : ℝ≥0∞, 0 < c ∧ ∀ x : M₀, c ≤ μ (@Metric.ball M₀ mM₀.toPseudoMetricSpace x ρ)) ∧
      (∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ x : M₀, μ (@Metric.ball M₀ mM₀.toPseudoMetricSpace x ρ) ≤ C) :=
    fun ρ hρ ↦ by
      let _ : MetricSpace T.Space := mT
      exact uniform_ball_measure_bounds_of_le_add_of_max_le
        mM₀.toPseudoMetricSpace zero_lt_one zero_lt_one hcomp_dist
        (fun r' hr' ↦ uniform_ball_volume_bounds_euclideanSpace r hr')
        (fun r' hr' ↦ T.uniform_ball_riemannianVolume_bounds_space hr') hρ
  have _ : Nonempty M₀ := ⟨(0, 1)⟩
  obtain ⟨S, Y, hconn, Δ, hdeg, hqi⟩ :=
    exists_boundedDegree_graph_quasiIsometric_of_ballMeasureBounds' I_rk M₀ mM₀ hmM₀ hcomp₀ μ
      (hbounds (1 / 2) (by norm_num)).1 (hbounds 4 (by norm_num)).2
  have hqi_proj : @Metric.IsQuasiIsometric (K × M₀) M₀ mKM.toPseudoMetricSpace
      mM₀.toPseudoMetricSpace := isQuasiIsometric_compact_prod_snd' K M₀ mM₀ hmM₀
  exact ⟨S, Y, hconn, Δ, hdeg,
    @Metric.IsQuasiIsometric.trans Y.WithGraphDist M₀ (K × M₀)
      inferInstance mM₀.toPseudoMetricSpace mKM.toPseudoMetricSpace hqi
      (@Metric.IsQuasiIsometric.symm (K × M₀) M₀
        mKM.toPseudoMetricSpace mM₀.toPseudoMetricSpace hqi_proj)⟩

end HomothetyAndProducts

section HigherRankDimension

private lemma false_of_hasNegRicci_finrank_le_one
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {N : Type*} [MetricSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
    [RiemannianBundle (fun y : N ↦ TangentSpace I y)]
    [IsContMDiffRiemannianBundle I ∞ E (fun y : N ↦ TangentSpace I y)]
    (hdim : Module.finrank ℝ E ≤ 1) (hpos : 0 < Module.finrank ℝ E) [Nonempty N]
    (hRic : HasNegRicciCurvature I N) : False := by
  have _ : IsContMDiffRiemannianBundle I 1 E (fun y : N ↦ TangentSpace I y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (n' := 1) (by simp)
  obtain ⟨p₀⟩ := (inferInstance : Nonempty N)
  have hnt : Nontrivial (TangentSpace I p₀) := by
    rw [← Module.finrank_pos_iff (R := ℝ), (tangentSpaceCastModel I p₀).toLinearEquiv.finrank_eq]
    exact hpos
  obtain ⟨v, hv⟩ := exists_ne (0 : TangentSpace I p₀)
  have hric_neg := hRic p₀ v hv
  rw [CovariantDerivative.ricciTensor_eq_zero_of_finrank_le_one
    (CovariantDerivative.leviCivitaConnection I N) p₀ hdim] at hric_neg
  simp only [LinearMap.zero_apply, lt_self_iff_false] at hric_neg

private lemma scalarCurvature_neg_of_hasNegRicci_finrank_two
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {N : Type*} [MetricSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
    [RiemannianBundle (fun y : N ↦ TangentSpace I y)]
    [IsContMDiffRiemannianBundle I ∞ E (fun y : N ↦ TangentSpace I y)]
    (hdim : Module.finrank ℝ E = 2) (hRic : HasNegRicciCurvature I N) (p₀ : N) :
    (CovariantDerivative.leviCivitaConnection I N).scalarCurvature p₀ < 0 := by
  have _ : IsContMDiffRiemannianBundle I 1 E (fun y : N ↦ TangentSpace I y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (n' := 1) (by simp)
  let b := stdOrthonormalBasis ℝ (TangentSpace I p₀)
  rw [CovariantDerivative.scalarCurvature_apply, TauCeti.bilinFormTrace_eq_sum _ b]
  have hpos : 0 < Module.finrank ℝ (TangentSpace I p₀) := by
    rw [(tangentSpaceCastModel I p₀).toLinearEquiv.finrank_eq, hdim]; exact two_pos
  have hne : (Finset.univ : Finset (Fin (Module.finrank ℝ (TangentSpace I p₀)))).Nonempty :=
    ⟨⟨0, hpos⟩, Finset.mem_univ _⟩
  exact (Finset.sum_lt_sum_of_nonempty hne fun j _ ↦
    hRic p₀ (b j) (b.orthonormal.ne_zero j)).trans_eq Finset.sum_const_zero

private lemma cosh_three_mul_sqrt_two_lt_cosh_three_sq :
    Real.cosh (3 * Real.sqrt 2) < Real.cosh 3 ^ 2 := by
  have hlt5 : 3 * Real.sqrt 2 < 5 := by
    rw [← sq_lt_sq₀ (by positivity) (by positivity), mul_pow, Real.sq_sqrt zero_le_two]; norm_num
  have hexp5 : Real.exp (3 * Real.sqrt 2) ≤ Real.exp 5 := Real.exp_le_exp.mpr hlt5.le
  have hexp_neg : Real.exp (-(3 * Real.sqrt 2)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith [Real.sqrt_nonneg 2])
  have he1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  have he6_gt : 2 * Real.exp 5 < Real.exp 6 := by
    rw [show (6 : ℝ) = 5 + 1 by norm_num, Real.exp_add]; nlinarith [Real.exp_pos 5]
  have h2mul : Real.cosh 3 ^ 2 = (Real.cosh 6 + 1) / 2 := by
    have h6 := Real.cosh_two_mul 3
    rw [show (2 : ℝ) * 3 = 6 by norm_num] at h6; linarith [Real.cosh_sq_sub_sinh_sq 3]
  rw [h2mul, Real.cosh_eq (3 * Real.sqrt 2), Real.cosh_eq 6]
  linarith [Real.exp_pos (-6)]

private lemma not_exists_isometry_euclideanTwo_of_nonCompactType_finrank_two
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {N : Type*} [MetricSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
    [RiemannianBundle (fun y : N ↦ TangentSpace I y)]
    [IsContMDiffRiemannianBundle I ∞ E (fun y : N ↦ TangentSpace I y)]
    [IsRiemannianManifold I N] [CompleteSpace N] [ConnectedSpace N]
    (hdim2 : Module.finrank ℝ E = 2) (hN_nc : IsNonCompactTypeSymmetricSpace I N)
    {f : EuclideanSpace ℝ (Fin 2) → N} (hf_iso : Isometry f) : False := by
  have _ : IsContMDiffRiemannianBundle I 1 E (fun y : N ↦ TangentSpace I y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (n' := 1) (by simp)
  have _ : SimplyConnectedSpace N := hN_nc.2.1
  let p₀ : N := f 0
  have hconst := hN_nc.1.hasParallelCurvature.hasConstantSectionalCurvature_of_finrank_eq_two
    (CovariantDerivative.isMetricCompatible_leviCivitaConnection I) hdim2 p₀
  let c₀ : ℝ := (CovariantDerivative.leviCivitaConnection I N).scalarCurvature p₀ / 2
  have hc₀_neg : c₀ < 0 := by
    have hsc := scalarCurvature_neg_of_hasNegRicci_finrank_two hdim2 hN_nc.2.2.2 p₀
    dsimp only [c₀]; linarith
  let κ : ℝ := Real.sqrt (-c₀)
  have hκ : 0 < κ := Real.sqrt_pos.mpr (neg_pos.mpr hc₀_neg)
  have hc₀_eq : c₀ = -(κ ^ 2) := by
    dsimp only [κ]; rw [Real.sq_sqrt (neg_pos.mpr hc₀_neg).le, neg_neg]
  have hconst_neg : (CovariantDerivative.leviCivitaConnection I N).HasConstantSectionalCurvature
      (CovariantDerivative.isMetricCompatible_leviCivitaConnection I) (-(κ ^ 2)) :=
    hc₀_eq ▸ hconst
  let hK := Riemannian.hasSectionalCurvatureLe_neg_sq_imp_nonpos
    (Riemannian.hasSectionalCurvatureLe_of_hasConstantSectionalCurvature hconst_neg)
  let R : ℝ := 3 / κ
  have hR : 0 < R := by positivity
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have he₀ : ‖e₀‖ = 1 := EuclideanSpace.orthonormal_single.1 0
  have he₁ : ‖e₁‖ = 1 := EuclideanSpace.orthonormal_single.1 1
  have he₀₁ : ⟪e₀, e₁⟫_ℝ = 0 := EuclideanSpace.orthonormal_single.2 (by decide : (0 : Fin 2) ≠ 1)
  let p_m : N := f 0; let p₁ : N := f ((-R) • e₀)
  let p₂ : N := f (R • e₀); let p₃ : N := f (R • e₁)
  have hd1m : dist p₁ p_m = R := by
    rw [hf_iso.dist_eq, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hR,
      he₀, mul_one]
  have hd2m : dist p₂ p_m = R := by
    rw [hf_iso.dist_eq, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hR, he₀, mul_one]
  have hd3m : dist p₃ p_m = R := by
    rw [hf_iso.dist_eq, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hR, he₁, mul_one]
  have hd12 : dist p₁ p₂ = 2 * R := by
    rw [hf_iso.dist_eq, dist_eq_norm, show (-R) • e₀ - R • e₀ = (-(2 * R)) • e₀ by module,
      norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity : 0 < 2 * R), he₀, mul_one]
  have hd13 : dist p₁ p₃ = R * Real.sqrt 2 := by
    rw [hf_iso.dist_eq, dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) (by positivity), norm_sub_sq_real,
      real_inner_smul_left, real_inner_smul_right, he₀₁]
    simp only [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hR, he₀, he₁, mul_one, mul_zero,
      mul_pow, Real.sq_sqrt zero_le_two]
    ring
  have hd23 : dist p₂ p₃ = R * Real.sqrt 2 := by
    rw [hf_iso.dist_eq, dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) (by positivity), norm_sub_sq_real,
      real_inner_smul_left, real_inner_smul_right, he₀₁]
    simp only [norm_smul, Real.norm_eq_abs, abs_of_pos hR, he₀, he₁, mul_one, mul_zero,
      mul_pow, Real.sq_sqrt zero_le_two]
    ring
  have hp1m : p₁ ≠ p_m := fun h ↦ by rw [h, dist_self] at hd1m; exact hR.ne hd1m
  have hp2m : p₂ ≠ p_m := fun h ↦ by rw [h, dist_self] at hd2m; exact hR.ne hd2m
  have hp3m : p₃ ≠ p_m := fun h ↦ by rw [h, dist_self] at hd3m; exact hR.ne hd3m
  have hang12 : Riemannian.hadamardAngle hK p_m p₁ p₂ = Real.pi :=
    (Riemannian.hadamardAngle_eq_pi_iff hK hp1m hp2m).mpr
      (by rw [hd12, hd1m, dist_comm p_m p₂, hd2m]; ring)
  have hcos12 : inner ℝ (Riemannian.hadamardDir hK p_m p₁)
      (Riemannian.hadamardDir hK p_m p₂) = -1 := by
    rw [← Riemannian.cos_hadamardAngle hK hp1m hp2m, hang12, Real.cos_pi]
  have hu₁ : ‖Riemannian.hadamardDir hK p_m p₁‖ = 1 := Riemannian.norm_hadamardDir hK hp1m.symm
  have hu₂ : ‖Riemannian.hadamardDir hK p_m p₂‖ = 1 := Riemannian.norm_hadamardDir hK hp2m.symm
  have hu_sq : ‖Riemannian.hadamardDir hK p_m p₁ + Riemannian.hadamardDir hK p_m p₂‖ ^ 2 = 0 := by
    rw [norm_add_sq_real, hu₁, hu₂, hcos12]; norm_num
  have hu_neg : Riemannian.hadamardDir hK p_m p₂ = -Riemannian.hadamardDir hK p_m p₁ :=
    eq_neg_of_add_eq_zero_right (norm_eq_zero.mp (sq_eq_zero_iff.mp hu_sq))
  have hcos_sum : Real.cos (Riemannian.hadamardAngle hK p_m p₁ p₃) +
      Real.cos (Riemannian.hadamardAngle hK p_m p₂ p₃) = 0 := by
    rw [Riemannian.cos_hadamardAngle hK hp1m hp3m, Riemannian.cos_hadamardAngle hK hp2m hp3m,
      hu_neg, inner_neg_left, add_neg_cancel]
  have hcos_le : ∃ q : N, dist q p_m = R ∧ dist q p₃ = R * Real.sqrt 2 ∧
      Real.cos (Riemannian.hadamardAngle hK p_m q p₃) ≤ 0 := by
    by_cases h1 : Real.cos (Riemannian.hadamardAngle hK p_m p₁ p₃) ≤ 0
    · exact ⟨p₁, hd1m, hd13, h1⟩
    · exact ⟨p₂, hd2m, hd23, by linarith⟩
  obtain ⟨q, hqm, hq3, hcos_q⟩ := hcos_le
  have hlaw := Riemannian.cosh_mul_dist_eq_of_hasConstantSectionalCurvature hconst_neg hκ q p₃ p_m
  rw [hq3, hqm, hd3m, show κ * (R * Real.sqrt 2) = 3 * Real.sqrt 2 by dsimp only [R]; field_simp,
    show κ * R = 3 by dsimp only [R]; exact mul_div_cancel₀ 3 hκ.ne'] at hlaw
  have hsinh_nn : 0 ≤ Real.sinh 3 := Real.sinh_nonneg_iff.mpr (by norm_num)
  have hge : Real.cosh 3 ^ 2 ≤ Real.cosh (3 * Real.sqrt 2) := by
    dsimp only at hlaw
    have hterm : Real.sinh 3 * Real.sinh 3 * Real.cos (Riemannian.hadamardAngle hK p_m q p₃) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hsinh_nn hsinh_nn) hcos_q
    linarith [show Real.cosh 3 ^ 2 = Real.cosh 3 * Real.cosh 3 by ring]
  exact absurd cosh_three_mul_sqrt_two_lt_cosh_three_sq (not_lt.mpr hge)

/-- **Dimension Lower Bound for Higher-Rank Symmetric Spaces (under standard Lean axioms)**: every
connected finite-dimensional Riemannian manifold `M` with a non-compact factor of rank at least
`2` (`HasNonCompactFactorRankAtLeastTwo I M`) has dimension `3 ≤ Module.finrank ℝ E`.
Indeed, `dim N ≥ 3` because `dim N = 0` cannot admit an isometric embedding of `ℝ²`, `dim N = 1`
has vanishing Ricci curvature contradicting `Ric_N < 0`, and `dim N = 2` would have constant
negative sectional curvature `c₀ = Sc_N / 2 < 0`, contradicting the hyperbolic law of cosines along
an isometrically embedded flat `ℝ²`. -/
theorem three_le_finrank_of_hasNonCompactFactorRankAtLeastTwo
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [MetricSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [ConnectedSpace M]
    (hM : HasNonCompactFactorRankAtLeastTwo I M) :
    3 ≤ Module.finrank ℝ E := by
  obtain ⟨_, _, d₁, d₂, M₁, N, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, hN_nc, ⟨f, hf_iso⟩, ⟨Φ⟩⟩ := hM
  let I₁ := 𝓘(ℝ, EuclideanSpace ℝ (Fin d₁))
  let I₂ := 𝓘(ℝ, EuclideanSpace ℝ (Fin d₂))
  have hd_le : d₁ + d₂ ≤ Module.finrank ℝ E := by
    obtain ⟨x₀⟩ := (inferInstance : Nonempty M)
    let L := mfderiv (I₁.prod I₂) I Φ.symm (Φ x₀)
    have hL_inj : Function.Injective L := by
      intro u v huv
      rw [← sub_eq_zero]
      have h0 : L (u - v) = 0 := by rw [map_sub, huv, sub_self]
      have hin := Φ.symm.inner_mfderiv' (Φ x₀) (u - v) (u - v)
      change ⟪L (u - v), L (u - v)⟫_ℝ = ⟪u - v, u - v⟫_ℝ at hin
      rw [h0, inner_zero_left] at hin
      exact inner_self_eq_zero.mp hin.symm
    have hfin := LinearMap.finrank_le_finrank_of_injective (f := L.toLinearMap) hL_inj
    have h1 : Module.finrank ℝ (TangentSpace (I₁.prod I₂) (Φ x₀)) = d₁ + d₂ := by
      change Module.finrank ℝ (EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin d₂)) = d₁ + d₂
      rw [Module.finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]
    have h2 : Module.finrank ℝ (TangentSpace I (Φ.symm (Φ x₀))) = Module.finrank ℝ E :=
      (tangentSpaceCastModel I (Φ.symm (Φ x₀))).toLinearEquiv.finrank_eq
    omega
  by_cases hd2_3 : 3 ≤ d₂
  · omega
  · have hd2_lt : d₂ < 3 := not_le.mp hd2_3
    have hd2_ne0 : d₂ ≠ 0 := by
      rintro rfl
      let U : Set N := (chartAt (EuclideanSpace ℝ (Fin 0)) (f 0)).source
      have hU_open : IsOpen U := (chartAt (EuclideanSpace ℝ (Fin 0)) (f 0)).open_source
      have hU_sub : U = {f 0} := Set.Subset.antisymm
        (fun y hy ↦ Set.mem_singleton_iff.mpr <|
          (chartAt (EuclideanSpace ℝ (Fin 0)) (f 0)).injOn hy (mem_chart_source _ _)
            (Subsingleton.elim _ _))
        (Set.singleton_subset_iff.mpr (mem_chart_source _ _))
      have hclopen : IsClopen ({f 0} : Set N) := ⟨isClosed_singleton, hU_sub ▸ hU_open⟩
      have huniv : ({f 0} : Set N) = Set.univ := hclopen.eq_univ (Set.singleton_nonempty (f 0))
      let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
      have he0 : e₀ ≠ 0 := fun h ↦ by
        have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h
        change (1 : ℝ) = 0 at h0; norm_num at h0
      exact he0 (hf_iso.injective (Set.mem_singleton_iff.mp (huniv ▸ Set.mem_univ (f e₀))))
    have hd2_ne1 : d₂ ≠ 1 := by
      rintro rfl
      exact false_of_hasNegRicci_finrank_le_one
        (by rw [finrank_euclideanSpace_fin]) (by rw [finrank_euclideanSpace_fin]; exact one_pos)
        hN_nc.2.2.2
    have hd2 : d₂ = 2 := by omega
    subst hd2
    exact False.elim (not_exists_isometry_euclideanTwo_of_nonCompactType_finrank_two
      finrank_euclideanSpace_fin hN_nc hf_iso)

end HigherRankDimension

/-! ### 2. Four Canonical Megatheorem Pillars (`\label{sec:symm-coarse-pillars}`) -/

section Megatheorems

/-- **Borel's Compact Clifford--Klein Forms Theorem** (Borel 1963, *Topology* **2**, 111–122,
Thms. A & C; together with Cartan's decomposition of simply connected symmetric spaces into
Euclidean, compact, and non-compact factors): every smooth complete connected finite-dimensional
boundaryless simply connected globally symmetric Riemannian manifold `M` admits a smooth
Riemannian Galois covering `proj : M → N` onto a compact connected smooth boundaryless Riemannian
manifold `N` modeled on the same model `I`. -/
megatheorem borel_exists_compact_riemannianGaloisCovering.{uE, uH, u}
    {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type u} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M] [CompleteSpace M] [ConnectedSpace M]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    (hSymm : IsRiemannianSymmetricSpace I M) (hSC : SimplyConnectedSpace M) :
    ∃ (N : Type u) (_ : MetricSpace N) (_ : ChartedSpace H N) (_ : IsManifold I ∞ N)
      (_ : RiemannianBundle (fun x : N ↦ TangentSpace I x))
      (_ : IsContMDiffRiemannianBundle I ∞ E (fun x : N ↦ TangentSpace I x))
      (_ : IsRiemannianManifold I N) (_ : CompactSpace N) (_ : ConnectedSpace N)
      (_ : MeasurableSpace N) (_ : BorelSpace N) (_ : SecondCountableTopology N)
      (proj : M → N), PaperLib.Manifold.IsRiemannianGaloisCovering I I proj

/-- **Higher-Rank `DL(2, 2)` Quasi-Isometric Embedding Theorem** (Hume--Mackay--Tessera 2022,
*Geom. Funct. Anal.* **32**, 1063–1133, Prop. 2.8 & Thm. 3.1): every smooth complete connected
finite-dimensional boundaryless Riemannian manifold `M` with a non-compact factor of rank at least
`2` (`HasNonCompactFactorRankAtLeastTwo I M`) admits a quasi-isometric embedding
`SimpleGraph.diestelLeaderTwo.WithGraphDist → M`. -/
megatheorem humeMackayTessera_higherRank_dl22_embedding.{u, uE, uH}
    {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type u} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M] [CompleteSpace M] [ConnectedSpace M]
    (hM : HasNonCompactFactorRankAtLeastTwo I M) :
    ∃ (L C : ℝ) (f : SimpleGraph.diestelLeaderTwo.WithGraphDist → M),
      Metric.IsQuasiIsometricEmbedding L C f

/-- **Higher-Rank Separation Profile Theorem** (Hume--Mackay--Tessera 2022,
*Geom. Funct. Anal.* **32**, 1063–1133, Thm. 1.1 & Cor. 1.4): every connected bounded-degree graph
`Y` quasi-isometric to a smooth complete connected finite-dimensional boundaryless Riemannian
manifold `M` with a non-compact factor of rank at least `2`
(`HasNonCompactFactorRankAtLeastTwo I M`) has separation profile asymptotically equivalent to
`(1 + x) * (Real.log (2 + x))⁻¹`. -/
megatheorem humeMackayTessera_higherRank_separation.{u, v, uE, uH}
    {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type u} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M] [CompleteSpace M] [ConnectedSpace M]
    (hM : HasNonCompactFactorRankAtLeastTwo I M)
    {W : Type v} (Y : SimpleGraph W) (Δ : ℕ) [Fact Y.Connected]
    (hdeg : Y.HasMaxDegreeLE Δ) (hqi : Metric.IsQuasiIsometric Y.WithGraphDist M) :
    PaperLib.SimpleGraph.AsympEquiv (PaperLib.SimpleGraph.separationProfile Y)
      (fun x ↦ (1 + x) ^ (1 : ℝ) * (Real.log (2 + x)) ^ (-1 : ℝ))

/-- **Rank-One and Euclidean-Product Separation Profile Theorem** (Benjamini--Schramm--Timár
2012, *Groups Geom. Dyn.* **6**, 639–658, §4; Hume--Mackay--Tessera 2020, *Rev. Math. Iberoam.*
**36**, 1835–1886, Thms. 1.2 & 1.7; Hume--Mackay--Tessera 2022, *Geom. Funct. Anal.* **32**,
1063–1133): for every `T : RankOneHyperbolicType`, `r : ℕ`, and connected bounded-degree graph
`Y` quasi-isometric to `ℝ^r × T.Space`, the separation profile of `Y` is asymptotically
`(1 + x)^{r/(r+1)} (log (2 + x))^{1/(r+1)}` when `T.conformalDim = 1` and
`(1 + x)^{1 - 1/(T.conformalDim + r)}` when `2 ≤ T.conformalDim`. -/
megatheorem humeMackayTessera_rankOne_separation.{v}
    (T : RankOneHyperbolicType) (r : ℕ) {W : Type v} (Y : SimpleGraph W) (Δ : ℕ)
    [Fact Y.Connected] (hdeg : Y.HasMaxDegreeLE Δ)
    (hqi : @Metric.IsQuasiIsometric Y.WithGraphDist (EuclideanSpace ℝ (Fin r) × T.Space)
      inferInstance (MetricSpace.ofRiemannianMetric
        (𝓘(ℝ, EuclideanSpace ℝ (Fin r)).prod 𝓘(ℝ, (T.HorizSpace × T.CenterSpace) × ℝ))
        (EuclideanSpace ℝ (Fin r) × T.Space)).toPseudoMetricSpace) :
    (T.conformalDim = 1 →
      PaperLib.SimpleGraph.AsympEquiv (PaperLib.SimpleGraph.separationProfile Y)
        (fun x ↦ (1 + x) ^ ((r : ℝ) / ((r : ℝ) + 1)) *
          (Real.log (2 + x)) ^ ((1 : ℝ) / ((r : ℝ) + 1)))) ∧
    (2 ≤ T.conformalDim →
      PaperLib.SimpleGraph.AsympEquiv (PaperLib.SimpleGraph.separationProfile Y)
        (fun x ↦ (1 + x) ^ (1 - (1 : ℝ) / ((T.conformalDim : ℝ) + (r : ℝ)))))

end Megatheorems

/-! ### 3. Ergonomic `@[megatheorem_corollary]` Corollaries -/

section Corollaries

/-- Every higher-rank symmetric space with a non-compact factor of rank at least `2` admits a
quasi-isometric embedding of `DL(2, 2)`. -/
@[megatheorem_corollary]
theorem exists_dl22_quasiIsometricEmbedding_of_higherRank
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M] [CompleteSpace M] [ConnectedSpace M]
    (hM : HasNonCompactFactorRankAtLeastTwo I M) :
    ∃ (L C : ℝ) (f : SimpleGraph.diestelLeaderTwo.WithGraphDist → M),
      Metric.IsQuasiIsometricEmbedding L C f :=
  humeMackayTessera_higherRank_dl22_embedding hM

/-- Every bounded-degree connected graph quasi-isometric to a symmetric space with a non-compact
factor of rank at least `2` has separation profile `≃ (1 + x) / log (2 + x)`. -/
@[megatheorem_corollary]
theorem separationProfile_higherRank_asympEquiv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M] [CompleteSpace M] [ConnectedSpace M]
    (hM : HasNonCompactFactorRankAtLeastTwo I M)
    {W : Type*} (Y : SimpleGraph W) (Δ : ℕ) [Fact Y.Connected]
    (hdeg : Y.HasMaxDegreeLE Δ) (hqi : Metric.IsQuasiIsometric Y.WithGraphDist M) :
    PaperLib.SimpleGraph.AsympEquiv (PaperLib.SimpleGraph.separationProfile Y)
      (fun x ↦ (1 + x) ^ (1 : ℝ) * (Real.log (2 + x)) ^ (-1 : ℝ)) :=
  humeMackayTessera_higherRank_separation hM Y Δ hdeg hqi

private lemma isQuasiIsometric_compact_prod_rankOne_snd
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    (K : Type*) [MetricSpace K] [ChartedSpace H K] [IsManifold I 1 K]
    [RiemannianBundle (fun x : K ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : K ↦ TangentSpace I x)]
    [IsRiemannianManifold I K] [CompactSpace K] [PreconnectedSpace K] [Nonempty K]
    (T : RankOneHyperbolicType) (r : ℕ) :
    let I_rk := 𝓘(ℝ, EuclideanSpace ℝ (Fin r)).prod 𝓘(ℝ, (T.HorizSpace × T.CenterSpace) × ℝ)
    @Metric.IsQuasiIsometric (K × (EuclideanSpace ℝ (Fin r) × T.Space))
      (EuclideanSpace ℝ (Fin r) × T.Space)
      (MetricSpace.ofRiemannianMetric (I.prod I_rk)
        (K × (EuclideanSpace ℝ (Fin r) × T.Space))).toPseudoMetricSpace
      (MetricSpace.ofRiemannianMetric I_rk
        (EuclideanSpace ℝ (Fin r) × T.Space)).toPseudoMetricSpace := by
  intro I_rk
  let mM₀ : MetricSpace (EuclideanSpace ℝ (Fin r) × T.Space) :=
    MetricSpace.ofRiemannianMetric I_rk (EuclideanSpace ℝ (Fin r) × T.Space)
  have hmM₀ : @IsRiemannianManifold _ _ _ _ _ I_rk (EuclideanSpace ℝ (Fin r) × T.Space) _
      mM₀.toPseudoEMetricSpace _ _ :=
    isRiemannianManifold_prod_ofRiemannianMetric (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin r)))
      (J := 𝓘(ℝ, (T.HorizSpace × T.CenterSpace) × ℝ))
      (M := EuclideanSpace ℝ (Fin r)) (N := T.Space)
  exact isQuasiIsometric_compact_prod_snd' K (EuclideanSpace ℝ (Fin r) × T.Space) mM₀ hmM₀

/-- Separation profile of any connected bounded-degree graph quasi-isometric to `K × ℝ^r × T.Space`
when `K` is compact nonempty Riemannian and `T.conformalDim = 1` (`T = ℍ²_ℝ`). -/
@[megatheorem_corollary]
theorem separationProfile_rankOne_compactProd_asympEquiv_eq_one
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {K : Type*} [MetricSpace K] [ChartedSpace H K] [IsManifold I 1 K]
    [RiemannianBundle (fun x : K ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : K ↦ TangentSpace I x)]
    [IsRiemannianManifold I K] [CompactSpace K] [PreconnectedSpace K] [Nonempty K]
    (T : RankOneHyperbolicType) (r : ℕ) (hQ : T.conformalDim = 1)
    {W : Type*} (Y : SimpleGraph W) (Δ : ℕ) [Fact Y.Connected]
    (hdeg : Y.HasMaxDegreeLE Δ)
    (hqi : @Metric.IsQuasiIsometric Y.WithGraphDist
      (K × (EuclideanSpace ℝ (Fin r) × T.Space)) inferInstance
      (MetricSpace.ofRiemannianMetric (I.prod (𝓘(ℝ, EuclideanSpace ℝ (Fin r)).prod
        𝓘(ℝ, (T.HorizSpace × T.CenterSpace) × ℝ)))
        (K × (EuclideanSpace ℝ (Fin r) × T.Space))).toPseudoMetricSpace) :
    PaperLib.SimpleGraph.AsympEquiv (PaperLib.SimpleGraph.separationProfile Y)
      (fun x ↦ (1 + x) ^ ((r : ℝ) / ((r : ℝ) + 1)) *
        (Real.log (2 + x)) ^ ((1 : ℝ) / ((r : ℝ) + 1))) := by
  let I_rk := 𝓘(ℝ, EuclideanSpace ℝ (Fin r)).prod 𝓘(ℝ, (T.HorizSpace × T.CenterSpace) × ℝ)
  let mKM := MetricSpace.ofRiemannianMetric (I.prod I_rk)
    (K × (EuclideanSpace ℝ (Fin r) × T.Space))
  let mM₀ := MetricSpace.ofRiemannianMetric I_rk (EuclideanSpace ℝ (Fin r) × T.Space)
  exact (humeMackayTessera_rankOne_separation T r Y Δ hdeg
    (@Metric.IsQuasiIsometric.trans _ _ _ inferInstance mKM.toPseudoMetricSpace
      mM₀.toPseudoMetricSpace hqi (isQuasiIsometric_compact_prod_rankOne_snd K T r))).1 hQ

/-- Separation profile of any connected bounded-degree graph quasi-isometric to `K × ℝ^r × T.Space`
when `K` is compact nonempty Riemannian and `2 ≤ T.conformalDim`. -/
@[megatheorem_corollary]
theorem separationProfile_rankOne_compactProd_asympEquiv_two_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {K : Type*} [MetricSpace K] [ChartedSpace H K] [IsManifold I 1 K]
    [RiemannianBundle (fun x : K ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : K ↦ TangentSpace I x)]
    [IsRiemannianManifold I K] [CompactSpace K] [PreconnectedSpace K] [Nonempty K]
    (T : RankOneHyperbolicType) (r : ℕ) (hQ : 2 ≤ T.conformalDim)
    {W : Type*} (Y : SimpleGraph W) (Δ : ℕ) [Fact Y.Connected]
    (hdeg : Y.HasMaxDegreeLE Δ)
    (hqi : @Metric.IsQuasiIsometric Y.WithGraphDist
      (K × (EuclideanSpace ℝ (Fin r) × T.Space)) inferInstance
      (MetricSpace.ofRiemannianMetric (I.prod (𝓘(ℝ, EuclideanSpace ℝ (Fin r)).prod
        𝓘(ℝ, (T.HorizSpace × T.CenterSpace) × ℝ)))
        (K × (EuclideanSpace ℝ (Fin r) × T.Space))).toPseudoMetricSpace) :
    PaperLib.SimpleGraph.AsympEquiv (PaperLib.SimpleGraph.separationProfile Y)
      (fun x ↦ (1 + x) ^ (1 - (1 : ℝ) / ((T.conformalDim : ℝ) + (r : ℝ)))) := by
  let I_rk := 𝓘(ℝ, EuclideanSpace ℝ (Fin r)).prod 𝓘(ℝ, (T.HorizSpace × T.CenterSpace) × ℝ)
  let mKM := MetricSpace.ofRiemannianMetric (I.prod I_rk)
    (K × (EuclideanSpace ℝ (Fin r) × T.Space))
  let mM₀ := MetricSpace.ofRiemannianMetric I_rk (EuclideanSpace ℝ (Fin r) × T.Space)
  exact (humeMackayTessera_rankOne_separation T r Y Δ hdeg
    (@Metric.IsQuasiIsometric.trans _ _ _ inferInstance mKM.toPseudoMetricSpace
      mM₀.toPseudoMetricSpace hqi (isQuasiIsometric_compact_prod_rankOne_snd K T r))).2 hQ

/-- Every connected bounded-degree graph quasi-isometric to the hyperbolic plane
`UpperHalfSpace (EuclideanSpace ℝ (Fin 1))` has separation profile `≃ Real.log (2 + x)`. -/
@[megatheorem_corollary]
theorem separationProfile_upperHalfSpace_two_asympEquiv
    {W : Type*} (Y : SimpleGraph W) (Δ : ℕ) [Fact Y.Connected]
    (hdeg : Y.HasMaxDegreeLE Δ)
    (hqi : @Metric.IsQuasiIsometric Y.WithGraphDist (UpperHalfSpace (EuclideanSpace ℝ (Fin 1)))
      inferInstance (MetricSpace.ofRiemannianMetric
        𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ))
        (UpperHalfSpace (EuclideanSpace ℝ (Fin 1)))).toPseudoMetricSpace) :
    PaperLib.SimpleGraph.AsympEquiv (PaperLib.SimpleGraph.separationProfile Y)
      (fun x ↦ Real.log (2 + x)) := by
  let T := RankOneHyperbolicType.real 2 le_rfl
  let I_T := 𝓘(ℝ, (T.HorizSpace × T.CenterSpace) × ℝ)
  let mT : MetricSpace T.Space := MetricSpace.ofRiemannianMetric I_T T.Space
  let mU := MetricSpace.ofRiemannianMetric 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ))
    (UpperHalfSpace (EuclideanSpace ℝ (Fin 1)))
  let mP := MetricSpace.ofRiemannianMetric (𝓘(ℝ, EuclideanSpace ℝ (Fin 0)).prod I_T)
    (EuclideanSpace ℝ (Fin 0) × T.Space)
  have hhom := isQuasiIsometric_realRankOneSpace_upperHalfSpace 2 le_rfl
  have hproj : @Metric.IsQuasiIsometric (EuclideanSpace ℝ (Fin 0) × T.Space) T.Space
      mP.toPseudoMetricSpace mT.toPseudoMetricSpace := by
    let _ : MetricSpace T.Space := mT
    exact isQuasiIsometric_compact_prod_snd (EuclideanSpace ℝ (Fin 0)) T.Space
  have hqi' : @Metric.IsQuasiIsometric Y.WithGraphDist (EuclideanSpace ℝ (Fin 0) × T.Space)
      inferInstance mP.toPseudoMetricSpace :=
    @Metric.IsQuasiIsometric.trans _ _ _ _ _ mP.toPseudoMetricSpace
      (@Metric.IsQuasiIsometric.trans _ _ _ _ mU.toPseudoMetricSpace mT.toPseudoMetricSpace hqi
        (@Metric.IsQuasiIsometric.symm _ _ mT.toPseudoMetricSpace mU.toPseudoMetricSpace hhom))
      (@Metric.IsQuasiIsometric.symm _ _ mP.toPseudoMetricSpace mT.toPseudoMetricSpace hproj)
  have hsep := (humeMackayTessera_rankOne_separation T 0 Y Δ hdeg hqi').1
    (RankOneHyperbolicType.conformalDim_real le_rfl)
  simpa only [CharP.cast_eq_zero, zero_div, Real.rpow_zero, zero_add, div_one, Real.rpow_one,
    one_mul] using hsep

end Corollaries

/-! ### 4. Base Cases and Sharpness Witnesses (under standard Lean axioms) -/

section Witnesses

/-- **Base case (under standard Lean axioms)** of `borel_exists_compact_riemannianGaloisCovering`:
the `0`-dimensional Euclidean space `EuclideanSpace ℝ (Fin 0)` satisfies all hypotheses of Borel's
theorem and admits the identity Riemannian Galois covering onto itself. -/
theorem borel_baseCase_euclideanZero :
    IsRiemannianSymmetricSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)) (EuclideanSpace ℝ (Fin 0)) ∧
      SimplyConnectedSpace (EuclideanSpace ℝ (Fin 0)) ∧
      ∃ (N : Type) (_ : MetricSpace N) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 0)) N)
        (_ : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)) ∞ N)
        (_ : RiemannianBundle (fun x : N ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)) x))
        (_ : IsContMDiffRiemannianBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)) ∞
          (EuclideanSpace ℝ (Fin 0)) (fun x : N ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)) x))
        (_ : IsRiemannianManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)) N)
        (_ : CompactSpace N) (_ : ConnectedSpace N)
        (_ : MeasurableSpace N) (_ : BorelSpace N) (_ : SecondCountableTopology N)
        (proj : EuclideanSpace ℝ (Fin 0) → N),
        PaperLib.Manifold.IsRiemannianGaloisCovering
          𝓘(ℝ, EuclideanSpace ℝ (Fin 0)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)) proj :=
  ⟨isRiemannianSymmetricSpace_euclideanSpace 0,
    SimplyConnectedSpace.ofContractible (EuclideanSpace ℝ (Fin 0)),
    ⟨EuclideanSpace ℝ (Fin 0), inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, id, isRiemannianGaloisCovering_id _ _⟩⟩

/-- **Sharpness (under standard Lean axioms) witness**: the `2`-dimensional integer lattice `ℤ²`
(quasi-isometric to the rank-`2` flat symmetric space `ℝ²`, which lacks a negative-Ricci
non-compact factor) has separation profile `≃ n^{1/2}` and does NOT satisfy
`sep ≃ (1 + x) / log (2 + x)`. -/
theorem not_asympEquiv_separationProfile_intGridGraph_two_higherRank :
    ¬ PaperLib.SimpleGraph.AsympEquiv
        (PaperLib.SimpleGraph.separationProfile (PaperLib.SimpleGraph.intGridGraph 2))
        (fun x ↦ (1 + x) ^ (1 : ℝ) * (Real.log (2 + x)) ^ (-1 : ℝ)) := by
  intro h
  obtain ⟨C, hC_pos, hle⟩ :=
    (PaperLib.SimpleGraph.asympLE_def _ _).mp ((PaperLib.SimpleGraph.asympEquiv_def _ _).mp h).2
  let R : ℝ := max 2 (64 * C * Real.sqrt C + 8 * C + 9)
  have hR2 : 2 ≤ R := le_max_left _ _
  have hR_ge : 64 * C * Real.sqrt C + 8 * C + 9 ≤ R := le_max_right _ _
  set x : ℝ := R ^ 4
  have hsep_le :
      PaperLib.SimpleGraph.separationProfile (PaperLib.SimpleGraph.intGridGraph 2) (C * x) ≤
      8 * Real.sqrt (C * x) := by
    have hle2 := PaperLib.SimpleGraph.separationProfile_intGridGraph_le (k := 2) (by decide)
      (r := C * x) (by positivity)
    rw [Nat.cast_ofNat, show (1 - 1 / (2 : ℝ)) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow] at hle2
    linarith
  have hsqrt_eq : Real.sqrt (C * x) = Real.sqrt C * R ^ 2 := by
    rw [Real.sqrt_mul hC_pos.le, show x = (R ^ 2) ^ 2 by dsimp only [x]; ring,
      Real.sqrt_sq (by positivity)]
  have hlog_pos : 0 < Real.log (2 + x) := Real.log_pos (by dsimp only [x]; nlinarith)
  have hlog_le : Real.log (2 + x) ≤ 8 * R := by
    have hR4 : 16 ≤ R ^ 4 := by nlinarith [(by nlinarith : 4 ≤ R ^ 2)]
    have hpow4 : 2 + x ≤ (2 * R) ^ 4 := by
      have : (2 * R) ^ 4 = 16 * R ^ 4 := by ring
      dsimp only [x]; linarith
    have h1 := Real.log_le_log (by dsimp only [x]; positivity) hpow4
    rw [Real.log_pow] at h1
    have h2 := Real.log_le_sub_one_of_pos (by positivity : 0 < 2 * R)
    push_cast at h1; linarith
  have hLHS : R ^ 4 ≤ (1 + x) ^ (1 : ℝ) * (Real.log (2 + x)) ^ (-1 : ℝ) * (8 * R) := by
    rw [Real.rpow_one, Real.rpow_neg_one, mul_assoc, mul_comm ((Real.log (2 + x))⁻¹) (8 * R),
      ← mul_assoc, le_mul_inv_iff₀ hlog_pos]
    exact (mul_le_mul_of_nonneg_left hlog_le (by positivity)).trans
      (mul_le_mul_of_nonneg_right (by dsimp only [x]; linarith) (by positivity))
  have hRHS : ((1 + x) ^ (1 : ℝ) * (Real.log (2 + x)) ^ (-1 : ℝ)) ≤
      8 * C * Real.sqrt C * R ^ 2 + C := by
    calc (1 + x) ^ (1 : ℝ) * (Real.log (2 + x)) ^ (-1 : ℝ)
        ≤ C * PaperLib.SimpleGraph.separationProfile
            (PaperLib.SimpleGraph.intGridGraph 2) (C * x) + C := hle x (by positivity)
      _ ≤ C * (8 * Real.sqrt (C * x)) + C := by
          linarith [mul_le_mul_of_nonneg_left hsep_le hC_pos.le]
      _ = 8 * C * Real.sqrt C * R ^ 2 + C := by rw [hsqrt_eq]; ring
  have hmul : R ^ 4 ≤ (8 * C * Real.sqrt C * R ^ 2 + C) * (8 * R) :=
    hLHS.trans (mul_le_mul_of_nonneg_right hRHS (by positivity))
  have hR2_ge1 : 1 ≤ R ^ 2 := by nlinarith
  nlinarith [hmul, mul_le_mul_of_nonneg_right hR_ge (by positivity : 0 ≤ R ^ 3),
    mul_le_mul_of_nonneg_left hR2_ge1 (by positivity : 0 ≤ C)]

/-- Non-degenerate (`Nontrivial`) joint-hypothesis satisfiability witness for
`borel_exists_compact_riemannianGaloisCovering` on the hyperbolic plane `ℍ²`. -/
private theorem borel_hypotheses_inhabited_upperHalfSpace :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (_ : FiniteDimensional ℝ E)
      (H : Type) (_ : TopologicalSpace H) (I : ModelWithCorners ℝ E H) (_ : I.Boundaryless)
      (M : Type) (_ : MetricSpace M) (_ : ChartedSpace H M) (_ : IsManifold I ∞ M)
      (_ : RiemannianBundle (fun x : M ↦ TangentSpace I x))
      (_ : IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x))
      (_ : IsRiemannianManifold I M) (_ : CompleteSpace M) (_ : ConnectedSpace M)
      (_ : MeasurableSpace M) (_ : BorelSpace M) (_ : SecondCountableTopology M),
      IsRiemannianSymmetricSpace I M ∧ SimplyConnectedSpace M ∧ Nontrivial M := by
  let H2 := UpperHalfSpace (EuclideanSpace ℝ (Fin 1))
  let I2 := 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ))
  let mH2 : MetricSpace H2 := MetricSpace.ofRiemannianMetric I2 H2
  have hcomp : @CompleteSpace H2 mH2.toPseudoMetricSpace.toUniformSpace :=
    UpperHalfSpace.completeSpace_of_riemannianMetric
  have hnt : Nontrivial H2 :=
    ⟨⟨UpperHalfSpace.mk (WithLp.toLp 2 (0, 1)) (by rw [WithLp.toLp_snd]; exact one_pos),
      UpperHalfSpace.mk (WithLp.toLp 2 (0, 2)) (by rw [WithLp.toLp_snd]; exact two_pos),
      fun h ↦ by
        have hh := congrArg UpperHalfSpace.height h
        rw [UpperHalfSpace.height_mk, UpperHalfSpace.height_mk,
          WithLp.toLp_snd, WithLp.toLp_snd] at hh
        norm_num at hh⟩⟩
  exact ⟨_, inferInstance, inferInstance, inferInstance, _, inferInstance, I2,
    inferInstance, H2, mH2, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, hcomp, PathConnectedSpace.connectedSpace,
    borel H2, ⟨rfl⟩, inferInstance,
    isRiemannianSymmetricSpace_upperHalfSpace 1,
    SimplyConnectedSpace.ofContractible H2, hnt⟩

private lemma nontrivial_upperHalfSpace_prod :
    Nontrivial
      (UpperHalfSpace (EuclideanSpace ℝ (Fin 1)) × UpperHalfSpace (EuclideanSpace ℝ (Fin 1))) :=
  ⟨⟨(UpperHalfSpace.mk (WithLp.toLp 2 (0, 1)) (by rw [WithLp.toLp_snd]; exact one_pos),
     UpperHalfSpace.mk (WithLp.toLp 2 (0, 1)) (by rw [WithLp.toLp_snd]; exact one_pos)),
    (UpperHalfSpace.mk (WithLp.toLp 2 (0, 2)) (by rw [WithLp.toLp_snd]; exact two_pos),
     UpperHalfSpace.mk (WithLp.toLp 2 (0, 1)) (by rw [WithLp.toLp_snd]; exact one_pos)),
    fun h ↦ by
      have hh := congrArg
        (fun p : UpperHalfSpace (EuclideanSpace ℝ (Fin 1)) ×
          UpperHalfSpace (EuclideanSpace ℝ (Fin 1)) ↦ UpperHalfSpace.height p.1) h
      rw [UpperHalfSpace.height_mk, UpperHalfSpace.height_mk,
        WithLp.toLp_snd, WithLp.toLp_snd] at hh
      norm_num at hh⟩⟩

/-- Non-degenerate (`Nontrivial`) joint-hypothesis satisfiability witness for
`humeMackayTessera_higherRank_dl22_embedding` on `ℍ² × ℍ²` (`dim = 4`). -/
private theorem higherRank_hypotheses_inhabited_upperHalfSpace_prod :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (_ : FiniteDimensional ℝ E)
      (H : Type) (_ : TopologicalSpace H) (I : ModelWithCorners ℝ E H) (_ : I.Boundaryless)
      (M : Type) (_ : MetricSpace M) (_ : ChartedSpace H M) (_ : IsManifold I ∞ M)
      (_ : RiemannianBundle (fun x : M ↦ TangentSpace I x))
      (_ : IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x))
      (_ : IsRiemannianManifold I M) (_ : CompleteSpace M) (_ : ConnectedSpace M),
      HasNonCompactFactorRankAtLeastTwo I M ∧ Nontrivial M := by
  let H2 := UpperHalfSpace (EuclideanSpace ℝ (Fin 1))
  let I2 := 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ))
  let _ : MetricSpace H2 := MetricSpace.ofRiemannianMetric I2 H2
  let mProd : MetricSpace (H2 × H2) := MetricSpace.ofRiemannianMetric (I2.prod I2) (H2 × H2)
  exact ⟨_, inferInstance, inferInstance, inferInstance, _, inferInstance, I2.prod I2,
    inferInstance, H2 × H2, mProd, inferInstance, inferInstance, inferInstance,
    inferInstance, isRiemannianManifold_prod_ofRiemannianMetric,
    completeSpace_upperHalfSpace_prod 1 1, PathConnectedSpace.connectedSpace,
    hasNonCompactFactorRankAtLeastTwo_upperHalfSpace_prod, nontrivial_upperHalfSpace_prod⟩

/-- Non-degenerate (`Nontrivial`) joint-hypothesis satisfiability witness for
`humeMackayTessera_higherRank_separation` on `ℍ² × ℍ²` (`dim = 4`) equipped with a connected
bounded-degree geodesic Delone net graph. -/
private theorem higherRank_separation_hypotheses_inhabited :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (_ : FiniteDimensional ℝ E)
      (H : Type) (_ : TopologicalSpace H) (I : ModelWithCorners ℝ E H) (_ : I.Boundaryless)
      (M : Type) (_ : MetricSpace M) (_ : ChartedSpace H M) (_ : IsManifold I ∞ M)
      (_ : RiemannianBundle (fun x : M ↦ TangentSpace I x))
      (_ : IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x))
      (_ : IsRiemannianManifold I M) (_ : CompleteSpace M) (_ : ConnectedSpace M)
      (W : Type) (Y : SimpleGraph W) (_ : Fact Y.Connected) (Δ : ℕ),
      HasNonCompactFactorRankAtLeastTwo I M ∧ Nontrivial M ∧
        Y.HasMaxDegreeLE Δ ∧ Metric.IsQuasiIsometric Y.WithGraphDist M := by
  let H2 := UpperHalfSpace (EuclideanSpace ℝ (Fin 1))
  let I2 := 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ))
  let _ : MetricSpace H2 := MetricSpace.ofRiemannianMetric I2 H2
  let mProd : MetricSpace (H2 × H2) := MetricSpace.ofRiemannianMetric (I2.prod I2) (H2 × H2)
  have hmProd : @IsRiemannianManifold _ _ _ _ _ (I2.prod I2) (H2 × H2) _
      mProd.toPseudoEMetricSpace _ _ :=
    isRiemannianManifold_prod_ofRiemannianMetric (I := I2) (J := I2) (M := H2) (N := H2)
  have hcomp : @CompleteSpace (H2 × H2) mProd.toPseudoMetricSpace.toUniformSpace :=
    completeSpace_upperHalfSpace_prod 1 1
  have hconn : ConnectedSpace (H2 × H2) := PathConnectedSpace.connectedSpace
  let _ : MeasurableSpace (H2 × H2) := inferInstanceAs (MeasurableSpace (H2 × H2))
  have _ : BorelSpace (H2 × H2) := inferInstance
  let μ : Measure (H2 × H2) := (riemannianVolume I2 H2).prod (riemannianVolume I2 H2)
  have _ : IsLocallyFiniteMeasure (riemannianVolume I2 H2) :=
    isLocallyFiniteMeasure_riemannianVolume
  have _ : SFinite (riemannianVolume I2 H2) := inferInstance
  have hcomp_dist : ∀ p q : H2 × H2,
      1 * max (dist p.1 q.1) (dist p.2 q.2) ≤ @dist (H2 × H2) mProd.toDist p q ∧
      @dist (H2 × H2) mProd.toDist p q ≤ 1 * (dist p.1 q.1 + dist p.2 q.2) := by
    intro p q; rw [one_mul, one_mul]
    have h1 : dist p.1 q.1 ≤ @dist (H2 × H2) mProd.toDist p q := by
      rw [IsRiemannianManifold.dist_eq_toReal_riemannianEDist (I := I2),
        @dist_edist (H2 × H2) mProd.toPseudoMetricSpace p q, hmProd.out p q]
      exact ENNReal.toReal_mono (Manifold.riemannianEDist_ne_top _ p q)
        (riemannianEDist_prod_ge_fst p q)
    have h2 : dist p.2 q.2 ≤ @dist (H2 × H2) mProd.toDist p q := by
      rw [IsRiemannianManifold.dist_eq_toReal_riemannianEDist (I := I2),
        @dist_edist (H2 × H2) mProd.toPseudoMetricSpace p q, hmProd.out p q]
      exact ENNReal.toReal_mono (Manifold.riemannianEDist_ne_top _ p q)
        (riemannianEDist_prod_ge_snd p q)
    have h3 : @dist (H2 × H2) mProd.toDist p q ≤ dist p.1 q.1 + dist p.2 q.2 := by
      rw [@dist_edist (H2 × H2) mProd.toPseudoMetricSpace p q, hmProd.out p q,
        IsRiemannianManifold.dist_eq_toReal_riemannianEDist (I := I2),
        IsRiemannianManifold.dist_eq_toReal_riemannianEDist (I := I2),
        ← ENNReal.toReal_add (Manifold.riemannianEDist_ne_top I2 p.1 q.1)
          (Manifold.riemannianEDist_ne_top I2 p.2 q.2)]
      exact ENNReal.toReal_mono (ENNReal.add_ne_top.2
          ⟨Manifold.riemannianEDist_ne_top I2 p.1 q.1,
            Manifold.riemannianEDist_ne_top I2 p.2 q.2⟩)
        (riemannianEDist_prod_le_add p q)
    exact ⟨max_le h1 h2, h3⟩
  have hbounds : ∀ (ρ : ℝ), 0 < ρ →
      (∃ c : ℝ≥0∞, 0 < c ∧
        ∀ x : H2 × H2, c ≤ μ (@Metric.ball (H2 × H2) mProd.toPseudoMetricSpace x ρ)) ∧
      (∃ C : ℝ≥0∞, C < ⊤ ∧
        ∀ x : H2 × H2, μ (@Metric.ball (H2 × H2) mProd.toPseudoMetricSpace x ρ) ≤ C) :=
    fun ρ hρ ↦ uniform_ball_measure_bounds_of_le_add_of_max_le
      mProd.toPseudoMetricSpace zero_lt_one zero_lt_one hcomp_dist
      (fun r' hr' ↦ uniform_ball_riemannianVolume_bounds_upperHalfSpace 1 hr')
      (fun r' hr' ↦ uniform_ball_riemannianVolume_bounds_upperHalfSpace 1 hr') hρ
  obtain ⟨W, Y, hY_conn, Δ, hdeg, hqi⟩ :=
    exists_boundedDegree_graph_quasiIsometric_of_ballMeasureBounds'
      (I2.prod I2) (H2 × H2) mProd hmProd hcomp μ
      (hbounds (1 / 2) (by norm_num)).1 (hbounds 4 (by norm_num)).2
  exact ⟨_, inferInstance, inferInstance, inferInstance, _, inferInstance, I2.prod I2,
    inferInstance, H2 × H2, mProd, inferInstance, inferInstance, inferInstance,
    inferInstance, hmProd, hcomp, hconn, W, Y, hY_conn, Δ,
    hasNonCompactFactorRankAtLeastTwo_upperHalfSpace_prod, nontrivial_upperHalfSpace_prod,
    hdeg, hqi⟩

/-- Non-degenerate (`Nontrivial`) joint-hypothesis satisfiability witness for
`borel_exists_compact_riemannianGaloisCovering` on the Euclidean plane `ℝ²`. -/
private theorem borel_hypotheses_inhabited_euclideanTwo :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (_ : FiniteDimensional ℝ E)
      (H : Type) (_ : TopologicalSpace H) (I : ModelWithCorners ℝ E H) (_ : I.Boundaryless)
      (M : Type) (_ : MetricSpace M) (_ : ChartedSpace H M) (_ : IsManifold I ∞ M)
      (_ : RiemannianBundle (fun x : M ↦ TangentSpace I x))
      (_ : IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x))
      (_ : IsRiemannianManifold I M) (_ : CompleteSpace M) (_ : ConnectedSpace M)
      (_ : MeasurableSpace M) (_ : BorelSpace M) (_ : SecondCountableTopology M),
      IsRiemannianSymmetricSpace I M ∧ SimplyConnectedSpace M ∧ Nontrivial M := by
  let E2 := EuclideanSpace ℝ (Fin 2)
  have hnt : Nontrivial E2 := ⟨⟨0, EuclideanSpace.single 0 1, fun h ↦ by
    have h0 := congrArg (fun x : E2 ↦ x 0) h
    change (0 : ℝ) = 1 at h0
    norm_num at h0⟩⟩
  exact ⟨E2, inferInstance, inferInstance, inferInstance, E2, inferInstance, 𝓘(ℝ, E2),
    inferInstance, E2, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance,
    isRiemannianSymmetricSpace_euclideanSpace 2,
    SimplyConnectedSpace.ofContractible E2, hnt⟩

private lemma rankOne_hypotheses_inhabited_of (T : RankOneHyperbolicType) (r : ℕ) :
    ∃ (W : Type) (Y : SimpleGraph W) (_ : Fact Y.Connected) (Δ : ℕ),
      Y.HasMaxDegreeLE Δ ∧
        @Metric.IsQuasiIsometric Y.WithGraphDist (EuclideanSpace ℝ (Fin r) × T.Space)
          inferInstance (MetricSpace.ofRiemannianMetric
            (𝓘(ℝ, EuclideanSpace ℝ (Fin r)).prod 𝓘(ℝ, (T.HorizSpace × T.CenterSpace) × ℝ))
            (EuclideanSpace ℝ (Fin r) × T.Space)).toPseudoMetricSpace := by
  obtain ⟨S, Y, hconn, Δ, hdeg, hqi⟩ :=
    exists_boundedDegree_graph_quasiIsometric_rankOneProd
      (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 0))) (EuclideanSpace ℝ (Fin 0)) r T
  let I_rk := 𝓘(ℝ, EuclideanSpace ℝ (Fin r)).prod 𝓘(ℝ, (T.HorizSpace × T.CenterSpace) × ℝ)
  let mKProd := MetricSpace.ofRiemannianMetric
    (𝓘(ℝ, EuclideanSpace ℝ (Fin 0)).prod I_rk)
    (EuclideanSpace ℝ (Fin 0) × (EuclideanSpace ℝ (Fin r) × T.Space))
  let mM₀ := MetricSpace.ofRiemannianMetric I_rk (EuclideanSpace ℝ (Fin r) × T.Space)
  have hmM₀ : @IsRiemannianManifold _ _ _ _ _ I_rk (EuclideanSpace ℝ (Fin r) × T.Space) _
      mM₀.toPseudoEMetricSpace _ _ :=
    isRiemannianManifold_prod_ofRiemannianMetric
      (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin r))) (J := 𝓘(ℝ, (T.HorizSpace × T.CenterSpace) × ℝ))
      (M := EuclideanSpace ℝ (Fin r)) (N := T.Space)
  have hproj : @Metric.IsQuasiIsometric
      (EuclideanSpace ℝ (Fin 0) × (EuclideanSpace ℝ (Fin r) × T.Space))
      (EuclideanSpace ℝ (Fin r) × T.Space)
      mKProd.toPseudoMetricSpace mM₀.toPseudoMetricSpace :=
    isQuasiIsometric_compact_prod_snd' (EuclideanSpace ℝ (Fin 0))
      (EuclideanSpace ℝ (Fin r) × T.Space) mM₀ hmM₀
  exact ⟨S, Y, hconn, Δ, hdeg,
    @Metric.IsQuasiIsometric.trans _ _ _ inferInstance mKProd.toPseudoMetricSpace
      mM₀.toPseudoMetricSpace hqi hproj⟩

/-- Non-degenerate (`Nontrivial`) joint-hypothesis satisfiability witness for
`humeMackayTessera_rankOne_separation` on `T = ℍ²_ℝ` (`r = 0`) using the standard Lean axioms
Delone graph from `exists_boundedDegree_graph_quasiIsometric_rankOneProd`. -/
private theorem rankOne_hypotheses_inhabited_realTwo :
    let T := RankOneHyperbolicType.real 2 le_rfl
    ∃ (W : Type) (Y : SimpleGraph W) (_ : Fact Y.Connected) (Δ : ℕ),
      Y.HasMaxDegreeLE Δ ∧
        @Metric.IsQuasiIsometric Y.WithGraphDist (EuclideanSpace ℝ (Fin 0) × T.Space)
          inferInstance (MetricSpace.ofRiemannianMetric
            (𝓘(ℝ, EuclideanSpace ℝ (Fin 0)).prod 𝓘(ℝ, (T.HorizSpace × T.CenterSpace) × ℝ))
            (EuclideanSpace ℝ (Fin 0) × T.Space)).toPseudoMetricSpace :=
  rankOne_hypotheses_inhabited_of (RankOneHyperbolicType.real 2 le_rfl) 0

/-- Non-degenerate (`Nontrivial`) joint-hypothesis satisfiability witness for the
`2 ≤ T.conformalDim` branch of `humeMackayTessera_rankOne_separation` on `T = ℍ²_ℂ` (`Q = 4`)
and `r = 1`. -/
private theorem rankOne_hypotheses_inhabited_complexTwo :
    let T := RankOneHyperbolicType.complex 2 le_rfl
    2 ≤ T.conformalDim ∧
      ∃ (W : Type) (Y : SimpleGraph W) (_ : Fact Y.Connected) (Δ : ℕ),
        Y.HasMaxDegreeLE Δ ∧
          @Metric.IsQuasiIsometric Y.WithGraphDist (EuclideanSpace ℝ (Fin 1) × T.Space)
            inferInstance (MetricSpace.ofRiemannianMetric
              (𝓘(ℝ, EuclideanSpace ℝ (Fin 1)).prod 𝓘(ℝ, (T.HorizSpace × T.CenterSpace) × ℝ))
              (EuclideanSpace ℝ (Fin 1) × T.Space)).toPseudoMetricSpace := by
  intro T
  refine ⟨?_, rankOne_hypotheses_inhabited_of T 1⟩
  dsimp only [T]
  rw [RankOneHyperbolicType.conformalDim_complex]
  norm_num

end Witnesses

end PaperLib.SymmetricSpace
