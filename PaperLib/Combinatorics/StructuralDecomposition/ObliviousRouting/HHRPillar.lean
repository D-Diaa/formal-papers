module

public import PaperLib.Combinatorics.StructuralDecomposition.ObliviousRouting.RackeTransport

import PaperLib.Combinatorics.ObliviousRouting.RackeConstructions
import PaperLib.Combinatorics.StructuralDecomposition.ObliviousRouting.HHRRouting
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Harrelson–Hildrum–Rao Hierarchical Oblivious Routing Theorem

This module proves unconditionally under standard Lean axioms the canonical Harrelson–Hildrum–Rao
(`[HHR03]`) hierarchical oblivious-routing theorem on arbitrary finite connected simple graphs
`G : SimpleGraph V` (`V : Type u`), together with base cases (`|V| ≤ 1` and complete graphs `⊤`
with `2 ≤ |V|`), connectedness necessity, disconnected sharpness counterexamples, and corollaries
for `AdmitsHHRRackeRouting` and nonempty finite `k`-edge-connected simple graphs (`0 < k`).

Connected-cluster invariants and graph-isomorphism transport lemmas under standard Lean axioms
live in `PaperLib.Combinatorics.StructuralDecomposition.ObliviousRouting.RackeTransport`.
The general `2 ≤ |V|` construction (LP flow-cut duality, deterministic `K`-phase region growing,
variational cluster hierarchy, and LCA-local hub-flow assembly) lives in `FlowDuality`,
`RegionGrowing`, `ClusterPartition`, `ClusterDecomp`, `HHRFlows`, and `HHRRouting`.

## Main results

- Unconditional base cases and connectedness sharpness (under standard Lean axioms):
  `PaperLib.SimpleGraph.exists_rackeDecomposition_of_card_le_one`,
  `PaperLib.SimpleGraph.admitsHHRRackeRouting_of_card_le_one`,
  `PaperLib.SimpleGraph.exists_connected_hhr_rackeDecomposition_completeGraph`,
  `PaperLib.SimpleGraph.AdmitsHHRRackeRouting.connected`,
  `PaperLib.SimpleGraph.exists_not_connected_and_forall_not_admitsHHR`.
- Main theorem (proved unconditionally under standard Lean axioms):
  `PaperLib.SimpleGraph.exists_harrelsonHildrumRao_rackeDecomposition`.
- Corollaries:
  `PaperLib.SimpleGraph.exists_admitsHHRRackeRouting`,
  `PaperLib.SimpleGraph.Connected.exists_admitsHHRRackeRouting`,
  `PaperLib.SimpleGraph.exists_admitsHHRRackeRouting_of_isEdgeConnected`,
  `PaperLib.SimpleGraph.IsEdgeConnected.exists_connected_hhr_rackeDecomposition`.

## References

- C. Harrelson, K. Hildrum, and S. Rao, *A polynomial-time tree decomposition to minimize
  congestion*, Proc. 15th Annual ACM Symposium on Parallelism in Algorithms and Architectures
  (SPAA), 2003, pp. 34–43, `doi:10.1145/777412.777419`.
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph Finset Function
open scoped BigOperators

section BaseCasesAndSharpness

/-- Base case (`|V| ≤ 1`): every graph on at most one vertex admits a height-`0`, congestion-`0`,
`(3/4)`-balanced, LCA-local Räcke decomposition with connected induced clusters under standard
Lean axioms. -/
theorem exists_rackeDecomposition_of_card_le_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcard : Fintype.card V ≤ 1) :
    ∃ R : G.RackeDecomposition,
      R.IsRatioBalanced (3 / 4) ∧ R.IsLCALocal ∧ RackeDecomposition.HasConnectedClusters R ∧
      R.height = 0 ∧ R.congestion = 0 := by
  have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hcard
  let routing : G.ObliviousRouting :=
    { flow := fun _ _ _ _ ↦ 0
      isUnitFlow := fun u v ↦ ⟨isGraphFlow_zero G, fun x ↦ by
        simp [flowDiv_def, Subsingleton.elim u v]⟩
      flow_self := fun _ ↦ rfl
      flow_swap := fun _ _ ↦ by ext; simp }
  let R : G.RackeDecomposition :=
    { clusters := Finset.univ.image fun v : V ↦ ({v} : Finset V)
      nonempty_of_mem := fun C hC ↦ by
        rcases Finset.mem_image.mp hC with ⟨v, -, rfl⟩
        exact Finset.singleton_nonempty v
      univ_mem := fun ⟨v, _⟩ ↦ Finset.mem_image.mpr ⟨v, Finset.mem_univ v, by
        ext w; simp [Subsingleton.elim w v]⟩
      singleton_mem := fun v ↦ Finset.mem_image_of_mem _ (Finset.mem_univ v)
      laminar := fun C₁ h₁ C₂ h₂ ↦ by
        rcases Finset.mem_image.mp h₁ with ⟨u, -, rfl⟩
        rcases Finset.mem_image.mp h₂ with ⟨v, -, rfl⟩
        rw [Subsingleton.elim u v]
        exact Or.inr (Or.inl Subset.rfl)
      routing := routing
      congestion := 0
      congestion_nonneg := le_rfl
      edgeLoad_le := fun D L _ _ _ x y ↦ by
        simp [ObliviousRouting.edgeLoad_def, routing] }
  have hno_ssub : ∀ C₁ ∈ R.clusters, ∀ C₂ ∈ R.clusters, ¬(C₁ ⊂ C₂) := by
    intro C₁ h₁ C₂ h₂ hlt
    rcases Finset.mem_image.mp h₁ with ⟨u, -, rfl⟩
    rcases Finset.mem_image.mp h₂ with ⟨v, -, rfl⟩
    rw [Subsingleton.elim u v] at hlt
    exact hlt.ne rfl
  refine ⟨R, fun C₁ h₁ C₂ h₂ hlt ↦ (hno_ssub C₁ h₁ C₂ h₂ hlt).elim,
    fun _ _ _ _ hne ↦ (hne rfl).elim, fun S hS ↦ ?_, ?_, rfl⟩
  · rcases Finset.mem_image.mp hS with ⟨v, -, rfl⟩
    have : Nonempty ({v} : Finset V) := ⟨⟨v, Finset.mem_singleton_self v⟩⟩
    exact ⟨fun a b ↦ by rw [Subsingleton.elim a b]⟩
  · refine Nat.eq_zero_of_le_zero (Finset.sup_le fun C hC ↦ ?_)
    rw [_root_.SimpleGraph.RackeDecomposition.clusterDepth_def, Nat.le_zero,
      Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun A hA ↦ hno_ssub C hC A hA

/-- Base case (`|V| ≤ 1`): every graph on at most one vertex satisfies `AdmitsHHRRackeRouting C`
for every positive constant `C > 0` under standard Lean axioms. -/
theorem admitsHHRRackeRouting_of_card_le_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcard : Fintype.card V ≤ 1) {C : ℝ} (hC : 0 < C) :
    G.AdmitsHHRRackeRouting C := by
  obtain ⟨R, hbal, hloc, -, hh, hcong⟩ := exists_rackeDecomposition_of_card_le_one G hcard
  have hlog1 : 0 ≤ Real.log ((Fintype.card V : ℝ) + 2) :=
    Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card V)])
  have hlog2 : 0 ≤ Real.log (Real.log ((Fintype.card V : ℝ) + 2) + 2) :=
    Real.log_nonneg (by linarith)
  exact ⟨hC, R, hbal, hloc, by rw [hh, Nat.cast_zero]; exact mul_nonneg hC.le hlog1,
    by rw [hcong]; exact mul_nonneg (mul_nonneg hC.le (sq_nonneg _)) hlog2⟩

/-- Complete-graph base case (`2 ≤ |V|`): the flat Valiant decomposition of `⊤ : SimpleGraph V`
gives an unconditional connected-cluster, `(3/4)`-ratio-balanced, LCA-local HHR Räcke
decomposition with constant `2` under standard Lean axioms. -/
theorem exists_connected_hhr_rackeDecomposition_completeGraph {V : Type*} [Fintype V]
    [DecidableEq V] (hcard : 2 ≤ Fintype.card V) :
    ∃ R : (⊤ : SimpleGraph V).RackeDecomposition,
      R.IsRatioBalanced (3 / 4) ∧ R.IsLCALocal ∧ RackeDecomposition.HasConnectedClusters R ∧
      (R.height : ℝ) ≤ 2 * Real.log ((Fintype.card V : ℝ) + 2) ∧
      R.congestion ≤ 2 * (Real.log ((Fintype.card V : ℝ) + 2)) ^ 2 *
        Real.log (Real.log ((Fintype.card V : ℝ) + 2) + 2) := by
  have hlog1 : 1 ≤ Real.log ((Fintype.card V : ℝ) + 2) := by
    have : (2 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_le.mpr hcard
    exact (Real.log_exp 1).symm.le.trans
      (Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9]))
  refine ⟨completeGraphRackeDecomposition hcard,
    completeGraphRackeDecomposition_isRatioBalanced hcard,
    completeGraphRackeDecomposition_isLCALocal hcard,
    completeGraphRackeDecomposition_hasConnectedClusters hcard, ?_, ?_⟩
  · rw [completeGraphRackeDecomposition_height hcard, Nat.cast_one]
    linarith [hlog1]
  · rw [completeGraphRackeDecomposition_congestion hcard]
    have hlog2 : 1 ≤ Real.log (Real.log ((Fintype.card V : ℝ) + 2) + 2) :=
      (Real.log_exp 1).symm.le.trans
        (Real.log_le_log (Real.exp_pos 1) (by linarith [hlog1, Real.exp_one_lt_d9]))
    have hsq : (1 : ℝ) ≤ (Real.log ((Fintype.card V : ℝ) + 2)) ^ 2 := by nlinarith [hlog1]
    nlinarith [hsq, hlog2]

/-- Necessity of connectedness: every nonempty finite graph satisfying `AdmitsHHRRackeRouting C` is
connected. -/
theorem AdmitsHHRRackeRouting.connected {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {C : ℝ} (hG : G.AdmitsHHRRackeRouting C) :
    G.Connected :=
  let ⟨_, R, _, _, _, _⟩ := hG
  R.routing.connected

/-- Hypothesis-sharpness counterexample: `⊥ : SimpleGraph (Fin 2)` is disconnected and fails to
satisfy `AdmitsHHRRackeRouting C` for every constant `C : ℝ`. -/
theorem exists_not_connected_and_forall_not_admitsHHR :
    ∃ (G : SimpleGraph (Fin 2)) (_ : DecidableRel G.Adj),
      ¬G.Connected ∧ ∀ C : ℝ, ¬G.AdmitsHHRRackeRouting C :=
  ⟨⊥, inferInstance, fun hconn ↦ by
      obtain ⟨w⟩ := hconn.preconnected 0 1
      cases w with | cons hadj _ => exact hadj,
    not_admitsHHRRackeRouting_bot_fin_two⟩

end BaseCasesAndSharpness

section HHRPillar

universe u

/-- **Harrelson–Hildrum–Rao Hierarchical Oblivious Routing Theorem**
(Harrelson, Hildrum, and Rao 2003, *Proc. 15th ACM Symp. Parallelism in Algorithms and
Architectures (SPAA)*, pp. 34–43): there exists a universal constant `C > 0` (uniform across all
universes `u`) such that every finite connected simple graph `G : SimpleGraph V` (`V : Type u`)
admits a `(3/4)`-ratio-balanced, LCA-local Räcke decomposition `R` whose clusters induce connected
subgraphs of `G`, of height at most `C log(|V| + 2)` and congestion at most
`C (log(|V| + 2))^2 log(log(|V| + 2) + 2)`. -/
theorem exists_harrelsonHildrumRao_rackeDecomposition :
    ∃ C : ℝ, 0 < C ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        G.Connected →
          ∃ R : G.RackeDecomposition,
            R.IsRatioBalanced (3 / 4) ∧ R.IsLCALocal ∧
            RackeDecomposition.HasConnectedClusters R ∧
            (R.height : ℝ) ≤ C * Real.log ((Fintype.card V : ℝ) + 2) ∧
            R.congestion ≤ C * (Real.log ((Fintype.card V : ℝ) + 2)) ^ 2 *
              Real.log (Real.log ((Fintype.card V : ℝ) + 2) + 2) := by
  refine ⟨20736000, by norm_num, fun {V} _ _ G _ hconn ↦ ?_⟩
  rcases le_or_gt (Fintype.card V) 1 with hle | hgt
  · obtain ⟨R, hbal, hloc, hcl, hh, hcong⟩ := exists_rackeDecomposition_of_card_le_one G hle
    have hlog1 : 0 ≤ Real.log ((Fintype.card V : ℝ) + 2) :=
      Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card V)])
    have hlog2 : 0 ≤ Real.log (Real.log ((Fintype.card V : ℝ) + 2) + 2) :=
      Real.log_nonneg (by linarith)
    exact ⟨R, hbal, hloc, hcl,
      by rw [hh, Nat.cast_zero]; exact mul_nonneg (by norm_num) hlog1,
      by rw [hcong]; exact mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hlog2⟩
  · obtain ⟨R, hbal, hloc, hcl, hh, hcong⟩ :=
      exists_hhr_rackeDecomposition_of_two_le G hconn hgt
    have hlog1 : 0 ≤ Real.log ((Fintype.card V : ℝ) + 2) :=
      Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card V)])
    exact ⟨R, hbal, hloc, hcl, by linarith, hcong⟩

/-- Uniform universe-polymorphic `AdmitsHHRRackeRouting` existence theorem for all finite
connected simple graphs. -/
theorem exists_admitsHHRRackeRouting :
    ∃ C : ℝ, 0 < C ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        G.Connected → G.AdmitsHHRRackeRouting C := by
  obtain ⟨C, hC, hHHR⟩ := exists_harrelsonHildrumRao_rackeDecomposition.{u}
  refine ⟨C, hC, fun {_} _ _ G _ hconn ↦ ?_⟩
  obtain ⟨R, hbal, hloc, -, hh, hcong⟩ := hHHR G hconn
  exact ⟨hC, R, hbal, hloc, hh, hcong⟩

/-- Per-graph `AdmitsHHRRackeRouting` corollary for any finite connected simple graph `G`. -/
theorem Connected.exists_admitsHHRRackeRouting {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) :
    ∃ C : ℝ, G.AdmitsHHRRackeRouting C := by
  obtain ⟨C, -, hHHR⟩ := PaperLib.SimpleGraph.exists_admitsHHRRackeRouting.{u}
  exact ⟨C, hHHR G hconn⟩

private lemma connected_of_isEdgeConnected_pos {V : Type*} [Finite V] [Nonempty V]
    {G : SimpleGraph V} {k : ℕ} (hk : 0 < k) (hconn : G.IsEdgeConnected k) :
    G.Connected := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have h1 : G.IsEdgeConnected (1 : ℕ) := by
    rw [isEdgeConnected_iff_forall_card_edgeBoundaryFinset] at hconn ⊢
    exact fun S hS hSc ↦ hk.trans_le (hconn S hS hSc)
  exact ⟨isEdgeConnected_one.mp h1⟩

/-- Every nonempty finite `k`-edge-connected simple graph (`0 < k`) satisfies
`AdmitsHHRRackeRouting` with a single universal constant `C > 0`. -/
theorem exists_admitsHHRRackeRouting_of_isEdgeConnected :
    ∃ C : ℝ, 0 < C ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V]
        (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ},
        0 < k → G.IsEdgeConnected k → G.AdmitsHHRRackeRouting C := by
  obtain ⟨C, hC, hHHR⟩ := exists_admitsHHRRackeRouting.{u}
  refine ⟨C, hC, ?_⟩
  intro _ _ _ _ G _ _ hk hconn
  exact hHHR G (connected_of_isEdgeConnected_pos hk hconn)

/-- Per-graph connected-cluster HHR Räcke decomposition for any nonempty finite
`k`-edge-connected simple graph (`0 < k`). -/
theorem IsEdgeConnected.exists_connected_hhr_rackeDecomposition {V : Type u} [Fintype V]
    [DecidableEq V] [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hk : 0 < k)
    (hconn : G.IsEdgeConnected k) :
    ∃ (C : ℝ) (R : G.RackeDecomposition),
      0 < C ∧ R.IsRatioBalanced (3 / 4) ∧ R.IsLCALocal ∧
      RackeDecomposition.HasConnectedClusters R ∧
      (R.height : ℝ) ≤ C * Real.log ((Fintype.card V : ℝ) + 2) ∧
      R.congestion ≤ C * (Real.log ((Fintype.card V : ℝ) + 2)) ^ 2 *
        Real.log (Real.log ((Fintype.card V : ℝ) + 2) + 2) := by
  obtain ⟨C, hC, hHHR⟩ := exists_harrelsonHildrumRao_rackeDecomposition.{u}
  obtain ⟨R, hbal, hloc, hcl, hh, hcong⟩ :=
    hHHR G (connected_of_isEdgeConnected_pos hk hconn)
  exact ⟨C, R, hC, hbal, hloc, hcl, hh, hcong⟩

end HHRPillar

end PaperLib.SimpleGraph
