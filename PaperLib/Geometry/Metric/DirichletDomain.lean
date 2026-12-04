/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.BandoMabuchi.BishopGromov
public import PaperLib.GroupTheory.AsymptoticRigidity.MetricMargulis.Theorem
public import PaperLib.Topology.Algebra.OrbitSpaceCompact.OrbitalMetric
public import TauCeti.MeasureTheory.Group.DirichletDomain.Faces
public import TauCeti.Topology.MetricSpace.Length

import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.NumberTheory.Real.Irrational

/-!
# Dirichlet Fundamental Domains, Measure-Doubling Packing, and Nilpotency

Extends Layer 2 (`TauCeti.dirichletDomain`, `TauCeti.dirichletCompetitors`, `TauCeti.dirichletFace`)
and `MeasureTheory.fundamentalInterior` / `MeasureTheory.fundamentalFrontier` with:

- Bridges between `TauCeti.dirichletDomain` and `PaperLib.MulAction.orbitDist`, plus
  `ProperSpace`-free covering, local finiteness, openness of `MeasureTheory.fundamentalInterior`,
  topological frontier inclusion, and `MeasureTheory.IsFundamentalDomain` under
  `MulAction.IsMetricallyProperAction`.
- Dirichlet diameter bounds, `Metric.dirichletGenSet`, Milnor–Švarc geodesic generation, ball
  sandwiches, and measure-ratio Cayley growth bounds.
- Under standard Lean axioms, local volume-doubling packing bridge to
  `Metric.HasBoundedFourOnePacking` and the
  generalized metric Margulis lemma.
- Scale-invariant `TauCeti.Manifold.modelBallVolume` small-curvature virtual nilpotency criteria
  via `Group.breuillardGreenTaoBoundedScaleGrowth`, plus `[Nontrivial]` witnesses.

## Main declarations

- **Tiling & Orbital Distance**: `Metric.mem_dirichletDomain_iff_orbitDist_eq`,
  `Metric.orbitDist_eq_dist_of_mem_dirichletDomain`,
  `Metric.mem_fundamentalInterior_dirichletDomain_iff`,
  `Metric.fundamentalFrontier_dirichletDomain_eq_biUnion_dirichletFace`,
  `Metric.dirichletDomain_inter_smul_subset_fundamentalFrontier`,
  `Metric.finite_dirichletCompetitors_of_isMetricallyProperAction`,
  `Metric.exists_smul_mem_dirichletDomain_of_isMetricallyProperAction`,
  `Metric.iUnion_smul_dirichletDomain_of_isMetricallyProperAction`,
  `Metric.locallyFinite_smul_dirichletDomain_of_isMetricallyProperAction`,
  `Metric.isOpen_fundamentalInterior_dirichletDomain_of_isMetricallyProperAction`,
  `Metric.frontier_dirichletDomain_subset_fundamentalFrontier`,
  `Metric.isFundamentalDomain_dirichletDomain_of_isMetricallyProperAction`.
- **Generating Set, Ball Sandwich & Cayley Growth**: `Metric.diam_dirichletDomain_le`,
  `Metric.dirichletGenSet`, `Metric.dirichletGenSet_def`, `Metric.mem_dirichletGenSet_iff`,
  `Metric.dirichletGenSet_eq_orbitReturnSet`, `Metric.one_mem_dirichletGenSet`,
  `Metric.inv_dirichletGenSet`, `Metric.finite_dirichletGenSet`,
  `Metric.closedBall_mul_subset_pow_dirichletGenSet_smul`,
  `Metric.isFiniteSymmGenSet_dirichletGenSet`, `Metric.pow_dirichletGenSet_smul_subset_closedBall`,
  `Metric.measure_dirichletDomain_eq_fundamentalInterior`,
  `Metric.measure_finset_smul_fundamentalInterior_dirichletDomain`,
  `Metric.ncard_pow_dirichletGenSet_mul_measure_ball_le`,
  `Metric.ncard_pow_dirichletGenSet_mul_toReal_measure_ball_le`,
  `Metric.ncard_pow_dirichletGenSet_le_div_measure`,
  `Metric.ncard_pow_dirichletGenSet_le_div_fundamentalInterior`.
- **Volume-Doubling Packing & Model-Volume Nilpotency**:
  `Metric.hasBoundedFourOnePacking_of_measure_ball_le`,
  `Metric.hasBoundedFourOnePacking_of_toReal_measure_ball_le`,
  `Metric.isVirtuallyNilpotent_almostStabilizer_of_measure_ball_le`,
  `Metric.modelBallVolume_mul_of_nonpos`, `Metric.modelBallVolume_zero_curvature_eq_mul`,
  `Metric.modelBallVolume_zero_le_of_nonpos`, `Metric.modelBallVolume_neg_le_mul_zero`,
  `Metric.isVirtuallyNilpotent_of_modelBallVolume_cayley_growth`,
  `Metric.isVirtuallyNilpotent_of_modelBallVolume_cayley_growth_one`,
  `Metric.isVirtuallyNilpotent_of_dirichletDomain_modelBallVolume_le`.
- **Witnesses**: `Metric.exists_dirichletDomain_int_real`,
  `Metric.hasBoundedFourOnePacking_real_of_volume`,
  `Metric.exists_not_open_fundamentalInterior_rat_real`,
  `Metric.exists_gt_modelBallVolume_cayley_growth_freeGroup_fin_two`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Pointwise Topology

namespace Metric

/-! ### Orbital Distance and Metrically Proper Dirichlet Tiling -/

section DirichletTiling

variable {Γ X : Type*} [Group Γ] [PseudoMetricSpace X] [MulAction Γ X] [IsIsometricSMul Γ X]

/-- A point $p \in X$ lies in `TauCeti.dirichletDomain Γ x₀` if and only if
`PaperLib.MulAction.orbitDist Γ [x₀] [p] = dist x₀ p`. -/
theorem mem_dirichletDomain_iff_orbitDist_eq {x₀ p : X} :
    p ∈ TauCeti.dirichletDomain Γ x₀ ↔
      PaperLib.MulAction.orbitDist Γ (Quotient.mk (MulAction.orbitRel Γ X) x₀)
        (Quotient.mk (MulAction.orbitRel Γ X) p) = dist x₀ p := by
  refine ⟨fun hp ↦ le_antisymm (PaperLib.MulAction.orbitDist_mk_le_dist x₀ p) ?_,
    fun heq ↦ TauCeti.mem_dirichletDomain.mpr fun γ ↦ ?_⟩
  · rw [PaperLib.MulAction.orbitDist_mk]
    refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨γ, rfl⟩
    dsimp only
    rw [dist_comm, dist_comm (γ • x₀) p]
    exact TauCeti.mem_dirichletDomain.mp hp γ
  · rw [dist_comm, dist_comm p (γ • x₀), ← heq]
    exact PaperLib.MulAction.orbitDist_mk_le_dist_smul γ x₀ p

/-- On `TauCeti.dirichletDomain Γ x₀`, `PaperLib.MulAction.orbitDist Γ [x₀] [p] = dist x₀ p`. -/
theorem orbitDist_eq_dist_of_mem_dirichletDomain {x₀ p : X}
    (hp : p ∈ TauCeti.dirichletDomain Γ x₀) :
    PaperLib.MulAction.orbitDist Γ (Quotient.mk (MulAction.orbitRel Γ X) x₀)
      (Quotient.mk (MulAction.orbitRel Γ X) p) = dist x₀ p :=
  mem_dirichletDomain_iff_orbitDist_eq.mp hp

/-- Membership characterization for
`MeasureTheory.fundamentalInterior Γ (TauCeti.dirichletDomain Γ x₀)` via strict distance dominance
over every nontrivial translate $\gamma \cdot x_0$ ($\gamma \ne 1$). -/
theorem mem_fundamentalInterior_dirichletDomain_iff {x₀ p : X} :
    p ∈ MeasureTheory.fundamentalInterior Γ (TauCeti.dirichletDomain Γ x₀) ↔
      ∀ γ : Γ, γ ≠ 1 → dist p x₀ < dist p (γ • x₀) := by
  rw [MeasureTheory.mem_fundamentalInterior]
  refine ⟨fun ⟨hpD, hp⟩ γ hγ ↦ ?_, fun hp ↦ ?_⟩
  · refine lt_of_le_of_ne (TauCeti.mem_dirichletDomain.mp hpD γ) fun heq ↦ hp γ hγ ?_
    rw [TauCeti.smul_dirichletDomain]
    exact (TauCeti.mem_dirichletDomain_smul_iff hpD γ).mpr heq
  · have hpD : p ∈ TauCeti.dirichletDomain Γ x₀ := TauCeti.mem_dirichletDomain.mpr fun γ ↦ by
      rcases eq_or_ne γ 1 with rfl | hγ <;> [simp; exact (hp γ hγ).le]
    refine ⟨hpD, fun γ hγ hmem ↦ ?_⟩
    rw [TauCeti.smul_dirichletDomain] at hmem
    exact (hp γ hγ).ne ((TauCeti.mem_dirichletDomain_smul_iff hpD γ).mp hmem)

/-- The fundamental frontier of `TauCeti.dirichletDomain Γ x₀` is the union of its nontrivial
`TauCeti.dirichletFace` equality faces. -/
theorem fundamentalFrontier_dirichletDomain_eq_biUnion_dirichletFace (x₀ : X) :
    MeasureTheory.fundamentalFrontier Γ (TauCeti.dirichletDomain Γ x₀) =
      ⋃ (γ : Γ) (_ : γ ≠ 1), TauCeti.dirichletFace x₀ γ := by
  ext p
  simp only [MeasureTheory.mem_fundamentalFrontier, Set.mem_iUnion, exists_prop,
    TauCeti.dirichletFace_eq_inter_smul, Set.mem_inter_iff]
  exact ⟨fun ⟨hp, γ, hγ, hgp⟩ ↦ ⟨γ, hγ, hp, hgp⟩, fun ⟨γ, hγ, hp, hgp⟩ ↦ ⟨hp, γ, hγ, hgp⟩⟩

/-- For $\gamma \ne 1$, the overlap $D \cap (\gamma \cdot D)$ lies in
`MeasureTheory.fundamentalFrontier Γ (TauCeti.dirichletDomain Γ x₀)`. -/
theorem dirichletDomain_inter_smul_subset_fundamentalFrontier (x₀ : X) {γ : Γ} (hγ : γ ≠ 1) :
    TauCeti.dirichletDomain Γ x₀ ∩ γ • TauCeti.dirichletDomain Γ x₀ ⊆
      MeasureTheory.fundamentalFrontier Γ (TauCeti.dirichletDomain Γ x₀) := by
  rw [fundamentalFrontier_dirichletDomain_eq_biUnion_dirichletFace,
    ← TauCeti.dirichletFace_eq_inter_smul]
  exact fun _ hp ↦ Set.mem_iUnion₂.mpr ⟨γ, hγ, hp⟩

section ProperAction

variable (hprop : MulAction.IsMetricallyProperAction Γ X)
include hprop

omit [IsIsometricSMul Γ X] in
/-- Under `MulAction.IsMetricallyProperAction Γ X`, `TauCeti.dirichletCompetitors Γ x₀ K` is
finite for every bounded set $K \subseteq X$, without assuming `ProperSpace X`. -/
theorem finite_dirichletCompetitors_of_isMetricallyProperAction (x₀ : X) {K : Set X}
    (hK : Bornology.IsBounded K) : (TauCeti.dirichletCompetitors Γ x₀ K).Finite := by
  obtain ⟨r, hr⟩ := hK.subset_closedBall x₀
  refine (hprop.finite_orbitReturnSet x₀ (2 * r)).subset fun g hg ↦ ?_
  obtain ⟨q, hqK, hqg⟩ := TauCeti.mem_dirichletCompetitors.mp hg
  rw [MulAction.mem_orbitReturnSet_iff]
  linarith [dist_triangle (g • x₀) q x₀, dist_comm (g • x₀) q, Metric.mem_closedBall.mp (hr hqK)]

/-- **Every orbit meets the Dirichlet domain** under `MulAction.IsMetricallyProperAction Γ X`,
without assuming `ProperSpace X`. -/
theorem exists_smul_mem_dirichletDomain_of_isMetricallyProperAction (x₀ p : X) :
    ∃ γ : Γ, γ • p ∈ TauCeti.dirichletDomain Γ x₀ := by
  classical
  set S := TauCeti.dirichletCompetitors Γ x₀ {p}
  have hSfin : S.Finite :=
    finite_dirichletCompetitors_of_isMetricallyProperAction hprop x₀ Bornology.isBounded_singleton
  have h1 : (1 : Γ) ∈ hSfin.toFinset :=
    hSfin.mem_toFinset.mpr (TauCeti.mem_dirichletCompetitors.mpr ⟨p, Set.mem_singleton p, by simp⟩)
  obtain ⟨γ₀, _, hγ₀_min⟩ :=
    Finset.exists_min_image hSfin.toFinset (fun γ : Γ ↦ dist p (γ • x₀)) ⟨1, h1⟩
  refine ⟨γ₀⁻¹, TauCeti.mem_dirichletDomain.mpr fun δ ↦ ?_⟩
  rw [← dist_smul γ₀ (γ₀⁻¹ • p) x₀, ← dist_smul γ₀ (γ₀⁻¹ • p) (δ • x₀), smul_inv_smul,
    ← mul_smul]
  by_cases hγ : γ₀ * δ ∈ S
  · exact hγ₀_min (γ₀ * δ) (hSfin.mem_toFinset.mpr hγ)
  · have hlt : dist p x₀ < dist p ((γ₀ * δ) • x₀) := lt_of_not_ge fun hle ↦
      hγ (TauCeti.mem_dirichletCompetitors.mpr ⟨p, Set.mem_singleton p, hle⟩)
    exact (hγ₀_min 1 h1).trans (by simpa using hlt.le)

/-- **Covering property** under `MulAction.IsMetricallyProperAction Γ X`, without
`ProperSpace X`. -/
theorem iUnion_smul_dirichletDomain_of_isMetricallyProperAction (x₀ : X) :
    ⋃ γ : Γ, γ • TauCeti.dirichletDomain Γ x₀ = Set.univ := by
  refine Set.eq_univ_of_forall fun p ↦ Set.mem_iUnion.mpr ?_
  obtain ⟨γ, hγ⟩ := exists_smul_mem_dirichletDomain_of_isMetricallyProperAction hprop x₀ p
  exact ⟨γ⁻¹, by rwa [Set.mem_smul_set_iff_inv_smul_mem, inv_inv]⟩

/-- **Local finiteness** of translates of `TauCeti.dirichletDomain Γ x₀` under
`MulAction.IsMetricallyProperAction Γ X`, without assuming `ProperSpace X`. -/
theorem locallyFinite_smul_dirichletDomain_of_isMetricallyProperAction (x₀ : X) :
    LocallyFinite fun γ : Γ ↦ γ • TauCeti.dirichletDomain Γ x₀ := fun z ↦ by
  refine ⟨Metric.ball z 1, Metric.ball_mem_nhds z one_pos,
    (finite_dirichletCompetitors_of_isMetricallyProperAction hprop x₀
      (Metric.isBounded_ball (x := z) (r := 1))).subset ?_⟩
  rintro γ ⟨_, ⟨x, hx, rfl⟩, hxz⟩
  refine TauCeti.mem_dirichletCompetitors.mpr ⟨γ • x, hxz, ?_⟩
  rw [dist_smul]
  exact TauCeti.dist_le_dist_smul_of_mem_dirichletDomain hx γ

/-- Under `MulAction.IsMetricallyProperAction Γ X`,
`MeasureTheory.fundamentalInterior Γ (TauCeti.dirichletDomain Γ x₀)` is open in $X$. -/
theorem isOpen_fundamentalInterior_dirichletDomain_of_isMetricallyProperAction (x₀ : X) :
    IsOpen (MeasureTheory.fundamentalInterior Γ (TauCeti.dirichletDomain Γ x₀)) := by
  classical
  rw [Metric.isOpen_iff]
  intro p hp
  rw [mem_fundamentalInterior_dirichletDomain_iff] at hp
  let B : Set Γ := TauCeti.dirichletCompetitors Γ x₀ (Metric.ball p 1)
  have hBfin : B.Finite :=
    finite_dirichletCompetitors_of_isMetricallyProperAction hprop x₀ Metric.isBounded_ball
  let B' : Finset Γ := hBfin.toFinset.erase 1
  have hout : ∀ γ ∉ B, ∀ q ∈ Metric.ball p 1, dist q x₀ < dist q (γ • x₀) := fun γ hγ q hq ↦
    lt_of_not_ge fun hle ↦ hγ (TauCeti.mem_dirichletCompetitors.mpr ⟨q, hq, hle⟩)
  by_cases hne : B'.Nonempty
  · let gap : Γ → ℝ := fun γ ↦ (dist p (γ • x₀) - dist p x₀) / 2
    let m : ℝ := B'.inf' hne gap
    have hm_pos : 0 < m := (Finset.lt_inf'_iff hne).mpr fun γ hγ ↦
      half_pos (sub_pos.mpr (hp γ (Finset.mem_erase.mp hγ).1))
    refine ⟨min 1 m, lt_min zero_lt_one hm_pos, fun q hq ↦
      mem_fundamentalInterior_dirichletDomain_iff.mpr fun γ hγ ↦ ?_⟩
    have hq1 : q ∈ Metric.ball p 1 := Metric.ball_subset_ball (min_le_left 1 m) hq
    by_cases hγB : γ ∈ B
    · have hm_le : m ≤ gap γ :=
        Finset.inf'_le gap (Finset.mem_erase.mpr ⟨hγ, hBfin.mem_toFinset.mpr hγB⟩)
      have hqp : dist q p < m := (Metric.mem_ball.mp hq).trans_le (min_le_right 1 m)
      dsimp only [gap] at hm_le
      linarith [dist_triangle q p x₀, dist_triangle p q (γ • x₀), dist_comm p q]
    · exact hout γ hγB q hq1
  · refine ⟨1, zero_lt_one, fun q hq ↦ mem_fundamentalInterior_dirichletDomain_iff.mpr ?_⟩
    exact fun γ hγ ↦ hout γ (fun hm ↦ hne ⟨γ, Finset.mem_erase.mpr ⟨hγ, hBfin.mem_toFinset.mpr hm⟩⟩)
      q hq

/-- The topological frontier of `TauCeti.dirichletDomain Γ x₀` is contained in
`MeasureTheory.fundamentalFrontier Γ (TauCeti.dirichletDomain Γ x₀)`. -/
theorem frontier_dirichletDomain_subset_fundamentalFrontier (x₀ : X) :
    frontier (TauCeti.dirichletDomain Γ x₀) ⊆
      MeasureTheory.fundamentalFrontier Γ (TauCeti.dirichletDomain Γ x₀) := by
  rw [(TauCeti.isClosed_dirichletDomain Γ x₀).frontier_eq,
    ← MeasureTheory.sdiff_fundamentalInterior]
  exact Set.sdiff_subset_sdiff_right
    (interior_maximal MeasureTheory.fundamentalInterior_subset
      (isOpen_fundamentalInterior_dirichletDomain_of_isMetricallyProperAction hprop x₀))

/-- Under `MulAction.IsMetricallyProperAction Γ X`, `[OpensMeasurableSpace X]`, and
`[SMulInvariantMeasure Γ X μ]`, if
`MeasureTheory.fundamentalFrontier Γ (TauCeti.dirichletDomain Γ x₀)` has measure zero, then
`TauCeti.dirichletDomain Γ x₀` is a `MeasureTheory.IsFundamentalDomain` for $\mu$. -/
theorem isFundamentalDomain_dirichletDomain_of_isMetricallyProperAction [MeasurableSpace X]
    [OpensMeasurableSpace X] (μ : MeasureTheory.Measure X) [SMulInvariantMeasure Γ X μ] (x₀ : X)
    (hbdd : μ (MeasureTheory.fundamentalFrontier Γ (TauCeti.dirichletDomain Γ x₀)) = 0) :
    MeasureTheory.IsFundamentalDomain Γ (TauCeti.dirichletDomain Γ x₀) μ where
  nullMeasurableSet := (TauCeti.measurableSet_dirichletDomain Γ x₀).nullMeasurableSet
  ae_covers := Eventually.of_forall
    (exists_smul_mem_dirichletDomain_of_isMetricallyProperAction hprop x₀)
  aedisjoint γ₁ γ₂ hne := by
    rw [Function.onFun, MeasureTheory.AEDisjoint]
    have hsub : γ₁ • TauCeti.dirichletDomain Γ x₀ ∩ γ₂ • TauCeti.dirichletDomain Γ x₀ ⊆
        γ₁ • MeasureTheory.fundamentalFrontier Γ (TauCeti.dirichletDomain Γ x₀) := by
      intro p ⟨hp1, hp2⟩
      refine ⟨γ₁⁻¹ • p, ?_, smul_inv_smul γ₁ p⟩
      apply dirichletDomain_inter_smul_subset_fundamentalFrontier x₀ (γ := γ₁⁻¹ * γ₂)
        (fun heq ↦ hne (inv_mul_eq_one.mp heq))
      refine ⟨Set.mem_smul_set_iff_inv_smul_mem.mp hp1, ?_⟩
      rw [Set.mem_smul_set_iff_inv_smul_mem, mul_inv_rev, inv_inv, mul_smul, smul_inv_smul]
      exact Set.mem_smul_set_iff_inv_smul_mem.mp hp2
    exact measure_mono_null hsub (by simpa [MeasureTheory.measure_smul] using hbdd)

end ProperAction

end DirichletTiling

/-! ### Diameter, Geodesic Generation, Ball Sandwich, and Measure-Ratio Cayley Growth -/

section DirichletGenSetAndSandwich

section Diameter

/-- If every point of `TauCeti.dirichletDomain Γ x₀` is at distance at most $D$ from $x_0$, then
the diameter of `TauCeti.dirichletDomain Γ x₀` is at most $2 D$. -/
theorem diam_dirichletDomain_le {Γ X : Type*} [PseudoMetricSpace X] [SMul Γ X] {x₀ : X} {D : ℝ}
    (hD : 0 ≤ D) (hbound : ∀ p ∈ TauCeti.dirichletDomain Γ x₀, dist p x₀ ≤ D) :
    Metric.diam (TauCeti.dirichletDomain Γ x₀) ≤ 2 * D := by
  refine Metric.diam_le_of_forall_dist_le (by positivity) fun p hp q hq ↦ ?_
  calc dist p q ≤ dist p x₀ + dist q x₀ := dist_comm x₀ q ▸ dist_triangle p x₀ q
    _ ≤ 2 * D := by linarith [hbound p hp, hbound q hq]

end Diameter

section GenSetDefs

/-- The **Dirichlet generating set** $S(\Gamma, x_0, D) = \{\gamma \in \Gamma :
d(\gamma \cdot x_0, x_0) \le 3 D\}$ associated to a Dirichlet domain of radius at most $D$. -/
def dirichletGenSet (Γ : Type*) {X : Type*} [PseudoMetricSpace X] [SMul Γ X] (x₀ : X)
    (D : ℝ) : Set Γ :=
  {γ : Γ | dist (γ • x₀) x₀ ≤ 3 * D}

/-- Definitional unfolding of `Metric.dirichletGenSet`. -/
theorem dirichletGenSet_def (Γ : Type*) {X : Type*} [PseudoMetricSpace X] [SMul Γ X] (x₀ : X)
    (D : ℝ) : dirichletGenSet Γ x₀ D = {γ : Γ | dist (γ • x₀) x₀ ≤ 3 * D} := rfl

/-- Membership characterization for `Metric.dirichletGenSet`. -/
@[simp, grind =]
theorem mem_dirichletGenSet_iff {Γ X : Type*} [PseudoMetricSpace X] [SMul Γ X] {x₀ : X}
    {D : ℝ} {γ : Γ} : γ ∈ dirichletGenSet Γ x₀ D ↔ dist (γ • x₀) x₀ ≤ 3 * D := Iff.rfl

/-- `Metric.dirichletGenSet Γ x₀ D` equals `MulAction.orbitReturnSet Γ x₀ (3 * D)`. -/
theorem dirichletGenSet_eq_orbitReturnSet (Γ : Type*) {X : Type*} [PseudoMetricSpace X]
    [SMul Γ X] (x₀ : X) (D : ℝ) :
    dirichletGenSet Γ x₀ D = MulAction.orbitReturnSet Γ x₀ (3 * D) := rfl

/-- For $D \ge 0$, $1 \in \mathrm{dirichletGenSet}\ \Gamma\ x_0\ D$. -/
theorem one_mem_dirichletGenSet {Γ X : Type*} [Monoid Γ] [PseudoMetricSpace X] [MulAction Γ X]
    (x₀ : X) {D : ℝ} (hD : 0 ≤ D) : (1 : Γ) ∈ dirichletGenSet Γ x₀ D :=
  MulAction.one_mem_orbitReturnSet (by positivity) x₀

/-- Under an isometric group action, `Metric.dirichletGenSet Γ x₀ D` is symmetric. -/
@[simp, grind =]
theorem inv_dirichletGenSet {Γ X : Type*} [Group Γ] [PseudoMetricSpace X] [MulAction Γ X]
    [IsIsometricSMul Γ X] (x₀ : X) (D : ℝ) :
    (dirichletGenSet Γ x₀ D)⁻¹ = dirichletGenSet Γ x₀ D :=
  MulAction.inv_orbitReturnSet x₀ (3 * D)

/-- Under `MulAction.IsMetricallyProperAction Γ X`, `Metric.dirichletGenSet Γ x₀ D` is finite. -/
theorem finite_dirichletGenSet {Γ X : Type*} [PseudoMetricSpace X] [SMul Γ X]
    (hprop : MulAction.IsMetricallyProperAction Γ X) (x₀ : X) (D : ℝ) :
    (dirichletGenSet Γ x₀ D).Finite :=
  hprop.finite_orbitReturnSet x₀ (3 * D)

end GenSetDefs

section BallSandwichAndGeneration

variable {Γ X : Type*} [Group Γ] [PseudoMetricSpace X] [MulAction Γ X] [IsIsometricSMul Γ X]

private lemma chain_mem_pow_of_step {S : Set Γ} {r : ℕ} {γ : ℕ → Γ} (h0 : γ 0 = 1)
    (hstep : ∀ k < r, (γ k)⁻¹ * γ (k + 1) ∈ S) : ∀ k ≤ r, γ k ∈ S ^ k := fun k hk ↦ by
  induction k with
  | zero => simp [h0]
  | succ k ih =>
    rw [pow_succ]
    exact ⟨γ k, ih (Nat.le_of_succ_le hk), (γ k)⁻¹ * γ (k + 1), hstep k hk, by group⟩

/-- **Lower ball sandwich**: in a geodesic space with a metrically proper isometric action whose
Dirichlet domain `TauCeti.dirichletDomain Γ x₀` lies in $\overline{B}(x_0, D)$, every closed ball
$\overline{B}(x_0, r D)$ ($r \in \mathbb{N}$) is covered by $S^r \cdot D(x_0)$ where
$S = \mathrm{dirichletGenSet}\ \Gamma\ x_0\ D$. -/
theorem closedBall_mul_subset_pow_dirichletGenSet_smul [TauCeti.IsGeodesicSpace X]
    (hprop : MulAction.IsMetricallyProperAction Γ X) (x₀ : X) {D : ℝ}
    (hbound : ∀ p ∈ TauCeti.dirichletDomain Γ x₀, dist p x₀ ≤ D) (r : ℕ) :
    Metric.closedBall x₀ ((r : ℝ) * D) ⊆
      (dirichletGenSet Γ x₀ D ^ r : Set Γ) • TauCeti.dirichletDomain Γ x₀ := by
  classical
  intro p hp
  rcases Nat.eq_zero_or_pos r with rfl | hrpos
  · have hp0 : dist p x₀ = 0 :=
      le_antisymm (by simpa using Metric.mem_closedBall.mp hp) dist_nonneg
    exact ⟨1, by simp, p, TauCeti.mem_dirichletDomain.mpr fun _ ↦ hp0.symm ▸ dist_nonneg,
      one_smul Γ p⟩
  · obtain ⟨η, hη⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment x₀ p
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hrpos
    have hstep_pts : ∀ k : ℕ, ∃ g : Γ,
        (k = 0 → g = 1) ∧ g⁻¹ • η ((k : ℝ) / (r : ℝ)) ∈ TauCeti.dirichletDomain Γ x₀ := by
      intro k
      by_cases hk0 : k = 0
      · subst hk0; exact ⟨1, fun _ ↦ rfl, by simp [hη.source]⟩
      · obtain ⟨g, hg⟩ :=
          exists_smul_mem_dirichletDomain_of_isMetricallyProperAction hprop x₀ (η ((k : ℝ) / r))
        exact ⟨g⁻¹, fun h ↦ absurd h hk0, by simpa using hg⟩
    choose γ hγ0 hγmem using hstep_pts
    have hstep_gen : ∀ k < r, (γ k)⁻¹ * γ (k + 1) ∈ dirichletGenSet Γ x₀ D := fun k hk ↦ by
      rw [mem_dirichletGenSet_iff]
      have hkI : (k : ℝ) / r ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast hk.le) hr_pos.le⟩
      have hk1I : ((k + 1 : ℕ) : ℝ) / r ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast hk) hr_pos.le⟩
      have hd_mid : dist (η (((k + 1 : ℕ) : ℝ) / r)) (η ((k : ℝ) / r)) ≤ D := by
        rw [hη.dist_eq _ hk1I _ hkI]
        have hdiff : |((k + 1 : ℕ) : ℝ) / r - (k : ℝ) / r| = 1 / (r : ℝ) := by
          push_cast; rw [show ((k : ℝ) + 1) / r - k / r = 1 / (r : ℝ) by ring]
          exact abs_of_pos (one_div_pos.mpr hr_pos)
        rw [hdiff, one_div_mul_eq_div]
        exact (div_le_iff₀' hr_pos).mpr (Metric.mem_closedBall'.mp hp)
      have hd1 : dist (η ((k : ℝ) / r)) (γ k • x₀) ≤ D := by
        rw [← dist_smul (γ k)⁻¹ _ (γ k • x₀), inv_smul_smul]; exact hbound _ (hγmem k)
      have hd2 : dist (γ (k + 1) • x₀) (η (((k + 1 : ℕ) : ℝ) / r)) ≤ D := by
        rw [dist_comm, ← dist_smul (γ (k + 1))⁻¹ _ (γ (k + 1) • x₀), inv_smul_smul]
        exact hbound _ (hγmem (k + 1))
      rw [← dist_smul (γ k) (((γ k)⁻¹ * γ (k + 1)) • x₀) x₀, mul_smul, smul_inv_smul]
      linarith [dist_triangle (γ (k + 1) • x₀) (η (((k + 1 : ℕ) : ℝ) / r)) (γ k • x₀),
        dist_triangle (η (((k + 1 : ℕ) : ℝ) / r)) (η ((k : ℝ) / r)) (γ k • x₀)]
    have hp_mem : (γ r)⁻¹ • p ∈ TauCeti.dirichletDomain Γ x₀ := by
      have hrr := hγmem r; rwa [div_self hr_pos.ne', hη.target] at hrr
    exact ⟨γ r, chain_mem_pow_of_step (hγ0 0 rfl) hstep_gen r le_rfl, (γ r)⁻¹ • p, hp_mem,
      smul_inv_smul (γ r) p⟩

/-- **Milnor–Švarc generation**: under `MulAction.IsMetricallyProperAction Γ X` for an isometric
action on a geodesic space whose Dirichlet domain lies in $\overline{B}(x_0, D)$, the set
`Metric.dirichletGenSet Γ x₀ D` satisfies `Group.IsFiniteSymmGenSet`. -/
theorem isFiniteSymmGenSet_dirichletGenSet [TauCeti.IsGeodesicSpace X]
    (hprop : MulAction.IsMetricallyProperAction Γ X) (x₀ : X) {D : ℝ}
    (hbound : ∀ p ∈ TauCeti.dirichletDomain Γ x₀, dist p x₀ ≤ D) :
    Group.IsFiniteSymmGenSet (dirichletGenSet Γ x₀ D) := by
  have hD : 0 ≤ D :=
    (dist_self x₀).symm.trans_le (hbound x₀ (TauCeti.self_mem_dirichletDomain x₀))
  refine Group.isFiniteSymmGenSet_iff.mpr ⟨finite_dirichletGenSet hprop x₀ D,
    one_mem_dirichletGenSet x₀ hD, inv_dirichletGenSet x₀ D, top_unique fun γ _ ↦ ?_⟩
  rcases hD.eq_or_lt with rfl | hDpos
  · have hzero : dist (γ • x₀) x₀ = 0 := by
      by_contra hpos
      have hpos' : 0 < dist (γ • x₀) x₀ := lt_of_le_of_ne dist_nonneg (Ne.symm hpos)
      obtain ⟨η, hη⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment x₀ (γ • x₀)
      choose g hg using fun n : ℕ ↦
        exists_smul_mem_dirichletDomain_of_isMetricallyProperAction hprop x₀ (η (1 / ((n : ℝ) + 1)))
      have hdist_g : ∀ n : ℕ,
          dist ((g n)⁻¹ • x₀) x₀ = dist (γ • x₀) x₀ / ((n : ℝ) + 1) := fun n ↦ by
        have hzero_g : dist ((g n)⁻¹ • x₀) (η (1 / ((n : ℝ) + 1))) = 0 := by
          have hd := hbound _ (hg n)
          rw [← dist_smul (g n)⁻¹ _ x₀, inv_smul_smul, dist_comm] at hd
          exact le_antisymm hd dist_nonneg
        have hmem_Icc : (1 / ((n : ℝ) + 1)) ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity,
          div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)⟩
        have hd_seg : dist (η (1 / ((n : ℝ) + 1))) x₀ = dist (γ • x₀) x₀ / ((n : ℝ) + 1) := by
          rw [dist_comm, hη.dist_source_apply hmem_Icc, dist_comm x₀ (γ • x₀), one_div_mul_eq_div]
        linarith [dist_triangle ((g n)⁻¹ • x₀) (η (1 / ((n : ℝ) + 1))) x₀,
          dist_triangle (η (1 / ((n : ℝ) + 1))) ((g n)⁻¹ • x₀) x₀,
          dist_comm ((g n)⁻¹ • x₀) (η (1 / ((n : ℝ) + 1)))]
      have hinj : Function.Injective (fun n ↦ (g n)⁻¹) := fun a b hab ↦ by
        have hEq := congrArg (fun u : Γ ↦ dist (u • x₀) x₀) hab
        rw [hdist_g a, hdist_g b, div_eq_div_iff (by positivity) (by positivity)] at hEq
        exact_mod_cast (by nlinarith [mul_left_cancel₀ hpos'.ne' hEq] : (a : ℝ) = b)
      have hrange : Set.range (fun n ↦ (g n)⁻¹) ⊆
          MulAction.orbitReturnSet Γ x₀ (dist (γ • x₀) x₀) := by
        rintro _ ⟨n, rfl⟩
        rw [MulAction.mem_orbitReturnSet_iff, hdist_g n]
        exact div_le_self dist_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])
      exact Set.infinite_univ (((hprop.finite_orbitReturnSet x₀
        (dist (γ • x₀) x₀)).subset hrange).preimage hinj.injOn |>.subset fun n _ ↦ ⟨n, rfl⟩)
    exact Subgroup.subset_closure (by simp [mem_dirichletGenSet_iff, hzero])
  · let r : ℕ := Nat.ceil (dist (γ • x₀) x₀ / D)
    have hle : dist x₀ (γ • x₀) ≤ (r : ℝ) * D := by
      rw [dist_comm]; exact (div_le_iff₀ hDpos).mp (Nat.le_ceil _)
    obtain ⟨w, hw, p, hpF, hwp⟩ :=
      closedBall_mul_subset_pow_dirichletGenSet_smul hprop x₀ hbound r
        (Metric.mem_closedBall'.mpr hle)
    dsimp only at hwp
    have hstep : w⁻¹ * γ ∈ dirichletGenSet Γ x₀ D := by
      rw [mem_dirichletGenSet_iff, show (w⁻¹ * γ) • x₀ = p by rw [mul_smul, ← hwp, inv_smul_smul]]
      exact (hbound p hpF).trans (by linarith)
    have hpow : ∀ k : ℕ, (dirichletGenSet Γ x₀ D ^ k : Set Γ) ⊆
        (Subgroup.closure (dirichletGenSet Γ x₀ D) : Set Γ) := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ]; rintro _ ⟨a, ha, b, hb, rfl⟩
        exact (Subgroup.closure _).mul_mem (ih ha) (Subgroup.subset_closure hb)
    rw [show γ = w * (w⁻¹ * γ) by group]
    exact (Subgroup.closure _).mul_mem (hpow r hw) (Subgroup.subset_closure hstep)

/-- **Upper ball sandwich**: if `TauCeti.dirichletDomain Γ x₀` lies in $\overline{B}(x_0, D)$,
then $S^r \cdot D(x_0) \subseteq \overline{B}(x_0, (3 r + 1) D)$ for every $r \in \mathbb{N}$. -/
theorem pow_dirichletGenSet_smul_subset_closedBall (x₀ : X) {D : ℝ}
    (hbound : ∀ p ∈ TauCeti.dirichletDomain Γ x₀, dist p x₀ ≤ D) (r : ℕ) :
    (dirichletGenSet Γ x₀ D ^ r : Set Γ) • TauCeti.dirichletDomain Γ x₀ ⊆
      Metric.closedBall x₀ ((3 * (r : ℝ) + 1) * D) := by
  rintro _ ⟨γ, hγ, p, hp, rfl⟩
  rw [Metric.mem_closedBall]
  have hγ_dist : dist (γ • x₀) x₀ ≤ (r : ℝ) * (3 * D) :=
    MulAction.dist_smul_le_of_mem_pow (fun _ hs ↦ mem_dirichletGenSet_iff.mp hs) hγ
  have hp_dist : dist (γ • p) (γ • x₀) ≤ D := by rw [dist_smul]; exact hbound p hp
  linarith [dist_triangle (γ • p) (γ • x₀) x₀]

end BallSandwichAndGeneration

section MeasureCayleyGrowth

variable {Γ X : Type*} [Group Γ] [PseudoMetricSpace X] [MulAction Γ X] [IsIsometricSMul Γ X]

omit [IsIsometricSMul Γ X] in
/-- If `MeasureTheory.fundamentalFrontier Γ (TauCeti.dirichletDomain Γ x₀)` has $\mu$-measure zero,
then $\mu(D) = \mu(\mathring{D})$. -/
theorem measure_dirichletDomain_eq_fundamentalInterior [MeasurableSpace X]
    (μ : MeasureTheory.Measure X) (x₀ : X)
    (hbdd : μ (MeasureTheory.fundamentalFrontier Γ (TauCeti.dirichletDomain Γ x₀)) = 0) :
    μ (TauCeti.dirichletDomain Γ x₀) =
      μ (MeasureTheory.fundamentalInterior Γ (TauCeti.dirichletDomain Γ x₀)) := by
  refine le_antisymm ?_ (measure_mono MeasureTheory.fundamentalInterior_subset)
  calc μ (TauCeti.dirichletDomain Γ x₀)
      ≤ μ (MeasureTheory.fundamentalInterior Γ (TauCeti.dirichletDomain Γ x₀) ∪
          MeasureTheory.fundamentalFrontier Γ (TauCeti.dirichletDomain Γ x₀)) := by
        rw [MeasureTheory.fundamentalInterior_union_fundamentalFrontier]
    _ ≤ μ (MeasureTheory.fundamentalInterior Γ (TauCeti.dirichletDomain Γ x₀)) + 0 :=
        (measure_union_le _ _).trans_eq (by rw [hbdd])
    _ = μ (MeasureTheory.fundamentalInterior Γ (TauCeti.dirichletDomain Γ x₀)) := add_zero _

/-- For any finite subset $T \subseteq \Gamma$ under a metrically proper isometric action preserving
$\mu$, $\mu(T \cdot \mathring{D}) = |T| \cdot \mu(\mathring{D})$. -/
theorem measure_finset_smul_fundamentalInterior_dirichletDomain
    (hprop : MulAction.IsMetricallyProperAction Γ X) [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ : MeasureTheory.Measure X) [SMulInvariantMeasure Γ X μ] (x₀ : X) (T : Finset Γ) :
    μ ((T : Set Γ) • MeasureTheory.fundamentalInterior Γ (TauCeti.dirichletDomain Γ x₀)) =
      (T.card : ℝ≥0∞) * μ (MeasureTheory.fundamentalInterior Γ (TauCeti.dirichletDomain Γ x₀)) := by
  have hunion : (T : Set Γ) •
        MeasureTheory.fundamentalInterior Γ (TauCeti.dirichletDomain Γ x₀) =
      ⋃ γ ∈ T, γ • MeasureTheory.fundamentalInterior Γ (TauCeti.dirichletDomain Γ x₀) := by
    ext q; simp [Set.mem_smul, Set.mem_smul_set]
  rw [hunion, MeasureTheory.measure_biUnion_finset
    ((MeasureTheory.pairwise_disjoint_fundamentalInterior Γ _).set_pairwise T) fun γ _ ↦ ?_]
  · simp [MeasureTheory.measure_smul]
  · rw [← Set.preimage_smul_inv]
    exact ((isOpen_fundamentalInterior_dirichletDomain_of_isMetricallyProperAction hprop
      x₀).preimage (continuous_const_smul γ⁻¹)).measurableSet

private lemma ncard_pow_dirichletGenSet_mul_measure_fundamentalInterior_le
    (hprop : MulAction.IsMetricallyProperAction Γ X) [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ : MeasureTheory.Measure X) [SMulInvariantMeasure Γ X μ] (x₀ : X) {D : ℝ}
    (hbound : ∀ p ∈ TauCeti.dirichletDomain Γ x₀, dist p x₀ ≤ D) (r : ℕ) :
    ((dirichletGenSet Γ x₀ D ^ r).ncard : ℝ≥0∞) *
        μ (MeasureTheory.fundamentalInterior Γ (TauCeti.dirichletDomain Γ x₀)) ≤
      μ (Metric.closedBall x₀ ((3 * (r : ℝ) + 1) * D)) := by
  classical
  have hSr_fin : (dirichletGenSet Γ x₀ D ^ r).Finite :=
    Group.finite_cayleyBall (finite_dirichletGenSet hprop x₀ D) r
  let Tᵣ : Finset Γ := hSr_fin.toFinset
  have hSr_card : (dirichletGenSet Γ x₀ D ^ r).ncard = Tᵣ.card := by
    rw [← Set.ncard_coe_finset Tᵣ, hSr_fin.coe_toFinset]
  rw [hSr_card, ← measure_finset_smul_fundamentalInterior_dirichletDomain hprop μ x₀ Tᵣ]
  refine measure_mono ?_
  calc (Tᵣ : Set Γ) • MeasureTheory.fundamentalInterior Γ (TauCeti.dirichletDomain Γ x₀)
      ⊆ (dirichletGenSet Γ x₀ D ^ r : Set Γ) • TauCeti.dirichletDomain Γ x₀ :=
        Set.smul_subset_smul hSr_fin.coe_toFinset.subset MeasureTheory.fundamentalInterior_subset
    _ ⊆ Metric.closedBall x₀ ((3 * (r : ℝ) + 1) * D) :=
        pow_dirichletGenSet_smul_subset_closedBall x₀ hbound r

/-- **Extended-measure Cayley growth inequality** (`ℝ≥0∞`): for every $r \in \mathbb{N}$ under a
metrically proper isometric action on a geodesic space whose Dirichlet domain lies in
$\overline{B}(x_0, D)$ with $\mu(D \setminus \mathring{D}) = 0$,
$|S^r| \cdot \mu(B(x_0, D)) \le \mu(\overline{B}(x_0, (3 r + 1) D)) \cdot |S|$. -/
theorem ncard_pow_dirichletGenSet_mul_measure_ball_le [TauCeti.IsGeodesicSpace X]
    (hprop : MulAction.IsMetricallyProperAction Γ X) [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ : MeasureTheory.Measure X) [SMulInvariantMeasure Γ X μ] (x₀ : X) {D : ℝ}
    (hbound : ∀ p ∈ TauCeti.dirichletDomain Γ x₀, dist p x₀ ≤ D)
    (hbdd : μ (MeasureTheory.fundamentalFrontier Γ (TauCeti.dirichletDomain Γ x₀)) = 0) (r : ℕ) :
    ((dirichletGenSet Γ x₀ D ^ r).ncard : ℝ≥0∞) * μ (Metric.ball x₀ D) ≤
      μ (Metric.closedBall x₀ ((3 * (r : ℝ) + 1) * D)) *
        ((dirichletGenSet Γ x₀ D).ncard : ℝ≥0∞) := by
  classical
  set S := dirichletGenSet Γ x₀ D
  have hSfin : S.Finite := finite_dirichletGenSet hprop x₀ D
  let T₁ : Finset Γ := hSfin.toFinset
  have hS_card : S.ncard = T₁.card := by rw [← Set.ncard_coe_finset T₁, hSfin.coe_toFinset]
  have hupper : ((S ^ r).ncard : ℝ≥0∞) * μ (TauCeti.dirichletDomain Γ x₀) ≤
      μ (Metric.closedBall x₀ ((3 * (r : ℝ) + 1) * D)) := by
    rw [measure_dirichletDomain_eq_fundamentalInterior μ x₀ hbdd]
    exact ncard_pow_dirichletGenSet_mul_measure_fundamentalInterior_le hprop μ x₀ hbound r
  have hlower : μ (Metric.ball x₀ D) ≤ (S.ncard : ℝ≥0∞) * μ (TauCeti.dirichletDomain Γ x₀) := by
    have hball_sub : Metric.ball x₀ D ⊆ ⋃ γ ∈ T₁, γ • TauCeti.dirichletDomain Γ x₀ := fun p hp ↦ by
      obtain ⟨γ, hγ, q, hq, rfl⟩ := closedBall_mul_subset_pow_dirichletGenSet_smul hprop x₀ hbound 1
        (by simpa using Metric.ball_subset_closedBall hp)
      exact Set.mem_iUnion₂.mpr ⟨γ, hSfin.mem_toFinset.mpr (pow_one S ▸ hγ), q, hq, rfl⟩
    calc μ (Metric.ball x₀ D)
        ≤ μ (⋃ γ ∈ T₁, γ • TauCeti.dirichletDomain Γ x₀) := measure_mono hball_sub
      _ ≤ ∑ γ ∈ T₁, μ (γ • TauCeti.dirichletDomain Γ x₀) :=
          MeasureTheory.measure_biUnion_finset_le _ _
      _ = (S.ncard : ℝ≥0∞) * μ (TauCeti.dirichletDomain Γ x₀) := by
          simp_rw [MeasureTheory.measure_smul]; simp [hS_card]
  calc ((S ^ r).ncard : ℝ≥0∞) * μ (Metric.ball x₀ D)
      ≤ ((S ^ r).ncard : ℝ≥0∞) * ((S.ncard : ℝ≥0∞) * μ (TauCeti.dirichletDomain Γ x₀)) :=
        mul_le_mul_right hlower _
    _ = (S.ncard : ℝ≥0∞) * (((S ^ r).ncard : ℝ≥0∞) * μ (TauCeti.dirichletDomain Γ x₀)) := by ring
    _ ≤ (S.ncard : ℝ≥0∞) * μ (Metric.closedBall x₀ ((3 * (r : ℝ) + 1) * D)) :=
        mul_le_mul_right hupper _
    _ = μ (Metric.closedBall x₀ ((3 * (r : ℝ) + 1) * D)) * (S.ncard : ℝ≥0∞) := mul_comm _ _

private lemma measure_closedBall_mul_lt_top_of_dirichletDomain [TauCeti.IsGeodesicSpace X]
    (hprop : MulAction.IsMetricallyProperAction Γ X) [MeasurableSpace X]
    (μ : MeasureTheory.Measure X) [SMulInvariantMeasure Γ X μ] (x₀ : X) {D : ℝ}
    (hbound : ∀ p ∈ TauCeti.dirichletDomain Γ x₀, dist p x₀ ≤ D)
    (hfin : μ (TauCeti.dirichletDomain Γ x₀) < ⊤) (k : ℕ) :
    μ (Metric.closedBall x₀ ((k : ℝ) * D)) < ⊤ := by
  classical
  have hSk_fin : (dirichletGenSet Γ x₀ D ^ k).Finite :=
    Group.finite_cayleyBall (finite_dirichletGenSet hprop x₀ D) k
  let T : Finset Γ := hSk_fin.toFinset
  have hsub : Metric.closedBall x₀ ((k : ℝ) * D) ⊆
      ⋃ γ ∈ T, γ • TauCeti.dirichletDomain Γ x₀ := fun p hp ↦ by
    obtain ⟨γ, hγ, q, hq, rfl⟩ :=
      closedBall_mul_subset_pow_dirichletGenSet_smul hprop x₀ hbound k hp
    exact Set.mem_iUnion₂.mpr ⟨γ, hSk_fin.mem_toFinset.mpr hγ, q, hq, rfl⟩
  calc μ (Metric.closedBall x₀ ((k : ℝ) * D))
      ≤ μ (⋃ γ ∈ T, γ • TauCeti.dirichletDomain Γ x₀) := measure_mono hsub
    _ ≤ ∑ γ ∈ T, μ (γ • TauCeti.dirichletDomain Γ x₀) :=
        MeasureTheory.measure_biUnion_finset_le _ _
    _ = (T.card : ℝ≥0∞) * μ (TauCeti.dirichletDomain Γ x₀) := by
        simp_rw [MeasureTheory.measure_smul]; simp
    _ < ⊤ := ENNReal.mul_lt_top (ENNReal.natCast_lt_top T.card) hfin

/-- **Real measure-ratio Cayley growth inequality**: guarding against `ENNReal.toReal ⊤ = 0` via
$\mu(D) < \infty$, every $r \in \mathbb{N}$ satisfies
$|S^r| \cdot \mu(B(x_0, D)).\mathrm{toReal} \le \mu(\overline{B}(x_0, (3 r + 1) D)).\mathrm{toReal}
\cdot |S|$. -/
theorem ncard_pow_dirichletGenSet_mul_toReal_measure_ball_le [TauCeti.IsGeodesicSpace X]
    (hprop : MulAction.IsMetricallyProperAction Γ X) [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ : MeasureTheory.Measure X) [SMulInvariantMeasure Γ X μ] (x₀ : X) {D : ℝ}
    (hbound : ∀ p ∈ TauCeti.dirichletDomain Γ x₀, dist p x₀ ≤ D)
    (hfin : μ (TauCeti.dirichletDomain Γ x₀) < ⊤)
    (hbdd : μ (MeasureTheory.fundamentalFrontier Γ (TauCeti.dirichletDomain Γ x₀)) = 0) (r : ℕ) :
    ((dirichletGenSet Γ x₀ D ^ r).ncard : ℝ) * (μ (Metric.ball x₀ D)).toReal ≤
      (μ (Metric.closedBall x₀ ((3 * (r : ℝ) + 1) * D))).toReal *
        ((dirichletGenSet Γ x₀ D).ncard : ℝ) := by
  have h1_lt : μ (Metric.ball x₀ D) < ⊤ :=
    (measure_mono Metric.ball_subset_closedBall).trans_lt (by
      simpa using measure_closedBall_mul_lt_top_of_dirichletDomain hprop μ x₀ hbound hfin 1)
  have hr_lt : μ (Metric.closedBall x₀ ((3 * (r : ℝ) + 1) * D)) < ⊤ := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using
      measure_closedBall_mul_lt_top_of_dirichletDomain hprop μ x₀ hbound hfin (3 * r + 1)
  have h_toReal := ENNReal.toReal_mono (ENNReal.mul_ne_top hr_lt.ne (ENNReal.natCast_ne_top _))
    (ncard_pow_dirichletGenSet_mul_measure_ball_le hprop μ x₀ hbound hbdd r)
  simpa [ENNReal.toReal_mul, h1_lt.ne, hr_lt.ne] using h_toReal

/-- Divided **measure-ratio Cayley growth bound** when $0 < \mu(B(x_0, D))$ and
$\mu(D) < \infty$. -/
theorem ncard_pow_dirichletGenSet_le_div_measure [TauCeti.IsGeodesicSpace X]
    (hprop : MulAction.IsMetricallyProperAction Γ X) [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ : MeasureTheory.Measure X) [SMulInvariantMeasure Γ X μ] (x₀ : X) {D : ℝ}
    (hbound : ∀ p ∈ TauCeti.dirichletDomain Γ x₀, dist p x₀ ≤ D)
    (hpos : 0 < μ (Metric.ball x₀ D)) (hfin : μ (TauCeti.dirichletDomain Γ x₀) < ⊤)
    (hbdd : μ (MeasureTheory.fundamentalFrontier Γ (TauCeti.dirichletDomain Γ x₀)) = 0) (r : ℕ) :
    ((dirichletGenSet Γ x₀ D ^ r).ncard : ℝ) ≤
      ((μ (Metric.closedBall x₀ ((3 * (r : ℝ) + 1) * D))).toReal / (μ (Metric.ball x₀ D)).toReal) *
        ((dirichletGenSet Γ x₀ D).ncard : ℝ) := by
  have hball_lt : μ (Metric.ball x₀ D) < ⊤ :=
    (measure_mono Metric.ball_subset_closedBall).trans_lt (by
      simpa using measure_closedBall_mul_lt_top_of_dirichletDomain hprop μ x₀ hbound hfin 1)
  rw [div_mul_eq_mul_div, le_div_iff₀ (ENNReal.toReal_pos hpos.ne' hball_lt.ne)]
  exact ncard_pow_dirichletGenSet_mul_toReal_measure_ball_le hprop μ x₀ hbound hfin hbdd r

/-- Direct Dirichlet-volume Cayley growth bound $|S^r| \le \mu(\overline{B}(x_0, (3r + 1)D)) /
\mu(\mathring{D})$ when $0 < \mu(\mathring{D}) \le \mu(D) < \infty$. -/
theorem ncard_pow_dirichletGenSet_le_div_fundamentalInterior [TauCeti.IsGeodesicSpace X]
    (hprop : MulAction.IsMetricallyProperAction Γ X) [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ : MeasureTheory.Measure X) [SMulInvariantMeasure Γ X μ] (x₀ : X) {D : ℝ}
    (hbound : ∀ p ∈ TauCeti.dirichletDomain Γ x₀, dist p x₀ ≤ D)
    (hpos : 0 < μ (MeasureTheory.fundamentalInterior Γ (TauCeti.dirichletDomain Γ x₀)))
    (hfin : μ (TauCeti.dirichletDomain Γ x₀) < ⊤) (r : ℕ) :
    ((dirichletGenSet Γ x₀ D ^ r).ncard : ℝ) ≤
      (μ (Metric.closedBall x₀ ((3 * (r : ℝ) + 1) * D))).toReal /
        (μ (MeasureTheory.fundamentalInterior Γ (TauCeti.dirichletDomain Γ x₀))).toReal := by
  have hFopen_lt : μ (MeasureTheory.fundamentalInterior Γ (TauCeti.dirichletDomain Γ x₀)) < ⊤ :=
    (measure_mono MeasureTheory.fundamentalInterior_subset).trans_lt hfin
  have hr_lt : μ (Metric.closedBall x₀ ((3 * (r : ℝ) + 1) * D)) < ⊤ := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using
      measure_closedBall_mul_lt_top_of_dirichletDomain hprop μ x₀ hbound hfin (3 * r + 1)
  have htoReal := ENNReal.toReal_mono hr_lt.ne
    (ncard_pow_dirichletGenSet_mul_measure_fundamentalInterior_le hprop μ x₀ hbound r)
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast] at htoReal
  exact (le_div_iff₀ (ENNReal.toReal_pos hpos.ne' hFopen_lt.ne)).mpr htoReal

end MeasureCayleyGrowth

end DirichletGenSetAndSandwich

/-! ### Volume-Doubling Packing Bridge and Metric Margulis Corollary -/

section VolumeDoublingPacking

/-- **Volume-doubling $(4, 1)$-packing bridge** (`ℝ≥0∞`): if a Borel measure $\mu$ on a
pseudometric space $X$ satisfies $\mu(B(q, 1/2)) > 0$ on $\overline{B}(x, 4)$,
$\mu(B(x, 5)) < \infty$, and $\mu(B(x, 5)) \le K \cdot \mu(B(q, 1/2))$ for all
$q \in \overline{B}(x, 4)$, then `Metric.HasBoundedFourOnePacking X K` holds. -/
theorem hasBoundedFourOnePacking_of_measure_ball_le {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (μ : MeasureTheory.Measure X) {K : ℝ}
    (hpos : ∀ x : X, ∀ q ∈ Metric.closedBall x 4, 0 < μ (Metric.ball q (1 / 2)))
    (hfin : ∀ x : X, μ (Metric.ball x 5) < ⊤)
    (hdoubl : ∀ x : X, ∀ q ∈ Metric.closedBall x 4,
      μ (Metric.ball x 5) ≤ ENNReal.ofReal K * μ (Metric.ball q (1 / 2))) :
    HasBoundedFourOnePacking X K := by
  classical
  intro x
  let 𝒮 : Set (Set X) := {Y : Set X | Y ⊆ Metric.closedBall x 4 ∧ Y.Pairwise (1 < dist · ·)}
  obtain ⟨F, hF⟩ := zorn_subset 𝒮 fun c hc hchain ↦
    ⟨⋃₀ c, ⟨Set.sUnion_subset fun s hs ↦ (hc hs).1,
      fun y₁ ⟨s₁, hs₁, hy₁⟩ y₂ ⟨s₂, hs₂, hy₂⟩ hne ↦ (hchain.total hs₁ hs₂).elim
        (fun h₁₂ ↦ (hc hs₂).2 (h₁₂ hy₁) hy₂ hne) (fun h₂₁ ↦ (hc hs₁).2 hy₁ (h₂₁ hy₂) hne)⟩,
      fun s hs ↦ Set.subset_sUnion_of_mem hs⟩
  have hFcov : Metric.closedBall x 4 ⊆ ⋃ y ∈ F, Metric.closedBall y 1 := fun z hz ↦ by
    by_contra hz_not
    simp only [Set.mem_iUnion, Metric.mem_closedBall, not_exists, not_le] at hz_not
    have hzF : z ∉ F := fun hm ↦ by linarith [hz_not z hm, dist_self z]
    have hins : insert z F ∈ 𝒮 := ⟨Set.insert_subset hz hF.prop.1, by
      rintro a (rfl | ha) b (rfl | hb) hab
      · exact (hab rfl).elim
      · exact hz_not b hb
      · rw [dist_comm]; exact hz_not a ha
      · exact hF.prop.2 ha hb hab⟩
    exact hzF (hF.2 hins (Set.subset_insert z F) (Set.mem_insert z F))
  have hx4 : x ∈ Metric.closedBall x 4 := Metric.mem_closedBall_self (by norm_num)
  have hx5_pos : 0 < μ (Metric.ball x 5) :=
    (hpos x x hx4).trans_le (measure_mono (Metric.ball_subset_ball (by norm_num)))
  have hK_pos : 0 < K := by
    by_contra! hK0
    have hle0 := hdoubl x x hx4
    rw [ENNReal.ofReal_eq_zero.mpr hK0, zero_mul] at hle0
    exact (hx5_pos.trans_le hle0).false
  have hT_card_le : ∀ T : Finset X, (T : Set X) ⊆ F → (T.card : ℝ) ≤ K := fun T hTF ↦ by
    have hdisj : (T : Set X).PairwiseDisjoint (fun y ↦ Metric.ball y (1 / 2)) :=
      fun y₁ hy₁ y₂ hy₂ hne ↦ Set.disjoint_left.mpr fun p hp₁ hp₂ ↦ by
        linarith [hF.prop.2 (hTF hy₁) (hTF hy₂) hne, Metric.mem_ball'.mp hp₁,
          Metric.mem_ball.mp hp₂, dist_triangle y₁ p y₂]
    have hsub5 : ∀ y ∈ T, Metric.ball y (1 / 2) ⊆ Metric.ball x 5 := fun y hy p hp ↦ by
      have hy4 : dist y x ≤ 4 := Metric.mem_closedBall.mp (hF.prop.1 (hTF hy))
      rw [Metric.mem_ball] at hp ⊢; linarith [dist_triangle p y x]
    have hsum_le : ∑ y ∈ T, μ (Metric.ball y (1 / 2)) ≤ μ (Metric.ball x 5) := by
      rw [← MeasureTheory.measure_biUnion_finset hdisj fun _ _ ↦ measurableSet_ball]
      exact measure_mono (Set.iUnion₂_subset hsub5)
    have hcard_enn : (T.card : ℝ≥0∞) * μ (Metric.ball x 5) ≤
        ENNReal.ofReal K * μ (Metric.ball x 5) :=
      calc (T.card : ℝ≥0∞) * μ (Metric.ball x 5)
          = ∑ _y ∈ T, μ (Metric.ball x 5) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ y ∈ T, ENNReal.ofReal K * μ (Metric.ball y (1 / 2)) :=
            Finset.sum_le_sum fun y hy ↦ hdoubl x y (hF.prop.1 (hTF hy))
        _ = ENNReal.ofReal K * ∑ y ∈ T, μ (Metric.ball y (1 / 2)) := by rw [Finset.mul_sum]
        _ ≤ ENNReal.ofReal K * μ (Metric.ball x 5) := mul_le_mul_right hsum_le _
    have htoReal := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin x).ne) hcard_enn
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal hK_pos.le] at htoReal
    exact le_of_mul_le_mul_right htoReal (ENNReal.toReal_pos hx5_pos.ne' (hfin x).ne)
  have hFfin : F.Finite := by
    by_contra hFinf
    obtain ⟨T, hTF, hTcard⟩ := Set.Infinite.exists_subset_card_eq hFinf (⌊K⌋₊ + 1)
    have hle := hT_card_le T hTF
    rw [hTcard] at hle
    push_cast at hle
    linarith [Nat.lt_floor_add_one K]
  refine ⟨F, hFfin, ?_, hFcov⟩
  have hle := hT_card_le hFfin.toFinset hFfin.coe_toFinset.subset
  rwa [← Set.ncard_coe_finset hFfin.toFinset, hFfin.coe_toFinset] at hle

/-- **Real volume-doubling $(4, 1)$-packing bridge** using `.toReal` ball volumes with explicit
positivity and finiteness guards. -/
theorem hasBoundedFourOnePacking_of_toReal_measure_ball_le {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (μ : MeasureTheory.Measure X) {K : ℝ}
    (hpos : ∀ x : X, ∀ q ∈ Metric.closedBall x 4, 0 < μ (Metric.ball q (1 / 2)))
    (hfin : ∀ x : X, μ (Metric.ball x 5) < ⊤)
    (hdoubl : ∀ x : X, ∀ q ∈ Metric.closedBall x 4,
      (μ (Metric.ball x 5)).toReal ≤ K * (μ (Metric.ball q (1 / 2))).toReal) :
    HasBoundedFourOnePacking X K := by
  refine hasBoundedFourOnePacking_of_measure_ball_le μ hpos hfin fun x q hq ↦ ?_
  have hq5 : Metric.ball q (1 / 2) ⊆ Metric.ball x 5 := fun p hp ↦ by
    have hqx : dist q x ≤ 4 := Metric.mem_closedBall.mp hq
    rw [Metric.mem_ball] at hp ⊢; linarith [dist_triangle p q x]
  have hq_lt : μ (Metric.ball q (1 / 2)) < ⊤ := (measure_mono hq5).trans_lt (hfin x)
  have hq_pos : 0 < (μ (Metric.ball q (1 / 2))).toReal :=
    ENNReal.toReal_pos (hpos x q hq).ne' hq_lt.ne
  have hx5_pos : 0 < (μ (Metric.ball x 5)).toReal :=
    ENNReal.toReal_pos ((hpos x q hq).trans_le (measure_mono hq5)).ne' (hfin x).ne
  have hK_pos : 0 < K := by
    by_contra! hK0
    linarith [mul_nonpos_of_nonpos_of_nonneg hK0 hq_pos.le, hdoubl x q hq]
  calc μ (Metric.ball x 5) = ENNReal.ofReal (μ (Metric.ball x 5)).toReal :=
        (ENNReal.ofReal_toReal (hfin x).ne).symm
    _ ≤ ENNReal.ofReal (K * (μ (Metric.ball q (1 / 2))).toReal) :=
        ENNReal.ofReal_le_ofReal (hdoubl x q hq)
    _ = ENNReal.ofReal K * μ (Metric.ball q (1 / 2)) := by
        rw [ENNReal.ofReal_mul hK_pos.le, ENNReal.ofReal_toReal hq_lt.ne]

/-- **Unconditional Metric Margulis Lemma for Locally Doubling Measures**: for every $K \ge 1$,
there exists a universal threshold $\varepsilon_0 > 0$ such that every almost stabilizer
`MulAction.almostStabilizer Γ δ x` ($\delta \le \varepsilon_0$) of a metrically proper isometric
action on a pseudometric space equipped with a measure satisfying the $(5, 1/2)$ ball-volume
doubling bound with constant $K$ is finitely generated and virtually nilpotent. -/
theorem isVirtuallyNilpotent_almostStabilizer_of_measure_ball_le.{u, v} {K : ℝ} (hK : 1 ≤ K) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ (Γ : Type u) [Group Γ] (X : Type v) [PseudoMetricSpace X] [MulAction Γ X]
        [IsIsometricSMul Γ X] [MeasurableSpace X] [OpensMeasurableSpace X]
        (μ : MeasureTheory.Measure X),
        (∀ x : X, ∀ q ∈ Metric.closedBall x 4, 0 < μ (Metric.ball q (1 / 2))) →
        (∀ x : X, μ (Metric.ball x 5) < ⊤) →
        (∀ x : X, ∀ q ∈ Metric.closedBall x 4,
          μ (Metric.ball x 5) ≤ ENNReal.ofReal K * μ (Metric.ball q (1 / 2))) →
        MulAction.IsMetricallyProperAction Γ X →
        ∀ (x : X) {δ : ℝ}, δ ≤ ε₀ → Group.FG (MulAction.almostStabilizer Γ δ x) ∧
          Group.IsVirtuallyNilpotent (MulAction.almostStabilizer Γ δ x) := by
  obtain ⟨ε₀, hε₀, hMM⟩ :=
    Metric.isVirtuallyNilpotent_almostStabilizer_of_hasBoundedFourOnePacking.{u, v} hK
  exact ⟨ε₀, hε₀, fun Γ _ X _ _ _ _ _ μ hpos hfin hdoubl hprop x {δ} hδ ↦
    hMM Γ X (hasBoundedFourOnePacking_of_measure_ball_le μ hpos hfin hdoubl) hprop x hδ⟩

end VolumeDoublingPacking

/-! ### Model-Volume Rescaling and Small-Curvature Virtual Nilpotency Criterion -/

section ModelBallVolumeAndNilpotency

private lemma modelSine_of_nonpos_mul {K D u : ℝ} (hK : K ≤ 0) (hD : 0 < D) :
    TauCeti.Manifold.modelSine K (D * u) = D * TauCeti.Manifold.modelSine (K * D ^ 2) u := by
  rcases hK.eq_or_lt with rfl | hKneg
  · simp
  · have hKD_neg : K * D ^ 2 < 0 := mul_neg_of_neg_of_pos hKneg (sq_pos_of_pos hD)
    have hsqrt_eq : Real.sqrt (-(K * D ^ 2)) = Real.sqrt (-K) * D := by
      rw [show -(K * D ^ 2) = (-K) * D ^ 2 by ring, Real.sqrt_mul (neg_pos.mpr hKneg).le,
        Real.sqrt_sq hD.le]
    rw [TauCeti.Manifold.modelSine_of_neg hKneg, TauCeti.Manifold.modelSine_of_neg hKD_neg,
      hsqrt_eq]
    have hsqK_ne : Real.sqrt (-K) ≠ 0 := (Real.sqrt_pos.mpr (neg_pos.mpr hKneg)).ne'
    have hD_ne : D ≠ 0 := hD.ne'
    rw [show Real.sqrt (-K) * D * u = Real.sqrt (-K) * (D * u) by ring]
    field_simp [hsqK_ne, hD_ne]

/-- **Scale homogeneity of model ball volume** for nonpositive curvature $K \le 0$: for every
$n \ge 1$, $s \ge 0$, and $D > 0$, $V_K(s D) = D^n \, V_{K D^2}(s)$. -/
theorem modelBallVolume_mul_of_nonpos {n : ℕ} (hn : 1 ≤ n) {K s D : ℝ} (hK : K ≤ 0) (hs : 0 ≤ s)
    (hD : 0 < D) :
    TauCeti.Manifold.modelBallVolume n K (s * D) =
      D ^ n * TauCeti.Manifold.modelBallVolume n (K * D ^ 2) s := by
  have hKD : K * D ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hK (sq_nonneg D)
  rw [TauCeti.Manifold.modelBallVolume_def, TauCeti.Manifold.modelBallVolume_def,
    TauCeti.Manifold.modelBallRadius_of_nonpos hK (mul_nonneg hs hD.le),
    TauCeti.Manifold.modelBallRadius_of_nonpos hKD hs]
  have hsub := intervalIntegral.smul_integral_comp_mul_left
    (fun r : ℝ ↦ (TauCeti.Manifold.modelSine K r) ^ (n - 1)) D (a := 0) (b := s)
  simp only [mul_zero, smul_eq_mul, mul_comm D s] at hsub
  rw [← hsub]
  set I : ℝ := ∫ u in (0 : ℝ)..s, (TauCeti.Manifold.modelSine (K * D ^ 2) u) ^ (n - 1)
  have hcongr : ∫ u in (0 : ℝ)..s, (TauCeti.Manifold.modelSine K (D * u)) ^ (n - 1) =
      D ^ (n - 1) * I := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun u _ ↦ by rw [modelSine_of_nonpos_mul hK hD, mul_pow]
  have hpow : D * D ^ (n - 1) = D ^ n := by
    conv_rhs => rw [← Nat.sub_add_cancel hn, pow_succ']
  rw [hcongr]
  calc TauCeti.Manifold.unitSphereVolume n * (D * (D ^ (n - 1) * I))
      = (D * D ^ (n - 1)) * (TauCeti.Manifold.unitSphereVolume n * I) := by ring
    _ = D ^ n * (TauCeti.Manifold.unitSphereVolume n * I) := by rw [hpow]

/-- At zero curvature $K = 0$, $V_0(R) = R^n \, V_0(1)$ for every $R \ge 0$ and $n \ge 1$. -/
theorem modelBallVolume_zero_curvature_eq_mul {n : ℕ} (hn : 1 ≤ n) {R : ℝ} (hR : 0 ≤ R) :
    TauCeti.Manifold.modelBallVolume n 0 R = R ^ n * TauCeti.Manifold.modelBallVolume n 0 1 := by
  rcases hR.eq_or_lt with rfl | hRpos
  · rw [zero_pow (by omega), zero_mul, TauCeti.Manifold.modelBallVolume_def,
      TauCeti.Manifold.modelBallRadius_of_nonpos le_rfl le_rfl,
      intervalIntegral.integral_same, mul_zero]
  · simpa only [one_mul, zero_mul] using modelBallVolume_mul_of_nonpos hn le_rfl zero_le_one hRpos

private lemma modelSine_neg_ge_self {ε r : ℝ} (hε : 0 ≤ ε) (hr : 0 ≤ r) :
    r ≤ TauCeti.Manifold.modelSine (-ε) r := by
  rcases hε.eq_or_lt with rfl | hεpos
  · simp
  · have hsq : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hεpos
    rw [TauCeti.Manifold.modelSine_of_neg (neg_lt_zero.mpr hεpos), neg_neg, le_div_iff₀ hsq,
      mul_comm r]
    exact Real.self_le_sinh_iff.mpr (mul_nonneg hsq.le hr)

/-- Monotonicity lower bound $V_0(R) \le V_{-\varepsilon}(R)$ for all $\varepsilon \ge 0$ and
$R \ge 0$. -/
theorem modelBallVolume_zero_le_of_nonpos {n : ℕ} {ε R : ℝ} (hε : 0 ≤ ε) (hR : 0 ≤ R) :
    TauCeti.Manifold.modelBallVolume n 0 R ≤ TauCeti.Manifold.modelBallVolume n (-ε) R := by
  rw [TauCeti.Manifold.modelBallVolume_def, TauCeti.Manifold.modelBallVolume_def,
    TauCeti.Manifold.modelBallRadius_of_nonpos le_rfl hR,
    TauCeti.Manifold.modelBallRadius_of_nonpos (neg_nonpos.mpr hε) hR]
  refine mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on hR
    (((TauCeti.Manifold.continuous_modelSine 0).pow (n - 1)).intervalIntegrable 0 R)
    (((TauCeti.Manifold.continuous_modelSine (-ε)).pow (n - 1)).intervalIntegrable 0 R)
    fun r hr ↦ ?_) (TauCeti.Manifold.unitSphereVolume_nonneg n)
  rw [TauCeti.Manifold.modelSine_zero_left]
  exact pow_le_pow_left₀ hr.1 (modelSine_neg_ge_self hε hr.1) (n - 1)

private lemma sinh_le_two_mul_of_nonneg_of_le_half {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 1 / 2) :
    Real.sinh t ≤ 2 * t := by
  have h1t_pos : 0 < 1 - t := by linarith
  have hexp_neg : 1 - t ≤ Real.exp (-t) := by
    simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-t)
  have hexp_pos : Real.exp t ≤ (1 - t)⁻¹ := by
    calc Real.exp t = (Real.exp (-t))⁻¹ := by rw [Real.exp_neg, inv_inv]
      _ ≤ (1 - t)⁻¹ := inv_anti₀ h1t_pos hexp_neg
  have hsinh : Real.sinh t ≤ ((1 - t)⁻¹ - (1 - t)) / 2 := by rw [Real.sinh_eq]; linarith
  refine hsinh.trans ?_
  rw [div_le_iff₀ zero_lt_two]
  have hmul : ((1 - t)⁻¹ - (1 - t)) * (1 - t) = 1 - (1 - t) ^ 2 := by
    rw [sub_mul, inv_mul_cancel₀ h1t_pos.ne', sq]
  have hdiff : (2 * t * 2) * (1 - t) - (1 - (1 - t) ^ 2) = t * (2 - 3 * t) := by ring
  have hle_mul : ((1 - t)⁻¹ - (1 - t)) * (1 - t) ≤ (2 * t * 2) * (1 - t) := by
    linarith [hmul, hdiff, mul_nonneg ht0 (by linarith : 0 ≤ 2 - 3 * t)]
  exact le_of_mul_le_mul_right hle_mul h1t_pos

/-- Small-curvature upper bound: for $\varepsilon \ge 0$ and $R \ge 0$ with
$\varepsilon R^2 \le 1 / 4$, one has $V_{-\varepsilon}(R) \le 2^{n - 1} V_0(R)$. -/
theorem modelBallVolume_neg_le_mul_zero {n : ℕ} {ε R : ℝ} (hε : 0 ≤ ε) (hR : 0 ≤ R)
    (hsmall : ε * R ^ 2 ≤ 1 / 4) :
    TauCeti.Manifold.modelBallVolume n (-ε) R ≤
      (2 : ℝ) ^ (n - 1) * TauCeti.Manifold.modelBallVolume n 0 R := by
  rw [TauCeti.Manifold.modelBallVolume_def, TauCeti.Manifold.modelBallVolume_def,
    TauCeti.Manifold.modelBallRadius_of_nonpos (neg_nonpos.mpr hε) hR,
    TauCeti.Manifold.modelBallRadius_of_nonpos le_rfl hR,
    show (2 : ℝ) ^ (n - 1) * (TauCeti.Manifold.unitSphereVolume n *
      ∫ r in (0 : ℝ)..R, (TauCeti.Manifold.modelSine 0 r) ^ (n - 1)) =
      TauCeti.Manifold.unitSphereVolume n * ((2 : ℝ) ^ (n - 1) *
        ∫ r in (0 : ℝ)..R, (TauCeti.Manifold.modelSine 0 r) ^ (n - 1)) by ring]
  refine mul_le_mul_of_nonneg_left ?_ (TauCeti.Manifold.unitSphereVolume_nonneg n)
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on hR
    (((TauCeti.Manifold.continuous_modelSine (-ε)).pow (n - 1)).intervalIntegrable 0 R)
    ((((TauCeti.Manifold.continuous_modelSine 0).pow (n - 1)).const_mul _).intervalIntegrable 0 R)
    fun r hr ↦ ?_
  rw [TauCeti.Manifold.modelSine_zero_left, ← mul_pow]
  rcases hε.eq_or_lt with rfl | hεpos
  · simp only [neg_zero, TauCeti.Manifold.modelSine_zero_left]
    exact pow_le_pow_left₀ hr.1 (by linarith [hr.1]) (n - 1)
  · have hsq : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hεpos
    rw [TauCeti.Manifold.modelSine_of_neg (neg_lt_zero.mpr hεpos), neg_neg]
    refine pow_le_pow_left₀ (div_nonneg (Real.sinh_nonneg_iff.mpr
      (mul_nonneg hsq.le hr.1)) hsq.le) ?_ (n - 1)
    have hsq_le : (Real.sqrt ε * R) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hε]; linarith
    have hrt : Real.sqrt ε * r ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_left hr.2 hsq.le).trans (abs_le_of_sq_le_sq' hsq_le (by norm_num)).2
    rw [div_le_iff₀ hsq, show 2 * r * Real.sqrt ε = 2 * (Real.sqrt ε * r) by ring]
    exact sinh_le_two_mul_of_nonneg_of_le_half (mul_nonneg hsq.le hr.1) hrt

/-- **Small-Ricci-limit virtual nilpotency criterion**: for every $n \ge 1$, there exists a
scale-invariant threshold $\varepsilon_0 > 0$ depending only on $n$ such that whenever
$\varepsilon \ge 0$, $D > 0$, $\varepsilon D^2 < \varepsilon_0$, and a group $\Gamma$ admits a
finite symmetric generating set $S$ satisfying
$|S^r| \, V_{-\varepsilon}(D) \le V_{-\varepsilon}((3 r + 1) D) \, |S|$ for all $r \ge 1$, the
group $\Gamma$ is virtually nilpotent (`Group.IsVirtuallyNilpotent`). -/
theorem isVirtuallyNilpotent_of_modelBallVolume_cayley_growth.{u} {n : ℕ} (hn : 1 ≤ n) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ (Γ : Type u) [Group Γ] (S : Set Γ), Group.IsFiniteSymmGenSet S →
        ∀ {ε D : ℝ}, 0 ≤ ε → 0 < D → ε * D ^ 2 < ε₀ →
        (∀ r : ℕ, 1 ≤ r →
          ((S ^ r).ncard : ℝ) * TauCeti.Manifold.modelBallVolume n (-ε) D ≤
            TauCeti.Manifold.modelBallVolume n (-ε) ((3 * (r : ℝ) + 1) * D) * (S.ncard : ℝ)) →
        Group.IsVirtuallyNilpotent Γ := by
  obtain ⟨R₀, S₀, -, hBSG⟩ := Group.breuillardGreenTaoBoundedScaleGrowth.{u}
    (C := (2 : ℝ) ^ (3 * n - 1)) (D := (n : ℝ)) (by positivity) (Nat.cast_nonneg n)
  let ε₀ : ℝ := 1 / (4 * (3 * (R₀ : ℝ) + 1) ^ 2)
  refine ⟨ε₀, by positivity, fun Γ _ S hS {ε D} hε hD hεD hgrowth ↦ ?_⟩
  let ε' : ℝ := ε * D ^ 2
  have hε' : 0 ≤ ε' := mul_nonneg hε (sq_nonneg D)
  have hV1_pos : 0 < TauCeti.Manifold.modelBallVolume n (-ε') 1 :=
    TauCeti.Manifold.modelBallVolume_pos hn zero_lt_one
  have hbound : ∀ {m : ℕ}, 1 ≤ m → m ≤ R₀ →
      ((S ^ m).ncard : ℝ) ≤ (2 : ℝ) ^ (3 * n - 1) * (m : ℝ) ^ (n : ℝ) * (S.ncard : ℝ) := by
    intro m hm1 hmR₀
    have hm_cast : (m : ℝ) ≤ (R₀ : ℝ) := by exact_mod_cast hmR₀
    have hsmall : ε' * (3 * (m : ℝ) + 1) ^ 2 ≤ 1 / 4 := by
      have hsq : (3 * (m : ℝ) + 1) ^ 2 ≤ (3 * (R₀ : ℝ) + 1) ^ 2 := by
        nlinarith [Nat.cast_nonneg (α := ℝ) m]
      calc ε' * (3 * (m : ℝ) + 1) ^ 2
          ≤ ε₀ * (3 * (R₀ : ℝ) + 1) ^ 2 := (mul_le_mul_of_nonneg_left hsq hε').trans
            (mul_le_mul_of_nonneg_right hεD.le (sq_nonneg _))
        _ = 1 / 4 := by
            dsimp only [ε₀]; have hne : (3 * (R₀ : ℝ) + 1) ^ 2 ≠ 0 := by positivity
            field_simp [hne]
    have hresc1 : TauCeti.Manifold.modelBallVolume n (-ε) D =
        D ^ n * TauCeti.Manifold.modelBallVolume n (-ε') 1 := by
      simpa only [one_mul, neg_mul, ε'] using
        modelBallVolume_mul_of_nonpos hn (neg_nonpos.mpr hε) zero_le_one hD
    have hrescR : TauCeti.Manifold.modelBallVolume n (-ε) ((3 * (m : ℝ) + 1) * D) =
        D ^ n * TauCeti.Manifold.modelBallVolume n (-ε') (3 * (m : ℝ) + 1) := by
      simpa only [neg_mul, ε'] using
        modelBallVolume_mul_of_nonpos hn (neg_nonpos.mpr hε) (by positivity) hD
    have hm_orig := hgrowth m hm1
    rw [hresc1, hrescR] at hm_orig
    have hm_norm : ((S ^ m).ncard : ℝ) * TauCeti.Manifold.modelBallVolume n (-ε') 1 ≤
        TauCeti.Manifold.modelBallVolume n (-ε') (3 * (m : ℝ) + 1) * (S.ncard : ℝ) :=
      le_of_mul_le_mul_left (by linarith [hm_orig]) (pow_pos hD n)
    have hconst : (2 : ℝ) ^ (n - 1) * (4 * (m : ℝ)) ^ n = (2 : ℝ) ^ (3 * n - 1) * (m : ℝ) ^ n := by
      rw [mul_pow, show (4 : ℝ) ^ n = (2 : ℝ) ^ (2 * n) by
        rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul]]
      rw [← mul_assoc, ← pow_add, show (n - 1) + 2 * n = 3 * n - 1 by omega]
    have hm1' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    have hpow4 : (3 * (m : ℝ) + 1) ^ n ≤ (4 * (m : ℝ)) ^ n :=
      pow_le_pow_left₀ (by positivity) (by linarith) n
    have hvol_up : TauCeti.Manifold.modelBallVolume n (-ε') (3 * (m : ℝ) + 1) ≤
        (2 : ℝ) ^ (3 * n - 1) * (m : ℝ) ^ n * TauCeti.Manifold.modelBallVolume n (-ε') 1 :=
      calc TauCeti.Manifold.modelBallVolume n (-ε') (3 * (m : ℝ) + 1)
          ≤ (2 : ℝ) ^ (n - 1) * TauCeti.Manifold.modelBallVolume n 0 (3 * (m : ℝ) + 1) :=
            modelBallVolume_neg_le_mul_zero hε' (by positivity) hsmall
        _ = (2 : ℝ) ^ (n - 1) * (3 * (m : ℝ) + 1) ^ n * TauCeti.Manifold.modelBallVolume n 0 1 := by
            rw [modelBallVolume_zero_curvature_eq_mul hn (by positivity)]; ring
        _ ≤ (2 : ℝ) ^ (n - 1) * (4 * (m : ℝ)) ^ n * TauCeti.Manifold.modelBallVolume n 0 1 := by
            gcongr; exact (TauCeti.Manifold.modelBallVolume_pos hn zero_lt_one).le
        _ = (2 : ℝ) ^ (3 * n - 1) * (m : ℝ) ^ n * TauCeti.Manifold.modelBallVolume n 0 1 := by
            rw [hconst]
        _ ≤ (2 : ℝ) ^ (3 * n - 1) * (m : ℝ) ^ n * TauCeti.Manifold.modelBallVolume n (-ε') 1 := by
            gcongr; exact modelBallVolume_zero_le_of_nonpos hε' zero_le_one
    have hmul_le : ((S ^ m).ncard : ℝ) * TauCeti.Manifold.modelBallVolume n (-ε') 1 ≤
        ((2 : ℝ) ^ (3 * n - 1) * (m : ℝ) ^ (n : ℝ) * (S.ncard : ℝ)) *
          TauCeti.Manifold.modelBallVolume n (-ε') 1 := by
      rw [Real.rpow_natCast]
      calc ((S ^ m).ncard : ℝ) * TauCeti.Manifold.modelBallVolume n (-ε') 1
          ≤ TauCeti.Manifold.modelBallVolume n (-ε') (3 * (m : ℝ) + 1) * (S.ncard : ℝ) := hm_norm
        _ ≤ ((2 : ℝ) ^ (3 * n - 1) * (m : ℝ) ^ n * TauCeti.Manifold.modelBallVolume n (-ε') 1) *
              (S.ncard : ℝ) := mul_le_mul_of_nonneg_right hvol_up (Nat.cast_nonneg _)
        _ = ((2 : ℝ) ^ (3 * n - 1) * (m : ℝ) ^ n * (S.ncard : ℝ)) *
              TauCeti.Manifold.modelBallVolume n (-ε') 1 := by ring
    exact le_of_mul_le_mul_right hmul_le hV1_pos
  obtain ⟨Λ, hΛfin, hΛstep⟩ := hBSG Γ S hS hbound
  exact (Group.isVirtuallyNilpotent_iff_exists_isNilpotentOfStep Γ).mpr ⟨Λ, S₀, hΛfin, hΛstep⟩

/-- Normalized $D = 1$ specialization of
`Metric.isVirtuallyNilpotent_of_modelBallVolume_cayley_growth`. -/
theorem isVirtuallyNilpotent_of_modelBallVolume_cayley_growth_one.{u} {n : ℕ} (hn : 1 ≤ n) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ (Γ : Type u) [Group Γ] (S : Set Γ), Group.IsFiniteSymmGenSet S →
        ∀ {ε : ℝ}, 0 ≤ ε → ε < ε₀ →
        (∀ r : ℕ, 1 ≤ r →
          ((S ^ r).ncard : ℝ) * TauCeti.Manifold.modelBallVolume n (-ε) 1 ≤
            TauCeti.Manifold.modelBallVolume n (-ε) (3 * (r : ℝ) + 1) * (S.ncard : ℝ)) →
        Group.IsVirtuallyNilpotent Γ := by
  obtain ⟨ε₀, hε₀, hmain⟩ := isVirtuallyNilpotent_of_modelBallVolume_cayley_growth.{u} hn
  refine ⟨ε₀, hε₀, fun Γ _ S hS {ε} hε hlt hgrowth ↦
    hmain Γ S hS hε zero_lt_one (by simpa using hlt) fun r hr ↦ ?_⟩
  simpa only [mul_one] using hgrowth r hr

/-- **Dirichlet–Bishop–Gromov virtual nilpotency criterion**: if a group $\Gamma$ acts metrically
properly by isometries on a geodesic measure space $(X, \mu)$ whose Dirichlet domain lies in
$\overline{B}(x_0, D)$ ($D > 0$), $\mu(\mathrm{fundamentalFrontier}\ \Gamma\ D(x_0)) = 0$,
$0 < \mu(B(x_0, D))$, $\mu(D(x_0)) < \infty$, and relative ball volume ratios are dominated by
$V_{-\varepsilon}$ with $\varepsilon D^2 < \varepsilon_0(n)$, then $\Gamma$ is finitely generated
and virtually nilpotent. -/
theorem isVirtuallyNilpotent_of_dirichletDomain_modelBallVolume_le.{u, v} {n : ℕ} (hn : 1 ≤ n) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ (Γ : Type u) [Group Γ] (X : Type v) [PseudoMetricSpace X] [MulAction Γ X]
        [IsIsometricSMul Γ X] [TauCeti.IsGeodesicSpace X] [MeasurableSpace X]
        [OpensMeasurableSpace X] (μ : MeasureTheory.Measure X) [SMulInvariantMeasure Γ X μ]
        (x₀ : X) {ε D : ℝ},
        MulAction.IsMetricallyProperAction Γ X →
        (∀ p ∈ TauCeti.dirichletDomain Γ x₀, dist p x₀ ≤ D) →
        0 < μ (Metric.ball x₀ D) →
        μ (TauCeti.dirichletDomain Γ x₀) < ⊤ →
        μ (MeasureTheory.fundamentalFrontier Γ (TauCeti.dirichletDomain Γ x₀)) = 0 →
        0 ≤ ε → 0 < D → ε * D ^ 2 < ε₀ →
        (∀ r : ℕ, 1 ≤ r →
          (μ (Metric.closedBall x₀ ((3 * (r : ℝ) + 1) * D))).toReal *
              TauCeti.Manifold.modelBallVolume n (-ε) D ≤
            TauCeti.Manifold.modelBallVolume n (-ε) ((3 * (r : ℝ) + 1) * D) *
              (μ (Metric.ball x₀ D)).toReal) →
        Group.FG Γ ∧ Group.IsVirtuallyNilpotent Γ := by
  obtain ⟨ε₀, hε₀, hmain⟩ := isVirtuallyNilpotent_of_modelBallVolume_cayley_growth.{u} hn
  refine ⟨ε₀, hε₀, fun Γ _ X _ _ _ _ _ _ μ _ x₀ {ε D} hprop hbound hpos hfin hbdd hε hD hεD
      hBG ↦ ?_⟩
  have hS : Group.IsFiniteSymmGenSet (dirichletGenSet Γ x₀ D) :=
    isFiniteSymmGenSet_dirichletGenSet hprop x₀ hbound
  refine ⟨hS.fg, hmain Γ (dirichletGenSet Γ x₀ D) hS hε hD hεD fun r hr ↦ ?_⟩
  have hball_lt : μ (Metric.ball x₀ D) < ⊤ :=
    (measure_mono Metric.ball_subset_closedBall).trans_lt (by
      simpa using measure_closedBall_mul_lt_top_of_dirichletDomain hprop μ x₀ hbound hfin 1)
  have hball_pos : 0 < (μ (Metric.ball x₀ D)).toReal := ENNReal.toReal_pos hpos.ne' hball_lt.ne
  have hV_pos : 0 < TauCeti.Manifold.modelBallVolume n (-ε) D :=
    TauCeti.Manifold.modelBallVolume_pos hn hD
  have hCG := ncard_pow_dirichletGenSet_mul_toReal_measure_ball_le hprop μ x₀ hbound hfin hbdd r
  have h1 : ((dirichletGenSet Γ x₀ D ^ r).ncard : ℝ) * TauCeti.Manifold.modelBallVolume n (-ε) D *
      (μ (Metric.ball x₀ D)).toReal ≤
      (μ (Metric.closedBall x₀ ((3 * (r : ℝ) + 1) * D))).toReal *
        TauCeti.Manifold.modelBallVolume n (-ε) D * ((dirichletGenSet Γ x₀ D).ncard : ℝ) := by
    calc _ = (((dirichletGenSet Γ x₀ D ^ r).ncard : ℝ) * (μ (Metric.ball x₀ D)).toReal) *
            TauCeti.Manifold.modelBallVolume n (-ε) D := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hCG hV_pos.le
      _ = _ := by ring
  have h2 : (μ (Metric.closedBall x₀ ((3 * (r : ℝ) + 1) * D))).toReal *
      TauCeti.Manifold.modelBallVolume n (-ε) D * ((dirichletGenSet Γ x₀ D).ncard : ℝ) ≤
      TauCeti.Manifold.modelBallVolume n (-ε) ((3 * (r : ℝ) + 1) * D) *
        ((dirichletGenSet Γ x₀ D).ncard : ℝ) * (μ (Metric.ball x₀ D)).toReal := by
    calc _ ≤ (TauCeti.Manifold.modelBallVolume n (-ε) ((3 * (r : ℝ) + 1) * D) *
            (μ (Metric.ball x₀ D)).toReal) * ((dirichletGenSet Γ x₀ D).ncard : ℝ) :=
          mul_le_mul_of_nonneg_right (hBG r hr) (Nat.cast_nonneg _)
      _ = _ := by ring
  exact le_of_mul_le_mul_right (h1.trans h2) hball_pos

end ModelBallVolumeAndNilpotency

/-! ### Positive and Negative `[Nontrivial]` Witnesses -/

section DirichletWitnesses

@[instance_reducible]
private def addCastMulAction (A : Type*) [AddGroup A] (castHom : A →+ ℝ) :
    MulAction (Multiplicative A) ℝ where
  smul g x := castHom g.toAdd + x
  one_smul x := by change castHom (1 : Multiplicative A).toAdd + x = x; simp
  mul_smul g h x := by
    change castHom (g * h).toAdd + x = castHom g.toAdd + (castHom h.toAdd + x)
    rw [toAdd_mul, map_add, add_assoc]

private lemma addCastIsIsometricSMul (A : Type*) [AddGroup A] (castHom : A →+ ℝ) :
    @IsIsometricSMul (Multiplicative A) ℝ _ (addCastMulAction A castHom).toSMul :=
  let _ : MulAction (Multiplicative A) ℝ := addCastMulAction A castHom
  ⟨fun g ↦ Isometry.of_dist_eq fun x y ↦ by
    change dist (castHom g.toAdd + x) (castHom g.toAdd + y) = dist x y; simp [Real.dist_eq]⟩

/-- Positive `[Nontrivial]` witness: `Multiplicative ℤ` acting by integer translations on
$\mathbb{R}$ is metrically proper, has `TauCeti.dirichletDomain (Multiplicative ℤ) 0 =
Set.Icc (-1 / 2) (1 / 2)` and fundamental interior `Set.Ioo (-1 / 2) (1 / 2)`, forms a
`MeasureTheory.IsFundamentalDomain` for `MeasureTheory.volume`, has `Group.IsFiniteSymmGenSet`
Dirichlet generating set at radius $D = 1 / 2$, and is virtually nilpotent. -/
theorem exists_dirichletDomain_int_real :
    ∃ (_ : MulAction (Multiplicative ℤ) ℝ) (_ : IsIsometricSMul (Multiplicative ℤ) ℝ),
      MulAction.IsMetricallyProperAction (Multiplicative ℤ) ℝ ∧
      TauCeti.dirichletDomain (Multiplicative ℤ) (0 : ℝ) = Set.Icc (-1 / 2) (1 / 2) ∧
      MeasureTheory.fundamentalInterior (Multiplicative ℤ)
          (TauCeti.dirichletDomain (Multiplicative ℤ) (0 : ℝ)) = Set.Ioo (-1 / 2) (1 / 2) ∧
      dirichletGenSet (Multiplicative ℤ) (0 : ℝ) (1 / 2) =
        {Multiplicative.ofAdd (-1), 1, Multiplicative.ofAdd 1} ∧
      Group.IsFiniteSymmGenSet (dirichletGenSet (Multiplicative ℤ) (0 : ℝ) (1 / 2)) ∧
      MeasureTheory.IsFundamentalDomain (Multiplicative ℤ)
        (TauCeti.dirichletDomain (Multiplicative ℤ) (0 : ℝ)) MeasureTheory.volume ∧
      Group.IsVirtuallyNilpotent (Multiplicative ℤ) := by
  let act := addCastMulAction ℤ (Int.castAddHom ℝ)
  let _ : MulAction (Multiplicative ℤ) ℝ := act
  have hiso : IsIsometricSMul (Multiplicative ℤ) ℝ := addCastIsIsometricSMul ℤ (Int.castAddHom ℝ)
  have hprop : MulAction.IsMetricallyProperAction (Multiplicative ℤ) ℝ := by
    refine MulAction.isMetricallyProperAction_iff_of_nonneg.mpr fun x {R} _ ↦ ?_
    let N : ℤ := ⌊R⌋ + 1
    refine ((Set.finite_Icc (-N) N).image Multiplicative.ofAdd).subset fun g hg ↦ ?_
    change |(g.toAdd : ℝ) + x - x| ≤ R at hg; rw [add_sub_cancel_right, abs_le] at hg
    have hhi : (g.toAdd : ℝ) < (N : ℝ) := by dsimp [N]; push_cast; linarith [Int.lt_floor_add_one R]
    have hlo : ((-N : ℤ) : ℝ) < (g.toAdd : ℝ) := by
      dsimp [N]; push_cast; linarith [Int.lt_floor_add_one R]
    exact ⟨g.toAdd, ⟨(Int.cast_lt.mp hlo).le, (Int.cast_lt.mp hhi).le⟩, rfl⟩
  have hD_eq : TauCeti.dirichletDomain (Multiplicative ℤ) (0 : ℝ) = Set.Icc (-1 / 2) (1 / 2) := by
    ext p; rw [TauCeti.mem_dirichletDomain, Set.mem_Icc]
    refine ⟨fun hp ↦ ?_, fun ⟨hlo, hhi⟩ g ↦ ?_⟩
    · have h1 := hp (Multiplicative.ofAdd (1 : ℤ))
      have hm1 := hp (Multiplicative.ofAdd (-1 : ℤ))
      change |p - 0| ≤ |p - (((1 : ℤ) : ℝ) + 0)| at h1
      change |p - 0| ≤ |p - (((-1 : ℤ) : ℝ) + 0)| at hm1
      simp only [sub_zero, add_zero, Int.cast_one, Int.cast_neg] at h1 hm1
      have hs1 : p ^ 2 ≤ (p - 1) ^ 2 := by simpa only [sq_abs] using sq_le_sq.mpr h1
      have hsm1 : p ^ 2 ≤ (p - (-1)) ^ 2 := by simpa only [sq_abs] using sq_le_sq.mpr hm1
      exact ⟨by linarith, by linarith⟩
    · change |p - 0| ≤ |p - ((g.toAdd : ℝ) + 0)|; rw [sub_zero, add_zero]
      rcases lt_trichotomy g.toAdd 0 with hg | hg | hg
      · have hg_le : (g.toAdd : ℝ) ≤ -1 := by exact_mod_cast (show g.toAdd ≤ -1 by omega)
        exact (abs_le.mpr ⟨by linarith, by linarith⟩).trans (le_abs_self _)
      · simp [hg]
      · have hg_ge : (1 : ℝ) ≤ g.toAdd := by exact_mod_cast (show 1 ≤ g.toAdd by omega)
        exact (abs_le.mpr ⟨by linarith, by linarith⟩).trans (neg_le_abs _)
  have hO_eq : MeasureTheory.fundamentalInterior (Multiplicative ℤ)
      (TauCeti.dirichletDomain (Multiplicative ℤ) (0 : ℝ)) = Set.Ioo (-1 / 2) (1 / 2) := by
    ext p; rw [mem_fundamentalInterior_dirichletDomain_iff, Set.mem_Ioo]
    refine ⟨fun hp ↦ ?_, fun ⟨hlo, hhi⟩ g hg ↦ ?_⟩
    · have h1 := hp (Multiplicative.ofAdd (1 : ℤ)) (by decide)
      have hm1 := hp (Multiplicative.ofAdd (-1 : ℤ)) (by decide)
      change |p - 0| < |p - (((1 : ℤ) : ℝ) + 0)| at h1
      change |p - 0| < |p - (((-1 : ℤ) : ℝ) + 0)| at hm1
      simp only [sub_zero, add_zero, Int.cast_one, Int.cast_neg] at h1 hm1
      have hs1 : p ^ 2 < (p - 1) ^ 2 := by simpa only [sq_abs] using sq_lt_sq.mpr h1
      have hsm1 : p ^ 2 < (p - (-1)) ^ 2 := by simpa only [sq_abs] using sq_lt_sq.mpr hm1
      exact ⟨by linarith, by linarith⟩
    · change |p - 0| < |p - ((g.toAdd : ℝ) + 0)|; rw [sub_zero, add_zero]
      have hg_ne : g.toAdd ≠ 0 := fun hz ↦ hg (Multiplicative.toAdd.injective (by simpa using hz))
      rcases lt_or_gt_of_ne hg_ne with hneg | hpos
      · have hg_le : (g.toAdd : ℝ) ≤ -1 := by exact_mod_cast (show g.toAdd ≤ -1 by omega)
        exact (abs_lt.mpr ⟨by linarith, by linarith⟩).trans_le (le_abs_self _)
      · have hg_ge : (1 : ℝ) ≤ g.toAdd := by exact_mod_cast (show 1 ≤ g.toAdd by omega)
        exact (abs_lt.mpr ⟨by linarith, by linarith⟩).trans_le (neg_le_abs _)
  have hS_eq : dirichletGenSet (Multiplicative ℤ) (0 : ℝ) (1 / 2) =
      {Multiplicative.ofAdd (-1), 1, Multiplicative.ofAdd 1} := by
    ext g
    rw [mem_dirichletGenSet_iff, Set.mem_insert_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    change |((g.toAdd : ℝ) + 0) - 0| ≤ 3 * (1 / 2) ↔ _; rw [add_zero, sub_zero]
    refine ⟨fun hg ↦ ?_, by rintro (rfl | rfl | rfl) <;> norm_num⟩
    rw [abs_le] at hg
    have hlo : -2 < g.toAdd := by exact_mod_cast (show (-2 : ℝ) < g.toAdd by linarith)
    have hhi : g.toAdd < 2 := by exact_mod_cast (show (g.toAdd : ℝ) < 2 by linarith)
    rcases (by omega : g.toAdd = -1 ∨ g.toAdd = 0 ∨ g.toAdd = 1) with h | h | h
    · left; exact Multiplicative.toAdd.injective (by simp [h])
    · right; left; exact Multiplicative.toAdd.injective (by simp [h])
    · right; right; exact Multiplicative.toAdd.injective (by simp [h])
  have hbound :
      ∀ p ∈ TauCeti.dirichletDomain (Multiplicative ℤ) (0 : ℝ), dist p (0 : ℝ) ≤ 1 / 2 := by
    intro p hp; rw [hD_eq, Set.mem_Icc] at hp; rw [Real.dist_eq, sub_zero, abs_le]
    exact ⟨by linarith, by linarith⟩
  have hinv : SMulInvariantMeasure (Multiplicative ℤ) ℝ MeasureTheory.volume :=
    ⟨fun g s _ ↦ MeasureTheory.measure_preimage_add MeasureTheory.volume (g.toAdd : ℝ) s⟩
  have hbdd : MeasureTheory.volume (MeasureTheory.fundamentalFrontier (Multiplicative ℤ)
      (TauCeti.dirichletDomain (Multiplicative ℤ) (0 : ℝ))) = 0 := by
    rw [← MeasureTheory.sdiff_fundamentalInterior, hO_eq, hD_eq]
    refine measure_mono_null (fun p hp ↦ ?_) (MeasureTheory.measure_union_null
      (MeasureTheory.measure_singleton (-1 / 2 : ℝ)) (MeasureTheory.measure_singleton (1 / 2 : ℝ)))
    rcases hp with ⟨⟨h1, h2⟩, hnot⟩
    by_cases hp1 : p = -1 / 2
    · exact Or.inl hp1
    · exact Or.inr (le_antisymm h2 (by by_contra hlt; exact hnot ⟨lt_of_le_of_ne h1
        (fun heq ↦ hp1 heq.symm), not_le.mp hlt⟩))
  exact ⟨act, hiso, hprop, hD_eq, hO_eq, hS_eq, isFiniteSymmGenSet_dirichletGenSet hprop (0 : ℝ)
    hbound, isFundamentalDomain_dirichletDomain_of_isMetricallyProperAction hprop
      MeasureTheory.volume (0 : ℝ) hbdd,
    (Group.isVirtuallyNilpotent_iff_exists_isNilpotentOfStep _).mpr ⟨⊤, 1, inferInstance,
      (Group.isNilpotentOfStep_congr Subgroup.topEquiv).mpr
        (Group.isNilpotentOfStep_one_of_commGroup _)⟩⟩

/-- Positive `[Nontrivial]` witness: applying
`Metric.hasBoundedFourOnePacking_of_measure_ball_le` to Lebesgue measure `volume` on $\mathbb{R}$
produces `Metric.HasBoundedFourOnePacking ℝ 10`. -/
theorem hasBoundedFourOnePacking_real_of_volume : HasBoundedFourOnePacking ℝ 10 := by
  refine hasBoundedFourOnePacking_of_measure_ball_le MeasureTheory.volume
    (fun x q _ ↦ ?_) (fun x ↦ ?_) (fun x q _ ↦ ?_)
  · rw [Real.volume_ball]; norm_num
  · rw [Real.volume_ball]; exact ENNReal.ofReal_lt_top
  · rw [Real.volume_ball, Real.volume_ball]; norm_num

/-- Negative `[Nontrivial]` witness (dropping `MulAction.IsMetricallyProperAction`):
`Multiplicative ℚ` acting isometrically by rational translations on $\mathbb{R}$ fails
`MulAction.IsMetricallyProperAction`, collapses both `TauCeti.dirichletDomain` and its
`MeasureTheory.fundamentalInterior` at $0$ to $\{0\}$ (not open in $\mathbb{R}$), fails
covering $\bigcup_\gamma \gamma \cdot D = \mathbb{R}$, and gives infinite `dirichletGenSet`. -/
theorem exists_not_open_fundamentalInterior_rat_real :
    ∃ (_ : MulAction (Multiplicative ℚ) ℝ) (_ : IsIsometricSMul (Multiplicative ℚ) ℝ),
      ¬ MulAction.IsMetricallyProperAction (Multiplicative ℚ) ℝ ∧
      TauCeti.dirichletDomain (Multiplicative ℚ) (0 : ℝ) = {0} ∧
      MeasureTheory.fundamentalInterior (Multiplicative ℚ)
        (TauCeti.dirichletDomain (Multiplicative ℚ) (0 : ℝ)) = {0} ∧
      ¬ IsOpen (MeasureTheory.fundamentalInterior (Multiplicative ℚ)
        (TauCeti.dirichletDomain (Multiplicative ℚ) (0 : ℝ))) ∧
      (⋃ γ : Multiplicative ℚ, γ • TauCeti.dirichletDomain (Multiplicative ℚ) (0 : ℝ)) ≠
        Set.univ ∧
      ¬ Group.IsFiniteSymmGenSet (dirichletGenSet (Multiplicative ℚ) (0 : ℝ) 1) := by
  let act := addCastMulAction ℚ (Rat.castHom ℝ)
  let _ : MulAction (Multiplicative ℚ) ℝ := act
  have hiso : IsIsometricSMul (Multiplicative ℚ) ℝ := addCastIsIsometricSMul ℚ (Rat.castHom ℝ)
  let ι : ℕ → Multiplicative ℚ := fun k ↦ Multiplicative.ofAdd (1 / ((k : ℚ) + 1))
  have hinj : Function.Injective ι := fun a b hab ↦ by
    simpa [one_div] using congrArg (·⁻¹) (Multiplicative.ofAdd.injective hab)
  have hnot_prop : ¬ MulAction.IsMetricallyProperAction (Multiplicative ℚ) ℝ := fun h ↦ by
    have hrange : Set.range ι ⊆ MulAction.orbitReturnSet (Multiplicative ℚ) (0 : ℝ) 1 := by
      rintro _ ⟨k, rfl⟩; change |((1 / ((k : ℚ) + 1) : ℚ) : ℝ) + 0 - 0| ≤ 1
      push_cast; rw [add_zero, sub_zero, abs_of_pos (by positivity)]
      exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)
    exact Set.infinite_univ
      (((h 0 1).subset hrange).preimage hinj.injOn |>.subset fun k _ ↦ ⟨k, rfl⟩)
  have hD_eq : TauCeti.dirichletDomain (Multiplicative ℚ) (0 : ℝ) = {0} := by
    ext p; rw [TauCeti.mem_dirichletDomain, Set.mem_singleton_iff]
    refine ⟨fun hp ↦ ?_, fun hp q ↦ by rw [hp, dist_self]; exact dist_nonneg⟩
    by_contra hp0
    obtain ⟨q, hq⟩ := Rat.denseRange_cast.exists_mem_open
      (Metric.isOpen_ball (x := p) (ε := |p|)) (Metric.nonempty_ball.mpr (abs_pos.mpr hp0))
    have hq_dist : |p - (q : ℝ)| < |p| := by
      simpa only [Real.dist_eq] using Metric.mem_ball'.mp hq
    have hpq := hp (Multiplicative.ofAdd q)
    change |p - 0| ≤ |p - ((q : ℝ) + 0)| at hpq; rw [sub_zero, add_zero] at hpq; linarith
  have hO_eq : MeasureTheory.fundamentalInterior (Multiplicative ℚ)
      (TauCeti.dirichletDomain (Multiplicative ℚ) (0 : ℝ)) = {0} := by
    refine Set.Subset.antisymm (hD_eq ▸ MeasureTheory.fundamentalInterior_subset) ?_
    rintro p rfl; rw [mem_fundamentalInterior_dirichletDomain_iff]; intro γ hγ
    rw [dist_self]; change 0 < |0 - ((γ.toAdd : ℝ) + 0)|
    rw [zero_sub, add_zero, abs_neg, abs_pos, ne_eq, Rat.cast_eq_zero]
    exact fun hz ↦ hγ (Multiplicative.toAdd.injective (by simpa using hz))
  have hnot_open : ¬ IsOpen (MeasureTheory.fundamentalInterior (Multiplicative ℚ)
      (TauCeti.dirichletDomain (Multiplicative ℚ) (0 : ℝ))) := fun hopen ↦ by
    rw [hO_eq] at hopen
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen 0 (Set.mem_singleton 0)
    have hzero : ε / 2 = 0 := Set.mem_singleton_iff.mp (hball (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]; linarith))
    linarith
  have hnot_cov :
      (⋃ γ : Multiplicative ℚ, γ • TauCeti.dirichletDomain (Multiplicative ℚ) (0 : ℝ)) ≠
        Set.univ := fun heq ↦ by
    have hsqrt : Real.sqrt 2 ∈
        ⋃ γ : Multiplicative ℚ, γ • TauCeti.dirichletDomain (Multiplicative ℚ) (0 : ℝ) :=
      heq.symm ▸ Set.mem_univ _
    rw [hD_eq, Set.mem_iUnion] at hsqrt
    obtain ⟨γ, y, hy, hy_eq⟩ := hsqrt; rw [Set.mem_singleton_iff] at hy; subst hy
    change (γ.toAdd : ℝ) + 0 = Real.sqrt 2 at hy_eq; rw [add_zero] at hy_eq
    exact irrational_sqrt_two ⟨γ.toAdd, hy_eq⟩
  have hnot_fin : ¬ Group.IsFiniteSymmGenSet (dirichletGenSet (Multiplicative ℚ) (0 : ℝ) 1) :=
    fun hS ↦ by
      have hrange : Set.range ι ⊆ dirichletGenSet (Multiplicative ℚ) (0 : ℝ) 1 := by
        rintro _ ⟨k, rfl⟩; rw [mem_dirichletGenSet_iff]
        change |((1 / ((k : ℚ) + 1) : ℚ) : ℝ) + 0 - 0| ≤ 3 * 1
        push_cast; rw [add_zero, sub_zero, abs_of_pos (by positivity)]
        exact (div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
          (by positivity)).trans (by norm_num)
      exact Set.infinite_univ
        ((hS.finite.subset hrange).preimage hinj.injOn |>.subset fun k _ ↦ ⟨k, rfl⟩)
  exact ⟨act, hiso, hnot_prop, hD_eq, hO_eq, hnot_open, hnot_cov, hnot_fin⟩

/-- Negative `[Nontrivial]` witness: because `FreeGroup (Fin 2)` is not virtually nilpotent, for
any dimension $n \ge 1$ and any sufficiently small negative curvature bound $-\varepsilon \in
(-\varepsilon_0, 0]$ relative to scale $D > 0$ ($\varepsilon D^2 < \varepsilon_0$), the Cayley
balls of `Group.freeGroupFin2SymmGenSet` must exceed the `TauCeti.Manifold.modelBallVolume`
ratio at some finite radius $r \ge 1$. -/
theorem exists_gt_modelBallVolume_cayley_growth_freeGroup_fin_two {n : ℕ} (hn : 1 ≤ n) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ {ε D : ℝ}, 0 ≤ ε → 0 < D → ε * D ^ 2 < ε₀ →
        ∃ r : ℕ, 1 ≤ r ∧
          TauCeti.Manifold.modelBallVolume n (-ε) ((3 * (r : ℝ) + 1) * D) *
            (Group.freeGroupFin2SymmGenSet.ncard : ℝ) <
            ((Group.freeGroupFin2SymmGenSet ^ r).ncard : ℝ) *
              TauCeti.Manifold.modelBallVolume n (-ε) D := by
  obtain ⟨ε₀, hε₀, hmain⟩ := isVirtuallyNilpotent_of_modelBallVolume_cayley_growth.{0} hn
  refine ⟨ε₀, hε₀, fun {ε D} hε hD hεD ↦ ?_⟩
  by_contra! hle
  exact Group.not_isVirtuallyNilpotent_freeGroup_fin_two
    (hmain (FreeGroup (Fin 2)) Group.freeGroupFin2SymmGenSet
      Group.isFiniteSymmGenSet_freeGroupFin2SymmGenSet hε hD hεD hle)

end DirichletWitnesses

end Metric

end
