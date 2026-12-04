module

public import PaperLib.Analysis.MetricGraph.MorseHopf
public import PaperLib.Analysis.MetricGraph.NoncompactSobolev

import PaperLib.Analysis.MetricGraph.Metric
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Compactly Supported Sobolev Density and Morse Index Invariance on Noncompact Metric Graphs

This module develops compactly supported test functions in `G.NoncompactGraphH1` on noncompact
metric multigraphs `G : MetricGraph V BEdge Ray`, topological equivalence with
`HasCompactSupport`, smooth/piecewise-affine ray cutoffs, norm density, and dense-subspace
variational Morse index invariance:

1. **Compactly supported submodule (`compactSupportSubmodule`)**:
   `NoncompactGraphH1.HasBoundedRaySupport`, `NoncompactGraphH1.compactSupportSubmodule`, and the
   exact topological characterization `NoncompactGraphH1.hasCompactSupport_toPointFun_iff`.
2. **Ray cutoff operator, norm density, and Morse index invariance**:
   `NoncompactGraphH1.cutoffRay`, `NoncompactGraphH1.tendsto_cutoffRay_nat`,
   `NoncompactGraphH1.dense_compactSupportSubmodule`, and
   `NoncompactGraphH1.enatMorseIndex_compactSupport_eq`.
3. **Non-vacuity witness**:
   `NoncompactGraphH1.exists_oneEdgeOneRay_compactSupport_witness`.
-/

public section

namespace MetricGraph

open Filter MeasureTheory Set TopologicalSpace Topology
open scoped ENNReal Interval

namespace NoncompactGraphH1

section CompactSupport

variable {V BEdge Ray : Type*} {G : MetricGraph V BEdge Ray}

/-- Predicate asserting that `u : G.NoncompactGraphH1` vanishes outside `[0, R]` on every ray for
some `R ≥ 0`. -/
def HasBoundedRaySupport (u : G.NoncompactGraphH1) : Prop :=
  ∃ R ≥ 0, ∀ (r : Ray) {x : ℝ}, R ≤ x → rayRep u r x = 0

/-- Definitional unfolding of `NoncompactGraphH1.HasBoundedRaySupport`. -/
theorem hasBoundedRaySupport_def (u : G.NoncompactGraphH1) :
    HasBoundedRaySupport u = ∃ R ≥ 0, ∀ (r : Ray) {x : ℝ}, R ≤ x → rayRep u r x = 0 := by
  unfold HasBoundedRaySupport; rfl

/-- Characterization of `NoncompactGraphH1.HasBoundedRaySupport`. -/
@[grind =]
theorem hasBoundedRaySupport_iff {u : G.NoncompactGraphH1} :
    HasBoundedRaySupport u ↔ ∃ R ≥ 0, ∀ (r : Ray) {x : ℝ}, R ≤ x → rayRep u r x = 0 := by
  unfold HasBoundedRaySupport; exact Iff.rfl

/-- The linear subspace of elements of `G.NoncompactGraphH1` with bounded ray support. -/
noncomputable def compactSupportSubmodule (G : MetricGraph V BEdge Ray) :
    Submodule ℝ G.NoncompactGraphH1 where
  carrier := {u | HasBoundedRaySupport u}
  add_mem' := fun {u v} ⟨R₁, hR₁, hu⟩ ⟨R₂, hR₂, hv⟩ ↦
    ⟨max R₁ R₂, le_max_of_le_left hR₁, fun r {x} hx ↦ by
      rw [rayRep_add, hu r ((le_max_left R₁ R₂).trans hx), hv r ((le_max_right R₁ R₂).trans hx),
        add_zero]⟩
  zero_mem' := ⟨0, le_rfl, fun r {_} _ ↦ rayRep_zero r _⟩
  smul_mem' := fun c {u} ⟨R, hR, hu⟩ ↦
    ⟨R, hR, fun r {x} hx ↦ by rw [rayRep_smul, hu r hx, mul_zero]⟩

/-- Membership in `NoncompactGraphH1.compactSupportSubmodule G` is `HasBoundedRaySupport`. -/
@[simp, grind =]
theorem mem_compactSupportSubmodule_iff {u : G.NoncompactGraphH1} :
    u ∈ compactSupportSubmodule G ↔ HasBoundedRaySupport u := by
  change u ∈ (compactSupportSubmodule G).carrier ↔ _; unfold compactSupportSubmodule; exact Iff.rfl

/-- Exact topological characterization of `compactSupportSubmodule`: on a connected metric
multigraph with finitely many bounded edges and rays, `toPointFun u` has compact support in
`G.Point` if and only if `u ∈ compactSupportSubmodule G`. -/
theorem hasCompactSupport_toPointFun_iff [Fact G.IsConnected] [Finite BEdge] [Finite Ray]
    (u : G.NoncompactGraphH1) :
    HasCompactSupport (toPointFun u) ↔ u ∈ compactSupportSubmodule G := by
  have hfinV : Finite V := (Fact.out : G.IsConnected).finite_of_finite_edges
  constructor
  · intro hcs
    have hbdd : Bornology.IsBounded (tsupport (toPointFun u)) := hcs.isCompact.isBounded
    by_cases hR : Nonempty Ray
    · obtain ⟨r₀⟩ := hR
      obtain ⟨C, hC⟩ := hbdd.subset_closedBall (.vertex (G.rayOrigin r₀))
      let _ := Fintype.ofFinite Ray
      let D : ℝ := ∑ r : Ray, dist (Point.vertex (G.rayOrigin r) : G.Point)
        (.vertex (G.rayOrigin r₀))
      refine mem_compactSupportSubmodule_iff.mpr
        ⟨max (max C 0 + D + 1) 0, le_max_right _ _, fun r {x} hx ↦ ?_⟩
      have hx0 : 0 ≤ x := (le_max_right _ _).trans hx
      have hnot : G.rayMap r x ∉ tsupport (toPointFun u) := fun hmem ↦ by
        have hdist : dist (G.rayMap r x) (.vertex (G.rayOrigin r₀)) ≤ C :=
          Metric.mem_closedBall.mp (hC hmem)
        have htri := dist_triangle (G.rayMap r x) (.vertex (G.rayOrigin r₀))
          (.vertex (G.rayOrigin r))
        have hray : dist (G.rayMap r x) (.vertex (G.rayOrigin r)) = x := by
          rw [← G.rayMap_zero r, G.dist_rayMap_eq_abs_sub r hx0 le_rfl, zero_sub, _root_.abs_neg,
            abs_of_nonneg hx0]
        have hsingle : dist (Point.vertex (G.rayOrigin r) : G.Point)
            (.vertex (G.rayOrigin r₀)) ≤ D :=
          Finset.single_le_sum (f := fun r' : Ray ↦
            dist (Point.vertex (G.rayOrigin r') : G.Point) (.vertex (G.rayOrigin r₀)))
            (fun _ _ ↦ dist_nonneg) (Finset.mem_univ r)
        rw [dist_comm (Point.vertex (G.rayOrigin r₀) : G.Point) (.vertex (G.rayOrigin r))] at htri
        linarith [le_max_left (max C 0 + D + 1) 0, le_max_left C 0]
      have hzero : toPointFun u (G.rayMap r x) = 0 := image_eq_zero_of_notMem_tsupport hnot
      rwa [toPointFun_rayMap u r hx0] at hzero
    · exact mem_compactSupportSubmodule_iff.mpr ⟨0, le_rfl, fun r _ ↦ (hR ⟨r⟩).elim⟩
  · intro hmem
    obtain ⟨R, _, hu⟩ := mem_compactSupportSubmodule_iff.mp hmem
    let K : Set G.Point := G.vertexSet ∪ G.compactCore ∪ ⋃ r : Ray, G.rayMap r '' Icc 0 R
    have hK_cpt : IsCompact K :=
      ((Set.finite_range Point.vertex).isCompact.union G.isCompact_compactCore).union
        (isCompact_iUnion fun r ↦ isCompact_Icc.image (G.continuous_rayMap r))
    refine HasCompactSupport.of_support_subset_isCompact hK_cpt fun x hx ↦ ?_
    cases x with
    | vertex v => exact Or.inl (Or.inl ⟨v, rfl⟩)
    | edge e t =>
      exact Or.inl (Or.inr (G.mem_compactCore_iff.mpr
        ⟨e, G.openEdgeSet_subset_closedEdgeSet e ⟨t, rfl⟩⟩))
    | ray r t =>
      refine Or.inr (Set.mem_iUnion.mpr ⟨r, t.1, ⟨t.2.le, ?_⟩, G.rayMap_coe_Ioi r t⟩)
      by_contra hgt
      have h0 : toPointFun u (.ray r t) = 0 := by
        rw [← G.rayMap_coe_Ioi r t, toPointFun_rayMap u r t.2.le]
        exact hu r (le_of_not_ge hgt)
      exact hx h0

private noncomputable def rayCutoffFun (R : ℝ) (x : ℝ) : ℝ :=
  if x ≤ R then 1 else if x ≤ 2 * R then (2 * R - x) / R else 0

private noncomputable def rayCutoffDeriv (R : ℝ) (x : ℝ) : ℝ :=
  if x ≤ R then 0 else if x ≤ 2 * R then -(1 / R) else 0

private lemma continuousOn_rayCutoffFun {R : ℝ} (hR : 0 < R) :
    ContinuousOn (rayCutoffFun R) (Ici 0) := by
  have h1 : ContinuousOn (fun x : ℝ ↦ if x ≤ R then (1 : ℝ) else (2 * R - x) / R)
      (Icc 0 (2 * R)) := by
    rw [show Icc 0 (2 * R) = Icc 0 R ∪ Icc R (2 * R) from
      (Icc_union_Icc_eq_Icc hR.le (by linarith)).symm,
      continuousOn_union_iff_of_isClosed isClosed_Icc isClosed_Icc]
    refine ⟨(continuousOn_const (c := (1 : ℝ))).congr fun x hx ↦ by simp [hx.2],
      (by fun_prop : Continuous fun x : ℝ ↦ (2 * R - x) / R).continuousOn.congr fun x hx ↦ ?_⟩
    by_cases hle : x ≤ R
    · have hEq : x = R := le_antisymm hle hx.1
      rw [hEq]; simp only [le_refl, ↓reduceIte]; field_simp [hR.ne']; ring
    · simp [hle]
  have h2 : ContinuousOn (rayCutoffFun R) (Icc 0 (2 * R) ∪ Ici (2 * R)) := by
    rw [continuousOn_union_iff_of_isClosed isClosed_Icc isClosed_Ici]
    refine ⟨h1.congr fun x hx ↦ by simp [rayCutoffFun, hx.2],
      (continuousOn_const (c := (0 : ℝ))).congr fun x hx ↦ ?_⟩
    by_cases hle : x ≤ 2 * R
    · have hEq : x = 2 * R := le_antisymm hle hx
      rw [hEq]; simp [rayCutoffFun, not_le.mpr (by linarith : R < 2 * R)]
    · simp [rayCutoffFun, hle, not_le.mpr ((by linarith : R < 2 * R).trans (not_le.mp hle))]
  rwa [Icc_union_Ici_eq_Ici (by linarith)] at h2

private lemma rayCutoffFun_bounds {R : ℝ} (hR : 0 < R) (x : ℝ) :
    0 ≤ rayCutoffFun R x ∧ rayCutoffFun R x ≤ 1 ∧ |rayCutoffDeriv R x| ≤ 1 / R := by
  dsimp only [rayCutoffFun, rayCutoffDeriv]
  split_ifs with h1 h2
  · exact ⟨zero_le_one, le_rfl, by rw [_root_.abs_zero]; positivity⟩
  · exact ⟨div_nonneg (by linarith) hR.le, (div_le_one hR).mpr (by linarith),
      by rw [_root_.abs_neg, abs_of_pos (by positivity)]⟩
  · exact ⟨le_rfl, zero_le_one, by rw [_root_.abs_zero]; positivity⟩

private lemma memLp_rayCutoffFun {R : ℝ} (hR : 0 < R) :
    MemLp (rayCutoffFun R) 2 (volume.restrict (Ioi (0 : ℝ))) := by
  have hsub : MemLp (rayCutoffFun R) 2 (volume.restrict (Ioo 0 (2 * R))) :=
    ((continuousOn_rayCutoffFun hR).mono
      Icc_subset_Ici_self).memLp_restrict_of_subset_isCompact
      isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 2
  have hzero : MemLp (rayCutoffFun R) 2 (volume.restrict (Ioi (2 * R))) :=
    (MemLp.zero (p := 2) (μ := volume.restrict (Ioi (2 * R)))).ae_eq <| by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      simp [rayCutoffFun, not_le.mpr hx, not_le.mpr ((by linarith : R < 2 * R).trans hx)]
  have hmeas : volume.restrict (Ioi (0 : ℝ)) = volume.restrict (Ioo 0 (2 * R) ∪ Ioi (2 * R)) := by
    refine Measure.restrict_congr_set (ae_eq_set.mpr ⟨?_, ?_⟩)
    · refine measure_mono_null (fun x hx ↦ ?_) (measure_singleton (2 * R))
      simp only [Set.mem_sdiff, mem_Ioi, mem_union, mem_Ioo, not_or, not_and, not_lt] at hx
      exact mem_singleton_iff.mpr (le_antisymm hx.2.2 (hx.2.1 hx.1))
    · refine measure_mono_null (fun x hx ↦ ?_) measure_empty
      simp only [Set.mem_sdiff, mem_union, mem_Ioo, mem_Ioi, not_lt] at hx
      rcases hx.1 with h | h <;> linarith [hx.2]
  rw [hmeas, Measure.restrict_union
    (Set.disjoint_iff.mpr fun _ ⟨a, b⟩ ↦ not_lt_of_ge a.2.le b) measurableSet_Ioi]
  exact hsub.add_measure hzero

private lemma memLp_rayCutoffDeriv {R : ℝ} (hR : 0 < R) :
    MemLp (rayCutoffDeriv R) 2 (volume.restrict (Ioi (0 : ℝ))) := by
  have h1 : MemLp (rayCutoffDeriv R) 2 (volume.restrict (Ioo 0 R)) :=
    (MemLp.zero (p := 2) (μ := volume.restrict (Ioo 0 R))).ae_eq <| by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx; simp [rayCutoffDeriv, hx.2.le]
  have h2 : MemLp (rayCutoffDeriv R) 2 (volume.restrict (Ioo R (2 * R))) := by
    have : IsFiniteMeasure (volume.restrict (Ioo R (2 * R))) :=
      Real.isFiniteMeasure_restrict_Ioo R (2 * R)
    exact (memLp_const (-(1 / R))).ae_eq <| by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      simp [rayCutoffDeriv, not_le.mpr hx.1, hx.2.le]
  have h3 : MemLp (rayCutoffDeriv R) 2 (volume.restrict (Ioi (2 * R))) :=
    (MemLp.zero (p := 2) (μ := volume.restrict (Ioi (2 * R)))).ae_eq <| by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      simp [rayCutoffDeriv, not_le.mpr hx, not_le.mpr ((by linarith : R < 2 * R).trans hx)]
  have hmeas : volume.restrict (Ioi (0 : ℝ)) =
      volume.restrict ((Ioo 0 R ∪ Ioo R (2 * R)) ∪ Ioi (2 * R)) := by
    refine Measure.restrict_congr_set (ae_eq_set.mpr ⟨?_, ?_⟩)
    · refine measure_mono_null (fun x hx ↦ ?_)
        (measure_union_null (measure_singleton R) (measure_singleton (2 * R)))
      simp only [Set.mem_sdiff, mem_Ioi, mem_union, mem_Ioo, not_or, not_and, not_lt] at hx
      by_cases hle : x ≤ R
      · exact Or.inl (mem_singleton_iff.mpr (le_antisymm hle (hx.2.1.1 hx.1)))
      · exact Or.inr (mem_singleton_iff.mpr (le_antisymm hx.2.2 (hx.2.1.2 (not_le.mp hle))))
    · refine measure_mono_null (fun x hx ↦ ?_) measure_empty
      simp only [Set.mem_sdiff, mem_union, mem_Ioo, mem_Ioi, not_lt] at hx
      rcases hx.1 with (h | h) | h <;> linarith [hx.2]
  rw [hmeas, Measure.restrict_union
    (Set.disjoint_iff.mpr fun x ⟨a, b⟩ ↦ by
      rw [mem_Ioi] at b; rcases a with h | h <;> linarith [h.2])
    measurableSet_Ioi,
    Measure.restrict_union (Set.disjoint_iff.mpr fun _ ⟨a, b⟩ ↦ not_lt_of_ge a.2.le b.1)
      measurableSet_Ioo]
  exact (h1.add_measure h2).add_measure h3

private lemma rayCutoffFun_ftc {R : ℝ} (hR : 0 < R) (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) :
    rayCutoffFun R b - rayCutoffFun R a = ∫ t in a..b, rayCutoffDeriv R t := by
  have hint_all : ∀ c d, 0 ≤ c → c ≤ d → IntervalIntegrable (rayCutoffDeriv R) volume c d :=
    fun c d hc hcd ↦ (intervalIntegrable_iff_integrableOn_Ioo_of_le hcd).mpr <| by
      have : IsFiniteMeasure (volume.restrict (Ioo c d)) := Real.isFiniteMeasure_restrict_Ioo c d
      exact ((memLp_rayCutoffDeriv hR).mono_measure
        (Measure.restrict_mono (fun _ (ht : _ ∈ Ioo c d) ↦ hc.trans_lt ht.1) le_rfl)).integrable
        one_le_two
  have hseg1 : ∀ c d, c ≤ d → d ≤ R →
      rayCutoffFun R d - rayCutoffFun R c = ∫ t in c..d, rayCutoffDeriv R t := by
    intro c d hcd hdR
    rw [show rayCutoffFun R d = 1 by simp [rayCutoffFun, hdR],
      show rayCutoffFun R c = 1 by simp [rayCutoffFun, hcd.trans hdR], sub_self]
    symm
    exact (intervalIntegral.integral_congr_ae (by
      filter_upwards with t ht; rw [uIoc_of_le hcd] at ht
      simp [rayCutoffDeriv, ht.2.trans hdR])).trans intervalIntegral.integral_zero
  have hseg2 : ∀ c d, R ≤ c → c ≤ d → d ≤ 2 * R →
      rayCutoffFun R d - rayCutoffFun R c = ∫ t in c..d, rayCutoffDeriv R t := by
    intro c d hRc hcd hd2
    have hval : ∀ x, R ≤ x → x ≤ 2 * R → rayCutoffFun R x = (2 * R - x) / R := fun x h1 h2 ↦ by
      rcases h1.eq_or_lt with rfl | hlt
      · simp [rayCutoffFun]; field_simp; ring
      · simp [rayCutoffFun, not_le.mpr hlt, h2]
    have hint : ∫ t in c..d, rayCutoffDeriv R t = ∫ _ in c..d, -(1 / R) :=
      intervalIntegral.integral_congr_ae (by
        filter_upwards with t ht; rw [uIoc_of_le hcd] at ht
        simp [rayCutoffDeriv, not_le.mpr (hRc.trans_lt ht.1), ht.2.trans hd2])
    rw [hval d (hRc.trans hcd) hd2, hval c hRc (hcd.trans hd2), hint,
      intervalIntegral.integral_const, smul_eq_mul]
    field_simp; ring
  have hseg3 : ∀ c d, 2 * R ≤ c → c ≤ d →
      rayCutoffFun R d - rayCutoffFun R c = ∫ t in c..d, rayCutoffDeriv R t := by
    intro c d h2c hcd
    have hval : ∀ x, 2 * R ≤ x → rayCutoffFun R x = 0 := fun x hx ↦ by
      rcases hx.eq_or_lt with rfl | hlt
      · simp [rayCutoffFun, not_le.mpr (by linarith : R < 2 * R)]
      · simp [rayCutoffFun, not_le.mpr hlt, not_le.mpr ((by linarith : R < 2 * R).trans hlt)]
    rw [hval d (h2c.trans hcd), hval c h2c, sub_self]
    symm
    exact (intervalIntegral.integral_congr_ae (by
      filter_upwards with t ht; rw [uIoc_of_le hcd] at ht
      have hgt : 2 * R < t := h2c.trans_lt ht.1
      simp [rayCutoffDeriv, not_le.mpr hgt, not_le.mpr ((by linarith : R < 2 * R).trans hgt)]))
      |>.trans intervalIntegral.integral_zero
  rcases le_or_gt b R with hbR | hRb
  · exact hseg1 a b hab hbR
  · rcases le_or_gt b (2 * R) with hb2 | h2b
    · rcases le_or_gt R a with hRa | haR
      · exact hseg2 a b hRa hab hb2
      · rw [← intervalIntegral.integral_add_adjacent_intervals
            (hint_all a R ha haR.le) (hint_all R b hR.le hRb.le),
          ← hseg1 a R haR.le le_rfl, ← hseg2 R b le_rfl hRb.le hb2]; ring
    · rcases le_or_gt (2 * R) a with h2a | ha2
      · exact hseg3 a b h2a hab
      · rcases le_or_gt R a with hRa | haR
        · rw [← intervalIntegral.integral_add_adjacent_intervals
              (hint_all a (2 * R) ha ha2.le) (hint_all (2 * R) b (by linarith) h2b.le),
            ← hseg2 a (2 * R) hRa ha2.le le_rfl, ← hseg3 (2 * R) b le_rfl h2b.le]; ring
        · rw [← intervalIntegral.integral_add_adjacent_intervals
              (hint_all a R ha haR.le) (hint_all R b hR.le (by linarith)),
            ← intervalIntegral.integral_add_adjacent_intervals
              (hint_all R (2 * R) hR.le (by linarith)) (hint_all (2 * R) b (by linarith) h2b.le),
            ← hseg1 a R haR.le le_rfl, ← hseg2 R (2 * R) le_rfl (by linarith) le_rfl,
            ← hseg3 (2 * R) b le_rfl h2b.le]; ring

private noncomputable def rayCutoffW1p {R : ℝ} (hR : 0 < R) :
    TauCeti.W1p (volume : Measure ℝ) TauCeti.W1p.halfLineOpens 2 :=
  TauCeti.W1p.ofHalfLineFTC (continuousOn_rayCutoffFun hR) (memLp_rayCutoffFun hR)
    (memLp_rayCutoffDeriv hR) (rayCutoffFun_ftc hR)

/-- Piecewise-affine ray cutoff operator on `G.NoncompactGraphH1`: keeps bounded edges unchanged
and multiplies each ray by the cutoff $\chi_R \in H^1(0, \infty)$ equal to $1$ on $[0, R]$,
$(2R - x)/R$ on $[R, 2R]$, and $0$ on $[2R, \infty)$. -/
noncomputable def cutoffRay {R : ℝ} (hR : 0 < R) (u : G.NoncompactGraphH1) :
    G.NoncompactGraphH1 :=
  ⟨WithLp.toLp 2 fun x : BEdge ⊕ Ray ↦ match x with
    | .inl e => u.1 (.inl e)
    | .inr r => TauCeti.W1p.halfLineMul (rayCutoffW1p hR) (u.1 (.inr r)), by
    rw [mem_noncompactH1Submodule_iff]; intro v h₁ h₂
    have htr : ∀ (h : G.IncidHalfEdge v), G.noncompactHalfEdgeTraceL h
        (WithLp.toLp 2 fun x : BEdge ⊕ Ray ↦ match x with
          | .inl e => u.1 (.inl e)
          | .inr r => TauCeti.W1p.halfLineMul (rayCutoffW1p hR) (u.1 (.inr r))) =
        G.noncompactHalfEdgeTraceL h u.1 := by
      rintro (⟨e, _⟩ | ⟨e, _⟩ | ⟨r, _⟩)
      · rfl
      · rfl
      · rw [noncompactHalfEdgeTraceL_ray, noncompactHalfEdgeTraceL_ray]
        change TauCeti.W1p.halfLineEval (TauCeti.W1p.halfLineMul (rayCutoffW1p hR)
          (u.1 (.inr r))) 0 = _
        rw [TauCeti.W1p.halfLineEval_halfLineMul, rayCutoffW1p,
          TauCeti.W1p.halfLineEval_ofHalfLineFTC _ _ _ _ le_rfl]
        simp [rayCutoffFun, hR.le]
    rw [htr h₁, htr h₂, (mem_noncompactH1Submodule_iff.mp u.2) v h₁ h₂]⟩

/-- Definitional unfolding of the bounded-edge coordinate of `cutoffRay`. -/
@[simp, grind =]
lemma cutoffRay_apply_edge {R : ℝ} (hR : 0 < R) (u : G.NoncompactGraphH1) (e : BEdge) :
    (cutoffRay hR u).1 (.inl e) = u.1 (.inl e) := by
  unfold cutoffRay; rfl

/-- `cutoffRay` leaves every bounded-edge representative unchanged. -/
@[simp, grind =]
theorem edgeRep_cutoffRay {R : ℝ} (hR : 0 < R) (u : G.NoncompactGraphH1) (e : BEdge) (x : ℝ) :
    edgeRep (cutoffRay hR u) e x = edgeRep u e x := by
  simp only [edgeRep_def, edgeRepMap_apply, cutoffRay_apply_edge]

/-- `cutoffRay` preserves `rayRep u r` on `[0, R]`. -/
theorem rayRep_cutoffRay_of_le {R : ℝ} (hR : 0 < R) (u : G.NoncompactGraphH1) (r : Ray)
    {x : ℝ} (hx : x ∈ Icc 0 R) : rayRep (cutoffRay hR u) r x = rayRep u r x := by
  rw [rayRep_def]; unfold cutoffRay
  change TauCeti.W1p.halfLineEval (TauCeti.W1p.halfLineMul (rayCutoffW1p hR) (u.1 (.inr r))) x = _
  rw [TauCeti.W1p.halfLineEval_halfLineMul, rayCutoffW1p,
    TauCeti.W1p.halfLineEval_ofHalfLineFTC _ _ _ _ hx.1]
  simp [rayCutoffFun, hx.2, rayRep_def]

/-- `cutoffRay` vanishes identically on `[2 * R, ∞)` along every ray. -/
theorem rayRep_cutoffRay_of_ge {R : ℝ} (hR : 0 < R) (u : G.NoncompactGraphH1) (r : Ray)
    {x : ℝ} (hx : 2 * R ≤ x) : rayRep (cutoffRay hR u) r x = 0 := by
  rw [rayRep_def]; unfold cutoffRay
  change TauCeti.W1p.halfLineEval (TauCeti.W1p.halfLineMul (rayCutoffW1p hR) (u.1 (.inr r))) x = 0
  rw [TauCeti.W1p.halfLineEval_halfLineMul, rayCutoffW1p,
    TauCeti.W1p.halfLineEval_ofHalfLineFTC _ _ _ _ (by linarith)]
  rcases hx.eq_or_lt with rfl | hlt
  · simp [rayCutoffFun, not_le.mpr (by linarith : R < 2 * R)]
  · simp [rayCutoffFun, not_le.mpr hlt, not_le.mpr ((by linarith : R < 2 * R).trans hlt)]

/-- Every ray cutoff `cutoffRay hR u` lies in `compactSupportSubmodule G` (with bound `2 * R`). -/
theorem cutoffRay_mem_compactSupportSubmodule {R : ℝ} (hR : 0 < R) (u : G.NoncompactGraphH1) :
    cutoffRay hR u ∈ compactSupportSubmodule G :=
  mem_compactSupportSubmodule_iff.mpr
    ⟨2 * R, by linarith, fun r {_} hx ↦ rayRep_cutoffRay_of_ge hR u r hx⟩

private lemma tendsto_halfLineMul_rayCutoffW1p
    (w : TauCeti.W1p (volume : Measure ℝ) TauCeti.W1p.halfLineOpens 2) :
    Tendsto (fun n : ℕ ↦ TauCeti.W1p.halfLineMul
      (rayCutoffW1p (show (0 : ℝ) < (n : ℝ) + 1 by positivity)) w) atTop (𝓝 w) := by
  let R : ℕ → ℝ := fun n ↦ (n : ℝ) + 1
  have hRpos : ∀ n, 0 < R n := fun n ↦ by positivity
  let χ : ℕ → TauCeti.W1p (volume : Measure ℝ) TauCeti.W1p.halfLineOpens 2 :=
    fun n ↦ rayCutoffW1p (hRpos n)
  have hval_int : Integrable (fun x ↦ (TauCeti.W1p.halfLineEval w x) ^ 2)
      (volume.restrict (Ioi (0 : ℝ))) :=
    ((memLp_two_iff_integrable_sq_norm (Lp.memLp (TauCeti.W1p.value w)).aestronglyMeasurable).mp
      (Lp.memLp (TauCeti.W1p.value w))).congr
      ((TauCeti.W1p.value_ae_eq_halfLineEval w).mono fun _ h ↦ by
        simp [h, Real.norm_eq_abs, sq_abs])
  have hgrad_int : Integrable (fun x ↦ ((TauCeti.W1p.gradient w : ℝ → ℝ) x) ^ 2)
      (volume.restrict (Ioi (0 : ℝ))) :=
    (Lp.memLp (TauCeti.W1p.gradient w)).norm.integrable_sq.congr (Eventually.of_forall fun _ ↦ by
      simp [Real.norm_eq_abs, sq_abs])
  rw [TauCeti.W1p.tendsto_iff_value_gradient]
  have hval_sq : Tendsto (fun n ↦ ‖TauCeti.W1p.value (TauCeti.W1p.halfLineMul (χ n) w) -
      TauCeti.W1p.value w‖ ^ 2) atTop (𝓝 0) := by
    have heq : ∀ n, ‖TauCeti.W1p.value (TauCeti.W1p.halfLineMul (χ n) w) -
        TauCeti.W1p.value w‖ ^ 2 =
        ∫ x in Ioi (0 : ℝ), ((rayCutoffFun (R n) x - 1) * TauCeti.W1p.halfLineEval w x) ^ 2 := by
      intro n; rw [← Lp.integral_norm_sq_eq_norm_sq]
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (TauCeti.W1p.value (TauCeti.W1p.halfLineMul (χ n) w))
          (TauCeti.W1p.value w),
        TauCeti.W1p.value_ae_eq_halfLineEval (TauCeti.W1p.halfLineMul (χ n) w),
        TauCeti.W1p.value_ae_eq_halfLineEval w, ae_restrict_mem measurableSet_Ioi]
        with x hsub hm hv hx
      rw [hsub, Pi.sub_apply, hm, hv, TauCeti.W1p.halfLineEval_halfLineMul]
      dsimp only [χ, rayCutoffW1p]
      rw [TauCeti.W1p.halfLineEval_ofHalfLineFTC _ _ _ _ (mem_Ioi.mp hx).le,
        Real.norm_eq_abs, sq_abs]; ring
    simp_rw [heq]
    let F : ℕ → ℝ → ℝ := fun n x ↦ ((rayCutoffFun (R n) x - 1) * TauCeti.W1p.halfLineEval w x) ^ 2
    simpa only [integral_zero] using
      tendsto_integral_of_dominated_convergence (F := F) (f := fun _ ↦ (0 : ℝ))
        (fun x ↦ (TauCeti.W1p.halfLineEval w x) ^ 2)
        (fun n ↦ ((((continuousOn_rayCutoffFun (hRpos n)).sub continuousOn_const).mul
          (TauCeti.W1p.continuousOn_halfLineEval w)).pow 2 |>.mono Ioi_subset_Ici_self)
          |>.aestronglyMeasurable measurableSet_Ioi)
        hval_int
        (fun n ↦ (ae_restrict_mem measurableSet_Ioi).mono fun x _ ↦ by
          dsimp only [F]; rw [Real.norm_of_nonneg (sq_nonneg _), mul_pow]
          obtain ⟨h1, h2, _⟩ := rayCutoffFun_bounds (hRpos n) x
          exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith))
        ((ae_restrict_mem measurableSet_Ioi).mono fun x _ ↦ by
          obtain ⟨N, hN⟩ := exists_nat_gt x
          refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
          have hle : x ≤ R n := by
            have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
            dsimp [R]; linarith
          dsimp only [F]; simp [rayCutoffFun, hle])
  have hgrad_sq : Tendsto (fun n ↦ ‖TauCeti.W1p.gradient (TauCeti.W1p.halfLineMul (χ n) w) -
      TauCeti.W1p.gradient w‖ ^ 2) atTop (𝓝 0) := by
    have heq : ∀ n, ‖TauCeti.W1p.gradient (TauCeti.W1p.halfLineMul (χ n) w) -
        TauCeti.W1p.gradient w‖ ^ 2 =
        ∫ x in Ioi (0 : ℝ),
          (rayCutoffDeriv (R n) x * TauCeti.W1p.halfLineEval w x +
            (rayCutoffFun (R n) x - 1) * (TauCeti.W1p.gradient w : ℝ → ℝ) x) ^ 2 := by
      intro n; rw [← Lp.integral_norm_sq_eq_norm_sq]
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (TauCeti.W1p.gradient (TauCeti.W1p.halfLineMul (χ n) w))
          (TauCeti.W1p.gradient w),
        TauCeti.W1p.gradient_halfLineMul_ae (χ n) w,
        TauCeti.W1p.gradient_ofHalfLineFTC_ae (continuousOn_rayCutoffFun (hRpos n))
          (memLp_rayCutoffFun (hRpos n)) (memLp_rayCutoffDeriv (hRpos n))
          (rayCutoffFun_ftc (hRpos n)),
        ae_restrict_mem measurableSet_Ioi] with x hsub hmul hgd hx
      rw [hsub, Pi.sub_apply, hmul]
      dsimp only [χ, rayCutoffW1p] at hgd ⊢
      rw [hgd, TauCeti.W1p.halfLineEval_ofHalfLineFTC _ _ _ _ (mem_Ioi.mp hx).le,
        Real.norm_eq_abs, sq_abs]; ring
    simp_rw [heq]
    let Gf : ℕ → ℝ → ℝ := fun n x ↦
      (rayCutoffDeriv (R n) x * TauCeti.W1p.halfLineEval w x +
        (rayCutoffFun (R n) x - 1) * (TauCeti.W1p.gradient w : ℝ → ℝ) x) ^ 2
    simpa only [integral_zero] using
      tendsto_integral_of_dominated_convergence (F := Gf) (f := fun _ ↦ (0 : ℝ))
        (fun x ↦ 2 * (TauCeti.W1p.halfLineEval w x) ^ 2 +
          2 * ((TauCeti.W1p.gradient w : ℝ → ℝ) x) ^ 2)
        (fun n ↦ (((memLp_rayCutoffDeriv (hRpos n)).aestronglyMeasurable.mul
          (((TauCeti.W1p.continuousOn_halfLineEval w).mono Ioi_subset_Ici_self)
            |>.aestronglyMeasurable measurableSet_Ioi)).add
          ((((continuousOn_rayCutoffFun (hRpos n)).sub continuousOn_const).mono
            Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
              |>.mul (Lp.aestronglyMeasurable (TauCeti.W1p.gradient w)))).pow 2)
        ((hval_int.const_mul 2).add (hgrad_int.const_mul 2))
        (fun n ↦ (ae_restrict_mem measurableSet_Ioi).mono fun x _ ↦ by
          dsimp only [Gf]; rw [Real.norm_of_nonneg (sq_nonneg _)]
          obtain ⟨h1, h2, hd0⟩ := rayCutoffFun_bounds (hRpos n) x
          have hd : |rayCutoffDeriv (R n) x| ≤ 1 := hd0.trans ((div_le_one (hRpos n)).mpr
            (by dsimp [R]; linarith [Nat.cast_nonneg (α := ℝ) n]))
          have hdsq : (rayCutoffDeriv (R n) x) ^ 2 ≤ 1 := by
            rw [← sq_abs]; nlinarith [abs_nonneg (rayCutoffDeriv (R n) x)]
          have hcsq : (rayCutoffFun (R n) x - 1) ^ 2 ≤ 1 := by nlinarith
          nlinarith [sq_nonneg (rayCutoffDeriv (R n) x * TauCeti.W1p.halfLineEval w x -
            (rayCutoffFun (R n) x - 1) * (TauCeti.W1p.gradient w : ℝ → ℝ) x),
            sq_nonneg (TauCeti.W1p.halfLineEval w x),
            sq_nonneg ((TauCeti.W1p.gradient w : ℝ → ℝ) x)])
        ((ae_restrict_mem measurableSet_Ioi).mono fun x _ ↦ by
          obtain ⟨N, hN⟩ := exists_nat_gt x
          refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
          have hle : x ≤ R n := by
            have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
            dsimp [R]; linarith
          dsimp only [Gf]; simp [rayCutoffFun, rayCutoffDeriv, hle])
  refine ⟨tendsto_iff_norm_sub_tendsto_zero.mpr ?_, tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
  · have h := (Real.continuous_sqrt.tendsto 0).comp hval_sq
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using h
  · have h := (Real.continuous_sqrt.tendsto 0).comp hgrad_sq
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using h

/-- Norm convergence `cutoffRay (n + 1) u → u` in `G.NoncompactGraphH1` as `n → ∞`. -/
theorem tendsto_cutoffRay_nat (u : G.NoncompactGraphH1) :
    Tendsto (fun n : ℕ ↦ cutoffRay (show (0 : ℝ) < (n : ℝ) + 1 by positivity) u) atTop (𝓝 u) := by
  rw [tendsto_subtype_rng]
  have hpi : Tendsto
      (fun n : ℕ ↦ WithLp.ofLp (cutoffRay (show (0 : ℝ) < (n : ℝ) + 1 by positivity) u).1)
      atTop (𝓝 (WithLp.ofLp u.1)) := by
    rw [tendsto_pi_nhds]
    rintro (e | r)
    · exact tendsto_const_nhds
    · exact tendsto_halfLineMul_rayCutoffW1p (u.1 (.inr r))
  exact (((PiLp.continuous_toLp 2 G.NoncompactEdgeH1).tendsto _).comp hpi).congr
    fun n ↦ WithLp.toLp_ofLp 2 _

/-- Compactly supported functions form a norm-dense subspace of `G.NoncompactGraphH1`. -/
theorem dense_compactSupportSubmodule :
    Dense (compactSupportSubmodule G : Set G.NoncompactGraphH1) := fun u ↦
  mem_closure_of_tendsto (tendsto_cutoffRay_nat u)
    (Eventually.of_forall fun _ ↦ cutoffRay_mem_compactSupportSubmodule _ u)

/-- **Morse index invariance under compactly supported restriction**: for any continuous positively
$2$-homogeneous functional `Q : G.NoncompactGraphH1 → ℝ`, the extended Morse index on
`compactSupportSubmodule G` equals the full Morse index on `G.NoncompactGraphH1`. -/
theorem enatMorseIndex_compactSupport_eq [Finite BEdge] [Finite Ray]
    {Q : G.NoncompactGraphH1 → ℝ} (hQ_cont : Continuous Q)
    (h2hom : ∀ (t : ℝ), 0 < t → ∀ v, Q (t • v) = t ^ 2 * Q v) :
    Submodule.enatMorseIndex (Q ∘ (compactSupportSubmodule G).subtype) =
      Submodule.enatMorseIndex Q := by
  let _ := Fintype.ofFinite BEdge
  let _ := Fintype.ofFinite Ray
  let sn : SeminormedAddCommGroup G.NoncompactGraphH1 :=
    G.noncompactH1Submodule.seminormedAddCommGroup
  let ns : @NormedSpace ℝ G.NoncompactGraphH1 Real.normedField sn :=
    G.noncompactH1Submodule.normedSpace
  exact @Submodule.enatMorseIndex_comp_subtype_eq_of_dense G.NoncompactGraphH1 sn ns Q
    hQ_cont h2hom (compactSupportSubmodule G) dense_compactSupportSubmodule

end CompactSupport

section Witness

/-- Non-vacuity witness for `compactSupportSubmodule`: on `starRayGraph Bool`, `cutoffRay`
produces a nonzero compactly supported function (`HasCompactSupport (toPointFun u₀)` and
`u₀ ∈ compactSupportSubmodule G`), while the exponential tail `u₁` fails both membership and
compact support. On a one-edge-one-ray graph, core extension similarly produces a nonzero
compactly supported element. -/
theorem exists_oneEdgeOneRay_compactSupport_witness :
    (let G := starRayGraph Bool
    ∃ u₀ u₁ : G.NoncompactGraphH1,
      u₀ ∈ compactSupportSubmodule G ∧ HasCompactSupport (toPointFun u₀) ∧ toL2 u₀ ≠ 0 ∧
      u₁ ∉ compactSupportSubmodule G ∧ ¬ HasCompactSupport (toPointFun u₁)) ∧
    (let G : MetricGraph Bool PUnit.{1} PUnit.{1} :=
      ofEdgeLen (fun _ ↦ false) (fun _ ↦ true) (fun _ ↦ 1) (fun _ ↦ zero_lt_one) (fun _ ↦ false)
    ∃ u₀ : G.NoncompactGraphH1, u₀ ∈ compactSupportSubmodule G ∧ toL2 u₀ ≠ 0) := by
  refine ⟨?_, ?_⟩
  · let G := starRayGraph Bool
    let raw1 : G.NoncompactRawH1 := WithLp.toLp 2 fun x : Empty ⊕ Bool ↦ match x with
      | .inl e => e.elim | .inr _ => TauCeti.W1p.halfLineExp
    have hmem1 : raw1 ∈ G.noncompactH1Submodule := by
      rw [mem_noncompactH1Submodule_iff]
      rintro ⟨⟩ (⟨e, _⟩ | ⟨e, _⟩ | ⟨_, _⟩) (⟨e', _⟩ | ⟨e', _⟩ | ⟨_, _⟩)
      all_goals first | exact e.elim | exact e'.elim | simp [raw1]
    let u₁ : G.NoncompactGraphH1 := ⟨raw1, hmem1⟩
    let u₀ : G.NoncompactGraphH1 := cutoffRay zero_lt_one u₁
    let _ : Fact G.IsConnected := ⟨⟨⟨()⟩, isPreconnected_starRayGraph Bool⟩⟩
    have hu₀_cs : u₀ ∈ compactSupportSubmodule G := cutoffRay_mem_compactSupportSubmodule _ _
    have hu₀_supp : HasCompactSupport (toPointFun u₀) :=
      (hasCompactSupport_toPointFun_iff u₀).mpr hu₀_cs
    have hu₀_ne : toL2 u₀ ≠ 0 := fun h0 ↦ by
      have hz := injective_toL2 (h0.trans (toL2 (G := G)).map_zero.symm)
      have hval := congrArg (fun z ↦ rayRep z false 0) hz
      rw [rayRep_zero, rayRep_cutoffRay_of_le zero_lt_one u₁ false ⟨le_rfl, zero_le_one⟩,
        rayRep_def] at hval
      have h1 : TauCeti.W1p.halfLineEval (u₁.1 (.inr false)) 0 = 1 :=
        TauCeti.W1p.halfLineEval_halfLineExp_zero
      linarith
    have hu₁_not : u₁ ∉ compactSupportSubmodule G := by
      rw [mem_compactSupportSubmodule_iff, hasBoundedRaySupport_iff]
      rintro ⟨R, _, huR⟩
      have h0 := huR false (le_max_left R 0)
      have hexp : rayRep u₁ false (max R 0) = Real.exp (-(max R 0)) := by
        rw [rayRep_def]; exact TauCeti.W1p.halfLineEval_halfLineExp (le_max_right R 0)
      linarith [Real.exp_pos (-(max R 0))]
    have hu₁_nsupp : ¬ HasCompactSupport (toPointFun u₁) :=
      fun hc ↦ hu₁_not ((hasCompactSupport_toPointFun_iff u₁).mp hc)
    exact ⟨u₀, u₁, hu₀_cs, hu₀_supp, hu₀_ne, hu₁_not, hu₁_nsupp⟩
  · let G : MetricGraph Bool PUnit.{1} PUnit.{1} :=
      ofEdgeLen (fun _ ↦ false) (fun _ ↦ true) (fun _ ↦ 1) (fun _ ↦ zero_lt_one) (fun _ ↦ false)
    let h1 : (0 : ℝ) < G.boundedCore.edgeLen ⟨⟩ := G.boundedCore.edgeLen_pos ⟨⟩
    let D : Set Bool := {false}
    let hD : ∀ r : PUnit.{1}, G.rayOrigin r ∈ D := fun _ ↦ mem_singleton false
    have huniq_core : ∀ (v : Bool) (h₁ h₂ : G.boundedCore.IncidHalfEdge v), h₁ = h₂ := by
      rintro v (⟨⟨⟩, he₁⟩ | ⟨⟨⟩, he₁⟩ | ⟨r, _⟩) (⟨⟨⟩, he₂⟩ | ⟨⟨⟩, he₂⟩ | ⟨r, _⟩)
      all_goals first | exact r.elim | rfl | exact absurd (he₁.trans he₂.symm) (by decide)
    let rawCore : G.boundedCore.GraphH1 := WithLp.toLp 2 fun _ ↦
      TauCeti.W1p.intervalCoord (a := 0) (b := G.boundedCore.edgeLen ⟨⟩) (p := 2)
    have hmemCore : rawCore ∈ G.boundedCore.formDomainSubmodule D := by
      rw [mem_formDomainSubmodule_iff]
      refine ⟨fun v h₁ h₂ ↦ by rw [huniq_core v h₁ h₂], fun v hv h ↦ ?_⟩
      rw [mem_singleton_iff] at hv; subst hv
      cases h with
      | outEdge e _ =>
        cases e; rw [halfEdgeTraceL_outEdge, edgeH1RepMap_def]
        exact TauCeti.W1p.intervalRepresentativeL_intervalCoord h1 ⟨0, left_mem_Icc.mpr h1.le⟩
      | inEdge e he =>
        cases e
        have hT : G.boundedCore.tgt ⟨⟩ = true := ofEdgeLen_tgt _ _ _ _ _ ▸ rfl
        exact absurd (hT.symm.trans he) (by decide)
      | ray r _ => exact r.elim
    let u₀ : G.NoncompactGraphH1 := ofCoreFormDomain hD ⟨rawCore, hmemCore⟩
    have hu₀_cs : u₀ ∈ compactSupportSubmodule G :=
      mem_compactSupportSubmodule_iff.mpr
        ⟨0, le_rfl, fun r {_} _ ↦ rayRep_ofCoreFormDomain hD ⟨rawCore, hmemCore⟩ r _⟩
    have hu₀_ne : toL2 u₀ ≠ 0 := fun h0 ↦ by
      have hz := injective_toL2 (h0.trans (toL2 (G := G)).map_zero.symm)
      have hval := congrArg (fun z ↦ vertexVal z true) hz
      have hT : G.boundedCore.tgt ⟨⟩ = true := ofEdgeLen_tgt _ _ _ _ _ ▸ rfl
      rw [vertexVal_zero, vertexVal_ofCoreFormDomain,
        FormDomain.vertexVal_eq_halfEdgeTraceL _ (.inEdge ⟨⟩ hT),
        halfEdgeTraceL_inEdge, edgeH1RepMap_def] at hval
      have h1eq := TauCeti.W1p.intervalRepresentativeL_intervalCoord (p := (2 : ℝ≥0∞)) h1
        ⟨G.boundedCore.edgeLen ⟨⟩, right_mem_Icc.mpr h1.le⟩
      change (TauCeti.W1p.intervalRepresentativeL h1
          (TauCeti.W1p.intervalCoord (a := 0) (b := G.boundedCore.edgeLen ⟨⟩) (p := 2)))
          ⟨G.boundedCore.edgeLen ⟨⟩, right_mem_Icc.mpr h1.le⟩ = 0 at hval
      rw [h1eq] at hval
      linarith
    exact ⟨u₀, hu₀_cs, hu₀_ne⟩

end Witness

end NoncompactGraphH1

end MetricGraph
