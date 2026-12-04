module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Topology.MetricSpace.Thickening
public import PaperLib.Probability.CentralLimitTheorem.BentkusConvexFdn.GaussianSurfaceAreaCore1

import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Tactic
import PaperLib.Probability.CentralLimitTheorem.BentkusConvexFdn.GaussianSurfaceAreaCore2

public section

namespace PaperLib.Probability.CentralLimitTheorem.BentkusConvexFdn.GaussianSurfaceArea

open MeasureTheory ProbabilityTheory Filter Topology
open scoped Real InnerProductSpace ENNReal NNReal

/-!
# Gaussian Isoperimetric Surface Area of Convex Sets in `ℝ^d`

Using the foundational definitions and polytope approximation results from
`GaussianSurfaceAreaCore1` and `GaussianSurfaceAreaCore2`, we prove Ball's / Nazarov's
dimension-dependent bounds `γ_d((∂A)^ε) ≤ 10 d^{1/4} ε`, `γ_d(A^ε \ A) ≤ 5 d^{1/4} ε`,
`γ_d(A \ A^{-ε}) ≤ 5 d^{1/4} ε`, `γ_d(∂A) = 0`, and
`gaussianPerimeter A ≤ ENNReal.ofReal (5 * d^{1/4})` unconditionally for every convex set
`A ⊆ ℝ^d`.
-/

private lemma stdGaussian_closed_convex_shell_le {d : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK_ne : K.Nonempty) (hK_closed : IsClosed K) (hK_conv : Convex ℝ K)
    {ε : ℝ} (hε : 0 ≤ ε) :
    (stdGaussian (EuclideanSpace ℝ (Fin d))).real ({x | Metric.infDist x K ≤ ε} \ K) ≤
      5 * (d : ℝ) ^ (1 / 4 : ℝ) * ε ∧
    (stdGaussian (EuclideanSpace ℝ (Fin d))).real (K \ innerShrinking K ε) ≤
      5 * (d : ℝ) ^ (1 / 4 : ℝ) * ε := by
  have hK_eq : {x | Metric.infDist x K ≤ 0} = K := by
    ext x
    simp only [Set.mem_ofPred_eq]
    have hmem : x ∈ K ↔ Metric.infDist x K = 0 :=
      (by rw [hK_closed.closure_eq] : x ∈ K ↔ x ∈ closure K).trans
        (Metric.mem_closure_iff_infDist_zero hK_ne)
    rw [hmem]
    exact ⟨fun h => le_antisymm h Metric.infDist_nonneg, fun h => h.le⟩
  rcases hε.eq_or_lt with rfl | hε_pos
  · have h2 : K \ innerShrinking K 0 = ∅ := by
      rw [innerShrinking_zero, Set.sdiff_self]
    rw [hK_eq, Set.sdiff_self, h2]
    simp
  by_cases hK_univ : K = Set.univ
  · subst hK_univ
    have h2 : (Set.univ : Set (EuclideanSpace ℝ (Fin d))) \ innerShrinking Set.univ ε = ∅ := by
      rw [innerShrinking_univ, Set.sdiff_self]
    rw [Set.sdiff_univ, h2]
    simp only [measureReal_empty, and_self]
    positivity
  obtain ⟨u, t, hu, h_outer, h_inner⟩ :=
    exists_countable_halfspaces_of_closed_convex hK_ne hK_closed hK_conv hK_univ
  set μ := stdGaussian (EuclideanSpace ℝ (Fin d))
  let P : ℝ → ℕ → Set (EuclideanSpace ℝ (Fin d)) :=
    fun δ N => halfspacePolytope (fun i : Fin N => u i) (fun i : Fin N => t i + δ)
  have hP_meas : ∀ (δ : ℝ) (N : ℕ), MeasurableSet (P δ N) := fun δ N => by
    have : P δ N = ⋂ i : Fin N, {x | ⟪x, u i⟫_ℝ ≤ t i + δ} :=
      halfspacePolytope_eq_iInter _ _
    rw [this]
    exact MeasurableSet.iInter fun i =>
      (isClosed_le (continuous_id.inner continuous_const) continuous_const).measurableSet
  have hP_anti : ∀ δ : ℝ, Antitone (P δ) := fun δ N M hNM x hx i =>
    hx ⟨i.1, lt_of_lt_of_le i.2 hNM⟩
  have hP_tendsto : ∀ δ : ℝ,
      Tendsto (fun N => μ.real (P δ N)) atTop (𝓝 (μ.real (⋂ N, P δ N))) := fun δ =>
    (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp
      (tendsto_measure_iInter_atTop (fun N => (hP_meas δ N).nullMeasurableSet)
        (hP_anti δ) ⟨0, measure_ne_top μ _⟩)
  have h_iInter_0 : (⋂ N, P 0 N) = K := (h_outer 0 le_rfl).trans hK_eq
  have h_iInter_pos : (⋂ N, P ε N) = {x | Metric.infDist x K ≤ ε} := h_outer ε hε_pos.le
  have h_iInter_neg : (⋂ N, P (-ε) N) = innerShrinking K ε := by
    simpa only [P, sub_eq_add_neg] using h_inner ε hε_pos
  constructor
  · have hK_sub : K ⊆ {x | Metric.infDist x K ≤ ε} := fun x hx => by
      simp [Metric.infDist_zero_of_mem hx, hε]
    have hdiff1 : μ.real ({x | Metric.infDist x K ≤ ε} \ K) =
        μ.real {x | Metric.infDist x K ≤ ε} - μ.real K := by
      simp only [Measure.real,
        measure_sdiff hK_sub hK_closed.measurableSet.nullMeasurableSet (measure_ne_top μ _)]
      exact ENNReal.toReal_sub_of_le (measure_mono hK_sub) (measure_ne_top μ _)
    rw [hdiff1]
    have h_lim1 : Tendsto (fun N => μ.real (P ε N) - μ.real (P 0 N)) atTop
        (𝓝 (μ.real {x | Metric.infDist x K ≤ ε} - μ.real K)) := by
      simpa only [h_iInter_pos, h_iInter_0] using (hP_tendsto ε).sub (hP_tendsto 0)
    exact le_of_tendsto h_lim1 (Eventually.of_forall fun N => by
      simpa only [sub_zero] using
        stdGaussian_shiftedPolytope_sub_le (fun i : Fin N => u i) (fun i : Fin N => t i)
          (fun i => hu i) hε)
  · have h_sub : innerShrinking K ε ⊆ K := fun _ hx => hx.1
    have h_inner_meas : MeasurableSet (innerShrinking K ε) := by
      rw [← h_iInter_neg]
      exact MeasurableSet.iInter (hP_meas (-ε))
    have hdiff2 : μ.real (K \ innerShrinking K ε) =
        μ.real K - μ.real (innerShrinking K ε) := by
      simp only [Measure.real,
        measure_sdiff h_sub h_inner_meas.nullMeasurableSet (measure_ne_top μ _)]
      exact ENNReal.toReal_sub_of_le (measure_mono h_sub) (measure_ne_top μ _)
    rw [hdiff2]
    have h_lim2 : Tendsto (fun N => μ.real (P 0 N) - μ.real (P (-ε) N)) atTop
        (𝓝 (μ.real K - μ.real (innerShrinking K ε))) := by
      simpa only [h_iInter_0, h_iInter_neg] using (hP_tendsto 0).sub (hP_tendsto (-ε))
    exact le_of_tendsto h_lim2 (Eventually.of_forall fun N => by
      simpa only [zero_sub, neg_neg] using
        stdGaussian_shiftedPolytope_sub_le (fun i : Fin N => u i) (fun i : Fin N => t i)
          (fun i => hu i) (neg_nonpos.mpr hε))

/-- Ball–Nazarov `ε`-boundary bound: for any convex set `A ⊆ ℝ^d` and `ε ≥ 0`,
`γ_d((∂A)^ε) ≤ 10 d^{1/4} ε`. -/
theorem gaussian_frontier_thickening_le {d : ℕ}
    (A : Set (EuclideanSpace ℝ (Fin d))) (hA : Convex ℝ A) {ε : ℝ} (hε : 0 ≤ ε) :
    (stdGaussian (EuclideanSpace ℝ (Fin d))).real (Metric.thickening ε (frontier A)) ≤
      10 * (d : ℝ) ^ (1 / 4 : ℝ) * ε := by
  rcases A.eq_empty_or_nonempty with rfl | hA_ne
  · simp only [frontier_empty, Metric.thickening_empty, measureReal_empty]
    positivity
  set K := closure A
  have hK_ne : K.Nonempty := hA_ne.mono subset_closure
  have hK_closed : IsClosed K := isClosed_closure
  have hK_conv : Convex ℝ K := hA.closure
  have hsub : Metric.thickening ε (frontier A) ⊆
      ({x | Metric.infDist x K ≤ ε} \ K) ∪ (K \ innerShrinking K ε) := by
    intro x hx
    rcases Metric.mem_thickening_iff.mp hx with ⟨y, hy, hxy⟩
    have hyK : y ∈ K := hy.1
    have hinf : Metric.infDist x K ≤ ε :=
      (Metric.infDist_le_dist_of_mem hyK).trans hxy.le
    have hnot : x ∉ innerShrinking K ε := by
      intro hmem
      have hy_int : y ∈ interior K :=
        mem_interior.mpr ⟨Metric.ball x ε, Metric.ball_subset_closedBall.trans hmem.2,
          Metric.isOpen_ball, by rwa [Metric.mem_ball, dist_comm]⟩
      rw [interior_closure_eq_interior_of_convex hA] at hy_int
      exact hy.2 hy_int
    by_cases hxK : x ∈ K
    · exact Or.inr ⟨hxK, hnot⟩
    · exact Or.inl ⟨hinf, hxK⟩
  have hshell := stdGaussian_closed_convex_shell_le hK_ne hK_closed hK_conv hε
  calc (stdGaussian (EuclideanSpace ℝ (Fin d))).real (Metric.thickening ε (frontier A))
      ≤ (stdGaussian (EuclideanSpace ℝ (Fin d))).real
          (({x | Metric.infDist x K ≤ ε} \ K) ∪ (K \ innerShrinking K ε)) :=
        measureReal_mono hsub
    _ ≤ (stdGaussian (EuclideanSpace ℝ (Fin d))).real ({x | Metric.infDist x K ≤ ε} \ K) +
        (stdGaussian (EuclideanSpace ℝ (Fin d))).real (K \ innerShrinking K ε) :=
        measureReal_union_le _ _
    _ ≤ 5 * (d : ℝ) ^ (1 / 4 : ℝ) * ε + 5 * (d : ℝ) ^ (1 / 4 : ℝ) * ε :=
        add_le_add hshell.1 hshell.2
    _ = 10 * (d : ℝ) ^ (1 / 4 : ℝ) * ε := by ring

/-- Every convex set in `ℝ^d` has Gaussian boundary measure zero. -/
theorem stdGaussian_frontier_eq_zero_of_convex {d : ℕ}
    (A : Set (EuclideanSpace ℝ (Fin d))) (hA : Convex ℝ A) :
    stdGaussian (EuclideanSpace ℝ (Fin d)) (frontier A) = 0 := by
  set μ := stdGaussian (EuclideanSpace ℝ (Fin d))
  have hreal_le : μ.real (frontier A) ≤ 0 := by
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    set C : ℝ := 10 * (d : ℝ) ^ (1 / 4 : ℝ)
    have hC : 0 ≤ C := by positivity
    have hε : 0 < δ / (C + 1) := by positivity
    have h1 : μ.real (frontier A) ≤ μ.real (Metric.thickening (δ / (C + 1)) (frontier A)) :=
      measureReal_mono (Metric.self_subset_thickening hε (frontier A)) (measure_ne_top μ _)
    have h2 : μ.real (Metric.thickening (δ / (C + 1)) (frontier A)) ≤ C * (δ / (C + 1)) :=
      gaussian_frontier_thickening_le A hA hε.le
    have h3 : C * (δ / (C + 1)) ≤ 0 + δ := by
      rw [zero_add]
      calc C * (δ / (C + 1)) ≤ (C + 1) * (δ / (C + 1)) := by gcongr; linarith
        _ = δ := mul_div_cancel₀ δ (by linarith)
    linarith
  have hreal_eq : μ.real (frontier A) = 0 := le_antisymm hreal_le measureReal_nonneg
  rw [Measure.real] at hreal_eq
  exact ((ENNReal.toReal_eq_zero_iff _).mp hreal_eq).resolve_right (measure_ne_top μ _)

/-- Outer Gaussian shell bound: for any convex set `A ⊆ ℝ^d` and `ε ≥ 0`,
`γ_d(A^ε \ A) ≤ 5 d^{1/4} ε`. -/
theorem gaussian_outer_shell_le {d : ℕ}
    (A : Set (EuclideanSpace ℝ (Fin d))) (hA : Convex ℝ A) {ε : ℝ} (hε : 0 ≤ ε) :
    (stdGaussian (EuclideanSpace ℝ (Fin d))).real (Metric.thickening ε A \ A) ≤
      5 * (d : ℝ) ^ (1 / 4 : ℝ) * ε := by
  rcases A.eq_empty_or_nonempty with rfl | hA_ne
  · simp only [Metric.thickening_empty, Set.empty_sdiff, measureReal_empty]
    positivity
  · have hsub : Metric.thickening ε A \ A ⊆
        ({x | Metric.infDist x (closure A) ≤ ε} \ closure A) ∪ frontier A := by
      rintro x ⟨hx_thick, hx_not⟩
      rw [Metric.mem_thickening_iff] at hx_thick
      rcases hx_thick with ⟨z, hzA, hxz⟩
      by_cases hx_cl : x ∈ closure A
      · exact Or.inr ⟨hx_cl, fun hx_int => hx_not (interior_subset hx_int)⟩
      · exact Or.inl ⟨(Metric.infDist_le_dist_of_mem (subset_closure hzA)).trans hxz.le, hx_cl⟩
    calc (stdGaussian (EuclideanSpace ℝ (Fin d))).real (Metric.thickening ε A \ A)
        ≤ (stdGaussian (EuclideanSpace ℝ (Fin d))).real
            (({x | Metric.infDist x (closure A) ≤ ε} \ closure A) ∪ frontier A) :=
          measureReal_mono hsub
      _ ≤ (stdGaussian (EuclideanSpace ℝ (Fin d))).real
            ({x | Metric.infDist x (closure A) ≤ ε} \ closure A) +
          (stdGaussian (EuclideanSpace ℝ (Fin d))).real (frontier A) :=
          measureReal_union_le _ _
      _ = (stdGaussian (EuclideanSpace ℝ (Fin d))).real
            ({x | Metric.infDist x (closure A) ≤ ε} \ closure A) := by
          simp [Measure.real, stdGaussian_frontier_eq_zero_of_convex A hA]
      _ ≤ 5 * (d : ℝ) ^ (1 / 4 : ℝ) * ε :=
          (stdGaussian_closed_convex_shell_le hA_ne.closure isClosed_closure hA.closure hε).1

/-- Inner Gaussian shell bound: for any convex set `A ⊆ ℝ^d` and `ε ≥ 0`,
`γ_d(A \ A^{-ε}) ≤ 5 d^{1/4} ε`. -/
theorem gaussian_inner_shell_le {d : ℕ}
    (A : Set (EuclideanSpace ℝ (Fin d))) (hA : Convex ℝ A) {ε : ℝ} (hε : 0 ≤ ε) :
    (stdGaussian (EuclideanSpace ℝ (Fin d))).real (A \ innerShrinking A ε) ≤
      5 * (d : ℝ) ^ (1 / 4 : ℝ) * ε := by
  rcases A.eq_empty_or_nonempty with rfl | hA_ne
  · simp only [Set.empty_sdiff, measureReal_empty]
    positivity
  have hbound : ∀ δ > 0,
      (stdGaussian (EuclideanSpace ℝ (Fin d))).real (A \ innerShrinking A ε) ≤
        5 * (d : ℝ) ^ (1 / 4 : ℝ) * (ε + δ) := by
    intro δ hδ
    have hsub : A \ innerShrinking A ε ⊆ closure A \ innerShrinking (closure A) (ε + δ) := by
      intro x hx
      refine ⟨subset_closure hx.1, fun hx' => hx.2 ?_⟩
      have hball : Metric.ball x (ε + δ) ⊆ A := by
        have h1 : Metric.ball x (ε + δ) ⊆ interior (closure A) :=
          interior_maximal (Metric.ball_subset_closedBall.trans hx'.2) Metric.isOpen_ball
        rw [interior_closure_eq_interior_of_convex hA] at h1
        exact h1.trans interior_subset
      have hcb : Metric.closedBall x ε ⊆ A :=
        (Metric.closedBall_subset_ball (by linarith)).trans hball
      exact ⟨hcb (Metric.mem_closedBall_self hε), hcb⟩
    exact (measureReal_mono hsub).trans
      (stdGaussian_closed_convex_shell_le hA_ne.closure isClosed_closure hA.closure
        (by linarith)).2
  refine le_of_forall_pos_le_add fun η hη => ?_
  have hδ : 0 < η / (5 * (d : ℝ) ^ (1 / 4 : ℝ) + 1) := by positivity
  calc (stdGaussian (EuclideanSpace ℝ (Fin d))).real (A \ innerShrinking A ε)
      ≤ 5 * (d : ℝ) ^ (1 / 4 : ℝ) * (ε + η / (5 * (d : ℝ) ^ (1 / 4 : ℝ) + 1)) := hbound _ hδ
    _ = 5 * (d : ℝ) ^ (1 / 4 : ℝ) * ε +
        5 * (d : ℝ) ^ (1 / 4 : ℝ) / (5 * (d : ℝ) ^ (1 / 4 : ℝ) + 1) * η := by ring
    _ ≤ 5 * (d : ℝ) ^ (1 / 4 : ℝ) * ε + 1 * η := by
        gcongr
        rw [div_le_one (by positivity)]
        linarith
    _ = 5 * (d : ℝ) ^ (1 / 4 : ℝ) * ε + η := by ring

/-- Ball–Nazarov Gaussian perimeter bound: for every convex set `A ⊆ ℝ^d`,
`gaussianPerimeter A ≤ ENNReal.ofReal (5 * d^{1/4})`. -/
theorem gaussianPerimeter_le_of_convex {d : ℕ}
    (A : Set (EuclideanSpace ℝ (Fin d))) (hA : Convex ℝ A) :
    gaussianPerimeter A ≤ ENNReal.ofReal (5 * (d : ℝ) ^ (1 / 4 : ℝ)) := by
  rw [gaussianPerimeter_def]
  refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hle := gaussian_frontier_thickening_le A hA hε.le
  have h2ε_pos : (0 : ℝ) < 2 * ε := by positivity
  have h2ε_ne_zero : ENNReal.ofReal (2 * ε) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr h2ε_pos).ne'
  rw [ENNReal.div_le_iff_le_mul (Or.inl h2ε_ne_zero) (Or.inl ENNReal.ofReal_ne_top)]
  rw [← ENNReal.ofReal_mul (by positivity)]
  have hmul : 5 * (d : ℝ) ^ (1 / 4 : ℝ) * (2 * ε) = 10 * (d : ℝ) ^ (1 / 4 : ℝ) * ε := by ring
  rw [hmul, ← ENNReal.ofReal_toReal (measure_ne_top (stdGaussian (EuclideanSpace ℝ (Fin d))) _)]
  exact ENNReal.ofReal_le_ofReal hle

end PaperLib.Probability.CentralLimitTheorem.BentkusConvexFdn.GaussianSurfaceArea
