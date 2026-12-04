module

public import PaperLib.Optimization.Conic.DistanceProjection
public import PaperLib.Topology.Dimension.GeneralPosition
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

import PaperLib.Probability.Moments.MomentExtremality
import Mathlib.Analysis.Convex.Combination
import TauCeti.Analysis.Convex.Caratheodory

/-!
# Truncated Compact-Interval Moment Body and Euclidean Moment Denoising

This module formalizes the truncated compact-interval moment body in `EuclideanSpace ℝ (Fin l)`
and its Euclidean metric projection (moment denoising):

1. **Truncated moment body**: `ProbabilityTheory.truncatedMomentBody l a b` consisting of all
   vectors `m ∈ EuclideanSpace ℝ (Fin l)` realized as `(∫ x, x ^ (j + 1) ∂ν)_{j < l}` by a Borel
   probability measure `ν : ProbabilityMeasure ℝ` concentrated on `Set.Icc a b`, studied in terms
   of the canonical moment curve `EuclideanSpace.momentCurve l` sending `x : ℝ` to
   `(x ^ 1, x ^ 2, ..., x ^ l) ∈ EuclideanSpace ℝ (Fin l)`.
2. **Geometric structure**: point-mass membership (`momentCurve_mem_truncatedMomentBody`),
   nonemptiness for `a ≤ b` (`nonempty_truncatedMomentBody`), convexity
   (`convex_truncatedMomentBody`), Carathéodory / Richter–Rogosinski identification
   `truncatedMomentBody l a b = convexHull ℝ (EuclideanSpace.momentCurve l '' Set.Icc a b)`
   (`truncatedMomentBody_eq_convexHull_momentCurve`), compactness
   (`isCompact_truncatedMomentBody`), and closedness (`isClosed_truncatedMomentBody`).
3. **Euclidean moment projection and denoising**: `ProbabilityTheory.truncatedMomentProj l a b m`
   defined as `Optimization.metricProj (truncatedMomentBody l a b) m`, together with feasibility,
   fixed-point characterization, idempotence, distance attainment, variational inequality,
   `1`-Lipschitz non-expansiveness, and the Pythagorean denoising error bound
   `‖P m - m_true‖ ^ 2 ≤ ‖m - m_true‖ ^ 2 - ‖m - P m‖ ^ 2` (in both Euclidean norm and coordinate
   sum-of-squares form).

## Main declarations

- `ProbabilityTheory.truncatedMomentBody`, `ProbabilityTheory.truncatedMomentBody_def`,
  `ProbabilityTheory.mem_truncatedMomentBody_iff`.
- `ProbabilityTheory.momentCurve_mem_truncatedMomentBody`,
  `ProbabilityTheory.nonempty_truncatedMomentBody`, `ProbabilityTheory.convex_truncatedMomentBody`,
  `ProbabilityTheory.truncatedMomentBody_eq_convexHull_momentCurve`,
  `ProbabilityTheory.isCompact_truncatedMomentBody`,
  `ProbabilityTheory.isClosed_truncatedMomentBody`.
- `ProbabilityTheory.truncatedMomentProj`, `ProbabilityTheory.truncatedMomentProj_def`,
  `ProbabilityTheory.truncatedMomentProj_mem`, `ProbabilityTheory.truncatedMomentProj_eq_self`,
  `ProbabilityTheory.truncatedMomentProj_eq_self_iff`, `ProbabilityTheory.truncatedMomentProj_idem`,
  `ProbabilityTheory.truncatedMomentProj_norm_sub_eq_infDist`,
  `ProbabilityTheory.truncatedMomentProj_eq_iff_inner_le_zero`,
  `ProbabilityTheory.truncatedMomentProj_nonexpansive`,
  `ProbabilityTheory.truncatedMomentProj_pythagorean_le`,
  `ProbabilityTheory.truncatedMomentProj_sum_sq_le`.
-/

public section

open MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology

namespace ProbabilityTheory

/-! ### Truncated compact-interval moment body -/

section MomentBody

/-- The truncated moment body of order `l` on `[a, b]`: the set of moment vectors
`(∫ x, x ^ (j + 1) ∂ν)_{j < l}` realized by Borel probability measures `ν` concentrated on
`Set.Icc a b`. -/
@[expose] def truncatedMomentBody (l : ℕ) (a b : ℝ) : Set (EuclideanSpace ℝ (Fin l)) :=
  {m | ∃ ν : ProbabilityMeasure ℝ, (ν : Measure ℝ) (Set.Icc a b) = 1 ∧
    ∀ j : Fin l, ∫ x, x ^ (j.val + 1) ∂(ν : Measure ℝ) = m j}

/-- Definitional unfolding of `ProbabilityTheory.truncatedMomentBody`. -/
theorem truncatedMomentBody_def (l : ℕ) (a b : ℝ) :
    truncatedMomentBody l a b =
      {m | ∃ ν : ProbabilityMeasure ℝ, (ν : Measure ℝ) (Set.Icc a b) = 1 ∧
        ∀ j : Fin l, ∫ x, x ^ (j.val + 1) ∂(ν : Measure ℝ) = m j} :=
  rfl

/-- Membership characterization for `ProbabilityTheory.truncatedMomentBody l a b`. -/
theorem mem_truncatedMomentBody_iff {l : ℕ} {a b : ℝ} {m : EuclideanSpace ℝ (Fin l)} :
    m ∈ truncatedMomentBody l a b ↔
      ∃ ν : ProbabilityMeasure ℝ, (ν : Measure ℝ) (Set.Icc a b) = 1 ∧
        ∀ j : Fin l, ∫ x, x ^ (j.val + 1) ∂(ν : Measure ℝ) = m j :=
  Iff.rfl

private lemma measure_Icc_compl_eq_zero_of_eq_one {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {a b : ℝ} (hμ : μ (Set.Icc a b) = 1) :
    μ (Set.Icc a b)ᶜ = 0 :=
  (prob_compl_eq_zero_iff measurableSet_Icc).mpr hμ

private lemma integrable_pow_of_measure_Icc_eq_one {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {a b : ℝ} (hμ : μ (Set.Icc a b) = 1) (n : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ n) μ := by
  have hcont : IntegrableOn (fun x : ℝ ↦ x ^ n) (Set.Icc a b) μ :=
    (continuous_pow n).continuousOn.integrableOn_Icc
  refine hcont.integrable_of_ae_notMem_eq_zero ?_
  have hcompl : μ (Set.Icc a b)ᶜ = 0 := measure_Icc_compl_eq_zero_of_eq_one hμ
  rw [ae_iff]
  refine measure_mono_null (t := (Set.Icc a b)ᶜ)
    (fun x hx (hmem : x ∈ Set.Icc a b) ↦ hx fun hnot ↦ (hnot hmem).elim) hcompl

/-- Every point `EuclideanSpace.momentCurve l x₀` with `x₀ ∈ Set.Icc a b` belongs to
`truncatedMomentBody l a b`, witnessed by the Dirac probability measure at `x₀`. -/
theorem momentCurve_mem_truncatedMomentBody (l : ℕ) {a b x₀ : ℝ} (hx₀ : x₀ ∈ Set.Icc a b) :
    EuclideanSpace.momentCurve l x₀ ∈ truncatedMomentBody l a b := by
  refine ⟨(Measure.dirac x₀).toProbabilityMeasure, ?_, fun j ↦ ?_⟩
  · rw [Measure.coe_toProbabilityMeasure, Measure.dirac_apply_of_mem hx₀]
  · rw [Measure.coe_toProbabilityMeasure, integral_dirac, EuclideanSpace.momentCurve_apply]

/-- For `a ≤ b`, the truncated moment body `truncatedMomentBody l a b` is nonempty. -/
theorem nonempty_truncatedMomentBody (l : ℕ) {a b : ℝ} (hab : a ≤ b) :
    (truncatedMomentBody l a b).Nonempty :=
  ⟨EuclideanSpace.momentCurve l a, momentCurve_mem_truncatedMomentBody l ⟨le_rfl, hab⟩⟩

/-- When `b < a`, the truncated moment body `truncatedMomentBody l a b` is empty. -/
theorem truncatedMomentBody_eq_empty_of_lt (l : ℕ) {a b : ℝ} (hba : b < a) :
    truncatedMomentBody l a b = ∅ := by
  ext m
  simp only [mem_truncatedMomentBody_iff, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
  intro ν hν _
  rw [Set.Icc_eq_empty_of_lt hba, measure_empty] at hν
  exact zero_ne_one hν

/-- The truncated moment body `truncatedMomentBody l a b` is convex in
`EuclideanSpace ℝ (Fin l)`. -/
theorem convex_truncatedMomentBody (l : ℕ) (a b : ℝ) :
    Convex ℝ (truncatedMomentBody l a b) := by
  rintro m₁ ⟨ν₁, hν₁_supp, hν₁_mom⟩ m₂ ⟨ν₂, hν₂_supp, hν₂_mom⟩ α β hα hβ hαβ
  let μ : Measure ℝ :=
    ENNReal.ofReal α • (ν₁ : Measure ℝ) + ENNReal.ofReal β • (ν₂ : Measure ℝ)
  have hμ_prob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    simp only [μ, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add hα hβ, hαβ, ENNReal.ofReal_one]
  refine ⟨μ.toProbabilityMeasure, ?_, fun j ↦ ?_⟩
  · rw [Measure.coe_toProbabilityMeasure]
    simp only [μ, add_apply, smul_apply, hν₁_supp, hν₂_supp, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add hα hβ, hαβ, ENNReal.ofReal_one]
  · rw [Measure.coe_toProbabilityMeasure]
    have hint₁ : Integrable (fun x : ℝ ↦ x ^ (j.val + 1)) (ENNReal.ofReal α • (ν₁ : Measure ℝ)) :=
      (integrable_pow_of_measure_Icc_eq_one hν₁_supp (j.val + 1)).smul_measure ENNReal.ofReal_ne_top
    have hint₂ : Integrable (fun x : ℝ ↦ x ^ (j.val + 1)) (ENNReal.ofReal β • (ν₂ : Measure ℝ)) :=
      (integrable_pow_of_measure_Icc_eq_one hν₂_supp (j.val + 1)).smul_measure ENNReal.ofReal_ne_top
    rw [integral_add_measure hint₁ hint₂, integral_smul_measure, integral_smul_measure,
      ENNReal.toReal_ofReal hα, ENNReal.toReal_ofReal hβ, smul_eq_mul, smul_eq_mul,
      hν₁_mom j, hν₂_mom j]
    simp

/-- **Richter–Rogosinski / Carathéodory representation**: the truncated compact-interval moment body
`truncatedMomentBody l a b` equals the convex hull of the moment curve image
`EuclideanSpace.momentCurve l '' Set.Icc a b`. -/
theorem truncatedMomentBody_eq_convexHull_momentCurve (l : ℕ) (a b : ℝ) :
    truncatedMomentBody l a b = convexHull ℝ (EuclideanSpace.momentCurve l '' Set.Icc a b) := by
  refine subset_antisymm (fun m hm ↦ ?_) (convexHull_min ?_ (convex_truncatedMomentBody l a b))
  · obtain ⟨ν, hν_supp, hν_mom⟩ := hm
    have hcompl : (ν : Measure ℝ) (Set.Icc a b)ᶜ = 0 :=
      measure_Icc_compl_eq_zero_of_eq_one hν_supp
    let g : Fin l → ℝ → ℝ := fun j x ↦ x ^ (j.val + 1)
    have hg : ∀ j : Fin l, Integrable (g j) (ν : Measure ℝ) :=
      fun j ↦ integrable_pow_of_measure_Icc_eq_one hν_supp (j.val + 1)
    obtain ⟨k, w, ω, _, _, hw_pos, hw_sum, hω_mem, _, hint_eq⟩ :=
      ProbabilityTheory.exists_finite_dirac_integral_pi_eq (ν : Measure ℝ) hcompl hg
    have hm_eq : m = ∑ r : Fin k, w r • EuclideanSpace.momentCurve l (ω r) := by
      ext j
      have hj_dirac : ∫ x, g j x ∂(finiteDiracMeasure w ω) =
        ∑ r : Fin k, w r * (ω r) ^ (j.val + 1) := by
        rw [integral_finiteDiracMeasure (fun r ↦ (hw_pos r).le)]
        simp [g, smul_eq_mul]
      have hj_eq : m j = ∑ r : Fin k, w r * (ω r) ^ (j.val + 1) := by
        rw [← hν_mom j, ← (hint_eq j).2, hj_dirac]
      rw [hj_eq]
      simp [EuclideanSpace.momentCurve_apply]
    rw [hm_eq, ← Finset.centerMass_eq_of_sum_1 Finset.univ
      (fun r ↦ EuclideanSpace.momentCurve l (ω r)) hw_sum]
    exact Finset.centerMass_mem_convexHull Finset.univ (fun r _ ↦ (hw_pos r).le)
      (by rw [hw_sum]; exact zero_lt_one)
      (fun r _ ↦ mem_image_of_mem (EuclideanSpace.momentCurve l) (hω_mem r))
  · rintro _ ⟨x, hx, rfl⟩
    exact momentCurve_mem_truncatedMomentBody l hx

/-- The truncated moment body `truncatedMomentBody l a b` is compact in
`EuclideanSpace ℝ (Fin l)`. -/
theorem isCompact_truncatedMomentBody (l : ℕ) (a b : ℝ) :
    IsCompact (truncatedMomentBody l a b) := by
  rw [truncatedMomentBody_eq_convexHull_momentCurve]
  exact (isCompact_Icc.image (EuclideanSpace.continuous_momentCurve l)).convexHull

/-- The truncated moment body `truncatedMomentBody l a b` is closed in
`EuclideanSpace ℝ (Fin l)`. -/
theorem isClosed_truncatedMomentBody (l : ℕ) (a b : ℝ) :
    IsClosed (truncatedMomentBody l a b) :=
  (isCompact_truncatedMomentBody l a b).isClosed

end MomentBody

/-! ### Euclidean projection and denoising onto the truncated moment body -/

section MomentProjection

/-- Euclidean metric projection (moment denoising) onto `truncatedMomentBody l a b`. -/
@[expose] noncomputable def truncatedMomentProj (l : ℕ) (a b : ℝ)
    (m : EuclideanSpace ℝ (Fin l)) : EuclideanSpace ℝ (Fin l) :=
  Optimization.metricProj (truncatedMomentBody l a b) m

/-- Definitional unfolding of `ProbabilityTheory.truncatedMomentProj`. -/
theorem truncatedMomentProj_def (l : ℕ) (a b : ℝ) (m : EuclideanSpace ℝ (Fin l)) :
    truncatedMomentProj l a b m = Optimization.metricProj (truncatedMomentBody l a b) m :=
  rfl

/-- For `a ≤ b`, the projected moment vector `truncatedMomentProj l a b m` lies in
`truncatedMomentBody l a b`. -/
theorem truncatedMomentProj_mem (l : ℕ) {a b : ℝ} (hab : a ≤ b)
    (m : EuclideanSpace ℝ (Fin l)) :
    truncatedMomentProj l a b m ∈ truncatedMomentBody l a b :=
  Optimization.metricProj_mem (nonempty_truncatedMomentBody l hab)
    (isClosed_truncatedMomentBody l a b) (convex_truncatedMomentBody l a b) m

/-- Valid moment vectors in `truncatedMomentBody l a b` are fixed points of
`truncatedMomentProj l a b`. -/
@[simp]
theorem truncatedMomentProj_eq_self {l : ℕ} {a b : ℝ} {m : EuclideanSpace ℝ (Fin l)}
    (hm : m ∈ truncatedMomentBody l a b) :
    truncatedMomentProj l a b m = m :=
  Optimization.metricProj_eq_self hm

/-- For `a ≤ b`, `truncatedMomentProj l a b m = m` if and only if
`m ∈ truncatedMomentBody l a b`. -/
theorem truncatedMomentProj_eq_self_iff (l : ℕ) {a b : ℝ} (hab : a ≤ b)
    {m : EuclideanSpace ℝ (Fin l)} :
    truncatedMomentProj l a b m = m ↔ m ∈ truncatedMomentBody l a b :=
  Optimization.metricProj_eq_self_iff (nonempty_truncatedMomentBody l hab)
    (isClosed_truncatedMomentBody l a b) (convex_truncatedMomentBody l a b)

/-- Idempotence of `truncatedMomentProj l a b`. -/
@[simp, grind =]
theorem truncatedMomentProj_idem (l : ℕ) (a b : ℝ) (m : EuclideanSpace ℝ (Fin l)) :
    truncatedMomentProj l a b (truncatedMomentProj l a b m) = truncatedMomentProj l a b m :=
  Optimization.metricProj_idem (truncatedMomentBody l a b) m

/-- For `a ≤ b`, the projection residual norm equals the Euclidean point-to-set distance
`Metric.infDist m (truncatedMomentBody l a b)`. -/
theorem truncatedMomentProj_norm_sub_eq_infDist (l : ℕ) {a b : ℝ} (hab : a ≤ b)
    (m : EuclideanSpace ℝ (Fin l)) :
    ‖m - truncatedMomentProj l a b m‖ = Metric.infDist m (truncatedMomentBody l a b) :=
  Optimization.norm_sub_metricProj_eq_infDist (nonempty_truncatedMomentBody l hab)
    (isClosed_truncatedMomentBody l a b) (convex_truncatedMomentBody l a b) m

/-- Variational inequality for `truncatedMomentProj`: for `a ≤ b` and any
`m_true ∈ truncatedMomentBody l a b`,
`⟪m - truncatedMomentProj l a b m, m_true - truncatedMomentProj l a b m⟫_ℝ ≤ 0`. -/
theorem truncatedMomentProj_inner_le_zero (l : ℕ) {a b : ℝ} (hab : a ≤ b)
    (m : EuclideanSpace ℝ (Fin l)) {m_true : EuclideanSpace ℝ (Fin l)}
    (hm_true : m_true ∈ truncatedMomentBody l a b) :
    ⟪m - truncatedMomentProj l a b m, m_true - truncatedMomentProj l a b m⟫_ℝ ≤ 0 :=
  Optimization.inner_sub_metricProj_le_zero (nonempty_truncatedMomentBody l hab)
    (isClosed_truncatedMomentBody l a b) (convex_truncatedMomentBody l a b) m hm_true

/-- Variational characterization of `truncatedMomentProj l a b m` for `a ≤ b`. -/
theorem truncatedMomentProj_eq_iff_inner_le_zero (l : ℕ) {a b : ℝ} (hab : a ≤ b)
    {m p : EuclideanSpace ℝ (Fin l)} :
    p = truncatedMomentProj l a b m ↔
      p ∈ truncatedMomentBody l a b ∧
        ∀ m_true ∈ truncatedMomentBody l a b, ⟪m - p, m_true - p⟫_ℝ ≤ 0 :=
  Optimization.eq_metricProj_iff (nonempty_truncatedMomentBody l hab)
    (isClosed_truncatedMomentBody l a b) (convex_truncatedMomentBody l a b)

/-- Non-expansiveness (`1`-Lipschitz continuity) of `truncatedMomentProj l a b`. -/
theorem truncatedMomentProj_nonexpansive (l : ℕ) (a b : ℝ)
    (m₁ m₂ : EuclideanSpace ℝ (Fin l)) :
    ‖truncatedMomentProj l a b m₁ - truncatedMomentProj l a b m₂‖ ≤ ‖m₁ - m₂‖ := by
  simpa [truncatedMomentProj, dist_eq_norm] using
    (Optimization.lipschitzWith_one_metricProj (truncatedMomentBody l a b)).dist_le_mul m₁ m₂

/-- **Pythagorean denoising inequality**: for `a ≤ b` and any ground-truth moment vector
`m_true ∈ truncatedMomentBody l a b`, projecting `m` onto `truncatedMomentBody l a b` strictly
improves (or preserves) squared Euclidean estimation error by at least the squared projection
residual:
`‖truncatedMomentProj l a b m - m_true‖ ^ 2 ≤
  ‖m - m_true‖ ^ 2 - ‖m - truncatedMomentProj l a b m‖ ^ 2`. -/
theorem truncatedMomentProj_pythagorean_le (l : ℕ) {a b : ℝ} (hab : a ≤ b)
    (m : EuclideanSpace ℝ (Fin l)) {m_true : EuclideanSpace ℝ (Fin l)}
    (hm_true : m_true ∈ truncatedMomentBody l a b) :
    ‖truncatedMomentProj l a b m - m_true‖ ^ 2 ≤
      ‖m - m_true‖ ^ 2 - ‖m - truncatedMomentProj l a b m‖ ^ 2 := by
  set p := truncatedMomentProj l a b m
  have hinner : ⟪m - p, m_true - p⟫_ℝ ≤ 0 :=
    truncatedMomentProj_inner_le_zero l hab m hm_true
  have hid : ‖m - m_true‖ ^ 2 = ‖m - p‖ ^ 2 + ‖p - m_true‖ ^ 2 - 2 * ⟪m - p, m_true - p⟫_ℝ := by
    have hsub : m - m_true = (m - p) - (m_true - p) := by abel
    rw [hsub, norm_sub_sq_real, norm_sub_rev m_true p]
    ring
  linarith

/-- Coordinate sum-of-squares form of the Pythagorean denoising inequality for
`truncatedMomentProj l a b`. -/
theorem truncatedMomentProj_sum_sq_le (l : ℕ) {a b : ℝ} (hab : a ≤ b)
    (m : EuclideanSpace ℝ (Fin l)) {m_true : EuclideanSpace ℝ (Fin l)}
    (hm_true : m_true ∈ truncatedMomentBody l a b) :
    ∑ j : Fin l, (truncatedMomentProj l a b m j - m_true j) ^ 2 ≤
      ∑ j : Fin l, (m j - m_true j) ^ 2 -
        ∑ j : Fin l, (m j - truncatedMomentProj l a b m j) ^ 2 := by
  have hpyth := truncatedMomentProj_pythagorean_le l hab m hm_true
  simpa [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs] using hpyth

end MomentProjection

end ProbabilityTheory
