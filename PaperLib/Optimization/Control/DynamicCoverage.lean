module

public import PaperLib.Optimization.Control.CoverageCost

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Dynamic Coverage Descent, Convex Damping, and Relaxed Lloyd Updates

Quantitative coverage-cost descent guarantees under spatial density drift, model mismatch, convex
density damping, and relaxed Euclidean Lloyd updates in the `Metric` namespace under standard Lean
axioms:

* **Convex-damped density updates**: `Metric.convexDampedDensity α ρ_curr ρ_cand`, with exact
  difference scaling in pointwise and $L^\infty$ seminorms.
* **Dynamic coverage descent**: `Metric.coverageCost_lt_of_density_diff`,
  `Metric.coverageCost_true_lt_of_model_error`,
  `Metric.error_bound_strict_mono_of_coverage_descent`, and
  `Metric.exists_damping_coeff_coverageCost_lt`.
* **Relaxed domain-restricted Euclidean Lloyd updates**: `Metric.relaxedDomainLloydStep`, convex
  domain and Voronoi-cell invariance (`Metric.relaxedDomainLloydStep_mem_of_convex`,
  `Metric.relaxedDomainLloydStep_mem_domainVoronoiCell`,
  `Metric.relaxedDomainLloydStep_mem_interior_domainVoronoiCell`), quantitative quadratic descent
  `Metric.coverageCost_relaxedDomainLloydStep_le`, and strict descent
  `Metric.coverageCost_relaxedDomainLloydStep_lt` for $\alpha \in (0, 2)$.
* **One-dimensional witnesses and sharpness**: concrete interval witnesses and counterexamples on
  `(0, 2) ⊆ ℝ`.

## Main declarations

* `Metric.convexDampedDensity`, `Metric.convexDampedDensity_def`,
  `Metric.convexDampedDensity_apply`, `Metric.convexDampedDensity_sub_self`,
  `Metric.eLpNorm_convexDampedDensity_sub`, `Metric.toReal_eLpNorm_convexDampedDensity_sub`
* `Metric.coverageCost_lt_of_density_diff`, `Metric.coverageCost_true_lt_of_model_error`,
  `Metric.error_bound_strict_mono_of_coverage_descent`,
  `Metric.exists_damping_coeff_coverageCost_lt`
* `Metric.relaxedDomainLloydStep`, `Metric.relaxedDomainLloydStep_def`,
  `Metric.relaxedDomainLloydStep_apply`, `Metric.relaxedDomainLloydStep_zero`,
  `Metric.relaxedDomainLloydStep_one`, `Metric.relaxedDomainLloydStep_mem_of_convex`,
  `Metric.relaxedDomainLloydStep_mem_domainVoronoiCell`,
  `Metric.relaxedDomainLloydStep_mem_interior_domainVoronoiCell`,
  `Metric.coverageCost_relaxedDomainLloydStep_le`, `Metric.coverageCost_relaxedDomainLloydStep_lt`
* `Metric.exists_dynamicCoverageDescent_witness_real`, `Metric.exists_convexDamping_witness_real`,
  `Metric.coverageCost_relaxedDomainLloydStep_real_Ioo_lt`,
  `Metric.exists_densityJump_descent_failure_real`,
  `Metric.exists_modelError_descent_failure_real`
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal

namespace Metric

/-! ### Convex-Damped Density Updates -/

section ConvexDamping

/-- Convex-damped density
$\alpha \rho_{\mathrm{curr}}(q) + (1 - \alpha) \rho_{\mathrm{cand}}(q)$. -/
def convexDampedDensity {X : Type*} (α : ℝ) (ρ_curr ρ_cand : X → ℝ) (q : X) : ℝ :=
  α * ρ_curr q + (1 - α) * ρ_cand q

/-- Definitional functional unfolding of `Metric.convexDampedDensity`. -/
lemma convexDampedDensity_def {X : Type*} (α : ℝ) (ρ_curr ρ_cand : X → ℝ) :
    convexDampedDensity α ρ_curr ρ_cand = fun q ↦ α * ρ_curr q + (1 - α) * ρ_cand q := by rfl

/-- Pointwise evaluation of `Metric.convexDampedDensity`. -/
@[simp, grind =]
lemma convexDampedDensity_apply {X : Type*} (α : ℝ) (ρ_curr ρ_cand : X → ℝ) (q : X) :
    convexDampedDensity α ρ_curr ρ_cand q = α * ρ_curr q + (1 - α) * ρ_cand q := by rfl

/-- Pointwise difference between `Metric.convexDampedDensity α ρ_curr ρ_cand` and `ρ_curr`. -/
theorem convexDampedDensity_sub_self {X : Type*} (α : ℝ) (ρ_curr ρ_cand : X → ℝ) (q : X) :
    convexDampedDensity α ρ_curr ρ_cand q - ρ_curr q = (1 - α) * (ρ_cand q - ρ_curr q) := by
  rw [convexDampedDensity_apply]; ring

/-- Scaling of the $L^\infty$ seminorm under convex damping of the density update. -/
theorem eLpNorm_convexDampedDensity_sub {X : Type*} [MeasurableSpace X]
    (α : ℝ) (ρ_curr ρ_cand : X → ℝ) (ν : Measure X) :
    eLpNorm (fun q ↦ convexDampedDensity α ρ_curr ρ_cand q - ρ_curr q) ⊤ ν =
      ENNReal.ofReal |1 - α| * eLpNorm (fun q ↦ ρ_cand q - ρ_curr q) ⊤ ν := by
  have heq : (fun q ↦ convexDampedDensity α ρ_curr ρ_cand q - ρ_curr q) =
      (1 - α) • fun q ↦ ρ_cand q - ρ_curr q := by
    ext q; rw [Pi.smul_apply, smul_eq_mul, convexDampedDensity_sub_self]
  rw [heq, eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs]

/-- Real-valued $L^\infty$ seminorm scaling under convex damping of the density update. -/
theorem toReal_eLpNorm_convexDampedDensity_sub {X : Type*} [MeasurableSpace X]
    (α : ℝ) (ρ_curr ρ_cand : X → ℝ) (ν : Measure X) :
    (eLpNorm (fun q ↦ convexDampedDensity α ρ_curr ρ_cand q - ρ_curr q) ⊤ ν).toReal =
      |1 - α| * (eLpNorm (fun q ↦ ρ_cand q - ρ_curr q) ⊤ ν).toReal := by
  rw [eLpNorm_convexDampedDensity_sub, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)]

end ConvexDamping

/-! ### Dynamic Coverage Descent Theorems under Density Drift and Model Error -/

section DynamicDescent

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- **Joint site-and-density descent**: if the $L^\infty(\Omega, \mu)$ density update
`ρ_next - ρ_curr` is strictly smaller than the normalized cost decrease
`-(coverageCost Ω μ ρ_curr s_next - coverageCost Ω μ ρ_curr s_curr) / C` for an upper bound
$C \ge \mathrm{voronoiSecondMomentSup}\,\Omega\,\mu\,N$ with $C > 0$, then `coverageCost`
decreases strictly. -/
theorem coverageCost_lt_of_density_diff [OpensMeasurableSpace X]
    {Ω : Set X} (hΩ : MeasurableSet Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    {μ : Measure X} {ρ_curr ρ_next : X → ℝ}
    (hρ_curr : IntegrableOn ρ_curr Ω μ) (hρ_next : IntegrableOn ρ_next Ω μ)
    (he : eLpNorm (fun q ↦ ρ_next q - ρ_curr q) ⊤ (μ.restrict Ω) ≠ ⊤)
    {N : ℕ} {s_curr s_next : Fin N → X} (hs_next : ∀ i : Fin N, s_next i ∈ Ω)
    {C : ℝ} (hC_pos : 0 < C) (hC_bound : voronoiSecondMomentSup Ω μ N ≤ C)
    (h_diff : (eLpNorm (fun q ↦ ρ_next q - ρ_curr q) ⊤ (μ.restrict Ω)).toReal <
      -(coverageCost Ω μ ρ_curr s_next - coverageCost Ω μ ρ_curr s_curr) / C)
    (hμΩ : μ Ω ≠ ⊤ := by finiteness) :
    coverageCost Ω μ ρ_next s_next < coverageCost Ω μ ρ_curr s_curr := by
  let E : ℝ := (eLpNorm (fun q ↦ ρ_next q - ρ_curr q) ⊤ (μ.restrict Ω)).toReal
  have hE0 : 0 ≤ E := ENNReal.toReal_nonneg
  have hlip :
      coverageCost Ω μ ρ_next s_next - coverageCost Ω μ ρ_curr s_next ≤
        voronoiSecondMomentSup Ω μ N * E :=
    (le_abs_self _).trans
      (abs_coverageCost_sub_le_eLpNorm hΩ hΩ_bdd hρ_next hρ_curr he hs_next hμΩ)
  have hCE : C * E < -(coverageCost Ω μ ρ_curr s_next - coverageCost Ω μ ρ_curr s_curr) := by
    rw [mul_comm]; exact (lt_div_iff₀ hC_pos).mp h_diff
  have hsupE : voronoiSecondMomentSup Ω μ N * E ≤ C * E :=
    mul_le_mul_of_nonneg_right hC_bound hE0
  linarith

/-- **True-density descent under bounded model error**: if the surrogate cost decrease
`coverageCost Ω μ ρ_curr s_next - coverageCost Ω μ ρ_curr s_curr` is strictly below
$-2 C \|\rho_{\mathrm{curr}} - \rho_{\mathrm{true}}\|_{L^\infty(\Omega, \mu)}$, then the true
coverage cost strictly decreases from `s_curr` to `s_next`. -/
theorem coverageCost_true_lt_of_model_error [OpensMeasurableSpace X]
    {Ω : Set X} (hΩ : MeasurableSet Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    {μ : Measure X} {ρ_curr ρ_true : X → ℝ}
    (hρ_curr : IntegrableOn ρ_curr Ω μ) (hρ_true : IntegrableOn ρ_true Ω μ)
    (he : eLpNorm (fun q ↦ ρ_curr q - ρ_true q) ⊤ (μ.restrict Ω) ≠ ⊤)
    {N : ℕ} {s_curr s_next : Fin N → X}
    (hs_curr : ∀ i : Fin N, s_curr i ∈ Ω) (hs_next : ∀ i : Fin N, s_next i ∈ Ω)
    {C : ℝ} (hC_bound : voronoiSecondMomentSup Ω μ N ≤ C)
    (h_desc : coverageCost Ω μ ρ_curr s_next - coverageCost Ω μ ρ_curr s_curr <
      -2 * C * (eLpNorm (fun q ↦ ρ_curr q - ρ_true q) ⊤ (μ.restrict Ω)).toReal)
    (hμΩ : μ Ω ≠ ⊤ := by finiteness) :
    coverageCost Ω μ ρ_true s_next < coverageCost Ω μ ρ_true s_curr := by
  let E : ℝ := (eLpNorm (fun q ↦ ρ_curr q - ρ_true q) ⊤ (μ.restrict Ω)).toReal
  have hE0 : 0 ≤ E := ENNReal.toReal_nonneg
  have hneg : (fun q ↦ ρ_true q - ρ_curr q) = -(fun q ↦ ρ_curr q - ρ_true q) := by
    ext q; simp only [Pi.neg_apply, neg_sub]
  have he' : eLpNorm (fun q ↦ ρ_true q - ρ_curr q) ⊤ (μ.restrict Ω) ≠ ⊤ := by
    rw [hneg, eLpNorm_neg]; exact he
  have hE_comm : (eLpNorm (fun q ↦ ρ_true q - ρ_curr q) ⊤ (μ.restrict Ω)).toReal = E := by
    rw [hneg, eLpNorm_neg]
  have h_next :
      coverageCost Ω μ ρ_true s_next - coverageCost Ω μ ρ_curr s_next ≤
        voronoiSecondMomentSup Ω μ N * E := by
    simpa only [hE_comm] using (le_abs_self _).trans
      (abs_coverageCost_sub_le_eLpNorm hΩ hΩ_bdd hρ_true hρ_curr he' hs_next hμΩ)
  have h_curr :
      coverageCost Ω μ ρ_curr s_curr - coverageCost Ω μ ρ_true s_curr ≤
        voronoiSecondMomentSup Ω μ N * E :=
    (le_abs_self _).trans
      (abs_coverageCost_sub_le_eLpNorm hΩ hΩ_bdd hρ_curr hρ_true he hs_curr hμΩ)
  have hsupE : voronoiSecondMomentSup Ω μ N * E ≤ C * E :=
    mul_le_mul_of_nonneg_right hC_bound hE0
  linarith

/-- **Monotonicity of coverage-coupled error bounds**: if the updated model error is essentially
bounded (`eLpNorm ≠ ⊤`) and at most $C_\Phi$ times the true coverage cost at `s_next`
($C_\Phi > 0$), and the true coverage cost strictly decreases, then the coupled error bound strictly
decreases. -/
theorem error_bound_strict_mono_of_coverage_descent (Ω : Set X) (μ : Measure X)
    (ρ_next ρ_true : X → ℝ) {N : ℕ} (s_curr s_next : Fin N → X)
    {C_Φ : ℝ} (hC_Φ : 0 < C_Φ)
    (he : eLpNorm (fun q ↦ ρ_next q - ρ_true q) ⊤ (μ.restrict Ω) ≠ ⊤)
    (h_desc : coverageCost Ω μ ρ_true s_next < coverageCost Ω μ ρ_true s_curr)
    (h_err : (eLpNorm (fun q ↦ ρ_next q - ρ_true q) ⊤ (μ.restrict Ω)).toReal ≤
      C_Φ * coverageCost Ω μ ρ_true s_next) :
    eLpNorm (fun q ↦ ρ_next q - ρ_true q) ⊤ (μ.restrict Ω) ≠ ⊤ ∧
      (eLpNorm (fun q ↦ ρ_next q - ρ_true q) ⊤ (μ.restrict Ω)).toReal ≤
        C_Φ * coverageCost Ω μ ρ_true s_next ∧
      C_Φ * coverageCost Ω μ ρ_true s_next < C_Φ * coverageCost Ω μ ρ_true s_curr :=
  ⟨he, h_err, mul_lt_mul_of_pos_left h_desc hC_Φ⟩

/-- **Existence of a strict-descent damping coefficient**: whenever `s_next` achieves strict
coverage descent under `ρ_curr` and `ρ_cand - ρ_curr` is essentially bounded on `Ω`, there exists
a convex damping coefficient $\alpha \in (0, 1)$ ensuring strict coverage descent under the damped
density `convexDampedDensity α ρ_curr ρ_cand`. -/
theorem exists_damping_coeff_coverageCost_lt [OpensMeasurableSpace X]
    {Ω : Set X} (hΩ : MeasurableSet Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    {μ : Measure X} {ρ_curr ρ_cand : X → ℝ}
    (hρ_curr : IntegrableOn ρ_curr Ω μ) (hρ_cand : IntegrableOn ρ_cand Ω μ)
    (he : eLpNorm (fun q ↦ ρ_cand q - ρ_curr q) ⊤ (μ.restrict Ω) ≠ ⊤)
    {N : ℕ} {s_curr s_next : Fin N → X} (hs_next : ∀ i : Fin N, s_next i ∈ Ω)
    {C : ℝ} (hC_pos : 0 < C) (hC_bound : voronoiSecondMomentSup Ω μ N ≤ C)
    (h_step : coverageCost Ω μ ρ_curr s_next < coverageCost Ω μ ρ_curr s_curr)
    (hμΩ : μ Ω ≠ ⊤ := by finiteness) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧
      coverageCost Ω μ (convexDampedDensity α ρ_curr ρ_cand) s_next <
        coverageCost Ω μ ρ_curr s_curr := by
  let Δ : ℝ := coverageCost Ω μ ρ_curr s_curr - coverageCost Ω μ ρ_curr s_next
  have hΔ : 0 < Δ := sub_pos.mpr h_step
  let E : ℝ := (eLpNorm (fun q ↦ ρ_cand q - ρ_curr q) ⊤ (μ.restrict Ω)).toReal
  have hE0 : 0 ≤ E := ENNReal.toReal_nonneg
  have h_of_alpha : ∀ α : ℝ, 0 < α → α < 1 →
      (1 - α) * E < -(coverageCost Ω μ ρ_curr s_next - coverageCost Ω μ ρ_curr s_curr) / C →
      0 < α ∧ α < 1 ∧
        coverageCost Ω μ (convexDampedDensity α ρ_curr ρ_cand) s_next <
          coverageCost Ω μ ρ_curr s_curr := by
    intro α hα0 hα1 hbound
    refine ⟨hα0, hα1, ?_⟩
    have hρ_damp : IntegrableOn (convexDampedDensity α ρ_curr ρ_cand) Ω μ := by
      rw [convexDampedDensity_def]; exact (hρ_curr.const_mul α).add (hρ_cand.const_mul (1 - α))
    have he_damp : eLpNorm (fun q ↦ convexDampedDensity α ρ_curr ρ_cand q - ρ_curr q) ⊤
        (μ.restrict Ω) ≠ ⊤ := by
      rw [eLpNorm_convexDampedDensity_sub]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top he
    have hbound' : (eLpNorm (fun q ↦ convexDampedDensity α ρ_curr ρ_cand q - ρ_curr q) ⊤
        (μ.restrict Ω)).toReal <
          -(coverageCost Ω μ ρ_curr s_next - coverageCost Ω μ ρ_curr s_curr) / C := by
      rw [toReal_eLpNorm_convexDampedDensity_sub, abs_of_pos (sub_pos.mpr hα1)]; exact hbound
    exact coverageCost_lt_of_density_diff hΩ hΩ_bdd hρ_curr hρ_damp he_damp hs_next hC_pos
      hC_bound hbound' hμΩ
  rcases eq_or_lt_of_le hE0 with hE_zero | hE_pos
  · refine ⟨1 / 2, h_of_alpha (1 / 2) (by norm_num) (by norm_num) ?_⟩
    rw [← hE_zero, mul_zero]; exact div_pos (by simpa [Δ] using hΔ) hC_pos
  · let δ : ℝ := min (1 / 2 : ℝ) (Δ / (2 * C * E))
    have hδ_pos : 0 < δ :=
      lt_min (by norm_num) (div_pos hΔ (mul_pos (mul_pos two_pos hC_pos) hE_pos))
    have hδ_half : δ ≤ 1 / 2 := min_le_left _ _
    have hδ_bound : δ ≤ Δ / (2 * C * E) := min_le_right _ _
    refine ⟨1 - δ, h_of_alpha (1 - δ) (by linarith) (by linarith) ?_⟩
    have h1_sub : 1 - (1 - δ) = δ := by ring
    rw [h1_sub]
    have hmul : δ * E ≤ Δ / (2 * C) :=
      (mul_le_mul_of_nonneg_right hδ_bound hE0).trans_eq (by field_simp [hE_pos.ne', hC_pos.ne'])
    have hhalf_lt : Δ / (2 * C) < Δ / C := by
      rw [div_lt_div_iff₀ (mul_pos two_pos hC_pos) hC_pos]; nlinarith
    have hneg_eq :
        -(coverageCost Ω μ ρ_curr s_next - coverageCost Ω μ ρ_curr s_curr) / C = Δ / C := by
      simp only [Δ, neg_sub]
    exact hmul.trans_lt (hneg_eq ▸ hhalf_lt)

end DynamicDescent

/-! ### Relaxed Domain-Restricted Euclidean Lloyd Descent -/

section RelaxedLloydDefs

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V]

/-- One step of the relaxed domain-restricted Lloyd map
$(1 - \alpha) s_i + \alpha\, \mathrm{cent}_\mu(V_i(\Omega, s), s_i)$, moving each site `s i` a
fraction `α` toward the `μ`-centroid of `domainVoronoiCell Ω s i` (retaining `s i` if that cell is
`μ`-null). -/
noncomputable def relaxedDomainLloydStep (Ω : Set V) (μ : Measure V) (α : ℝ) {N : ℕ}
    (s : Fin N → V) (i : Fin N) : V :=
  (1 - α) • s i + α • cellCentroid μ (domainVoronoiCell Ω s i) (s i)

/-- Definitional functional unfolding of `Metric.relaxedDomainLloydStep`. -/
lemma relaxedDomainLloydStep_def (Ω : Set V) (μ : Measure V) (α : ℝ) {N : ℕ} (s : Fin N → V) :
    relaxedDomainLloydStep Ω μ α s =
      fun i ↦ (1 - α) • s i + α • cellCentroid μ (domainVoronoiCell Ω s i) (s i) := by rfl

/-- Coordinate evaluation of `Metric.relaxedDomainLloydStep`. -/
@[simp, grind =]
lemma relaxedDomainLloydStep_apply (Ω : Set V) (μ : Measure V) (α : ℝ) {N : ℕ}
    (s : Fin N → V) (i : Fin N) :
    relaxedDomainLloydStep Ω μ α s i =
      (1 - α) • s i + α • cellCentroid μ (domainVoronoiCell Ω s i) (s i) := by rfl

/-- At zero step size `α = 0`, `Metric.relaxedDomainLloydStep` is the identity map. -/
lemma relaxedDomainLloydStep_zero (Ω : Set V) (μ : Measure V) {N : ℕ} (s : Fin N → V) :
    relaxedDomainLloydStep Ω μ 0 s = s := by ext i; simp

/-- At unit step size `α = 1`, `Metric.relaxedDomainLloydStep` moves each site directly to its
domain Voronoi cell centroid. -/
lemma relaxedDomainLloydStep_one (Ω : Set V) (μ : Measure V) {N : ℕ} (s : Fin N → V) :
    relaxedDomainLloydStep Ω μ 1 s =
      fun i ↦ cellCentroid μ (domainVoronoiCell Ω s i) (s i) := by ext i; simp

/-- **Convex domain invariance**: if `Ω` is convex, `s i ∈ Ω`, the cell centroid lies in `Ω`, and
`α ∈ [0, 1]`, then `relaxedDomainLloydStep Ω μ α s i ∈ Ω`. -/
theorem relaxedDomainLloydStep_mem_of_convex {Ω : Set V} (hΩ : Convex ℝ Ω)
    (μ : Measure V) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) {N : ℕ} {s : Fin N → V}
    {i : Fin N} (hs : s i ∈ Ω)
    (hc : cellCentroid μ (domainVoronoiCell Ω s i) (s i) ∈ Ω) :
    relaxedDomainLloydStep Ω μ α s i ∈ Ω := by
  rw [relaxedDomainLloydStep_apply]
  exact hΩ hs hc (sub_nonneg.mpr hα.2) hα.1 (sub_add_cancel 1 α)

end RelaxedLloydDefs

section RelaxedLloydCellInvariance

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V]

/-- **Voronoi-cell invariance**: in a real inner product space, if `Ω` is convex, both `s i` and
its cell centroid lie in `domainVoronoiCell Ω s i`, and `α ∈ [0, 1]`, then
`relaxedDomainLloydStep Ω μ α s i ∈ domainVoronoiCell Ω s i`. -/
theorem relaxedDomainLloydStep_mem_domainVoronoiCell {Ω : Set V} (hΩ : Convex ℝ Ω)
    (μ : Measure V) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) {N : ℕ} {s : Fin N → V}
    {i : Fin N} (hs : s i ∈ domainVoronoiCell Ω s i)
    (hc : cellCentroid μ (domainVoronoiCell Ω s i) (s i) ∈ domainVoronoiCell Ω s i) :
    relaxedDomainLloydStep Ω μ α s i ∈ domainVoronoiCell Ω s i := by
  rw [relaxedDomainLloydStep_apply]
  exact (convex_domainVoronoiCell hΩ s i) hs hc (sub_nonneg.mpr hα.2) hα.1 (sub_add_cancel 1 α)

/-- **Open-segment Voronoi interiority**: in a real inner product space, if `Ω` is open and
convex, `s i ∈ Ω`, `cellCentroid μ (domainVoronoiCell Ω s i) (s i) ∈ domainVoronoiCell Ω s i`, and
`α ∈ (0, 1)`, then `relaxedDomainLloydStep Ω μ α s i ∈ interior (domainVoronoiCell Ω s i)`. -/
theorem relaxedDomainLloydStep_mem_interior_domainVoronoiCell {Ω : Set V}
    (hΩ_open : IsOpen Ω) (hΩ_conv : Convex ℝ Ω) (μ : Measure V)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) {N : ℕ} {s : Fin N → V} {i : Fin N}
    (hs : s i ∈ Ω)
    (hc : cellCentroid μ (domainVoronoiCell Ω s i) (s i) ∈ domainVoronoiCell Ω s i) :
    relaxedDomainLloydStep Ω μ α s i ∈ interior (domainVoronoiCell Ω s i) := by
  obtain ⟨hcΩ, hle, hlt⟩ := mem_domainVoronoiCell_dist_iff.mp hc
  rw [relaxedDomainLloydStep_apply]
  exact openSegment_subset_interior_domainVoronoiCell hΩ_open hΩ_conv hs hcΩ rfl hle hlt hα

end RelaxedLloydCellInvariance

section RelaxedLloydDescent

private lemma cellCentroid_restrict_eq_of_subset {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] {ν : Measure E} {Ω A : Set E}
    (hΩ : MeasurableSet Ω) (hA_meas : MeasurableSet A) (hA : A ⊆ Ω) (s₀ : E) :
    cellCentroid (ν.restrict Ω) A s₀ = cellCentroid ν A s₀ := by
  have hmeas : (ν.restrict Ω) A = ν A := by
    rw [Measure.restrict_apply' hΩ, Set.inter_eq_self_of_subset_left hA]
  have hreal : (ν.restrict Ω).real A = ν.real A := by simp only [Measure.real, hmeas]
  have hrest : (ν.restrict Ω).restrict A = ν.restrict A := by
    rw [Measure.restrict_restrict hA_meas, Set.inter_eq_self_of_subset_left hA]
  simp only [cellCentroid_def, hmeas, hreal, hrest]

private lemma setIntegral_withDensity_ofReal_eq {X : Type*} [MeasurableSpace X]
    {Ω A : Set X} (hA_meas : MeasurableSet A) (hA_sub : A ⊆ Ω)
    {μ : Measure X} {ρ : X → ℝ} (hρ_nonneg : ∀ q ∈ Ω, 0 ≤ ρ q)
    (hρ_int : IntegrableOn ρ Ω μ) (f : X → ℝ) :
    ∫ q in A, f q ∂(μ.withDensity fun q ↦ ENNReal.ofReal (ρ q)) =
      ∫ q in A, ρ q * f q ∂μ := by
  have hw_ae : AEMeasurable (fun q ↦ ENNReal.ofReal (ρ q)) (μ.restrict A) :=
    (hρ_int.mono_set hA_sub).aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hw_top : ∀ᵐ q ∂(μ.restrict A), ENNReal.ofReal (ρ q) < ⊤ :=
    Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  rw [setIntegral_withDensity_eq_setIntegral_toReal_smul₀ hw_ae hw_top f hA_meas]
  refine setIntegral_congr_fun hA_meas fun q hq ↦ ?_
  rw [ENNReal.toReal_ofReal (hρ_nonneg q (hA_sub hq)), smul_eq_mul]

private lemma measureReal_withDensity_ofReal_eq {X : Type*} [MeasurableSpace X]
    {Ω A : Set X} (hA_meas : MeasurableSet A) (hA_sub : A ⊆ Ω)
    {μ : Measure X} {ρ : X → ℝ} (hρ_nonneg : ∀ q ∈ Ω, 0 ≤ ρ q)
    (hρ_int : IntegrableOn ρ Ω μ) :
    (μ.withDensity fun q ↦ ENNReal.ofReal (ρ q)).real A = ∫ q in A, ρ q ∂μ := by
  simpa only [setIntegral_const, smul_eq_mul, mul_one] using
    setIntegral_withDensity_ofReal_eq hA_meas hA_sub hρ_nonneg hρ_int fun _ ↦ (1 : ℝ)

private lemma isFiniteMeasure_restrict_withDensity_ofReal {X : Type*} [MeasurableSpace X]
    {Ω : Set X} (hΩ : MeasurableSet Ω) {μ : Measure X} {ρ : X → ℝ}
    (hρ_int : IntegrableOn ρ Ω μ) :
    IsFiniteMeasure ((μ.withDensity fun q ↦ ENNReal.ofReal (ρ q)).restrict Ω) := by
  refine ⟨?_⟩
  rw [Measure.restrict_apply_univ, withDensity_apply _ hΩ]
  refine (lintegral_mono fun q ↦ ?_).trans_lt hρ_int.hasFiniteIntegral
  rw [Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (le_abs_self (ρ q))

private lemma integrable_norm_sq_restrict_withDensity_ofReal
    {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {Ω : Set E} (hΩ : MeasurableSet Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    {μ : Measure E} {ρ : E → ℝ} (hρ_int : IntegrableOn ρ Ω μ) :
    Integrable (fun q : E ↦ ‖q‖ ^ 2)
      ((μ.withDensity fun q ↦ ENNReal.ofReal (ρ q)).restrict Ω) := by
  have : IsFiniteMeasure ((μ.withDensity fun q ↦ ENNReal.ofReal (ρ q)).restrict Ω) :=
    isFiniteMeasure_restrict_withDensity_ofReal hΩ hρ_int
  obtain ⟨R, hR⟩ := hΩ_bdd.subset_closedBall (0 : E)
  refine Integrable.of_bound (continuous_norm.pow 2).aestronglyMeasurable (R ^ 2)
    (ae_restrict_of_forall_mem hΩ fun q hq ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hqR : ‖q‖ ≤ R := by simpa only [Metric.mem_closedBall, dist_zero_right] using hR hq
  exact pow_le_pow_left₀ (norm_nonneg q) hqR 2

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [MeasurableSpace V] [OpensMeasurableSpace V] [SecondCountableTopology V]

private lemma setIntegral_relaxed_step_dist_sq_eq
    {Ω A : Set V} (hΩ : MeasurableSet Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hA_meas : MeasurableSet A) (hA_sub : A ⊆ Ω)
    {μ : Measure V} {ρ : V → ℝ} (hρ_nonneg : ∀ q ∈ Ω, 0 ≤ ρ q)
    (hρ_int : IntegrableOn ρ Ω μ) (α : ℝ) (s₀ : V) :
    let ν := μ.withDensity fun q ↦ ENNReal.ofReal (ρ q)
    let c := cellCentroid ν A s₀
    ∫ q in A, ρ q * dist q ((1 - α) • s₀ + α • c) ^ 2 ∂μ =
      (∫ q in A, ρ q * dist q s₀ ^ 2 ∂μ) -
        α * (2 - α) * (∫ q in A, ρ q ∂μ) * ‖s₀ - c‖ ^ 2 := by
  let ν : Measure V := μ.withDensity fun q ↦ ENNReal.ofReal (ρ q)
  let νΩ : Measure V := ν.restrict Ω
  let c : V := cellCentroid ν A s₀
  let z : V := (1 - α) • s₀ + α • c
  have : IsFiniteMeasure νΩ := isFiniteMeasure_restrict_withDensity_ofReal hΩ hρ_int
  have hnorm_sq : Integrable (fun q : V ↦ ‖q‖ ^ 2) νΩ :=
    integrable_norm_sq_restrict_withDensity_ofReal hΩ hΩ_bdd hρ_int
  have hc_eq : cellCentroid νΩ A s₀ = c :=
    cellCentroid_restrict_eq_of_subset hΩ hA_meas hA_sub s₀
  have hrest : νΩ.restrict A = ν.restrict A := by
    rw [Measure.restrict_restrict hA_meas, Set.inter_eq_self_of_subset_left hA_sub]
  have hmeas_eq : νΩ A = ν A := by
    rw [Measure.restrict_apply' hΩ, Set.inter_eq_self_of_subset_left hA_sub]
  have hreal_eq : νΩ.real A = ∫ q in A, ρ q ∂μ := by
    have h1 : νΩ.real A = ν.real A := by simp only [Measure.real, hmeas_eq]
    exact h1.trans (measureReal_withDensity_ofReal_eq hA_meas hA_sub hρ_nonneg hρ_int)
  have hint_conv : ∀ p : V, ∫ q in A, ‖q - p‖ ^ 2 ∂νΩ = ∫ q in A, ρ q * dist q p ^ 2 ∂μ := by
    intro p
    rw [hrest, setIntegral_withDensity_ofReal_eq hA_meas hA_sub hρ_nonneg hρ_int]
    simp_rw [dist_eq_norm]
  have hs₀_id : ∫ q in A, ‖q - s₀‖ ^ 2 ∂νΩ =
      (∫ q in A, ‖q - c‖ ^ 2 ∂νΩ) + νΩ.real A * ‖s₀ - c‖ ^ 2 := by
    simpa only [hc_eq] using setIntegral_norm_sub_sq_fallback_eq_cellCentroid hnorm_sq A s₀
  have hz_id : ∫ q in A, ‖q - z‖ ^ 2 ∂νΩ =
      (∫ q in A, ‖q - s₀‖ ^ 2 ∂νΩ) - α * (2 - α) * νΩ.real A * ‖s₀ - c‖ ^ 2 := by
    by_cases hA0 : νΩ A = 0
    · have hc_s₀ : c = s₀ := cellCentroid_of_measure_eq_zero (hmeas_eq ▸ hA0) s₀
      have hz_s₀ : z = s₀ := by simp only [z, hc_s₀]; module
      have hreal0 : νΩ.real A = 0 := by simp [Measure.real, hA0]
      rw [hz_s₀, hreal0]; ring
    · have hz_cent : ∫ q in A, ‖q - z‖ ^ 2 ∂νΩ =
          (∫ q in A, ‖q - c‖ ^ 2 ∂νΩ) + νΩ.real A * ‖z - c‖ ^ 2 := by
        simpa only [hc_eq] using setIntegral_norm_sub_sq_eq_cellCentroid hnorm_sq s₀ z hA0
      have hzc : z - c = (1 - α) • (s₀ - c) := by simp only [z]; module
      have hzc_sq : ‖z - c‖ ^ 2 = (1 - α) ^ 2 * ‖s₀ - c‖ ^ 2 := by
        rw [hzc, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      rw [hz_cent, hzc_sq, hs₀_id]; ring
  simpa only [hint_conv z, hint_conv s₀, hreal_eq] using hz_id

/-- **Quantitative relaxed Euclidean Lloyd coverage descent**: for any nonnegative integrable
density `ρ` on a measurable bounded domain `Ω` in a separable real Hilbert space `V`, any step
size `α : ℝ`, and any configuration `s : Fin N → V`, setting
`ν = μ.withDensity (fun q ↦ ENNReal.ofReal (ρ q))` yields
$J_\Omega(\mu, \rho; s') \le J_\Omega(\mu, \rho; s) - \alpha (2 - \alpha)
\sum_i \bigl(\int_{V_i(\Omega, s)} \rho\, d\mu\bigr) \|s_i - c_i\|^2$. -/
theorem coverageCost_relaxedDomainLloydStep_le
    {Ω : Set V} (hΩ : MeasurableSet Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    {μ : Measure V} {ρ : V → ℝ} (hρ_nonneg : ∀ q ∈ Ω, 0 ≤ ρ q)
    (hρ_int : IntegrableOn ρ Ω μ) (α : ℝ) {N : ℕ} (s : Fin N → V) :
    coverageCost Ω μ ρ
        (relaxedDomainLloydStep Ω (μ.withDensity fun q ↦ ENNReal.ofReal (ρ q)) α s) ≤
      coverageCost Ω μ ρ s -
        α * (2 - α) * ∑ i : Fin N, (∫ q in domainVoronoiCell Ω s i, ρ q ∂μ) *
          ‖s i - cellCentroid (μ.withDensity fun q ↦ ENNReal.ofReal (ρ q))
            (domainVoronoiCell Ω s i) (s i)‖ ^ 2 := by
  let ν : Measure V := μ.withDensity fun q ↦ ENNReal.ofReal (ρ q)
  let s' : Fin N → V := relaxedDomainLloydStep Ω ν α s
  calc
    coverageCost Ω μ ρ s'
      ≤ ∑ i : Fin N, ∫ q in domainVoronoiCell Ω s i, ρ q * dist q (s' i) ^ 2 ∂μ :=
        coverageCost_le_sum_domainVoronoiCell hΩ hΩ_bdd hρ_nonneg hρ_int s s'
    _ = ∑ i : Fin N, ((∫ q in domainVoronoiCell Ω s i, ρ q * dist q (s i) ^ 2 ∂μ) -
          α * (2 - α) * (∫ q in domainVoronoiCell Ω s i, ρ q ∂μ) *
            ‖s i - cellCentroid ν (domainVoronoiCell Ω s i) (s i)‖ ^ 2) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simpa only [s', relaxedDomainLloydStep_apply] using
          setIntegral_relaxed_step_dist_sq_eq hΩ hΩ_bdd
            (measurableSet_domainVoronoiCell hΩ s i)
            (domainVoronoiCell_subset_domain Ω s i) hρ_nonneg hρ_int α (s i)
    _ = coverageCost Ω μ ρ s -
          α * (2 - α) * ∑ i : Fin N, (∫ q in domainVoronoiCell Ω s i, ρ q ∂μ) *
            ‖s i - cellCentroid ν (domainVoronoiCell Ω s i) (s i)‖ ^ 2 := by
        rw [Finset.sum_sub_distrib, ← coverageCost_def, Finset.mul_sum]; simp_rw [mul_assoc]

/-- **Strict relaxed Euclidean Lloyd coverage descent**: when `α ∈ (0, 2)` and at least one cell
has positive `ρ`-mass and non-centroidal generator `s i ≠ c i`, `Metric.relaxedDomainLloydStep`
strictly decreases `Metric.coverageCost`. -/
theorem coverageCost_relaxedDomainLloydStep_lt
    {Ω : Set V} (hΩ : MeasurableSet Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    {μ : Measure V} {ρ : V → ℝ} (hρ_nonneg : ∀ q ∈ Ω, 0 ≤ ρ q)
    (hρ_int : IntegrableOn ρ Ω μ) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 2)
    {N : ℕ} {s : Fin N → V}
    (hex : ∃ i : Fin N, 0 < (∫ q in domainVoronoiCell Ω s i, ρ q ∂μ) ∧
      s i ≠ cellCentroid (μ.withDensity fun q ↦ ENNReal.ofReal (ρ q))
        (domainVoronoiCell Ω s i) (s i)) :
    coverageCost Ω μ ρ
        (relaxedDomainLloydStep Ω (μ.withDensity fun q ↦ ENNReal.ofReal (ρ q)) α s) <
      coverageCost Ω μ ρ s := by
  let ν : Measure V := μ.withDensity fun q ↦ ENNReal.ofReal (ρ q)
  obtain ⟨i, hi_mass, hi_ne⟩ := hex
  have hdesc := coverageCost_relaxedDomainLloydStep_le hΩ hΩ_bdd hρ_nonneg hρ_int α s
  have hterm_pos :
      0 < (∫ q in domainVoronoiCell Ω s i, ρ q ∂μ) *
        ‖s i - cellCentroid ν (domainVoronoiCell Ω s i) (s i)‖ ^ 2 :=
    mul_pos hi_mass (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hi_ne)))
  have hsum_pos :
      0 < ∑ j : Fin N, (∫ q in domainVoronoiCell Ω s j, ρ q ∂μ) *
        ‖s j - cellCentroid ν (domainVoronoiCell Ω s j) (s j)‖ ^ 2 :=
    hterm_pos.trans_le <| Finset.single_le_sum
      (f := fun j : Fin N ↦ (∫ q in domainVoronoiCell Ω s j, ρ q ∂μ) *
        ‖s j - cellCentroid ν (domainVoronoiCell Ω s j) (s j)‖ ^ 2)
      (fun j _ ↦ mul_nonneg
        (setIntegral_nonneg (measurableSet_domainVoronoiCell hΩ s j) fun q hq ↦
          hρ_nonneg q (domainVoronoiCell_subset_domain Ω s j hq))
        (sq_nonneg _))
      (Finset.mem_univ i)
  have hgain_pos :
      0 < α * (2 - α) * ∑ j : Fin N, (∫ q in domainVoronoiCell Ω s j, ρ q ∂μ) *
        ‖s j - cellCentroid ν (domainVoronoiCell Ω s j) (s j)‖ ^ 2 :=
    mul_pos (mul_pos hα.1 (sub_pos.mpr hα.2)) hsum_pos
  linarith

end RelaxedLloydDescent

/-! ### Explicit One-Dimensional Non-Vacuity and Sharpness Witnesses on $\mathbb{R}$ -/

section RealWitnesses

private lemma volume_Ioo_zero_two_ne_top : volume (Set.Ioo (0 : ℝ) 2) ≠ ⊤ := by
  rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top

private lemma integrableOn_const_Ioo_zero_two (c : ℝ) :
    IntegrableOn (fun _ : ℝ ↦ c) (Set.Ioo (0 : ℝ) 2) volume :=
  integrableOn_const (hs := volume_Ioo_zero_two_ne_top)

private lemma eLpNorm_const_sub_const_Ioo_zero_two (a b : ℝ) :
    eLpNorm (fun _ : ℝ ↦ a - b) ⊤ (volume.restrict (Set.Ioo (0 : ℝ) 2)) =
      ENNReal.ofReal |a - b| := by
  have hne : volume.restrict (Set.Ioo (0 : ℝ) 2) ≠ 0 := by
    intro h
    have hmem : volume (Set.Ioo (0 : ℝ) 2) = 0 := by
      simpa using congrArg (fun m : Measure ℝ ↦ m Set.univ) h
    rw [Real.volume_Ioo] at hmem; norm_num at hmem
  rw [eLpNorm_const (a - b) (by simp) hne, ENNReal.toReal_top, div_zero, ENNReal.rpow_zero,
    mul_one, Real.eNorm_eq_ofReal_abs]

private lemma setIntegral_Ioo_sub_sq {u v c : ℝ} (huv : u ≤ v) :
    ∫ q in Set.Ioo u v, (q - c) ^ 2 ∂volume = ((v - c) ^ 3 - (u - c) ^ 3) / 3 := by
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le huv]
  have hderiv : ∀ x ∈ Set.uIcc u v,
      HasDerivAt (fun t : ℝ ↦ (t - c) ^ 3 / 3) ((x - c) ^ 2) x := fun x _ ↦ by
    simpa using (((hasDerivAt_id x).sub_const c).pow 3).div_const 3
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (((continuous_id.sub continuous_const).pow 2).intervalIntegrable u v)]; ring

/-- Joint non-vacuity witness on `(0, 2)` simultaneously inhabiting
`Metric.coverageCost_lt_of_density_diff`, `Metric.coverageCost_true_lt_of_model_error`, and
`Metric.error_bound_strict_mono_of_coverage_descent` with distinct densities `ρ_true`, `ρ_curr`,
and `ρ_next`. -/
theorem exists_dynamicCoverageDescent_witness_real :
    ∃ (Ω : Set ℝ) (ρ_true ρ_curr ρ_next : ℝ → ℝ) (s_curr s_next : Fin 2 → ℝ) (C C_Φ : ℝ),
      MeasurableSet Ω ∧ Bornology.IsBounded Ω ∧
      IntegrableOn ρ_true Ω volume ∧ IntegrableOn ρ_curr Ω volume ∧
      IntegrableOn ρ_next Ω volume ∧
      (∀ i : Fin 2, s_curr i ∈ Ω) ∧ (∀ i : Fin 2, s_next i ∈ Ω) ∧
      0 < C ∧ voronoiSecondMomentSup Ω volume 2 ≤ C ∧ 0 < C_Φ ∧
      coverageCost Ω volume ρ_next s_next < coverageCost Ω volume ρ_curr s_curr ∧
      coverageCost Ω volume ρ_true s_next < coverageCost Ω volume ρ_true s_curr ∧
      (eLpNorm (fun q ↦ ρ_next q - ρ_true q) ⊤ (volume.restrict Ω) ≠ ⊤ ∧
        (eLpNorm (fun q ↦ ρ_next q - ρ_true q) ⊤ (volume.restrict Ω)).toReal ≤
          C_Φ * coverageCost Ω volume ρ_true s_next ∧
        C_Φ * coverageCost Ω volume ρ_true s_next <
          C_Φ * coverageCost Ω volume ρ_true s_curr) := by
  let Ω : Set ℝ := Set.Ioo (0 : ℝ) 2
  let ρ_true : ℝ → ℝ := fun _ ↦ 1
  let ρ_curr : ℝ → ℝ := fun _ ↦ 201 / 200
  let ρ_next : ℝ → ℝ := fun _ ↦ 401 / 400
  let s_curr : Fin 2 → ℝ := ![1 / 4, 7 / 4]
  let s_next : Fin 2 → ℝ := ![1 / 2, 3 / 2]
  have hs_curr : ∀ i : Fin 2, s_curr i ∈ Ω := fun i ↦ by fin_cases i <;> norm_num [Ω, s_curr]
  have hs_next : ∀ i : Fin 2, s_next i ∈ Ω := fun i ↦ by fin_cases i <;> norm_num [Ω, s_next]
  have hmul_curr : (fun _ : ℝ ↦ (201 / 200 : ℝ) * (1 : ℝ)) = ρ_curr := by ext; ring
  have hcurr : coverageCost Ω volume ρ_curr s_curr = (201 / 200) * (7 / 24) := by
    have hsmul := coverageCost_smul_density Ω volume (201 / 200) (fun _ ↦ (1 : ℝ)) s_curr
    rwa [hmul_curr, coverageCost_real_Ioo_one_fourth_seven_fourths] at hsmul
  have hnext : coverageCost Ω volume ρ_curr s_next = (201 / 200) * (1 / 6) := by
    have hsmul := coverageCost_smul_density Ω volume (201 / 200) (fun _ ↦ (1 : ℝ)) s_next
    rwa [hmul_curr, coverageCost_real_Ioo_one_half_three_halves] at hsmul
  refine ⟨Ω, ρ_true, ρ_curr, ρ_next, s_curr, s_next, 8, 1 / 10,
    measurableSet_Ioo, isBounded_Ioo 0 2, integrableOn_const_Ioo_zero_two 1,
    integrableOn_const_Ioo_zero_two (201 / 200), integrableOn_const_Ioo_zero_two (401 / 400),
    hs_curr, hs_next, by norm_num, voronoiSecondMomentSup_real_Ioo_le_eight, by norm_num,
    ?_, ?_, ?_⟩
  · have he : eLpNorm (fun q ↦ ρ_next q - ρ_curr q) ⊤ (volume.restrict Ω) ≠ ⊤ := by
      rw [eLpNorm_const_sub_const_Ioo_zero_two]; exact ENNReal.ofReal_ne_top
    refine coverageCost_lt_of_density_diff measurableSet_Ioo (isBounded_Ioo 0 2)
      (integrableOn_const_Ioo_zero_two (201 / 200)) (integrableOn_const_Ioo_zero_two (401 / 400))
      he hs_next (by norm_num) voronoiSecondMomentSup_real_Ioo_le_eight ?_
      volume_Ioo_zero_two_ne_top
    rw [eLpNorm_const_sub_const_Ioo_zero_two, hcurr, hnext]; norm_num
  · have he : eLpNorm (fun q ↦ ρ_curr q - ρ_true q) ⊤ (volume.restrict Ω) ≠ ⊤ := by
      rw [eLpNorm_const_sub_const_Ioo_zero_two]; exact ENNReal.ofReal_ne_top
    refine coverageCost_true_lt_of_model_error measurableSet_Ioo (isBounded_Ioo 0 2)
      (integrableOn_const_Ioo_zero_two (201 / 200)) (integrableOn_const_Ioo_zero_two 1) he
      hs_curr hs_next voronoiSecondMomentSup_real_Ioo_le_eight ?_ volume_Ioo_zero_two_ne_top
    rw [eLpNorm_const_sub_const_Ioo_zero_two, hcurr, hnext]; norm_num
  · have he : eLpNorm (fun q ↦ ρ_next q - ρ_true q) ⊤ (volume.restrict Ω) ≠ ⊤ := by
      rw [eLpNorm_const_sub_const_Ioo_zero_two]; exact ENNReal.ofReal_ne_top
    refine error_bound_strict_mono_of_coverage_descent Ω volume ρ_next ρ_true s_curr s_next
      (by norm_num) he ?_ ?_
    · rw [coverageCost_real_Ioo_one_half_three_halves,
        coverageCost_real_Ioo_one_fourth_seven_fourths]; norm_num
    · rw [eLpNorm_const_sub_const_Ioo_zero_two, coverageCost_real_Ioo_one_half_three_halves]
      norm_num

/-- Non-vacuity witness for `Metric.exists_damping_coeff_coverageCost_lt` on `(0, 2)` when the
undamped candidate density `ρ_cand = 2` has a large jump from `ρ_curr = 1`. -/
theorem exists_convexDamping_witness_real :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧
      coverageCost (Set.Ioo (0 : ℝ) 2) volume
        (convexDampedDensity α (fun _ ↦ (1 : ℝ)) (fun _ ↦ 2)) ![(1 / 2 : ℝ), 3 / 2] <
        coverageCost (Set.Ioo (0 : ℝ) 2) volume (fun _ ↦ (1 : ℝ)) ![(1 / 4 : ℝ), 7 / 4] := by
  have he : eLpNorm (fun _ : ℝ ↦ (2 : ℝ) - 1) ⊤
      (volume.restrict (Set.Ioo (0 : ℝ) 2)) ≠ ⊤ := by
    rw [eLpNorm_const_sub_const_Ioo_zero_two]; exact ENNReal.ofReal_ne_top
  refine exists_damping_coeff_coverageCost_lt measurableSet_Ioo (isBounded_Ioo 0 2)
    (integrableOn_const_Ioo_zero_two 1) (integrableOn_const_Ioo_zero_two 2) he
    (fun i ↦ by fin_cases i <;> norm_num) (by norm_num)
    voronoiSecondMomentSup_real_Ioo_le_eight ?_ volume_Ioo_zero_two_ne_top
  rw [coverageCost_real_Ioo_one_half_three_halves, coverageCost_real_Ioo_one_fourth_seven_fourths]
  norm_num

/-- Concrete one-dimensional strict-descent witness for `Metric.relaxedDomainLloydStep` on
`(0, 2)` from `s = ![1/4, 7/4]` for every relaxation step size `α ∈ (0, 2)`. -/
theorem coverageCost_relaxedDomainLloydStep_real_Ioo_lt {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 2) :
    coverageCost (Set.Ioo (0 : ℝ) 2) volume (fun _ ↦ (1 : ℝ))
        (relaxedDomainLloydStep (Set.Ioo (0 : ℝ) 2)
          (volume.withDensity fun _ ↦ ENNReal.ofReal (1 : ℝ)) α ![(1 / 4 : ℝ), 7 / 4]) <
      coverageCost (Set.Ioo (0 : ℝ) 2) volume (fun _ ↦ (1 : ℝ)) ![(1 / 4 : ℝ), 7 / 4] := by
  obtain ⟨hc0, _⟩ := domainVoronoiCell_real_Ioo_of_midpoint (a := 1 / 4) (b := 7 / 4) (m := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hν : (volume.withDensity fun _ : ℝ ↦ ENNReal.ofReal (1 : ℝ)) = volume := by simp
  have hvol_ne : volume (Set.Ioc (0 : ℝ) 1) ≠ 0 := by rw [Real.volume_Ioc]; norm_num
  have hvol_real : volume.real (Set.Ioc (0 : ℝ) 1) = 1 := by
    rw [Measure.real, Real.volume_Ioc]; norm_num
  have hint_id : ∫ q in Set.Ioc (0 : ℝ) 1, q ∂volume = 1 / 2 := by
    rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) x x :=
      fun x _ ↦ by simpa using ((hasDerivAt_id x).pow 2).div_const 2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (continuous_id.intervalIntegrable 0 1)]; norm_num
  have hcent : cellCentroid volume (Set.Ioc (0 : ℝ) 1) (1 / 4) = 1 / 2 := by
    rw [cellCentroid_of_measure_ne_zero hvol_ne, hvol_real, hint_id]; norm_num
  refine coverageCost_relaxedDomainLloydStep_lt measurableSet_Ioo (isBounded_Ioo 0 2)
    (fun _ _ ↦ by norm_num) (integrableOn_const_Ioo_zero_two 1) hα ⟨0, ?_, ?_⟩
  · rw [hc0, setIntegral_const, smul_eq_mul, mul_one, hvol_real]; norm_num
  · rw [hν, hc0]
    simpa only [Matrix.cons_val_zero, hcent] using (by norm_num : (1 / 4 : ℝ) ≠ 1 / 2)

/-- Sharpness counterexample showing that an undamped density jump (`ρ_next = 2` vs `ρ_curr = 1`)
reverses coverage descent even when `s_next` strictly decreases `coverageCost` under `ρ_curr`. -/
theorem exists_densityJump_descent_failure_real :
    coverageCost (Set.Ioo (0 : ℝ) 2) volume (fun _ ↦ (1 : ℝ)) ![(1 / 2 : ℝ), 3 / 2] <
      coverageCost (Set.Ioo (0 : ℝ) 2) volume (fun _ ↦ (1 : ℝ)) ![(1 / 4 : ℝ), 7 / 4] ∧
    coverageCost (Set.Ioo (0 : ℝ) 2) volume (fun _ ↦ (1 : ℝ)) ![(1 / 4 : ℝ), 7 / 4] <
      coverageCost (Set.Ioo (0 : ℝ) 2) volume (fun _ ↦ (2 : ℝ)) ![(1 / 2 : ℝ), 3 / 2] := by
  have h1 := coverageCost_real_Ioo_one_half_three_halves
  have h2 := coverageCost_real_Ioo_one_fourth_seven_fourths
  have h3 : coverageCost (Set.Ioo (0 : ℝ) 2) volume (fun _ ↦ (2 : ℝ)) ![(1 / 2 : ℝ), 3 / 2] =
      1 / 3 := by
    have hsmul := coverageCost_smul_density (Set.Ioo (0 : ℝ) 2) volume 2 (fun _ ↦ (1 : ℝ))
      ![(1 / 2 : ℝ), 3 / 2]
    have hmul_one : (fun _ : ℝ ↦ (2 : ℝ) * (1 : ℝ)) = fun _ ↦ (2 : ℝ) := by ext; ring
    rw [hmul_one, h1] at hsmul; linarith
  rw [h1, h2, h3]; norm_num

private lemma setIntegral_indicator_Iio_mul_sq {a b c : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) :
    ∫ q in Set.Ioo 0 b,
      Set.indicator (Set.Iio a) (fun _ : ℝ ↦ (19 : ℝ)) q * (q - c) ^ 2 ∂volume =
      19 * (((a - c) ^ 3 - (0 - c) ^ 3) / 3) := by
  have hinter : Set.Ioo (0 : ℝ) b ∩ Set.Iio a = Set.Ioo 0 a := by
    ext q; simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Iio]
    exact ⟨fun ⟨⟨h0, _⟩, ha⟩ ↦ ⟨h0, ha⟩, fun ⟨h0, ha⟩ ↦ ⟨⟨h0, ha.trans_le hab⟩, ha⟩⟩
  have hfun : (fun q : ℝ ↦ Set.indicator (Set.Iio a) (fun _ : ℝ ↦ (19 : ℝ)) q * (q - c) ^ 2) =
      Set.indicator (Set.Iio a) (fun q : ℝ ↦ (19 : ℝ) * (q - c) ^ 2) := by
    ext q; by_cases hq : q ∈ Set.Iio a <;> simp [Set.indicator, hq]
  rw [hfun, setIntegral_indicator measurableSet_Iio, hinter, integral_const_mul,
    setIntegral_Ioo_sub_sq ha0]

private lemma setIntegral_indicator_Iio_disjoint_sq {a b c : ℝ} (hba : a ≤ b) {d : ℝ} :
    ∫ q in Set.Ioo b d,
      Set.indicator (Set.Iio a) (fun _ : ℝ ↦ (19 : ℝ)) q * (q - c) ^ 2 ∂volume = 0 := by
  refine setIntegral_eq_zero_of_forall_eq_zero fun q hq ↦ ?_
  have hnot : q ∉ Set.Iio a := not_lt.mpr (hba.trans hq.1.le)
  simp [Set.indicator, hnot]

/-- Sharpness counterexample showing that when model mismatch `ρ_curr - ρ_true` exceeds the
threshold in `Metric.coverageCost_true_lt_of_model_error`, strict descent under `ρ_curr` can
strictly increase the true coverage cost under `ρ_true`. -/
theorem exists_modelError_descent_failure_real :
    ∃ (ρ_true : ℝ → ℝ),
      IntegrableOn ρ_true (Set.Ioo (0 : ℝ) 2) volume ∧
      coverageCost (Set.Ioo (0 : ℝ) 2) volume (fun _ ↦ (1 : ℝ)) ![(1 / 2 : ℝ), 3 / 2] <
        coverageCost (Set.Ioo (0 : ℝ) 2) volume (fun _ ↦ (1 : ℝ)) ![(1 / 4 : ℝ), 3 / 2] ∧
      coverageCost (Set.Ioo (0 : ℝ) 2) volume ρ_true ![(1 / 4 : ℝ), 3 / 2] <
        coverageCost (Set.Ioo (0 : ℝ) 2) volume ρ_true ![(1 / 2 : ℝ), 3 / 2] := by
  let Ω : Set ℝ := Set.Ioo (0 : ℝ) 2
  let ρ_curr : ℝ → ℝ := fun _ ↦ 1
  let δ : ℝ → ℝ := Set.indicator (Set.Iio (1 / 4 : ℝ)) (fun _ ↦ 19)
  let ρ_true : ℝ → ℝ := fun q ↦ ρ_curr q + δ q
  let s_curr : Fin 2 → ℝ := ![1 / 4, 3 / 2]
  let s_next : Fin 2 → ℝ := ![1 / 2, 3 / 2]
  have hδ_int : IntegrableOn δ Ω volume :=
    (integrableOn_const_Ioo_zero_two 19).indicator measurableSet_Iio
  obtain ⟨hc0_curr, hc1_curr⟩ :=
    domainVoronoiCell_real_Ioo_of_midpoint (a := 1 / 4) (b := 3 / 2) (m := 7 / 8)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨hc0_next, hc1_next⟩ := domainVoronoiCell_real_Ioo_zero_two
  have hcurr_1 : coverageCost Ω volume ρ_curr s_curr = 161 / 768 := by
    rw [coverageCost_def, Fin.sum_univ_two, hc0_curr, hc1_curr,
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
    simp only [ρ_curr, s_curr, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      one_mul, Real.dist_eq, sq_abs, setIntegral_Ioo_sub_sq (by norm_num : (0 : ℝ) ≤ 7 / 8),
      setIntegral_Ioo_sub_sq (by norm_num : (7 / 8 : ℝ) ≤ 2)]
    norm_num
  have hcurr_δ : coverageCost Ω volume δ s_curr = 19 / 192 := by
    rw [coverageCost_def, Fin.sum_univ_two, hc0_curr, hc1_curr,
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
    simp only [δ, s_curr, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Real.dist_eq, sq_abs,
      setIntegral_indicator_Iio_mul_sq (by norm_num : (0 : ℝ) ≤ 1 / 4)
        (by norm_num : (1 / 4 : ℝ) ≤ 7 / 8),
      setIntegral_indicator_Iio_disjoint_sq (by norm_num : (1 / 4 : ℝ) ≤ 7 / 8)]
    norm_num
  have hnext_δ : coverageCost Ω volume δ s_next = 133 / 192 := by
    rw [coverageCost_def, Fin.sum_univ_two, hc0_next, hc1_next,
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
    simp only [δ, s_next, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Real.dist_eq, sq_abs,
      setIntegral_indicator_Iio_mul_sq (by norm_num : (0 : ℝ) ≤ 1 / 4)
        (by norm_num : (1 / 4 : ℝ) ≤ 1),
      setIntegral_indicator_Iio_disjoint_sq (by norm_num : (1 / 4 : ℝ) ≤ 1)]
    norm_num
  refine ⟨ρ_true, (integrableOn_const_Ioo_zero_two 1).add hδ_int, ?_, ?_⟩
  · rw [coverageCost_real_Ioo_one_half_three_halves, hcurr_1]; norm_num
  · rw [coverageCost_add_density measurableSet_Ioo (isBounded_Ioo 0 2)
        (integrableOn_const_Ioo_zero_two 1) hδ_int s_curr,
      coverageCost_add_density measurableSet_Ioo (isBounded_Ioo 0 2)
        (integrableOn_const_Ioo_zero_two 1) hδ_int s_next,
      hcurr_1, hcurr_δ, coverageCost_real_Ioo_one_half_three_halves, hnext_δ]
    norm_num

end RealWitnesses

end Metric

end
