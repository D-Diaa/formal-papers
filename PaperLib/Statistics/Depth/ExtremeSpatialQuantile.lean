module

public import PaperLib.Statistics.Depth.SpatialQuantile
public import TauCeti.Probability.Moments.Covariance

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Extreme Asymptotic Expansions of Geometric Quantiles

This module establishes the moment-free and second-moment extreme asymptotic expansions of
Chaudhuri's multivariate geometric (spatial) quantiles `μ.geometricQuantile (α • u)` as the
quantile level `α → 1⁻` along a unit direction `u` (Girard and Stupfler, 2017, *REVSTAT* 15(1),
107–139, Theorem 2.2 and Lemmas 6.2–6.4):

1. **Moment-free radial divergence and directional convergence**: for every probability measure `μ`
   not supported on any affine line on a finite-dimensional nontrivial real inner-product space,
   both the spherical infimum `⨅ v : Metric.sphere 0 1, ‖μ.geometricQuantile (α • v)‖` and
   `‖μ.geometricQuantile (α • u)‖` diverge to `+∞` as `α → 1⁻`, while the normalized quantile
   direction `spatialSign (μ.geometricQuantile (α • u))` converges to `u`.
2. **Second-moment radial and directional asymptotic expansions**: on `EuclideanSpace ℝ ι` under
   singleton atomlessness, non-collinear support, and a finite second moment (`MemLp id 2 μ`),
   `‖q_α‖ ^ 2 * (1 - α) → (1 / 2) * (tr(Σ) - ⟪Σ u, u⟫)` (Girard and Stupfler, 2017, Theorem 2.2)
   and `‖q_α‖ • (q_α - ‖q_α‖ • u - P⊥ m) → -(1 / 2) * ‖P⊥ m‖ ^ 2 • u + P⊥ (Σ u)`, where
   `Σ = TauCeti.covMatrix μ`, `m = ∫ x, x ∂μ`, and `P⊥ z = z - ⟪z, u⟫ • u` (simplifying to
   `‖q_α‖ • (q_α - ‖q_α‖ • u) → P⊥ (Σ u)` when `m = 0`).

## Main declarations

* `MeasureTheory.Measure.tendsto_iInf_norm_geometricQuantile_nhdsLT_one`: uniform spherical radial
  divergence of geometric quantiles as `α → 1⁻` without moment assumptions.
* `MeasureTheory.Measure.tendsto_norm_geometricQuantile_nhdsLT_one`: radial divergence along a
  fixed unit direction `u` as `α → 1⁻`.
* `MeasureTheory.Measure.tendsto_spatialSign_geometricQuantile_nhdsLT_one`: directional
  convergence `spatialSign (μ.geometricQuantile (α • u)) → u` as `α → 1⁻`.
* `MeasureTheory.Measure.tendsto_norm_sq_mul_one_sub_geometricQuantile`: second-moment radial
  asymptotic rate `‖q_α‖ ^ 2 * (1 - α) → (1 / 2) * (tr(Σ) - ⟪Σ u, u⟫)`.
* `MeasureTheory.Measure.tendsto_norm_mul_geometricQuantile_sub_dir_and_mean`: second-order
  directional expansion `‖q_α‖ • (q_α - ‖q_α‖ • u - P⊥ m)`.
* `MeasureTheory.Measure.tendsto_norm_mul_geometricQuantile_sub_dir_of_integral_eq_zero`:
  centered specialization of the second-order directional expansion.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal InnerProductSpace Topology

namespace MeasureTheory.Measure

/-! ### 1. Moment-Free Radial Divergence and Directional Convergence -/

section MomentFree

private lemma joint_lipschitz_geometricQuantileObj {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E]
    (μ : Measure E) [IsProbabilityMeasure μ] (v₁ q₁ v₂ q₂ : E) :
    |μ.geometricQuantileObj v₁ q₁ - μ.geometricQuantileObj v₂ q₂| ≤
      (1 + ‖v₁‖) * ‖q₁ - q₂‖ + ‖v₁ - v₂‖ * ‖q₂‖ := by
  have h1 : |μ.geometricQuantileObj v₁ q₁ - μ.geometricQuantileObj v₁ q₂| ≤
      (1 + ‖v₁‖) * ‖q₁ - q₂‖ := by
    have hd := (μ.lipschitzWith_geometricQuantileObj v₁).dist_le_mul q₁ q₂
    rw [Real.dist_eq, dist_eq_norm] at hd
    exact hd
  have h2 : |μ.geometricQuantileObj v₁ q₂ - μ.geometricQuantileObj v₂ q₂| ≤
      ‖v₁ - v₂‖ * ‖q₂‖ := by
    rw [geometricQuantileObj_apply, geometricQuantileObj_apply,
      show (∫ x, (‖x - q₂‖ - ‖x‖) ∂μ - ⟪v₁, q₂⟫_ℝ) -
        (∫ x, (‖x - q₂‖ - ‖x‖) ∂μ - ⟪v₂, q₂⟫_ℝ) = -⟪v₁ - v₂, q₂⟫_ℝ by rw [inner_sub_left]; ring,
      abs_neg]
    exact abs_real_inner_le_norm (v₁ - v₂) q₂
  have htri := abs_add_le (μ.geometricQuantileObj v₁ q₁ - μ.geometricQuantileObj v₁ q₂)
    (μ.geometricQuantileObj v₁ q₂ - μ.geometricQuantileObj v₂ q₂)
  rw [sub_add_sub_cancel] at htri; linarith

private lemma tendsto_geometricQuantileObj_joint {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E]
    (μ : Measure E) [IsProbabilityMeasure μ] {v : ℕ → E} {q : ℕ → E} {v₀ q₀ : E}
    (hv : Tendsto v atTop (𝓝 v₀)) (hq : Tendsto q atTop (𝓝 q₀)) :
    Tendsto (fun n ↦ μ.geometricQuantileObj (v n) (q n)) atTop
      (𝓝 (μ.geometricQuantileObj v₀ q₀)) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  have hbound : Tendsto (fun n ↦ (1 + ‖v n‖) * ‖q n - q₀‖ + ‖v n - v₀‖ * ‖q₀‖) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds.add hv.norm).mul
      (tendsto_zero_iff_norm_tendsto_zero.mp (by simpa using hq.sub_const q₀))).add
      ((tendsto_zero_iff_norm_tendsto_zero.mp (by simpa using hv.sub_const v₀)).mul
        tendsto_const_nhds)
  filter_upwards [hbound.eventually (gt_mem_nhds hε)] with n hn
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (joint_lipschitz_geometricQuantileObj μ (v n) (q n) v₀ q₀) hn

private lemma not_isMinOn_sphere_of_notSupportedOnLine {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] (hμ : μ.NotSupportedOnLine)
    {v₀ q₀ : E} (hv₀ : ‖v₀‖ = 1) (hmin : IsMinOn (μ.geometricQuantileObj v₀) univ q₀) :
    False := by
  have hle : μ.geometricQuantileObj v₀ q₀ ≤ μ.geometricQuantileObj v₀ (q₀ + v₀) := hmin (mem_univ _)
  rw [geometricQuantileObj_apply, geometricQuantileObj_apply] at hle
  let g : E → ℝ := fun x ↦ 1 - (‖x - (q₀ + v₀)‖ - ‖x - q₀‖)
  have hg_nonneg : ∀ x : E, 0 ≤ g x := fun x ↦ by
    dsimp [g]
    have hsub : (x - (q₀ + v₀)) - (x - q₀) = -v₀ := by abel
    have htri : ‖x - (q₀ + v₀)‖ - ‖x - q₀‖ ≤ 1 := by
      simpa [hsub, hv₀] using (le_abs_self _).trans (abs_norm_sub_norm_le (x - (q₀ + v₀)) (x - q₀))
    linarith
  have hdiff_int : Integrable (fun x ↦ ‖x - (q₀ + v₀)‖ - ‖x - q₀‖) μ :=
    ((μ.integrable_norm_sub_sub_norm (q₀ + v₀)).sub (μ.integrable_norm_sub_sub_norm q₀)).congr
      (Filter.Eventually.of_forall fun _ ↦ by simp only [Pi.sub_apply]; ring)
  have hg_int_le : ∫ x, g x ∂μ ≤ 0 := by
    have hdiff_eq : ∫ x, (‖x - (q₀ + v₀)‖ - ‖x - q₀‖) ∂μ =
        ∫ x, (‖x - (q₀ + v₀)‖ - ‖x‖) ∂μ - ∫ x, (‖x - q₀‖ - ‖x‖) ∂μ := by
      rw [← integral_sub (μ.integrable_norm_sub_sub_norm (q₀ + v₀))
        (μ.integrable_norm_sub_sub_norm q₀)]
      exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)
    have hinner_v : ⟪v₀, q₀ + v₀⟫_ℝ - ⟪v₀, q₀⟫_ℝ = 1 := by
      rw [inner_add_right, real_inner_self_eq_norm_sq, hv₀]; ring
    rw [integral_sub (integrable_const (1 : ℝ)) hdiff_int, integral_const, probReal_univ,
      smul_eq_mul, one_mul, hdiff_eq]
    linarith
  have hae_zero : ∀ᵐ x ∂μ, g x = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall hg_nonneg)
      ((integrable_const (1 : ℝ)).sub hdiff_int)).mp
      (le_antisymm hg_int_le (integral_nonneg hg_nonneg))
  let L : Set E := {x | ∃ t : ℝ, x = q₀ + t • v₀}
  have hae_line : ∀ᵐ x ∂μ, x ∈ L := by
    filter_upwards [hae_zero] with x hx
    dsimp [g] at hx
    have hsq : ‖(x - q₀) - v₀‖ ^ 2 = (‖x - q₀‖ + 1) ^ 2 := by
      rw [show (x - q₀) - v₀ = x - (q₀ + v₀) by abel,
        show ‖x - (q₀ + v₀)‖ = ‖x - q₀‖ + 1 by linarith]
    rw [norm_sub_sq_real, hv₀] at hsq
    have hinner : ⟪x - q₀, v₀⟫_ℝ = -‖x - q₀‖ := by linarith
    have hcol : (x - q₀) + ‖x - q₀‖ • v₀ = 0 := by
      rw [← norm_eq_zero, ← sq_eq_zero_iff, norm_add_sq_real, norm_smul,
        Real.norm_of_nonneg (norm_nonneg _), hv₀, inner_smul_right, hinner]; ring
    have hsub_eq : x - q₀ = (-‖x - q₀‖) • v₀ := by
      rw [neg_smul]
      exact eq_neg_of_add_eq_zero_left hcol
    exact ⟨-‖x - q₀‖, by rw [← hsub_eq, add_sub_cancel]⟩
  have hL_closed : IsClosed L := by
    have heq : L = (fun x : E ↦ x - q₀) ⁻¹' (Submodule.span ℝ ({v₀} : Set E) : Set E) := by
      ext x
      simp only [L, mem_ofPred_eq, mem_preimage, SetLike.mem_coe, Submodule.mem_span_singleton]
      exact ⟨fun ⟨t, ht⟩ ↦ ⟨t, by simp [ht]⟩, fun ⟨t, ht⟩ ↦ ⟨t, eq_add_of_sub_eq' ht.symm⟩⟩
    have : FiniteDimensional ℝ (Submodule.span ℝ ({v₀} : Set E)) :=
      FiniteDimensional.span_of_finite ℝ (finite_singleton v₀)
    rw [heq]
    exact (Submodule.isClosed_of_finiteDimensional _).preimage (continuous_id.sub continuous_const)
  have huniv : μ L + μ Lᶜ = 1 := by
    rw [measure_add_measure_compl hL_closed.measurableSet, measure_univ]
  rw [compl_def, ae_iff.mp hae_line, add_zero] at huniv
  have hμ_lt := hμ q₀ v₀; rw [huniv] at hμ_lt; exact lt_irrefl 1 hμ_lt

private lemma tendsto_norm_geometricQuantile_seq_of_tendsto_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] (hμ : μ.NotSupportedOnLine)
    {v : ℕ → E} (hv_lt : ∀ n, ‖v n‖ < 1) (hv_norm : Tendsto (fun n ↦ ‖v n‖) atTop (𝓝 1)) :
    Tendsto (fun n ↦ ‖μ.geometricQuantile (v n)‖) atTop atTop := by
  rw [tendsto_atTop]; intro B; by_contra hnot; rw [Filter.not_eventually] at hnot
  obtain ⟨φ, hφ_mono, hφ_le⟩ := Filter.extraction_of_frequently_atTop hnot
  obtain ⟨q₀, _, ψ₁, hψ₁_mono, hq_conv⟩ :=
    (isCompact_closedBall (0 : E) (max B 0)).tendsto_subseq fun k ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact le_max_of_le_left (not_le.mp (hφ_le k)).le
  have hv_unit : ∀ k : ℕ, ∃ u : Metric.sphere (0 : E) 1,
      v (φ (ψ₁ k)) = ‖v (φ (ψ₁ k))‖ • (u : E) := fun k ↦ by
    let x := v (φ (ψ₁ k))
    by_cases hx : x = 0
    · have : Nontrivial E := hμ.nontrivial; obtain ⟨w, hw⟩ := exists_ne (0 : E)
      exact ⟨⟨‖w‖⁻¹ • w, by simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]⟩,
        by simp [x, hx]⟩
    · exact ⟨⟨‖x‖⁻¹ • x, by simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]⟩,
        by simp [x, smul_inv_smul₀ (norm_ne_zero_iff.mpr hx)]⟩
  choose u hu_eq using hv_unit
  obtain ⟨u₀, hu₀_mem, ψ₂, hψ₂_mono, hu_conv⟩ :=
    (isCompact_sphere (0 : E) 1).tendsto_subseq fun k ↦ (u k).2
  let idx : ℕ → ℕ := fun m ↦ φ (ψ₁ (ψ₂ m))
  have hidx_tendsto : Tendsto idx atTop atTop :=
    hφ_mono.tendsto_atTop.comp (hψ₁_mono.tendsto_atTop.comp hψ₂_mono.tendsto_atTop)
  have hv_sub_conv : Tendsto (fun m ↦ v (idx m)) atTop (𝓝 u₀) := by
    have h1 := (hv_norm.comp hidx_tendsto).smul hu_conv
    rw [one_smul] at h1; exact h1.congr fun m ↦ (hu_eq (ψ₂ m)).symm
  exact not_isMinOn_sphere_of_notSupportedOnLine hμ (mem_sphere_zero_iff_norm.mp hu₀_mem)
    fun w _ ↦ le_of_tendsto_of_tendsto
      (tendsto_geometricQuantileObj_joint μ hv_sub_conv (hq_conv.comp hψ₂_mono.tendsto_atTop))
      (tendsto_geometricQuantileObj_joint μ hv_sub_conv tendsto_const_nhds)
      (Filter.Eventually.of_forall fun m ↦
        μ.geometricQuantileObj_geometricQuantile_le (hv_lt (idx m)) w)

/-- **Uniform spherical radial divergence of geometric quantiles** (Girard and Stupfler, 2017):
for any probability measure `μ` not supported on any affine line on a finite-dimensional nontrivial
real inner-product space, `⨅ v : Metric.sphere 0 1, ‖μ.geometricQuantile (α • v)‖ → +∞` as
`α → 1⁻` without moment or atomlessness assumptions. -/
theorem tendsto_iInf_norm_geometricQuantile_nhdsLT_one
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Nontrivial E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] (hμ : μ.NotSupportedOnLine) :
    Tendsto (fun α : ℝ ↦ ⨅ v : Metric.sphere (0 : E) 1, ‖μ.geometricQuantile (α • (v : E))‖)
      (𝓝[<] 1) atTop := by
  rw [Filter.tendsto_iff_seq_tendsto]; intro α hα
  rw [tendsto_atTop]; intro B; by_contra hnot; rw [Filter.not_eventually] at hnot
  obtain ⟨φ, hφ_mono, hφ_le⟩ := Filter.extraction_of_frequently_atTop hnot
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hα (Ioo_mem_nhdsLT zero_lt_one))
  have hex_u : ∀ k : ℕ, ∃ u : Metric.sphere (0 : E) 1,
      ‖μ.geometricQuantile (α (φ (k + N)) • (u : E))‖ < B + 1 := fun k ↦ by
    have : Nonempty (Metric.sphere (0 : E) 1) :=
      (NormedSpace.sphere_nonempty.mpr zero_le_one).to_subtype
    have : BddBelow (range fun v : Metric.sphere (0 : E) 1 ↦
        ‖μ.geometricQuantile (α (φ (k + N)) • (v : E))‖) :=
      ⟨0, by rintro _ ⟨v, rfl⟩; exact norm_nonneg _⟩
    exact exists_lt_of_ciInf_lt (lt_of_lt_of_le (not_le.mp (hφ_le (k + N))) (by linarith))
  choose u hu using hex_u
  let idx : ℕ → ℕ := fun k ↦ φ (k + N)
  have hidx_ge : ∀ k, N ≤ idx k := fun k ↦ le_trans (Nat.le_add_left N k) (hφ_mono.id_le (k + N))
  have hidx_tendsto : Tendsto idx atTop atTop :=
    hφ_mono.tendsto_atTop.comp (tendsto_add_atTop_nat N)
  let v : ℕ → E := fun k ↦ α (idx k) • (u k : E)
  have hv_lt : ∀ k, ‖v k‖ < 1 := fun k ↦ by
    have h01 := hN (idx k) (hidx_ge k)
    rw [norm_smul, Real.norm_of_nonneg h01.1.le, mem_sphere_zero_iff_norm.mp (u k).2, mul_one]
    exact h01.2
  have hv_norm : Tendsto (fun k ↦ ‖v k‖) atTop (𝓝 1) := by
    refine ((tendsto_nhdsWithin_iff.mp hα).1.comp hidx_tendsto).congr fun k ↦ ?_
    dsimp only [Function.comp_def]; have h01 := hN (idx k) (hidx_ge k)
    rw [norm_smul, Real.norm_of_nonneg h01.1.le, mem_sphere_zero_iff_norm.mp (u k).2, mul_one]
  obtain ⟨K, hK⟩ := eventually_atTop.mp
    (tendsto_atTop.mp (tendsto_norm_geometricQuantile_seq_of_tendsto_one hμ hv_lt hv_norm) (B + 1))
  linarith [hK K le_rfl, hu K]

/-- **Directional radial divergence of geometric quantiles**: for any unit vector `u` and any
probability measure `μ` not supported on a line, `‖μ.geometricQuantile (α • u)‖ → +∞` as
`α → 1⁻`. -/
theorem tendsto_norm_geometricQuantile_nhdsLT_one
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Nontrivial E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] (hμ : μ.NotSupportedOnLine)
    (u : Metric.sphere (0 : E) 1) :
    Tendsto (fun α : ℝ ↦ ‖μ.geometricQuantile (α • (u : E))‖) (𝓝[<] 1) atTop :=
  tendsto_atTop_mono
    (fun _ ↦ ciInf_le ⟨0, by rintro _ ⟨v, rfl⟩; exact norm_nonneg _⟩ u)
    (μ.tendsto_iInf_norm_geometricQuantile_nhdsLT_one hμ)

/-- **Directional convergence of extreme geometric quantiles** (Girard and Stupfler, 2017):
for any probability measure `μ` not supported on any affine line on a finite-dimensional
nontrivial real inner-product space and any unit direction `u`,
`spatialSign (μ.geometricQuantile (α • u)) → u` as `α → 1⁻`. -/
theorem tendsto_spatialSign_geometricQuantile_nhdsLT_one
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Nontrivial E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] (hμ : μ.NotSupportedOnLine)
    (u : Metric.sphere (0 : E) 1) :
    Tendsto (fun α : ℝ ↦ spatialSign (μ.geometricQuantile (α • (u : E))))
      (𝓝[<] 1) (𝓝 (u : E)) := by
  rw [Filter.tendsto_iff_seq_tendsto]; intro α hα
  rw [Metric.tendsto_nhds]; intro ε hε; by_contra hnot; rw [Filter.not_eventually] at hnot
  obtain ⟨φ, hφ_mono, hφ_ge⟩ := Filter.extraction_of_frequently_atTop hnot
  have hα_sub : Tendsto (fun k ↦ α (φ k)) atTop (𝓝[<] 1) := hα.comp hφ_mono.tendsto_atTop
  have hnorm_sub := (μ.tendsto_norm_geometricQuantile_nhdsLT_one hμ u).comp hα_sub
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((tendsto_atTop.mp hnorm_sub 1).and (hα_sub (Ioo_mem_nhdsLT zero_lt_one)))
  let idx : ℕ → ℕ := fun k ↦ φ (k + N)
  let q : ℕ → E := fun k ↦ μ.geometricQuantile (α (idx k) • (u : E))
  let r : ℕ → ℝ := fun k ↦ ‖q k‖; let w : ℕ → E := fun k ↦ spatialSign (q k)
  have hr_ge : ∀ k, 1 ≤ r k := fun k ↦ (hN (k + N) (Nat.le_add_left N k)).1
  have hα_01 : ∀ k, 0 < α (idx k) ∧ α (idx k) < 1 := fun k ↦ (hN (k + N) (Nat.le_add_left N k)).2
  have hq_ne : ∀ k, q k ≠ 0 := fun k ↦ norm_ne_zero_iff.mp (by linarith [hr_ge k])
  obtain ⟨w₀, hw₀_mem, ψ, hψ_mono, hw_conv⟩ := (isCompact_sphere (0 : E) 1).tendsto_subseq
    fun k ↦ mem_sphere_zero_iff_norm.mpr (norm_spatialSign_of_ne_zero (hq_ne k))
  have hw₀_ne_u : w₀ ≠ (u : E) := fun heq ↦ by
    obtain ⟨m, hm⟩ := (Metric.tendsto_nhds.mp hw_conv ε hε).exists
    rw [heq] at hm; exact hφ_ge (ψ m + N) hm
  have hinner_lt : ⟪(u : E), w₀⟫_ℝ < 1 := by
    have hu_norm : ‖(u : E)‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
    have hw₀_norm : ‖w₀‖ = 1 := mem_sphere_zero_iff_norm.mp hw₀_mem
    refine lt_of_le_of_ne (by simpa [hu_norm, hw₀_norm] using real_inner_le_norm (u : E) w₀)
      fun heq ↦ hw₀_ne_u ?_
    rw [← sub_eq_zero, ← norm_eq_zero, ← sq_eq_zero_iff, norm_sub_sq_real, hu_norm, hw₀_norm,
      real_inner_comm]; linarith
  have hr_sub : Tendsto (fun m ↦ r (ψ m)) atTop atTop :=
    (hnorm_sub.comp (tendsto_add_atTop_nat N)).comp hψ_mono.tendsto_atTop
  have hα_sub2 : Tendsto (fun m ↦ α (idx (ψ m))) atTop (𝓝 1) :=
    ((tendsto_nhdsWithin_iff.mp hα_sub).1.comp (tendsto_add_atTop_nat N)).comp
      hψ_mono.tendsto_atTop
  have hq_eq : ∀ m, q (ψ m) = r (ψ m) • w (ψ m) := fun m ↦ by
    dsimp [w, r]; rw [spatialSign_apply_of_ne_zero (hq_ne (ψ m)),
      smul_inv_smul₀ (norm_ne_zero_iff.mpr (hq_ne (ψ m)))]
  let f : ℕ → E → ℝ := fun m x ↦ (‖x - q (ψ m)‖ - ‖x‖) / r (ψ m)
  have hf_int : Tendsto (fun m ↦ ∫ x, f m x ∂μ) atTop (𝓝 1) := by
    rw [← show ∫ _x : E, (1 : ℝ) ∂μ = 1 by simp]
    refine tendsto_integral_of_dominated_convergence (fun _ : E ↦ (1 : ℝ))
      (fun m ↦ ((μ.integrable_norm_sub_sub_norm (q (ψ m))).div_const
        (r (ψ m))).aestronglyMeasurable)
      (integrable_const (1 : ℝ))
      (fun m ↦ Filter.Eventually.of_forall fun x ↦ ?_)
      (Filter.Eventually.of_forall fun x ↦ ?_)
    · dsimp [f]; have hr_pos : 0 < r (ψ m) := by linarith [hr_ge (ψ m)]
      rw [abs_div, abs_of_pos hr_pos, div_le_one hr_pos]
      simpa [norm_neg] using abs_norm_sub_norm_le (x - q (ψ m)) x
    · have hinv : Tendsto (fun m ↦ (r (ψ m))⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp hr_sub
      have h1 : Tendsto (fun m ↦ ‖(r (ψ m))⁻¹ • x - w (ψ m)‖) atTop (𝓝 ‖(0 : ℝ) • x - w₀‖) :=
        ((hinv.smul tendsto_const_nhds).sub hw_conv).norm
      rw [zero_smul, zero_sub, norm_neg, mem_sphere_zero_iff_norm.mp hw₀_mem] at h1
      have heq : (fun m ↦ ‖(r (ψ m))⁻¹ • x - w (ψ m)‖ - (r (ψ m))⁻¹ * ‖x‖) = fun m ↦ f m x := by
        ext m
        have hr_pos : 0 < r (ψ m) := by linarith [hr_ge (ψ m)]
        have hw_eq : w (ψ m) = (r (ψ m))⁻¹ • q (ψ m) := by
          dsimp [w, r]; rw [spatialSign_apply_of_ne_zero (hq_ne (ψ m))]
        dsimp [f]
        rw [hw_eq, ← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le),
          div_eq_inv_mul, mul_sub]
      simpa [heq] using
        h1.sub (hinv.mul (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ ‖x‖) atTop (𝓝 ‖x‖)))
  have hle_m : ∀ m, ∫ x, f m x ∂μ ≤ α (idx (ψ m)) * ⟪(u : E), w (ψ m)⟫_ℝ := fun m ↦ by
    have hr_pos : 0 < r (ψ m) := by linarith [hr_ge (ψ m)]
    have hv_lt : ‖α (idx (ψ m)) • (u : E)‖ < 1 := by
      have h01 := hα_01 (ψ m)
      rw [norm_smul, Real.norm_of_nonneg h01.1.le, mem_sphere_zero_iff_norm.mp u.2, mul_one]
      exact h01.2
    have hmin := μ.geometricQuantileObj_geometricQuantile_le hv_lt 0
    rw [geometricQuantileObj_zero, geometricQuantileObj_apply] at hmin
    change ∫ x, (‖x - q (ψ m)‖ - ‖x‖) ∂μ - ⟪α (idx (ψ m)) • (u : E), q (ψ m)⟫_ℝ ≤ 0 at hmin
    rw [hq_eq, inner_smul_left, inner_smul_right, RCLike.conj_to_real] at hmin
    simpa [f, integral_div] using
      (div_le_iff₀ hr_pos).mpr (by rw [hq_eq]; linarith : ∫ x, (‖x - q (ψ m)‖ - ‖x‖) ∂μ ≤
        α (idx (ψ m)) * ⟪(u : E), w (ψ m)⟫_ℝ * r (ψ m))
  have hlim_le := le_of_tendsto_of_tendsto hf_int
    (by simpa using hα_sub2.mul (tendsto_const_nhds.inner hw_conv))
    (Filter.Eventually.of_forall hle_m)
  linarith

end MomentFree

/-! ### 2. Algebraic Taylor Bounds, Orthogonal Projection, and Centering API -/

section TaylorAndProjection

private lemma sqrt_one_add_ge_half {s : ℝ} (hs : -(3 / 4 : ℝ) ≤ s) :
    (1 / 2 : ℝ) ≤ Real.sqrt (1 + s) := by
  have h1 : Real.sqrt (1 / 4 : ℝ) ≤ Real.sqrt (1 + s) := Real.sqrt_le_sqrt (by linarith)
  rwa [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at h1

private lemma inv_sqrt_one_add_sub_one_sub_half_bound {s : ℝ} (hs : -(3 / 4 : ℝ) ≤ s) :
    |(Real.sqrt (1 + s))⁻¹ - (1 - s / 2)| ≤ 2 * s ^ 2 := by
  set t := Real.sqrt (1 + s); have ht_ge := sqrt_one_add_ge_half hs
  have ht_pos : 0 < t := by linarith
  have hs_eq : s = t ^ 2 - 1 := by linarith [Real.sq_sqrt (show 0 ≤ 1 + s by linarith)]
  rw [show t⁻¹ - (1 - s / 2) = s ^ 2 * ((t + 2) / (2 * t * (t + 1) ^ 2)) by
      rw [hs_eq]; field_simp [ht_pos.ne', (show t + 1 ≠ 0 by linarith)]; ring,
    abs_mul, abs_of_nonneg (sq_nonneg s),
    abs_of_nonneg (by positivity : 0 ≤ (t + 2) / (2 * t * (t + 1) ^ 2))]
  have hfac : (t + 2) / (2 * t * (t + 1) ^ 2) ≤ 2 := by rw [div_le_iff₀ (by positivity)]; nlinarith
  nlinarith [sq_nonneg s]

private lemma inv_sqrt_one_add_sub_second_order_bound {s : ℝ} (hs : -(3 / 4 : ℝ) ≤ s) :
    |(Real.sqrt (1 + s))⁻¹ - (1 - s / 2 + 3 * s ^ 2 / 8)| ≤ 2 * |s| ^ 3 := by
  set t := Real.sqrt (1 + s); have ht_ge := sqrt_one_add_ge_half hs
  have ht_pos : 0 < t := by linarith
  have hs_eq : s = t ^ 2 - 1 := by linarith [Real.sq_sqrt (show 0 ≤ 1 + s by linarith)]
  rw [show t⁻¹ - (1 - s / 2 + 3 * s ^ 2 / 8) =
      -(s ^ 3 * ((3 * t ^ 2 + 9 * t + 8) / (8 * t * (t + 1) ^ 3))) by
      rw [hs_eq]; field_simp [ht_pos.ne', (show t + 1 ≠ 0 by linarith)]; ring,
    abs_neg, abs_mul, abs_pow,
    abs_of_nonneg (by positivity : 0 ≤ (3 * t ^ 2 + 9 * t + 8) / (8 * t * (t + 1) ^ 3))]
  have hfac : (3 * t ^ 2 + 9 * t + 8) / (8 * t * (t + 1) ^ 3) ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg (t - 1 / 2)]
  nlinarith [pow_nonneg (abs_nonneg s) 3]

private lemma radial_shift_expansion {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {q x : E} (hq : q ≠ 0) (hx : ‖x‖ ≤ ‖q‖ / 2) :
    -(3 / 4 : ℝ) ≤ -2 * ⟪spatialSign q, x⟫_ℝ / ‖q‖ + ‖x‖ ^ 2 / ‖q‖ ^ 2 ∧
      |-2 * ⟪spatialSign q, x⟫_ℝ / ‖q‖ + ‖x‖ ^ 2 / ‖q‖ ^ 2| ≤ 3 * (‖x‖ / ‖q‖) ∧
      spatialSign (q - x) =
        (Real.sqrt (1 + (-2 * ⟪spatialSign q, x⟫_ℝ / ‖q‖ + ‖x‖ ^ 2 / ‖q‖ ^ 2)))⁻¹ •
          (spatialSign q - ‖q‖⁻¹ • x) := by
  set r := ‖q‖; set w := spatialSign q; set s := -2 * ⟪w, x⟫_ℝ / r + ‖x‖ ^ 2 / r ^ 2
  have hr : 0 < r := norm_pos_iff.mpr hq; have hw_norm : ‖w‖ = 1 := norm_spatialSign_of_ne_zero hq
  have hq_eq : q = r • w := by
    dsimp [w, r]; rw [spatialSign_apply_of_ne_zero hq, smul_inv_smul₀ hr.ne']
  have h1s : 1 + s = ‖q - x‖ ^ 2 / r ^ 2 := by
    have hnorm_sq : ‖q - x‖ ^ 2 = r ^ 2 - 2 * r * ⟪w, x⟫_ℝ + ‖x‖ ^ 2 := by
      rw [norm_sub_sq_real, hq_eq, norm_smul, Real.norm_of_nonneg hr.le, hw_norm,
        inner_smul_left, RCLike.conj_to_real]; dsimp [r]; ring
    dsimp [s]; rw [hnorm_sq]; field_simp [hr.ne']; ring
  have hqx_ge : r / 2 ≤ ‖q - x‖ := by
    have htri := norm_sub_le x (x - q)
    rw [sub_sub_cancel, norm_sub_rev x q, add_comm] at htri; dsimp [r]; linarith
  refine ⟨?_, ?_, ?_⟩
  · have hsq_ge : (1 / 4 : ℝ) ≤ 1 + s := by
      rw [h1s, le_div_iff₀ (sq_pos_of_pos hr)]; nlinarith [norm_nonneg (q - x)]
    linarith
  · have hinner_abs : |⟪w, x⟫_ℝ| ≤ ‖x‖ := by simpa [hw_norm] using abs_real_inner_le_norm w x
    have hdiv_le : ‖x‖ / r ≤ 1 / 2 :=
      (div_le_iff₀ hr).mpr (by simpa [r, div_eq_mul_inv, mul_comm] using hx)
    dsimp [s]
    calc |-2 * ⟪w, x⟫_ℝ / r + ‖x‖ ^ 2 / r ^ 2| ≤
        |-2 * ⟪w, x⟫_ℝ / r| + |‖x‖ ^ 2 / r ^ 2| := abs_add_le _ _
      _ = 2 * |⟪w, x⟫_ℝ| / r + (‖x‖ / r) ^ 2 := by
          rw [abs_div, abs_mul, abs_neg, abs_two, abs_of_pos hr,
            abs_of_nonneg (by positivity : 0 ≤ ‖x‖ ^ 2 / r ^ 2), div_pow]
      _ ≤ 2 * (‖x‖ / r) + (‖x‖ / r) * (‖x‖ / r) := by
          rw [sq, mul_div_assoc]; gcongr
      _ ≤ 2 * (‖x‖ / r) + (1 / 2) * (‖x‖ / r) := by gcongr
      _ ≤ 3 * (‖x‖ / r) := by linarith [show 0 ≤ ‖x‖ / r by positivity]
  · rw [spatialSign_apply_of_ne_zero (norm_ne_zero_iff.mp (by linarith)), h1s,
      Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hr.le, inv_div,
      div_eq_mul_inv]
    change ‖q - x‖⁻¹ • (q - x) = (r * ‖q - x‖⁻¹) • (w - r⁻¹ • x)
    rw [mul_comm r ‖q - x‖⁻¹, smul_sub, smul_sub, smul_smul, mul_assoc, mul_inv_cancel₀ hr.ne',
      mul_one, ← smul_smul, ← hq_eq]

private noncomputable def orthProj {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u : E) : E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E - (innerSL ℝ u).smulRight u

private lemma orthProj_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u z : E) : orthProj u z = z - ⟪z, u⟫_ℝ • u := by simp [orthProj, real_inner_comm]

private lemma orthProj_self_of_norm_one {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u : E} (hu : ‖u‖ = 1) : orthProj u u = 0 := by
  rw [orthProj_apply, real_inner_self_eq_norm_sq, hu]; simp

private lemma inner_orthProj_self {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u : E} (hu : ‖u‖ = 1) (z : E) : ⟪orthProj u z, u⟫_ℝ = 0 := by
  rw [orthProj_apply, inner_sub_left, inner_smul_left, RCLike.conj_to_real,
    real_inner_self_eq_norm_sq, hu]; ring

private lemma norm_orthProj_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u : E} (hu : ‖u‖ = 1) (z : E) : ‖orthProj u z‖ ^ 2 = ‖z‖ ^ 2 - ⟪z, u⟫_ℝ ^ 2 := by
  rw [orthProj_apply, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, hu, mul_one, sq_abs,
    inner_smul_right]; ring

private lemma norm_orthProj_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u : E} (hu : ‖u‖ = 1) (z : E) : ‖orthProj u z‖ ≤ ‖z‖ := by
  have hsq : ‖orthProj u z‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [norm_orthProj_sq hu]; linarith [sq_nonneg ⟪z, u⟫_ℝ]
  nlinarith [norm_nonneg (orthProj u z), norm_nonneg z]

private lemma inner_orthProj_left {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u : E} (hu : ‖u‖ = 1) (x y : E) : ⟪orthProj u x, y⟫_ℝ = ⟪orthProj u x, orthProj u y⟫_ℝ := by
  conv_rhs => rw [orthProj_apply u y]
  rw [inner_sub_right, inner_smul_right, inner_orthProj_self hu, mul_zero, sub_zero]

private lemma covMatrix_map_sub_const {ι : Type*} [Fintype ι]
    (μ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure μ]
    (h2 : MemLp id 2 μ) (m : EuclideanSpace ℝ ι) :
    TauCeti.covMatrix (μ.map (fun x ↦ x - m)) = TauCeti.covMatrix μ := by
  ext i j
  have hi : MemLp (EuclideanSpace.proj i) 2 μ :=
    h2.continuousLinearMap_comp (𝕜 := ℝ) (EuclideanSpace.proj i)
  have hj : MemLp (EuclideanSpace.proj j) 2 μ :=
    h2.continuousLinearMap_comp (𝕜 := ℝ) (EuclideanSpace.proj j)
  rw [TauCeti.covMatrix_apply, TauCeti.covMatrix_apply]
  refine (ProbabilityTheory.covariance_map
      (EuclideanSpace.proj i).continuous.aestronglyMeasurable
      (EuclideanSpace.proj j).continuous.aestronglyMeasurable
      (continuous_id.sub continuous_const).measurable.aemeasurable).trans ?_
  exact (covariance_sub_const_left (hi.integrable one_le_two) (m i)).trans
    (covariance_sub_const_right (hj.integrable one_le_two) (m j))

private lemma integral_norm_orthProj_sq_of_integral_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure μ]
    (h2 : MemLp id 2 μ) (hm0 : ∫ x, x ∂μ = 0) {u : EuclideanSpace ℝ ι} (hu : ‖u‖ = 1) :
    ∫ x, ‖orthProj u x‖ ^ 2 ∂μ =
      Matrix.trace (TauCeti.covMatrix μ) - ⟪(TauCeti.covMatrix μ).toEuclideanLin u, u⟫_ℝ := by
  have hinner_lp := h2.continuousLinearMap_comp (𝕜 := ℝ) (innerSLFlip ℝ u)
  have hinner_sq : Integrable (fun x : EuclideanSpace ℝ ι ↦ ⟪x, u⟫_ℝ ^ 2) μ := by
    have h := (memLp_two_iff_integrable_sq_norm hinner_lp.aestronglyMeasurable).mp hinner_lp
    simp only [Real.norm_eq_abs, sq_abs, id_eq] at h
    exact h
  have hcov : ∫ x, ⟪x, u⟫_ℝ ^ 2 ∂μ = ⟪(TauCeti.covMatrix μ).toEuclideanLin u, u⟫_ℝ := by
    have hbilin := TauCeti.covarianceBilin_eq_covMatrix μ h2 u u
    rw [covarianceBilin_apply h2, real_inner_comm] at hbilin
    simpa only [id_eq, hm0, sub_zero, real_inner_comm u _, ← sq] using hbilin
  have hnorm_sq : ∫ x : EuclideanSpace ℝ ι, ‖x‖ ^ 2 ∂μ = Matrix.trace (TauCeti.covMatrix μ) := by
    have h2' := TauCeti.integral_norm_sub_sq_eq_norm_integral_sub_sq_add_trace_covMatrix μ h2 0
    simpa [hm0] using h2'
  have hnorm_int : Integrable (fun x : EuclideanSpace ℝ ι ↦ ‖x‖ ^ 2) μ := by
    simpa only [id_eq] using (memLp_two_iff_integrable_sq_norm
      (aestronglyMeasurable_id : AEStronglyMeasurable id μ)).mp h2
  simp_rw [norm_orthProj_sq hu]
  rw [integral_sub hnorm_int hinner_sq, hnorm_sq, hcov]

private lemma integral_inner_smul_orthProj_of_integral_eq_zero {ι : Type*} [Fintype ι]
    [DecidableEq ι] {μ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure μ]
    (h2 : MemLp id 2 μ) (hm0 : ∫ x, x ∂μ = 0) (u : EuclideanSpace ℝ ι) :
    ∫ x, ⟪u, x⟫_ℝ • orthProj u x ∂μ = orthProj u ((TauCeti.covMatrix μ).toEuclideanLin u) := by
  have hvec_int : Integrable (fun x : EuclideanSpace ℝ ι ↦ ⟪u, x⟫_ℝ • x) μ :=
    ((h2.continuousLinearMap_comp (𝕜 := ℝ) (innerSL ℝ u)).smul h2).integrable le_rfl
  have hvec_eq : ∫ x, ⟪u, x⟫_ℝ • x ∂μ = (TauCeti.covMatrix μ).toEuclideanLin u := by
    refine ext_inner_right ℝ fun y ↦ ?_
    have hcomm := (innerSLFlip ℝ y).integral_comp_comm hvec_int
    change ∫ x, ⟪⟪u, x⟫_ℝ • x, y⟫_ℝ ∂μ = ⟪∫ x, ⟪u, x⟫_ℝ • x ∂μ, y⟫_ℝ at hcomm
    simp_rw [inner_smul_left, RCLike.conj_to_real] at hcomm
    have hbilin : ∫ x, ⟪u, x⟫_ℝ * ⟪x, y⟫_ℝ ∂μ =
        ⟪u, (TauCeti.covMatrix μ).toEuclideanLin y⟫_ℝ := by
      have h0 := TauCeti.covarianceBilin_eq_covMatrix μ h2 u y
      rw [covarianceBilin_apply h2] at h0
      simp only [id_eq, hm0, sub_zero] at h0
      refine Eq.trans ?_ h0
      congr 1 with x
      rw [real_inner_comm x y]
    rw [← hcomm, hbilin]
    exact (Matrix.isSymmetric_toEuclideanLin_iff.mpr (TauCeti.isHermitian_covMatrix μ) u y).symm
  rw [← show (fun x : EuclideanSpace ℝ ι ↦ orthProj u (⟪u, x⟫_ℝ • x)) =
      fun x ↦ ⟪u, x⟫_ℝ • orthProj u x from funext fun x ↦ (orthProj u).map_smul _ x,
    (orthProj u).integral_comp_comm hvec_int, hvec_eq]

private lemma integrable_spatialSign_sub_left {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (μ : Measure E) [IsFiniteMeasure μ] (q : E) :
    Integrable (fun y : E ↦ spatialSign (q - y)) μ := by
  rw [show (fun y : E ↦ spatialSign (q - y)) = fun y ↦ -spatialSign (y - q) from
    funext fun y ↦ by rw [← neg_sub y, spatialSign_neg]]
  exact (μ.integrable_spatialSign_sub q).neg

private lemma integrable_inner_sq_of_memLp_two {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E]
    {μ : Measure E} (h2 : MemLp id 2 μ) (w : E) :
    Integrable (fun y : E ↦ ⟪w, y⟫_ℝ ^ 2) μ := by
  have hlp := h2.continuousLinearMap_comp (𝕜 := ℝ) (innerSL ℝ w)
  have h := (memLp_two_iff_integrable_sq_norm hlp.aestronglyMeasurable).mp hlp
  simp only [Real.norm_eq_abs, sq_abs] at h
  simpa only [innerSL_apply_apply, id_eq] using h

private lemma integrable_norm_sq_of_memLp {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [SecondCountableTopology E]
    {μ : Measure E} (h2 : MemLp id 2 μ) :
    Integrable (fun x : E ↦ ‖x‖ ^ 2) μ := by
  simpa only [id_eq] using
    (memLp_two_iff_integrable_sq_norm (aestronglyMeasurable_id : AEStronglyMeasurable id μ)).mp h2

private lemma isProbabilityMeasure_map_sub {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] (μ : Measure E) [IsProbabilityMeasure μ] (m : E) :
    IsProbabilityMeasure (μ.map (fun x ↦ x - m)) :=
  ⟨by
    have hm : Measurable (fun x : E ↦ x - m) :=
      continuous_id.sub (continuous_const : Continuous fun _ : E ↦ m) |>.measurable
    rw [Measure.map_apply hm MeasurableSet.univ, preimage_univ, measure_univ]⟩

private lemma nullSingletonClass_map_sub {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] (μ : Measure E) [NullSingletonClass μ] (m : E) :
    NullSingletonClass (μ.map (fun x ↦ x - m)) :=
  ⟨fun z ↦ by
    have hm : Measurable (fun x : E ↦ x - m) :=
      continuous_id.sub (continuous_const : Continuous fun _ : E ↦ m) |>.measurable
    rw [Measure.map_apply hm (measurableSet_singleton z),
      show (fun x : E ↦ x - m) ⁻¹' {z} = {z + m} by ext x; simp [sub_eq_iff_eq_add]]
    exact measure_singleton (z + m)⟩

private lemma notSupportedOnLine_map_sub {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} (hμ : μ.NotSupportedOnLine) (m : E) :
    (μ.map (fun x ↦ x - m)).NotSupportedOnLine := by
  rw [show μ.map (fun x ↦ x - m) =
      μ.map (fun x ↦ (1 : ℝ) • LinearIsometryEquiv.refl ℝ E x + (-m)) by
    congr 1; ext x; simp [sub_eq_add_neg]]
  exact hμ.map_affine_isometry zero_lt_one (LinearIsometryEquiv.refl ℝ E) (-m)

private lemma memLp_map_sub {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] {μ : Measure E} [IsProbabilityMeasure μ]
    {p : ℝ≥0∞} (hp : MemLp id p μ) (m : E) : MemLp id p (μ.map (fun x ↦ x - m)) := by
  have hm : AEMeasurable (fun x : E ↦ x - m) μ :=
    (continuous_id.sub (continuous_const : Continuous fun _ : E ↦ m)).measurable.aemeasurable
  rw [memLp_map_measure_iff
    (aestronglyMeasurable_id : AEStronglyMeasurable id (μ.map (fun x ↦ x - m))) hm]
  simpa [Function.comp_def, Pi.sub_def] using hp.sub (memLp_const m)

private lemma integral_map_sub_self {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (μ : Measure E) [IsProbabilityMeasure μ] (h1 : Integrable id μ) :
    ∫ x, x ∂(μ.map (fun x ↦ x - ∫ y, y ∂μ)) = 0 := by
  set m := ∫ y, y ∂μ
  have hm : AEMeasurable (fun x : E ↦ x - m) μ :=
    (continuous_id.sub (continuous_const : Continuous fun _ : E ↦ m)).measurable.aemeasurable
  refine (integral_map hm continuous_id.aestronglyMeasurable).trans ?_
  simp only [id_eq]
  rw [integral_sub (f := fun x : E ↦ x) (g := fun _ : E ↦ m) h1 (integrable_const m),
    integral_const, probReal_univ, one_smul, sub_self]

private lemma geometricQuantile_eq_geometricQuantile_map_sub_add {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] (hμ : μ.NotSupportedOnLine)
    (m v : E) (hv : ‖v‖ < 1) :
    μ.geometricQuantile v = (μ.map (fun x ↦ x - m)).geometricQuantile v + m := by
  let μ₀ := μ.map (fun x ↦ x - m)
  have hμ₀_prob : IsProbabilityMeasure μ₀ := isProbabilityMeasure_map_sub μ m
  have hμ₀_line : μ₀.NotSupportedOnLine := notSupportedOnLine_map_sub hμ m
  have hm_add : Measurable (fun x : E ↦ x + m) :=
    continuous_id.add (continuous_const : Continuous fun _ : E ↦ m) |>.measurable
  have hm_sub : Measurable (fun x : E ↦ x - m) :=
    continuous_id.sub (continuous_const : Continuous fun _ : E ↦ m) |>.measurable
  conv_lhs =>
    rw [show μ = μ₀.map (fun x ↦ x + m) by
      rw [Measure.map_map hm_add hm_sub,
        show ((fun x : E ↦ x + m) ∘ fun x ↦ x - m) = id from funext fun x ↦ sub_add_cancel x m,
        Measure.map_id]]
  exact μ₀.geometricQuantile_map_add_right hμ₀_line m v hv

private lemma tendsto_norm_ratio_map_sub {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] (hμ : μ.NotSupportedOnLine)
    (m : E) (u : Metric.sphere (0 : E) 1) :
    Tendsto
      (fun α : ℝ ↦ ‖μ.geometricQuantile (α • (u : E))‖ /
        ‖(μ.map (fun x ↦ x - m)).geometricQuantile (α • (u : E))‖)
      (𝓝[<] 1) (𝓝 1) := by
  let u₀ : E := (u : E); have hu₀ : ‖u₀‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
  let μ₀ := μ.map (fun x ↦ x - m)
  have hμ₀_prob : IsProbabilityMeasure μ₀ := isProbabilityMeasure_map_sub μ m
  have hμ₀_line : μ₀.NotSupportedOnLine := notSupportedOnLine_map_sub hμ m
  have hnorm0 := μ₀.tendsto_norm_geometricQuantile_nhdsLT_one hμ₀_line u
  have hsign0 := μ₀.tendsto_spatialSign_geometricQuantile_nhdsLT_one hμ₀_line u
  have h1 : Tendsto
      (fun α : ℝ ↦ ‖spatialSign (μ₀.geometricQuantile (α • u₀)) +
        ‖μ₀.geometricQuantile (α • u₀)‖⁻¹ • m‖)
      (𝓝[<] 1) (𝓝 ‖u₀ + (0 : ℝ) • m‖) :=
    (hsign0.add ((tendsto_inv_atTop_zero.comp hnorm0).smul tendsto_const_nhds)).norm
  rw [zero_smul, add_zero, hu₀] at h1
  refine h1.congr' ?_
  filter_upwards [tendsto_atTop.mp hnorm0 1, Ioo_mem_nhdsLT zero_lt_one] with α hr1 hα01
  have hv_lt : ‖α • u₀‖ < 1 := by
    rw [norm_smul, Real.norm_of_nonneg hα01.1.le, hu₀, mul_one]; exact hα01.2
  set q0 := μ₀.geometricQuantile (α • u₀); set r0 := ‖q0‖; have hr0_pos : 0 < r0 := by linarith
  have hq0_eq : q0 = r0 • spatialSign q0 := by
    rw [spatialSign_apply_of_ne_zero (norm_ne_zero_iff.mp hr0_pos.ne'), smul_inv_smul₀ hr0_pos.ne']
  rw [geometricQuantile_eq_geometricQuantile_map_sub_add hμ m (α • u₀) hv_lt]
  have heq_vec : spatialSign q0 + r0⁻¹ • m = r0⁻¹ • (q0 + m) := by
    rw [smul_add]
    conv_rhs => rw [hq0_eq, inv_smul_smul₀ hr0_pos.ne']
  change ‖spatialSign q0 + r0⁻¹ • m‖ = ‖q0 + m‖ / r0
  rw [heq_vec, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr0_pos.le), div_eq_inv_mul]

private lemma tendsto_norm_diff_map_sub {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] (hμ : μ.NotSupportedOnLine)
    (m : E) (u : Metric.sphere (0 : E) 1) :
    Tendsto
      (fun α : ℝ ↦ ‖μ.geometricQuantile (α • (u : E))‖ -
        ‖(μ.map (fun x ↦ x - m)).geometricQuantile (α • (u : E))‖)
      (𝓝[<] 1) (𝓝 ⟪(u : E), m⟫_ℝ) := by
  let u₀ : E := (u : E); have hu₀ : ‖u₀‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
  let μ₀ := μ.map (fun x ↦ x - m)
  have hμ₀_prob : IsProbabilityMeasure μ₀ := isProbabilityMeasure_map_sub μ m
  have hμ₀_line : μ₀.NotSupportedOnLine := notSupportedOnLine_map_sub hμ m
  have hnorm0 := μ₀.tendsto_norm_geometricQuantile_nhdsLT_one hμ₀_line u
  have hsign0 := μ₀.tendsto_spatialSign_geometricQuantile_nhdsLT_one hμ₀_line u
  have hratio := tendsto_norm_ratio_map_sub hμ m u
  have hden : Tendsto
      (fun α : ℝ ↦ ‖μ.geometricQuantile (α • u₀)‖ / ‖μ₀.geometricQuantile (α • u₀)‖ + 1)
      (𝓝[<] 1) (𝓝 2) := by
    simpa [u₀, μ₀, one_add_one_eq_two] using
      hratio.add (tendsto_const_nhds : Tendsto (fun _ : ℝ ↦ (1 : ℝ)) (𝓝[<] 1) (𝓝 1))
  have hnum : Tendsto
      (fun α : ℝ ↦
        (2 : ℝ) * ⟪spatialSign (μ₀.geometricQuantile (α • u₀)), m⟫_ℝ +
          ‖μ₀.geometricQuantile (α • u₀)‖⁻¹ * ‖m‖ ^ 2)
      (𝓝[<] 1) (𝓝 ((2 : ℝ) * ⟪u₀, m⟫_ℝ + 0 * ‖m‖ ^ 2)) :=
    ((tendsto_const_nhds : Tendsto (fun _ : ℝ ↦ (2 : ℝ)) (𝓝[<] 1) (𝓝 2)).mul
      (hsign0.inner (tendsto_const_nhds : Tendsto (fun _ : ℝ ↦ m) (𝓝[<] 1) (𝓝 m)))).add
      ((tendsto_inv_atTop_zero.comp hnorm0).mul
        (tendsto_const_nhds : Tendsto (fun _ : ℝ ↦ ‖m‖ ^ 2) (𝓝[<] 1) (𝓝 (‖m‖ ^ 2))))
  have hdiv := hnum.div hden (by norm_num : (2 : ℝ) ≠ 0)
  rw [show (2 * ⟪u₀, m⟫_ℝ + 0 * ‖m‖ ^ 2) / 2 = ⟪u₀, m⟫_ℝ by ring] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [tendsto_atTop.mp hnorm0 1, Ioo_mem_nhdsLT zero_lt_one] with α hr1 hα01
  have hv_lt : ‖α • u₀‖ < 1 := by
    rw [norm_smul, Real.norm_of_nonneg hα01.1.le, hu₀, mul_one]; exact hα01.2
  set q0 := μ₀.geometricQuantile (α • u₀); set r0 := ‖q0‖; have hr0_pos : 0 < r0 := by linarith
  have hq0_eq : q0 = r0 • spatialSign q0 := by
    rw [spatialSign_apply_of_ne_zero (norm_ne_zero_iff.mp hr0_pos.ne'), smul_inv_smul₀ hr0_pos.ne']
  dsimp only [Pi.div_apply]
  rw [geometricQuantile_eq_geometricQuantile_map_sub_add hμ m (α • u₀) hv_lt]
  change (2 * ⟪spatialSign q0, m⟫_ℝ + r0⁻¹ * ‖m‖ ^ 2) / (‖q0 + m‖ / r0 + 1) = ‖q0 + m‖ - r0
  have hsq : ‖q0 + m‖ ^ 2 - r0 ^ 2 = 2 * r0 * ⟪spatialSign q0, m⟫_ℝ + ‖m‖ ^ 2 := by
    rw [norm_add_sq_real, show ⟪q0, m⟫_ℝ = r0 * ⟪spatialSign q0, m⟫_ℝ by
      conv_lhs => rw [hq0_eq]
      rw [inner_smul_left, RCLike.conj_to_real]]
    dsimp [r0]; ring
  have hden_pos : 0 < ‖q0 + m‖ + r0 := by linarith [norm_nonneg (q0 + m)]
  rw [show ‖q0 + m‖ / r0 + 1 = (‖q0 + m‖ + r0) / r0 by field_simp [hr0_pos.ne']]
  field_simp [hr0_pos.ne', hden_pos.ne']; nlinarith [hsq]

private lemma tendsto_integral_indicator_compl_pow_zero {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    {p : ℕ} (hint : Integrable (fun y : E ↦ ‖y‖ ^ p) μ) (c : ℝ) (hc : 0 ≤ c)
    {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) :
    Tendsto
      (fun k ↦ ∫ x, ({y : E | ‖y‖ ≤ r k / 2}ᶜ).indicator (fun y : E ↦ c * ‖y‖ ^ p) x ∂μ)
      atTop (𝓝 0) := by
  have hmeas : ∀ k : ℕ, MeasurableSet ({y : E | ‖y‖ ≤ r k / 2}ᶜ) := fun _ ↦
    (isClosed_le continuous_norm continuous_const).measurableSet.compl
  rw [← integral_zero E ℝ]
  refine tendsto_integral_of_dominated_convergence (fun y : E ↦ c * ‖y‖ ^ p)
    (fun k ↦ ((hint.const_mul c).indicator (hmeas k)).aestronglyMeasurable) (hint.const_mul c)
    (fun k ↦ Filter.Eventually.of_forall fun y ↦ ?_)
    (Filter.Eventually.of_forall fun y ↦ ?_)
  · have hnonneg : ∀ z : E, 0 ≤ c * ‖z‖ ^ p := fun z ↦ mul_nonneg hc (pow_nonneg (norm_nonneg z) p)
    by_cases hy : y ∈ ({y : E | ‖y‖ ≤ r k / 2}ᶜ)
    · rw [indicator_of_mem hy, Real.norm_eq_abs, abs_of_nonneg (hnonneg y)]
    · rw [indicator_of_notMem hy, norm_zero]; exact hnonneg y
  · obtain ⟨K, hK⟩ := eventually_atTop.mp (tendsto_atTop.mp hr (2 * ‖y‖ + 1))
    refine tendsto_atTop_nhds.mpr fun U hU0 _ ↦ ⟨K, fun k hk ↦ ?_⟩
    have hnot : y ∉ ({y : E | ‖y‖ ≤ r k / 2}ᶜ) := by
      simp only [mem_compl_iff, mem_ofPred_eq, not_not]; linarith [hK k hk]
    rw [indicator_of_notMem hnot]; exact hU0

private lemma tendsto_of_eventually_sub_le {α : Type*} [NormedAddCommGroup α]
    {f g : ℕ → α} {b : ℕ → ℝ} {L : α}
    (hg : Tendsto g atTop (𝓝 L)) (hb : Tendsto b atTop (𝓝 0))
    (hbound : ∀ᶠ k in atTop, ‖f k - g k‖ ≤ b k) :
    Tendsto f atTop (𝓝 L) := by
  simpa using (tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hbound hb)).add hg

private lemma norm_smul_unit_lt_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) {u₀ : E} (hu₀ : ‖u₀‖ = 1) : ‖α • u₀‖ < 1 := by
  rw [norm_smul, Real.norm_of_nonneg hα0, hu₀, mul_one]; exact hα1

private lemma norm_smul_spatialSign_of_ne_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {q : E} (hq : q ≠ 0) : ‖q‖ • spatialSign q = q := by
  rw [spatialSign_apply_of_ne_zero hq, smul_inv_smul₀ (norm_ne_zero_iff.mpr hq)]

private lemma tendsto_nhdsLT_one_of_eventually_ge {α : Type*} [TopologicalSpace α]
    {f : ℝ → α} {r : ℝ → ℝ} {L : α} (hr : Tendsto r (𝓝[<] 1) atTop) (B : ℝ)
    (hseq : ∀ a : ℕ → ℝ, Tendsto a atTop (𝓝[<] 1) →
      (∀ k, B ≤ r (a k) ∧ a k ∈ Ioo 0 1) → Tendsto (fun k ↦ f (a k)) atTop (𝓝 L)) :
    Tendsto f (𝓝[<] 1) (𝓝 L) := by
  rw [Filter.tendsto_iff_seq_tendsto]; intro a ha
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((tendsto_atTop.mp (hr.comp ha) B).and (ha (Ioo_mem_nhdsLT zero_lt_one)))
  rw [← tendsto_add_atTop_iff_nat N]
  exact hseq (fun k ↦ a (k + N)) (ha.comp (tendsto_add_atTop_nat N))
    fun k ↦ hN (k + N) (Nat.le_add_left N k)

private lemma tendsto_integral_of_radial_truncation {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] (μ : Measure E)
    {p : ℕ} (hp : Integrable (fun y : E ↦ ‖y‖ ^ p) μ)
    {r : ℕ → ℝ} (hr_ge : ∀ k, 2 ≤ r k) (hr : Tendsto r atTop atTop)
    {f lead : ℕ → E → ℝ} {lim : E → ℝ}
    (hf_meas : ∀ k, AEStronglyMeasurable (f k) μ)
    {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (_hc₂ : 0 ≤ c₂)
    (hsmall : ∀ k y, ‖y‖ ≤ r k / 2 → |f k y - lead k y| ≤ c₁ * (‖y‖ ^ (p + 1) / r k))
    (hlead_bd : ∀ k y, |lead k y| ≤ c₂ * ‖y‖ ^ p)
    (hlarge : ∀ k y, r k / 2 < ‖y‖ → |f k y| ≤ c₂ * ‖y‖ ^ p)
    (hpt : ∀ y, Tendsto (fun k ↦ lead k y) atTop (𝓝 (lim y))) :
    Tendsto (fun k ↦ ∫ x, f k x ∂μ) atTop (𝓝 (∫ x, lim x ∂μ)) := by
  refine tendsto_integral_of_dominated_convergence (fun y : E ↦ (c₁ / 2 + c₂) * ‖y‖ ^ p)
    hf_meas (hp.const_mul (c₁ / 2 + c₂))
    (fun k ↦ Filter.Eventually.of_forall fun y ↦ ?_)
    (Filter.Eventually.of_forall fun y ↦ ?_)
  · rw [Real.norm_eq_abs]
    by_cases hy : ‖y‖ ≤ r k / 2
    · have hy_div : ‖y‖ / r k ≤ 1 / 2 := (div_le_iff₀ (by linarith [hr_ge k])).mpr
        (by simpa [div_eq_mul_inv, mul_comm] using hy)
      have hrem : c₁ * (‖y‖ ^ (p + 1) / r k) ≤ (c₁ / 2) * ‖y‖ ^ p := by
        rw [show ‖y‖ ^ (p + 1) / r k = (‖y‖ / r k) * ‖y‖ ^ p by ring,
          show c₁ / 2 = c₁ * (1 / 2) by ring, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hy_div hc₁)
          (pow_nonneg (norm_nonneg y) p)
      have htri := abs_sub_abs_le_abs_sub (f k y) (lead k y)
      have := hsmall k y hy; have := hlead_bd k y
      rw [add_mul]; linarith
    · have := hlarge k y (not_le.mp hy)
      have h0 : 0 ≤ (c₁ / 2) * ‖y‖ ^ p :=
        mul_nonneg (div_nonneg hc₁ zero_le_two) (pow_nonneg (norm_nonneg y) p)
      rw [add_mul]; linarith
  · have hrem_zero : Tendsto (fun k ↦ c₁ * (‖y‖ ^ (p + 1) / r k)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using
        tendsto_const_nhds.mul (tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hr))
    refine tendsto_of_eventually_sub_le (hpt y) hrem_zero ?_
    filter_upwards [tendsto_atTop.mp hr (2 * ‖y‖ + 1)] with k hk
    rw [Real.norm_eq_abs]; exact hsmall k y (by linarith)

private lemma integral_spatialSign_sub_geometricQuantile {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] [NullSingletonClass μ] (hμ : μ.NotSupportedOnLine)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {u₀ : E} (hu₀ : ‖u₀‖ = 1) :
    ∫ x, spatialSign (μ.geometricQuantile (α • u₀) - x) ∂μ = α • u₀ := by
  have hspec := μ.spatialSignExpectation_geometricQuantile hμ (norm_smul_unit_lt_one hα0.le hα1 hu₀)
  rw [spatialSignExpectation_apply] at hspec
  rw [show (fun x : E ↦ spatialSign (μ.geometricQuantile (α • u₀) - x)) =
      fun x ↦ -spatialSign (x - μ.geometricQuantile (α • u₀)) from
    funext fun x ↦ by rw [← neg_sub x, spatialSign_neg], integral_neg, hspec, neg_neg]

private lemma integrable_orthProj_spatialSign_sub {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (μ : Measure E) [IsFiniteMeasure μ] (u₀ q : E) :
    Integrable (fun x : E ↦ orthProj u₀ (spatialSign (q - x))) μ :=
  (orthProj u₀).integrable_comp (integrable_spatialSign_sub_left μ q)

private lemma integral_orthProj_spatialSign_sub_geometricQuantile {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] [NullSingletonClass μ] (hμ : μ.NotSupportedOnLine)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {u₀ : E} (hu₀ : ‖u₀‖ = 1) :
    ∫ x, orthProj u₀ (spatialSign (μ.geometricQuantile (α • u₀) - x)) ∂μ = 0 := by
  rw [(orthProj u₀).integral_comp_comm
      (integrable_spatialSign_sub_left μ (μ.geometricQuantile (α • u₀))),
    integral_spatialSign_sub_geometricQuantile hμ hα0 hα1 hu₀,
    map_smul, orthProj_self_of_norm_one hu₀, smul_zero]

private lemma integral_one_sub_inner_spatialSign_sub {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] [NullSingletonClass μ] (hμ : μ.NotSupportedOnLine)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {u₀ : E} (hu₀ : ‖u₀‖ = 1) (w : E) :
    ∫ x, (1 - ⟪w, spatialSign (μ.geometricQuantile (α • u₀) - x)⟫_ℝ) ∂μ =
      1 - α * ⟪w, u₀⟫_ℝ := by
  set q := μ.geometricQuantile (α • u₀)
  have hsign_int := integrable_spatialSign_sub_left μ q
  have hcomm := (innerSL ℝ w).integral_comp_comm hsign_int
  have hinner_int : Integrable (fun x : E ↦ ⟪w, spatialSign (q - x)⟫_ℝ) μ := by
    simpa only [innerSL_apply_apply] using (innerSL ℝ w).integrable_comp hsign_int
  simp only [innerSL_apply_apply] at hcomm
  rw [integral_sub (integrable_const (1 : ℝ)) hinner_int,
    integral_const, probReal_univ, smul_eq_mul, mul_one, hcomm,
    integral_spatialSign_sub_geometricQuantile hμ hα0 hα1 hu₀,
    inner_smul_right, real_inner_comm]

end TaylorAndProjection

/-! ### 3. Second-Moment Radial and Directional Asymptotic Expansions -/

section SecondMoment

private lemma orthProj_spatialSign_sub_decomp {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {u₀ q x : E} (hu₀ : ‖u₀‖ = 1) (hq : q ≠ 0) (hx : ‖x‖ ≤ ‖q‖ / 2) :
    ‖‖q‖ ^ 2 • orthProj u₀ (spatialSign (q - x)) -
        (‖q‖ ^ 2 • orthProj u₀ (spatialSign q) - ‖q‖ • orthProj u₀ x +
          (‖q‖ * ⟪spatialSign q, x⟫_ℝ) • orthProj u₀ (spatialSign q) -
          ⟪spatialSign q, x⟫_ℝ • orthProj u₀ x)‖ ≤
      19 * ‖x‖ ^ 2 * ‖orthProj u₀ (spatialSign q)‖ + 19 * (‖x‖ / ‖q‖) * ‖x‖ ^ 2 := by
  set r := ‖q‖; set w := spatialSign q; have hr : 0 < r := norm_pos_iff.mpr hq
  obtain ⟨hs_ge, hs_abs, hsign⟩ := radial_shift_expansion hq hx
  set s := -2 * ⟪w, x⟫_ℝ / r + ‖x‖ ^ 2 / r ^ 2
  set R₂ := (Real.sqrt (1 + s))⁻¹ - (1 - s / 2)
  have hR₂ : |R₂| ≤ 2 * s ^ 2 := inv_sqrt_one_add_sub_one_sub_half_bound hs_ge
  have hproj : r ^ 2 • orthProj u₀ (spatialSign (q - x)) =
      (Real.sqrt (1 + s))⁻¹ • (r ^ 2 • orthProj u₀ w - r • orthProj u₀ x) := by
    rw [hsign, map_smul, map_sub, map_smul, smul_smul, mul_comm (r ^ 2), ← smul_smul]
    congr 1; rw [smul_sub, smul_smul, show r ^ 2 * r⁻¹ = r by field_simp [hr.ne']]
  have hdiff : r ^ 2 • orthProj u₀ (spatialSign (q - x)) -
      (r ^ 2 • orthProj u₀ w - r • orthProj u₀ x +
        (r * ⟪w, x⟫_ℝ) • orthProj u₀ w - ⟪w, x⟫_ℝ • orthProj u₀ x) =
      (-(‖x‖ ^ 2 / (2 * r ^ 2)) + R₂) • (r ^ 2 • orthProj u₀ w - r • orthProj u₀ x) := by
    rw [hproj, show (Real.sqrt (1 + s))⁻¹ =
      1 + ⟪w, x⟫_ℝ / r + (-(‖x‖ ^ 2 / (2 * r ^ 2)) + R₂) by dsimp [R₂, s]; ring]
    have h1 : (⟪w, x⟫_ℝ / r) • (r ^ 2 • orthProj u₀ w - r • orthProj u₀ x) =
        (r * ⟪w, x⟫_ℝ) • orthProj u₀ w - ⟪w, x⟫_ℝ • orthProj u₀ x := by
      rw [smul_sub, smul_smul, smul_smul]; congr 1 <;> (congr 1; field_simp [hr.ne'])
    rw [add_smul, add_smul, one_smul, h1]; abel
  rw [hdiff, norm_smul, Real.norm_eq_abs]
  have hscalar : |-(‖x‖ ^ 2 / (2 * r ^ 2)) + R₂| ≤ 19 * (‖x‖ / r) ^ 2 := by
    have hs_sq : s ^ 2 ≤ 9 * (‖x‖ ^ 2 / r ^ 2) := by
      rw [← div_pow, ← sq_abs s]; nlinarith [abs_nonneg s, show 0 ≤ ‖x‖ / r by positivity]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg, abs_of_nonneg (by positivity), div_pow]
    have h2 : ‖x‖ ^ 2 / (2 * r ^ 2) = (1 / 2 : ℝ) * (‖x‖ ^ 2 / r ^ 2) := by ring
    linarith [h2, hR₂, hs_sq, div_nonneg (sq_nonneg ‖x‖) (sq_nonneg r)]
  have hvec_norm : ‖r ^ 2 • orthProj u₀ w - r • orthProj u₀ x‖ ≤
      r ^ 2 * ‖orthProj u₀ w‖ + r * ‖x‖ := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (sq_nonneg r), Real.norm_of_nonneg hr.le]
    gcongr; exact norm_orthProj_le hu₀ x
  have hmul := mul_le_mul hscalar hvec_norm (norm_nonneg _) (by positivity)
  have hrhs : 19 * (‖x‖ / r) ^ 2 * (r ^ 2 * ‖orthProj u₀ w‖ + r * ‖x‖) =
      19 * ‖x‖ ^ 2 * ‖orthProj u₀ w‖ + 19 * (‖x‖ / r) * ‖x‖ ^ 2 := by
    field_simp [hr.ne']
  exact hmul.trans_eq hrhs

private lemma second_order_poly_bound {t a b s R : ℝ}
    (ht0 : 0 ≤ t) (ht : t ≤ 1 / 2) (ha : |a| ≤ t) (hb : b = t ^ 2)
    (hs : |s| ≤ 3 * t) (hR : |R| ≤ 2 * |s| ^ 3) :
    |a * b + (3 / 2) * a ^ 3 - (3 / 2) * a ^ 2 * b -
      (3 / 8) * b ^ 2 + (3 / 8) * a * b ^ 2 - R * (1 - a)| ≤ 119 * t ^ 3 := by
  have ha0 := abs_nonneg a; have ht1 : t ≤ 1 := by linarith
  have ha2 : a ^ 2 ≤ t ^ 2 := by rw [← sq_abs a]; exact pow_le_pow_left₀ ha0 ha 2
  have ha3 : |a| ^ 3 ≤ t ^ 3 := pow_le_pow_left₀ ha0 ha 3
  have ht4_le : t ^ 4 ≤ t ^ 3 := pow_le_pow_of_le_one ht0 ht1 (by omega)
  have ht5_le : t ^ 5 ≤ t ^ 3 := pow_le_pow_of_le_one ht0 ht1 (by omega)
  have h1a : |1 - a| ≤ 2 := by rw [abs_le]; have := abs_le.mp ha; constructor <;> linarith
  have hs3 : |s| ^ 3 ≤ 27 * t ^ 3 := by
    linarith [pow_le_pow_left₀ (abs_nonneg s) hs 3, show (3 * t) ^ 3 = 27 * t ^ 3 by ring]
  have hR' : |R * (1 - a)| ≤ 108 * t ^ 3 := by
    rw [abs_mul]; exact (mul_le_mul hR h1a (abs_nonneg _) (by positivity)).trans (by linarith)
  have htri : |a * b + (3 / 2) * a ^ 3 - (3 / 2) * a ^ 2 * b -
      (3 / 8) * b ^ 2 + (3 / 8) * a * b ^ 2 - R * (1 - a)| ≤
      |a| * b + (3 / 2) * |a| ^ 3 + (3 / 2) * (a ^ 2 * b) +
        (3 / 8) * b ^ 2 + (3 / 8) * (|a| * b ^ 2) + |R * (1 - a)| := by
    have h1 := abs_sub (a * b + (3 / 2) * a ^ 3 - (3 / 2) * a ^ 2 * b -
      (3 / 8) * b ^ 2 + (3 / 8) * a * b ^ 2) (R * (1 - a))
    have h2 := abs_add_le (a * b + (3 / 2) * a ^ 3 - (3 / 2) * a ^ 2 * b -
      (3 / 8) * b ^ 2) ((3 / 8) * a * b ^ 2)
    have h3 := abs_sub (a * b + (3 / 2) * a ^ 3 - (3 / 2) * a ^ 2 * b) ((3 / 8) * b ^ 2)
    have h4 := abs_sub (a * b + (3 / 2) * a ^ 3) ((3 / 2) * a ^ 2 * b)
    have h5 := abs_add_le (a * b) ((3 / 2) * a ^ 3)
    have h32 : |3 / 2 * a ^ 3| = (3 / 2 : ℝ) * |a| ^ 3 := by
      rw [abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
    have h32' : |3 / 2 * a ^ 2 * b| = (3 / 2 : ℝ) * (a ^ 2 * b) := by
      rw [mul_assoc, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2),
        abs_of_nonneg (mul_nonneg (sq_nonneg a) (by rw [hb]; exact sq_nonneg t))]
    have h38 : |3 / 8 * b ^ 2| = (3 / 8 : ℝ) * b ^ 2 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 8), abs_of_nonneg (sq_nonneg b)]
    have h38' : |3 / 8 * a * b ^ 2| = (3 / 8 : ℝ) * (|a| * b ^ 2) := by
      rw [mul_assoc, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 8),
        abs_of_nonneg (sq_nonneg b)]
    have hab : |a * b| = |a| * b := by
      rw [abs_mul, abs_of_nonneg (a := b) (by rw [hb]; exact sq_nonneg t)]
    rw [h38'] at h2; rw [h38] at h3; rw [h32'] at h4; rw [hab, h32] at h5
    linarith
  have hm1 : |a| * t ^ 2 ≤ t ^ 3 := by nlinarith [sq_nonneg t]
  have hm2 : a ^ 2 * t ^ 2 ≤ t ^ 4 := by nlinarith [sq_nonneg t]
  have hm3 : |a| * t ^ 4 ≤ t ^ 5 := by nlinarith [show 0 ≤ t ^ 4 by positivity]
  rw [hb, show (t ^ 2) ^ 2 = t ^ 4 by ring] at htri ⊢
  linarith [htri, hm1, hm2, hm3, ht4_le, ht5_le, ha3, hR', show 0 ≤ t ^ 3 by positivity]

private lemma second_order_radial_integrand_bound {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {q y : E} (hq : q ≠ 0) (hy : ‖y‖ ≤ ‖q‖ / 2) :
    |‖q‖ ^ 2 * (1 - ⟪spatialSign q, spatialSign (q - y)⟫_ℝ) -
        (1 / 2) * (‖y‖ ^ 2 - ⟪spatialSign q, y⟫_ℝ ^ 2)| ≤
      119 * (‖y‖ ^ 3 / ‖q‖) := by
  set r := ‖q‖; set w := spatialSign q; have hr_pos : 0 < r := norm_pos_iff.mpr hq
  have hw_norm : ‖w‖ = 1 := norm_spatialSign_of_ne_zero hq
  obtain ⟨hs_ge, hs_abs, hsign⟩ := radial_shift_expansion hq hy
  set s := -2 * ⟪w, y⟫_ℝ / r + ‖y‖ ^ 2 / r ^ 2
  set R₃ := (Real.sqrt (1 + s))⁻¹ - (1 - s / 2 + 3 * s ^ 2 / 8)
  set a := ⟪w, y⟫_ℝ / r; set b := ‖y‖ ^ 2 / r ^ 2
  have hinner_val : ⟪w, spatialSign (q - y)⟫_ℝ =
      (1 - s / 2 + 3 * s ^ 2 / 8 + R₃) * (1 - a) := by
    rw [hsign, inner_smul_right, inner_sub_right, real_inner_self_eq_norm_sq,
      hw_norm, one_pow, inner_smul_right]; dsimp [R₃, a]; ring
  have hpoly : r ^ 2 * (1 - (1 - s / 2 + 3 * s ^ 2 / 8 + R₃) * (1 - a)) -
      (1 / 2) * (‖y‖ ^ 2 - ⟪w, y⟫_ℝ ^ 2) =
      r ^ 2 * (a * b + (3 / 2) * a ^ 3 - (3 / 2) * a ^ 2 * b -
        (3 / 8) * b ^ 2 + (3 / 8) * a * b ^ 2 - R₃ * (1 - a)) := by
    rw [show s = -2 * a + b by dsimp [s, a, b]; ring]; dsimp [a, b]; field_simp [hr_pos.ne']; ring
  rw [hinner_val, hpoly, abs_mul, abs_of_nonneg (sq_nonneg r)]
  have ha_abs : |a| ≤ ‖y‖ / r := by
    dsimp [a]; rw [abs_div, abs_of_pos hr_pos]
    exact div_le_div_of_nonneg_right
      (by simpa [hw_norm] using abs_real_inner_le_norm w y) hr_pos.le
  have hy_div : ‖y‖ / r ≤ 1 / 2 :=
    (div_le_iff₀ hr_pos).mpr (by simpa [r, div_eq_mul_inv, mul_comm] using hy)
  have hbd := second_order_poly_bound (by positivity) hy_div
    ha_abs (div_pow ‖y‖ r 2).symm hs_abs (inv_sqrt_one_add_sub_second_order_bound hs_ge)
  have hrhs : r ^ 2 * (119 * (‖y‖ / r) ^ 3) = 119 * (‖y‖ ^ 3 / r) := by
    field_simp [hr_pos.ne']
  exact (mul_le_mul_of_nonneg_left hbd (sq_nonneg r)).trans_eq hrhs

private lemma tendsto_norm_sq_smul_orthProj_spatialSign_of_integral_eq_zero
    {ι : Type*} [Fintype ι] [DecidableEq ι] {μ : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure μ] [NullSingletonClass μ] (hμ : μ.NotSupportedOnLine)
    (h2 : MemLp id 2 μ) (hm0 : ∫ x, x ∂μ = 0) {u₀ : EuclideanSpace ℝ ι} (hu₀ : ‖u₀‖ = 1) :
    Tendsto
      (fun α : ℝ ↦
        let q := μ.geometricQuantile (α • u₀)
        ‖q‖ ^ 2 • orthProj u₀ (spatialSign q))
      (𝓝[<] 1)
      (𝓝 (orthProj u₀ ((TauCeti.covMatrix μ).toEuclideanLin u₀))) := by
  let E := EuclideanSpace ℝ ι
  have : Nontrivial E := hμ.nontrivial
  let u : Metric.sphere (0 : E) 1 := ⟨u₀, mem_sphere_zero_iff_norm.mpr hu₀⟩
  have hnorm_sq_int := integrable_norm_sq_of_memLp h2
  have hx_int : Integrable (fun x : E ↦ x) μ := h2.integrable one_le_two
  have hproj_int : Integrable (fun x : E ↦ orthProj u₀ x) μ := (orthProj u₀).integrable_comp hx_int
  have hproj_zero : ∫ x, orthProj u₀ x ∂μ = 0 := by
    rw [(orthProj u₀).integral_comp_comm hx_int, hm0, map_zero]
  refine tendsto_nhdsLT_one_of_eventually_ge
    (μ.tendsto_norm_geometricQuantile_nhdsLT_one hμ u) 2 fun a ha ha_prop ↦ ?_
  let q : ℕ → E := fun k ↦ μ.geometricQuantile (a k • u₀)
  let r : ℕ → ℝ := fun k ↦ ‖q k‖; let w : ℕ → E := fun k ↦ spatialSign (q k)
  have hr_ge : ∀ k, 2 ≤ r k := fun k ↦ (ha_prop k).1
  have hα_01 : ∀ k, 0 < a k ∧ a k < 1 := fun k ↦ (ha_prop k).2
  have hq_ne : ∀ k, q k ≠ 0 := fun k ↦ norm_ne_zero_iff.mp (by linarith [hr_ge k])
  have hw_norm : ∀ k, ‖w k‖ = 1 := fun k ↦ norm_spatialSign_of_ne_zero (hq_ne k)
  have hr_sub : Tendsto r atTop atTop :=
    (μ.tendsto_norm_geometricQuantile_nhdsLT_one hμ u).comp ha
  have hw_sub : Tendsto w atTop (𝓝 u₀) :=
    (μ.tendsto_spatialSign_geometricQuantile_nhdsLT_one hμ u).comp ha
  have hproj_w_zero : Tendsto (fun k ↦ orthProj u₀ (w k)) atTop (𝓝 0) := by
    have hcomp : Tendsto (fun k ↦ (orthProj u₀) (w k)) atTop (𝓝 ((orthProj u₀) u₀)) :=
      ((orthProj u₀).cont.tendsto u₀).comp hw_sub
    simpa [orthProj_self_of_norm_one hu₀] using hcomp
  let B : ℕ → Set E := fun k ↦ {x : E | ‖x‖ ≤ r k / 2}
  have hB_meas : ∀ k, MeasurableSet (B k) := fun _ ↦
    (isClosed_le continuous_norm continuous_const).measurableSet
  let G : ℕ → E → E := fun k y ↦
    r k ^ 2 • orthProj u₀ (spatialSign (q k - y)) + r k • orthProj u₀ y -
      (r k * ⟪w k, y⟫_ℝ) • orthProj u₀ (w k)
  let mainTerm : ℕ → E → E := fun k x ↦ (B k).indicator (fun y ↦ ⟪w k, y⟫_ℝ • orthProj u₀ y) x
  let remTerm : ℕ → E → E := fun k x ↦
    (B k).indicator (fun y ↦ G k y - r k ^ 2 • orthProj u₀ (w k) + ⟪w k, y⟫_ℝ • orthProj u₀ y) x
  let tailTerm : ℕ → E → E := fun k x ↦ (B k)ᶜ.indicator (G k) x
  have hquad_int : ∀ k, Integrable (fun y : E ↦ ⟪w k, y⟫_ℝ • orthProj u₀ y) μ := fun k ↦ by
    refine hnorm_sq_int.mono' (by fun_prop) (Filter.Eventually.of_forall fun y ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs]
    have hcs : |⟪w k, y⟫_ℝ| ≤ ‖y‖ := by simpa [hw_norm k] using abs_real_inner_le_norm (w k) y
    exact (mul_le_mul hcs (norm_orthProj_le hu₀ y) (norm_nonneg _) (norm_nonneg _)).trans
      (by ring_nf; rfl)
  have hG_int : ∀ k, Integrable (G k) μ := fun k ↦
    (((integrable_orthProj_spatialSign_sub μ u₀ (q k)).smul (r k ^ 2)).add
      (hproj_int.smul (r k))).sub
      ((((innerSL ℝ (w k)).integrable_comp hx_int).const_mul (r k)).smul_const _)
  have hmain_int : ∀ k, Integrable (mainTerm k) μ := fun k ↦ (hquad_int k).indicator (hB_meas k)
  have hrem_int : ∀ k, Integrable (remTerm k) μ := fun k ↦
    (((hG_int k).sub (integrable_const _)).add (hquad_int k)).indicator (hB_meas k)
  have htail_int : ∀ k, Integrable (tailTerm k) μ := fun k ↦ (hG_int k).indicator (hB_meas k).compl
  have hid_k : ∀ k, μ.real (B k) • (r k ^ 2 • orthProj u₀ (w k)) =
      ∫ x, mainTerm k x ∂μ - ∫ x, remTerm k x ∂μ - ∫ x, tailTerm k x ∂μ := fun k ↦ by
    have h1_int : Integrable (fun y : E ↦ r k ^ 2 • orthProj u₀ (spatialSign (q k - y))) μ :=
      (integrable_orthProj_spatialSign_sub μ u₀ (q k)).smul (r k ^ 2)
    have h2_int : Integrable (fun y : E ↦ r k • orthProj u₀ y) μ := hproj_int.smul (r k)
    have h3_int : Integrable (fun y : E ↦ (r k * ⟪w k, y⟫_ℝ) • orthProj u₀ (w k)) μ := by
      have hsc : Integrable (fun y : E ↦ r k * ⟪w k, y⟫_ℝ) μ := by
        simpa only [innerSL_apply_apply] using
          ((innerSL ℝ (w k)).integrable_comp hx_int).const_mul (r k)
      exact hsc.smul_const (orthProj u₀ (w k))
    have hzero : ∫ y, G k y ∂μ = 0 := by
      dsimp only [G]
      rw [integral_sub (f := fun y ↦ r k ^ 2 • orthProj u₀ (spatialSign (q k - y)) +
            r k • orthProj u₀ y) (g := fun y ↦ (r k * ⟪w k, y⟫_ℝ) • orthProj u₀ (w k))
          (h1_int.add h2_int) h3_int, integral_add h1_int h2_int,
        integral_smul, integral_smul, integral_smul_const, integral_const_mul,
        integral_orthProj_spatialSign_sub_geometricQuantile hμ (hα_01 k).1 (hα_01 k).2 hu₀,
        hproj_zero]
      have hinner_zero : ∫ y : E, ⟪w k, y⟫_ℝ ∂μ = 0 := by
        have hc := (innerSL ℝ (w k)).integral_comp_comm hx_int
        simp only [innerSL_apply_apply] at hc
        rw [hc, hm0, inner_zero_right]
      rw [hinner_zero, mul_zero, zero_smul, sub_zero, smul_zero, smul_zero, add_zero]
    have hpt : G k = fun y ↦ (B k).indicator (fun _ ↦ r k ^ 2 • orthProj u₀ (w k)) y +
        remTerm k y - mainTerm k y + tailTerm k y := funext fun y ↦ by
      by_cases hy : y ∈ B k
      · simp only [remTerm, mainTerm, tailTerm, indicator_of_mem hy,
          indicator_of_notMem (notMem_compl_iff.mpr hy)]; abel
      · simp only [remTerm, mainTerm, tailTerm, indicator_of_notMem hy,
          indicator_of_mem (mem_compl hy)]; abel
    have i1 : Integrable (fun y : E ↦
        (B k).indicator (fun _ ↦ r k ^ 2 • orthProj u₀ (w k)) y) μ :=
      (integrable_const _).indicator (hB_meas k)
    have hzero_split :
        (∫ y, (B k).indicator (fun _ ↦ r k ^ 2 • orthProj u₀ (w k)) y ∂μ +
          ∫ y, remTerm k y ∂μ - ∫ y, mainTerm k y ∂μ) + ∫ y, tailTerm k y ∂μ = 0 := by
      have h12 := integral_add i1 (hrem_int k)
      have h123 := integral_sub (i1.add (hrem_int k)) (hmain_int k)
      have h1234 := integral_add ((i1.add (hrem_int k)).sub (hmain_int k)) (htail_int k)
      simp only [Pi.add_apply, Pi.sub_apply] at h12 h123 h1234
      rw [← h12, ← h123, ← h1234, ← hpt, hzero]
    rw [integral_indicator_const _ (hB_meas k)] at hzero_split
    exact eq_of_sub_eq_zero (by rw [← hzero_split]; module)
  have hmain_lim : Tendsto (fun k ↦ ∫ x, mainTerm k x ∂μ) atTop
      (𝓝 (orthProj u₀ ((TauCeti.covMatrix μ).toEuclideanLin u₀))) := by
    rw [← integral_inner_smul_orthProj_of_integral_eq_zero h2 hm0 u₀]
    refine tendsto_integral_of_dominated_convergence (fun y : E ↦ ‖y‖ ^ 2)
      (fun k ↦ (hmain_int k).aestronglyMeasurable) hnorm_sq_int
      (fun k ↦ Filter.Eventually.of_forall fun y ↦ ?_)
      (Filter.Eventually.of_forall fun y ↦ ?_)
    · dsimp [mainTerm]; by_cases hy : y ∈ B k
      · rw [indicator_of_mem hy, norm_smul, Real.norm_eq_abs]
        have hcs : |⟪w k, y⟫_ℝ| ≤ ‖y‖ := by simpa [hw_norm k] using abs_real_inner_le_norm (w k) y
        exact (mul_le_mul hcs (norm_orthProj_le hu₀ y) (norm_nonneg _) (norm_nonneg _)).trans
          (by ring_nf; rfl)
      · rw [indicator_of_notMem hy, norm_zero]; exact sq_nonneg ‖y‖
    · refine ((hw_sub.inner tendsto_const_nhds).smul tendsto_const_nhds).congr' ?_
      filter_upwards [tendsto_atTop.mp hr_sub (2 * ‖y‖ + 1)] with k hk
      dsimp [mainTerm]; rw [indicator_of_mem (show y ∈ B k by change ‖y‖ ≤ r k / 2; linarith)]
  have hrem_lim : Tendsto (fun k ↦ ∫ x, remTerm k x ∂μ) atTop (𝓝 0) := by
    rw [← integral_zero E E]
    refine tendsto_integral_of_dominated_convergence (fun y : E ↦ 29 * ‖y‖ ^ 2)
      (fun k ↦ (hrem_int k).aestronglyMeasurable) (hnorm_sq_int.const_mul 29)
      (fun k ↦ Filter.Eventually.of_forall fun y ↦ ?_)
      (Filter.Eventually.of_forall fun y ↦ ?_)
    · dsimp [remTerm, G]; by_cases hy : y ∈ B k
      · rw [indicator_of_mem hy]
        have hbd := orthProj_spatialSign_sub_decomp hu₀ (hq_ne k) hy
        have hw_proj : ‖orthProj u₀ (w k)‖ ≤ 1 := by
          simpa [hw_norm k] using norm_orthProj_le hu₀ (w k)
        have hy_div : ‖y‖ / r k ≤ 1 / 2 := (div_le_iff₀ (by linarith [hr_ge k])).mpr
          (by simpa [div_eq_mul_inv, mul_comm] using show ‖y‖ ≤ r k / 2 from hy)
        have hbound29 :
            19 * ‖y‖ ^ 2 * ‖orthProj u₀ (w k)‖ + 19 * (‖y‖ / r k) * ‖y‖ ^ 2 ≤ 29 * ‖y‖ ^ 2 := by
          have h1 : 19 * ‖y‖ ^ 2 * ‖orthProj u₀ (w k)‖ ≤ 19 * ‖y‖ ^ 2 := by
            nlinarith [sq_nonneg ‖y‖]
          have h2 : 19 * (‖y‖ / r k) * ‖y‖ ^ 2 ≤ (19 / 2) * ‖y‖ ^ 2 := by
            have := mul_le_mul_of_nonneg_right hy_div (sq_nonneg ‖y‖)
            linarith
          linarith [sq_nonneg ‖y‖]
        convert hbd.trans hbound29 using 2; abel
      · rw [indicator_of_notMem hy, norm_zero]; positivity
    · have hzero_y : Tendsto
          (fun k ↦ 19 * ‖y‖ ^ 2 * ‖orthProj u₀ (w k)‖ + 19 * (‖y‖ / r k) * ‖y‖ ^ 2)
          atTop (𝓝 0) := by
        have hdiv : Tendsto (fun k ↦ ‖y‖ / r k) atTop (𝓝 0) := by
          simpa [div_eq_mul_inv] using tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hr_sub)
        simpa using (tendsto_const_nhds.mul hproj_w_zero.norm).add
          ((tendsto_const_nhds.mul hdiv).mul tendsto_const_nhds)
      refine tendsto_of_eventually_sub_le tendsto_const_nhds hzero_y ?_
      filter_upwards [tendsto_atTop.mp hr_sub (2 * ‖y‖ + 1)] with k hk
      have hy_mem : y ∈ B k := show ‖y‖ ≤ r k / 2 by linarith
      dsimp [remTerm, G]; rw [indicator_of_mem hy_mem, sub_zero]
      convert orthProj_spatialSign_sub_decomp hu₀ (hq_ne k) hy_mem using 2; abel
  have htail_lim : Tendsto (fun k ↦ ∫ x, tailTerm k x ∂μ) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (tendsto_integral_indicator_compl_pow_zero μ hnorm_sq_int 8 (by norm_num) hr_sub)
    refine (norm_integral_le_integral_norm _).trans (integral_mono (htail_int k).norm
      ((hnorm_sq_int.const_mul 8).indicator (hB_meas k).compl) (fun y ↦ ?_))
    dsimp [tailTerm, G]; by_cases hy : y ∈ (B k)ᶜ
    · have hy' : r k / 2 < ‖y‖ := not_le.mp hy
      have hr_le_2y : r k ≤ 2 * ‖y‖ := by linarith
      rw [indicator_of_mem hy, indicator_of_mem hy]
      have h1 : ‖r k ^ 2 • orthProj u₀ (spatialSign (q k - y))‖ ≤ 4 * ‖y‖ ^ 2 := by
        rw [norm_smul, Real.norm_of_nonneg (sq_nonneg (r k))]
        exact (mul_le_of_le_one_right (sq_nonneg (r k))
          ((norm_orthProj_le hu₀ _).trans (norm_spatialSign_le_one _))).trans
          (by nlinarith [hr_ge k, norm_nonneg y])
      have h2 : ‖r k • orthProj u₀ y‖ ≤ 2 * ‖y‖ ^ 2 := by
        rw [norm_smul, Real.norm_of_nonneg (by linarith [hr_ge k])]
        exact (mul_le_mul hr_le_2y (norm_orthProj_le hu₀ y) (norm_nonneg _)
          (by positivity)).trans (by ring_nf; rfl)
      have h3 : ‖(r k * ⟪w k, y⟫_ℝ) • orthProj u₀ (w k)‖ ≤ 2 * ‖y‖ ^ 2 := by
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (by linarith [hr_ge k])]
        have hcs : |⟪w k, y⟫_ℝ| ≤ ‖y‖ := by simpa [hw_norm k] using abs_real_inner_le_norm (w k) y
        have hwp : ‖orthProj u₀ (w k)‖ ≤ 1 := by
          simpa [hw_norm k] using norm_orthProj_le hu₀ (w k)
        have hmul1 : r k * |⟪w k, y⟫_ℝ| ≤ 2 * ‖y‖ ^ 2 := by
          nlinarith [norm_nonneg y, abs_nonneg ⟪w k, y⟫_ℝ]
        exact (mul_le_of_le_one_right (by positivity) hwp).trans hmul1
      have htri := (norm_sub_le
          (r k ^ 2 • orthProj u₀ (spatialSign (q k - y)) + r k • orthProj u₀ y)
          ((r k * ⟪w k, y⟫_ℝ) • orthProj u₀ (w k))).trans
        (add_le_add (norm_add_le (r k ^ 2 • orthProj u₀ (spatialSign (q k - y)))
          (r k • orthProj u₀ y)) le_rfl)
      linarith
    · rw [indicator_of_notMem hy, indicator_of_notMem hy, norm_zero]
  have hμB_lim : Tendsto (fun k ↦ μ.real (B k)) atTop (𝓝 1) := by
    have hcompl_zero : Tendsto (fun k ↦ μ.real (B k)ᶜ) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun k ↦ ?_)
        (tendsto_integral_indicator_compl_pow_zero μ hnorm_sq_int 4 (by norm_num) hr_sub)
      rw [show μ.real (B k)ᶜ = ∫ x, (B k)ᶜ.indicator (fun _ : E ↦ (1 : ℝ)) x ∂μ by
        rw [integral_indicator_const (1 : ℝ) (hB_meas k).compl, smul_eq_mul, mul_one]]
      refine integral_mono ((integrable_const (1 : ℝ)).indicator (hB_meas k).compl)
        ((hnorm_sq_int.const_mul 4).indicator (hB_meas k).compl) (fun y ↦ ?_)
      by_cases hy : y ∈ (B k)ᶜ
      · have hy' : r k / 2 < ‖y‖ := not_le.mp hy
        rw [indicator_of_mem hy, indicator_of_mem hy]; nlinarith [hr_ge k, norm_nonneg y]
      · rw [indicator_of_notMem hy, indicator_of_notMem hy]
    have heq_sub : (fun k ↦ μ.real (B k)) = fun k ↦ 1 - μ.real (B k)ᶜ := funext fun k ↦ by
      have huniv : μ (B k) + μ (B k)ᶜ = 1 := by
        rw [measure_add_measure_compl (hB_meas k), measure_univ]
      have := congrArg ENNReal.toReal huniv; simp only [measureReal_def] at this ⊢
      rw [ENNReal.toReal_add (measure_ne_top μ (B k)) (measure_ne_top μ (B k)ᶜ),
        ENNReal.toReal_one] at this; linarith
    rw [heq_sub]; simpa using tendsto_const_nhds.sub hcompl_zero
  have hprod_lim := ((hmain_lim.sub hrem_lim).sub htail_lim).congr fun k ↦ (hid_k k).symm
  simp only [sub_zero] at hprod_lim
  have h1 := (by simpa using hμB_lim.inv₀ one_ne_zero :
    Tendsto (fun k ↦ (μ.real (B k))⁻¹) atTop (𝓝 1)).smul hprod_lim
  rw [one_smul] at h1
  refine h1.congr' ?_
  filter_upwards [hμB_lim.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with k hk
  rw [smul_smul, inv_mul_cancel₀ (by linarith), one_smul]

/-- **Centered second-order directional convergence of extreme geometric quantiles**:
when `∫ x, x ∂μ = 0`, `‖q_α‖ • (q_α - ‖q_α‖ • u)` converges as `α → 1⁻` to the orthogonal
projection `Σ u - ⟪Σ u, u⟫ • u` of `Σ u` onto `{u}ᗮ`. -/
theorem tendsto_norm_mul_geometricQuantile_sub_dir_of_integral_eq_zero
    {ι : Type*} [Fintype ι] [DecidableEq ι] {μ : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure μ] [NullSingletonClass μ] (hμ : μ.NotSupportedOnLine)
    (h2 : MemLp id 2 μ) (hm0 : ∫ x, x ∂μ = 0)
    (u : Metric.sphere (0 : EuclideanSpace ℝ ι) 1) :
    Tendsto
      (fun α : ℝ ↦
        let q := μ.geometricQuantile (α • (u : EuclideanSpace ℝ ι))
        ‖q‖ • (q - ‖q‖ • (u : EuclideanSpace ℝ ι)))
      (𝓝[<] 1)
      (𝓝 ((TauCeti.covMatrix μ).toEuclideanLin (u : EuclideanSpace ℝ ι) -
        ⟪(TauCeti.covMatrix μ).toEuclideanLin (u : EuclideanSpace ℝ ι),
          (u : EuclideanSpace ℝ ι)⟫_ℝ • (u : EuclideanSpace ℝ ι))) := by
  let E := EuclideanSpace ℝ ι; let u₀ : E := (u : E)
  have hu₀ : ‖u₀‖ = 1 := mem_sphere_zero_iff_norm.mp u.2; have : Nontrivial E := hμ.nontrivial
  have hstep1 := tendsto_norm_sq_smul_orthProj_spatialSign_of_integral_eq_zero hμ h2 hm0 hu₀
  have hnorm_nhds := μ.tendsto_norm_geometricQuantile_nhdsLT_one hμ u
  have hsign_nhds :
      Tendsto (fun α : ℝ ↦ spatialSign (μ.geometricQuantile (α • u₀))) (𝓝[<] 1) (𝓝 u₀) :=
    μ.tendsto_spatialSign_geometricQuantile_nhdsLT_one hμ u
  have htang : Tendsto
      (fun α : ℝ ↦
        let q := μ.geometricQuantile (α • u₀)
        (‖q‖ ^ 2 * (⟪spatialSign q, u₀⟫_ℝ - 1)) • u₀)
      (𝓝[<] 1) (𝓝 0) := by
    have hprod_zero : Tendsto
        (fun α : ℝ ↦ ‖μ.geometricQuantile (α • u₀)‖⁻¹ ^ 2 *
          ‖‖μ.geometricQuantile (α • u₀)‖ ^ 2 •
            orthProj u₀ (spatialSign (μ.geometricQuantile (α • u₀)))‖ ^ 2)
        (𝓝[<] 1) (𝓝 0) := by
      simpa using ((tendsto_inv_atTop_zero.comp hnorm_nhds).pow 2).mul ((hstep1.norm).pow 2)
    have hinner_tendsto : Tendsto
        (fun α : ℝ ↦ ⟪spatialSign (μ.geometricQuantile (α • u₀)), u₀⟫_ℝ) (𝓝[<] 1) (𝓝 1) := by
      have h1 := Tendsto.inner (𝕜 := ℝ) hsign_nhds
        (tendsto_const_nhds : Tendsto (fun _ : ℝ ↦ u₀) (𝓝[<] 1) (𝓝 u₀))
      rwa [real_inner_self_eq_norm_sq, hu₀, one_pow] at h1
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero_norm' ?_ hprod_zero
    filter_upwards [hinner_tendsto (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
      tendsto_atTop.mp hnorm_nhds 2] with α ha1 hr2
    simp only [mem_preimage, mem_ofPred_eq] at ha1; dsimp only
    set q := μ.geometricQuantile (α • u₀); set r := ‖q‖; set w := spatialSign q
    have hw_norm : ‖w‖ = 1 := norm_spatialSign_of_ne_zero (norm_ne_zero_iff.mp (by linarith))
    have habs_le : |⟪w, u₀⟫_ℝ - 1| ≤ ‖orthProj u₀ w‖ ^ 2 := by
      have hle1 : ⟪w, u₀⟫_ℝ ≤ 1 := by simpa [hw_norm, hu₀] using real_inner_le_norm w u₀
      rw [abs_of_nonpos (by linarith), neg_sub, norm_orthProj_sq hu₀, hw_norm, one_pow]; nlinarith
    rw [Real.norm_of_nonneg (norm_nonneg _), norm_smul, Real.norm_eq_abs, hu₀, mul_one,
      abs_mul, abs_of_nonneg (sq_nonneg r), norm_smul, Real.norm_of_nonneg (sq_nonneg r),
      mul_pow, ← pow_mul,
      show r⁻¹ ^ 2 * (r ^ (2 * 2) * ‖orthProj u₀ w‖ ^ 2) = r ^ 2 * ‖orthProj u₀ w‖ ^ 2 by
        field_simp [show r ≠ 0 by linarith]]
    exact mul_le_mul_of_nonneg_left habs_le (sq_nonneg r)
  rw [orthProj_apply] at hstep1
  have hsum := hstep1.add htang; rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [tendsto_atTop.mp hnorm_nhds 2] with α hr2
  dsimp only; set q := μ.geometricQuantile (α • u₀); set r := ‖q‖; set w := spatialSign q
  have hr_pos : 0 < r := by linarith
  rw [orthProj_apply,
    show q - r • u₀ = r • (w - ⟪w, u₀⟫_ℝ • u₀) + (r * (⟪w, u₀⟫_ℝ - 1)) • u₀ by
      conv_lhs => rw [← norm_smul_spatialSign_of_ne_zero (norm_ne_zero_iff.mp hr_pos.ne')]
      rw [smul_sub, mul_sub, mul_one, sub_smul, smul_smul]; abel,
    smul_add, smul_smul, smul_smul, ← mul_assoc, ← sq]

/-- **Second-order directional expansion of extreme geometric quantiles**:
for any singleton-null probability measure `μ` on `EuclideanSpace ℝ ι` not supported on a line
and having a finite second moment,
`‖q_α‖ • (q_α - ‖q_α‖ • u - P⊥ m) → -(1 / 2) * ‖P⊥ m‖ ^ 2 • u + P⊥ (Σ u)` as `α → 1⁻`,
where `m = ∫ x, x ∂μ`, `Σ = TauCeti.covMatrix μ`, and `P⊥ z = z - ⟪z, u⟫ • u`. -/
theorem tendsto_norm_mul_geometricQuantile_sub_dir_and_mean
    {ι : Type*} [Fintype ι] [DecidableEq ι] {μ : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure μ] [NullSingletonClass μ] (hμ : μ.NotSupportedOnLine)
    (h2 : MemLp id 2 μ) (u : Metric.sphere (0 : EuclideanSpace ℝ ι) 1) :
    Tendsto
      (fun α : ℝ ↦
        let q := μ.geometricQuantile (α • (u : EuclideanSpace ℝ ι))
        let m := ∫ x, x ∂μ
        let projU := fun z : EuclideanSpace ℝ ι ↦
          z - ⟪z, (u : EuclideanSpace ℝ ι)⟫_ℝ • (u : EuclideanSpace ℝ ι)
        ‖q‖ • (q - ‖q‖ • (u : EuclideanSpace ℝ ι) - projU m))
      (𝓝[<] 1)
      (𝓝 (((-(1 / 2 : ℝ)) * ‖(∫ x, x ∂μ) -
        ⟪∫ x, x ∂μ, (u : EuclideanSpace ℝ ι)⟫_ℝ • (u : EuclideanSpace ℝ ι)‖ ^ 2) •
        (u : EuclideanSpace ℝ ι) +
        ((TauCeti.covMatrix μ).toEuclideanLin (u : EuclideanSpace ℝ ι) -
          ⟪(TauCeti.covMatrix μ).toEuclideanLin (u : EuclideanSpace ℝ ι),
            (u : EuclideanSpace ℝ ι)⟫_ℝ • (u : EuclideanSpace ℝ ι)))) := by
  let E := EuclideanSpace ℝ ι; let u₀ : E := (u : E)
  have hu₀ : ‖u₀‖ = 1 := mem_sphere_zero_iff_norm.mp u.2; have : Nontrivial E := hμ.nontrivial
  let m : E := ∫ x, x ∂μ; let μ₀ : Measure E := μ.map (fun x ↦ x - m)
  have hμ₀_prob : IsProbabilityMeasure μ₀ := isProbabilityMeasure_map_sub μ m
  have hμ₀_null : NullSingletonClass μ₀ := nullSingletonClass_map_sub μ m
  have hμ₀_line : μ₀.NotSupportedOnLine := notSupportedOnLine_map_sub hμ m
  have hcent := μ₀.tendsto_norm_mul_geometricQuantile_sub_dir_of_integral_eq_zero
    hμ₀_line (memLp_map_sub h2 m) (integral_map_sub_self μ (h2.integrable one_le_two)) u
  rw [covMatrix_map_sub_const μ h2 m] at hcent
  have hnorm0 := μ₀.tendsto_norm_geometricQuantile_nhdsLT_one hμ₀_line u
  have hratio := tendsto_norm_ratio_map_sub hμ m u
  have hrdiff := tendsto_norm_diff_map_sub hμ m u
  have hdiff0 : Tendsto
      (fun α : ℝ ↦ μ₀.geometricQuantile (α • u₀) - ‖μ₀.geometricQuantile (α • u₀)‖ • u₀)
      (𝓝[<] 1) (𝓝 0) := by
    refine (by simpa using (tendsto_inv_atTop_zero.comp hnorm0).smul hcent : Tendsto
      (fun α : ℝ ↦ ‖μ₀.geometricQuantile (α • u₀)‖⁻¹ •
        (‖μ₀.geometricQuantile (α • u₀)‖ •
          (μ₀.geometricQuantile (α • u₀) - ‖μ₀.geometricQuantile (α • u₀)‖ • u₀)))
      (𝓝[<] 1) (𝓝 0)).congr' ?_
    filter_upwards [tendsto_atTop.mp hnorm0 1] with α hr1
    rw [smul_smul, inv_mul_cancel₀ (by linarith), one_smul]
  have hlong_coef : Tendsto
      (fun α : ℝ ↦ ‖μ.geometricQuantile (α • u₀)‖ *
        (‖μ.geometricQuantile (α • u₀)‖ - ‖μ₀.geometricQuantile (α • u₀)‖ - ⟪m, u₀⟫_ℝ))
      (𝓝[<] 1) (𝓝 ((1 / 2) * ‖orthProj u₀ m‖ ^ 2)) := by
    have hfac1 : Tendsto
        (fun α : ℝ ↦ (‖μ.geometricQuantile (α • u₀)‖ / ‖μ₀.geometricQuantile (α • u₀)‖) /
          (‖μ.geometricQuantile (α • u₀)‖ / ‖μ₀.geometricQuantile (α • u₀)‖ + 1))
        (𝓝[<] 1) (𝓝 (1 / 2)) := by
      have hden1 : Tendsto
          (fun α : ℝ ↦ ‖μ.geometricQuantile (α • u₀)‖ / ‖μ₀.geometricQuantile (α • u₀)‖ + 1)
          (𝓝[<] 1) (𝓝 2) := by
        simpa [u₀, μ₀, one_add_one_eq_two] using
          hratio.add (tendsto_const_nhds : Tendsto (fun _ : ℝ ↦ (1 : ℝ)) (𝓝[<] 1) (𝓝 1))
      exact (hratio.div hden1 (by norm_num : (2 : ℝ) ≠ 0)).trans_eq (by norm_num)
    have hfac2 : Tendsto
        (fun α : ℝ ↦
          2 * ⟪μ₀.geometricQuantile (α • u₀) - ‖μ₀.geometricQuantile (α • u₀)‖ • u₀, m⟫_ℝ -
            (‖μ.geometricQuantile (α • u₀)‖ - ‖μ₀.geometricQuantile (α • u₀)‖) * ⟪m, u₀⟫_ℝ +
            ‖m‖ ^ 2)
        (𝓝[<] 1) (𝓝 (2 * ⟪(0 : E), m⟫_ℝ - ⟪u₀, m⟫_ℝ * ⟪m, u₀⟫_ℝ + ‖m‖ ^ 2)) :=
      ((tendsto_const_nhds.mul (hdiff0.inner tendsto_const_nhds)).sub
        (hrdiff.mul tendsto_const_nhds)).add tendsto_const_nhds
    have hprod := hfac1.mul hfac2
    rw [show (1 / 2) * (2 * ⟪(0 : E), m⟫_ℝ - ⟪u₀, m⟫_ℝ * ⟪m, u₀⟫_ℝ + ‖m‖ ^ 2) =
        (1 / 2) * ‖orthProj u₀ m‖ ^ 2 by
      simp only [inner_zero_left, norm_orthProj_sq hu₀, real_inner_comm u₀ m]; ring] at hprod
    refine hprod.congr' ?_
    filter_upwards [tendsto_atTop.mp hnorm0 1, Ioo_mem_nhdsLT zero_lt_one] with α hr1 hα01
    set q0 := μ₀.geometricQuantile (α • u₀); set r0 := ‖q0‖; have hr0_pos : 0 < r0 := by linarith
    rw [geometricQuantile_eq_geometricQuantile_map_sub_add hμ m (α • u₀)
      (norm_smul_unit_lt_one hα01.1.le hα01.2 hu₀)]
    change ((‖q0 + m‖ / r0) / (‖q0 + m‖ / r0 + 1)) *
      (2 * ⟪q0 - r0 • u₀, m⟫_ℝ - (‖q0 + m‖ - r0) * ⟪m, u₀⟫_ℝ + ‖m‖ ^ 2) =
      ‖q0 + m‖ * (‖q0 + m‖ - r0 - ⟪m, u₀⟫_ℝ)
    have hsq : ‖q0 + m‖ ^ 2 - r0 ^ 2 = 2 * ⟪m, q0⟫_ℝ + ‖m‖ ^ 2 := by
      rw [norm_add_sq_real, real_inner_comm q0 m]; dsimp [r0]; ring
    have hden_pos : 0 < ‖q0 + m‖ + r0 := by linarith [norm_nonneg (q0 + m)]
    have hlin : 2 * (⟪m, q0⟫_ℝ - r0 * ⟪u₀, m⟫_ℝ) - (‖q0 + m‖ - r0) * ⟪u₀, m⟫_ℝ + ‖m‖ ^ 2 =
        (‖q0 + m‖ + r0) * (‖q0 + m‖ - r0 - ⟪u₀, m⟫_ℝ) := by
      linarith [hsq]
    rw [show (‖q0 + m‖ / r0) / (‖q0 + m‖ / r0 + 1) = ‖q0 + m‖ / (‖q0 + m‖ + r0) by
      field_simp [hr0_pos.ne', hden_pos.ne']]
    simp only [inner_sub_left, inner_smul_left, RCLike.conj_to_real, real_inner_comm]
    rw [hlin]
    field_simp [hden_pos.ne']
  have hcomb_lim := (hratio.smul hcent).sub
    (hlong_coef.smul (tendsto_const_nhds : Tendsto (fun _ : ℝ ↦ u₀) (𝓝[<] 1) (𝓝 u₀)))
  rw [show (1 : ℝ) • ((TauCeti.covMatrix μ).toEuclideanLin u₀ -
        ⟪(TauCeti.covMatrix μ).toEuclideanLin u₀, u₀⟫_ℝ • u₀) -
      ((1 / 2 : ℝ) * ‖orthProj u₀ m‖ ^ 2) • u₀ =
      ((-(1 / 2 : ℝ)) * ‖m - ⟪m, u₀⟫_ℝ • u₀‖ ^ 2) • u₀ +
        ((TauCeti.covMatrix μ).toEuclideanLin u₀ -
          ⟪(TauCeti.covMatrix μ).toEuclideanLin u₀, u₀⟫_ℝ • u₀) by
    rw [one_smul, orthProj_apply]; module] at hcomb_lim
  refine hcomb_lim.congr' ?_
  filter_upwards [tendsto_atTop.mp hnorm0 1, Ioo_mem_nhdsLT zero_lt_one] with α hr1 hα01
  dsimp only
  rw [geometricQuantile_eq_geometricQuantile_map_sub_add hμ m (α • u₀)
    (norm_smul_unit_lt_one hα01.1.le hα01.2 hu₀)]
  set q0 := μ₀.geometricQuantile (α • u₀); set r0 := ‖q0‖
  rw [show (q0 + m) - ‖q0 + m‖ • u₀ - (m - ⟪m, u₀⟫_ℝ • u₀) =
      (q0 - r0 • u₀) - (‖q0 + m‖ - r0 - ⟪m, u₀⟫_ℝ) • u₀ by rw [sub_smul, sub_smul]; abel,
    smul_sub, smul_sub, smul_smul, smul_smul, div_mul_cancel₀ _ (show r0 ≠ 0 by linarith),
    mul_smul]
  simp only [u₀, smul_sub]

private lemma tendsto_norm_sq_mul_one_sub_of_integral_eq_zero {ι : Type*} [Fintype ι]
    [DecidableEq ι] {μ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (hμ : μ.NotSupportedOnLine) (h2 : MemLp id 2 μ)
    (hm0 : ∫ x, x ∂μ = 0) (u : Metric.sphere (0 : EuclideanSpace ℝ ι) 1) :
    Tendsto (fun α : ℝ ↦ ‖μ.geometricQuantile (α • (u : EuclideanSpace ℝ ι))‖ ^ 2 * (1 - α))
      (𝓝[<] 1)
      (𝓝 ((1 / 2) * (Matrix.trace (TauCeti.covMatrix μ) -
        ⟪(TauCeti.covMatrix μ).toEuclideanLin (u : EuclideanSpace ℝ ι),
          (u : EuclideanSpace ℝ ι)⟫_ℝ))) := by
  let E := EuclideanSpace ℝ ι; let u₀ : E := (u : E)
  have hu₀ : ‖u₀‖ = 1 := mem_sphere_zero_iff_norm.mp u.2; have : Nontrivial E := hμ.nontrivial
  have hnorm_sq_int := integrable_norm_sq_of_memLp h2
  have hnorm_nhds := μ.tendsto_norm_geometricQuantile_nhdsLT_one hμ u
  have hsign_nhds := μ.tendsto_spatialSign_geometricQuantile_nhdsLT_one hμ u
  have hstep_inner : Tendsto
      (fun α : ℝ ↦ let q := μ.geometricQuantile (α • u₀); ‖q‖ ^ 2 * (1 - α * ⟪spatialSign q, u₀⟫_ℝ))
      (𝓝[<] 1)
      (𝓝 ((1 / 2) * (Matrix.trace (TauCeti.covMatrix μ) -
        ⟪(TauCeti.covMatrix μ).toEuclideanLin u₀, u₀⟫_ℝ))) := by
    refine tendsto_nhdsLT_one_of_eventually_ge hnorm_nhds 2 fun a ha ha_prop ↦ ?_
    let q : ℕ → E := fun k ↦ μ.geometricQuantile (a k • u₀)
    let r : ℕ → ℝ := fun k ↦ ‖q k‖; let w : ℕ → E := fun k ↦ spatialSign (q k)
    have hr_ge : ∀ k, 2 ≤ r k := fun k ↦ (ha_prop k).1
    have hα_01 : ∀ k, 0 < a k ∧ a k < 1 := fun k ↦ (ha_prop k).2
    have hq_ne : ∀ k, q k ≠ 0 := fun k ↦ norm_ne_zero_iff.mp (by linarith [hr_ge k])
    have hw_norm : ∀ k, ‖w k‖ = 1 := fun k ↦ norm_spatialSign_of_ne_zero (hq_ne k)
    have hr_sub : Tendsto r atTop atTop := hnorm_nhds.comp ha
    have hw_sub : Tendsto w atTop (𝓝 u₀) := hsign_nhds.comp ha
    have hg_dom : Tendsto (fun k ↦ ∫ x, r k ^ 2 * (1 - ⟪w k, spatialSign (q k - x)⟫_ℝ) ∂μ)
        atTop (𝓝 (∫ x, (1 / 2) * ‖orthProj u₀ x‖ ^ 2 ∂μ)) := by
      refine tendsto_integral_of_radial_truncation μ hnorm_sq_int hr_ge hr_sub
        (fun k ↦ (((integrable_const (1 : ℝ)).sub
          ((innerSL ℝ (w k)).integrable_comp
            (integrable_spatialSign_sub_left μ (q k)))).const_mul (r k ^ 2)).aestronglyMeasurable)
        (by norm_num : (0 : ℝ) ≤ 119) (by norm_num : (0 : ℝ) ≤ 8)
        (fun k y hy ↦ second_order_radial_integrand_bound (hq_ne k) hy)
        (fun k y ↦ by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
          have hcs : |⟪w k, y⟫_ℝ| ≤ ‖y‖ := by simpa [hw_norm k] using abs_real_inner_le_norm (w k) y
          have hcs_sq : ⟪w k, y⟫_ℝ ^ 2 ≤ ‖y‖ ^ 2 := by
            nlinarith [abs_nonneg ⟪w k, y⟫_ℝ, norm_nonneg y, sq_abs ⟪w k, y⟫_ℝ]
          have hsub : |‖y‖ ^ 2 - ⟪w k, y⟫_ℝ ^ 2| ≤ ‖y‖ ^ 2 := by
            rw [abs_le]; constructor <;> nlinarith [sq_nonneg ‖y‖, sq_nonneg ⟪w k, y⟫_ℝ]
          nlinarith [sq_nonneg ‖y‖])
        (fun k y hy ↦ by
          rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
          have hcs : |⟪w k, spatialSign (q k - y)⟫_ℝ| ≤ 1 := by
            simpa [hw_norm k] using
              (abs_real_inner_le_norm (w k) (spatialSign (q k - y))).trans
                (mul_le_of_le_one_right (norm_nonneg _) (norm_spatialSign_le_one _))
          have hsp : |1 - ⟪w k, spatialSign (q k - y)⟫_ℝ| ≤ 2 := by
            rw [abs_le] at hcs ⊢; constructor <;> linarith
          have hr2 : r k ^ 2 ≤ 4 * ‖y‖ ^ 2 := by nlinarith [hr_ge k, norm_nonneg y]
          nlinarith [sq_nonneg (r k), sq_nonneg ‖y‖])
        (fun y ↦ by
          have h1 :=
            (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (1 / 2 : ℝ)) atTop (𝓝 (1 / 2))).mul
              ((tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ ‖y‖ ^ 2) atTop (𝓝 (‖y‖ ^ 2))).sub
                ((hw_sub.inner
                  (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ y) atTop (𝓝 y))).pow 2))
          dsimp only [w] at h1
          exact h1.trans_eq (by rw [norm_orthProj_sq hu₀ y, real_inner_comm u₀ y]))
    rw [integral_const_mul, integral_norm_orthProj_sq_of_integral_eq_zero h2 hm0 hu₀] at hg_dom
    refine hg_dom.congr fun k ↦ ?_
    rw [integral_const_mul,
      integral_one_sub_inner_spatialSign_sub hμ (hα_01 k).1 (hα_01 k).2 hu₀ (w k)]
  have hdir := μ.tendsto_norm_mul_geometricQuantile_sub_dir_of_integral_eq_zero hμ h2 hm0 u
  have hcorr : Tendsto
      (fun α : ℝ ↦
        let q := μ.geometricQuantile (α • u₀)
        (α / 2) * ‖‖q‖ • (q - ‖q‖ • u₀)‖ ^ 2 * ‖q‖⁻¹ ^ 2)
      (𝓝[<] 1) (𝓝 0) := by
    simpa using (((tendsto_nhdsWithin_iff.mp tendsto_id).1.div_const 2).mul
      ((hdir.norm).pow 2)).mul ((tendsto_inv_atTop_zero.comp hnorm_nhds).pow 2)
  have hsub := hstep_inner.sub hcorr; rw [sub_zero] at hsub
  refine hsub.congr' ?_
  filter_upwards [tendsto_atTop.mp hnorm_nhds 1] with α hr1
  dsimp only; set q := μ.geometricQuantile (α • u₀); set r := ‖q‖; set w := spatialSign q
  have hr_pos : 0 < r := by linarith
  have hw_norm : ‖w‖ = 1 := norm_spatialSign_of_ne_zero (norm_ne_zero_iff.mp hr_pos.ne')
  have hdiff_sq : ‖r • (q - r • u₀)‖ ^ 2 * r⁻¹ ^ 2 = 2 * r ^ 2 * (1 - ⟪w, u₀⟫_ℝ) := by
    rw [norm_smul, Real.norm_of_nonneg hr_pos.le, mul_pow,
      show r ^ 2 * ‖q - r • u₀‖ ^ 2 * r⁻¹ ^ 2 = ‖q - r • u₀‖ ^ 2 by field_simp [hr_pos.ne']]
    conv_lhs => rw [← norm_smul_spatialSign_of_ne_zero (norm_ne_zero_iff.mp hr_pos.ne')]
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg hr_pos.le, mul_pow, norm_sub_sq_real,
      hw_norm, hu₀]; ring
  rw [mul_assoc (α / 2), hdiff_sq]; ring

/-- **Girard–Stupfler (2017, Theorem 2.2) first-order radial asymptotic rate**:
for any singleton-null probability measure `μ` on `EuclideanSpace ℝ ι` not supported on any line
and having a finite second moment,
`‖μ.geometricQuantile (α • u)‖ ^ 2 * (1 - α) → (1 / 2) * (tr(Σ) - ⟪Σ u, u⟫)` as `α → 1⁻`. -/
theorem tendsto_norm_sq_mul_one_sub_geometricQuantile
    {ι : Type*} [Fintype ι] [DecidableEq ι] {μ : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure μ] [NullSingletonClass μ] (hμ : μ.NotSupportedOnLine)
    (h2 : MemLp id 2 μ) (u : Metric.sphere (0 : EuclideanSpace ℝ ι) 1) :
    Tendsto (fun α : ℝ ↦ ‖μ.geometricQuantile (α • (u : EuclideanSpace ℝ ι))‖ ^ 2 * (1 - α))
      (𝓝[<] 1)
      (𝓝 ((1 / 2) * (Matrix.trace (TauCeti.covMatrix μ) -
        ⟪(TauCeti.covMatrix μ).toEuclideanLin (u : EuclideanSpace ℝ ι),
          (u : EuclideanSpace ℝ ι)⟫_ℝ))) := by
  let E := EuclideanSpace ℝ ι; let u₀ : E := (u : E)
  have hu₀ : ‖u₀‖ = 1 := mem_sphere_zero_iff_norm.mp u.2; have : Nontrivial E := hμ.nontrivial
  let m : E := ∫ x, x ∂μ; let μ₀ : Measure E := μ.map (fun x ↦ x - m)
  have hμ₀_prob : IsProbabilityMeasure μ₀ := isProbabilityMeasure_map_sub μ m
  have hμ₀_null : NullSingletonClass μ₀ := nullSingletonClass_map_sub μ m
  have hμ₀_line : μ₀.NotSupportedOnLine := notSupportedOnLine_map_sub hμ m
  have hcent := tendsto_norm_sq_mul_one_sub_of_integral_eq_zero
    hμ₀_line (memLp_map_sub h2 m) (integral_map_sub_self μ (h2.integrable one_le_two)) u
  rw [covMatrix_map_sub_const μ h2 m] at hcent
  have hnorm0 := μ₀.tendsto_norm_geometricQuantile_nhdsLT_one hμ₀_line u
  have hprod := ((tendsto_norm_ratio_map_sub hμ m u).pow 2).mul hcent
  rw [one_pow, one_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [tendsto_atTop.mp hnorm0 1] with α hr1
  set r0 := ‖μ₀.geometricQuantile (α • u₀)‖
  rw [div_pow]
  field_simp [show r0 ≠ 0 by linarith]

end SecondMoment

end MeasureTheory.Measure
