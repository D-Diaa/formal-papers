module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.Normed.Lp.WithLp
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.Semicontinuity.Basic
public import TauCeti.Probability.Process.EmpiricalMeasure

import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Basic.Real.Pointwise
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.ProperSpace
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Measure.Portmanteau
import TauCeti.Topology.Semicontinuity.CompactInfimum

/-!
# Tukey Halfspace Depth, Empirical Geometry, and Uniform Consistency

This module develops population and empirical Tukey (halfspace) depth on finite-dimensional real
inner product spaces `E`:

1. **Population and empirical Tukey depth (`ProbabilityTheory.tukeyDepth`)**:
   the infimum over unit directions `v ∈ Metric.sphere (0 : E) 1` of the closed halfspace mass
   `(μ {z : E | 0 ≤ ⟪(v : E), z - u⟫}).toReal`, with nonnegativity, total-mass bound, and the
   `1 / 2` bound for probability measures absolutely continuous with respect to a Haar measure.
2. **Attainment of minimal halfspaces**: joint continuity and compact attainment
   (`ProbabilityTheory.exists_sphere_tukeyDepth_eq_of_ac`) in the absolutely continuous regime,
   and finite-valued attainment (`ProbabilityTheory.exists_sphere_tukeyDepth_eq_empirical`) plus
   explicit cardinality formulas (`ProbabilityTheory.tukeyDepth_empiricalMeasure_eq`) for empirical
   measures `TauCeti.Probability.empiricalMeasureOfFintype x`.
3. **Empirical lower Tukey depth and hyperplane multiplicity**:
   `ProbabilityTheory.lowerTukeyDepth`, its strict-halfspace dual representation
   (`ProbabilityTheory.lowerTukeyDepth_eq_one_div_add_sInf_strict`), the maximal hyperplane
   multiplicity `ProbabilityTheory.maxHyperplaneCount`, the general-position predicate
   `ProbabilityTheory.InGeneralPosition`, and the sandwich inequalities relating `tukeyDepth` and
   `lowerTukeyDepth`.
4. **Geometry of positive depth and depth regions**:
   `ProbabilityTheory.setOf_tukeyDepth_pos_subset_interior_convexHull_support`, convexity and
   closedness of superlevel sets, upper semicontinuity, compactness of positive-level depth regions
   (`ProbabilityTheory.isCompact_tukeyDepth_ge`), continuity
   (`ProbabilityTheory.continuous_tukeyDepth_of_ac`), and vanishing at infinity.
5. **Uniform consistency under weak convergence**:
   uniform convergence over all closed halfspaces and all basepoints
   (`ProbabilityTheory.tendsto_iSup_abs_tukeyDepth_sub_zero`), and convergence of maximal empirical
   depth to `1 / 2` (`ProbabilityTheory.tendsto_iSup_tukeyDepth_eq_half`).
6. **Concrete non-degenerate witnesses**:
   a `Fin 4` general-position diamond configuration and a normalized centrally symmetric uniform
   ball measure on `EuclideanSpace ℝ (Fin 2)` realizing Tukey depth `1 / 2`.

## Main declarations

- `ProbabilityTheory.tukeyDepth`, `ProbabilityTheory.tukeyDepth_def`,
  `ProbabilityTheory.tukeyDepth_eq_iInf`, `ProbabilityTheory.tukeyDepth_nonneg`,
  `ProbabilityTheory.tukeyDepth_le_one`, `ProbabilityTheory.tukeyDepth_le_half_of_ac`.
- `ProbabilityTheory.exists_sphere_tukeyDepth_eq_of_ac`,
  `ProbabilityTheory.exists_sphere_tukeyDepth_eq_empirical`,
  `ProbabilityTheory.tukeyDepth_empiricalMeasure_eq`.
- `ProbabilityTheory.lowerTukeyDepth`,
  `ProbabilityTheory.lowerTukeyDepth_eq_one_div_add_sInf_strict`,
  `ProbabilityTheory.maxHyperplaneCount`,
  `ProbabilityTheory.tukeyDepth_sub_maxHyperplaneCount_le_lowerTukeyDepth_sub`,
  `ProbabilityTheory.tukeyDepth_sub_maxHyperplaneCount_sub_one_le_lowerTukeyDepth`,
  `ProbabilityTheory.InGeneralPosition`,
  `ProbabilityTheory.InGeneralPosition.maxHyperplaneCount_le`.
- `ProbabilityTheory.setOf_tukeyDepth_pos_subset_interior_convexHull_support`,
  `ProbabilityTheory.convex_setOf_tukeyDepth_ge`,
  `ProbabilityTheory.upperSemicontinuous_tukeyDepth`,
  `ProbabilityTheory.isClosed_setOf_tukeyDepth_ge`, `ProbabilityTheory.isCompact_tukeyDepth_ge`,
  `ProbabilityTheory.continuous_tukeyDepth_of_ac`, `ProbabilityTheory.tendsto_tukeyDepth_cocompact`.
- `ProbabilityTheory.tendsto_iSup_abs_tukeyDepth_sub_zero`,
  `ProbabilityTheory.tendsto_iSup_tukeyDepth_eq_half`.
- `ProbabilityTheory.exists_fin2_diamond_generalPosition_witness`,
  `ProbabilityTheory.exists_fin2_ac_tukeyDepth_half_witness`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Module Set
open scoped ENNReal NNReal Pointwise RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### 1. Definition and Basic Bounds of Tukey Depth -/

section Basic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]

/-- **Tukey (halfspace) depth** of a point `u : E` with respect to a measure `μ` on a real inner
product space `E`: the infimum of `(μ {z : E | 0 ≤ ⟪(v : E), z - u⟫}).toReal` as `v` ranges over
the unit sphere `Metric.sphere (0 : E) 1`. -/
def tukeyDepth (μ : Measure E) (u : E) : ℝ :=
  sInf ((fun v : Metric.sphere (0 : E) 1 ↦
    (μ {z : E | 0 ≤ ⟪(v : E), z - u⟫}).toReal) '' Set.univ)

/-- Unfolding lemma for `tukeyDepth`. -/
theorem tukeyDepth_def (μ : Measure E) (u : E) :
    tukeyDepth μ u =
      sInf ((fun v : Metric.sphere (0 : E) 1 ↦
        (μ {z : E | 0 ≤ ⟪(v : E), z - u⟫}).toReal) '' Set.univ) :=
  rfl

/-- Indexed-infimum characterization of `tukeyDepth` over `Metric.sphere (0 : E) 1`. -/
theorem tukeyDepth_eq_iInf (μ : Measure E) (u : E) :
    tukeyDepth μ u =
      ⨅ v : Metric.sphere (0 : E) 1, (μ {z : E | 0 ≤ ⟪(v : E), z - u⟫}).toReal := by
  rw [tukeyDepth_def, Set.image_univ]; rfl

/-- Unbundled unit-sphere set-infimum form of `tukeyDepth`. -/
theorem tukeyDepth_eq_sInf_sphere (μ : Measure E) (u : E) :
    tukeyDepth μ u =
      sInf ((fun v : E ↦ (μ {z : E | 0 ≤ ⟪v, z - u⟫}).toReal) '' Metric.sphere (0 : E) 1) := by
  rw [tukeyDepth_def]; congr 1; ext y; simp

private lemma bddBelow_range_halfspace (μ : Measure E) (u : E) :
    BddBelow (Set.range fun v : Metric.sphere (0 : E) 1 ↦
      (μ {z : E | 0 ≤ ⟪(v : E), z - u⟫}).toReal) :=
  ⟨0, Set.forall_mem_range.2 fun _ ↦ ENNReal.toReal_nonneg⟩

/-- Tukey depth is always nonnegative. -/
theorem tukeyDepth_nonneg (μ : Measure E) (u : E) : 0 ≤ tukeyDepth μ u :=
  Real.sInf_nonneg <| Set.forall_mem_image.2 fun _ _ ↦ ENNReal.toReal_nonneg

/-- Tukey depth is bounded above by the mass of every closed halfspace through `u`. -/
theorem tukeyDepth_le_measureReal (μ : Measure E) (u : E) (v : Metric.sphere (0 : E) 1) :
    tukeyDepth μ u ≤ (μ {z : E | 0 ≤ ⟪(v : E), z - u⟫}).toReal :=
  tukeyDepth_eq_iInf μ u ▸ ciInf_le (bddBelow_range_halfspace μ u) v

/-- Lower-bound characterization of `tukeyDepth` in a nontrivial real inner product space. -/
theorem le_tukeyDepth_iff [Nontrivial E] (μ : Measure E) (u : E) {c : ℝ} :
    c ≤ tukeyDepth μ u ↔
      ∀ v : Metric.sphere (0 : E) 1, c ≤ (μ {z : E | 0 ≤ ⟪(v : E), z - u⟫}).toReal := by
  have hne : Nonempty (Metric.sphere (0 : E) 1) :=
    (NormedSpace.sphere_nonempty.mpr zero_le_one).coe_sort
  rw [tukeyDepth_eq_iInf, le_ciInf_iff (bddBelow_range_halfspace μ u)]

private lemma tukeyDepth_eq_zero_of_subsingleton [Subsingleton E] (μ : Measure E) (u : E) :
    tukeyDepth μ u = 0 := by
  have hempty : (Metric.sphere (0 : E) 1 : Set E) = ∅ := by
    ext v; simp only [Metric.mem_sphere, dist_eq_norm, Set.mem_empty_iff_false, iff_false]
    rw [Subsingleton.elim v 0, sub_zero, norm_zero]; exact zero_ne_one
  rw [tukeyDepth_eq_sInf_sphere, hempty, Set.image_empty, Real.sInf_empty]

/-- For a finite measure, Tukey depth is bounded above by the total mass `(μ Set.univ).toReal`. -/
theorem tukeyDepth_le_univ (μ : Measure E) [IsFiniteMeasure μ] (u : E) :
    tukeyDepth μ u ≤ (μ Set.univ).toReal := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · rw [tukeyDepth_eq_zero_of_subsingleton]; exact ENNReal.toReal_nonneg
  · obtain ⟨v, hv⟩ := NormedSpace.sphere_nonempty (E := E) (x := 0) (r := 1) |>.mpr zero_le_one
    exact (tukeyDepth_le_measureReal μ u ⟨v, hv⟩).trans
      (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono (Set.subset_univ _)))

/-- For a probability measure, Tukey depth is at most `1`. -/
theorem tukeyDepth_le_one (μ : Measure E) [IsProbabilityMeasure μ] (u : E) :
    tukeyDepth μ u ≤ 1 := by
  simpa using tukeyDepth_le_univ μ u

omit [MeasurableSpace E] in
private lemma halfspace_inter_neg (v u : E) :
    {z : E | 0 ≤ ⟪v, z - u⟫} ∩ {z : E | 0 ≤ ⟪-v, z - u⟫} = {z : E | ⟪z, v⟫ = ⟪u, v⟫} := by
  ext z; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, inner_neg_left, Left.nonneg_neg_iff]
  constructor
  · rintro ⟨h1, h2⟩
    have h0 : ⟪v, z - u⟫ = 0 := le_antisymm h2 h1
    rw [inner_sub_right, sub_eq_zero] at h0
    rw [real_inner_comm, h0, real_inner_comm]
  · intro h
    have h0 : ⟪v, z - u⟫ = 0 := by
      rw [inner_sub_right, sub_eq_zero, real_inner_comm, h, real_inner_comm]
    exact ⟨h0.ge, h0.le⟩

omit [MeasurableSpace E] in
private lemma halfspace_union_neg (v u : E) :
    {z : E | 0 ≤ ⟪v, z - u⟫} ∪ {z : E | 0 ≤ ⟪-v, z - u⟫} = Set.univ := by
  ext z; simp only [Set.mem_union, Set.mem_ofPred_eq, inner_neg_left, Left.nonneg_neg_iff,
    Set.mem_univ, iff_true]; exact le_total 0 ⟪v, z - u⟫

private lemma measurableSet_halfspace [OpensMeasurableSpace E] (v u : E) :
    MeasurableSet {z : E | 0 ≤ ⟪v, z - u⟫} :=
  (isClosed_le continuous_const
    (continuous_const.inner (continuous_id.sub continuous_const))).measurableSet

/-- **Half-mass upper bound for absolutely continuous distributions.** If `μ` is a probability
measure on a finite-dimensional real inner product space `E` that is absolutely continuous with
respect to an additive Haar measure `ρ`, then every hyperplane `{z | ⟪v, z - u⟫ = 0}` is `μ`-null
and hence `tukeyDepth μ u ≤ 1 / 2` for every `u : E`. -/
theorem tukeyDepth_le_half_of_ac [FiniteDimensional ℝ E] [BorelSpace E]
    {μ ρ : Measure E} [IsProbabilityMeasure μ] [ρ.IsAddHaarMeasure] (hμ : μ ≪ ρ) (u : E) :
    tukeyDepth μ u ≤ 1 / 2 := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · rw [tukeyDepth_eq_zero_of_subsingleton]; norm_num
  · obtain ⟨v, hv⟩ := NormedSpace.sphere_nonempty (E := E) (x := 0) (r := 1) |>.mpr zero_le_one
    have hv_ne : v ≠ 0 := fun h0 ↦ by
      simp only [Metric.mem_sphere, dist_zero_right, h0, norm_zero] at hv; exact zero_ne_one hv
    have hv_neg : -v ∈ Metric.sphere (0 : E) 1 := by
      simpa [Metric.mem_sphere, dist_zero_right, norm_neg] using hv
    let H₁ : Set E := {z : E | 0 ≤ ⟪v, z - u⟫}; let H₂ : Set E := {z : E | 0 ≤ ⟪-v, z - u⟫}
    have hinter_null : μ (H₁ ∩ H₂) = 0 := by
      rw [halfspace_inter_neg]; exact hμ (Measure.addHaar_setOf_inner_eq ρ hv_ne ⟪u, v⟫)
    have hadd : (μ H₁).toReal + (μ H₂).toReal = 1 := by
      have h := measureReal_union_add_inter (μ := μ) (s := H₁) (t := H₂)
        (measurableSet_halfspace (-v) u)
      rw [halfspace_union_neg, probReal_univ, measureReal_def, hinter_null,
        ENNReal.toReal_zero, add_zero] at h
      change 1 = (μ H₁).toReal + (μ H₂).toReal at h; exact h.symm
    linarith [tukeyDepth_le_measureReal μ u ⟨v, hv⟩, tukeyDepth_le_measureReal μ u ⟨-v, hv_neg⟩]

/-- Translation invariance of Tukey depth under pushforward by `(· + a)`. -/
theorem tukeyDepth_map_add [BorelSpace E] (μ : Measure E) (u a : E) :
    tukeyDepth (μ.map (· + a)) (u + a) = tukeyDepth μ u := by
  have hmass (v : Metric.sphere (0 : E) 1) :
      ((μ.map (· + a)) {z : E | 0 ≤ ⟪(v : E), z - (u + a)⟫}).toReal =
        (μ {z : E | 0 ≤ ⟪(v : E), z - u⟫}).toReal := by
    rw [Measure.map_apply (measurable_add_const a) (measurableSet_halfspace (v : E) (u + a))]
    congr 2; ext z; simp [add_sub_add_right_eq_sub]
  simp_rw [tukeyDepth_def, hmass]

/-- Orthogonal/isometric invariance of Tukey depth under pushforward by a linear isometry
equivalence `T : E ≃ₗᵢ[ℝ] E`. -/
theorem tukeyDepth_map_linearIsometryEquiv [BorelSpace E] (μ : Measure E)
    (T : E ≃ₗᵢ[ℝ] E) (u : E) :
    tukeyDepth (μ.map T) (T u) = tukeyDepth μ u := by
  rw [tukeyDepth_def, tukeyDepth_def]; congr 1; ext y
  simp only [Set.mem_image, Set.mem_univ, true_and]; constructor
  · rintro ⟨v, rfl⟩
    have hv' : T.symm (v : E) ∈ Metric.sphere (0 : E) 1 := by
      have hv := v.2; simp only [Metric.mem_sphere, dist_zero_right] at hv ⊢
      rwa [T.symm.norm_map]
    refine ⟨⟨T.symm (v : E), hv'⟩, ?_⟩
    rw [Measure.map_apply T.continuous.measurable (measurableSet_halfspace (v : E) (T u))]
    congr 2; ext z; simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    rw [← T.inner_map_map (T.symm (v : E)) (z - u), T.apply_symm_apply, T.map_sub]
  · rintro ⟨v, rfl⟩
    have hv' : T (v : E) ∈ Metric.sphere (0 : E) 1 := by
      have hv := v.2; simp only [Metric.mem_sphere, dist_zero_right] at hv ⊢
      rwa [T.norm_map]
    refine ⟨⟨T (v : E), hv'⟩, ?_⟩
    rw [Measure.map_apply T.continuous.measurable (measurableSet_halfspace (T (v : E)) (T u))]
    congr 2; ext z; simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    rw [← T.map_sub, T.inner_map_map]

end Basic

/-! ### 2. Attainment of the Minimal Halfspace Direction -/

section Attainment

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]

/-- Joint continuity of `(u, v) ↦ (μ {z : E | 0 ≤ ⟪v, z - u⟫}).toReal` at every `(u₀, v₀)` with
`v₀ ≠ 0` when `μ` is finite and absolutely continuous with respect to an additive Haar measure `ρ`.
-/
theorem continuousAt_measureReal_halfspace_of_ac [FiniteDimensional ℝ E] [BorelSpace E]
    {μ ρ : Measure E} [IsFiniteMeasure μ] [ρ.IsAddHaarMeasure] (hμ : μ ≪ ρ)
    (u₀ : E) {v₀ : E} (hv₀ : v₀ ≠ 0) :
    ContinuousAt (fun p : E × E ↦ (μ {z : E | 0 ≤ ⟪p.2, z - p.1⟫}).toReal) (u₀, v₀) := by
  let F : E × E → E → ℝ :=
    fun p z ↦ Set.indicator {z : E | 0 ≤ ⟪p.2, z - p.1⟫} (1 : E → ℝ) z
  have hF_meas : ∀ᶠ p in 𝓝 (u₀, v₀), AEStronglyMeasurable (F p) μ := Eventually.of_forall fun p ↦
    (stronglyMeasurable_const.indicator (measurableSet_halfspace p.2 p.1)).aestronglyMeasurable
  have hF_bound : ∀ᶠ p in 𝓝 (u₀, v₀), ∀ᵐ z ∂μ, ‖F p z‖ ≤ (1 : ℝ) := Eventually.of_forall fun p ↦
    Eventually.of_forall fun z ↦ (norm_indicator_le_norm_self _ _).trans (by norm_num)
  have hnull : μ {z : E | ⟪v₀, z - u₀⟫ = 0} = 0 := by
    rw [show {z : E | ⟪v₀, z - u₀⟫ = 0} = {z : E | ⟪z, v₀⟫ = ⟪u₀, v₀⟫} by
      ext z; simp [inner_sub_right, sub_eq_zero, real_inner_comm]]
    exact hμ (Measure.addHaar_setOf_inner_eq ρ hv₀ ⟪u₀, v₀⟫)
  have hae : ∀ᵐ z ∂μ, ⟪v₀, z - u₀⟫ ≠ 0 := by simpa [ae_iff] using hnull
  have hlim : ∀ᵐ z ∂μ, Tendsto (fun p ↦ F p z) (𝓝 (u₀, v₀)) (𝓝 (F (u₀, v₀) z)) := by
    filter_upwards [hae] with z hz
    have hcont : ContinuousAt (fun p : E × E ↦ ⟪p.2, z - p.1⟫) (u₀, v₀) :=
      (continuous_snd.inner (continuous_const.sub continuous_fst)).continuousAt
    rcases lt_or_gt_of_ne hz with hz_neg | hz_pos
    · have hev : ∀ᶠ p in 𝓝 (u₀, v₀), F p z = 0 := by
        filter_upwards [hcont.eventually (gt_mem_nhds hz_neg)] with p hp; simp [F, not_le.mpr hp]
      rw [show F (u₀, v₀) z = 0 by simp [F, not_le.mpr hz_neg]]
      exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
    · have hev : ∀ᶠ p in 𝓝 (u₀, v₀), F p z = 1 := by
        filter_upwards [hcont.eventually (lt_mem_nhds hz_pos)] with p hp; simp [F, hp.le]
      rw [show F (u₀, v₀) z = 1 by simp [F, hz_pos.le]]
      exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  have htend := tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    hF_meas hF_bound (integrable_const 1) hlim
  have hint (p : E × E) : ∫ z, F p z ∂μ = (μ {z : E | 0 ≤ ⟪p.2, z - p.1⟫}).toReal := by
    change ∫ z, {z : E | 0 ≤ ⟪p.2, z - p.1⟫}.indicator (1 : E → ℝ) z ∂μ = _
    rw [integral_indicator_one (measurableSet_halfspace p.2 p.1), Measure.real]
  change Tendsto (fun p : E × E ↦ (μ {z : E | 0 ≤ ⟪p.2, z - p.1⟫}).toReal)
    (𝓝 (u₀, v₀)) (𝓝 (μ {z : E | 0 ≤ ⟪v₀, z - u₀⟫}).toReal)
  simpa only [hint] using htend

/-- Joint continuity of `(v, u) ↦ (μ {z : E | 0 ≤ ⟪(v : E), z - u⟫}).toReal` on
`Metric.sphere (0 : E) 1 × E` when `μ ≪ ρ`. -/
theorem continuous_measureReal_halfspace_sphere_prod_of_ac [FiniteDimensional ℝ E] [BorelSpace E]
    {μ ρ : Measure E} [IsFiniteMeasure μ] [ρ.IsAddHaarMeasure] (hμ : μ ≪ ρ) :
    Continuous (fun p : Metric.sphere (0 : E) 1 × E ↦
      (μ {z : E | 0 ≤ ⟪(p.1 : E), z - p.2⟫}).toReal) := by
  rw [continuous_iff_continuousAt]; rintro ⟨v, u⟩
  have hv_ne : (v : E) ≠ 0 := fun h0 ↦ by
    have hv := v.2; simp only [Metric.mem_sphere, dist_zero_right, h0, norm_zero] at hv
    exact zero_ne_one hv
  have h1 := continuousAt_measureReal_halfspace_of_ac hμ u hv_ne
  have h2 : Continuous (fun p : Metric.sphere (0 : E) 1 × E ↦ (p.2, (p.1 : E))) :=
    Continuous.prodMk continuous_snd (continuous_subtype_val.comp continuous_fst)
  exact h1.comp_of_eq h2.continuousAt rfl

/-- Continuity of `v ↦ (μ {z : E | 0 ≤ ⟪(v : E), z - u⟫}).toReal` on `Metric.sphere (0 : E) 1`
when `μ ≪ ρ`. -/
theorem continuous_measureReal_halfspace_sphere_of_ac [FiniteDimensional ℝ E] [BorelSpace E]
    {μ ρ : Measure E} [IsFiniteMeasure μ] [ρ.IsAddHaarMeasure] (hμ : μ ≪ ρ) (u : E) :
    Continuous (fun v : Metric.sphere (0 : E) 1 ↦
      (μ {z : E | 0 ≤ ⟪(v : E), z - u⟫}).toReal) :=
  (continuous_measureReal_halfspace_sphere_prod_of_ac hμ).comp (Continuous.prodMk_left u)

/-- **Attainment of minimal halfspace in the absolutely continuous regime.** When `μ` is finite and
absolutely continuous with respect to an additive Haar measure `ρ`, the Tukey depth at any `u : E`
is attained at some unit vector `v : Metric.sphere (0 : E) 1`. -/
theorem exists_sphere_tukeyDepth_eq_of_ac [FiniteDimensional ℝ E] [Nontrivial E] [BorelSpace E]
    {μ ρ : Measure E} [IsFiniteMeasure μ] [ρ.IsAddHaarMeasure] (hμ : μ ≪ ρ) (u : E) :
    ∃ v : Metric.sphere (0 : E) 1,
      tukeyDepth μ u = (μ {z : E | 0 ≤ ⟪(v : E), z - u⟫}).toReal := by
  have hcomp : IsCompact (Metric.sphere (0 : E) 1) := isCompact_sphere 0 1
  have hne : (Metric.sphere (0 : E) 1).Nonempty := NormedSpace.sphere_nonempty.mpr zero_le_one
  have hcont : ContinuousOn (fun v : E ↦ (μ {z : E | 0 ≤ ⟪v, z - u⟫}).toReal)
      (Metric.sphere (0 : E) 1) := fun v hv ↦ by
    have hv_ne : v ≠ 0 := fun h0 ↦ by
      simp only [Metric.mem_sphere, dist_zero_right, h0, norm_zero] at hv; exact zero_ne_one hv
    have h1 := continuousAt_measureReal_halfspace_of_ac hμ u hv_ne
    have h2 : Continuous (fun w : E ↦ (u, w)) := Continuous.prodMk continuous_const continuous_id
    exact (h1.comp_of_eq h2.continuousAt rfl).continuousWithinAt
  obtain ⟨v, hv, hmin⟩ := hcomp.exists_isMinOn hne hcont
  refine ⟨⟨v, hv⟩, ?_⟩
  rw [tukeyDepth_eq_sInf_sphere]
  exact le_antisymm
    (csInf_le ⟨0, Set.forall_mem_image.2 fun _ _ ↦ ENNReal.toReal_nonneg⟩
      (Set.mem_image_of_mem _ hv))
    (le_csInf (hne.image _) fun _ ⟨_, hw, hy⟩ ↦ hy ▸ hmin hw)

/-- Real-valued halfspace mass of an empirical measure
`TauCeti.Probability.empiricalMeasureOfFintype`. -/
theorem measureReal_empiricalMeasureOfFintype_halfspace [BorelSpace E]
    {κ : Type*} [Fintype κ] [Nonempty κ] (x : κ → E) (v u : E) :
    ((TauCeti.Probability.empiricalMeasureOfFintype x : Measure E)
        {z : E | 0 ≤ ⟪v, z - u⟫}).toReal =
      ((Finset.univ.filter (fun i ↦ 0 ≤ ⟪v, x i - u⟫)).card : ℝ) / (Fintype.card κ : ℝ) := by
  let s : Set E := {z : E | 0 ≤ ⟪v, z - u⟫}
  rw [TauCeti.Probability.empiricalMeasureOfFintype_apply (measurableSet_halfspace v u),
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_sum]
  · have hsum : ∑ i : κ, (s.indicator (1 : E → ℝ≥0∞) (x i)).toReal =
        ((Finset.univ.filter (fun i ↦ 0 ≤ ⟪v, x i - u⟫)).card : ℝ) := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : 0 ≤ ⟪v, x i - u⟫ <;> simp [s, hi]
    rw [hsum, inv_mul_eq_div]
  · intro i _; rw [Set.indicator_apply]; split_ifs <;> simp

/-- Explicit formula for the Tukey depth of a general nonempty finite empirical measure. -/
theorem tukeyDepth_empiricalMeasureOfFintype_eq [BorelSpace E]
    {κ : Type*} [Fintype κ] [Nonempty κ] (x : κ → E) (u : E) :
    tukeyDepth (TauCeti.Probability.empiricalMeasureOfFintype x : Measure E) u =
      sInf ((fun v : Metric.sphere (0 : E) 1 ↦
        ((Finset.univ.filter (fun i ↦ 0 ≤ ⟪(v : E), x i - u⟫)).card : ℝ) /
          (Fintype.card κ : ℝ)) '' Set.univ) := by
  rw [tukeyDepth_def]; congr 2; ext v
  exact measureReal_empiricalMeasureOfFintype_halfspace x v u

/-- Explicit cardinality-ratio formula for the empirical Tukey depth of `x : Fin n → E`. -/
theorem tukeyDepth_empiricalMeasure_eq [BorelSpace E]
    {n : ℕ} [NeZero n] (x : Fin n → E) (u : E) :
    tukeyDepth (TauCeti.Probability.empiricalMeasureOfFintype x : Measure E) u =
      sInf ((fun v : Metric.sphere (0 : E) 1 ↦
        ((Finset.univ.filter (fun i ↦ 0 ≤ ⟪(v : E), x i - u⟫)).card : ℝ) / n) '' Set.univ) := by
  simpa [Fintype.card_fin] using tukeyDepth_empiricalMeasureOfFintype_eq x u

/-- Factored `(n : ℝ)⁻¹ * sInf ...` formula for the empirical Tukey depth of `x : Fin n → E`. -/
theorem tukeyDepth_empiricalMeasure_eq_inv_mul [BorelSpace E]
    {n : ℕ} [NeZero n] (x : Fin n → E) (u : E) :
    tukeyDepth (TauCeti.Probability.empiricalMeasureOfFintype x : Measure E) u =
      (n : ℝ)⁻¹ * sInf ((fun v : Metric.sphere (0 : E) 1 ↦
        ((Finset.univ.filter (fun i ↦ 0 ≤ ⟪(v : E), x i - u⟫)).card : ℝ)) '' Set.univ) := by
  rw [tukeyDepth_empiricalMeasure_eq]
  have h_eq : (fun v : Metric.sphere (0 : E) 1 ↦
        ((Finset.univ.filter (fun i ↦ 0 ≤ ⟪(v : E), x i - u⟫)).card : ℝ) / n) '' Set.univ =
      ((n : ℝ)⁻¹ • ((fun v : Metric.sphere (0 : E) 1 ↦
        ((Finset.univ.filter (fun i ↦ 0 ≤ ⟪(v : E), x i - u⟫)).card : ℝ)) '' Set.univ)) := by
    ext y
    simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_smul_set, smul_eq_mul,
      exists_exists_eq_and, div_eq_inv_mul]
  rw [h_eq, Real.sInf_smul_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg n)), smul_eq_mul]

/-- **Attainment of minimal halfspace for empirical measures.** Because the normalized halfspace
counts take values in the finite set `{k / n | k ≤ n}`, the empirical Tukey depth is always attained
at some unit direction `v : Metric.sphere (0 : E) 1`. -/
theorem exists_sphere_tukeyDepth_eq_empirical [Nontrivial E] [BorelSpace E]
    {n : ℕ} [NeZero n] (x : Fin n → E) (u : E) :
    ∃ v : Metric.sphere (0 : E) 1,
      tukeyDepth (TauCeti.Probability.empiricalMeasureOfFintype x : Measure E) u =
        ((TauCeti.Probability.empiricalMeasureOfFintype x : Measure E)
          {z : E | 0 ≤ ⟪(v : E), z - u⟫}).toReal := by
  let f : Metric.sphere (0 : E) 1 → ℝ :=
    fun v ↦ ((Finset.univ.filter (fun i ↦ 0 ≤ ⟪(v : E), x i - u⟫)).card : ℝ) / n
  let S : Set ℝ := f '' Set.univ
  have hS_sub : S ⊆ (fun k : ℕ ↦ (k : ℝ) / n) '' Set.Iic n := by
    rintro y ⟨v, -, rfl⟩
    exact ⟨(Finset.univ.filter (fun i ↦ 0 ≤ ⟪(v : E), x i - u⟫)).card,
      (Finset.card_filter_le _ _).trans_eq (by simp), rfl⟩
  have hS_fin : S.Finite := ((Set.finite_Iic n).image _).subset hS_sub
  have hS_ne : S.Nonempty := by
    obtain ⟨v, hv⟩ := NormedSpace.sphere_nonempty (E := E) (x := 0) (r := 1) |>.mpr zero_le_one
    exact ⟨f ⟨v, hv⟩, ⟨⟨v, hv⟩, Set.mem_univ _, rfl⟩⟩
  obtain ⟨v, -, hv_eq⟩ := hS_fin.isClosed.csInf_mem hS_ne hS_fin.bddBelow
  refine ⟨v, ?_⟩
  rw [tukeyDepth_empiricalMeasure_eq, ← hv_eq, measureReal_empiricalMeasureOfFintype_halfspace,
    Fintype.card_fin]

end Attainment

/-! ### 3. Empirical Lower Tukey Depth and Hyperplane Multiplicity -/

section EmpiricalLowerDepth

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Empirical lower Tukey depth** of `u : E` with respect to a sample `x : Fin n → E`, defined as
`(n + 1) / n - sup_{v ∈ S} #{i | 0 ≤ ⟪v, x_i - u⟫} / n` for `n ≥ 1`, and guarded by `0` at
`n = 0`. -/
def lowerTukeyDepth {n : ℕ} (x : Fin n → E) (u : E) : ℝ :=
  if n = 0 then 0
  else ((n + 1 : ℝ) / n) -
    sSup ((fun v : Metric.sphere (0 : E) 1 ↦
      ((Finset.univ.filter (fun i ↦ 0 ≤ ⟪(v : E), x i - u⟫)).card : ℝ) / n) '' Set.univ)

/-- Unfolding lemma for `lowerTukeyDepth`. -/
theorem lowerTukeyDepth_def {n : ℕ} (x : Fin n → E) (u : E) :
    lowerTukeyDepth x u =
      if n = 0 then 0
      else ((n + 1 : ℝ) / n) -
        sSup ((fun v : Metric.sphere (0 : E) 1 ↦
          ((Finset.univ.filter (fun i ↦ 0 ≤ ⟪(v : E), x i - u⟫)).card : ℝ) / n) '' Set.univ) :=
  rfl

/-- At `n = 0`, `lowerTukeyDepth` evaluates to `0`. -/
@[simp, grind =]
theorem lowerTukeyDepth_zero (x : Fin 0 → E) (u : E) : lowerTukeyDepth x u = 0 := by
  simp [lowerTukeyDepth]

/-- Unfolding lemma for `lowerTukeyDepth` when `n ≠ 0`. -/
theorem lowerTukeyDepth_of_ne_zero {n : ℕ} (hn : n ≠ 0) (x : Fin n → E) (u : E) :
    lowerTukeyDepth x u =
      ((n + 1 : ℝ) / n) -
        sSup ((fun v : Metric.sphere (0 : E) 1 ↦
          ((Finset.univ.filter (fun i ↦ 0 ≤ ⟪(v : E), x i - u⟫)).card : ℝ) / n) '' Set.univ) := by
  simp [lowerTukeyDepth, hn]

/-- **Strict-halfspace dual representation of empirical lower Tukey depth.** For `n ≥ 1` on a
nontrivial space, `lowerTukeyDepth x u` equals `(n : ℝ)⁻¹` plus the infimum over the unit sphere of
the strict open-halfspace fraction `#{i | 0 < ⟪v, x_i - u⟫} / n`. -/
theorem lowerTukeyDepth_eq_one_div_add_sInf_strict [Nontrivial E] {n : ℕ} (hn : 0 < n)
    (x : Fin n → E) (u : E) :
    lowerTukeyDepth x u =
      (n : ℝ)⁻¹ +
        sInf ((fun v : Metric.sphere (0 : E) 1 ↦
          ((Finset.univ.filter (fun i ↦ 0 < ⟪(v : E), x i - u⟫)).card : ℝ) / n) '' Set.univ) := by
  let fLe : Metric.sphere (0 : E) 1 → ℝ :=
    fun v ↦ ((Finset.univ.filter (fun i ↦ 0 ≤ ⟪(v : E), x i - u⟫)).card : ℝ) / n
  let fLt : Metric.sphere (0 : E) 1 → ℝ :=
    fun v ↦ ((Finset.univ.filter (fun i ↦ 0 < ⟪(v : E), x i - u⟫)).card : ℝ) / n
  let negV : Metric.sphere (0 : E) 1 → Metric.sphere (0 : E) 1 := fun v ↦ ⟨-(v : E), by simp⟩
  have hf_rel (v : Metric.sphere (0 : E) 1) : fLt v = 1 - fLe (negV v) := by
    have hfilt : Finset.univ.filter (fun i ↦ 0 < ⟪(v : E), x i - u⟫) =
        Finset.univ.filter (fun i ↦ ¬ (0 ≤ ⟪(negV v : E), x i - u⟫)) := by
      ext i; simp [negV, inner_neg_left, not_le]
    have hcard : (Finset.univ.filter (fun i ↦ 0 < ⟪(v : E), x i - u⟫)).card +
        (Finset.univ.filter (fun i ↦ 0 ≤ ⟪(negV v : E), x i - u⟫)).card = n := by
      rw [hfilt, add_comm]
      simpa using Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
        (p := fun i ↦ 0 ≤ ⟪(negV v : E), x i - u⟫)
    have hcast : ((Finset.univ.filter (fun i ↦ 0 < ⟪(v : E), x i - u⟫)).card : ℝ) +
        ((Finset.univ.filter (fun i ↦ 0 ≤ ⟪(negV v : E), x i - u⟫)).card : ℝ) = n := by
      exact_mod_cast hcard
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    dsimp [fLt, fLe]; field_simp; linarith
  have himg : fLt '' Set.univ = (fun y ↦ 1 - y) '' (fLe '' Set.univ) := by
    ext y; constructor
    · rintro ⟨v, -, rfl⟩; exact ⟨fLe (negV v), ⟨negV v, Set.mem_univ _, rfl⟩, (hf_rel v).symm⟩
    · rintro ⟨z, ⟨v, -, rfl⟩, rfl⟩
      have hinv : negV (negV v) = v := Subtype.ext (neg_neg _)
      exact ⟨negV v, Set.mem_univ _, by rw [hf_rel, hinv]⟩
  have hne : (fLe '' Set.univ).Nonempty := by
    obtain ⟨v, hv⟩ := NormedSpace.sphere_nonempty (E := E) (x := 0) (r := 1) |>.mpr zero_le_one
    exact ⟨fLe ⟨v, hv⟩, ⟨⟨v, hv⟩, Set.mem_univ _, rfl⟩⟩
  have hle1 (v : Metric.sphere (0 : E) 1) : fLe v ≤ 1 :=
    div_le_one_of_le₀ (by exact_mod_cast (Finset.card_filter_le _ _).trans_eq (by simp))
      (Nat.cast_nonneg n)
  have hbdd_above : BddAbove (fLe '' Set.univ) := ⟨1, Set.forall_mem_image.2 fun v _ ↦ hle1 v⟩
  have hbdd_below : BddBelow ((fun y ↦ 1 - y) '' (fLe '' Set.univ)) :=
    ⟨0, Set.forall_mem_image.2 fun _ ⟨v, _, hv⟩ ↦ hv ▸ sub_nonneg.2 (hle1 v)⟩
  have hsInf_eq : sInf (fLt '' Set.univ) = 1 - sSup (fLe '' Set.univ) := by
    rw [himg]; apply le_antisymm
    · have hsup : sSup (fLe '' Set.univ) ≤ 1 - sInf ((fun y ↦ 1 - y) '' (fLe '' Set.univ)) :=
        csSup_le hne fun z hz ↦ by linarith [csInf_le hbdd_below (show 1 - z ∈ _ from ⟨z, hz, rfl⟩)]
      linarith
    · exact le_csInf (hne.image _) fun _ ⟨z, hz, hy⟩ ↦ by
        rw [← hy]; linarith [le_csSup hbdd_above hz]
  rw [lowerTukeyDepth_of_ne_zero hn.ne', hsInf_eq]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  field_simp; ring

/-- **Maximal hyperplane multiplicity** of a finite sample `x : Fin n → E`: the maximum number of
sample points lying on a single affine hyperplane `{z | ⟪v, z - u⟫ = 0}` with
`v ∈ Metric.sphere (0 : E) 1`. -/
def maxHyperplaneCount {n : ℕ} (x : Fin n → E) : ℕ :=
  sSup ((fun p : Metric.sphere (0 : E) 1 × E ↦
    (Finset.univ.filter (fun i ↦ ⟪(p.1 : E), x i - p.2⟫ = 0)).card) '' Set.univ)

/-- Unfolding lemma for `maxHyperplaneCount`. -/
theorem maxHyperplaneCount_def {n : ℕ} (x : Fin n → E) :
    maxHyperplaneCount x =
      sSup ((fun p : Metric.sphere (0 : E) 1 × E ↦
        (Finset.univ.filter (fun i ↦ ⟪(p.1 : E), x i - p.2⟫ = 0)).card) '' Set.univ) :=
  rfl

private lemma bddAbove_hyperplaneCount {n : ℕ} (x : Fin n → E) :
    BddAbove ((fun p : Metric.sphere (0 : E) 1 × E ↦
      (Finset.univ.filter (fun i ↦ ⟪(p.1 : E), x i - p.2⟫ = 0)).card) '' Set.univ) :=
  ⟨n, Set.forall_mem_image.2 fun _ _ ↦ (Finset.card_filter_le _ _).trans_eq (by simp)⟩

/-- Every hyperplane count is at most `maxHyperplaneCount x`. -/
theorem card_filter_inner_eq_zero_le_maxHyperplaneCount {n : ℕ} (x : Fin n → E)
    (v : Metric.sphere (0 : E) 1) (u : E) :
    (Finset.univ.filter (fun i ↦ ⟪(v : E), x i - u⟫ = 0)).card ≤ maxHyperplaneCount x :=
  le_csSup (bddAbove_hyperplaneCount x) ⟨(v, u), Set.mem_univ _, rfl⟩

/-- `maxHyperplaneCount x` is bounded above by the sample size `n`. -/
theorem maxHyperplaneCount_le {n : ℕ} (x : Fin n → E) : maxHyperplaneCount x ≤ n := by
  let S : Set ℕ := (fun p : Metric.sphere (0 : E) 1 × E ↦
    (Finset.univ.filter (fun i ↦ ⟪(p.1 : E), x i - p.2⟫ = 0)).card) '' Set.univ
  rcases S.eq_empty_or_nonempty with h_empty | h_ne
  · rw [maxHyperplaneCount_def]; change sSup S ≤ n; rw [h_empty, csSup_empty]; exact Nat.zero_le n
  · refine csSup_le h_ne fun _ ⟨_, _, hm⟩ ↦ hm ▸ (Finset.card_filter_le _ _).trans_eq (by simp)

/-- When `E` is nontrivial and `n ≥ 1`, every point `x 0` lies on some hyperplane, so
`1 ≤ maxHyperplaneCount x`. -/
theorem one_le_maxHyperplaneCount [Nontrivial E] {n : ℕ} (hn : 0 < n) (x : Fin n → E) :
    1 ≤ maxHyperplaneCount x := by
  obtain ⟨v, hv⟩ := NormedSpace.sphere_nonempty (E := E) (x := 0) (r := 1) |>.mpr zero_le_one
  let i₀ : Fin n := ⟨0, hn⟩
  have h1 : 1 ≤ (Finset.univ.filter (fun i ↦ ⟪v, x i - x i₀⟫ = 0)).card :=
    Nat.succ_le_of_lt (Finset.card_pos.2 ⟨i₀, by simp⟩)
  exact h1.trans (card_filter_inner_eq_zero_le_maxHyperplaneCount x ⟨v, hv⟩ (x i₀))

/-- **Hyperplane-multiplicity sandwich bound** relating empirical Tukey depth and empirical lower
Tukey depth: `tukeyDepth μₙ u - maxHyperplaneCount x / n ≤ lowerTukeyDepth x u - 1 / n`. -/
theorem tukeyDepth_sub_maxHyperplaneCount_le_lowerTukeyDepth_sub
    [MeasurableSpace E] [Nontrivial E] [BorelSpace E] {n : ℕ} [NeZero n]
    (x : Fin n → E) (u : E) :
    tukeyDepth (TauCeti.Probability.empiricalMeasureOfFintype x : Measure E) u -
        (maxHyperplaneCount x : ℝ) / n ≤
      lowerTukeyDepth x u - (n : ℝ)⁻¹ := by
  rw [lowerTukeyDepth_eq_one_div_add_sInf_strict (NeZero.pos n), add_sub_cancel_left]
  obtain ⟨v₀, hv₀⟩ := NormedSpace.sphere_nonempty (E := E) (x := 0) (r := 1) |>.mpr zero_le_one
  refine le_csInf ⟨_, ⟨⟨v₀, hv₀⟩, Set.mem_univ _, rfl⟩⟩ ?_
  rintro _ ⟨v, -, rfl⟩
  have hfilt : Finset.univ.filter (fun i ↦ 0 ≤ ⟪(v : E), x i - u⟫) ⊆
      Finset.univ.filter (fun i ↦ 0 < ⟪(v : E), x i - u⟫) ∪
        Finset.univ.filter (fun i ↦ ⟪(v : E), x i - u⟫ = 0) := fun i hi ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rcases hi.eq_or_lt with h_eq | h_lt
    · exact Finset.mem_union_right _ (by simp [h_eq.symm])
    · exact Finset.mem_union_left _ (by simp [h_lt])
  have hcard : (Finset.univ.filter (fun i ↦ 0 ≤ ⟪(v : E), x i - u⟫)).card ≤
      (Finset.univ.filter (fun i ↦ 0 < ⟪(v : E), x i - u⟫)).card + maxHyperplaneCount x :=
    (Finset.card_le_card hfilt).trans <| (Finset.card_union_le _ _).trans <|
      Nat.add_le_add_left (card_filter_inner_eq_zero_le_maxHyperplaneCount x v u) _
  have hdiv : ((Finset.univ.filter (fun i ↦ 0 ≤ ⟪(v : E), x i - u⟫)).card : ℝ) / n ≤
      ((Finset.univ.filter (fun i ↦ 0 < ⟪(v : E), x i - u⟫)).card : ℝ) / n +
        (maxHyperplaneCount x : ℝ) / n := by
    rw [← add_div]; exact div_le_div_of_nonneg_right (by exact_mod_cast hcard) (Nat.cast_nonneg n)
  have hdepth := tukeyDepth_le_measureReal
    (TauCeti.Probability.empiricalMeasureOfFintype x : Measure E) u v
  rw [measureReal_empiricalMeasureOfFintype_halfspace, Fintype.card_fin] at hdepth; linarith

/-- Consequent `(maxHyperplaneCount x - 1) / n` bound between empirical Tukey depth and lower
Tukey depth for `n ≥ 1`. -/
theorem tukeyDepth_sub_maxHyperplaneCount_sub_one_le_lowerTukeyDepth
    [MeasurableSpace E] [Nontrivial E] [BorelSpace E] {n : ℕ} [NeZero n]
    (x : Fin n → E) (u : E) :
    tukeyDepth (TauCeti.Probability.empiricalMeasureOfFintype x : Measure E) u -
        ((maxHyperplaneCount x - 1 : ℕ) : ℝ) / n ≤
      lowerTukeyDepth x u := by
  have hcast : ((maxHyperplaneCount x - 1 : ℕ) : ℝ) = (maxHyperplaneCount x : ℝ) - 1 := by
    rw [Nat.cast_sub (one_le_maxHyperplaneCount (NeZero.pos n) x), Nat.cast_one]
  have hdiv : ((maxHyperplaneCount x - 1 : ℕ) : ℝ) / n =
      (maxHyperplaneCount x : ℝ) / n - (n : ℝ)⁻¹ := by rw [hcast, sub_div, one_div]
  linarith [tukeyDepth_sub_maxHyperplaneCount_le_lowerTukeyDepth_sub x u]

/-- Reverse sandwich inequality: `lowerTukeyDepth x u - 1 / n ≤ tukeyDepth μₙ u`. -/
theorem lowerTukeyDepth_sub_le_tukeyDepth
    [MeasurableSpace E] [Nontrivial E] [BorelSpace E] {n : ℕ} [NeZero n]
    (x : Fin n → E) (u : E) :
    lowerTukeyDepth x u - (n : ℝ)⁻¹ ≤
      tukeyDepth (TauCeti.Probability.empiricalMeasureOfFintype x : Measure E) u := by
  rw [lowerTukeyDepth_eq_one_div_add_sInf_strict (NeZero.pos n), add_sub_cancel_left,
    le_tukeyDepth_iff]
  intro v; rw [measureReal_empiricalMeasureOfFintype_halfspace, Fintype.card_fin]
  have hsub : Finset.univ.filter (fun i ↦ 0 < ⟪(v : E), x i - u⟫) ⊆
      Finset.univ.filter (fun i ↦ 0 ≤ ⟪(v : E), x i - u⟫) := fun i hi ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi.le
  have hle : ((Finset.univ.filter (fun i ↦ 0 < ⟪(v : E), x i - u⟫)).card : ℝ) / n ≤
      ((Finset.univ.filter (fun i ↦ 0 ≤ ⟪(v : E), x i - u⟫)).card : ℝ) / n :=
    div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub) (Nat.cast_nonneg n)
  exact le_trans (csInf_le ⟨0, Set.forall_mem_image.2 fun _ _ ↦ div_nonneg (Nat.cast_nonneg _)
    (Nat.cast_nonneg _)⟩ ⟨v, Set.mem_univ _, rfl⟩) hle

/-- **General position** of a sample `x : Fin n → E`: every affine hyperplane passes through at most
`Module.finrank ℝ E` sample points. -/
def InGeneralPosition {n : ℕ} (x : Fin n → E) : Prop :=
  ∀ (v : Metric.sphere (0 : E) 1) (u : E),
    (Finset.univ.filter (fun i ↦ ⟪(v : E), x i - u⟫ = 0)).card ≤ Module.finrank ℝ E

/-- Unfolding lemma for `InGeneralPosition`. -/
theorem inGeneralPosition_def {n : ℕ} (x : Fin n → E) :
    InGeneralPosition x ↔
      ∀ (v : Metric.sphere (0 : E) 1) (u : E),
        (Finset.univ.filter (fun i ↦ ⟪(v : E), x i - u⟫ = 0)).card ≤ Module.finrank ℝ E :=
  Iff.rfl

/-- Pointwise hyperplane count bound under `InGeneralPosition`. -/
theorem InGeneralPosition.card_filter_inner_eq_zero_le {n : ℕ} {x : Fin n → E}
    (hx : InGeneralPosition x) (v : Metric.sphere (0 : E) 1) (u : E) :
    (Finset.univ.filter (fun i ↦ ⟪(v : E), x i - u⟫ = 0)).card ≤ Module.finrank ℝ E :=
  hx v u

/-- Under general position, `maxHyperplaneCount x ≤ Module.finrank ℝ E`. -/
theorem InGeneralPosition.maxHyperplaneCount_le {n : ℕ} {x : Fin n → E}
    (hx : InGeneralPosition x) : maxHyperplaneCount x ≤ Module.finrank ℝ E := by
  let S : Set ℕ := (fun p : Metric.sphere (0 : E) 1 × E ↦
    (Finset.univ.filter (fun i ↦ ⟪(p.1 : E), x i - p.2⟫ = 0)).card) '' Set.univ
  rcases S.eq_empty_or_nonempty with h_empty | h_ne
  · rw [maxHyperplaneCount_def]; change sSup S ≤ Module.finrank ℝ E
    rw [h_empty, csSup_empty]; exact Nat.zero_le _
  · refine csSup_le h_ne fun _ ⟨⟨v, u⟩, _, hm⟩ ↦ hm ▸ hx v u

/-- In general position on a finite-dimensional space, empirical Tukey depth and lower Tukey depth
differ by at most `(finrank ℝ E - 1) / n`. -/
theorem InGeneralPosition.tukeyDepth_sub_finrank_le_lowerTukeyDepth
    [MeasurableSpace E] [Nontrivial E] [BorelSpace E]
    {n : ℕ} [NeZero n] {x : Fin n → E} (hx : InGeneralPosition x) (u : E) :
    tukeyDepth (TauCeti.Probability.empiricalMeasureOfFintype x : Measure E) u -
        ((Module.finrank ℝ E - 1 : ℕ) : ℝ) / n ≤
      lowerTukeyDepth x u := by
  have hdiv : ((maxHyperplaneCount x - 1 : ℕ) : ℝ) / n ≤
      ((Module.finrank ℝ E - 1 : ℕ) : ℝ) / n :=
    div_le_div_of_nonneg_right
      (by exact_mod_cast Nat.sub_le_sub_right hx.maxHyperplaneCount_le 1) (Nat.cast_nonneg n)
  linarith [tukeyDepth_sub_maxHyperplaneCount_sub_one_le_lowerTukeyDepth x u]

end EmpiricalLowerDepth

/-! ### 4. Geometry of Positive Depth, Superlevel Sets, and Continuity -/

section Geometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]

/-- **Positive depth implies containment in the interior of the convex hull of the support.**
For any probability measure `μ` absolutely continuous with respect to an additive Haar measure `ρ`,
every point of strictly positive Tukey depth belongs to `interior (convexHull ℝ μ.support)`. -/
theorem setOf_tukeyDepth_pos_subset_interior_convexHull_support
    [FiniteDimensional ℝ E] [BorelSpace E] {μ ρ : Measure E} [IsProbabilityMeasure μ]
    [ρ.IsAddHaarMeasure] (hμ : μ ≪ ρ) :
    {u : E | 0 < tukeyDepth μ u} ⊆ interior (convexHull ℝ μ.support) := by
  intro u hu
  have hint : (interior (convexHull ℝ μ.support)).Nonempty := by
    by_contra hempty
    have hnot_top : affineSpan ℝ (convexHull ℝ μ.support) ≠ ⊤ := fun htop ↦ hempty
      ((Convex.interior_nonempty_iff_affineSpan_eq_top (convex_convexHull ℝ μ.support)).mpr htop)
    have hμ_span : μ (affineSpan ℝ (convexHull ℝ μ.support) : Set E) = 0 :=
      hμ (Measure.addHaar_affineSubspace ρ _ hnot_top)
    have hμ_supp : μ μ.support = 0 :=
      measure_mono_null ((subset_convexHull ℝ μ.support).trans (subset_affineSpan ℝ _)) hμ_span
    have hμ_univ : μ Set.univ = 0 := by
      rw [← Set.union_compl_self μ.support,
        measure_union disjoint_compl_right Measure.isClosed_support.measurableSet.compl,
        hμ_supp, Measure.measure_compl_support, zero_add]
    exact one_ne_zero (measure_univ (μ := μ) ▸ hμ_univ)
  by_contra hu_not
  obtain ⟨f, hf0, hfle⟩ := geometric_hahn_banach_of_nonempty_interior_point
    (convex_convexHull ℝ μ.support) hu_not hint
  let w : E := (InnerProductSpace.toDual ℝ E).symm f
  have hw_ne : w ≠ 0 := fun h0 ↦ hf0 <| by
    ext z; simpa [w, h0] using (InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (x := z) (y := f)).symm
  let v : E := ‖w‖⁻¹ • w
  have hv_sphere : v ∈ Metric.sphere (0 : E) 1 := by
    simpa [Metric.mem_sphere, dist_zero_right, v] using norm_smul_inv_norm (𝕜 := ℝ) hw_ne
  have hv_ne : v ≠ 0 := fun h0 ↦ by
    simp only [Metric.mem_sphere, dist_zero_right, h0, norm_zero] at hv_sphere
    exact zero_ne_one hv_sphere
  have hsub_compl : {z : E | 0 < ⟪v, z - u⟫} ⊆ μ.supportᶜ := fun z hz hsupp ↦ by
    have hinner_w : ⟪w, z⟫ ≤ ⟪w, u⟫ := by
      simpa [w, InnerProductSpace.toDual_symm_apply] using
        hfle z (subset_convexHull ℝ μ.support hsupp)
    have hinner_v : ⟪v, z⟫ ≤ ⟪v, u⟫ := by
      dsimp [v]; rw [real_inner_smul_left, real_inner_smul_left]
      exact mul_le_mul_of_nonneg_left hinner_w (inv_nonneg.2 (norm_nonneg w))
    change 0 < ⟪v, z - u⟫ at hz; rw [inner_sub_right] at hz; linarith
  have hpos_null : μ {z : E | 0 < ⟪v, z - u⟫} = 0 :=
    measure_mono_null hsub_compl Measure.measure_compl_support
  have heq_null : μ {z : E | ⟪v, z - u⟫ = 0} = 0 := by
    have hset : {z : E | ⟪v, z - u⟫ = 0} = {z : E | ⟪z, v⟫ = ⟪u, v⟫} := by
      ext z; simp [inner_sub_right, sub_eq_zero, real_inner_comm]
    rw [hset]; exact hμ (Measure.addHaar_setOf_inner_eq ρ hv_ne ⟪u, v⟫)
  have hle_null : μ {z : E | 0 ≤ ⟪v, z - u⟫} = 0 := by
    have hunion : {z : E | 0 ≤ ⟪v, z - u⟫} =
        {z : E | 0 < ⟪v, z - u⟫} ∪ {z : E | ⟪v, z - u⟫ = 0} := by
      ext z; simp only [Set.mem_ofPred_eq, Set.mem_union]
      exact le_iff_lt_or_eq.trans (or_congr_right eq_comm)
    rw [hunion]; exact measure_union_null hpos_null heq_null
  have hdepth_le : tukeyDepth μ u ≤ 0 := by
    have h := tukeyDepth_le_measureReal μ u ⟨v, hv_sphere⟩; rwa [hle_null, ENNReal.toReal_zero] at h
  exact (not_le_of_gt hu) hdepth_le

/-- **Convexity of Tukey depth superlevel sets** (quasiconcavity of `tukeyDepth μ`) for any finite
measure `μ` and threshold `τ : ℝ`. -/
theorem convex_setOf_tukeyDepth_ge (μ : Measure E) [IsFiniteMeasure μ] (τ : ℝ) :
    Convex ℝ {u : E | τ ≤ tukeyDepth μ u} := by
  intro u₁ hu₁ u₂ hu₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq] at hu₁ hu₂ ⊢
  rcases subsingleton_or_nontrivial E with hE | hE
  · rwa [Subsingleton.elim (a • u₁ + b • u₂) u₁]
  · rw [le_tukeyDepth_iff]; intro v
    have hcomb : ⟪(v : E), a • u₁ + b • u₂⟫ = a * ⟪(v : E), u₁⟫ + b * ⟪(v : E), u₂⟫ := by
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    have hstep {w : E} (hw : τ ≤ tukeyDepth μ w) (hle : ⟪(v : E), a • u₁ + b • u₂⟫ ≤ ⟪(v : E), w⟫) :
        τ ≤ (μ {z : E | 0 ≤ ⟪(v : E), z - (a • u₁ + b • u₂)⟫}).toReal := by
      have hsub : {z : E | 0 ≤ ⟪(v : E), z - w⟫} ⊆
          {z : E | 0 ≤ ⟪(v : E), z - (a • u₁ + b • u₂)⟫} := fun z hz ↦ by
        simp only [Set.mem_ofPred_eq, inner_sub_right, sub_nonneg] at hz ⊢; exact hle.trans hz
      exact (le_tukeyDepth_iff μ w).mp hw v |>.trans
        (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hsub))
    rcases le_total ⟪(v : E), u₁⟫ ⟪(v : E), u₂⟫ with h12 | h21
    · exact hstep hu₂ <| by
        calc ⟪(v : E), a • u₁ + b • u₂⟫ = a * ⟪(v : E), u₁⟫ + b * ⟪(v : E), u₂⟫ := hcomb
          _ ≤ a * ⟪(v : E), u₂⟫ + b * ⟪(v : E), u₂⟫ :=
              add_le_add (mul_le_mul_of_nonneg_left h12 ha) le_rfl
          _ = (a + b) * ⟪(v : E), u₂⟫ := by ring
          _ = ⟪(v : E), u₂⟫ := by rw [hab, one_mul]
    · exact hstep hu₁ <| by
        calc ⟪(v : E), a • u₁ + b • u₂⟫ = a * ⟪(v : E), u₁⟫ + b * ⟪(v : E), u₂⟫ := hcomb
          _ ≤ a * ⟪(v : E), u₁⟫ + b * ⟪(v : E), u₁⟫ :=
              add_le_add le_rfl (mul_le_mul_of_nonneg_left h21 hb)
          _ = (a + b) * ⟪(v : E), u₁⟫ := by ring
          _ = ⟪(v : E), u₁⟫ := by rw [hab, one_mul]

private lemma tendsto_measureReal_inner_ge_sub_inv [OpensMeasurableSpace E] (μ : Measure E)
    [IsFiniteMeasure μ] (v : E) (t₀ : ℝ) :
    Tendsto (fun m : ℕ ↦ (μ {z : E | t₀ - 1 / ((m : ℝ) + 1) ≤ ⟪v, z⟫}).toReal)
      atTop (𝓝 (μ {z : E | t₀ ≤ ⟪v, z⟫}).toReal) := by
  let s : ℕ → Set E := fun m ↦ {z : E | t₀ - 1 / ((m : ℝ) + 1) ≤ ⟪v, z⟫}
  have hs_meas (m : ℕ) : NullMeasurableSet (s m) μ :=
    (isClosed_le continuous_const
      (continuous_const.inner continuous_id)).measurableSet.nullMeasurableSet
  have hs_anti : Antitone s := fun m k hmk z hz ↦ by
    simp only [s, Set.mem_ofPred_eq] at hz ⊢
    have hm1 : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
      one_div_le_one_div_of_le (Nat.cast_add_one_pos m)
        (by exact_mod_cast Nat.add_le_add_right hmk 1)
    linarith
  have hs_inter : ⋂ m : ℕ, s m = {z : E | t₀ ≤ ⟪v, z⟫} := by
    ext z; simp only [Set.mem_iInter, s, Set.mem_ofPred_eq]
    refine ⟨fun hz ↦ by_contra fun hlt ↦ ?_,
      fun hz m ↦ by linarith [show (0 : ℝ) ≤ 1 / ((m : ℝ) + 1) by positivity]⟩
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.mpr (not_le.mp hlt)); linarith [hz m]
  have hm := tendsto_measure_iInter_atTop hs_meas hs_anti ⟨0, measure_ne_top μ _⟩
  rw [hs_inter] at hm; exact (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp hm

private lemma upperSemicontinuous_halfspace_slice [OpensMeasurableSpace E] (μ : Measure E)
    [IsFiniteMeasure μ] (v : E) :
    UpperSemicontinuous (fun u : E ↦ (μ {z : E | 0 ≤ ⟪v, z - u⟫}).toReal) := by
  let g : ℝ → ℝ := fun t ↦ (μ {z : E | t ≤ ⟪v, z⟫}).toReal
  have hg_usc : UpperSemicontinuous g := by
    intro t₀ a ha
    obtain ⟨m, hm⟩ :=
      ((tendsto_measureReal_inner_ge_sub_inv μ v t₀).eventually (gt_mem_nhds ha)).exists
    refine Filter.eventually_of_mem
      (Ioi_mem_nhds (sub_lt_self t₀ (div_pos one_pos (Nat.cast_add_one_pos m)))) fun t ht ↦ ?_
    have hsub : {z : E | t ≤ ⟪v, z⟫} ⊆ {z : E | t₀ - 1 / ((m : ℝ) + 1) ≤ ⟪v, z⟫} := fun z hz ↦ by
      simp only [Set.mem_ofPred_eq] at hz ⊢; exact (Set.mem_Ioi.mp ht).le.trans hz
    exact (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hsub)).trans_lt hm
  have hcomp : (fun u : E ↦ (μ {z : E | 0 ≤ ⟪v, z - u⟫}).toReal) = fun u ↦ g ⟪v, u⟫ := by
    ext u; congr 2; ext z; simp [inner_sub_right]
  rw [hcomp]; exact hg_usc.comp (continuous_const.inner continuous_id)

/-- **Upper semicontinuity of Tukey depth** for every finite Borel measure `μ` (without requiring
absolute continuity). -/
theorem upperSemicontinuous_tukeyDepth [OpensMeasurableSpace E] (μ : Measure E)
    [IsFiniteMeasure μ] :
    UpperSemicontinuous (tukeyDepth μ) := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · rw [show tukeyDepth μ = fun _ ↦ 0 from funext (tukeyDepth_eq_zero_of_subsingleton μ)]
    exact upperSemicontinuous_const
  · rw [show tukeyDepth μ = fun u ↦ ⨅ v : Metric.sphere (0 : E) 1,
      (μ {z : E | 0 ≤ ⟪(v : E), z - u⟫}).toReal from funext (tukeyDepth_eq_iInf μ)]
    exact upperSemicontinuous_ciInf (bddBelow_range_halfspace μ)
      fun v ↦ upperSemicontinuous_halfspace_slice μ v

/-- Every Tukey depth superlevel set `{u : E | τ ≤ tukeyDepth μ u}` of a finite measure is closed.
-/
theorem isClosed_setOf_tukeyDepth_ge [OpensMeasurableSpace E] (μ : Measure E)
    [IsFiniteMeasure μ] (τ : ℝ) :
    IsClosed {u : E | τ ≤ tukeyDepth μ u} :=
  (upperSemicontinuous_tukeyDepth μ).isClosed_preimage τ

/-- **Vanishing at infinity of Tukey depth.** For any finite Borel measure `μ` on a
finite-dimensional real inner product space `E`, `tukeyDepth μ u → 0` along the cocompact filter
`cocompact E`. -/
theorem tendsto_tukeyDepth_cocompact [FiniteDimensional ℝ E] [BorelSpace E] (μ : Measure E)
    [IsFiniteMeasure μ] :
    Tendsto (tukeyDepth μ) (cocompact E) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have htend : Tendsto (fun k : ℕ ↦ (μ {z : E | (k : ℝ≥0) ≤ nndist 0 z}).toReal)
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal (by simp : (0 : ℝ≥0∞) ≠ ∞)).comp
        (Measure.tendsto_measure_nndist_ge_atTop μ 0)
  obtain ⟨k, hk⟩ := (htend.eventually (gt_mem_nhds hε)).exists
  refine Filter.mem_of_superset
    (Metric.mem_cocompact_of_closedBall_compl_subset (0 : E) ⟨(k : ℝ), subset_rfl⟩) ?_
  intro u hu
  rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hu
  have hu_pos : 0 < ‖u‖ := lt_of_le_of_lt (Nat.cast_nonneg k) hu
  let v : Metric.sphere (0 : E) 1 := ⟨‖u‖⁻¹ • u, by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ hu_pos.ne']⟩
  have hsub : {z : E | 0 ≤ ⟪(v : E), z - u⟫} ⊆ {z : E | (k : ℝ≥0) ≤ nndist 0 z} := fun z hz ↦ by
    simp only [Set.mem_ofPred_eq] at hz ⊢
    by_contra hlt
    have hz_le : ‖z‖ < (k : ℝ) := by
      have h1 : nndist 0 z < (k : ℝ≥0) := not_le.mp hlt
      simpa [nndist_dist, dist_zero_left] using (show (nndist 0 z : ℝ) < ((k : ℝ≥0) : ℝ) from h1)
    have hvu : ⟪(v : E), u⟫ = ‖u‖ := by
      simp only [v, real_inner_smul_left, real_inner_self_eq_norm_sq, sq]
      field_simp [hu_pos.ne']
    have hvz : ⟪(v : E), z⟫ ≤ ‖z‖ := by
      have hcs := real_inner_le_norm (v : E) z
      have hvn : ‖(v : E)‖ = 1 := by simp
      rwa [hvn, one_mul] at hcs
    rw [inner_sub_right, hvu] at hz; linarith
  have hdepth_lt : tukeyDepth μ u < ε := (tukeyDepth_le_measureReal μ u v).trans_lt <|
    (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hsub)).trans_lt hk
  change dist (tukeyDepth μ u) 0 < ε
  rwa [Real.dist_eq, sub_zero, abs_of_nonneg (tukeyDepth_nonneg μ u)]

/-- **Compactness and convexity of positive-level Tukey depth regions.** For any finite measure `μ`
and threshold `τ > 0`, the superlevel set `{u : E | τ ≤ tukeyDepth μ u}` is compact (and convex by
`convex_setOf_tukeyDepth_ge`). -/
theorem isCompact_tukeyDepth_ge [FiniteDimensional ℝ E] [BorelSpace E] (μ : Measure E)
    [IsFiniteMeasure μ] {τ : ℝ} (hτ : 0 < τ) :
    IsCompact {u : E | τ ≤ tukeyDepth μ u} := by
  have hmem : {u : E | tukeyDepth μ u < τ} ∈ cocompact E :=
    (tendsto_tukeyDepth_cocompact μ) (Iio_mem_nhds hτ)
  obtain ⟨R, hR⟩ := Metric.closedBall_compl_subset_of_mem_cocompact hmem 0
  have hsub : {u : E | τ ≤ tukeyDepth μ u} ⊆ Metric.closedBall (0 : E) R := fun u hu ↦ by
    by_contra hnot
    change τ ≤ tukeyDepth μ u at hu
    exact (not_le_of_gt (hR hnot)) hu
  exact (isCompact_closedBall (0 : E) R).of_isClosed_subset
    (isClosed_setOf_tukeyDepth_ge μ τ) hsub

/-- **Continuity of Tukey depth** for any finite measure `μ` absolutely continuous with respect to
an additive Haar measure `ρ`. -/
theorem continuous_tukeyDepth_of_ac [FiniteDimensional ℝ E] [BorelSpace E]
    {μ ρ : Measure E} [IsFiniteMeasure μ] [ρ.IsAddHaarMeasure] (hμ : μ ≪ ρ) :
    Continuous (tukeyDepth μ) := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · rw [show tukeyDepth μ = fun _ ↦ 0 from funext (tukeyDepth_eq_zero_of_subsingleton μ)]
    exact continuous_const
  · have : CompactSpace (Metric.sphere (0 : E) 1) :=
      isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
    rw [show tukeyDepth μ = fun u ↦ ⨅ v : Metric.sphere (0 : E) 1,
      (μ {z : E | 0 ≤ ⟪(v : E), z - u⟫}).toReal from funext (tukeyDepth_eq_iInf μ)]
    exact (continuous_measureReal_halfspace_sphere_prod_of_ac hμ).iInf_of_compactSpace

end Geometry

/-! ### 5. Uniform Consistency of Tukey Depth under Weak Convergence -/

section UniformConsistency

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma frontier_halfspace_inner_ge_subset (v : E) (t : ℝ) :
    frontier {z : E | t ≤ ⟪v, z⟫} ⊆ {z : E | ⟪v, z⟫ = t} := by
  have hclosed : IsClosed {z : E | t ≤ ⟪v, z⟫} :=
    isClosed_le continuous_const (continuous_const.inner continuous_id)
  have hopen : IsOpen {z : E | t < ⟪v, z⟫} :=
    isOpen_lt continuous_const (continuous_const.inner continuous_id)
  have hsub : {z : E | t < ⟪v, z⟫} ⊆ interior {z : E | t ≤ ⟪v, z⟫} :=
    interior_maximal (fun _ hz ↦ (Set.mem_ofPred_eq.mp hz).le) hopen
  intro z hz
  rw [frontier, hclosed.closure_eq] at hz
  exact le_antisymm (not_lt.mp fun hlt ↦ hz.2 (hsub hlt)) hz.1

private lemma tendsto_measureReal_halfspace_of_null_frontier
    {μ : ProbabilityMeasure E} {μs : ℕ → ProbabilityMeasure E} (hμ : Tendsto μs atTop (𝓝 μ))
    {ρ : Measure E} [ρ.IsAddHaarMeasure] (hac : (μ : Measure E) ≪ ρ)
    {v : E} (hv : v ≠ 0) (t : ℝ) :
    Tendsto (fun n ↦ ((μs n : Measure E) {z : E | t ≤ ⟪v, z⟫}).toReal) atTop
      (𝓝 (((μ : Measure E) {z : E | t ≤ ⟪v, z⟫}).toReal)) := by
  have hnull : (μ : Measure E) (frontier {z : E | t ≤ ⟪v, z⟫}) = 0 := by
    refine measure_mono_null (frontier_halfspace_inner_ge_subset v t) ?_
    rw [show {z : E | ⟪v, z⟫ = t} = {z : E | ⟪z, v⟫ = t} by ext z; simp [real_inner_comm]]
    exact hac (Measure.addHaar_setOf_inner_eq ρ hv t)
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
    (ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hμ hnull)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma exists_radius_tail_lt {μ : ProbabilityMeasure E} {μs : ℕ → ProbabilityMeasure E}
    (hμ : Tendsto μs atTop (𝓝 μ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, 0 ≤ R ∧
      ((μ : Measure E) (Metric.closedBall (0 : E) R)ᶜ).toReal < ε ∧
      ∀ᶠ n in atTop, ((μs n : Measure E) (Metric.closedBall (0 : E) R)ᶜ).toReal < ε := by
  have hε2 : (0 : ℝ≥0∞) < ENNReal.ofReal (ε / 2) := ENNReal.ofReal_pos.2 (half_pos hε)
  obtain ⟨R₁, hR₁⟩ := ProbabilityMeasure.exists_measure_nndist_ge_le_of_tendsto hμ 0 hε2
  obtain ⟨k, hk⟩ := ((Measure.tendsto_measure_nndist_ge_atTop (μ : Measure E) 0).eventually
    (gt_mem_nhds hε2)).exists
  let R : ℝ := max (R₁ : ℝ) (k : ℝ)
  refine ⟨R, le_max_of_le_right (Nat.cast_nonneg k), ?_, ?_⟩
  · have hsub : (Metric.closedBall (0 : E) R)ᶜ ⊆ {z : E | (k : ℝ≥0) ≤ nndist 0 z} := fun z hz ↦ by
      rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_comm, not_le] at hz
      have hkz : (k : ℝ) < dist 0 z := (le_max_right _ _).trans_lt hz
      exact_mod_cast (show ((k : ℝ≥0) : ℝ) ≤ (nndist 0 z : ℝ) from by
        simpa [nndist_dist] using hkz.le)
    exact (ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top
      ((measure_mono hsub).trans_lt hk)).trans_eq
      (ENNReal.toReal_ofReal (half_pos hε).le) |>.trans (half_lt_self hε)
  · filter_upwards [hR₁] with n hn
    have hsub : (Metric.closedBall (0 : E) R)ᶜ ⊆ {z : E | R₁ ≤ nndist 0 z} := fun z hz ↦ by
      rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_comm, not_le] at hz
      have hRz : (R₁ : ℝ) < dist 0 z := (le_max_left _ _).trans_lt hz
      exact_mod_cast (show ((R₁ : ℝ≥0) : ℝ) ≤ (nndist 0 z : ℝ) from by
        simpa [nndist_dist] using hRz.le)
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top ((measure_mono hsub).trans hn)).trans_lt
      ((ENNReal.toReal_ofReal (half_pos hε).le).symm ▸ half_lt_self hε)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private lemma abs_measureReal_sub_inter_closedBall_le (ν : Measure E) [IsFiniteMeasure ν]
    (A B : Set E) :
    |(ν A).toReal - (ν (A ∩ B)).toReal| ≤ (ν Bᶜ).toReal := by
  have h1 : (ν (A ∩ B)).toReal ≤ (ν A).toReal :=
    ENNReal.toReal_mono (measure_ne_top ν _) (measure_mono Set.inter_subset_left)
  have h2 : ν A ≤ ν (A ∩ B) + ν Bᶜ :=
    (measure_mono fun z hz ↦ by by_cases hzb : z ∈ B; exacts [Or.inl ⟨hz, hzb⟩, Or.inr hzb]).trans
      (measure_union_le _ _)
  have h3 : (ν A).toReal ≤ (ν (A ∩ B)).toReal + (ν Bᶜ).toReal := by
    have h := ENNReal.toReal_mono
      (ENNReal.add_ne_top.2 ⟨measure_ne_top ν _, measure_ne_top ν _⟩) h2
    rwa [ENNReal.toReal_add (measure_ne_top ν _) (measure_ne_top ν _)] at h
  rw [abs_of_nonneg (sub_nonneg.2 h1)]; linarith

private lemma exists_eta_halfspace_gap_lt {μ : ProbabilityMeasure E}
    {ρ : Measure E} [ρ.IsAddHaarMeasure] (hac : (μ : Measure E) ≪ ρ)
    {v : E} (hv : v ≠ 0) (t : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0,
      ((μ : Measure E) {z : E | t - η ≤ ⟪v, z⟫}).toReal -
        ((μ : Measure E) {z : E | t + η ≤ ⟪v, z⟫}).toReal < ε := by
  let L : ℕ → Set E := fun m ↦ {z : E | t + 1 / ((m : ℝ) + 1) ≤ ⟪v, z⟫}
  have hL_mono : Monotone L := fun m k hmk z hz ↦ by
    simp only [L, Set.mem_ofPred_eq] at hz ⊢
    have hm1 : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
      one_div_le_one_div_of_le (Nat.cast_add_one_pos m)
        (by exact_mod_cast Nat.add_le_add_right hmk 1)
    linarith
  have hL_union : ⋃ m : ℕ, L m = {z : E | t < ⟪v, z⟫} := by
    ext z; simp only [Set.mem_iUnion, L, Set.mem_ofPred_eq]; constructor
    · rintro ⟨m, hm⟩; linarith [show (0 : ℝ) < 1 / ((m : ℝ) + 1) by positivity]
    · intro hz; obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.mpr hz); exact ⟨m, by linarith⟩
  have hL_tend : Tendsto (fun m : ℕ ↦ ((μ : Measure E) (L m)).toReal) atTop
      (𝓝 (((μ : Measure E) {z : E | t < ⟪v, z⟫}).toReal)) := by
    have hm := tendsto_measure_iUnion_atTop (μ := (μ : Measure E)) hL_mono
    rw [hL_union] at hm; exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp hm
  have heq_meas :
      (μ : Measure E) {z : E | t < ⟪v, z⟫} = (μ : Measure E) {z : E | t ≤ ⟪v, z⟫} := by
    have hnull : (μ : Measure E) {z : E | ⟪v, z⟫ = t} = 0 := by
      rw [show {z : E | ⟪v, z⟫ = t} = {z : E | ⟪z, v⟫ = t} by ext z; simp [real_inner_comm]]
      exact hac (Measure.addHaar_setOf_inner_eq ρ hv t)
    apply le_antisymm (measure_mono fun _ hz ↦ (Set.mem_ofPred_eq.mp hz).le)
    rw [show {z : E | t ≤ ⟪v, z⟫} = {z : E | t < ⟪v, z⟫} ∪ {z : E | ⟪v, z⟫ = t} by
      ext z; simp only [Set.mem_ofPred_eq, Set.mem_union]
      exact le_iff_lt_or_eq.trans (or_congr_right eq_comm)]
    exact (measure_union_le _ _).trans_eq (by rw [hnull, add_zero])
  have hdiff_tend : Tendsto (fun m : ℕ ↦
      ((μ : Measure E) {z : E | t - 1 / ((m : ℝ) + 1) ≤ ⟪v, z⟫}).toReal -
      ((μ : Measure E) (L m)).toReal) atTop (𝓝 0) := by
    simpa [heq_meas] using (tendsto_measureReal_inner_ge_sub_inv (μ : Measure E) v t).sub hL_tend
  obtain ⟨m, hm⟩ := (hdiff_tend.eventually (gt_mem_nhds hε)).exists
  exact ⟨1 / ((m : ℝ) + 1), by positivity, hm⟩

/-- **Uniform Glivenko–Cantelli over all closed halfspaces.** Along any weakly convergent sequence
of probability measures `μs n → μ` on a finite-dimensional real inner product space where `μ ≪ ρ`,
the real-valued masses `(μs n) H` converge uniformly to `μ H` over all closed halfspaces
`H = {z : E | t ≤ ⟪(v : E), z⟫}`. -/
theorem eventually_forall_abs_measureReal_halfspace_sub_lt
    {ρ : Measure E} [ρ.IsAddHaarMeasure] {μ : ProbabilityMeasure E} {μs : ℕ → ProbabilityMeasure E}
    (hac : (μ : Measure E) ≪ ρ) (hμ_lim : Tendsto μs atTop (𝓝 μ)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ (v : Metric.sphere (0 : E) 1) (t : ℝ),
      |((μs n : Measure E) {z : E | t ≤ ⟪(v : E), z⟫}).toReal -
        ((μ : Measure E) {z : E | t ≤ ⟪(v : E), z⟫}).toReal| < ε := by
  obtain ⟨R, _, hR_μ, hR_μs⟩ := exists_radius_tail_lt hμ_lim (by positivity : 0 < ε / 8)
  let K : Set (E × ℝ) := Metric.sphere (0 : E) 1 ×ˢ Set.Icc (-R) R
  have hdelta (p : E × ℝ) : ∃ δ > 0, p.1 ∈ Metric.sphere (0 : E) 1 →
      ((μ : Measure E) {z : E | p.2 - δ * (R + 1) ≤ ⟪p.1, z⟫}).toReal -
        ((μ : Measure E) {z : E | p.2 + δ * (R + 1) ≤ ⟪p.1, z⟫}).toReal < ε / 8 := by
    by_cases hp : p.1 ∈ Metric.sphere (0 : E) 1
    · have hp_ne : p.1 ≠ 0 := fun h0 ↦ by
        simp only [Metric.mem_sphere, dist_zero_right, h0, norm_zero] at hp; exact zero_ne_one hp
      obtain ⟨η, hη_pos, hη_lt⟩ :=
        exists_eta_halfspace_gap_lt hac hp_ne p.2 (by positivity : 0 < ε / 8)
      refine ⟨η / (R + 1), div_pos hη_pos (by linarith), fun _ ↦ ?_⟩
      rwa [div_mul_cancel₀ _ (by linarith)]
    · exact ⟨1, one_pos, fun h ↦ (hp h).elim⟩
  choose δ hδ_pos hδ_lt using hdelta
  let U : (E × ℝ) → Set (E × ℝ) := fun p ↦ Metric.ball p.1 (δ p) ×ˢ Metric.ball p.2 (δ p)
  obtain ⟨b, hb_sub, hb_fin, hb_cover⟩ :=
    ((isCompact_sphere 0 1).prod isCompact_Icc).elim_finite_subcover_image
      (fun p _ ↦ Metric.isOpen_ball.prod Metric.isOpen_ball) (fun p hp ↦ Set.mem_biUnion hp
        ⟨Metric.mem_ball_self (hδ_pos p), Metric.mem_ball_self (hδ_pos p)⟩)
  let bFin : Finset (E × ℝ) := hb_fin.toFinset
  have hport : ∀ᶠ n in atTop, ∀ p ∈ bFin,
      |((μs n : Measure E) {z : E | p.2 - δ p * (R + 1) ≤ ⟪p.1, z⟫}).toReal -
        ((μ : Measure E) {z : E | p.2 - δ p * (R + 1) ≤ ⟪p.1, z⟫}).toReal| < ε / 8 ∧
      |((μs n : Measure E) {z : E | p.2 + δ p * (R + 1) ≤ ⟪p.1, z⟫}).toReal -
        ((μ : Measure E) {z : E | p.2 + δ p * (R + 1) ≤ ⟪p.1, z⟫}).toReal| < ε / 8 := by
    rw [Finset.eventually_all]; intro p hp
    have hp_ne : p.1 ≠ 0 := fun h0 ↦ by
      have hs := (hb_sub (hb_fin.mem_toFinset.mp hp)).1
      simp only [Metric.mem_sphere, dist_zero_right, h0, norm_zero] at hs; exact zero_ne_one hs
    have ht1 := (tendsto_measureReal_halfspace_of_null_frontier hμ_lim hac hp_ne
      (p.2 - δ p * (R + 1))).eventually (Metric.ball_mem_nhds _ (by positivity : 0 < ε / 8))
    have ht2 := (tendsto_measureReal_halfspace_of_null_frontier hμ_lim hac hp_ne
      (p.2 + δ p * (R + 1))).eventually (Metric.ball_mem_nhds _ (by positivity : 0 < ε / 8))
    filter_upwards [ht1, ht2] with n hn1 hn2
    exact ⟨by simpa [Real.dist_eq] using hn1, by simpa [Real.dist_eq] using hn2⟩
  filter_upwards [hR_μs, hport] with n hn_tail hn_port v t
  let B : Set E := Metric.closedBall (0 : E) R
  let H : Set E := {z : E | t ≤ ⟪(v : E), z⟫}
  have hv_norm : ‖(v : E)‖ = 1 := by simp
  have hmono_band (ν : ProbabilityMeasure E) (htail : ((ν : Measure E) Bᶜ).toReal < ε / 8)
      {A₁ A₂ : Set E} (hsub : A₁ ∩ B ⊆ A₂ ∩ B) :
      ((ν : Measure E) A₁).toReal ≤ ((ν : Measure E) A₂).toReal + ε / 8 := by
    have h1 := (abs_le.mp (abs_measureReal_sub_inter_closedBall_le (ν : Measure E) A₁ B)).2
    have h2 : ((ν : Measure E) (A₁ ∩ B)).toReal ≤ ((ν : Measure E) A₂).toReal :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (hsub.trans Set.inter_subset_left))
    linarith
  have htail_lt (ν : ProbabilityMeasure E) (htail : ((ν : Measure E) Bᶜ).toReal < ε / 8)
      {A : Set E} (hsub : A ⊆ Bᶜ) : ((ν : Measure E) A).toReal < ε / 8 :=
    (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)).trans_lt htail
  by_cases ht : t ∈ Set.Icc (-R) R
  · obtain ⟨p, hp_mem, hp_ball⟩ := Set.mem_iUnion₂.1 (hb_cover (Set.mk_mem_prod v.2 ht))
    have hgap := hδ_lt p (hb_sub hp_mem).1
    obtain ⟨hportU, hportL⟩ := hn_port p (hb_fin.mem_toFinset.mpr hp_mem)
    let Up : Set E := {z : E | p.2 - δ p * (R + 1) ≤ ⟪p.1, z⟫}
    let Lp : Set E := {z : E | p.2 + δ p * (R + 1) ≤ ⟪p.1, z⟫}
    have hv_dist : ‖(v : E) - p.1‖ < δ p := by simpa [dist_eq_norm] using hp_ball.1
    have ht_dist : |t - p.2| < δ p := by simpa [Real.dist_eq] using hp_ball.2
    have hdiff {z : E} (hzB : z ∈ B) : |⟪(v : E), z⟫ - ⟪p.1, z⟫| ≤ δ p * R := by
      have hzR : ‖z‖ ≤ R := by simpa [B, Metric.mem_closedBall, dist_zero_right] using hzB
      rw [← inner_sub_left]
      exact (abs_real_inner_le_norm ((v : E) - p.1) z).trans
        (mul_le_mul hv_dist.le hzR (norm_nonneg z) (hδ_pos p).le)
    have hL_sub : Lp ∩ B ⊆ H ∩ B := fun z ⟨hzL, hzB⟩ ↦ ⟨by
      have h1 : p.2 + δ p * (R + 1) ≤ ⟪p.1, z⟫ := hzL
      have h2 : t ≤ p.2 + δ p := by linarith [(abs_lt.mp ht_dist).2]
      have h3 : ⟪p.1, z⟫ - δ p * R ≤ ⟪(v : E), z⟫ := by linarith [(abs_le.mp (hdiff hzB)).1]
      change t ≤ ⟪(v : E), z⟫; linarith, hzB⟩
    have hU_sub : H ∩ B ⊆ Up ∩ B := fun z ⟨hzH, hzB⟩ ↦ ⟨by
      have h1 : t ≤ ⟪(v : E), z⟫ := hzH
      have h2 : p.2 - δ p ≤ t := by linarith [(abs_lt.mp ht_dist).1]
      have h3 : ⟪(v : E), z⟫ ≤ ⟪p.1, z⟫ + δ p * R := by linarith [(abs_le.mp (hdiff hzB)).2]
      change p.2 - δ p * (R + 1) ≤ ⟪p.1, z⟫; linarith, hzB⟩
    have hμn_H_U := hmono_band (μs n) hn_tail hU_sub
    have hμn_L_H := hmono_band (μs n) hn_tail hL_sub
    have hμ_H_U := hmono_band μ hR_μ hU_sub; have hμ_L_H := hmono_band μ hR_μ hL_sub
    have hU_abs := abs_lt.mp hportU; have hL_abs := abs_lt.mp hportL
    rw [abs_lt]; constructor <;> linarith
  · rcases not_and_or.mp ht with hlt | hgt
    · have ht_lt : t < -R := not_le.mp hlt
      have hcompl_sub : Hᶜ ⊆ Bᶜ := fun z hz ↦ by
        rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le]; by_contra hzR
        have hle : ‖z‖ ≤ R := not_lt.mp hzR
        have hcs : -⟪(v : E), z⟫ ≤ ‖z‖ := by
          have h := real_inner_le_norm (-(v : E)) z
          rwa [norm_neg, hv_norm, one_mul, inner_neg_left] at h
        exact hz (show t ≤ ⟪(v : E), z⟫ by linarith)
      have hH_meas : MeasurableSet H :=
        (isClosed_le continuous_const (continuous_const.inner continuous_id)).measurableSet
      have hdiff_compl (ν : ProbabilityMeasure E) :
          ((ν : Measure E) H).toReal = 1 - ((ν : Measure E) Hᶜ).toReal := by
        have h := measureReal_compl (μ := (ν : Measure E)) hH_meas
        rw [probReal_univ] at h
        change (ν : Measure E).real H = 1 - (ν : Measure E).real Hᶜ; linarith
      rw [hdiff_compl (μs n), hdiff_compl μ]
      have h1 := htail_lt (μs n) hn_tail hcompl_sub; have h2 := htail_lt μ hR_μ hcompl_sub
      have h1nn : 0 ≤ ((μs n : Measure E) Hᶜ).toReal := ENNReal.toReal_nonneg
      have h2nn : 0 ≤ ((μ : Measure E) Hᶜ).toReal := ENNReal.toReal_nonneg
      rw [abs_lt]; constructor <;> linarith
    · have ht_gt : R < t := not_le.mp hgt
      have hH_sub : H ⊆ Bᶜ := fun z hz ↦ by
        rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le]; by_contra hzR
        have hle : ‖z‖ ≤ R := not_lt.mp hzR
        have hcs : ⟪(v : E), z⟫ ≤ ‖z‖ := by
          have h := real_inner_le_norm (v : E) z; rwa [hv_norm, one_mul] at h
        change t ≤ ⟪(v : E), z⟫ at hz; linarith
      have h1 := htail_lt (μs n) hn_tail hH_sub; have h2 := htail_lt μ hR_μ hH_sub
      have h1nn : 0 ≤ ((μs n : Measure E) H).toReal := ENNReal.toReal_nonneg
      have h2nn : 0 ≤ ((μ : Measure E) H).toReal := ENNReal.toReal_nonneg
      rw [abs_lt]; constructor <;> linarith

/-- **Uniform consistency of Tukey depth.** If `μs : ℕ → ProbabilityMeasure E` converges weakly
to `μ : ProbabilityMeasure E` on a finite-dimensional real inner product space `E` and
`(μ : Measure E) ≪ ρ` for an additive Haar measure `ρ`, then
`sup_{u : E} |tukeyDepth (μs n) u - tukeyDepth μ u| → 0`. -/
theorem tendsto_iSup_abs_tukeyDepth_sub_zero
    {ρ : Measure E} [ρ.IsAddHaarMeasure] {μ : ProbabilityMeasure E} {μs : ℕ → ProbabilityMeasure E}
    (hμ_ac : (μ : Measure E) ≪ ρ) (hμ_lim : Tendsto μs atTop (𝓝 μ)) :
    Tendsto (fun n ↦ iSup (fun u : E ↦
      |tukeyDepth (μs n : Measure E) u - tukeyDepth (μ : Measure E) u|)) atTop (𝓝 0) := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · have hzero : (fun n ↦ iSup (fun u : E ↦
        |tukeyDepth (μs n : Measure E) u - tukeyDepth (μ : Measure E) u|)) = fun _ ↦ 0 := by
      ext n; simp [tukeyDepth_eq_zero_of_subsingleton]
    rw [hzero]; exact tendsto_const_nhds
  · rw [Metric.tendsto_nhds]; intro ε hε
    filter_upwards [eventually_forall_abs_measureReal_halfspace_sub_lt hμ_ac hμ_lim
      (half_pos hε)] with n hn
    have hpoint (u : E) :
        |tukeyDepth (μs n : Measure E) u - tukeyDepth (μ : Measure E) u| ≤ ε / 2 := by
      have hhalf (v : Metric.sphere (0 : E) 1) :
          |((μs n : Measure E) {z : E | 0 ≤ ⟪(v : E), z - u⟫}).toReal -
            ((μ : Measure E) {z : E | 0 ≤ ⟪(v : E), z - u⟫}).toReal| < ε / 2 := by
        rw [show {z : E | 0 ≤ ⟪(v : E), z - u⟫} = {z : E | ⟪(v : E), u⟫ ≤ ⟪(v : E), z⟫} by
          ext z; simp [inner_sub_right]]; exact hn v ⟪(v : E), u⟫
      have h1 : tukeyDepth (μs n : Measure E) u ≤ tukeyDepth (μ : Measure E) u + ε / 2 := by
        rw [← sub_le_iff_le_add, le_tukeyDepth_iff]; intro v
        linarith [(abs_lt.mp (hhalf v)).2, tukeyDepth_le_measureReal (μs n : Measure E) u v]
      have h2 : tukeyDepth (μ : Measure E) u ≤ tukeyDepth (μs n : Measure E) u + ε / 2 := by
        rw [← sub_le_iff_le_add, le_tukeyDepth_iff]; intro v
        linarith [(abs_lt.mp (hhalf v)).1, tukeyDepth_le_measureReal (μ : Measure E) u v]
      rw [abs_le]; exact ⟨by linarith, by linarith⟩
    have hsup_nn : 0 ≤ iSup (fun u : E ↦
        |tukeyDepth (μs n : Measure E) u - tukeyDepth (μ : Measure E) u|) :=
      Real.iSup_nonneg fun _ ↦ abs_nonneg _
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hsup_nn]
    exact (ciSup_le hpoint).trans_lt (half_lt_self hε)

/-- **Convergence of maximal depth to `1 / 2`.** Under the hypotheses of
`tendsto_iSup_abs_tukeyDepth_sub_zero`, if the limit distribution `μ` attains Tukey depth `1 / 2`
at some center `u₀`, then `sup_{u : E} tukeyDepth (μs n) u → 1 / 2`. -/
theorem tendsto_iSup_tukeyDepth_eq_half
    {ρ : Measure E} [ρ.IsAddHaarMeasure] {μ : ProbabilityMeasure E} {μs : ℕ → ProbabilityMeasure E}
    (hμ_ac : (μ : Measure E) ≪ ρ) (hμ_lim : Tendsto μs atTop (𝓝 μ))
    (hhalf : ∃ u₀ : E, tukeyDepth (μ : Measure E) u₀ = 1 / 2) :
    Tendsto (fun n ↦ iSup (fun u : E ↦ tukeyDepth (μs n : Measure E) u)) atTop (𝓝 (1 / 2)) := by
  obtain ⟨u₀, hu₀⟩ := hhalf
  have htend_abs := tendsto_iSup_abs_tukeyDepth_sub_zero hμ_ac hμ_lim
  rw [Metric.tendsto_nhds] at htend_abs ⊢; intro ε hε
  filter_upwards [htend_abs ε hε] with n hn
  let δ : ℝ := iSup (fun u : E ↦
    |tukeyDepth (μs n : Measure E) u - tukeyDepth (μ : Measure E) u|)
  have hδ_lt : δ < ε := by
    simpa [δ, Real.dist_eq, abs_of_nonneg (Real.iSup_nonneg fun _ ↦ abs_nonneg _)] using hn
  have hbdd_abs : BddAbove (Set.range fun u : E ↦
      |tukeyDepth (μs n : Measure E) u - tukeyDepth (μ : Measure E) u|) :=
    ⟨2, Set.forall_mem_range.2 fun u ↦ by
      rw [abs_le]; constructor <;>
        linarith [tukeyDepth_nonneg (μs n : Measure E) u, tukeyDepth_le_one (μs n : Measure E) u,
          tukeyDepth_nonneg (μ : Measure E) u, tukeyDepth_le_one (μ : Measure E) u]⟩
  have hbdd_n : BddAbove (Set.range fun u : E ↦ tukeyDepth (μs n : Measure E) u) :=
    ⟨1, Set.forall_mem_range.2 fun u ↦ tukeyDepth_le_one (μs n : Measure E) u⟩
  have hupper : iSup (fun u : E ↦ tukeyDepth (μs n : Measure E) u) ≤ 1 / 2 + δ :=
    ciSup_le fun u ↦ by
      linarith [tukeyDepth_le_half_of_ac hμ_ac u, (abs_le.mp (le_ciSup hbdd_abs u)).2]
  have hlower : 1 / 2 - δ ≤ iSup (fun u : E ↦ tukeyDepth (μs n : Measure E) u) := by
    linarith [(abs_le.mp (le_ciSup hbdd_abs u₀)).1, le_ciSup hbdd_n u₀, hu₀]
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith

end UniformConsistency

/-! ### 6. Concrete Two-Dimensional Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- Concrete general-position witness on `EuclideanSpace ℝ (Fin 2)`: the four-point diamond
`{(1, 0), (-1, 0), (0, 1), (0, -1)}` has `InGeneralPosition`, `maxHyperplaneCount = 2`,
empirical Tukey depth `1 / 2` and empirical lower Tukey depth `1 / 2` at the origin `0`, and
Tukey depth `0` at `(2, 0)` outside its convex hull. -/
theorem exists_fin2_diamond_generalPosition_witness :
    ∃ x : Fin 4 → EuclideanSpace ℝ (Fin 2),
      InGeneralPosition x ∧ maxHyperplaneCount x = 2 ∧
      tukeyDepth (TauCeti.Probability.empiricalMeasureOfFintype x :
        Measure (EuclideanSpace ℝ (Fin 2))) 0 = 1 / 2 ∧
      lowerTukeyDepth x 0 = 1 / 2 ∧
      tukeyDepth (TauCeti.Probability.empiricalMeasureOfFintype x :
        Measure (EuclideanSpace ℝ (Fin 2))) (WithLp.toLp 2 ![2, 0]) = 0 := by
  let x : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
    ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![-1, 0],
      WithLp.toLp 2 ![0, 1], WithLp.toLp 2 ![0, -1]]
  have hinner (v : EuclideanSpace ℝ (Fin 2)) (i : Fin 4) :
      ⟪v, x i⟫ = match i with | 0 => v 0 | 1 => -v 0 | 2 => v 1 | 3 => -v 1 := by
    fin_cases i <;>
      simp [x, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  have hsphere_sq (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
      (v : EuclideanSpace ℝ (Fin 2)) 0 ^ 2 + (v : EuclideanSpace ℝ (Fin 2)) 1 ^ 2 = 1 := by
    have h := v.2; rw [Metric.mem_sphere, dist_zero_right] at h
    have hsq : ‖(v : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 := by rw [h]; norm_num
    rwa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs,
      Real.norm_eq_abs, sq_abs] at hsq
  have hgp : InGeneralPosition x := by
    intro v u; have hv_norm := hsphere_sq v
    let S := Finset.univ.filter
      (fun i : Fin 4 ↦ ⟪(v : EuclideanSpace ℝ (Fin 2)), x i - u⟫ = 0)
    rw [show Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 by simp]
    by_cases h01 : (0 : Fin 4) ∈ S ∧ (1 : Fin 4) ∈ S
    · have h0 := h01.1; have h1 := h01.2
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, inner_sub_right, hinner] at h0 h1
      have hv0 : (v : EuclideanSpace ℝ (Fin 2)) 0 = 0 := by linarith
      have hu0 : ⟪(v : EuclideanSpace ℝ (Fin 2)), u⟫ = 0 := by linarith
      have hv1 : (v : EuclideanSpace ℝ (Fin 2)) 1 ≠ 0 := fun h ↦ by
        rw [hv0, h] at hv_norm; norm_num at hv_norm
      exact (Finset.card_le_card (s := S) (t := {0, 1}) fun i hi ↦ by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, inner_sub_right, hinner,
          hu0, sub_zero] at hi; fin_cases i <;> simp_all).trans (by decide)
    · by_cases h23 : (2 : Fin 4) ∈ S ∧ (3 : Fin 4) ∈ S
      · have h2 := h23.1; have h3 := h23.2
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, inner_sub_right,
          hinner] at h2 h3
        have hv1 : (v : EuclideanSpace ℝ (Fin 2)) 1 = 0 := by linarith
        have hu0 : ⟪(v : EuclideanSpace ℝ (Fin 2)), u⟫ = 0 := by linarith
        have hv0 : (v : EuclideanSpace ℝ (Fin 2)) 0 ≠ 0 := fun h ↦ by
          rw [h, hv1] at hv_norm; norm_num at hv_norm
        exact (Finset.card_le_card (s := S) (t := {2, 3}) fun i hi ↦ by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, inner_sub_right, hinner,
            hu0, sub_zero] at hi; fin_cases i <;> simp_all).trans (by decide)
      · have hcard_pair {a b : Fin 4} (hab : ¬ (a ∈ S ∧ b ∈ S)) : (S ∩ {a, b}).card ≤ 1 := by
          by_cases ha : a ∈ S
          · have hb : b ∉ S := fun hb ↦ hab ⟨ha, hb⟩
            exact (Finset.card_le_card (s := S ∩ {a, b}) (t := {a}) fun i hi ↦ by
              rcases Finset.mem_inter.mp hi with ⟨hiS, hiab⟩
              simp only [Finset.mem_insert, Finset.mem_singleton] at hiab ⊢
              rcases hiab with rfl | rfl; exacts [rfl, absurd hiS hb]).trans (by simp)
          · exact (Finset.card_le_card (s := S ∩ {a, b}) (t := {b}) fun i hi ↦ by
              rcases Finset.mem_inter.mp hi with ⟨hiS, hiab⟩
              simp only [Finset.mem_insert, Finset.mem_singleton] at hiab ⊢
              rcases hiab with rfl | rfl; exacts [absurd hiS ha, rfl]).trans (by simp)
        have hsplit : S = (S ∩ {0, 1}) ∪ (S ∩ {2, 3}) := by ext i; fin_cases i <;> simp
        calc S.card = ((S ∩ {0, 1}) ∪ (S ∩ {2, 3})).card := by rw [← hsplit]
          _ ≤ (S ∩ {0, 1}).card + (S ∩ {2, 3}).card := Finset.card_union_le _ _
          _ ≤ 1 + 1 := add_le_add (hcard_pair h01) (hcard_pair h23)
  let v0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hv0_sph : v0 ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    simp [v0, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  have hmax : maxHyperplaneCount x = 2 := by
    apply le_antisymm (by simpa using hgp.maxHyperplaneCount_le)
    have hcard2 : (Finset.univ.filter (fun i : Fin 4 ↦ ⟪v0, x i - 0⟫ = 0)).card = 2 := by
      rw [show Finset.univ.filter (fun i : Fin 4 ↦ ⟪v0, x i - 0⟫ = 0) = {2, 3} by
        ext i; fin_cases i <;> simp [v0, x, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
          Fin.sum_univ_two]]; decide
    calc 2 = (Finset.univ.filter (fun i : Fin 4 ↦ ⟪v0, x i - 0⟫ = 0)).card := hcard2.symm
      _ ≤ maxHyperplaneCount x := card_filter_inner_eq_zero_le_maxHyperplaneCount x ⟨v0, hv0_sph⟩ 0
  let vdiag : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 ![Real.sqrt (1 / 2), Real.sqrt (1 / 2)]
  have hvdiag_sph : vdiag ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [vdiag, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
    rw [Real.sq_sqrt (by norm_num)]; norm_num
  have hdepth0 : tukeyDepth (TauCeti.Probability.empiricalMeasureOfFintype x :
      Measure (EuclideanSpace ℝ (Fin 2))) 0 = 1 / 2 := by
    apply le_antisymm
    · have hle := tukeyDepth_le_measureReal
        (TauCeti.Probability.empiricalMeasureOfFintype x : Measure (EuclideanSpace ℝ (Fin 2)))
        0 ⟨vdiag, hvdiag_sph⟩
      rw [measureReal_empiricalMeasureOfFintype_halfspace, Fintype.card_fin] at hle
      have hcard_eq : (Finset.univ.filter (fun i : Fin 4 ↦ 0 ≤ ⟪vdiag, x i - 0⟫)).card = 2 := by
        rw [show Finset.univ.filter (fun i : Fin 4 ↦ 0 ≤ ⟪vdiag, x i - 0⟫) = {0, 2} by
          ext i; fin_cases i <;> simp [vdiag, hinner, sub_zero]]; decide
      have hle' : tukeyDepth (TauCeti.Probability.empiricalMeasureOfFintype x :
          Measure (EuclideanSpace ℝ (Fin 2))) 0 ≤ ((2 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) := by
        rwa [hcard_eq] at hle
      exact hle'.trans (by norm_num)
    · rw [le_tukeyDepth_iff]; intro v
      rw [measureReal_empiricalMeasureOfFintype_halfspace, Fintype.card_fin]
      let S := Finset.univ.filter
        (fun i : Fin 4 ↦ 0 ≤ ⟪(v : EuclideanSpace ℝ (Fin 2)), x i - 0⟫)
      have h01 : 1 ≤ (S ∩ {0, 1}).card := by
        rcases le_total 0 ((v : EuclideanSpace ℝ (Fin 2)) 0) with hpos | hneg
        · exact Finset.card_pos.2 ⟨0, by simp [S, hinner, hpos]⟩
        · exact Finset.card_pos.2 ⟨1, by simp [S, hinner, hneg]⟩
      have h23 : 1 ≤ (S ∩ {2, 3}).card := by
        rcases le_total 0 ((v : EuclideanSpace ℝ (Fin 2)) 1) with hpos | hneg
        · exact Finset.card_pos.2 ⟨2, by simp [S, hinner, hpos]⟩
        · exact Finset.card_pos.2 ⟨3, by simp [S, hinner, hneg]⟩
      have hdisj : Disjoint (S ∩ {0, 1}) (S ∩ {2, 3}) := by
        rw [Finset.disjoint_left]; intro i hi1 hi2; fin_cases i <;> simp at hi1 hi2
      have hcard_ge : 2 ≤ S.card := le_trans (add_le_add h01 h23) <|
        (Finset.card_union_of_disjoint hdisj).symm ▸
          Finset.card_le_card (Finset.union_subset Finset.inter_subset_left
            Finset.inter_subset_left)
      have hcast : (2 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hcard_ge
      linarith
  have hlower0 : lowerTukeyDepth x 0 = 1 / 2 := by
    rw [lowerTukeyDepth_eq_one_div_add_sInf_strict (by norm_num)]
    have h4 : ((4 : ℕ) : ℝ) = 4 := by norm_num
    rw [h4]; apply le_antisymm
    · have hcsInf : sInf ((fun v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
          ((Finset.univ.filter (fun i : Fin 4 ↦
            0 < ⟪(v : EuclideanSpace ℝ (Fin 2)), x i - 0⟫)).card : ℝ) / 4) '' Set.univ) ≤
          ((Finset.univ.filter (fun i : Fin 4 ↦ 0 < ⟪v0, x i - 0⟫)).card : ℝ) / 4 :=
        csInf_le ⟨0, Set.forall_mem_image.2 fun _ _ ↦ div_nonneg (Nat.cast_nonneg _)
          (by norm_num)⟩ ⟨⟨v0, hv0_sph⟩, Set.mem_univ _, rfl⟩
      have hcard1 : (Finset.univ.filter (fun i : Fin 4 ↦ 0 < ⟪v0, x i - 0⟫)).card = 1 := by
        rw [show Finset.univ.filter (fun i : Fin 4 ↦ 0 < ⟪v0, x i - 0⟫) = {0} by
          ext i; fin_cases i <;> simp [v0, hinner, sub_zero]]; decide
      rw [hcard1, Nat.cast_one] at hcsInf; linarith
    · have hle_sInf : (1 / 4 : ℝ) ≤ sInf ((fun v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
          ((Finset.univ.filter (fun i : Fin 4 ↦
            0 < ⟪(v : EuclideanSpace ℝ (Fin 2)), x i - 0⟫)).card : ℝ) / 4) '' Set.univ) := by
        refine le_csInf ⟨_, ⟨⟨vdiag, hvdiag_sph⟩, Set.mem_univ _, rfl⟩⟩ ?_
        rintro _ ⟨v, -, rfl⟩; have hv_norm := hsphere_sq v
        have hpos1 : 1 ≤ (Finset.univ.filter (fun i : Fin 4 ↦
            0 < ⟪(v : EuclideanSpace ℝ (Fin 2)), x i - 0⟫)).card := by
          by_cases hv0 : (v : EuclideanSpace ℝ (Fin 2)) 0 = 0
          · have hv1_sq : (v : EuclideanSpace ℝ (Fin 2)) 1 ^ 2 = 1 := by
              rw [hv0] at hv_norm; linarith
            rcases lt_or_gt_of_ne (show (v : EuclideanSpace ℝ (Fin 2)) 1 ≠ 0 from fun h ↦ by
                rw [h] at hv1_sq; norm_num at hv1_sq) with hv1_neg | hv1_pos
            · exact Finset.card_pos.2 ⟨3, by simp [hinner, hv1_neg]⟩
            · exact Finset.card_pos.2 ⟨2, by simp [hinner, hv1_pos]⟩
          · rcases lt_or_gt_of_ne hv0 with hv0_neg | hv0_pos
            · exact Finset.card_pos.2 ⟨1, by simp [hinner, hv0_neg]⟩
            · exact Finset.card_pos.2 ⟨0, by simp [hinner, hv0_pos]⟩
        have hcast : (1 : ℝ) ≤ ((Finset.univ.filter (fun i : Fin 4 ↦
            0 < ⟪(v : EuclideanSpace ℝ (Fin 2)), x i - 0⟫)).card : ℝ) := by
          exact_mod_cast hpos1
        linarith
      linarith
  have hdepth20 : tukeyDepth (TauCeti.Probability.empiricalMeasureOfFintype x :
      Measure (EuclideanSpace ℝ (Fin 2))) (WithLp.toLp 2 ![2, 0]) = 0 := by
    apply le_antisymm _ (tukeyDepth_nonneg _ _)
    have hle := tukeyDepth_le_measureReal
      (TauCeti.Probability.empiricalMeasureOfFintype x : Measure (EuclideanSpace ℝ (Fin 2)))
      (WithLp.toLp 2 ![2, 0]) ⟨v0, hv0_sph⟩
    rw [measureReal_empiricalMeasureOfFintype_halfspace, Fintype.card_fin] at hle
    have hfilt : Finset.univ.filter (fun i : Fin 4 ↦
        0 ≤ ⟪v0, x i - WithLp.toLp 2 ![2, 0]⟫) = ∅ := by
      ext i; fin_cases i <;> simp [v0, x, inner_sub_right,
        EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]; norm_num
    rw [hfilt] at hle; simpa using hle
  exact ⟨x, hgp, hmax, hdepth0, hlower0, hdepth20⟩

/-- Concrete absolutely continuous witness on `EuclideanSpace ℝ (Fin 2)`: the normalized uniform
measure on the closed unit ball `Metric.closedBall 0 1` is a Borel probability measure absolutely
continuous with respect to `volume` whose Tukey depth at the origin equals `1 / 2`. -/
theorem exists_fin2_ac_tukeyDepth_half_witness :
    ∃ μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin 2)),
      (μ : Measure (EuclideanSpace ℝ (Fin 2))) ≪ volume ∧
      tukeyDepth (μ : Measure (EuclideanSpace ℝ (Fin 2))) 0 = 1 / 2 := by
  let B : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
  have hB_pos : 0 < volume B := Metric.measure_closedBall_pos volume 0 zero_lt_one
  have hB_top : volume B ≠ ∞ := (Metric.isBounded_closedBall.measure_lt_top).ne
  let ν : Measure (EuclideanSpace ℝ (Fin 2)) := (volume B)⁻¹ • (volume.restrict B)
  have hν_prob : IsProbabilityMeasure ν := ⟨by
    simp only [ν, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    exact ENNReal.inv_mul_cancel hB_pos.ne' hB_top⟩
  let μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin 2)) := ⟨ν, hν_prob⟩
  have hμ_ac : (μ : Measure (EuclideanSpace ℝ (Fin 2))) ≪ volume :=
    (Measure.restrict_le_self.absolutelyContinuous).smul_left _
  have hν_neg : ν.map Neg.neg = ν := by
    have hmp := (LinearIsometryEquiv.neg ℝ :
      EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)).measurePreserving
    ext s hs
    rw [Measure.map_apply continuous_neg.measurable hs]
    simp only [ν, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      Measure.restrict_apply (continuous_neg.measurable hs), Measure.restrict_apply hs]
    congr 1
    have hpre : Neg.neg ⁻¹' s ∩ B = Neg.neg ⁻¹' (s ∩ B) := by
      ext z; simp [B, Metric.mem_closedBall, dist_zero_right]
    have hneg : (Neg.neg : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) =
        (LinearIsometryEquiv.neg ℝ :
          EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)) := rfl
    rw [hpre, ← Measure.map_apply continuous_neg.measurable (hs.inter measurableSet_closedBall),
      hneg, hmp.map_eq]
  have hdepth : tukeyDepth (μ : Measure (EuclideanSpace ℝ (Fin 2))) 0 = 1 / 2 := by
    apply le_antisymm (tukeyDepth_le_half_of_ac hμ_ac 0)
    rw [le_tukeyDepth_iff]; intro v
    let H₁ : Set (EuclideanSpace ℝ (Fin 2)) := {z | 0 ≤ ⟪(v : EuclideanSpace ℝ (Fin 2)), z - 0⟫}
    let H₂ : Set (EuclideanSpace ℝ (Fin 2)) := {z | 0 ≤ ⟪-(v : EuclideanSpace ℝ (Fin 2)), z - 0⟫}
    have heq_mass : ν H₁ = ν H₂ := by
      have hpre : Neg.neg ⁻¹' H₁ = H₂ := by
        ext z; simp [H₁, H₂, sub_zero, inner_neg_left, inner_neg_right]
      calc ν H₁ = (ν.map Neg.neg) H₁ := by rw [hν_neg]
        _ = ν (Neg.neg ⁻¹' H₁) := Measure.map_apply continuous_neg.measurable
            (measurableSet_halfspace (v : EuclideanSpace ℝ (Fin 2)) 0)
        _ = ν H₂ := by rw [hpre]
    have hv_ne : (v : EuclideanSpace ℝ (Fin 2)) ≠ 0 := fun h0 ↦ by
      have hv := v.2; simp only [Metric.mem_sphere, dist_zero_right, h0, norm_zero] at hv
      exact zero_ne_one hv
    have hinter_null : ν (H₁ ∩ H₂) = 0 := by
      dsimp [H₁, H₂]; rw [halfspace_inter_neg]
      exact hμ_ac (Measure.addHaar_setOf_inner_eq volume hv_ne ⟪(0 : EuclideanSpace ℝ (Fin 2)), v⟫)
    have hadd := measureReal_union_add_inter (μ := ν) (s := H₁) (t := H₂)
      (measurableSet_halfspace (-(v : EuclideanSpace ℝ (Fin 2))) 0)
      (measure_ne_top ν H₁) (measure_ne_top ν H₂)
    dsimp [H₁, H₂] at hadd hinter_null
    rw [halfspace_union_neg, probReal_univ, measureReal_def, hinter_null, ENNReal.toReal_zero,
      add_zero] at hadd
    have heq_real : (ν H₁).toReal = (ν H₂).toReal := congrArg ENNReal.toReal heq_mass
    dsimp [H₁, H₂] at heq_real; change 1 / 2 ≤ (ν H₁).toReal
    linarith [show ν.real H₁ = (ν H₁).toReal from rfl, show ν.real H₂ = (ν H₂).toReal from rfl]
  exact ⟨μ, hμ_ac, hdepth⟩

end NonVacuityWitnesses

end ProbabilityTheory

end
