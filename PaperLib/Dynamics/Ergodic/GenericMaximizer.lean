/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Circle.ExpandingMap
public import PaperLib.Dynamics.Ergodic.BouschMane
public import PaperLib.Dynamics.Ergodic.UniqueErgodicity
public import PaperLib.Dynamics.Ergodic.UniqueMaximizer
public import PaperLib.Dynamics.IntervalMap.BetaTransformation
public import Mathlib.Topology.GDelta.Basic

import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import TauCeti.Analysis.Holder.Algebra

/-!
# Generic Unique Maximizers, Bousch–Mañé Subcohomology, and Metric Uniform Expansion

Generic unique maximization in `TauCeti.HolderSpace α X ℝ` and strict ergodicity on support for
continuous, snowflake-rectifiable, and metric uniformly expanding maps on compact metric spaces.

## Main definitions

* `PaperLib.Dynamics.maxErgodicIntegral`: maximum ergodic integral over invariant Borel
  probability measures.
* `PaperLib.Dynamics.maximizingProbMeasures`: set of invariant probability measures attaining
  `PaperLib.Dynamics.maxErgodicIntegral`.
* `PaperLib.Dynamics.IsMetricUniformlyExpanding`: metric uniform expansion with factor `σ > 1`
  at scale `δ > 0`.
* `PaperLib.Dynamics.chainSum`: total `d`-weight along consecutive pairs of a list.
* `PaperLib.Dynamics.IsLengthMetric`: length metric spaces via finite `η`-chains.

## Main results

* `PaperLib.Dynamics.exists_holderSpace_norm_sub_lt`: supremum-norm density of
  `TauCeti.HolderSpace α X ℝ` in `C(X, ℝ)` for `α ≤ 1` on compact metric spaces.
* `PaperLib.Dynamics.isCompact_maximizingProbMeasures`,
  `PaperLib.Dynamics.nonempty_maximizingProbMeasures`,
  `PaperLib.Dynamics.exists_ergodic_mem_maximizingProbMeasures`: compactness, nonemptiness, and
  existence of an ergodic maximizing measure.
* `PaperLib.Dynamics.isGDelta_unique_maximizingProbMeasures_holderSpace`,
  `PaperLib.Dynamics.dense_unique_maximizingProbMeasures_holderSpace`: residuality (`Dense` and
  `IsGδ`) of uniquely maximized `α`-Hölder observables (`α ≤ 1`).
* `PaperLib.Dynamics.mapsTo_support_of_measurePreserving`,
  `PaperLib.Dynamics.isStrictlyErgodic_restrict_support_of_subcohomology`,
  `PaperLib.Dynamics.exists_coboundary_holder_of_isRectifiableWith_map`,
  `PaperLib.Dynamics.isStrictlyErgodic_restrict_support_of_isRectifiableWith`: strict ergodicity
  on support from continuous subcohomology and Bousch–Mañé snowflake rectifiability.
* `PaperLib.Dynamics.IsMetricUniformlyExpanding`: `.isOpenMap`, `.isRectifiableWith_snowflake`,
  `.exists_coboundary_holder`, `.isStrictlyErgodic_restrict_support_of_unique_maximizer`, and
  `.isTopologicallyExact`, together with `PaperLib.Dynamics.isLengthMetric_unitAddCircle` and
  `circleMulMap 2` / `id` theorems on `UnitAddCircle`.

## References

* T. Bousch, *Le lemme de Mañé–Conze–Guivarc'h pour les systèmes amphidynamiques rectifiables*,
  Ann. Fac. Sci. Toulouse Math. (6) **20** (2011), no. 1, 1–14.
* O. Jenkinson, *Ergodic optimization*, Discrete Contin. Dyn. Syst. **15** (2006), no. 1,
  197–224.
* P. Walters, *An Introduction to Ergodic Theory*, Graduate Texts in Mathematics **79**,
  Springer-Verlag, New York, 1982, ISBN 0-387-90599-5, doi:10.1007/978-1-4612-5775-2.

## Tags

ergodic optimization, generic unique maximizer, Bousch-Mañé lemma, strict ergodicity,
metric uniform expansion, length metric
-/

public section

open Filter MeasureTheory Set TopologicalSpace
open scoped BoundedContinuousFunction ENNReal NNReal Topology

namespace PaperLib.Dynamics

open _root_.Dynamics

/-! ### 1. Supremum-norm density of `TauCeti.HolderSpace α X ℝ` in `C(X, ℝ)` -/
section HolderDensity

private noncomputable def holderToContinuousMapAlgHom {X : Type*} [MetricSpace X] (α : ℝ≥0) :
    TauCeti.HolderSpace α X ℝ →ₐ[ℝ] C(X, ℝ) where
  toFun g := ⟨g, g.continuous⟩
  map_one' := by ext x; simp
  map_mul' _ _ := by ext x; simp
  map_zero' := by ext x; simp
  map_add' _ _ := by ext x; simp
  commutes' _ := by ext x; simp [Algebra.algebraMap_eq_smul_one]

/-- On a compact metric space `X` with `α ≤ 1`, `TauCeti.HolderSpace α X ℝ` is supremum-norm
dense in `C(X, ℝ)`. -/
theorem exists_holderSpace_norm_sub_lt {X : Type*} [MetricSpace X] [CompactSpace X]
    {α : ℝ≥0} [Fact (α ≤ 1)] (f : C(X, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : TauCeti.HolderSpace α X ℝ, ‖f - ⟨g, g.continuous⟩‖ < ε := by
  let A : Subalgebra ℝ C(X, ℝ) := (holderToContinuousMapAlgHom (X := X) α).range
  have hsep : A.SeparatesPoints := by
    intro x y hxy; let d : X → ℝ := fun z ↦ dist x z
    have hd_lip : LipschitzWith 1 d := LipschitzWith.of_dist_le_mul fun a b ↦ by
      simpa only [d, NNReal.coe_one, one_mul, Real.dist_eq, dist_comm x] using abs_dist_sub_le a b x
    let bcf := BoundedContinuousFunction.mkOfCompact ⟨d, continuous_const.dist continuous_id⟩
    have hd_mem : MemHolder α (bcf : X → ℝ) := (hd_lip.holderWith.memHolder).of_le Fact.out
    let g := TauCeti.HolderSpace.ofBoundedContinuousFunction bcf hd_mem
    refine ⟨_, ⟨holderToContinuousMapAlgHom α g, ⟨g, rfl⟩, rfl⟩, ?_⟩; change g x ≠ g y
    have hgx : g x = 0 := by
      dsimp only [g]; rw [TauCeti.HolderSpace.ofBoundedContinuousFunction_apply]; simp [bcf, d]
    have hgy : g y = dist x y := by
      dsimp only [g]; rw [TauCeti.HolderSpace.ofBoundedContinuousFunction_apply]; simp [bcf, d]
    rw [hgx, hgy]; exact Ne.symm (dist_ne_zero.mpr hxy)
  obtain ⟨h, hh_lt⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuousMap_of_separatesPoints A hsep f ε hε
  rcases h.2 with ⟨g, hg⟩
  exact ⟨g, by rwa [show (⟨g, g.continuous⟩ : C(X, ℝ)) = (h : C(X, ℝ)) from hg, norm_sub_rev]⟩

end HolderDensity

/-! ### 2. Maximizing probability measures for continuous observables -/

section MaximizingMeasures

private lemma integrable_continuousMap_prob {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (μ : ProbabilityMeasure X) (φ : C(X, ℝ)) :
    Integrable φ (μ : Measure X) :=
  φ.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace φ)

/-- Maximum ergodic integral `sup_{μ ∈ invariantProbMeasures T} ∫ φ dμ` of `φ : C(X, ℝ)`. -/
@[expose] noncomputable def maxErgodicIntegral {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (T : X → X) (φ : C(X, ℝ)) : ℝ :=
  sSup ((fun μ : ProbabilityMeasure X ↦ ∫ x, φ x ∂(μ : Measure X)) '' invariantProbMeasures T)

/-- Definitional unfolding of `PaperLib.Dynamics.maxErgodicIntegral`. -/
lemma maxErgodicIntegral_def {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (T : X → X) (φ : C(X, ℝ)) :
    maxErgodicIntegral T φ =
      sSup ((fun μ : ProbabilityMeasure X ↦ ∫ x, φ x ∂(μ : Measure X)) ''
        invariantProbMeasures T) := rfl

/-- Every `T`-invariant probability measure `μ` satisfies `∫ φ dμ ≤ maxErgodicIntegral T φ`. -/
theorem integral_le_maxErgodicIntegral {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {T : X → X} (φ : C(X, ℝ))
    {μ : ProbabilityMeasure X} (hμ : μ ∈ invariantProbMeasures T) :
    ∫ x, φ x ∂(μ : Measure X) ≤ maxErgodicIntegral T φ := by
  have := nonempty_of_isProbabilityMeasure (μ : Measure X)
  obtain ⟨C, hC⟩ := isCompact_univ.bddAbove_image φ.continuous.continuousOn
  refine le_csSup ⟨C, ?_⟩ ⟨μ, hμ, rfl⟩; rintro _ ⟨ν, -, rfl⟩
  simpa only [integral_const, probReal_univ, smul_eq_mul, one_mul] using integral_mono
    (integrable_continuousMap_prob ν φ) (integrable_const C) fun x ↦ hC ⟨x, Set.mem_univ x, rfl⟩

/-- Relation `maxErgodicIntegral T φ = -minErgodicAvg T (-φ)`. -/
theorem maxErgodicIntegral_eq_neg_minErgodicAvg_neg {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] (T : X → X) (φ : C(X, ℝ)) :
    maxErgodicIntegral T φ = -minErgodicAvg T (fun x ↦ -φ x) := by
  rw [minErgodicAvg_def, Real.sInf_def, neg_neg, maxErgodicIntegral_def]; congr 1; ext r
  simp only [Set.mem_neg, Set.mem_image, integral_neg]
  exact ⟨fun ⟨μ, hμ, h⟩ ↦ ⟨μ, hμ, by linarith⟩, fun ⟨μ, hμ, h⟩ ↦ ⟨μ, hμ, by linarith⟩⟩

/-- Set of `T`-invariant Borel probability measures attaining `maxErgodicIntegral T φ`. -/
@[expose] def maximizingProbMeasures {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (T : X → X) (φ : C(X, ℝ)) : Set (ProbabilityMeasure X) :=
  {μ ∈ invariantProbMeasures T | ∫ x, φ x ∂(μ : Measure X) = maxErgodicIntegral T φ}

/-- Definitional unfolding of `PaperLib.Dynamics.maximizingProbMeasures`. -/
lemma maximizingProbMeasures_def {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (T : X → X) (φ : C(X, ℝ)) : maximizingProbMeasures T φ =
      {μ ∈ invariantProbMeasures T | ∫ x, φ x ∂(μ : Measure X) = maxErgodicIntegral T φ} := rfl

/-- Membership characterization for `PaperLib.Dynamics.maximizingProbMeasures`. -/
@[grind =] lemma mem_maximizingProbMeasures_iff {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] {T : X → X} {φ : C(X, ℝ)} {μ : ProbabilityMeasure X} :
    μ ∈ maximizingProbMeasures T φ ↔
      μ ∈ invariantProbMeasures T ∧ ∫ x, φ x ∂(μ : Measure X) = maxErgodicIntegral T φ := Iff.rfl

private lemma continuous_integral_continuousMap_prob {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] (φ : C(X, ℝ)) :
    Continuous (fun μ : ProbabilityMeasure X ↦ ∫ x, φ x ∂(μ : Measure X)) :=
  ProbabilityMeasure.continuous_integral_boundedContinuousFunction
    (ContinuousMap.equivBoundedOfCompact X ℝ φ)

/-- Weak-$*$ compactness of `PaperLib.Dynamics.maximizingProbMeasures T φ`. -/
theorem isCompact_maximizingProbMeasures {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] [HasOuterApproxClosed X] [MeasurableSpace X] [BorelSpace X]
    {T : X → X} (hT : Continuous T) (φ : C(X, ℝ)) : IsCompact (maximizingProbMeasures T φ) := by
  rw [show maximizingProbMeasures T φ = invariantProbMeasures T ∩ {μ : ProbabilityMeasure X |
    ∫ x, φ x ∂(μ : Measure X) = maxErgodicIntegral T φ} from by
      ext μ; simp [mem_maximizingProbMeasures_iff]]
  exact (isCompact_invariantProbMeasures hT).inter_right
    (isClosed_eq (continuous_integral_continuousMap_prob φ) continuous_const)

/-- Nonemptiness of `PaperLib.Dynamics.maximizingProbMeasures T φ`. -/
theorem nonempty_maximizingProbMeasures {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] [HasOuterApproxClosed X] [MeasurableSpace X] [BorelSpace X] [Nonempty X]
    {T : X → X} (hT : Continuous T) (φ : C(X, ℝ)) : (maximizingProbMeasures T φ).Nonempty := by
  obtain ⟨μ, hμ_inv, hμ_max⟩ := (isCompact_invariantProbMeasures hT).exists_isMaxOn
    (nonempty_invariantProbMeasures hT) (continuous_integral_continuousMap_prob φ).continuousOn
  exact ⟨μ, hμ_inv, le_antisymm (integral_le_maxErgodicIntegral φ hμ_inv)
    (csSup_le ((nonempty_invariantProbMeasures hT).image _)
      (by rintro _ ⟨ν, hν, rfl⟩; exact hμ_max hν))⟩

/-- Every continuous observable `φ : C(X, ℝ)` admits an ergodic maximizing probability measure. -/
theorem exists_ergodic_mem_maximizingProbMeasures {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] [HasOuterApproxClosed X] [MeasurableSpace X] [BorelSpace X] [Nonempty X]
    {T : X → X} (hT : Continuous T) (φ : C(X, ℝ)) :
    ∃ μ ∈ maximizingProbMeasures T φ, Ergodic T (μ : Measure X) := by
  let _instLC : LocallyConvexSpace ℝ (WeakDual ℝ (X →ᵇ ℝ)) :=
    weakDual_locallyConvexSpace (X →ᵇ ℝ)
  obtain ⟨y, hy⟩ := ((isCompact_maximizingProbMeasures hT φ).image
    continuous_toWeakDualBCF).extremePoints_nonempty
    ((nonempty_maximizingProbMeasures hT φ).image _)
  rcases hy.1 with ⟨μ, hμ_max, rfl⟩; refine ⟨μ, hμ_max, ?_⟩
  rw [← mem_ergodicProbMeasures_iff, mem_ergodicProbMeasures_iff_mem_extremePoints,
    mem_extremePoints_iff_left]
  refine ⟨⟨μ, hμ_max.1, rfl⟩, ?_⟩
  rintro _ ⟨ν₁, hν₁, rfl⟩ _ ⟨ν₂, hν₂, rfl⟩ ⟨a, b, ha, hb, hab, hcomb⟩
  have hval := DFunLike.congr_fun hcomb (ContinuousMap.equivBoundedOfCompact X ℝ φ)
  change a * ∫ x, φ x ∂(ν₁ : Measure X) + b * ∫ x, φ x ∂(ν₂ : Measure X) =
    ∫ x, φ x ∂(μ : Measure X) at hval
  rw [hμ_max.2] at hval
  have hle₁ := integral_le_maxErgodicIntegral φ hν₁
  have hle₂ := integral_le_maxErgodicIntegral φ hν₂
  have hM : maxErgodicIntegral T φ =
      a * maxErgodicIntegral T φ + b * maxErgodicIntegral T φ := by rw [← add_mul, hab, one_mul]
  have heq_of : ∀ {ρ₁ ρ₂ : ProbabilityMeasure X} {c₁ c₂ : ℝ}, 0 < c₁ → 0 ≤ c₂ →
      ∫ x, φ x ∂(ρ₁ : Measure X) ≤ maxErgodicIntegral T φ →
      ∫ x, φ x ∂(ρ₂ : Measure X) ≤ maxErgodicIntegral T φ →
      c₁ * ∫ x, φ x ∂(ρ₁ : Measure X) + c₂ * ∫ x, φ x ∂(ρ₂ : Measure X) =
        c₁ * maxErgodicIntegral T φ + c₂ * maxErgodicIntegral T φ →
      ∫ x, φ x ∂(ρ₁ : Measure X) = maxErgodicIntegral T φ := fun hc₁ hc₂ h1 h2 h ↦ by
    by_contra hne
    linarith [mul_lt_mul_of_pos_left (lt_of_le_of_ne h1 hne) hc₁, mul_le_mul_of_nonneg_left h2 hc₂]
  exact hy.2 ⟨ν₁, ⟨hν₁, heq_of ha hb.le hle₁ hle₂ (by linarith)⟩, rfl⟩
    ⟨ν₂, ⟨hν₂, heq_of hb ha.le hle₂ hle₁ (by linarith)⟩, rfl⟩ ⟨a, b, ha, hb, hab, hcomb⟩

end MaximizingMeasures

/-! ### 3. Generic unique maximizer theorem in `TauCeti.HolderSpace α X ℝ` -/

section GenericUniqueMaximizer

private lemma norm_continuousMap_sub_le_holder {X : Type*} [MetricSpace X] [CompactSpace X]
    {α : ℝ≥0} (φ ψ : TauCeti.HolderSpace α X ℝ) :
    ‖(⟨φ, φ.continuous⟩ : C(X, ℝ)) - ⟨ψ, ψ.continuous⟩‖ ≤ ‖φ - ψ‖ :=
  (ContinuousMap.norm_le _ (norm_nonneg (φ - ψ))).mpr fun x ↦ (φ - ψ).norm_apply_le x

private lemma abs_integral_continuousMap_sub_le {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (μ : ProbabilityMeasure X) (φ ψ : C(X, ℝ)) :
    |∫ x, φ x ∂(μ : Measure X) - ∫ x, ψ x ∂(μ : Measure X)| ≤ ‖φ - ψ‖ := by
  rw [← integral_sub (integrable_continuousMap_prob μ φ) (integrable_continuousMap_prob μ ψ)]
  refine abs_integral_le_integral_abs.trans ((integral_mono
    (integrable_continuousMap_prob μ (φ - ψ)).abs (integrable_const _)
    fun x ↦ (φ - ψ).norm_coe_le_norm x).trans_eq (by simp))

private lemma abs_maxErgodicIntegral_sub_le {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] [HasOuterApproxClosed X] [MeasurableSpace X] [BorelSpace X] [Nonempty X]
    {T : X → X} (hT : Continuous T) (φ ψ : C(X, ℝ)) :
    |maxErgodicIntegral T φ - maxErgodicIntegral T ψ| ≤ ‖φ - ψ‖ := by
  have hhalf : ∀ f g : C(X, ℝ), maxErgodicIntegral T f - maxErgodicIntegral T g ≤ ‖f - g‖ :=
    fun f g ↦ by
      obtain ⟨μ, hμ⟩ := nonempty_maximizingProbMeasures hT f
      linarith [hμ.2, integral_le_maxErgodicIntegral g hμ.1,
        (le_abs_self _).trans (abs_integral_continuousMap_sub_le μ f g)]
  exact abs_sub_le_iff.mpr ⟨hhalf φ ψ, by simpa [norm_sub_rev] using hhalf ψ φ⟩

private lemma continuous_weakStarSeqDist_of_norm_le_one {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] {γ : ℕ → C(X, ℝ)}
    (hγ : ∀ i, ‖γ i‖ ≤ 1) : Continuous fun p : ProbabilityMeasure X × ProbabilityMeasure X ↦
      weakStarSeqDist γ p.1 p.2 := by
  simp_rw [weakStarSeqDist_def]
  refine continuous_tsum (fun i ↦ continuous_const.mul ((continuous_abs.comp
      (((continuous_integral_continuousMap_prob (γ i)).comp continuous_fst).sub
        ((continuous_integral_continuousMap_prob (γ i)).comp continuous_snd)))))
    (summable_geometric_of_lt_one (show (0 : ℝ) ≤ (2 : ℝ)⁻¹ by norm_num) (by norm_num))
    fun i p ↦ ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have h1 := abs_integral_continuousMap_sub_le p.1 (γ i) 0
  have h2 := abs_integral_continuousMap_sub_le p.2 (γ i) 0
  simp only [sub_zero, ContinuousMap.coe_zero, Pi.zero_apply, integral_zero] at h1 h2
  have hsub : |∫ x, γ i x ∂(p.1 : Measure X) - ∫ x, γ i x ∂(p.2 : Measure X)| ≤ 2 := by
    linarith [abs_sub (∫ x, γ i x ∂(p.1 : Measure X)) (∫ x, γ i x ∂(p.2 : Measure X)), hγ i]
  exact (mul_le_mul_of_nonneg_left hsub (by positivity)).trans_eq (by rw [pow_succ']; ring)

private lemma mem_maximizingProbMeasures_of_tendsto {X : Type*} [MetricSpace X] [CompactSpace X]
    [Nonempty X] [MeasurableSpace X] [BorelSpace X] {α : ℝ≥0} {T : X → X} (hT : Continuous T)
    {φseq : ℕ → TauCeti.HolderSpace α X ℝ} {φ₀ : TauCeti.HolderSpace α X ℝ}
    (hφ : Tendsto φseq atTop (𝓝 φ₀))
    {μseq : ℕ → ProbabilityMeasure X} {μ₀ : ProbabilityMeasure X}
    (hμ : Tendsto μseq atTop (𝓝 μ₀))
    (hmax : ∀ k, μseq k ∈ maximizingProbMeasures T ⟨φseq k, (φseq k).continuous⟩) :
    μ₀ ∈ maximizingProbMeasures T ⟨φ₀, φ₀.continuous⟩ := by
  refine ⟨(isClosed_invariantProbMeasures hT).mem_of_tendsto hμ
    (Eventually.of_forall fun k ↦ (hmax k).1), ?_⟩
  have h_lhs : Tendsto (fun k ↦ ∫ x, (φseq k) x ∂(μseq k : Measure X)) atTop
      (𝓝 (∫ x, φ₀ x ∂(μ₀ : Measure X))) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    have h1 : ∀ᶠ k in atTop, ‖φseq k - φ₀‖ < ε / 2 := by
      simpa only [dist_eq_norm] using (Metric.tendsto_nhds.mp hφ) (ε / 2) (half_pos hε)
    have h2 : ∀ᶠ k in atTop,
        |∫ x, φ₀ x ∂(μseq k : Measure X) - ∫ x, φ₀ x ∂(μ₀ : Measure X)| < ε / 2 := by
      simpa only [Real.dist_eq, Function.comp_apply, ContinuousMap.coe_mk] using
        (Metric.tendsto_nhds.mp (((continuous_integral_continuousMap_prob
          ⟨φ₀, φ₀.continuous⟩).tendsto μ₀).comp hμ)) (ε / 2) (half_pos hε)
    filter_upwards [h1, h2] with k hk1 hk2
    have hsub := abs_integral_continuousMap_sub_le (μseq k)
      ⟨φseq k, (φseq k).continuous⟩ ⟨φ₀, φ₀.continuous⟩
    have hnorm := norm_continuousMap_sub_le_holder (φseq k) φ₀
    dsimp only [ContinuousMap.coe_mk] at hsub; rw [Real.dist_eq]
    linarith [abs_sub_le (∫ x, (φseq k) x ∂(μseq k : Measure X))
      (∫ x, φ₀ x ∂(μseq k : Measure X)) (∫ x, φ₀ x ∂(μ₀ : Measure X))]
  have h_rhs : Tendsto (fun k ↦ maxErgodicIntegral T ⟨φseq k, (φseq k).continuous⟩) atTop
      (𝓝 (maxErgodicIntegral T ⟨φ₀, φ₀.continuous⟩)) :=
    Metric.tendsto_nhds.mpr fun ε hε ↦ (Metric.tendsto_nhds.mp hφ ε hε).mono fun k hk ↦
      (Real.dist_eq _ _).symm ▸ (abs_maxErgodicIntegral_sub_le hT _ _).trans_lt
        ((norm_continuousMap_sub_le_holder _ _).trans_lt ((dist_eq_norm (φseq k) φ₀).symm ▸ hk))
  rw [show (fun k ↦ maxErgodicIntegral T ⟨φseq k, (φseq k).continuous⟩) =
      fun k ↦ ∫ x, (φseq k) x ∂(μseq k : Measure X) from funext fun k ↦ (hmax k).2.symm] at h_rhs
  exact tendsto_nhds_unique h_lhs h_rhs

/-- The set of `α`-Hölder observables whose maximizing probability measures have `weakStarSeqDist γ`
diameter strictly less than `r` is open in `TauCeti.HolderSpace α X ℝ`. -/
theorem isOpen_maximizingProbMeasures_diam_lt {X : Type*} [MetricSpace X] [CompactSpace X]
    [Nonempty X] [MeasurableSpace X] [BorelSpace X] {α : ℝ≥0} {T : X → X}
    (hT : Continuous T) {γ : ℕ → C(X, ℝ)} (hγ : ∀ i, ‖γ i‖ ≤ 1) (r : ℝ) :
    IsOpen {φ : TauCeti.HolderSpace α X ℝ |
      ∀ μ ∈ maximizingProbMeasures T ⟨φ, φ.continuous⟩,
      ∀ ν ∈ maximizingProbMeasures T ⟨φ, φ.continuous⟩, weakStarSeqDist γ μ ν < r} := by
  classical
  let U : Set (TauCeti.HolderSpace α X ℝ) := {φ | ∀ μ ∈ maximizingProbMeasures T ⟨φ, φ.continuous⟩,
    ∀ ν ∈ maximizingProbMeasures T ⟨φ, φ.continuous⟩, weakStarSeqDist γ μ ν < r}
  change IsOpen U; rw [Metric.isOpen_iff]; intro φ₀ hφ₀; by_contra! hnot
  have hseq : ∀ n : ℕ, ∃ φ : TauCeti.HolderSpace α X ℝ,
      dist φ φ₀ < 1 / ((n : ℝ) + 1) ∧ φ ∉ U := fun n ↦ by
    obtain ⟨φ, hm, hnU⟩ := Set.not_subset.mp (hnot (1 / ((n : ℝ) + 1)) (by positivity))
    exact ⟨φ, Metric.mem_ball.mp hm, hnU⟩
  choose φseq hφ_dist hφ_not using hseq
  have hpair : ∀ n : ℕ, ∃ μ ν : ProbabilityMeasure X,
      μ ∈ maximizingProbMeasures T ⟨φseq n, (φseq n).continuous⟩ ∧
      ν ∈ maximizingProbMeasures T ⟨φseq n, (φseq n).continuous⟩ ∧
      r ≤ weakStarSeqDist γ μ ν := fun n ↦ by
    have hn := hφ_not n; simp only [U, Set.mem_ofPred_eq, not_forall, not_lt] at hn
    rcases hn with ⟨μ, hμ, ν, hν, hr⟩; exact ⟨μ, ν, hμ, hν, hr⟩
  choose μseq νseq hμ_max hν_max hr_le using hpair
  have hseq_cpt := isSeqCompact_of_isCompact_probabilityMeasure (isCompact_invariantProbMeasures hT)
  obtain ⟨μ₀, _, ψ₁, hψ₁_mono, hμ₀_tend⟩ := hseq_cpt fun n ↦ (hμ_max n).1
  obtain ⟨ν₀, _, ψ₂, hψ₂_mono, hν₀_tend⟩ := hseq_cpt fun k ↦ (hν_max (ψ₁ k)).1
  let ψ : ℕ → ℕ := ψ₁ ∘ ψ₂
  have hφ_tend : Tendsto (fun k ↦ φseq (ψ k)) atTop (𝓝 φ₀) := by
    refine (Metric.tendsto_atTop.mpr fun ε hε ↦ ?_).comp (hψ₁_mono.comp hψ₂_mono).tendsto_atTop
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    exact ⟨N, fun n hn ↦ (hφ_dist n).trans_le
      ((one_div_le_one_div_of_le (by positivity) (by gcongr)).trans hN.le)⟩
  have hμ₀_max := mem_maximizingProbMeasures_of_tendsto hT hφ_tend
    (hμ₀_tend.comp hψ₂_mono.tendsto_atTop) fun k ↦ hμ_max (ψ k)
  have hν₀_max := mem_maximizingProbMeasures_of_tendsto hT hφ_tend hν₀_tend fun k ↦ hν_max (ψ k)
  have hdist_tend := ((continuous_weakStarSeqDist_of_norm_le_one hγ).tendsto (μ₀, ν₀)).comp
    ((hμ₀_tend.comp hψ₂_mono.tendsto_atTop).prodMk_nhds hν₀_tend)
  exact (hφ₀ μ₀ hμ₀_max ν₀ hν₀_max).not_ge
    (ge_of_tendsto hdist_tend (Eventually.of_forall fun k ↦ hr_le (ψ k)))

/-- For every `r > 0`, the set of `α`-Hölder observables (`α ≤ 1`) whose maximizing probability
measures have `weakStarSeqDist γ` diameter `< r` is dense in `TauCeti.HolderSpace α X ℝ`. -/
theorem dense_maximizingProbMeasures_diam_lt {X : Type*} [MetricSpace X] [CompactSpace X]
    [Nonempty X] [MeasurableSpace X] [BorelSpace X] {α : ℝ≥0} [Fact (α ≤ 1)]
    {T : X → X} (hT : Continuous T) {γ : ℕ → C(X, ℝ)} (hγ : ∀ i, ‖γ i‖ ≤ 1)
    {r : ℝ} (hr : 0 < r) :
    Dense {φ : TauCeti.HolderSpace α X ℝ |
      ∀ μ ∈ maximizingProbMeasures T ⟨φ, φ.continuous⟩,
      ∀ ν ∈ maximizingProbMeasures T ⟨φ, φ.continuous⟩, weakStarSeqDist γ μ ν < r} := by
  have hγ_tri := weakStarSeqDist_triangle hγ; refine Metric.dense_iff.mpr fun φ ε hε ↦ ?_
  -- Step 1: pick an ergodic maximizer `μ` and a Jenkinson unique-maximizer observable `h`.
  obtain ⟨μ, hμ_max, hμ_erg⟩ := exists_ergodic_mem_maximizingProbMeasures hT ⟨φ, φ.continuous⟩
  obtain ⟨h, hh⟩ := exists_continuousMap_unique_maximizer_of_ergodic hT hμ_erg
  let K : Set (ProbabilityMeasure X) :=
    invariantProbMeasures T ∩ {ν : ProbabilityMeasure X | r / 2 ≤ weakStarSeqDist γ ν μ}
  rcases K.eq_empty_or_nonempty with hK_empty | hK_ne
  · refine ⟨φ, Metric.mem_ball_self hε, fun ν₁ hν₁ ν₂ hν₂ ↦ ?_⟩
    have hlt : ∀ ν ∈ invariantProbMeasures T, weakStarSeqDist γ ν μ < r / 2 := fun ν hν ↦ by
      by_contra! hge; have hmem : ν ∈ K := ⟨hν, hge⟩; rwa [hK_empty] at hmem
    calc weakStarSeqDist γ ν₁ ν₂ ≤ weakStarSeqDist γ ν₁ μ + weakStarSeqDist γ μ ν₂ :=
          hγ_tri ν₁ μ ν₂
      _ = weakStarSeqDist γ ν₁ μ + weakStarSeqDist γ ν₂ μ := by rw [weakStarSeqDist_comm γ μ ν₂]
      _ < r := by linarith [hlt ν₁ hν₁.1, hlt ν₂ hν₂.1]
  -- Step 2: separate `μ` from the compact outer set `K` via an `α`-Hölder approximation `htilde`.
  · have hcont : Continuous fun ν : ProbabilityMeasure X ↦ weakStarSeqDist γ ν μ :=
      (continuous_weakStarSeqDist_of_norm_le_one hγ).comp (continuous_id.prodMk continuous_const)
    obtain ⟨ν₀, hν₀K, hν₀_max⟩ := ((isCompact_invariantProbMeasures hT).inter_right
      (isClosed_le continuous_const hcont)).exists_isMaxOn hK_ne
      (continuous_integral_continuousMap_prob h).continuousOn
    have hν₀_ne : ν₀ ≠ μ := fun heq ↦ by
      have h0 : r / 2 ≤ weakStarSeqDist γ μ μ := heq ▸ hν₀K.2
      rw [weakStarSeqDist_self] at h0; linarith
    let δ : ℝ := ∫ x, h x ∂(μ : Measure X) - ∫ x, h x ∂(ν₀ : Measure X)
    have hδ_pos : 0 < δ := sub_pos.mpr (hh ν₀ hν₀K.1 hν₀_ne)
    obtain ⟨htilde, hhtilde⟩ :=
      exists_holderSpace_norm_sub_lt (α := α) h (by positivity : 0 < δ / 3)
    let t : ℝ := ε / (2 * (‖htilde‖ + 1)); have ht_pos : 0 < t := by positivity
    let ψ : TauCeti.HolderSpace α X ℝ := φ + t • htilde
    have hdist_ψ : ψ ∈ Metric.ball φ ε := by
      rw [Metric.mem_ball, dist_eq_norm]
      calc ‖ψ - φ‖ = t * ‖htilde‖ := by
            simp [ψ, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht_pos.le]
        _ = (ε / 2) * (‖htilde‖ / (‖htilde‖ + 1)) := by dsimp only [t]; field_simp
        _ < (ε / 2) * 1 := by gcongr; rw [div_lt_one (by positivity)]; linarith
        _ < ε := by linarith
    refine ⟨ψ, hdist_ψ, ?_⟩
    have hsep : ∀ ν ∈ K, ∫ x, htilde x ∂(ν : Measure X) < ∫ x, htilde x ∂(μ : Measure X) :=
      fun ν hν ↦ by
        have d₁ := (le_abs_self _).trans
          (abs_integral_continuousMap_sub_le ν ⟨htilde, htilde.continuous⟩ h)
        have d₂ := (le_abs_self _).trans
          (abs_integral_continuousMap_sub_le μ h ⟨htilde, htilde.continuous⟩)
        rw [norm_sub_rev] at d₁; dsimp only [ContinuousMap.coe_mk] at d₁ d₂
        have hν_le : ∫ x, h x ∂(ν : Measure X) ≤ ∫ x, h x ∂(ν₀ : Measure X) := hν₀_max hν
        dsimp only [δ] at hhtilde; linarith
    -- Step 3: force every maximizing measure of `ψ = φ + t • htilde` into the `(r / 2)`-ball.
    have h_ball : ∀ ν ∈ maximizingProbMeasures T ⟨ψ, ψ.continuous⟩,
        weakStarSeqDist γ ν μ < r / 2 := fun ν hν ↦ by
      by_contra! hge
      have hmax_ψ : ∫ x, ψ x ∂(μ : Measure X) ≤ ∫ x, ψ x ∂(ν : Measure X) :=
        hν.2 ▸ integral_le_maxErgodicIntegral ⟨ψ, ψ.continuous⟩ hμ_max.1
      have hmax_φ : ∫ x, φ x ∂(ν : Measure X) ≤ ∫ x, φ x ∂(μ : Measure X) :=
        hμ_max.2 ▸ integral_le_maxErgodicIntegral ⟨φ, φ.continuous⟩ hν.1
      have hsplit : ∀ ρ : ProbabilityMeasure X, ∫ x, ψ x ∂(ρ : Measure X) =
          ∫ x, φ x ∂(ρ : Measure X) + t * ∫ x, htilde x ∂(ρ : Measure X) := fun ρ ↦ by
        have heq : ∀ x : X, ψ x = φ x + t * htilde x := fun x ↦ by simp [ψ, smul_eq_mul]
        have h1 : Integrable (fun x ↦ φ x) (ρ : Measure X) :=
          integrable_continuousMap_prob ρ ⟨φ, φ.continuous⟩
        have h2 : Integrable (fun x ↦ t * htilde x) (ρ : Measure X) :=
          (integrable_continuousMap_prob ρ ⟨htilde, htilde.continuous⟩).const_mul t
        simp_rw [heq]; rw [integral_add h1 h2, integral_const_mul]
      rw [hsplit μ, hsplit ν] at hmax_ψ
      exact (hsep ν ⟨hν.1, hge⟩).not_ge (le_of_mul_le_mul_left (by linarith) ht_pos)
    intro ν₁ hν₁ ν₂ hν₂
    calc weakStarSeqDist γ ν₁ ν₂ ≤ weakStarSeqDist γ ν₁ μ + weakStarSeqDist γ μ ν₂ :=
          hγ_tri ν₁ μ ν₂
      _ = weakStarSeqDist γ ν₁ μ + weakStarSeqDist γ ν₂ μ := by rw [weakStarSeqDist_comm γ μ ν₂]
      _ < r := by linarith [h_ball ν₁ hν₁, h_ball ν₂ hν₂]

private lemma setOf_unique_maximizingProbMeasures_eq_iInter {X : Type*} [MetricSpace X]
    [CompactSpace X] [Nonempty X] [MeasurableSpace X] [BorelSpace X] {α : ℝ≥0} {T : X → X}
    (hT : Continuous T) {γ : ℕ → C(X, ℝ)}
    (hγ_zero : ∀ μ₁ μ₂ : ProbabilityMeasure X, weakStarSeqDist γ μ₁ μ₂ = 0 ↔ μ₁ = μ₂) :
    {φ : TauCeti.HolderSpace α X ℝ | ∃! μ, μ ∈ maximizingProbMeasures T ⟨φ, φ.continuous⟩} =
      ⋂ n : ℕ, {φ : TauCeti.HolderSpace α X ℝ |
        ∀ μ ∈ maximizingProbMeasures T ⟨φ, φ.continuous⟩,
        ∀ ν ∈ maximizingProbMeasures T ⟨φ, φ.continuous⟩,
          weakStarSeqDist γ μ ν < 1 / ((n : ℝ) + 1)} := by
  ext φ; simp only [Set.mem_ofPred_eq, Set.mem_iInter]
  refine ⟨fun ⟨μ, _, huniq⟩ n ν₁ hν₁ ν₂ hν₂ ↦ ?_, fun h ↦ ?_⟩
  · rw [huniq ν₁ hν₁, huniq ν₂ hν₂, weakStarSeqDist_self]; positivity
  · obtain ⟨μ, hμ⟩ := nonempty_maximizingProbMeasures hT ⟨φ, φ.continuous⟩
    refine ⟨μ, hμ, fun ν hν ↦ (hγ_zero ν μ).mp (le_antisymm ?_ (weakStarSeqDist_nonneg γ ν μ))⟩
    by_contra! hpos; obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
    exact (h n ν hν μ hμ).not_ge hn.le

/-- The set of `α`-Hölder observables admitting a unique maximizing invariant probability
measure is a $G_\delta$ subset of `TauCeti.HolderSpace α X ℝ`. -/
theorem isGDelta_unique_maximizingProbMeasures_holderSpace {X : Type*} [MetricSpace X]
    [CompactSpace X] [Nonempty X] [MeasurableSpace X] [BorelSpace X]
    {α : ℝ≥0} {T : X → X} (hT : Continuous T) :
    IsGδ {φ : TauCeti.HolderSpace α X ℝ |
      ∃! μ, μ ∈ maximizingProbMeasures T ⟨φ, φ.continuous⟩} := by
  obtain ⟨γ, hγ_norm, _, _, hγ_zero, _, _, _⟩ :=
    exists_seq_norm_eq_one_separating_probabilityMeasure (X := X)
  rw [setOf_unique_maximizingProbMeasures_eq_iInter hT hγ_zero]
  exact IsGδ.iInter_of_isOpen fun n ↦
    isOpen_maximizingProbMeasures_diam_lt hT (fun i ↦ (hγ_norm i).le) (1 / ((n : ℝ) + 1))

/-- **Generic unique-maximizer theorem in `TauCeti.HolderSpace α X ℝ`**: on a nonempty compact
metric Borel space `X` with `α ≤ 1` and continuous `T : X → X`, uniquely maximized `α`-Hölder
observables form a dense subset of `TauCeti.HolderSpace α X ℝ`. -/
theorem dense_unique_maximizingProbMeasures_holderSpace {X : Type*} [MetricSpace X]
    [CompactSpace X] [Nonempty X] [MeasurableSpace X] [BorelSpace X]
    {α : ℝ≥0} [Fact (α ≤ 1)] {T : X → X} (hT : Continuous T) :
    Dense {φ : TauCeti.HolderSpace α X ℝ |
      ∃! μ, μ ∈ maximizingProbMeasures T ⟨φ, φ.continuous⟩} := by
  obtain ⟨γ, hγ_norm, _, _, hγ_zero, _, _, _⟩ :=
    exists_seq_norm_eq_one_separating_probabilityMeasure (X := X)
  rw [setOf_unique_maximizingProbMeasures_eq_iInter hT hγ_zero]
  exact dense_iInter_of_isOpen
    (fun n ↦ isOpen_maximizingProbMeasures_diam_lt hT (fun i ↦ (hγ_norm i).le)
      (1 / ((n : ℝ) + 1)))
    (fun n ↦ dense_maximizingProbMeasures_diam_lt hT (fun i ↦ (hγ_norm i).le) (by positivity))

end GenericUniqueMaximizer

/-! ### 4. Strict ergodicity on support from continuous subcohomology -/

section StrictErgodicitySupport

/-- For a continuous self-map `T : X → X` preserving a measure `μ`, `μ.support` is forward
invariant under `T`. -/
theorem mapsTo_support_of_measurePreserving {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {T : X → X} (hT : Continuous T) {μ : Measure X}
    (hmp : MeasurePreserving T μ μ) : Set.MapsTo T μ.support μ.support := by
  intro x hx; rw [Measure.support_eq_forall_isOpen, Set.mem_ofPred_eq] at hx ⊢
  intro V hxV hVo; rw [← hmp.measure_preimage hVo.measurableSet.nullMeasurableSet]
  exact hx (T ⁻¹' V) hxV (hVo.preimage hT)

/-- **Strict ergodicity on support from continuous subcohomology**: if `μ` is the unique
maximizing probability measure for `φ : C(X, ℝ)` and `φ` admits a continuous subcohomology
`maxErgodicIntegral T φ - φ x ≥ u x - u (T x)`, then `T` restricted to `μ.support` is strictly
ergodic. -/
theorem isStrictlyErgodic_restrict_support_of_subcohomology {X : Type*} [MetricSpace X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X] {T : X → X} (hT : Continuous T)
    {φ : C(X, ℝ)} {μ : ProbabilityMeasure X}
    (hμ : μ ∈ maximizingProbMeasures T φ) (huniq : ∀ ν ∈ maximizingProbMeasures T φ, ν = μ)
    (hsub : ∃ u : C(X, ℝ), ∀ x : X, maxErgodicIntegral T φ - φ x ≥ u x - u (T x)) :
    MeasureTheory.IsStrictlyErgodic
      ((mapsTo_support_of_measurePreserving hT hμ.1).restrict
        T (μ : Measure X).support (μ : Measure X).support) := by
  -- Step 1: restrict `T` and `μ` to `S = μ.support` as a compact invariant probability system.
  rcases hsub with ⟨u, hu⟩; let S : Set X := (μ : Measure X).support
  have hS_meas : MeasurableSet S := (Measure.isClosed_support (μ := (μ : Measure X))).measurableSet
  have : CompactSpace S := isCompact_iff_compactSpace.mp
    (Measure.isClosed_support (μ := (μ : Measure X))).isCompact
  have hmaps : Set.MapsTo T S S := mapsTo_support_of_measurePreserving hT hμ.1
  let T_S : S → S := hmaps.restrict T S S; have hT_S_cont : Continuous T_S := hT.restrict hmaps
  have hemb : MeasurableEmbedding (Subtype.val : S → X) := MeasurableEmbedding.subtype_coe hS_meas
  let μ_S : Measure S := (μ : Measure X).comap Subtype.val
  have hμ_S_map : μ_S.map Subtype.val = (μ : Measure X) := by
    rw [(measurePreserving_subtype_coe hS_meas).map_eq, Measure.restrict_eq_self_of_ae_mem]
    exact Measure.support_mem_ae
  have hμ_S_prob : IsProbabilityMeasure μ_S := ⟨by
    rw [← Set.preimage_univ (f := Subtype.val),
      ← Measure.map_apply hemb.measurable MeasurableSet.univ, hμ_S_map, measure_univ]⟩
  have hμ_S_mp : MeasurePreserving T_S μ_S μ_S := ⟨hT_S_cont.measurable, hemb.map_injective <| by
    rw [Measure.map_map hemb.measurable hT_S_cont.measurable, show Subtype.val ∘ T_S = T ∘
      Subtype.val from rfl, ← Measure.map_map hT.measurable hemb.measurable, hμ_S_map, hμ.1.map_eq]⟩
  -- Step 2: show the nonnegative subcohomology defect `g` vanishes identically on `S`.
  let g : C(X, ℝ) := ⟨fun x ↦ maxErgodicIntegral T φ - φ x - u x + u (T x), by fun_prop⟩
  have hg_nonneg : ∀ x : X, 0 ≤ g x := fun x ↦ by
    change 0 ≤ maxErgodicIntegral T φ - φ x - u x + u (T x); linarith [hu x]
  have hg_int_zero : ∫ x, g x ∂(μ : Measure X) = 0 := by
    have hcomp : ∫ x, u (T x) ∂(μ : Measure X) = ∫ x, u x ∂(μ : Measure X) := by
      rw [← integral_map hT.measurable.aemeasurable u.continuous.aestronglyMeasurable, hμ.1.map_eq]
    have hf : Integrable (fun x ↦ φ x) (μ : Measure X) := integrable_continuousMap_prob μ φ
    have hu' : Integrable (fun x ↦ u x) (μ : Measure X) := integrable_continuousMap_prob μ u
    have h12 : Integrable (fun x ↦ maxErgodicIntegral T φ - φ x) (μ : Measure X) :=
      (integrable_const _).sub hf
    have h123 : Integrable (fun x ↦ maxErgodicIntegral T φ - φ x - u x) (μ : Measure X) :=
      h12.sub hu'
    have h4 : Integrable (fun x ↦ u (T x)) (μ : Measure X) :=
      integrable_continuousMap_prob μ (u.comp ⟨T, hT⟩)
    change ∫ x, (maxErgodicIntegral T φ - φ x - u x + u (T x)) ∂(μ : Measure X) = 0
    rw [integral_add h123 h4, integral_sub h12 hu', integral_sub (integrable_const _) hf, hcomp]
    simp [hμ.2]
  have hg_ae := (integral_eq_zero_iff_of_nonneg (fun x ↦ hg_nonneg x)
    (integrable_continuousMap_prob μ g)).mp hg_int_zero
  have hg_on_S : ∀ x ∈ S, g x = 0 := fun x hx ↦ by
    by_contra hne
    have hμV : 0 < (μ : Measure X) {y : X | 0 < g y} := (Measure.support_eq_forall_isOpen.subset hx)
      {y : X | 0 < g y} (lt_of_le_of_ne (hg_nonneg x) (Ne.symm hne))
      (isOpen_lt continuous_const g.continuous)
    rw [Filter.EventuallyEq, ae_iff] at hg_ae
    exact hμV.ne' (measure_mono_null (fun y hy ↦ ne_of_gt hy) hg_ae)
  -- Step 3: deduce unique ergodicity and full support (`IsOpenPosMeasure`) on `S`.
  have hue : MeasureTheory.IsUniquelyErgodic T_S := by
    refine ⟨μ_S, ⟨hμ_S_mp, hμ_S_prob⟩, fun ν ⟨hν_mp, _⟩ ↦ ?_⟩
    have hν_map_prob : IsProbabilityMeasure (ν.map Subtype.val) := ⟨by
      rw [Measure.map_apply hemb.measurable MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    have hν_map_mp : MeasurePreserving T (ν.map Subtype.val) (ν.map Subtype.val) :=
      ⟨hT.measurable, by rw [Measure.map_map hT.measurable hemb.measurable, show T ∘ Subtype.val =
        Subtype.val ∘ T_S from rfl, ← Measure.map_map hemb.measurable hT_S_cont.measurable,
        hν_mp.map_eq]⟩
    let ρ : ProbabilityMeasure X := ⟨ν.map Subtype.val, hν_map_prob⟩
    have hρ_int : ∫ x, φ x ∂(ρ : Measure X) = maxErgodicIntegral T φ := by
      have hφ_map : ∫ x, φ x ∂(ρ : Measure X) = ∫ y : S, φ y.1 ∂ν :=
        integral_map hemb.measurable.aemeasurable φ.continuous.aestronglyMeasurable
      have hu_T_S : ∫ y : S, u (T y.1) ∂ν = ∫ y : S, u y.1 ∂ν := by
        change ∫ y : S, (fun z : S ↦ u z.1) (T_S y) ∂ν = ∫ y : S, u y.1 ∂ν
        have h_uS : AEStronglyMeasurable (fun z : S ↦ u z.1) (ν.map T_S) :=
          (u.continuous.comp continuous_subtype_val).aestronglyMeasurable
        rw [← integral_map hT_S_cont.measurable.aemeasurable h_uS, hν_mp.map_eq]
      have hφ_S : (fun y : S ↦ φ y.1) =
          fun y : S ↦ maxErgodicIntegral T φ - u y.1 + u (T y.1) := by
        ext y; have hy0 := hg_on_S y.1 y.2
        change maxErgodicIntegral T φ - φ y.1 - u y.1 + u (T y.1) = 0 at hy0; linarith
      have h2 : Integrable (fun y : S ↦ u y.1) ν := (u.continuous.comp continuous_subtype_val)
        |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have h12 : Integrable (fun y : S ↦ maxErgodicIntegral T φ - u y.1) ν :=
        show Integrable (fun y : S ↦ maxErgodicIntegral T φ - u y.1) ν from
          (integrable_const _).sub h2
      have h3 : Integrable (fun y : S ↦ u (T y.1)) ν := (u.continuous.comp
        (hT.comp continuous_subtype_val)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
      rw [hφ_map, hφ_S, integral_add h12 h3, integral_sub (integrable_const _) h2, hu_T_S]; simp
    exact hemb.map_injective (by
      rw [hμ_S_map]; exact congrArg ProbabilityMeasure.toMeasure (huniq ρ ⟨hν_map_mp, hρ_int⟩))
  rw [MeasureTheory.isStrictlyErgodic_iff_isUniquelyErgodic_and_isOpenPosMeasure hT_S_cont]
  refine ⟨hue, ⟨fun U hUo hUne ↦ ?_⟩⟩
  rw [← hue.eq_uniqueErgodicMeasure hμ_S_mp hμ_S_prob]
  obtain ⟨V, hVo, rfl⟩ := isOpen_induced_iff.mp hUo; obtain ⟨x, hxV⟩ := hUne
  have hμV : 0 < (μ : Measure X) V := (Measure.support_eq_forall_isOpen.subset x.2) V hxV hVo
  have hV_le : (μ : Measure X) V ≤ μ_S (Subtype.val ⁻¹' V) := by
    rw [show μ_S (Subtype.val ⁻¹' V) = (μ_S.map Subtype.val) V from
      (Measure.map_apply hemb.measurable hVo.measurableSet).symm, hμ_S_map]
  exact (hμV.trans_le hV_le).ne'

/-- **Hölder Mañé coboundary lemma for continuous maps**: for any continuous map `T : X → X` on a
nonempty compact metric Borel space such that `(snowflakeMap α id, snowflakeMap α T)` is
`L`-rectifiable (`0 < L`), uniform constants `K, K' ≥ 1` give `α`-Hölder coboundary potentials. -/
theorem exists_coboundary_holder_of_isRectifiableWith_map
    {X : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X] [MeasurableSpace X] [BorelSpace X]
    {α : ℝ≥0} [Fact (0 < α)] [Fact (α ≤ 1)]
    {T : X → X} (hT : Continuous T) {L : ℝ≥0∞} (hL : 0 < L)
    (hrect : IsRectifiableWith L (snowflakeMap α id) (snowflakeMap α T)) :
    ∃ K K' : ℝ≥0, 1 ≤ K ∧ 1 ≤ K' ∧
      ∀ (u : TauCeti.HolderSpace α X ℝ),
        (∀ μ ∈ invariantProbMeasures T, 0 ≤ ∫ x, u x ∂(μ : Measure X)) →
        ∀ x₀ : X, ∃ v : TauCeti.HolderSpace α X ℝ,
          nnHolderNorm α (v : X → ℝ) ≤ K * nnHolderNorm α (u : X → ℝ) ∧
          ‖v‖ ≤ (K' : ℝ) * (nnHolderNorm α (u : X → ℝ) : ℝ) ∧
          v x₀ = 0 ∧ ∀ x : X, 0 ≤ u x + v (T x) - v x := by
  let Ts : Snowflake α X → Snowflake α X := snowflakeMap α T
  obtain ⟨K, hK1, hmain⟩ := exists_coboundary_lipschitz_of_isRectifiableWith hL
    (continuous_snowflakeMap hT) (show IsRectifiableWith L id Ts from hrect)
  let dα := Metric.diam (Set.univ : Set (Snowflake α X))
  let K' : ℝ≥0 := max 1 (K * dα.toNNReal + K)
  refine ⟨K, K', hK1, le_max_left _ _, fun u hinv x₀ ↦ ?_⟩
  let u_s : Snowflake α X → ℝ := (u : X → ℝ) ∘ Snowflake.ofSnowflake
  have hu_s_lip : LipschitzWith (nnHolderNorm α (u : X → ℝ)) u_s :=
    lipschitzWith_snowflake_iff_holderWith.mpr u.holderWith
  have hinv_s : ∀ ν ∈ invariantProbMeasures Ts, 0 ≤ ∫ y, u_s y ∂(ν : Measure (Snowflake α X)) :=
    fun ν hν ↦ by
      let e := snowflakeHomeomorph (α := α) (X := X); let μ_m : Measure X := (ν : Measure _).map e
      have hprob : IsProbabilityMeasure μ_m := ⟨by rw [Measure.map_apply
        e.continuous.measurable MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
      have hmp : MeasurePreserving T μ_m μ_m := ⟨hT.measurable, by
        calc μ_m.map T = (ν : Measure (Snowflake α X)).map (T ∘ e) :=
              Measure.map_map hT.measurable e.continuous.measurable
          _ = ((ν : Measure (Snowflake α X)).map Ts).map e :=
              (Measure.map_map e.continuous.measurable (continuous_snowflakeMap hT).measurable).symm
          _ = μ_m := by rw [hν.map_eq]⟩
      have hint := integral_map e.continuous.measurable.aemeasurable
        u.continuous.aestronglyMeasurable (μ := (ν : Measure (Snowflake α X)))
      change ∫ x, u x ∂μ_m = ∫ y, u_s y ∂(ν : Measure (Snowflake α X)) at hint
      rw [← hint]; exact hinv ⟨μ_m, hprob⟩ hmp
  obtain ⟨v_s, hv_s_lip, hv_s_0, hv_s_cob⟩ := hmain u_s hu_s_lip hinv_s (toSnowflake x₀)
  let v_fun : X → ℝ := v_s ∘ toSnowflake
  have hv_holder : HolderWith (K * nnHolderNorm α (u : X → ℝ)) α v_fun :=
    lipschitzWith_snowflake_iff_holderWith.mp
      (show LipschitzWith _ (v_fun ∘ Snowflake.ofSnowflake) from hv_s_lip)
  let bcf_v := BoundedContinuousFunction.mkOfCompact
    ⟨v_fun, hv_s_lip.continuous.comp (snowflakeHomeomorph (α := α)).symm.continuous⟩
  let v := TauCeti.HolderSpace.ofBoundedContinuousFunction bcf_v hv_holder.memHolder
  have hv_apply : ∀ x : X, v x = v_fun x := fun x ↦
    (TauCeti.HolderSpace.ofBoundedContinuousFunction_apply bcf_v hv_holder.memHolder x).trans rfl
  refine ⟨v, (funext hv_apply : (v : X → ℝ) = v_fun).symm ▸ hv_holder.nnholderNorm_le,
    ?_, by simp [hv_apply, v_fun, hv_s_0], fun x ↦ ?_⟩
  · have hv_bound : ∀ x : X, ‖v x‖ ≤ (K : ℝ) * (nnHolderNorm α (u : X → ℝ) : ℝ) * dα := fun x ↦ by
      rw [hv_apply, Real.norm_eq_abs]
      calc |v_s (toSnowflake x)| = dist (v_s (toSnowflake x)) (v_s (toSnowflake x₀)) := by
            rw [hv_s_0, Real.dist_eq, sub_zero]
        _ ≤ ((K * nnHolderNorm α (u : X → ℝ) : ℝ≥0) : ℝ) * dα := (hv_s_lip.dist_le_mul _ _).trans
            (mul_le_mul_of_nonneg_left (Metric.dist_le_diam_of_mem isCompact_univ.isBounded
              (Set.mem_univ _) (Set.mem_univ _)) NNReal.zero_le_coe)
        _ = (K : ℝ) * (nnHolderNorm α (u : X → ℝ) : ℝ) * dα := by push_cast; ring
    have hv_norm_le := TauCeti.HolderSpace.norm_le_of_norm_le_of_holderWith
      (mul_nonneg (mul_nonneg K.coe_nonneg NNReal.zero_le_coe) Metric.diam_nonneg)
      hv_bound ((funext hv_apply : (v : X → ℝ) = v_fun).symm ▸ hv_holder)
    have hK' : (K : ℝ) * dα + K ≤ (K' : ℝ) := (by push_cast; gcongr; exact Real.le_coe_toNNReal dα :
      (K : ℝ) * dα + K ≤ ((K * dα.toNNReal + K : ℝ≥0) : ℝ)).trans
      (by exact_mod_cast le_max_right (1 : ℝ≥0) (K * dα.toNNReal + K))
    calc ‖v‖ ≤ ((K : ℝ) * dα + K) * (nnHolderNorm α (u : X → ℝ) : ℝ) := by
          linarith [show (K : ℝ) * (nnHolderNorm α (u : X → ℝ) : ℝ) * dα +
            (K * nnHolderNorm α (u : X → ℝ) : ℝ≥0) =
            ((K : ℝ) * dα + K) * (nnHolderNorm α (u : X → ℝ) : ℝ) by push_cast; ring]
      _ ≤ (K' : ℝ) * (nnHolderNorm α (u : X → ℝ) : ℝ) :=
          mul_le_mul_of_nonneg_right hK' NNReal.zero_le_coe
  · simpa [u_s, hv_apply, v_fun, Ts] using hv_s_cob (toSnowflake x)

/-- If `(snowflakeMap α id, snowflakeMap α T)` is `L`-rectifiable (`0 < L`) and `μ` is the unique
maximizing probability measure for `φ : TauCeti.HolderSpace α X ℝ`, then `T` restricted to
`μ.support` is strictly ergodic. -/
theorem isStrictlyErgodic_restrict_support_of_isRectifiableWith
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {α : ℝ≥0} [Fact (0 < α)] [Fact (α ≤ 1)]
    {T : X → X} (hT : Continuous T) {L : ℝ≥0∞} (hL : 0 < L)
    (hrect : IsRectifiableWith L (snowflakeMap α id) (snowflakeMap α T))
    {φ : TauCeti.HolderSpace α X ℝ} {μ : ProbabilityMeasure X}
    (hμ : μ ∈ maximizingProbMeasures T ⟨φ, φ.continuous⟩)
    (huniq : ∀ ν ∈ maximizingProbMeasures T ⟨φ, φ.continuous⟩, ν = μ) :
    MeasureTheory.IsStrictlyErgodic
      ((mapsTo_support_of_measurePreserving hT hμ.1).restrict
        T (μ : Measure X).support (μ : Measure X).support) := by
  have : Nonempty X := nonempty_of_isProbabilityMeasure (μ : Measure X)
  obtain ⟨_, _, _, _, hmain⟩ := exists_coboundary_holder_of_isRectifiableWith_map hT hL hrect
  let β := maxErgodicIntegral T ⟨φ, φ.continuous⟩; let u := TauCeti.HolderSpace.const β - φ
  have hu_eq : ∀ x : X, u x = β - φ x := fun x ↦ by
    simp [u, TauCeti.HolderSpace.sub_apply, TauCeti.HolderSpace.const_apply]
  have hinv : ∀ ν ∈ invariantProbMeasures T, 0 ≤ ∫ x, u x ∂(ν : Measure X) := fun ν hν ↦ by
    have hφ_int : Integrable (fun x ↦ φ x) (ν : Measure X) :=
      integrable_continuousMap_prob ν ⟨φ, φ.continuous⟩
    simp_rw [hu_eq]; rw [integral_sub (integrable_const β) hφ_int, integral_const, probReal_univ,
      smul_eq_mul, one_mul]
    have hle := integral_le_maxErgodicIntegral ⟨φ, φ.continuous⟩ hν
    dsimp only [ContinuousMap.coe_mk] at hle; linarith
  obtain ⟨v, _, _, _, hvcob⟩ := hmain u hinv (Classical.arbitrary X)
  refine isStrictlyErgodic_restrict_support_of_subcohomology hT hμ huniq ⟨⟨v, v.continuous⟩, ?_⟩
  intro x; have hx := hvcob x; rw [hu_eq x] at hx
  change maxErgodicIntegral T ⟨φ, φ.continuous⟩ - φ x ≥ v x - v (T x); linarith

end StrictErgodicitySupport

/-! ### 5. Metric uniform expansion and length-metric exactness -/

section MetricUniformlyExpanding

/-- A self-map `f : X → X` on a metric space `X` is metric uniformly expanding with factor `σ > 1`
at scale `δ > 0` if `f` is continuous, `B(f x, δ) ⊆ f '' B(x, δ)` for every `x : X`, and
`σ * dist a b ≤ dist (f a) (f b)` for all `a, b ∈ B(x, δ)`. -/
@[expose] def IsMetricUniformlyExpanding {X : Type*} [MetricSpace X] (f : X → X) (σ δ : ℝ) : Prop :=
  1 < σ ∧ 0 < δ ∧ Continuous f ∧ (∀ x : X, Metric.ball (f x) δ ⊆ f '' Metric.ball x δ) ∧
    (∀ x a b : X, a ∈ Metric.ball x δ → b ∈ Metric.ball x δ → σ * dist a b ≤ dist (f a) (f b))

/-- Definitional unfolding of `PaperLib.Dynamics.IsMetricUniformlyExpanding`. -/
lemma isMetricUniformlyExpanding_def {X : Type*} [MetricSpace X] (f : X → X) (σ δ : ℝ) :
    IsMetricUniformlyExpanding f σ δ = (1 < σ ∧ 0 < δ ∧ Continuous f ∧
      (∀ x : X, Metric.ball (f x) δ ⊆ f '' Metric.ball x δ) ∧ (∀ x a b : X,
        a ∈ Metric.ball x δ → b ∈ Metric.ball x δ → σ * dist a b ≤ dist (f a) (f b))) := rfl

/-- Logical characterization of `PaperLib.Dynamics.IsMetricUniformlyExpanding`. -/
lemma isMetricUniformlyExpanding_iff {X : Type*} [MetricSpace X] {f : X → X}
    {σ δ : ℝ} : IsMetricUniformlyExpanding f σ δ ↔ 1 < σ ∧ 0 < δ ∧ Continuous f ∧
      (∀ x : X, Metric.ball (f x) δ ⊆ f '' Metric.ball x δ) ∧ (∀ x a b : X,
        a ∈ Metric.ball x δ → b ∈ Metric.ball x δ → σ * dist a b ≤ dist (f a) (f b)) := Iff.rfl

/-- Expansion factor of a metric uniformly expanding map exceeds `1`. -/
lemma IsMetricUniformlyExpanding.one_lt_factor {X : Type*} [MetricSpace X] {f : X → X} {σ δ : ℝ}
    (h : IsMetricUniformlyExpanding f σ δ) : 1 < σ := h.1

/-- Expansion scale of a metric uniformly expanding map is positive. -/
lemma IsMetricUniformlyExpanding.pos_scale {X : Type*} [MetricSpace X] {f : X → X} {σ δ : ℝ}
    (h : IsMetricUniformlyExpanding f σ δ) : 0 < δ := h.2.1

/-- A metric uniformly expanding map is continuous. -/
@[fun_prop]
lemma IsMetricUniformlyExpanding.continuous {X : Type*} [MetricSpace X] {f : X → X} {σ δ : ℝ}
    (h : IsMetricUniformlyExpanding f σ δ) : Continuous f := h.2.2.1

/-- Local covering property `B(f x, δ) ⊆ f '' B(x, δ)` of a metric uniformly expanding map. -/
lemma IsMetricUniformlyExpanding.ball_subset_image_ball {X : Type*} [MetricSpace X]
    {f : X → X} {σ δ : ℝ} (h : IsMetricUniformlyExpanding f σ δ) (x : X) :
    Metric.ball (f x) δ ⊆ f '' Metric.ball x δ := h.2.2.2.1 x

/-- Local metric expansion inequality on `δ`-balls. -/
lemma IsMetricUniformlyExpanding.mul_dist_le {X : Type*} [MetricSpace X]
    {f : X → X} {σ δ : ℝ} (h : IsMetricUniformlyExpanding f σ δ) {x a b : X}
    (ha : a ∈ Metric.ball x δ) (hb : b ∈ Metric.ball x δ) :
    σ * dist a b ≤ dist (f a) (f b) := h.2.2.2.2 x a b ha hb

/-- For every `r : ℝ` and `p : X`, `B(f p, min δ (σ * r)) ⊆ f '' B(p, r)`. -/
theorem IsMetricUniformlyExpanding.ball_subset_image_ball_of_le {X : Type*} [MetricSpace X]
    {f : X → X} {σ δ : ℝ} (h : IsMetricUniformlyExpanding f σ δ) {r : ℝ} (p : X) :
    Metric.ball (f p) (min δ (σ * r)) ⊆ f '' Metric.ball p r := by
  intro y hy
  obtain ⟨z, hzδ, hfz⟩ :=
    h.ball_subset_image_ball p (Metric.ball_subset_ball (min_le_left _ _) hy)
  refine ⟨z, ?_, hfz⟩
  have hexp := h.mul_dist_le hzδ (Metric.mem_ball_self h.pos_scale); rw [hfz] at hexp
  exact Metric.mem_ball.mpr (lt_of_mul_lt_mul_left
    (hexp.trans_lt ((Metric.mem_ball.mp hy).trans_le (min_le_right _ _)))
    (zero_le_one.trans h.one_lt_factor.le))

/-- Every metric uniformly expanding map is an open map. -/
theorem IsMetricUniformlyExpanding.isOpenMap {X : Type*} [MetricSpace X] {f : X → X} {σ δ : ℝ}
    (h : IsMetricUniformlyExpanding f σ δ) : IsOpenMap f := by
  intro U hU; rw [Metric.isOpen_iff]; rintro y ⟨x, hxU, rfl⟩
  obtain ⟨ε, hε, hx_ball⟩ := Metric.isOpen_iff.mp hU x hxU
  exact ⟨min δ (σ * min ε δ),
    lt_min h.pos_scale (mul_pos (zero_lt_one.trans h.one_lt_factor) (lt_min hε h.pos_scale)),
    (h.ball_subset_image_ball_of_le x).trans
      (Set.image_mono ((Metric.ball_subset_ball (min_le_left _ _)).trans hx_ball))⟩

/-- When `2 ≤ σ ^ (α : ℝ)`, `(snowflakeMap α id, snowflakeMap α f)` is `δ ^ (α : ℝ)`-rectifiable.
-/
theorem IsMetricUniformlyExpanding.isRectifiableWith_snowflake {X : Type*} [MetricSpace X]
    {α : ℝ≥0} [Fact (0 < α)] [Fact (α ≤ 1)] {f : X → X} {σ δ : ℝ}
    (h : IsMetricUniformlyExpanding f σ δ) (hσα : 2 ≤ σ ^ (α : ℝ)) :
    IsRectifiableWith (ENNReal.ofReal (δ ^ (α : ℝ))) (snowflakeMap α id) (snowflakeMap α f) := by
  rw [isRectifiableWith_iff]; intro x y hxy
  have hα : (0 : ℝ) < (α : ℝ) := NNReal.coe_pos.mpr Fact.out
  rw [edist_dist, dist_snowflake, snowflakeMap_apply, ofSnowflake_toSnowflake, snowflakeMap_apply,
    ofSnowflake_toSnowflake, ENNReal.ofReal_lt_ofReal_iff (Real.rpow_pos_of_pos h.pos_scale _)]
    at hxy
  simp only [id_eq] at hxy
  have hy_dist : dist y.ofSnowflake (f x.ofSnowflake) < δ := by
    rw [dist_comm]; by_contra! hge; linarith [Real.rpow_le_rpow h.pos_scale.le hge hα.le]
  obtain ⟨a, ha_ball, hfa⟩ := h.ball_subset_image_ball x.ofSnowflake (Metric.mem_ball.mpr hy_dist)
  refine ⟨toSnowflake a, y, by simp [hfa], ?_⟩
  simp only [snowflakeMap_apply, id_eq, ofSnowflake_toSnowflake, dist_self, add_zero,
    dist_snowflake]
  have hpow : (σ * dist a x.ofSnowflake) ^ (α : ℝ) ≤ dist (f a) (f x.ofSnowflake) ^ (α : ℝ) :=
    Real.rpow_le_rpow (mul_nonneg (zero_le_one.trans h.one_lt_factor.le) dist_nonneg)
      (h.mul_dist_le ha_ball (Metric.mem_ball_self h.pos_scale)) hα.le
  rw [Real.mul_rpow (zero_le_one.trans h.one_lt_factor.le) dist_nonneg, hfa,
    dist_comm y.ofSnowflake, dist_comm a x.ofSnowflake] at hpow
  calc dist x.ofSnowflake a ^ (α : ℝ) + dist x.ofSnowflake a ^ (α : ℝ)
      = 2 * dist x.ofSnowflake a ^ (α : ℝ) := by ring
    _ ≤ σ ^ (α : ℝ) * dist x.ofSnowflake a ^ (α : ℝ) := by gcongr
    _ ≤ dist (f x.ofSnowflake) y.ofSnowflake ^ (α : ℝ) := hpow

/-- When `2 ≤ σ ^ (α : ℝ)`, any metric uniformly expanding map on a nonempty compact metric Borel
space satisfies the Hölder Mañé coboundary lemma with uniform constants. -/
theorem IsMetricUniformlyExpanding.exists_coboundary_holder {X : Type*} [MetricSpace X]
    [CompactSpace X] [Nonempty X] [MeasurableSpace X] [BorelSpace X]
    {α : ℝ≥0} [Fact (0 < α)] [Fact (α ≤ 1)] {f : X → X} {σ δ : ℝ}
    (h : IsMetricUniformlyExpanding f σ δ) (hσα : 2 ≤ σ ^ (α : ℝ)) :
    ∃ K K' : ℝ≥0, 1 ≤ K ∧ 1 ≤ K' ∧
      ∀ (u : TauCeti.HolderSpace α X ℝ),
        (∀ μ ∈ invariantProbMeasures f, 0 ≤ ∫ x, u x ∂(μ : Measure X)) →
        ∀ x₀ : X, ∃ v : TauCeti.HolderSpace α X ℝ,
          nnHolderNorm α (v : X → ℝ) ≤ K * nnHolderNorm α (u : X → ℝ) ∧
          ‖v‖ ≤ (K' : ℝ) * (nnHolderNorm α (u : X → ℝ) : ℝ) ∧
          v x₀ = 0 ∧ ∀ x : X, 0 ≤ u x + v (f x) - v x :=
  exists_coboundary_holder_of_isRectifiableWith_map h.continuous
    (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos h.pos_scale _))
    (h.isRectifiableWith_snowflake hσα)

/-- When `2 ≤ σ ^ (α : ℝ)` and `μ` is the unique maximizing probability measure for an `α`-Hölder
observable under `f`, the restriction of `f` to `μ.support` is strictly ergodic. -/
theorem IsMetricUniformlyExpanding.isStrictlyErgodic_restrict_support_of_unique_maximizer
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {α : ℝ≥0} [Fact (0 < α)] [Fact (α ≤ 1)] {f : X → X} {σ δ : ℝ}
    (h : IsMetricUniformlyExpanding f σ δ) (hσα : 2 ≤ σ ^ (α : ℝ))
    {φ : TauCeti.HolderSpace α X ℝ} {μ : ProbabilityMeasure X}
    (hμ : μ ∈ maximizingProbMeasures f ⟨φ, φ.continuous⟩)
    (huniq : ∀ ν ∈ maximizingProbMeasures f ⟨φ, φ.continuous⟩, ν = μ) :
    MeasureTheory.IsStrictlyErgodic
      ((mapsTo_support_of_measurePreserving h.continuous hμ.1).restrict
        f (μ : Measure X).support (μ : Measure X).support) :=
  isStrictlyErgodic_restrict_support_of_isRectifiableWith h.continuous
    (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos h.pos_scale _))
    (h.isRectifiableWith_snowflake hσα) hμ huniq

/-- Total `d`-weight along consecutive pairs of a list `l : List α`. -/
@[expose] def chainSum {α : Type*} (d : α → α → ℝ) : List α → ℝ
  | [] => 0
  | [_] => 0
  | a :: b :: l => d a b + chainSum d (b :: l)

/-- Definitional unfolding of `PaperLib.Dynamics.chainSum`. -/
lemma chainSum_def {α : Type*} (d : α → α → ℝ) (l : List α) : chainSum d l = match l with
    | [] => 0 | [_] => 0 | a :: b :: t => d a b + chainSum d (b :: t) := by
  cases l with | nil => rfl | cons _ t => cases t <;> rfl

/-- `chainSum` of the empty list is `0`. -/
@[simp, grind =] lemma chainSum_nil {α : Type*} (d : α → α → ℝ) : chainSum d [] = 0 := rfl

/-- `chainSum` of a singleton list is `0`. -/
@[simp, grind =] lemma chainSum_singleton {α : Type*} (d : α → α → ℝ) (a : α) :
    chainSum d [a] = 0 := rfl

/-- Recursive unfolding of `chainSum` on a list of length at least two. -/
@[simp, grind =] lemma chainSum_cons_cons {α : Type*} (d : α → α → ℝ) (a b : α) (l : List α) :
    chainSum d (a :: b :: l) = d a b + chainSum d (b :: l) := rfl

/-- A metric space `(X, d)` is a length metric space if any two points `x, y : X` can be joined for
every `η > 0` by an `η`-chain `l` from `x` to `y` whose total `dist`-sum is `< dist x y + η`. -/
@[expose] def IsLengthMetric (X : Type*) [MetricSpace X] : Prop := ∀ x y : X, ∀ η > 0,
  ∃ l : List X, l.head? = some x ∧ l.getLast? = some y ∧ l.IsChain (fun a b ↦ dist a b < η) ∧
  chainSum dist l < dist x y + η

/-- Definitional unfolding of `PaperLib.Dynamics.IsLengthMetric`. -/
lemma isLengthMetric_def (X : Type*) [MetricSpace X] : IsLengthMetric X = (∀ x y : X, ∀ η > 0,
    ∃ l : List X, l.head? = some x ∧ l.getLast? = some y ∧
    l.IsChain (fun a b ↦ dist a b < η) ∧ chainSum dist l < dist x y + η) := rfl

/-- Logical characterization of `PaperLib.Dynamics.IsLengthMetric`. -/
lemma isLengthMetric_iff {X : Type*} [MetricSpace X] :
    IsLengthMetric X ↔ ∀ x y : X, ∀ η > 0, ∃ l : List X, l.head? = some x ∧
      l.getLast? = some y ∧ l.IsChain (fun a b ↦ dist a b < η) ∧
      chainSum dist l < dist x y + η := Iff.rfl

private lemma head?_ofFn_succ {α : Type*} {m : ℕ} (g : Fin (m + 1) → α) :
    (List.ofFn g).head? = some (g 0) := by rw [List.ofFn_succ]; rfl

private lemma getLast?_ofFn_succ {α : Type*} :
    ∀ {m : ℕ} (g : Fin (m + 1) → α), (List.ofFn g).getLast? = some (g (Fin.last m))
  | 0, g => by rw [List.ofFn_succ, List.ofFn_zero]; rfl
  | m + 1, g => by
    have hne : List.ofFn (fun i : Fin (m + 1) ↦ g i.succ) ≠ [] := by
      intro h; have := congrArg List.length h; simp at this
    rw [List.ofFn_succ, List.getLast?_cons_of_ne_nil hne,
      getLast?_ofFn_succ (fun i : Fin (m + 1) ↦ g i.succ)]; rfl

private lemma isChain_ofFn_succ {α : Type*} (R : α → α → Prop) {m : ℕ} (g : Fin (m + 1) → α) :
    (List.ofFn g).IsChain R ↔ ∀ i : Fin m, R (g i.castSucc) (g i.succ) := by
  rw [List.isChain_iff_getElem]; simp only [List.length_ofFn, List.getElem_ofFn]
  exact ⟨fun h i ↦ h i.1 (by omega), fun h i hi ↦ h ⟨i, by omega⟩⟩

private lemma chainSum_ofFn_succ {α : Type*} (d : α → α → ℝ) :
    ∀ {m : ℕ} (g : Fin (m + 1) → α),
      chainSum d (List.ofFn g) = ∑ i : Fin m, d (g i.castSucc) (g i.succ)
  | 0, g => by rw [List.ofFn_succ, List.ofFn_zero]; simp
  | m + 1, g => by
    let g' : Fin (m + 1) → α := fun i ↦ g i.succ
    have hsucc : List.ofFn g = g 0 :: List.ofFn g' := List.ofFn_succ
    have hsucc' : List.ofFn g' = g' 0 :: List.ofFn (fun i : Fin m ↦ g' i.succ) := List.ofFn_succ
    rw [hsucc, hsucc', chainSum_cons_cons, ← hsucc', chainSum_ofFn_succ d g', Fin.sum_univ_succ]
    rfl

private lemma exists_real_rep_unitAddCircle (z : UnitAddCircle) :
    ∃ r : ℝ, (r : UnitAddCircle) = z ∧ |r| ≤ 1 / 2 ∧ ‖z‖ = |r| := by
  let r : ℝ := (AddCircle.equivIco (1 : ℝ) (-1 / 2) z : ℝ)
  have hr_mem := (AddCircle.equivIco (1 : ℝ) (-1 / 2) z).2
  have hr_coe : (r : UnitAddCircle) = z := AddCircle.coe_equivIco
  have hr_abs : |r| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hr_mem.1], by linarith [hr_mem.2]⟩
  exact ⟨r, hr_coe, hr_abs, by
    rw [← hr_coe, (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).mpr (by simpa using hr_abs)]⟩

/-- `UnitAddCircle` (`ℝ ⧸ ℤ`) is a length metric space. -/
theorem isLengthMetric_unitAddCircle : IsLengthMetric UnitAddCircle := by
  intro x y η hη; obtain ⟨r, hr_coe, hr_abs, hnorm⟩ := exists_real_rep_unitAddCircle (y - x)
  have hdist_eq : dist x y = |r| := by rw [dist_comm, dist_eq_norm, hnorm]
  obtain ⟨n, hn⟩ := exists_nat_gt (|r| / η)
  let m : ℕ := n + 1; have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.succ_pos n)
  have hstep_lt : |r| / m < η := (div_lt_iff₀ hm_pos).mpr
    (((div_lt_iff₀ hη).mp (hn.trans (by exact_mod_cast Nat.lt_succ_self n))).trans_eq
      (mul_comm _ _))
  have hstep_half : |r / m| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos hm_pos]
    exact (div_le_self (abs_nonneg r) (by exact_mod_cast Nat.succ_pos n)).trans hr_abs
  let g : Fin (m + 1) → UnitAddCircle := fun i ↦ x + (((i.1 : ℝ) / m * r : ℝ) : UnitAddCircle)
  have hstep_dist : ∀ i : Fin m, dist (g i.castSucc) (g i.succ) = |r| / m := fun i ↦ by
    have hdiff : g i.castSucc - g i.succ = (((-r / m : ℝ)) : UnitAddCircle) := by
      simp only [g, Fin.val_castSucc, Fin.val_succ]
      rw [add_sub_add_left_eq_sub, ← AddCircle.coe_sub]; congr 1; push_cast; ring
    rw [dist_eq_norm, hdiff,
      (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).mpr (by simpa [neg_div] using hstep_half),
      neg_div, abs_neg, abs_div, abs_of_pos hm_pos]
  refine ⟨List.ofFn g, by rw [head?_ofFn_succ]; simp [g],
    by rw [getLast?_ofFn_succ]; congr 1; simp [g, hr_coe],
    (isChain_ofFn_succ _ g).mpr fun i ↦ by rw [hstep_dist i]; exact hstep_lt, ?_⟩
  rw [chainSum_ofFn_succ dist g, Finset.sum_congr rfl fun i _ ↦ hstep_dist i,
    Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ hm_pos.ne', ← hdist_eq]
  linarith

private lemma lift_chain_of_isMetricUniformlyExpanding {X : Type*} [MetricSpace X]
    {f : X → X} {σ δ : ℝ} (h : IsMetricUniformlyExpanding f σ δ) :
    ∀ (l : List X) (y : X), l.head? = some (f y) → l.IsChain (fun a b ↦ dist a b < δ) →
      ∃ w : X, l.getLast? = some (f w) ∧ dist y w ≤ σ⁻¹ * chainSum dist l
  | [], _, hhead, _ => by simp at hhead
  | [p], y, hhead, _ => by
    simp only [List.head?_cons, Option.some.injEq] at hhead; exact ⟨y, by simp [hhead], by simp⟩
  | p :: q :: rest, y, hhead, hchain => by
    simp only [List.head?_cons, Option.some.injEq] at hhead; rw [List.isChain_cons_cons] at hchain
    obtain ⟨y', hy'_ball, hfy'⟩ :=
      h.ball_subset_image_ball y (Metric.mem_ball.mpr (by rw [dist_comm, ← hhead]; exact hchain.1))
    have hyy' : σ * dist y y' ≤ dist p q := by
      simpa [hhead, hfy'] using h.mul_dist_le (Metric.mem_ball_self h.pos_scale) hy'_ball
    have hσ_pos : 0 < σ := zero_lt_one.trans h.one_lt_factor
    have hle₁ : dist y y' ≤ σ⁻¹ * dist p q :=
      (by field_simp [hσ_pos.ne'] : dist y y' = σ⁻¹ * (σ * dist y y')).trans_le
        (mul_le_mul_of_nonneg_left hyy' (inv_nonneg.mpr hσ_pos.le))
    obtain ⟨w, hw_last, hw_dist⟩ :=
      lift_chain_of_isMetricUniformlyExpanding h (q :: rest) y' (by simp [hfy']) hchain.2
    refine ⟨w, by simpa using hw_last, (dist_triangle y y' w).trans ?_⟩
    rw [chainSum_cons_cons, mul_add]; exact add_le_add hle₁ hw_dist

private lemma IsMetricUniformlyExpanding.ball_mul_subset_image_ball {X : Type*} [MetricSpace X]
    (hlen : IsLengthMetric X) {f : X → X} {σ δ : ℝ} (h : IsMetricUniformlyExpanding f σ δ)
    (y : X) (R : ℝ) : Metric.ball (f y) (σ * R) ⊆ f '' Metric.ball y R := by
  intro z hz; have hσ_pos : 0 < σ := zero_lt_one.trans h.one_lt_factor
  have hz_lt : dist (f y) z < σ * R := by simpa only [Metric.mem_ball, dist_comm] using hz
  obtain ⟨l, hhead, hlast, hchain, hsum⟩ :=
    hlen (f y) z (min δ (σ * R - dist (f y) z)) (lt_min h.pos_scale (sub_pos.mpr hz_lt))
  obtain ⟨w, hw_last, hw_dist⟩ := lift_chain_of_isMetricUniformlyExpanding h l y hhead
    (hchain.imp fun _ _ hab ↦ hab.trans_le (min_le_left _ _))
  rw [hw_last, Option.some.injEq] at hlast; refine ⟨w, Metric.mem_ball.mpr ?_, hlast⟩
  have hsum_lt : chainSum dist l < σ * R :=
    hsum.trans_le (by linarith [min_le_right δ (σ * R - dist (f y) z)])
  rw [dist_comm]; calc dist y w ≤ σ⁻¹ * chainSum dist l := hw_dist
    _ < σ⁻¹ * (σ * R) := mul_lt_mul_of_pos_left hsum_lt (inv_pos.mpr hσ_pos)
    _ = R := by rw [← mul_assoc, inv_mul_cancel₀ hσ_pos.ne', one_mul]

/-- Every metric uniformly expanding map on a compact length metric space is
topologically exact. -/
theorem IsMetricUniformlyExpanding.isTopologicallyExact {X : Type*} [MetricSpace X]
    [CompactSpace X] (hlen : IsLengthMetric X)
    {f : X → X} {σ δ : ℝ} (h : IsMetricUniformlyExpanding f σ δ) : IsTopologicallyExact f := by
  rw [isTopologicallyExact_iff]; intro U hU ⟨x₀, hx₀⟩
  obtain ⟨ε, hε, hball_U⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
  have hiter : ∀ n : ℕ, Metric.ball (f^[n] x₀) (σ ^ n * ε) ⊆ f^[n] '' Metric.ball x₀ ε := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ', Set.image_comp, pow_succ',
        mul_assoc]
      exact (h.ball_mul_subset_image_ball hlen (f^[n] x₀) (σ ^ n * ε)).trans (Set.image_mono ih)
  obtain ⟨n, hn⟩ :=
    pow_unbounded_of_one_lt ((Metric.diam (Set.univ : Set X) + 1) / ε) h.one_lt_factor
  have hDn : Metric.diam (Set.univ : Set X) + 1 < σ ^ n * ε := (div_lt_iff₀ hε).mp hn
  refine ⟨n, Set.eq_univ_of_univ_subset fun z _ ↦ Set.image_mono hball_U (hiter n ?_)⟩
  exact Metric.mem_ball.mpr ((Metric.dist_le_diam_of_mem isCompact_univ.isBounded
    (Set.mem_univ _) (Set.mem_univ _)).trans_lt (by linarith))

end MetricUniformlyExpanding

/-! ### 6. Positive and negative witnesses on `UnitAddCircle` -/

section Witnesses

/-- Positive witness: `circleMulMap 2` on `UnitAddCircle` is metric uniformly expanding with
factor `2` at scale `1 / 8`. -/
theorem isMetricUniformlyExpanding_circleMulMap_two :
    IsMetricUniformlyExpanding (circleMulMap 2) 2 (1 / 8) := by
  refine ⟨by norm_num, by norm_num, continuous_circleMulMap 2, fun x y hy ↦ ?_,
    fun x a b ha hb ↦ ?_⟩
  · obtain ⟨r, hr_coe, _, hnorm⟩ := exists_real_rep_unitAddCircle (y - circleMulMap 2 x)
    have hr_lt : |r| < 1 / 8 := by rw [← hnorm, ← dist_eq_norm]; exact Metric.mem_ball.mp hy
    refine ⟨x + ((r / 2 : ℝ) : UnitAddCircle), ?_, ?_⟩
    · have hhalf : |r / 2| ≤ 1 / 2 := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left,
        (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).mpr (by simpa using hhalf),
        abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
    · rw [circleMulMap_add, circleMulMap_coe]; norm_num
      rw [mul_div_cancel₀ _ (by norm_num), hr_coe, ← circleMulMap_apply 2 x, add_sub_cancel]
  · have hab : dist a b ≤ 1 / (2 * (2 : ℝ)) := by
      have ha' := Metric.mem_ball.mp ha; have hb' := Metric.mem_ball.mp hb
      rw [dist_comm b x] at hb'; linarith [dist_triangle a x b]
    exact (dist_circleMulMap_eq_of_le (by norm_num : 1 ≤ 2) hab).symm.le

/-- `circleMulMap 2` on `UnitAddCircle` is topologically exact. -/
theorem isTopologicallyExact_circleMulMap_two : IsTopologicallyExact (circleMulMap 2) :=
  isMetricUniformlyExpanding_circleMulMap_two.isTopologicallyExact isLengthMetric_unitAddCircle

/-- Existence of a `1`-Lipschitz observable on `UnitAddCircle` with a unique maximizing
probability measure `μ` such that `circleMulMap 2` restricted to `μ.support` is strictly ergodic. -/
theorem exists_strictlyErgodic_support_circleMulMap_two :
    ∃ (φ : TauCeti.HolderSpace 1 UnitAddCircle ℝ) (μ : ProbabilityMeasure UnitAddCircle)
      (hμ : μ ∈ maximizingProbMeasures (circleMulMap 2) ⟨φ, φ.continuous⟩),
      (∀ ν ∈ maximizingProbMeasures (circleMulMap 2) ⟨φ, φ.continuous⟩, ν = μ) ∧
      MeasureTheory.IsStrictlyErgodic
        ((mapsTo_support_of_measurePreserving (continuous_circleMulMap 2) hμ.1).restrict
          (circleMulMap 2) (μ : Measure UnitAddCircle).support
          (μ : Measure UnitAddCircle).support) := by
  have : Fact (0 < (1 : ℝ≥0)) := ⟨by norm_num⟩; have : Fact ((1 : ℝ≥0) ≤ 1) := ⟨le_rfl⟩
  obtain ⟨φ, ⟨μ, hμ, huniq⟩⟩ := (dense_unique_maximizingProbMeasures_holderSpace
    (X := UnitAddCircle) (α := 1) (continuous_circleMulMap 2)).nonempty
  exact ⟨φ, μ, hμ, huniq,
    IsMetricUniformlyExpanding.isStrictlyErgodic_restrict_support_of_unique_maximizer
      isMetricUniformlyExpanding_circleMulMap_two (by norm_num) hμ huniq⟩

/-- Negative witness: `id : UnitAddCircle → UnitAddCircle` is not metric uniformly expanding. -/
theorem not_isMetricUniformlyExpanding_id_unitAddCircle (σ δ : ℝ) :
    ¬ IsMetricUniformlyExpanding (id : UnitAddCircle → UnitAddCircle) σ δ := by
  rintro ⟨hσ, hδ, _, _, hexp⟩
  let r : ℝ := min (δ / 2) (1 / 4); have hr_pos : 0 < r := lt_min (half_pos hδ) (by norm_num)
  have hr_half : |r| ≤ 1 / 2 := by
    rw [abs_of_pos hr_pos]; exact (min_le_right _ _).trans (by norm_num)
  have hdist : dist (r : UnitAddCircle) 0 = r := by rw [dist_eq_norm, sub_zero,
    (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).mpr (by simpa using hr_half),
    abs_of_pos hr_pos]
  have hle := hexp 0 0 (r : UnitAddCircle) (Metric.mem_ball_self hδ)
    (Metric.mem_ball.mpr (hdist.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ))))
  simp only [id_eq] at hle; rw [dist_comm, hdist] at hle; nlinarith

/-- Negative witness: `id : UnitAddCircle → UnitAddCircle` is not topologically exact. -/
theorem not_isTopologicallyExact_id_unitAddCircle :
    ¬ IsTopologicallyExact (id : UnitAddCircle → UnitAddCircle) := by
  intro h; obtain ⟨n, hn⟩ := (isTopologicallyExact_iff.mp h) (circleIoo 0 (1 / 4))
    (isOpen_circleIoo _ _) (circleIoo_nonempty (by norm_num))
  rw [Function.iterate_id, Set.image_id] at hn
  obtain ⟨x, hx, hxeq⟩ := (mem_circleIoo_iff 0 (1 / 4) _).mp
    (hn.symm ▸ Set.mem_univ ((1 / 2 : ℝ) : UnitAddCircle))
  have hcoe := (AddCircle.coe_eq_coe_iff_of_mem_Ico (a := (0 : ℝ)) (p := (1 : ℝ))
    ⟨hx.1.le, by linarith [hx.2]⟩ ⟨by norm_num, by norm_num⟩).mp hxeq
  linarith [hx.2]

end Witnesses

end PaperLib.Dynamics
