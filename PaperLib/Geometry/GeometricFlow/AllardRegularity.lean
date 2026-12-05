module

public import PaperLib.Geometry.GeometricFlowsMinMax.VarifoldMonotonicity
public import PaperLib.Geometry.MeanCurvatureBernstein.SimonsCone
public import PaperLib.Meta.Megatheorem
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Mathlib.Topology.MetricSpace.Holder
public import TauCeti.MeasureTheory.Covering.EssentialBoundary

import PaperLib.MeasureTheory.Geometric.VarifoldExcess
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.Geometry.MeasureTheory.Rectifiable.Density

/-!
# Allard Varifold Regularity and Codimension-One Minimal Hypersurface Singular Sets

Allard's `C^{1, 1 - k/p}` `ε`-regularity theorem for rectifiable `k`-varifolds with `L^p`
generalized mean curvature (`p > k`) in arbitrary codimension and the
De Giorgi–Almgren–Simons–Federer–Schoen–Simon–Wickramasekara codimension-one singular-set
regularity theorem on open `Ω ⊆ EuclideanSpace ℝ (Fin n)`, built on `Measure (E × (E →L[ℝ] E))`.

## Main declarations
* Exact density, unit-multiplicity, and `L^p` generalized mean curvature:
  `HasExactVarifoldDensityAt`, `IsUnitMultiplicityVarifoldOn`, `HasLpMeanCurvatureOnBall`,
  `allardMeanCurvatureScale`, `allardMassExcess`,
  `IsIntegralVarifoldOn.ae_one_le_varifoldLowerDensity`.
* Smooth embedded submanifolds, regular/singular loci, and Allard graphs:
  `euclideanOrthogonalSplit`, `coordPlaneSubmodule`, `IsSmoothEmbeddedSubmanifoldIn`,
  `varifoldRegularSet`, `varifoldUnitDensityRegularSet`, `varifoldSingularSet`,
  `IsAllardGraphOn`, `IsAllardGraphOn.isSmoothEmbeddedSubmanifoldIn_of_zero`,
  `IsAllardGraphOn.mem_varifoldRegularSet_of_zero`,
  `IsAllardGraphOn.mem_varifoldUnitDensityRegularSet_of_zero`.
* Codimension-one variational predicates and bound under standard Lean axioms projections:
  `IsLocallyAreaMinimizingVarifoldOn`, `IsTwoSidedStableCodimOneVarifoldOn`,
  `HasCodimOneSingularBound`,
  `HasCodimOneSingularBound.singularSet_eq_empty_of_le_seven`,
  `HasCodimOneSingularBound.singularSet_discrete_and_compact_finite_of_eq_eight`,
  `HasCodimOneSingularBound.singularSet_hausdorffMeasure_zero_of_ge_nine`,
  `HasCodimOneSingularBound.singularSet_dimH_le_of_ge_nine`.
* Base-case (under standard Lean axioms) witnesses and hypothesis-sharpness counterexamples:
  `hasExactVarifoldDensityAt_flatPlaneVarifold`,
  `varifoldUnitDensityRegularSet_flatPlaneVarifold`,
  `hasCodimOneSingularBound_flatPlaneVarifold`,
  `varifoldUnitDensityRegularSet_two_smul_flatPlaneVarifold_eq_empty`,
  `simonsCone_smoothSingularSet_eq_singleton_zero`.
* Canonical megatheorems and corollaries: `allard_epsilon_regularity`,
  `deGiorgi_simons_federer_codimOne_regularity`,
  `exists_isAllardGraphOn_of_hasExactVarifoldDensityAt_one`,
  `mem_varifoldUnitDensityRegularSet_iff_hasExactVarifoldDensityAt_one`,
  `unitMultiplicity_stationary_regularity_properties`,
  `codimOne_support_isSmoothEmbeddedSubmanifoldIn_of_le_seven`.
-/

public section

open MeasureTheory Set Filter Metric Module Topology
open scoped ContDiff InnerProductSpace ENNReal NNReal

namespace PaperLib.MeasureTheory

/-! ### 1. Exact Varifold Density, Unit Multiplicity, and `L^p` Mean Curvature -/

section DensityAndMeanCurvature
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E]

/-- `V` has exact `k`-dimensional density `θ ≥ 0` at `x` if `varifoldVolumeRatio k V x r → θ`. -/
def HasExactVarifoldDensityAt (k : ℕ) (V : Measure (E × (E →L[ℝ] E))) (x : E) (θ : ℝ) : Prop :=
  0 ≤ θ ∧ Tendsto (fun r ↦ varifoldVolumeRatio k V x r) (𝓝[>] 0) (𝓝 (ENNReal.ofReal θ))

/-- `V` is unit-multiplicity on `Ω` if it is integral on `Ω` with exact density `1` `‖V‖`-a.e. -/
def IsUnitMultiplicityVarifoldOn [BorelSpace E] (k : ℕ) (Ω : Set E)
    (V : Measure (E × (E →L[ℝ] E))) : Prop :=
  IsIntegralVarifoldOn k Ω V ∧ ∀ᵐ x ∂varifoldWeight k V, HasExactVarifoldDensityAt k V x 1

/-- `V` has `L^p` generalized mean curvature `H : E → E` on `ball x₀ R ⊆ Ω`. -/
def HasLpMeanCurvatureOnBall (k : ℕ) (Ω : Set E) (V : Measure (E × (E →L[ℝ] E)))
    (p : ℝ) (x₀ : E) (R : ℝ) (H : E → E) : Prop :=
  ball x₀ R ⊆ Ω ∧
    (∀ ⦃X : E → E⦄, IsC1CompactlySupportedOn (ball x₀ R) X →
      IntegrableOn (fun x ↦ ⟪H x, X x⟫_ℝ) (ball x₀ R) (varifoldWeight k V) ∧
        varifoldFirstVariation V X = -∫ x in ball x₀ R, ⟪H x, X x⟫_ℝ ∂varifoldWeight k V) ∧
    MemLp H (ENNReal.ofReal p) ((varifoldWeight k V).restrict (ball x₀ R))

section ExplicitScale
variable (k : ℕ) (V : Measure (E × (E →L[ℝ] E))) (p : ℝ) (x₀ : E) (R : ℝ) (H : E → E)
/-- Scale-invariant `L^p` mean-curvature norm `R^(1 - k/p) * ‖H‖_{L^p(ball x₀ R, ‖V‖)}`. -/
@[expose] noncomputable def allardMeanCurvatureScale : ℝ := R ^ (1 - (k : ℝ) / p) *
  (eLpNorm H (ENNReal.ofReal p) ((varifoldWeight k V).restrict (ball x₀ R))).toReal

/-- Nonnegative normalized mass excess `(Θ^k_V(x₀, R) - 1)_+`. -/
@[expose] noncomputable def allardMassExcess : ℝ := max (varifoldRealVolumeRatio k V x₀ R - 1) 0

theorem allardMeanCurvatureScale_def : allardMeanCurvatureScale k V p x₀ R H =
    R ^ (1 - (k : ℝ) / p) *
      (eLpNorm H (ENNReal.ofReal p) ((varifoldWeight k V).restrict (ball x₀ R))).toReal := rfl

theorem allardMassExcess_def :
    allardMassExcess k V x₀ R = max (varifoldRealVolumeRatio k V x₀ R - 1) 0 := rfl

/-- Nonnegativity of `allardMeanCurvatureScale` for `0 ≤ R`. -/
theorem allardMeanCurvatureScale_nonneg {R : ℝ} (hR : 0 ≤ R) :
    0 ≤ allardMeanCurvatureScale k V p x₀ R H :=
  mul_nonneg (Real.rpow_nonneg hR _) ENNReal.toReal_nonneg

@[simp] theorem allardMeanCurvatureScale_zero : allardMeanCurvatureScale k V p x₀ R 0 = 0 := by
  simp [allardMeanCurvatureScale_def]

/-- Nonnegativity of `allardMassExcess`. -/
theorem allardMassExcess_nonneg : 0 ≤ allardMassExcess k V x₀ R := le_max_right _ 0
end ExplicitScale

variable {k : ℕ} {Ω : Set E} {V : Measure (E × (E →L[ℝ] E))} {x x₀ : E} {θ θ₁ θ₂ p R R₀ : ℝ}
  {H : E → E}

@[grind =] theorem hasExactVarifoldDensityAt_iff : HasExactVarifoldDensityAt k V x θ ↔
    0 ≤ θ ∧ Tendsto (fun r ↦ varifoldVolumeRatio k V x r) (𝓝[>] 0) (𝓝 (ENNReal.ofReal θ)) :=
  Iff.rfl

@[grind =] theorem isUnitMultiplicityVarifoldOn_iff [BorelSpace E] :
    IsUnitMultiplicityVarifoldOn k Ω V ↔
      IsIntegralVarifoldOn k Ω V ∧ ∀ᵐ y ∂varifoldWeight k V, HasExactVarifoldDensityAt k V y 1 :=
  Iff.rfl

@[grind =] theorem hasLpMeanCurvatureOnBall_iff :
    HasLpMeanCurvatureOnBall k Ω V p x₀ R H ↔ ball x₀ R ⊆ Ω ∧
      (∀ ⦃X : E → E⦄, IsC1CompactlySupportedOn (ball x₀ R) X →
        IntegrableOn (fun y ↦ ⟪H y, X y⟫_ℝ) (ball x₀ R) (varifoldWeight k V) ∧
          varifoldFirstVariation V X = -∫ y in ball x₀ R, ⟪H y, X y⟫_ℝ ∂varifoldWeight k V) ∧
      MemLp H (ENNReal.ofReal p) ((varifoldWeight k V).restrict (ball x₀ R)) := Iff.rfl

/-- Exact density equals lower density `varifoldLowerDensity k V x`. -/
theorem HasExactVarifoldDensityAt.varifoldLowerDensity_eq (h : HasExactVarifoldDensityAt k V x θ) :
    varifoldLowerDensity k V x = ENNReal.ofReal θ := by
  rw [varifoldLowerDensity_def]; exact h.2.liminf_eq

/-- Uniqueness of the exact `k`-dimensional varifold density at `x`. -/
theorem HasExactVarifoldDensityAt.unique (h₁ : HasExactVarifoldDensityAt k V x θ₁)
    (h₂ : HasExactVarifoldDensityAt k V x θ₂) : θ₁ = θ₂ :=
  (ENNReal.ofReal_eq_ofReal_iff h₁.1 h₂.1).mp
    (h₁.varifoldLowerDensity_eq.symm.trans h₂.varifoldLowerDensity_eq)

/-- Scaling a varifold by `c : ℝ≥0` multiplies its exact density by `(c : ℝ)`. -/
theorem HasExactVarifoldDensityAt.smul (c : ℝ≥0) (h : HasExactVarifoldDensityAt k V x θ) :
    HasExactVarifoldDensityAt k (c • V) x ((c : ℝ) * θ) := by
  refine ⟨mul_nonneg c.2 h.1, ?_⟩
  have hmul : (fun r ↦ varifoldVolumeRatio k (c • V) x r) =
      fun r ↦ (c : ℝ≥0∞) * varifoldVolumeRatio k V x r := by
    ext r; rw [varifoldVolumeRatio_def, varifoldVolumeRatio_def, varifoldWeight_smul, smul_apply,
      ENNReal.smul_def, smul_eq_mul, div_eq_mul_inv, div_eq_mul_inv, mul_assoc]
  rw [hmul, ENNReal.ofReal_mul (NNReal.coe_nonneg c), ENNReal.ofReal_coe_nnreal]
  exact ENNReal.Tendsto.const_mul h.2 (Or.inr ENNReal.coe_ne_top)

/-- Every unit-multiplicity `k`-varifold on `Ω` is integral on `Ω`. -/
theorem IsUnitMultiplicityVarifoldOn.isIntegralVarifoldOn [BorelSpace E]
    (hV : IsUnitMultiplicityVarifoldOn k Ω V) : IsIntegralVarifoldOn k Ω V := hV.1

/-- Every stationary `k`-varifold on `Ω` has `L^p` generalized mean curvature `0` on `ball x₀ R`. -/
theorem hasLpMeanCurvatureOnBall_zero_of_isStationaryVarifoldOn (hV : IsStationaryVarifoldOn k Ω V)
    (p : ℝ) (hball : ball x₀ R ⊆ Ω) : HasLpMeanCurvatureOnBall k Ω V p x₀ R 0 :=
  hasLpMeanCurvatureOnBall_iff.mpr ⟨hball, fun _ hX ↦ ⟨by simp, by
    simp [(isStationaryVarifoldOn_iff.mp hV).2
      (isC1CompactlySupportedOn_iff.mpr ⟨hX.1, hX.2.1, hX.2.2.trans hball⟩)]⟩, MemLp.zero⟩

/-- Shrinking the radius `R ≤ R₀` preserves `HasLpMeanCurvatureOnBall`. -/
theorem HasLpMeanCurvatureOnBall.mono_radius [BorelSpace E]
    (hH : HasLpMeanCurvatureOnBall k Ω V p x₀ R₀ H) (hR : R ≤ R₀) :
    HasLpMeanCurvatureOnBall k Ω V p x₀ R H := by
  have hsub : ball x₀ R ⊆ ball x₀ R₀ := ball_subset_ball hR
  refine hasLpMeanCurvatureOnBall_iff.mpr ⟨hsub.trans hH.1, fun X hX ↦ ?_,
    hH.2.2.mono_measure (Measure.restrict_mono hsub le_rfl)⟩
  rcases hH.2.1 (isC1CompactlySupportedOn_iff.mpr ⟨hX.1, hX.2.1, hX.2.2.trans hsub⟩) with ⟨hi, hf⟩
  exact ⟨hi.mono_set hsub, by
    rw [hf, neg_inj]
    exact setIntegral_eq_of_subset_of_ae_sdiff_eq_zero isOpen_ball.measurableSet.nullMeasurableSet
      hsub (Eventually.of_forall fun _ hy ↦ by
        simp [image_eq_zero_of_notMem_tsupport fun hts ↦ hy.2 (hX.2.2 hts)])⟩

private lemma volume_closedBall_euclidean_eq (k : ℕ) {r : ℝ} (hr : 0 < r) :
    volume (closedBall (0 : EuclideanSpace ℝ (Fin k)) r) =
      volume (ball (0 : EuclideanSpace ℝ (Fin k)) 1) * ENNReal.ofReal (r ^ k) := by
  cases k with
  | zero =>
    rw [show closedBall (0 : EuclideanSpace ℝ (Fin 0)) r = univ from
        eq_univ_of_forall fun y ↦ by simp [Subsingleton.elim y 0, hr.le],
      show ball (0 : EuclideanSpace ℝ (Fin 0)) 1 = univ from
        eq_univ_of_forall fun y ↦ by simp [Subsingleton.elim y 0]]; simp
  | succ m =>
    rw [Measure.addHaar_closedBall volume (0 : EuclideanSpace ℝ (Fin (m + 1))) hr.le,
      finrank_euclideanSpace_fin, mul_comm]

/-- **Rectifiable density lower bound (under standard Lean axioms).** Every integral `k`-varifold
`V` on `Ω`
satisfies `1 ≤ varifoldLowerDensity k V x` for `varifoldWeight k V`-almost every `x`. -/
theorem IsIntegralVarifoldOn.ae_one_le_varifoldLowerDensity [BorelSpace E]
    (hV : IsIntegralVarifoldOn k Ω V) :
    ∀ᵐ y ∂varifoldWeight k V, 1 ≤ varifoldLowerDensity k V y := by
  obtain ⟨hvar, M, θ, Q, hMΩ, hMm, hMr, _, _, hθpos, hθint, hQm, hQtan, hVeq⟩ :=
    isIntegralVarifoldOn_iff.mp hV
  have hwt : varifoldWeight k V = (μHE[k].restrict M).withDensity fun y ↦ (θ y : ℝ≥0∞) := by
    rw [hVeq]; exact varifoldWeight_map_withDensity_eq (θ := θ) hMm hQm (by
      filter_upwards [hQtan] with y hy hyM; obtain ⟨P, hP, hQP⟩ := hy hyM
      exact hQP ▸ starProjection_mem_projectionGrassmannian_iff.mpr hP.1)
  rw [hwt]; refine withDensity_absolutelyContinuous _ _ ?_
  have hle : μHE[k].restrict M ≤ (μHE[k].restrict M).withDensity fun y ↦ (θ y : ℝ≥0∞) :=
    Measure.le_iff.mpr fun s hs ↦ by
      rw [withDensity_apply _ hs]
      calc (μHE[k].restrict M) s = ∫⁻ _ in s, (1 : ℝ≥0∞) ∂μHE[k].restrict M := by simp
        _ ≤ ∫⁻ y in s, (θ y : ℝ≥0∞) ∂μHE[k].restrict M := by
          refine setLIntegral_mono_ae' hs ?_; rw [ae_restrict_iff' hMm]
          filter_upwards [hθint] with y hy hyM _; obtain ⟨m, hm⟩ := hy hyM
          have hm1 : 1 ≤ m := Nat.pos_of_ne_zero fun h0 ↦ by
            have hpos : (0 : ℝ≥0) < (m : ℝ≥0) := hm ▸ (hθpos y).mpr hyM; simp [h0] at hpos
          rw [hm]; exact_mod_cast hm1
  choose rad hrad_pos hrad_sub using fun y : Ω ↦
    nhds_basis_closedBall.mem_iff.mp ((isVarifoldOn_iff.mp hvar).1.mem_nhds y.2)
  obtain ⟨t, ht_cnt, ht_cov⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun y : Ω ↦ ball y.1 (rad y)) (fun _ ↦ isOpen_ball)
  have hpiece : ∀ y ∈ t, ∀ᵐ z ∂μHE[k], z ∈ M ∩ ball y.1 (rad y) →
      1 ≤ varifoldLowerDensity k V z := fun y _ ↦ by
    have : IsFiniteMeasure (μHE[k].restrict (M ∩ ball y.1 (rad y))) := ⟨by
      rw [Measure.restrict_apply MeasurableSet.univ, univ_inter,
        show μHE[k] (M ∩ ball y.1 (rad y)) = (μHE[k].restrict M) (ball y.1 (rad y)) by
          rw [Measure.restrict_apply isOpen_ball.measurableSet, inter_comm]]
      refine lt_of_le_of_lt ((hle _).trans (measure_mono ball_subset_closedBall)) ?_
      rw [← hwt]
      exact hvar.varifoldWeight_lt_top_of_isCompact (isCompact_closedBall _ _) (hrad_sub y)⟩
    have hMrB : TauCeti.CountablyRectifiable k (M ∩ ball y.1 (rad y)) := hMr.mono inter_subset_left
    filter_upwards [hMrB.ae_tendsto_euclideanHausdorffMeasure_inter_closedBall_div
      (hMm.inter isOpen_ball.measurableSet).nullMeasurableSet] with z hz hzMB
    have hc_le (m : ℕ) : ENNReal.ofReal (((m + 1 : ℝ) / (m + 2 : ℝ)) ^ k) ≤
        varifoldLowerDensity k V z := by
      set c : ℝ := (m + 1 : ℝ) / (m + 2 : ℝ)
      have hc0 : 0 < c := by positivity
      have hc1 : c < 1 := (div_lt_one (by positivity)).mpr (by linarith)
      have hmul0 : Tendsto (fun r : ℝ ↦ c * r) (𝓝[>] 0) (𝓝 0) := by
        simpa using (tendsto_id (x := 𝓝 (0 : ℝ)).const_mul c).mono_left nhdsWithin_le_nhds
      have hlimc := ENNReal.Tendsto.const_mul
        ((hz hzMB).comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hmul0
          (eventually_nhdsWithin_of_forall fun _ hr ↦ mul_pos hc0 hr)))
        (Or.inr (ENNReal.ofReal_ne_top (r := c ^ k)))
      rw [mul_one] at hlimc; rw [varifoldLowerDensity_def, ← hlimc.liminf_eq]
      refine liminf_le_liminf ?_
      obtain ⟨δ, hδ0, hδB⟩ := Metric.isOpen_iff.mp isOpen_ball z hzMB.2
      filter_upwards [Ioo_mem_nhdsGT hδ0] with r hr
      have hnum : μHE[k] (M ∩ ball y.1 (rad y) ∩ closedBall z (c * r)) ≤
          varifoldWeight k V (ball z r) := by
        have hcb_B : closedBall z (c * r) ⊆ ball y.1 (rad y) :=
          (closedBall_subset_ball (by nlinarith [hr.1, hr.2])).trans hδB
        rw [hwt, show μHE[k] (M ∩ ball y.1 (rad y) ∩ closedBall z (c * r)) =
            (μHE[k].restrict M) (closedBall z (c * r)) by
          rw [Measure.restrict_apply isClosed_closedBall.measurableSet]
          congr 1; ext w; exact ⟨fun h ↦ ⟨h.2, h.1.1⟩, fun h ↦ ⟨⟨h.2, hcb_B h.1⟩, h.1⟩⟩]
        exact (hle _).trans (measure_mono (closedBall_subset_ball (by nlinarith [hr.1])))
      dsimp only [Function.comp_def]
      rw [varifoldVolumeRatio_def, volume_closedBall_euclidean_eq k (mul_pos hc0 hr.1), mul_pow,
        ENNReal.ofReal_mul (pow_nonneg hc0.le k),
        mul_left_comm (volume (ball (0 : EuclideanSpace ℝ (Fin k)) 1)), div_eq_mul_inv,
        ← mul_assoc, ← div_eq_mul_inv,
        ENNReal.mul_div_mul_left _ _ (ENNReal.ofReal_pos.mpr (pow_pos hc0 k)).ne'
          ENNReal.ofReal_ne_top]; gcongr
    have hlim_seq : Tendsto (fun m : ℕ ↦ ENNReal.ofReal (((m + 1 : ℝ) / (m + 2 : ℝ)) ^ k))
        atTop (𝓝 1) := by
      have h1 : (fun m : ℕ ↦ ((m : ℝ) + 1) / ((m : ℝ) + 2)) =
          fun m : ℕ ↦ 1 - 1 / (((m + 1 : ℕ) : ℝ) + 1) := by
        ext m; push_cast; field_simp [show (m : ℝ) + 1 + 1 ≠ 0 by positivity]; ring
      simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto (1 ^ k)).comp
        ((continuous_pow k).continuousAt.tendsto.comp <| by
          rw [h1]; simpa using tendsto_const_nhds.sub
            ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)))
    exact le_of_tendsto hlim_seq (Eventually.of_forall hc_le)
  change ∀ᵐ z ∂μHE[k].restrict M, _; rw [ae_restrict_iff' hMm]
  filter_upwards [(ae_ball_iff ht_cnt).mpr hpiece] with z hz hzM
  have hz_cov : z ∈ ⋃ y ∈ t, ball y.1 (rad y) := by
    rw [ht_cov]; exact mem_iUnion.mpr ⟨⟨z, hMΩ hzM⟩, mem_ball_self (hrad_pos ⟨z, hMΩ hzM⟩)⟩
  obtain ⟨y, hyt, hzy⟩ := mem_iUnion₂.mp hz_cov; exact hz y hyt ⟨hzM, hzy⟩
end DensityAndMeanCurvature

/-! ### 2. Smooth Embedded Submanifolds, Regular/Singular Loci, and `IsAllardGraphOn` -/
section SubmanifoldAndGraph
private noncomputable def euclideanTangentialProj (n k : ℕ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin k) := LinearMap.toContinuousLinearMap
  { toFun := fun w ↦ WithLp.toLp 2 fun j : Fin k ↦ if h : j.val < n then w ⟨j.val, h⟩ else 0
    map_add' := fun _ _ ↦ by ext j; simp only [PiLp.add_apply]; split_ifs <;> simp
    map_smul' := fun _ _ ↦ by
      ext j; simp only [PiLp.smul_apply, RingHom.id_apply]; split_ifs <;> simp }

private noncomputable def euclideanNormalProj (n k : ℕ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n - k)) := LinearMap.toContinuousLinearMap
  { toFun := fun w ↦ WithLp.toLp 2 fun j : Fin (n - k) ↦
      if h : k + j.val < n then w ⟨k + j.val, h⟩ else 0
    map_add' := fun _ _ ↦ by ext j; simp only [PiLp.add_apply]; split_ifs <;> simp
    map_smul' := fun _ _ ↦ by
      ext j; simp only [PiLp.smul_apply, RingHom.id_apply]; split_ifs <;> simp }

/-- Orthogonal direct-sum assembly `ℝ^k × ℝ^{n - k} →L[ℝ] ℝ^n`. -/
@[expose] noncomputable def euclideanOrthogonalSplit (n k : ℕ) :
    (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n - k))) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p ↦ WithLp.toLp 2 fun i : Fin n ↦ if h : i.val < k then p.1 ⟨i.val, h⟩
        else if h' : i.val - k < n - k then p.2 ⟨i.val - k, h'⟩ else 0
      map_add' := fun _ _ ↦ by
        ext i; simp only [Prod.fst_add, Prod.snd_add, PiLp.add_apply]; split_ifs <;> simp
      map_smul' := fun _ _ ↦ by
        ext i; simp only [Prod.smul_fst, Prod.smul_snd, PiLp.smul_apply, RingHom.id_apply]
        split_ifs <;> simp }

@[simp] theorem euclideanOrthogonalSplit_apply (n k : ℕ)
    (p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n - k))) (i : Fin n) :
    euclideanOrthogonalSplit n k p i = if h : i.val < k then p.1 ⟨i.val, h⟩
      else if h' : i.val - k < n - k then p.2 ⟨i.val - k, h'⟩ else 0 := rfl

private lemma euclideanTangentialProj_orthogonalSplit {n k : ℕ} (hkn : k ≤ n) (y z) :
    euclideanTangentialProj n k (euclideanOrthogonalSplit n k (y, z)) = y := by
  ext j; simp [euclideanTangentialProj, lt_of_lt_of_le j.isLt hkn]

private lemma euclideanNormalProj_orthogonalSplit {n k : ℕ} (hkn : k ≤ n) (y z) :
    euclideanNormalProj n k (euclideanOrthogonalSplit n k (y, z)) = z := by
  ext j; simp [euclideanNormalProj, show k + j.val < n by omega]

private lemma euclideanOrthogonalSplit_proj_eq {n k : ℕ} (hkn : k ≤ n) (w) :
    euclideanOrthogonalSplit n k
      (euclideanTangentialProj n k w, euclideanNormalProj n k w) = w := by
  ext i; by_cases hi : i.val < k
  · simp [euclideanTangentialProj, hi]
  · simp [euclideanNormalProj, hi,
      show i.val - k < n - k by omega, show k + (i.val - k) = i.val by omega]

private lemma norm_euclideanTangentialProj_le {n k : ℕ} (hkn : k ≤ n) (w) :
    ‖euclideanTangentialProj n k w‖ ≤ ‖w‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq]
  let emb : Fin k ↪ Fin n := ⟨fun j ↦ ⟨j.val, lt_of_lt_of_le j.isLt hkn⟩,
    fun _ _ h ↦ Fin.ext (by simpa [Fin.ext_iff] using h)⟩
  calc ∑ j : Fin k, ‖(euclideanTangentialProj n k w) j‖ ^ 2
      = ∑ j : Fin k, ‖w (emb j)‖ ^ 2 := Finset.sum_congr rfl fun j _ ↦ by
        simp [euclideanTangentialProj, lt_of_lt_of_le j.isLt hkn]; rfl
    _ = ∑ i ∈ Finset.univ.map emb, ‖w i‖ ^ 2 := (Finset.sum_map _ emb fun i ↦ ‖w i‖ ^ 2).symm
    _ ≤ ∑ i : Fin n, ‖w i‖ ^ 2 := Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _

/-- Standard `k`-dimensional coordinate subspace `{w ∈ ℝ^n | ∀ i ≥ k, w i = 0}`. -/
def coordPlaneSubmodule (n k : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin n)) where
  carrier := {w | ∀ i : Fin n, k ≤ i.val → w i = 0}
  add_mem' ha hb i hi := by simp [ha i hi, hb i hi]
  zero_mem' _ _ := by simp
  smul_mem' _ _ ha i hi := by simp [ha i hi]

@[grind =] theorem mem_coordPlaneSubmodule_iff {n k : ℕ} {w : EuclideanSpace ℝ (Fin n)} :
    w ∈ coordPlaneSubmodule n k ↔ ∀ i : Fin n, k ≤ i.val → w i = 0 := Iff.rfl

/-- For `k ≤ n`, `coordPlaneSubmodule n k` has dimension `k`. -/
theorem finrank_coordPlaneSubmodule {n k : ℕ} (hkn : k ≤ n) :
    Module.finrank ℝ (coordPlaneSubmodule n k) = k := by
  let e : EuclideanSpace ℝ (Fin k) ≃ₗ[ℝ] coordPlaneSubmodule n k :=
    { toFun := fun y ↦ ⟨euclideanOrthogonalSplit n k (y, 0), fun i hi ↦ by
        simp [not_lt.mpr hi]⟩
      invFun := fun w ↦ euclideanTangentialProj n k w.1
      left_inv := fun y ↦ euclideanTangentialProj_orthogonalSplit hkn y 0
      right_inv := fun w ↦ Subtype.ext <| by
        ext i; by_cases hi : i.val < k
        · simp [euclideanTangentialProj, hi]
        · simp [hi, w.2 i (not_lt.mp hi)]
      map_add' := fun x y ↦ Subtype.ext <| by
        simpa [Prod.mk_add_mk] using (euclideanOrthogonalSplit n k).map_add (x, 0) (y, 0)
      map_smul' := fun c x ↦ Subtype.ext <| by
        simpa [Prod.smul_mk] using (euclideanOrthogonalSplit n k).map_smul c (x, 0) }
  rw [← e.finrank_eq, finrank_euclideanSpace_fin]

/-- `S ⊆ ℝ^n` is a `C^∞` embedded `k`-submanifold inside open `W` if `k ≤ n` and every `x ∈ S ∩ W`
admits a local `C^∞` flattening diffeomorphism onto the first `k` coordinates. -/
def IsSmoothEmbeddedSubmanifoldIn {n : ℕ} (k : ℕ) (W S : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  k ≤ n ∧ IsOpen W ∧ ∀ x ∈ S ∩ W, ∃ (O O' : Set (EuclideanSpace ℝ (Fin n)))
    (ψ ψ' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
    IsOpen O ∧ IsOpen O' ∧ x ∈ O ∧ O ⊆ W ∧ ContDiffOn ℝ ∞ ψ O ∧ ContDiffOn ℝ ∞ ψ' O' ∧
    MapsTo ψ O O' ∧ MapsTo ψ' O' O ∧ (∀ y ∈ O, ψ' (ψ y) = y) ∧ (∀ z ∈ O', ψ (ψ' z) = z) ∧
    (∀ y ∈ O, y ∈ S ↔ ∀ i : Fin n, k ≤ i.val → ψ y i = 0)

@[grind =] theorem isSmoothEmbeddedSubmanifoldIn_iff {n k : ℕ}
    {W S : Set (EuclideanSpace ℝ (Fin n))} :
    IsSmoothEmbeddedSubmanifoldIn k W S ↔
      k ≤ n ∧ IsOpen W ∧ ∀ x ∈ S ∩ W, ∃ (O O' : Set (EuclideanSpace ℝ (Fin n)))
        (ψ ψ' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
        IsOpen O ∧ IsOpen O' ∧ x ∈ O ∧ O ⊆ W ∧ ContDiffOn ℝ ∞ ψ O ∧ ContDiffOn ℝ ∞ ψ' O' ∧
        MapsTo ψ O O' ∧ MapsTo ψ' O' O ∧ (∀ y ∈ O, ψ' (ψ y) = y) ∧ (∀ z ∈ O', ψ (ψ' z) = z) ∧
        (∀ y ∈ O, y ∈ S ↔ ∀ i : Fin n, k ≤ i.val → ψ y i = 0) := Iff.rfl

section RegularSingularSets
section ExplicitDefs
variable {n : ℕ} (k : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
  (V : Measure (EuclideanSpace ℝ (Fin n) ×
    (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))))
/-- Interior smooth regular locus `Reg(V) ⊆ spt‖V‖ ∩ Ω`. -/
noncomputable def varifoldRegularSet : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | x ∈ (varifoldWeight k V).support ∧ x ∈ Ω ∧
    ∃ W, x ∈ W ∧ W ⊆ Ω ∧ IsSmoothEmbeddedSubmanifoldIn k W (varifoldWeight k V).support}

/-- Unit-density smooth regular locus `Reg_1(V) ⊆ Reg(V)`. -/
noncomputable def varifoldUnitDensityRegularSet : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | x ∈ (varifoldWeight k V).support ∧ x ∈ Ω ∧
    ∃ W, x ∈ W ∧ W ⊆ Ω ∧ IsSmoothEmbeddedSubmanifoldIn k W (varifoldWeight k V).support ∧
      ∀ y ∈ (varifoldWeight k V).support ∩ W, HasExactVarifoldDensityAt k V y 1}

/-- Interior singular set `Sing(V) = (spt‖V‖ ∩ Ω) \ Reg(V)`. -/
noncomputable def varifoldSingularSet : Set (EuclideanSpace ℝ (Fin n)) :=
  ((varifoldWeight k V).support ∩ Ω) \ varifoldRegularSet k Ω V

/-- `Reg_1(V)` is open in the subspace topology of `spt‖V‖`. -/
theorem isOpen_preimage_varifoldUnitDensityRegularSet :
    IsOpen ((Subtype.val : ↥(varifoldWeight k V).support → EuclideanSpace ℝ (Fin n)) ⁻¹'
      varifoldUnitDensityRegularSet k Ω V) := by
  rw [isOpen_induced_iff]
  refine ⟨⋃ (W : Set (EuclideanSpace ℝ (Fin n))) (_ : W ⊆ Ω)
    (_ : IsSmoothEmbeddedSubmanifoldIn k W (varifoldWeight k V).support)
    (_ : ∀ y ∈ (varifoldWeight k V).support ∩ W, HasExactVarifoldDensityAt k V y 1), W,
    isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦ isOpen_iUnion fun hsm ↦
      isOpen_iUnion fun _ ↦ hsm.2.1, ?_⟩
  ext ⟨x, hxS⟩; simp only [mem_preimage, mem_iUnion]
  exact ⟨fun ⟨W, hWΩ, hsm, hdens, hxW⟩ ↦ ⟨hxS, hWΩ hxW, W, hxW, hWΩ, hsm, hdens⟩,
    fun ⟨_, _, W, hxW, hWΩ, hsm, hdens⟩ ↦ ⟨W, hWΩ, hsm, hdens, hxW⟩⟩

/-- `Reg_1(V) ⊆ Reg(V)`. -/
theorem varifoldUnitDensityRegularSet_subset_varifoldRegularSet :
    varifoldUnitDensityRegularSet k Ω V ⊆ varifoldRegularSet k Ω V := by
  rintro x ⟨hxS, hxΩ, W, hxW, hWΩ, hsm, _⟩; exact ⟨hxS, hxΩ, W, hxW, hWΩ, hsm⟩

/-- `Reg(V)` and `Sing(V)` partition `spt‖V‖ ∩ Ω`. -/
@[simp] theorem varifoldRegularSet_union_varifoldSingularSet :
    varifoldRegularSet k Ω V ∪ varifoldSingularSet k Ω V = (varifoldWeight k V).support ∩ Ω :=
  union_sdiff_self.trans (union_eq_self_of_subset_left fun _ hx ↦ ⟨hx.1, hx.2.1⟩)
end ExplicitDefs

/-- Direct existential formulation of Allard's `C^{1, 1 - k/p}` graphical representation of `V` on
`ball x₀ (γ * R)` with orthogonal frame `Q` and height map `u : ℝ^k → ℝ^{n - k}`. -/
def IsAllardGraphOn {n : ℕ} (k : ℕ)
    (V : Measure (EuclideanSpace ℝ (Fin n) ×
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))))
    (p : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (R γ C₀ : ℝ)
    (H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin (n - k))),
    ContDiffOn ℝ 1 u (ball 0 (γ * R)) ∧ u 0 = 0 ∧
    (∃ gradBound holderConst : ℝ≥0,
      (gradBound : ℝ) + (γ * R) ^ (1 - (k : ℝ) / p) * (holderConst : ℝ) ≤
        C₀ * (Real.sqrt (allardMassExcess k V x₀ R) + allardMeanCurvatureScale k V p x₀ R H) ∧
      (∀ y ∈ ball 0 (γ * R), ‖fderiv ℝ u y‖ ≤ (gradBound : ℝ)) ∧
      HolderOnWith holderConst (Real.toNNReal (1 - (k : ℝ) / p)) (fderiv ℝ u) (ball 0 (γ * R))) ∧
    ((fun x ↦ Q (x - x₀)) '' (varifoldWeight k V).support ∩ ball 0 (γ * R) =
      {w | ∃ y ∈ ball (0 : EuclideanSpace ℝ (Fin k)) (γ * R),
        w = euclideanOrthogonalSplit n k (y, u y)} ∩ ball 0 (γ * R)) ∧
    (allardMeanCurvatureScale k V p x₀ R H = 0 → ContDiffOn ℝ ∞ u (ball 0 (γ * R)))

variable {n k : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
  {V : Measure (EuclideanSpace ℝ (Fin n) ×
    (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))}

@[grind =] theorem mem_varifoldRegularSet_iff {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ varifoldRegularSet k Ω V ↔ x ∈ (varifoldWeight k V).support ∧ x ∈ Ω ∧
      ∃ W, x ∈ W ∧ W ⊆ Ω ∧ IsSmoothEmbeddedSubmanifoldIn k W (varifoldWeight k V).support := Iff.rfl

@[grind =] theorem mem_varifoldUnitDensityRegularSet_iff {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ varifoldUnitDensityRegularSet k Ω V ↔ x ∈ (varifoldWeight k V).support ∧ x ∈ Ω ∧
      ∃ W, x ∈ W ∧ W ⊆ Ω ∧ IsSmoothEmbeddedSubmanifoldIn k W (varifoldWeight k V).support ∧
        ∀ y ∈ (varifoldWeight k V).support ∩ W, HasExactVarifoldDensityAt k V y 1 := Iff.rfl

@[grind =] theorem mem_varifoldSingularSet_iff {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ varifoldSingularSet k Ω V ↔
      (x ∈ (varifoldWeight k V).support ∧ x ∈ Ω) ∧ x ∉ varifoldRegularSet k Ω V := Iff.rfl

@[grind =] theorem isAllardGraphOn_iff {p : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)} {R γ C₀ : ℝ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} :
    IsAllardGraphOn k V p x₀ R γ C₀ H ↔
      ∃ (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
        (u : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin (n - k))),
        ContDiffOn ℝ 1 u (ball 0 (γ * R)) ∧ u 0 = 0 ∧
        (∃ gradBound holderConst : ℝ≥0,
          (gradBound : ℝ) + (γ * R) ^ (1 - (k : ℝ) / p) * (holderConst : ℝ) ≤
            C₀ * (Real.sqrt (allardMassExcess k V x₀ R) +
              allardMeanCurvatureScale k V p x₀ R H) ∧
          (∀ y ∈ ball 0 (γ * R), ‖fderiv ℝ u y‖ ≤ (gradBound : ℝ)) ∧
          HolderOnWith holderConst (Real.toNNReal (1 - (k : ℝ) / p)) (fderiv ℝ u)
            (ball 0 (γ * R))) ∧
        ((fun x ↦ Q (x - x₀)) '' (varifoldWeight k V).support ∩ ball 0 (γ * R) =
          {w | ∃ y ∈ ball (0 : EuclideanSpace ℝ (Fin k)) (γ * R),
            w = euclideanOrthogonalSplit n k (y, u y)} ∩ ball 0 (γ * R)) ∧
        (allardMeanCurvatureScale k V p x₀ R H = 0 → ContDiffOn ℝ ∞ u (ball 0 (γ * R))) := Iff.rfl

/-- Every point of `Reg_1(V)` has exact `k`-dimensional varifold density `1`. -/
theorem hasExactVarifoldDensityAt_one_of_mem_varifoldUnitDensityRegularSet
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ varifoldUnitDensityRegularSet k Ω V) :
    HasExactVarifoldDensityAt k V x 1 := by
  rcases hx with ⟨hxS, _, W, hxW, _, _, hdens⟩; exact hdens x ⟨hxS, hxW⟩

/-- Empty singular set on open `Ω` (`k ≤ n`) makes `spt‖V‖` a smooth embedded `k`-submanifold. -/
theorem isSmoothEmbeddedSubmanifoldIn_of_varifoldSingularSet_eq_empty (hΩ : IsOpen Ω)
    (hkn : k ≤ n) (hsing : varifoldSingularSet k Ω V = ∅) :
    IsSmoothEmbeddedSubmanifoldIn k Ω (varifoldWeight k V).support :=
  ⟨hkn, hΩ, fun x hx ↦ by
    obtain ⟨_, _, W, hxW, hWΩ, hsmW⟩ : x ∈ varifoldRegularSet k Ω V :=
      by_contra fun hnot ↦ eq_empty_iff_forall_notMem.mp hsing x ⟨hx, hnot⟩
    obtain ⟨O, O', ψ, ψ', hO, hO', hxO, hOW, hψ, hψ', hmψ, hmψ', hlr, hrl, hslice⟩ :=
      hsmW.2.2 x ⟨hx.1, hxW⟩
    exact ⟨O, O', ψ, ψ', hO, hO', hxO, hOW.trans hWΩ, hψ, hψ', hmψ, hmψ', hlr, hrl, hslice⟩⟩

/-- **Graph-to-smooth-submanifold bridge (under standard Lean axioms).** An Allard graph with `H =
0` makes
`spt‖V‖` a `C^∞` embedded `k`-submanifold inside `ball x₀ (γ * R)`. -/
theorem IsAllardGraphOn.isSmoothEmbeddedSubmanifoldIn_of_zero
    {p : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)} {R γ C₀ : ℝ}
    (hG : IsAllardGraphOn k V p x₀ R γ C₀ 0) (hkn : k ≤ n) :
    IsSmoothEmbeddedSubmanifoldIn k (ball x₀ (γ * R)) (varifoldWeight k V).support := by
  obtain ⟨Q, u, _, _, _, hgraph, hsmooth⟩ := hG
  let pT := euclideanTangentialProj n k; let pN := euclideanNormalProj n k
  let Φ (w) := euclideanOrthogonalSplit n k (pT w, pN w - u (pT w))
  let Ψ (w) := euclideanOrthogonalSplit n k (pT w, pN w + u (pT w))
  have hΨΦ (w) : Ψ (Φ w) = w := by simp [Φ, Ψ, pT, pN, euclideanTangentialProj_orthogonalSplit hkn,
    euclideanNormalProj_orthogonalSplit hkn, euclideanOrthogonalSplit_proj_eq hkn]
  have hΦΨ (w) : Φ (Ψ w) = w := by simp [Φ, Ψ, pT, pN, euclideanTangentialProj_orthogonalSplit hkn,
    euclideanNormalProj_orthogonalSplit hkn, euclideanOrthogonalSplit_proj_eq hkn]
  let cyl := pT ⁻¹' ball (0 : EuclideanSpace ℝ (Fin k)) (γ * R)
  have hcyl : IsOpen cyl := isOpen_ball.preimage pT.continuous
  have hball_cyl : ball (0 : EuclideanSpace ℝ (Fin n)) (γ * R) ⊆ cyl := fun w hw ↦ by
    rw [mem_preimage, mem_ball, dist_zero_right]
    exact lt_of_le_of_lt (norm_euclideanTangentialProj_le hkn w) (by simpa using hw)
  have hu_c : ContDiffOn ℝ ∞ (fun w ↦ u (pT w)) cyl :=
    (hsmooth (allardMeanCurvatureScale_zero k V p x₀ R)).comp pT.contDiff.contDiffOn fun _ h ↦ h
  have hΨ_sm : ContDiffOn ℝ ∞ Ψ cyl := (euclideanOrthogonalSplit n k).contDiff.comp_contDiffOn
    (pT.contDiff.contDiffOn.prodMk (pN.contDiff.contDiffOn.add hu_c))
  have hA_ball (x) (hx : x ∈ ball x₀ (γ * R)) : Q (x - x₀) ∈ ball 0 (γ * R) := by
    rw [mem_ball, dist_zero_right, Q.norm_map]; rwa [← dist_eq_norm, ← mem_ball]
  refine ⟨hkn, isOpen_ball, fun x hx ↦ ⟨ball x₀ (γ * R), cyl ∩ Ψ ⁻¹' ball 0 (γ * R),
    fun y ↦ Φ (Q (y - x₀)), fun z ↦ x₀ + Q.symm (Ψ z), isOpen_ball,
    isOpen_iff_mem_nhds.mpr fun z hz ↦ Filter.inter_mem (hcyl.mem_nhds hz.1)
      (((hΨ_sm.continuousOn z hz.1).continuousAt (hcyl.mem_nhds hz.1)).preimage_mem_nhds
        (isOpen_ball.mem_nhds hz.2)), hx.2, Subset.rfl,
    ((euclideanOrthogonalSplit n k).contDiff.comp_contDiffOn
      (pT.contDiff.contDiffOn.prodMk (pN.contDiff.contDiffOn.sub hu_c))).comp
      (Q.toContinuousLinearEquiv.contDiff.comp (contDiff_id.sub contDiff_const)).contDiffOn
      fun y hy ↦ hball_cyl (hA_ball y hy),
    (contDiff_const.add Q.symm.toContinuousLinearEquiv.contDiff).contDiffOn.comp
      (hΨ_sm.mono inter_subset_left) (mapsTo_univ _ _),
    fun y hy ↦ ⟨by dsimp only [cyl, Φ, pT]; rw [mem_preimage,
      euclideanTangentialProj_orthogonalSplit hkn]; exact hball_cyl (hA_ball y hy),
      by dsimp only; rw [mem_preimage, hΨΦ]; exact hA_ball y hy⟩,
    fun z hz ↦ by rw [mem_ball, dist_self_add_left, Q.symm.norm_map]; simpa using hz.2,
    fun y _ ↦ by dsimp only; rw [hΨΦ, Q.symm_apply_apply, add_sub_cancel],
    fun z _ ↦ by dsimp only; rw [add_sub_cancel_left, Q.apply_symm_apply, hΦΨ], fun y hy ↦ ?_⟩⟩
  have hAy := hA_ball y hy; refine ⟨fun hyS i hi ↦ ?_, fun hzero ↦ ?_⟩
  · have hmem : Q (y - x₀) ∈ (fun p ↦ Q (p - x₀)) '' (varifoldWeight k V).support ∩
        ball 0 (γ * R) := ⟨⟨y, hyS, rfl⟩, hAy⟩
    rw [hgraph] at hmem; obtain ⟨_, _, hEq⟩ := hmem.1; dsimp only [Φ, pT, pN]
    rw [hEq, euclideanTangentialProj_orthogonalSplit hkn, euclideanNormalProj_orthogonalSplit hkn,
      sub_self]; simp [not_lt.mpr hi]
  · have hnorm0 : pN (Q (y - x₀)) - u (pT (Q (y - x₀))) = 0 := by
      ext j; simpa [Φ, show ¬ (k + j.val) < k by omega, show k + j.val - k < n - k by omega,
        show (⟨k + j.val - k, by omega⟩ : Fin (n - k)) = j from Fin.ext (by dsimp; omega)] using
          hzero ⟨k + j.val, by omega⟩ (Nat.le_add_right k j.val)
    have hAy_graph : Q (y - x₀) ∈ {w | ∃ y₀ ∈ ball (0 : EuclideanSpace ℝ (Fin k)) (γ * R),
        w = euclideanOrthogonalSplit n k (y₀, u y₀)} ∩ ball 0 (γ * R) :=
      ⟨⟨pT (Q (y - x₀)), hball_cyl hAy, by
        have h := (euclideanOrthogonalSplit_proj_eq hkn (Q (y - x₀))).symm
        rwa [sub_eq_zero.mp hnorm0] at h⟩, hAy⟩
    rw [← hgraph] at hAy_graph; obtain ⟨p, hpS, hpEq⟩ := hAy_graph.1
    rwa [← sub_left_injective (Q.injective hpEq)]

/-- **Graph-to-regular-locus bridge (under standard Lean axioms).** An Allard graph with `H = 0`
places `x₀` in
`varifoldRegularSet k Ω V`. -/
theorem IsAllardGraphOn.mem_varifoldRegularSet_of_zero
    {p : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)} {R γ C₀ : ℝ}
    (hG : IsAllardGraphOn k V p x₀ R γ C₀ 0) (hkn : k ≤ n) (hγR : 0 < γ * R)
    (hx₀S : x₀ ∈ (varifoldWeight k V).support) (hballΩ : ball x₀ (γ * R) ⊆ Ω) :
    x₀ ∈ varifoldRegularSet k Ω V :=
  ⟨hx₀S, hballΩ (mem_ball_self hγR), ball x₀ (γ * R), mem_ball_self hγR, hballΩ,
    hG.isSmoothEmbeddedSubmanifoldIn_of_zero hkn⟩

/-- **Graph-to-unit-density-regular-locus bridge (under standard Lean axioms).** An Allard graph
with `H = 0` and
uniform unit density on `ball x₀ (γ * R)` places `x₀` in `varifoldUnitDensityRegularSet k Ω V`. -/
theorem IsAllardGraphOn.mem_varifoldUnitDensityRegularSet_of_zero
    {p : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)} {R γ C₀ : ℝ}
    (hG : IsAllardGraphOn k V p x₀ R γ C₀ 0) (hkn : k ≤ n) (hγR : 0 < γ * R)
    (hx₀S : x₀ ∈ (varifoldWeight k V).support) (hballΩ : ball x₀ (γ * R) ⊆ Ω)
    (hdens : ∀ x ∈ (varifoldWeight k V).support ∩ ball x₀ (γ * R),
      HasExactVarifoldDensityAt k V x 1) :
    x₀ ∈ varifoldUnitDensityRegularSet k Ω V :=
  ⟨hx₀S, hballΩ (mem_ball_self hγR), ball x₀ (γ * R), mem_ball_self hγR, hballΩ,
    hG.isSmoothEmbeddedSubmanifoldIn_of_zero hkn, hdens⟩
end RegularSingularSets
end SubmanifoldAndGraph

/-! ### 3. Codimension-One Area-Minimizing, Stable, and Singular-Bound Predicates -/

section CodimOnePredicates
section ExplicitCodimOneDefs
variable (n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
  (V : Measure (EuclideanSpace ℝ (Fin n) ×
    (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))))
/-- Clause (I) of De Giorgi–Simons–Federer regularity: stationary integral `(n - 1)`-varifold
arising as the essential boundary of a locally perimeter-minimizing set. -/
def IsLocallyAreaMinimizingVarifoldOn : Prop :=
  IsIntegralVarifoldOn (n - 1) Ω V ∧ IsStationaryVarifoldOn (n - 1) Ω V ∧
    ∃ A : Set (EuclideanSpace ℝ (Fin n)), MeasurableSet A ∧
      varifoldWeight (n - 1) V = μHE[n - 1].restrict (TauCeti.essentialBoundary volume A ∩ Ω) ∧
      ∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K → K ⊆ Ω →
        ∀ B : Set (EuclideanSpace ℝ (Fin n)), MeasurableSet B → symmDiff B A ⊆ K →
          μHE[n - 1] (TauCeti.essentialBoundary volume A ∩ K) ≤
            μHE[n - 1] (TauCeti.essentialBoundary volume B ∩ K)

/-- Clause (II) of Schoen–Simon–Wickramasekara regularity: stationary integral `(n - 1)`-varifold
with two-sided area-stable regular locus and `μH[n - 2] (sing(V)) = 0`. -/
def IsTwoSidedStableCodimOneVarifoldOn : Prop :=
  IsIntegralVarifoldOn (n - 1) Ω V ∧ IsStationaryVarifoldOn (n - 1) Ω V ∧
    (∃ ν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
      ContDiffOn ℝ ∞ ν (varifoldRegularSet (n - 1) Ω V) ∧
      (∀ x ∈ varifoldRegularSet (n - 1) Ω V, ‖ν x‖ = 1) ∧
      (∀ x ∈ varifoldRegularSet (n - 1) Ω V, ∀ γ : ℝ → EuclideanSpace ℝ (Fin n),
        ContDiff ℝ ∞ γ → γ 0 = x → range γ ⊆ varifoldRegularSet (n - 1) Ω V →
          ⟪ν x, deriv γ 0⟫_ℝ = 0) ∧
      ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        tsupport φ ⊆ Ω \ varifoldSingularSet (n - 1) Ω V →
        let areaAt : ℝ → ℝ := fun s ↦ (μHE[n - 1] ((fun x ↦ x + s • (φ x • ν x)) ''
          ((varifoldWeight (n - 1) V).support ∩ tsupport φ))).toReal
        ∀ ε > (0 : ℝ), ∀ᶠ t in 𝓝[>] 0, -ε * t ^ 2 ≤ areaAt t + areaAt (-t) - 2 * areaAt 0) ∧
    μH[(n : ℝ) - 2] (varifoldSingularSet (n - 1) Ω V) = 0

/-- Codimension-one singular-set dimension bound in `ℝ^n` (`3 ≤ n ≤ 7`, `n = 8`, `n ≥ 9`). -/
def HasCodimOneSingularBound : Prop :=
  (3 ≤ n ∧ n ≤ 7 → varifoldSingularSet (n - 1) Ω V = ∅) ∧
    (n = 8 → DiscreteTopology (varifoldSingularSet (n - 1) Ω V) ∧
      ∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K → K ⊆ Ω →
        (varifoldSingularSet (n - 1) Ω V ∩ K).Finite) ∧
    (9 ≤ n → (∀ s : ℝ, (n : ℝ) - 8 < s → μH[s] (varifoldSingularSet (n - 1) Ω V) = 0) ∧
      dimH (varifoldSingularSet (n - 1) Ω V) ≤ ((n - 8 : ℕ) : ℝ≥0∞))
end ExplicitCodimOneDefs

variable {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
  {V : Measure (EuclideanSpace ℝ (Fin n) ×
    (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))}

@[grind =] theorem isLocallyAreaMinimizingVarifoldOn_iff :
    IsLocallyAreaMinimizingVarifoldOn n Ω V ↔
      IsIntegralVarifoldOn (n - 1) Ω V ∧ IsStationaryVarifoldOn (n - 1) Ω V ∧
        ∃ A : Set (EuclideanSpace ℝ (Fin n)), MeasurableSet A ∧
          varifoldWeight (n - 1) V =
            μHE[n - 1].restrict (TauCeti.essentialBoundary volume A ∩ Ω) ∧
          ∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K → K ⊆ Ω →
            ∀ B : Set (EuclideanSpace ℝ (Fin n)), MeasurableSet B → symmDiff B A ⊆ K →
              μHE[n - 1] (TauCeti.essentialBoundary volume A ∩ K) ≤
                μHE[n - 1] (TauCeti.essentialBoundary volume B ∩ K) := Iff.rfl

@[grind =] theorem isTwoSidedStableCodimOneVarifoldOn_iff :
    IsTwoSidedStableCodimOneVarifoldOn n Ω V ↔
      IsIntegralVarifoldOn (n - 1) Ω V ∧ IsStationaryVarifoldOn (n - 1) Ω V ∧
        (∃ ν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
          ContDiffOn ℝ ∞ ν (varifoldRegularSet (n - 1) Ω V) ∧
          (∀ x ∈ varifoldRegularSet (n - 1) Ω V, ‖ν x‖ = 1) ∧
          (∀ x ∈ varifoldRegularSet (n - 1) Ω V, ∀ γ : ℝ → EuclideanSpace ℝ (Fin n),
            ContDiff ℝ ∞ γ → γ 0 = x → range γ ⊆ varifoldRegularSet (n - 1) Ω V →
              ⟪ν x, deriv γ 0⟫_ℝ = 0) ∧
          ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
            tsupport φ ⊆ Ω \ varifoldSingularSet (n - 1) Ω V →
            let areaAt : ℝ → ℝ := fun s ↦ (μHE[n - 1] ((fun x ↦ x + s • (φ x • ν x)) ''
              ((varifoldWeight (n - 1) V).support ∩ tsupport φ))).toReal
            ∀ ε > (0 : ℝ), ∀ᶠ t in 𝓝[>] 0, -ε * t ^ 2 ≤ areaAt t + areaAt (-t) - 2 * areaAt 0) ∧
        μH[(n : ℝ) - 2] (varifoldSingularSet (n - 1) Ω V) = 0 := Iff.rfl

@[grind =] theorem hasCodimOneSingularBound_iff : HasCodimOneSingularBound n Ω V ↔
    (3 ≤ n ∧ n ≤ 7 → varifoldSingularSet (n - 1) Ω V = ∅) ∧
      (n = 8 → DiscreteTopology (varifoldSingularSet (n - 1) Ω V) ∧
        ∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K → K ⊆ Ω →
          (varifoldSingularSet (n - 1) Ω V ∩ K).Finite) ∧
      (9 ≤ n → (∀ s : ℝ, (n : ℝ) - 8 < s → μH[s] (varifoldSingularSet (n - 1) Ω V) = 0) ∧
        dimH (varifoldSingularSet (n - 1) Ω V) ≤ ((n - 8 : ℕ) : ℝ≥0∞)) := Iff.rfl

/-- An empty codimension-one singular set immediately satisfies `HasCodimOneSingularBound`. -/
theorem hasCodimOneSingularBound_of_varifoldSingularSet_eq_empty
    (hsing : varifoldSingularSet (n - 1) Ω V = ∅) : HasCodimOneSingularBound n Ω V :=
  ⟨fun _ ↦ hsing, fun _ ↦ ⟨by rw [hsing]; infer_instance, fun _ _ _ ↦ by simp [hsing]⟩,
    fun _ ↦ ⟨fun _ _ ↦ by simp [hsing], by simp [hsing]⟩⟩
end CodimOnePredicates

/-! ### 4. Base-Case (under standard Lean axioms) Witnesses and Hypothesis-Sharpness Counterexamples
-/

section WitnessesAndSharpness
section FlatPlaneWitnesses
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma varifoldVolumeRatio_flatPlaneVarifold_eq_one {k : ℕ} (W : Submodule ℝ E)
    (hW : Module.finrank ℝ W = k) {x : E} (hx : x ∈ W) {r : ℝ} (hr : 0 < r) :
    varifoldVolumeRatio k (flatPlaneVarifold k W) x r = 1 := by
  let eW : EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ] W :=
    ((stdOrthonormalBasis ℝ W).reindex (finCongr hW)).repr.symm
  let Φ : EuclideanSpace ℝ (Fin k) →ₗᵢ[ℝ] E := W.subtypeₗᵢ.comp eW.toLinearIsometry
  let φ : EuclideanSpace ℝ (Fin k) → E := fun u ↦ x + Φ u
  have hφ : Isometry φ := (isometry_add_left x).comp Φ.isometry
  have himg : φ '' ball (0 : EuclideanSpace ℝ (Fin k)) r = ball x r ∩ (W : Set E) := by
    ext z; refine ⟨fun ⟨u, hu, hzu⟩ ↦ hzu ▸ ⟨?_, W.add_mem hx (eW u).2⟩, fun ⟨hzB, hzW⟩ ↦
      ⟨eW.symm ⟨z - x, W.sub_mem hzW hx⟩, ?_, by simp [φ, Φ]⟩⟩
    · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, Φ.norm_map]; exact mem_ball_zero_iff.mp hu
    · rw [mem_ball_zero_iff, LinearIsometryEquiv.norm_map]; simpa [mem_ball, dist_eq_norm] using hzB
  have hwt : varifoldWeight k (flatPlaneVarifold k W) (ball x r) =
      volume (ball (0 : EuclideanSpace ℝ (Fin k)) 1) * ENNReal.ofReal (r ^ k) := by
    rw [varifoldWeight_flatPlaneVarifold W hW, Measure.restrict_apply isOpen_ball.measurableSet,
      ← himg, hφ.euclideanHausdorffMeasure_image,
      EuclideanSpace.euclideanHausdorffMeasure_eq_volume]
    cases k with
    | zero =>
      have hb (a : ℝ) (ha : 0 < a) : ball (0 : EuclideanSpace ℝ (Fin 0)) a = univ :=
        eq_univ_of_forall fun u ↦ by simp [Subsingleton.elim u 0, ha]
      simp [hb r hr, hb 1 one_pos]
    | succ m =>
      rw [Measure.addHaar_ball_of_pos volume (0 : EuclideanSpace ℝ (Fin (m + 1))) hr,
        finrank_euclideanSpace_fin, ENNReal.ofReal_pow hr.le, mul_comm]
  rw [varifoldVolumeRatio_def, hwt]
  exact ENNReal.div_self (mul_ne_zero (measure_ball_pos volume _ one_pos).ne'
    (ENNReal.ofReal_pos.mpr (pow_pos hr k)).ne')
    (ENNReal.mul_lt_top measure_ball_lt_top ENNReal.ofReal_lt_top).ne

/-- **Base-case witness 1a (under standard Lean axioms).** Every `k`-subspace `W ⊆ E` has exact
density `1`. -/
theorem hasExactVarifoldDensityAt_flatPlaneVarifold {k : ℕ} (W : Submodule ℝ E)
    (hW : Module.finrank ℝ W = k) {x : E} (hx : x ∈ W) :
    HasExactVarifoldDensityAt k (flatPlaneVarifold k W) x 1 := by
  refine ⟨zero_le_one, ?_⟩
  rw [ENNReal.ofReal_one]
  exact tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun _ hr ↦
    (varifoldVolumeRatio_flatPlaneVarifold_eq_one W hW hx hr).symm)

/-- Spatial support of `flatPlaneVarifold k W` equals `W`. -/
theorem support_varifoldWeight_flatPlaneVarifold {k : ℕ} (W : Submodule ℝ E)
    (hW : Module.finrank ℝ W = k) :
    (varifoldWeight k (flatPlaneVarifold k W)).support = (W : Set E) := by
  refine Subset.antisymm (Measure.support_subset_of_isClosed W.isClosed_of_finiteDimensional (by
      rw [mem_ae_iff, varifoldWeight_flatPlaneVarifold W hW,
        Measure.restrict_apply W.isClosed_of_finiteDimensional.isOpen_compl.measurableSet]; simp))
    fun x hx ↦ (Measure.mem_support_iff_forall x).mpr fun U hU ↦ ?_
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.mp hU; refine lt_of_lt_of_le ?_ (measure_mono hrU)
  have hvr := varifoldVolumeRatio_flatPlaneVarifold_eq_one W hW hx hr
  rw [varifoldVolumeRatio_def] at hvr; exact pos_iff_ne_zero.mpr fun h0 ↦ by simp [h0] at hvr

/-- **Sharpness counterexample 1a ((under standard Lean axioms) — Allard density excess).**
Multiplicity-`2` flat plane
`(2 : ℝ≥0) • flatPlaneVarifold` has exact density `2` everywhere on `W`. -/
theorem hasExactVarifoldDensityAt_two_smul_flatPlaneVarifold {k : ℕ} (W : Submodule ℝ E)
    (hW : Module.finrank ℝ W = k) {x : E} (hx : x ∈ W) :
    HasExactVarifoldDensityAt k ((2 : ℝ≥0) • flatPlaneVarifold k W) x 2 := by
  simpa using (hasExactVarifoldDensityAt_flatPlaneVarifold W hW hx).smul 2
end FlatPlaneWitnesses
/-- **Base-case witness 1b (under standard Lean axioms).** On `coordPlaneSubmodule n k ⊆ ℝ^n`,
`Reg_1(V) = W`. -/
theorem varifoldUnitDensityRegularSet_flatPlaneVarifold {n k : ℕ} (hkn : k ≤ n) :
    varifoldUnitDensityRegularSet k univ (flatPlaneVarifold k (coordPlaneSubmodule n k)) =
      (coordPlaneSubmodule n k : Set (EuclideanSpace ℝ (Fin n))) := by
  have hfin := finrank_coordPlaneSubmodule hkn
  have hsupp := support_varifoldWeight_flatPlaneVarifold (coordPlaneSubmodule n k) hfin
  ext x; refine ⟨fun hx ↦ hsupp ▸ hx.1, fun hx ↦
    ⟨hsupp ▸ hx, mem_univ x, univ, mem_univ x, Subset.rfl, ?_, fun y ⟨hy, _⟩ ↦
      hasExactVarifoldDensityAt_flatPlaneVarifold _ hfin (by rwa [hsupp] at hy)⟩⟩
  rw [hsupp]; exact ⟨hkn, isOpen_univ, fun _ _ ↦ ⟨univ, univ, id, id, isOpen_univ, isOpen_univ,
    mem_univ _, Subset.rfl, contDiffOn_id, contDiffOn_id, mapsTo_id _, mapsTo_id _,
    fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ Iff.rfl⟩⟩

/-- **Base-case witness 1c (under standard Lean axioms).** `flatPlaneVarifold` on
`coordPlaneSubmodule n k` has empty
singular set. -/
theorem varifoldSingularSet_flatPlaneVarifold_eq_empty {n k : ℕ} (hkn : k ≤ n) :
    varifoldSingularSet k univ (flatPlaneVarifold k (coordPlaneSubmodule n k)) = ∅ := by
  have hsupp := support_varifoldWeight_flatPlaneVarifold _ (finrank_coordPlaneSubmodule hkn)
  refine eq_empty_iff_forall_notMem.mpr fun x hx ↦ hx.2
    (varifoldUnitDensityRegularSet_subset_varifoldRegularSet _ _ _ ?_)
  rw [varifoldUnitDensityRegularSet_flatPlaneVarifold hkn]; exact hsupp ▸ hx.1.1

/-- **Base-case witness 2 (under standard Lean axioms).** Hyperplane `flatPlaneVarifold` satisfies
`HasCodimOneSingularBound n univ V`. -/
theorem hasCodimOneSingularBound_flatPlaneVarifold (n : ℕ) :
    HasCodimOneSingularBound n univ (flatPlaneVarifold (n - 1) (coordPlaneSubmodule n (n - 1))) :=
  hasCodimOneSingularBound_of_varifoldSingularSet_eq_empty
    (varifoldSingularSet_flatPlaneVarifold_eq_empty (Nat.sub_le n 1))

/-- **Sharpness counterexample 1b ((under standard Lean axioms) — Allard density excess).**
Multiplicity-`2` flat plane
`(2 : ℝ≥0) • flatPlaneVarifold` has `Reg_1(V) = ∅`. -/
theorem varifoldUnitDensityRegularSet_two_smul_flatPlaneVarifold_eq_empty {n k : ℕ} (hkn : k ≤ n) :
    varifoldUnitDensityRegularSet k univ
      ((2 : ℝ≥0) • flatPlaneVarifold k (coordPlaneSubmodule n k)) = ∅ := by
  have hfin := finrank_coordPlaneSubmodule hkn
  refine eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
  have hsupp : (varifoldWeight k ((2 : ℝ≥0) • flatPlaneVarifold k
      (coordPlaneSubmodule n k))).support ⊆ (coordPlaneSubmodule n k : Set _) :=
    Measure.support_subset_of_isClosed (coordPlaneSubmodule n k).isClosed_of_finiteDimensional (by
      rw [mem_ae_iff, varifoldWeight_smul, smul_apply, varifoldWeight_flatPlaneVarifold _ hfin,
        Measure.restrict_apply
          (coordPlaneSubmodule n k).isClosed_of_finiteDimensional.isOpen_compl.measurableSet]; simp)
  have heq : (1 : ℝ) = 2 := (hasExactVarifoldDensityAt_one_of_mem_varifoldUnitDensityRegularSet
    hx).unique (hasExactVarifoldDensityAt_two_smul_flatPlaneVarifold _ hfin (hsupp hx.1))
  norm_num at heq

/-- **Sharpness counterexample 2a ((under standard Lean axioms) — Simons's cone at `0`).** `0 ∈ ℝ⁸`
is not a smooth
embedded `7`-submanifold point of `TauCeti.simonsCone 4`. -/
theorem not_isSmoothEmbeddedSubmanifoldIn_simonsCone_zero
    {W : Set (EuclideanSpace ℝ (Fin 8))} (h0W : (0 : EuclideanSpace ℝ (Fin 8)) ∈ W) :
    ¬ IsSmoothEmbeddedSubmanifoldIn 7 W (TauCeti.simonsCone 4) := by
  intro hsm
  obtain ⟨O, O', ψ, ψ', hO, hO', h0O, _, hψ, hψ', hmψ, _, hlr, hrl, hslice⟩ :=
    hsm.2.2 0 ⟨TauCeti.zero_mem_simonsCone 4, h0W⟩
  let proj7 : EuclideanSpace ℝ (Fin 8) →L[ℝ] ℝ := EuclideanSpace.proj ⟨7, by omega⟩
  have hψ_diff := (hψ.differentiableOn (by simp) 0 h0O).differentiableAt (hO.mem_nhds h0O)
  have hψ'_diff :=
    (hψ'.differentiableOn (by simp) (ψ 0) (hmψ h0O)).differentiableAt (hO'.mem_nhds (hmψ h0O))
  have hcone_ker (w) (hw : w ∈ TauCeti.simonsCone 4) : proj7 (fderiv ℝ ψ 0 w) = 0 := by
    have hev : (fun t : ℝ ↦ proj7 (ψ (t • w))) =ᶠ[𝓝 0] fun _ ↦ 0 := by
      filter_upwards [(continuous_id.smul continuous_const).continuousAt.preimage_mem_nhds
        (hO.mem_nhds (by simpa using h0O))] with t ht
      exact ((hslice (t • w) ht).mp (TauCeti.smul_mem_simonsCone hw)) ⟨7, by omega⟩ le_rfl
    exact (proj7.hasFDerivAt.comp_hasDerivAt 0
      ((show HasFDerivAt ψ (fderiv ℝ ψ 0) ((0 : ℝ) • w) by simpa using hψ_diff.hasFDerivAt)
        |>.comp_hasDerivAt 0 (by simpa using (hasDerivAt_id (0 : ℝ)).smul_const w))).unique
      ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hev)
  have hmem_pair (a b : Fin 4) (s : ℝ) (hs : s ^ 2 = 1) :
      EuclideanSpace.single (⟨a.val, by omega⟩ : Fin 8) (1 : ℝ) +
        s • EuclideanSpace.single (⟨4 + b.val, by omega⟩ : Fin 8) (1 : ℝ) ∈
        TauCeti.simonsCone 4 := by
    rw [TauCeti.mem_simonsCone_iff,
      Finset.sum_eq_single a (fun i _ hi ↦ by simp [Fin.ext_iff,
        show i.val ≠ a.val from fun h ↦ hi (Fin.ext h), show i.val ≠ 4 + b.val by omega]) (by simp),
      Finset.sum_eq_single b (fun j _ hj ↦ by simp [Fin.ext_iff,
        show j.val ≠ b.val from fun h ↦ hj (Fin.ext h), show 4 + j.val ≠ a.val by omega]) (by simp)]
    simp [Fin.ext_iff, show a.val ≠ 4 + b.val by omega, show 4 + b.val ≠ a.val by omega, hs]
  have hbasis (i : Fin 8) : proj7 (fderiv ℝ ψ 0 (EuclideanSpace.single i 1)) = 0 := by
    by_cases hi : i.val < 4
    · have hp := hcone_ker _ (hmem_pair ⟨i.val, hi⟩ 0 1 (by norm_num))
      have hm := hcone_ker _ (hmem_pair ⟨i.val, hi⟩ 0 (-1) (by norm_num))
      simp only [map_add, map_smul, smul_eq_mul, one_mul, neg_mul] at hp hm; linarith
    · have hp := hcone_ker _ (hmem_pair 0 ⟨i.val - 4, by omega⟩ 1 (by norm_num))
      have hm := hcone_ker _ (hmem_pair 0 ⟨i.val - 4, by omega⟩ (-1) (by norm_num))
      rw [show (⟨4 + (i.val - 4), by omega⟩ : Fin 8) = i from Fin.ext (by dsimp; omega)] at hp hm
      simp only [map_add, map_smul, smul_eq_mul, one_mul, neg_mul] at hp hm; linarith
  have hall (v : EuclideanSpace ℝ (Fin 8)) : proj7 (fderiv ℝ ψ 0 v) = 0 := by
    conv_lhs => rw [show v = ∑ i : Fin 8, v i • EuclideanSpace.single i (1 : ℝ) by
      ext j; simp [PiLp.ofLp_single, Pi.single_apply]]
    simp [map_sum, map_smul, hbasis]
  have hcomp_id : (fderiv ℝ ψ 0).comp (fderiv ℝ ψ' (ψ 0)) = ContinuousLinearMap.id ℝ _ := by
    have h := (((hlr 0 h0O).symm ▸ hψ_diff.hasFDerivAt).comp (ψ 0) hψ'_diff.hasFDerivAt).unique
      ((hasFDerivAt_id (ψ 0)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hO'.mem_nhds (hmψ h0O)) hrl))
    rwa [hlr 0 h0O] at h
  let e7 : EuclideanSpace ℝ (Fin 8) := EuclideanSpace.single ⟨7, by omega⟩ 1
  have h1 : proj7 (fderiv ℝ ψ 0 (fderiv ℝ ψ' (ψ 0) e7)) = 1 := by
    simpa [proj7, e7] using congrArg
      (fun L : EuclideanSpace ℝ (Fin 8) →L[ℝ] EuclideanSpace ℝ (Fin 8) ↦ proj7 (L e7)) hcomp_id
  linarith [hall (fderiv ℝ ψ' (ψ 0) e7)]

/-- **Sharpness counterexample 2b ((under standard Lean axioms) — Simons's cone smooth away from
`0`).** Away from `0`,
`TauCeti.simonsCone 4` is a `C^∞` embedded `7`-submanifold of `ℝ⁸`. -/
theorem isSmoothEmbeddedSubmanifoldIn_simonsCone_compl_zero :
    IsSmoothEmbeddedSubmanifoldIn 7 ({(0 : EuclideanSpace ℝ (Fin 8))}ᶜ) (TauCeti.simonsCone 4) := by
  refine ⟨by omega, isOpen_compl_singleton, fun x ⟨hxC, hx0⟩ ↦ ?_⟩
  have ⟨j₀, hj₀_ne⟩ : ∃ j : Fin 4, x ⟨4 + j.val, by omega⟩ ≠ 0 := by
    by_contra h; push Not at h
    have h0L := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp
      ((TauCeti.mem_simonsCone_iff.mp hxC).trans (by simp [h]))
    apply hx0; ext i; by_cases hi : i.val < 4
    · exact sq_eq_zero_iff.mp (h0L ⟨i.val, hi⟩ (Finset.mem_univ _))
    · simpa [show (⟨4 + (i.val - 4), by omega⟩ : Fin 8) = i from Fin.ext (by dsimp; omega)] using
        h ⟨i.val - 4, by omega⟩
  let a : Fin 8 := ⟨4 + j₀.val, by omega⟩; let b7 : Fin 8 := ⟨7, by omega⟩
  let σ : Equiv.Perm (Fin 8) := Equiv.swap a b7
  let p (i : Fin 8) : EuclideanSpace ℝ (Fin 8) →L[ℝ] ℝ := EuclideanSpace.proj i
  let Lσ : EuclideanSpace ℝ (Fin 8) →L[ℝ] EuclideanSpace ℝ (Fin 8) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun w ↦ WithLp.toLp 2 fun i ↦ w (σ i)
        map_add' := fun _ _ ↦ by ext i; simp
        map_smul' := fun _ _ ↦ by ext i; simp }
  have hLσ_inv (w) : Lσ (Lσ w) = w := by ext i; simp [Lσ, σ]
  have hLσ_cone (w) : Lσ w ∈ TauCeti.simonsCone 4 ↔ w ∈ TauCeti.simonsCone 4 := by
    rw [TauCeti.mem_simonsCone_iff, TauCeti.mem_simonsCone_iff]
    let τ : Equiv.Perm (Fin 4) := Equiv.swap j₀ ⟨3, by omega⟩
    have hτ (j : Fin 4) : σ ⟨4 + j.val, by omega⟩ = ⟨4 + (τ j).val, by omega⟩ := by
      by_cases hj1 : j = j₀; · subst hj1; simp [σ, τ, a, b7]
      · by_cases hj2 : j = ⟨3, by omega⟩; · subst hj2; simp [σ, τ, a, b7]
        · rw [Equiv.swap_apply_of_ne_of_ne (fun h ↦ hj1 (Fin.ext (by
              have := congrArg Fin.val h; dsimp [a] at this; omega))) (fun h ↦ hj2 (Fin.ext (by
              have := congrArg Fin.val h; dsimp [b7] at this; change j.val = 3; omega)))]
          exact Fin.ext (by dsimp only; rw [Equiv.swap_apply_of_ne_of_ne hj1 hj2])
    have hL : (∑ i : Fin 4, (Lσ w) ⟨i.val, by omega⟩ ^ 2) = ∑ i : Fin 4, w ⟨i.val, by omega⟩ ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by
        simp [Lσ, σ, Equiv.swap_apply_of_ne_of_ne
          (show (⟨i.val, by omega⟩ : Fin 8) ≠ a by simp [a, Fin.ext_iff]; omega)
          (show (⟨i.val, by omega⟩ : Fin 8) ≠ b7 by simp [b7, Fin.ext_iff]; omega)]
    have hR : (∑ j : Fin 4, (Lσ w) ⟨4 + j.val, by omega⟩ ^ 2) =
        ∑ j : Fin 4, w ⟨4 + j.val, by omega⟩ ^ 2 :=
      (Finset.sum_congr rfl fun j _ ↦ by simp [Lσ, hτ j]).trans
        (Equiv.sum_comp τ fun j : Fin 4 ↦ w ⟨4 + j.val, by omega⟩ ^ 2)
    rw [hL, hR]
  let s : ℝ := if 0 < x a then 1 else -1
  have hs_sq : s ^ 2 = 1 := by dsimp only [s]; split_ifs <;> norm_num
  have hs_pos : 0 < s * (Lσ x) b7 := by
    rw [show (Lσ x) b7 = x a by simp [Lσ, σ]]; dsimp only [s]
    split_ifs with h <;> [linarith; linarith [lt_of_le_of_ne (not_lt.mp h) hj₀_ne]]
  let quad7 (w : EuclideanSpace ℝ (Fin 8)) : ℝ :=
    (∑ i : Fin 4, w ⟨i.val, by omega⟩ ^ 2) - ∑ j : Fin 3, w ⟨4 + j.val, by omega⟩ ^ 2
  have hquad7_sm : ContDiff ℝ ∞ quad7 :=
    (ContDiff.sum fun i _ ↦ (p ⟨i.val, by omega⟩).contDiff.pow 2).sub
      (ContDiff.sum fun j _ ↦ (p ⟨4 + j.val, by omega⟩).contDiff.pow 2)
  have hquad7_cone (w) : w ∈ TauCeti.simonsCone 4 ↔ quad7 w - w b7 ^ 2 = 0 := by
    rw [TauCeti.mem_simonsCone_iff, show (∑ j : Fin 4, w ⟨4 + j.val, by omega⟩ ^ 2) =
      (∑ j : Fin 3, w ⟨4 + j.val, by omega⟩ ^ 2) + w b7 ^ 2 from Fin.sum_univ_castSucc _]
    dsimp only [quad7]; constructor <;> intro h <;> linarith
  let ψ₀ (w : EuclideanSpace ℝ (Fin 8)) : EuclideanSpace ℝ (Fin 8) :=
    WithLp.toLp 2 fun i : Fin 8 ↦ if i = b7 then quad7 w - w b7 ^ 2 else w i
  let ψ'₀ (z : EuclideanSpace ℝ (Fin 8)) : EuclideanSpace ℝ (Fin 8) :=
    WithLp.toLp 2 fun i : Fin 8 ↦ if i = b7 then s * √(quad7 z - z b7) else z i
  let O : Set (EuclideanSpace ℝ (Fin 8)) := {w | 0 < s * (Lσ w) b7}
  let O' : Set (EuclideanSpace ℝ (Fin 8)) := {z | 0 < quad7 z - z b7}
  have hquad7_eq (w) (c : ℝ) :
      quad7 (WithLp.toLp 2 fun i : Fin 8 ↦ if i = b7 then c else w i) = quad7 w := by
    dsimp only [quad7]; congr 1
  have hψ₀_sm : ContDiff ℝ ∞ ψ₀ := contDiff_euclidean.mpr fun i ↦ by
    by_cases hi : i = b7; · subst hi; simpa [ψ₀, p] using hquad7_sm.sub ((p b7).contDiff.pow 2)
    · simpa [ψ₀, p, hi] using (p i).contDiff
  refine ⟨O, O', fun w ↦ ψ₀ (Lσ w), fun z ↦ Lσ (ψ'₀ z),
    isOpen_lt continuous_const (continuous_const.mul ((p b7).continuous.comp Lσ.continuous)),
    isOpen_lt continuous_const (hquad7_sm.continuous.sub (p b7).continuous), hs_pos,
    fun w hw h0 ↦ by rw [mem_singleton_iff.mp h0] at hw; simp [O] at hw,
    hψ₀_sm.contDiffOn.comp Lσ.contDiff.contDiffOn (mapsTo_univ _ _),
    Lσ.contDiff.contDiffOn.comp (fun z hz ↦ contDiffWithinAt_euclidean.mpr fun i ↦ by
      by_cases hi : i = b7
      · subst hi; simpa [ψ'₀, p] using (contDiffAt_const.mul ((hquad7_sm.contDiffAt.sub
          (p b7).contDiff.contDiffAt).sqrt (ne_of_gt hz))).contDiffWithinAt
      · simpa [ψ'₀, p, hi] using (p i).contDiff.contDiffWithinAt) (mapsTo_univ _ _),
    fun w hw ↦ by
      change 0 < quad7 (ψ₀ (Lσ w)) - (ψ₀ (Lσ w)) b7; dsimp only [ψ₀]; rw [hquad7_eq]
      simp only [↓reduceIte, sub_sub_cancel]
      exact sq_pos_of_ne_zero fun h0 ↦ by simp [O, h0] at hw,
    fun z hz ↦ by
      change 0 < s * (Lσ (Lσ (ψ'₀ z))) b7; rw [hLσ_inv]
      simp only [ψ'₀, ↓reduceIte, ← mul_assoc, ← sq, hs_sq, one_mul]; exact Real.sqrt_pos.mpr hz,
    fun w hw ↦ by
      have hLw : ψ'₀ (ψ₀ (Lσ w)) = Lσ w := by
        ext i; by_cases hi : i = b7
        · subst hi; dsimp only [ψ'₀, ψ₀]; simp only [↓reduceIte, hquad7_eq, sub_sub_cancel]
          rw [Real.sqrt_sq_eq_abs]; change 0 < s * (Lσ w) b7 at hw; dsimp only [s] at hw ⊢
          split_ifs at hw ⊢ with h
          · rw [one_mul] at hw ⊢; exact abs_of_pos hw
          · rw [abs_of_neg (by linarith)]; ring
        · simp [ψ'₀, ψ₀, hi]
      dsimp only; rw [hLw, hLσ_inv],
    fun z hz ↦ by
      dsimp only; rw [hLσ_inv]; ext i; by_cases hi : i = b7
      · subst hi; dsimp only [ψ₀, ψ'₀]
        simp only [↓reduceIte, hquad7_eq, mul_pow, hs_sq, one_mul, Real.sq_sqrt (le_of_lt hz)]; ring
      · simp [ψ₀, ψ'₀, hi],
    fun w _ ↦ by
      rw [← hLσ_cone w, hquad7_cone (Lσ w)]
      exact ⟨fun h0 i hi ↦ by obtain rfl : i = b7 := Fin.ext (by dsimp [b7]; omega)
                              simpa [ψ₀] using h0, fun h0 ↦ by simpa [ψ₀] using h0 b7 le_rfl⟩⟩

/-- **Sharpness counterexample 2c ((under standard Lean axioms) — isolated origin singularity of
Simons's cone).**
The smooth `7`-submanifold singular locus of `TauCeti.simonsCone 4 ⊆ ℝ⁸` equals `{0}`. -/
theorem simonsCone_smoothSingularSet_eq_singleton_zero :
    {x ∈ TauCeti.simonsCone 4 | ¬ ∃ W : Set (EuclideanSpace ℝ (Fin 8)),
      x ∈ W ∧ IsSmoothEmbeddedSubmanifoldIn 7 W (TauCeti.simonsCone 4)} = {0} := by
  ext x; simp only [mem_ofPred_eq, mem_singleton_iff]
  exact ⟨fun ⟨_, hnot⟩ ↦ by_contra fun hx0 ↦ hnot ⟨{0}ᶜ, hx0,
      isSmoothEmbeddedSubmanifoldIn_simonsCone_compl_zero⟩,
    fun h ↦ h ▸ ⟨TauCeti.zero_mem_simonsCone 4, fun ⟨_, h0W, hsm⟩ ↦
      not_isSmoothEmbeddedSubmanifoldIn_simonsCone_zero h0W hsm⟩⟩
end WitnessesAndSharpness

/-! ### 5. Canonical Megatheorems and Tagged Corollaries -/

section MegatheoremsAndCorollaries
/-- **Allard's `ε`-Regularity Theorem for Rectifiable `k`-Varifolds (Allard 1972, Ann. of Math.
95, §8.1; Simon 1983, Theorem 23.1).** For `1 ≤ k < n`, `p > k`, and `γ ∈ (0, 1)`, there exist
`ε₀, C₀ > 0` such that any rectifiable `k`-varifold `V` on open `Ω ⊆ ℝ^n` with `x₀ ∈ spt‖V‖`,
lower density `≥ 1` a.e. on `ball x₀ R`, volume ratio `≤ 1 + ε₀`, and `L^p` generalized mean
curvature `H` with scale-invariant norm `≤ ε₀` admits a `C^{1, 1 - k/p}` Allard graph on
`ball x₀ (γ * R)` (with `C^∞` upgrade when `H = 0`). Uniform unit density `1` on
`spt‖V‖ ∩ ball x₀ (γ * R)` holds whenever `V` is integral on `Ω` or stationary on `Ω` with
`Θ^k(‖V‖, x₀) = 1` (by the constancy theorem on the connected graph). -/
megatheorem allard_epsilon_regularity
    {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) {p γ : ℝ} (hkp : (k : ℝ) < p)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    ∃ ε₀ C₀ : ℝ, 0 < ε₀ ∧ 0 < C₀ ∧
      ∀ (Ω : Set (EuclideanSpace ℝ (Fin n)))
        (V : Measure (EuclideanSpace ℝ (Fin n) ×
          (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))))
        (x₀ : EuclideanSpace ℝ (Fin n)) (R : ℝ)
        (H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
        0 < R → IsRectifiableVarifoldOn k Ω V → x₀ ∈ (varifoldWeight k V).support →
        (∀ᵐ x ∂((varifoldWeight k V).restrict (ball x₀ R)), 1 ≤ varifoldLowerDensity k V x) →
        varifoldVolumeRatio k V x₀ R ≤ ENNReal.ofReal (1 + ε₀) →
        HasLpMeanCurvatureOnBall k Ω V p x₀ R H →
        allardMeanCurvatureScale k V p x₀ R H ≤ ε₀ →
        IsAllardGraphOn k V p x₀ R γ C₀ H ∧
          (IsIntegralVarifoldOn k Ω V →
            ∀ x ∈ (varifoldWeight k V).support ∩ ball x₀ (γ * R),
              HasExactVarifoldDensityAt k V x 1) ∧
          (IsStationaryVarifoldOn k Ω V → HasExactVarifoldDensityAt k V x₀ 1 →
            ∀ x ∈ (varifoldWeight k V).support ∩ ball x₀ (γ * R),
              HasExactVarifoldDensityAt k V x 1)

/-- **De Giorgi–Simons–Federer–Schoen–Simon–Wickramasekara Codimension-One Regularity Theorem.**
For `n ≥ 3`, open `Ω ⊆ ℝ^n`, and a locally area-minimizing or two-sided stable codimension-one
integral varifold `V` on `Ω`, `varifoldSingularSet (n - 1) Ω V` satisfies
`HasCodimOneSingularBound n Ω V`. -/
megatheorem deGiorgi_simons_federer_codimOne_regularity
    {n : ℕ} (hn : 3 ≤ n) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {V : Measure (EuclideanSpace ℝ (Fin n) ×
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))}
    (hV : IsLocallyAreaMinimizingVarifoldOn n Ω V ∨ IsTwoSidedStableCodimOneVarifoldOn n Ω V) :
    HasCodimOneSingularBound n Ω V

section AllardCorollaries
variable {n k : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
  {V : Measure (EuclideanSpace ℝ (Fin n) ×
    (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))}

/-- **Small-scale Allard graph at any exact unit-density point.** -/
@[megatheorem_corollary] theorem exists_isAllardGraphOn_of_hasExactVarifoldDensityAt_one
    (hk : 1 ≤ k) (hkn : k < n) {p γ : ℝ} (hkp : (k : ℝ) < p) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hrect : IsRectifiableVarifoldOn k Ω V) {x₀ : EuclideanSpace ℝ (Fin n)} {R₀ : ℝ}
    (hR₀ : 0 < R₀) {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hx₀S : x₀ ∈ (varifoldWeight k V).support)
    (hae : ∀ᵐ x ∂((varifoldWeight k V).restrict (ball x₀ R₀)), 1 ≤ varifoldLowerDensity k V x)
    (hH : HasLpMeanCurvatureOnBall k Ω V p x₀ R₀ H) (hdens : HasExactVarifoldDensityAt k V x₀ 1) :
    ∃ R C₀ : ℝ, 0 < R ∧ R ≤ R₀ ∧ 0 < C₀ ∧ IsAllardGraphOn k V p x₀ R γ C₀ H := by
  obtain ⟨ε₀, C₀, hε₀, hC₀, hreg⟩ := allard_epsilon_regularity hk hkn hkp hγ0 hγ1
  have hexp : 0 < 1 - (k : ℝ) / p :=
    sub_pos.mpr ((div_lt_one (lt_of_le_of_lt (Nat.cast_nonneg k) hkp)).mpr hkp)
  let M₀ := (eLpNorm H (ENNReal.ofReal p) ((varifoldWeight k V).restrict (ball x₀ R₀))).toReal
  have hmc_tend : Tendsto (fun r ↦ allardMeanCurvatureScale k V p x₀ r H) (𝓝[>] 0) (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa [Real.zero_rpow hexp.ne'] using ((Real.continuousAt_rpow_const 0
            (1 - (k : ℝ) / p) (Or.inr hexp.le)).tendsto.mono_left nhdsWithin_le_nhds).mul_const M₀)
      (eventually_nhdsWithin_of_forall fun _ hr ↦ allardMeanCurvatureScale_nonneg k V p x₀ H hr.le)
      (by filter_upwards [Ioo_mem_nhdsGT hR₀] with r hr
          exact mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hH.2.2.eLpNorm_lt_top.ne
            (eLpNorm_mono_measure H (Measure.restrict_mono (ball_subset_ball hr.2.le) le_rfl)))
            (Real.rpow_nonneg hr.1.le _))
  rcases (Filter.Eventually.and (Ioo_mem_nhdsGT hR₀)
    (Filter.Eventually.and (hdens.2.eventually (gt_mem_nhds
      ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith : (1 : ℝ) < 1 + ε₀))))
      (hmc_tend.eventually (gt_mem_nhds hε₀)))).exists with ⟨R, ⟨hR_pos, hR_lt⟩, hvrR, hmcR⟩
  exact ⟨R, C₀, hR_pos, hR_lt.le, hC₀, (hreg Ω V x₀ R H hR_pos hrect hx₀S
    (ae_restrict_of_ae_restrict_of_subset (ball_subset_ball hR_lt.le) hae)
    hvrR.le (hH.mono_radius hR_lt.le) hmcR.le).1⟩

/-- **Exact characterization of `Reg_1(V)`** for stationary rectifiable `k`-varifolds with lower
density `≥ 1` a.e. (`1 ≤ k < n`). -/
@[megatheorem_corollary] theorem mem_varifoldUnitDensityRegularSet_iff_hasExactVarifoldDensityAt_one
    (hk : 1 ≤ k) (hkn : k < n) (hrect : IsRectifiableVarifoldOn k Ω V)
    (hae : ∀ᵐ x ∂varifoldWeight k V, 1 ≤ varifoldLowerDensity k V x)
    (hstat : IsStationaryVarifoldOn k Ω V) {x₀ : EuclideanSpace ℝ (Fin n)}
    (hx₀S : x₀ ∈ (varifoldWeight k V).support) (hx₀Ω : x₀ ∈ Ω) :
    x₀ ∈ varifoldUnitDensityRegularSet k Ω V ↔ HasExactVarifoldDensityAt k V x₀ 1 := by
  refine ⟨hasExactVarifoldDensityAt_one_of_mem_varifoldUnitDensityRegularSet, fun hdens ↦ ?_⟩
  obtain ⟨R₀, hR₀, hballΩ⟩ := Metric.isOpen_iff.mp
    (isVarifoldOn_iff.mp hrect.isVarifoldOn).1 x₀ hx₀Ω
  obtain ⟨ε₀, C₀, hε₀, _, hreg⟩ := allard_epsilon_regularity hk hkn
    (by linarith : (k : ℝ) < (k : ℝ) + 1)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  rcases (Filter.Eventually.and (Ioo_mem_nhdsGT hR₀) (hdens.2.eventually (gt_mem_nhds
    ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith : (1 : ℝ) < 1 + ε₀))))).exists
    with ⟨R, ⟨hR_pos, hR_lt⟩, hvrR⟩
  obtain ⟨hG, _, hdens_stat⟩ := hreg Ω V x₀ R 0 hR_pos hrect hx₀S (ae_restrict_of_ae hae) hvrR.le
    (hasLpMeanCurvatureOnBall_zero_of_isStationaryVarifoldOn hstat ((k : ℝ) + 1)
      ((ball_subset_ball hR_lt.le).trans hballΩ))
    (by simpa [allardMeanCurvatureScale_zero] using hε₀.le)
  exact hG.mem_varifoldUnitDensityRegularSet_of_zero hkn.le (by linarith) hx₀S
    ((ball_subset_ball (by linarith)).trans hballΩ) (hdens_stat hstat hdens)

/-- **Regularity of stationary unit-multiplicity `k`-varifolds (`1 ≤ k < n`).** The complement of
`Reg_1(V)` and the singular set `Sing(V)` have zero `‖V‖`-measure, and `Reg_1(V)` is dense in
`spt‖V‖ ∩ Ω`. -/
@[megatheorem_corollary] theorem unitMultiplicity_stationary_regularity_properties (hk : 1 ≤ k)
    (hkn : k < n) (hunit : IsUnitMultiplicityVarifoldOn k Ω V)
    (hstat : IsStationaryVarifoldOn k Ω V) :
    varifoldWeight k V (Ω \ varifoldUnitDensityRegularSet k Ω V) = 0 ∧
      varifoldWeight k V (varifoldSingularSet k Ω V) = 0 ∧
      (varifoldWeight k V).support ∩ Ω ⊆ closure (varifoldUnitDensityRegularSet k Ω V) := by
  have hdiff : varifoldWeight k V (Ω \ varifoldUnitDensityRegularSet k Ω V) = 0 := by
    refine measure_mono_null (fun x hx ↦ ?_) (measure_union_null
      (Measure.measure_compl_support (μ := varifoldWeight k V)) (ae_iff.mp hunit.2))
    by_cases hxS : x ∈ (varifoldWeight k V).support
    · exact Or.inr fun h1 ↦ hx.2
        ((mem_varifoldUnitDensityRegularSet_iff_hasExactVarifoldDensityAt_one hk hkn
          hunit.isIntegralVarifoldOn.isRectifiableVarifoldOn
          (IsIntegralVarifoldOn.ae_one_le_varifoldLowerDensity hunit.isIntegralVarifoldOn)
          hstat hxS hx.1).mpr h1)
    · exact Or.inl hxS
  have hsing : varifoldWeight k V (varifoldSingularSet k Ω V) = 0 :=
    measure_mono_null (fun x hx ↦ show x ∈ Ω \ varifoldUnitDensityRegularSet k Ω V from ⟨hx.1.2,
        fun hx1 ↦ hx.2 (varifoldUnitDensityRegularSet_subset_varifoldRegularSet _ _ _ hx1)⟩) hdiff
  have hdense :
      (varifoldWeight k V).support ∩ Ω ⊆ closure (varifoldUnitDensityRegularSet k Ω V) := by
    have hΩ :=
      (isVarifoldOn_iff.mp hunit.isIntegralVarifoldOn.isRectifiableVarifoldOn.isVarifoldOn).1
    rintro z ⟨hzS, hzΩ⟩; rw [_root_.mem_closure_iff]; intro G hG hzG
    by_contra hdisj; rw [not_nonempty_iff_eq_empty] at hdisj
    have hsub : G ∩ Ω ⊆ Ω \ varifoldUnitDensityRegularSet k Ω V := fun x hx ↦
      ⟨hx.2, fun hxR ↦ eq_empty_iff_forall_notMem.mp hdisj x ⟨hx.1, hxR⟩⟩
    exact (lt_of_lt_of_le ((Measure.mem_support_iff_forall z).mp hzS (G ∩ Ω)
      ((hG.inter hΩ).mem_nhds ⟨hzG, hzΩ⟩)) (measure_mono hsub)).ne' hdiff
  exact ⟨hdiff, hsing, hdense⟩
end AllardCorollaries

section CodimOneCorollaries
variable {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
  {V : Measure (EuclideanSpace ℝ (Fin n) ×
    (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))}

/-- Projection of `HasCodimOneSingularBound`: empty codimension-one singular set in ambient
dimensions `3 ≤ n ≤ 7`. -/
theorem HasCodimOneSingularBound.singularSet_eq_empty_of_le_seven
    (hB : HasCodimOneSingularBound n Ω V) (hn3 : 3 ≤ n) (hn7 : n ≤ 7) :
    varifoldSingularSet (n - 1) Ω V = ∅ :=
  hB.1 ⟨hn3, hn7⟩

/-- Projection of `HasCodimOneSingularBound`: discrete and compactly finite codimension-one
singular set in ambient dimension `n = 8`. -/
theorem HasCodimOneSingularBound.singularSet_discrete_and_compact_finite_of_eq_eight
    (hB : HasCodimOneSingularBound n Ω V) (hn : n = 8) :
    DiscreteTopology (varifoldSingularSet (n - 1) Ω V) ∧
      ∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K → K ⊆ Ω →
        (varifoldSingularSet (n - 1) Ω V ∩ K).Finite :=
  hB.2.1 hn

/-- Projection of `HasCodimOneSingularBound`: vanishing `s`-dimensional Hausdorff measure of
`sing(V)` for `s > n - 8` in ambient dimensions `n ≥ 9`. -/
theorem HasCodimOneSingularBound.singularSet_hausdorffMeasure_zero_of_ge_nine
    (hB : HasCodimOneSingularBound n Ω V) (hn : 9 ≤ n) {s : ℝ} (hs : (n : ℝ) - 8 < s) :
    μH[s] (varifoldSingularSet (n - 1) Ω V) = 0 :=
  (hB.2.2 hn).1 s hs

/-- Projection of `HasCodimOneSingularBound`: Hausdorff dimension bound `dimH (sing(V)) ≤ n - 8`
in ambient dimensions `n ≥ 9`. -/
theorem HasCodimOneSingularBound.singularSet_dimH_le_of_ge_nine
    (hB : HasCodimOneSingularBound n Ω V) (hn : 9 ≤ n) :
    dimH (varifoldSingularSet (n - 1) Ω V) ≤ ((n - 8 : ℕ) : ℝ≥0∞) :=
  (hB.2.2 hn).2

/-- **Global smooth embedded hypersurface regularity in dimensions `3 ≤ n ≤ 7`.** -/
@[megatheorem_corollary] theorem codimOne_support_isSmoothEmbeddedSubmanifoldIn_of_le_seven
    (hn3 : 3 ≤ n) (hn7 : n ≤ 7)
    (hV : IsLocallyAreaMinimizingVarifoldOn n Ω V ∨ IsTwoSidedStableCodimOneVarifoldOn n Ω V) :
    IsSmoothEmbeddedSubmanifoldIn (n - 1) Ω (varifoldWeight (n - 1) V).support :=
  isSmoothEmbeddedSubmanifoldIn_of_varifoldSingularSet_eq_empty
    (hV.elim (fun h ↦ (isVarifoldOn_iff.mp h.1.isRectifiableVarifoldOn.isVarifoldOn).1)
      fun h ↦ (isVarifoldOn_iff.mp h.1.isRectifiableVarifoldOn.isVarifoldOn).1)
    (Nat.sub_le n 1)
    ((deGiorgi_simons_federer_codimOne_regularity hn3 hV).singularSet_eq_empty_of_le_seven hn3 hn7)
end CodimOneCorollaries
end MegatheoremsAndCorollaries

end PaperLib.MeasureTheory

end
