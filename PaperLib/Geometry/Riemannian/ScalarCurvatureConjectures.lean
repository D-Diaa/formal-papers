/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.BandoMabuchi.BishopGromov
public import PaperLib.Geometry.Metric.UrysohnWidth
public import PaperLib.Geometry.Riemannian.BonnetMyers
public import PaperLib.Geometry.Riemannian.KthCurvature

import TauCeti.Geometry.Manifold.Riemannian.Isometry.Euclidean
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Radius
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Isometry
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Positivity
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Polarization
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace

/-!
# Open Integral Scalar Curvature and Gromov Volume–Urysohn Width Conjectures

Canonical (under standard Lean axioms) `Prop` formulations (`PaperLib/CONJECTURES.md`) of four
cross-paper open
conjectures relating lower Ricci curvature, scalar curvature, ball volume growth, and Urysohn
width, together with their unconditional equivalences, `n = 2` Bonnet–Myers base cases, and
Euclidean/spherical `[Nontrivial]` witnesses.

## Main declarations

* `TauCeti.Manifold.HasUnitBallVolumeGE`, `TauCeti.Manifold.HasUnitBallScalarIntegralLE`,
  `TauCeti.Manifold.HasUnitBallAbsScalarIntegralLE`,
  `TauCeti.Manifold.setAverage_scalarCurvature_le_of_hasUnitBallScalarIntegralLE`
* `TauCeti.Manifold.SatisfiesGromovVolumeGrowth`,
  `TauCeti.Manifold.satisfiesGromovVolumeGrowth_iff_exists_eventually_le`
* `TauCeti.Manifold.YauIntegralScalarConjecture`,
  `TauCeti.Manifold.NoncollapsedSignedYauConjecture`,
  `TauCeti.Manifold.NaberNoncollapsedYauConjecture`,
  `TauCeti.Manifold.naberNoncollapsedYauConjecture_iff_noncollapsedSignedYauConjecture`,
  `TauCeti.Manifold.naberNoncollapsedYauConjecture_of_yauIntegralScalarConjecture`
* `TauCeti.Manifold.GromovVolumeGrowthConjectureAt`,
  `TauCeti.Manifold.GromovVolumeGrowthConjecture`,
  `TauCeti.Manifold.GromovUrysohnWidthConjectureAt`,
  `TauCeti.Manifold.GromovUrysohnWidthConjecture`,
  `TauCeti.Manifold.gromovVolumeGrowthConjectureAt_two`,
  `TauCeti.Manifold.gromovUrysohnWidthConjectureAt_two`
* Positive and negative `[Nontrivial]` witnesses on `EuclideanSpace ℝ (Fin 2)`.
-/

public noncomputable section

open Bundle CovariantDerivative Filter Function Manifold MeasureTheory Metric Module Set
open scoped ContDiff ENNReal InnerProductSpace Manifold RealInnerProductSpace Topology

namespace TauCeti.Manifold

universe u

local notation "Euc" n:max => EuclideanSpace ℝ (Fin n)
local notation "TFib" n:max M:max => (fun x : M ↦ TangentSpace (𝓡 n) x)
local notation "rVol" => TauCeti.riemannianVolume
local notation "lc" => leviCivitaConnection
local notation "ContRB" I:max E:max M:max =>
  IsContinuousRiemannianBundle E (fun y : M ↦ TangentSpace I y)
local notation "toContRB" I:max =>
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)

section ManifoldConjecturePredicates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [LindelofSpace M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Pointed unit-ball volume non-collapsing guard `v ≤ Vol(B_1(x))`. -/
@[expose] def HasUnitBallVolumeGE (v : ℝ) (x : M) : Prop :=
  let _ : ContRB I E M := toContRB I
  v ≤ (rVol I M).real (Metric.ball x 1)

/-- Definitional unfolding of `TauCeti.Manifold.HasUnitBallVolumeGE`. -/
theorem hasUnitBallVolumeGE_def (v : ℝ) (x : M) : HasUnitBallVolumeGE I v x =
    (let _ : ContRB I E M := toContRB I; v ≤ (rVol I M).real (Metric.ball x 1)) := by
  rw [HasUnitBallVolumeGE]

/-- Characterization of `TauCeti.Manifold.HasUnitBallVolumeGE`. -/
@[simp, grind =]
theorem hasUnitBallVolumeGE_iff (v : ℝ) (x : M) : HasUnitBallVolumeGE I v x ↔
    let _ : ContRB I E M := toContRB I
    v ≤ (rVol I M).real (Metric.ball x 1) := by
  rw [hasUnitBallVolumeGE_def]

/-- Pointed unit-ball signed scalar curvature integral bound `∫_{B_1(x)} R dVol ≤ C`. -/
@[expose] def HasUnitBallScalarIntegralLE (C : ℝ) (x : M) : Prop :=
  let _ : ContRB I E M := toContRB I
  IntegrableOn (lc I M).scalarCurvature (Metric.ball x 1) (rVol I M) ∧
    ∫ y in Metric.ball x 1, (lc I M).scalarCurvature y ∂(rVol I M) ≤ C

/-- Definitional unfolding of `TauCeti.Manifold.HasUnitBallScalarIntegralLE`. -/
theorem hasUnitBallScalarIntegralLE_def (C : ℝ) (x : M) : HasUnitBallScalarIntegralLE I C x =
    (let _ : ContRB I E M := toContRB I
    IntegrableOn (lc I M).scalarCurvature (Metric.ball x 1) (rVol I M) ∧
      ∫ y in Metric.ball x 1, (lc I M).scalarCurvature y ∂(rVol I M) ≤ C) := by
  rw [HasUnitBallScalarIntegralLE]

/-- Characterization of `TauCeti.Manifold.HasUnitBallScalarIntegralLE`. -/
@[simp, grind =]
theorem hasUnitBallScalarIntegralLE_iff (C : ℝ) (x : M) : HasUnitBallScalarIntegralLE I C x ↔
    let _ : ContRB I E M := toContRB I
    IntegrableOn (lc I M).scalarCurvature (Metric.ball x 1) (rVol I M) ∧
      ∫ y in Metric.ball x 1, (lc I M).scalarCurvature y ∂(rVol I M) ≤ C := by
  rw [hasUnitBallScalarIntegralLE_def]

/-- Pointed unit-ball `L¹` scalar curvature integral bound `∫_{B_1(x)} |R| dVol ≤ C`. -/
@[expose] def HasUnitBallAbsScalarIntegralLE (C : ℝ) (x : M) : Prop :=
  let _ : ContRB I E M := toContRB I
  IntegrableOn (fun y ↦ |(lc I M).scalarCurvature y|) (Metric.ball x 1) (rVol I M) ∧
    ∫ y in Metric.ball x 1, |(lc I M).scalarCurvature y| ∂(rVol I M) ≤ C

/-- Definitional unfolding of `TauCeti.Manifold.HasUnitBallAbsScalarIntegralLE`. -/
theorem hasUnitBallAbsScalarIntegralLE_def (C : ℝ) (x : M) : HasUnitBallAbsScalarIntegralLE I C x =
    (let _ : ContRB I E M := toContRB I
    IntegrableOn (fun y ↦ |(lc I M).scalarCurvature y|) (Metric.ball x 1) (rVol I M) ∧
      ∫ y in Metric.ball x 1, |(lc I M).scalarCurvature y| ∂(rVol I M) ≤ C) := by
  rw [HasUnitBallAbsScalarIntegralLE]

/-- Characterization of `TauCeti.Manifold.HasUnitBallAbsScalarIntegralLE`. -/
@[simp, grind =]
theorem hasUnitBallAbsScalarIntegralLE_iff (C : ℝ) (x : M) :
    HasUnitBallAbsScalarIntegralLE I C x ↔
      let _ : ContRB I E M := toContRB I
      IntegrableOn (fun y ↦ |(lc I M).scalarCurvature y|) (Metric.ball x 1) (rVol I M) ∧
        ∫ y in Metric.ball x 1, |(lc I M).scalarCurvature y| ∂(rVol I M) ≤ C := by
  rw [hasUnitBallAbsScalarIntegralLE_def]

/-- Non-collapsed signed unit-ball integral upper bound implies `⨍_{B_1(x)} R dVol ≤ C / v`. -/
theorem setAverage_scalarCurvature_le_of_hasUnitBallScalarIntegralLE
    {C v : ℝ} (hC : 0 ≤ C) (hv : 0 < v) {x : M}
    (hv_ball : HasUnitBallVolumeGE I v x) (hInt : HasUnitBallScalarIntegralLE I C x) :
    let _ : ContRB I E M := toContRB I
    ⨍ y in Metric.ball x 1, (lc I M).scalarCurvature y ∂(rVol I M) ≤ C / v := by
  let _ : ContRB I E M := toContRB I
  rw [hasUnitBallVolumeGE_iff] at hv_ball; dsimp only at hv_ball ⊢
  obtain ⟨_, hint_le⟩ := (hasUnitBallScalarIntegralLE_iff I C x).mp hInt
  rw [MeasureTheory.setAverage_eq, smul_eq_mul, inv_mul_eq_div]
  exact (div_le_div_of_nonneg_right hint_le (lt_of_lt_of_le hv hv_ball).le).trans
    (div_le_div_of_nonneg_left hC hv hv_ball)

/-- Pointed `(n - 2)`-polynomial ball volume growth predicate at `p : M`. -/
@[expose] def SatisfiesGromovVolumeGrowth (p : M) : Prop :=
  let _ : ContRB I E M := toContRB I
  (∀ t : ℝ, 0 < t → rVol I M (Metric.ball p t) ≠ ⊤) ∧
    Filter.limsup (fun t : ℝ ↦ (((rVol I M).real (Metric.ball p t) /
      t ^ (Module.finrank ℝ E - 2) : ℝ) : EReal)) Filter.atTop < ⊤

/-- Definitional unfolding of `TauCeti.Manifold.SatisfiesGromovVolumeGrowth`. -/
theorem satisfiesGromovVolumeGrowth_def (p : M) : SatisfiesGromovVolumeGrowth I p =
    (let _ : ContRB I E M := toContRB I
    (∀ t : ℝ, 0 < t → rVol I M (Metric.ball p t) ≠ ⊤) ∧
      Filter.limsup (fun t : ℝ ↦ (((rVol I M).real (Metric.ball p t) /
        t ^ (Module.finrank ℝ E - 2) : ℝ) : EReal)) Filter.atTop < ⊤) := by
  rw [SatisfiesGromovVolumeGrowth]

/-- Characterization of `TauCeti.Manifold.SatisfiesGromovVolumeGrowth`. -/
theorem satisfiesGromovVolumeGrowth_iff (p : M) : SatisfiesGromovVolumeGrowth I p ↔
    let _ : ContRB I E M := toContRB I
    (∀ t : ℝ, 0 < t → rVol I M (Metric.ball p t) ≠ ⊤) ∧
      Filter.limsup (fun t : ℝ ↦ (((rVol I M).real (Metric.ball p t) /
        t ^ (Module.finrank ℝ E - 2) : ℝ) : EReal)) Filter.atTop < ⊤ := by
  rw [satisfiesGromovVolumeGrowth_def]

/-- Characterization of `(n - 2)`-polynomial ball volume growth via eventual asymptotic dominance
`Vol(B_t(p)) ≤ C t^{n - 2}`. -/
theorem satisfiesGromovVolumeGrowth_iff_exists_eventually_le (p : M) :
    SatisfiesGromovVolumeGrowth I p ↔
      let _ : ContRB I E M := toContRB I
      (∀ t : ℝ, 0 < t → rVol I M (Metric.ball p t) ≠ ⊤) ∧
        ∃ C : ℝ, 0 ≤ C ∧ ∃ T : ℝ, 0 < T ∧ ∀ t ≥ T,
          (rVol I M).real (Metric.ball p t) ≤ C * t ^ (Module.finrank ℝ E - 2) := by
  rw [satisfiesGromovVolumeGrowth_iff]; dsimp only; refine and_congr_right fun _ ↦ ?_
  let _ : ContRB I E M := toContRB I
  let q (t : ℝ) := (rVol I M).real (Metric.ball p t) / t ^ (Module.finrank ℝ E - 2)
  rw [Filter.limsup_eq, sInf_lt_iff]; simp only [Filter.eventually_atTop, Set.mem_ofPred_eq]
  refine ⟨?_, fun ⟨C, hC, T, hT, hbound⟩ ↦ ⟨(C : EReal), ⟨T, fun t ht ↦
    EReal.coe_le_coe_iff.mpr ((div_le_iff₀ (pow_pos (lt_of_lt_of_le hT ht) _)).mpr
      (hbound t ht))⟩, EReal.coe_lt_top C⟩⟩
  rintro ⟨a, ⟨T₀, hT₀⟩, ha_lt⟩; induction a with
  | bot =>
    have hnn : 0 ≤ q (max 1 T₀) :=
      div_nonneg MeasureTheory.measureReal_nonneg (pow_nonneg (by positivity) _)
    exact absurd (hT₀ (max 1 T₀) (le_max_right _ _))
      (not_le_of_gt ((EReal.bot_lt_coe 0).trans_le (EReal.coe_le_coe_iff.mpr hnn)))
  | coe c =>
    refine ⟨max 0 c, le_max_left 0 c, max 1 T₀, by positivity, fun t ht ↦ ?_⟩
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ((le_max_left 1 T₀).trans ht)
    exact (div_le_iff₀ (pow_pos ht_pos _)).mp
      ((EReal.coe_le_coe_iff.mp (hT₀ t ((le_max_right 1 T₀).trans ht))).trans (le_max_right 0 c))
  | top => exact absurd ha_lt (lt_irrefl ⊤)

end ManifoldConjecturePredicates

/-- Yau's conjecture: `∫_{B_1(x)} R dVol ≤ C(n, K)` on complete `n`-manifolds with `Ric ≥ K`. -/
@[expose] def YauIntegralScalarConjecture : Prop :=
  ∀ ⦃n : ℕ⦄, 2 ≤ n → ∀ K : ℝ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ (M : Type u) [MetricSpace M] [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) ∞ M]
      [RiemannianBundle (TFib n M)] [IsContMDiffRiemannianBundle (𝓡 n) ∞ (Euc n) (TFib n M)]
      [IsRiemannianManifold (𝓡 n) M] [CompleteSpace M] [MeasurableSpace M] [BorelSpace M]
      [SecondCountableTopology M],
      (∀ (y : M) (w : TangentSpace (𝓡 n) y), K * ‖w‖ ^ 2 ≤ (lc (𝓡 n) M).ricciTensor y w w) →
      ∀ x : M, HasUnitBallScalarIntegralLE (𝓡 n) C x

/-- Definitional unfolding of `TauCeti.Manifold.YauIntegralScalarConjecture`. -/
theorem yauIntegralScalarConjecture_def : YauIntegralScalarConjecture.{u} =
    (∀ ⦃n : ℕ⦄, 2 ≤ n → ∀ K : ℝ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ (M : Type u) [MetricSpace M] [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) ∞ M]
        [RiemannianBundle (TFib n M)] [IsContMDiffRiemannianBundle (𝓡 n) ∞ (Euc n) (TFib n M)]
        [IsRiemannianManifold (𝓡 n) M] [CompleteSpace M] [MeasurableSpace M] [BorelSpace M]
        [SecondCountableTopology M],
        (∀ (y : M) (w : TangentSpace (𝓡 n) y), K * ‖w‖ ^ 2 ≤ (lc (𝓡 n) M).ricciTensor y w w) →
        ∀ x : M, HasUnitBallScalarIntegralLE (𝓡 n) C x) := by
  rw [YauIntegralScalarConjecture]

/-- Characterization of `TauCeti.Manifold.YauIntegralScalarConjecture`. -/
theorem yauIntegralScalarConjecture_iff : YauIntegralScalarConjecture.{u} ↔
    ∀ ⦃n : ℕ⦄, 2 ≤ n → ∀ K : ℝ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ (M : Type u) [MetricSpace M] [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) ∞ M]
        [RiemannianBundle (TFib n M)] [IsContMDiffRiemannianBundle (𝓡 n) ∞ (Euc n) (TFib n M)]
        [IsRiemannianManifold (𝓡 n) M] [CompleteSpace M] [MeasurableSpace M] [BorelSpace M]
        [SecondCountableTopology M],
        (∀ (y : M) (w : TangentSpace (𝓡 n) y), K * ‖w‖ ^ 2 ≤ (lc (𝓡 n) M).ricciTensor y w w) →
        ∀ x : M, HasUnitBallScalarIntegralLE (𝓡 n) C x := by
  rw [yauIntegralScalarConjecture_def]

/-- Signed non-collapsed Yau conjecture bounding `∫_{B_1(x)} R dVol` under `Vol(B_1(x)) ≥ v`. -/
@[expose] def NoncollapsedSignedYauConjecture : Prop :=
  ∀ ⦃n : ℕ⦄, 2 ≤ n → ∀ (K : ℝ) ⦃v : ℝ⦄, 0 < v → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (M : Type u) [MetricSpace M] [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) ∞ M]
      [RiemannianBundle (TFib n M)] [IsContMDiffRiemannianBundle (𝓡 n) ∞ (Euc n) (TFib n M)]
      [IsRiemannianManifold (𝓡 n) M] [CompleteSpace M] [MeasurableSpace M] [BorelSpace M]
      [SecondCountableTopology M],
      (∀ (y : M) (w : TangentSpace (𝓡 n) y), K * ‖w‖ ^ 2 ≤ (lc (𝓡 n) M).ricciTensor y w w) →
      ∀ x : M, HasUnitBallVolumeGE (𝓡 n) v x → HasUnitBallScalarIntegralLE (𝓡 n) C x

/-- Definitional unfolding of `TauCeti.Manifold.NoncollapsedSignedYauConjecture`. -/
theorem noncollapsedSignedYauConjecture_def : NoncollapsedSignedYauConjecture.{u} =
    (∀ ⦃n : ℕ⦄, 2 ≤ n → ∀ (K : ℝ) ⦃v : ℝ⦄, 0 < v → ∃ C : ℝ, 0 ≤ C ∧
      ∀ (M : Type u) [MetricSpace M] [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) ∞ M]
        [RiemannianBundle (TFib n M)] [IsContMDiffRiemannianBundle (𝓡 n) ∞ (Euc n) (TFib n M)]
        [IsRiemannianManifold (𝓡 n) M] [CompleteSpace M] [MeasurableSpace M] [BorelSpace M]
        [SecondCountableTopology M],
        (∀ (y : M) (w : TangentSpace (𝓡 n) y), K * ‖w‖ ^ 2 ≤ (lc (𝓡 n) M).ricciTensor y w w) →
        ∀ x : M, HasUnitBallVolumeGE (𝓡 n) v x → HasUnitBallScalarIntegralLE (𝓡 n) C x) := by
  rw [NoncollapsedSignedYauConjecture]

/-- Characterization of `TauCeti.Manifold.NoncollapsedSignedYauConjecture`. -/
theorem noncollapsedSignedYauConjecture_iff : NoncollapsedSignedYauConjecture.{u} ↔
    ∀ ⦃n : ℕ⦄, 2 ≤ n → ∀ (K : ℝ) ⦃v : ℝ⦄, 0 < v → ∃ C : ℝ, 0 ≤ C ∧
      ∀ (M : Type u) [MetricSpace M] [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) ∞ M]
        [RiemannianBundle (TFib n M)] [IsContMDiffRiemannianBundle (𝓡 n) ∞ (Euc n) (TFib n M)]
        [IsRiemannianManifold (𝓡 n) M] [CompleteSpace M] [MeasurableSpace M] [BorelSpace M]
        [SecondCountableTopology M],
        (∀ (y : M) (w : TangentSpace (𝓡 n) y), K * ‖w‖ ^ 2 ≤ (lc (𝓡 n) M).ricciTensor y w w) →
        ∀ x : M, HasUnitBallVolumeGE (𝓡 n) v x → HasUnitBallScalarIntegralLE (𝓡 n) C x := by
  rw [noncollapsedSignedYauConjecture_def]

/-- Naber's non-collapsed Yau conjecture bounding `∫_{B_1(x)} |R| dVol` under `Vol(B_1(x)) ≥ v`. -/
@[expose] def NaberNoncollapsedYauConjecture : Prop :=
  ∀ ⦃n : ℕ⦄, 2 ≤ n → ∀ (K : ℝ) ⦃v : ℝ⦄, 0 < v → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (M : Type u) [MetricSpace M] [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) ∞ M]
      [RiemannianBundle (TFib n M)] [IsContMDiffRiemannianBundle (𝓡 n) ∞ (Euc n) (TFib n M)]
      [IsRiemannianManifold (𝓡 n) M] [CompleteSpace M] [MeasurableSpace M] [BorelSpace M]
      [SecondCountableTopology M],
      (∀ (y : M) (w : TangentSpace (𝓡 n) y), K * ‖w‖ ^ 2 ≤ (lc (𝓡 n) M).ricciTensor y w w) →
      ∀ x : M, HasUnitBallVolumeGE (𝓡 n) v x → HasUnitBallAbsScalarIntegralLE (𝓡 n) C x

/-- Definitional unfolding of `TauCeti.Manifold.NaberNoncollapsedYauConjecture`. -/
theorem naberNoncollapsedYauConjecture_def : NaberNoncollapsedYauConjecture.{u} =
    (∀ ⦃n : ℕ⦄, 2 ≤ n → ∀ (K : ℝ) ⦃v : ℝ⦄, 0 < v → ∃ C : ℝ, 0 ≤ C ∧
      ∀ (M : Type u) [MetricSpace M] [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) ∞ M]
        [RiemannianBundle (TFib n M)] [IsContMDiffRiemannianBundle (𝓡 n) ∞ (Euc n) (TFib n M)]
        [IsRiemannianManifold (𝓡 n) M] [CompleteSpace M] [MeasurableSpace M] [BorelSpace M]
        [SecondCountableTopology M],
        (∀ (y : M) (w : TangentSpace (𝓡 n) y), K * ‖w‖ ^ 2 ≤ (lc (𝓡 n) M).ricciTensor y w w) →
        ∀ x : M, HasUnitBallVolumeGE (𝓡 n) v x → HasUnitBallAbsScalarIntegralLE (𝓡 n) C x) := by
  rw [NaberNoncollapsedYauConjecture]

/-- Characterization of `TauCeti.Manifold.NaberNoncollapsedYauConjecture`. -/
theorem naberNoncollapsedYauConjecture_iff : NaberNoncollapsedYauConjecture.{u} ↔
    ∀ ⦃n : ℕ⦄, 2 ≤ n → ∀ (K : ℝ) ⦃v : ℝ⦄, 0 < v → ∃ C : ℝ, 0 ≤ C ∧
      ∀ (M : Type u) [MetricSpace M] [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) ∞ M]
        [RiemannianBundle (TFib n M)] [IsContMDiffRiemannianBundle (𝓡 n) ∞ (Euc n) (TFib n M)]
        [IsRiemannianManifold (𝓡 n) M] [CompleteSpace M] [MeasurableSpace M] [BorelSpace M]
        [SecondCountableTopology M],
        (∀ (y : M) (w : TangentSpace (𝓡 n) y), K * ‖w‖ ^ 2 ≤ (lc (𝓡 n) M).ricciTensor y w w) →
        ∀ x : M, HasUnitBallVolumeGE (𝓡 n) v x → HasUnitBallAbsScalarIntegralLE (𝓡 n) C x := by
  rw [naberNoncollapsedYauConjecture_def]

private theorem abs_scalarCurvature_le_add_of_ricciTensor_ge {n : ℕ}
    {M : Type u} [TopologicalSpace M] [T2Space M] [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) ∞ M]
    [RiemannianBundle (TFib n M)] [IsContMDiffRiemannianBundle (𝓡 n) ∞ (Euc n) (TFib n M)] {K : ℝ}
    (hRic : ∀ (y : M) (w : TangentSpace (𝓡 n) y), K * ‖w‖ ^ 2 ≤ (lc (𝓡 n) M).ricciTensor y w w)
    (y : M) : |(lc (𝓡 n) M).scalarCurvature y| ≤
      (lc (𝓡 n) M).scalarCurvature y + 2 * (n : ℝ) * |K| := by
  have hk : n ≤ Module.finrank ℝ (Euc n) := by rw [finrank_euclideanSpace_fin]
  have h1 := kthScalarCurvature_ge_mul_of_ricciTensor_ge (𝓡 n) y hk (c := K)
    fun w hw ↦ by simpa [hw] using hRic y w
  rw [kthScalarCurvature_eq_scalarCurvature_of_finrank_le (𝓡 n) y
    (by rw [finrank_euclideanSpace_fin])] at h1
  have hnK : -((n : ℝ) * |K|) ≤ (n : ℝ) * K := by
    nlinarith [neg_abs_le K, Nat.cast_nonneg (α := ℝ) n]
  rcases le_or_gt 0 ((lc (𝓡 n) M).scalarCurvature y) with h0 | h0
  · rw [abs_of_nonneg h0]; nlinarith [abs_nonneg K, Nat.cast_nonneg (α := ℝ) n]
  · rw [abs_of_neg h0]; linarith

/-- Equivalence of Naber's `L¹` non-collapsed conjecture and the signed non-collapsed bound. -/
theorem naberNoncollapsedYauConjecture_iff_noncollapsedSignedYauConjecture :
    NaberNoncollapsedYauConjecture.{u} ↔ NoncollapsedSignedYauConjecture.{u} := by
  rw [naberNoncollapsedYauConjecture_iff, noncollapsedSignedYauConjecture_iff]
  refine forall₂_congr fun n hn ↦ forall_congr' fun K ↦ forall₂_congr fun v _ ↦
    ⟨fun ⟨C, hC, hNaber⟩ ↦ ⟨C, hC, fun M _ _ _ _ _ _ _ _ _ _ hRic x hv ↦ ?_⟩,
      fun ⟨C, hC, hSigned⟩ ↦ ?_⟩
  · let _ : ContRB (𝓡 n) (Euc n) M := toContRB (𝓡 n)
    obtain ⟨hint_abs, hbound_abs⟩ := (hasUnitBallAbsScalarIntegralLE_iff (𝓡 n) C x).mp
      (hNaber M hRic x hv)
    have hint : IntegrableOn (lc (𝓡 n) M).scalarCurvature (Metric.ball x 1) (rVol (𝓡 n) M) :=
      (integrable_norm_iff
        (lc (𝓡 n) M).contMDiff_scalarCurvature.continuous.aestronglyMeasurable).mp hint_abs
    exact ⟨hint, (setIntegral_mono_on hint hint_abs measurableSet_ball
      fun _ _ ↦ le_abs_self _).trans hbound_abs⟩
  · let K₀ : ℝ := K / ((n : ℝ) - 1); let V₁ : ℝ := max 0 (modelBallVolume n K₀ 1)
    refine ⟨C + 2 * (n : ℝ) * |K| * V₁, by positivity, fun M _ _ _ _ _ _ _ _ _ _ hRic x hv ↦ ?_⟩
    let _ : ContRB (𝓡 n) (Euc n) M := toContRB (𝓡 n)
    have hproper : CompleteSpace M ↔ ProperSpace M :=
      (tfae_expDomain_eq_univ (I := 𝓡 n) x).out 3 2
    let _ : ProperSpace M := hproper.mp inferInstance; let μ := rVol (𝓡 n) M
    obtain ⟨hint, hbound⟩ := (hasUnitBallScalarIntegralLE_iff (𝓡 n) C x).mp (hSigned M hRic x hv)
    have hdim : 2 ≤ Module.finrank ℝ (Euc n) := by rwa [finrank_euclideanSpace_fin]
    have hn1_ne : (n : ℝ) - 1 ≠ 0 := by have : (2 : ℝ) ≤ (n : ℝ) := mod_cast hn; linarith
    have hRic' (y : M) (w : TangentSpace (𝓡 n) y) :
        ((Module.finrank ℝ (Euc n) : ℝ) - 1) * K₀ * ‖w‖ ^ 2 ≤ (lc (𝓡 n) M).ricciTensor y w w := by
      rw [finrank_euclideanSpace_fin, show ((n : ℝ) - 1) * K₀ = K from mul_div_cancel₀ K hn1_ne]
      exact hRic y w
    have hvol_le : μ.real (Metric.ball x 1) ≤ V₁ := by
      have hbg := riemannianVolume_ball_le_modelBallVolume (I := 𝓡 n) hdim hRic' x zero_le_one
      rw [finrank_euclideanSpace_fin] at hbg; exact hbg.trans (le_max_right 0 _)
    have hint_const : IntegrableOn (fun _ : M ↦ 2 * (n : ℝ) * |K|) (Metric.ball x 1) μ :=
      integrableOn_const (hs := measure_ball_lt_top.ne)
    have hmono := (setIntegral_mono_on hint.norm (hint.add hint_const) measurableSet_ball
      fun y _ ↦ abs_scalarCurvature_le_add_of_ricciTensor_ge hRic y).trans_eq
      (integral_add hint hint_const)
    rw [setIntegral_const, smul_eq_mul] at hmono; refine ⟨hint.norm, hmono.trans ?_⟩
    nlinarith [mul_le_mul_of_nonneg_left hvol_le (by positivity : 0 ≤ 2 * (n : ℝ) * |K|)]

/-- Yau's collapsed signed conjecture implies Naber's `L¹` non-collapsed conjecture. -/
theorem naberNoncollapsedYauConjecture_of_yauIntegralScalarConjecture
    (hYau : YauIntegralScalarConjecture.{u}) : NaberNoncollapsedYauConjecture.{u} := by
  rw [naberNoncollapsedYauConjecture_iff_noncollapsedSignedYauConjecture]
  intro n hn K v _; obtain ⟨C, hC, hC_bound⟩ := hYau hn K
  exact ⟨C, hC, fun M _ _ _ _ _ _ _ _ _ _ hRic x _ ↦ hC_bound M hRic x⟩

/-- Gromov's Volume Growth Conjecture in dimension `n` (`Ric ≥ 0`, `R ≥ 1`, non-compact). -/
@[expose] def GromovVolumeGrowthConjectureAt (n : ℕ) : Prop :=
  ∀ (M : Type u) [MetricSpace M] [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) ∞ M]
    [RiemannianBundle (TFib n M)] [IsContMDiffRiemannianBundle (𝓡 n) ∞ (Euc n) (TFib n M)]
    [IsRiemannianManifold (𝓡 n) M] [CompleteSpace M] [MeasurableSpace M] [BorelSpace M]
    [SecondCountableTopology M], ¬ CompactSpace M →
    (∀ (x : M) (w : TangentSpace (𝓡 n) x), 0 ≤ (lc (𝓡 n) M).ricciTensor x w w) →
    (∀ x : M, 1 ≤ (lc (𝓡 n) M).scalarCurvature x) → ∀ p : M, SatisfiesGromovVolumeGrowth (𝓡 n) p

/-- Definitional unfolding of `TauCeti.Manifold.GromovVolumeGrowthConjectureAt`. -/
theorem gromovVolumeGrowthConjectureAt_def (n : ℕ) : GromovVolumeGrowthConjectureAt.{u} n =
    (∀ (M : Type u) [MetricSpace M] [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) ∞ M]
      [RiemannianBundle (TFib n M)] [IsContMDiffRiemannianBundle (𝓡 n) ∞ (Euc n) (TFib n M)]
      [IsRiemannianManifold (𝓡 n) M] [CompleteSpace M] [MeasurableSpace M] [BorelSpace M]
      [SecondCountableTopology M], ¬ CompactSpace M →
      (∀ (x : M) (w : TangentSpace (𝓡 n) x), 0 ≤ (lc (𝓡 n) M).ricciTensor x w w) →
      (∀ x : M, 1 ≤ (lc (𝓡 n) M).scalarCurvature x) →
      ∀ p : M, SatisfiesGromovVolumeGrowth (𝓡 n) p) := by
  rw [GromovVolumeGrowthConjectureAt]

/-- Characterization of `TauCeti.Manifold.GromovVolumeGrowthConjectureAt`. -/
theorem gromovVolumeGrowthConjectureAt_iff (n : ℕ) : GromovVolumeGrowthConjectureAt.{u} n ↔
    ∀ (M : Type u) [MetricSpace M] [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) ∞ M]
      [RiemannianBundle (TFib n M)] [IsContMDiffRiemannianBundle (𝓡 n) ∞ (Euc n) (TFib n M)]
      [IsRiemannianManifold (𝓡 n) M] [CompleteSpace M] [MeasurableSpace M] [BorelSpace M]
      [SecondCountableTopology M], ¬ CompactSpace M →
      (∀ (x : M) (w : TangentSpace (𝓡 n) x), 0 ≤ (lc (𝓡 n) M).ricciTensor x w w) →
      (∀ x : M, 1 ≤ (lc (𝓡 n) M).scalarCurvature x) →
      ∀ p : M, SatisfiesGromovVolumeGrowth (𝓡 n) p := by
  rw [gromovVolumeGrowthConjectureAt_def]

/-- Gromov's Volume Growth Conjecture across all dimensions `n ≥ 2`. -/
@[expose] def GromovVolumeGrowthConjecture : Prop :=
  ∀ ⦃n : ℕ⦄, 2 ≤ n → GromovVolumeGrowthConjectureAt.{u} n

/-- Definitional unfolding of `TauCeti.Manifold.GromovVolumeGrowthConjecture`. -/
theorem gromovVolumeGrowthConjecture_def : GromovVolumeGrowthConjecture.{u} =
    (∀ ⦃n : ℕ⦄, 2 ≤ n → GromovVolumeGrowthConjectureAt.{u} n) := by
  rw [GromovVolumeGrowthConjecture]

/-- Characterization of `TauCeti.Manifold.GromovVolumeGrowthConjecture`. -/
theorem gromovVolumeGrowthConjecture_iff : GromovVolumeGrowthConjecture.{u} ↔
    ∀ ⦃n : ℕ⦄, 2 ≤ n → GromovVolumeGrowthConjectureAt.{u} n := by
  rw [gromovVolumeGrowthConjecture_def]

/-- Gromov's Urysohn `(n - 2)`-width conjecture in dimension `n` (`R ≥ 1`, complete). -/
@[expose] def GromovUrysohnWidthConjectureAt (n : ℕ) : Prop :=
  ∀ (M : Type u) [MetricSpace M] [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) ∞ M]
    [RiemannianBundle (TFib n M)] [IsContMDiffRiemannianBundle (𝓡 n) ∞ (Euc n) (TFib n M)]
    [IsRiemannianManifold (𝓡 n) M] [CompleteSpace M],
    (∀ x : M, 1 ≤ (lc (𝓡 n) M).scalarCurvature x) →
    PaperLib.Metric.HasBoundedUrysohnWidth (n - 2) M

/-- Definitional unfolding of `TauCeti.Manifold.GromovUrysohnWidthConjectureAt`. -/
theorem gromovUrysohnWidthConjectureAt_def (n : ℕ) : GromovUrysohnWidthConjectureAt.{u} n =
    (∀ (M : Type u) [MetricSpace M] [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) ∞ M]
      [RiemannianBundle (TFib n M)] [IsContMDiffRiemannianBundle (𝓡 n) ∞ (Euc n) (TFib n M)]
      [IsRiemannianManifold (𝓡 n) M] [CompleteSpace M],
      (∀ x : M, 1 ≤ (lc (𝓡 n) M).scalarCurvature x) →
      PaperLib.Metric.HasBoundedUrysohnWidth (n - 2) M) := by
  rw [GromovUrysohnWidthConjectureAt]

/-- Characterization of `TauCeti.Manifold.GromovUrysohnWidthConjectureAt`. -/
theorem gromovUrysohnWidthConjectureAt_iff (n : ℕ) : GromovUrysohnWidthConjectureAt.{u} n ↔
    ∀ (M : Type u) [MetricSpace M] [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) ∞ M]
      [RiemannianBundle (TFib n M)] [IsContMDiffRiemannianBundle (𝓡 n) ∞ (Euc n) (TFib n M)]
      [IsRiemannianManifold (𝓡 n) M] [CompleteSpace M],
      (∀ x : M, 1 ≤ (lc (𝓡 n) M).scalarCurvature x) →
      PaperLib.Metric.HasBoundedUrysohnWidth (n - 2) M := by
  rw [gromovUrysohnWidthConjectureAt_def]

/-- Gromov's Urysohn `(n - 2)`-width conjecture across all dimensions `n ≥ 2`. -/
@[expose] def GromovUrysohnWidthConjecture : Prop :=
  ∀ ⦃n : ℕ⦄, 2 ≤ n → GromovUrysohnWidthConjectureAt.{u} n

/-- Definitional unfolding of `TauCeti.Manifold.GromovUrysohnWidthConjecture`. -/
theorem gromovUrysohnWidthConjecture_def : GromovUrysohnWidthConjecture.{u} =
    (∀ ⦃n : ℕ⦄, 2 ≤ n → GromovUrysohnWidthConjectureAt.{u} n) := by
  rw [GromovUrysohnWidthConjecture]

/-- Characterization of `TauCeti.Manifold.GromovUrysohnWidthConjecture`. -/
theorem gromovUrysohnWidthConjecture_iff : GromovUrysohnWidthConjecture.{u} ↔
    ∀ ⦃n : ℕ⦄, 2 ≤ n → GromovUrysohnWidthConjectureAt.{u} n := by
  rw [gromovUrysohnWidthConjecture_def]

private theorem ricciTensor_eq_half_scalarCurvature_dim_two
    {M : Type u} [TopologicalSpace M] [T2Space M] [ChartedSpace (Euc 2) M] [IsManifold (𝓡 2) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 2) x)]
    [IsContMDiffRiemannianBundle (𝓡 2) ∞ (Euc 2) (fun x : M ↦ TangentSpace (𝓡 2) x)]
    (x : M) (w : TangentSpace (𝓡 2) x) :
    (lc (𝓡 2) M).ricciTensor x w w = (1 / 2 : ℝ) * (lc (𝓡 2) M).scalarCurvature x * ‖w‖ ^ 2 := by
  have hx : Module.finrank ℝ (TangentSpace (𝓡 2) x) = 2 := by
    rw [TauCeti.finrank_tangentSpace, finrank_euclideanSpace_fin]
  have hw := congrArg (fun L ↦ L w w)
    (((lc (𝓡 2) M).hasSectionalCurvatureAt_scalarCurvature_div_two
      (isMetricCompatible_leviCivitaConnection (𝓡 2)) hx).ricciTensor_eq
      (isLeviCivitaConnection_leviCivitaConnection (𝓡 2)).2)
  simp only [hx, LinearMap.smul_apply, smul_eq_mul, innerₗ_apply_apply,
    real_inner_self_eq_norm_sq, Nat.cast_ofNat] at hw; linarith

/-- Unconditional `n = 2` theorem for `GromovVolumeGrowthConjectureAt 2` via Bonnet–Myers. -/
theorem gromovVolumeGrowthConjectureAt_two : GromovVolumeGrowthConjectureAt.{u} 2 := by
  intro M _ _ _ _ _ _ _ _ _ _ hnoncpt _ hR
  have hdim : 2 ≤ Module.finrank ℝ (Euc 2) := by rw [finrank_euclideanSpace_fin]
  have hRic (x : M) (w : TangentSpace (𝓡 2) x) :
      ((Module.finrank ℝ (Euc 2) : ℝ) - 1) * (1 / 2) * ‖w‖ ^ 2 ≤
        (lc (𝓡 2) M).ricciTensor x w w := by
    rw [finrank_euclideanSpace_fin, ricciTensor_eq_half_scalarCurvature_dim_two x w]
    nlinarith [hR x, sq_nonneg ‖w‖]
  exact absurd (compactSpace_of_completeSpace_of_ricciTensor_ge
    (I := 𝓡 2) hdim (by norm_num : (0 : ℝ) < 1 / 2) hRic) hnoncpt

/-- Unconditional `n = 2` theorem for `GromovUrysohnWidthConjectureAt 2` via Bonnet–Myers. -/
theorem gromovUrysohnWidthConjectureAt_two : GromovUrysohnWidthConjectureAt.{u} 2 := by
  intro M _ _ _ _ _ _ _ hR
  have hdim : 2 ≤ Module.finrank ℝ (Euc 2) := by rw [finrank_euclideanSpace_fin]
  have hRic (x : M) (w : TangentSpace (𝓡 2) x) :
      ((Module.finrank ℝ (Euc 2) : ℝ) - 1) * (1 / 2) * ‖w‖ ^ 2 ≤
        (lc (𝓡 2) M).ricciTensor x w w := by
    rw [finrank_euclideanSpace_fin, ricciTensor_eq_half_scalarCurvature_dim_two x w]
    nlinarith [hR x, sq_nonneg ‖w‖]
  exact ⟨Metric.diam (Set.univ : Set M), PaperLib.Metric.hasUrysohnWidthLE_zero_of_isBounded
    (isBounded_univ_of_completeSpace_of_ricciTensor_ge
      (I := 𝓡 2) hdim (by norm_num : (0 : ℝ) < 1 / 2) hRic)⟩

section Witnesses

private theorem riemannianVolume_euclideanSpace_two_ball_pos (p : Euc 2) :
    let _ : ContRB 𝓘(ℝ, Euc 2) (Euc 2) (Euc 2) := toContRB 𝓘(ℝ, Euc 2)
    0 < (rVol 𝓘(ℝ, Euc 2) (Euc 2)).real (Metric.ball p 1) := by
  intro _
  exact ENNReal.toReal_pos
    (isOpen_ball.measure_pos (rVol 𝓘(ℝ, Euc 2) (Euc 2)) ⟨p, mem_ball_self zero_lt_one⟩).ne'
    measure_ball_ne_top

/-- Positive `[Nontrivial]` witness: `HasUnitBallVolumeGE` holds on `EuclideanSpace ℝ (Fin 2)` for
positive threshold `0 < Vol(B_1(0))`. -/
theorem hasUnitBallVolumeGE_euclideanSpace_two (p : Euc 2) :
    ∃ v : ℝ, 0 < v ∧ HasUnitBallVolumeGE 𝓘(ℝ, Euc 2) v p := by
  let _ : ContRB 𝓘(ℝ, Euc 2) (Euc 2) (Euc 2) := toContRB 𝓘(ℝ, Euc 2)
  exact ⟨(rVol 𝓘(ℝ, Euc 2) (Euc 2)).real (Metric.ball p 1),
    riemannianVolume_euclideanSpace_two_ball_pos p, le_rfl⟩

/-- Negative `[Nontrivial]` witness: `HasUnitBallVolumeGE` fails on `EuclideanSpace ℝ (Fin 2)` when
the threshold exceeds `Vol(B_1(p))`. -/
theorem not_hasUnitBallVolumeGE_euclideanSpace_two (p : Euc 2) :
    let _ : ContRB 𝓘(ℝ, Euc 2) (Euc 2) (Euc 2) := toContRB 𝓘(ℝ, Euc 2)
    ¬ HasUnitBallVolumeGE 𝓘(ℝ, Euc 2)
        ((rVol 𝓘(ℝ, Euc 2) (Euc 2)).real (Metric.ball p 1) + 1) p := by
  intro _; rw [hasUnitBallVolumeGE_iff]; dsimp only; linarith

/-- Positive `[Nontrivial]` witness: flat `EuclideanSpace ℝ (Fin 2)` satisfies
`HasUnitBallScalarIntegralLE` and `HasUnitBallAbsScalarIntegralLE` with bound `0`. -/
theorem hasUnitBallScalarIntegralLE_euclideanSpace_two (p : Euc 2) :
    HasUnitBallScalarIntegralLE 𝓘(ℝ, Euc 2) 0 p ∧
      HasUnitBallAbsScalarIntegralLE 𝓘(ℝ, Euc 2) 0 p := by
  let _ : ContRB 𝓘(ℝ, Euc 2) (Euc 2) (Euc 2) := toContRB 𝓘(ℝ, Euc 2)
  have hzero (y : Euc 2) : (lc 𝓘(ℝ, Euc 2) (Euc 2)).scalarCurvature y = 0 :=
    scalarCurvature_leviCivitaConnection_model_space y
  have hzero_fn : (lc 𝓘(ℝ, Euc 2) (Euc 2)).scalarCurvature = 0 := funext hzero
  rw [hasUnitBallScalarIntegralLE_iff, hasUnitBallAbsScalarIntegralLE_iff]
  dsimp only
  simp_rw [hzero, abs_zero, integral_zero, le_refl, and_true, hzero_fn]
  exact ⟨MeasureTheory.integrableOn_zero, MeasureTheory.integrableOn_zero⟩

/-- Negative `[Nontrivial]` witness: flat `EuclideanSpace ℝ (Fin 2)` fails negative scalar
integral upper bounds `HasUnitBallScalarIntegralLE ... (-1) p` and
`HasUnitBallAbsScalarIntegralLE ... (-1) p`. -/
theorem not_hasUnitBallScalarIntegralLE_euclideanSpace_two (p : Euc 2) :
    ¬ HasUnitBallScalarIntegralLE 𝓘(ℝ, Euc 2) (-1) p ∧
      ¬ HasUnitBallAbsScalarIntegralLE 𝓘(ℝ, Euc 2) (-1) p := by
  let _ : ContRB 𝓘(ℝ, Euc 2) (Euc 2) (Euc 2) := toContRB 𝓘(ℝ, Euc 2)
  have hzero (y : Euc 2) : (lc 𝓘(ℝ, Euc 2) (Euc 2)).scalarCurvature y = 0 :=
    scalarCurvature_leviCivitaConnection_model_space y
  simp [hasUnitBallScalarIntegralLE_iff, hasUnitBallAbsScalarIntegralLE_iff, hzero]

/-- Negative `[Nontrivial]` witness: flat `EuclideanSpace ℝ (Fin 2)` fails
`SatisfiesGromovVolumeGrowth` because `Vol(B_t(p))` grows unboundedly while `t^(2 - 2) = 1`. -/
theorem not_satisfiesGromovVolumeGrowth_euclideanSpace_two (p : Euc 2) :
    ¬ SatisfiesGromovVolumeGrowth 𝓘(ℝ, Euc 2) p := by
  rw [satisfiesGromovVolumeGrowth_iff_exists_eventually_le]
  rintro ⟨_, C, hC, T, hT, hbound⟩
  let _ : ContRB 𝓘(ℝ, Euc 2) (Euc 2) (Euc 2) := toContRB 𝓘(ℝ, Euc 2)
  let μ := rVol 𝓘(ℝ, Euc 2) (Euc 2)
  have hv0 : 0 < μ.real (Metric.ball p 1) := riemannianVolume_euclideanSpace_two_ball_pos p
  obtain ⟨N, hN⟩ := exists_nat_gt (max C T / μ.real (Metric.ball p 1) + T)
  let e₀ : Euc 2 := EuclideanSpace.single 0 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  let c (k : ℕ) : Euc 2 := p + (2 * (k : ℝ)) • e₀
  have hdisj : Pairwise (Disjoint on fun k : ℕ ↦ Metric.ball (c k) 1) := fun i j hij ↦ by
    refine Metric.ball_disjoint_ball ?_
    have hij' : (1 : ℝ) ≤ |(i : ℝ) - j| := by
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast hlt
        rw [abs_of_neg (by linarith)]; linarith
      · exact (hij rfl).elim
      · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast hgt
        rw [abs_of_nonneg (by linarith)]; linarith
    have hd : dist (c i) (c j) = 2 * |(i : ℝ) - j| := by
      rw [dist_eq_norm, show c i - c j = (2 * ((i : ℝ) - j)) • e₀ by simp [c]; module,
        norm_smul, he₀, mul_one, Real.norm_eq_abs, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hsub (k : ℕ) (hk : k < N) : Metric.ball (c k) 1 ⊆ Metric.ball p (2 * N + 1) := fun x hx ↦ by
    rw [Metric.mem_ball] at hx ⊢
    have hdk : dist (c k) p = 2 * (k : ℝ) := by
      simp [c, norm_smul, he₀, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * k)]
    have hk' : (k : ℝ) ≤ N := by exact_mod_cast hk.le
    linarith [dist_triangle x (c k) p]
  have hvol (k : ℕ) : μ (Metric.ball (c k) 1) = μ (Metric.ball p 1) := by
    let Φ : Euc 2 ≃ᵃⁱ[ℝ] Euc 2 := AffineIsometryEquiv.vaddConst ℝ ((2 * (k : ℝ)) • e₀)
    have hmp := (TauCeti.RiemannianIsometry.measurePreserving_riemannianVolume
      (I := 𝓘(ℝ, Euc 2)) (I' := 𝓘(ℝ, Euc 2)) Φ.toRiemannianIsometry).measure_preimage
      (isOpen_ball (x := c k) (ε := 1)).measurableSet.nullMeasurableSet
    have himg : Φ.toRiemannianIsometry ⁻¹' Metric.ball (c k) 1 = Metric.ball p 1 := by
      ext x
      simp only [Set.mem_preimage, Metric.mem_ball, Φ, AffineIsometryEquiv.coe_toRiemannianIsometry,
        AffineIsometryEquiv.coe_vaddConst, c]
      rw [vadd_eq_add, dist_add_right]
    rw [himg] at hmp; exact hmp.symm
  have hsum : (N : ℝ) * μ.real (Metric.ball p 1) ≤ μ.real (Metric.ball p (2 * N + 1)) := by
    have hle : ∑ k ∈ Finset.range N, μ (Metric.ball (c k) 1) ≤ μ (Metric.ball p (2 * N + 1)) := by
      rw [← measure_biUnion_finset (fun i _ j _ hij ↦ hdisj hij)
        fun _ _ ↦ isOpen_ball.measurableSet]
      exact measure_mono (Set.iUnion₂_subset fun k hk ↦ hsub k (Finset.mem_range.mp hk))
    have hle_real := ENNReal.toReal_mono measure_ball_ne_top hle
    rw [ENNReal.toReal_sum fun _ _ ↦ by rw [hvol]; exact measure_ball_ne_top] at hle_real
    simpa [hvol, MeasureTheory.measureReal_def] using hle_real
  have ht_ge : T ≤ 2 * (N : ℝ) + 1 := by
    linarith [div_nonneg (hC.trans (le_max_left C T)) hv0.le]
  have hb := hbound (2 * (N : ℝ) + 1) ht_ge
  rw [finrank_euclideanSpace_fin, Nat.sub_self, pow_zero, mul_one] at hb
  have hN_gt : C < (N : ℝ) * μ.real (Metric.ball p 1) := by
    have h1 : C / μ.real (Metric.ball p 1) < N := by
      linarith [div_le_div_of_nonneg_right (le_max_left C T) hv0.le]
    exact (div_lt_iff₀ hv0).mp h1
  linarith

end Witnesses

end TauCeti.Manifold
end
