module

public import PaperLib.Geometry.RiemannianMetric.ConeTransport.BoxCovering
public import PaperLib.Geometry.RiemannianMetric.ConeTransport.BoxMatching
public import PaperLib.Geometry.RiemannianMetric.ConeTransport.FlowRealization

import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume

/-!
# Chart-Box Riemannian Volume Bounds, Slicing, and Covering Families

Reusable analytic, discrete-weight, coordinate-box volume, and finite open-covering infrastructure
for smooth diffeomorphism realization in `ConeTransport`:

- Integral Cauchy–Schwarz and WFR-kernel bounds (`setIntegral_mul_le_sqrt_sq_mul`,
  `abs_setIntegral_mul_wfrKernel_le`, `integrable_rad_mul`).
- Strict positive discrete WFR weight extraction
  (`exists_strict_discrete_weights_wfrDist_sq_add_gt`) and empty-support cone-step baseline
  (`coneStep_empty_case_lt`).
- Chart coordinate-box Riemannian volume bounds
  (`measureReal_extChartAt_symm_closedCoordBox_bounds`, `closedCoordBox_subset_ball_bounds`,
  `setIntegral_sqrt_jacobian_bounds`), `Fintype` coordinate slicing (`coordBox_slice_fintype`), and
  disjoint finite chart-box families covering open sets up to prescribed measure defect
  (`exists_boxes_cover_family`).

## Main declarations

- `Manifold.setIntegral_mul_le_sqrt_sq_mul`, `Manifold.abs_setIntegral_mul_wfrKernel_le`,
  `Manifold.integrable_rad_mul`
- `Manifold.coneStep_empty_case_lt`, `Manifold.exists_strict_discrete_weights_wfrDist_sq_add_gt`
- `Manifold.coordBox_slice_fintype`, `Manifold.measureReal_extChartAt_symm_closedCoordBox_bounds`,
  `Manifold.closedCoordBox_subset_ball_bounds`, `Manifold.setIntegral_sqrt_jacobian_bounds`,
  `Manifold.exists_boxes_cover_family`
-/

@[expose] public section

noncomputable section

open Bundle Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Manifold NNReal

namespace Manifold

section BoxVolumeHelpers

/-- Cauchy–Schwarz upper bound for `∫ x in E, f x * g x ∂m` in terms of `L^2` norms on `E`. -/
theorem setIntegral_mul_le_sqrt_sq_mul {α : Type*} [MeasurableSpace α] {m : Measure α}
    {E : Set α} {f g : α → ℝ}
    (hf2 : IntegrableOn (fun x ↦ f x ^ 2) E m) (hg2 : IntegrableOn (fun x ↦ g x ^ 2) E m)
    (hfg : IntegrableOn (fun x ↦ f x * g x) E m) :
    ∫ x in E, f x * g x ∂m ≤
      Real.sqrt (∫ x in E, f x ^ 2 ∂m) * Real.sqrt (∫ x in E, g x ^ 2 ∂m) := by
  set A := ∫ x in E, f x ^ 2 ∂m
  set B := ∫ x in E, g x ^ 2 ∂m
  have hA : 0 ≤ A := setIntegral_nonneg_of_ae (Eventually.of_forall fun x ↦ sq_nonneg (f x))
  have hB : 0 ≤ B := setIntegral_nonneg_of_ae (Eventually.of_forall fun x ↦ sq_nonneg (g x))
  by_cases hA0 : A = 0
  · have hfae : ∀ᵐ x ∂(m.restrict E), f x = 0 := by
      have hpos := (integral_eq_zero_iff_of_nonneg (fun x ↦ sq_nonneg (f x)) hf2).1 hA0
      exact hpos.mono fun x hx ↦ sq_eq_zero_iff.1 hx
    have hmul0 : ∫ x in E, f x * g x ∂m = 0 :=
      integral_eq_zero_of_ae (hfae.mono fun x hx ↦ by simp [hx])
    rw [hmul0, hA0, Real.sqrt_zero, zero_mul]
  · by_cases hB0 : B = 0
    · have hgae : ∀ᵐ x ∂(m.restrict E), g x = 0 := by
        have hpos := (integral_eq_zero_iff_of_nonneg (fun x ↦ sq_nonneg (g x)) hg2).1 hB0
        exact hpos.mono fun x hx ↦ sq_eq_zero_iff.1 hx
      have hmul0 : ∫ x in E, f x * g x ∂m = 0 :=
        integral_eq_zero_of_ae (hgae.mono fun x hx ↦ by simp [hx])
      rw [hmul0, hB0, Real.sqrt_zero, mul_zero]
    · have hAp : 0 < Real.sqrt A := Real.sqrt_pos.2 (lt_of_le_of_ne hA (Ne.symm hA0))
      have hBp : 0 < Real.sqrt B := Real.sqrt_pos.2 (lt_of_le_of_ne hB (Ne.symm hB0))
      have hAB : 0 < A * B := mul_pos (lt_of_le_of_ne hA (Ne.symm hA0))
        (lt_of_le_of_ne hB (Ne.symm hB0))
      have hpt : ∀ x, 2 * (Real.sqrt A * Real.sqrt B)⁻¹ * (f x * g x) ≤
          A⁻¹ * f x ^ 2 + B⁻¹ * g x ^ 2 := fun x ↦ by
        have hsq : 0 ≤ (Real.sqrt B * f x - Real.sqrt A * g x) ^ 2 := sq_nonneg _
        have h1 : 2 * Real.sqrt A * Real.sqrt B * (f x * g x) ≤ B * f x ^ 2 + A * g x ^ 2 := by
          nlinarith [Real.sq_sqrt hA, Real.sq_sqrt hB]
        have hmul := mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hAB.le)
        have hcoef : (A * B)⁻¹ * (2 * Real.sqrt A * Real.sqrt B) =
            2 * (Real.sqrt A * Real.sqrt B)⁻¹ := by
          calc (A * B)⁻¹ * (2 * Real.sqrt A * Real.sqrt B)
              = ((Real.sqrt A * Real.sqrt A) * (Real.sqrt B * Real.sqrt B))⁻¹ *
                  (2 * Real.sqrt A * Real.sqrt B) := by
                rw [Real.mul_self_sqrt hA, Real.mul_self_sqrt hB]
            _ = 2 * (Real.sqrt A * Real.sqrt B)⁻¹ := by
                field_simp [hAp.ne', hBp.ne']
        calc 2 * (Real.sqrt A * Real.sqrt B)⁻¹ * (f x * g x)
            = (A * B)⁻¹ * (2 * Real.sqrt A * Real.sqrt B) * (f x * g x) := by rw [hcoef]
          _ = (A * B)⁻¹ * (2 * Real.sqrt A * Real.sqrt B * (f x * g x)) := by ring
          _ ≤ (A * B)⁻¹ * (B * f x ^ 2 + A * g x ^ 2) := hmul
          _ = A⁻¹ * f x ^ 2 + B⁻¹ * g x ^ 2 := by field_simp [hA0, hB0]
      have hint := integral_mono (hfg.const_mul (2 * (Real.sqrt A * Real.sqrt B)⁻¹))
        ((hf2.const_mul A⁻¹).add (hg2.const_mul B⁻¹)) hpt
      have hadd : ∫ x in E, ((fun x ↦ A⁻¹ * f x ^ 2) + fun x ↦ B⁻¹ * g x ^ 2) x ∂m =
          (∫ x in E, A⁻¹ * f x ^ 2 ∂m) + ∫ x in E, B⁻¹ * g x ^ 2 ∂m :=
        integral_add (hf2.const_mul A⁻¹) (hg2.const_mul B⁻¹)
      rw [integral_const_mul, hadd, integral_const_mul, integral_const_mul,
        show A⁻¹ * A + B⁻¹ * B = 2 by field_simp [hA0, hB0]; norm_num] at hint
      have hmul := mul_le_mul_of_nonneg_left hint (mul_nonneg hAp.le hBp.le)
      have hlhs : (Real.sqrt A * Real.sqrt B) * (2 * (Real.sqrt A * Real.sqrt B)⁻¹ *
          ∫ x in E, f x * g x ∂m) = 2 * ∫ x in E, f x * g x ∂m := by
        field_simp [hAp.ne', hBp.ne']
      rw [hlhs] at hmul
      linarith

/-- Upper bound on `|∫ x in E, f x * g x * wfrKernel δ (u x) (v x) ∂m|` via `|wfrKernel| ≤ 1`. -/
theorem abs_setIntegral_mul_wfrKernel_le {M N : Type*} [MeasurableSpace M] {m : Measure M}
    [PseudoMetricSpace N] {δ : ℝ} {E : Set M} (hEm : MeasurableSet E) {f g : M → ℝ}
    {u v : M → N} (hf : ∀ x ∈ E, 0 ≤ f x) (hg : ∀ x ∈ E, 0 ≤ g x)
    (hf2 : IntegrableOn (fun x ↦ f x ^ 2) E m) (hg2 : IntegrableOn (fun x ↦ g x ^ 2) E m)
    (hker : IntegrableOn (fun x ↦ f x * g x * wfrKernel δ (u x) (v x)) E m)
    (hfg : IntegrableOn (fun x ↦ f x * g x) E m) :
    |∫ x in E, f x * g x * wfrKernel δ (u x) (v x) ∂m| ≤
      Real.sqrt (∫ x in E, f x ^ 2 ∂m) * Real.sqrt (∫ x in E, g x ^ 2 ∂m) := by
  calc |∫ x in E, f x * g x * wfrKernel δ (u x) (v x) ∂m|
      ≤ ∫ x in E, |f x * g x * wfrKernel δ (u x) (v x)| ∂m := abs_integral_le_integral_abs
    _ ≤ ∫ x in E, f x * g x ∂m := by
        refine integral_mono_ae hker.abs hfg ?_
        filter_upwards [ae_restrict_mem hEm] with x hx
        rw [abs_mul, abs_mul, abs_of_nonneg (hf x hx), abs_of_nonneg (hg x hx)]
        exact mul_le_of_le_one_right (mul_nonneg (hf x hx) (hg x hx))
          (abs_wfrKernel_le_one δ (u x) (v x))
    _ ≤ Real.sqrt (∫ x in E, f x ^ 2 ∂m) * Real.sqrt (∫ x in E, g x ^ 2 ∂m) :=
        setIntegral_mul_le_sqrt_sq_mul hf2 hg2 hfg

/-- Integrability of `(q₁ x).rad * (q₂ x).rad` for `q₁, q₂ : ConeL2 m`. -/
theorem integrable_rad_mul {M N : Type*} [MeasurableSpace M] {m : Measure M}
    [PseudoMetricSpace N] (q₁ q₂ : ConeL2 (N := N) m) :
    Integrable (fun x ↦ (q₁ x).rad * (q₂ x).rad) m := by
  refine (q₁.integrable_rad_sq.add q₂.integrable_rad_sq).mono'
    ((measurable_rad_comp q₁).mul (measurable_rad_comp q₂)).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (MetricCone.rad_nonneg _) (MetricCone.rad_nonneg _))]
  dsimp only [Pi.add_apply]
  nlinarith [sq_nonneg ((q₁ x).rad - (q₂ x).rad)]

section BoxVolumeHelpers

attribute [local instance] TauCeti.extChartAtMeasurableSpaceE TauCeti.extChartAtBorelSpaceE

/-- Compactness, measurability, and two-sided Riemannian volume bounds for an embedded closed
coordinate box `(extChartAt I α).symm '' closedCoordBox`. -/
theorem measureReal_extChartAt_symm_closedCoordBox_bounds
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [T2Space M] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {α : M} {c : E} {w : Fin (Module.finrank ℝ E) → ℝ}
    (hw : ∀ j, 0 < w j)
    (ht : closedCoordBox (Module.finBasis ℝ E) c w ⊆ interior (extChartAt I α).target)
    {ρ_lo ρ_hi : ℝ} (hρ_lo : 0 ≤ ρ_lo)
    (hρ : ∀ x ∈ (extChartAt I α).symm '' closedCoordBox (Module.finBasis ℝ E) c w,
      ρ_lo ≤ TauCeti.chartVolumeDensity (I := I) α x ∧
        TauCeti.chartVolumeDensity (I := I) α x ≤ ρ_hi) :
    let b₀ := Module.finBasis ℝ E
    let K := closedCoordBox b₀ c w
    let S := (extChartAt I α).symm '' K
    S ⊆ (chartAt H α).source ∧ IsCompact S ∧ MeasurableSet S ∧
      TauCeti.riemannianVolume I M S < (⊤ : ℝ≥0∞) ∧
      0 < (b₀.addHaar K).toReal ∧
      ρ_lo * (b₀.addHaar K).toReal ≤ (TauCeti.riemannianVolume I M).real S ∧
      (TauCeti.riemannianVolume I M).real S ≤ ρ_hi * (b₀.addHaar K).toReal := by
  intro b₀ K S
  have hKt : K ⊆ (extChartAt I α).target := ht.trans interior_subset
  have hS_src : S ⊆ (chartAt H α).source := by
    rw [← extChartAt_source (I := I)]
    rintro _ ⟨p, hp, rfl⟩
    exact (extChartAt I α).map_target (hKt hp)
  have hS_cp : IsCompact S := (isCompact_closedCoordBox b₀ c w).image_of_continuousOn
    ((continuousOn_extChartAt_symm α).mono hKt)
  have hS_meas : MeasurableSet S := hS_cp.measurableSet
  have hS_fin : TauCeti.riemannianVolume I M S < (⊤ : ℝ≥0∞) := hS_cp.measure_lt_top
  have hK_eq : (extChartAt I α) '' S = K := by
    ext p; constructor
    · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩; rwa [(extChartAt I α).right_inv (hKt hq)]
    · intro hp
      exact ⟨(extChartAt I α).symm p, ⟨p, hp, rfl⟩, (extChartAt I α).right_inv (hKt hp)⟩
  have hK_fin : b₀.addHaar K < (⊤ : ℝ≥0∞) :=
    (isCompact_closedCoordBox b₀ c w).measure_lt_top
  have hK_pos : 0 < b₀.addHaar K := by
    rw [addHaar_closedCoordBox, pos_iff_ne_zero, Finset.prod_ne_zero_iff]
    intro j _
    exact (ENNReal.ofReal_pos.2 (by linarith [hw j])).ne'
  have hK_toReal_pos : 0 < (b₀.addHaar K).toReal :=
    ENNReal.toReal_pos hK_pos.ne' hK_fin.ne
  have hmS : TauCeti.riemannianVolume I M S =
      ∫⁻ y in K, ENNReal.ofReal
        (TauCeti.chartVolumeDensity (I := I) α ((extChartAt I α).symm y)) ∂b₀.addHaar := by
    have hset := TauCeti.setLIntegral_riemannianVolume_of_subset (I := I) hS_src hS_meas
      (fun _ ↦ 1)
    rw [setLIntegral_one] at hset
    simpa only [mul_one, hK_eq] using hset
  have hK_meas : MeasurableSet K := (isCompact_closedCoordBox b₀ c w).measurableSet
  have h_lo_e : ENNReal.ofReal ρ_lo * b₀.addHaar K ≤ TauCeti.riemannianVolume I M S := by
    calc ENNReal.ofReal ρ_lo * b₀.addHaar K
        = ∫⁻ _ in K, ENNReal.ofReal ρ_lo ∂b₀.addHaar :=
          (setLIntegral_const K (ENNReal.ofReal ρ_lo)).symm
      _ ≤ TauCeti.riemannianVolume I M S := by
          rw [hmS]
          exact setLIntegral_mono' hK_meas fun y hy ↦
            ENNReal.ofReal_le_ofReal (hρ _ ⟨y, hy, rfl⟩).1
  have h_hi_e : TauCeti.riemannianVolume I M S ≤ ENNReal.ofReal ρ_hi * b₀.addHaar K := by
    calc TauCeti.riemannianVolume I M S
        = ∫⁻ y in K, ENNReal.ofReal
            (TauCeti.chartVolumeDensity (I := I) α ((extChartAt I α).symm y))
            ∂b₀.addHaar := hmS
      _ ≤ ∫⁻ _ in K, ENNReal.ofReal ρ_hi ∂b₀.addHaar :=
          setLIntegral_mono' hK_meas fun y hy ↦
            ENNReal.ofReal_le_ofReal (hρ _ ⟨y, hy, rfl⟩).2
      _ = ENNReal.ofReal ρ_hi * b₀.addHaar K := setLIntegral_const K (ENNReal.ofReal ρ_hi)
  have hρ_hi : 0 ≤ ρ_hi := by
    obtain ⟨x, hx⟩ : S.Nonempty :=
      ⟨(extChartAt I α).symm c, ⟨c, fun j ↦ by simp [(hw j).le], rfl⟩⟩
    exact hρ_lo.trans ((hρ x hx).1.trans (hρ x hx).2)
  refine ⟨hS_src, hS_cp, hS_meas, hS_fin, hK_toReal_pos, ?_, ?_⟩
  · have htr := ENNReal.toReal_mono hS_fin.ne h_lo_e
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hρ_lo] at htr
  · have htr := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hK_fin.ne) h_hi_e
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hρ_hi] at htr

end BoxVolumeHelpers

/-- Step-function `coneL2Dist < wfrDist + ε` witness in the degenerate case where all pieces of
either `q₁` or `q₂` are empty. -/
theorem coneStep_empty_case_lt
    {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {ι : Type*} [Fintype ι] (o : TauCeti.Manifold.Orientation I M ι)
    [PseudoMetricSpace N] [MeasurableSpace N] [BorelSpace N]
    {δ : ℝ} (hδ : 0 < δ) {n₁ n₂ : ℕ}
    {U : Fin n₁ → Set M} {hUm : ∀ i, MeasurableSet (U i)} {hUd : Pairwise (Disjoint on U)}
    {hUfin : ∀ i, TauCeti.riemannianVolume I M (U i) < (⊤ : ℝ≥0∞)}
    {V : Fin n₂ → Set M} {hVm : ∀ j, MeasurableSet (V j)} {hVd : Pairwise (Disjoint on V)}
    {hVfin : ∀ j, TauCeti.riemannianVolume I M (V j) < (⊤ : ℝ≥0∞)}
    {u : Fin n₁ → N} {r₁ : Fin n₁ → ℝ} {hr₁ : ∀ i, 0 < r₁ i}
    {v : Fin n₂ → N} {r₂ : Fin n₂ → ℝ} {hr₂ : ∀ j, 0 < r₂ j}
    (u₀ : N) {ε : ℝ} (hε : 0 < ε)
    (hemp : (∀ i, U i = ∅) ∨ (∀ j, V j = ∅)) :
    let m := TauCeti.riemannianVolume I M
    let q₁ := coneStep m U hUm hUd hUfin u r₁ hr₁
    let q₂ := coneStep m V hVm hVd hVfin v r₂ hr₂
    ∃ (Φ : M ≃ₘ^∞⟮I, I⟯ M) (hΦo : Φ.IsOrientationPreserving o o),
      coneL2Dist δ q₁ (coneAct q₂ (OrientedBiLipDiffeo.ofDiffeomorph Φ hΦo)) <
        wfrDist δ (conePushforwardMeasure q₁ u₀) (conePushforwardMeasure q₂ u₀) + ε := by
  intro m q₁ q₂
  let Φ : M ≃ₘ^∞⟮I, I⟯ M := Diffeomorph.refl I M (⊤ : ℕ∞)
  let hΦo : Φ.IsOrientationPreserving o o :=
    fun x ↦ TauCeti.Manifold.Orientation.isOrientationPreservingAt_id o x
  let γ : OrientedBiLipDiffeo o := OrientedBiLipDiffeo.ofDiffeomorph Φ hΦo
  refine ⟨Φ, hΦo, ?_⟩
  rcases hemp with hU0 | hV0
  · have hq₁ : q₁ = ConeL2.constVertex m := ConeL2.ext fun x ↦ by
      rw [ConeL2.constVertex_apply]
      exact coneStep_apply_of_notMem fun i ↦ by simp [hU0 i]
    have hμ₁ : conePushforwardMeasure q₁ u₀ = 0 := by
      rw [hq₁, conePushforwardMeasure_constVertex]
    have hdist : coneL2Dist δ q₁ (coneAct q₂ γ) =
        wfrDist δ (conePushforwardMeasure q₁ u₀) (conePushforwardMeasure q₂ u₀) := by
      rw [hμ₁, wfrDist_zero_left, abs_of_pos hδ]
      nth_rw 1 [hq₁]
      rw [coneL2Dist_constVertex_left hδ.le]
      have hint : ∫ x, (coneAct q₂ γ x).rad ^ 2 ∂m = ∫ y, (q₂ y).rad ^ 2 ∂m := by
        simp_rw [coneAct_rad_sq]; exact γ.integral_jacobian_mul_comp (fun y ↦ (q₂ y).rad ^ 2)
      have hmass : (conePushforwardMeasure q₂ u₀).real univ = ∫ y, (q₂ y).rad ^ 2 ∂m := by
        rw [conePushforwardMeasure_real_apply q₂ u₀ MeasurableSet.univ, preimage_univ,
          Measure.restrict_univ]
      rw [hint, hmass]
    linarith
  · have hq₂ : q₂ = ConeL2.constVertex m := ConeL2.ext fun x ↦ by
      rw [ConeL2.constVertex_apply]
      exact coneStep_apply_of_notMem fun j ↦ by simp [hV0 j]
    have hμ₂ : conePushforwardMeasure q₂ u₀ = 0 := by
      rw [hq₂, conePushforwardMeasure_constVertex]
    have hdist : coneL2Dist δ q₁ (coneAct q₂ γ) =
        wfrDist δ (conePushforwardMeasure q₁ u₀) (conePushforwardMeasure q₂ u₀) := by
      rw [hμ₂, wfrDist_zero_right, abs_of_pos hδ]
      nth_rw 1 [hq₂]
      rw [coneAct_constVertex, coneL2Dist_constVertex_right hδ.le]
      have hmass : (conePushforwardMeasure q₁ u₀).real univ = ∫ x, (q₁ x).rad ^ 2 ∂m := by
        rw [conePushforwardMeasure_real_apply q₁ u₀ MeasurableSet.univ, preimage_univ,
          Measure.restrict_univ]
      rw [hmass]
    linarith

/-- Strictly positive discrete semi-coupling weights approximating `wfrDist δ` of two finite Dirac
combinations within `ε₁` in the squared metric. -/
theorem exists_strict_discrete_weights_wfrDist_sq_add_gt
    {N : Type*} [PseudoMetricSpace N] [MeasurableSpace N]
    [MeasurableSingletonClass N] (δ : ℝ) {n₁ n₂ : ℕ}
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (u : Fin n₁ → N) (v : Fin n₂ → N)
    {a : Fin n₁ → ℝ} (ha : ∀ i, 0 < a i) {b : Fin n₂ → ℝ} (hb : ∀ j, 0 < b j)
    {ε₁ : ℝ} (hε₁ : 0 < ε₁) :
    ∃ A B : Fin n₁ → Fin n₂ → ℝ,
      (∀ i j, 0 < A i j ∧ 0 < B i j) ∧
      (∀ i, ∑ j, A i j < a i) ∧
      (∀ j, ∑ i, B i j < b j) ∧
      4 * δ ^ 2 * (∑ i, a i + ∑ j, b j -
        2 * ∑ i, ∑ j, Real.sqrt (A i j) * Real.sqrt (B i j) * wfrKernel δ (u i) (v j)) <
          wfrDist δ
            (∑ i : Fin n₁, ENNReal.ofReal (a i) • Measure.dirac (u i))
            (∑ j : Fin n₂, ENNReal.ofReal (b j) • Measure.dirac (v j)) ^ 2 + ε₁ := by
  classical
  let s₁ : Finset N := Finset.univ.image u
  let s₂ : Finset N := Finset.univ.image v
  let aBar : N → ℝ := fun x ↦ ∑ i ∈ Finset.univ.filter (fun i ↦ u i = x), a i
  let bBar : N → ℝ := fun y ↦ ∑ j ∈ Finset.univ.filter (fun j ↦ v j = y), b j
  have haBar_pos : ∀ x ∈ s₁, 0 < aBar x := fun x hx ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hx
    exact Finset.sum_pos' (fun k _ ↦ (ha k).le)
      ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, rfl⟩, ha i⟩
  have hbBar_pos : ∀ y ∈ s₂, 0 < bBar y := fun y hy ↦ by
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hy
    exact Finset.sum_pos' (fun k _ ↦ (hb k).le)
      ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ j, rfl⟩, hb j⟩
  have hμ₁_eq : ∑ i : Fin n₁, ENNReal.ofReal (a i) • Measure.dirac (u i) =
      ∑ x ∈ s₁, ENNReal.ofReal (aBar x) • Measure.dirac x := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := s₁) (g := u)
      (fun i _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ i))]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hrep : ∑ i ∈ Finset.univ with u i = x, ENNReal.ofReal (a i) • Measure.dirac (u i) =
        ∑ i ∈ Finset.univ with u i = x, ENNReal.ofReal (a i) • Measure.dirac x :=
      Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.1 hi).2]
    rw [hrep, ← Finset.sum_smul, ← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ (ha i).le]
  have hμ₂_eq : ∑ j : Fin n₂, ENNReal.ofReal (b j) • Measure.dirac (v j) =
      ∑ y ∈ s₂, ENNReal.ofReal (bBar y) • Measure.dirac y := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := s₂) (g := v)
      (fun j _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ j))]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hrep : ∑ j ∈ Finset.univ with v j = y, ENNReal.ofReal (b j) • Measure.dirac (v j) =
        ∑ j ∈ Finset.univ with v j = y, ENNReal.ofReal (b j) • Measure.dirac y :=
      Finset.sum_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.1 hj).2]
    rw [hrep, ← Finset.sum_smul, ← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ (hb j).le]
  obtain ⟨Abar, Bbar, hAB_nn, hrow_bar, hcol_bar, hlt_bar⟩ :=
    exists_discrete_weights_wfrDist_sq_add_gt δ (s := s₁) (t := s₂) (u := id) (v := id)
      (Set.injOn_id (s₁ : Set N)) (Set.injOn_id (s₂ : Set N))
      (fun x hx ↦ (haBar_pos x hx).le) (fun y hy ↦ (hbBar_pos y hy).le) hε₁
  dsimp only [id_eq] at hlt_bar
  rw [← hμ₁_eq, ← hμ₂_eq] at hlt_bar
  let A₀ : Fin n₁ → Fin n₂ → ℝ := fun i j ↦
    (a i / aBar (u i)) * (b j / bBar (v j)) * Abar (u i) (v j)
  let B₀ : Fin n₁ → Fin n₂ → ℝ := fun i j ↦
    (a i / aBar (u i)) * (b j / bBar (v j)) * Bbar (u i) (v j)
  have hu_mem (i : Fin n₁) : u i ∈ s₁ := Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have hv_mem (j : Fin n₂) : v j ∈ s₂ := Finset.mem_image_of_mem _ (Finset.mem_univ j)
  have hA₀_nn (i : Fin n₁) (j : Fin n₂) : 0 ≤ A₀ i j :=
    mul_nonneg (mul_nonneg (div_nonneg (ha i).le (haBar_pos _ (hu_mem i)).le)
      (div_nonneg (hb j).le (hbBar_pos _ (hv_mem j)).le))
      (hAB_nn _ (hu_mem i) _ (hv_mem j)).1
  have hB₀_nn (i : Fin n₁) (j : Fin n₂) : 0 ≤ B₀ i j :=
    mul_nonneg (mul_nonneg (div_nonneg (ha i).le (haBar_pos _ (hu_mem i)).le)
      (div_nonneg (hb j).le (hbBar_pos _ (hv_mem j)).le))
      (hAB_nn _ (hu_mem i) _ (hv_mem j)).2
  have hsum_bBar (y : N) (hy : y ∈ s₂) :
      ∑ j ∈ Finset.univ.filter (fun j : Fin n₂ ↦ v j = y), b j / bBar y = 1 := by
    rw [← Finset.sum_div, div_self (hbBar_pos y hy).ne']
  have hsum_aBar (x : N) (hx : x ∈ s₁) :
      ∑ i ∈ Finset.univ.filter (fun i : Fin n₁ ↦ u i = x), a i / aBar x = 1 := by
    rw [← Finset.sum_div, div_self (haBar_pos x hx).ne']
  have hrow₀ (i : Fin n₁) : ∑ j, A₀ i j ≤ a i := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := s₂) (g := v)
      (fun j _ ↦ hv_mem j)]
    have hsplit : ∑ y ∈ s₂, ∑ j ∈ Finset.univ with v j = y, A₀ i j =
        (a i / aBar (u i)) * ∑ y ∈ s₂, Abar (u i) y := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y hy ↦ ?_
      have hterm : ∑ j ∈ Finset.univ with v j = y, A₀ i j =
          (a i / aBar (u i)) * ((∑ j ∈ Finset.univ with v j = y, b j / bBar y) *
            Abar (u i) y) := by
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjy : v j = y := (Finset.mem_filter.1 hj).2
        simp [A₀, hjy]; ring
      rw [hterm, hsum_bBar y hy, one_mul]
    rw [hsplit]
    calc (a i / aBar (u i)) * ∑ y ∈ s₂, Abar (u i) y
        ≤ (a i / aBar (u i)) * aBar (u i) :=
          mul_le_mul_of_nonneg_left (hrow_bar _ (hu_mem i))
            (div_nonneg (ha i).le (haBar_pos _ (hu_mem i)).le)
      _ = a i := div_mul_cancel₀ _ (haBar_pos _ (hu_mem i)).ne'
  have hcol₀ (j : Fin n₂) : ∑ i, B₀ i j ≤ b j := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := s₁) (g := u)
      (fun i _ ↦ hu_mem i)]
    have hsplit : ∑ x ∈ s₁, ∑ i ∈ Finset.univ with u i = x, B₀ i j =
        (b j / bBar (v j)) * ∑ x ∈ s₁, Bbar x (v j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hterm : ∑ i ∈ Finset.univ with u i = x, B₀ i j =
          (b j / bBar (v j)) * ((∑ i ∈ Finset.univ with u i = x, a i / aBar x) *
            Bbar x (v j)) := by
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hix : u i = x := (Finset.mem_filter.1 hi).2
        simp [B₀, hix]; ring
      rw [hterm, hsum_aBar x hx, one_mul]
    rw [hsplit]
    calc (b j / bBar (v j)) * ∑ x ∈ s₁, Bbar x (v j)
        ≤ (b j / bBar (v j)) * bBar (v j) :=
          mul_le_mul_of_nonneg_left (hcol_bar _ (hv_mem j))
            (div_nonneg (hb j).le (hbBar_pos _ (hv_mem j)).le)
      _ = b j := div_mul_cancel₀ _ (hbBar_pos _ (hv_mem j)).ne'
  have ha_eq : ∑ i, a i = ∑ x ∈ s₁, aBar x := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := s₁) (g := u)
      (fun i _ ↦ hu_mem i)]
  have hb_eq : ∑ j, b j = ∑ y ∈ s₂, bBar y := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := s₂) (g := v)
      (fun j _ ↦ hv_mem j)]
  have hcross_eq :
      ∑ i, ∑ j, Real.sqrt (A₀ i j) * Real.sqrt (B₀ i j) * wfrKernel δ (u i) (v j) =
        ∑ x ∈ s₁, ∑ y ∈ s₂,
          Real.sqrt (Abar x y) * Real.sqrt (Bbar x y) * wfrKernel δ x y := by
    have hpt (i : Fin n₁) (j : Fin n₂) :
        Real.sqrt (A₀ i j) * Real.sqrt (B₀ i j) =
          (a i / aBar (u i)) * (b j / bBar (v j)) *
            (Real.sqrt (Abar (u i) (v j)) * Real.sqrt (Bbar (u i) (v j))) := by
      have hc : 0 ≤ (a i / aBar (u i)) * (b j / bBar (v j)) :=
        mul_nonneg (div_nonneg (ha i).le (haBar_pos _ (hu_mem i)).le)
          (div_nonneg (hb j).le (hbBar_pos _ (hv_mem j)).le)
      rw [show A₀ i j = ((a i / aBar (u i)) * (b j / bBar (v j))) * Abar (u i) (v j) from rfl,
        show B₀ i j = ((a i / aBar (u i)) * (b j / bBar (v j))) * Bbar (u i) (v j) from rfl,
        Real.sqrt_mul hc, Real.sqrt_mul hc]
      calc Real.sqrt ((a i / aBar (u i)) * (b j / bBar (v j))) * Real.sqrt (Abar (u i) (v j)) *
            (Real.sqrt ((a i / aBar (u i)) * (b j / bBar (v j))) * Real.sqrt (Bbar (u i) (v j)))
          = (Real.sqrt ((a i / aBar (u i)) * (b j / bBar (v j))) *
              Real.sqrt ((a i / aBar (u i)) * (b j / bBar (v j)))) *
              (Real.sqrt (Abar (u i) (v j)) * Real.sqrt (Bbar (u i) (v j))) := by ring
        _ = (a i / aBar (u i)) * (b j / bBar (v j)) *
              (Real.sqrt (Abar (u i) (v j)) * Real.sqrt (Bbar (u i) (v j))) := by
            rw [Real.mul_self_sqrt hc]
    simp_rw [hpt]
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := s₁) (g := u)
      (fun i _ ↦ hu_mem i)]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hinner (i : Fin n₁) (hi : i ∈ Finset.univ.filter (fun i ↦ u i = x)) :
        ∑ j : Fin n₂, (a i / aBar (u i)) * (b j / bBar (v j)) *
            (Real.sqrt (Abar (u i) (v j)) * Real.sqrt (Bbar (u i) (v j))) *
            wfrKernel δ (u i) (v j) =
          (a i / aBar x) * ∑ y ∈ s₂,
            Real.sqrt (Abar x y) * Real.sqrt (Bbar x y) * wfrKernel δ x y := by
      have hix : u i = x := (Finset.mem_filter.1 hi).2
      rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := s₂) (g := v)
        (fun j _ ↦ hv_mem j), Finset.mul_sum]
      refine Finset.sum_congr rfl fun y hy ↦ ?_
      have hpart : ∑ j ∈ Finset.univ with v j = y, (a i / aBar (u i)) * (b j / bBar (v j)) *
            (Real.sqrt (Abar (u i) (v j)) * Real.sqrt (Bbar (u i) (v j))) *
            wfrKernel δ (u i) (v j) =
          (a i / aBar x) * (∑ j ∈ Finset.univ with v j = y, b j / bBar y) *
            (Real.sqrt (Abar x y) * Real.sqrt (Bbar x y) * wfrKernel δ x y) := by
        rw [Finset.mul_sum (a := a i / aBar x), Finset.sum_mul]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjy : v j = y := (Finset.mem_filter.1 hj).2
        simp [hix, hjy]; ring
      rw [hpart, hsum_bBar y hy, mul_one, mul_assoc]
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_mul, hsum_aBar x hx, one_mul]
  let F : ℝ → ℝ := fun θ ↦
    4 * δ ^ 2 * (∑ i, a i + ∑ j, b j -
      2 * ∑ i, ∑ j, Real.sqrt ((1 - θ) * A₀ i j + (θ / 2) * (a i / n₂)) *
        Real.sqrt ((1 - θ) * B₀ i j + (θ / 2) * (b j / n₁)) * wfrKernel δ (u i) (v j))
  have hF_cont : Continuous F := by fun_prop
  have hF0 : F 0 < wfrDist δ
      (∑ i : Fin n₁, ENNReal.ofReal (a i) • Measure.dirac (u i))
      (∑ j : Fin n₂, ENNReal.ofReal (b j) • Measure.dirac (v j)) ^ 2 + ε₁ := by
    simpa [F, ha_eq, hb_eq, hcross_eq] using hlt_bar
  obtain ⟨δθ, hδθ, hball⟩ := Metric.continuousAt_iff.1 (hF_cont.continuousAt (x := 0)) _
    (sub_pos.2 hF0)
  let θ : ℝ := min (1 / 2) (δθ / 2)
  have hθ0 : 0 < θ := lt_min (by norm_num) (half_pos hδθ)
  have hθ1 : θ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hFθ : F θ < wfrDist δ
      (∑ i : Fin n₁, ENNReal.ofReal (a i) • Measure.dirac (u i))
      (∑ j : Fin n₂, ENNReal.ofReal (b j) • Measure.dirac (v j)) ^ 2 + ε₁ := by
    have h1 := hball (show dist θ 0 < δθ by
      rw [Real.dist_eq, sub_zero, abs_of_pos hθ0]
      exact (min_le_right _ _).trans_lt (half_lt_self hδθ))
    rw [Real.dist_eq] at h1
    linarith [(abs_lt.1 h1).2]
  let A : Fin n₁ → Fin n₂ → ℝ := fun i j ↦ (1 - θ) * A₀ i j + (θ / 2) * (a i / n₂)
  let B : Fin n₁ → Fin n₂ → ℝ := fun i j ↦ (1 - θ) * B₀ i j + (θ / 2) * (b j / n₁)
  refine ⟨A, B, fun i j ↦ ⟨?_, ?_⟩, fun i ↦ ?_, fun j ↦ ?_, hFθ⟩
  · have h1 : 0 ≤ (1 - θ) * A₀ i j := mul_nonneg (sub_pos.2 hθ1).le (hA₀_nn i j)
    have h2 : 0 < (θ / 2) * (a i / n₂) :=
      mul_pos (half_pos hθ0) (div_pos (ha i) (Nat.cast_pos.2 hn₂))
    exact add_pos_of_nonneg_of_pos h1 h2
  · have h1 : 0 ≤ (1 - θ) * B₀ i j := mul_nonneg (sub_pos.2 hθ1).le (hB₀_nn i j)
    have h2 : 0 < (θ / 2) * (b j / n₁) :=
      mul_pos (half_pos hθ0) (div_pos (hb j) (Nat.cast_pos.2 hn₁))
    exact add_pos_of_nonneg_of_pos h1 h2
  · calc ∑ j, A i j
        = (1 - θ) * ∑ j, A₀ i j + (θ / 2) * (∑ _j : Fin n₂, (a i / n₂)) := by
          simp only [A, Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ (1 - θ) * a i + (θ / 2) * a i := by
          have hsum_c : ∑ _j : Fin n₂, (a i / n₂) = a i := by
            simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
            exact mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hn₂.ne')
          rw [hsum_c]
          exact add_le_add (mul_le_mul_of_nonneg_left (hrow₀ i) (sub_pos.2 hθ1).le) le_rfl
      _ < a i := by nlinarith [ha i]
  · calc ∑ i, B i j
        = (1 - θ) * ∑ i, B₀ i j + (θ / 2) * (∑ _i : Fin n₁, (b j / n₁)) := by
          simp only [B, Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ (1 - θ) * b j + (θ / 2) * b j := by
          have hsum_c : ∑ _i : Fin n₁, (b j / n₁) = b j := by
            simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
            exact mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hn₁.ne')
          rw [hsum_c]
          exact add_le_add (mul_le_mul_of_nonneg_left (hcol₀ j) (sub_pos.2 hθ1).le) le_rfl
      _ < b j := by nlinarith [hb j]

/-- Partition a coordinate box into `Fintype`-indexed disjoint sub-boxes with prescribed relative
volumes `(1 - δ_gap) * p x`. -/
theorem coordBox_slice_fintype
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {d : ℕ} (hd : 0 < d)
    (b : Module.Basis (Fin d) ℝ E) (c : E) (w : Fin d → ℝ) (hw : ∀ j, 0 < w j)
    {κ : Type*} [Fintype κ] (p : κ → ℝ) (hp : ∀ x, 0 < p x) (hp_sum : ∑ x, p x = 1)
    {δ_gap : ℝ} (hδ0 : 0 < δ_gap) (hδ1 : δ_gap < 1) :
    ∃ (c' : κ → E) (w' : κ → (Fin d → ℝ)),
      (∀ x j, 0 < w' x j) ∧
      (∀ x, closedCoordBox b (c' x) (w' x) ⊆ closedCoordBox b c w) ∧
      Pairwise (Disjoint on fun x ↦ closedCoordBox b (c' x) (w' x)) ∧
      (∀ x, (∏ j, w' x j) = (1 - δ_gap) * p x * ∏ j, w j) ∧
      (∀ x, b.addHaar (closedCoordBox b (c' x) (w' x)) =
        ENNReal.ofReal ((1 - δ_gap) * p x) * b.addHaar (closedCoordBox b c w)) := by
  let e := Fintype.equivFin κ
  obtain ⟨c₀, w₀, hw₀, hsub₀, hdisj₀, hprod₀, hhaar₀⟩ :=
    coordBox_slice_coordZero hd b c w hw (fun i ↦ p (e.symm i))
      (fun i ↦ hp _) ((e.symm.sum_comp p).trans hp_sum) hδ0 hδ1
  refine ⟨fun x ↦ c₀ (e x), fun x ↦ w₀ (e x), fun x j ↦ hw₀ (e x) j,
    fun x ↦ hsub₀ (e x), fun x y hxy ↦ hdisj₀ (e.injective.ne hxy),
    fun x ↦ ?_, fun x ↦ ?_⟩
  · simpa using hprod₀ (e x)
  · simpa using hhaar₀ (e x)

section
attribute [local instance] TauCeti.extChartAtMeasurableSpaceE TauCeti.extChartAtBorelSpaceE

/-- Two-sided Riemannian volume bounds for a sub-box
`closedCoordBox b₀ c w ⊆ closedCoordBox b₀ c₀ w₀` in terms of its Haar volume ratio `rvol`. -/
theorem closedCoordBox_subset_ball_bounds
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [T2Space M] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {α : M} {c₀ c : E} {w₀ w : Fin (Module.finrank ℝ E) → ℝ}
    (hw₀ : ∀ j, 0 < w₀ j) (hw : ∀ j, 0 < w j)
    (ht₀ : closedCoordBox (Module.finBasis ℝ E) c₀ w₀ ⊆ interior (extChartAt I α).target)
    (hsub : closedCoordBox (Module.finBasis ℝ E) c w ⊆
      closedCoordBox (Module.finBasis ℝ E) c₀ w₀)
    {ρ₀ η : ℝ} (hρ₀ : 0 < ρ₀) (hη : 0 < η)
    (hρ : ∀ x ∈ (extChartAt I α).symm '' closedCoordBox (Module.finBasis ℝ E) c₀ w₀,
      ρ₀ ≤ TauCeti.chartVolumeDensity (I := I) α x ∧
        TauCeti.chartVolumeDensity (I := I) α x ≤ (1 + η) * ρ₀)
    {rvol : ℝ} (hlam : 0 < rvol)
    (hhaar : (Module.finBasis ℝ E).addHaar (closedCoordBox (Module.finBasis ℝ E) c w) =
      ENNReal.ofReal rvol *
        (Module.finBasis ℝ E).addHaar (closedCoordBox (Module.finBasis ℝ E) c₀ w₀)) :
    let b₀ := Module.finBasis ℝ E
    let S₀ := (extChartAt I α).symm '' closedCoordBox b₀ c₀ w₀
    let S := (extChartAt I α).symm '' closedCoordBox b₀ c w
    (1 + η)⁻¹ * rvol * (TauCeti.riemannianVolume I M).real S₀ ≤
        (TauCeti.riemannianVolume I M).real S ∧
      (TauCeti.riemannianVolume I M).real S ≤
        (1 + η) * rvol * (TauCeti.riemannianVolume I M).real S₀ ∧
      0 < (TauCeti.riemannianVolume I M).real S := by
  intro b₀ S₀ S
  have hρ_sub : ∀ x ∈ S, ρ₀ ≤ TauCeti.chartVolumeDensity (I := I) α x ∧
      TauCeti.chartVolumeDensity (I := I) α x ≤ (1 + η) * ρ₀ :=
    fun x ⟨p, hp, hpx⟩ ↦ hρ x ⟨p, hsub hp, hpx⟩
  obtain ⟨_, _, _, hS₀_fin, hH₀_pos, hS₀_lo, hS₀_hi⟩ :=
    measureReal_extChartAt_symm_closedCoordBox_bounds hw₀ ht₀ hρ₀.le hρ
  obtain ⟨_, _, _, hS_fin, hH_pos, hS_lo, hS_hi⟩ :=
    measureReal_extChartAt_symm_closedCoordBox_bounds hw
      (hsub.trans ht₀) hρ₀.le hρ_sub
  have hH_fin : b₀.addHaar (closedCoordBox b₀ c₀ w₀) < ⊤ :=
    (isCompact_closedCoordBox b₀ c₀ w₀).measure_lt_top
  have hH_eq : (b₀.addHaar (closedCoordBox b₀ c w)).toReal =
      rvol * (b₀.addHaar (closedCoordBox b₀ c₀ w₀)).toReal := by
    rw [hhaar, ENNReal.toReal_mul, ENNReal.toReal_ofReal hlam.le]
  have hS_pos : 0 < (TauCeti.riemannianVolume I M).real S :=
    lt_of_lt_of_le (mul_pos hρ₀ hH_pos) hS_lo
  refine ⟨?_, ?_, hS_pos⟩
  · have h1 : (TauCeti.riemannianVolume I M).real S₀ / ((1 + η) * ρ₀) ≤
        (b₀.addHaar (closedCoordBox b₀ c₀ w₀)).toReal :=
      (div_le_iff₀ (mul_pos (by linarith) hρ₀)).2 (by linarith [hS₀_hi])
    have h2 : (1 + η)⁻¹ * rvol * (TauCeti.riemannianVolume I M).real S₀ =
        ρ₀ * (rvol * ((TauCeti.riemannianVolume I M).real S₀ / ((1 + η) * ρ₀))) := by
      field_simp [hρ₀.ne', (show 1 + η ≠ 0 by linarith)]
    calc (1 + η)⁻¹ * rvol * (TauCeti.riemannianVolume I M).real S₀
        = ρ₀ * (rvol * ((TauCeti.riemannianVolume I M).real S₀ / ((1 + η) * ρ₀))) := h2
      _ ≤ ρ₀ * (rvol * (b₀.addHaar (closedCoordBox b₀ c₀ w₀)).toReal) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hlam.le) hρ₀.le
      _ = ρ₀ * (b₀.addHaar (closedCoordBox b₀ c w)).toReal := by rw [hH_eq]
      _ ≤ (TauCeti.riemannianVolume I M).real S := hS_lo
  · have h1 : (b₀.addHaar (closedCoordBox b₀ c₀ w₀)).toReal ≤
        (TauCeti.riemannianVolume I M).real S₀ / ρ₀ :=
      (le_div_iff₀ hρ₀).2 (by linarith [hS₀_lo])
    have h2 : (1 + η) * ρ₀ * (rvol * ((TauCeti.riemannianVolume I M).real S₀ / ρ₀)) =
        (1 + η) * rvol * (TauCeti.riemannianVolume I M).real S₀ := by
      field_simp [hρ₀.ne']
    calc (TauCeti.riemannianVolume I M).real S
        ≤ ((1 + η) * ρ₀) * (b₀.addHaar (closedCoordBox b₀ c w)).toReal := hS_hi
      _ = (1 + η) * ρ₀ * (rvol * (b₀.addHaar (closedCoordBox b₀ c₀ w₀)).toReal) := by
          rw [hH_eq]
      _ ≤ (1 + η) * ρ₀ * (rvol * ((TauCeti.riemannianVolume I M).real S₀ / ρ₀)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hlam.le) (by positivity)
      _ = (1 + η) * rvol * (TauCeti.riemannianVolume I M).real S₀ := h2

/-- Lower and upper bounds on `∫ x in S, √(γ.jacobian x) ∂m` in terms of `√(m.real S * m.real T)`
for a box-matching diffeomorphism `Φ` with prescribed chart Jacobian. -/
theorem setIntegral_sqrt_jacobian_bounds
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {ι : Type*} [Fintype ι] {o : TauCeti.Manifold.Orientation I M ι}
    {Φ : M ≃ₘ^∞⟮I, I⟯ M} {hΦo : Φ.IsOrientationPreserving o o}
    {α_S α_T : M} {c_S c_T : E} {w_S w_T : Fin (Module.finrank ℝ E) → ℝ}
    (hwS : ∀ j, 0 < w_S j) (hwT : ∀ j, 0 < w_T j)
    (htS : closedCoordBox (Module.finBasis ℝ E) c_S w_S ⊆ interior (extChartAt I α_S).target)
    (htT : closedCoordBox (Module.finBasis ℝ E) c_T w_T ⊆ interior (extChartAt I α_T).target)
    {ρS ρT η : ℝ} (hρS : 0 < ρS) (hρT : 0 < ρT) (hη : 0 < η)
    (hρS_bd : ∀ x ∈ (extChartAt I α_S).symm '' closedCoordBox (Module.finBasis ℝ E) c_S w_S,
      ρS ≤ TauCeti.chartVolumeDensity (I := I) α_S x ∧
        TauCeti.chartVolumeDensity (I := I) α_S x ≤ (1 + η) * ρS)
    (hρT_bd : ∀ y ∈ (extChartAt I α_T).symm '' closedCoordBox (Module.finBasis ℝ E) c_T w_T,
      ρT ≤ TauCeti.chartVolumeDensity (I := I) α_T y ∧
        TauCeti.chartVolumeDensity (I := I) α_T y ≤ (1 + η) * ρT)
    (hmap : Φ '' ((extChartAt I α_S).symm '' closedCoordBox (Module.finBasis ℝ E) c_S w_S) =
      (extChartAt I α_T).symm '' closedCoordBox (Module.finBasis ℝ E) c_T w_T)
    (hjac : ∀ x ∈ (extChartAt I α_S).symm '' closedCoordBox (Module.finBasis ℝ E) c_S w_S,
      (OrientedBiLipDiffeo.ofDiffeomorph Φ hΦo).jacobian x =
        ((∏ j, w_T j) / (∏ j, w_S j)) *
          (TauCeti.chartVolumeDensity (I := I) α_T (Φ x) /
            TauCeti.chartVolumeDensity (I := I) α_S x)) :
    let m := TauCeti.riemannianVolume I M
    let S := (extChartAt I α_S).symm '' closedCoordBox (Module.finBasis ℝ E) c_S w_S
    let T := (extChartAt I α_T).symm '' closedCoordBox (Module.finBasis ℝ E) c_T w_T
    (1 + η)⁻¹ * Real.sqrt (m.real S * m.real T) ≤
        ∫ x in S, Real.sqrt ((OrientedBiLipDiffeo.ofDiffeomorph Φ hΦo).jacobian x) ∂m ∧
      ∫ x in S, Real.sqrt ((OrientedBiLipDiffeo.ofDiffeomorph Φ hΦo).jacobian x) ∂m ≤
        (1 + η) * Real.sqrt (m.real S * m.real T) := by
  intro m S T
  let b₀ := Module.finBasis ℝ E
  let γ := OrientedBiLipDiffeo.ofDiffeomorph Φ hΦo
  obtain ⟨_, _, hSm, hSfin, hHS_pos, hS_lo, hS_hi⟩ :=
    measureReal_extChartAt_symm_closedCoordBox_bounds hwS htS hρS.le hρS_bd
  obtain ⟨_, _, hTm, hTfin, hHT_pos, hT_lo, hT_hi⟩ :=
    measureReal_extChartAt_symm_closedCoordBox_bounds hwT htT hρT.le hρT_bd
  have hS_pos : 0 < m.real S := lt_of_lt_of_le (mul_pos hρS hHS_pos) hS_lo
  have hT_pos : 0 < m.real T := lt_of_lt_of_le (mul_pos hρT hHT_pos) hT_lo
  have hprod_eq : (b₀.addHaar (closedCoordBox b₀ c_T w_T)).toReal /
      (b₀.addHaar (closedCoordBox b₀ c_S w_S)).toReal = (∏ j, w_T j) / (∏ j, w_S j) := by
    have hha : ∀ (c : E) (w : Fin (Module.finrank ℝ E) → ℝ), (∀ j, 0 < w j) →
        (b₀.addHaar (closedCoordBox b₀ c w)).toReal =
          (2 : ℝ) ^ (Module.finrank ℝ E) * ∏ j, w j := fun c w hw ↦ by
      rw [addHaar_closedCoordBox,
        ← ENNReal.ofReal_prod_of_nonneg (fun j _ ↦ by linarith [hw j]),
        ENNReal.toReal_ofReal (Finset.prod_nonneg fun j _ ↦ by linarith [hw j]),
        Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
    rw [hha c_T w_T hwT, hha c_S w_S hwS]
    field_simp [show (2 : ℝ) ^ Module.finrank ℝ E ≠ 0 by positivity]
  have hjac_bd : ∀ x ∈ S, (1 + η)⁻¹ ^ 2 * (m.real T / m.real S) ≤ γ.jacobian x ∧
      γ.jacobian x ≤ (1 + η) ^ 2 * (m.real T / m.real S) := fun x hx ↦ by
    have hΦx : Φ x ∈ T := by
      have hmem : Φ x ∈ Φ '' ((extChartAt I α_S).symm '' closedCoordBox b₀ c_S w_S) :=
        ⟨x, hx, rfl⟩
      rwa [hmap] at hmem
    have hρSx := hρS_bd x hx
    have hρTx := hρT_bd (Φ x) hΦx
    have h_ratio_lo : (ρT / ((1 + η) * ρS)) ≤
        TauCeti.chartVolumeDensity (I := I) α_T (Φ x) /
          TauCeti.chartVolumeDensity (I := I) α_S x :=
      div_le_div₀ (hρT.le.trans hρTx.1) hρTx.1 (hρS.trans_le hρSx.1) hρSx.2
    have h_ratio_hi : TauCeti.chartVolumeDensity (I := I) α_T (Φ x) /
          TauCeti.chartVolumeDensity (I := I) α_S x ≤
        ((1 + η) * ρT / ρS) :=
      div_le_div₀ (by positivity) hρTx.2 hρS hρSx.1
    have h_prod_pos : 0 < (∏ j, w_T j) / (∏ j, w_S j) :=
      div_pos (Finset.prod_pos fun j _ ↦ hwT j) (Finset.prod_pos fun j _ ↦ hwS j)
    rw [hjac x hx, ← hprod_eq]
    constructor
    · calc (1 + η)⁻¹ ^ 2 * (m.real T / m.real S)
          ≤ (1 + η)⁻¹ ^ 2 *
              (((1 + η) * ρT * (b₀.addHaar (closedCoordBox b₀ c_T w_T)).toReal) /
                (ρS * (b₀.addHaar (closedCoordBox b₀ c_S w_S)).toReal)) := by
            gcongr
        _ = ((b₀.addHaar (closedCoordBox b₀ c_T w_T)).toReal /
              (b₀.addHaar (closedCoordBox b₀ c_S w_S)).toReal) * (ρT / ((1 + η) * ρS)) := by
            field_simp [hρS.ne', (show 1 + η ≠ 0 by linarith), hHS_pos.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_left h_ratio_lo (hprod_eq ▸ h_prod_pos.le)
    · calc ((b₀.addHaar (closedCoordBox b₀ c_T w_T)).toReal /
              (b₀.addHaar (closedCoordBox b₀ c_S w_S)).toReal) *
            (TauCeti.chartVolumeDensity (I := I) α_T (Φ x) /
              TauCeti.chartVolumeDensity (I := I) α_S x)
          ≤ ((b₀.addHaar (closedCoordBox b₀ c_T w_T)).toReal /
              (b₀.addHaar (closedCoordBox b₀ c_S w_S)).toReal) * ((1 + η) * ρT / ρS) :=
            mul_le_mul_of_nonneg_left h_ratio_hi (hprod_eq ▸ h_prod_pos.le)
        _ = (1 + η) ^ 2 *
              ((ρT * (b₀.addHaar (closedCoordBox b₀ c_T w_T)).toReal) /
                ((1 + η) * ρS * (b₀.addHaar (closedCoordBox b₀ c_S w_S)).toReal)) := by
            field_simp [hρS.ne', (show 1 + η ≠ 0 by linarith), hHS_pos.ne']
        _ ≤ (1 + η) ^ 2 * (m.real T / m.real S) := by gcongr
  have hsqrt_bd : ∀ x ∈ S, (1 + η)⁻¹ * Real.sqrt (m.real T / m.real S) ≤
      Real.sqrt (γ.jacobian x) ∧
      Real.sqrt (γ.jacobian x) ≤ (1 + η) * Real.sqrt (m.real T / m.real S) := fun x hx ↦ by
    have h1 := hjac_bd x hx
    have hlo : (1 + η)⁻¹ * Real.sqrt (m.real T / m.real S) =
        Real.sqrt ((1 + η)⁻¹ ^ 2 * (m.real T / m.real S)) := by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    have hhi : (1 + η) * Real.sqrt (m.real T / m.real S) =
        Real.sqrt ((1 + η) ^ 2 * (m.real T / m.real S)) := by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]
    rw [hlo, hhi]
    exact ⟨Real.sqrt_le_sqrt h1.1, Real.sqrt_le_sqrt h1.2⟩
  let M_hi : ℝ := (1 + η) * Real.sqrt (m.real T / m.real S)
  let M_lo : ℝ := (1 + η)⁻¹ * Real.sqrt (m.real T / m.real S)
  have hint_j : IntegrableOn (fun x ↦ Real.sqrt (γ.jacobian x)) S m := by
    refine Measure.integrableOn_of_bounded hSfin.ne
      (γ.measurable_jacobian.sqrt.aestronglyMeasurable) (M := M_hi) ?_
    refine (ae_restrict_iff' hSm).2 (Eventually.of_forall fun x hx ↦ ?_)
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact (hsqrt_bd x hx).2
  have hint_lo : IntegrableOn (fun _ ↦ M_lo) S m := integrableOn_const (hs := hSfin.ne)
  have hint_hi : IntegrableOn (fun _ ↦ M_hi) S m := integrableOn_const (hs := hSfin.ne)
  have h_mul_eq : Real.sqrt (m.real T / m.real S) * m.real S = Real.sqrt (m.real S * m.real T) := by
    rw [Real.sqrt_div hT_pos.le]
    calc Real.sqrt (m.real T) / Real.sqrt (m.real S) * m.real S
        = Real.sqrt (m.real T) / Real.sqrt (m.real S) *
            (Real.sqrt (m.real S) * Real.sqrt (m.real S)) := by rw [Real.mul_self_sqrt hS_pos.le]
      _ = Real.sqrt (m.real S) * Real.sqrt (m.real T) := by
          field_simp [(Real.sqrt_pos.2 hS_pos).ne']
      _ = Real.sqrt (m.real S * m.real T) := (Real.sqrt_mul hS_pos.le (m.real T)).symm
  have hlo_int : (1 + η)⁻¹ * Real.sqrt (m.real S * m.real T) ≤
      ∫ x in S, Real.sqrt (γ.jacobian x) ∂m := by
    calc (1 + η)⁻¹ * Real.sqrt (m.real S * m.real T)
        = M_lo * m.real S := by dsimp [M_lo]; rw [← h_mul_eq]; ring
      _ = ∫ _ in S, M_lo ∂m := by simp [smul_eq_mul, mul_comm]
      _ ≤ ∫ x in S, Real.sqrt (γ.jacobian x) ∂m :=
          setIntegral_mono_on hint_lo hint_j hSm fun x hx ↦ (hsqrt_bd x hx).1
  have hhi_int : ∫ x in S, Real.sqrt (γ.jacobian x) ∂m ≤
      (1 + η) * Real.sqrt (m.real S * m.real T) := by
    calc ∫ x in S, Real.sqrt (γ.jacobian x) ∂m
        ≤ ∫ _ in S, M_hi ∂m :=
          setIntegral_mono_on hint_j hint_hi hSm fun x hx ↦ (hsqrt_bd x hx).2
      _ = M_hi * m.real S := by simp [smul_eq_mul, mul_comm]
      _ = (1 + η) * Real.sqrt (m.real S * m.real T) := by dsimp [M_hi]; rw [← h_mul_eq]; ring
  exact ⟨hlo_int, hhi_int⟩

end

/-- Bernoulli's inequality `1 - d * x ≤ (1 - x) ^ d` for `x ≤ 1` and `d : ℕ`. -/
theorem one_sub_mul_le_pow_nat {x : ℝ} (hx1 : x ≤ 1) (d : ℕ) :
    1 - (d : ℝ) * x ≤ (1 - x) ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h1 : 0 ≤ 1 - x := sub_nonneg.2 hx1
    have h2 : 0 ≤ (d : ℝ) * x ^ 2 := mul_nonneg (Nat.cast_nonneg d) (sq_nonneg x)
    calc 1 - ((d + 1 : ℕ) : ℝ) * x
        ≤ (1 - (d : ℝ) * x) * (1 - x) := by push_cast; linarith
      _ ≤ (1 - x) ^ d * (1 - x) := mul_le_mul_of_nonneg_right ih h1
      _ = (1 - x) ^ (d + 1) := (pow_succ (1 - x) d).symm

/-- Finite disjoint chart coordinate-box covering of open interior sets `U i` up to relative
Riemannian volume defect `ε_cov` and density oscillation `1 + η`. -/
theorem exists_boxes_cover_family
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {n : ℕ} {U : Fin n → Set M}
    (hUo : ∀ i, IsOpen (U i)) (hUd : Pairwise (Disjoint on U))
    (hUfin : ∀ i, TauCeti.riemannianVolume I M (U i) < ⊤)
    (hUint : ∀ i, U i ⊆ I.interior M)
    (hUpos : ∀ i, 0 < (TauCeti.riemannianVolume I M).real (U i))
    {η ε_cov : ℝ} (hη : 0 < η) (hε : 0 < ε_cov) :
    let b₀ := Module.finBasis ℝ E
    let m := TauCeti.riemannianVolume I M
    ∃ (N : Fin n → ℕ) (α : ∀ i, Fin (N i) → M) (c : ∀ i, Fin (N i) → E)
      (w : ∀ i, Fin (N i) → (Fin (Module.finrank ℝ E) → ℝ))
      (ρ₀ : ∀ i, Fin (N i) → ℝ),
      let S : ∀ i, Fin (N i) → Set M := fun i p ↦
        (extChartAt I (α i p)).symm '' closedCoordBox b₀ (c i p) (w i p)
      (∀ i, 0 < N i) ∧
      (∀ i p j, 0 < w i p j) ∧
      (∀ i p, closedCoordBox b₀ (c i p) (w i p) ⊆ interior (extChartAt I (α i p)).target) ∧
      (∀ i p, S i p ⊆ U i) ∧
      Pairwise (Disjoint on fun x : Σ i, Fin (N i) ↦ S x.1 x.2) ∧
      (∀ i p, 0 < ρ₀ i p ∧ ∀ x ∈ S i p,
        ρ₀ i p ≤ TauCeti.chartVolumeDensity (I := I) (α i p) x ∧
          TauCeti.chartVolumeDensity (I := I) (α i p) x ≤ (1 + η) * ρ₀ i p) ∧
      (∀ i p, 0 < m.real (S i p) ∧ MeasurableSet (S i p) ∧ m (S i p) < ⊤) ∧
      (∀ i, 0 < ∑ p, m.real (S i p) ∧ ∑ p, m.real (S i p) ≤ m.real (U i) ∧
        m.real (U i) - ∑ p, m.real (S i p) ≤ ε_cov) := by
  intro b₀ m
  have hex : ∀ i : Fin n,
      ∃ (Ni : ℕ) (αi : Fin Ni → M) (ci : Fin Ni → E)
        (wi : Fin Ni → (Fin (Module.finrank ℝ E) → ℝ)) (ρi : Fin Ni → ℝ),
        (∀ p j, 0 < wi p j) ∧
        (∀ p, closedCoordBox b₀ (ci p) (wi p) ⊆ interior (extChartAt I (αi p)).target) ∧
        (∀ p, (extChartAt I (αi p)).symm '' closedCoordBox b₀ (ci p) (wi p) ⊆ U i) ∧
        Pairwise (Disjoint on fun p ↦
          (extChartAt I (αi p)).symm '' closedCoordBox b₀ (ci p) (wi p)) ∧
        (∀ p, 0 < ρi p ∧
          ∀ x ∈ (extChartAt I (αi p)).symm '' closedCoordBox b₀ (ci p) (wi p),
          ρi p ≤ TauCeti.chartVolumeDensity (I := I) (αi p) x ∧
            TauCeti.chartVolumeDensity (I := I) (αi p) x ≤ (1 + η) * ρi p) ∧
        m (U i \ ⋃ p, (extChartAt I (αi p)).symm '' closedCoordBox b₀ (ci p) (wi p)) <
          ENNReal.ofReal (min ε_cov (m.real (U i) / 2)) :=
    fun i ↦ exists_fin_boxes_subset_isOpen (hUo i) (hUint i) (hUfin i) hη
      (lt_min hε (half_pos (hUpos i)))
  choose N α c w ρ₀ hw ht hsub hdisj hρ hrem using hex
  let S : ∀ i, Fin (N i) → Set M := fun i p ↦
    (extChartAt I (α i p)).symm '' closedCoordBox b₀ (c i p) (w i p)
  have hS_bd (i : Fin n) (p : Fin (N i)) :=
    measureReal_extChartAt_symm_closedCoordBox_bounds (hw i p) (ht i p) (hρ i p).1.le (hρ i p).2
  have hS_pos (i : Fin n) (p : Fin (N i)) :
      0 < m.real (S i p) ∧ MeasurableSet (S i p) ∧ m (S i p) < ⊤ :=
    ⟨lt_of_lt_of_le (mul_pos (hρ i p).1 (hS_bd i p).2.2.2.2.1) (hS_bd i p).2.2.2.2.2.1,
      (hS_bd i p).2.2.1, (hS_bd i p).2.2.2.1⟩
  have hS_union (i : Fin n) : ⋃ p, S i p ⊆ U i := iUnion_subset (hsub i)
  have hsum_eq (i : Fin n) : ∑ p, m.real (S i p) = m.real (⋃ p, S i p) :=
    (measureReal_iUnion_fintype (hdisj i) (fun p ↦ (hS_pos i p).2.1)
      (fun p ↦ (hS_pos i p).2.2.ne)).symm
  have hN_pos (i : Fin n) : 0 < N i := by
    by_contra h0
    have hN0 : N i = 0 := Nat.eq_zero_of_not_pos h0
    have hemp : (⋃ p : Fin (N i), S i p) = ∅ := by
      ext x; simp [hN0]
    have hlt := hrem i
    rw [hemp, sdiff_empty] at hlt
    have hreal := ENNReal.toReal_strict_mono ENNReal.ofReal_lt_top.ne hlt
    rw [ENNReal.toReal_ofReal (lt_min hε (half_pos (hUpos i))).le] at hreal
    have : m.real (U i) < m.real (U i) / 2 := hreal.trans_le (min_le_right _ _)
    linarith [hUpos i]
  have hdisj_all : Pairwise (Disjoint on fun x : Σ i, Fin (N i) ↦ S x.1 x.2) := by
    rintro ⟨i₁, p₁⟩ ⟨i₂, p₂⟩ hne
    by_cases hi : i₁ = i₂
    · subst hi
      have hp : p₁ ≠ p₂ := fun hp ↦ hne (congrArg (Sigma.mk i₁) hp)
      exact hdisj i₁ hp
    · exact (hUd hi).mono (hsub i₁ p₁) (hsub i₂ p₂)
  have hU_meas_props (i : Fin n) :
      0 < ∑ p, m.real (S i p) ∧ ∑ p, m.real (S i p) ≤ m.real (U i) ∧
        m.real (U i) - ∑ p, m.real (S i p) ≤ ε_cov := by
    have hdiff : m.real (U i) - m.real (⋃ p, S i p) = m.real (U i \ ⋃ p, S i p) := by
      rw [measureReal_sdiff (hS_union i) (MeasurableSet.iUnion fun p ↦ (hS_pos i p).2.1)
        (hUfin i).ne]
    have hle_rem : m.real (U i \ ⋃ p, S i p) ≤ min ε_cov (m.real (U i) / 2) := by
      rw [Measure.real, ← ENNReal.toReal_ofReal (lt_min hε (half_pos (hUpos i))).le]
      exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (hrem i).le
    rw [hsum_eq i]
    refine ⟨?_, measureReal_mono (hS_union i) (hUfin i).ne, ?_⟩
    · have h1 : m.real (U i) - m.real (⋃ p, S i p) ≤ m.real (U i) / 2 :=
        hdiff.symm ▸ hle_rem.trans (min_le_right _ _)
      linarith [hUpos i]
    · exact hdiff.symm ▸ hle_rem.trans (min_le_left _ _)
  exact ⟨N, α, c, w, ρ₀, hN_pos, hw, ht, hsub, hdisj_all, hρ, hS_pos, hU_meas_props⟩

/-- Finite `iUnion` measure finiteness helper for finitely indexed sets. -/
theorem coneStep_measure_iUnion_lt_top {M ι : Type*} [MeasurableSpace M] [Finite ι]
    {m : Measure M} {f : ι → Set M} (hf : ∀ i, m (f i) < ⊤) : m (⋃ i, f i) < ⊤ := by
  rw [← biUnion_univ]
  exact measure_biUnion_lt_top finite_univ fun i _ ↦ hf i

private lemma measure_finset_sum_apply {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (m : ι → Measure α) (E : Set α) :
    (∑ i ∈ s, m i) E = ∑ i ∈ s, m i E := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ h ih => simp [Finset.sum_insert h, ih]

/-- Real total mass of a finite nonnegatively weighted Dirac sum. -/
theorem coneStep_finset_sum_dirac_real_univ {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (u : ι → α) {a : ι → ℝ} (ha : ∀ i ∈ s, 0 ≤ a i) :
    (∑ i ∈ s, ENNReal.ofReal (a i) • Measure.dirac (u i)).real univ = ∑ i ∈ s, a i := by
  rw [Measure.real, measure_finset_sum_apply]
  simp_rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
    indicator_univ, Pi.one_apply, mul_one]
  rw [ENNReal.toReal_sum (fun _ _ ↦ ENNReal.ofReal_ne_top)]
  exact Finset.sum_congr rfl fun i hi ↦ ENNReal.toReal_ofReal (ha i hi)

/-- Total radial-square integral extracted from a finite Dirac decomposition of
`conePushforwardMeasure`. -/
theorem integral_rad_sq_eq_sum_of_conePushforwardMeasure
    {M N ι : Type*} [MeasurableSpace M] [PseudoMetricSpace N] [MeasurableSpace N]
    [BorelSpace N] [Fintype ι] {m : Measure M} (q : ConeL2 (N := N) m) (u₀ : N) (v : ι → N)
    (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i)
    (hμ : conePushforwardMeasure q u₀ = ∑ i, ENNReal.ofReal (a i) • Measure.dirac (v i)) :
    ∫ x, (q x).rad ^ 2 ∂m = ∑ i, a i := by
  have hm1 : (conePushforwardMeasure q u₀).real univ = ∫ x, (q x).rad ^ 2 ∂m := by
    rw [conePushforwardMeasure_real_apply q u₀ .univ, preimage_univ, Measure.restrict_univ]
  have hm2 : (conePushforwardMeasure q u₀).real univ = ∑ i, a i := by
    rw [hμ, coneStep_finset_sum_dirac_real_univ Finset.univ v (fun i _ ↦ ha i)]
  exact hm1.symm.trans hm2

/-- Quantitative tolerance inequalities linking `η`, `τ`, `γ_tol`, and `θ₀`. -/
theorem coneStep_tol_ineqs {d : ℕ} (hd : 0 < d) {θ₀ γ_tol : ℝ}
    (hθ₀_pos : 0 < θ₀) (hθ₀_half : θ₀ ≤ 1 / 4)
    (hγ_pos : 0 < γ_tol) (hγ_le : γ_tol ≤ θ₀ / 10) :
    let η := γ_tol / 3
    let τ := 1 - γ_tol / (d : ℝ)
    0 < η ∧ 0 < τ ∧ τ < 1 ∧ γ_tol ≤ 1 / 40 ∧
      1 - γ_tol ≤ τ ^ d ∧ 1 - γ_tol ≤ (1 + η)⁻¹ ∧
      1 - γ_tol ≤ (1 + η)⁻¹ ^ 2 ∧ (1 + η) ^ 2 ≤ 1 + θ₀ ∧
      1 - θ₀ ≤ (1 + η)⁻¹ ^ 2 * τ ^ d * (1 - γ_tol) ∧
      (1 + η) ^ 2 * τ ^ d * (1 - γ_tol) ≤ 1 + θ₀ := by
  intro η τ
  have hγ_half : γ_tol ≤ 1 / 40 := hγ_le.trans (by linarith)
  have hη_pos : 0 < η := by positivity
  have hτ_pos : 0 < τ := by
    have h1 : γ_tol / (d : ℝ) ≤ γ_tol := div_le_self hγ_pos.le (by exact_mod_cast hd)
    linarith
  have hτ_lt : τ < 1 := by
    have : 0 < γ_tol / (d : ℝ) := div_pos hγ_pos (by positivity); linarith
  have hτ_pow : 1 - γ_tol ≤ τ ^ d := by
    have h1 : γ_tol / (d : ℝ) ≤ 1 := (div_le_self hγ_pos.le (by exact_mod_cast hd)).trans
      (hγ_half.trans (by norm_num))
    have hbern := one_sub_mul_le_pow_nat h1 d
    rwa [mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hd.ne')] at hbern
  have hη_inv : 1 - γ_tol ≤ (1 + η)⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ (by linarith)]
    nlinarith [sq_nonneg γ_tol, show η = γ_tol / 3 from rfl]
  have hη_inv_sq : 1 - γ_tol ≤ (1 + η)⁻¹ ^ 2 := by
    have h1 : 1 - 2 * η ≤ (1 + η)⁻¹ ^ 2 := by
      rw [inv_pow, inv_eq_one_div, le_div_iff₀ (by positivity)]
      have h_id : (1 - 2 * η) * (1 + η) ^ 2 = 1 - 3 * η ^ 2 - 2 * η ^ 3 := by ring
      have hη_bd : 0 ≤ 3 * η ^ 2 + 2 * η ^ 3 := by positivity
      linarith
    exact (show 1 - γ_tol ≤ 1 - 2 * η by dsimp [η]; linarith).trans h1
  have hη_sq_hi : (1 + η) ^ 2 ≤ 1 + θ₀ := by
    have h1 : η ≤ θ₀ / 30 := by dsimp [η]; linarith
    have h2 : (1 + η) ^ 2 ≤ (1 + θ₀ / 30) ^ 2 := by nlinarith
    nlinarith
  have hfac_lo : 1 - θ₀ ≤ (1 + η)⁻¹ ^ 2 * τ ^ d * (1 - γ_tol) := by
    have h1 : (1 - γ_tol) * (1 - γ_tol) * (1 - γ_tol) ≤
        (1 + η)⁻¹ ^ 2 * τ ^ d * (1 - γ_tol) :=
      mul_le_mul (mul_le_mul hη_inv_sq hτ_pow (by linarith) (by positivity))
        le_rfl (by linarith) (by positivity)
    have h2 : 1 - 3 * γ_tol ≤ (1 - γ_tol) * (1 - γ_tol) * (1 - γ_tol) := by
      nlinarith [sq_nonneg γ_tol]
    exact (show 1 - θ₀ ≤ 1 - 3 * γ_tol by linarith).trans (h2.trans h1)
  have hfac_hi : (1 + η) ^ 2 * τ ^ d * (1 - γ_tol) ≤ 1 + θ₀ := by
    have h1 : τ ^ d * (1 - γ_tol) ≤ 1 := by
      have hτd : τ ^ d ≤ 1 := pow_le_one₀ hτ_pos.le hτ_lt.le
      nlinarith [pow_pos hτ_pos d]
    calc (1 + η) ^ 2 * τ ^ d * (1 - γ_tol)
        = (1 + η) ^ 2 * (τ ^ d * (1 - γ_tol)) := by ring
      _ ≤ (1 + η) ^ 2 * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ 1 + θ₀ := by linarith [hη_sq_hi]
  exact ⟨hη_pos, hτ_pos, hτ_lt, hγ_half, hτ_pow, hη_inv, hη_inv_sq,
    hη_sq_hi, hfac_lo, hfac_hi⟩

/-- Haar volume scaling of a uniformly contracted `closedCoordBox`. -/
theorem addHaar_closedCoordBox_smul
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (b₀ : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E) (c : E)
    {w : Fin (Module.finrank ℝ E) → ℝ} (hw : ∀ l, 0 < w l) {τ : ℝ} (hτ : 0 < τ) :
    b₀.addHaar (closedCoordBox b₀ c (fun l ↦ τ * w l)) =
      ENNReal.ofReal (τ ^ Module.finrank ℝ E) * b₀.addHaar (closedCoordBox b₀ c w) := by
  let d := Module.finrank ℝ E
  rw [addHaar_closedCoordBox, addHaar_closedCoordBox]
  have hprod : (∏ l : Fin d, 2 * (τ * w l)) = τ ^ d * ∏ l : Fin d, (2 * w l) := by
    calc (∏ l : Fin d, 2 * (τ * w l))
        = (∏ _ : Fin d, τ) * ∏ l : Fin d, (2 * w l) := by
          rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun _ _ ↦ by ring
      _ = τ ^ d * ∏ l : Fin d, (2 * w l) := by rw [Finset.prod_const, Finset.card_fin]
  have h1 : ∏ l : Fin d, ENNReal.ofReal (2 * (τ * w l)) =
      ENNReal.ofReal (τ ^ d * ∏ l : Fin d, (2 * w l)) := by
    rw [← ENNReal.ofReal_prod_of_nonneg
      (fun l _ ↦ mul_nonneg zero_le_two (mul_nonneg hτ.le (hw l).le)), hprod]
  have h2 : ∏ l : Fin d, ENNReal.ofReal (2 * w l) =
      ENNReal.ofReal (∏ l : Fin d, (2 * w l)) :=
    (ENNReal.ofReal_prod_of_nonneg (fun l _ ↦ mul_nonneg zero_le_two (hw l).le)).symm
  change ∏ l : Fin d, ENNReal.ofReal (2 * (τ * w l)) =
    ENNReal.ofReal (τ ^ d) * ∏ l : Fin d, ENNReal.ofReal (2 * w l)
  rw [h1, h2, ENNReal.ofReal_mul (pow_nonneg hτ.le d)]

/-- Matched-box cross-integral approximation error bound for `coneStep` realization. -/
theorem coneStep_match_sum_error_le
    {M N : Type*} [MeasurableSpace M] {m : Measure M} [PseudoMetricSpace N]
    {δ : ℝ} {n₁ n₂ : ℕ} {N₁ : Fin n₁ → ℕ} {N₂ : Fin n₂ → ℕ}
    {U : Fin n₁ → Set M} {V : Fin n₂ → Set M}
    (hUpos : ∀ i, 0 < m.real (U i)) (hVpos : ∀ j, 0 < m.real (V j))
    (S_tot : Fin n₁ → ℝ) (T_tot : Fin n₂ → ℝ) (ε_cov : ℝ)
    (hS_cov : ∀ i, 0 < S_tot i ∧ S_tot i ≤ m.real (U i) ∧ m.real (U i) - S_tot i ≤ ε_cov)
    (hT_cov : ∀ j, 0 < T_tot j ∧ T_tot j ≤ m.real (V j) ∧ m.real (V j) - T_tot j ≤ ε_cov)
    (S_box : ∀ i, Fin (N₁ i) → ℝ) (T_box : ∀ j, Fin (N₂ j) → ℝ)
    (hS_sum : ∀ i, ∑ p, S_box i p = S_tot i) (hT_sum : ∀ j, ∑ q, T_box j q = T_tot j)
    (A B : Fin n₁ → Fin n₂ → ℝ) (hAB_pos : ∀ i j, 0 < A i j ∧ 0 < B i j)
    (u : Fin n₁ → N) (v : Fin n₂ → N) (r₁ : Fin n₁ → ℝ) (r₂ : Fin n₂ → ℝ)
    {θ₀ γ_tol M_AB ε₁ : ℝ}
    (hθ₀_pos : 0 < θ₀) (hθ₀_half : θ₀ ≤ 1 / 4) (hγ_pos : 0 < γ_tol)
    (hγ_half : γ_tol ≤ 1 / 40) (hγ_θ : γ_tol ≤ θ₀)
    (hεU : ∀ i, ε_cov ≤ γ_tol * m.real (U i))
    (hεV : ∀ j, ε_cov ≤ γ_tol * m.real (V j))
    (hM_AB : ∑ i, ∑ j, Real.sqrt (A i j) * Real.sqrt (B i j) ≤ M_AB)
    (hθ₀_err : 16 * δ ^ 2 * θ₀ * M_AB < ε₁)
    {K_match : Set M} (Box_pq : ∀ i, Fin (N₁ i) → ∀ j, Fin (N₂ j) → Set M)
    (F_cross : M → ℝ) (J_pq : ∀ i, Fin (N₁ i) → ∀ j, Fin (N₂ j) → ℝ)
    (hK_match_eq : ∫ x in K_match, F_cross x ∂m =
      ∑ i, ∑ j, ∑ p, ∑ q, ∫ x in Box_pq i p j q, F_cross x ∂m)
    (hBox_int : ∀ i p j q,
      let C_pq := Real.sqrt (A i j * B i j) *
        Real.sqrt (S_tot i / m.real (U i)) * Real.sqrt (T_tot j / m.real (V j)) *
        (S_box i p / S_tot i) * (T_box j q / T_tot j)
      (1 - θ₀) * C_pq ≤ r₁ i * r₂ j * J_pq i p j q ∧
        r₁ i * r₂ j * J_pq i p j q ≤ (1 + θ₀) * C_pq ∧
        ∫ x in Box_pq i p j q, F_cross x ∂m =
          (r₁ i * r₂ j * J_pq i p j q) * wfrKernel δ (u i) (v j)) :
    8 * δ ^ 2 * |∑ i, ∑ j, Real.sqrt (A i j) * Real.sqrt (B i j) * wfrKernel δ (u i) (v j) -
        ∫ x in K_match, F_cross x ∂m| < ε₁ := by
  have hdiff_eq :
      (∑ i, ∑ j, Real.sqrt (A i j) * Real.sqrt (B i j) * wfrKernel δ (u i) (v j)) -
          ∫ x in K_match, F_cross x ∂m =
        ∑ i, ∑ j, (Real.sqrt (A i j) * Real.sqrt (B i j) * wfrKernel δ (u i) (v j) -
          ∑ p, ∑ q, ∫ x in Box_pq i p j q, F_cross x ∂m) := by
    rw [hK_match_eq]; simp_rw [← Finset.sum_sub_distrib]
  have hsum_abs : |∑ i, ∑ j, (Real.sqrt (A i j) * Real.sqrt (B i j) * wfrKernel δ (u i) (v j) -
        ∑ p, ∑ q, ∫ x in Box_pq i p j q, F_cross x ∂m)| ≤
      ∑ i, ∑ j, 2 * θ₀ * (Real.sqrt (A i j) * Real.sqrt (B i j)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    let R_ij : ℝ := ∑ p, ∑ q, r₁ i * r₂ j * J_pq i p j q
    have hI_eq : ∑ p, ∑ q, ∫ x in Box_pq i p j q, F_cross x ∂m =
        R_ij * wfrKernel δ (u i) (v j) := by
      dsimp [R_ij]; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun q _ ↦ (hBox_int i p j q).2.2
    let C_ij : ℝ := Real.sqrt (A i j * B i j) *
      Real.sqrt (S_tot i / m.real (U i)) * Real.sqrt (T_tot j / m.real (V j))
    have hC_sum : ∑ p : Fin (N₁ i), ∑ q : Fin (N₂ j),
        (C_ij * (S_box i p / S_tot i) * (T_box j q / T_tot j)) = C_ij := by
      have h1 : ∀ p, ∑ q : Fin (N₂ j),
          (C_ij * (S_box i p / S_tot i) * (T_box j q / T_tot j)) =
          C_ij * (S_box i p / S_tot i) := fun p ↦ by
        rw [← Finset.mul_sum, ← Finset.sum_div, hT_sum j, div_self (hT_cov j).1.ne', mul_one]
      rw [Finset.sum_congr rfl fun p _ ↦ h1 p, ← Finset.mul_sum, ← Finset.sum_div, hS_sum i,
        div_self (hS_cov i).1.ne', mul_one]
    have hR_lo : (1 - θ₀) * C_ij ≤ R_ij := by
      rw [← hC_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun p _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun q _ ↦ (hBox_int i p j q).1
    have hR_hi : R_ij ≤ (1 + θ₀) * C_ij := by
      rw [← hC_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun p _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun q _ ↦ (hBox_int i p j q).2.1
    have hS_ratio_lo : 1 - γ_tol ≤ S_tot i / m.real (U i) := by
      rw [le_div_iff₀ (hUpos i)]; linarith [(hS_cov i).2.2, hεU i]
    have hT_ratio_lo : 1 - γ_tol ≤ T_tot j / m.real (V j) := by
      rw [le_div_iff₀ (hVpos j)]; linarith [(hT_cov j).2.2, hεV j]
    have hC_eq' : C_ij = (Real.sqrt (A i j) * Real.sqrt (B i j)) *
        (Real.sqrt (S_tot i / m.real (U i)) * Real.sqrt (T_tot j / m.real (V j))) := by
      dsimp [C_ij]; rw [Real.sqrt_mul (hAB_pos i j).1.le]; ring
    have hC_lo : (1 - θ₀) * (Real.sqrt (A i j) * Real.sqrt (B i j)) ≤ C_ij := by
      have hsqrt_lo : 1 - γ_tol ≤ Real.sqrt (S_tot i / m.real (U i)) *
          Real.sqrt (T_tot j / m.real (V j)) := by
        rw [← Real.sqrt_mul (div_nonneg (hS_cov i).1.le (hUpos i).le),
          ← Real.sqrt_sq (by linarith : 0 ≤ 1 - γ_tol), sq]
        exact Real.sqrt_le_sqrt (mul_le_mul hS_ratio_lo hT_ratio_lo (by linarith)
          (div_nonneg (hS_cov i).1.le (hUpos i).le))
      rw [hC_eq']
      calc (1 - θ₀) * (Real.sqrt (A i j) * Real.sqrt (B i j))
          ≤ (1 - γ_tol) * (Real.sqrt (A i j) * Real.sqrt (B i j)) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ ≤ _ := (mul_le_mul_of_nonneg_right hsqrt_lo (by positivity)).trans_eq (by ring)
    have hC_hi : C_ij ≤ Real.sqrt (A i j) * Real.sqrt (B i j) := by
      rw [hC_eq']
      have h1 : Real.sqrt (S_tot i / m.real (U i)) ≤ 1 :=
        Real.sqrt_le_one.2 ((div_le_one (hUpos i)).2 (hS_cov i).2.1)
      have h2 : Real.sqrt (T_tot j / m.real (V j)) ≤ 1 :=
        Real.sqrt_le_one.2 ((div_le_one (hVpos j)).2 (hT_cov j).2.1)
      have hprod : Real.sqrt (S_tot i / m.real (U i)) *
          Real.sqrt (T_tot j / m.real (V j)) ≤ 1 := by
        nlinarith [Real.sqrt_nonneg (S_tot i / m.real (U i)),
          Real.sqrt_nonneg (T_tot j / m.real (V j))]
      exact mul_le_of_le_one_right (by positivity) hprod
    have hR_diff : |Real.sqrt (A i j) * Real.sqrt (B i j) - R_ij| ≤
        2 * θ₀ * (Real.sqrt (A i j) * Real.sqrt (B i j)) := by
      have hlo' : (1 - 2 * θ₀) * (Real.sqrt (A i j) * Real.sqrt (B i j)) ≤ R_ij := by
        have h1 : (1 - 2 * θ₀) ≤ (1 - θ₀) ^ 2 := by nlinarith [sq_nonneg θ₀]
        calc (1 - 2 * θ₀) * (Real.sqrt (A i j) * Real.sqrt (B i j))
            ≤ (1 - θ₀) * ((1 - θ₀) * (Real.sqrt (A i j) * Real.sqrt (B i j))) :=
              (mul_le_mul_of_nonneg_right h1 (by positivity)).trans_eq (by ring)
          _ ≤ (1 - θ₀) * C_ij := mul_le_mul_of_nonneg_left hC_lo (by linarith)
          _ ≤ R_ij := hR_lo
      have hhi' : R_ij ≤ (1 + 2 * θ₀) * (Real.sqrt (A i j) * Real.sqrt (B i j)) :=
        hR_hi.trans ((mul_le_mul_of_nonneg_left hC_hi (by positivity)).trans
          (by nlinarith [Real.sqrt_nonneg (A i j), Real.sqrt_nonneg (B i j)]))
      rw [abs_le]; constructor <;> linarith
    rw [hI_eq, ← sub_mul, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_wfrKernel_le_one δ (u i) (v j))).trans
      hR_diff
  have hsum_le :
      ∑ i, ∑ j, 2 * θ₀ * (Real.sqrt (A i j) * Real.sqrt (B i j)) ≤ 2 * θ₀ * M_AB := by
    simp_rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hM_AB (by positivity)
  rw [hdiff_eq]
  calc 8 * δ ^ 2 * |∑ i, ∑ j,
        (Real.sqrt (A i j) * Real.sqrt (B i j) * wfrKernel δ (u i) (v j) -
          ∑ p, ∑ q, ∫ x in Box_pq i p j q, F_cross x ∂m)|
      ≤ 8 * δ ^ 2 * (2 * θ₀ * M_AB) :=
        mul_le_mul_of_nonneg_left (hsum_abs.trans hsum_le) (by positivity)
    _ = 16 * δ ^ 2 * θ₀ * M_AB := by ring
    _ < ε₁ := hθ₀_err

/-- Total measure upper bound on the dumped-mass boxes `K_dump`. -/
theorem coneStep_dump_vol_le
    {M : Type*} [MeasurableSpace M] {m : Measure M}
    {n₁ n₂ : ℕ} {N₂ : Fin n₂ → ℕ}
    {U : Fin n₁ → Set M} (hUfin : ∀ i, m (U i) < ⊤) (hUpos : ∀ i, 0 < m.real (U i))
    {i₀ : Fin n₁} (S_box : Set M) (hS_sub : S_box ⊆ U i₀)
    (BoxS'_inr : (Σ j : Fin n₂, Fin (N₂ j)) → Set M)
    (hdisj : Pairwise (Disjoint on BoxS'_inr))
    (hmeas : ∀ jq, MeasurableSet (BoxS'_inr jq)) (hfin : ∀ jq, m (BoxS'_inr jq) ≠ ⊤)
    {η τ δ_gap pS_none lam_dump η_dump : ℝ} {d : ℕ}
    (hη_le : η ≤ 1) (hτ_pos : 0 < τ) (hτ_lt : τ < 1)
    (hδg_nn : 0 ≤ δ_gap) (hδg_lt : δ_gap < 1)
    (hpS_pos : 0 < pS_none) (hpS_le : pS_none ≤ 1)
    (hlam_pos : 0 < lam_dump) (hη_dump : 0 < η_dump)
    (hlam_bd : lam_dump ≤ η_dump / (2 * m.real (U i₀) + 1))
    (hvol : ∀ jq : Σ j : Fin n₂, Fin (N₂ j),
      m.real (BoxS'_inr jq) ≤ (1 + η) * τ ^ d *
        ((1 - δ_gap) ^ 2 * pS_none * (lam_dump / ((∑ j, N₂ j : ℕ) : ℝ))) * m.real S_box) :
    m.real (⋃ jq, BoxS'_inr jq) ≤ η_dump := by
  let K_V : ℕ := ∑ j : Fin n₂, N₂ j
  by_cases hKV_pos : 0 < K_V
  swap
  · have hK0 : K_V = 0 := Nat.eq_zero_of_not_pos hKV_pos
    have hemp : IsEmpty (Σ j : Fin n₂, Fin (N₂ j)) := by
      rw [← Fintype.card_eq_zero_iff, Fintype.card_sigma]
      simpa [K_V] using hK0
    rw [iUnion_of_empty, measureReal_empty]; exact hη_dump.le
  rw [measureReal_iUnion_fintype hdisj hmeas hfin]
  have hterm (jq : Σ j : Fin n₂, Fin (N₂ j)) :
      m.real (BoxS'_inr jq) ≤ 2 * (lam_dump / (K_V : ℝ)) * m.real (U i₀) := by
    have hτd : τ ^ d ≤ 1 := pow_le_one₀ hτ_pos.le hτ_lt.le
    have hdg0 : 0 ≤ 1 - δ_gap := (sub_pos.2 hδg_lt).le
    have h3 : (1 - δ_gap) ^ 2 ≤ 1 := by nlinarith
    have h5 : m.real S_box ≤ m.real (U i₀) := measureReal_mono hS_sub (hUfin i₀).ne
    have h6 : 0 < lam_dump / (K_V : ℝ) := div_pos hlam_pos (Nat.cast_pos.2 hKV_pos)
    calc m.real (BoxS'_inr jq)
        ≤ (1 + η) * τ ^ d * ((1 - δ_gap) ^ 2 * pS_none * (lam_dump / (K_V : ℝ))) *
            m.real S_box := hvol jq
      _ ≤ 2 * 1 * (1 * 1 * (lam_dump / (K_V : ℝ))) * m.real (U i₀) := by
          refine mul_le_mul (mul_le_mul (mul_le_mul (by linarith) hτd (by positivity)
            (by positivity)) (mul_le_mul (mul_le_mul h3 hpS_le hpS_pos.le (by positivity)) le_rfl
              h6.le (by positivity)) (by positivity) (by positivity))
            h5 measureReal_nonneg (by positivity)
      _ = 2 * (lam_dump / (K_V : ℝ)) * m.real (U i₀) := by ring
  have hsum_bd : ∑ jq : Σ j : Fin n₂, Fin (N₂ j), m.real (BoxS'_inr jq) ≤
      2 * lam_dump * m.real (U i₀) := by
    calc ∑ jq : Σ j : Fin n₂, Fin (N₂ j), m.real (BoxS'_inr jq)
        ≤ ∑ _jq : Σ j : Fin n₂, Fin (N₂ j),
            (2 * (lam_dump / (K_V : ℝ)) * m.real (U i₀)) :=
          Finset.sum_le_sum fun jq _ ↦ hterm jq
      _ = (K_V : ℝ) * (2 * (lam_dump / (K_V : ℝ)) * m.real (U i₀)) := by
          simp [K_V, Fintype.card_sigma, nsmul_eq_mul]
      _ = 2 * lam_dump * m.real (U i₀) := by field_simp [(Nat.cast_pos.2 hKV_pos).ne']
  calc ∑ jq : Σ j : Fin n₂, Fin (N₂ j), m.real (BoxS'_inr jq)
      ≤ 2 * lam_dump * m.real (U i₀) := hsum_bd
    _ ≤ 2 * (η_dump / (2 * m.real (U i₀) + 1)) * m.real (U i₀) := by gcongr
    _ = η_dump * (2 * m.real (U i₀) / (2 * m.real (U i₀) + 1)) := by ring
    _ ≤ η_dump * 1 := mul_le_mul_of_nonneg_left
        ((div_le_one (by linarith [hUpos i₀])).2 (by linarith)) hη_dump.le
    _ = η_dump := mul_one _

/-- Residual volume upper bound on `(⋃ j, V j) \ ⋃ idx, BoxT' idx`. -/
theorem coneStep_res_vol_le
    {M : Type*} [MeasurableSpace M] {m : Measure M}
    {n₂ : ℕ} {N₂ : Fin n₂ → ℕ}
    {V : Fin n₂ → Set M} (hVm : ∀ j, MeasurableSet (V j)) (hVd : Pairwise (Disjoint on V))
    (hVfin : ∀ j, m (V j) < ⊤)
    (T_box : ∀ j, Fin (N₂ j) → Set M) (T_tot : Fin n₂ → ℝ)
    (hT_sum : ∀ j, ∑ q, m.real (T_box j q) = T_tot j)
    (κT : Type*) [Fintype κT]
    (pT : Fin n₂ → κT → ℝ) (hpT_pos : ∀ j y, 0 < pT j y)
    (hpT_sum : ∀ j, ∑ y, pT j y = 1)
    (MatchIdx : Type*) [Finite MatchIdx]
    (e_T : MatchIdx ≃ (Σ j : Fin n₂, Fin (N₂ j) × κT))
    (BoxT' : MatchIdx → Set M) (hT_sub_V : ∀ idx, BoxT' idx ⊆ ⋃ j, V j)
    (hT'_disj : Pairwise (Disjoint on BoxT')) (hT'_meas : ∀ idx, MeasurableSet (BoxT' idx))
    (hT'_fin : ∀ idx, m (BoxT' idx) ≠ ⊤)
    {η τ δ_gap γ_tol ε_cov η_res V_tot : ℝ} {d : ℕ}
    (hη_inv : 1 - γ_tol ≤ (1 + η)⁻¹) (hτ_pow : 1 - γ_tol ≤ τ ^ d)
    (hγ_pos : 0 < γ_tol) (hγ_half : γ_tol ≤ 1 / 40) (hδ_eq : δ_gap = γ_tol)
    (hη_pos : 0 < η) (hτ_pos : 0 < τ) (hη_res : 0 < η_res)
    (hV_tot : V_tot = ∑ j, m.real (V j))
    (hT_cov : ∀ j, T_tot j ≤ m.real (V j) ∧ m.real (V j) - T_tot j ≤ ε_cov)
    (hε_cov_bd : ε_cov ≤ η_res / (2 * (n₂ : ℝ) + 1))
    (hγ_tol_bd : γ_tol ≤ η_res / (10 * V_tot + 1))
    (hBoxT'_lo : ∀ j q y,
      (1 + η)⁻¹ * τ ^ d * ((1 - δ_gap) * pT j y) * m.real (T_box j q) ≤
        m.real (BoxT' (e_T.symm ⟨j, q, y⟩))) :
    m.real ((⋃ j, V j) \ ⋃ idx, BoxT' idx) ≤ η_res := by
  cases nonempty_fintype MatchIdx
  let V_union : Set M := ⋃ j, V j
  let T_all : Set M := ⋃ idx, BoxT' idx
  have hV_fin : m V_union < ⊤ := coneStep_measure_iUnion_lt_top hVfin
  have hV_vol : m.real V_union = V_tot := by
    rw [hV_tot]; exact measureReal_iUnion_fintype hVd hVm fun j ↦ (hVfin j).ne
  have hT_vol : m.real T_all = ∑ idx : MatchIdx, m.real (BoxT' idx) :=
    measureReal_iUnion_fintype hT'_disj hT'_meas hT'_fin
  have hT_sum_eq : ∑ idx : MatchIdx, m.real (BoxT' idx) =
      ∑ j : Fin n₂, ∑ q : Fin (N₂ j), ∑ y : κT,
        m.real (BoxT' (e_T.symm ⟨j, q, y⟩)) := by
    rw [← Equiv.sum_comp e_T.symm, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun j _ ↦ by rw [Fintype.sum_prod_type]
  have hBoxT_lo : (1 - 3 * γ_tol) * ∑ j, T_tot j ≤ m.real T_all := by
    rw [hT_vol, hT_sum_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [← hT_sum j, Finset.mul_sum]
    refine Finset.sum_le_sum fun q _ ↦ ?_
    have hy_lo (y : κT) : (1 - 3 * γ_tol) * pT j y * m.real (T_box j q) ≤
        m.real (BoxT' (e_T.symm ⟨j, q, y⟩)) := by
      have hfac : 1 - 3 * γ_tol ≤ (1 + η)⁻¹ * τ ^ d * (1 - δ_gap) := by
        have h1 : (1 - γ_tol) * (1 - γ_tol) * (1 - γ_tol) ≤
            (1 + η)⁻¹ * τ ^ d * (1 - δ_gap) :=
          mul_le_mul (mul_le_mul hη_inv hτ_pow (by linarith) (by positivity))
            (hδ_eq ▸ le_rfl) (by linarith) (by positivity)
        nlinarith [sq_nonneg γ_tol]
      have hmul := mul_le_mul_of_nonneg_right hfac
        (mul_nonneg (hpT_pos j y).le (measureReal_nonneg (μ := m) (s := T_box j q)))
      calc (1 - 3 * γ_tol) * pT j y * m.real (T_box j q)
          = (1 - 3 * γ_tol) * (pT j y * m.real (T_box j q)) := by ring
        _ ≤ (1 + η)⁻¹ * τ ^ d * ((1 - δ_gap) * pT j y) * m.real (T_box j q) := by
            linarith [hmul]
        _ ≤ m.real (BoxT' (e_T.symm ⟨j, q, y⟩)) := hBoxT'_lo j q y
    calc (1 - 3 * γ_tol) * m.real (T_box j q)
        = ∑ y : κT, (1 - 3 * γ_tol) * pT j y * m.real (T_box j q) := by
          rw [← Finset.sum_mul, ← Finset.mul_sum, hpT_sum j, mul_one]
      _ ≤ ∑ y : κT, m.real (BoxT' (e_T.symm ⟨j, q, y⟩)) :=
          Finset.sum_le_sum fun y _ ↦ hy_lo y
  have hV_tot_nn : 0 ≤ V_tot := by
    rw [hV_tot]; exact Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg
  rw [measureReal_sdiff (iUnion_subset hT_sub_V) (MeasurableSet.iUnion hT'_meas) hV_fin.ne,
    hV_vol]
  calc V_tot - m.real T_all
      ≤ V_tot - (1 - 3 * γ_tol) * ∑ j, T_tot j := sub_le_sub_left hBoxT_lo _
    _ = (∑ j, (m.real (V j) - T_tot j)) + 3 * γ_tol * ∑ j, T_tot j := by
        rw [hV_tot, show (1 - 3 * γ_tol) * ∑ j, T_tot j =
            ∑ j, T_tot j - 3 * γ_tol * ∑ j, T_tot j by ring, ← sub_add,
          ← Finset.sum_sub_distrib]
    _ ≤ (n₂ : ℝ) * ε_cov + 3 * γ_tol * V_tot := by
        refine add_le_add ?_ (mul_le_mul_of_nonneg_left
          (by rw [hV_tot]; exact Finset.sum_le_sum fun j _ ↦ (hT_cov j).1) (by positivity))
        calc ∑ j : Fin n₂, (m.real (V j) - T_tot j)
            ≤ ∑ _j : Fin n₂, ε_cov := Finset.sum_le_sum fun j _ ↦ (hT_cov j).2
          _ = (n₂ : ℝ) * ε_cov := by simp
    _ ≤ η_res / 2 + 3 * (η_res / 10) := by
        refine add_le_add ?_ ?_
        · calc (n₂ : ℝ) * ε_cov
              ≤ (n₂ : ℝ) * (η_res / (2 * (n₂ : ℝ) + 1)) := by gcongr
            _ = η_res * ((n₂ : ℝ) / (2 * (n₂ : ℝ) + 1)) := by ring
            _ ≤ η_res * (1 / 2) := mul_le_mul_of_nonneg_left
                (by rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith) hη_res.le
            _ = η_res / 2 := by ring
        · calc 3 * γ_tol * V_tot
              ≤ 3 * (η_res / (10 * V_tot + 1)) * V_tot := by gcongr
            _ = 3 * η_res * (V_tot / (10 * V_tot + 1)) := by ring
            _ ≤ 3 * η_res * (1 / 10) := mul_le_mul_of_nonneg_left
                (by rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith)
                (by positivity)
            _ = 3 * (η_res / 10) := by ring
    _ ≤ η_res := by linarith

end BoxVolumeHelpers

end Manifold

end
