module

public import PaperLib.Geometry.MeasureTheory.RectifiableCurrent.Basic
public import TauCeti.Analysis.Distribution.Mass.Normal

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Convolution.Basic
import TauCeti.Analysis.Normed.Module.Ball.Retraction

/-!
# Exact Comass–Mass Representation and Mass Measure of Rectifiable Currents

Exact comass–mass representation and normality theorems for rectifiable and integral `k`-currents
on open domains `Ω : Opens E` of a finite-dimensional real inner product space `E`:

1. **Local integrability transfer**: `Distribution.locallyIntegrableOn_smul_of_ae_orthonormal` and
   `Distribution.locallyIntegrableOn_of_locallyIntegrableOn_smul`.
2. **Exact mass and mass Radon measure formulas**:
   `Distribution.hasLocallyFiniteMass_rectifiableIntegrationCurrent`,
   `Distribution.localMass_rectifiableIntegrationCurrent`,
   `Distribution.mass_rectifiableIntegrationCurrent`, and
   `Distribution.map_massMeasure_rectifiableIntegrationCurrent`.
3. **Locally finite mass and normality corollaries**:
   `Distribution.IsRectifiableCurrentOn.hasLocallyFiniteMass`,
   `Distribution.IsIntegerRectifiableCurrentOn.hasLocallyFiniteMass`,
   `Distribution.IsIntegralCurrentOn.isLocallyNormal`, and
   `Distribution.IsIntegralCurrentOn.isNormal_of_isCompact_dsupport`.

## Main declarations

- `Distribution.locallyIntegrableOn_smul_of_ae_orthonormal`,
  `Distribution.locallyIntegrableOn_of_locallyIntegrableOn_smul`
- `Distribution.hasLocallyFiniteMass_rectifiableIntegrationCurrent`,
  `Distribution.localMass_rectifiableIntegrationCurrent`,
  `Distribution.mass_rectifiableIntegrationCurrent`,
  `Distribution.map_massMeasure_rectifiableIntegrationCurrent`
- `Distribution.IsRectifiableCurrentOn.hasLocallyFiniteMass`,
  `Distribution.IsIntegerRectifiableCurrentOn.hasLocallyFiniteMass`,
  `Distribution.IsIntegralCurrentOn.isLocallyNormal`,
  `Distribution.IsIntegralCurrentOn.isNormal_of_isCompact_dsupport`
-/

@[expose] public section

open Set Filter Metric Module Topology TopologicalSpace MeasureTheory Measure
  TestFunction InnerProductSpace
open scoped ENNReal NNReal Distributions RealInnerProductSpace Convolution

namespace Distribution

section MassRepresentation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma approx_unit_ball_testFunction {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (Ω : Opens E) {U : Set E} (hU : IsOpen U) (ν : Measure E) {K : Set E}
    (hK : IsCompact K) (hKW : K ⊆ (Ω : Set E) ∩ U) (hνK : ν K ≠ ⊤) {η : E → F}
    (hη_meas : AEStronglyMeasurable η (ν.restrict K)) (hη_le : ∀ᵐ x ∂(ν.restrict K), ‖η x‖ ≤ 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ω : 𝓓(Ω, F), tsupport ω ⊆ U ∧ (∀ x, ‖ω x‖ ≤ 1) ∧ ∫ x in K, ‖η x - ω x‖ ∂ν ≤ ε := by
  have : IsFiniteMeasure (ν.restrict K) := isFiniteMeasure_restrict.mpr hνK
  have hη_intK : IntegrableOn η K ν := ⟨hη_meas, .restrict_of_bounded (C := 1) hνK.lt_top hη_le⟩
  obtain ⟨g₀, _, hg₀_err, hg₀_cont, hg₀_int⟩ :=
    hη_intK.exists_hasCompactSupport_integral_sub_le (ε := ε / 4) (by positivity)
  obtain ⟨ψ, hψ01, hψ1, hψW⟩ := exists_cutoff_tsupport_subset (Ω := Ω) (n := ⊤)
    hK (Ω.isOpen.inter hU) hKW inter_subset_left
  let f : E → F := fun x ↦ ψ x • TauCeti.radialRetraction 1 (g₀ x)
  have hf_cont : Continuous f := ψ.continuous.smul
    (Continuous.radialRetraction continuous_const (fun _ ↦ zero_le_one) hg₀_cont)
  have hf_supp : tsupport f ⊆ tsupport ψ := tsupport_smul_subset_left _ _
  have hf_norm (x : E) : ‖f x‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (hψ01 x).1, TauCeti.norm_radialRetraction zero_le_one]
    exact (mul_le_mul (hψ01 x).2 (min_le_right _ _) (by positivity) zero_le_one).trans_eq
      (one_mul 1)
  have hf_intK : IntegrableOn f K ν :=
    ⟨hf_cont.aestronglyMeasurable, .restrict_of_bounded (C := 1) hνK.lt_top (ae_of_all _ hf_norm)⟩
  have hf_err : ∫ x in K, ‖η x - f x‖ ∂ν ≤ ε / 2 := by
    have hlip := TauCeti.lipschitzWith_radialRetraction (E := F) zero_le_one
    have hpt : ∀ᵐ x ∂(ν.restrict K), ‖η x - f x‖ ≤ 2 * ‖η x - g₀ x‖ := by
      filter_upwards [hη_le, ae_restrict_mem hK.measurableSet] with x hx1 hxK
      calc ‖η x - f x‖ = dist (TauCeti.radialRetraction 1 (η x))
            (TauCeti.radialRetraction 1 (g₀ x)) := by
              rw [show f x = TauCeti.radialRetraction 1 (g₀ x) by
                simp [f, hψ1.self_of_nhdsSet x hxK],
                TauCeti.radialRetraction_of_norm_le hx1, dist_eq_norm]
        _ ≤ (2 : ℝ≥0) * dist (η x) (g₀ x) := hlip.dist_le_mul _ _
        _ = 2 * ‖η x - g₀ x‖ := by simp [dist_eq_norm]
    calc ∫ x in K, ‖η x - f x‖ ∂ν ≤ ∫ x in K, 2 * ‖η x - g₀ x‖ ∂ν :=
          integral_mono_ae (hη_intK.sub hf_intK).norm ((hη_intK.sub hg₀_int).norm.const_mul 2) hpt
      _ = 2 * ∫ x in K, ‖η x - g₀ x‖ ∂ν := integral_const_mul 2 _
      _ ≤ 2 * (ε / 4) := by gcongr
      _ = ε / 2 := by ring
  obtain ⟨δ, hδ, hδW⟩ := ψ.hasCompactSupport.isCompact.exists_cthickening_subset_open
    (Ω.isOpen.inter hU) hψW
  let M_wt : ℝ := (ν K).toReal + 1
  have hM_pos : 0 < M_wt := add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg zero_lt_one
  obtain ⟨η_u, hη_u, hfη⟩ := Metric.uniformContinuous_iff.mp
    (ψ.hasCompactSupport.smul_right.uniformContinuous_of_continuous hf_cont)
    (ε / (2 * M_wt)) (div_pos hε (by positivity))
  let r := min η_u δ
  have hr : 0 < r := lt_min hη_u hδ
  let ρ : ContDiffBump (0 : E) := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  let g := ρ.normed Measure.addHaar ⋆[ContinuousLinearMap.lsmul ℝ ℝ, Measure.addHaar] f
  have hgs : tsupport g ⊆ cthickening δ (tsupport ψ) :=
    (closure_mono ((support_convolution_subset _).trans (by
      rw [ρ.support_normed_eq, ← ball_add_zero]
      exact add_subset_add_left ((subset_tsupport f).trans hf_supp)))).trans
      ((closure_thickening_subset_cthickening _ _).trans (cthickening_mono (min_le_right _ _) _))
  let ω : 𝓓(Ω, F) := ⟨g, ρ.hasCompactSupport_normed.contDiff_convolution_left _ ρ.contDiff_normed
    hf_cont.locallyIntegrable, ψ.hasCompactSupport.isCompact.cthickening.of_isClosed_subset
    (isClosed_tsupport _) hgs, hgs.trans (hδW.trans inter_subset_left)⟩
  have hω_coe : (ω : E → F) = g := TestFunction.coe_mk
  have hω_norm (x : E) : ‖ω x‖ ≤ 1 := by
    simpa [hω_coe] using norm_convolution_lsmul_le_of_forall_norm_le ρ.support_normed_eq.subset
      ρ.nonneg_normed ρ.integral_normed fun y _ ↦ hf_norm y
  have hω_dist (x : E) : ‖f x - ω x‖ ≤ ε / (2 * M_wt) := by
    rw [norm_sub_rev, ← dist_eq_norm, hω_coe]
    exact ρ.dist_normed_convolution_le hf_cont.aestronglyMeasurable fun y hy ↦
      (hfη ((mem_ball.mp hy).trans_le (min_le_left _ _))).le
  have hω_intK : IntegrableOn ω K ν :=
    ⟨ω.continuous.aestronglyMeasurable,
      .restrict_of_bounded (C := 1) hνK.lt_top (ae_of_all _ hω_norm)⟩
  refine ⟨ω, (hω_coe ▸ hgs).trans (hδW.trans inter_subset_right), hω_norm, ?_⟩
  calc ∫ x in K, ‖η x - ω x‖ ∂ν
      ≤ (∫ x in K, ‖η x - f x‖ ∂ν) + ∫ x in K, ‖f x - ω x‖ ∂ν :=
          (integral_mono (hη_intK.sub hω_intK).norm
            ((hη_intK.sub hf_intK).norm.add (hf_intK.sub hω_intK).norm) fun x ↦ by
            simpa using norm_sub_le_norm_sub_add_norm_sub (η x) (f x) (ω x)).trans_eq
            (integral_add (hη_intK.sub hf_intK).norm (hf_intK.sub hω_intK).norm)
    _ ≤ ε / 2 + ν.real K * (ε / (2 * M_wt)) := by
          gcongr
          exact (integral_mono (hf_intK.sub hω_intK).norm (integrableOn_const hνK)
            hω_dist).trans_eq (by simp [smul_eq_mul])
    _ ≤ ε / 2 + M_wt * (ε / (2 * M_wt)) := by gcongr; dsimp [M_wt, Measure.real]; linarith
    _ = ε := by field_simp [hM_pos.ne']; ring

/-- **Local integrability of `θ • ξ` from local integrability of `θ`.** If `M ⊆ E` is Borel
measurable, `ξ : E → ⋀[ℝ]^k E` is Borel measurable with `ξ x = v₁ ∧ ⋯ ∧ vₖ` for an orthonormal
`k`-tuple `v` at `μHE[k]`-almost every `x ∈ (Ω : Set E) ∩ M`, and `θ : E → ℝ` is locally
`(μHE[k].restrict M)`-integrable on `Ω`, then `x ↦ θ x • ξ x` is locally
`(μHE[k].restrict M)`-integrable on `Ω`. -/
theorem locallyIntegrableOn_smul_of_ae_orthonormal {k : ℕ} {Ω : Opens E} {M : Set E}
    {ξ : E → ⋀[ℝ]^k E} {θ : E → ℝ} (hMm : MeasurableSet M) (hξm : Measurable ξ)
    (hξ_orth : ∀ᵐ x ∂μHE[k], x ∈ (Ω : Set E) ∩ M →
      ∃ v : Fin k → E, Orthonormal ℝ v ∧ ξ x = exteriorPower.ιMulti ℝ k v)
    (hθ : LocallyIntegrableOn θ Ω (μHE[k].restrict M)) :
    LocallyIntegrableOn (fun x ↦ θ x • ξ x) Ω (μHE[k].restrict M) := by
  rw [locallyIntegrableOn_iff Ω.isOpen.isLocallyClosed]
  intro K hKΩ hK
  have hθK := hθ.integrableOn_compact_subset hKΩ hK
  have hnorm : ∀ᵐ x ∂(μHE[k].restrict M).restrict K, ‖θ x • ξ x‖ ≤ ‖θ x‖ := by
    rw [Measure.restrict_restrict hK.measurableSet, ae_restrict_iff' (hK.measurableSet.inter hMm)]
    filter_upwards [hξ_orth] with x hx ⟨hxK, hxM⟩
    obtain ⟨v, hv, hξx⟩ := hx ⟨hKΩ hxK, hxM⟩
    rw [norm_smul, hξx, exteriorPower.norm_ιMulti_of_orthonormal hv, mul_one]
  exact hθK.norm.mono' (hθK.aestronglyMeasurable.smul hξm.aestronglyMeasurable) hnorm

private lemma localMass_rectifiableIntegrationCurrent_le_of_measurableSet {k : ℕ} (Ω : Opens E)
    {M : Set E} {ξ : E → ⋀[ℝ]^k E} {θ : E → ℝ} (hMm : MeasurableSet M) (hξm : Measurable ξ)
    (hξ_orth : ∀ᵐ x ∂μHE[k], x ∈ (Ω : Set E) ∩ M →
      ∃ v : Fin k → E, Orthonormal ℝ v ∧ ξ x = exteriorPower.ιMulti ℝ k v)
    (hθ : LocallyIntegrableOn θ Ω (μHE[k].restrict M)) {U : Set E} (hUm : MeasurableSet U) :
    localMass (rectifiableIntegrationCurrent Ω M ξ θ) U ≤
      ∫⁻ x in (Ω : Set E) ∩ U ∩ M, ‖θ x‖ₑ ∂μHE[k] := by
  have hloc := locallyIntegrableOn_smul_of_ae_orthonormal hMm hξm hξ_orth hθ
  refine localMass_le_iff.mpr fun ω hωU hω1 ↦ ?_
  rw [rectifiableIntegrationCurrent_apply hloc]
  have hae_dual : ∀ᵐ x ∂μHE[k], x ∈ (Ω : Set E) ∩ M →
      ‖exteriorPower.formDualEquiv ℝ E k (ξ x)‖ = 1 := by
    filter_upwards [hξ_orth] with x hx hxΩM
    obtain ⟨v, hv, hξx⟩ := hx hxΩM
    rw [hξx, exteriorPower.norm_formDualEquiv_ιMulti, exteriorPower.norm_ιMulti_of_orthonormal hv]
  calc ‖∫ x in (Ω : Set E) ∩ M, θ x * exteriorPower.formDualEquiv ℝ E k (ξ x) (ω x) ∂μHE[k]‖ₑ
      ≤ ∫⁻ x in (Ω : Set E) ∩ M,
          ‖θ x * exteriorPower.formDualEquiv ℝ E k (ξ x) (ω x)‖ₑ ∂μHE[k] :=
        eNorm_integral_le_lintegral_eNorm _
    _ ≤ ∫⁻ x in (Ω : Set E) ∩ M,
          ((Ω : Set E) ∩ U ∩ M).indicator (fun y ↦ ‖θ y‖ₑ) x ∂μHE[k] := by
        refine lintegral_mono_ae ?_
        rw [ae_restrict_iff' (Ω.isOpen.measurableSet.inter hMm)]
        filter_upwards [hae_dual] with x hdual hxΩM
        by_cases hxU : x ∈ U
        · have hx_mem : x ∈ (Ω : Set E) ∩ U ∩ M := ⟨⟨hxΩM.1, hxU⟩, hxΩM.2⟩
          rw [indicator_of_mem hx_mem, eNorm_mul]
          refine mul_le_of_le_one_right bot_le ?_
          rw [← ofReal_norm, ENNReal.ofReal_le_one]
          exact ((exteriorPower.formDualEquiv ℝ E k (ξ x)).le_opNorm (ω x)).trans
            (by rw [hdual hxΩM, one_mul]; exact hω1 x)
        · simp [image_eq_zero_of_notMem_tsupport fun h ↦ hxU (hωU h)]
    _ = ∫⁻ x in (Ω : Set E) ∩ U ∩ M, ‖θ x‖ₑ ∂μHE[k] := by
        have hsub : (Ω : Set E) ∩ U ∩ M ⊆ (Ω : Set E) ∩ M := fun _ hx ↦ ⟨hx.1.1, hx.2⟩
        rw [lintegral_indicator ((Ω.isOpen.measurableSet.inter hUm).inter hMm),
          Measure.restrict_restrict ((Ω.isOpen.measurableSet.inter hUm).inter hMm),
          inter_eq_left.mpr hsub]

/-- **Locally finite mass of rectifiable integration currents.** Under the hypotheses of
`locallyIntegrableOn_smul_of_ae_orthonormal`, `rectifiableIntegrationCurrent Ω M ξ θ` has locally
finite mass on `Ω`. -/
theorem hasLocallyFiniteMass_rectifiableIntegrationCurrent {k : ℕ} (Ω : Opens E) {M : Set E}
    {ξ : E → ⋀[ℝ]^k E} {θ : E → ℝ} (hMm : MeasurableSet M) (hξm : Measurable ξ)
    (hξ_orth : ∀ᵐ x ∂μHE[k], x ∈ (Ω : Set E) ∩ M →
      ∃ v : Fin k → E, Orthonormal ℝ v ∧ ξ x = exteriorPower.ιMulti ℝ k v)
    (hθ : LocallyIntegrableOn θ Ω (μHE[k].restrict M)) :
    HasLocallyFiniteMass (rectifiableIntegrationCurrent Ω M ξ θ) := by
  rw [hasLocallyFiniteMass_iff_localMass_ne_top]
  intro K hK hKΩ
  refine ne_top_of_le_ne_top ?_
    (localMass_rectifiableIntegrationCurrent_le_of_measurableSet Ω hMm hξm hξ_orth hθ
      hK.measurableSet)
  have hset : (Ω : Set E) ∩ K ∩ M = K ∩ M := by
    ext x; simp only [mem_inter_iff]
    exact ⟨fun ⟨⟨_, hxK⟩, hxM⟩ ↦ ⟨hxK, hxM⟩, fun ⟨hxK, hxM⟩ ↦ ⟨⟨hKΩ hxK, hxK⟩, hxM⟩⟩
  rw [hset]
  have hfin := (hθ.integrableOn_compact_subset hKΩ hK).2.ne
  rwa [Measure.restrict_restrict hK.measurableSet] at hfin

private lemma exists_sign_dual_form_on_compact {k : ℕ} {M K : Set E}
    {ξ : E → ⋀[ℝ]^k E} {θ : E → ℝ} (hK : IsCompact K) (hξm : Measurable ξ)
    (hθK : IntegrableOn θ K (μHE[k].restrict M))
    (hae_orth_K : ∀ᵐ x ∂((μHE[k].restrict M).restrict K),
      ‖ξ x‖ = 1 ∧ ‖exteriorPower.formDualEquiv ℝ E k (ξ x)‖ = 1) :
    ∃ η : E → E [⋀^Fin k]→L[ℝ] ℝ,
      AEStronglyMeasurable η (((μHE[k].restrict M).withDensity (fun x ↦ ‖θ x‖ₑ)).restrict K) ∧
      (∀ᵐ x ∂(((μHE[k].restrict M).withDensity (fun x ↦ ‖θ x‖ₑ)).restrict K), ‖η x‖ ≤ 1) ∧
      ∀ᵐ x ∂((μHE[k].restrict M).restrict K),
        θ x * exteriorPower.formDualEquiv ℝ E k (ξ x) (η x) = ‖θ x‖ := by
  let sgn (t : ℝ) : ℝ := if 0 < t then 1 else if t < 0 then -1 else 0
  have hsgn_meas : Measurable sgn :=
    Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const
      (Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
        measurable_const)
  have hsgn_mul (t : ℝ) : t * sgn t = |t| := by
    dsimp [sgn]; split_ifs with h1 h2
    · rw [mul_one, abs_of_pos h1]
    · rw [mul_neg_one, abs_of_neg h2]
    · simp [le_antisymm (not_lt.mp h1) (not_lt.mp h2)]
  have hsgn_abs (t : ℝ) : |sgn t| ≤ 1 := by dsimp [sgn]; split_ifs <;> norm_num
  let η : E → E [⋀^Fin k]→L[ℝ] ℝ :=
    fun x ↦ sgn (θ x) • TauCeti.alternatingFormEquiv E k (ξ x)
  have halt_cont : Continuous (TauCeti.alternatingFormEquiv E k : ⋀[ℝ]^k E → E [⋀^Fin k]→L[ℝ] ℝ) :=
    (TauCeti.alternatingFormEquiv E k).toContinuousLinearEquiv.continuous
  have hη_meas_μ : AEStronglyMeasurable η ((μHE[k].restrict M).restrict K) :=
    (hsgn_meas.comp_aemeasurable hθK.aestronglyMeasurable.aemeasurable).aestronglyMeasurable.smul
      (halt_cont.comp_aestronglyMeasurable hξm.aestronglyMeasurable)
  have hη_le_μ : ∀ᵐ x ∂((μHE[k].restrict M).restrict K), ‖η x‖ ≤ 1 := by
    filter_upwards [hae_orth_K] with x ⟨hξ1, _⟩
    dsimp only [η]; rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul (hsgn_abs (θ x)) ((TauCeti.norm_alternatingFormEquiv_le (ξ x)).trans_eq hξ1)
      (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  refine ⟨η, ?_, ?_, ?_⟩
  · rw [restrict_withDensity hK.measurableSet]
    exact hη_meas_μ.mono_ac (withDensity_absolutelyContinuous _ _)
  · rw [restrict_withDensity hK.measurableSet]
    exact withDensity_absolutelyContinuous _ _ hη_le_μ
  · filter_upwards [hae_orth_K] with x ⟨hξ1, _⟩
    dsimp only [η]
    rw [map_smul, smul_eq_mul, exteriorPower.formDualEquiv_alternatingFormEquiv,
      real_inner_self_eq_norm_sq, hξ1, one_pow, mul_one, hsgn_mul, Real.norm_eq_abs]

private lemma integral_norm_theta_le_eval_add {k : ℕ} (Ω : Opens E) {M K V : Set E}
    {ξ : E → ⋀[ℝ]^k E} {θ : E → ℝ} {η : E → E [⋀^Fin k]→L[ℝ] ℝ}
    {ω : 𝓓(Ω, E [⋀^Fin k]→L[ℝ] ℝ)} {ε : ℝ≥0}
    (hMm : MeasurableSet M) (hK : IsCompact K) (hV_open : IsOpen V) (hKV : K ⊆ V)
    (hVΩ : V ⊆ Ω) (hξm : Measurable ξ)
    (hloc : LocallyIntegrableOn (fun x ↦ θ x • ξ x) Ω (μHE[k].restrict M))
    (hθV : IntegrableOn θ V (μHE[k].restrict M))
    (hae_orth_V : ∀ᵐ x ∂((μHE[k].restrict M).restrict V),
      ‖ξ x‖ = 1 ∧ ‖exteriorPower.formDualEquiv ℝ E k (ξ x)‖ = 1)
    (hνK_fin : ((μHE[k].restrict M).withDensity (fun x ↦ ‖θ x‖ₑ)) K ≠ ⊤)
    (hν_VK_lt : ((μHE[k].restrict M).withDensity (fun x ↦ ‖θ x‖ₑ)) (V \ K) < (ε / 2 : ℝ≥0))
    (hη_meas : AEStronglyMeasurable η
      (((μHE[k].restrict M).withDensity (fun x ↦ ‖θ x‖ₑ)).restrict K))
    (hη_le : ∀ᵐ x ∂(((μHE[k].restrict M).withDensity (fun x ↦ ‖θ x‖ₑ)).restrict K), ‖η x‖ ≤ 1)
    (hpair_η : ∀ᵐ x ∂((μHE[k].restrict M).restrict K),
      θ x * exteriorPower.formDualEquiv ℝ E k (ξ x) (η x) = ‖θ x‖)
    (hωV : tsupport ω ⊆ V) (hω1 : ∀ x, ‖ω x‖ ≤ 1)
    (hω_err : ∫ x in K, ‖η x - ω x‖ ∂((μHE[k].restrict M).withDensity (fun x ↦ ‖θ x‖ₑ)) ≤
      ((ε / 2 : ℝ≥0) : ℝ)) :
    ∫ x in K, ‖θ x‖ ∂(μHE[k].restrict M) ≤ |rectifiableIntegrationCurrent Ω M ξ θ ω| + ε := by
  let ν : Measure E := (μHE[k].restrict M).withDensity (fun x ↦ ‖θ x‖ₑ)
  have hθK : IntegrableOn θ K (μHE[k].restrict M) := hθV.mono_set hKV
  have hae_orth_K := ae_mono (Measure.restrict_mono hKV le_rfl) hae_orth_V
  have hint_pair_V : IntegrableOn
      (fun x ↦ θ x * exteriorPower.formDualEquiv ℝ E k (ξ x) (ω x)) V (μHE[k].restrict M) := by
    have hbd : ∀ᵐ x ∂((μHE[k].restrict M).restrict V),
        ‖θ x * exteriorPower.formDualEquiv ℝ E k (ξ x) (ω x)‖ ≤ ‖θ x‖ := by
      filter_upwards [hae_orth_V] with x ⟨_, hdual1⟩
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _)
        (((exteriorPower.formDualEquiv ℝ E k (ξ x)).le_opNorm (ω x)).trans
          (by rw [hdual1, one_mul]; exact hω1 x))
    have hsm : AEStronglyMeasurable
        (fun x ↦ formVectorPairingCLM E k (ω x) (ξ x)) ((μHE[k].restrict M).restrict V) :=
      Continuous.comp_aestronglyMeasurable₂
        (g := fun (u : E [⋀^Fin k]→L[ℝ] ℝ) (v : ⋀[ℝ]^k E) ↦ formVectorPairingCLM E k u v)
        (formVectorPairingCLM E k).isBoundedBilinearMap.continuous
        ω.continuous.aestronglyMeasurable hξm.aestronglyMeasurable
    exact hθV.norm.mono' (hθV.aestronglyMeasurable.mul hsm) hbd
  have hint_pair_K := hint_pair_V.mono_set hKV
  have hdiff_K : ∫ x in K, ‖θ x‖ ∂(μHE[k].restrict M) -
      ∫ x in K, θ x * exteriorPower.formDualEquiv ℝ E k (ξ x) (ω x) ∂(μHE[k].restrict M) ≤
      ((ε / 2 : ℝ≥0) : ℝ) := by
    rw [← integral_sub hθK.norm hint_pair_K]
    have hle_diff : ∀ᵐ x ∂((μHE[k].restrict M).restrict K),
        ‖θ x‖ - θ x * exteriorPower.formDualEquiv ℝ E k (ξ x) (ω x) ≤
          ‖θ x‖ * ‖η x - ω x‖ := by
      filter_upwards [hpair_η, hae_orth_K] with x hp ⟨_, hdual1⟩
      rw [show ‖θ x‖ - θ x * exteriorPower.formDualEquiv ℝ E k (ξ x) (ω x) =
        θ x * exteriorPower.formDualEquiv ℝ E k (ξ x) (η x - ω x) by rw [← hp, map_sub, mul_sub]]
      refine (le_abs_self _).trans ?_
      rw [abs_mul, ← Real.norm_eq_abs, ← Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left
        (((exteriorPower.formDualEquiv ℝ E k (ξ x)).le_opNorm _).trans (by rw [hdual1, one_mul]))
        (norm_nonneg (θ x))
    have h_toReal (x : E) : (‖θ x‖ₑ).toReal = ‖θ x‖ := by
      rw [← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _)]
    have hint_rhs : IntegrableOn (fun x ↦ ‖θ x‖ * ‖η x - ω x‖) K (μHE[k].restrict M) := by
      have hω_intK : IntegrableOn ω K ν :=
        ⟨ω.continuous.aestronglyMeasurable,
          .restrict_of_bounded (C := 1) hνK_fin.lt_top (ae_of_all _ hω1)⟩
      have hη_intK : IntegrableOn η K ν :=
        ⟨hη_meas, .restrict_of_bounded (C := 1) hνK_fin.lt_top hη_le⟩
      have hnorm_int : Integrable (fun x ↦ ‖η x - ω x‖) (ν.restrict K) := (hη_intK.sub hω_intK).norm
      dsimp only [ν] at hnorm_int
      rw [restrict_withDensity hK.measurableSet,
        integrable_withDensity_iff_integrable_smul₀'
          hθK.aestronglyMeasurable.eNorm (ae_of_all _ fun _ ↦ eNorm_lt_top)] at hnorm_int
      rw [IntegrableOn]; simpa only [h_toReal, smul_eq_mul] using hnorm_int
    calc ∫ x in K, (‖θ x‖ - θ x * exteriorPower.formDualEquiv ℝ E k (ξ x) (ω x))
          ∂(μHE[k].restrict M)
        ≤ ∫ x in K, ‖θ x‖ * ‖η x - ω x‖ ∂(μHE[k].restrict M) :=
          integral_mono_ae (hθK.norm.sub hint_pair_K) hint_rhs hle_diff
      _ = ∫ x in K, ‖η x - ω x‖ ∂ν := by
          change _ = ∫ x, ‖η x - ω x‖
            ∂(((μHE[k].restrict M).withDensity fun x ↦ ‖θ x‖ₑ).restrict K)
          rw [restrict_withDensity hK.measurableSet, integral_withDensity_eq_integral_toReal_smul₀
            hθK.aestronglyMeasurable.eNorm (ae_of_all _ fun _ ↦ eNorm_lt_top)]
          simp only [h_toReal, smul_eq_mul]
      _ ≤ ((ε / 2 : ℝ≥0) : ℝ) := hω_err
  have hT_split : rectifiableIntegrationCurrent Ω M ξ θ ω =
      (∫ x in K, θ x * exteriorPower.formDualEquiv ℝ E k (ξ x) (ω x) ∂(μHE[k].restrict M)) +
      ∫ x in V \ K, θ x * exteriorPower.formDualEquiv ℝ E k (ξ x) (ω x) ∂(μHE[k].restrict M) := by
    rw [rectifiableIntegrationCurrent_apply hloc]
    have h_on_V : ∫ x in (Ω : Set E) ∩ M,
        θ x * exteriorPower.formDualEquiv ℝ E k (ξ x) (ω x) ∂μHE[k] =
        ∫ x in V, θ x * exteriorPower.formDualEquiv ℝ E k (ξ x) (ω x) ∂(μHE[k].restrict M) := by
      rw [Measure.restrict_restrict hV_open.measurableSet,
        ← integral_indicator (Ω.isOpen.measurableSet.inter hMm),
        ← integral_indicator (hV_open.measurableSet.inter hMm)]
      congr 1; ext x
      by_cases hxV : x ∈ V
      · have hxΩ := hVΩ hxV; by_cases hxM : x ∈ M <;> simp [hxV, hxΩ, hxM]
      · simp [hxV, image_eq_zero_of_notMem_tsupport fun h ↦ hxV (hωV h)]
    rw [h_on_V, ← setIntegral_union disjoint_sdiff_self_right
      (hV_open.measurableSet.diff hK.measurableSet) hint_pair_K
      (hint_pair_V.mono_set sdiff_subset), union_sdiff_self, union_eq_right.mpr hKV]
  have htail_le : ‖∫ x in V \ K,
      θ x * exteriorPower.formDualEquiv ℝ E k (ξ x) (ω x) ∂(μHE[k].restrict M)‖ ≤
      ((ε / 2 : ℝ≥0) : ℝ) := by
    have hen : ‖∫ x in V \ K,
        θ x * exteriorPower.formDualEquiv ℝ E k (ξ x) (ω x) ∂(μHE[k].restrict M)‖ₑ ≤
        ν (V \ K) := by
      rw [withDensity_apply _ (hV_open.measurableSet.diff hK.measurableSet)]
      refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono_ae ?_)
      filter_upwards [ae_mono (Measure.restrict_mono sdiff_subset le_rfl) hae_orth_V] with x
        ⟨_, hdual1⟩
      rw [eNorm_mul]
      refine mul_le_of_le_one_right (bot_le : 0 ≤ ‖θ x‖ₑ) ?_
      rw [← ofReal_norm, ENNReal.ofReal_le_one]
      exact ((exteriorPower.formDualEquiv ℝ E k (ξ x)).le_opNorm (ω x)).trans
        (by rw [hdual1, one_mul]; exact hω1 x)
    have hlt := hen.trans_lt hν_VK_lt
    rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal] at hlt
    exact (ENNReal.ofReal_le_ofReal_iff (NNReal.coe_nonneg _)).mp hlt.le
  rw [Real.norm_eq_abs] at htail_le
  have hhalf : ((ε / 2 : ℝ≥0) : ℝ) + ((ε / 2 : ℝ≥0) : ℝ) = (ε : ℝ) := by push_cast; ring
  linarith [hdiff_K, hT_split, (abs_le.mp htail_le).1,
    le_abs_self (rectifiableIntegrationCurrent Ω M ξ θ ω), hhalf]

private lemma setLIntegral_compact_le_localMass {k : ℕ} (Ω : Opens E) {M : Set E}
    {ξ : E → ⋀[ℝ]^k E} {θ : E → ℝ} (hMm : MeasurableSet M) (hξm : Measurable ξ)
    (hξ_orth : ∀ᵐ x ∂μHE[k], x ∈ (Ω : Set E) ∩ M →
      ∃ v : Fin k → E, Orthonormal ℝ v ∧ ξ x = exteriorPower.ιMulti ℝ k v)
    (hθ : LocallyIntegrableOn θ Ω (μHE[k].restrict M)) {U : Set E} (hU : IsOpen U)
    {K : Set E} (hK : IsCompact K) (hKW : K ⊆ (Ω : Set E) ∩ U) :
    ∫⁻ x in K ∩ M, ‖θ x‖ₑ ∂μHE[k] ≤ localMass (rectifiableIntegrationCurrent Ω M ξ θ) U := by
  have hloc := locallyIntegrableOn_smul_of_ae_orthonormal hMm hξm hξ_orth hθ
  obtain ⟨W₀, hW₀_open, hKW₀, hclW₀_sub, hclW₀_comp⟩ :=
    exists_open_between_and_isCompact_closure hK (Ω.isOpen.inter hU) hKW
  have hθ_clW₀ : IntegrableOn θ (closure W₀) (μHE[k].restrict M) :=
    hθ.integrableOn_compact_subset (hclW₀_sub.trans inter_subset_left) hclW₀_comp
  let ν : Measure E := (μHE[k].restrict M).withDensity (fun x ↦ ‖θ x‖ₑ)
  let ν₀ : Measure E := ν.restrict (closure W₀)
  have hν_clW₀ : ν (closure W₀) ≠ ⊤ := by
    rw [withDensity_apply _ hclW₀_comp.measurableSet]; exact hθ_clW₀.2.ne
  have : IsFiniteMeasure ν₀ := isFiniteMeasure_restrict.mpr hν_clW₀
  have hνK_fin : ν K ≠ ⊤ :=
    ne_top_of_le_ne_top hν_clW₀ (measure_mono (hKW₀.trans subset_closure))
  have hθK : IntegrableOn θ K (μHE[k].restrict M) := hθ_clW₀.mono_set (hKW₀.trans subset_closure)
  have hae_orth_W₀ : ∀ᵐ x ∂((μHE[k].restrict M).restrict (closure W₀)),
      ‖ξ x‖ = 1 ∧ ‖exteriorPower.formDualEquiv ℝ E k (ξ x)‖ = 1 := by
    rw [Measure.restrict_restrict hclW₀_comp.measurableSet,
      ae_restrict_iff' (hclW₀_comp.measurableSet.inter hMm)]
    filter_upwards [hξ_orth] with x hx ⟨hxW, hxM⟩
    obtain ⟨v, hv, hξx⟩ := hx ⟨(hclW₀_sub hxW).1, hxM⟩
    rw [hξx, exteriorPower.norm_formDualEquiv_ιMulti, exteriorPower.norm_ιMulti_of_orthonormal hv]
    exact ⟨rfl, rfl⟩
  obtain ⟨η, hη_meas, hη_le, hpair_η⟩ := exists_sign_dual_form_on_compact hK hξm hθK
    (ae_mono (Measure.restrict_mono (hKW₀.trans subset_closure) le_rfl) hae_orth_W₀)
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hε2 : (0 : ℝ≥0) < ε / 2 := half_pos hε
  have : ν₀.OuterRegular := inferInstance
  obtain ⟨V₀, hKV₀, hV₀_open, hV₀_lt⟩ := K.exists_isOpen_lt_of_lt (ν₀ K + (ε / 2 : ℝ≥0))
    (ENNReal.lt_add_right (measure_ne_top ν₀ K) (ENNReal.coe_pos.mpr hε2).ne')
  let V : Set E := V₀ ∩ W₀
  have hV_open : IsOpen V := hV₀_open.inter hW₀_open
  have hKV : K ⊆ V := subset_inter hKV₀ hKW₀
  have hVW₀ : V ⊆ W₀ := inter_subset_right
  have hν_VK_lt : ν (V \ K) < (ε / 2 : ℝ≥0) := by
    rw [show ν (V \ K) = ν₀ (V \ K) by
      rw [Measure.restrict_apply (hV_open.measurableSet.diff hK.measurableSet),
        inter_eq_left.mpr (sdiff_subset.trans (hVW₀.trans subset_closure))]]
    have hadd : ν₀ V₀ = ν₀ K + ν₀ (V₀ \ K) := by
      rw [← measure_union disjoint_sdiff_self_right (hV₀_open.measurableSet.diff hK.measurableSet),
        union_sdiff_self, union_eq_right.mpr hKV₀]
    rw [hadd] at hV₀_lt
    exact (measure_mono (sdiff_le_sdiff_right inter_subset_left)).trans_lt
      ((ENNReal.add_lt_add_iff_left (measure_ne_top ν₀ K)).mp hV₀_lt)
  obtain ⟨ω, hωV, hω1, hω_err⟩ := approx_unit_ball_testFunction Ω hV_open ν hK
    (subset_inter (hKW.trans inter_subset_left) hKV) hνK_fin hη_meas hη_le
    (ε := ((ε / 2 : ℝ≥0) : ℝ)) (NNReal.coe_pos.mpr hε2)
  have hmain_real := integral_norm_theta_le_eval_add Ω hMm hK hV_open hKV
    (hVW₀.trans (subset_closure.trans (hclW₀_sub.trans inter_subset_left))) hξm hloc
    (hθ_clW₀.mono_set (hVW₀.trans subset_closure))
    (ae_mono (Measure.restrict_mono (hVW₀.trans subset_closure) le_rfl) hae_orth_W₀)
    hνK_fin hν_VK_lt hη_meas hη_le hpair_η hωV hω1 hω_err
  rw [← Measure.restrict_restrict hK.measurableSet, ← ofReal_integral_norm_eq_lintegral_eNorm hθK]
  calc ENNReal.ofReal (∫ x in K, ‖θ x‖ ∂(μHE[k].restrict M))
      ≤ ENNReal.ofReal (|rectifiableIntegrationCurrent Ω M ξ θ ω| + (ε : ℝ)) :=
        ENNReal.ofReal_le_ofReal hmain_real
    _ = ‖rectifiableIntegrationCurrent Ω M ξ θ ω‖ₑ + (ε : ℝ≥0∞) := by
        rw [ENNReal.ofReal_add (abs_nonneg _) (NNReal.coe_nonneg ε),
          Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_coe_nnreal]
    _ ≤ localMass (rectifiableIntegrationCurrent Ω M ξ θ) U + ε := by
        gcongr
        exact enorm_le_localMass
          (hωV.trans (hVW₀.trans (subset_closure.trans (hclW₀_sub.trans inter_subset_right)))) hω1

/-- **Exact local comass–mass formula for rectifiable integration currents.** For every open set
`U ⊆ E`, `localMass (rectifiableIntegrationCurrent Ω M ξ θ) U` equals
`∫⁻ x in (Ω : Set E) ∩ U ∩ M, ‖θ x‖ₑ ∂μHE[k]`. -/
theorem localMass_rectifiableIntegrationCurrent {k : ℕ} (Ω : Opens E) {M : Set E}
    {ξ : E → ⋀[ℝ]^k E} {θ : E → ℝ} (hMm : MeasurableSet M) (hξm : Measurable ξ)
    (hξ_orth : ∀ᵐ x ∂μHE[k], x ∈ (Ω : Set E) ∩ M →
      ∃ v : Fin k → E, Orthonormal ℝ v ∧ ξ x = exteriorPower.ιMulti ℝ k v)
    (hθ : LocallyIntegrableOn θ Ω (μHE[k].restrict M)) {U : Set E} (hU : IsOpen U) :
    localMass (rectifiableIntegrationCurrent Ω M ξ θ) U =
      ∫⁻ x in (Ω : Set E) ∩ U ∩ M, ‖θ x‖ₑ ∂μHE[k] := by
  refine le_antisymm (localMass_rectifiableIntegrationCurrent_le_of_measurableSet Ω hMm hξm
    hξ_orth hθ hU.measurableSet) ?_
  obtain ⟨C, hCc, hCW, hCU, hCm⟩ := (Ω.isOpen.inter hU).exists_iUnion_isClosed
  let K (n : ℕ) : Set E := C n ∩ closedBall (0 : E) n
  have hKm_M : Monotone (fun n ↦ K n ∩ M) := fun m n hmn ↦ inter_subset_inter_left M
    (inter_subset_inter (hCm hmn) (closedBall_subset_closedBall (by exact_mod_cast hmn)))
  have hKW (n : ℕ) : K n ⊆ (Ω : Set E) ∩ U := inter_subset_left.trans (hCW n)
  have hKU : (⋃ n, K n ∩ M) = (Ω : Set E) ∩ U ∩ M := by
    rw [← iUnion_inter]
    refine congrArg (· ∩ M) (Subset.antisymm (iUnion_subset hKW) fun x hx ↦ ?_)
    rw [← hCU, mem_iUnion] at hx; obtain ⟨m, hm⟩ := hx
    obtain ⟨j, hj⟩ := exists_nat_ge ‖x‖
    exact mem_iUnion.mpr ⟨max m j, hCm (le_max_left m j) hm,
      mem_closedBall_zero_iff.mpr (hj.trans (by exact_mod_cast le_max_right m j))⟩
  rw [← hKU, setLIntegral_iUnion_of_directed _ hKm_M.directed_le]
  exact iSup_le fun n ↦ setLIntegral_compact_le_localMass Ω hMm hξm hξ_orth hθ hU
    ((isCompact_closedBall 0 _).inter_left (hCc n)) (hKW n)

/-- **Exact global comass–mass formula for rectifiable integration currents.** -/
theorem mass_rectifiableIntegrationCurrent {k : ℕ} (Ω : Opens E) {M : Set E}
    {ξ : E → ⋀[ℝ]^k E} {θ : E → ℝ} (hMm : MeasurableSet M) (hξm : Measurable ξ)
    (hξ_orth : ∀ᵐ x ∂μHE[k], x ∈ (Ω : Set E) ∩ M →
      ∃ v : Fin k → E, Orthonormal ℝ v ∧ ξ x = exteriorPower.ιMulti ℝ k v)
    (hθ : LocallyIntegrableOn θ Ω (μHE[k].restrict M)) :
    mass (rectifiableIntegrationCurrent Ω M ξ θ) = ∫⁻ x in (Ω : Set E) ∩ M, ‖θ x‖ₑ ∂μHE[k] := by
  rw [← localMass_univ, localMass_rectifiableIntegrationCurrent Ω hMm hξm hξ_orth hθ isOpen_univ,
    inter_univ]

/-- **Exact mass Radon measure of rectifiable integration currents.** Pushing forward
`Distribution.massMeasure (rectifiableIntegrationCurrent Ω M ξ θ)` from `Ω` to `E` yields
`(μHE[k].restrict ((Ω : Set E) ∩ M)).withDensity (fun x ↦ ‖θ x‖ₑ)`. -/
theorem map_massMeasure_rectifiableIntegrationCurrent {k : ℕ} (Ω : Opens E) {M : Set E}
    {ξ : E → ⋀[ℝ]^k E} {θ : E → ℝ} (hMm : MeasurableSet M) (hξm : Measurable ξ)
    (hξ_orth : ∀ᵐ x ∂μHE[k], x ∈ (Ω : Set E) ∩ M →
      ∃ v : Fin k → E, Orthonormal ℝ v ∧ ξ x = exteriorPower.ιMulti ℝ k v)
    (hθ : LocallyIntegrableOn θ Ω (μHE[k].restrict M)) :
    Measure.map (Subtype.val : Ω → E) (massMeasure (rectifiableIntegrationCurrent Ω M ξ θ)) =
      (μHE[k].restrict ((Ω : Set E) ∩ M)).withDensity (fun x ↦ ‖θ x‖ₑ) := by
  have := Ω.isOpen.locallyCompactSpace
  have hfin := hasLocallyFiniteMass_rectifiableIntegrationCurrent Ω hMm hξm hξ_orth hθ
  let hemb : MeasurableEmbedding (Subtype.val : Ω → E) :=
    Ω.isOpen.isOpenEmbedding_subtypeVal.measurableEmbedding
  have hrange : range (Subtype.val : Ω → E) = (Ω : Set E) := Subtype.range_coe
  let ν : Measure Ω := Measure.comap Subtype.val
    ((μHE[k].restrict ((Ω : Set E) ∩ M)).withDensity (fun x ↦ ‖θ x‖ₑ))
  have : IsLocallyFiniteMeasure ν := ⟨fun x ↦ by
    obtain ⟨r, hr, hrΩ⟩ := nhds_basis_closedBall.mem_iff.mp (Ω.isOpen.mem_nhds x.2)
    refine ⟨(Subtype.val : Ω → E) ⁻¹' ball x.1 r,
      continuous_subtype_val.continuousAt.preimage_mem_nhds (ball_mem_nhds x.1 hr), ?_⟩
    rw [Measure.comap_apply _ Subtype.val_injective hemb.measurableSet_image' _
        (isOpen_ball.preimage continuous_subtype_val).measurableSet,
      image_preimage_eq_of_subset (hrange.symm ▸ ball_subset_closedBall.trans hrΩ),
      withDensity_apply _ isOpen_ball.measurableSet,
      Measure.restrict_restrict isOpen_ball.measurableSet]
    refine lt_of_le_of_lt ?_ (hθ.integrableOn_compact_subset hrΩ (isCompact_closedBall x.1 r)).2
    rw [Measure.restrict_restrict (isCompact_closedBall x.1 r).measurableSet]
    exact lintegral_mono_set fun y hy ↦ ⟨ball_subset_closedBall hy.1, hy.2.2⟩⟩
  have : ν.Regular := inferInstance
  have hν_eq : ν = massMeasure (rectifiableIntegrationCurrent Ω M ξ θ) := by
    refine eq_massMeasure_of_preimage_coe hfin ν fun U hU ↦ ?_
    rw [Measure.comap_apply _ Subtype.val_injective hemb.measurableSet_image' _
      (hU.preimage continuous_subtype_val).measurableSet]
    have himg : (Subtype.val : Ω → E) '' ((Subtype.val : Ω → E) ⁻¹' U) = (Ω : Set E) ∩ U := by
      ext y; exact ⟨by rintro ⟨⟨z, hzΩ⟩, hzU, rfl⟩; exact ⟨hzΩ, hzU⟩,
        fun ⟨hyΩ, hyU⟩ ↦ ⟨⟨y, hyΩ⟩, hyU, rfl⟩⟩
    rw [himg, withDensity_apply _ (Ω.isOpen.inter hU).measurableSet,
      Measure.restrict_restrict (Ω.isOpen.inter hU).measurableSet,
      localMass_rectifiableIntegrationCurrent Ω hMm hξm hξ_orth hθ hU]
    congr 2; ext y; simp only [mem_inter_iff]; tauto
  rw [← hν_eq, hemb.map_comap, Measure.restrict_eq_self_of_ae_mem]
  have hae : ∀ᵐ y ∂(μHE[k].restrict ((Ω : Set E) ∩ M)), y ∈ range (Subtype.val : Ω → E) := by
    rw [hrange, ae_restrict_iff' (Ω.isOpen.measurableSet.inter hMm)]
    exact Eventually.of_forall fun _ hy ↦ hy.1
  exact withDensity_absolutelyContinuous _ _ hae

/-- Local integrability of `θ • ξ` against `μHE[k].restrict M` on `Ω` for a simple unit `k`-vector
orientation `ξ` implies local integrability of the scalar multiplicity `θ`. -/
theorem locallyIntegrableOn_of_locallyIntegrableOn_smul {k : ℕ} {Ω : Opens E} {M : Set E}
    {ξ : E → ⋀[ℝ]^k E} {θ : E → ℝ} (hMm : MeasurableSet M)
    (hξo : MeasureTheory.IsSimpleUnitOrientationOn k Ω M ξ) (hθm : Measurable θ)
    (hloc : LocallyIntegrableOn (fun x ↦ θ x • ξ x) Ω (μHE[k].restrict M)) :
    LocallyIntegrableOn θ Ω (μHE[k].restrict M) := by
  rw [locallyIntegrableOn_iff Ω.isOpen.isLocallyClosed]
  intro K hKΩ hK
  have hlocK := hloc.integrableOn_compact_subset hKΩ hK
  have hnorm : ∀ᵐ x ∂(μHE[k].restrict M).restrict K, ‖θ x‖ ≤ ‖θ x • ξ x‖ := by
    rw [Measure.restrict_restrict hK.measurableSet, ae_restrict_iff' (hK.measurableSet.inter hMm)]
    filter_upwards [hξo.ae_norm_eq_one] with x hx ⟨hxK, hxM⟩
    rw [norm_smul, (hx ⟨hKΩ hxK, hxM⟩).1, mul_one]
  exact hlocK.norm.mono' hθm.aestronglyMeasurable hnorm

/-- Every rectifiable `k`-current on `Ω` has locally finite mass on `Ω`. -/
theorem IsRectifiableCurrentOn.hasLocallyFiniteMass {k : ℕ} {Ω : Opens E}
    {T : 𝓓(Ω, E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ} (hT : IsRectifiableCurrentOn k Ω T) :
    HasLocallyFiniteMass T := by
  obtain ⟨M, ξ, θ, hMm, _, _, hξm, hξo, hθm, hloc, rfl⟩ := hT
  exact hasLocallyFiniteMass_rectifiableIntegrationCurrent Ω hMm hξm
    (hξo.2.mono fun _ hx hxΩM ↦ let ⟨_, v, _, hv, _, hξx⟩ := hx hxΩM; ⟨v, hv, hξx⟩)
    (locallyIntegrableOn_of_locallyIntegrableOn_smul hMm hξo hθm hloc)

/-- Every integer-multiplicity rectifiable `k`-current on `Ω` has locally finite mass on `Ω`. -/
theorem IsIntegerRectifiableCurrentOn.hasLocallyFiniteMass {k : ℕ} {Ω : Opens E}
    {T : 𝓓(Ω, E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ} (hT : IsIntegerRectifiableCurrentOn k Ω T) :
    HasLocallyFiniteMass T :=
  hT.isRectifiableCurrentOn.hasLocallyFiniteMass

/-- **Integral `k`-currents are locally normal.** Every integral `k`-current on `Ω` satisfies
`Distribution.IsLocallyNormal`. -/
theorem IsIntegralCurrentOn.isLocallyNormal {k : ℕ} {Ω : Opens E}
    {T : 𝓓(Ω, E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ} (hT : IsIntegralCurrentOn Ω T) :
    IsLocallyNormal T := by
  cases k with
  | zero =>
    exact isLocallyNormal_finZero_iff.mpr (IsIntegerRectifiableCurrentOn.hasLocallyFiniteMass hT)
  | succ m =>
    exact isLocallyNormal_succ_iff.mpr ⟨hT.1.hasLocallyFiniteMass, hT.2.hasLocallyFiniteMass⟩

/-- Every integral `k`-current whose distributional support is a compact subset of `Ω` is normal. -/
theorem IsIntegralCurrentOn.isNormal_of_isCompact_dsupport {k : ℕ} {Ω : Opens E}
    {T : 𝓓(Ω, E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ} (hT : IsIntegralCurrentOn Ω T)
    (hc : IsCompact (dsupport T)) (hΩ : dsupport T ⊆ Ω) : IsNormal T :=
  hT.isLocallyNormal.isNormal hc hΩ

end MassRepresentation

end Distribution
