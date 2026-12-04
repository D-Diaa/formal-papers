module

public import PaperLib.Probability.CentralLimitTheorem.MartingaleArray
public import PaperLib.Probability.CentralLimitTheorem.MartingaleLindeberg
public import PaperLib.Probability.CentralLimitTheorem.StableConvergence
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Probability.ConditionalProbability

import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
import PaperLib.Probability.StochasticApproximation.HarmonicProduct
import Mathlib.MeasureTheory.Measure.MeasuredSets
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Mixing Convergence Extensions, Multivariate Martingale CLTs, and SA Covariance Matrices

This module extends `MeasureTheory.TendstoMixing` (from
`PaperLib.Probability.CentralLimitTheorem.StableConvergence`) with conditional-probability
equivalence (`MeasureTheory.tendstoMixing_iff_forall_cond`), σ-algebra antitonicity
(`MeasureTheory.TendstoMixing.mono`), filtration-supremum lifting
(`MeasureTheory.TendstoMixing.of_iSup_filtration`), continuous mapping, additive Slutsky,
a.e.-congruence, and limit-law invariance; develops multivariate conditional-Lindeberg martingale
difference array central limit theorems (in distribution and mixing); and studies diffusive and
critical stochastic approximation limiting covariance matrices with their matrix-exponential
integral representations under standard Lean axioms.

## Main declarations

* `MeasureTheory.tendstoMixing_iff_forall_cond`, `MeasureTheory.TendstoMixing.mono`,
  `MeasureTheory.TendstoMixing.of_iSup_filtration`,
  `MeasureTheory.TendstoMixing.continuous_comp`,
  `MeasureTheory.TendstoMixing.add_of_tendstoInMeasure_zero`,
  `MeasureTheory.TendstoMixing.congr_ae`, `MeasureTheory.TendstoMixing.congr_limit_law`:
  conditional-probability characterization, sub-σ-algebra antitonicity, filtration-supremum
  lifting, and continuous-mapping/Slutsky/congruence/limit-law stability for
  `MeasureTheory.TendstoMixing`.
* `ProbabilityTheory.isCondLindebergArray_inner_right`,
  `ProbabilityTheory.IsMartingaleDiffArray.tendstoInDistribution_sum_euclidean_of_condLindeberg`,
  `ProbabilityTheory.IsMartingaleDiffArray.tendstoMixing_sum_multivariate_of_condLindeberg_from`,
  `ProbabilityTheory.IsMartingaleDiffArray.tendstoMixing_sum_multivariate_of_condLindeberg`:
  projection stability of the conditional Lindeberg condition and multivariate martingale
  difference array central limit theorems in distribution and mixing.
* `ProbabilityTheory.diffusiveCovMatrix`, `ProbabilityTheory.diffusiveCovMatrix_def`,
  `ProbabilityTheory.diffusiveCovMatrix_apply`, `ProbabilityTheory.diffusiveCovMatrix_posSemidef`,
  `ProbabilityTheory.criticalCovMatrix`, `ProbabilityTheory.criticalCovMatrix_def`,
  `ProbabilityTheory.criticalCovMatrix_apply`, `ProbabilityTheory.criticalCovMatrix_posSemidef`,
  `ProbabilityTheory.integral_Ioi_exp_mul_mul_exp_transpose_eq`,
  `ProbabilityTheory.tendsto_inv_log_integral_exp_mul_mul_exp_transpose_eq`: diffusive and critical
  limiting covariance matrices, positive semidefiniteness, and matrix-exponential integral limits.
-/

public section

open Filter Finset MeasureTheory Set
open scoped ENNReal Matrix NNReal ProbabilityTheory RealInnerProductSpace Topology symmDiff

namespace MeasureTheory

/-! ### 1. Extensions for `MeasureTheory.TendstoMixing` -/

section MixingExtensions

/-- Conditional-probability characterization of `MeasureTheory.TendstoMixing`: `X` converges
`mG`-mixing along `l` to `Z` under `(P, P')` if and only if `mG ≤ m₀`, each `X i` is
`P`-a.e. measurable, `Z` is `P'`-a.e. measurable, and `X` converges in distribution to `Z` under
every conditional probability measure `P[|F]` for `mG`-measurable events `F` of nonzero
probability. -/
theorem tendstoMixing_iff_forall_cond {ι Ω Ω' E : Type*}
    [TopologicalSpace E] [mE : MeasurableSpace E] [OpensMeasurableSpace E]
    {X : ι → Ω → E} {l : Filter ι} {Z : Ω' → E} {mG : MeasurableSpace Ω}
    [m₀ : MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} [IsProbabilityMeasure P]
    {P' : Measure Ω'} [IsProbabilityMeasure P'] :
    TendstoMixing X l Z mG P P' ↔
      mG ≤ m₀ ∧ (∀ i, AEMeasurable (X i) P) ∧ AEMeasurable Z P' ∧
        ∀ F : Set Ω, MeasurableSet[mG] F → ∀ hPF : P F ≠ 0,
          @TendstoInDistribution ι E Ω' (fun _ ↦ Ω) (fun _ ↦ m₀) _ _ _ _
            X l Z (fun _ ↦ P[|F]) (fun _ ↦ ProbabilityTheory.cond_isProbabilityMeasure hPF)
            P' ‹IsProbabilityMeasure P'› := by
  rw [tendstoMixing_iff, tendstoStablyKernel_iff_forall_cond]
  constructor
  · rintro ⟨⟨hm, hX, _, _, hcond⟩, hZ⟩
    refine ⟨hm, hX, hZ, fun F hF hPF ↦ ?_⟩
    let _ : IsProbabilityMeasure P[|F] := ProbabilityTheory.cond_isProbabilityMeasure hPF
    refine ⟨fun i ↦ (hX i).mono_ac ProbabilityTheory.cond_absolutelyContinuous, hZ, ?_⟩
    have hF' := hcond F hF hPF
    have hbind : (P[|F]).bind (fun _ : Ω ↦ P'.map Z) = P'.map Z := by simp [Measure.bind_const]
    have hfn : (fun i ↦ (⟨(P[|F]).map (X i), inferInstance⟩ : ProbabilityMeasure E)) =
        fun i ↦ ((P[|F]).map (X i)).toProbabilityMeasure :=
      funext fun i ↦ ProbabilityMeasure.toMeasure_injective (by simp)
    have hlim : (⟨P'.map Z, inferInstance⟩ : ProbabilityMeasure E) =
        @Measure.toProbabilityMeasure E mE ((P[|F]).bind (fun _ ↦ P'.map Z)) (by
          exact isProbabilityMeasure_bind measurable_const.aemeasurable
            (ae_of_all _ fun _ ↦ inferInstance)) :=
      ProbabilityMeasure.toMeasure_injective (by simp [hbind])
    rw [hfn, hlim]
    exact hF'
  · rintro ⟨hm, hX, hZ, hcond⟩
    refine ⟨⟨hm, hX, fun _ ↦ inferInstance, fun _ _ ↦ measurable_const,
        fun F hF hPF ↦ ?_⟩, hZ⟩
    let _ : IsProbabilityMeasure P[|F] := ProbabilityTheory.cond_isProbabilityMeasure hPF
    have hbind : (P[|F]).bind (fun _ : Ω ↦ P'.map Z) = P'.map Z := by simp [Measure.bind_const]
    have hfn : (fun i ↦ ((P[|F]).map (X i)).toProbabilityMeasure) =
        fun i ↦ (⟨(P[|F]).map (X i), inferInstance⟩ : ProbabilityMeasure E) :=
      funext fun i ↦ ProbabilityMeasure.toMeasure_injective (by simp)
    have hlim : @Measure.toProbabilityMeasure E mE ((P[|F]).bind (fun _ ↦ P'.map Z)) (by
          exact isProbabilityMeasure_bind measurable_const.aemeasurable
            (ae_of_all _ fun _ ↦ inferInstance)) =
        (⟨P'.map Z, inferInstance⟩ : ProbabilityMeasure E) :=
      ProbabilityMeasure.toMeasure_injective (by simp [hbind])
    rw [hfn, hlim]
    exact (hcond F hF hPF).tendsto

private lemma integral_mul_condExp_eq_integral_condExp_mul {Ω : Type*} {mG : MeasurableSpace Ω}
    [m₀ : MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] (hm : mG ≤ m₀)
    {f g : Ω → ℝ} {C : ℝ} (hf : Integrable f P) (hg_meas : AEStronglyMeasurable g P)
    (hg_bdd : ∀ ω, ‖g ω‖ ≤ C) :
    ∫ ω, f ω * P[g | mG] ω ∂P = ∫ ω, P[f | mG] ω * g ω ∂P := by
  have hg_int : Integrable g P := Integrable.of_bound hg_meas C (ae_of_all _ hg_bdd)
  have hcondg_sm : StronglyMeasurable[mG] (P[g | mG]) := stronglyMeasurable_condExp (m := mG)
  have hcondg_bdd : ∀ᵐ ω ∂P, ‖P[g | mG] ω‖ ≤ C := by
    filter_upwards [ae_bdd_abs_condExp_of_ae_bdd_abs (m := mG) (ae_of_all _ fun ω ↦ by
      simpa only [Real.norm_eq_abs] using hg_bdd ω)] with ω hω
    simpa only [Real.norm_eq_abs] using hω
  have hf_cg_int : Integrable (f * P[g | mG]) P :=
    Integrable.mul_bdd hf (hcondg_sm.mono hm).aestronglyMeasurable hcondg_bdd
  have hcf_g_int : Integrable (P[f | mG] * g) P :=
    Integrable.mul_bdd integrable_condExp hg_meas (ae_of_all _ hg_bdd)
  have h1 : P[f * P[g | mG] | mG] =ᵐ[P] P[f | mG] * P[g | mG] :=
    condExp_mul_of_stronglyMeasurable_right hcondg_sm hf_cg_int hf
  have h2 : P[P[f | mG] * g | mG] =ᵐ[P] P[f | mG] * P[g | mG] :=
    condExp_mul_of_stronglyMeasurable_left (stronglyMeasurable_condExp (m := mG)) hcf_g_int hg_int
  have h_lhs : ∫ ω, (f * P[g | mG]) ω ∂P = ∫ ω, P[f * P[g | mG] | mG] ω ∂P :=
    (integral_condExp (μ := P) (m := mG) (f := f * P[g | mG]) hm).symm
  have h_rhs : ∫ ω, (P[f | mG] * g) ω ∂P = ∫ ω, P[P[f | mG] * g | mG] ω ∂P :=
    (integral_condExp (μ := P) (m := mG) (f := P[f | mG] * g) hm).symm
  exact (h_lhs.trans (integral_congr_ae h1)).trans (h_rhs.trans (integral_congr_ae h2)).symm

/-- Mixing convergence is antitone in the conditioning σ-algebra. -/
theorem TendstoMixing.mono {ι Ω Ω' E : Type*} {m₁ m₂ : MeasurableSpace Ω}
    [m₀ : MeasurableSpace Ω] {mΩ' : MeasurableSpace Ω'} [TopologicalSpace E]
    [MeasurableSpace E] {P : Measure Ω} [IsFiniteMeasure P]
    (hm : m₁ ≤ m₂) {X : ι → Ω → E} {l : Filter ι} {Z : Ω' → E} {P' : Measure Ω'}
    (h : TendstoMixing X l Z m₂ P P') :
    TendstoMixing X l Z m₁ P P' := by
  rw [tendstoMixing_iff, tendstoStablyKernel_iff] at h ⊢
  rcases h with ⟨⟨hm₂, hX, hprob, _, hlim⟩, hZ⟩
  refine ⟨⟨hm.trans hm₂, hX, hprob, fun _ _ ↦ measurable_const, fun f hf g ↦ ?_⟩, hZ⟩
  have hlim' := hlim (P[f | m₁]) integrable_condExp g
  have heq_lim : ∫ ω, P[f | m₁] ω * (∫ y, g y ∂P'.map Z) ∂P =
      ∫ ω, f ω * (∫ y, g y ∂P'.map Z) ∂P := by
    rw [integral_mul_const, integral_mul_const, integral_condExp (hm.trans hm₂)]
  have heq_i (i : ι) : ∫ ω, f ω * P[fun ω' ↦ g (X i ω') | m₁] ω ∂P =
      ∫ ω, P[f | m₁] ω * P[fun ω' ↦ g (X i ω') | m₂] ω ∂P := by
    by_cases hmeas : AEStronglyMeasurable (fun ω' ↦ g (X i ω')) P
    · have h1 := integral_mul_condExp_eq_integral_condExp_mul (hm.trans hm₂) hf hmeas
        (fun ω' ↦ g.norm_coe_le_norm (X i ω'))
      have h2 := integral_mul_condExp_eq_integral_condExp_mul hm₂
        (integrable_condExp (μ := P) (m := m₁) (f := f)) hmeas
        (fun ω' ↦ g.norm_coe_le_norm (X i ω'))
      rw [condExp_of_stronglyMeasurable hm₂ ((stronglyMeasurable_condExp (m := m₁)).mono hm)
        integrable_condExp] at h2
      exact h1.trans h2.symm
    · have hnot : ¬Integrable (fun ω' ↦ g (X i ω')) P := fun hint ↦ hmeas hint.aestronglyMeasurable
      simp [condExp_of_not_integrable hnot]
  simpa only [heq_lim, heq_i] using hlim'

private lemma abs_integral_cond_sub_le {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {F G : Set Ω} (hF : MeasurableSet F)
    (hG : MeasurableSet G) (hPF : P F ≠ 0) (hPG : P G ≠ 0) {g : Ω → ℝ}
    (hg_meas : AEStronglyMeasurable g P) {M : ℝ} (hg_bd : ∀ ω, |g ω| ≤ M) :
    |∫ ω, g ω ∂P[|F] - ∫ ω, g ω ∂P[|G]| ≤ 2 * M * P.real (G ∆ F) / P.real F := by
  have hPF_pos : 0 < P.real F := ENNReal.toReal_pos hPF (measure_ne_top P F)
  have hPG_pos : 0 < P.real G := ENNReal.toReal_pos hPG (measure_ne_top P G)
  have hg_int : Integrable g P :=
    Integrable.of_mem_Icc (-M) M hg_meas.aemeasurable (.of_forall fun ω ↦ abs_le.mp (hg_bd ω))
  have hcond_eq (S : Set Ω) :
      ∫ ω, g ω ∂P[|S] = (P.real S)⁻¹ * ∫ ω in S, g ω ∂P := by
    change ∫ ω, g ω ∂((P S)⁻¹ • P.restrict S) = _
    rw [integral_smul_measure, smul_eq_mul, Measure.real, ENNReal.toReal_inv]
  rw [hcond_eq F, hcond_eq G]
  have hsplit : (P.real F)⁻¹ * ∫ ω in F, g ω ∂P - (P.real G)⁻¹ * ∫ ω in G, g ω ∂P =
      (P.real F)⁻¹ * (∫ ω in F, g ω ∂P - ∫ ω in G, g ω ∂P) +
        ((P.real F)⁻¹ - (P.real G)⁻¹) * ∫ ω in G, g ω ∂P := by ring
  rw [hsplit]
  have hterm1 : |(P.real F)⁻¹ * (∫ ω in F, g ω ∂P - ∫ ω in G, g ω ∂P)| ≤
      M * P.real (G ∆ F) / P.real F := by
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hPF_pos.le)]
    have hdiff_eq : ∫ ω in F, g ω ∂P - ∫ ω in G, g ω ∂P =
        ∫ ω, (F.indicator g ω - G.indicator g ω) ∂P := by
      rw [integral_sub (hg_int.indicator hF) (hg_int.indicator hG),
        integral_indicator hF, integral_indicator hG]
    have hdiff_le : |∫ ω in F, g ω ∂P - ∫ ω in G, g ω ∂P| ≤ M * P.real (G ∆ F) := by
      rw [hdiff_eq, ← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans ?_
      have hpt : ∀ ω, ‖F.indicator g ω - G.indicator g ω‖ ≤ (G ∆ F).indicator (fun _ ↦ M) ω := by
        intro ω
        rw [Real.norm_eq_abs]
        by_cases h1 : ω ∈ F <;> by_cases h2 : ω ∈ G
        · have hnot : ω ∉ G ∆ F := by simp [Set.mem_symmDiff, h1, h2]
          simp [h1, h2, hnot]
        · have hmem : ω ∈ G ∆ F := by simp [Set.mem_symmDiff, h1, h2]
          simpa [h1, h2, hmem] using hg_bd ω
        · have hmem : ω ∈ G ∆ F := by simp [Set.mem_symmDiff, h1, h2]
          simpa [h1, h2, hmem] using hg_bd ω
        · have hnot : ω ∉ G ∆ F := by simp [Set.mem_symmDiff, h1, h2]
          simp [h1, h2, hnot]
      have hint_ind : Integrable ((G ∆ F).indicator fun _ ↦ M) P :=
        (integrable_const M).indicator (hG.symmDiff hF)
      have hnorm_int : Integrable (fun ω ↦ ‖F.indicator g ω - G.indicator g ω‖) P :=
        ((hg_int.indicator hF).sub (hg_int.indicator hG)).norm
      refine (integral_mono hnorm_int hint_ind hpt).trans_eq ?_
      rw [integral_indicator (hG.symmDiff hF), setIntegral_const, smul_eq_mul, mul_comm]
    calc (P.real F)⁻¹ * |∫ ω in F, g ω ∂P - ∫ ω in G, g ω ∂P|
        ≤ (P.real F)⁻¹ * (M * P.real (G ∆ F)) :=
          mul_le_mul_of_nonneg_left hdiff_le (inv_nonneg.mpr hPF_pos.le)
      _ = M * P.real (G ∆ F) / P.real F := by ring
  have hterm2 : |((P.real F)⁻¹ - (P.real G)⁻¹) * ∫ ω in G, g ω ∂P| ≤
      M * P.real (G ∆ F) / P.real F := by
    have hG_int : |∫ ω in G, g ω ∂P| ≤ M * P.real G := by
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans ?_
      have hbd : ∫ ω in G, ‖g ω‖ ∂P ≤ ∫ _ in G, M ∂P :=
        integral_mono hg_int.norm.restrict (integrable_const M).restrict
          fun ω ↦ by simpa [Real.norm_eq_abs] using hg_bd ω
      simpa only [setIntegral_const, smul_eq_mul, mul_comm] using hbd
    have hsymm : |P.real G - P.real F| ≤ P.real (G ∆ F) := by
      have h1 : P.real F ≤ P.real G + P.real (G ∆ F) := by
        have hsub : F ⊆ G ∪ (G ∆ F) := fun ω hω ↦ by
          by_cases h : ω ∈ G <;> simp [hω, h]
        exact (measureReal_mono hsub (measure_ne_top P _)).trans (measureReal_union_le _ _)
      have h2 : P.real G ≤ P.real F + P.real (G ∆ F) := by
        have hsub : G ⊆ F ∪ (G ∆ F) := fun ω hω ↦ by
          by_cases h : ω ∈ F <;> simp [hω, h]
        exact (measureReal_mono hsub (measure_ne_top P _)).trans (measureReal_union_le _ _)
      exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    have hinv_eq : (P.real F)⁻¹ - (P.real G)⁻¹ = (P.real G - P.real F) / (P.real F * P.real G) := by
      field_simp [hPF_pos.ne', hPG_pos.ne']
    rw [abs_mul, hinv_eq, abs_div, abs_of_pos (mul_pos hPF_pos hPG_pos)]
    calc (|P.real G - P.real F| / (P.real F * P.real G)) * |∫ ω in G, g ω ∂P|
        ≤ (P.real (G ∆ F) / (P.real F * P.real G)) * (M * P.real G) :=
          mul_le_mul (div_le_div_of_nonneg_right hsymm (by positivity)) hG_int
            (abs_nonneg _) (by positivity)
      _ = M * P.real (G ∆ F) / P.real F := by field_simp [hPF_pos.ne', hPG_pos.ne']
  exact (abs_add_le _ _).trans ((add_le_add hterm1 hterm2).trans_eq (by ring))

/-- **Filtration-supremum lifting for mixing convergence**: if `(X_i)` converges mixing to `Z`
with respect to every finite stage `ℱ k` of a filtration `ℱ` on a probability space, then it
converges mixing with respect to the full generated σ-algebra `⨆ k, ℱ k`. -/
theorem TendstoMixing.of_iSup_filtration {ι Ω Ω' E : Type*} [mΩ : MeasurableSpace Ω]
    {mΩ' : MeasurableSpace Ω'} [TopologicalSpace E] [mE : MeasurableSpace E]
    [OpensMeasurableSpace E] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {X : ι → Ω → E} {l : Filter ι} {Z : Ω' → E} {P' : Measure Ω'}
    [IsProbabilityMeasure P']
    (h : ∀ k : ℕ, TendstoMixing X l Z (ℱ k) P P') :
    TendstoMixing X l Z (⨆ k : ℕ, ℱ k) P P' := by
  rw [tendstoMixing_iff_forall_cond]
  have h0 := tendstoMixing_iff_forall_cond.mp (h 0)
  have hX : ∀ i, AEMeasurable (X i) P := h0.2.1
  have hZ : AEMeasurable Z P' := h0.2.2.1
  have hsup_le : (⨆ k : ℕ, (ℱ k : MeasurableSpace Ω)) ≤ mΩ := iSup_le fun k ↦ ℱ.le k
  refine ⟨hsup_le, hX, hZ, fun F hF hPF ↦ ?_⟩
  have hFmΩ : MeasurableSet F := hsup_le _ hF
  have _ : IsProbabilityMeasure P[|F] := ProbabilityTheory.cond_isProbabilityMeasure hPF
  have hXF : ∀ i, AEMeasurable (X i) P[|F] :=
    fun i ↦ (hX i).mono_ac ProbabilityTheory.cond_absolutelyContinuous
  rw [tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ hXF hZ]
  intro f
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hPF_pos : 0 < P.real F := ENNReal.toReal_pos hPF (measure_ne_top P F)
  let M : ℝ := ‖f‖ + 1
  have hM_pos : 0 < M := by positivity
  let δ : ℝ := min (P.real F / 2) (ε * P.real F / (4 * M))
  have hδ_pos : 0 < δ := lt_min (half_pos hPF_pos) (by positivity)
  let C : Set (Set Ω) := ⋃ k : ℕ, {G : Set Ω | @MeasurableSet Ω (ℱ k) G}
  have hC_ring : IsSetRing C :=
    { empty_mem := Set.mem_iUnion.mpr ⟨0, @MeasurableSet.empty Ω (ℱ 0)⟩
      union_mem := fun _ _ hs ht ↦ by
        rcases Set.mem_iUnion.mp hs with ⟨k₁, hk₁⟩
        rcases Set.mem_iUnion.mp ht with ⟨k₂, hk₂⟩
        exact Set.mem_iUnion.mpr ⟨max k₁ k₂,
          @MeasurableSet.union Ω (ℱ (max k₁ k₂)) _ _
            (ℱ.mono (le_max_left k₁ k₂) _ hk₁) (ℱ.mono (le_max_right k₁ k₂) _ hk₂)⟩
      sdiff_mem := fun _ _ hs ht ↦ by
        rcases Set.mem_iUnion.mp hs with ⟨k₁, hk₁⟩
        rcases Set.mem_iUnion.mp ht with ⟨k₂, hk₂⟩
        exact Set.mem_iUnion.mpr ⟨max k₁ k₂,
          @MeasurableSet.diff Ω (ℱ (max k₁ k₂)) _ _
            (ℱ.mono (le_max_left k₁ k₂) _ hk₁) (ℱ.mono (le_max_right k₁ k₂) _ hk₂)⟩ }
  have hC_cov : ∃ D : Set (Set Ω), D.Countable ∧ D ⊆ C ∧ (P.trim hsup_le) (⋃₀ D)ᶜ = 0 :=
    ⟨{Set.univ}, Set.countable_singleton _,
      Set.singleton_subset_iff.mpr (Set.mem_iUnion.mpr ⟨0, @MeasurableSet.univ Ω (ℱ 0)⟩),
      by simp⟩
  have h_gen : (⨆ k : ℕ, (ℱ k : MeasurableSpace Ω)) = MeasurableSpace.generateFrom C :=
    le_antisymm
      (iSup_le fun k _ hs ↦ MeasurableSpace.measurableSet_generateFrom (Set.mem_iUnion.mpr ⟨k, hs⟩))
      (MeasurableSpace.generateFrom_le fun _ hs ↦ by
        rcases Set.mem_iUnion.mp hs with ⟨k, hk⟩
        exact (le_iSup (fun n ↦ (ℱ n : MeasurableSpace Ω)) k) _ hk)
  obtain ⟨G, hGC, hFG_lt⟩ := @MeasureTheory.exists_measure_symmDiff_lt_of_generateFrom_isSetRing Ω
    (⨆ k : ℕ, (ℱ k : MeasurableSpace Ω)) (P.trim hsup_le) inferInstance C hC_ring hC_cov h_gen
    F hF (ENNReal.ofReal δ) (ENNReal.ofReal_pos.mpr hδ_pos)
  rcases Set.mem_iUnion.mp hGC with ⟨K, hGK⟩
  have hG_sup : @MeasurableSet Ω (⨆ k : ℕ, (ℱ k : MeasurableSpace Ω)) G :=
    (le_iSup (fun n ↦ (ℱ n : MeasurableSpace Ω)) K) _ hGK
  have hGmΩ : MeasurableSet G := (ℱ.le K) _ hGK
  have hFG_eq : (P.trim hsup_le) (G ∆ F) = P (G ∆ F) :=
    trim_measurableSet_eq hsup_le (@MeasurableSet.symmDiff Ω (⨆ k : ℕ, ℱ k) _ _ hG_sup hF)
  have hFG_real : P.real (G ∆ F) < δ := by
    rw [hFG_eq] at hFG_lt
    exact ((ENNReal.toReal_lt_toReal (measure_ne_top P _)
      ENNReal.ofReal_ne_top).mpr hFG_lt).trans_eq (ENNReal.toReal_ofReal hδ_pos.le)
  have hPG_pos : 0 < P.real G := by
    have hF_le : P.real F ≤ P.real G + P.real (G ∆ F) := by
      have hsub : F ⊆ G ∪ (G ∆ F) := fun ω hω ↦ by
        by_cases h1 : ω ∈ G <;> simp [hω, h1]
      exact (measureReal_mono hsub (measure_ne_top P _)).trans (measureReal_union_le _ _)
    linarith [hFG_real, show δ ≤ P.real F / 2 from min_le_left _ _]
  have hPG : P G ≠ 0 := fun h0 ↦ by simp [Measure.real, h0] at hPG_pos
  have _ : IsProbabilityMeasure P[|G] := ProbabilityTheory.cond_isProbabilityMeasure hPG
  have hXG : ∀ i, AEMeasurable (X i) P[|G] :=
    fun i ↦ (hX i).mono_ac ProbabilityTheory.cond_absolutelyContinuous
  have hK := (tendstoMixing_iff_forall_cond.mp (h K)).2.2.2 G hGK hPG
  have hG_lim := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ hXG hZ).mp hK f
  obtain hG_ev := (Metric.tendsto_nhds.mp hG_lim) (ε / 2) (half_pos hε)
  refine hG_ev.mono fun i hi ↦ ?_
  have hcond_bd : |∫ ω, f (X i ω) ∂P[|F] - ∫ ω, f (X i ω) ∂P[|G]| < ε / 2 := by
    have hbd := abs_integral_cond_sub_le (M := M) hFmΩ hGmΩ hPF hPG
      (f.continuous.measurable.comp_aemeasurable (hX i)).aestronglyMeasurable
      fun ω ↦ (f.norm_coe_le_norm (X i ω)).trans (by dsimp [M]; linarith)
    have hlt : 2 * M * P.real (G ∆ F) / P.real F < ε / 2 := by
      have h1 : P.real (G ∆ F) < ε * P.real F / (4 * M) :=
        hFG_real.trans_le (min_le_right _ _)
      calc 2 * M * P.real (G ∆ F) / P.real F
          < 2 * M * (ε * P.real F / (4 * M)) / P.real F :=
            div_lt_div_of_pos_right (mul_lt_mul_of_pos_left h1 (by positivity)) hPF_pos
        _ = ε / 2 := by field_simp [hM_pos.ne', hPF_pos.ne']; ring
    exact hbd.trans_lt hlt
  calc dist (∫ ω, f (X i ω) ∂P[|F]) (∫ ω', f (Z ω') ∂P')
      ≤ dist (∫ ω, f (X i ω) ∂P[|F]) (∫ ω, f (X i ω) ∂P[|G]) +
          dist (∫ ω, f (X i ω) ∂P[|G]) (∫ ω', f (Z ω') ∂P') := dist_triangle _ _ _
    _ = |∫ ω, f (X i ω) ∂P[|F] - ∫ ω, f (X i ω) ∂P[|G]| +
          dist (∫ ω, f (X i ω) ∂P[|G]) (∫ ω', f (Z ω') ∂P') := by rw [Real.dist_eq]
    _ < ε / 2 + ε / 2 := add_lt_add hcond_bd hi
    _ = ε := add_halves ε

/-- Continuous mapping theorem for `MeasureTheory.TendstoMixing`. -/
theorem TendstoMixing.continuous_comp {ι Ω Ω' E F : Type*} {m : MeasurableSpace Ω}
    [MeasurableSpace Ω] {mΩ' : MeasurableSpace Ω'}
    [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    [TopologicalSpace F] [MeasurableSpace F] [BorelSpace F]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ι → Ω → E} {l : Filter ι} {Z : Ω' → E} {P' : Measure Ω'}
    [IsProbabilityMeasure P']
    (h : TendstoMixing X l Z m P P') {g : E → F} (hg : Continuous g) :
    TendstoMixing (fun i ω ↦ g (X i ω)) l (g ∘ Z) m P P' := by
  rw [tendstoMixing_iff_forall_cond] at h ⊢
  rcases h with ⟨hm, hX, hZ, hcond⟩
  refine ⟨hm, fun i ↦ hg.measurable.comp_aemeasurable (hX i),
    hg.measurable.comp_aemeasurable hZ, fun A hA hPA ↦ ?_⟩
  let _ : IsProbabilityMeasure P[|A] := ProbabilityTheory.cond_isProbabilityMeasure hPA
  exact (hcond A hA hPA).continuous_comp hg

private lemma cond_measureReal_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] {F : Set Ω} (hPF : P F ≠ 0) (s : Set Ω) :
    (P[|F]).real s ≤ (P.real F)⁻¹ * P.real s := by
  have hle : (P[|F]) s ≤ (P F)⁻¹ * P s := by
    change ((P F)⁻¹ • P.restrict F) s ≤ (P F)⁻¹ * P s
    rw [smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (Measure.restrict_le_self s) bot_le
  simpa only [Measure.real, ENNReal.toReal_mul, ENNReal.toReal_inv] using
    ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hPF) (measure_ne_top P s)) hle

/-- Additive Slutsky stability for `MeasureTheory.TendstoMixing`: if `X` converges mixing to
`Z` with respect to `m` and `Y` converges in `P`-probability to `0`, then `X + Y` converges mixing
to `Z` with respect to `m`. -/
theorem TendstoMixing.add_of_tendstoInMeasure_zero {ι Ω Ω' E : Type*} {m : MeasurableSpace Ω}
    [MeasurableSpace Ω] {mΩ' : MeasurableSpace Ω'} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : ι → Ω → E} {l : Filter ι} [l.IsCountablyGenerated]
    {Z : Ω' → E} {P' : Measure Ω'} [IsProbabilityMeasure P']
    (h : TendstoMixing X l Z m P P')
    (hY_meas : ∀ i, AEMeasurable (Y i) P)
    (hY_zero : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ P.real {ω | ε ≤ ‖Y i ω‖}) l (𝓝 0)) :
    TendstoMixing (fun i ω ↦ X i ω + Y i ω) l Z m P P' := by
  rw [tendstoMixing_iff_forall_cond] at h ⊢
  rcases h with ⟨hm, hX, hZ, hcond⟩
  refine ⟨hm, fun i ↦ (hX i).add (hY_meas i), hZ, fun F hF hPF ↦ ?_⟩
  let _ : IsProbabilityMeasure P[|F] := ProbabilityTheory.cond_isProbabilityMeasure hPF
  exact (hcond F hF hPF).add_of_tendstoInMeasure_zero
    (fun i ↦ (hY_meas i).mono_ac ProbabilityTheory.cond_absolutelyContinuous)
    fun ε hε ↦ squeeze_zero (fun _ ↦ measureReal_nonneg)
      (fun i ↦ cond_measureReal_le hPF {ω | ε ≤ ‖Y i ω‖})
      (by simpa only [mul_zero] using (hY_zero ε hε).const_mul (P.real F)⁻¹)

/-- Eventual a.e.-congruence invariance for `MeasureTheory.TendstoMixing`. -/
theorem TendstoMixing.congr_ae {ι Ω Ω' E : Type*} {m : MeasurableSpace Ω}
    [MeasurableSpace Ω] {mΩ' : MeasurableSpace Ω'} [TopologicalSpace E]
    [MeasurableSpace E] {P : Measure Ω}
    {X Y : ι → Ω → E} {l : Filter ι} {Z : Ω' → E} {P' : Measure Ω'}
    (h : TendstoMixing X l Z m P P')
    (hXY : ∀ᶠ i in l, X i =ᵐ[P] Y i) (hY : ∀ i, AEMeasurable (Y i) P) :
    TendstoMixing Y l Z m P P' :=
  tendstoMixing_iff.mpr ⟨h.tendstoStablyKernel.congr' hY hXY, (tendstoMixing_iff.mp h).2⟩

/-- Limit-law replacement invariance for `MeasureTheory.TendstoMixing`. -/
theorem TendstoMixing.congr_limit_law {ι Ω Ω₁ Ω₂ E : Type*} {m : MeasurableSpace Ω}
    [MeasurableSpace Ω] [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [TopologicalSpace E] [MeasurableSpace E] {P : Measure Ω}
    {X : ι → Ω → E} {l : Filter ι} {Z₁ : Ω₁ → E} {P₁ : Measure Ω₁}
    {Z₂ : Ω₂ → E} {P₂ : Measure Ω₂}
    (h : TendstoMixing X l Z₁ m P P₁) (hlaw : P₁.map Z₁ = P₂.map Z₂)
    (hZ₂ : AEMeasurable Z₂ P₂) :
    TendstoMixing X l Z₂ m P P₂ := by
  rw [tendstoMixing_iff] at h ⊢
  refine ⟨?_, hZ₂⟩
  rw [← hlaw]
  exact h.1

end MixingExtensions

end MeasureTheory

namespace ProbabilityTheory

/-! ### 1. Multivariate Conditional-Lindeberg CLTs -/

section MultivariateConditionalLindeberg

private lemma integrable_norm_sq_mul_indicator {Ω F : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] [NormedAddCommGroup F] {f : Ω → F} (hf : MemLp f 2 P)
    (ε : ℝ) :
    Integrable (fun ω ↦ ‖f ω‖ ^ 2 * Set.indicator {ω' | ε < ‖f ω'‖} 1 ω) P := by
  have hs : NullMeasurableSet {ω' | ε < ‖f ω'‖} P :=
    nullMeasurableSet_lt aemeasurable_const hf.aestronglyMeasurable.norm.aemeasurable
  refine ((hf.integrable_norm_pow (by norm_num)).bdd_mul (c := (1 : ℝ))
    ((integrable_const (1 : ℝ)).integrableOn.integrable_indicator₀ hs).1
    (.of_forall fun ω ↦ ?_)).congr (.of_forall fun ω ↦ mul_comm _ _)
  rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)]
  by_cases hω : ε < ‖f ω‖ <;> simp [hω]

/-- **Norm-to-projection conditional Lindeberg stability**: on any real inner product space `E`,
if an `L²` triangular array `Ξ` satisfies the norm-level conditional Lindeberg condition, then
every directional scalar projection `(n, j, ω) ↦ ⟪Ξ n j ω, u⟫` satisfies
`ProbabilityTheory.IsCondLindebergArray`. -/
theorem isCondLindebergArray_inner_right {Ω : ℕ → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Ξ : (n : ℕ) → ℕ → Ω n → E} {ℱ : (n : ℕ) → Filtration ℕ (mΩ n)} {k : ℕ → ℕ}
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsFiniteMeasure (P n)]
    (hLp : ∀ n, ∀ j < k n, MemLp (Ξ n j) 2 (P n))
    (hL : ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ →
      Tendsto (fun n ↦ (P n).real {ω | δ ≤ ∑ j ∈ Finset.range (k n),
        ((P n)[fun ω' ↦ ‖Ξ n j ω'‖ ^ 2 *
          Set.indicator {ω'' | ε < ‖Ξ n j ω''‖} 1 ω' | ℱ n j]) ω}) atTop (𝓝 0))
    (u : E) :
    IsCondLindebergArray (fun n j ω ↦ ⟪Ξ n j ω, u⟫) ℱ k P := by
  rw [isCondLindebergArray_iff]; intro ε hε δ hδ
  by_cases hu : u = 0
  · subst hu; simp [not_le_of_gt hδ]
  · have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
    let ε' : ℝ := ε / ‖u‖
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_)
      (hL ε' (div_pos hε hu_pos) (δ / ‖u‖ ^ 2) (div_pos hδ (sq_pos_of_pos hu_pos)))
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    have hall : ∀ j : Fin (k n), ∀ᵐ ω ∂P n,
        ((P n)[fun ω' ↦ ⟪Ξ n j.1 ω', u⟫ ^ 2 *
          Set.indicator {ω'' | ε < |⟪Ξ n j.1 ω'', u⟫|} 1 ω' | ℱ n j.1]) ω ≤
        ‖u‖ ^ 2 * ((P n)[fun ω' ↦ ‖Ξ n j.1 ω'‖ ^ 2 *
          Set.indicator {ω'' | ε' < ‖Ξ n j.1 ω''‖} 1 ω' | ℱ n j.1]) ω := fun j ↦ by
      have hinn_mem : MemLp (fun ω' ↦ ⟪Ξ n j.1 ω', u⟫) 2 (P n) :=
        (show (fun ω' ↦ ⟪Ξ n j.1 ω', u⟫) = ⇑(innerSL ℝ u) ∘ Ξ n j.1 by
          ext ω'; exact real_inner_comm u (Ξ n j.1 ω')) ▸
          (innerSL ℝ u).comp_memLp' (hLp n j.1 j.2)
      have hpt : (fun ω' ↦ ‖⟪Ξ n j.1 ω', u⟫‖ ^ 2 *
            Set.indicator {ω'' | ε < ‖⟪Ξ n j.1 ω'', u⟫‖} 1 ω') ≤ᵐ[P n]
          fun ω' ↦ ‖u‖ ^ 2 * (‖Ξ n j.1 ω'‖ ^ 2 *
            Set.indicator {ω'' | ε' < ‖Ξ n j.1 ω''‖} 1 ω') := .of_forall fun ω' ↦ by
        simp only [Real.norm_eq_abs]
        by_cases hω' : ε < |⟪Ξ n j.1 ω', u⟫|
        · have hlt' : ε' < ‖Ξ n j.1 ω'‖ :=
            (div_lt_iff₀ hu_pos).mpr (hω'.trans_le (abs_real_inner_le_norm (Ξ n j.1 ω') u))
          simp only [Set.mem_ofPred_eq, hω', Set.indicator_of_mem, Pi.one_apply, mul_one, hlt']
          nlinarith [abs_real_inner_le_norm (Ξ n j.1 ω') u, sq_abs ⟪Ξ n j.1 ω', u⟫,
            abs_nonneg ⟪Ξ n j.1 ω', u⟫, norm_nonneg (Ξ n j.1 ω'), norm_nonneg u]
        · simp only [Set.mem_ofPred_eq, hω', not_false_eq_true, Set.indicator_of_notMem,
            mul_zero]
          exact mul_nonneg (sq_nonneg _)
            (mul_nonneg (sq_nonneg _) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _))
      filter_upwards [condExp_mono (integrable_norm_sq_mul_indicator hinn_mem ε)
          ((integrable_norm_sq_mul_indicator (hLp n j.1 j.2) ε').const_mul (‖u‖ ^ 2)) hpt,
        condExp_smul (‖u‖ ^ 2) (fun ω' ↦ ‖Ξ n j.1 ω'‖ ^ 2 *
          Set.indicator {ω'' | ε' < ‖Ξ n j.1 ω''‖} 1 ω') (ℱ n j.1)] with ω h1 h2
      simpa only [Real.norm_eq_abs, sq_abs, Pi.smul_apply, smul_eq_mul] using h1.trans_eq h2
    filter_upwards [eventually_all.mpr hall] with ω hω hδle
    exact (div_le_iff₀' (sq_pos_of_pos hu_pos)).mpr (hδle.trans
      ((Finset.sum_le_sum fun j hj ↦ hω ⟨j, Finset.mem_range.mp hj⟩).trans_eq
        (Finset.mul_sum _ _ _).symm))

private lemma tendsto_measureReal_finsetSum_abs_sub_ge' {ι : Type*} {s : Finset ι}
    {Ω : ℕ → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)} {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {X : ι → (n : ℕ) → Ω n → ℝ} {c : ι → ℝ}
    (hX : ∀ i ∈ s, ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ (P n).real {ω | ε ≤ |X i n ω - c i|}) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ (P n).real {ω | ε ≤ |(∑ i ∈ s, X i n ω) - ∑ i ∈ s, c i|})
        atTop (𝓝 0) := by
  classical
  induction s using Finset.induction with
  | empty =>
    intro ε hε; refine tendsto_const_nhds.congr fun n ↦ ?_
    rw [show {ω : Ω n | ε ≤ |(∑ i ∈ (∅ : Finset ι), X i n ω) -
        ∑ i ∈ (∅ : Finset ι), c i|} = ∅ by ext ω; simp [not_le_of_gt hε],
      measureReal_empty]
  | insert a t hat ih =>
    intro ε hε
    have ha := hX a (Finset.mem_insert_self a t) (ε / 2) (half_pos hε)
    have ht := ih (fun i hi ↦ hX i (Finset.mem_insert_of_mem hi)) (ε / 2) (half_pos hε)
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) (by simpa using ha.add ht)
    refine (measureReal_mono fun ω hω ↦ ?_).trans (measureReal_union_le _ _)
    simp only [Set.mem_ofPred_eq, Finset.sum_insert hat, Set.mem_union] at hω ⊢
    by_contra hnot; push Not at hnot
    have htri : |(X a n ω + ∑ i ∈ t, X i n ω) - (c a + ∑ i ∈ t, c i)| ≤
        |X a n ω - c a| + |(∑ i ∈ t, X i n ω) - ∑ i ∈ t, c i| :=
      (show (X a n ω + ∑ i ∈ t, X i n ω) - (c a + ∑ i ∈ t, c i) =
        (X a n ω - c a) + ((∑ i ∈ t, X i n ω) - ∑ i ∈ t, c i) by ring) ▸ abs_add_le _ _
    linarith [hnot.1, hnot.2]

private lemma tendsto_measureReal_const_mul_abs_sub_ge' {Ω : ℕ → Type*}
    {mΩ : ∀ n, MeasurableSpace (Ω n)} {P : (n : ℕ) → Measure (Ω n)}
    {X : (n : ℕ) → Ω n → ℝ} {c α : ℝ}
    (hX : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (P n).real {ω | ε ≤ |X n ω - c|}) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ (P n).real {ω | ε ≤ |α * X n ω - α * c|}) atTop (𝓝 0) := by
  intro ε hε
  by_cases hα : α = 0
  · subst hα; refine tendsto_const_nhds.congr fun n ↦ ?_
    rw [show {ω : Ω n | ε ≤ |(0 : ℝ) * X n ω - 0 * c|} = ∅ by ext ω; simp [not_le_of_gt hε],
      measureReal_empty]
  · have hα_pos : 0 < |α| := abs_pos.mpr hα
    refine (hX (ε / |α|) (div_pos hε hα_pos)).congr fun n ↦ ?_
    congr 1; ext ω; simp [← mul_sub, abs_mul, div_le_iff₀' hα_pos]

/-- **Multivariate conditional-Lindeberg martingale difference array CLT**: if `Ξ` is a
square-integrable martingale difference array in `EuclideanSpace ℝ ι` whose predictable
conditional covariance sums converge in probability to a positive semidefinite matrix `S` and
which satisfies the norm-level conditional Lindeberg condition, then `∑ j < k n, Ξ n j` converges
in distribution to any `Z` with law `multivariateGaussian 0 S`. -/
theorem IsMartingaleDiffArray.tendstoInDistribution_sum_euclidean_of_condLindeberg
    {ι Ω' : Type*} {Ω : ℕ → Type*} [Fintype ι] [DecidableEq ι]
    {mΩ : ∀ n, MeasurableSpace (Ω n)} {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {Ξ : (n : ℕ) → ℕ → Ω n → EuclideanSpace ℝ ι}
    {ℱ : (n : ℕ) → Filtration ℕ (mΩ n)} {k : ℕ → ℕ} {S : Matrix ι ι ℝ}
    {Z : Ω' → EuclideanSpace ℝ ι} (hS : S.PosSemidef)
    (hΞ : IsMartingaleDiffArray Ξ ℱ k P)
    (hV_prob : ∀ a b : ι, ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ (P n).real {ω | ε ≤
        |∑ j ∈ Finset.range (k n),
          ((P n)[fun ω' ↦ Ξ n j ω' a * Ξ n j ω' b | ℱ n j]) ω - S a b|}) atTop (𝓝 0))
    (hL : ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ →
      Tendsto (fun n ↦ (P n).real {ω | δ ≤ ∑ j ∈ Finset.range (k n),
        ((P n)[fun ω' ↦ ‖Ξ n j ω'‖ ^ 2 *
          Set.indicator {ω'' | ε < ‖Ξ n j ω''‖} 1 ω' | ℱ n j]) ω}) atTop (𝓝 0))
    (hZ : HasLaw Z (multivariateGaussian 0 S) P') :
    TendstoInDistribution (fun n ω ↦ ∑ j ∈ Finset.range (k n), Ξ n j ω) atTop Z P P' := by
  have hmeas_sum (n : ℕ) :
      AEMeasurable (fun ω ↦ ∑ j ∈ Finset.range (k n), Ξ n j ω) (P n) :=
    Finset.aemeasurable_fun_sum _ fun j hj ↦
      (hΞ.memLp n (Finset.mem_range.mp hj)).aestronglyMeasurable.aemeasurable
  rw [tendstoInDistribution_iff_forall_inner hmeas_sum hZ.aemeasurable]; intro u
  let vu : ℝ≥0 := ⟨u.ofLp ⬝ᵥ S.mulVec u.ofLp, hS.dotProduct_mulVec_nonneg u.ofLp⟩
  let V : (ι × ι) → (n : ℕ) → Ω n → ℝ := fun p n ω ↦
    u.ofLp p.1 * u.ofLp p.2 * ∑ j ∈ Finset.range (k n),
      ((P n)[fun ω' ↦ Ξ n j ω' p.1 * Ξ n j ω' p.2 | ℱ n j]) ω
  let C : (ι × ι) → ℝ := fun p ↦ u.ofLp p.1 * u.ofLp p.2 * S p.1 p.2
  have hV_sum := tendsto_measureReal_finsetSum_abs_sub_ge' (s := Finset.univ) (X := V) (c := C)
    fun p _ ↦ tendsto_measureReal_const_mul_abs_sub_ge' (hV_prob p.1 p.2)
  have hVu_eq (n : ℕ) :
      rowPredictableQuadVar (fun n j ω ↦ ⟪Ξ n j ω, u⟫) ℱ k P n =ᵐ[P n]
        fun ω ↦ ∑ p ∈ (Finset.univ : Finset (ι × ι)), V p n ω := by
    filter_upwards [eventually_all.mpr fun j : Fin (k n) ↦
      hΞ.condExp_inner_sq_ae_eq u n j.2] with ω hω
    rw [rowPredictableQuadVar_def]
    calc ∑ j ∈ Finset.range (k n), ((P n)[fun ω' ↦ ⟪Ξ n j ω', u⟫ ^ 2 | ℱ n j]) ω
        = ∑ j ∈ Finset.range (k n), ∑ a : ι, ∑ b : ι, u a * u b *
            ((P n)[fun ω' ↦ Ξ n j ω' a * Ξ n j ω' b | ℱ n j]) ω :=
          Finset.sum_congr rfl fun j hj ↦ hω ⟨j, Finset.mem_range.mp hj⟩
      _ = ∑ a : ι, ∑ b : ι, u a * u b * ∑ j ∈ Finset.range (k n),
            ((P n)[fun ω' ↦ Ξ n j ω' a * Ξ n j ω' b | ℱ n j]) ω := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun b _ ↦ (Finset.mul_sum _ _ _).symm
      _ = ∑ p ∈ (Finset.univ : Finset (ι × ι)), V p n ω := by rw [Fintype.sum_prod_type]
  have hC_eq : (∑ p ∈ (Finset.univ : Finset (ι × ι)), C p) = (vu : ℝ) := by
    rw [Fintype.sum_prod_type]; simp only [C, vu, dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hV_u : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (P n).real {ω | ε ≤
      |rowPredictableQuadVar (fun n j ω ↦ ⟪Ξ n j ω, u⟫) ℱ k P n ω - (vu : ℝ)|})
      atTop (𝓝 0) := fun ε hε ↦ (hC_eq ▸ hV_sum ε hε).congr fun n ↦
    measureReal_congr ((hVu_eq n).symm.mono fun _ hω ↦ by simp [hω])
  have hZ_u : HasLaw (fun ω' ↦ ⟪Z ω', u⟫) (gaussianReal 0 vu) P' := by
    simpa only [inner_zero_left] using hasLaw_inner_right_multivariateGaussian hS hZ u
  simpa only [sum_inner] using
    (hΞ.inner_right u).tendstoInDistribution_sum_of_condLindeberg hV_u
      (isCondLindebergArray_inner_right (fun n j hj ↦ hΞ.memLp n hj) hL u) hZ_u

private lemma condExp_cond_ae_eq {Ω E : Type*} {m g : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {P : Measure Ω} [IsFiniteMeasure P] (hg : g ≤ mΩ) (hm : m ≤ g)
    {F : Set Ω} (hF : MeasurableSet[m] F) (hPF : P F ≠ 0) {f : Ω → E}
    (hf : Integrable f P) : (P[|F])[f | g] =ᵐ[P[|F]] P[f | g] := by
  have : IsProbabilityMeasure P[|F] := cond_isProbabilityMeasure hPF
  have hfQ : Integrable f P[|F] := hf.integrableOn.smul_measure (ENNReal.inv_ne_top.mpr hPF)
  refine (ae_eq_condExp_of_forall_setIntegral_eq hg hfQ
    (fun s _ _ ↦ (integrable_condExp.integrableOn.smul_measure
      (ENNReal.inv_ne_top.mpr hPF)).integrableOn)
    (fun s hs _ ↦ by
      have hrest : (P[|F]).restrict s = (P F)⁻¹ • P.restrict (F ∩ s) := by
        change ((P F)⁻¹ • P.restrict F).restrict s = _
        rw [Measure.restrict_smul, Measure.restrict_restrict (hg s hs), Set.inter_comm]
      change ∫ ω, (P[f | g]) ω ∂(P[|F]).restrict s = ∫ ω, f ω ∂(P[|F]).restrict s
      rw [hrest, integral_smul_measure, integral_smul_measure]
      exact congrArg (((P F)⁻¹).toReal • ·)
        (setIntegral_condExp hg hf ((hm _ hF).inter hs)))
    stronglyMeasurable_condExp.aestronglyMeasurable).symm

/-- **Multivariate mixing conditional-Lindeberg martingale difference array CLT (delayed start)**:
version of `ProbabilityTheory.IsMartingaleDiffArray.tendstoMixing_sum_multivariate_of_condLindeberg`
where `Ξ n j = 0` for `j < k₀ n` and `m ≤ ℱ n (k₀ n)` for all `n`. -/
theorem IsMartingaleDiffArray.tendstoMixing_sum_multivariate_of_condLindeberg_from
    {ι Ω Ω' : Type*} [Fintype ι] [DecidableEq ι] {m : MeasurableSpace Ω}
    [m₀ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Ξ : ℕ → ℕ → Ω → EuclideanSpace ℝ ι} {ℱ : ℕ → Filtration ℕ m₀}
    {k₀ : ℕ → ℕ} (hΞ_zero : ∀ n, ∀ j < k₀ n, Ξ n j = 0) (hm : ∀ n, m ≤ ℱ n (k₀ n))
    {k : ℕ → ℕ} {S : Matrix ι ι ℝ} {Z : Ω' → EuclideanSpace ℝ ι} (hS : S.PosSemidef)
    (hΞ : IsMartingaleDiffArray Ξ ℱ k (fun _ ↦ P))
    (hV_prob : ∀ a b : ι, ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ P.real {ω | ε ≤
        |∑ j ∈ Finset.range (k n),
          (P[fun ω' ↦ Ξ n j ω' a * Ξ n j ω' b | ℱ n j]) ω - S a b|}) atTop (𝓝 0))
    (hL : ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ →
      Tendsto (fun n ↦ P.real {ω | δ ≤ ∑ j ∈ Finset.range (k n),
        (P[fun ω' ↦ ‖Ξ n j ω'‖ ^ 2 *
          Set.indicator {ω'' | ε < ‖Ξ n j ω''‖} 1 ω' | ℱ n j]) ω}) atTop (𝓝 0))
    (hZ : HasLaw Z (multivariateGaussian 0 S) P') :
    MeasureTheory.TendstoMixing (fun n ω ↦ ∑ j ∈ Finset.range (k n), Ξ n j ω)
      atTop Z m P P' := by
  rw [tendstoMixing_iff_forall_cond]
  refine ⟨(hm 0).trans ((ℱ 0).le (k₀ 0)),
    fun n ↦ Finset.aemeasurable_fun_sum _ fun j hj ↦
      (hΞ.memLp n (Finset.mem_range.mp hj)).aestronglyMeasurable.aemeasurable,
    hZ.aemeasurable, fun F hF hPF ↦ ?_⟩
  have : IsProbabilityMeasure P[|F] := cond_isProbabilityMeasure hPF
  have hΞQ : IsMartingaleDiffArray Ξ ℱ k (fun _ ↦ P[|F]) :=
    isMartingaleDiffArray_iff.mpr fun n j hj ↦ ⟨hΞ.stronglyMeasurable n hj,
      ((hΞ.memLp n hj).restrict F).smul_measure (ENNReal.inv_ne_top.mpr hPF),
      (hΞ.integrable n hj).integrableOn.smul_measure (ENNReal.inv_ne_top.mpr hPF), by
        by_cases hjk : k₀ n ≤ j
        · exact (condExp_cond_ae_eq ((ℱ n).le j) ((hm n).trans ((ℱ n).mono hjk)) hF hPF
            (hΞ.integrable n hj)).trans
            ((hΞ.condExp_ae_eq_zero n hj).filter_mono cond_absolutelyContinuous.ae_le)
        · rw [hΞ_zero n j (lt_of_not_ge hjk)]
          exact EventuallyEq.of_eq condExp_zero⟩
  have hsum_cond :
      ∀ (g : ℕ → ℕ → Ω → ℝ) (_ : ∀ n, ∀ j < k₀ n, g n j = 0)
        (_ : ∀ n, ∀ j < k n, Integrable (g n j) P) (n : ℕ),
      (fun ω ↦ ∑ j ∈ Finset.range (k n), ((P[|F])[g n j | ℱ n j]) ω) =ᵐ[P[|F]]
        fun ω ↦ ∑ j ∈ Finset.range (k n), (P[g n j | ℱ n j]) ω := fun g hg0 hg n ↦ by
    have hterm : ∀ j : Fin (k n),
        (P[|F])[g n j.1 | ℱ n j.1] =ᵐ[P[|F]] P[g n j.1 | ℱ n j.1] := fun j ↦ by
      by_cases hjk : k₀ n ≤ j.1
      · exact condExp_cond_ae_eq ((ℱ n).le j.1) ((hm n).trans ((ℱ n).mono hjk)) hF hPF
          (hg n j.1 j.2)
      · rw [hg0 n j.1 (lt_of_not_ge hjk)]
        refine (EventuallyEq.of_eq condExp_zero).trans ?_
        exact (EventuallyEq.of_eq condExp_zero.symm).filter_mono cond_absolutelyContinuous.ae_le
    filter_upwards [eventually_all.mpr hterm] with ω hω
    exact Finset.sum_congr rfl fun j hj ↦ hω ⟨j, Finset.mem_range.mp hj⟩
  have hVQ : ∀ a b : ι, ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (P[|F]).real {ω | ε ≤
      |∑ j ∈ Finset.range (k n),
        ((P[|F])[fun ω' ↦ Ξ n j ω' a * Ξ n j ω' b | ℱ n j]) ω - S a b|}) atTop (𝓝 0) :=
    fun a b ε hε ↦ squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ by
      have hae : {ω | ε ≤ |∑ j ∈ Finset.range (k n),
          ((P[|F])[fun ω' ↦ Ξ n j ω' a * Ξ n j ω' b | ℱ n j]) ω - S a b|} =ᵐ[P[|F]]
          {ω | ε ≤ |∑ j ∈ Finset.range (k n),
          (P[fun ω' ↦ Ξ n j ω' a * Ξ n j ω' b | ℱ n j]) ω - S a b|} :=
        (hsum_cond (fun n j ω' ↦ Ξ n j ω' a * Ξ n j ω' b)
          (fun n j hj ↦ by ext ω'; simp [hΞ_zero n j hj])
          (fun n j hj ↦ ((EuclideanSpace.proj (𝕜 := ℝ) a).comp_memLp'
            (hΞ.memLp n hj)).integrable_mul
            ((EuclideanSpace.proj (𝕜 := ℝ) b).comp_memLp' (hΞ.memLp n hj))) n).mono
          fun ω (hω : _ = _) ↦ by simp only [Set.mem_ofPred_eq, hω]
      exact (measureReal_congr hae).trans_le (cond_measureReal_le hPF _))
      (by simpa only [mul_zero] using (hV_prob a b ε hε).const_mul (P.real F)⁻¹)
  have hLQ : ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ → Tendsto (fun n ↦ (P[|F]).real {ω | δ ≤
      ∑ j ∈ Finset.range (k n), ((P[|F])[fun ω' ↦ ‖Ξ n j ω'‖ ^ 2 *
        Set.indicator {ω'' | ε < ‖Ξ n j ω''‖} 1 ω' | ℱ n j]) ω}) atTop (𝓝 0) :=
    fun ε hε δ hδ ↦ squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ by
      have hae : {ω | δ ≤ ∑ j ∈ Finset.range (k n), ((P[|F])[fun ω' ↦ ‖Ξ n j ω'‖ ^ 2 *
          Set.indicator {ω'' | ε < ‖Ξ n j ω''‖} 1 ω' | ℱ n j]) ω} =ᵐ[P[|F]]
          {ω | δ ≤ ∑ j ∈ Finset.range (k n), (P[fun ω' ↦ ‖Ξ n j ω'‖ ^ 2 *
          Set.indicator {ω'' | ε < ‖Ξ n j ω''‖} 1 ω' | ℱ n j]) ω} :=
        (hsum_cond (fun n j ω' ↦ ‖Ξ n j ω'‖ ^ 2 *
            Set.indicator {ω'' | ε < ‖Ξ n j ω''‖} 1 ω')
          (fun n j hj ↦ by ext ω'; simp [hΞ_zero n j hj])
          (fun n j hj ↦ integrable_norm_sq_mul_indicator (hΞ.memLp n hj) ε) n).mono
          fun ω (hω : _ = _) ↦ by simp only [Set.mem_ofPred_eq, hω]
      exact (measureReal_congr hae).trans_le (cond_measureReal_le hPF _))
      (by simpa only [mul_zero] using (hL ε hε δ hδ).const_mul (P.real F)⁻¹)
  exact hΞQ.tendstoInDistribution_sum_euclidean_of_condLindeberg hS hVQ hLQ hZ

/-- **Multivariate mixing conditional-Lindeberg martingale difference array CLT**: on a single
probability space `(Ω, m₀, P)` with row filtrations `ℱ n` all containing a common sub-σ-algebra
`m` (`∀ n, m ≤ ℱ n 0`), if `Ξ` is a square-integrable martingale difference array in
`EuclideanSpace ℝ ι` satisfying predictable covariance convergence in `P`-probability to `S` and
the norm-level conditional Lindeberg condition, then `∑ j < k n, Ξ n j` converges mixing with
respect to `m` to any `Z` with law `multivariateGaussian 0 S`. -/
theorem IsMartingaleDiffArray.tendstoMixing_sum_multivariate_of_condLindeberg
    {ι Ω Ω' : Type*} [Fintype ι] [DecidableEq ι] {m : MeasurableSpace Ω}
    [m₀ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Ξ : ℕ → ℕ → Ω → EuclideanSpace ℝ ι} {ℱ : ℕ → Filtration ℕ m₀}
    (hm : ∀ n, m ≤ ℱ n 0) {k : ℕ → ℕ} {S : Matrix ι ι ℝ}
    {Z : Ω' → EuclideanSpace ℝ ι} (hS : S.PosSemidef)
    (hΞ : IsMartingaleDiffArray Ξ ℱ k (fun _ ↦ P))
    (hV_prob : ∀ a b : ι, ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ P.real {ω | ε ≤
        |∑ j ∈ Finset.range (k n),
          (P[fun ω' ↦ Ξ n j ω' a * Ξ n j ω' b | ℱ n j]) ω - S a b|}) atTop (𝓝 0))
    (hL : ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ →
      Tendsto (fun n ↦ P.real {ω | δ ≤ ∑ j ∈ Finset.range (k n),
        (P[fun ω' ↦ ‖Ξ n j ω'‖ ^ 2 *
          Set.indicator {ω'' | ε < ‖Ξ n j ω''‖} 1 ω' | ℱ n j]) ω}) atTop (𝓝 0))
    (hZ : HasLaw Z (multivariateGaussian 0 S) P') :
    MeasureTheory.TendstoMixing (fun n ω ↦ ∑ j ∈ Finset.range (k n), Ξ n j ω)
      atTop Z m P P' :=
  hΞ.tendstoMixing_sum_multivariate_of_condLindeberg_from (k₀ := fun _ ↦ 0)
    (fun _ _ hj ↦ (Nat.not_lt_zero _ hj).elim) hm hS hV_prob hL hZ

end MultivariateConditionalLindeberg

/-! ### 2. Diffusive and Critical Covariance Matrices and Matrix-Exponential Identity -/

section CovarianceMatrices

/-- The **diffusive-regime limiting covariance matrix**
`(diffusiveCovMatrix lam Γ) i j = Γ i j / (lam i + lam j - 1)` associated with eigenvalues
`lam i > 1 / 2` and noise covariance `Γ`. -/
noncomputable def diffusiveCovMatrix {ι : Type*} (lam : ι → ℝ) (Γ : Matrix ι ι ℝ) :
    Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ Γ i j / (lam i + lam j - 1)

/-- Definitional unfolding of `ProbabilityTheory.diffusiveCovMatrix`. -/
theorem diffusiveCovMatrix_def {ι : Type*} (lam : ι → ℝ) (Γ : Matrix ι ι ℝ) :
    diffusiveCovMatrix lam Γ = Matrix.of fun i j ↦ Γ i j / (lam i + lam j - 1) := by rfl

/-- Entrywise evaluation of `ProbabilityTheory.diffusiveCovMatrix`. -/
@[simp, grind =]
theorem diffusiveCovMatrix_apply {ι : Type*} (lam : ι → ℝ) (Γ : Matrix ι ι ℝ) (i j : ι) :
    diffusiveCovMatrix lam Γ i j = Γ i j / (lam i + lam j - 1) := by rfl

/-- Whenever `∀ i, 1 / 2 < lam i` and `Γ` is positive semidefinite,
`ProbabilityTheory.diffusiveCovMatrix lam Γ` is positive semidefinite. -/
theorem diffusiveCovMatrix_posSemidef {ι : Type*} [Finite ι] {lam : ι → ℝ}
    {Γ : Matrix ι ι ℝ} (hlam : ∀ i, 1 / 2 < lam i) (hΓ : Γ.PosSemidef) :
    (diffusiveCovMatrix lam Γ).PosSemidef := by
  let _ : Fintype ι := Fintype.ofFinite ι
  have hsymm : (diffusiveCovMatrix lam Γ).IsHermitian := by
    ext i j
    have hΓsymm : Γ j i = Γ i j := congr_fun (congr_fun hΓ.isHermitian.eq i) j
    simp [diffusiveCovMatrix_apply, hΓsymm, add_comm]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hsymm fun x ↦ ?_
  simp only [star_trivial]
  let f : ι → ι → ℝ → ℝ := fun i j t ↦
    x i * x j * Γ i j * Real.exp (-(lam i + lam j - 1) * t)
  have hf_int (i j : ι) : IntegrableOn (f i j) (Set.Ioi (0 : ℝ)) :=
    (integrableOn_exp_mul_Ioi (by linarith [hlam i, hlam j]) 0).const_mul _
  have hquad : x ⬝ᵥ (diffusiveCovMatrix lam Γ).mulVec x =
      ∫ t in Set.Ioi (0 : ℝ), ∑ i : ι, ∑ j : ι, f i j t := by
    have hsum_eq : x ⬝ᵥ (diffusiveCovMatrix lam Γ).mulVec x =
        ∑ i : ι, ∑ j : ι, ∫ t in Set.Ioi (0 : ℝ), f i j t := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [integral_const_mul (x i * x j * Γ i j) _ (μ := volume.restrict (Set.Ioi 0)),
        integral_exp_neg_sub_one_eq (by linarith [hlam i, hlam j]), diffusiveCovMatrix_apply]
      ring
    rw [hsum_eq, integral_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hf_int i j]
    exact Finset.sum_congr rfl fun i _ ↦
      (integral_finsetSum Finset.univ fun j _ ↦ hf_int i j).symm
  rw [hquad]
  refine setIntegral_nonneg measurableSet_Ioi fun t _ ↦ ?_
  let w : ι → ℝ := fun i ↦ x i * Real.exp (-(lam i - 1 / 2) * t)
  have hw_eq : (∑ i : ι, ∑ j : ι, f i j t) = w ⬝ᵥ Γ.mulVec w := by
    simp only [f, w, dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show Real.exp (-(lam i + lam j - 1) * t) =
      Real.exp (-(lam i - 1 / 2) * t) * Real.exp (-(lam j - 1 / 2) * t) by
      rw [← Real.exp_add]; congr 1; ring]; ring
  rw [hw_eq]; exact hΓ.dotProduct_mulVec_nonneg w

/-- The **critical-regime limiting covariance matrix** retaining only the marginal entries where
`lam i = 1 / 2 ∧ lam j = 1 / 2`. -/
noncomputable def criticalCovMatrix {ι : Type*} (lam : ι → ℝ) (Γ : Matrix ι ι ℝ) :
    Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ if lam i = 1 / 2 ∧ lam j = 1 / 2 then Γ i j else 0

/-- Definitional unfolding of `ProbabilityTheory.criticalCovMatrix`. -/
theorem criticalCovMatrix_def {ι : Type*} (lam : ι → ℝ) (Γ : Matrix ι ι ℝ) :
    criticalCovMatrix lam Γ =
      Matrix.of fun i j ↦ if lam i = 1 / 2 ∧ lam j = 1 / 2 then Γ i j else 0 := by rfl

/-- Entrywise evaluation of `ProbabilityTheory.criticalCovMatrix`. -/
@[simp, grind =]
theorem criticalCovMatrix_apply {ι : Type*} (lam : ι → ℝ) (Γ : Matrix ι ι ℝ) (i j : ι) :
    criticalCovMatrix lam Γ i j =
      if lam i = 1 / 2 ∧ lam j = 1 / 2 then Γ i j else 0 := by rfl

/-- Whenever `Γ` is positive semidefinite, `ProbabilityTheory.criticalCovMatrix lam Γ` is positive
semidefinite. -/
theorem criticalCovMatrix_posSemidef {ι : Type*} [Finite ι] (lam : ι → ℝ)
    {Γ : Matrix ι ι ℝ} (hΓ : Γ.PosSemidef) : (criticalCovMatrix lam Γ).PosSemidef := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  have hsymm : (criticalCovMatrix lam Γ).IsHermitian := by
    ext i j
    have hΓsymm : Γ j i = Γ i j := congr_fun (congr_fun hΓ.isHermitian.eq i) j
    by_cases hi : lam i = 1 / 2 <;> by_cases hj : lam j = 1 / 2 <;>
      simp_all [criticalCovMatrix_apply, one_div]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hsymm fun x ↦ ?_
  simp only [star_trivial]
  let y : ι → ℝ := fun i ↦ if lam i = 1 / 2 then x i else 0
  have heq : x ⬝ᵥ (criticalCovMatrix lam Γ).mulVec x = y ⬝ᵥ Γ.mulVec y := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, y, criticalCovMatrix_apply, one_div]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hi : lam i = 1 / 2 <;> by_cases hj : lam j = 1 / 2 <;> simp_all
  rw [heq]; exact hΓ.dotProduct_mulVec_nonneg y

private lemma matrixExp_mul_mul_exp_transpose_entry {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A Γ₀ P : Matrix ι ι ℝ} {lam : ι → ℝ} (hP : IsUnit P)
    (hdiag : P * A = Matrix.diagonal (-lam) * P) (a b : ι) (u : ℝ) :
    (NormedSpace.exp (u • (A + (1 / 2 : ℝ) • (1 : Matrix ι ι ℝ))) * Γ₀ *
      (NormedSpace.exp (u • (A + (1 / 2 : ℝ) • (1 : Matrix ι ι ℝ))))ᵀ) a b =
    ∑ i : ι, ∑ j : ι,
      (P⁻¹ a i * (P * Γ₀ * Pᵀ) i j * (P⁻¹)ᵀ j b) * Real.exp (-(lam i + lam j - 1) * u) := by
  let μ : ι → ℝ := fun i ↦ -(lam i - 1 / 2)
  let ΓT : Matrix ι ι ℝ := P * Γ₀ * Pᵀ
  have hPinv : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hP)
  have hconj :
      u • (A + (1 / 2 : ℝ) • (1 : Matrix ι ι ℝ)) =
        P⁻¹ * Matrix.diagonal (fun i ↦ μ i * u) * P := by
    have hPA : P * (A + (1 / 2 : ℝ) • (1 : Matrix ι ι ℝ)) = Matrix.diagonal μ * P := by
      rw [Matrix.mul_add, hdiag, Matrix.mul_smul, Matrix.mul_one]
      ext i j; simp only [μ, Matrix.add_apply, Matrix.diagonal_mul, Pi.neg_apply,
        Matrix.smul_apply, smul_eq_mul, one_div]; ring
    rw [show A + (1 / 2 : ℝ) • (1 : Matrix ι ι ℝ) = P⁻¹ * Matrix.diagonal μ * P by
      rw [Matrix.mul_assoc, ← hPA, ← Matrix.mul_assoc, hPinv, Matrix.one_mul]]
    ext c d; simp [Matrix.mul_apply, Matrix.diagonal_apply, smul_eq_mul, Finset.mul_sum,
      mul_assoc, mul_left_comm, mul_comm]
  have hexp_eq :
      NormedSpace.exp (u • (A + (1 / 2 : ℝ) • (1 : Matrix ι ι ℝ))) =
        P⁻¹ * Matrix.diagonal (fun i ↦ Real.exp (μ i * u)) * P := by
    rw [hconj, Matrix.exp_conj' P _ hP, Matrix.exp_diagonal]
    exact congrArg (fun d ↦ P⁻¹ * Matrix.diagonal d * P)
      (funext fun i ↦ by rw [Pi.coe_exp]; exact congrFun Real.exp_eq_exp_ℝ.symm _)
  rw [hexp_eq, show (P⁻¹ * Matrix.diagonal (fun i ↦ Real.exp (μ i * u)) * P)ᵀ =
      Pᵀ * Matrix.diagonal (fun i ↦ Real.exp (μ i * u)) * (P⁻¹)ᵀ by
      simp [Matrix.transpose_mul, Matrix.mul_assoc],
    show P⁻¹ * Matrix.diagonal (fun i ↦ Real.exp (μ i * u)) * P * Γ₀ *
        (Pᵀ * Matrix.diagonal (fun i ↦ Real.exp (μ i * u)) * (P⁻¹)ᵀ) =
      P⁻¹ * (Matrix.diagonal (fun i ↦ Real.exp (μ i * u)) * ΓT *
        Matrix.diagonal (fun i ↦ Real.exp (μ i * u))) * (P⁻¹)ᵀ by
      simp only [ΓT, Matrix.mul_assoc]]
  change (P⁻¹ * (Matrix.diagonal (fun i ↦ Real.exp (μ i * u)) * ΓT *
      Matrix.diagonal (fun i ↦ Real.exp (μ i * u))) * (P⁻¹)ᵀ) a b =
    ∑ i : ι, ∑ j : ι, (P⁻¹ a i * ΓT i j * (P⁻¹)ᵀ j b) * Real.exp (-(lam i + lam j - 1) * u)
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_ite_eq']
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp_rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show Real.exp (-(lam i + lam j - 1) * u) = Real.exp (μ j * u) * Real.exp (μ i * u) by
    rw [← Real.exp_add]; congr 1; simp only [μ]; ring]; ring

/-- **Matrix-exponential representation of the diffusive covariance matrix**: if
`P * A = Matrix.diagonal (-lam) * P` for an invertible matrix `P` and `∀ i, 1 / 2 < lam i`, then
each entry of `P⁻¹ * diffusiveCovMatrix lam (P * Γ₀ * Pᵀ) * (P⁻¹)ᵀ` equals the improper integral
over `(0, ∞)` of the corresponding entry of
`exp(u • (A + (1 / 2 : ℝ) • 1)) * Γ₀ * (exp(u • (A + (1 / 2 : ℝ) • 1)))ᵀ`. -/
theorem integral_Ioi_exp_mul_mul_exp_transpose_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A Γ₀ P : Matrix ι ι ℝ} {lam : ι → ℝ} (hP : IsUnit P) (hlam : ∀ i, 1 / 2 < lam i)
    (hdiag : P * A = Matrix.diagonal (-lam) * P) (a b : ι) :
    IntegrableOn (fun u : ℝ ↦
        (NormedSpace.exp (u • (A + (1 / 2 : ℝ) • (1 : Matrix ι ι ℝ))) * Γ₀ *
          (NormedSpace.exp (u • (A + (1 / 2 : ℝ) • (1 : Matrix ι ι ℝ))))ᵀ) a b)
      (Set.Ioi (0 : ℝ)) ∧
    ∫ u in Set.Ioi (0 : ℝ),
        (NormedSpace.exp (u • (A + (1 / 2 : ℝ) • (1 : Matrix ι ι ℝ))) * Γ₀ *
          (NormedSpace.exp (u • (A + (1 / 2 : ℝ) • (1 : Matrix ι ι ℝ))))ᵀ) a b =
      (P⁻¹ * diffusiveCovMatrix lam (P * Γ₀ * Pᵀ) * (P⁻¹)ᵀ) a b := by
  let ΓT : Matrix ι ι ℝ := P * Γ₀ * Pᵀ
  have hentry := matrixExp_mul_mul_exp_transpose_entry hP hdiag (Γ₀ := Γ₀) a b
  let g : ι → ι → ℝ → ℝ := fun i j u ↦
    (P⁻¹ a i * ΓT i j * (P⁻¹)ᵀ j b) * Real.exp (-(lam i + lam j - 1) * u)
  have hg_int (i j : ι) : IntegrableOn (g i j) (Set.Ioi (0 : ℝ)) :=
    (integrableOn_exp_mul_Ioi (by linarith [hlam i, hlam j]) 0).const_mul _
  refine ⟨IntegrableOn.congr_fun (integrable_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ hg_int i j)
      (fun u _ ↦ (hentry u).symm) measurableSet_Ioi, ?_⟩
  simp_rw [hentry]
  rw [integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ hg_int i j]
  have hres : ∑ i : ι, (∫ u in Set.Ioi (0 : ℝ), ∑ j : ι, g i j u) =
      ∑ i : ι, ∑ j : ι, (P⁻¹ a i * ΓT i j * (P⁻¹)ᵀ j b) / (lam i + lam j - 1) :=
    Finset.sum_congr rfl fun i _ ↦ (integral_finsetSum Finset.univ fun j _ ↦ hg_int i j).trans
      (Finset.sum_congr rfl fun j _ ↦ by
        rw [integral_const_mul (P⁻¹ a i * ΓT i j * (P⁻¹)ᵀ j b) _
            (μ := volume.restrict (Set.Ioi 0)),
          integral_exp_neg_sub_one_eq (by linarith [hlam i, hlam j]), mul_one_div])
  rw [hres, Finset.sum_comm]; simp only [Matrix.mul_apply, diffusiveCovMatrix_apply,
    Finset.sum_mul, ΓT]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by
    rw [div_eq_mul_inv]; ring

/-- **Matrix-exponential Cesàro integral limit for the critical covariance matrix**: if
`P * A = Matrix.diagonal (-lam) * P` for an invertible matrix `P` and `∀ i, 1 / 2 ≤ lam i`, then
`(log t)⁻¹ * ∫ u in 0..log t, (exp(u • (A + (1/2) • 1)) * Γ₀ * exp(...)ᵀ) a b` converges to
`(P⁻¹ * criticalCovMatrix lam (P * Γ₀ * Pᵀ) * (P⁻¹)ᵀ) a b` as `t → ∞`. -/
theorem tendsto_inv_log_integral_exp_mul_mul_exp_transpose_eq {ι : Type*} [Fintype ι]
    [DecidableEq ι] {A Γ₀ P : Matrix ι ι ℝ} {lam : ι → ℝ} (hP : IsUnit P)
    (hlam : ∀ i, 1 / 2 ≤ lam i) (hdiag : P * A = Matrix.diagonal (-lam) * P) (a b : ι) :
    Tendsto (fun t : ℝ ↦ (Real.log t)⁻¹ * ∫ u in (0 : ℝ)..Real.log t,
        (NormedSpace.exp (u • (A + (1 / 2 : ℝ) • (1 : Matrix ι ι ℝ))) * Γ₀ *
          (NormedSpace.exp (u • (A + (1 / 2 : ℝ) • (1 : Matrix ι ι ℝ))))ᵀ) a b)
      atTop (𝓝 ((P⁻¹ * criticalCovMatrix lam (P * Γ₀ * Pᵀ) * (P⁻¹)ᵀ) a b)) := by
  classical
  let ΓT : Matrix ι ι ℝ := P * Γ₀ * Pᵀ
  have hentry := matrixExp_mul_mul_exp_transpose_entry hP hdiag (Γ₀ := Γ₀) a b
  have hlim_term (i j : ι) :
      Tendsto (fun t : ℝ ↦ (Real.log t)⁻¹ * ((P⁻¹ a i * ΓT i j * (P⁻¹)ᵀ j b) *
          ∫ u in (0 : ℝ)..Real.log t, Real.exp (-(lam i + lam j - 1) * u)))
        atTop (𝓝 (if lam i = 1 / 2 ∧ lam j = 1 / 2 then P⁻¹ a i * ΓT i j * (P⁻¹)ᵀ j b else 0)) := by
    split_ifs with hij
    · have hzero : -(lam i + lam j - 1) = 0 := by linarith [hij.1, hij.2]
      have hcon : ∀ᶠ t : ℝ in atTop,
          (Real.log t)⁻¹ * ((P⁻¹ a i * ΓT i j * (P⁻¹)ᵀ j b) *
            ∫ u in (0 : ℝ)..Real.log t, Real.exp (-(lam i + lam j - 1) * u)) =
          P⁻¹ a i * ΓT i j * (P⁻¹)ᵀ j b := by
        refine (eventually_gt_atTop (1 : ℝ)).mono fun t ht ↦ ?_
        have hlog_ne : Real.log t ≠ 0 := (Real.log_pos ht).ne'
        simp only [hzero, zero_mul, Real.exp_zero, intervalIntegral.integral_const, sub_zero,
          smul_eq_mul, mul_one]
        field_simp [hlog_ne]
      exact tendsto_const_nhds.congr' (hcon.mono fun _ h ↦ h.symm)
    · have hc_lt : -(lam i + lam j - 1) < 0 := by
        have hsum_gt : 1 < lam i + lam j := by
          have h1 : 1 / 2 ≤ lam i := hlam i
          have h2 : 1 / 2 ≤ lam j := hlam j
          by_contra hnot
          have heq : lam i + lam j = 1 := by linarith
          exact hij ⟨by linarith, by linarith⟩
        linarith
      have hc_ne : -(lam i + lam j - 1) ≠ 0 := hc_lt.ne
      let C : ℝ := |P⁻¹ a i * ΓT i j * (P⁻¹)ᵀ j b| / |-(lam i + lam j - 1)| * 2
      have hC_nn : 0 ≤ C := by positivity
      have hlog_top : Tendsto Real.log atTop atTop := Real.tendsto_log_atTop
      have hbd : ∀ᶠ t : ℝ in atTop,
          ‖(Real.log t)⁻¹ * ((P⁻¹ a i * ΓT i j * (P⁻¹)ᵀ j b) *
            ∫ u in (0 : ℝ)..Real.log t, Real.exp (-(lam i + lam j - 1) * u))‖ ≤
          C * (Real.log t)⁻¹ := by
        refine (eventually_ge_atTop (1 : ℝ)).mono fun t ht ↦ ?_
        have hlog_nn : 0 ≤ Real.log t := Real.log_nonneg ht
        rw [TauCeti.integral_exp_mul hc_ne, mul_zero, Real.exp_zero]
        have hexp_le : Real.exp (-(lam i + lam j - 1) * Real.log t) ≤ 1 :=
          Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hc_lt.le hlog_nn)
        have hexp_diff : |Real.exp (-(lam i + lam j - 1) * Real.log t) - 1| ≤ 2 :=
          abs_le.mpr ⟨by linarith [(Real.exp_pos (-(lam i + lam j - 1) * Real.log t)).le],
            by linarith⟩
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_div, abs_inv, abs_of_nonneg hlog_nn]
        calc (Real.log t)⁻¹ * (|P⁻¹ a i * ΓT i j * (P⁻¹)ᵀ j b| *
              (|Real.exp (-(lam i + lam j - 1) * Real.log t) - 1| / |-(lam i + lam j - 1)|))
            ≤ (Real.log t)⁻¹ * (|P⁻¹ a i * ΓT i j * (P⁻¹)ᵀ j b| *
                (2 / |-(lam i + lam j - 1)|)) := by
              refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                (div_le_div_of_nonneg_right hexp_diff (abs_nonneg _)) (abs_nonneg _))
                (inv_nonneg.mpr hlog_nn)
          _ = C * (Real.log t)⁻¹ := by dsimp [C]; ring
      exact squeeze_zero_norm' hbd
        (by simpa only [Pi.inv_apply, mul_zero] using hlog_top.inv_tendsto_atTop.const_mul C)
  have htendsto_sum : ∀ (s : Finset ι) {f : ι → ℝ → ℝ} {L : ι → ℝ},
      (∀ k ∈ s, Tendsto (f k) atTop (𝓝 (L k))) →
      Tendsto (fun t ↦ ∑ k ∈ s, f k t) atTop (𝓝 (∑ k ∈ s, L k)) := by
    intro s f L hf
    induction s using Finset.induction_on with
    | empty => simp
    | @insert k s hk ih =>
      simp_rw [Finset.sum_insert hk]
      exact (hf k (Finset.mem_insert_self k s)).add
        (ih fun k' hk' ↦ hf k' (Finset.mem_insert_of_mem hk'))
  have hsum_lim :
      Tendsto (fun t : ℝ ↦ ∑ i : ι, ∑ j : ι,
          (Real.log t)⁻¹ * ((P⁻¹ a i * ΓT i j * (P⁻¹)ᵀ j b) *
            ∫ u in (0 : ℝ)..Real.log t, Real.exp (-(lam i + lam j - 1) * u)))
        atTop (𝓝 (∑ i : ι, ∑ j : ι,
          if lam i = 1 / 2 ∧ lam j = 1 / 2 then P⁻¹ a i * ΓT i j * (P⁻¹)ᵀ j b else 0)) :=
    htendsto_sum Finset.univ fun i _ ↦ htendsto_sum Finset.univ fun j _ ↦ hlim_term i j
  have hint_sum : ∀ (s : Finset ι) {f : ι → ℝ → ℝ} {u₀ u₁ : ℝ},
      (∀ k ∈ s, IntervalIntegrable (f k) volume u₀ u₁) →
      IntervalIntegrable (fun u ↦ ∑ k ∈ s, f k u) volume u₀ u₁ ∧
        (∫ u in u₀..u₁, ∑ k ∈ s, f k u) = ∑ k ∈ s, ∫ u in u₀..u₁, f k u := by
    intro s f u₀ u₁ hf
    induction s using Finset.induction_on with
    | empty => exact ⟨by simp, by simp⟩
    | @insert k s hk ih =>
      obtain ⟨hint_s, heq_s⟩ := ih fun k' hk' ↦ hf k' (Finset.mem_insert_of_mem hk')
      have hk_int := hf k (Finset.mem_insert_self k s)
      simp_rw [Finset.sum_insert hk]
      exact ⟨hk_int.add hint_s, by rw [intervalIntegral.integral_add hk_int hint_s, heq_s]⟩
  have h_eq (t : ℝ) :
      (Real.log t)⁻¹ * ∫ u in (0 : ℝ)..Real.log t,
          (NormedSpace.exp (u • (A + (1 / 2 : ℝ) • (1 : Matrix ι ι ℝ))) * Γ₀ *
            (NormedSpace.exp (u • (A + (1 / 2 : ℝ) • (1 : Matrix ι ι ℝ))))ᵀ) a b =
        ∑ i : ι, ∑ j : ι,
          (Real.log t)⁻¹ * ((P⁻¹ a i * ΓT i j * (P⁻¹)ᵀ j b) *
            ∫ u in (0 : ℝ)..Real.log t, Real.exp (-(lam i + lam j - 1) * u)) := by
    simp_rw [hentry]
    have hint_ij (i j : ι) : IntervalIntegrable
        (fun u ↦ (P⁻¹ a i * ΓT i j * (P⁻¹)ᵀ j b) * Real.exp (-(lam i + lam j - 1) * u))
        volume 0 (Real.log t) :=
      ((Real.continuous_exp.comp (continuous_const_mul _)).const_mul _).intervalIntegrable _ _
    have houter := (hint_sum Finset.univ (f := fun i u ↦ ∑ j : ι,
        (P⁻¹ a i * ΓT i j * (P⁻¹)ᵀ j b) * Real.exp (-(lam i + lam j - 1) * u))
      fun i _ ↦ (hint_sum Finset.univ fun j _ ↦ hint_ij i j).1).2
    change (Real.log t)⁻¹ * ∫ u in (0 : ℝ)..Real.log t, ∑ i : ι, ∑ j : ι,
        (P⁻¹ a i * ΓT i j * (P⁻¹)ᵀ j b) * Real.exp (-(lam i + lam j - 1) * u) = _
    rw [houter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [(hint_sum Finset.univ fun j _ ↦ hint_ij i j).2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [intervalIntegral.integral_const_mul]
  have htarget :
      (∑ i : ι, ∑ j : ι,
          if lam i = 1 / 2 ∧ lam j = 1 / 2 then P⁻¹ a i * ΓT i j * (P⁻¹)ᵀ j b else 0) =
        (P⁻¹ * criticalCovMatrix lam (P * Γ₀ * Pᵀ) * (P⁻¹)ᵀ) a b := by
    rw [Finset.sum_comm]
    simp only [Matrix.mul_apply, criticalCovMatrix_apply, Finset.sum_mul, ΓT]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hij : lam i = 1 / 2 ∧ lam j = 1 / 2 <;> simp [hij]
  rw [htarget] at hsum_lim
  exact hsum_lim.congr fun t ↦ (h_eq t).symm

end CovarianceMatrices

end ProbabilityTheory
