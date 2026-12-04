module

public import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
public import PaperLib.Statistics.Asymptotic.MaximumLikelihood.Basic

import PaperLib.MeasureTheory.Constructions.CaratheodoryJoint
import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Probability.StrongLaw
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Score CLT, Bahadur Expansion, Quadratic LLR Expansion, and MLE Asymptotic Normality

Following Cramér (1946), Lehmann (1999, *Elements of Large-Sample Theory*, Chapter 7), and
van der Vaart (1998, *Asymptotic Statistics*, Chapter 5), this module proves asymptotic normality
and quadratic log-likelihood expansions for consistent score roots under
`ProbabilityTheory.IsCramerRegularDensity`:

1. **Normalized score sum and score CLT**: `ProbabilityTheory.normalizedScoreSum` converges in
   distribution to `multivariateGaussian 0 (densityFisherMatrix ν f θ₀)`
   (`ProbabilityTheory.tendstoInDistribution_normalizedScoreSum`).
2. **Convergence in probability of consistent score roots**: `a.s.` convergence implies norm
   convergence in probability (`ProbabilityTheory.tendsto_measureReal_norm_sub_ge_of_ae_tendsto`),
   and Carathéodory measurability yields `iidScoreVec ≠ 0` in probability tending to `0`
   (`ProbabilityTheory.tendsto_measureReal_iidScoreVec_ne_zero_of_ae`).
3. **Bahadur representation and quadratic LLR expansion**: consistent score roots satisfy
   `√m • (θ_hat m - θ₀) - I₀⁻¹ (normalizedScoreSum f X θ₀ m) → 0` in probability
   (`ProbabilityTheory.tendsto_measureReal_bahadur_remainder_iidScoreVec`), and both `√m`-tight
   and Bahadur estimators admit a second-order LLR remainder tending to `0` in probability
   (`ProbabilityTheory.tendsto_measureReal_llr_quadratic_remainder_iidScoreVec`).
4. **Asymptotic normality**: `√m • (θ_hat m - θ₀)` converges in distribution to
   `multivariateGaussian 0 (densityFisherMatrix ν f θ₀)⁻¹`
   (`ProbabilityTheory.tendstoInDistribution_sqrt_smul_sub_of_iidScoreVec`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set WithLp
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### 1. Normalized Score Sum and Convergence in Probability Helper -/

section NormalizedScoreDef

variable {𝒳 Ω ι : Type*} [DecidableEq ι]

/-- Normalized score sum `((m : ℝ).sqrt)⁻¹ • ∑ i : Fin m, singleScoreVec f (X i.val ω) θ₀`. -/
def normalizedScoreSum (f : 𝒳 → EuclideanSpace ℝ ι → ℝ) (X : ℕ → Ω → 𝒳)
    (θ₀ : EuclideanSpace ℝ ι) (m : ℕ) (ω : Ω) : EuclideanSpace ℝ ι :=
  ((m : ℝ).sqrt)⁻¹ • ∑ i : Fin m, singleScoreVec f (X i.val ω) θ₀

theorem normalizedScoreSum_def (f : 𝒳 → EuclideanSpace ℝ ι → ℝ) (X : ℕ → Ω → 𝒳)
    (θ₀ : EuclideanSpace ℝ ι) (m : ℕ) (ω : Ω) : normalizedScoreSum f X θ₀ m ω =
      ((m : ℝ).sqrt)⁻¹ • ∑ i : Fin m, singleScoreVec f (X i.val ω) θ₀ := by rfl

@[simp, grind =] theorem normalizedScoreSum_apply (f : 𝒳 → EuclideanSpace ℝ ι → ℝ)
    (X : ℕ → Ω → 𝒳) (θ₀ : EuclideanSpace ℝ ι) (m : ℕ) (ω : Ω) : normalizedScoreSum f X θ₀ m ω =
      ((m : ℝ).sqrt)⁻¹ • ∑ i : Fin m, singleScoreVec f (X i.val ω) θ₀ := by rfl

end NormalizedScoreDef

section NormConvergenceHelper

/-- Almost-sure convergence of `AEMeasurable` estimators implies convergence in probability of the
norm distance to the limit. -/
theorem tendsto_measureReal_norm_sub_ge_of_ae_tendsto {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {P : Measure Ω} [IsFiniteMeasure P] {θ_hat : ℕ → Ω → E} {θ₀ : E}
    (hmeas : ∀ m, AEMeasurable (θ_hat m) P)
    (hae : ∀ᵐ ω ∂P, Tendsto (fun m ↦ θ_hat m ω) atTop (𝓝 θ₀)) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun m ↦ P.real {ω | δ ≤ ‖θ_hat m ω - θ₀‖}) atTop (𝓝 0) :=
  (tendstoInMeasure_iff_measureReal_norm.mp
    (tendstoInMeasure_of_tendsto_ae (fun m ↦ (hmeas m).aestronglyMeasurable) hae)) δ hδ

end NormConvergenceHelper

/-! ### 2. Score CLT, Bahadur Expansion, Quadratic LLR Expansion, and Asymptotic Normality -/

private lemma abs_ofLp_le_norm {ι : Type*} [Fintype ι] (v : EuclideanSpace ℝ ι) (k : ι) :
    |v.ofLp k| ≤ ‖v‖ :=
  Real.norm_eq_abs (v.ofLp k) ▸ PiLp.norm_apply_le v k

private lemma norm_le_card_mul_of_forall_abs_le {ι : Type*} [Fintype ι]
    {v : EuclideanSpace ℝ ι} {B : ℝ} (h : ∀ k : ι, |v.ofLp k| ≤ B) :
    ‖v‖ ≤ (Fintype.card ι : ℝ) * B := by
  classical
  have hv : v = ∑ k : ι, v.ofLp k • EuclideanSpace.single k (1 : ℝ) := by
    ext j; simp [Pi.single_apply]
  exact (hv ▸ norm_sum_le _ _).trans <| (Finset.sum_le_sum fun k _ ↦ by
    simpa [norm_smul, PiLp.norm_single, Real.norm_eq_abs] using h k).trans_eq (by simp)

private lemma sum_fin_eq_sum_range {α : Type*} [AddCommMonoid α] (g : ℕ → α) (m : ℕ) :
    (∑ i : Fin m, g i.val) = ∑ i ∈ Finset.range m, g i := by
  induction m with
  | zero => simp
  | succ m ih => rw [Fin.sum_univ_castSucc, Finset.sum_range_succ, ← ih]; rfl

private lemma sum_le_mul_of_div_le {m : ℕ} (hm : (0 : ℝ) < m) {g : Fin m → ℝ} {C : ℝ}
    (h : (∑ i, g i) / (m : ℝ) ≤ C) : ∑ i, g i ≤ (m : ℝ) * C :=
  ((div_le_iff₀ hm).mp h).trans_eq (mul_comm _ _)

private lemma strong_law_fin_sum_of_hasLaw {𝒳 Ω : Type*} [MeasurableSpace 𝒳] [MeasurableSpace Ω]
    {P : Measure Ω} {P₀ : Measure 𝒳} {X : ℕ → Ω → 𝒳} (hindep : iIndepFun X P)
    (hlaw : ∀ n, HasLaw (X n) P₀ P) {g : 𝒳 → ℝ} (hg_meas : Measurable g)
    (hg_int : Integrable g P₀) :
    ∀ᵐ ω ∂P, Tendsto (fun m : ℕ ↦ (∑ i : Fin m, g (X i.val ω)) / (m : ℝ))
      atTop (𝓝 (∫ x, g x ∂P₀)) := by
  have hint0 : Integrable (fun ω ↦ g (X 0 ω)) P := (integrable_map_measure
    hg_meas.aestronglyMeasurable (hlaw 0).aemeasurable).mp ((hlaw 0).map_eq.symm ▸ hg_int)
  have hmeq : ∫ ω, g (X 0 ω) ∂P = ∫ x, g x ∂P₀ := by
    rw [← integral_map (hlaw 0).aemeasurable hg_meas.aestronglyMeasurable, (hlaw 0).map_eq]
  filter_upwards [strong_law_ae_real (fun n ω ↦ g (X n ω)) hint0
    (fun _ _ hij ↦ (hindep.indepFun hij).comp hg_meas hg_meas) fun n ↦ (IdentDistrib.mk
      (hlaw n).aemeasurable (hlaw 0).aemeasurable ((hlaw n).map_eq.trans (hlaw 0).map_eq.symm)
      ).comp hg_meas] with ω hω
  exact hmeq ▸ hω.congr fun m ↦ by rw [← sum_fin_eq_sum_range]

private abbrev hessAvgBad {𝒳 Ω ι : Type*} [DecidableEq ι]
    (f : 𝒳 → EuclideanSpace ℝ ι → ℝ) (I₀ : Matrix ι ι ℝ) (X : ℕ → Ω → 𝒳)
    (θ₀ : EuclideanSpace ℝ ι) (δH : ℝ) (m : ℕ) : Set Ω :=
  {ω | ∃ k j : ι, δH ≤ |(∑ i : Fin m, singleHessianMat f (X i.val ω) θ₀ k j) / (m : ℝ) + I₀ k j|}

private abbrev avgMBad {𝒳 Ω : Type*} [MeasurableSpace 𝒳] (M : 𝒳 → ℝ) (P₀ : Measure 𝒳)
    (X : ℕ → Ω → 𝒳) (m : ℕ) : Set Ω :=
  {ω | 1 ≤ |(∑ i : Fin m, M (X i.val ω)) / (m : ℝ) - ∫ x, M x ∂P₀|}

section AsymptoticNormality

variable {𝒳 Ω ι : Type*} [MeasurableSpace 𝒳] [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]

/-- **Score central limit theorem**: under `IsCramerRegularDensity ν U S f θ₀`,
`normalizedScoreSum f X θ₀` converges in distribution to `multivariateGaussian 0 I₀`. -/
theorem tendstoInDistribution_normalizedScoreSum {ν : Measure 𝒳} {U : Set (EuclideanSpace ℝ ι)}
    {S : Set 𝒳} {f : 𝒳 → EuclideanSpace ℝ ι → ℝ} {θ₀ : EuclideanSpace ℝ ι}
    (hreg : IsCramerRegularDensity ν U S f θ₀) {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → 𝒳} (hindep : iIndepFun X P)
    (hlaw : ∀ n, HasLaw (X n) (parametricDensityMeasure ν f θ₀) P)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → EuclideanSpace ℝ ι}
    (hZ : HasLaw Z (multivariateGaussian 0 (densityFisherMatrix ν f θ₀)) P') :
    TendstoInDistribution (normalizedScoreSum f X θ₀) atTop Z (fun _ ↦ P) P' := by
  have hr := isCramerRegularDensity_iff.mp hreg
  have := hreg.isProbabilityMeasure_parametricDensityMeasure hr.2.1
  have hsc := (hr.2.2.2.2.2.1 θ₀ hr.2.1).1
  have hsc_m : Measurable (fun x : 𝒳 ↦ singleScoreVec f x θ₀) :=
    (PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).measurable.comp (measurable_pi_iff.mpr hsc)
  let Y : ℕ → Ω → EuclideanSpace ℝ ι := fun n ω ↦ singleScoreVec f (X n ω) θ₀
  have hLp_Y : MemLp (Y 0) 2 P := (MeasureTheory.memLp_piLp_iff).mpr fun k ↦
    (memLp_map_measure_iff (hsc k).aestronglyMeasurable (hlaw 0).aemeasurable).mp
      ((hlaw 0).map_eq.symm ▸ (hr.2.2.2.2.2.2.1 k).1)
  have hmean_Y : ∫ ω, Y 0 ω ∂P = 0 := by
    ext k; change (EuclideanSpace.proj (𝕜 := ℝ) k) (∫ ω, Y 0 ω ∂P) = 0
    rw [← (EuclideanSpace.proj (𝕜 := ℝ) k).integral_comp_comm (hLp_Y.integrable one_le_two)]
    change ∫ ω, (singleScoreVec f (X 0 ω) θ₀).ofLp k ∂P = 0
    rw [← integral_map (hlaw 0).aemeasurable (hsc k).aestronglyMeasurable, (hlaw 0).map_eq,
      (hr.2.2.2.2.2.2.1 k).2]
  have hcov_Y : TauCeti.covMatrix (P.map (Y 0)) = densityFisherMatrix ν f θ₀ := by
    ext k j; rw [covMatrix_map_apply hLp_Y k j,
      ← hreg.covariance_singleScoreVec_eq_densityFisherMatrix, ← (hlaw 0).map_eq,
      covariance_map_fun ((hlaw 0).map_eq.symm ▸ (hsc k).aestronglyMeasurable)
        ((hlaw 0).map_eq.symm ▸ (hsc j).aestronglyMeasurable) (hlaw 0).aemeasurable]
  refine (tendstoInDistribution_inv_sqrt_smul_sum_sub_multivariateGaussian
    (hindep.comp (fun _ x ↦ singleScoreVec f x θ₀) fun _ ↦ hsc_m) (fun k ↦ (IdentDistrib.mk
      (hlaw k).aemeasurable (hlaw 0).aemeasurable ((hlaw k).map_eq.trans (hlaw 0).map_eq.symm)
      ).comp hsc_m) hLp_Y (hcov_Y.symm ▸ hZ)).congr (fun m ↦ .of_forall fun ω ↦ ?_) .rfl
  change ((m : ℝ).sqrt)⁻¹ • (∑ k ∈ Finset.range m, Y k ω - (m : ℝ) • ∫ ω', Y 0 ω' ∂P) = _
  rw [hmean_Y, smul_zero, sub_zero, normalizedScoreSum_apply, ← sum_fin_eq_sum_range]

private lemma measureReal_le_add2_null {P : Measure Ω} [IsFiniteMeasure P] {A B₁ B₂ N : Set Ω}
    (hsub : A ⊆ (B₁ ∪ B₂) ∪ N) (hN : P N = 0) : P.real A ≤ P.real B₁ + P.real B₂ :=
  (measureReal_mono hsub (measure_ne_top P _)).trans ((measureReal_union_le _ _).trans <| by
    rw [show P.real N = 0 by simp [Measure.real, hN], add_zero]; exact measureReal_union_le _ _)

private lemma measureReal_le_add4_null {P : Measure Ω} [IsFiniteMeasure P]
    {A B₁ B₂ B₃ B₄ N : Set Ω} (hsub : A ⊆ (B₁ ∪ ((B₂ ∪ B₃) ∪ B₄)) ∪ N) (hN : P N = 0) :
    P.real A ≤ P.real B₁ + (P.real B₂ + P.real B₃ + P.real B₄) :=
  (measureReal_le_add2_null hsub hN).trans (add_le_add le_rfl <|
    (measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) le_rfl))

private lemma exists_eventually_measureReal_norm_score_ge_lt {ν : Measure 𝒳}
    {U : Set (EuclideanSpace ℝ ι)} {S : Set 𝒳} {f : 𝒳 → EuclideanSpace ℝ ι → ℝ}
    {θ₀ : EuclideanSpace ℝ ι} (hreg : IsCramerRegularDensity ν U S f θ₀)
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → 𝒳} (hindep : iIndepFun X P)
    (hlaw : ∀ n, HasLaw (X n) (parametricDensityMeasure ν f θ₀) P) {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ᶠ m in atTop, P.real {ω | R ≤ ‖normalizedScoreSum f X θ₀ m ω‖} < ξ := by
  let I₀ := densityFisherMatrix ν f θ₀
  let C : ℕ → Set (EuclideanSpace ℝ ι) := fun k ↦ {z | ((k : ℝ) + 1) ≤ ‖z‖}
  have hclt := tendstoInDistribution_normalizedScoreSum hreg hindep hlaw
    (HasLaw.id (μ := multivariateGaussian 0 I₀))
  have hC_cl (k : ℕ) : IsClosed (C k) := isClosed_le continuous_const continuous_norm
  have htend : Tendsto (fun k : ℕ ↦ (multivariateGaussian 0 I₀) (C k)) atTop (𝓝 0) := by
    have hempty : (⋂ k : ℕ, C k) = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun z h ↦ by
      obtain ⟨k, hk⟩ := exists_nat_gt ‖z‖
      have hk' : (k : ℝ) + 1 ≤ ‖z‖ := mem_iInter.mp h k; linarith
    simpa only [Function.comp_def, hempty, measure_empty] using tendsto_measure_iInter_atTop
      (μ := multivariateGaussian 0 I₀) (fun k ↦ (hC_cl k).nullMeasurableSet)
      (fun a b hab z (hz : (b : ℝ) + 1 ≤ ‖z‖) ↦ show (a : ℝ) + 1 ≤ ‖z‖ by
        linarith [Nat.cast_le (α := ℝ).mpr hab]) ⟨0, measure_ne_top _ _⟩
  obtain ⟨k, hk⟩ := (htend.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr (half_pos hξ)))).exists
  have hs : atTop.limsup (fun m ↦ P.map (normalizedScoreSum f X θ₀ m) (C k)) ≤
      (multivariateGaussian 0 I₀) (C k) := by
    simpa [Measure.map_id] using
      ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hclt.tendsto (hC_cl k)
  refine ⟨(k : ℝ) + 1, le_add_of_nonneg_left (Nat.cast_nonneg k), ?_⟩
  filter_upwards [eventually_lt_of_limsup_lt (hs.trans_lt
    (hk.trans ((ENNReal.ofReal_lt_ofReal_iff hξ).mpr (half_lt_self hξ))))] with m hm
  rw [Measure.map_apply_of_aemeasurable (hclt.forall_aemeasurable m)
    (hC_cl k).measurableSet] at hm
  exact ENNReal.toReal_lt_of_lt_ofReal hm

private lemma tendsto_measureReal_avg_sub_ge {P : Measure Ω} [IsProbabilityMeasure P]
    {P₀ : Measure 𝒳} {X : ℕ → Ω → 𝒳} (hindep : iIndepFun X P) (hlaw : ∀ n, HasLaw (X n) P₀ P)
    {g : 𝒳 → ℝ} (hg_meas : Measurable g) (hg_int : Integrable g P₀) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun m ↦ P.real {ω | δ ≤ |(∑ i : Fin m, g (X i.val ω)) / (m : ℝ) - ∫ x, g x ∂P₀|})
      atTop (𝓝 0) :=
  (tendstoInMeasure_iff_measureReal_norm.mp (tendstoInMeasure_of_tendsto_ae (fun _ ↦
    ((Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦
      hg_meas.comp_aemeasurable (hlaw i.val).aemeasurable).div_const _).aestronglyMeasurable)
    (strong_law_fin_sum_of_hasLaw hindep hlaw hg_meas hg_int))) δ hδ

private lemma tendsto_measureReal_hessAndMBad {ν : Measure 𝒳} {U : Set (EuclideanSpace ℝ ι)}
    {S : Set 𝒳} {f : 𝒳 → EuclideanSpace ℝ ι → ℝ} {θ₀ : EuclideanSpace ℝ ι}
    (hreg : IsCramerRegularDensity ν U S f θ₀) {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → 𝒳} (hindep : iIndepFun X P)
    (hlaw : ∀ n, HasLaw (X n) (parametricDensityMeasure ν f θ₀) P) {M : 𝒳 → ℝ}
    (hM_meas : Measurable M) (hM_int : Integrable M (parametricDensityMeasure ν f θ₀))
    {δH : ℝ} (hδH : 0 < δH) :
    Tendsto (fun m ↦ P.real (hessAvgBad f (densityFisherMatrix ν f θ₀) X θ₀ δH m ∪
      avgMBad M (parametricDensityMeasure ν f θ₀) X m)) atTop (𝓝 0) := by
  have hr := isCramerRegularDensity_iff.mp hreg
  have hH_bad : Tendsto (fun m ↦ P.real (hessAvgBad f (densityFisherMatrix ν f θ₀) X θ₀ δH m))
      atTop (𝓝 0) := squeeze_zero (fun _ ↦ measureReal_nonneg) (fun m ↦ (measureReal_mono
    (s₁ := hessAvgBad f (densityFisherMatrix ν f θ₀) X θ₀ δH m)
    (fun ω ⟨k, j, h⟩ ↦ mem_iUnion₂.mpr ⟨k, Finset.mem_univ k, mem_iUnion₂.mpr
      ⟨j, Finset.mem_univ j, h⟩⟩) (measure_ne_top P _)).trans ((measureReal_biUnion_finset_le _ _
    ).trans (Finset.sum_le_sum fun k _ ↦ measureReal_biUnion_finset_le _ _))) (by
    rw [show (0 : ℝ) = ∑ _ : ι, ∑ _ : ι, (0 : ℝ) by simp]
    exact tendsto_finsetSum Finset.univ fun k _ ↦ tendsto_finsetSum Finset.univ fun j _ ↦ by
      have hint := hr.2.2.2.2.2.2.2.1.1 k j
      have heq : ∫ x, singleHessianMat f x θ₀ k j ∂parametricDensityMeasure ν f θ₀ =
          -densityFisherMatrix ν f θ₀ k j := by linarith [hint.2]
      simpa only [heq, sub_neg_eq_add] using tendsto_measureReal_avg_sub_ge hindep hlaw
        ((hr.2.2.2.2.2.1 θ₀ hr.2.1).2 k j) hint.1 hδH)
  exact squeeze_zero (fun _ ↦ measureReal_nonneg) (fun m ↦ measureReal_union_le _ _)
    (by simpa only [add_zero] using
      hH_bad.add (tendsto_measureReal_avg_sub_ge hindep hlaw hM_meas hM_int one_pos))

/-- If `θ_hat` is `AEMeasurable`, converges a.s. to `θ₀`, and solves `iidScoreVec = 0` eventually
a.s., then `P.real {ω | iidScoreVec ... ≠ 0} → 0`. -/
theorem tendsto_measureReal_iidScoreVec_ne_zero_of_ae {ν : Measure 𝒳}
    {U : Set (EuclideanSpace ℝ ι)} {S : Set 𝒳} {f : 𝒳 → EuclideanSpace ℝ ι → ℝ}
    {θ₀ : EuclideanSpace ℝ ι} (hreg : IsCramerRegularDensity ν U S f θ₀)
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → 𝒳}
    (hlaw : ∀ n, HasLaw (X n) (parametricDensityMeasure ν f θ₀) P)
    {θ_hat : ℕ → Ω → EuclideanSpace ℝ ι} (hmeas : ∀ m, AEMeasurable (θ_hat m) P)
    (hae : ∀ᵐ ω ∂P, Tendsto (fun m ↦ θ_hat m ω) atTop (𝓝 θ₀) ∧
      ∀ᶠ m in atTop, iidScoreVec f (fun i : Fin m ↦ X i.val ω) (θ_hat m ω) = 0) :
    Tendsto (fun m ↦ P.real {ω | iidScoreVec f (fun i : Fin m ↦ X i.val ω) (θ_hat m ω) ≠ 0})
      atTop (𝓝 0) := by
  classical
  have hr := isCramerRegularDensity_iff.mp hreg
  let _ : Nonempty U := ⟨⟨θ₀, hr.2.1⟩⟩; obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq U
  let scU : 𝒳 × U → EuclideanSpace ℝ ι :=
    fun p ↦ S.indicator (fun x ↦ singleScoreVec f x p.2.1) p.1
  have hscU_meas : Measurable scU := measurable_of_continuous_right_of_measurable_denseSeq hd
    (fun x ↦ by
      by_cases hx : x ∈ S
      · simp only [scU, Set.indicator_of_mem hx]
        exact (PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).comp (continuous_pi fun k ↦
          continuous_iff_continuousAt.mpr fun u ↦ by
            simp_rw [singleScoreVec_ofLp]
            exact (((hr.2.2.2.2.1 x hx).contDiffAt (hr.1.mem_nhds u.2)).hasFDerivAt_fderiv_apply
              le_rfl (EuclideanSpace.single k 1)).differentiableAt.continuousAt.comp
              continuous_subtype_val.continuousAt)
      · simp only [scU, Set.indicator_of_notMem hx]; exact continuous_const) fun i ↦
      ((PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).measurable.comp (measurable_pi_iff.mpr
        (hr.2.2.2.2.2.1 (d i).1 (d i).2).1)).indicator hr.2.2.1
  let toU : EuclideanSpace ℝ ι → U := fun θ ↦ if h : θ ∈ U then ⟨θ, h⟩ else ⟨θ₀, hr.2.1⟩
  let θ' := fun m ↦ (hmeas m).mk (θ_hat m); let X' := fun n ↦ (hlaw n).aemeasurable.mk (X n)
  let g : ℕ → Ω → EuclideanSpace ℝ ι := fun m ω ↦ ∑ i : Fin m, scU (X' i.val ω, toU (θ' m ω))
  let B : ℕ → Set Ω := fun m ↦ {ω | θ' m ω ∈ U ∧ g m ω ≠ 0}
  have hg_eq {m : ℕ} {ω : Ω} (hU : θ_hat m ω ∈ U) (hS : ∀ n, X n ω ∈ S)
      (hX : ∀ n, X n ω = X' n ω) (hθ : θ_hat m ω = θ' m ω) :
      g m ω = iidScoreVec f (fun i : Fin m ↦ X i.val ω) (θ_hat m ω) := by
    rw [iidScoreVec_eq_sum fun i ↦ ((hr.2.2.2.2.1 _ (hS i.val)).contDiffAt
      (hr.1.mem_nhds hU)).differentiableAt (by decide)]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [scU, toU, ← hX i.val, ← hθ, hS i.val, hU]
  have hind_ae : ∀ᵐ ω ∂P, Tendsto (fun m ↦ (B m).indicator (fun _ ↦ (1 : ℝ)) ω) atTop (𝓝 0) := by
    filter_upwards [hreg.ae_forall_mem_support_of_hasLaw hlaw, ae_all_iff.mpr fun m ↦
      (hmeas m).ae_eq_mk, ae_all_iff.mpr fun n ↦ (hlaw n).aemeasurable.ae_eq_mk, hae] with
      ω hω_S hω_θ hω_X ⟨hω_lim, hω_zero⟩
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hω_lim.eventually (hr.1.mem_nhds hr.2.1), hω_zero] with m hm_U hm_z
    exact (Set.indicator_of_notMem (by simp [B, hg_eq hm_U hω_S hω_X (hω_θ m), hm_z]) _).symm
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.isOpen_iff.mp hr.1 θ₀ hr.2.1
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun m ↦ ?_) <| by
    have hg_meas (m : ℕ) : Measurable (g m) := Finset.measurable_sum Finset.univ fun i _ ↦
      hscU_meas.comp ((hlaw i.val).aemeasurable.measurable_mk.prodMk
        ((Measurable.dite measurable_id measurable_const hr.1.measurableSet).comp
          (hmeas m).measurable_mk))
    simpa only [add_zero] using (tendsto_measureReal_norm_sub_ge_of_ae_tendsto hmeas
      (hae.mono fun _ h ↦ h.1) hδ_pos).add ((tendstoInMeasure_iff_measureReal_norm.mp
        (tendstoInMeasure_of_tendsto_ae (fun m ↦ (measurable_const.indicator
          (((hmeas m).measurable_mk hr.1.measurableSet).inter
            (hg_meas m (measurableSet_singleton 0).compl))).aestronglyMeasurable) hind_ae))
        (1 / 2) (by positivity))
  refine measureReal_le_add2_null (fun ω hne ↦ ?_) (measure_union_null (measure_union_null
    (hreg.null_exists_not_mem_support hlaw) <| by
      simpa only [not_forall, ne_eq, not_not] using
        ae_iff.mp (ae_all_iff.mpr fun n ↦ (hlaw n).aemeasurable.ae_eq_mk))
    (ae_iff.mp (hmeas m).ae_eq_mk))
  by_contra hnot
  simp only [mem_union, mem_ofPred_eq, not_or, not_le, not_exists, not_not] at hnot
  obtain ⟨⟨hδ_lt, h12⟩, ⟨hS, hX⟩, hθ⟩ := hnot
  have hU : θ_hat m ω ∈ U := hδ_ball (by simpa [Metric.mem_ball, dist_eq_norm] using hδ_lt)
  have h1 : (B m).indicator (fun _ ↦ (1 : ℝ)) ω = 1 := Set.indicator_of_mem (s := B m) (a := ω)
    ⟨by dsimp only [θ']; rwa [← hθ], by rw [hg_eq hU hS hX hθ]; exact hne⟩ _
  change ‖(B m).indicator (fun _ ↦ (1 : ℝ)) ω - 0‖ < 1 / 2 at h12; norm_num [h1] at h12

omit [MeasurableSpace 𝒳] [MeasurableSpace Ω] in
private lemma norm_fisher_smul_sub_score_le {U : Set (EuclideanSpace ℝ ι)} (hU : IsOpen U)
    {θ₀ d : EuclideanSpace ℝ ι} {r₀ δH CM : ℝ} (hsub : Metric.closedBall θ₀ r₀ ⊆ U)
    {f : 𝒳 → EuclideanSpace ℝ ι → ℝ} {m : ℕ} (hm1 : 1 ≤ m) {xm : Fin m → 𝒳}
    (hc2 : ∀ i : Fin m, ContDiffOn ℝ 2 (singleLogLik f (xm i)) U) {M : 𝒳 → ℝ}
    (hM0 : ∀ i, 0 ≤ M (xm i)) (hd : ‖d‖ ≤ r₀)
    (hlip : ∀ i, ∀ θ ∈ Metric.closedBall θ₀ r₀, ∀ k j : ι,
      |singleHessianMat f (xm i) θ k j - singleHessianMat f (xm i) θ₀ k j| ≤ M (xm i) * ‖θ - θ₀‖)
    {I₀ : Matrix ι ι ℝ} (hI₀_symm : I₀.IsSymm) (hsc_zero : iidScoreVec f xm (θ₀ + d) = 0)
    (hδH0 : 0 ≤ δH)
    (hH : ∀ k j : ι, |(∑ i : Fin m, singleHessianMat f (xm i) θ₀ k j) / (m : ℝ) + I₀ k j| ≤ δH)
    (hM_bar : (∑ i : Fin m, M (xm i)) / (m : ℝ) ≤ CM) :
    ‖I₀.toEuclideanLin ((m : ℝ).sqrt • d) -
        ((m : ℝ).sqrt)⁻¹ • ∑ i : Fin m, singleScoreVec f (xm i) θ₀‖ ≤
      (Fintype.card ι : ℝ) ^ 2 * (δH + CM * ‖d‖) * ‖(m : ℝ).sqrt • d‖ := by
  let u := (m : ℝ).sqrt • d; let Δ := ((m : ℝ).sqrt)⁻¹ • ∑ i : Fin m, singleScoreVec f (xm i) θ₀
  let H_sum : ι → ι → ℝ := fun k j ↦ ∑ i : Fin m, singleHessianMat f (xm i) θ₀ k j
  let dH : ι → ι → ℝ := fun k j ↦ H_sum k j / (m : ℝ) + I₀ k j
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1; have hsqrt_pos := Real.sqrt_pos.mpr hm_pos
  have hnorm_u : ‖u‖ = (m : ℝ).sqrt * ‖d‖ := by
    simp [u, norm_smul, Real.norm_of_nonneg hsqrt_pos.le]
  have hdiv (A : ℝ) : (m : ℝ).sqrt * (A / (m : ℝ)) = ((m : ℝ).sqrt)⁻¹ * A := by
    rw [div_eq_mul_inv]; nth_rw 2 [← Real.mul_self_sqrt hm_pos.le]; field_simp [hsqrt_pos.ne']
  have hd_U : θ₀ + d ∈ U :=
    hsub (by rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]; exact hd)
  have hsc_sum (j : ι) : ∑ i : Fin m, (singleScoreVec f (xm i) (θ₀ + d)).ofLp j = 0 := by
    have hz := congrArg (fun v : EuclideanSpace ℝ ι ↦ v.ofLp j) (iidScoreVec_eq_sum (θ := θ₀ + d)
      fun i ↦ ((hc2 i).contDiffAt (hU.mem_nhds hd_U)).differentiableAt (by decide))
    simp only [hsc_zero, PiLp.zero_apply, WithLp.ofLp_sum, Finset.sum_apply] at hz; exact hz.symm
  refine (norm_le_card_mul_of_forall_abs_le (B := (Fintype.card ι : ℝ) * (δH + CM * ‖d‖) * ‖u‖)
    fun j ↦ ?_).trans_eq (by ring)
  have hsum_eq : -∑ i : Fin m, (singleScoreVec f (xm i) θ₀).ofLp j -
      ∑ k : ι, H_sum k j * d.ofLp k = ∑ i : Fin m, ((singleScoreVec f (xm i) (θ₀ + d)).ofLp j -
        (singleScoreVec f (xm i) θ₀).ofLp j -
        ∑ k : ι, singleHessianMat f (xm i) θ₀ k j * d.ofLp k) := by
    simp only [Finset.sum_sub_distrib, hsc_sum j, zero_sub, H_sum]; rw [Finset.sum_comm]
    simp [Finset.sum_mul]
  have hmul_tay : |((m : ℝ).sqrt)⁻¹ * (-∑ i : Fin m, (singleScoreVec f (xm i) θ₀).ofLp j -
      ∑ k : ι, H_sum k j * d.ofLp k)| ≤
      (Fintype.card ι : ℝ) * (((∑ i : Fin m, M (xm i)) / (m : ℝ)) * ‖d‖) * ‖u‖ := by
    have hsum_le := (Finset.abs_sum_le_sum_abs _ Finset.univ).trans ((Finset.sum_le_sum fun i _ ↦
      abs_singleScoreVec_taylor_le hU hsub (hc2 i) (hM0 i) hd (hlip i) j).trans_eq <| by
      rw [← Finset.sum_mul, ← Finset.mul_sum])
    rw [hsum_eq, abs_mul, abs_of_nonneg (inv_nonneg.mpr hsqrt_pos.le)]
    exact (mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hsqrt_pos.le)).trans_eq (by
      rw [hnorm_u]; nth_rw 2 [(Real.mul_self_sqrt hm_pos.le).symm]; field_simp [hsqrt_pos.ne'])
  have hlhs_eq : ((m : ℝ).sqrt)⁻¹ * (-∑ i : Fin m, (singleScoreVec f (xm i) θ₀).ofLp j -
      ∑ k : ι, H_sum k j * d.ofLp k) =
      (I₀.toEuclideanLin u - Δ).ofLp j - (m : ℝ).sqrt * ∑ k : ι, dH k j * d.ofLp k := by
    have hI_eq : (I₀.toEuclideanLin u).ofLp j = (m : ℝ).sqrt * ∑ k : ι, I₀ k j * d.ofLp k := by
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, u,
        PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [show I₀ j k = I₀ k j from congrFun (congrFun hI₀_symm k) j]; ring
    rw [PiLp.sub_apply, hI_eq, show Δ.ofLp j = ((m : ℝ).sqrt)⁻¹ *
      ∑ i : Fin m, (singleScoreVec f (xm i) θ₀).ofLp j by simp [Δ],
      show (m : ℝ).sqrt * ∑ k : ι, dH k j * d.ofLp k = (m : ℝ).sqrt * ∑ k : ι, I₀ k j * d.ofLp k +
          ((m : ℝ).sqrt)⁻¹ * ∑ k : ι, H_sum k j * d.ofLp k from by
        simp only [dH, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ by
          rw [add_mul, mul_add, ← mul_assoc, ← mul_assoc, hdiv]; ring]; ring
  have hH_bound :
      |(m : ℝ).sqrt * ∑ k : ι, dH k j * d.ofLp k| ≤ (Fintype.card ι : ℝ) * δH * ‖u‖ := by
    rw [abs_mul, abs_of_nonneg hsqrt_pos.le]
    have hsum_dH : |∑ k : ι, dH k j * d.ofLp k| ≤ (Fintype.card ι : ℝ) * δH * ‖d‖ :=
      (Finset.abs_sum_le_sum_abs _ Finset.univ).trans <| (Finset.sum_le_card_nsmul _ _ (δH * ‖d‖)
        fun k _ ↦ (abs_mul _ _).trans_le (mul_le_mul (hH k j) (abs_ofLp_le_norm d k)
          (abs_nonneg _) hδH0)).trans_eq (by simp [mul_assoc])
    exact (mul_le_mul_of_nonneg_left hsum_dH hsqrt_pos.le).trans_eq (by rw [hnorm_u]; ring)
  rw [hlhs_eq] at hmul_tay
  linarith [abs_sub_abs_le_abs_sub ((I₀.toEuclideanLin u - Δ).ofLp j)
    ((m : ℝ).sqrt * ∑ k : ι, dH k j * d.ofLp k), hmul_tay.trans (by gcongr :
      (Fintype.card ι : ℝ) * (((∑ i : Fin m, M (xm i)) / (m : ℝ)) * ‖d‖) * ‖u‖ ≤
        (Fintype.card ι : ℝ) * (CM * ‖d‖) * ‖u‖), hH_bound]

/-- **Bahadur linear representation of consistent score roots**: under
`IsCramerRegularDensity ν U S f θ₀`, any estimator sequence `θ_hat` consistent in probability
and solving `iidScoreVec = 0` with probability tending to `1` satisfies
`√m • (θ_hat m - θ₀) - I₀⁻¹ (normalizedScoreSum f X θ₀ m) → 0` in probability. -/
theorem tendsto_measureReal_bahadur_remainder_iidScoreVec {ν : Measure 𝒳}
    {U : Set (EuclideanSpace ℝ ι)} {S : Set 𝒳} {f : 𝒳 → EuclideanSpace ℝ ι → ℝ}
    {θ₀ : EuclideanSpace ℝ ι} (hreg : IsCramerRegularDensity ν U S f θ₀)
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → 𝒳} (hindep : iIndepFun X P)
    (hlaw : ∀ n, HasLaw (X n) (parametricDensityMeasure ν f θ₀) P)
    {θ_hat : ℕ → Ω → EuclideanSpace ℝ ι}
    (hcons : ∀ δ : ℝ, 0 < δ → Tendsto (fun m : ℕ ↦ P.real {ω | δ ≤ ‖θ_hat m ω - θ₀‖}) atTop (𝓝 0))
    (hscore : Tendsto (fun m ↦
      P.real {ω | iidScoreVec f (fun i : Fin m ↦ X i.val ω) (θ_hat m ω) ≠ 0}) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun m : ℕ ↦ P.real {ω | ε ≤ ‖(m : ℝ).sqrt • (θ_hat m ω - θ₀) -
      (densityFisherMatrix ν f θ₀)⁻¹.toEuclideanLin (normalizedScoreSum f X θ₀ m ω)‖})
      atTop (𝓝 0) := by
  have hr := isCramerRegularDensity_iff.mp hreg
  let P₀ := parametricDensityMeasure ν f θ₀; let I₀ := densityFisherMatrix ν f θ₀
  have := hreg.isProbabilityMeasure_parametricDensityMeasure hr.2.1
  have hu₀ : IsUnit I₀.det := isUnit_iff_ne_zero.mpr hreg.posDef_densityFisherMatrix.det_pos.ne'
  obtain ⟨lam, hlam_pos, _, hlam_lin⟩ := hreg.exists_pos_mul_norm_le_fisher
  obtain ⟨r₀, hr₀_pos, hr₀_sub, M, hM_meas, hM_int, hM_nn, hM_lip⟩ := hr.2.2.2.2.2.2.2.2
  have hM_nn_int : 0 ≤ ∫ x, M x ∂P₀ := integral_nonneg hM_nn
  let CM := ∫ x, M x ∂P₀ + 1; let Cι := (Fintype.card ι : ℝ) ^ 2
  have hCM_pos : 0 < CM := add_pos_of_nonneg_of_pos hM_nn_int zero_lt_one
  have hCι_ne : Cι + 1 ≠ 0 := by positivity
  rw [Metric.tendsto_nhds]; intro η hη
  obtain ⟨R, _, hR_ev⟩ :=
    exists_eventually_measureReal_norm_score_ge_lt hreg hindep hlaw (half_pos hη)
  let B := (Cι + 1) * (CM + 1) * ((2 / lam) * R + 1); have hB_pos : 0 < B := by positivity
  let δH := min (lam / (4 * (Cι + 1))) (lam * ε / (3 * B))
  let δd := min r₀ (min (lam / (4 * (Cι + 1) * CM)) (lam * ε / (3 * B)))
  have hδH_pos : 0 < δH := lt_min (by positivity) (by positivity)
  have hδd_pos : 0 < δd := lt_min hr₀_pos (lt_min (by positivity) (by positivity))
  have hbad : Tendsto (fun m ↦ P.real {ω | δd ≤ ‖θ_hat m ω - θ₀‖} +
      P.real {ω | iidScoreVec f (fun i : Fin m ↦ X i.val ω) (θ_hat m ω) ≠ 0} +
      P.real (hessAvgBad f I₀ X θ₀ δH m ∪ avgMBad M P₀ X m)) atTop (𝓝 0) := by
    simpa using ((hcons δd hδd_pos).add hscore).add
      (tendsto_measureReal_hessAndMBad hreg hindep hlaw hM_meas hM_int hδH_pos)
  filter_upwards [eventually_ge_atTop 1, hR_ev, hbad.eventually (gt_mem_nhds (half_pos hη))]
    with m hm1 hm_R hm_bad
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  refine (measureReal_le_add4_null (B₁ := {ω | R ≤ ‖normalizedScoreSum f X θ₀ m ω‖})
    (B₂ := {ω | δd ≤ ‖θ_hat m ω - θ₀‖})
    (B₃ := {ω | iidScoreVec f (fun i : Fin m ↦ X i.val ω) (θ_hat m ω) ≠ 0})
    (B₄ := hessAvgBad f I₀ X θ₀ δH m ∪ avgMBad M P₀ X m) (fun ω hω_ge ↦ by
      by_contra hnot
      simp only [hessAvgBad, avgMBad, mem_union, mem_ofPred_eq, not_or, not_le, not_exists,
        not_not] at hnot
      obtain ⟨⟨hΔ_lt, ⟨⟨hd_lt, hsc_z⟩, hhe_lt, hM_lt⟩⟩, hω_S⟩ := hnot
      let d := θ_hat m ω - θ₀; let u := (m : ℝ).sqrt • d; let Δ := normalizedScoreSum f X θ₀ m ω
      have hnorm_diff : ‖I₀.toEuclideanLin u - Δ‖ ≤ Cι * (δH + CM * ‖d‖) * ‖u‖ :=
        norm_fisher_smul_sub_score_le (CM := CM) hr.1 hr₀_sub hm1
          (fun i ↦ hr.2.2.2.2.1 _ (hω_S i.val)) (fun _ ↦ hM_nn _)
          (hd_lt.le.trans (min_le_left _ _)) (fun i ↦ hM_lip _ (hω_S i.val))
          (isSymm_densityFisherMatrix ν f θ₀) (by simpa [d] using hsc_z) hδH_pos.le
          (fun k j ↦ (hhe_lt k j).le) (by have := (abs_lt.mp hM_lt).2; linarith)
      have h1 : Cι * δH ≤ lam / 4 := (mul_le_mul (by linarith : Cι ≤ Cι + 1) (min_le_left _ _)
        hδH_pos.le (by positivity)).trans_eq (by field_simp [hCι_ne])
      have h2 : Cι * (CM * ‖d‖) ≤ lam / 4 := (mul_le_mul (by linarith : Cι ≤ Cι + 1)
        (mul_le_mul_of_nonneg_left (hd_lt.le.trans ((min_le_right _ _).trans (min_le_left _ _)))
          hCM_pos.le) (by positivity) (by positivity)).trans_eq
        (by field_simp [hCM_pos.ne', hCι_ne])
      have h3 : lam * ‖u‖ ≤ ‖Δ‖ + ‖I₀.toEuclideanLin u - Δ‖ := (hlam_lin u).trans <| by
        simpa only [add_sub_cancel] using norm_add_le Δ (I₀.toEuclideanLin u - Δ)
      have h4 : ‖I₀.toEuclideanLin u - Δ‖ ≤ (lam / 2) * ‖u‖ := hnorm_diff.trans <|
        (mul_le_mul_of_nonneg_right (by linarith : Cι * (δH + CM * ‖d‖) ≤ lam / 2)
          (norm_nonneg u)).trans_eq (by ring)
      have hlamR : (lam / 2) * ((2 / lam) * R) = R := by field_simp [hlam_pos.ne']
      have hu_bound : ‖u‖ ≤ (2 / lam) * R := le_of_mul_le_mul_left
        (by linarith : (lam / 2) * ‖u‖ ≤ (lam / 2) * ((2 / lam) * R)) (by positivity)
      have hlin_inv : I₀.toEuclideanLin (u - I₀⁻¹.toEuclideanLin Δ) = I₀.toEuclideanLin u - Δ := by
        rw [map_sub]; congr 1; simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply,
          Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu₀, Matrix.one_mulVec, toLp_ofLp]
      have hmul_c : δH + CM * ‖d‖ ≤ (CM + 1) * (δH + ‖d‖) := by
        nlinarith [hδH_pos.le, norm_nonneg d, hM_nn_int]
      have hbound_eps : Cι * (δH + CM * ‖d‖) * ‖u‖ ≤ (2 / 3) * (lam * ε) :=
        ((mul_le_mul (mul_le_mul (by linarith : Cι ≤ Cι + 1) hmul_c (by positivity)
          (by positivity)) (by linarith : ‖u‖ ≤ (2 / lam) * R + 1) (norm_nonneg _)
          (by positivity)).trans_eq (by dsimp only [B]; ring)).trans <|
          (mul_le_mul_of_nonneg_left (add_le_add (min_le_right _ _)
            (hd_lt.le.trans ((min_le_right _ _).trans (min_le_right _ _)))) hB_pos.le).trans_eq
            (by field_simp [hB_pos.ne']; ring)
      exact not_lt_of_ge (show ε ≤ ‖u - I₀⁻¹.toEuclideanLin Δ‖ from hω_ge)
        (lt_of_mul_lt_mul_left ((hlam_lin _).trans_lt <| hlin_inv ▸ hnorm_diff.trans_lt
          (hbound_eps.trans_lt (by linarith [mul_pos hlam_pos hε]))) hlam_pos.le))
    (hreg.null_exists_not_mem_support hlaw)).trans_lt (by dsimp only [I₀] at *; linarith)

omit [MeasurableSpace 𝒳] [MeasurableSpace Ω] in
/-- Exact algebraic decomposition of `iidLogLik θ_hat - iidLogLik θ₀` into linear score pairing,
Fisher quadratic form, and quadratic remainder. -/
theorem iidLogLik_sub_eq_quadratic_add_remainder (f : 𝒳 → EuclideanSpace ℝ ι → ℝ)
    (X : ℕ → Ω → 𝒳) (θ₀ : EuclideanSpace ℝ ι) (θ_hat : ℕ → Ω → EuclideanSpace ℝ ι)
    (I₀ : Matrix ι ι ℝ) (m : ℕ) (ω : Ω) :
    iidLogLik f (fun i : Fin m ↦ X i.val ω) (θ_hat m ω) -
      iidLogLik f (fun i : Fin m ↦ X i.val ω) θ₀ =
    ⟪(m : ℝ).sqrt • (θ_hat m ω - θ₀), normalizedScoreSum f X θ₀ m ω⟫ -
      (1 / 2) * ⟪(m : ℝ).sqrt • (θ_hat m ω - θ₀),
        I₀.toEuclideanLin ((m : ℝ).sqrt • (θ_hat m ω - θ₀))⟫ +
      ((iidLogLik f (fun i : Fin m ↦ X i.val ω) (θ_hat m ω) -
          iidLogLik f (fun i : Fin m ↦ X i.val ω) θ₀) -
        (⟪(m : ℝ).sqrt • (θ_hat m ω - θ₀), normalizedScoreSum f X θ₀ m ω⟫ -
          (1 / 2) * ⟪(m : ℝ).sqrt • (θ_hat m ω - θ₀),
            I₀.toEuclideanLin ((m : ℝ).sqrt • (θ_hat m ω - θ₀))⟫)) := by ring

/-- **Quadratic log-likelihood expansion for `√m`-tight estimators**. -/
theorem tendsto_measureReal_llr_quadratic_remainder_of_tight {ν : Measure 𝒳}
    {U : Set (EuclideanSpace ℝ ι)} {S : Set 𝒳} {f : 𝒳 → EuclideanSpace ℝ ι → ℝ}
    {θ₀ : EuclideanSpace ℝ ι} (hreg : IsCramerRegularDensity ν U S f θ₀)
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → 𝒳} (hindep : iIndepFun X P)
    (hlaw : ∀ n, HasLaw (X n) (parametricDensityMeasure ν f θ₀) P)
    {θ_hat : ℕ → Ω → EuclideanSpace ℝ ι}
    (htight : ∀ ξ : ℝ, 0 < ξ → ∃ R : ℝ,
      ∀ᶠ m : ℕ in atTop, P.real {ω | R ≤ ‖(m : ℝ).sqrt • (θ_hat m ω - θ₀)‖} < ξ)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun m ↦ P.real {ω | ε ≤ |(iidLogLik f (fun i : Fin m ↦ X i.val ω) (θ_hat m ω) -
        iidLogLik f (fun i : Fin m ↦ X i.val ω) θ₀) -
      (⟪(m : ℝ).sqrt • (θ_hat m ω - θ₀), normalizedScoreSum f X θ₀ m ω⟫ -
        (1 / 2) * ⟪(m : ℝ).sqrt • (θ_hat m ω - θ₀),
          (densityFisherMatrix ν f θ₀).toEuclideanLin
            ((m : ℝ).sqrt • (θ_hat m ω - θ₀))⟫)|}) atTop (𝓝 0) := by
  have hr := isCramerRegularDensity_iff.mp hreg
  let P₀ := parametricDensityMeasure ν f θ₀; let I₀ := densityFisherMatrix ν f θ₀
  have := hreg.isProbabilityMeasure_parametricDensityMeasure hr.2.1
  obtain ⟨r₀, hr₀_pos, hr₀_sub, M, hM_meas, hM_int, hM_nn, hM_lip⟩ := hr.2.2.2.2.2.2.2.2
  let CM := ∫ x, M x ∂P₀ + 1; let Cι := (Fintype.card ι : ℝ) ^ 2
  have hCM_pos : 0 < CM := add_pos_of_nonneg_of_pos (integral_nonneg hM_nn) zero_lt_one
  have hCι_ne : Cι + 1 ≠ 0 := by positivity
  rw [Metric.tendsto_nhds]; intro η hη; obtain ⟨R₀, hR₀_ev⟩ := htight (η / 2) (half_pos hη)
  let R := max R₀ 1; have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let δH := ε / (2 * (Cι + 1) * R ^ 2); let δd := min r₀ (ε / (3 * (Cι + 1) * CM * R ^ 2))
  have hδH_pos : 0 < δH := by positivity
  have hδd_pos : 0 < δd := lt_min hr₀_pos (by positivity)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((R / δd) ^ 2 + 1)
  filter_upwards [eventually_ge_atTop (max 1 N₀), hR₀_ev,
    (tendsto_measureReal_hessAndMBad hreg hindep hlaw hM_meas hM_int hδH_pos).eventually
      (gt_mem_nhds (half_pos hη))] with m hm_ge hm_R hm_bad
  have hm1 : 1 ≤ m := (le_max_left 1 N₀).trans hm_ge
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1; have hsqrt_pos := Real.sqrt_pos.mpr hm_pos
  have hm_sqrt_gt : R / δd < (m : ℝ).sqrt := ((le_abs_self _).trans_eq
    (Real.sqrt_sq_eq_abs _).symm).trans_lt (Real.sqrt_lt_sqrt (sq_nonneg _)
    (by linarith [show (N₀ : ℝ) ≤ m from Nat.cast_le.mpr ((le_max_right 1 N₀).trans hm_ge)]))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  refine (measureReal_le_add2_null (B₁ := {ω | R₀ ≤ ‖(m : ℝ).sqrt • (θ_hat m ω - θ₀)‖})
    (B₂ := hessAvgBad f I₀ X θ₀ δH m ∪ avgMBad M P₀ X m) (fun ω hω_ge ↦ by
      by_contra hnot
      simp only [hessAvgBad, avgMBad, mem_union, mem_ofPred_eq, not_or, not_le, not_exists,
        not_not] at hnot
      obtain ⟨⟨hu_R₀, hhe_lt, hM_lt⟩, hω_S⟩ := hnot
      let d := θ_hat m ω - θ₀; let xm : Fin m → 𝒳 := fun i ↦ X i.val ω
      have hnorm_u : ‖(m : ℝ).sqrt • d‖ = (m : ℝ).sqrt * ‖d‖ := by
        simp [norm_smul, Real.norm_of_nonneg hsqrt_pos.le]
      have hd_lt : ‖d‖ < δd := lt_of_mul_lt_mul_left ((lt_of_lt_of_le (hnorm_u ▸
        (hu_R₀ : ‖(m : ℝ).sqrt • d‖ < R₀)) (le_max_left R₀ 1)).trans
        ((div_lt_iff₀ hδd_pos).mp hm_sqrt_gt)) hsqrt_pos.le
      have hquad := abs_iidLogLik_sub_quad_le hr.1 hr₀_sub hm1
        (fun i ↦ hr.2.2.2.2.1 _ (hω_S i.val)) (fun _ ↦ hM_nn _)
        (hd_lt.le.trans (min_le_left _ _)) (fun i ↦ hM_lip _ (hω_S i.val))
        (isSymm_densityFisherMatrix ν f θ₀) hδH_pos.le fun k j ↦ (hhe_lt k j).le
      have hlhs_eq : (iidLogLik f xm (θ₀ + d) - iidLogLik f xm θ₀ -
          ⟪∑ i : Fin m, singleScoreVec f (xm i) θ₀, d⟫ + (1 / 2) * (m : ℝ) *
            ⟪d, I₀.toEuclideanLin d⟫) = (iidLogLik f xm (θ_hat m ω) - iidLogLik f xm θ₀) -
          (⟪(m : ℝ).sqrt • d, normalizedScoreSum f X θ₀ m ω⟫ -
            (1 / 2) * ⟪(m : ℝ).sqrt • d, I₀.toEuclideanLin ((m : ℝ).sqrt • d)⟫) := by
        rw [show ⟪(m : ℝ).sqrt • d, normalizedScoreSum f X θ₀ m ω⟫ =
            ⟪∑ i : Fin m, singleScoreVec f (xm i) θ₀, d⟫ by
          rw [normalizedScoreSum_apply, real_inner_smul_left, real_inner_smul_right, ← mul_assoc,
            mul_inv_cancel₀ hsqrt_pos.ne', one_mul, real_inner_comm],
          show ⟪(m : ℝ).sqrt • d, I₀.toEuclideanLin ((m : ℝ).sqrt • d)⟫ =
            (m : ℝ) * ⟪d, I₀.toEuclideanLin d⟫ by rw [map_smul, real_inner_smul_left,
            real_inner_smul_right, ← mul_assoc, Real.mul_self_sqrt hm_pos.le],
          show θ₀ + d = θ_hat m ω by simp [d]]; ring
      have hm_sq : (m : ℝ) * ‖d‖ ^ 2 = ‖(m : ℝ).sqrt • d‖ ^ 2 := by
        rw [hnorm_u, mul_pow, Real.sq_sqrt hm_pos.le]
      have hu_le_R : ‖(m : ℝ).sqrt • d‖ ≤ R := (hu_R₀ : _ < R₀).le.trans (le_max_left R₀ 1)
      have ht1 : (1 / 2) * (m : ℝ) * Cι * δH * ‖d‖ ^ 2 ≤ ε / 4 :=
        (by rw [← hm_sq]; ring : _ = (1 / 2) * δH * (Cι * ‖(m : ℝ).sqrt • d‖ ^ 2)).trans_le <|
          (mul_le_mul_of_nonneg_left (mul_le_mul (by linarith : Cι ≤ Cι + 1)
            (pow_le_pow_left₀ (norm_nonneg _) hu_le_R 2) (sq_nonneg _) (by positivity))
            (by positivity)).trans_eq (by dsimp only [δH]; field_simp [hR_pos.ne', hCι_ne]; ring)
      have ht2 : (∑ i : Fin m, M (xm i)) * Cι * ‖d‖ ^ 3 ≤ ε / 3 :=
        (((mul_le_mul_of_nonneg_right (mul_le_mul (sum_le_mul_of_div_le (C := CM) hm_pos
          (by linarith [(abs_lt.mp hM_lt).2])) (by linarith : Cι ≤ Cι + 1) (by positivity)
          (by positivity)) (by positivity)).trans_eq (by rw [← hm_sq]; ring) :
          _ ≤ (Cι + 1) * CM * ‖(m : ℝ).sqrt • d‖ ^ 2 * ‖d‖).trans (mul_le_mul
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hu_le_R 2) (by positivity))
          (hd_lt.le.trans (min_le_right _ _)) (norm_nonneg _) (by positivity))).trans_eq
          (by field_simp [hCM_pos.ne', hR_pos.ne', hCι_ne])
      rw [hlhs_eq] at hquad
      exact not_lt_of_ge hω_ge (hquad.trans_lt (by change (1 / 2) * (m : ℝ) * Cι * δH * ‖d‖ ^ 2 +
        (∑ i : Fin m, M (xm i)) * Cι * ‖d‖ ^ 3 < ε; linarith)))
    (hreg.null_exists_not_mem_support hlaw)).trans_lt (by dsimp only [I₀] at *; linarith)

/-- **Quadratic log-likelihood expansion under Bahadur linearization**. -/
theorem tendsto_measureReal_llr_quadratic_remainder_of_bahadur {ν : Measure 𝒳}
    {U : Set (EuclideanSpace ℝ ι)} {S : Set 𝒳} {f : 𝒳 → EuclideanSpace ℝ ι → ℝ}
    {θ₀ : EuclideanSpace ℝ ι} (hreg : IsCramerRegularDensity ν U S f θ₀)
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → 𝒳} (hindep : iIndepFun X P)
    (hlaw : ∀ n, HasLaw (X n) (parametricDensityMeasure ν f θ₀) P)
    {θ_hat : ℕ → Ω → EuclideanSpace ℝ ι}
    (hbah : ∀ ε : ℝ, 0 < ε → Tendsto (fun m : ℕ ↦ P.real {ω | ε ≤ ‖(m : ℝ).sqrt •
      (θ_hat m ω - θ₀) - (densityFisherMatrix ν f θ₀)⁻¹.toEuclideanLin
        (normalizedScoreSum f X θ₀ m ω)‖}) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun m ↦ P.real {ω | ε ≤ |(iidLogLik f (fun i : Fin m ↦ X i.val ω) (θ_hat m ω) -
        iidLogLik f (fun i : Fin m ↦ X i.val ω) θ₀) -
      (⟪(m : ℝ).sqrt • (θ_hat m ω - θ₀), normalizedScoreSum f X θ₀ m ω⟫ -
        (1 / 2) * ⟪(m : ℝ).sqrt • (θ_hat m ω - θ₀),
          (densityFisherMatrix ν f θ₀).toEuclideanLin
            ((m : ℝ).sqrt • (θ_hat m ω - θ₀))⟫)|}) atTop (𝓝 0) := by
  refine tendsto_measureReal_llr_quadratic_remainder_of_tight hreg hindep hlaw (fun ξ hξ ↦ ?_) hε
  obtain ⟨R_sc, _, hR_ev⟩ :=
    exists_eventually_measureReal_norm_score_ge_lt hreg hindep hlaw (half_pos hξ)
  let L := Matrix.toEuclideanCLM (𝕜 := ℝ) (densityFisherMatrix ν f θ₀)⁻¹
  refine ⟨‖L‖ * R_sc + 1, ?_⟩
  filter_upwards [hR_ev, (hbah 1 one_pos).eventually (gt_mem_nhds (half_pos hξ))]
    with m hm_sc hm_b
  have hm_b' : P.real {ω | 1 ≤ ‖(m : ℝ).sqrt • (θ_hat m ω - θ₀) -
      L (normalizedScoreSum f X θ₀ m ω)‖} < ξ / 2 := by
    simpa only [L, Matrix.toEuclideanCLM_apply] using hm_b
  refine (measureReal_mono (s₂ := {ω | 1 ≤ ‖(m : ℝ).sqrt • (θ_hat m ω - θ₀) -
      L (normalizedScoreSum f X θ₀ m ω)‖} ∪ {ω | R_sc ≤ ‖normalizedScoreSum f X θ₀ m ω‖})
    (fun ω hω ↦ by
      by_contra hnot; simp only [mem_union, mem_ofPred_eq, not_or, not_le] at hnot
      have hL := (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left hnot.2.le (norm_nonneg L))
      have htri := norm_add_le ((m : ℝ).sqrt • (θ_hat m ω - θ₀) -
        L (normalizedScoreSum f X θ₀ m ω)) (L (normalizedScoreSum f X θ₀ m ω))
      rw [sub_add_cancel] at htri; linarith [show ‖L‖ * R_sc + 1 ≤ _ from hω, hnot.1])
    (measure_ne_top P _)).trans_lt <| (measureReal_union_le _ _).trans_lt (by linarith)

/-- **Quadratic log-likelihood expansion for consistent score roots**. -/
theorem tendsto_measureReal_llr_quadratic_remainder_iidScoreVec {ν : Measure 𝒳}
    {U : Set (EuclideanSpace ℝ ι)} {S : Set 𝒳} {f : 𝒳 → EuclideanSpace ℝ ι → ℝ}
    {θ₀ : EuclideanSpace ℝ ι} (hreg : IsCramerRegularDensity ν U S f θ₀)
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → 𝒳} (hindep : iIndepFun X P)
    (hlaw : ∀ n, HasLaw (X n) (parametricDensityMeasure ν f θ₀) P)
    {θ_hat : ℕ → Ω → EuclideanSpace ℝ ι}
    (hcons : ∀ δ : ℝ, 0 < δ → Tendsto (fun m : ℕ ↦ P.real {ω | δ ≤ ‖θ_hat m ω - θ₀‖}) atTop (𝓝 0))
    (hscore : Tendsto (fun m ↦
      P.real {ω | iidScoreVec f (fun i : Fin m ↦ X i.val ω) (θ_hat m ω) ≠ 0}) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun m ↦ P.real {ω | ε ≤ |(iidLogLik f (fun i : Fin m ↦ X i.val ω) (θ_hat m ω) -
        iidLogLik f (fun i : Fin m ↦ X i.val ω) θ₀) -
      (⟪(m : ℝ).sqrt • (θ_hat m ω - θ₀), normalizedScoreSum f X θ₀ m ω⟫ -
        (1 / 2) * ⟪(m : ℝ).sqrt • (θ_hat m ω - θ₀),
          (densityFisherMatrix ν f θ₀).toEuclideanLin
            ((m : ℝ).sqrt • (θ_hat m ω - θ₀))⟫)|}) atTop (𝓝 0) :=
  tendsto_measureReal_llr_quadratic_remainder_of_bahadur hreg hindep hlaw (fun _ hδ ↦
    tendsto_measureReal_bahadur_remainder_iidScoreVec hreg hindep hlaw hcons hscore hδ) hε

/-- **Asymptotic normality under Bahadur linearization**: `√m • (θ_hat m - θ₀)` converges in
distribution to `multivariateGaussian 0 I₀⁻¹`. -/
theorem tendstoInDistribution_sqrt_smul_sub_of_bahadur {ν : Measure 𝒳}
    {U : Set (EuclideanSpace ℝ ι)} {S : Set 𝒳} {f : 𝒳 → EuclideanSpace ℝ ι → ℝ}
    {θ₀ : EuclideanSpace ℝ ι} (hreg : IsCramerRegularDensity ν U S f θ₀)
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → 𝒳} (hindep : iIndepFun X P)
    (hlaw : ∀ n, HasLaw (X n) (parametricDensityMeasure ν f θ₀) P)
    {θ_hat : ℕ → Ω → EuclideanSpace ℝ ι} (hmeas : ∀ m, AEMeasurable (θ_hat m) P)
    (hbah : ∀ ε : ℝ, 0 < ε → Tendsto (fun m : ℕ ↦ P.real {ω | ε ≤ ‖(m : ℝ).sqrt •
      (θ_hat m ω - θ₀) - (densityFisherMatrix ν f θ₀)⁻¹.toEuclideanLin
        (normalizedScoreSum f X θ₀ m ω)‖}) atTop (𝓝 0))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → EuclideanSpace ℝ ι}
    (hZ : HasLaw Z (multivariateGaussian 0 (densityFisherMatrix ν f θ₀)⁻¹) P') :
    TendstoInDistribution (fun (m : ℕ) (ω : Ω) ↦ (m : ℝ).sqrt • (θ_hat m ω - θ₀)) atTop Z
      (fun _ ↦ P) P' := by
  let I₀ := densityFisherMatrix ν f θ₀; let L := Matrix.toEuclideanCLM (𝕜 := ℝ) I₀⁻¹
  have hL_clt := (tendstoInDistribution_normalizedScoreSum hreg hindep hlaw
    (HasLaw.id (μ := multivariateGaussian 0 I₀))).continuous_comp L.continuous
  have hcov : I₀⁻¹ * densityFisherMatrix ν f θ₀ * I₀⁻¹.transpose = I₀⁻¹ := by
    dsimp only [I₀]; rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr
      hreg.posDef_densityFisherMatrix.det_pos.ne'), Matrix.one_mul,
      ← Matrix.conjTranspose_eq_transpose_of_trivial,
      hreg.posDef_densityFisherMatrix.inv.isHermitian.eq]
  have hmap : (multivariateGaussian 0 I₀).map (⇑L ∘ id) = multivariateGaussian 0 I₀⁻¹ := by
    rw [show (⇑L ∘ id) = fun x ↦ I₀⁻¹.toEuclideanLin x from funext fun _ ↦ rfl]
    simpa only [map_zero, add_zero, hcov] using
      TauCeti.Probability.map_affine_multivariateGaussian (0 : EuclideanSpace ℝ ι)
        hreg.posDef_densityFisherMatrix.posSemidef I₀⁻¹ 0
  refine tendstoInDistribution_of_tendsto_measure_dist_ge ⟨hL_clt.forall_aemeasurable,
    hZ.aemeasurable, by
      have ht := hL_clt.tendsto
      rwa [show (⟨(multivariateGaussian 0 I₀).map (⇑L ∘ id), (Measure.isProbabilityMeasure_map_iff
        (L.continuous.measurable.comp measurable_id).aemeasurable).mpr inferInstance⟩ :
          ProbabilityMeasure (EuclideanSpace ℝ ι)) =
        ⟨P'.map Z, (Measure.isProbabilityMeasure_map_iff hZ.aemeasurable).mpr inferInstance⟩ from
        Subtype.ext (hmap.trans hZ.map_eq.symm)] at ht⟩
    (fun m ↦ ((hmeas m).sub_const θ₀).const_smul (m : ℝ).sqrt) fun ε hε ↦ by
      simpa only [Function.comp_apply, dist_eq_norm, norm_sub_rev, L,
        Matrix.toEuclideanCLM_apply] using hbah ε hε

/-- **Cramér–Lehmann asymptotic normality of consistent score roots**: `√m • (θ_hat m - θ₀)`
converges in distribution to `multivariateGaussian 0 (densityFisherMatrix ν f θ₀)⁻¹`. -/
theorem tendstoInDistribution_sqrt_smul_sub_of_iidScoreVec {ν : Measure 𝒳}
    {U : Set (EuclideanSpace ℝ ι)} {S : Set 𝒳} {f : 𝒳 → EuclideanSpace ℝ ι → ℝ}
    {θ₀ : EuclideanSpace ℝ ι} (hreg : IsCramerRegularDensity ν U S f θ₀)
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → 𝒳} (hindep : iIndepFun X P)
    (hlaw : ∀ n, HasLaw (X n) (parametricDensityMeasure ν f θ₀) P)
    {θ_hat : ℕ → Ω → EuclideanSpace ℝ ι} (hmeas : ∀ m, AEMeasurable (θ_hat m) P)
    (hcons : ∀ δ : ℝ, 0 < δ → Tendsto (fun m : ℕ ↦ P.real {ω | δ ≤ ‖θ_hat m ω - θ₀‖}) atTop (𝓝 0))
    (hscore : Tendsto (fun m ↦
      P.real {ω | iidScoreVec f (fun i : Fin m ↦ X i.val ω) (θ_hat m ω) ≠ 0}) atTop (𝓝 0))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → EuclideanSpace ℝ ι}
    (hZ : HasLaw Z (multivariateGaussian 0 (densityFisherMatrix ν f θ₀)⁻¹) P') :
    TendstoInDistribution (fun (m : ℕ) (ω : Ω) ↦ (m : ℝ).sqrt • (θ_hat m ω - θ₀)) atTop Z
      (fun _ ↦ P) P' :=
  tendstoInDistribution_sqrt_smul_sub_of_bahadur hreg hindep hlaw hmeas (fun _ hδ ↦
    tendsto_measureReal_bahadur_remainder_iidScoreVec hreg hindep hlaw hcons hscore hδ) hZ

end AsymptoticNormality

end ProbabilityTheory

end
