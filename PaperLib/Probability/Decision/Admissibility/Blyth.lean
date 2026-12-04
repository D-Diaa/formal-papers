module

public import PaperLib.Probability.Decision.Admissibility.Basic
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs

import Mathlib.MeasureTheory.Measure.TotalVariation.Basic

/-!
# Blyth's Limiting-Bayes Admissibility and Total-Variation Risk Continuity

Open-support Bayes admissibility under semicontinuous risk, Blyth's limiting-Bayes admissibility
criterion (including the ratio-limit formulation), and total-variation continuity of bounded-loss
frequentist risk functions.

## Main declarations

- `ProbabilityTheory.isAdmissibleEstimator_of_bayes_open_pos`,
  `ProbabilityTheory.isAdmissibleEstimator_of_bayes_isOpenPosMeasure`: Bayes admissibility under
  positive open-set support and semicontinuous risk.
- `ProbabilityTheory.isAdmissibleEstimator_of_blyth`,
  `ProbabilityTheory.isAdmissibleEstimator_of_blyth_tendsto_div`: Blyth's limiting-Bayes
  admissibility method and its ratio-limit corollary.
- `ProbabilityTheory.estimatorRisk_le_of_bounded`,
  `ProbabilityTheory.continuous_toReal_estimatorRisk_of_tvDist`,
  `ProbabilityTheory.continuous_estimatorRisk_of_tvDist`,
  `ProbabilityTheory.continuous_estimatorRisk_of_tvDist_iSup`: bounded-loss risk upper bound and
  total-variation continuity of frequentist risk functions.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

section OpenSupportAndBlyth

variable {Θ X Y : Type*} [TopologicalSpace Θ] [MeasurableSpace Θ]
  [MeasurableSpace X] [MeasurableSpace Y] {ℓ : Θ → Y → ℝ≥0∞} {P : Kernel Θ X} {κ : Kernel X Y}

private lemma exists_open_gap_of_strictlyRiskDominates {κ' : Kernel X Y}
    (hlsc : LowerSemicontinuous (estimatorRisk ℓ P κ))
    (husc : UpperSemicontinuous (estimatorRisk ℓ P κ'))
    (hstrict : StrictlyRiskDominates ℓ P κ' κ) :
    ∃ (V : Set Θ) (q₁ q₂ δ : ℝ≥0),
      IsOpen V ∧ V.Nonempty ∧ 0 < q₂ ∧ 0 < δ ∧ q₁ + δ = q₂ ∧
        (∀ θ ∈ V, estimatorRisk ℓ P κ' θ ≤ q₁) ∧
        (∀ θ ∈ V, (q₂ : ℝ≥0∞) ≤ estimatorRisk ℓ P κ θ) ∧
        ∀ θ ∈ V, estimatorRisk ℓ P κ' θ + δ ≤ estimatorRisk ℓ P κ θ := by
  obtain ⟨θ₀, hlt⟩ := hstrict.exists_lt
  obtain ⟨q₁, hκ'_lt_q₁, hq₁_lt_κ⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hlt
  obtain ⟨q₂, hq₁_lt_q₂, hq₂_lt_κ⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hq₁_lt_κ
  have hq₁q₂ : q₁ < q₂ := by exact_mod_cast hq₁_lt_q₂
  set V : Set Θ :=
    {θ | estimatorRisk ℓ P κ' θ < q₁} ∩ {θ | (q₂ : ℝ≥0∞) < estimatorRisk ℓ P κ θ}
  have hV_open : IsOpen V := (husc.isOpen_preimage q₁).inter (hlsc.isOpen_preimage q₂)
  have hV_ne : V.Nonempty := ⟨θ₀, hκ'_lt_q₁, hq₂_lt_κ⟩
  set δ : ℝ≥0 := q₂ - q₁
  have hδ_pos : 0 < δ := tsub_pos_of_lt hq₁q₂
  have hq₂_pos : 0 < q₂ := zero_le.trans_lt hq₁q₂
  have hadd : q₁ + δ = q₂ := add_tsub_cancel_of_le hq₁q₂.le
  refine ⟨V, q₁, q₂, δ, hV_open, hV_ne, hq₂_pos, hδ_pos, hadd,
    fun θ hθ ↦ hθ.1.le, fun θ hθ ↦ hθ.2.le, fun θ hθ ↦ ?_⟩
  calc estimatorRisk ℓ P κ' θ + δ
      ≤ (q₁ : ℝ≥0∞) + δ := by gcongr; exact hθ.1.le
    _ = q₂ := by exact_mod_cast hadd
    _ ≤ estimatorRisk ℓ P κ θ := hθ.2.le

variable [OpensMeasurableSpace Θ]

private lemma add_mul_measure_le_avgRisk_of_gap {κ' : Kernel X Y} (π : Measure Θ)
    (hdom : RiskDominates ℓ P κ' κ) {V : Set Θ} (hV_open : IsOpen V) {δ : ℝ≥0}
    (hgap : ∀ θ ∈ V, estimatorRisk ℓ P κ' θ + δ ≤ estimatorRisk ℓ P κ θ) :
    (δ : ℝ≥0∞) * π V + avgRisk ℓ P κ' π ≤ avgRisk ℓ P κ π := by
  have hVm : MeasurableSet V := hV_open.measurableSet
  have hV_int :
      (∫⁻ θ in V, estimatorRisk ℓ P κ' θ ∂π) + (δ : ℝ≥0∞) * π V ≤
        ∫⁻ θ in V, estimatorRisk ℓ P κ θ ∂π := by
    have hconst : (δ : ℝ≥0∞) * π V = ∫⁻ _ in V, (δ : ℝ≥0∞) ∂π := by simp
    rw [hconst, ← lintegral_add_right _ measurable_const]
    exact setLIntegral_mono' hVm fun θ hθ ↦ hgap θ hθ
  have hVc_int :
      (∫⁻ θ in Vᶜ, estimatorRisk ℓ P κ' θ ∂π) ≤ ∫⁻ θ in Vᶜ, estimatorRisk ℓ P κ θ ∂π :=
    lintegral_mono (riskDominates_iff.1 hdom)
  calc (δ : ℝ≥0∞) * π V + avgRisk ℓ P κ' π
      = ((∫⁻ θ in V, estimatorRisk ℓ P κ' θ ∂π) + (δ : ℝ≥0∞) * π V) +
          ∫⁻ θ in Vᶜ, estimatorRisk ℓ P κ' θ ∂π := by
        rw [avgRisk_eq_lintegral_estimatorRisk, ← lintegral_add_compl _ hVm]
        ac_rfl
    _ ≤ (∫⁻ θ in V, estimatorRisk ℓ P κ θ ∂π) + ∫⁻ θ in Vᶜ, estimatorRisk ℓ P κ θ ∂π :=
        add_le_add hV_int hVc_int
    _ = avgRisk ℓ P κ π := by
        rw [lintegral_add_compl _ hVm, avgRisk_eq_lintegral_estimatorRisk]

/-- Positive open-set support and semicontinuous risk imply Bayes admissibility: if $\pi(U) > 0$
for every nonempty open set $U \subseteq \Theta$, $R(\cdot, \kappa)$ is lower semicontinuous,
$R(\cdot, \kappa')$ is upper semicontinuous for every Markov kernel $\kappa'$, and $\kappa$ is a
Markov Bayes estimator for $\pi$ with $r(\pi, \kappa) < \infty$, then $\kappa$ is admissible. -/
theorem isAdmissibleEstimator_of_bayes_open_pos {π : Measure Θ} [hκ : IsMarkovKernel κ]
    (hopen : ∀ U : Set Θ, IsOpen U → U.Nonempty → 0 < π U)
    (hlsc : LowerSemicontinuous (estimatorRisk ℓ P κ))
    (husc : ∀ κ' : Kernel X Y, IsMarkovKernel κ' → UpperSemicontinuous (estimatorRisk ℓ P κ'))
    (hfin : avgRisk ℓ P κ π < ∞) (hbayes : IsBayesEstimator ℓ P κ π) :
    IsAdmissibleEstimator ℓ P κ := by
  refine isAdmissibleEstimator_iff.2 ⟨hκ, ?_⟩
  rintro ⟨κ', hκ', hstrict⟩
  obtain ⟨V, _, _, δ, hV_open, hV_ne, _, hδ_pos, _, _, _, hgap⟩ :=
    exists_open_gap_of_strictlyRiskDominates hlsc (husc κ' hκ') hstrict
  have hineq := add_mul_measure_le_avgRisk_of_gap π hstrict.riskDominates hV_open hgap
  have hpos_term : 0 < (δ : ℝ≥0∞) * π V :=
    ENNReal.mul_pos (ENNReal.coe_ne_zero.2 hδ_pos.ne') (hopen V hV_open hV_ne).ne'
  have havg'_lt_top : avgRisk ℓ P κ' π < ∞ :=
    (le_add_self.trans hineq).trans_lt hfin
  have havg_lt : avgRisk ℓ P κ' π < avgRisk ℓ P κ π := by
    calc avgRisk ℓ P κ' π
        = 0 + avgRisk ℓ P κ' π := (zero_add _).symm
      _ < (δ : ℝ≥0∞) * π V + avgRisk ℓ P κ' π :=
          ENNReal.add_lt_add_right havg'_lt_top.ne hpos_term
      _ ≤ avgRisk ℓ P κ π := hineq
  exact (havg_lt.trans_eq hbayes).not_ge (bayesRisk_le_avgRisk ℓ P κ' π)

/-- Typeclass specialization of `ProbabilityTheory.isAdmissibleEstimator_of_bayes_open_pos` for
`[π.IsOpenPosMeasure]`. -/
theorem isAdmissibleEstimator_of_bayes_isOpenPosMeasure {π : Measure Θ} [π.IsOpenPosMeasure]
    [IsMarkovKernel κ] (hlsc : LowerSemicontinuous (estimatorRisk ℓ P κ))
    (husc : ∀ κ' : Kernel X Y, IsMarkovKernel κ' → UpperSemicontinuous (estimatorRisk ℓ P κ'))
    (hfin : avgRisk ℓ P κ π < ∞) (hbayes : IsBayesEstimator ℓ P κ π) :
    IsAdmissibleEstimator ℓ P κ :=
  isAdmissibleEstimator_of_bayes_open_pos (fun _ hU hne ↦ hU.measure_pos π hne) hlsc husc hfin
    hbayes

/-- Blyth's limiting-Bayes admissibility theorem: if $R(\cdot, \kappa)$ is lower semicontinuous,
$R(\cdot, \kappa')$ is upper semicontinuous for every Markov kernel $\kappa'$, and $(\pi_n)$ is a
sequence of measures on $\Theta$ with $r(\pi_n, \kappa) < \infty$ such that for every nonempty open
set $U \subseteq \Theta$ and every $\delta > 0$ there exists $n$ with
$\delta\,\pi_n(U) \not\le r(\pi_n, \kappa) - r^*(\pi_n)$, then $\kappa$ is admissible. -/
theorem isAdmissibleEstimator_of_blyth [hκ : IsMarkovKernel κ]
    (hlsc : LowerSemicontinuous (estimatorRisk ℓ P κ))
    (husc : ∀ κ' : Kernel X Y, IsMarkovKernel κ' → UpperSemicontinuous (estimatorRisk ℓ P κ'))
    {π : ℕ → Measure Θ} (hfin : ∀ n : ℕ, avgRisk ℓ P κ (π n) < ∞)
    (hblyth : ∀ U : Set Θ, IsOpen U → U.Nonempty → ∀ δ : ℝ≥0, 0 < δ →
      ∃ n : ℕ, ¬ ((δ : ℝ≥0∞) * π n U ≤ avgRisk ℓ P κ (π n) - bayesRisk ℓ P (π n))) :
    IsAdmissibleEstimator ℓ P κ := by
  refine isAdmissibleEstimator_iff.2 ⟨hκ, ?_⟩
  rintro ⟨κ', hκ', hstrict⟩
  obtain ⟨V, _, _, δ, hV_open, hV_ne, _, hδ_pos, _, _, _, hgap⟩ :=
    exists_open_gap_of_strictlyRiskDominates hlsc (husc κ' hκ') hstrict
  obtain ⟨n, hn⟩ := hblyth V hV_open hV_ne δ hδ_pos
  apply hn
  have hineq := add_mul_measure_le_avgRisk_of_gap (π n) hstrict.riskDominates hV_open hgap
  have havg'_ne_top : avgRisk ℓ P κ' (π n) ≠ ∞ :=
    ((le_add_self.trans hineq).trans_lt (hfin n)).ne
  have hsub₁ : (δ : ℝ≥0∞) * π n V ≤ avgRisk ℓ P κ (π n) - avgRisk ℓ P κ' (π n) :=
    ENNReal.le_sub_of_add_le_right havg'_ne_top hineq
  exact hsub₁.trans (tsub_le_tsub_left (bayesRisk_le_avgRisk ℓ P κ' (π n)) _)

/-- Ratio-limit corollary of Blyth's admissibility theorem: if for every nonempty open set $U$ one
eventually has $0 < \pi_n(U) < \infty$ and $(r(\pi_n, \kappa) - r^*(\pi_n)) / \pi_n(U) \to 0$,
then $\kappa$ is admissible. -/
theorem isAdmissibleEstimator_of_blyth_tendsto_div [IsMarkovKernel κ]
    (hlsc : LowerSemicontinuous (estimatorRisk ℓ P κ))
    (husc : ∀ κ' : Kernel X Y, IsMarkovKernel κ' → UpperSemicontinuous (estimatorRisk ℓ P κ'))
    {π : ℕ → Measure Θ} (hfin : ∀ n : ℕ, avgRisk ℓ P κ (π n) < ∞)
    (hpos : ∀ U : Set Θ, IsOpen U → U.Nonempty → ∀ᶠ n in atTop, 0 < π n U ∧ π n U ≠ ∞)
    (htendsto : ∀ U : Set Θ, IsOpen U → U.Nonempty →
      Tendsto (fun n ↦ (avgRisk ℓ P κ (π n) - bayesRisk ℓ P (π n)) / π n U) atTop (𝓝 0)) :
    IsAdmissibleEstimator ℓ P κ := by
  refine isAdmissibleEstimator_of_blyth hlsc husc hfin fun U hU hne δ hδ ↦ ?_
  have hlt_ev : ∀ᶠ n in atTop,
      (avgRisk ℓ P κ (π n) - bayesRisk ℓ P (π n)) / π n U < (δ : ℝ≥0∞) :=
    (htendsto U hU hne).eventually (Iio_mem_nhds (ENNReal.coe_pos.2 hδ))
  obtain ⟨n, ⟨hU_pos, hU_fin⟩, hdiv_lt⟩ := (hpos U hU hne |>.and hlt_ev).exists
  refine ⟨n, not_le_of_gt ?_⟩
  rwa [ENNReal.div_lt_iff (Or.inl hU_pos.ne') (Or.inl hU_fin)] at hdiv_lt

end OpenSupportAndBlyth

section TVContinuity

private lemma abs_integral_sub_le_mul_tvDist {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {h : X → ℝ} (hhm : Measurable h) {C : ℝ≥0} (h0 : ∀ x, 0 ≤ h x) (hC : ∀ x, h x ≤ C) :
    |∫ x, h x ∂μ - ∫ x, h x ∂ν| ≤ C * tvDist μ ν := by
  have hbdd : ∀ x, ‖h x‖ ≤ (C : ℝ) := fun x ↦ by
    rw [Real.norm_of_nonneg (h0 x)]
    exact hC x
  have hint : ∀ ρ : Measure X, IsFiniteMeasure ρ → Integrable h ρ := fun ρ _ ↦
    Integrable.of_bound hhm.aestronglyMeasurable C (ae_of_all _ hbdd)
  obtain ⟨s, hs⟩ := exists_isHahnDecomposition μ ν
  have hsm : MeasurableSet s := hs.measurableSet
  have h_le_s :
      ∫ x in s, h x ∂ν - ∫ x in s, h x ∂μ ≤ C * (ν.real s - μ.real s) := by
    let δ : Measure X := ν.restrict s - μ.restrict s
    have hfin_μs : IsFiniteMeasure (μ.restrict s) := inferInstance
    have hfin_δ : IsFiniteMeasure δ :=
      isFiniteMeasure_of_le (ν.restrict s) Measure.sub_le
    have hν_eq : δ + μ.restrict s = ν.restrict s :=
      Measure.sub_add_cancel_of_le hs.le_on
    have hint_s : Integrable h (ν.restrict s) := hint _ inferInstance
    have hint_μs : Integrable h (μ.restrict s) := hint _ inferInstance
    have hint_δ : Integrable h δ := hint _ inferInstance
    have hdiff : ∫ x in s, h x ∂ν - ∫ x in s, h x ∂μ = ∫ x, h x ∂δ := by
      rw [← hν_eq, integral_add_measure hint_δ hint_μs, add_sub_cancel_right]
    have hδ_univ : δ.real univ = ν.real s - μ.real s := by
      have happ : δ univ = ν.restrict s univ - μ.restrict s univ :=
        Measure.sub_apply MeasurableSet.univ hs.le_on
      rw [measureReal_def, happ,
        ENNReal.toReal_sub_of_le (hs.le_on univ) (measure_ne_top _ _),
        Measure.restrict_apply_univ, Measure.restrict_apply_univ,
        ← measureReal_def, ← measureReal_def]
    rw [hdiff, ← hδ_univ]
    calc ∫ x, h x ∂δ
        ≤ ∫ _, (C : ℝ) ∂δ := integral_mono hint_δ (integrable_const _) hC
      _ = C * δ.real univ := by rw [integral_const, smul_eq_mul, mul_comm]
  have h_ge_s : 0 ≤ ∫ x in s, h x ∂ν - ∫ x in s, h x ∂μ :=
    sub_nonneg.2 (integral_mono_measure hs.le_on (ae_of_all _ h0) (hint _ inferInstance))
  have h_le_sc :
      ∫ x in sᶜ, h x ∂μ - ∫ x in sᶜ, h x ∂ν ≤ C * (μ.real sᶜ - ν.real sᶜ) := by
    let δ : Measure X := μ.restrict sᶜ - ν.restrict sᶜ
    have hfin_νsc : IsFiniteMeasure (ν.restrict sᶜ) := inferInstance
    have hfin_δ : IsFiniteMeasure δ :=
      isFiniteMeasure_of_le (μ.restrict sᶜ) Measure.sub_le
    have hμ_eq : δ + ν.restrict sᶜ = μ.restrict sᶜ :=
      Measure.sub_add_cancel_of_le hs.ge_on_compl
    have hint_μsc : Integrable h (μ.restrict sᶜ) := hint _ inferInstance
    have hint_νsc : Integrable h (ν.restrict sᶜ) := hint _ inferInstance
    have hint_δ : Integrable h δ := hint _ inferInstance
    have hdiff : ∫ x in sᶜ, h x ∂μ - ∫ x in sᶜ, h x ∂ν = ∫ x, h x ∂δ := by
      rw [← hμ_eq, integral_add_measure hint_δ hint_νsc, add_sub_cancel_right]
    have hδ_univ : δ.real univ = μ.real sᶜ - ν.real sᶜ := by
      have happ : δ univ = μ.restrict sᶜ univ - ν.restrict sᶜ univ :=
        Measure.sub_apply MeasurableSet.univ hs.ge_on_compl
      rw [measureReal_def, happ,
        ENNReal.toReal_sub_of_le (hs.ge_on_compl univ) (measure_ne_top _ _),
        Measure.restrict_apply_univ, Measure.restrict_apply_univ,
        ← measureReal_def, ← measureReal_def]
    rw [hdiff, ← hδ_univ]
    calc ∫ x, h x ∂δ
        ≤ ∫ _, (C : ℝ) ∂δ := integral_mono hint_δ (integrable_const _) hC
      _ = C * δ.real univ := by rw [integral_const, smul_eq_mul, mul_comm]
  have h_ge_sc : 0 ≤ ∫ x in sᶜ, h x ∂μ - ∫ x in sᶜ, h x ∂ν :=
    sub_nonneg.2 (integral_mono_measure hs.ge_on_compl (ae_of_all _ h0) (hint _ inferInstance))
  have hsplit_μ := integral_add_compl hsm (hint μ inferInstance)
  have hsplit_ν := integral_add_compl hsm (hint ν inferInstance)
  rw [hs.tvDist_eq, abs_le]
  constructor <;> linarith

section RiskTVContinuity

/-- If $\ell(\theta, y) \le C$ for all $(\theta, y)$ and $P$, $\kappa$ are Markov kernels, then
$R(\theta, \kappa) \le C$ (hence $R(\theta, \kappa) < \infty$) for every $\theta \in \Theta$. -/
theorem estimatorRisk_le_of_bounded {Θ X Y : Type*} [MeasurableSpace Θ] [MeasurableSpace X]
    [MeasurableSpace Y] {ℓ : Θ → Y → ℝ≥0∞} {P : Kernel Θ X} [IsMarkovKernel P] (κ : Kernel X Y)
    [IsMarkovKernel κ] {C : ℝ≥0} (hℓC : ∀ θ y, ℓ θ y ≤ C) (θ : Θ) :
    estimatorRisk ℓ P κ θ ≤ C := by
  calc estimatorRisk ℓ P κ θ
      = ∫⁻ y, ℓ θ y ∂((κ ∘ₖ P) θ) := estimatorRisk_def ℓ P κ θ
    _ ≤ ∫⁻ _, (C : ℝ≥0∞) ∂((κ ∘ₖ P) θ) := lintegral_mono (hℓC θ)
    _ = C := by simp

variable {Θ X Y : Type*} [TopologicalSpace Θ] [MeasurableSpace Θ]
  [MeasurableSpace X] [MeasurableSpace Y] {ℓ : Θ → Y → ℝ≥0∞} {P : Kernel Θ X}

/-- Real-valued total-variation continuity of risk: if $P$ is a Markov kernel with
$\mathrm{tvDist}(P_{\theta'}, P_\theta) \to 0$ as $\theta' \to \theta$, $\ell \le C$ is pointwise
measurable in $y$, and $(\theta' \mapsto (\ell(\theta', y)).\mathrm{toReal})$ converges uniformly
in $y \in Y$ as $\theta' \to \theta$, then $\theta \mapsto (R(\theta, \kappa)).\mathrm{toReal}$ is
continuous on $\Theta$ for every Markov kernel $\kappa$. -/
theorem continuous_toReal_estimatorRisk_of_tvDist [IsMarkovKernel P]
    (htv : ∀ θ : Θ, Tendsto (fun θ' ↦ tvDist (P θ') (P θ)) (𝓝 θ) (𝓝 0))
    {C : ℝ≥0} (hℓC : ∀ θ y, ℓ θ y ≤ C) (hmeas : ∀ θ : Θ, Measurable (ℓ θ))
    (hunif : ∀ θ : Θ,
      TendstoUniformly (fun θ' y ↦ (ℓ θ' y).toReal) (fun y ↦ (ℓ θ y).toReal) (𝓝 θ))
    (κ : Kernel X Y) [IsMarkovKernel κ] :
    Continuous (fun θ : Θ ↦ (estimatorRisk ℓ P κ θ).toReal) := by
  let g : Θ → X → ℝ≥0∞ := fun θ x ↦ ∫⁻ y, ℓ θ y ∂(κ x)
  let h : Θ → X → ℝ := fun θ x ↦ (g θ x).toReal
  have hg_meas : ∀ θ, Measurable (g θ) := fun θ ↦ (hmeas θ).lintegral_kernel
  have hg_le : ∀ θ x, g θ x ≤ C := fun θ x ↦ by
    calc ∫⁻ y, ℓ θ y ∂(κ x)
        ≤ ∫⁻ _, (C : ℝ≥0∞) ∂(κ x) := lintegral_mono (hℓC θ)
      _ = C := by simp
  have hh_meas : ∀ θ, Measurable (h θ) := fun θ ↦ (hg_meas θ).ennreal_toReal
  have hh_nonneg : ∀ θ x, 0 ≤ h θ x := fun _ _ ↦ ENNReal.toReal_nonneg
  have hh_le : ∀ θ x, h θ x ≤ C := fun θ x ↦ by
    have := ENNReal.toReal_mono ENNReal.coe_ne_top (hg_le θ x)
    simpa using this
  have hh_eq_int : ∀ θ x, h θ x = ∫ y, (ℓ θ y).toReal ∂(κ x) := fun θ x ↦ by
    symm
    refine integral_toReal (hmeas θ).aemeasurable (ae_of_all _ fun y ↦ ?_)
    exact (hℓC θ y).trans_lt ENNReal.coe_lt_top
  have hrisk_eq : ∀ θ, (estimatorRisk ℓ P κ θ).toReal = ∫ x, h θ x ∂(P θ) := fun θ ↦ by
    have hcomp : estimatorRisk ℓ P κ θ = ∫⁻ x, g θ x ∂(P θ) := by
      rw [estimatorRisk_def, Kernel.lintegral_comp _ _ _ (hmeas θ)]
    rw [hcomp]
    symm
    exact integral_toReal (hg_meas θ).aemeasurable
      (ae_of_all _ fun x ↦ (hg_le θ x).trans_lt ENNReal.coe_lt_top)
  have hℓ_int : ∀ θ x, Integrable (fun y ↦ (ℓ θ y).toReal) (κ x) := fun θ x ↦ by
    refine Integrable.of_bound (hmeas θ).ennreal_toReal.aestronglyMeasurable C
      (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_mono ENNReal.coe_ne_top (hℓC θ y)
  rw [continuous_iff_continuousAt]
  intro θ
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  have hunif_ev : ∀ᶠ θ' in 𝓝 θ, ∀ y : Y, |(ℓ θ' y).toReal - (ℓ θ y).toReal| < ε / 2 := by
    refine ((Metric.tendstoUniformly_iff.1 (hunif θ)) (ε / 2) hε2).mono fun θ' hθ' y ↦ ?_
    have hy := hθ' y
    rwa [Real.dist_eq, abs_sub_comm] at hy
  have htv_ev : ∀ᶠ θ' in 𝓝 θ, (C : ℝ) * tvDist (P θ') (P θ) < ε / 2 := by
    have ht0 : Tendsto (fun θ' ↦ (C : ℝ) * tvDist (P θ') (P θ)) (𝓝 θ) (𝓝 ((C : ℝ) * 0)) :=
      tendsto_const_nhds.mul (htv θ)
    rw [mul_zero] at ht0
    exact ht0.eventually (Iio_mem_nhds hε2)
  filter_upwards [hunif_ev, htv_ev] with θ' hθ'_unif hθ'_tv
  rw [Real.dist_eq, hrisk_eq θ', hrisk_eq θ]
  have hh_diff : ∀ x : X, |h θ' x - h θ x| ≤ ε / 2 := fun x ↦ by
    rw [hh_eq_int θ' x, hh_eq_int θ x, ← integral_sub (hℓ_int θ' x) (hℓ_int θ x)]
    calc |∫ y, ((ℓ θ' y).toReal - (ℓ θ y).toReal) ∂(κ x)|
        ≤ ∫ y, |(ℓ θ' y).toReal - (ℓ θ y).toReal| ∂(κ x) := abs_integral_le_integral_abs
      _ ≤ ∫ _, (ε / 2) ∂(κ x) :=
          integral_mono ((hℓ_int θ' x).sub (hℓ_int θ x)).abs (integrable_const _)
            fun y ↦ (hθ'_unif y).le
      _ = ε / 2 := by simp
  have hint_θ' : ∀ ρ : Measure X, IsFiniteMeasure ρ → Integrable (h θ') ρ := fun ρ _ ↦
    Integrable.of_bound (hh_meas θ').aestronglyMeasurable C
      (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (hh_nonneg θ' x)]; exact hh_le θ' x)
  have hint_θ : ∀ ρ : Measure X, IsFiniteMeasure ρ → Integrable (h θ) ρ := fun ρ _ ↦
    Integrable.of_bound (hh_meas θ).aestronglyMeasurable C
      (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (hh_nonneg θ x)]; exact hh_le θ x)
  have hterm1 : |∫ x, h θ' x ∂(P θ') - ∫ x, h θ x ∂(P θ')| ≤ ε / 2 := by
    rw [← integral_sub (hint_θ' (P θ') inferInstance) (hint_θ (P θ') inferInstance)]
    calc |∫ x, (h θ' x - h θ x) ∂(P θ')|
        ≤ ∫ x, |h θ' x - h θ x| ∂(P θ') := abs_integral_le_integral_abs
      _ ≤ ∫ _, (ε / 2) ∂(P θ') :=
          integral_mono ((hint_θ' (P θ') inferInstance).sub (hint_θ (P θ') inferInstance)).abs
            (integrable_const _) hh_diff
      _ = ε / 2 := by simp
  have hterm2 : |∫ x, h θ x ∂(P θ') - ∫ x, h θ x ∂(P θ)| ≤ C * tvDist (P θ') (P θ) :=
    abs_integral_sub_le_mul_tvDist (P θ') (P θ) (hh_meas θ) (hh_nonneg θ) (hh_le θ)
  have htri :
      |∫ x, h θ' x ∂(P θ') - ∫ x, h θ x ∂(P θ)| ≤
        |∫ x, h θ' x ∂(P θ') - ∫ x, h θ x ∂(P θ')| +
          |∫ x, h θ x ∂(P θ') - ∫ x, h θ x ∂(P θ)| :=
    abs_sub_le _ _ _
  linarith

/-- Extended-real total-variation continuity of risk: under the hypotheses of
`ProbabilityTheory.continuous_toReal_estimatorRisk_of_tvDist`, the extended-real risk map
$\theta \mapsto R(\theta, \kappa)$ is continuous on $\Theta$ for every Markov kernel $\kappa$. -/
theorem continuous_estimatorRisk_of_tvDist [IsMarkovKernel P]
    (htv : ∀ θ : Θ, Tendsto (fun θ' ↦ tvDist (P θ') (P θ)) (𝓝 θ) (𝓝 0))
    {C : ℝ≥0} (hℓC : ∀ θ y, ℓ θ y ≤ C) (hmeas : ∀ θ : Θ, Measurable (ℓ θ))
    (hunif : ∀ θ : Θ,
      TendstoUniformly (fun θ' y ↦ (ℓ θ' y).toReal) (fun y ↦ (ℓ θ y).toReal) (𝓝 θ))
    (κ : Kernel X Y) [IsMarkovKernel κ] :
    Continuous (estimatorRisk ℓ P κ) := by
  have heq : estimatorRisk ℓ P κ = fun θ ↦ ENNReal.ofReal (estimatorRisk ℓ P κ θ).toReal := by
    ext θ
    exact (ENNReal.ofReal_toReal
      ((estimatorRisk_le_of_bounded κ hℓC θ).trans_lt ENNReal.coe_lt_top).ne).symm
  rw [heq]
  exact ENNReal.continuous_ofReal.comp
    (continuous_toReal_estimatorRisk_of_tvDist htv hℓC hmeas hunif κ)

/-- Supremum-norm formulation of total-variation risk continuity: if
$\sup_{y \in Y} |(\ell(\theta', y)).\mathrm{toReal} - (\ell(\theta, y)).\mathrm{toReal}| \to 0$ as
$\theta' \to \theta$, then $\theta \mapsto R(\theta, \kappa)$ is continuous on $\Theta$. -/
theorem continuous_estimatorRisk_of_tvDist_iSup [IsMarkovKernel P]
    (htv : ∀ θ : Θ, Tendsto (fun θ' ↦ tvDist (P θ') (P θ)) (𝓝 θ) (𝓝 0))
    {C : ℝ≥0} (hℓC : ∀ θ y, ℓ θ y ≤ C) (hmeas : ∀ θ : Θ, Measurable (ℓ θ))
    (hsup : ∀ θ : Θ,
      Tendsto (fun θ' ↦ ⨆ y : Y, |(ℓ θ' y).toReal - (ℓ θ y).toReal|) (𝓝 θ) (𝓝 0))
    (κ : Kernel X Y) [IsMarkovKernel κ] :
    Continuous (estimatorRisk ℓ P κ) := by
  refine continuous_estimatorRisk_of_tvDist htv hℓC hmeas (fun θ ↦ ?_) κ
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have hb : ∀ θ', BddAbove (range fun y : Y ↦ |(ℓ θ' y).toReal - (ℓ θ y).toReal|) := fun θ' ↦ by
    refine ⟨2 * C, ?_⟩
    rintro _ ⟨y, rfl⟩
    have h1 : (ℓ θ' y).toReal ≤ C := ENNReal.toReal_mono ENNReal.coe_ne_top (hℓC θ' y)
    have h2 : (ℓ θ y).toReal ≤ C := ENNReal.toReal_mono ENNReal.coe_ne_top (hℓC θ y)
    have h3 : 0 ≤ (ℓ θ' y).toReal := ENNReal.toReal_nonneg
    have h4 : 0 ≤ (ℓ θ y).toReal := ENNReal.toReal_nonneg
    rw [abs_le]
    constructor <;> linarith
  refine ((hsup θ).eventually (Iio_mem_nhds hε)).mono fun θ' hθ' y ↦ ?_
  rw [Real.dist_eq, abs_sub_comm]
  exact (le_ciSup (hb θ') y).trans_lt hθ'

end RiskTVContinuity

end TVContinuity

end ProbabilityTheory
