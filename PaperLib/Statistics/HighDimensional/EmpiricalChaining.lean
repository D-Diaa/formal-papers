module

public import PaperLib.Probability.EmpiricalProcess.Generalization
public import PaperLib.Probability.EmpiricalProcess.OrliczChaining
public import PaperLib.Probability.EmpiricalProcess.Shattering
public import PaperLib.Statistics.Nonparametric.EmpiricalCdf
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Probability.EmpiricalProcess.Bousquet
import PaperLib.Statistics.HighDimensional.SubgaussianProcess
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.Normed.Module.CoveringNumber

/-!
# Empirical Process Chaining, Metric Entropy of Euclidean Balls, and Linear PAC Bounds

High-probability Orlicz--Dudley chaining tail bounds for sub-Gaussian increment processes, explicit
volumetric covering and Dudley entropy integral bounds on Euclidean closed balls, and Rademacher
and PAC generalization bounds for bounded linear predictor classes:

## Main declarations

- `ProbabilityTheory.dudleyTailBound`,
  `ProbabilityTheory.subgaussianProcess_sup_prob_eq_zero`,
  `ProbabilityTheory.subgaussianProcess_sup_prob_le`,
  `ProbabilityTheory.ae_bddAbove_abs_sub_of_isSubgaussianIncrementProcess`,
  `ProbabilityTheory.measureReal_sup_subgaussianProcess_le`,
  `ProbabilityTheory.measureReal_sup_subgaussianProcess_separable_le`:
  high-probability Dudley exponential tail bounds for finite, countable, and separable
  path-continuous sub-Gaussian increment processes via $\psi_2$-Orlicz chaining.
- `ProbabilityTheory.coveringNumber_closedBall_euclidean_ne_top`,
  `ProbabilityTheory.coveringNumber_closedBall_euclidean_le`,
  `ProbabilityTheory.externalCoveringNumber_closedBall_euclidean_ne_top`,
  `ProbabilityTheory.externalCoveringNumber_closedBall_euclidean_le`,
  `ProbabilityTheory.coveringNumber_closedBall_euclidean_ge`,
  `ProbabilityTheory.dudleyEntropyIntegral_closedBall_euclidean_le`,
  `ProbabilityTheory.absDudleyEntropyIntegral_closedBall_euclidean_le`,
  `ProbabilityTheory.dudleyEntropyIntegral_closedBall_euclidean_ge`:
  volumetric upper and lower bounds for Euclidean closed-ball covering numbers and Dudley entropy
  integrals.
- `ProbabilityTheory.linBall`, `ProbabilityTheory.zero_mem_linBall`,
  `ProbabilityTheory.linBall_neg_eq`,
  `ProbabilityTheory.hasCountablePointwiseDense_linBall`,
  `ProbabilityTheory.supCoveringNumber_linBall_le`,
  `ProbabilityTheory.rademacher_closedBall_linear_le`,
  `ProbabilityTheory.pac_generalization_dudley_closedBall`:
  linear predictor classes on Euclidean balls, Rademacher complexity, and PAC generalization.
-/

public section

noncomputable section

open Filter MeasureTheory Real Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### 1. Sub-Gaussian Process Supremum Tail Bounds (`dudleyTailBound`) -/

section DudleyTailBound

/-- Dudley exponential tail envelope `2 * exp (-(t / K) ^ 2)` for `0 < K`, defaulting to `2` when
`K ≤ 0`. -/
def dudleyTailBound (K t : ℝ) : ℝ :=
  if K ≤ 0 then 2 else 2 * Real.exp (-((t / K) ^ 2))

/-- Definitional expansion of `dudleyTailBound`. -/
lemma dudleyTailBound_def :
    dudleyTailBound = fun K t : ℝ ↦ if K ≤ 0 then 2 else 2 * Real.exp (-((t / K) ^ 2)) :=
  (rfl)

/-- Pointwise expansion of `dudleyTailBound`. -/
lemma dudleyTailBound_apply (K t : ℝ) :
    dudleyTailBound K t = if K ≤ 0 then 2 else 2 * Real.exp (-((t / K) ^ 2)) :=
  (rfl)

/-- When `K ≤ 0`, `dudleyTailBound K t` evaluates to the trivial probability envelope `2`. -/
@[simp] theorem dudleyTailBound_of_nonpos {K : ℝ} (hK : K ≤ 0) (t : ℝ) :
    dudleyTailBound K t = 2 := by
  simp [dudleyTailBound_apply, hK]

/-- For `0 < K`, `dudleyTailBound K t = 2 * Real.exp (-((t / K) ^ 2))`. -/
theorem dudleyTailBound_of_pos {K : ℝ} (hK : 0 < K) (t : ℝ) :
    dudleyTailBound K t = 2 * Real.exp (-((t / K) ^ 2)) := by
  simp [dudleyTailBound_apply, not_le.mpr hK]

/-- At `t = 0`, `dudleyTailBound K 0 = 2` for every scale `K : ℝ`. -/
@[simp, grind =] theorem dudleyTailBound_zero_right (K : ℝ) : dudleyTailBound K 0 = 2 := by
  by_cases hK : K ≤ 0
  · simp [hK]
  · simp [dudleyTailBound_of_pos (not_le.mp hK)]

/-- `dudleyTailBound K t` is unconditionally nonnegative. -/
theorem dudleyTailBound_nonneg (K t : ℝ) : 0 ≤ dudleyTailBound K t := by
  by_cases hK : K ≤ 0
  · simp [hK]
  · rw [dudleyTailBound_of_pos (not_le.mp hK)]
    positivity

/-- For every fixed `K`, `dudleyTailBound K` is antitone on `[0, ∞)`. -/
theorem dudleyTailBound_antitone_right (K : ℝ) {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (hle : t₁ ≤ t₂) :
    dudleyTailBound K t₂ ≤ dudleyTailBound K t₁ := by
  by_cases hK : K ≤ 0
  · simp [hK]
  · have hKpos : 0 < K := not_le.mp hK
    rw [dudleyTailBound_of_pos hKpos, dudleyTailBound_of_pos hKpos]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg ?_)) zero_le_two
    exact pow_le_pow_left₀ (div_nonneg ht₁ hKpos.le)
      (div_le_div_of_nonneg_right hle hKpos.le) 2

/-- For positive scales `0 < K₁ ≤ K₂`, `dudleyTailBound K₁ t ≤ dudleyTailBound K₂ t`. -/
theorem dudleyTailBound_mono_left {K₁ K₂ : ℝ} (hK₁ : 0 < K₁) (hle : K₁ ≤ K₂) (t : ℝ) :
    dudleyTailBound K₁ t ≤ dudleyTailBound K₂ t := by
  have hK₂ : 0 < K₂ := hK₁.trans_le hle
  rw [dudleyTailBound_of_pos hK₁, dudleyTailBound_of_pos hK₂]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg ?_)) zero_le_two
  rw [div_pow, div_pow]
  exact div_le_div_of_nonneg_left (sq_nonneg t) (sq_pos_of_pos hK₁)
    (pow_le_pow_left₀ hK₁.le hle 2)

/-- For every fixed `K : ℝ`, `t ↦ dudleyTailBound K t` is continuous on `ℝ`. -/
theorem continuous_dudleyTailBound (K : ℝ) : Continuous (dudleyTailBound K) := by
  by_cases hK : K ≤ 0
  · have hfn : dudleyTailBound K = fun _ ↦ 2 := funext (dudleyTailBound_of_nonpos hK)
    rw [hfn]
    exact continuous_const
  · have hfn : dudleyTailBound K = fun t ↦ 2 * Real.exp (-((t / K) ^ 2)) :=
      funext (dudleyTailBound_of_pos (not_le.mp hK))
    rw [hfn]
    fun_prop

end DudleyTailBound

section SubgaussianProcessTail

private lemma packingNumber_mono_set' {T : Type*} [PseudoMetricSpace T] {ε : ℝ≥0} {A B : Set T}
    (h : A ⊆ B) : Metric.packingNumber ε A ≤ Metric.packingNumber ε B := by
  simp only [Metric.packingNumber, iSup_le_iff]
  exact fun C hCA hsep ↦ hsep.encard_le_packingNumber (hCA.trans h)

private lemma packingNumber_anti' {T : Type*} [PseudoMetricSpace T] {ε δ : ℝ≥0} (h : ε ≤ δ)
    (A : Set T) : Metric.packingNumber δ A ≤ Metric.packingNumber ε A := by
  simp only [Metric.packingNumber, iSup_le_iff]
  intro C hCA hsep
  have hsep' : Metric.IsSeparated ε C := fun x hx y hy hne ↦
    lt_of_le_of_lt (ENNReal.coe_le_coe.2 h) (hsep hx hy hne)
  exact hsep'.encard_le_packingNumber hCA

private lemma packingNumber_ne_top_of_finite' {T : Type*} [PseudoMetricSpace T] {S : Set T}
    (hS : S.Finite) (ε : ℝ≥0) : Metric.packingNumber ε S ≠ ⊤ :=
  ((Metric.packingNumber_le_encard_self S).trans_lt (encard_lt_top_iff.2 hS)).ne

private lemma antitone_packingNumber_toNat_of_finite' {T : Type*} [PseudoMetricSpace T]
    {S : Set T} (hS : S.Finite) :
    Antitone (fun ε : ℝ ↦ (Metric.packingNumber (Real.toNNReal ε) S).toNat) :=
  fun _ _ hle ↦ ENat.toNat_le_toNat (packingNumber_anti' (Real.toNNReal_le_toNNReal hle) S)
    (packingNumber_ne_top_of_finite' hS _)

private lemma integrableOn_packingEntropyIntegrand_of_finite' {T : Type*} [PseudoMetricSpace T]
    {S : Set T} (hS : S.Finite) (D : ℝ) :
    IntegrableOn
      (fun ε : ℝ ↦ √(Real.log (1 + ((Metric.packingNumber (Real.toNNReal ε) S).toNat : ℝ))))
      (Set.Ioc 0 D) := by
  have hanti : Antitone (fun ε : ℝ ↦
      √(Real.log (1 + ((Metric.packingNumber (Real.toNNReal ε) S).toNat : ℝ)))) :=
    fun _ _ hab ↦ Real.sqrt_le_sqrt (Real.log_le_log (by positivity)
      (add_le_add le_rfl (by exact_mod_cast antitone_packingNumber_toNat_of_finite' hS hab)))
  have hbd : ∀ ε : ℝ, √(Real.log (1 + ((Metric.packingNumber (Real.toNNReal ε) S).toNat : ℝ))) ≤
      √(Real.log (1 + (S.encard.toNat : ℝ))) := fun ε ↦
    Real.sqrt_le_sqrt (Real.log_le_log (by positivity) (by
      have hle : (Metric.packingNumber (Real.toNNReal ε) S).toNat ≤ S.encard.toNat :=
        ENat.toNat_le_toNat (Metric.packingNumber_le_encard_self S) (encard_lt_top_iff.2 hS).ne
      exact add_le_add le_rfl (by exact_mod_cast hle)))
  exact (integrableOn_const (hs := measure_Ioc_lt_top.ne)).mono'
    hanti.measurable.aestronglyMeasurable
    (ae_of_all _ fun ε ↦ (Real.norm_of_nonneg (Real.sqrt_nonneg _)).trans_le (hbd ε))

private lemma measurable_sup'_finset' {β ι : Type*} [MeasurableSpace β] (S : Finset ι)
    (hS : S.Nonempty) (g : ι → β → ℝ) (hg : ∀ j ∈ S, Measurable (g j)) :
    Measurable (fun x ↦ S.sup' hS fun j ↦ g j x) := by
  induction hS using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hg a (Finset.mem_singleton_self a)
  | cons a s _ hs ih =>
    simp_rw [Finset.sup'_cons hs]
    exact (hg a (Finset.mem_cons_self a s)).max (ih fun j hj ↦ hg j (Finset.mem_cons_of_mem hj))

private lemma markov_tail_of_eLuxemburgNorm_expPowerYoung_two {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {M : Ω → ℝ} (hM_meas : Measurable M)
    (hM_nn : ∀ ω, 0 ≤ M ω) {K : ℝ} (hK : 0 < K)
    (hnorm : MeasureTheory.eLuxemburgNorm (expPowerYoung 2) M μ ≤ ENNReal.ofReal K)
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ M ω} ≤ 2 * Real.exp (-((t / K) ^ 2)) := by
  set c : ℝ≥0 := Real.toNNReal K
  have hc_pos : 0 < c := Real.toNNReal_pos.mpr hK
  have hc_coe : (c : ℝ) = K := Real.coe_toNNReal K hK.le
  rw [← hc_coe, ENNReal.ofReal_coe_nnreal] at hnorm
  have hint : ∫⁻ ω, expPowerYoung 2 (‖M ω‖₊ / c) ∂μ ≤ 1 :=
    (MeasureTheory.eLuxemburgNorm_le_coe_iff (isYoungFunction_expPowerYoung (by norm_num))
      hM_meas.aestronglyMeasurable hc_pos).mp hnorm
  have hfun_eq : (fun ω ↦ expPowerYoung 2 (‖M ω‖₊ / c)) =
      fun ω ↦ ENNReal.ofReal (Real.exp ((M ω / K) ^ 2) - 1) := by
    ext ω
    rw [expPowerYoung_apply, NNReal.coe_div, coe_nnNorm, hc_coe, Real.norm_of_nonneg (hM_nn ω),
      Real.rpow_two]
  rw [hfun_eq] at hint
  have hsub : {ω | t ≤ M ω} ⊆
      {ω | ENNReal.ofReal (Real.exp ((t / K) ^ 2) - 1) ≤
        ENNReal.ofReal (Real.exp ((M ω / K) ^ 2) - 1)} := fun ω hω ↦
    ENNReal.ofReal_le_ofReal (sub_le_sub_right (Real.exp_le_exp.mpr
      (pow_le_pow_left₀ (div_nonneg ht hK.le) (div_le_div_of_nonneg_right hω hK.le) 2)) 1)
  have hf_meas : Measurable (fun ω ↦ ENNReal.ofReal (Real.exp ((M ω / K) ^ 2) - 1)) :=
    ENNReal.measurable_ofReal.comp
      ((Real.continuous_exp.comp ((continuous_id.div_const K).pow 2)).sub
        continuous_const |>.measurable.comp hM_meas)
  have hmk : ENNReal.ofReal (Real.exp ((t / K) ^ 2) - 1) * μ {ω | t ≤ M ω} ≤ 1 :=
    (mul_le_mul_of_nonneg_left (measure_mono hsub) zero_le).trans
      ((mul_meas_ge_le_lintegral₀ hf_meas.aemeasurable _).trans hint)
  have hexp_ge_one : 1 ≤ Real.exp ((t / K) ^ 2) := Real.one_le_exp (sq_nonneg _)
  have hreal_mk : (Real.exp ((t / K) ^ 2) - 1) * μ.real {ω | t ≤ M ω} ≤ 1 := by
    have h1 := ENNReal.toReal_le_of_le_ofReal zero_le_one
      (by simpa only [ENNReal.ofReal_one] using hmk)
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr hexp_ge_one),
      ← measureReal_def] at h1
  by_cases h2 : Real.exp ((t / K) ^ 2) ≤ 2
  · have hμ_le_one : μ.real {ω | t ≤ M ω} ≤ 1 :=
      (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
    have hexp_pos : 0 < Real.exp ((t / K) ^ 2) := Real.exp_pos _
    have h1_le : 1 ≤ 2 * Real.exp (-((t / K) ^ 2)) := by
      rw [Real.exp_neg, ← div_eq_mul_inv, one_le_div hexp_pos]
      exact h2
    exact hμ_le_one.trans h1_le
  · push Not at h2
    have hhalf : Real.exp ((t / K) ^ 2) / 2 ≤ Real.exp ((t / K) ^ 2) - 1 := by linarith
    have hmul : (Real.exp ((t / K) ^ 2) / 2) * μ.real {ω | t ≤ M ω} ≤ 1 :=
      (mul_le_mul_of_nonneg_right hhalf measureReal_nonneg).trans hreal_mk
    have hpos : 0 < 2 * Real.exp (-((t / K) ^ 2)) := by positivity
    have hmul2 := mul_le_mul_of_nonneg_left hmul hpos.le
    rw [mul_one, ← mul_assoc] at hmul2
    have hcancel : 2 * Real.exp (-((t / K) ^ 2)) * (Real.exp ((t / K) ^ 2) / 2) = 1 := by
      rw [Real.exp_neg]
      have hne : Real.exp ((t / K) ^ 2) ≠ 0 := Real.exp_ne_zero _
      field_simp [hne]
    rwa [hcancel, one_mul] at hmul2

/-- When the Orlicz-Dudley scale `orliczDudleyConst * σ * packingEntropyIntegral D S` vanishes,
every finite supremum `S.sup' hS (fun s ↦ |X s ω - X t₀ ω|)` vanishes `μ`-almost surely, so its
upper tail at any `t > 0` has probability `0`. -/
theorem subgaussianProcess_sup_prob_eq_zero {T Ω : Type*} [PseudoMetricSpace T]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : T → Ω → ℝ} {σ : ℝ≥0}
    (hX : IsSubgaussianIncrementProcess X σ μ) {S : Finset T} (hS : S.Nonempty) {t₀ : T}
    (ht₀ : t₀ ∈ S) {D : ℝ} (hD : 0 ≤ D) (hdiam : ∀ s ∈ S, ∀ t ∈ S, dist s t ≤ D)
    (hzero : orliczDudleyConst * (σ : ℝ) * packingEntropyIntegral D (S : Set T) = 0)
    {t : ℝ} (ht : 0 < t) :
    μ.real {ω | t ≤ S.sup' hS (fun s ↦ |X s ω - X t₀ ω|)} = 0 := by
  let M : Ω → ℝ := fun ω ↦ S.sup' hS (fun s ↦ |X s ω - X t₀ ω|)
  have hM_meas : Measurable M := measurable_sup'_finset' S hS _ fun s _ ↦
    continuous_abs.measurable.comp ((hX.measurable s).sub (hX.measurable t₀))
  have hM_nn : ∀ ω, 0 ≤ M ω := fun ω ↦
    (abs_nonneg _).trans (Finset.le_sup' (fun s ↦ |X s ω - X t₀ ω|) ht₀)
  have hnorm : MeasureTheory.eLuxemburgNorm (expPowerYoung 2) M μ = 0 := by
    have hle := hX.eLuxemburgNorm_sup'_abs_sub_le hS ht₀ hD hdiam
    rw [hzero, ENNReal.ofReal_zero] at hle
    exact nonpos_iff_eq_zero.mp hle
  have hae : ∀ᵐ ω ∂μ, M ω = 0 := by
    have h := (MeasureTheory.eLuxemburgNorm_eq_zero_iff
      (isYoungFunction_expPowerYoung (by norm_num)) hM_meas.aestronglyMeasurable).mp hnorm
    exact h.mono fun ω hω ↦ by rwa [Real.norm_of_nonneg (hM_nn ω)] at hω
  have hnull : μ {ω | t ≤ M ω} = 0 :=
    measure_mono_null (fun ω (hω : t ≤ M ω) ↦ show M ω ≠ 0 from (ht.trans_le hω).ne')
      (ae_iff.mp hae)
  rw [measureReal_def, hnull, ENNReal.toReal_zero]

/-- **Finite-subset Dudley exponential tail inequality**: for any sub-Gaussian increment process
`X : T → Ω → ℝ` on `(T, d)` and nonempty finite `S : Finset T` of diameter `≤ D`,
`μ.real {ω | t ≤ S.sup' hS (fun s ↦ |X s ω - X t₀ ω|)} ≤ dudleyTailBound (C * σ * J_pack(D, S)) t`
for all `t ≥ 0`. -/
theorem subgaussianProcess_sup_prob_le {T Ω : Type*} [PseudoMetricSpace T] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : T → Ω → ℝ} {σ : ℝ≥0}
    (hX : IsSubgaussianIncrementProcess X σ μ) {S : Finset T} (hS : S.Nonempty) {t₀ : T}
    (ht₀ : t₀ ∈ S) {D : ℝ} (hD : 0 ≤ D) (hdiam : ∀ s ∈ S, ∀ t ∈ S, dist s t ≤ D)
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ S.sup' hS (fun s ↦ |X s ω - X t₀ ω|)} ≤
      dudleyTailBound (orliczDudleyConst * (σ : ℝ) * packingEntropyIntegral D (S : Set T)) t := by
  let M : Ω → ℝ := fun ω ↦ S.sup' hS (fun s ↦ |X s ω - X t₀ ω|)
  let K : ℝ := orliczDudleyConst * (σ : ℝ) * packingEntropyIntegral D (S : Set T)
  have hK_nn : 0 ≤ K :=
    mul_nonneg (mul_nonneg orliczDudleyConst_pos.le σ.coe_nonneg)
      (packingEntropyIntegral_nonneg D (S : Set T))
  rcases hK_nn.eq_or_lt with hK0 | hKpos
  · rw [dudleyTailBound_of_nonpos hK0.symm.le]
    exact ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ).trans (by norm_num)
  · have hM_meas : Measurable M := measurable_sup'_finset' S hS _ fun s _ ↦
      continuous_abs.measurable.comp ((hX.measurable s).sub (hX.measurable t₀))
    have hM_nn : ∀ ω, 0 ≤ M ω := fun ω ↦
      (abs_nonneg _).trans (Finset.le_sup' (fun s ↦ |X s ω - X t₀ ω|) ht₀)
    rw [dudleyTailBound_of_pos hKpos]
    exact markov_tail_of_eLuxemburgNorm_expPowerYoung_two hM_meas hM_nn hKpos
      (hX.eLuxemburgNorm_sup'_abs_sub_le hS ht₀ hD hdiam) ht

/-- For a countable sub-Gaussian increment process with finite packing entropy integral on `(T, d)`,
the increments `s ↦ |X s ω - X t₀ ω|` are almost surely bounded above. -/
theorem ae_bddAbove_abs_sub_of_isSubgaussianIncrementProcess {T Ω : Type*} [PseudoMetricSpace T]
    [Countable T] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : T → Ω → ℝ} {σ : ℝ≥0} (hX : IsSubgaussianIncrementProcess X σ μ) (t₀ : T) {D : ℝ}
    (hD : 0 ≤ D) (hdiam : ∀ s t : T, dist s t ≤ D)
    (hfin : ∀ ε ∈ Set.Ioc 0 D, Metric.packingNumber (Real.toNNReal ε) (Set.univ : Set T) ≠ ⊤)
    (hint : IntegrableOn (fun ε : ℝ ↦
      √(Real.log (1 + ((Metric.packingNumber (Real.toNNReal ε) (Set.univ : Set T)).toNat : ℝ))))
      (Set.Ioc 0 D)) :
    ∀ᵐ ω ∂μ, BddAbove (Set.range fun s : T ↦ |X s ω - X t₀ ω|) := by
  classical
  have : Nonempty T := ⟨t₀⟩
  obtain ⟨u, hu⟩ := exists_surjective_nat T
  let u₀ : ℕ → T := fun k ↦ match k with
    | 0 => t₀
    | k + 1 => u k
  have hu₀ : Function.Surjective u₀ := fun t ↦
    let ⟨k, hk⟩ := hu t; ⟨k + 1, hk⟩
  let J : ℕ → Finset T := fun k ↦ (Finset.range (k + 1)).image u₀
  have hJk_ne : ∀ k, (J k).Nonempty := fun k ↦
    ⟨t₀, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.succ_pos k), rfl⟩⟩
  have ht₀_mem : ∀ k, t₀ ∈ J k := fun k ↦
    Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.succ_pos k), rfl⟩
  have hJ_mono : Monotone J := fun _ _ h ↦
    Finset.image_subset_image (Finset.range_mono (by omega))
  let Mk : ℕ → Ω → ℝ := fun k ω ↦ (J k).sup' (hJk_ne k) (fun s ↦ |X s ω - X t₀ ω|)
  have hMk_mono : ∀ ω, Monotone (fun k ↦ Mk k ω) := fun ω _ _ h ↦
    Finset.sup'_mono _ (hJ_mono h) _
  let K : ℝ := orliczDudleyConst * (σ : ℝ) * packingEntropyIntegral D (Set.univ : Set T)
  have hK_mono : ∀ k, orliczDudleyConst * (σ : ℝ) * packingEntropyIntegral D (J k : Set T) ≤ K :=
    fun k ↦ mul_le_mul_of_nonneg_left
      (packingEntropyIntegral_mono_set (Set.subset_univ _) hfin
        (integrableOn_packingEntropyIntegrand_of_finite' (J k).finite_toSet D) hint)
      (mul_nonneg orliczDudleyConst_pos.le σ.coe_nonneg)
  let B : Set Ω := {ω | ¬ BddAbove (Set.range fun s : T ↦ |X s ω - X t₀ ω|)}
  have hB_sub : ∀ m : ℕ, B ⊆ ⋃ k : ℕ, {ω | ((m + 1 : ℕ) : ℝ) ≤ Mk k ω} := fun m ω hω ↦ by
    have hnot : ¬ ∃ C : ℝ, ∀ s : T, |X s ω - X t₀ ω| ≤ C := by
      intro ⟨C, hC⟩; exact hω ⟨C, Set.forall_mem_range.mpr hC⟩
    push Not at hnot
    obtain ⟨s, hs⟩ := hnot ((m + 1 : ℕ) : ℝ)
    obtain ⟨k, rfl⟩ := hu₀ s
    refine Set.mem_iUnion.mpr ⟨k, ?_⟩
    exact hs.le.trans (Finset.le_sup' (fun s ↦ |X s ω - X t₀ ω|)
      (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_self k), rfl⟩))
  have hK_nn : 0 ≤ K :=
    mul_nonneg (mul_nonneg orliczDudleyConst_pos.le σ.coe_nonneg)
      (packingEntropyIntegral_nonneg D (Set.univ : Set T))
  have hm_bound : ∀ m : ℕ, μ.real B ≤ dudleyTailBound K ((m + 1 : ℕ) : ℝ) *
      (if K ≤ 0 then 0 else 1) := by
    intro m
    let Am : ℕ → Set Ω := fun k ↦ {ω | ((m + 1 : ℕ) : ℝ) ≤ Mk k ω}
    have hAm_mono : Monotone Am := fun _ _ h ω hω ↦ hω.trans (hMk_mono ω h)
    have htend : Tendsto (fun k ↦ μ.real (Am k)) atTop (𝓝 (μ.real (⋃ k, Am k))) :=
      (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp (tendsto_measure_iUnion_atTop hAm_mono)
    have hB_le : μ.real B ≤ μ.real (⋃ k, Am k) := measureReal_mono (hB_sub m)
    rcases hK_nn.eq_or_lt with hK0 | hKpos
    · have hk0 : ∀ k, μ.real (Am k) = 0 := fun k ↦ by
        have hJk0 : orliczDudleyConst * (σ : ℝ) *
            packingEntropyIntegral D (J k : Set T) = 0 :=
          le_antisymm ((hK_mono k).trans hK0.symm.le)
            (mul_nonneg (mul_nonneg orliczDudleyConst_pos.le σ.coe_nonneg)
              (packingEntropyIntegral_nonneg D _))
        exact subgaussianProcess_sup_prob_eq_zero hX (hJk_ne k) (ht₀_mem k) hD
          (fun s _ t _ ↦ hdiam s t) hJk0 (by positivity)
      have hlim0 : μ.real (⋃ k, Am k) = 0 :=
        tendsto_nhds_unique htend (by simp [hk0])
      simp only [hK0.symm, le_refl, ↓reduceIte, mul_zero]
      exact le_antisymm (hB_le.trans hlim0.le) measureReal_nonneg |>.le
    · have hk_le : ∀ k, μ.real (Am k) ≤ dudleyTailBound K ((m + 1 : ℕ) : ℝ) := fun k ↦ by
        have h1 := subgaussianProcess_sup_prob_le hX (hJk_ne k) (ht₀_mem k) hD
          (fun s _ t _ ↦ hdiam s t) (by positivity : (0 : ℝ) ≤ (m + 1 : ℕ))
        let Kk := orliczDudleyConst * (σ : ℝ) * packingEntropyIntegral D (J k : Set T)
        have hKk_nn : 0 ≤ Kk :=
          mul_nonneg (mul_nonneg orliczDudleyConst_pos.le σ.coe_nonneg)
            (packingEntropyIntegral_nonneg D _)
        rcases hKk_nn.eq_or_lt with hKk0 | hKkpos
        · have hz := subgaussianProcess_sup_prob_eq_zero hX (hJk_ne k) (ht₀_mem k) hD
            (fun s _ t _ ↦ hdiam s t) hKk0.symm (by positivity : (0 : ℝ) < (m + 1 : ℕ))
          exact hz.le.trans (dudleyTailBound_nonneg K _)
        · exact h1.trans (dudleyTailBound_mono_left hKkpos (hK_mono k) _)
      have hlim_le : μ.real (⋃ k, Am k) ≤ dudleyTailBound K ((m + 1 : ℕ) : ℝ) :=
        le_of_tendsto htend (Eventually.of_forall hk_le)
      have hnot : ¬ K ≤ 0 := not_le.mpr hKpos
      simpa [hnot] using hB_le.trans hlim_le
  have hB_zero : μ.real B = 0 := by
    rcases hK_nn.eq_or_lt with hK0 | hKpos
    · have h0 := hm_bound 0
      simp only [hK0.symm, le_refl, ↓reduceIte, mul_zero] at h0
      exact le_antisymm h0 measureReal_nonneg
    · have htend_rhs : Tendsto (fun m : ℕ ↦ dudleyTailBound K ((m + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
        have hfn : (fun m : ℕ ↦ dudleyTailBound K ((m + 1 : ℕ) : ℝ)) =
            fun m : ℕ ↦ 2 * Real.exp (-((((m : ℝ) + 1) / K) ^ 2)) := by
          ext m; rw [dudleyTailBound_of_pos hKpos]; push_cast; rfl
        rw [hfn]
        have hsq : Tendsto (fun m : ℕ ↦ (((m : ℝ) + 1) / K) ^ 2) atTop atTop :=
          (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
            ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_div_const hKpos)
        simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp hsq).const_mul 2
      have hle0 : μ.real B ≤ 0 := ge_of_tendsto htend_rhs (Eventually.of_forall fun m ↦ by
        have hm := hm_bound m
        simpa [not_le.mpr hKpos] using hm)
      exact le_antisymm hle0 measureReal_nonneg
  rw [ae_iff]
  change μ B = 0
  rwa [← measureReal_eq_zero_iff]

private lemma measureReal_sup_countable_aux {T Ω : Type*} [PseudoMetricSpace T] [Countable T]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : T → Ω → ℝ} {σ : ℝ≥0}
    (hX : IsSubgaussianIncrementProcess X σ μ) (t₀ : T) {D : ℝ} (hD : 0 ≤ D)
    (hdiam : ∀ s t : T, dist s t ≤ D)
    (hfin : ∀ ε ∈ Set.Ioc 0 D, Metric.packingNumber (Real.toNNReal ε) (Set.univ : Set T) ≠ ⊤)
    (hint : IntegrableOn (fun ε : ℝ ↦
      √(Real.log (1 + ((Metric.packingNumber (Real.toNNReal ε) (Set.univ : Set T)).toNat : ℝ))))
      (Set.Ioc 0 D)) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ ⨆ s : T, |X s ω - X t₀ ω|} ≤
      dudleyTailBound
        (orliczDudleyConst * (σ : ℝ) * packingEntropyIntegral D (Set.univ : Set T)) t := by
  classical
  let K : ℝ := orliczDudleyConst * (σ : ℝ) * packingEntropyIntegral D (Set.univ : Set T)
  have hK_nn : 0 ≤ K :=
    mul_nonneg (mul_nonneg orliczDudleyConst_pos.le σ.coe_nonneg)
      (packingEntropyIntegral_nonneg D (Set.univ : Set T))
  rcases hK_nn.eq_or_lt with hK0 | hKpos
  · rw [dudleyTailBound_of_nonpos hK0.symm.le]
    exact ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ).trans (by norm_num)
  rcases ht.eq_or_lt with rfl | ht_pos
  · rw [dudleyTailBound_zero_right]
    exact ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ).trans (by norm_num)
  have : Nonempty T := ⟨t₀⟩
  obtain ⟨u, hu⟩ := exists_surjective_nat T
  let u₀ : ℕ → T := fun k ↦ match k with
    | 0 => t₀
    | k + 1 => u k
  have hu₀ : Function.Surjective u₀ := fun t ↦
    let ⟨k, hk⟩ := hu t; ⟨k + 1, hk⟩
  let J : ℕ → Finset T := fun k ↦ (Finset.range (k + 1)).image u₀
  have hJk_ne : ∀ k, (J k).Nonempty := fun k ↦
    ⟨t₀, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.succ_pos k), rfl⟩⟩
  have ht₀_mem : ∀ k, t₀ ∈ J k := fun k ↦
    Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.succ_pos k), rfl⟩
  have hJ_mono : Monotone J := fun _ _ h ↦
    Finset.image_subset_image (Finset.range_mono (by omega))
  let Mk : ℕ → Ω → ℝ := fun k ω ↦ (J k).sup' (hJk_ne k) (fun s ↦ |X s ω - X t₀ ω|)
  have hMk_mono : ∀ ω, Monotone (fun k ↦ Mk k ω) := fun ω _ _ h ↦
    Finset.sup'_mono _ (hJ_mono h) _
  have hK_mono : ∀ k, orliczDudleyConst * (σ : ℝ) * packingEntropyIntegral D (J k : Set T) ≤ K :=
    fun k ↦ mul_le_mul_of_nonneg_left
      (packingEntropyIntegral_mono_set (Set.subset_univ _) hfin
        (integrableOn_packingEntropyIntegrand_of_finite' (J k).finite_toSet D) hint)
      (mul_nonneg orliczDudleyConst_pos.le σ.coe_nonneg)
  have hae_bdd := ae_bddAbove_abs_sub_of_isSubgaussianIncrementProcess hX t₀ hD hdiam hfin hint
  let B : Set Ω := {ω | ¬ BddAbove (Set.range fun s : T ↦ |X s ω - X t₀ ω|)}
  have hB_null : μ B = 0 := ae_iff.mp hae_bdd
  let tm : ℕ → ℝ := fun m ↦ t * (1 - 1 / ((m : ℝ) + 2))
  have htm_pos : ∀ m, 0 < tm m := fun m ↦ by
    have hden : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    exact mul_pos ht_pos (sub_pos.mpr ((div_lt_one hden).mpr (by linarith)))
  have htm_lt : ∀ m, tm m < t := fun m ↦ by
    have hden : (0 : ℝ) < 1 / ((m : ℝ) + 2) := by positivity
    nlinarith
  have htm_tend : Tendsto tm atTop (𝓝 t) := by
    have h1 : Tendsto (fun m : ℕ ↦ 1 / ((m : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [tm] using (tendsto_const_nhds (x := t)).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub h1)
  have htend_rhs : Tendsto (fun m ↦ dudleyTailBound K (tm m)) atTop (𝓝 (dudleyTailBound K t)) :=
    (continuous_dudleyTailBound K).continuousAt.tendsto.comp htm_tend
  refine ge_of_tendsto htend_rhs (Eventually.of_forall fun m ↦ ?_)
  let Am : ℕ → Set Ω := fun k ↦ {ω | tm m ≤ Mk k ω}
  have hAm_mono : Monotone Am := fun _ _ h ω hω ↦ hω.trans (hMk_mono ω h)
  have hsub : {ω | t ≤ ⨆ s : T, |X s ω - X t₀ ω|} ⊆ B ∪ ⋃ k, Am k := by
    intro ω hω
    by_cases hbdd : BddAbove (Set.range fun s : T ↦ |X s ω - X t₀ ω|)
    · right
      have hlt : tm m < ⨆ s : T, |X s ω - X t₀ ω| := (htm_lt m).trans_le hω
      obtain ⟨s, hs⟩ := exists_lt_of_lt_ciSup hlt
      obtain ⟨k, rfl⟩ := hu₀ s
      refine Set.mem_iUnion.mpr ⟨k, ?_⟩
      exact hs.le.trans (Finset.le_sup' (fun s ↦ |X s ω - X t₀ ω|)
        (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_self k), rfl⟩))
    · left; exact hbdd
  have htend_Am : Tendsto (fun k ↦ μ.real (Am k)) atTop (𝓝 (μ.real (⋃ k, Am k))) :=
    (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp (tendsto_measure_iUnion_atTop hAm_mono)
  have hk_le : ∀ k, μ.real (Am k) ≤ dudleyTailBound K (tm m) := fun k ↦ by
    have h1 := subgaussianProcess_sup_prob_le hX (hJk_ne k) (ht₀_mem k) hD
      (fun s _ t _ ↦ hdiam s t) (htm_pos m).le
    let Kk := orliczDudleyConst * (σ : ℝ) * packingEntropyIntegral D (J k : Set T)
    have hKk_nn : 0 ≤ Kk :=
      mul_nonneg (mul_nonneg orliczDudleyConst_pos.le σ.coe_nonneg)
        (packingEntropyIntegral_nonneg D _)
    rcases hKk_nn.eq_or_lt with hKk0 | hKkpos
    · have hz := subgaussianProcess_sup_prob_eq_zero hX (hJk_ne k) (ht₀_mem k) hD
        (fun s _ t _ ↦ hdiam s t) hKk0.symm (htm_pos m)
      exact hz.le.trans (dudleyTailBound_nonneg K _)
    · exact h1.trans (dudleyTailBound_mono_left hKkpos (hK_mono k) _)
  have hB_real0 : μ.real B = 0 := by simp [measureReal_def, hB_null]
  calc μ.real {ω | t ≤ ⨆ s : T, |X s ω - X t₀ ω|}
      ≤ μ.real (B ∪ ⋃ k, Am k) := measureReal_mono hsub
    _ ≤ μ.real B + μ.real (⋃ k, Am k) := measureReal_union_le _ _
    _ = μ.real (⋃ k, Am k) := by rw [hB_real0, zero_add]
    _ ≤ dudleyTailBound K (tm m) := le_of_tendsto htend_Am (Eventually.of_forall hk_le)

/-- **Countable-index Dudley exponential tail inequality**: for a sub-Gaussian increment process on
a countable bounded pseudometric space `(T, d)` with finite packing entropy integral,
`μ.real {ω | t ≤ ⨆ s : T, |X s ω - X t₀ ω|} ≤ dudleyTailBound (C * σ * J_pack(D, T)) t`. -/
theorem measureReal_sup_subgaussianProcess_le {T Ω : Type*} [PseudoMetricSpace T] [Countable T]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : T → Ω → ℝ} {σ : ℝ≥0}
    (hX : IsSubgaussianIncrementProcess X σ μ) (t₀ : T) {D : ℝ} (hD : 0 ≤ D)
    (hdiam : ∀ s t : T, dist s t ≤ D)
    (hfin : ∀ ε ∈ Set.Ioc 0 D, Metric.packingNumber (Real.toNNReal ε) (Set.univ : Set T) ≠ ⊤)
    (hint : IntegrableOn (fun ε : ℝ ↦
      √(Real.log (1 + ((Metric.packingNumber (Real.toNNReal ε) (Set.univ : Set T)).toNat : ℝ))))
      (Set.Ioc 0 D)) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ ⨆ s : T, |X s ω - X t₀ ω|} ≤
      dudleyTailBound
        (orliczDudleyConst * (σ : ℝ) * packingEntropyIntegral D (Set.univ : Set T)) t :=
  measureReal_sup_countable_aux hX t₀ hD hdiam hfin hint ht

/-- **Separable path-continuous Dudley exponential tail inequality**: if `(T, d)` admits a
countable dense subset `D₀` and every sample path `s ↦ X s ω` is continuous, the global supremum
`⨆ s : T, |X s ω - X t₀ ω|` satisfies the same Dudley exponential tail bound. -/
theorem measureReal_sup_subgaussianProcess_separable_le {T Ω : Type*} [PseudoMetricSpace T]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : T → Ω → ℝ} {σ : ℝ≥0}
    (hX : IsSubgaussianIncrementProcess X σ μ) {D₀ : Set T} (hD₀_cnt : D₀.Countable)
    (hD₀_dense : Dense D₀) (hpath : ∀ ω, Continuous (fun s ↦ X s ω)) (t₀ : T) {D : ℝ}
    (hD : 0 ≤ D) (hdiam : ∀ s t : T, dist s t ≤ D)
    (hfin : ∀ ε ∈ Set.Ioc 0 D, Metric.packingNumber (Real.toNNReal ε) (Set.univ : Set T) ≠ ⊤)
    (hint : IntegrableOn (fun ε : ℝ ↦
      √(Real.log (1 + ((Metric.packingNumber (Real.toNNReal ε) (Set.univ : Set T)).toNat : ℝ))))
      (Set.Ioc 0 D)) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ ⨆ s : T, |X s ω - X t₀ ω|} ≤
      dudleyTailBound
        (orliczDudleyConst * (σ : ℝ) * packingEntropyIntegral D (Set.univ : Set T)) t := by
  let D₁ : Set T := insert t₀ D₀
  have hD₁_cnt : D₁.Countable := hD₀_cnt.insert t₀
  have : Countable D₁ := hD₁_cnt.to_subtype
  have hD₁_dense : Dense D₁ := hD₀_dense.mono (Set.subset_insert t₀ D₀)
  let X₁ : D₁ → Ω → ℝ := fun s ω ↦ X s.1 ω
  have hX₁ : IsSubgaussianIncrementProcess X₁ σ μ :=
    ⟨fun s ↦ hX.measurable s.1, fun s₁ s₂ ↦ hX.hasSubgaussianMGF_sub s₁.1 s₂.1⟩
  let t₁ : D₁ := ⟨t₀, Set.mem_insert t₀ D₀⟩
  have hpack_le : ∀ ε : ℝ,
      Metric.packingNumber (Real.toNNReal ε) (Set.univ : Set D₁) ≤
        Metric.packingNumber (Real.toNNReal ε) (Set.univ : Set T) := fun ε ↦ by
    simp only [Metric.packingNumber, iSup_le_iff]
    intro C _ hsep
    have hsep' : Metric.IsSeparated (Real.toNNReal ε) ((Subtype.val : D₁ → T) '' C) := by
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
      exact hsep hx hy (fun h ↦ hne (congrArg Subtype.val h))
    rw [← Subtype.coe_injective.injOn.encard_image]
    exact hsep'.encard_le_packingNumber (Set.subset_univ _)
  have hfin₁ : ∀ ε ∈ Set.Ioc 0 D,
      Metric.packingNumber (Real.toNNReal ε) (Set.univ : Set D₁) ≠ ⊤ := fun ε hε ↦
    ne_top_of_le_ne_top (hfin ε hε) (hpack_le ε)
  have hint₁ : IntegrableOn (fun ε : ℝ ↦
      √(Real.log (1 + ((Metric.packingNumber (Real.toNNReal ε) (Set.univ : Set D₁)).toNat : ℝ))))
      (Set.Ioc 0 D) := by
    have hle_pt : ∀ ε ∈ Set.Ioc 0 D,
        √(Real.log (1 + ((Metric.packingNumber (Real.toNNReal ε) (Set.univ : Set D₁)).toNat : ℝ))) ≤
        √(Real.log (1 + ((Metric.packingNumber (Real.toNNReal ε)
          (Set.univ : Set T)).toNat : ℝ))) := fun ε hε ↦ by
      refine Real.sqrt_le_sqrt (Real.log_le_log (by positivity) ?_)
      exact add_le_add le_rfl (Nat.cast_le.mpr (ENat.toNat_le_toNat (hpack_le ε) (hfin ε hε)))
    have hanti : AntitoneOn (fun ε : ℝ ↦
        √(Real.log (1 + ((Metric.packingNumber (Real.toNNReal ε) (Set.univ : Set D₁)).toNat : ℝ))))
        (Set.Ioc 0 D) := fun a ha b hb hab ↦ by
      refine Real.sqrt_le_sqrt (Real.log_le_log (by positivity) ?_)
      exact add_le_add le_rfl (Nat.cast_le.mpr (ENat.toNat_le_toNat
        (packingNumber_anti' (Real.toNNReal_le_toNNReal hab) _) (hfin₁ a ha)))
    have hmeas : AEStronglyMeasurable (fun ε : ℝ ↦
        √(Real.log (1 + ((Metric.packingNumber (Real.toNNReal ε) (Set.univ : Set D₁)).toNat : ℝ))))
        (volume.restrict (Set.Ioc 0 D)) := by
      let φ : ℝ → ℝ := fun ε ↦
        √(Real.log (1 + ((Metric.packingNumber (Real.toNNReal ε) (Set.univ : Set D₁)).toNat : ℝ)))
      have hmeas_ind : Measurable ((Set.Ioc 0 D).indicator φ) := by
        refine measurable_of_Ioi fun c ↦ ?_
        by_cases hc : c < 0
        · have huniv : ((Set.Ioc 0 D).indicator φ) ⁻¹' Set.Ioi c = Set.univ := by
            ext ε; simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_univ, iff_true]
            by_cases hε : ε ∈ Set.Ioc 0 D
            · rw [Set.indicator_of_mem hε]; exact hc.trans_le (Real.sqrt_nonneg _)
            · rw [Set.indicator_of_notMem hε]; exact hc
          rw [huniv]; exact MeasurableSet.univ
        · push Not at hc
          have hset : ((Set.Ioc 0 D).indicator φ) ⁻¹' Set.Ioi c =
              {ε ∈ Set.Ioc 0 D | c < φ ε} := by
            ext ε; simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_sep_iff]
            by_cases hε : ε ∈ Set.Ioc 0 D
            · simp [hε]
            · simp only [Set.indicator_of_notMem hε, hε, false_and, iff_false, not_lt]; exact hc
          rw [hset]
          refine Set.OrdConnected.measurableSet ⟨fun a ha b hb x hx ↦ ?_⟩
          have hx_mem : x ∈ Set.Ioc 0 D := ⟨ha.1.1.trans_le hx.1, hx.2.trans hb.1.2⟩
          exact ⟨hx_mem, hb.2.trans_le (hanti hx_mem hb.1 hx.2)⟩
      exact (aestronglyMeasurable_indicator_iff measurableSet_Ioc).mp hmeas_ind.aestronglyMeasurable
    exact hint.mono' hmeas ((ae_restrict_mem measurableSet_Ioc).mono fun ε hε ↦ by
      rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]; exact hle_pt ε hε)
  have hsup_eq : ∀ ω, (⨆ s : T, |X s ω - X t₀ ω|) = ⨆ s : D₁, |X₁ s ω - X₁ t₁ ω| := fun ω ↦ by
    have : Nonempty T := ⟨t₀⟩
    let g : T → ℝ := fun s ↦ |X s ω - X t₀ ω|
    have hg_cont : Continuous g := ((hpath ω).sub continuous_const).abs
    have hcl : ∀ C : ℝ, (∀ s : D₁, g s.1 ≤ C) → ∀ s : T, g s ≤ C := fun C hC s ↦ by
      have hsub : D₁ ⊆ g ⁻¹' Set.Iic C := fun x hx ↦ hC ⟨x, hx⟩
      have hclosed : IsClosed (g ⁻¹' Set.Iic C) := isClosed_Iic.preimage hg_cont
      exact (hD₁_dense.closure_eq ▸ hclosed.closure_subset_iff.mpr hsub) (Set.mem_univ s)
    by_cases hbdd₁ : BddAbove (Set.range fun s : D₁ ↦ g s.1)
    · have hbdd : BddAbove (Set.range g) :=
        ⟨⨆ s : D₁, g s.1, Set.forall_mem_range.mpr (hcl _ fun s ↦ le_ciSup hbdd₁ s)⟩
      refine le_antisymm (ciSup_le (hcl _ fun s ↦ le_ciSup hbdd₁ s)) ?_
      exact ciSup_le fun s ↦ le_ciSup hbdd s.1
    · have hnot : ¬ BddAbove (Set.range g) := fun ⟨C, hC⟩ ↦
        hbdd₁ ⟨C, Set.forall_mem_range.mpr fun s ↦ hC ⟨s.1, rfl⟩⟩
      rw [Real.iSup_of_not_bddAbove hnot, Real.iSup_of_not_bddAbove hbdd₁]
  have hK_le : orliczDudleyConst * (σ : ℝ) * packingEntropyIntegral D (Set.univ : Set D₁) ≤
      orliczDudleyConst * (σ : ℝ) * packingEntropyIntegral D (Set.univ : Set T) := by
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg orliczDudleyConst_pos.le σ.coe_nonneg)
    refine setIntegral_mono_on hint₁ hint measurableSet_Ioc fun ε hε ↦ ?_
    refine Real.sqrt_le_sqrt (Real.log_le_log (by positivity) ?_)
    exact add_le_add le_rfl (Nat.cast_le.mpr (ENat.toNat_le_toNat (hpack_le ε) (hfin ε hε)))
  have h1 := measureReal_sup_countable_aux hX₁ t₁ hD (fun s₁ s₂ ↦ hdiam s₁.1 s₂.1) hfin₁ hint₁ ht
  simp_rw [← hsup_eq] at h1
  let K₁ := orliczDudleyConst * (σ : ℝ) * packingEntropyIntegral D (Set.univ : Set D₁)
  let K := orliczDudleyConst * (σ : ℝ) * packingEntropyIntegral D (Set.univ : Set T)
  have hK₁_nn : 0 ≤ K₁ :=
    mul_nonneg (mul_nonneg orliczDudleyConst_pos.le σ.coe_nonneg)
      (packingEntropyIntegral_nonneg D _)
  rcases hK₁_nn.eq_or_lt with hK₁0 | hK₁pos
  · rcases ht.eq_or_lt with rfl | ht_pos
    · rw [dudleyTailBound_zero_right]
      exact ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ).trans (by norm_num)
    · have hae_zero : ∀ s : D₁, ∀ᵐ ω ∂μ, X₁ s ω - X₁ t₁ ω = 0 := fun s ↦ by
        classical
        let S₂ : Finset D₁ := {t₁, s}
        have hS₂ : S₂.Nonempty := ⟨t₁, Finset.mem_insert_self _ _⟩
        have ht₁_mem : t₁ ∈ S₂ := Finset.mem_insert_self _ _
        have hs_mem : s ∈ S₂ := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        have hS₂_le : orliczDudleyConst * (σ : ℝ) *
            packingEntropyIntegral D (S₂ : Set D₁) ≤ K₁ :=
          mul_le_mul_of_nonneg_left
            (packingEntropyIntegral_mono_set (Set.subset_univ _) hfin₁
              (integrableOn_packingEntropyIntegrand_of_finite' S₂.finite_toSet D) hint₁)
            (mul_nonneg orliczDudleyConst_pos.le σ.coe_nonneg)
        have hS₂_zero : orliczDudleyConst * (σ : ℝ) *
            packingEntropyIntegral D (S₂ : Set D₁) = 0 :=
          le_antisymm (hS₂_le.trans hK₁0.symm.le)
            (mul_nonneg (mul_nonneg orliczDudleyConst_pos.le σ.coe_nonneg)
              (packingEntropyIntegral_nonneg D _))
        have hprob0 : ∀ m : ℕ, μ.real {ω | (((m : ℝ) + 1)⁻¹ : ℝ) ≤
            S₂.sup' hS₂ (fun r ↦ |X₁ r ω - X₁ t₁ ω|)} = 0 := fun m ↦
          subgaussianProcess_sup_prob_eq_zero hX₁ hS₂ ht₁_mem hD
            (fun r₁ _ r₂ _ ↦ hdiam r₁.1 r₂.1) hS₂_zero (by positivity)
        have hsub_null : μ {ω | X₁ s ω - X₁ t₁ ω ≠ 0} = 0 := by
          have hun : {ω | X₁ s ω - X₁ t₁ ω ≠ 0} ⊆ ⋃ m : ℕ,
              {ω | (((m : ℝ) + 1)⁻¹ : ℝ) ≤ S₂.sup' hS₂ (fun r ↦ |X₁ r ω - X₁ t₁ ω|)} := by
            intro ω hω
            have hpos_abs : 0 < |X₁ s ω - X₁ t₁ ω| := abs_pos.mpr hω
            obtain ⟨m, hm⟩ := exists_nat_one_div_lt hpos_abs
            refine Set.mem_iUnion.mpr ⟨m, ?_⟩
            have hm' : ((m : ℝ) + 1)⁻¹ ≤ |X₁ s ω - X₁ t₁ ω| := by simpa [one_div] using hm.le
            exact hm'.trans (Finset.le_sup' (fun r ↦ |X₁ r ω - X₁ t₁ ω|) hs_mem)
          refine measure_mono_null hun (measure_iUnion_null fun m ↦ ?_)
          exact (measureReal_eq_zero_iff (measure_ne_top μ _)).mp (hprob0 m)
        exact ae_iff.mpr (by simpa using hsub_null)
      have hall_zero : ∀ᵐ ω ∂μ, ∀ s : D₁, X₁ s ω - X₁ t₁ ω = 0 := ae_all_iff.mpr hae_zero
      have hnull : μ {ω | t ≤ ⨆ s : T, |X s ω - X t₀ ω|} = 0 := by
        refine measure_mono_null (fun ω (hω : t ≤ ⨆ s : T, |X s ω - X t₀ ω|) ↦ ?_)
          (ae_iff.mp hall_zero)
        intro h_all
        have h0 : (⨆ s : D₁, |X₁ s ω - X₁ t₁ ω|) = 0 := by
          simp [show (fun s : D₁ ↦ |X₁ s ω - X₁ t₁ ω|) = fun _ ↦ 0 from
            funext fun s ↦ by simp [h_all s]]
        rw [hsup_eq, h0] at hω
        linarith
      have hreal0 : μ.real {ω | t ≤ ⨆ s : T, |X s ω - X t₀ ω|} = 0 := by
        rw [measureReal_def, hnull, ENNReal.toReal_zero]
      exact hreal0.le.trans (dudleyTailBound_nonneg K t)
  · exact h1.trans (dudleyTailBound_mono_left hK₁pos hK_le t)

end SubgaussianProcessTail

/-! ### 2. Euclidean Closed-Ball Covering Numbers, Dudley Integrals, and Linear PAC Bounds -/

section EuclideanCoveringAndDudley

private lemma aestronglyMeasurable_antitoneOn_Ioc {f : ℝ → ℝ} {D : ℝ}
    (hanti : AntitoneOn f (Set.Ioc 0 D)) (hnn : ∀ ε ∈ Set.Ioc 0 D, 0 ≤ f ε) :
    AEStronglyMeasurable f (volume.restrict (Set.Ioc 0 D)) := by
  have hmeas_ind : Measurable ((Set.Ioc 0 D).indicator f) := by
    refine measurable_of_Ioi fun c ↦ ?_
    by_cases hc : c < 0
    · have huniv : ((Set.Ioc 0 D).indicator f) ⁻¹' Set.Ioi c = Set.univ := by
        ext ε; simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_univ, iff_true]
        by_cases hε : ε ∈ Set.Ioc 0 D
        · rw [Set.indicator_of_mem hε]; exact hc.trans_le (hnn ε hε)
        · rw [Set.indicator_of_notMem hε]; exact hc
      rw [huniv]; exact MeasurableSet.univ
    · push Not at hc
      have hset : ((Set.Ioc 0 D).indicator f) ⁻¹' Set.Ioi c =
          {ε ∈ Set.Ioc 0 D | c < f ε} := by
        ext ε; simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_sep_iff]
        by_cases hε : ε ∈ Set.Ioc 0 D
        · simp [hε]
        · simp only [Set.indicator_of_notMem hε, hε, false_and, iff_false, not_lt]; exact hc
      rw [hset]
      refine Set.OrdConnected.measurableSet ⟨fun a ha b hb x hx ↦ ?_⟩
      have hx_mem : x ∈ Set.Ioc 0 D := ⟨ha.1.1.trans_le hx.1, hx.2.trans hb.1.2⟩
      exact ⟨hx_mem, hb.2.trans_le (hanti hx_mem hb.1 hx.2)⟩
  exact (aestronglyMeasurable_indicator_iff measurableSet_Ioc).mp hmeas_ind.aestronglyMeasurable

/-- At every scale `ε > 0`, the `ε`-covering number of a Euclidean closed ball is finite. -/
theorem coveringNumber_closedBall_euclidean_ne_top {d : ℕ}
    (x₀ : EuclideanSpace ℝ (Fin d)) (r : ℝ≥0) {ε : ℝ≥0} (hε : 0 < ε) :
    Metric.coveringNumber ε (Metric.closedBall x₀ r) ≠ ⊤ := by
  have hle := TauCeti.coveringNumber_le_of_subset_closedBall hε.ne'
    (Set.Subset.rfl : Metric.closedBall x₀ r ⊆ Metric.closedBall x₀ r)
  have hne : (1 + 2 * (r : ℝ≥0∞) / ε) ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) ≠ ⊤ :=
    ENNReal.pow_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top,
      ENNReal.div_ne_top (ENNReal.mul_ne_top (by norm_num) ENNReal.coe_ne_top)
        (ENNReal.coe_ne_zero.mpr hε.ne')⟩)
  exact ENat.toENNReal_ne_top.mp (ne_top_of_le_ne_top hne hle)

/-- **Volumetric Euclidean covering upper bound**: for `x₀ : EuclideanSpace ℝ (Fin d)`,
`r : ℝ≥0`, and `ε > 0`, `N(ε, B(x₀, r)) ≤ (1 + 2 * r / ε) ^ d`. -/
theorem coveringNumber_closedBall_euclidean_le {d : ℕ}
    (x₀ : EuclideanSpace ℝ (Fin d)) (r : ℝ≥0) {ε : ℝ≥0} (hε : 0 < ε) :
    ((Metric.coveringNumber ε (Metric.closedBall x₀ r)).toNat : ℝ) ≤
      (1 + 2 * (r : ℝ) / ε) ^ d := by
  have hle := TauCeti.coveringNumber_le_of_subset_closedBall hε.ne'
    (Set.Subset.rfl : Metric.closedBall x₀ r ⊆ Metric.closedBall x₀ r)
  rw [finrank_euclideanSpace_fin] at hle
  have hfin := coveringNumber_closedBall_euclidean_ne_top x₀ r hε
  have hL : (Metric.coveringNumber ε (Metric.closedBall x₀ r) : ℝ≥0∞) =
      ENNReal.ofReal ((Metric.coveringNumber ε (Metric.closedBall x₀ r)).toNat : ℝ) := by
    conv_lhs => rw [← ENat.natCast_toNat hfin]
    rw [ENat.toENNReal_coe, ENNReal.ofReal_natCast]
  have hR : (1 + 2 * (r : ℝ≥0∞) / ε) ^ d = ENNReal.ofReal ((1 + 2 * (r : ℝ) / ε) ^ d) := by
    rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_add zero_le_one (by positivity),
      ENNReal.ofReal_one, ENNReal.ofReal_div_of_pos (NNReal.coe_pos.mpr hε),
      ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_coe_nnreal]
  rw [hL, hR] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle

/-- Natural-number ceiling form of the Euclidean closed-ball covering number upper bound. -/
private lemma toNat_coveringNumber_closedBall_euclidean_le_ceil {d : ℕ}
    (x₀ : EuclideanSpace ℝ (Fin d)) (r : ℝ≥0) {ε : ℝ≥0} (hε : 0 < ε) :
    (Metric.coveringNumber ε (Metric.closedBall x₀ r)).toNat ≤
      Nat.ceil ((1 + 2 * (r : ℝ) / ε) ^ d) :=
  Nat.cast_le.mp ((coveringNumber_closedBall_euclidean_le x₀ r hε).trans (Nat.le_ceil _))

/-- At every scale `ε > 0`, the external `ε`-covering number of a Euclidean closed ball is
finite. -/
theorem externalCoveringNumber_closedBall_euclidean_ne_top {d : ℕ}
    (x₀ : EuclideanSpace ℝ (Fin d)) (r : ℝ≥0) {ε : ℝ≥0} (hε : 0 < ε) :
    Metric.externalCoveringNumber ε (Metric.closedBall x₀ r) ≠ ⊤ :=
  ne_top_of_le_ne_top (coveringNumber_closedBall_euclidean_ne_top x₀ r hε)
    (Metric.externalCoveringNumber_le_coveringNumber ε _)

/-- Volumetric upper bound for external covering numbers of Euclidean closed balls:
`N_ext(ε, B(x₀, r)) ≤ (1 + 2 * r / ε) ^ d`. -/
theorem externalCoveringNumber_closedBall_euclidean_le {d : ℕ}
    (x₀ : EuclideanSpace ℝ (Fin d)) (r : ℝ≥0) {ε : ℝ≥0} (hε : 0 < ε) :
    ((Metric.externalCoveringNumber ε (Metric.closedBall x₀ r)).toNat : ℝ) ≤
      (1 + 2 * (r : ℝ) / ε) ^ d :=
  (Nat.cast_le.mpr (ENat.toNat_le_toNat (Metric.externalCoveringNumber_le_coveringNumber ε _)
    (coveringNumber_closedBall_euclidean_ne_top x₀ r hε))).trans
    (coveringNumber_closedBall_euclidean_le x₀ r hε)

/-- **Volumetric Euclidean covering lower bound**: for `x₀ : EuclideanSpace ℝ (Fin d)`, `r : ℝ≥0`,
and `ε > 0`, `(r / ε) ^ d ≤ N(ε, B(x₀, r))`. -/
theorem coveringNumber_closedBall_euclidean_ge {d : ℕ}
    (x₀ : EuclideanSpace ℝ (Fin d)) (r : ℝ≥0) {ε : ℝ≥0} (hε : 0 < ε) :
    ((r : ℝ) / ε) ^ d ≤
      ((Metric.coveringNumber ε (Metric.closedBall x₀ r)).toNat : ℝ) := by
  let E := EuclideanSpace ℝ (Fin d)
  borelize E
  let μ : Measure E := Measure.addHaar
  have hμ_pos : μ (Metric.ball (0 : E) 1) ≠ 0 :=
    (Metric.measure_ball_pos μ 0 zero_lt_one).ne'
  have hμ_top : μ (Metric.ball (0 : E) 1) ≠ ⊤ :=
    MeasureTheory.measure_ball_lt_top.ne
  let M : ℕ := Nat.ceil (((r : ℝ) / ε) ^ d)
  have hle_enat : (M : ℕ∞) ≤ Metric.coveringNumber ε (Metric.closedBall x₀ r) := by
    rw [Metric.coveringNumber]
    refine le_iInf fun C ↦ le_iInf fun _ ↦ le_iInf fun hC ↦ ?_
    by_cases hfin : C.Finite
    · let F : Finset E := hfin.toFinset
      have hcov : Metric.closedBall x₀ (r : ℝ) ⊆ ⋃ c ∈ F, Metric.closedBall c (ε : ℝ) := by
        intro y hy
        obtain ⟨c, hcC, hyc⟩ := Set.mem_iUnion₂.mp (hC.subset_iUnion_closedBall hy)
        exact Set.mem_iUnion₂.mpr ⟨c, hfin.mem_toFinset.mpr hcC, hyc⟩
      have hmeas : μ (Metric.closedBall x₀ (r : ℝ)) ≤
          ∑ c ∈ F, μ (Metric.closedBall c (ε : ℝ)) :=
        (measure_mono hcov).trans (measure_biUnion_finset_le F _)
      rw [μ.addHaar_closedBall x₀ r.coe_nonneg] at hmeas
      simp_rw [μ.addHaar_closedBall _ ε.coe_nonneg] at hmeas
      rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, finrank_euclideanSpace_fin] at hmeas
      have hvol : ENNReal.ofReal ((r : ℝ) ^ d) ≤ (F.card : ℝ≥0∞) * ENNReal.ofReal ((ε : ℝ) ^ d) :=
        (ENNReal.mul_le_mul_iff_left hμ_pos hμ_top).mp hmeas
      have hreal : (r : ℝ) ^ d ≤ (F.card : ℝ) * (ε : ℝ) ^ d := by
        have h := ENNReal.toReal_le_of_le_ofReal
          (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg ε.coe_nonneg _))
          (by simpa only [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
            using hvol)
        rwa [ENNReal.toReal_ofReal (by positivity)] at h
      have hdiv : ((r : ℝ) / ε) ^ d ≤ (F.card : ℝ) := by
        rw [div_pow, div_le_iff₀ (pow_pos (NNReal.coe_pos.mpr hε) d)]
        exact hreal
      have hM : M ≤ F.card := Nat.ceil_le.mpr hdiv
      rw [← hfin.coe_toFinset, Set.encard_coe_eq_coe_finsetCard]
      exact_mod_cast hM
    · rw [Set.encard_eq_top_iff.mpr hfin]
      exact le_top
  have hM_le := ENat.toNat_le_toNat hle_enat (coveringNumber_closedBall_euclidean_ne_top x₀ r hε)
  rw [ENat.toNat_natCast] at hM_le
  exact (Nat.le_ceil _).trans (Nat.cast_le.mpr hM_le)

private lemma integrableOn_log_one_add_two_mul_div {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun ε : ℝ ↦ Real.log (1 + 2 * r / ε)) (Set.Ioc 0 (2 * r)) ∧
      ∫ ε in Set.Ioc 0 (2 * r), Real.log (1 + 2 * r / ε) = 4 * r * Real.log 2 := by
  have heq : Set.EqOn (fun ε : ℝ ↦ Real.log (1 + 2 * r / ε))
      (fun ε : ℝ ↦ Real.log (ε + 2 * r) - Real.log ε) (Set.Ioc 0 (2 * r)) := fun ε hε ↦ by
    have hε0 : 0 < ε := hε.1
    dsimp only
    rw [show 1 + 2 * r / ε = (ε + 2 * r) / ε by field_simp,
      Real.log_div (by linarith) hε0.ne']
  have h1 : IntervalIntegrable (fun ε : ℝ ↦ Real.log (ε + 2 * r)) volume 0 (2 * r) := by
    refine ContinuousOn.intervalIntegrable ?_
    refine Real.continuousOn_log.comp (continuous_id.add continuous_const).continuousOn
      fun ε hε ↦ ?_
    rw [Set.uIcc_of_le (by positivity)] at hε
    have : 0 < ε + 2 * r := by linarith [hε.1]
    exact this.ne'
  have h2 : IntervalIntegrable Real.log volume 0 (2 * r) := intervalIntegral.intervalIntegrable_log'
  have hint_iv : IntervalIntegrable (fun ε : ℝ ↦ Real.log (1 + 2 * r / ε)) volume 0 (2 * r) :=
    (h1.sub h2).congr fun ε hε ↦ by
      rw [Set.uIoc_of_le (by positivity)] at hε
      exact (heq hε).symm
  have hint_on : IntegrableOn (fun ε : ℝ ↦ Real.log (1 + 2 * r / ε)) (Set.Ioc 0 (2 * r)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)).mp hint_iv
  refine ⟨hint_on, ?_⟩
  rw [← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * r)]
  calc ∫ ε in (0 : ℝ)..(2 * r), Real.log (1 + 2 * r / ε)
      = ∫ ε in (0 : ℝ)..(2 * r), (Real.log (ε + 2 * r) - Real.log ε) :=
          intervalIntegral.integral_congr_ae (ae_of_all _ fun ε hε ↦ by
            rw [Set.uIoc_of_le (by positivity)] at hε; exact heq hε)
    _ = (∫ ε in (0 : ℝ)..(2 * r), Real.log (ε + 2 * r)) -
          ∫ ε in (0 : ℝ)..(2 * r), Real.log ε := intervalIntegral.integral_sub h1 h2
    _ = (∫ u in (2 * r)..(4 * r), Real.log u) - ∫ u in (0 : ℝ)..(2 * r), Real.log u := by
          rw [intervalIntegral.integral_comp_add_right Real.log (2 * r), zero_add,
            show 2 * r + 2 * r = 4 * r by ring]
    _ = (∫ u in (0 : ℝ)..(4 * r), Real.log u) - 2 * ∫ u in (0 : ℝ)..(2 * r), Real.log u := by
          have hadj := intervalIntegral.integral_add_adjacent_intervals
            (intervalIntegral.intervalIntegrable_log' (a := 0) (b := 2 * r))
            (intervalIntegral.intervalIntegrable_log' (a := 2 * r) (b := 4 * r))
          linarith
    _ = (4 * r * Real.log (4 * r) - 4 * r) - 2 * (2 * r * Real.log (2 * r) - 2 * r) := by
          rw [integral_log_from_zero, integral_log_from_zero]
    _ = 4 * r * Real.log 2 := by
          rw [show 4 * r = 2 * (2 * r) by ring, Real.log_mul two_ne_zero (by positivity)]
          ring

private lemma integrableOn_sqrt_log_one_add_two_mul_div {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun ε : ℝ ↦ √(Real.log (1 + 2 * r / ε))) (Set.Ioc 0 (2 * r)) ∧
      ∫ ε in Set.Ioc 0 (2 * r), √(Real.log (1 + 2 * r / ε)) ≤ 2 * r * √(2 * Real.log 2) := by
  obtain ⟨hg_int, hg_eq⟩ := integrableOn_log_one_add_two_mul_div hr
  let g : ℝ → ℝ := fun ε ↦ Real.log (1 + 2 * r / ε)
  let c : ℝ := √(2 * Real.log 2)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (mul_pos zero_lt_two (Real.log_pos one_lt_two))
  have hc_sq : c ^ 2 = 2 * Real.log 2 := Real.sq_sqrt (by positivity)
  have ham : ∀ ε ∈ Set.Ioc 0 (2 * r), 2 * c * √(g ε) ≤ g ε + c ^ 2 := fun ε hε ↦ by
    have hgnn : 0 ≤ g ε := Real.log_nonneg (by
      have : 0 ≤ 2 * r / ε := div_nonneg (by positivity) hε.1.le
      linarith)
    have hsq : 0 ≤ (√(g ε) - c) ^ 2 := sq_nonneg _
    nlinarith [Real.sq_sqrt hgnn]
  have hf_meas : AEStronglyMeasurable (fun ε : ℝ ↦ √(g ε)) (volume.restrict (Set.Ioc 0 (2 * r))) :=
    (Real.continuous_sqrt.measurable.comp (Real.measurable_log.comp
      (measurable_const.add (measurable_const.div measurable_id)))).aestronglyMeasurable
  have hrhs_int : IntegrableOn (fun ε : ℝ ↦ (2 * c)⁻¹ * (g ε + c ^ 2)) (Set.Ioc 0 (2 * r)) :=
    (hg_int.add (integrableOn_const (hs := measure_Ioc_lt_top.ne))).const_mul _
  have hf_int : IntegrableOn (fun ε : ℝ ↦ √(g ε)) (Set.Ioc 0 (2 * r)) := by
    refine hrhs_int.mono' hf_meas ((ae_restrict_mem measurableSet_Ioc).mono fun ε hε ↦ ?_)
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    calc √(g ε) = (2 * c)⁻¹ * (2 * c * √(g ε)) := by field_simp [hc_pos.ne']
      _ ≤ (2 * c)⁻¹ * (g ε + c ^ 2) := mul_le_mul_of_nonneg_left (ham ε hε) (by positivity)
  refine ⟨hf_int, ?_⟩
  have hint_le : ∫ ε in Set.Ioc 0 (2 * r), 2 * c * √(g ε) ≤
      ∫ ε in Set.Ioc 0 (2 * r), (g ε + c ^ 2) :=
    setIntegral_mono_on (hf_int.const_mul _)
      (hg_int.add (integrableOn_const (hs := measure_Ioc_lt_top.ne)))
      measurableSet_Ioc ham
  rw [integral_const_mul, integral_add hg_int (integrableOn_const (hs := measure_Ioc_lt_top.ne)),
    hg_eq, setIntegral_const, Real.volume_real_Ioc_of_le (by positivity : (0 : ℝ) ≤ 2 * r),
    sub_zero, smul_eq_mul, hc_sq] at hint_le
  have hmul : 2 * c * ∫ ε in Set.Ioc 0 (2 * r), √(g ε) ≤ 2 * c * (2 * r * c) := by
    calc 2 * c * ∫ ε in Set.Ioc 0 (2 * r), √(g ε) ≤ 4 * r * Real.log 2 + 2 * r * (2 * Real.log 2) :=
          hint_le
      _ = 4 * r * (2 * Real.log 2) := by ring
      _ = 4 * r * c ^ 2 := by rw [hc_sq]
      _ = 2 * c * (2 * r * c) := by ring
  exact le_of_mul_le_mul_left hmul (by positivity)

private lemma integrableOn_dudleyEntropyIntegrand_closedBall {d : ℕ}
    (x₀ : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun ε : ℝ ↦ √(Real.log
      ((Metric.coveringNumber (Real.toNNReal ε) (Metric.closedBall x₀ r)).toNat : ℝ)))
      (Set.Ioc 0 (2 * r)) := by
  let rnn : ℝ≥0 := ⟨r, hr.le⟩
  obtain ⟨hf_int, _⟩ := integrableOn_sqrt_log_one_add_two_mul_div hr
  have hpt : ∀ ε ∈ Set.Ioc 0 (2 * r),
      √(Real.log ((Metric.coveringNumber (Real.toNNReal ε) (Metric.closedBall x₀ r)).toNat : ℝ)) ≤
        √(d : ℝ) * √(Real.log (1 + 2 * r / ε)) := fun ε hε ↦ by
    have hε_pos : 0 < Real.toNNReal ε := Real.toNNReal_pos.mpr hε.1
    have hpos : 0 < (Metric.coveringNumber (Real.toNNReal ε) (Metric.closedBall x₀ r)).toNat :=
      ENat.toNat_pos (Metric.coveringNumber_pos_iff.mpr
        ⟨x₀, Metric.mem_closedBall_self hr.le⟩).ne'
        (coveringNumber_closedBall_euclidean_ne_top x₀ rnn hε_pos)
    have hcov := coveringNumber_closedBall_euclidean_le x₀ rnn hε_pos
    rw [show (rnn : ℝ) = r from rfl, Real.coe_toNNReal _ hε.1.le] at hcov
    have hlog := Real.log_le_log (Nat.cast_pos.mpr hpos) hcov
    rw [Real.log_pow] at hlog
    rw [← Real.sqrt_mul (Nat.cast_nonneg d)]
    exact Real.sqrt_le_sqrt hlog
  have hanti : AntitoneOn (fun ε : ℝ ↦ √(Real.log
      ((Metric.coveringNumber (Real.toNNReal ε) (Metric.closedBall x₀ r)).toNat : ℝ)))
      (Set.Ioc 0 (2 * r)) := fun a ha b hb hab ↦ by
    have ha_pos : 0 < Real.toNNReal a := Real.toNNReal_pos.mpr ha.1
    have hb_pos : 0 < Real.toNNReal b := Real.toNNReal_pos.mpr hb.1
    have hpos_b : 0 < (Metric.coveringNumber (Real.toNNReal b) (Metric.closedBall x₀ r)).toNat :=
      ENat.toNat_pos (Metric.coveringNumber_pos_iff.mpr
        ⟨x₀, Metric.mem_closedBall_self hr.le⟩).ne'
        (coveringNumber_closedBall_euclidean_ne_top x₀ rnn hb_pos)
    refine Real.sqrt_le_sqrt (Real.log_le_log (Nat.cast_pos.mpr hpos_b) ?_)
    exact Nat.cast_le.mpr (ENat.toNat_le_toNat
      (Metric.coveringNumber_anti (Real.toNNReal_le_toNNReal hab))
      (coveringNumber_closedBall_euclidean_ne_top x₀ rnn ha_pos))
  exact (hf_int.const_mul √(d : ℝ)).mono'
    (aestronglyMeasurable_antitoneOn_Ioc hanti fun _ _ ↦ Real.sqrt_nonneg _)
    ((ae_restrict_mem measurableSet_Ioc).mono fun ε hε ↦ by
      rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact hpt ε hε)

/-- **Dudley entropy integral upper bound for Euclidean closed balls**: for
`x₀ : EuclideanSpace ℝ (Fin d)` and `r ≥ 0`,
`dudleyEntropyIntegral (2 * r) (Metric.closedBall x₀ r) ≤ 2 * r * √(2 * Real.log 2 * d)`. -/
theorem dudleyEntropyIntegral_closedBall_euclidean_le {d : ℕ}
    (x₀ : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 ≤ r) :
    dudleyEntropyIntegral (2 * r) (Metric.closedBall x₀ r) ≤
      2 * r * √(2 * Real.log 2 * d) := by
  rcases hr.eq_or_lt with rfl | hr_pos
  · simp [dudleyEntropyIntegral_of_nonpos]
  let rnn : ℝ≥0 := ⟨r, hr⟩
  obtain ⟨hf_int, hf_le⟩ := integrableOn_sqrt_log_one_add_two_mul_div hr_pos
  have hpt : ∀ ε ∈ Set.Ioc 0 (2 * r),
      √(Real.log ((Metric.coveringNumber (Real.toNNReal ε) (Metric.closedBall x₀ r)).toNat : ℝ)) ≤
        √(d : ℝ) * √(Real.log (1 + 2 * r / ε)) := fun ε hε ↦ by
    have hε_pos : 0 < Real.toNNReal ε := Real.toNNReal_pos.mpr hε.1
    have hpos : 0 < (Metric.coveringNumber (Real.toNNReal ε) (Metric.closedBall x₀ r)).toNat :=
      ENat.toNat_pos (Metric.coveringNumber_pos_iff.mpr ⟨x₀, Metric.mem_closedBall_self hr⟩).ne'
        (coveringNumber_closedBall_euclidean_ne_top x₀ rnn hε_pos)
    have hcov := coveringNumber_closedBall_euclidean_le x₀ rnn hε_pos
    rw [show (rnn : ℝ) = r from rfl, Real.coe_toNNReal _ hε.1.le] at hcov
    have hlog := Real.log_le_log (Nat.cast_pos.mpr hpos) hcov
    rw [Real.log_pow] at hlog
    rw [← Real.sqrt_mul (Nat.cast_nonneg d)]
    exact Real.sqrt_le_sqrt hlog
  rw [dudleyEntropyIntegral_def]
  calc ∫ ε in Set.Ioc 0 (2 * r), √(Real.log
        ((Metric.coveringNumber (Real.toNNReal ε) (Metric.closedBall x₀ r)).toNat : ℝ))
      ≤ ∫ ε in Set.Ioc 0 (2 * r), √(d : ℝ) * √(Real.log (1 + 2 * r / ε)) :=
          setIntegral_mono_on (integrableOn_dudleyEntropyIntegrand_closedBall x₀ hr_pos)
            (hf_int.const_mul _) measurableSet_Ioc hpt
    _ = √(d : ℝ) * ∫ ε in Set.Ioc 0 (2 * r), √(Real.log (1 + 2 * r / ε)) :=
          integral_const_mul _ _
    _ ≤ √(d : ℝ) * (2 * r * √(2 * Real.log 2)) :=
          mul_le_mul_of_nonneg_left hf_le (Real.sqrt_nonneg _)
    _ = 2 * r * √(2 * Real.log 2 * d) := by
          rw [mul_left_comm, ← Real.sqrt_mul (by positivity), mul_comm (d : ℝ)]

/-- **Absolute Dudley entropy integral upper bound for Euclidean closed balls**: for
`x₀ : EuclideanSpace ℝ (Fin d)` and `r ≥ 0`,
`absDudleyEntropyIntegral (2 * r) (Metric.closedBall x₀ r) ≤
2 * r * √(2 * Real.log 2 * (d + 1))`. -/
theorem absDudleyEntropyIntegral_closedBall_euclidean_le {d : ℕ}
    (x₀ : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 ≤ r) :
    absDudleyEntropyIntegral (2 * r) (Metric.closedBall x₀ r) ≤
      2 * r * √(2 * Real.log 2 * ((d : ℝ) + 1)) := by
  rcases hr.eq_or_lt with rfl | hr_pos
  · simp [absDudleyEntropyIntegral_of_nonpos]
  let rnn : ℝ≥0 := ⟨r, hr⟩
  obtain ⟨hf_int, hf_le⟩ := integrableOn_sqrt_log_one_add_two_mul_div hr_pos
  have hpt : ∀ ε ∈ Set.Ioc 0 (2 * r),
      √(Real.log (2 * ((Metric.coveringNumber (Real.toNNReal ε)
        (Metric.closedBall x₀ r)).toNat : ℝ))) ≤
        √((d : ℝ) + 1) * √(Real.log (1 + 2 * r / ε)) := fun ε hε ↦ by
    have hε_pos : 0 < Real.toNNReal ε := Real.toNNReal_pos.mpr hε.1
    have hpos : 0 < (Metric.coveringNumber (Real.toNNReal ε) (Metric.closedBall x₀ r)).toNat :=
      ENat.toNat_pos (Metric.coveringNumber_pos_iff.mpr ⟨x₀, Metric.mem_closedBall_self hr⟩).ne'
        (coveringNumber_closedBall_euclidean_ne_top x₀ rnn hε_pos)
    have hcov := coveringNumber_closedBall_euclidean_le x₀ rnn hε_pos
    rw [show (rnn : ℝ) = r from rfl, Real.coe_toNNReal _ hε.1.le] at hcov
    have hge2 : 2 ≤ 1 + 2 * r / ε := by
      have : 1 ≤ 2 * r / ε := (one_le_div hε.1).mpr hε.2; linarith
    have h2mul : 2 * ((Metric.coveringNumber (Real.toNNReal ε)
        (Metric.closedBall x₀ r)).toNat : ℝ) ≤ (1 + 2 * r / ε) ^ (d + 1) :=
      (mul_le_mul_of_nonneg_left hcov zero_le_two).trans
        ((mul_le_mul_of_nonneg_right hge2 (by positivity)).trans_eq (pow_succ' _ d).symm)
    have hlog := Real.log_le_log (mul_pos zero_lt_two (Nat.cast_pos.mpr hpos)) h2mul
    rw [Real.log_pow, Nat.cast_add, Nat.cast_one] at hlog
    rw [← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt hlog
  have hanti : AntitoneOn (fun ε : ℝ ↦ √(Real.log (2 *
      ((Metric.coveringNumber (Real.toNNReal ε) (Metric.closedBall x₀ r)).toNat : ℝ))))
      (Set.Ioc 0 (2 * r)) := fun a ha b hb hab ↦ by
    have ha_pos : 0 < Real.toNNReal a := Real.toNNReal_pos.mpr ha.1
    have hb_pos : 0 < Real.toNNReal b := Real.toNNReal_pos.mpr hb.1
    have hpos_b : 0 < (Metric.coveringNumber (Real.toNNReal b) (Metric.closedBall x₀ r)).toNat :=
      ENat.toNat_pos (Metric.coveringNumber_pos_iff.mpr ⟨x₀, Metric.mem_closedBall_self hr⟩).ne'
        (coveringNumber_closedBall_euclidean_ne_top x₀ rnn hb_pos)
    refine Real.sqrt_le_sqrt (Real.log_le_log (mul_pos zero_lt_two (Nat.cast_pos.mpr hpos_b)) ?_)
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (ENat.toNat_le_toNat
      (Metric.coveringNumber_anti (Real.toNNReal_le_toNNReal hab))
      (coveringNumber_closedBall_euclidean_ne_top x₀ rnn ha_pos))) zero_le_two
  have hint_cov : IntegrableOn (fun ε : ℝ ↦ √(Real.log (2 *
      ((Metric.coveringNumber (Real.toNNReal ε) (Metric.closedBall x₀ r)).toNat : ℝ))))
      (Set.Ioc 0 (2 * r)) :=
    (hf_int.const_mul √((d : ℝ) + 1)).mono'
      (aestronglyMeasurable_antitoneOn_Ioc hanti fun _ _ ↦ Real.sqrt_nonneg _)
      ((ae_restrict_mem measurableSet_Ioc).mono fun ε hε ↦ by
        rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]; exact hpt ε hε)
  rw [absDudleyEntropyIntegral_def]
  calc ∫ ε in Set.Ioc 0 (2 * r), √(Real.log (2 *
        ((Metric.coveringNumber (Real.toNNReal ε) (Metric.closedBall x₀ r)).toNat : ℝ)))
      ≤ ∫ ε in Set.Ioc 0 (2 * r), √((d : ℝ) + 1) * √(Real.log (1 + 2 * r / ε)) :=
          setIntegral_mono_on hint_cov (hf_int.const_mul _) measurableSet_Ioc hpt
    _ = √((d : ℝ) + 1) * ∫ ε in Set.Ioc 0 (2 * r), √(Real.log (1 + 2 * r / ε)) :=
          integral_const_mul _ _
    _ ≤ √((d : ℝ) + 1) * (2 * r * √(2 * Real.log 2)) :=
          mul_le_mul_of_nonneg_left hf_le (Real.sqrt_nonneg _)
    _ = 2 * r * √(2 * Real.log 2 * ((d : ℝ) + 1)) := by
          rw [mul_left_comm, ← Real.sqrt_mul (by positivity), mul_comm ((d : ℝ) + 1)]

/-- **Volumetric Dudley entropy integral lower bound for Euclidean closed balls**: for
`x₀ : EuclideanSpace ℝ (Fin d)` and `r ≥ 0`,
`(r / 2) * √(Real.log 2 * d) ≤ dudleyEntropyIntegral (2 * r) (Metric.closedBall x₀ r)`. -/
theorem dudleyEntropyIntegral_closedBall_euclidean_ge {d : ℕ}
    (x₀ : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 ≤ r) :
    (r / 2) * √(Real.log 2 * d) ≤
      dudleyEntropyIntegral (2 * r) (Metric.closedBall x₀ r) := by
  rcases hr.eq_or_lt with rfl | hr_pos
  · simp [dudleyEntropyIntegral_of_nonpos]
  let rnn : ℝ≥0 := ⟨r, hr⟩
  have hint_cov := integrableOn_dudleyEntropyIntegrand_closedBall x₀ hr_pos
  have hsub : Set.Ioc 0 (r / 2) ⊆ Set.Ioc 0 (2 * r) :=
    Set.Ioc_subset_Ioc_right (by linarith)
  have hlo : ∀ ε ∈ Set.Ioc 0 (r / 2), √(Real.log 2 * d) ≤ √(Real.log
      ((Metric.coveringNumber (Real.toNNReal ε) (Metric.closedBall x₀ r)).toNat : ℝ)) := by
    intro ε hε
    have hε_pos : 0 < Real.toNNReal ε := Real.toNNReal_pos.mpr hε.1
    have hge := coveringNumber_closedBall_euclidean_ge x₀ rnn hε_pos
    rw [show (rnn : ℝ) = r from rfl, Real.coe_toNNReal _ hε.1.le] at hge
    have h2_le : (2 : ℝ) ≤ r / ε := (le_div_iff₀ hε.1).mpr (by linarith [hε.2])
    have hpow : (2 : ℝ) ^ d ≤ (r / ε) ^ d := pow_le_pow_left₀ zero_le_two h2_le d
    have hlog := Real.log_le_log (pow_pos zero_lt_two d) (hpow.trans hge)
    rw [Real.log_pow] at hlog
    exact Real.sqrt_le_sqrt (by linarith)
  have hconst : (r / 2) * √(Real.log 2 * d) = ∫ _ in Set.Ioc 0 (r / 2), √(Real.log 2 * d) := by
    rw [setIntegral_const, Real.volume_real_Ioc_of_le (by positivity), sub_zero, smul_eq_mul]
  rw [dudleyEntropyIntegral_def, hconst]
  calc ∫ _ in Set.Ioc 0 (r / 2), √(Real.log 2 * d)
      ≤ ∫ ε in Set.Ioc 0 (r / 2), √(Real.log
          ((Metric.coveringNumber (Real.toNNReal ε) (Metric.closedBall x₀ r)).toNat : ℝ)) :=
          setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
            (hint_cov.mono_set hsub) measurableSet_Ioc hlo
    _ ≤ ∫ ε in Set.Ioc 0 (2 * r), √(Real.log
          ((Metric.coveringNumber (Real.toNNReal ε) (Metric.closedBall x₀ r)).toNat : ℝ)) :=
          setIntegral_mono_set hint_cov (ae_of_all _ fun _ ↦ Real.sqrt_nonneg _)
            hsub.eventuallySubset

end EuclideanCoveringAndDudley

section LinearBallRademacherAndPAC

/-- The class of linear predictors `z ↦ ⟪θ, z⟫` on `EuclideanSpace ℝ (Fin d)` parameterized by
`θ ∈ Metric.closedBall 0 R`. -/
def linBall (d : ℕ) (R : ℝ) : Set (EuclideanSpace ℝ (Fin d) → ℝ) :=
  {f | ∃ θ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R, f = fun z ↦ ⟪θ, z⟫}

/-- Definitional expansion of `linBall`. -/
lemma linBall_def (d : ℕ) (R : ℝ) :
    linBall d R =
      {f | ∃ θ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R, f = fun z ↦ ⟪θ, z⟫} :=
  (rfl)

/-- Membership characterization for `linBall`. -/
@[simp, grind =] theorem mem_linBall_iff {d : ℕ} {R : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ} :
    f ∈ linBall d R ↔
      ∃ θ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R, f = fun z ↦ ⟪θ, z⟫ :=
  Iff.rfl

/-- Whenever `0 ≤ R`, the zero functional lies in `linBall d R`. -/
theorem zero_mem_linBall {d : ℕ} {R : ℝ} (hR : 0 ≤ R) :
    (0 : EuclideanSpace ℝ (Fin d) → ℝ) ∈ linBall d R :=
  ⟨0, Metric.mem_closedBall_self hR, by ext z; simp⟩

/-- `linBall d R` is symmetric under pointwise negation: `(-·) '' linBall d R = linBall d R`. -/
theorem linBall_neg_eq (d : ℕ) (R : ℝ) : (-·) '' linBall d R = linBall d R := by
  ext f; simp only [Set.mem_image, mem_linBall_iff]
  constructor
  · rintro ⟨_, ⟨θ, hθ, rfl⟩, rfl⟩
    refine ⟨-θ, by simpa using hθ, ?_⟩; ext z; simp [inner_neg_left]
  · rintro ⟨θ, hθ, rfl⟩
    refine ⟨fun z ↦ ⟪-θ, z⟫, ⟨-θ, by simpa using hθ, rfl⟩, ?_⟩; ext z; simp [inner_neg_left]

/-- Every `linBall d R` admits a countable pointwise-dense subclass. -/
theorem hasCountablePointwiseDense_linBall (d : ℕ) (R : ℝ) :
    HasCountablePointwiseDense (linBall d R) := by
  have heq : linBall d R = (fun (θ : EuclideanSpace ℝ (Fin d)) (z : EuclideanSpace ℝ (Fin d)) ↦
      ⟪θ, z⟫) '' Metric.closedBall 0 R := by ext f; simp [eq_comm]
  rw [heq]
  exact hasCountablePointwiseDense_image_of_continuous _ _
    fun z ↦ continuous_id.inner continuous_const

/-- Uniform covering number bound for `linBall d R` on `Metric.closedBall 0 B`:
`supCoveringNumber (closedBall 0 B) ε (linBall d R) ≤ (1 + 2 * B * R / ε) ^ d`. -/
theorem supCoveringNumber_linBall_le (d : ℕ) {R B ε : ℝ} (hR : 0 ≤ R) (hB : 0 < B)
    (hε : 0 < ε) :
    supCoveringNumber (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) B) ε (linBall d R) ≤
      ENNReal.ofReal ((1 + 2 * B * R / ε) ^ d) := by
  classical
  let δ : ℝ≥0 := Real.toNNReal (ε / B)
  have hδ_pos : 0 < δ := Real.toNNReal_pos.mpr (div_pos hε hB)
  let rnn : ℝ≥0 := ⟨R, hR⟩
  obtain ⟨N, _, hN_cov, hN_card⟩ := TauCeti.exists_finset_isCover_of_subset_closedBall
    hδ_pos.ne' (Set.Subset.rfl : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) rnn ⊆
      Metric.closedBall 0 rnn)
  rw [finrank_euclideanSpace_fin] at hN_card
  let 𝒩 : Finset (EuclideanSpace ℝ (Fin d) → ℝ) := N.image fun θ z ↦ ⟪θ, z⟫
  have hnet : IsSupNet (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) B) ε (linBall d R) 𝒩 := by
    intro f hf
    obtain ⟨θ, hθ, rfl⟩ := mem_linBall_iff.mp hf
    obtain ⟨θ', hθ'N, hdist⟩ := Set.mem_iUnion₂.mp
      (hN_cov.subset_iUnion_closedBall (hθ : θ ∈ Metric.closedBall 0 rnn))
    refine ⟨fun z ↦ ⟪θ', z⟫, Finset.mem_image_of_mem _ hθ'N, fun z hz ↦ ?_⟩
    have hdist' : ‖θ - θ'‖ ≤ ε / B := by
      have h1 := Metric.mem_closedBall.mp hdist
      rwa [dist_eq_norm, Real.coe_toNNReal _ (div_nonneg hε.le hB.le)] at h1
    have hz' : ‖z‖ ≤ B := by simpa [dist_zero_right] using Metric.mem_closedBall.mp hz
    rw [show ⟪θ, z⟫ - ⟪θ', z⟫ = ⟪θ - θ', z⟫ by rw [inner_sub_left]]
    calc |⟪θ - θ', z⟫| ≤ ‖θ - θ'‖ * ‖z‖ := abs_real_inner_le_norm _ _
      _ ≤ (ε / B) * B := mul_le_mul hdist' hz' (norm_nonneg z) (div_nonneg hε.le hB.le)
      _ = ε := div_mul_cancel₀ ε hB.ne'
  have hcard_le : (𝒩.card : ℝ) ≤ (1 + 2 * B * R / ε) ^ d := by
    refine (Nat.cast_le.mpr Finset.card_image_le).trans (hN_card.trans_eq ?_)
    rw [show (rnn : ℝ) = R from rfl, show (δ : ℝ) = ε / B from
      Real.coe_toNNReal _ (div_nonneg hε.le hB.le),
      show 2 * R / (ε / B) = 2 * B * R / ε by field_simp [hB.ne', hε.ne']]
  calc (supCoveringNumber (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) B) ε
        (linBall d R) : ℝ≥0∞)
      ≤ ((𝒩.card : ℕ∞) : ℝ≥0∞) := ENat.toENNReal_le.mpr hnet.supCoveringNumber_le_card
    _ = ENNReal.ofReal (𝒩.card : ℝ) := by rw [ENat.toENNReal_coe, ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal ((1 + 2 * B * R / ε) ^ d) := ENNReal.ofReal_le_ofReal hcard_le

/-- **Dudley-chaining Rademacher complexity bound for `linBall d R`**: for any sample
`x : Fin n → EuclideanSpace ℝ (Fin d)` lying in `Metric.closedBall 0 B` (`0 < n`),
`absEmpiricalRademacherComplexity (linBall d R) x ≤ 24 * B * R * √(2 * Real.log 2 * d / n)`. -/
theorem rademacher_closedBall_linear_le {d n : ℕ} (hn : 0 < n) {R B : ℝ} (hR : 0 ≤ R)
    (hB : 0 ≤ B) {x : Fin n → EuclideanSpace ℝ (Fin d)}
    (hx : ∀ i, x i ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) B) :
    absEmpiricalRademacherComplexity (linBall d R) x ≤
      24 * B * R * √(2 * Real.log 2 * d / n) := by
  rcases eq_or_lt_of_le hR with rfl | hR_pos
  · have hrad0 : absEmpiricalRademacherComplexity (linBall d 0) x = 0 :=
      le_antisymm (absEmpiricalRademacherComplexity_le_of_bdd le_rfl fun f hf _ ↦ by
        obtain ⟨θ, hθ, rfl⟩ := mem_linBall_iff.mp hf
        simp [show θ = 0 by simpa using hθ]) (absEmpiricalRademacherComplexity_nonneg _ _)
    simp [hrad0]
  rcases eq_or_lt_of_le hB with rfl | hB_pos
  · have hrad0 : absEmpiricalRademacherComplexity (linBall d R) x = 0 :=
      le_antisymm (absEmpiricalRademacherComplexity_le_of_bdd le_rfl fun f hf i ↦ by
        obtain ⟨_, _, rfl⟩ := mem_linBall_iff.mp hf
        simp [show x i = 0 by simpa using hx i]) (absEmpiricalRademacherComplexity_nonneg _ _)
    simp [hrad0]
  let M : ℝ := B * R
  have hM_pos : 0 < M := mul_pos hB_pos hR_pos
  have hbdd : ∀ f ∈ linBall d R, ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) B,
      |f y| ≤ M := fun f hf y hy ↦ by
    obtain ⟨θ, hθ, rfl⟩ := mem_linBall_iff.mp hf
    have hθn : ‖θ‖ ≤ R := by simpa [dist_zero_right] using Metric.mem_closedBall.mp hθ
    have hyn : ‖y‖ ≤ B := by simpa [dist_zero_right] using Metric.mem_closedBall.mp hy
    exact (abs_real_inner_le_norm _ _).trans ((mul_le_mul hθn hyn (norm_nonneg y) hR).trans_eq
      (mul_comm R B))
  let N : ℝ → ℝ := fun ε ↦ (1 + 2 * M / ε) ^ d
  obtain ⟨hf_int, hf_le⟩ := integrableOn_sqrt_log_one_add_two_mul_div hM_pos
  have heq : (fun ε : ℝ ↦ √(Real.log (N ε))) =
      fun ε ↦ √(d : ℝ) * √(Real.log (1 + 2 * M / ε)) := by
    ext ε; rw [← Real.sqrt_mul (Nat.cast_nonneg d), Real.log_pow]
  have hint_full : IntegrableOn (fun ε ↦ √(Real.log (N ε))) (Set.Ioc 0 M) := by
    rw [heq]
    exact IntegrableOn.mono_set (hf_int.const_mul √(d : ℝ))
      (Set.Ioc_subset_Ioc_right (by linarith))
  have hint : ∀ t ∈ Set.Icc 0 M,
      IntervalIntegrable (fun ε ↦ √(Real.log (N ε))) volume t M := fun t ht ↦
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hM_pos.le).mpr hint_full).mono_set
      (by rw [Set.uIcc_of_le ht.2, Set.uIcc_of_le hM_pos.le]; exact Set.Icc_subset_Icc ht.1 le_rfl)
  have hdud := absEmpiricalRademacherComplexity_le_dudley_truncated_of_neg_eq hn hx
    (linBall_neg_eq d R) ⟨0, zero_mem_linBall hR⟩ (hasCountablePointwiseDense_linBall d R)
    hM_pos hbdd (N := N)
    (fun _ _ ha hab _ ↦ by
      have hb := ha.trans_le hab
      exact pow_le_pow_left₀ (by positivity)
        (add_le_add le_rfl (div_le_div_of_nonneg_left (by positivity) ha hab)) d)
    (fun ε hε ↦ one_le_pow₀
      (by have : 0 ≤ 2 * M / ε := div_nonneg (by positivity) hε.1.le; linarith))
    (fun ε hε ↦ (supCoveringNumber_linBall_le d hR hB_pos hε.1).trans_eq
      (by dsimp only [N, M]; rw [mul_assoc]))
    le_rfl hM_pos.le hint
  rw [mul_zero, zero_add, intervalIntegral.integral_of_le hM_pos.le] at hdud
  have hint_le : ∫ ε in Set.Ioc 0 M, √(Real.log (N ε)) ≤ 2 * M * √(2 * Real.log 2 * d) := by
    calc ∫ ε in Set.Ioc 0 M, √(Real.log (N ε))
        ≤ ∫ ε in Set.Ioc 0 (2 * M), √(d : ℝ) * √(Real.log (1 + 2 * M / ε)) := by
            rw [heq]
            exact setIntegral_mono_set (hf_int.const_mul _)
              (ae_of_all _ fun _ ↦ mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
              (Set.Ioc_subset_Ioc_right (by linarith)).eventuallySubset
      _ = √(d : ℝ) * ∫ ε in Set.Ioc 0 (2 * M), √(Real.log (1 + 2 * M / ε)) :=
            integral_const_mul _ _
      _ ≤ √(d : ℝ) * (2 * M * √(2 * Real.log 2)) :=
            mul_le_mul_of_nonneg_left hf_le (Real.sqrt_nonneg _)
      _ = 2 * M * √(2 * Real.log 2 * d) := by
            rw [mul_left_comm, ← Real.sqrt_mul (by positivity), mul_comm (d : ℝ)]
  calc absEmpiricalRademacherComplexity (linBall d R) x
      ≤ (12 / √(n : ℝ)) * ∫ ε in Set.Ioc 0 M, √(Real.log (N ε)) := hdud
    _ ≤ (12 / √(n : ℝ)) * (2 * M * √(2 * Real.log 2 * d)) :=
          mul_le_mul_of_nonneg_left hint_le (by positivity)
    _ = 24 * B * R * √(2 * Real.log 2 * d / n) := by
          rw [Real.sqrt_div (by positivity)]; dsimp only [M]; ring

/-- **Dudley--Rademacher PAC generalization bound for linear classes on Euclidean balls**:
for any Borel probability measure `P` supported on `Metric.closedBall 0 B` (`0 ≤ R`, `0 ≤ B`),
sample size `n > 0`, and `0 < δ ≤ 1`, with `P^n`-probability at least `1 - δ` the uniform
empirical discrepancy over `linBall d R` is at most
`B * R * (48 * √(2 * Real.log 2 * d / n) + 4 * √(2 * Real.log (4 / δ) / n))`. -/
theorem pac_generalization_dudley_closedBall {d n : ℕ}
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P]
    {R B : ℝ} (hR : 0 ≤ R) (hB : 0 ≤ B)
    (hsupp : P (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) B)ᶜ = 0)
    (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    1 - δ ≤ (Measure.pi fun _ : Fin n ↦ P).real
      {x : Fin n → EuclideanSpace ℝ (Fin d) |
        empiricalSupDiscrepancy P (linBall d R) x ≤
          B * R * (48 * √(2 * Real.log 2 * d / n) + 4 * √(2 * Real.log (4 / δ) / n))} := by
  classical
  let Ω : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 B
  let cut : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ) :=
    fun f z ↦ if z ∈ Ω then f z else 0
  let 𝒢 : Set (EuclideanSpace ℝ (Fin d) → ℝ) := cut '' linBall d R
  let μ : Measure (Fin n → EuclideanSpace ℝ (Fin d)) := Measure.pi fun _ : Fin n ↦ P
  have hcut_neg : ∀ f, cut (-f) = -cut f := fun f ↦ by
    ext z; by_cases hz : z ∈ Ω <;> simp [cut, hz]
  have hsym : (-·) '' 𝒢 = 𝒢 := by
    ext g; simp only [𝒢, Set.mem_image]
    constructor
    · rintro ⟨_, ⟨f, hf, rfl⟩, rfl⟩
      exact ⟨-f, (linBall_neg_eq d R) ▸ Set.mem_image_of_mem _ hf, hcut_neg f⟩
    · rintro ⟨f, hf, rfl⟩
      exact ⟨cut (-f), ⟨-f, (linBall_neg_eq d R) ▸ Set.mem_image_of_mem _ hf, rfl⟩,
        by rw [hcut_neg, neg_neg]⟩
  have hsep : HasCountablePointwiseDense 𝒢 := by
    obtain ⟨ℱ₀, hsub, hcnt, hlim⟩ := hasCountablePointwiseDense_linBall d R
    refine ⟨cut '' ℱ₀, Set.image_mono hsub, hcnt.image cut, ?_⟩
    rintro _ ⟨f, hf, rfl⟩
    obtain ⟨u, hu, htu⟩ := hlim f hf
    refine ⟨fun k ↦ cut (u k), fun k ↦ Set.mem_image_of_mem cut (hu k), fun z ↦ ?_⟩
    by_cases hz : z ∈ Ω
    · simp only [cut, hz, ↓reduceIte]; exact htu z
    · simp only [cut, hz, ↓reduceIte]; exact tendsto_const_nhds
  have hmeas : ∀ g ∈ 𝒢, Measurable g := by
    rintro _ ⟨f, hf, rfl⟩
    obtain ⟨θ, _, rfl⟩ := mem_linBall_iff.mp hf
    exact Measurable.ite measurableSet_closedBall
      (continuous_const.inner continuous_id).measurable measurable_const
  have hbdd : ∀ g ∈ 𝒢, ∀ z, |g z| ≤ B * R := by
    rintro _ ⟨f, hf, rfl⟩ z
    obtain ⟨θ, hθ, rfl⟩ := mem_linBall_iff.mp hf
    by_cases hz : z ∈ Ω
    · simp only [cut, hz, ↓reduceIte]
      have hθn : ‖θ‖ ≤ R := by simpa [dist_zero_right] using Metric.mem_closedBall.mp hθ
      have hzn : ‖z‖ ≤ B := by simpa [dist_zero_right] using Metric.mem_closedBall.mp hz
      exact (abs_real_inner_le_norm _ _).trans ((mul_le_mul hθn hzn (norm_nonneg z) hR).trans_eq
        (mul_comm R B))
    · simp only [cut, hz, ↓reduceIte, abs_zero]; exact mul_nonneg hB hR
  have hpac := measureReal_empiricalSupDiscrepancy_le_pac_ge_of_neg_eq P hn hsym hsep hmeas
    (mul_nonneg hB hR) hbdd hδ hδ1
  let E : Set (Fin n → EuclideanSpace ℝ (Fin d)) := {x | ∀ i, x i ∈ Ω}
  have hE_null : μ Eᶜ = 0 := by
    have hsub : Eᶜ ⊆ ⋃ i : Fin n, {x : Fin n → EuclideanSpace ℝ (Fin d) | x i ∈ Ωᶜ} := by
      intro x hx; simp only [Set.mem_compl_iff, E, Set.mem_ofPred_eq, not_forall] at hx
      exact Set.mem_iUnion.mpr hx
    refine measure_mono_null hsub (measure_iUnion_null fun i ↦ ?_)
    have hmap : μ.map (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦ x i) = P :=
      (measurePreserving_eval (fun _ : Fin n ↦ P) i).map_eq
    rw [show {x : Fin n → EuclideanSpace ℝ (Fin d) | x i ∈ Ωᶜ} = (fun x ↦ x i) ⁻¹' Ωᶜ from rfl,
      ← Measure.map_apply (measurable_pi_apply i) measurableSet_closedBall.compl, hmap, hsupp]
  have hae_E : ∀ᵐ x ∂μ, x ∈ E := ae_iff.mpr hE_null
  have hint_eq : ∀ f ∈ linBall d R, ∫ z, cut f z ∂P = ∫ z, f z ∂P := fun f _ ↦
    integral_congr_ae ((ae_iff.mpr hsupp).mono fun z hz ↦ by dsimp only [cut]; rw [ite_eq_left hz])
  have hdisc_eq : ∀ x ∈ E,
      empiricalSupDiscrepancy P 𝒢 x = empiricalSupDiscrepancy P (linBall d R) x :=
    fun x hx ↦ by
      simp only [empiricalSupDiscrepancy_def]; congr 1
      ext y; simp only [𝒢, Set.mem_image]
      have hemp : ∀ f, empiricalExpectation x (cut f) = empiricalExpectation x f := fun f ↦ by
        simp only [empiricalExpectation_def]; congr 1
        exact Finset.sum_congr rfl fun i _ ↦ by simp [cut, hx i]
      exact ⟨by rintro ⟨_, ⟨f, hf, rfl⟩, rfl⟩; exact ⟨f, hf, by rw [hemp, hint_eq f hf]⟩,
        by rintro ⟨f, hf, rfl⟩; exact ⟨cut f, ⟨f, hf, rfl⟩, by rw [hemp, hint_eq f hf]⟩⟩
  have hrad_le : populationRademacherComplexity (Fin n) P 𝒢 ≤
      24 * B * R * √(2 * Real.log 2 * d / n) := by
    obtain ⟨𝒢₀, h𝒢₀_sub, h𝒢₀_cnt, h𝒢₀_lim⟩ := hsep
    rw [populationRademacherComplexity_eq_of_pointwiseDense P (Fin n) h𝒢₀_sub hbdd h𝒢₀_lim,
      populationRademacherComplexity_def]
    have hint_rad : Integrable (empiricalRademacherComplexity 𝒢₀ : (Fin n → _) → ℝ) μ :=
      integrable_empiricalRademacherComplexity_of_bdd P h𝒢₀_cnt (fun g hg ↦ hmeas g (h𝒢₀_sub hg))
        (mul_nonneg hB hR) (fun g hg ↦ hbdd g (h𝒢₀_sub hg))
    have hae_rad : ∀ᵐ x ∂μ,
        empiricalRademacherComplexity 𝒢₀ x ≤ 24 * B * R * √(2 * Real.log 2 * d / n) :=
      hae_E.mono fun x hx ↦ by
        rw [← empiricalRademacherComplexity_eq_of_pointwiseDense h𝒢₀_sub hbdd h𝒢₀_lim x]
        have hreq : empiricalRademacherComplexity 𝒢 x =
            empiricalRademacherComplexity (linBall d R) x := by
          rw [empiricalRademacherComplexity_eq_rademacherComplexity,
            empiricalRademacherComplexity_eq_rademacherComplexity]
          congr 1; ext v; simp only [𝒢, Set.mem_image]
          exact ⟨by rintro ⟨_, ⟨f, hf, rfl⟩, rfl⟩
                    exact ⟨f, hf, funext fun i ↦ by simp [cut, hx i]⟩,
            by rintro ⟨f, hf, rfl⟩; exact ⟨cut f, ⟨f, hf, rfl⟩, funext fun i ↦ by simp [cut, hx i]⟩⟩
        rw [hreq]
        exact (empiricalRademacherComplexity_le_absEmpiricalRademacherComplexity
          ⟨B * R, fun f hf i ↦ by simpa [cut, hx i] using hbdd _ ⟨f, hf, rfl⟩ (x i)⟩).trans
          (rademacher_closedBall_linear_le hn hR hB hx)
    exact (integral_mono_ae hint_rad (integrable_const _) hae_rad).trans_eq
      (by simp [probReal_univ])
  let A : Set (Fin n → EuclideanSpace ℝ (Fin d)) :=
    {x | empiricalSupDiscrepancy P 𝒢 x ≤
      2 * populationRademacherComplexity (Fin n) P 𝒢 + 4 * (B * R) * √(2 * Real.log (4 / δ) / n)}
  have hsub : A ∩ E ⊆ {x : Fin n → EuclideanSpace ℝ (Fin d) |
      empiricalSupDiscrepancy P (linBall d R) x ≤
        B * R * (48 * √(2 * Real.log 2 * d / n) + 4 * √(2 * Real.log (4 / δ) / n))} := by
    intro x ⟨hxA, hxE⟩
    have h1 : empiricalSupDiscrepancy P 𝒢 x ≤
        2 * populationRademacherComplexity (Fin n) P 𝒢 +
          4 * (B * R) * √(2 * Real.log (4 / δ) / n) := hxA
    rw [hdisc_eq x hxE] at h1
    calc empiricalSupDiscrepancy P (linBall d R) x
        ≤ 2 * populationRademacherComplexity (Fin n) P 𝒢 +
            4 * (B * R) * √(2 * Real.log (4 / δ) / n) := h1
      _ ≤ 2 * (24 * B * R * √(2 * Real.log 2 * d / n)) +
            4 * (B * R) * √(2 * Real.log (4 / δ) / n) := by linarith [hrad_le]
      _ = B * R * (48 * √(2 * Real.log 2 * d / n) + 4 * √(2 * Real.log (4 / δ) / n)) := by ring
  have hμA : μ.real A ≤ μ.real (A ∩ E) := by
    have hsubA : A ⊆ (A ∩ E) ∪ Eᶜ := fun x hx ↦
      (em (x ∈ E)).elim (fun h ↦ Or.inl ⟨hx, h⟩) Or.inr
    have hE0 : μ.real Eᶜ = 0 := by rw [measureReal_def, hE_null, ENNReal.toReal_zero]
    linarith [measureReal_mono (μ := μ) hsubA (measure_ne_top μ _),
      measureReal_union_le (μ := μ) (A ∩ E) Eᶜ]
  exact hpac.trans (hμA.trans (measureReal_mono (μ := μ) hsub (measure_ne_top μ _)))

end LinearBallRademacherAndPAC

end ProbabilityTheory
