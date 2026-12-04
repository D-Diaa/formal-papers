module

public import PaperLib.Probability.EmpiricalProcess.ExpPowerOrlicz
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup

/-!
# Sub-Gaussian Probability Measures, Linear-Growth Pushforwards, and Weak Limits

Sub-Gaussian probability measures on seminormed additive commutative groups `(E, ‖·‖)` via
`eLuxemburgNorm (expPowerYoung 2) id μ`: threshold equivalences, second-moment bounds
(`TauCeti.HasFiniteMoment 2 μ`), linear-growth pushforwards (`‖T x‖ ≤ C * (1 + ‖x‖)`),
Portmanteau lower semicontinuity in `ProbabilityMeasure E`, and concrete witnesses.

## Main declarations

* `IsSubgaussianMeasure`, `isSubgaussianMeasure_def`, `isSubgaussianMeasure_iff`,
  `IsSubgaussianMeasure.eLuxemburgNorm_ne_top`, `IsSubgaussianMeasure.eLuxemburgNorm_lt_top`,
  `lintegral_exp_div_sq_le_two_iff_eLuxemburgNorm_le`, `orliczPsiNorm_two_id_eq_sInf_exp_le_two`,
  `isSubgaussianMeasure_iff_exists_lintegral_exp_le_two`, `lintegral_exp_div_sq_le_two_of_le`,
  `lintegral_exp_div_sq_le_two_of_lt`, `hasFiniteMoment_two_of_isSubgaussianMeasure`,
  `IsSubgaussianMeasure.hasFiniteMoment_two`, `integral_norm_sq_le_two_mul_orliczPsiNorm_sq`,
  `isSubgaussianMeasure_map_of_linearGrowth`, `orliczPsiNorm_two_map_le_of_linearGrowth`,
  `lintegral_exp_div_sq_le_of_tendsto`, `isSubgaussianMeasure_of_tendsto`,
  `orliczPsiNorm_two_le_of_tendsto`, `isSubgaussianMeasure_of_tendsto_le`,
  `isSubgaussianMeasure_of_bounded_support`, `orliczPsiNorm_two_id_le_of_bounded_support`,
  `isSubgaussianMeasure_dirac`, `exists_nontrivial_isSubgaussianMeasure`,
  `exists_isProbabilityMeasure_not_isSubgaussianMeasure`.

## Source correspondence (`SubgaussianPushforward.tex`)
`\label{def:subg-pushf-measure}`, `\label{thm:subg-pushf-threshold}`,
`\label{prop:subg-pushf-moments}`, `\label{thm:subg-pushf-linear-growth}`,
`\label{thm:subg-pushf-portmanteau}`, `\label{prop:subg-pushf-witnesses}`.
-/

public section
noncomputable section

open Filter MeasureTheory Real Set
open scoped BoundedContinuousFunction ENNReal NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### 1. Sub-Gaussian Measure Predicate and Exponential-Integral Thresholds -/

section PredicateAndThreshold

variable {E : Type*} [SeminormedAddCommGroup E] [MeasurableSpace E]

/-- A measure `μ` on a seminormed additive group `E` is *sub-Gaussian* if the identity map
has finite $\psi_2$-Luxemburg norm `eLuxemburgNorm (expPowerYoung 2) id μ ≠ ∞`. -/
def IsSubgaussianMeasure (μ : Measure E) : Prop :=
  MeasureTheory.eLuxemburgNorm (expPowerYoung 2) id μ ≠ ∞

/-- Definitional expansion of `ProbabilityTheory.IsSubgaussianMeasure`. -/
theorem isSubgaussianMeasure_def (μ : Measure E) :
    IsSubgaussianMeasure μ = (MeasureTheory.eLuxemburgNorm (expPowerYoung 2) id μ ≠ ∞) := (rfl)

/-- Simp/grind characterization of `ProbabilityTheory.IsSubgaussianMeasure`. -/
@[simp, grind =]
theorem isSubgaussianMeasure_iff (μ : Measure E) :
    IsSubgaussianMeasure μ ↔ MeasureTheory.eLuxemburgNorm (expPowerYoung 2) id μ ≠ ∞ := Iff.rfl

/-- A sub-Gaussian measure has non-infinite $\psi_2$-Luxemburg norm. -/
theorem IsSubgaussianMeasure.eLuxemburgNorm_ne_top {μ : Measure E} (hμ : IsSubgaussianMeasure μ) :
    MeasureTheory.eLuxemburgNorm (expPowerYoung 2) id μ ≠ ∞ := hμ

/-- A sub-Gaussian measure has strictly finite $\psi_2$-Luxemburg norm (`< ∞`). -/
theorem IsSubgaussianMeasure.eLuxemburgNorm_lt_top {μ : Measure E} (hμ : IsSubgaussianMeasure μ) :
    MeasureTheory.eLuxemburgNorm (expPowerYoung 2) id μ < ∞ :=
  lt_top_iff_ne_top.2 hμ.eLuxemburgNorm_ne_top

private lemma lintegral_expPowerYoung_two_le_one_iff (μ : Measure E) [IsProbabilityMeasure μ]
    {c : ℝ} (hc : 0 < c) :
    ∫⁻ x : E, expPowerYoung 2 (‖x‖₊ / Real.toNNReal c) ∂μ ≤ 1 ↔
      ∫⁻ x : E, ENNReal.ofReal (Real.exp (‖x‖ ^ 2 / c ^ 2)) ∂μ ≤ 2 := by
  have hadd : (∫⁻ x : E, expPowerYoung 2 (‖x‖₊ / Real.toNNReal c) ∂μ) + 1 =
      ∫⁻ x : E, ENNReal.ofReal (Real.exp (‖x‖ ^ 2 / c ^ 2)) ∂μ := by
    rw [show (1 : ℝ≥0∞) = ∫⁻ _ : E, (1 : ℝ≥0∞) ∂μ by simp,
      ← lintegral_add_right _ measurable_const]
    refine lintegral_congr fun x ↦ ?_
    rw [expPowerYoung_apply, NNReal.coe_div, coe_nnNorm, Real.coe_toNNReal c hc.le,
      Real.rpow_two, div_pow, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add (sub_nonneg.2 (Real.one_le_exp (by positivity))) zero_le_one,
      sub_add_cancel]
  rw [← hadd, show (2 : ℝ≥0∞) = 1 + 1 from one_add_one_eq_two.symm]
  exact (ENNReal.add_le_add_iff_right ENNReal.one_ne_top).symm

private lemma lintegral_exp_div_sq_mono_scale (μ : Measure E) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫⁻ x : E, ENNReal.ofReal (Real.exp (‖x‖ ^ 2 / b ^ 2)) ∂μ ≤
      ∫⁻ x : E, ENNReal.ofReal (Real.exp (‖x‖ ^ 2 / a ^ 2)) ∂μ :=
  lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2
    (div_le_div_of_nonneg_left (sq_nonneg ‖x‖) (sq_pos_of_pos ha) (pow_le_pow_left₀ ha.le hab 2)))

/-- Exact threshold characterization of the $\psi_2$-Luxemburg bound on a probability space
with `[OpensMeasurableSpace E]`. -/
theorem lintegral_exp_div_sq_le_two_iff_eLuxemburgNorm_le [OpensMeasurableSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] {c : ℝ} (hc : 0 < c) :
    ∫⁻ x : E, ENNReal.ofReal (Real.exp (‖x‖ ^ 2 / c ^ 2)) ∂μ ≤ 2 ↔
      MeasureTheory.eLuxemburgNorm (expPowerYoung 2) id μ ≤ ENNReal.ofReal c := by
  constructor
  · intro hint
    rw [← lintegral_expPowerYoung_two_le_one_iff μ hc] at hint
    rw [← Real.coe_toNNReal c hc.le, ENNReal.ofReal_coe_nnreal, MeasureTheory.eLuxemburgNorm_def]
    exact iInf₂_le_of_le (Real.toNNReal c) (Real.toNNReal_pos.2 hc) (iInf_le _ hint)
  · intro hle
    let cSeq : ℕ → ℝ := fun n ↦ c * (1 + 1 / ((n : ℝ) + 1))
    have hc_lt : ∀ n, c < cSeq n := fun n ↦
      lt_mul_of_one_lt_right hc (lt_add_of_pos_right 1 (one_div_pos.2 (by positivity)))
    have hc_pos : ∀ n, 0 < cSeq n := fun n ↦ hc.trans (hc_lt n)
    have hseq_le : ∀ n : ℕ,
        ∫⁻ x : E, ENNReal.ofReal (Real.exp (‖x‖ ^ 2 / cSeq n ^ 2)) ∂μ ≤ 2 := fun n ↦ by
      have hlt : MeasureTheory.eLuxemburgNorm (expPowerYoung 2) id μ <
          ((Real.toNNReal (cSeq n) : ℝ≥0) : ℝ≥0∞) := hle.trans_lt (by
        rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ (hc_pos n).le]
        exact (ENNReal.ofReal_lt_ofReal_iff (hc_pos n)).2 (hc_lt n))
      simp only [MeasureTheory.eLuxemburgNorm_def, iInf_lt_iff, exists_prop] at hlt
      obtain ⟨d, hd0, hd_int, hdc⟩ := hlt
      exact (lintegral_exp_div_sq_mono_scale μ (NNReal.coe_pos.2 hd0)
        ((NNReal.coe_le_coe.2 (ENNReal.coe_le_coe.1 hdc.le)).trans_eq
          (Real.coe_toNNReal _ (hc_pos n).le))).trans
        ((lintegral_expPowerYoung_two_le_one_iff μ (NNReal.coe_pos.2 hd0)).1
          (by simpa [Real.toNNReal_coe] using hd_int))
    have hmono : Monotone fun (n : ℕ) (x : E) ↦
        ENNReal.ofReal (Real.exp (‖x‖ ^ 2 / cSeq n ^ 2)) := fun m n hmn x ↦
      ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (div_le_div_of_nonneg_left (sq_nonneg ‖x‖)
        (sq_pos_of_pos (hc_pos n)) (pow_le_pow_left₀ (hc_pos n).le (by dsimp [cSeq]; gcongr) 2)))
    have hsup : ∀ x : E, (⨆ n : ℕ, ENNReal.ofReal (Real.exp (‖x‖ ^ 2 / cSeq n ^ 2))) =
        ENNReal.ofReal (Real.exp (‖x‖ ^ 2 / c ^ 2)) := fun x ↦ by
      have h1 : Tendsto (fun n : ℕ ↦ c * (1 + 1 / ((n : ℝ) + 1))) atTop (𝓝 (c * (1 + 0))) :=
        tendsto_const_nhds.mul (tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat)
      exact tendsto_nhds_unique (tendsto_atTop_iSup fun m n hmn ↦ hmono hmn x)
        (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
          (Real.continuous_exp.continuousAt.tendsto.comp (tendsto_const_nhds.div
            ((by simpa [cSeq] using h1 : Tendsto cSeq atTop (𝓝 c)).pow 2) (pow_ne_zero 2 hc.ne'))))
    exact (lintegral_congr fun x ↦ (hsup x).symm).le.trans_eq (lintegral_iSup
      (fun n ↦ ENNReal.continuous_ofReal.measurable.comp
        ((Real.continuous_exp.comp ((continuous_norm.pow 2).div_const _)).measurable))
      hmono) |>.trans (iSup_le hseq_le)

/-- Infimum characterization of `orliczPsiNorm 2 id μ` via quadratic-exponential integrals
`∫⁻ x, ENNReal.ofReal (Real.exp (‖x‖ ^ 2 / c ^ 2)) ∂μ ≤ 2`. -/
theorem orliczPsiNorm_two_id_eq_sInf_exp_le_two (μ : Measure E) [IsProbabilityMeasure μ] :
    orliczPsiNorm 2 (id : E → E) μ =
      sInf {c : ℝ | 0 < c ∧ ∫⁻ x : E, ENNReal.ofReal (Real.exp (‖x‖ ^ 2 / c ^ 2)) ∂μ ≤ 2} := by
  rw [orliczPsiNorm_eq_sInf]
  congr 1; ext c
  constructor <;> rintro ⟨hc, hint⟩ <;> refine ⟨hc, ?_⟩ <;>
    [rw [← lintegral_expPowerYoung_two_le_one_iff μ hc];
      rw [← lintegral_expPowerYoung_two_le_one_iff μ hc] at hint] <;>
    refine (lintegral_congr fun x ↦ ?_).trans_le hint <;>
    simp only [expPowerYoung_apply, NNReal.coe_div, coe_nnNorm, Real.coe_toNNReal c hc.le, id_eq]

/-- Characterization of `IsSubgaussianMeasure μ` by existence of a scale `c > 0` with
quadratic-exponential integral at most `2`. -/
theorem isSubgaussianMeasure_iff_exists_lintegral_exp_le_two (μ : Measure E)
    [IsProbabilityMeasure μ] :
    IsSubgaussianMeasure μ ↔
      ∃ c : ℝ, 0 < c ∧ ∫⁻ x : E, ENNReal.ofReal (Real.exp (‖x‖ ^ 2 / c ^ 2)) ∂μ ≤ 2 := by
  constructor
  · intro hμ
    have hlt := hμ.eLuxemburgNorm_lt_top
    simp only [MeasureTheory.eLuxemburgNorm_def, iInf_lt_iff, exists_prop] at hlt
    obtain ⟨c, hc, hint, _⟩ := hlt
    refine ⟨(c : ℝ), NNReal.coe_pos.2 hc, ?_⟩
    rwa [← lintegral_expPowerYoung_two_le_one_iff μ (NNReal.coe_pos.2 hc), Real.toNNReal_coe]
  · rintro ⟨c, hc, hint⟩
    rw [← lintegral_expPowerYoung_two_le_one_iff μ hc] at hint
    exact ((MeasureTheory.eLuxemburgNorm_def (expPowerYoung 2) id μ ▸
      iInf₂_le_of_le (Real.toNNReal c) (Real.toNNReal_pos.2 hc) (iInf_le _ hint)).trans_lt
        ENNReal.coe_lt_top).ne

private lemma orliczPsiNorm_two_id_le_of_lintegral (μ : Measure E) [IsProbabilityMeasure μ]
    {c : ℝ} (hc : 0 < c)
    (hint : ∫⁻ x : E, ENNReal.ofReal (Real.exp (‖x‖ ^ 2 / c ^ 2)) ∂μ ≤ 2) :
    orliczPsiNorm 2 (id : E → E) μ ≤ c := by
  rw [orliczPsiNorm_two_id_eq_sInf_exp_le_two]
  exact csInf_le ⟨0, by rintro _ ⟨h0, _⟩; exact h0.le⟩ ⟨hc, hint⟩

/-- Every positive scale `c ≥ orliczPsiNorm 2 id μ` of a sub-Gaussian probability measure
satisfies `∫⁻ x, ENNReal.ofReal (Real.exp (‖x‖ ^ 2 / c ^ 2)) ∂μ ≤ 2`. -/
theorem lintegral_exp_div_sq_le_two_of_le [OpensMeasurableSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] (hμ : IsSubgaussianMeasure μ)
    {c : ℝ} (hc : 0 < c) (hle : orliczPsiNorm 2 (id : E → E) μ ≤ c) :
    ∫⁻ x : E, ENNReal.ofReal (Real.exp (‖x‖ ^ 2 / c ^ 2)) ∂μ ≤ 2 := by
  rw [lintegral_exp_div_sq_le_two_iff_eLuxemburgNorm_le hc,
    ← ENNReal.ofReal_toReal hμ.eLuxemburgNorm_ne_top]
  exact ENNReal.ofReal_le_ofReal (by simpa [orliczPsiNorm_def] using hle)

/-- Every scale `c > orliczPsiNorm 2 id μ` of a sub-Gaussian probability measure satisfies
`∫⁻ x, ENNReal.ofReal (Real.exp (‖x‖ ^ 2 / c ^ 2)) ∂μ ≤ 2`. -/
theorem lintegral_exp_div_sq_le_two_of_lt {μ : Measure E} [IsProbabilityMeasure μ]
    (hμ : IsSubgaussianMeasure μ) {c : ℝ} (hlt : orliczPsiNorm 2 (id : E → E) μ < c) :
    ∫⁻ x : E, ENNReal.ofReal (Real.exp (‖x‖ ^ 2 / c ^ 2)) ∂μ ≤ 2 := by
  have hS : Set.Nonempty
      {d : ℝ | 0 < d ∧ ∫⁻ x : E, ENNReal.ofReal (Real.exp (‖x‖ ^ 2 / d ^ 2)) ∂μ ≤ 2} :=
    (isSubgaussianMeasure_iff_exists_lintegral_exp_le_two μ).1 hμ
  rw [orliczPsiNorm_two_id_eq_sInf_exp_le_two] at hlt
  obtain ⟨d, ⟨hd0, hd_int⟩, hdc⟩ := (csInf_lt_iff ⟨0, by rintro _ ⟨h0, _⟩; exact h0.le⟩ hS).1 hlt
  exact (lintegral_exp_div_sq_mono_scale μ hd0 hdc.le).trans hd_int

end PredicateAndThreshold

/-! ### 2. Second-Moment Consequences -/

section MomentBounds

variable {E : Type*} [SeminormedAddCommGroup E] [MeasurableSpace E]

private lemma eLuxemburgNorm_norm_eq_id (μ : Measure E) :
    MeasureTheory.eLuxemburgNorm (expPowerYoung 2) (norm : E → ℝ) μ =
      MeasureTheory.eLuxemburgNorm (expPowerYoung 2) (id : E → E) μ :=
  MeasureTheory.eLuxemburgNorm_congr_nnnorm_ae (ae_of_all μ fun _ ↦ NNReal.eq (by simp))

private lemma orliczPsiNorm_two_norm_eq_id (μ : Measure E) :
    orliczPsiNorm 2 (norm : E → ℝ) μ = orliczPsiNorm 2 (id : E → E) μ := by
  rw [orliczPsiNorm_def, orliczPsiNorm_def, eLuxemburgNorm_norm_eq_id]

variable [OpensMeasurableSpace E]

/-- Every sub-Gaussian probability measure on a seminormed group with `[OpensMeasurableSpace E]`
has finite second moment `TauCeti.HasFiniteMoment 2 μ`. -/
theorem hasFiniteMoment_two_of_isSubgaussianMeasure {μ : Measure E} [IsProbabilityMeasure μ]
    (hμ : IsSubgaussianMeasure μ) : TauCeti.HasFiniteMoment 2 μ := by
  have hmem := (rpow_integral_norm_rpow_le_mul_orliczPsiNorm_two
    continuous_norm.measurable.aestronglyMeasurable zero_lt_two
    (eLuxemburgNorm_norm_eq_id μ ▸ hμ.eLuxemburgNorm_ne_top)).1
  rw [show ENNReal.ofReal (2 : ℝ) = (2 : ℝ≥0∞) by norm_num] at hmem
  rw [TauCeti.hasFiniteMoment_def]
  exact ⟨0, (memLp_congr_eNorm hmem.aestronglyMeasurable
    measurable_edist_right.aestronglyMeasurable
    (.of_forall fun _ ↦ by simp [eDist_eq_eNorm_sub])).1 hmem⟩

/-- Dot-notation alias for `ProbabilityTheory.hasFiniteMoment_two_of_isSubgaussianMeasure`. -/
theorem IsSubgaussianMeasure.hasFiniteMoment_two {μ : Measure E} [IsProbabilityMeasure μ]
    (hμ : IsSubgaussianMeasure μ) : TauCeti.HasFiniteMoment 2 μ :=
  hasFiniteMoment_two_of_isSubgaussianMeasure hμ

/-- Second-moment bound for sub-Gaussian probability measures:
`∫ x, ‖x‖ ^ 2 ∂μ ≤ 2 * (orliczPsiNorm 2 (id : E → E) μ) ^ 2`. -/
theorem integral_norm_sq_le_two_mul_orliczPsiNorm_sq {μ : Measure E} [IsProbabilityMeasure μ]
    (hμ : IsSubgaussianMeasure μ) :
    ∫ x : E, ‖x‖ ^ 2 ∂μ ≤ 2 * (orliczPsiNorm 2 (id : E → E) μ) ^ 2 := by
  have hbound := (rpow_integral_norm_rpow_le_mul_orliczPsiNorm_two
    continuous_norm.measurable.aestronglyMeasurable zero_lt_two
    (eLuxemburgNorm_norm_eq_id μ ▸ hμ.eLuxemburgNorm_ne_top)).2
  have hrpow_eq : (fun x : E ↦ ‖‖x‖‖ ^ (2 : ℝ)) = fun x : E ↦ ‖x‖ ^ 2 := by
    ext x; rw [Real.norm_of_nonneg (norm_nonneg x), Real.rpow_two]
  rw [hrpow_eq, show Real.Gamma ((2 : ℝ) / 2 + 1) = 1 by norm_num [Real.Gamma_two],
    Real.one_rpow, mul_one, orliczPsiNorm_two_norm_eq_id] at hbound
  have hint_nn : 0 ≤ ∫ x : E, ‖x‖ ^ 2 ∂μ := integral_nonneg fun x ↦ sq_nonneg ‖x‖
  have hsq := pow_le_pow_left₀ (Real.rpow_nonneg hint_nn _) hbound 2
  rw [← Real.rpow_natCast, ← Real.rpow_mul hint_nn, show (1 / (2 : ℝ)) * (2 : ℕ) = 1 by norm_num,
    Real.rpow_one, mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two,
    show (1 / (2 : ℝ)) * (2 : ℕ) = 1 by norm_num, Real.rpow_one] at hsq
  exact hsq

end MomentBounds

/-! ### 3. Pushforward under Linear-Growth Maps -/

section LinearGrowthPushforward

variable {E F : Type*} [SeminormedAddCommGroup E] [MeasurableSpace E]
  [SeminormedAddCommGroup F] [MeasurableSpace F] [OpensMeasurableSpace F]

private lemma lintegral_exp_map_le_two_of_linearGrowth {μ : Measure E} [IsProbabilityMeasure μ]
    {T : E → F} (hT : AEMeasurable T μ) {C c : ℝ} (hC : 0 < C) (hc : 0 < c)
    (hc_int : ∫⁻ x : E, ENNReal.ofReal (Real.exp (‖x‖ ^ 2 / c ^ 2)) ∂μ ≤ 2)
    (hlin : ∀ x, ‖T x‖ ≤ C * (1 + ‖x‖)) :
    ∫⁻ y : F,
        ENNReal.ofReal (Real.exp (‖y‖ ^ 2 / (2 * C * max c (1 / Real.sqrt (Real.log 2))) ^ 2))
      ∂(μ.map T) ≤ 2 := by
  let s : ℝ := max c (1 / Real.sqrt (Real.log 2))
  let M : ℝ := 2 * C * s
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hs_pos : 0 < s := lt_max_of_lt_left hc
  have hM_pos : 0 < M := mul_pos (mul_pos zero_lt_two hC) hs_pos
  have hmeas : Measurable fun y : F ↦ ENNReal.ofReal (Real.exp (‖y‖ ^ 2 / M ^ 2)) :=
    ENNReal.measurable_ofReal.comp
      ((Real.continuous_exp.comp ((continuous_norm.pow 2).div_const (M ^ 2))).measurable)
  rw [lintegral_map' hmeas.aemeasurable hT]
  have hpt : ∀ x : E, ENNReal.ofReal (Real.exp (‖T x‖ ^ 2 / M ^ 2)) ≤
      1 + (2⁻¹ : ℝ≥0∞) * ENNReal.ofReal (Real.exp (‖x‖ ^ 2 / c ^ 2)) := fun x ↦ by
    have hnorm_div : ‖T x‖ / M ≤ (1 / s + ‖x‖ / s) / 2 := (div_le_div_iff₀ hM_pos zero_lt_two).2 (by
      calc ‖T x‖ * 2 ≤ (C * (1 + ‖x‖)) * 2 := by gcongr; exact hlin x
        _ = (1 / s + ‖x‖ / s) * M := by dsimp [M]; field_simp [hs_pos.ne'])
    have hsq_le : ‖T x‖ ^ 2 / M ^ 2 ≤ ((1 / s) ^ 2 + (‖x‖ / s) ^ 2) / 2 :=
      (div_pow ‖T x‖ M 2).symm.trans_le ((pow_le_pow_left₀ (by positivity) hnorm_div 2).trans
        (by nlinarith [sq_nonneg (1 / s - ‖x‖ / s)]))
    have hexp_conv := convexOn_exp.2 (mem_univ ((1 / s) ^ 2)) (mem_univ ((‖x‖ / s) ^ 2))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hexp_conv
    have hs_inv : 1 / s ≤ Real.sqrt (Real.log 2) := (div_le_iff₀ hs_pos).2 (by
      calc (1 : ℝ) = Real.sqrt (Real.log 2) * (1 / Real.sqrt (Real.log 2)) := by
            field_simp [(Real.sqrt_pos.2 hlog2).ne']
        _ ≤ Real.sqrt (Real.log 2) * s := by gcongr; exact le_max_right _ _)
    have hexp1 : Real.exp ((1 / s) ^ 2) ≤ 2 :=
      (Real.exp_le_exp.2 ((pow_le_pow_left₀ (by positivity) hs_inv 2).trans_eq
        (Real.sq_sqrt hlog2.le))).trans_eq (Real.exp_log zero_lt_two)
    have hexp2 : Real.exp ((‖x‖ / s) ^ 2) ≤ Real.exp (‖x‖ ^ 2 / c ^ 2) := by
      rw [div_pow]; exact Real.exp_le_exp.2 (div_le_div_of_nonneg_left (sq_nonneg ‖x‖)
        (sq_pos_of_pos hc) (pow_le_pow_left₀ hc.le (le_max_left c _) 2))
    have hreal : Real.exp (‖T x‖ ^ 2 / M ^ 2) ≤ 1 + (1 / 2 : ℝ) * Real.exp (‖x‖ ^ 2 / c ^ 2) :=
      (Real.exp_le_exp.2 (hsq_le.trans_eq (by ring))).trans (hexp_conv.trans (by linarith))
    refine (ENNReal.ofReal_le_ofReal hreal).trans_eq ?_
    rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one,
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2), one_div,
      ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_add_left measurable_const, lintegral_const_mul' _ _ (by simp),
    lintegral_const, measure_univ, mul_one]
  calc (1 : ℝ≥0∞) + 2⁻¹ * ∫⁻ x : E, ENNReal.ofReal (Real.exp (‖x‖ ^ 2 / c ^ 2)) ∂μ
      ≤ 1 + 2⁻¹ * 2 := by gcongr
    _ = 2 := by rw [ENNReal.inv_mul_cancel two_ne_zero (by norm_num), one_add_one_eq_two]

omit [SeminormedAddCommGroup E] in
private lemma lintegral_exp_map_eq_one_of_zero {μ : Measure E} [IsProbabilityMeasure μ]
    {T : E → F} (hT : AEMeasurable T μ) (hzero : ∀ x, ‖T x‖ = 0) (c : ℝ) :
    ∫⁻ y : F, ENNReal.ofReal (Real.exp (‖y‖ ^ 2 / c ^ 2)) ∂(μ.map T) ≤ 2 := by
  have hmeas : Measurable fun y : F ↦ ENNReal.ofReal (Real.exp (‖y‖ ^ 2 / c ^ 2)) :=
    ENNReal.measurable_ofReal.comp
      ((Real.continuous_exp.comp ((continuous_norm.pow 2).div_const _)).measurable)
  rw [lintegral_map' hmeas.aemeasurable hT]; simp [hzero]

/-- **Pushforward stability of sub-Gaussian measures under linear-growth maps**:
if `μ` is a sub-Gaussian probability measure and `‖T x‖ ≤ C * (1 + ‖x‖)` with `0 ≤ C`, then
`μ.map T` is sub-Gaussian. -/
theorem isSubgaussianMeasure_map_of_linearGrowth {μ : Measure E} [IsProbabilityMeasure μ]
    (hμ : IsSubgaussianMeasure μ) {T : E → F} (hT : AEMeasurable T μ)
    {C : ℝ} (hC : 0 ≤ C) (hlin : ∀ x, ‖T x‖ ≤ C * (1 + ‖x‖)) :
    IsSubgaussianMeasure (μ.map T) := by
  have : IsProbabilityMeasure (μ.map T) := (Measure.isProbabilityMeasure_map_iff hT).2 inferInstance
  rw [isSubgaussianMeasure_iff_exists_lintegral_exp_le_two]
  rcases hC.eq_or_lt with rfl | hC_pos
  · exact ⟨1, zero_lt_one, lintegral_exp_map_eq_one_of_zero hT
      (fun x ↦ le_antisymm (by simpa using hlin x) (norm_nonneg _)) 1⟩
  · obtain ⟨c, hc, hc_int⟩ := (isSubgaussianMeasure_iff_exists_lintegral_exp_le_two μ).1 hμ
    exact ⟨2 * C * max c (1 / Real.sqrt (Real.log 2)),
      mul_pos (mul_pos zero_lt_two hC_pos) (lt_max_of_lt_left hc),
      lintegral_exp_map_le_two_of_linearGrowth hT hC_pos hc hc_int hlin⟩

/-- **Quantitative $\psi_2$-Orlicz bound for linear-growth pushforwards**:
under `‖T x‖ ≤ C * (1 + ‖x‖)` (`0 ≤ C`), `orliczPsiNorm 2 id (μ.map T)` is at most
`2 * C * max (orliczPsiNorm 2 id μ) (1 / Real.sqrt (Real.log 2))`. -/
theorem orliczPsiNorm_two_map_le_of_linearGrowth {μ : Measure E} [IsProbabilityMeasure μ]
    (hμ : IsSubgaussianMeasure μ) {T : E → F} (hT : AEMeasurable T μ)
    {C : ℝ} (hC : 0 ≤ C) (hlin : ∀ x, ‖T x‖ ≤ C * (1 + ‖x‖)) :
    orliczPsiNorm 2 (id : F → F) (μ.map T) ≤
      2 * C * max (orliczPsiNorm 2 (id : E → E) μ) (1 / Real.sqrt (Real.log 2)) := by
  have : IsProbabilityMeasure (μ.map T) := (Measure.isProbabilityMeasure_map_iff hT).2 inferInstance
  rcases hC.eq_or_lt with rfl | hC_pos
  · simp only [mul_zero, zero_mul]
    refine le_of_forall_pos_le_add fun ε hε ↦ (zero_add ε).symm ▸
      orliczPsiNorm_two_id_le_of_lintegral (μ.map T) hε (lintegral_exp_map_eq_one_of_zero hT
        (fun x ↦ le_antisymm (by simpa using hlin x) (norm_nonneg _)) ε)
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hS : Set.Nonempty
        {c : ℝ | 0 < c ∧ ∫⁻ x : E, ENNReal.ofReal (Real.exp (‖x‖ ^ 2 / c ^ 2)) ∂μ ≤ 2} :=
      (isSubgaussianMeasure_iff_exists_lintegral_exp_le_two μ).1 hμ
    have hlt_eps : orliczPsiNorm 2 (id : E → E) μ <
        orliczPsiNorm 2 (id : E → E) μ + ε / (2 * C) :=
      lt_add_of_pos_right _ (div_pos hε (mul_pos zero_lt_two hC_pos))
    rw [orliczPsiNorm_two_id_eq_sInf_exp_le_two] at hlt_eps
    obtain ⟨c, ⟨hc, hc_int⟩, hc_lt⟩ :=
      (csInf_lt_iff ⟨0, by rintro _ ⟨h0, _⟩; exact h0.le⟩ hS).1 hlt_eps
    rw [← orliczPsiNorm_two_id_eq_sInf_exp_le_two] at hc_lt
    have hmap_le := orliczPsiNorm_two_id_le_of_lintegral (μ.map T)
      (mul_pos (mul_pos zero_lt_two hC_pos) (lt_max_of_lt_left hc))
      (lintegral_exp_map_le_two_of_linearGrowth hT hC_pos hc hc_int hlin)
    have hmax_le : max c (1 / Real.sqrt (Real.log 2)) ≤
        max (orliczPsiNorm 2 (id : E → E) μ) (1 / Real.sqrt (Real.log 2)) + ε / (2 * C) :=
      max_le (hc_lt.le.trans (add_le_add_left (le_max_left _ _) _))
        ((le_max_right _ _).trans (le_add_of_nonneg_right (by positivity)))
    exact (hmap_le.trans (mul_le_mul_of_nonneg_left hmax_le (by positivity))).trans_eq
      (by field_simp [hC_pos.ne'])

end LinearGrowthPushforward

/-! ### 4. Portmanteau Lower Semicontinuity under Narrow Convergence -/

section NarrowConvergence

variable {E ι : Type*} [SeminormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E]

/-- **Portmanteau lower semicontinuity of the $\psi_2$ quadratic-exponential integral** under
narrow convergence in `ProbabilityMeasure E` (via bounded continuous truncation). -/
theorem lintegral_exp_div_sq_le_of_tendsto {L : Filter ι} [L.NeBot]
    {μs : ι → ProbabilityMeasure E} {μ : ProbabilityMeasure E}
    (hμs : Tendsto μs L (𝓝 μ)) (c : ℝ)
    (hle : ∀ᶠ i in L,
      ∫⁻ x : E, ENNReal.ofReal (Real.exp (‖x‖ ^ 2 / c ^ 2)) ∂(μs i : Measure E) ≤ 2) :
    ∫⁻ x : E, ENNReal.ofReal (Real.exp (‖x‖ ^ 2 / c ^ 2)) ∂(μ : Measure E) ≤ 2 := by
  let g : ℕ → E →ᵇ ℝ≥0 := fun n ↦ BoundedContinuousFunction.mkOfBound
    ⟨fun x ↦ min (n : ℝ≥0) (Real.toNNReal (Real.exp (‖x‖ ^ 2 / c ^ 2))),
      continuous_const.min (continuous_real_toNNReal.comp
        (Real.continuous_exp.comp ((continuous_norm.pow 2).div_const (c ^ 2))))⟩ (n : ℝ)
    fun x y ↦ by
      rw [NNReal.dist_eq, abs_sub_le_iff]; dsimp
      exact ⟨(sub_le_self _ (NNReal.coe_nonneg _)).trans
          (by exact_mod_cast min_le_left (n : ℝ≥0) _),
        (sub_le_self _ (NNReal.coe_nonneg _)).trans (by exact_mod_cast min_le_left (n : ℝ≥0) _)⟩
  have hcoe : ∀ x : E, ((Real.toNNReal (Real.exp (‖x‖ ^ 2 / c ^ 2)) : ℝ≥0) : ℝ≥0∞) =
      ENNReal.ofReal (Real.exp (‖x‖ ^ 2 / c ^ 2)) := fun x ↦ by
    rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ (Real.exp_pos _).le]
  have hgn_le : ∀ n : ℕ, ∫⁻ x : E, (g n x : ℝ≥0∞) ∂(μ : Measure E) ≤ 2 := fun n ↦
    le_of_tendsto ((ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.1 hμs) (g n))
      (hle.mono fun i hi ↦ (lintegral_mono fun x ↦
        (ENNReal.coe_le_coe.2 (min_le_right _ _)).trans_eq (hcoe x)).trans hi)
  have hgn_sup : ∀ x : E, (⨆ n : ℕ, (g n x : ℝ≥0∞)) =
      ENNReal.ofReal (Real.exp (‖x‖ ^ 2 / c ^ 2)) := fun x ↦ by
    obtain ⟨N, hN⟩ := exists_nat_ge (Real.exp (‖x‖ ^ 2 / c ^ 2))
    refine le_antisymm (iSup_le fun n ↦
      (ENNReal.coe_le_coe.2 (min_le_right _ _)).trans_eq (hcoe x)) (le_iSup_of_le N ?_)
    change ENNReal.ofReal (Real.exp (‖x‖ ^ 2 / c ^ 2)) ≤
      ((min (N : ℝ≥0) (Real.toNNReal (Real.exp (‖x‖ ^ 2 / c ^ 2))) : ℝ≥0) : ℝ≥0∞)
    rw [min_eq_right (Real.toNNReal_le_iff_le_coe.2 hN), hcoe x]
  refine (lintegral_congr fun x ↦ (hgn_sup x).symm).le.trans_eq (lintegral_iSup
    (fun n ↦ ENNReal.continuous_coe.measurable.comp (g n).continuous.measurable)
    (fun _ _ hmn x ↦ ENNReal.coe_le_coe.2 (min_le_min (Nat.cast_le.2 hmn) le_rfl))) |>.trans
    (iSup_le hgn_le)

/-- Stability of `IsSubgaussianMeasure` under narrow convergence with uniform
quadratic-exponential integral bound. -/
theorem isSubgaussianMeasure_of_tendsto {L : Filter ι} [L.NeBot]
    {μs : ι → ProbabilityMeasure E} {μ : ProbabilityMeasure E}
    (hμs : Tendsto μs L (𝓝 μ)) {c : ℝ} (hc : 0 < c)
    (hle : ∀ᶠ i in L,
      ∫⁻ x : E, ENNReal.ofReal (Real.exp (‖x‖ ^ 2 / c ^ 2)) ∂(μs i : Measure E) ≤ 2) :
    IsSubgaussianMeasure (μ : Measure E) :=
  (isSubgaussianMeasure_iff_exists_lintegral_exp_le_two (μ : Measure E)).2
    ⟨c, hc, lintegral_exp_div_sq_le_of_tendsto hμs c hle⟩

/-- Lower semicontinuity of `orliczPsiNorm 2 id` along narrow limits of `ProbabilityMeasure E`. -/
theorem orliczPsiNorm_two_le_of_tendsto {L : Filter ι} [L.NeBot]
    {μs : ι → ProbabilityMeasure E} {μ : ProbabilityMeasure E}
    (hμs : Tendsto μs L (𝓝 μ)) {c : ℝ} (hc : 0 < c)
    (hle : ∀ᶠ i in L,
      ∫⁻ x : E, ENNReal.ofReal (Real.exp (‖x‖ ^ 2 / c ^ 2)) ∂(μs i : Measure E) ≤ 2) :
    orliczPsiNorm 2 (id : E → E) (μ : Measure E) ≤ c :=
  orliczPsiNorm_two_id_le_of_lintegral (μ : Measure E) hc
    (lintegral_exp_div_sq_le_of_tendsto hμs c hle)

/-- Narrow-limit stability of `IsSubgaussianMeasure` and `orliczPsiNorm 2 id ≤ c` from an
eventually uniform `orliczPsiNorm 2 id ≤ c` bound along the sequence. -/
theorem isSubgaussianMeasure_of_tendsto_le {L : Filter ι} [L.NeBot]
    {μs : ι → ProbabilityMeasure E} {μ : ProbabilityMeasure E}
    (hμs : Tendsto μs L (𝓝 μ)) {c : ℝ} (hc : 0 < c)
    (hle : ∀ᶠ i in L,
      IsSubgaussianMeasure (μs i : Measure E) ∧
        orliczPsiNorm 2 (id : E → E) (μs i : Measure E) ≤ c) :
    IsSubgaussianMeasure (μ : Measure E) ∧ orliczPsiNorm 2 (id : E → E) (μ : Measure E) ≤ c :=
  have hint := hle.mono fun _ hi ↦ lintegral_exp_div_sq_le_two_of_le hi.1 hc hi.2
  ⟨isSubgaussianMeasure_of_tendsto hμs hc hint, orliczPsiNorm_two_le_of_tendsto hμs hc hint⟩

end NarrowConvergence

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private lemma ofReal_exp_div_sq_le_two {r R : ℝ} (hR : 0 < R) (hr0 : 0 ≤ r) (hr : r ≤ R) :
    ENNReal.ofReal (Real.exp (r ^ 2 / (R / Real.sqrt (Real.log 2)) ^ 2)) ≤ 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hc : 0 < R / Real.sqrt (Real.log 2) := div_pos hR (Real.sqrt_pos.2 hlog2)
  have hdiv : r / (R / Real.sqrt (Real.log 2)) ≤ Real.sqrt (Real.log 2) :=
    (div_le_div_of_nonneg_right hr hc.le).trans_eq (by field_simp [hR.ne'])
  have hsq : r ^ 2 / (R / Real.sqrt (Real.log 2)) ^ 2 ≤ Real.log 2 :=
    ((div_pow r _ 2).symm.trans_le (pow_le_pow_left₀ (div_nonneg hr0 hc.le) hdiv 2)).trans_eq
      (Real.sq_sqrt hlog2.le)
  exact (ENNReal.ofReal_le_ofReal ((Real.exp_le_exp.2 hsq).trans_eq
    (Real.exp_log zero_lt_two))).trans_eq (by norm_num)

private lemma lintegral_exp_le_two_of_bounded_support {E : Type*} [SeminormedAddCommGroup E]
    [MeasurableSpace E] {μ : Measure E} [IsProbabilityMeasure μ] {R : ℝ} (hR : 0 < R)
    (hsupp : μ (Metric.closedBall (0 : E) R)ᶜ = 0) :
    ∫⁻ x : E, ENNReal.ofReal (Real.exp (‖x‖ ^ 2 / (R / Real.sqrt (Real.log 2)) ^ 2)) ∂μ ≤ 2 :=
  (lintegral_mono_ae ((ae_iff.2 hsupp).mono fun _ hx ↦
    ofReal_exp_div_sq_le_two hR (norm_nonneg _) (mem_closedBall_zero_iff.1 hx))).trans (by simp)

private lemma lintegral_exp_le_two_of_closedBall_nonpos {E : Type*} [SeminormedAddCommGroup E]
    [MeasurableSpace E] {μ : Measure E} [IsProbabilityMeasure μ] {R c : ℝ} (hR : R ≤ 0)
    (hsupp : μ (Metric.closedBall (0 : E) R)ᶜ = 0) :
    ∫⁻ x : E, ENNReal.ofReal (Real.exp (‖x‖ ^ 2 / c ^ 2)) ∂μ ≤ 2 :=
  (lintegral_congr_ae ((ae_iff.2 hsupp).mono fun x hx ↦
    (by rw [le_antisymm ((mem_closedBall_zero_iff.1 hx).trans hR) (norm_nonneg x)]; simp :
      ENNReal.ofReal (Real.exp (‖x‖ ^ 2 / c ^ 2)) = 1))).trans_le (by simp)

/-- Every probability measure supported on `Metric.closedBall 0 R` is sub-Gaussian. -/
theorem isSubgaussianMeasure_of_bounded_support {E : Type*} [SeminormedAddCommGroup E]
    [MeasurableSpace E] {μ : Measure E} [IsProbabilityMeasure μ] {R : ℝ}
    (hsupp : μ (Metric.closedBall (0 : E) R)ᶜ = 0) : IsSubgaussianMeasure μ := by
  rw [isSubgaussianMeasure_iff_exists_lintegral_exp_le_two]
  rcases le_or_gt R 0 with hR | hR
  · exact ⟨1, zero_lt_one, lintegral_exp_le_two_of_closedBall_nonpos hR hsupp⟩
  · exact ⟨R / Real.sqrt (Real.log 2), div_pos hR (Real.sqrt_pos.2 (Real.log_pos one_lt_two)),
      lintegral_exp_le_two_of_bounded_support hR hsupp⟩

/-- Sharp $\psi_2$-Orlicz norm bound for probability measures supported on
`Metric.closedBall 0 R`: `orliczPsiNorm 2 id μ ≤ max R 0 / Real.sqrt (Real.log 2)`. -/
theorem orliczPsiNorm_two_id_le_of_bounded_support {E : Type*} [SeminormedAddCommGroup E]
    [MeasurableSpace E] {μ : Measure E} [IsProbabilityMeasure μ] {R : ℝ}
    (hsupp : μ (Metric.closedBall (0 : E) R)ᶜ = 0) :
    orliczPsiNorm 2 (id : E → E) μ ≤ max R 0 / Real.sqrt (Real.log 2) := by
  rcases le_or_gt R 0 with hR | hR
  · rw [max_eq_right hR, zero_div]
    exact le_of_forall_pos_le_add fun ε hε ↦ (zero_add ε).symm ▸
      orliczPsiNorm_two_id_le_of_lintegral μ hε (lintegral_exp_le_two_of_closedBall_nonpos hR hsupp)
  · rw [max_eq_left hR.le]
    exact orliczPsiNorm_two_id_le_of_lintegral μ
      (div_pos hR (Real.sqrt_pos.2 (Real.log_pos one_lt_two)))
      (lintegral_exp_le_two_of_bounded_support hR hsupp)

/-- Every Dirac probability measure `Measure.dirac x` is sub-Gaussian. -/
theorem isSubgaussianMeasure_dirac {E : Type*} [SeminormedAddCommGroup E] [MeasurableSpace E]
    (x : E) : IsSubgaussianMeasure (Measure.dirac x) := by
  let c : ℝ := (‖x‖ + 1) / Real.sqrt (Real.log 2)
  rw [isSubgaussianMeasure_iff_exists_lintegral_exp_le_two]
  obtain ⟨g, hgm, hgf, heq⟩ := exists_measurable_le_lintegral_eq (Measure.dirac x)
    (fun y : E ↦ ENNReal.ofReal (Real.exp (‖y‖ ^ 2 / c ^ 2)))
  exact ⟨c, div_pos (by positivity) (Real.sqrt_pos.2 (Real.log_pos one_lt_two)),
    (heq.symm ▸ (lintegral_dirac' x hgm).symm ▸ hgf x).trans
      (ofReal_exp_div_sq_le_two (by positivity) (norm_nonneg x) (by linarith))⟩

/-- **Positive non-triviality witness**: the symmetric Bernoulli measure
`(2⁻¹) • Measure.dirac (-1) + (2⁻¹) • Measure.dirac 1` on `ℝ` is a sub-Gaussian probability
measure with strictly positive $\psi_2$-Orlicz norm. -/
theorem exists_nontrivial_isSubgaussianMeasure :
    ∃ μ : Measure ℝ,
      IsProbabilityMeasure μ ∧ IsSubgaussianMeasure μ ∧ 0 < orliczPsiNorm 2 (id : ℝ → ℝ) μ := by
  let μ : Measure ℝ := (2⁻¹ : ℝ≥0∞) • Measure.dirac (-1 : ℝ) + (2⁻¹ : ℝ≥0∞) • Measure.dirac 1
  have hprob : IsProbabilityMeasure μ := ⟨by simp [μ, ENNReal.inv_two_add_inv_two]⟩
  have hsubg : IsSubgaussianMeasure μ := isSubgaussianMeasure_of_bounded_support (R := 1) (by
    simp [μ, Measure.dirac_apply' _ measurableSet_closedBall.compl,
      show (-1 : ℝ) ∈ Metric.closedBall (0 : ℝ) 1 by simp,
      show (1 : ℝ) ∈ Metric.closedBall (0 : ℝ) 1 by simp])
  have hle : 1 / Real.sqrt (Real.log 2) ≤ orliczPsiNorm 2 (id : ℝ → ℝ) μ := by
    rw [orliczPsiNorm_two_id_eq_sInf_exp_le_two]
    refine le_csInf ((isSubgaussianMeasure_iff_exists_lintegral_exp_le_two μ).1 hsubg) ?_
    rintro c ⟨hc, hc_int⟩
    have heval : ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (‖x‖ ^ 2 / c ^ 2)) ∂μ =
        ENNReal.ofReal (Real.exp (1 / c ^ 2)) := by
      simp only [μ, lintegral_add_measure, lintegral_smul_measure,
        lintegral_dirac, norm_neg, norm_one, one_pow, smul_eq_mul]
      rw [← add_mul, ENNReal.inv_two_add_inv_two, one_mul]
    rw [heval, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
      ENNReal.ofReal_le_ofReal_iff zero_le_two, ← Real.exp_log zero_lt_two,
      Real.exp_le_exp, div_le_iff₀ (sq_pos_of_pos hc), mul_comm,
      ← div_le_iff₀ (Real.log_pos one_lt_two)] at hc_int
    simpa [Real.sqrt_div zero_le_one] using (Real.sqrt_le_sqrt hc_int).trans_eq (Real.sqrt_sq hc.le)
  exact ⟨μ, hprob, hsubg,
    lt_of_lt_of_le (div_pos zero_lt_one (Real.sqrt_pos.2 (Real.log_pos one_lt_two))) hle⟩

/-- **Negative non-tautology witness**: the geometric atomic probability measure
`∑' n : ℕ, (2⁻¹) ^ (n + 1) • Measure.dirac (n : ℝ)` on `ℝ` is not sub-Gaussian. -/
theorem exists_isProbabilityMeasure_not_isSubgaussianMeasure :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ ¬ IsSubgaussianMeasure μ := by
  let μ : Measure ℝ := Measure.sum fun n : ℕ ↦ ((2⁻¹ : ℝ≥0∞) ^ (n + 1)) • Measure.dirac (n : ℝ)
  have hprob : IsProbabilityMeasure μ := ⟨by
    rw [Measure.sum_apply _ MeasurableSet.univ]
    simp only [smul_apply, measure_univ, smul_eq_mul, mul_one, pow_succ']
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two,
      ENNReal.inv_mul_cancel two_ne_zero (by norm_num)]⟩
  refine ⟨μ, hprob, fun hsub ↦ ?_⟩
  obtain ⟨c, hc, hc_int⟩ := (isSubgaussianMeasure_iff_exists_lintegral_exp_le_two μ).1 hsub
  have hsum : ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (‖x‖ ^ 2 / c ^ 2)) ∂μ =
      ∑' n : ℕ, (2⁻¹ : ℝ≥0∞) ^ (n + 1) * ENNReal.ofReal (Real.exp ((n : ℝ) ^ 2 / c ^ 2)) :=
    (lintegral_sum_measure _ _).trans (tsum_congr fun n ↦ by
      rw [lintegral_smul_measure, lintegral_dirac, Real.norm_natCast, smul_eq_mul])
  obtain ⟨N, hN⟩ := exists_nat_ge (max 2 (2 * Real.log 2 * c ^ 2 + 1))
  have hN2 : (2 : ℝ) ≤ N := (le_max_left _ _).trans hN
  have hNc : 2 * Real.log 2 * c ^ 2 + 1 ≤ N := (le_max_right _ _).trans hN
  have hterm := (CompleteLattice.summable.le_tsum N fun _ _ ↦ zero_le).trans (hsum ▸ hc_int)
  have hreal : (2⁻¹ : ℝ) ^ (N + 1) * Real.exp ((N : ℝ) ^ 2 / c ^ 2) ≤ 2 := by
    rw [show (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal (2⁻¹ : ℝ) by
        rw [ENNReal.ofReal_inv_of_pos zero_lt_two]; norm_num,
      ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity),
      show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ENNReal.ofReal_le_ofReal_iff zero_le_two]
      at hterm
    exact hterm
  have hexp_le : Real.exp ((N : ℝ) ^ 2 / c ^ 2) ≤ 2 ^ (N + 2) := by
    rw [show (2⁻¹ : ℝ) ^ (N + 1) = (2 ^ (N + 1) : ℝ)⁻¹ by rw [inv_pow],
      inv_mul_le_iff₀ (by positivity)] at hreal
    linarith [show (2 : ℝ) * 2 ^ (N + 1) = 2 ^ (N + 2) by ring]
  have hlog_le : (N : ℝ) ^ 2 / c ^ 2 ≤ ((N + 2 : ℕ) : ℝ) * Real.log 2 :=
    Real.exp_le_exp.1 (hexp_le.trans_eq
      (by rw [← Real.rpow_natCast, Real.rpow_def_of_pos zero_lt_two, mul_comm]))
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h1 : ((N + 2 : ℕ) : ℝ) * Real.log 2 ≤ (2 * (N : ℝ)) * Real.log 2 := by push_cast; nlinarith
  have h2 : (2 * (N : ℝ)) * Real.log 2 < (N : ℝ) ^ 2 / c ^ 2 := by
    rw [lt_div_iff₀ (sq_pos_of_pos hc)]; nlinarith
  linarith

end Witnesses

end ProbabilityTheory
