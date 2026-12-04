module

public import PaperLib.Probability.LargeDeviations.Sanov
public import TauCeti.Probability.Kernel.PMF

import Mathlib.Probability.Independence.InfinitePi
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.MeasureTheory.Measure.FiniteMeasure.Basic

/-!
# Berger's Conditional Type-Covering Lemma and Sanov Sublevel Bounds
Sanov Kullback--Leibler sublevel complement bounds on finite product spaces and Berger's
finite-alphabet conditional type-covering lemma.

## Main declarations
* `ProbabilityTheory.pmfKernel`, `ProbabilityTheory.pmfKernel_def`,
  `ProbabilityTheory.pmfKernel_apply`, `ProbabilityTheory.instIsMarkovKernelPmfKernel`
* `ProbabilityTheory.pi_empiricalMeasure_klDiv_gt_le`,
  `ProbabilityTheory.eventually_pi_empiricalMeasure_klDiv_gt_le`
* `ProbabilityTheory.exists_conditionalTypeCover`, `ProbabilityTheory.exists_typeCover`
* `ProbabilityTheory.exists_nontrivial_typeCovering_witness`
-/

public section
noncomputable section
open Filter Topology MeasureTheory ProbabilityTheory InformationTheory Set TauCeti.Probability
open scoped ENNReal NNReal
namespace ProbabilityTheory

/-! ### 1. Markov kernels from probability mass functions -/

section PMFKernel

/-- Canonical Markov kernel `α → Measure γ` induced by a family of probability mass functions
`κ : α → PMF γ`. -/
def pmfKernel {α γ : Type*} [MeasurableSpace α] [Countable α]
    [MeasurableSingletonClass α] [MeasurableSpace γ] (κ : α → PMF γ) : Kernel α γ :=
  Kernel.ofPMF κ

/-- Definitional expansion of `pmfKernel`. -/
theorem pmfKernel_def {α γ : Type*} [MeasurableSpace α] [Countable α]
    [MeasurableSingletonClass α] [MeasurableSpace γ] (κ : α → PMF γ) :
    pmfKernel κ = Kernel.ofPMF κ := by rfl

/-- Fiber evaluation of `pmfKernel` agrees with `PMF.toMeasure`. -/
@[simp, grind =]
theorem pmfKernel_apply {α γ : Type*} [MeasurableSpace α] [Countable α]
    [MeasurableSingletonClass α] [MeasurableSpace γ] (κ : α → PMF γ) (a : α) :
    pmfKernel κ a = (κ a).toMeasure := by
  rw [pmfKernel_def]; exact Kernel.ofPMF_apply κ a

/-- `pmfKernel κ` is a Markov kernel. -/
instance instIsMarkovKernelPmfKernel {α γ : Type*} [MeasurableSpace α] [Countable α]
    [MeasurableSingletonClass α] [MeasurableSpace γ] (κ : α → PMF γ) :
    IsMarkovKernel (pmfKernel κ) := by
  rw [pmfKernel_def]; infer_instance

end PMFKernel

/-! ### 2. Sanov KL-sublevel complement bounds -/

section SanovSublevel

private lemma tendsto_inv_add_one_mul_log_add_two_tc :
    Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ))⁻¹ * Real.log (n + 2 : ℝ)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ ↦ Real.log (n + 2 : ℝ) / (n + 2 : ℝ)) atTop (𝓝 0) :=
    (by simpa [Real.rpow_one] using
      Real.tendsto_pow_log_div_mul_add_atTop (a := 1) (b := 0) 1 one_ne_zero :
        Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0)).comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have h2 : Tendsto (fun n : ℕ ↦ (n + 2 : ℝ) / (n + 1 : ℝ)) atTop (𝓝 (1 + 0)) :=
    (tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat).congr fun n ↦ by
      have : (n + 1 : ℝ) ≠ 0 := by positivity
      field_simp; ring
  refine (zero_mul (1 + 0 : ℝ) ▸ h1.mul h2).congr fun n ↦ ?_
  have h1' : (n + 1 : ℝ) ≠ 0 := by positivity
  have h2' : (n + 2 : ℝ) ≠ 0 := by positivity
  field_simp

/-- Non-asymptotic Sanov KL-sublevel complement bound on a finite product space: for every
`P : ProbabilityMeasure α`, `0 < δ`, and `n : ℕ`, the product probability of tuples whose
empirical measure has Sanov rate strictly exceeding `log (1 / δ)` is at most
`(n + 2) ^ |α| * δ ^ (n + 1)`. -/
theorem pi_empiricalMeasure_klDiv_gt_le {α : Type*} [Fintype α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (P : ProbabilityMeasure α)
    {δ : ℝ} (hδ : 0 < δ) (n : ℕ) :
    Measure.pi (fun _ : Fin (n + 1) ↦ (P : Measure α))
        {x | (Real.log (1 / δ) : EReal) < (sanovRate P (empiricalMeasureOfFintype x) : EReal)} ≤
      ((n + 2 : ℝ≥0∞) ^ Fintype.card α) * ENNReal.ofReal (δ ^ (n + 1)) := by
  rcases lt_or_ge 1 δ with hδ1 | hδ1
  · have hpow1 : (1 : ℝ≥0∞) ≤ (n + 2 : ℝ≥0∞) ^ Fintype.card α := one_le_pow₀ (by norm_cast; omega)
    have hpow2 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (δ ^ (n + 1)) :=
      ENNReal.one_le_ofReal.mpr (one_le_pow₀ hδ1.le)
    exact (prob_le_one : Measure.pi _ _ ≤ 1).trans (by simpa using mul_le_mul' hpow1 hpow2)
  · have hlog_nonneg : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ).mpr hδ1)
    let Γ : Set (ProbabilityMeasure α) :=
      {ν | (Real.log (1 / δ) : EReal) < (sanovRate P ν : EReal)}
    let R : Set (ProbabilityMeasure α) := empiricalTypes α n
    have hsub_fin : (Γ ∩ R).Finite := (finite_empiricalTypes n).subset inter_subset_right
    have hpre :
        {x : Fin (n + 1) → α |
          (Real.log (1 / δ) : EReal) < (sanovRate P (empiricalMeasureOfFintype x) : EReal)} =
          empiricalMeasureOfFintype ⁻¹' (Γ ∩ R) := by ext x; simp [Γ, R]
    let Pinf : Measure (ℕ → α) := Measure.infinitePi fun _ : ℕ ↦ (P : Measure α)
    let X : ℕ → (ℕ → α) → α := fun k ω ↦ ω k
    have hind : iIndepFun X Pinf :=
      iIndepFun_infinitePi (X := fun _ a ↦ a) fun _ ↦ measurable_id
    have hX : ∀ k, HasLaw (X k) (P : Measure α) Pinf := fun k ↦
      (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ (P : Measure α)) k).hasLaw
    have h_eq : (fun ω ↦ empiricalMeasure (fun k ↦ X k ω) n) =
        empiricalMeasureOfFintype ∘ fun ω (i : Fin (n + 1)) ↦ X i ω := funext fun ω ↦
      ProbabilityMeasure.toMeasure_injective <| by
        rw [empiricalMeasure_toMeasure, Function.comp_apply, empiricalMeasureOfFintype_toMeasure,
          Fintype.card_fin]
        exact (Fin.sum_univ_eq_sum_range
          (fun i ↦ ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ • Measure.dirac (X i ω)) (n + 1)).symm
    have hpi := (hind.precomp Fin.val_injective).hasLaw_pi fun i : Fin (n + 1) ↦ hX i
    have hmap_eq : Pinf.map (fun ω ↦ empiricalMeasure (fun k ↦ X k ω) n) =
        (Measure.pi fun _ : Fin (n + 1) ↦ (P : Measure α)).map empiricalMeasureOfFintype := by
      rw [h_eq, ← AEMeasurable.map_map_of_aemeasurable
        measurable_empiricalMeasureOfFintype.aemeasurable hpi.aemeasurable, hpi.map_eq]
    have hmeas_le : Measure.pi (fun _ : Fin (n + 1) ↦ (P : Measure α))
        {x | (Real.log (1 / δ) : EReal) < (sanovRate P (empiricalMeasureOfFintype x) : EReal)} ≤
        (Pinf.map (fun ω ↦ empiricalMeasure (fun k ↦ X k ω) n)) Γ := by
      rw [hpre, ← Measure.map_apply measurable_empiricalMeasureOfFintype hsub_fin.measurableSet,
        ← hmap_eq]
      exact measure_mono inter_subset_left
    have hsanov := map_empiricalMeasure_le_pow_mul_exp_neg_sInf hind hX n Γ
    have hsInf_ge : ENNReal.ofReal (Real.log (1 / δ)) ≤ sInf (sanovRate P '' Γ) := by
      refine le_sInf ?_; rintro _ ⟨ν, hνΓ, rfl⟩
      rcases eq_top_or_lt_top (sanovRate P ν) with htop | hlt
      · simp [htop]
      · have hlt' : (Real.log (1 / δ) : EReal) < ((sanovRate P ν).toReal : EReal) := by
          rw [EReal.coe_ennreal_toReal hlt.ne]; exact hνΓ
        exact (ENNReal.ofReal_le_ofReal (EReal.coe_lt_coe_iff.mp hlt').le).trans_eq
          (ENNReal.ofReal_toReal hlt.ne)
    have hexp_le : EReal.exp (-((n + 1 : ℝ) : EReal) * ((sInf (sanovRate P '' Γ) : ℝ≥0∞) : EReal)) ≤
        ENNReal.ofReal (δ ^ (n + 1)) := by
      have hcoe : (Real.log (1 / δ) : EReal) ≤ ((sInf (sanovRate P '' Γ) : ℝ≥0∞) : EReal) := by
        calc (Real.log (1 / δ) : EReal)
            = ((ENNReal.ofReal (Real.log (1 / δ)) : ℝ≥0∞) : EReal) := by
              rw [EReal.coe_ennreal_ofReal, max_eq_left hlog_nonneg]
          _ ≤ ((sInf (sanovRate P '' Γ) : ℝ≥0∞) : EReal) :=
              EReal.coe_ennreal_le_coe_ennreal_iff.mpr hsInf_ge
      have hmul : -((n + 1 : ℝ) : EReal) * ((sInf (sanovRate P '' Γ) : ℝ≥0∞) : EReal) ≤
          -((n + 1 : ℝ) : EReal) * (Real.log (1 / δ) : EReal) := by
        rw [mul_comm (-((n + 1 : ℝ) : EReal)), mul_comm (-((n + 1 : ℝ) : EReal))]
        exact EReal.mul_le_mul_of_nonpos_right hcoe
          (by rw [← EReal.coe_neg]; exact EReal.coe_le_coe_iff.mpr (by linarith))
      calc EReal.exp (-((n + 1 : ℝ) : EReal) * ((sInf (sanovRate P '' Γ) : ℝ≥0∞) : EReal))
          ≤ EReal.exp (-((n + 1 : ℝ) : EReal) * (Real.log (1 / δ) : EReal)) :=
            EReal.exp_monotone hmul
        _ = ENNReal.ofReal (δ ^ (n + 1)) := by
            rw [← EReal.coe_neg, ← EReal.coe_mul, EReal.exp_coe, one_div, Real.log_inv,
              neg_mul_neg, ← Nat.cast_add_one, Real.exp_nat_mul, Real.exp_log hδ]
    exact (hmeas_le.trans hsanov).trans (mul_le_mul_of_nonneg_left hexp_le bot_le)

/-- Asymptotic exponential Sanov KL-sublevel complement bound: for every `P : ProbabilityMeasure α`,
`0 < δ`, and `0 < η`, eventually in `n` the product probability of tuples whose empirical
measure has Sanov rate strictly exceeding `log (1 / δ)` is at most
`exp (-(n + 1) * (log (1 / δ) - η))`. -/
theorem eventually_pi_empiricalMeasure_klDiv_gt_le {α : Type*} [Finite α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (P : ProbabilityMeasure α)
    {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop,
      Measure.pi (fun _ : Fin (n + 1) ↦ (P : Measure α))
          {x | (Real.log (1 / δ) : EReal) < (sanovRate P (empiricalMeasureOfFintype x) : EReal)} ≤
        ENNReal.ofReal (Real.exp (-((n + 1 : ℝ)) * (Real.log (1 / δ) - η))) := by
  cases nonempty_fintype α
  have hlim : Tendsto
      (fun n : ℕ ↦ (Fintype.card α : ℝ) * (((n + 1 : ℝ))⁻¹ * Real.log (n + 2 : ℝ)))
      atTop (𝓝 0) := by
    simpa [mul_zero] using tendsto_const_nhds.mul tendsto_inv_add_one_mul_log_add_two_tc
  filter_upwards [(tendsto_order.mp hlim).2 η hη] with n hn
  refine (pi_empiricalMeasure_klDiv_gt_le P hδ n).trans ?_
  have hn1_pos : (0 : ℝ) < n + 1 := by positivity
  have hn2_pos : (0 : ℝ) < n + 2 := by positivity
  have hpow_eq : ((n + 2 : ℝ≥0∞) ^ Fintype.card α) =
      ENNReal.ofReal (Real.exp ((Fintype.card α : ℝ) * Real.log (n + 2 : ℝ))) := by
    rw [Real.exp_nat_mul, Real.exp_log hn2_pos, ENNReal.ofReal_pow hn2_pos.le]
    simp [ENNReal.ofReal_add]
  have hpow_delta : δ ^ (n + 1) = Real.exp (-((n + 1 : ℝ)) * Real.log (1 / δ)) := by
    rw [one_div, Real.log_inv, neg_mul_neg, ← Nat.cast_add_one, Real.exp_nat_mul, Real.exp_log hδ]
  rw [hpow_eq, hpow_delta, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
  have hmul : (Fintype.card α : ℝ) * Real.log (n + 2 : ℝ) ≤ (n + 1 : ℝ) * η := by
    calc (Fintype.card α : ℝ) * Real.log (n + 2 : ℝ)
        = (n + 1 : ℝ) * ((Fintype.card α : ℝ) * (((n + 1 : ℝ))⁻¹ * Real.log (n + 2 : ℝ))) := by
          field_simp [hn1_pos.ne']
      _ ≤ (n + 1 : ℝ) * η := mul_le_mul_of_nonneg_left hn.le hn1_pos.le
  linarith

end SanovSublevel

/-! ### 3. Auxiliary lemmas for Berger's conditional type-covering lemma -/

section TypeCoverHelpers

private def smoothedPMF {γ : Type*} [Fintype γ] [Nonempty γ] (q : PMF γ) (η : ℝ)
    (hη0 : 0 < η) (hη1 : η < 1) : PMF γ :=
  PMF.ofFintype
    (fun c ↦ ENNReal.ofReal (1 - η) * q c + ENNReal.ofReal η * ((Fintype.card γ : ℝ≥0∞)⁻¹))
    (by
      have hq : ∑ c : γ, q c = 1 := by simpa [tsum_fintype] using q.tsum_coe
      have hcard : (Fintype.card γ : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hq, mul_one,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ENNReal.mul_inv_cancel hcard (ENNReal.natCast_ne_top _), mul_one,
        ← ENNReal.ofReal_add (sub_nonneg.mpr hη1.le) hη0.le]
      simp)

private lemma smoothedPMF_apply_real {γ : Type*} [Fintype γ] [Nonempty γ] (q : PMF γ)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (c : γ) :
    (smoothedPMF q η hη0 hη1 c).toReal = (1 - η) * (q c).toReal + η / Fintype.card γ := by
  have hne1 : ENNReal.ofReal (1 - η) * q c ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (q.apply_ne_top c)
  have hne2 : ENNReal.ofReal η * ((Fintype.card γ : ℝ≥0∞)⁻¹) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr Fintype.card_pos.ne'))
  rw [smoothedPMF, PMF.ofFintype_apply, ENNReal.toReal_add hne1 hne2, ENNReal.toReal_mul,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr hη1.le),
    ENNReal.toReal_ofReal hη0.le, ENNReal.toReal_inv, ENNReal.toReal_natCast, div_eq_mul_inv]

private lemma smoothedPMF_pos_real {γ : Type*} [Fintype γ] [Nonempty γ] (q : PMF γ)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (c : γ) : 0 < (smoothedPMF q η hη0 hη1 c).toReal := by
  rw [smoothedPMF_apply_real]
  linarith [mul_nonneg (sub_nonneg.mpr hη1.le) (ENNReal.toReal_nonneg : 0 ≤ (q c).toReal),
    div_pos hη0 (Nat.cast_pos.mpr Fintype.card_pos : (0 : ℝ) < Fintype.card γ)]

private lemma smoothedPMF_ge_mul {γ : Type*} [Fintype γ] [Nonempty γ] (q : PMF γ)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (c : γ) :
    (1 - η) * (q c).toReal ≤ (smoothedPMF q η hη0 hη1 c).toReal := by
  rw [smoothedPMF_apply_real]
  linarith [div_nonneg hη0.le (Nat.cast_pos.mpr Fintype.card_pos : (0 : ℝ) < Fintype.card γ).le]

private lemma smoothedPMF_ge_unif {γ : Type*} [Fintype γ] [Nonempty γ] (q : PMF γ)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (c : γ) :
    η / Fintype.card γ ≤ (smoothedPMF q η hη0 hη1 c).toReal := by
  rw [smoothedPMF_apply_real]
  linarith [mul_nonneg (sub_nonneg.mpr hη1.le) (ENNReal.toReal_nonneg : 0 ≤ (q c).toReal)]

private lemma pmf_toMeasure_singleton_toReal {γ : Type*} [MeasurableSpace γ]
    [MeasurableSingletonClass γ] (p : PMF γ) (c : γ) :
    (p.toMeasure {c}).toReal = (p c).toReal :=
  congrArg ENNReal.toReal (PMF.toMeasure_apply_singleton p c (measurableSet_singleton c))

private lemma pmf_toMeasure_real_singleton {γ : Type*} [MeasurableSpace γ]
    [MeasurableSingletonClass γ] (p : PMF γ) (c : γ) :
    p.toMeasure.real {c} = (p c).toReal := by
  rw [measureReal_def, pmf_toMeasure_singleton_toReal]

private lemma sum_pmf_real_eq_one {γ : Type*} [Fintype γ] (p : PMF γ) :
    ∑ c : γ, (p c).toReal = 1 := by
  have h1 : ∑ c : γ, p c = 1 := by simpa [tsum_fintype] using p.tsum_coe
  rw [← ENNReal.toReal_sum (fun c _ ↦ p.apply_ne_top c), h1, ENNReal.toReal_one]

private lemma klDiv_pmf_le_smoothed {γ : Type*} [Fintype γ] [Nonempty γ] [MeasurableSpace γ]
    [MeasurableSingletonClass γ] (μ q : PMF γ) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) :
    klDiv μ.toMeasure (smoothedPMF q η hη0 hη1).toMeasure ≤
      klDiv μ.toMeasure q.toMeasure + ENNReal.ofReal (-Real.log (1 - η)) := by
  classical
  let q' := smoothedPMF q η hη0 hη1
  by_cases hac : μ.toMeasure ≪ q.toMeasure
  swap; · rw [klDiv_of_not_ac hac, top_add]; exact le_top
  have hq'_ne0 : ∀ c : γ, q'.toMeasure {c} ≠ 0 := fun c hc ↦ by
    have hpos := smoothedPMF_pos_real q hη0 hη1 c
    rw [← pmf_toMeasure_singleton_toReal, hc, ENNReal.toReal_zero] at hpos
    exact lt_irrefl 0 hpos
  have hkl' : klDiv μ.toMeasure q'.toMeasure = ENNReal.ofReal
      (∑ c : γ, (μ c).toReal * Real.log ((μ c).toReal / (q' c).toReal)) := by
    rw [TauCeti.klDiv_eq_ofReal_sum_log_singleton hq'_ne0]
    simp only [measureReal_def, measure_univ, ENNReal.toReal_one, add_sub_cancel_right]
    congr 1; refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [pmf_toMeasure_singleton_toReal, pmf_toMeasure_singleton_toReal]
  have hsum_llr : (∑ c : γ, μ.toMeasure.real {c} * llr μ.toMeasure q.toMeasure c) =
      ∑ c : γ, (μ c).toReal * Real.log ((μ c).toReal / (q c).toReal) := by
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    by_cases hμc : μ.toMeasure {c} = 0
    · have hμc' : (μ c).toReal = 0 := by
        rw [← pmf_toMeasure_singleton_toReal, hμc, ENNReal.toReal_zero]
      simp [measureReal_def, hμc, hμc']
    · rw [Measure.llr_eq_log_real_div_real_singleton _ _ c (fun h0 ↦ hμc (hac h0))
        (measure_ne_top _ _), pmf_toMeasure_real_singleton, pmf_toMeasure_real_singleton]
  have hkl : klDiv μ.toMeasure q.toMeasure = ENNReal.ofReal
      (∑ c : γ, (μ c).toReal * Real.log ((μ c).toReal / (q c).toReal)) := by
    rw [klDiv_of_ac_of_integrable hac Integrable.of_finite,
      integral_fintype (f := llr μ.toMeasure q.toMeasure) (μ := μ.toMeasure) Integrable.of_finite]
    simp only [measureReal_def, measure_univ, ENNReal.toReal_one, add_sub_cancel_right, smul_eq_mul]
    rw [← hsum_llr]; simp only [measureReal_def]
  have hlog_nonneg : 0 ≤ -Real.log (1 - η) :=
    neg_nonneg.mpr (Real.log_nonpos (sub_nonneg.mpr hη1.le) (by linarith))
  have hkl_nonneg : 0 ≤ ∑ c : γ, (μ c).toReal * Real.log ((μ c).toReal / (q c).toReal) := by
    have hnn := integral_llr_add_sub_measure_univ_nonneg hac (μ := μ.toMeasure)
      (ν := q.toMeasure) Integrable.of_finite
    rw [integral_fintype (f := llr μ.toMeasure q.toMeasure) (μ := μ.toMeasure) Integrable.of_finite]
      at hnn
    simp only [measureReal_def, measure_univ, ENNReal.toReal_one, add_sub_cancel_right, smul_eq_mul]
      at hnn
    rwa [← hsum_llr]
  have hterm : ∑ c : γ, (μ c).toReal * Real.log ((μ c).toReal / (q' c).toReal) ≤
      (∑ c : γ, (μ c).toReal * Real.log ((μ c).toReal / (q c).toReal)) + (-Real.log (1 - η)) := by
    calc ∑ c : γ, (μ c).toReal * Real.log ((μ c).toReal / (q' c).toReal)
        ≤ ∑ c : γ, (μ c).toReal *
            (Real.log ((μ c).toReal / (q c).toReal) + (-Real.log (1 - η))) := by
          refine Finset.sum_le_sum fun c _ ↦ ?_
          by_cases hμc : (μ c).toReal = 0
          · simp [hμc]
          · have hμ_pos : 0 < (μ c).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hμc)
            have hμ_meas : μ.toMeasure {c} ≠ 0 := fun h0 ↦ hμc <| by
              rw [← pmf_toMeasure_singleton_toReal, h0, ENNReal.toReal_zero]
            have hq_pos : 0 < (q c).toReal := by
              rw [← pmf_toMeasure_singleton_toReal]
              exact ENNReal.toReal_pos (fun h0 ↦ hμ_meas (hac h0)) (measure_ne_top _ _)
            have h1η_pos : 0 < 1 - η := sub_pos.mpr hη1
            have hlog_le : Real.log ((μ c).toReal / (q' c).toReal) ≤
                Real.log ((μ c).toReal / (q c).toReal) + (-Real.log (1 - η)) :=
              (Real.log_le_log (div_pos hμ_pos (smoothedPMF_pos_real q hη0 hη1 c))
                (div_le_div_of_nonneg_left hμ_pos.le (mul_pos h1η_pos hq_pos)
                  (smoothedPMF_ge_mul q hη0 hη1 c))).trans_eq <| by
                rw [show (μ c).toReal / ((1 - η) * (q c).toReal) =
                    ((μ c).toReal / (q c).toReal) / (1 - η) by field_simp [hq_pos.ne', h1η_pos.ne'],
                  Real.log_div (div_pos hμ_pos hq_pos).ne' h1η_pos.ne', sub_eq_add_neg]
            exact mul_le_mul_of_nonneg_left hlog_le hμ_pos.le
      _ = (∑ c : γ, (μ c).toReal * Real.log ((μ c).toReal / (q c).toReal)) +
            (-Real.log (1 - η)) := by
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, sum_pmf_real_eq_one,
            one_mul]
  rw [hkl', hkl, ← ENNReal.ofReal_add hkl_nonneg hlog_nonneg]
  exact ENNReal.ofReal_le_ofReal hterm

private lemma klDiv_pmf_eq_negMulLog_sum {γ : Type*} [Fintype γ] [MeasurableSpace γ]
    [MeasurableSingletonClass γ] (V : ProbabilityMeasure γ) {q' : PMF γ}
    (hq' : ∀ c : γ, 0 < (q' c).toReal) :
    (klDiv (V : Measure γ) q'.toMeasure).toReal =
      -(∑ c : γ, Real.negMulLog ((V : Measure γ).real {c})) +
        ∑ c : γ, (V : Measure γ).real {c} * (-Real.log (q' c).toReal) := by
  have hq'_ne0 : ∀ c : γ, q'.toMeasure {c} ≠ 0 := fun c hc ↦ by
    have hp := hq' c
    rw [← pmf_toMeasure_singleton_toReal, hc, ENNReal.toReal_zero] at hp
    exact lt_irrefl 0 hp
  have hac : (V : Measure γ) ≪ q'.toMeasure :=
    TauCeti.absolutelyContinuous_of_forall_singleton_ne_zero hq'_ne0
  have hnn := integral_llr_add_sub_measure_univ_nonneg hac (μ := (V : Measure γ))
    (ν := q'.toMeasure) Integrable.of_finite
  rw [TauCeti.klDiv_eq_ofReal_sum_log_singleton hq'_ne0]
  simp only [measureReal_def, measure_univ, ENNReal.toReal_one, add_sub_cancel_right]
  have hnn_nonneg : 0 ≤ ∑ c : γ, ((V : Measure γ) {c}).toReal *
      Real.log (((V : Measure γ) {c}).toReal / (q'.toMeasure {c}).toReal) := by
    rw [integral_fintype (f := llr (V : Measure γ) q'.toMeasure) (μ := (V : Measure γ))
      Integrable.of_finite] at hnn
    simp only [measureReal_def, measure_univ, ENNReal.toReal_one, add_sub_cancel_right, smul_eq_mul]
      at hnn
    convert hnn using 1
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    by_cases hVc : (V : Measure γ) {c} = 0
    · simp [hVc]
    · rw [Measure.llr_eq_log_real_div_real_singleton _ _ c (hq'_ne0 c) (measure_ne_top _ _),
        measureReal_def, measureReal_def]
  rw [ENNReal.toReal_ofReal hnn_nonneg, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [pmf_toMeasure_singleton_toReal, ← measureReal_def (V : Measure γ) {c}]
  by_cases hVc : (V : Measure γ).real {c} = 0
  · simp [hVc]
  · have hVpos : 0 < (V : Measure γ).real {c} := lt_of_le_of_ne measureReal_nonneg (Ne.symm hVc)
    rw [Real.negMulLog, Real.log_div hVpos.ne' (hq' c).ne']; ring

private lemma exists_l1_delta_klDiv {γ : Type*} [Fintype γ] [Nonempty γ]
    [MeasurableSpace γ] [MeasurableSingletonClass γ] {ν₁ η : ℝ} (hν₁ : 0 < ν₁)
    (hη0 : 0 < η) (hη1 : η < 1) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ (V μ : ProbabilityMeasure γ) (q' : PMF γ),
        (∀ c : γ, η / Fintype.card γ ≤ (q' c).toReal) →
        (∑ c : γ, |(V : Measure γ).real {c} - (μ : Measure γ).real {c}| ≤ δ₀) →
        (klDiv (V : Measure γ) q'.toMeasure).toReal ≤
          (klDiv (μ : Measure γ) q'.toMeasure).toReal + ν₁ / 4 := by
  have hunif : UniformContinuousOn Real.negMulLog (Set.Icc (0 : ℝ) 1) :=
    isCompact_Icc.uniformContinuousOn_of_continuous Real.continuous_negMulLog.continuousOn
  have hεH : 0 < ν₁ / (8 * Fintype.card γ) :=
    div_pos hν₁ (mul_pos (by norm_num) (Nat.cast_pos.mpr Fintype.card_pos))
  obtain ⟨δ_H, hδH_pos, hδH⟩ := Metric.uniformContinuousOn_iff.mp hunif
    (ν₁ / (8 * Fintype.card γ)) hεH
  let Cq : ℝ := Real.log ((Fintype.card γ : ℝ) / η)
  have hCq_pos : 0 < Cq := Real.log_pos <| (one_lt_div hη0).mpr <|
    hη1.trans_le (by exact_mod_cast Fintype.card_pos)
  refine ⟨min (δ_H / 2) (ν₁ / (8 * Cq)), lt_min (half_pos hδH_pos)
    (div_pos hν₁ (mul_pos (by norm_num) hCq_pos)), fun V μ q' hq'_lb hl1 ↦ ?_⟩
  have hq'_pos : ∀ c : γ, 0 < (q' c).toReal := fun c ↦
    (div_pos hη0 (Nat.cast_pos.mpr Fintype.card_pos)).trans_le (hq'_lb c)
  rw [klDiv_pmf_eq_negMulLog_sum V hq'_pos, klDiv_pmf_eq_negMulLog_sum μ hq'_pos]
  have hmem01 : ∀ (ρ : ProbabilityMeasure γ) (c : γ),
      (ρ : Measure γ).real {c} ∈ Set.Icc (0 : ℝ) 1 := fun ρ c ↦ ⟨measureReal_nonneg, by
    rw [ProbabilityMeasure.measureReal_eq_coe_coeFn]; exact_mod_cast ρ.apply_le_one {c}⟩
  have hterm1 : -(∑ c : γ, Real.negMulLog ((V : Measure γ).real {c})) -
      (-(∑ c : γ, Real.negMulLog ((μ : Measure γ).real {c}))) ≤ ν₁ / 8 := by
    rw [sub_neg_eq_add, neg_add_eq_sub, ← Finset.sum_sub_distrib]
    refine (Finset.sum_le_sum (g := fun _ : γ ↦ ν₁ / (8 * Fintype.card γ)) fun c _ ↦ ?_).trans_eq
      ?_
    · have hdist : dist ((μ : Measure γ).real {c}) ((V : Measure γ).real {c}) < δ_H := by
        rw [Real.dist_eq, abs_sub_comm]
        exact (Finset.single_le_sum (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ c)).trans_lt
          (hl1.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδH_pos)))
      have hbound := hδH ((μ : Measure γ).real {c}) (hmem01 μ c)
        ((V : Measure γ).real {c}) (hmem01 V c) hdist
      rw [Real.dist_eq] at hbound; exact (le_abs_self _).trans hbound.le
    · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hc0 : (Fintype.card γ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
      field_simp
  have hterm2 : ∑ c : γ, (V : Measure γ).real {c} * (-Real.log (q' c).toReal) -
      ∑ c : γ, (μ : Measure γ).real {c} * (-Real.log (q' c).toReal) ≤ ν₁ / 8 := by
    rw [← Finset.sum_sub_distrib]
    have hq'_le1 : ∀ c : γ, (q' c).toReal ≤ 1 := fun c ↦ by
      rw [← pmf_toMeasure_singleton_toReal]
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one
        (by simpa using q'.toMeasure.mono (Set.subset_univ _))
    have hlog_bound : ∀ c : γ, 0 ≤ -Real.log (q' c).toReal ∧ -Real.log (q' c).toReal ≤ Cq :=
      fun c ↦ ⟨neg_nonneg.mpr (Real.log_nonpos (hq'_pos c).le (hq'_le1 c)), by
        rw [← Real.log_inv]
        refine Real.log_le_log (inv_pos.mpr (hq'_pos c)) ?_
        rw [inv_le_iff_one_le_mul₀ (hq'_pos c)]
        have h1 := (div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)).mp (hq'_lb c)
        linarith [(one_le_div hη0).mpr h1, show (Fintype.card γ : ℝ) / η * (q' c).toReal =
          (q' c).toReal * Fintype.card γ / η by ring]⟩
    calc ∑ c : γ, ((V : Measure γ).real {c} * (-Real.log (q' c).toReal) -
            (μ : Measure γ).real {c} * (-Real.log (q' c).toReal))
        = ∑ c : γ, ((V : Measure γ).real {c} - (μ : Measure γ).real {c}) *
            (-Real.log (q' c).toReal) := Finset.sum_congr rfl fun c _ ↦ by ring
      _ ≤ (∑ c : γ, |(V : Measure γ).real {c} - (μ : Measure γ).real {c}|) * Cq := by
          rw [Finset.sum_mul]
          refine Finset.sum_le_sum fun c _ ↦ (le_abs_self _).trans <| by
            rw [abs_mul, abs_of_nonneg (hlog_bound c).1]
            exact mul_le_mul_of_nonneg_left (hlog_bound c).2 (abs_nonneg _)
      _ ≤ (ν₁ / (8 * Cq)) * Cq :=
          mul_le_mul_of_nonneg_right (hl1.trans (min_le_right _ _)) hCq_pos.le
      _ = ν₁ / 8 := by field_simp [hCq_pos.ne']
  linarith

private lemma klDiv_compProd_pmf_eq_sum {α γ : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [Finite γ] [MeasurableSpace γ] [MeasurableSingletonClass γ]
    (μ : ProbabilityMeasure α) (κ : α → PMF γ) (q : PMF γ) :
    klDiv ((μ : Measure α) ⊗ₘ pmfKernel κ) ((μ : Measure α).prod q.toMeasure) =
      ∑ a : α, (μ : Measure α) {a} * klDiv (κ a).toMeasure q.toMeasure := by
  rw [← Measure.compProd_const (μ := (μ : Measure α)) (ν := q.toMeasure),
    TauCeti.klDiv_compProd_right, lintegral_fintype]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [pmfKernel_apply, Kernel.const_apply, mul_comm]

private lemma sigma_fin_ext {ι : Type*} {N : ι → ℕ} {S : ι → Set ℕ}
    (e : ∀ p : ι, Fin (N p) ≃ {i : ℕ // i ∈ S p}) :
    ∀ (p₁ p₂ : ι) (_ : p₁ = p₂) (i : ℕ) (hi₁ : i ∈ S p₁) (hi₂ : i ∈ S p₂),
      (⟨p₁, (e p₁).symm ⟨i, hi₁⟩⟩ : Σ q, Fin (N q)) = ⟨p₂, (e p₂).symm ⟨i, hi₂⟩⟩ := by
  rintro p₁ _ rfl i hi₁ hi₂; rfl

private def blockSigmaEquiv {α β : Type*} [DecidableEq (α × β)] {m : ℕ}
    (x : Fin m → α × β)
    (e : ∀ p : α × β, Fin ((Finset.univ.filter fun i : Fin m ↦ x i = p).card) ≃
      {i : Fin m // i ∈ Finset.univ.filter fun i : Fin m ↦ x i = p}) :
    (Σ p : α × β, Fin ((Finset.univ.filter fun i : Fin m ↦ x i = p).card)) ≃ Fin m where
  toFun := fun ⟨p, j⟩ ↦ (e p j).1
  invFun := fun i ↦ ⟨x i, (e (x i)).symm ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩⟩
  left_inv := fun ⟨p, j⟩ ↦ by
    have hxp : x (e p j).1 = p := (Finset.mem_filter.mp (e p j).2).2
    let e' : ∀ q : α × β, Fin ((Finset.univ.filter fun i : Fin m ↦ x i = q).card) ≃
        {k : ℕ // k ∈ {k : ℕ | ∃ i : Fin m, i.val = k ∧ x i = q}} :=
      fun q ↦ (e q).trans
        { toFun := fun ⟨i, hi⟩ ↦ ⟨i.val, ⟨i, rfl, (Finset.mem_filter.mp hi).2⟩⟩
          invFun := fun ⟨k, hk⟩ ↦ ⟨⟨k, hk.choose_spec.1 ▸ hk.choose.isLt⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              have h1 := hk.choose_spec.2
              have h2 : (⟨k, hk.choose_spec.1 ▸ hk.choose.isLt⟩ : Fin m) = hk.choose :=
                Fin.ext hk.choose_spec.1.symm
              rwa [h2]⟩⟩
          left_inv := fun ⟨_, _⟩ ↦ Subtype.ext rfl
          right_inv := fun ⟨_, _⟩ ↦ Subtype.ext rfl }
    simpa [e'] using sigma_fin_ext e' (x (e p j).1) p hxp ((e p j).1 : ℕ)
      ⟨(e p j).1, rfl, rfl⟩ ⟨(e p j).1, rfl, hxp⟩
  right_inv := fun i ↦ by simp

private lemma pi_block_product_typeClass {α β γ : Type*} [Finite α] [Finite β] [Finite γ]
    [MeasurableSpace γ] [MeasurableSingletonClass γ] [DecidableEq (α × β)] {m : ℕ}
    (x : Fin m → α × β) (H : Finset (α × β)) (μ : Measure γ) [IsProbabilityMeasure μ]
    (hpos : ∀ p ∈ H, 1 ≤ (Finset.univ.filter fun i : Fin m ↦ x i = p).card)
    (e : ∀ p : α × β, Fin ((Finset.univ.filter fun i : Fin m ↦ x i = p).card) ≃
      {i : Fin m // i ∈ Finset.univ.filter fun i : Fin m ↦ x i = p})
    (V : α × β → ProbabilityMeasure γ) :
    (Measure.pi fun _ : Fin m ↦ μ)
        {y : Fin m → γ | ∀ p (hp : p ∈ H),
          (fun j : Fin ((Finset.univ.filter fun i : Fin m ↦ x i = p).card - 1 + 1) ↦
            y (e p (j.cast (Nat.sub_add_cancel (hpos p hp))))) ∈
            typeClass ((Finset.univ.filter fun i : Fin m ↦ x i = p).card - 1) (V p)} =
      ∏ p ∈ H, (Measure.pi fun _ :
        Fin ((Finset.univ.filter fun i : Fin m ↦ x i = p).card - 1 + 1) ↦ μ)
          (typeClass ((Finset.univ.filter fun i : Fin m ↦ x i = p).card - 1) (V p)) := by
  classical
  cases nonempty_fintype α; cases nonempty_fintype β; cases nonempty_fintype γ
  let N (p : α × β) : ℕ := (Finset.univ.filter fun i ↦ x i = p).card
  let Φ := blockSigmaEquiv x e
  let B (p : α × β) : Set (Fin (N p) → γ) :=
    if hp : p ∈ H then
      {u | (fun j : Fin (N p - 1 + 1) ↦ u (j.cast (Nat.sub_add_cancel (hpos p hp)))) ∈
        typeClass (N p - 1) (V p)}
    else Set.univ
  let G : Set (Fin m → γ) :=
    {y | ∀ p (hp : p ∈ H),
      (fun j : Fin (N p - 1 + 1) ↦ y (e p (j.cast (Nat.sub_add_cancel (hpos p hp))))) ∈
        typeClass (N p - 1) (V p)}
  have hpi_sum : ∀ {k : ℕ} (T : Set (Fin k → γ)) [DecidablePred (· ∈ T)],
      (Measure.pi fun _ : Fin k ↦ μ) T =
        ∑ u ∈ Finset.univ.filter (· ∈ T), ∏ j : Fin k, μ {u j} := fun T _ ↦ by
    have hfin : T.Finite := Set.toFinite T
    have hfs : hfin.toFinset = Finset.univ.filter (· ∈ T) := by ext u; simp
    conv_lhs => rw [← hfin.coe_toFinset, ← sum_measure_singleton, hfs]
    exact Finset.sum_congr rfl fun u _ ↦ Measure.pi_singleton _ _
  let Ψ : (Fin m → γ) ≃ (∀ p : α × β, Fin (N p) → γ) :=
    (Equiv.piCongrLeft (fun _ ↦ γ) Φ).symm.trans (Equiv.piCurry (fun _ _ ↦ γ))
  let GF : Finset (Fin m → γ) := Finset.univ.filter (· ∈ G)
  let BF (p : α × β) : Finset (Fin (N p) → γ) := Finset.univ.filter (· ∈ B p)
  have hΨ_mem : ∀ y : Fin m → γ, y ∈ GF ↔ Ψ y ∈ Fintype.piFinset BF := fun y ↦ by
    simp only [GF, BF, Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset,
      G, B, Ψ, Equiv.trans_apply, Equiv.piCurry_apply, Φ, blockSigmaEquiv]
    refine ⟨fun hy p ↦ ?_, fun hy p hp ↦ ?_⟩
    · split_ifs with hp
      · exact hy p hp
      · exact Set.mem_univ _
    · have h := hy p; simp only [hp, ↓reduceDIte, Set.mem_ofPred_eq] at h; exact h
  have hΨ_prod : ∀ y : Fin m → γ,
      ∏ i : Fin m, μ {y i} = ∏ p : α × β, ∏ j : Fin (N p), μ {Ψ y p j} := fun y ↦ by
    rw [← Φ.prod_comp, Fintype.prod_sigma]; rfl
  rw [hpi_sum G]
  calc ∑ y ∈ GF, ∏ i : Fin m, μ {y i}
      = ∑ y ∈ GF, ∏ p : α × β, ∏ j : Fin (N p), μ {Ψ y p j} :=
        Finset.sum_congr rfl fun y _ ↦ hΨ_prod y
    _ = ∑ z ∈ Fintype.piFinset BF, ∏ p : α × β, ∏ j : Fin (N p), μ {z p j} :=
        Finset.sum_bij (fun y _ ↦ Ψ y) (fun y hy ↦ (hΨ_mem y).mp hy)
          (fun _ _ _ _ h ↦ Ψ.injective h)
          (fun z hz ↦ ⟨Ψ.symm z, (hΨ_mem _).mpr
            (by rw [Equiv.apply_symm_apply]; exact hz), by simp⟩)
          fun _ _ ↦ rfl
    _ = ∏ p : α × β, ∑ u ∈ BF p, ∏ j : Fin (N p), μ {u j} :=
        (Finset.prod_univ_sum BF (fun p u ↦ ∏ j : Fin (N p), μ {u j})).symm
    _ = ∏ p : α × β, if hp : p ∈ H then
          (Measure.pi fun _ : Fin (N p - 1 + 1) ↦ μ) (typeClass (N p - 1) (V p))
        else 1 := by
        refine Finset.prod_congr rfl fun p _ ↦ ?_
        split_ifs with hp
        · rw [hpi_sum (typeClass (N p - 1) (V p))]
          let castEq : (Fin (N p - 1 + 1) → γ) ≃ (Fin (N p) → γ) :=
            Equiv.piCongrLeft (fun _ ↦ γ) (finCongr (Nat.sub_add_cancel (hpos p hp)))
          refine Finset.sum_bij (fun u _ ↦ castEq.symm u) ?_
            (fun _ _ _ _ h ↦ castEq.symm.injective h) ?_ ?_
          · intro u hu
            simp only [BF, Finset.mem_filter, Finset.mem_univ, true_and, B, hp, ↓reduceDIte,
              Set.mem_ofPred_eq] at hu
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hu
          · intro v hv
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
            refine ⟨castEq v, ?_, by simp⟩
            simp only [BF, Finset.mem_filter, Finset.mem_univ, true_and, B, hp, ↓reduceDIte,
              Set.mem_ofPred_eq]
            convert hv using 1
            ext j; exact Equiv.piCongrLeft_apply_apply (fun _ ↦ γ) (finCongr _) v j
          · intro u _; rw [← (finCongr (Nat.sub_add_cancel (hpos p hp))).prod_comp]; rfl
        · have hB_univ : BF p = Finset.univ := by ext u; simp [BF, B, hp]
          have hT : (Measure.pi fun _ : Fin (N p) ↦ μ) Set.univ = 1 := measure_univ
          rw [hpi_sum (Set.univ : Set (Fin (N p) → γ))] at hT; simpa [hB_univ] using hT
    _ = ∏ p ∈ H, (Measure.pi fun _ : Fin (N p - 1 + 1) ↦ μ) (typeClass (N p - 1) (V p)) := by
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ H),
          Finset.prod_eq_one (s := Finset.univ.filter (· ∉ H))
            fun p hp ↦ by simp only [(Finset.mem_filter.mp hp).2, ↓reduceDIte],
          mul_one, show Finset.univ.filter (· ∈ H) = H by ext p; simp]
        exact Finset.prod_congr rfl fun p hp ↦ by simp only [hp, ↓reduceDIte]

private lemma greedy_cover {X Y : Type*} [Fintype Y] [Nonempty Y]
    (T : Finset X) (w : Y → ℝ) (hw0 : ∀ y, 0 ≤ w y) (hw1 : ∑ y, w y = 1)
    (C : X → Finset Y) {p₀ : ℝ} (hp₁ : p₀ ≤ 1)
    (hcov : ∀ x ∈ T, p₀ ≤ ∑ y ∈ C x, w y) :
    ∀ k : ℕ, ∃ (U : Finset X) (code : Fin k → Y),
      U ⊆ T ∧ (∀ x ∈ T, x ∉ U → ∃ j : Fin k, code j ∈ C x) ∧
        (U.card : ℝ) ≤ (1 - p₀) ^ k * (T.card : ℝ) := by
  classical
  intro k
  induction k with
  | zero => refine ⟨T, Fin.elim0, Subset.rfl, fun x hx hn ↦ (hn hx).elim, by simp⟩
  | succ k ih =>
    obtain ⟨U, code, hUT, hcovered, hcard⟩ := ih
    rcases U.eq_empty_or_nonempty with rfl | hU
    · refine ⟨∅, Fin.snoc code (Classical.arbitrary Y), Finset.empty_subset _, fun x hx _ ↦ ?_, ?_⟩
      · obtain ⟨j, hj⟩ := hcovered x hx (Finset.notMem_empty x)
        exact ⟨j.castSucc, by simpa using hj⟩
      · simpa using mul_nonneg (pow_nonneg (sub_nonneg.mpr hp₁) _) (Nat.cast_nonneg _)
    · have hsum_ge : p₀ * (U.card : ℝ) ≤
          ∑ y : Y, w y * ((U.filter fun x ↦ y ∈ C x).card : ℝ) :=
        calc p₀ * (U.card : ℝ)
            = ∑ _x ∈ U, p₀ := by rw [Finset.sum_const, nsmul_eq_mul]; ring
          _ ≤ ∑ x ∈ U, ∑ y ∈ C x, w y := Finset.sum_le_sum fun x hx ↦ hcov x (hUT hx)
          _ = ∑ x ∈ U, ∑ y : Y, (if y ∈ C x then w y else 0) :=
              Finset.sum_congr rfl fun x _ ↦ by
                rw [← Finset.sum_filter (p := fun y ↦ y ∈ C x)]; congr 1; ext y; simp
          _ = ∑ y : Y, ∑ x ∈ U, (if y ∈ C x then w y else 0) := Finset.sum_comm
          _ = ∑ y : Y, w y * ((U.filter fun x ↦ y ∈ C x).card : ℝ) :=
              Finset.sum_congr rfl fun y _ ↦ by
                rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      obtain ⟨y₀, hy₀⟩ : ∃ y₀ : Y, p₀ * (U.card : ℝ) ≤ ((U.filter fun x ↦ y₀ ∈ C x).card : ℝ) := by
        by_contra! hlt
        obtain ⟨y₁, hy₁⟩ : ∃ y₁ : Y, 0 < w y₁ := by
          by_contra! hle
          linarith [Finset.sum_eq_zero fun y (_ : y ∈ Finset.univ) ↦ le_antisymm (hle y) (hw0 y)]
        have hsum_lt := Finset.sum_lt_sum (s := Finset.univ)
          (fun y _ ↦ mul_le_mul_of_nonneg_left (hlt y).le (hw0 y))
          ⟨y₁, Finset.mem_univ y₁, mul_lt_mul_of_pos_left (hlt y₁) hy₁⟩
        rw [← Finset.sum_mul, hw1, one_mul] at hsum_lt; linarith
      let U' := U.filter fun x ↦ y₀ ∉ C x
      refine ⟨U', Fin.snoc code y₀, (Finset.filter_subset _ _).trans hUT, fun x hx hn ↦ ?_, ?_⟩
      · by_cases hxU : x ∈ U
        · exact ⟨Fin.last k, by
            simpa using by_contra fun hny ↦ hn (Finset.mem_filter.mpr ⟨hxU, hny⟩)⟩
        · obtain ⟨j, hj⟩ := hcovered x hx hxU; exact ⟨j.castSucc, by simp [Fin.snoc_castSucc, hj]⟩
      · have hsplit : (U.filter fun x ↦ y₀ ∈ C x).card + U'.card = U.card := by
          simpa [U'] using Finset.card_filter_add_card_filter_not (s := U) (p := fun x ↦ y₀ ∈ C x)
        have hcard_U' : (U'.card : ℝ) = (U.card : ℝ) - ((U.filter fun x ↦ y₀ ∈ C x).card : ℝ) := by
          exact_mod_cast (by omega : (U'.card : ℤ) = U.card - (U.filter fun x ↦ y₀ ∈ C x).card)
        calc (U'.card : ℝ)
            ≤ (U.card : ℝ) - p₀ * (U.card : ℝ) := by linarith
          _ = (1 - p₀) * (U.card : ℝ) := by ring
          _ ≤ (1 - p₀) * ((1 - p₀) ^ k * (T.card : ℝ)) :=
              mul_le_mul_of_nonneg_left hcard (sub_nonneg.mpr hp₁)
          _ = (1 - p₀) ^ (k + 1) * (T.card : ℝ) := by rw [pow_succ']; ring

private lemma eventually_typeCover_m {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (Md δ₀ ν₁ ν₂ : ℝ) (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (hδ₀ : 0 < δ₀) :
    ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ m ≥ m₀,
      3 * Md * (Fintype.card (α × β) : ℝ) * (Fintype.card γ : ℝ) / Real.sqrt (m : ℝ) ≤ ν₂ ∧
      (Fintype.card γ : ℝ) / Real.sqrt (m : ℝ) ≤ δ₀ ∧
      (Fintype.card (α × β) : ℝ) * (Fintype.card γ : ℝ) * Real.log ((m : ℝ) + 1) ≤
        (m : ℝ) * (ν₁ / 4) ∧
      (m : ℝ) * Real.log (Fintype.card (α × β) : ℝ) + 2 ≤ Real.exp ((m : ℝ) * (ν₁ / 4)) := by
  let A : ℝ := Fintype.card (α × β)
  let C : ℝ := Fintype.card γ
  have hsqrt : Tendsto (fun m : ℕ ↦ Real.sqrt (m : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have h2 : ∀ᶠ m : ℕ in atTop, 3 * Md * A * C / Real.sqrt (m : ℝ) ≤ ν₂ :=
    ((tendsto_order.mp (tendsto_const_nhds.div_atTop hsqrt)).2 ν₂ hν₂).mono fun _ h ↦ h.le
  have h3 : ∀ᶠ m : ℕ in atTop, C / Real.sqrt (m : ℝ) ≤ δ₀ :=
    ((tendsto_order.mp (tendsto_const_nhds.div_atTop hsqrt)).2 δ₀ hδ₀).mono fun _ h ↦ h.le
  have h4 : ∀ᶠ m : ℕ in atTop, A * C * Real.log ((m : ℝ) + 1) ≤ (m : ℝ) * (ν₁ / 4) := by
    have hlog_div : Tendsto (fun m : ℕ ↦ Real.log ((m : ℝ) + 1) / ((m : ℝ) + 1)) atTop (𝓝 0) :=
      (by simpa [Real.rpow_one] using
        Real.tendsto_pow_log_div_mul_add_atTop (a := 1) (b := 0) 1 one_ne_zero :
          Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0)).comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hratio : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1) / (m : ℝ)) atTop (𝓝 (1 + 0)) :=
      (tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)).congr' <|
        (eventually_ge_atTop 1).mono fun m hm ↦ by
          have : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          simp only [Function.comp_apply]; field_simp
    have hprod : Tendsto (fun m : ℕ ↦ A * C * (Real.log ((m : ℝ) + 1) / (m : ℝ))) atTop (𝓝 0) := by
      have h0 := tendsto_const_nhds.mul (hlog_div.mul hratio) (a := A * C)
      rw [zero_mul, mul_zero] at h0
      refine h0.congr' ((eventually_ge_atTop 1).mono fun m hm ↦ ?_)
      have : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have : (m : ℝ) + 1 ≠ 0 := by positivity
      field_simp
    filter_upwards [eventually_ge_atTop 1, (tendsto_order.mp hprod).2 (ν₁ / 4) (by linarith)]
      with m hm hle
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    calc A * C * Real.log ((m : ℝ) + 1)
        = (m : ℝ) * (A * C * (Real.log ((m : ℝ) + 1) / (m : ℝ))) := by field_simp [hm_pos.ne']
      _ ≤ (m : ℝ) * (ν₁ / 4) := mul_le_mul_of_nonneg_left hle.le hm_pos.le
  have h5 : ∀ᶠ m : ℕ in atTop, (m : ℝ) * Real.log A + 2 ≤ Real.exp ((m : ℝ) * (ν₁ / 4)) := by
    have hrate : Tendsto (fun m : ℕ ↦ (m : ℝ) * (ν₁ / 4)) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_const (by linarith)
    have ht1 : Tendsto (fun m : ℕ ↦ (m : ℝ) * (ν₁ / 4) * Real.exp (-((m : ℝ) * (ν₁ / 4))))
        atTop (𝓝 0) := by
      simpa [Function.comp_def] using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hrate
    have ht2 : Tendsto (fun m : ℕ ↦ (m : ℝ) * Real.exp (-((m : ℝ) * (ν₁ / 4)))) atTop (𝓝 0) := by
      have h0 := tendsto_const_nhds.mul ht1 (a := 4 / ν₁)
      rw [mul_zero] at h0; exact h0.congr fun m ↦ by field_simp [hν₁.ne']
    have ht_all : Tendsto (fun m : ℕ ↦
        ((m : ℝ) * Real.log A + 2) * Real.exp (-((m : ℝ) * (ν₁ / 4)))) atTop (𝓝 0) := by
      have h0 := (tendsto_const_nhds.mul ht2 (a := Real.log A)).add
        (tendsto_const_nhds.mul (Real.tendsto_exp_neg_atTop_nhds_zero.comp hrate) (a := 2))
      rw [mul_zero, mul_zero, add_zero] at h0
      exact h0.congr fun m ↦ by dsimp [Function.comp_def]; ring
    filter_upwards [(tendsto_order.mp ht_all).2 1 one_pos] with m hm
    calc (m : ℝ) * Real.log A + 2
        = (((m : ℝ) * Real.log A + 2) * Real.exp (-((m : ℝ) * (ν₁ / 4)))) *
            Real.exp ((m : ℝ) * (ν₁ / 4)) := by
          rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      _ ≤ 1 * Real.exp ((m : ℝ) * (ν₁ / 4)) := mul_le_mul_of_nonneg_right hm.le (Real.exp_pos _).le
      _ = Real.exp ((m : ℝ) * (ν₁ / 4)) := one_mul _
  obtain ⟨m₀, hm₀⟩ :=
    ((eventually_ge_atTop 1).and (h2.and (h3.and (h4.and h5)))).exists_forall_of_atTop
  exact ⟨m₀, (hm₀ m₀ le_rfl).1, fun m hm ↦ (hm₀ m hm).2⟩

private lemma type_card_eq_of_mem_typeClass {α β : Type*}
    [MeasurableSpace α] [MeasurableSingletonClass α] [MeasurableSpace β]
    [MeasurableSingletonClass β] [DecidableEq (α × β)]
    {m : ℕ} {Q : ProbabilityMeasure (α × β)}
    (x : Fin m → α × β) (hcast : m - 1 + 1 = m) (hx : x ∘ Fin.cast hcast ∈ typeClass (m - 1) Q)
    (p : α × β) :
    (Q : Measure (α × β)).real {p} =
      ((Finset.univ.filter fun i : Fin m ↦ x i = p).card : ℝ) / m := by
  have hx' : empiricalMeasureOfFintype (x ∘ Fin.cast hcast) = Q := mem_typeClass_iff.mp hx
  rw [← hx', measureReal_def, empiricalMeasureOfFintype_apply (measurableSet_singleton p),
    Fintype.card_fin, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    show ((m - 1 + 1 : ℕ) : ℝ) = (m : ℝ) by exact_mod_cast hcast]
  have hsum_eq : (∑ i : Fin (m - 1 + 1),
      ({p} : Set (α × β)).indicator (1 : α × β → ℝ≥0∞) ((x ∘ Fin.cast hcast) i)) =
      ((Finset.univ.filter fun i : Fin m ↦ x i = p).card : ℝ≥0∞) := by
    have hcomp : (∑ i : Fin (m - 1 + 1),
        ({p} : Set (α × β)).indicator (1 : α × β → ℝ≥0∞) ((x ∘ Fin.cast hcast) i)) =
        ∑ i : Fin m, ({p} : Set (α × β)).indicator (1 : α × β → ℝ≥0∞) (x i) :=
      (finCongr hcast).sum_comp fun i : Fin m ↦
        ({p} : Set (α × β)).indicator (1 : α × β → ℝ≥0∞) (x i)
    rw [hcomp, Finset.card_filter]; push_cast
    exact Finset.sum_congr rfl fun i _ ↦ by by_cases hxi : x i = p <;> simp [hxi]
  rw [hsum_eq, ENNReal.toReal_natCast, inv_mul_eq_div]

private lemma type_count_eq_round {α β : Type*}
    [MeasurableSpace α] [MeasurableSingletonClass α] [MeasurableSpace β]
    [MeasurableSingletonClass β] [DecidableEq (α × β)]
    {m : ℕ} (hm1 : 1 ≤ m) {Q : ProbabilityMeasure (α × β)}
    (x : Fin m → α × β) (hcast : m - 1 + 1 = m) (hx : x ∘ Fin.cast hcast ∈ typeClass (m - 1) Q)
    (p : α × β) :
    (Finset.univ.filter fun i : Fin m ↦ x i = p).card =
      ⌊(m : ℝ) * (Q : Measure (α × β)).real {p} + (1 / 2 : ℝ)⌋₊ := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
  rw [type_card_eq_of_mem_typeClass x hcast hx p, mul_div_cancel₀ _ hm_pos.ne']
  symm; rw [Nat.floor_eq_iff (by positivity)]
  constructor <;> linarith

private lemma block_distortion_le {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [Nonempty α] [Nonempty β] [Nonempty γ]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSingletonClass γ]
    [DecidableEq (α × β)]
    {m : ℕ} (hm1 : 1 ≤ m) (d : α → β → γ → ℝ) {Md : ℝ}
    (hMd_bound : ∀ a b c, |d a b c| ≤ Md) (Q : ProbabilityMeasure (α × β))
    (κ : α → PMF γ) {ε ν₂ : ℝ}
    (hdist : ∑ p : α × β, (Q : Measure (α × β)).real {p} *
      ∑ c : γ, (κ p.1 c).toReal * d p.1 p.2 c ≤ ε)
    (hbound_dist : 3 * Md * (Fintype.card (α × β) : ℝ) * (Fintype.card γ : ℝ) /
      Real.sqrt (m : ℝ) ≤ ν₂)
    (N : α × β → ℕ) (hQ_real_eq : ∀ p, (Q : Measure (α × β)).real {p} = (N p : ℝ) / m)
    (H : Finset (α × β)) (hH_def : H = Finset.univ.filter fun p ↦ Real.sqrt (m : ℝ) < (N p : ℝ))
    (hN_ge_one : ∀ p ∈ H, 1 ≤ N p) (V : α × β → ProbabilityMeasure γ)
    (hV_l1 : ∀ p ∈ H, ∑ c : γ, |(V p : Measure γ).real {c} - (κ p.1).toMeasure.real {c}| ≤
      (Fintype.card γ : ℝ) / (N p : ℝ))
    (x : Fin m → α × β) (hcard_x : ∀ p, (Finset.univ.filter fun i : Fin m ↦ x i = p).card = N p)
    (ex : ∀ p : α × β, Fin (N p) ≃ {i : Fin m // i ∈ Finset.univ.filter fun i : Fin m ↦ x i = p})
    (y : Fin m → γ)
    (hyGx : ∀ p (hp : p ∈ H),
      (fun j : Fin ((Finset.univ.filter fun i : Fin m ↦ x i = p).card - 1 + 1) ↦
        y (ex p (j.cast ((Nat.sub_add_cancel (by rw [hcard_x p]; exact hN_ge_one p hp)).trans
          (hcard_x p))))) ∈
        typeClass ((Finset.univ.filter fun i : Fin m ↦ x i = p).card - 1) (V p)) :
    ((1 : ℝ) / m) * ∑ i : Fin m, d (x i).1 (x i).2 (y i) ≤ ε + ν₂ := by
  classical
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
  let ex' : ∀ p : α × β, Fin ((Finset.univ.filter fun i : Fin m ↦ x i = p).card) ≃
      {i : Fin m // i ∈ Finset.univ.filter fun i : Fin m ↦ x i = p} :=
    fun p ↦ (finCongr (hcard_x p)).trans (ex p)
  let Φx := blockSigmaEquiv x ex'
  have hsum_y : ∑ i : Fin m, d (x i).1 (x i).2 (y i) =
      ∑ p : α × β, ∑ j : Fin (N p), d p.1 p.2 (y (ex p j).1) := by
    rw [← Φx.sum_comp, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← (finCongr (hcard_x p)).sum_comp]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hxp : x (ex p (j.cast (hcard_x p))).1 = p :=
      (Finset.mem_filter.mp (ex p (j.cast (hcard_x p))).2).2
    simp only [Φx, blockSigmaEquiv, Equiv.coe_fn_mk, ex', Equiv.trans_apply, finCongr_apply]
    rw [hxp]
  have hsum_exp : (m : ℝ) * (∑ p : α × β, (Q : Measure (α × β)).real {p} *
      ∑ c : γ, (κ p.1 c).toReal * d p.1 p.2 c) =
      ∑ p : α × β, (N p : ℝ) * ∑ c : γ, (κ p.1 c).toReal * d p.1 p.2 c := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← mul_assoc, hQ_real_eq p]; congr 1; field_simp [hm_pos.ne']
  have hdiff_H : ∀ p ∈ H,
      ∑ j : Fin (N p), d p.1 p.2 (y (ex p j).1) -
        (N p : ℝ) * ∑ c : γ, (κ p.1 c).toReal * d p.1 p.2 c ≤ Md * (Fintype.card γ : ℝ) := by
    intro p hp
    have hc_eq' : (Finset.univ.filter fun i : Fin m ↦ x i = p).card - 1 + 1 = N p :=
      (Nat.sub_add_cancel (by rw [hcard_x p]; exact hN_ge_one p hp)).trans (hcard_x p)
    let up : Fin ((Finset.univ.filter fun i : Fin m ↦ x i = p).card - 1 + 1) → γ :=
      fun j ↦ y (ex p (j.cast hc_eq'))
    have hV_eq : empiricalMeasureOfFintype up = V p := mem_typeClass_iff.mp (hyGx p hp)
    have hint : ∑ j : Fin (N p), d p.1 p.2 (y (ex p j).1) =
        (N p : ℝ) * ∑ c : γ, (V p : Measure γ).real {c} * d p.1 p.2 c := by
      have h1 : ∑ j : Fin (N p), d p.1 p.2 (y (ex p j).1) =
          ∑ j : Fin ((Finset.univ.filter fun i : Fin m ↦ x i = p).card - 1 + 1),
            d p.1 p.2 (up j) := by rw [← (finCongr hc_eq').sum_comp]; rfl
      have h2 := integral_empiricalMeasureOfFintype (x := up) (f := fun c ↦ d p.1 p.2 c)
        StronglyMeasurable.of_discrete
      have hcard_real : (((Finset.univ.filter fun i : Fin m ↦ x i = p).card - 1 + 1 : ℕ) : ℝ) =
          (N p : ℝ) := by exact_mod_cast hc_eq'
      rw [hV_eq, integral_fintype (f := fun c ↦ d p.1 p.2 c) Integrable.of_finite,
        Fintype.card_fin, hcard_real] at h2
      simp_rw [smul_eq_mul] at h2
      have hNp_pos : (0 : ℝ) < N p := Nat.cast_pos.mpr (hN_ge_one p hp)
      rw [h1, show ∑ j, d p.1 p.2 (up j) =
        (N p : ℝ) * ∑ c : γ, (V p : Measure γ).real {c} * d p.1 p.2 c by
        rw [h2, ← mul_assoc, mul_inv_cancel₀ hNp_pos.ne', one_mul]]
    rw [hint, ← mul_sub]
    calc (N p : ℝ) * (∑ c : γ, (V p : Measure γ).real {c} * d p.1 p.2 c -
          ∑ c : γ, (κ p.1 c).toReal * d p.1 p.2 c)
        = (N p : ℝ) * ∑ c : γ, ((V p : Measure γ).real {c} - (κ p.1 c).toReal) * d p.1 p.2 c := by
          congr 1; rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun c _ ↦ by ring
      _ ≤ (N p : ℝ) * ((∑ c : γ, |(V p : Measure γ).real {c} - (κ p.1 c).toReal|) * Md) := by
          rw [Finset.sum_mul]
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ ↦ ?_) (Nat.cast_nonneg _)
          exact (le_abs_self _).trans <| by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hMd_bound p.1 p.2 c) (abs_nonneg _)
      _ ≤ (N p : ℝ) * (((Fintype.card γ : ℝ) / (N p : ℝ)) * Md) := by
          gcongr
          · exact (abs_nonneg _).trans (hMd_bound p.1 p.2 (Classical.arbitrary γ))
          · simpa [pmf_toMeasure_real_singleton] using hV_l1 p hp
      _ = Md * (Fintype.card γ : ℝ) := by
          have hNp_ne : (N p : ℝ) ≠ 0 := (Nat.cast_pos.mpr (hN_ge_one p hp)).ne'
          field_simp
  have hdiff_notH : ∀ p ∉ H,
      ∑ j : Fin (N p), d p.1 p.2 (y (ex p j).1) -
        (N p : ℝ) * ∑ c : γ, (κ p.1 c).toReal * d p.1 p.2 c ≤ 2 * Md * Real.sqrt (m : ℝ) := by
    intro p hp
    have hNp_le : (N p : ℝ) ≤ Real.sqrt (m : ℝ) := by simpa [hH_def] using hp
    have h1 : ∑ j : Fin (N p), d p.1 p.2 (y (ex p j).1) ≤ (N p : ℝ) * Md :=
      (Finset.sum_le_sum fun j _ ↦ (le_abs_self _).trans (hMd_bound _ _ _)).trans_eq (by simp)
    have hsum_c : -Md ≤ ∑ c : γ, (κ p.1 c).toReal * d p.1 p.2 c :=
      (by rw [← Finset.sum_mul, sum_pmf_real_eq_one, one_mul] :
        -Md = ∑ c : γ, (κ p.1 c).toReal * (-Md)).trans_le <|
        Finset.sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_left
          (by linarith [neg_le_abs (d p.1 p.2 c), hMd_bound p.1 p.2 c]) ENNReal.toReal_nonneg
    have h2 : -(N p : ℝ) * Md ≤ (N p : ℝ) * ∑ c : γ, (κ p.1 c).toReal * d p.1 p.2 c := by
      nlinarith [Nat.cast_nonneg (α := ℝ) (N p)]
    have hMd_nn : 0 ≤ Md := (abs_nonneg _).trans (hMd_bound p.1 p.2 (Classical.arbitrary γ))
    linarith [mul_le_mul_of_nonneg_left hNp_le (by linarith : 0 ≤ 2 * Md)]
  have hsqrt_le_m : Real.sqrt (m : ℝ) ≤ (m : ℝ) := by
    have h1 : (1 : ℝ) ≤ Real.sqrt (m : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hm1)
    nlinarith [Real.mul_self_sqrt hm_pos.le]
  have hsqrt_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
  have hMd_nonneg : 0 ≤ Md := (abs_nonneg _).trans
    (hMd_bound (Classical.arbitrary α) (Classical.arbitrary β) (Classical.arbitrary γ))
  have htotal_diff : ∑ i : Fin m, d (x i).1 (x i).2 (y i) - (m : ℝ) * ε ≤ (m : ℝ) * ν₂ := by
    have hle_sum : ∑ i : Fin m, d (x i).1 (x i).2 (y i) - (m : ℝ) * ε ≤
        ∑ p : α × β, (∑ j : Fin (N p), d p.1 p.2 (y (ex p j).1) -
          (N p : ℝ) * ∑ c : γ, (κ p.1 c).toReal * d p.1 p.2 c) := by
      have h1 : ∑ i : Fin m, d (x i).1 (x i).2 (y i) - (m : ℝ) * ε ≤
          ∑ p : α × β, ∑ j : Fin (N p), d p.1 p.2 (y (ex p j).1) -
            (m : ℝ) * ∑ p : α × β, (Q : Measure (α × β)).real {p} *
              ∑ c : γ, (κ p.1 c).toReal * d p.1 p.2 c := by
        rw [hsum_y]; exact sub_le_sub_left (mul_le_mul_of_nonneg_left hdist hm_pos.le) _
      rwa [hsum_exp, ← Finset.sum_sub_distrib] at h1
    calc ∑ i : Fin m, d (x i).1 (x i).2 (y i) - (m : ℝ) * ε
        ≤ ∑ p ∈ H, (∑ j : Fin (N p), d p.1 p.2 (y (ex p j).1) -
            (N p : ℝ) * ∑ c : γ, (κ p.1 c).toReal * d p.1 p.2 c) +
          ∑ p ∈ Finset.univ.filter (· ∉ H), (∑ j : Fin (N p), d p.1 p.2 (y (ex p j).1) -
            (N p : ℝ) * ∑ c : γ, (κ p.1 c).toReal * d p.1 p.2 c) :=
          hle_sum.trans_eq <| by
            rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ H),
              show Finset.univ.filter (· ∈ H) = H by ext p; simp]
      _ ≤ (Fintype.card (α × β) : ℝ) * (Md * (Fintype.card γ : ℝ)) +
            (Fintype.card (α × β) : ℝ) * (2 * Md * Real.sqrt (m : ℝ)) :=
          add_le_add ((Finset.sum_le_sum fun p hp ↦ hdiff_H p hp).trans <| by
            rw [Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast H.card_le_univ) (by positivity))
            ((Finset.sum_le_sum fun p hp ↦ hdiff_notH p (Finset.mem_filter.mp hp).2).trans <| by
              rw [Finset.sum_const, nsmul_eq_mul]
              exact mul_le_mul_of_nonneg_right
                (by exact_mod_cast (Finset.univ.filter (· ∉ H)).card_le_univ) (by positivity))
      _ ≤ (Fintype.card (α × β) : ℝ) * (Md * (Fintype.card γ : ℝ)) *
            ((m : ℝ) / Real.sqrt (m : ℝ)) +
          (Fintype.card (α × β) : ℝ) * (Fintype.card γ : ℝ) * (2 * Md * Real.sqrt (m : ℝ)) := by
          have hcard_ge1 : (1 : ℝ) ≤ Fintype.card γ := by exact_mod_cast Fintype.card_pos
          refine add_le_add (le_mul_of_one_le_right (by positivity)
            ((one_le_div hsqrt_pos).mpr hsqrt_le_m)) ?_
          nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card (α × β)))
            (mul_nonneg hMd_nonneg hsqrt_pos.le)]
      _ = (m : ℝ) * (3 * Md * (Fintype.card (α × β) : ℝ) * (Fintype.card γ : ℝ) /
            Real.sqrt (m : ℝ)) := by
          have hsq := Real.mul_self_sqrt hm_pos.le; field_simp [hsqrt_pos.ne']; nlinarith [hsq]
      _ ≤ (m : ℝ) * ν₂ := mul_le_mul_of_nonneg_left hbound_dist hm_pos.le
  calc ((1 : ℝ) / m) * ∑ i : Fin m, d (x i).1 (x i).2 (y i)
      = (∑ i : Fin m, d (x i).1 (x i).2 (y i) - (m : ℝ) * ε) / m + ε := by
        field_simp [hm_pos.ne']; ring
    _ ≤ ((m : ℝ) * ν₂) / m + ε := by gcongr
    _ = ε + ν₂ := by field_simp [hm_pos.ne']; ring

private lemma klDiv_smoothed_sum_bound {α β γ : Type*} [Fintype α] [Fintype β]
    [Fintype γ] [Nonempty γ] [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β] [MeasurableSpace γ]
    [MeasurableSingletonClass γ] {m : ℕ} (hm1 : 1 ≤ m)
    (Q : ProbabilityMeasure (α × β)) (κ : α → PMF γ) (q : PMF γ) {η ν₁ δ₀ R : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1) (hlog_η : -Real.log (1 - η) = ν₁ / 4) (hν₁ : 0 < ν₁)
    (hR : 0 ≤ R)
    (hδ₀ : ∀ (V μ : ProbabilityMeasure γ) (q' : PMF γ),
      (∀ c : γ, η / Fintype.card γ ≤ (q' c).toReal) →
      (∑ c : γ, |(V : Measure γ).real {c} - (μ : Measure γ).real {c}| ≤ δ₀) →
      (klDiv (V : Measure γ) q'.toMeasure).toReal ≤
        (klDiv (μ : Measure γ) q'.toMeasure).toReal + ν₁ / 4)
    (hbound_l1 : (Fintype.card γ : ℝ) / Real.sqrt (m : ℝ) ≤ δ₀)
    (hkl : klDiv (((Q : Measure (α × β)).map Prod.fst) ⊗ₘ pmfKernel κ)
      (((Q : Measure (α × β)).map Prod.fst).prod q.toMeasure) ≤ ENNReal.ofReal R)
    (N : α × β → ℕ) (hQ_real_eq : ∀ p, (Q : Measure (α × β)).real {p} = (N p : ℝ) / m)
    (hN_sum : ∑ p, N p = m)
    (H : Finset (α × β)) (hH_def : H = Finset.univ.filter fun p ↦ Real.sqrt (m : ℝ) < (N p : ℝ))
    (hN_ge_one : ∀ p ∈ H, 1 ≤ N p) (V : α × β → ProbabilityMeasure γ)
    (hV_l1 : ∀ p ∈ H, ∑ c : γ, |(V p : Measure γ).real {c} - (κ p.1).toMeasure.real {c}| ≤
      (Fintype.card γ : ℝ) / (N p : ℝ)) :
    ∑ p ∈ H, (N p : ℝ) *
      (sanovRate (⟨(smoothedPMF q η hη0 hη1).toMeasure, inferInstance⟩ : ProbabilityMeasure γ)
        (V p)).toReal ≤ (m : ℝ) * (R + ν₁ / 2) := by
  classical
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
  let q' := smoothedPMF q η hη0 hη1
  let q'Prob : ProbabilityMeasure γ := ⟨q'.toMeasure, inferInstance⟩
  let Qx : ProbabilityMeasure α := Q.map Prod.fst
  have hQx_coe : (Qx : Measure α) = (Q : Measure (α × β)).map Prod.fst := rfl
  have hkl_sum : ∑ a : α, (Qx : Measure α) {a} * klDiv (κ a).toMeasure q.toMeasure ≤
      ENNReal.ofReal R := by rwa [← klDiv_compProd_pmf_eq_sum Qx κ q, hQx_coe]
  have hkl_a_lt : ∀ a : α, (Qx : Measure α) {a} ≠ 0 → klDiv (κ a).toMeasure q.toMeasure < ∞ :=
    fun a ha ↦ by
      have hle := (Finset.single_le_sum (fun _ _ ↦ bot_le) (Finset.mem_univ a)).trans hkl_sum
      by_contra htop
      rw [not_lt, top_le_iff] at htop; rw [htop, ENNReal.mul_top ha] at hle
      exact (hle.trans_lt ENNReal.ofReal_lt_top).false
  have hQ_pos_of_mem_H : ∀ p ∈ H, (Qx : Measure α) {p.1} ≠ 0 := fun p hp h0 ↦ by
    have hpre0 : (Q : Measure (α × β)) (Prod.fst ⁻¹' {p.1}) = 0 := by
      rwa [← Measure.map_apply measurable_fst (measurableSet_singleton p.1), ← hQx_coe]
    have hQp0 : (Q : Measure (α × β)) {p} = 0 :=
      measure_mono_null (fun z hz ↦ by simp only [Set.mem_singleton_iff] at hz; simp [hz]) hpre0
    have hQ_real0 : (Q : Measure (α × β)).real {p} = 0 := by
      rw [measureReal_def, hQp0, ENNReal.toReal_zero]
    have hQ_real := hQ_real_eq p; rw [hQ_real0] at hQ_real
    have hN0 : N p = 0 := by
      have h0' : (N p : ℝ) = 0 := by
        linarith [(div_eq_zero_iff.mp hQ_real.symm).resolve_right hm_pos.ne']
      exact_mod_cast h0'
    have := hN_ge_one p hp; omega
  have hkl_V_each : ∀ p ∈ H, (sanovRate q'Prob (V p)).toReal ≤
      (klDiv (κ p.1).toMeasure q.toMeasure).toReal + ν₁ / 2 := by
    intro p hp
    let κProb : ProbabilityMeasure γ := ⟨(κ p.1).toMeasure, inferInstance⟩
    have hsqrt_lt : Real.sqrt (m : ℝ) < (N p : ℝ) := by simpa [hH_def] using hp
    have hl1_le : ∑ c : γ, |(V p : Measure γ).real {c} - (κProb : Measure γ).real {c}| ≤ δ₀ :=
      (hV_l1 p hp).trans <| (div_le_div_of_nonneg_left (Nat.cast_nonneg _)
        (Real.sqrt_pos.mpr hm_pos) hsqrt_lt.le).trans hbound_l1
    have hstep1 := hδ₀ (V p) κProb q' (smoothedPMF_ge_unif q hη0 hη1) hl1_le
    dsimp [κProb] at hstep1
    have hstep2_enn : klDiv (κ p.1).toMeasure q'.toMeasure ≤
        klDiv (κ p.1).toMeasure q.toMeasure + ENNReal.ofReal (ν₁ / 4) := by
      simpa [hlog_η] using klDiv_pmf_le_smoothed (κ p.1) q hη0 hη1
    have hstep2_lt := (hkl_a_lt p.1 (hQ_pos_of_mem_H p hp)).ne
    have hstep2 : (klDiv (κ p.1).toMeasure q'.toMeasure).toReal ≤
        (klDiv (κ p.1).toMeasure q.toMeasure).toReal + ν₁ / 4 := by
      have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hstep2_lt, ENNReal.ofReal_ne_top⟩)
        hstep2_enn
      rwa [ENNReal.toReal_add hstep2_lt ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal (by linarith)] at h
    change (klDiv (V p : Measure γ) q'.toMeasure).toReal ≤ _
    linarith
  have hkl_sum_real : ∑ a : α, (Qx : Measure α).real {a} *
      (klDiv (κ a).toMeasure q.toMeasure).toReal ≤ R := by
    have hterm_ne_top : ∀ a ∈ (Finset.univ : Finset α),
        (Qx : Measure α) {a} * klDiv (κ a).toMeasure q.toMeasure ≠ ∞ := fun a _ ↦
      ((Finset.single_le_sum (fun _ _ ↦ bot_le) (Finset.mem_univ a)).trans
        hkl_sum).trans_lt ENNReal.ofReal_lt_top |>.ne
    have h_toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hkl_sum
    rw [ENNReal.toReal_sum hterm_ne_top, ENNReal.toReal_ofReal hR] at h_toReal
    refine le_trans (Finset.sum_le_sum fun a _ ↦ ?_) h_toReal
    rw [ENNReal.toReal_mul, measureReal_def]
  have hQx_real_eq : ∀ a : α, (Qx : Measure α).real {a} =
      ∑ b : β, (Q : Measure (α × β)).real {(a, b)} := fun a ↦ by
    rw [measureReal_def, hQx_coe, Measure.map_apply measurable_fst (measurableSet_singleton a)]
    have hpre : (Prod.fst ⁻¹' ({a} : Set α)) =
        ((Finset.univ.image fun b : β ↦ (a, b) : Finset (α × β)) : Set (α × β)) := by
      ext ⟨a', b'⟩; simp [eq_comm]
    rw [hpre, ← sum_measure_singleton]
    have hinj : Function.Injective (fun b : β ↦ (a, b)) := fun _ _ h ↦ (Prod.ext_iff.mp h).2
    rw [Finset.sum_image (fun _ _ _ _ h ↦ hinj h),
      ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]; rfl
  have h2 : ∑ p ∈ H, (N p : ℝ) * (klDiv (κ p.1).toMeasure q.toMeasure).toReal ≤
      ∑ p : α × β, (N p : ℝ) * (klDiv (κ p.1).toMeasure q.toMeasure).toReal :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ H)
      fun _ _ _ ↦ mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg
  have h3 : ∑ p : α × β, (N p : ℝ) * (klDiv (κ p.1).toMeasure q.toMeasure).toReal =
      (m : ℝ) * ∑ a : α, (Qx : Measure α).real {a} *
        (klDiv (κ a).toMeasure q.toMeasure).toReal := by
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [hQx_real_eq a, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [hQ_real_eq (a, b)]; field_simp [hm_pos.ne']
  have h4 : ∑ p ∈ H, (N p : ℝ) ≤ (m : ℝ) :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ H)
      fun _ _ _ ↦ Nat.cast_nonneg _).trans_eq (by exact_mod_cast hN_sum)
  calc ∑ p ∈ H, (N p : ℝ) * (sanovRate q'Prob (V p)).toReal
      ≤ ∑ p ∈ H, (N p : ℝ) * ((klDiv (κ p.1).toMeasure q.toMeasure).toReal + ν₁ / 2) :=
        Finset.sum_le_sum fun p hp ↦ mul_le_mul_of_nonneg_left (hkl_V_each p hp) (Nat.cast_nonneg _)
    _ = ∑ p ∈ H, (N p : ℝ) * (klDiv (κ p.1).toMeasure q.toMeasure).toReal +
          (∑ p ∈ H, (N p : ℝ)) * (ν₁ / 2) := by
        simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
    _ ≤ (m : ℝ) * R + (m : ℝ) * (ν₁ / 2) :=
        add_le_add (h2.trans (h3.trans_le (mul_le_mul_of_nonneg_left hkl_sum_real hm_pos.le)))
          (mul_le_mul_of_nonneg_right h4 (by linarith))
    _ = (m : ℝ) * (R + ν₁ / 2) := by ring

private lemma sum_measureReal_singleton_univ {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (Q : ProbabilityMeasure ι) :
    ∑ p : ι, (Q : Measure ι).real {p} = 1 := by
  simp_rw [measureReal_def]
  rw [← ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _),
    sum_measure_singleton (s := Finset.univ), Finset.coe_univ, measure_univ, ENNReal.toReal_one]

private lemma block_prob_ge {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Nonempty γ]
    [MeasurableSpace γ] [MeasurableSingletonClass γ]
    [DecidableEq (α × β)] {m : ℕ} (q' : PMF γ) (N : α × β → ℕ) (H : Finset (α × β))
    (V : α × β → ProbabilityMeasure γ) (R ν₁ : ℝ)
    (hN_le_m : ∀ p, N p ≤ m) (hN_ge_one : ∀ p ∈ H, 1 ≤ N p)
    (hV_mem : ∀ p ∈ H, V p ∈ empiricalTypes γ (N p - 1))
    (hq'Prob_pos : ∀ c : γ, (⟨q'.toMeasure, inferInstance⟩ : ProbabilityMeasure γ).1 {c} ≠ 0)
    (hkl_V_sum : ∑ p ∈ H, (N p : ℝ) *
      (sanovRate ⟨q'.toMeasure, inferInstance⟩ (V p)).toReal ≤ (m : ℝ) * (R + ν₁ / 2))
    (hbound_poly : (Fintype.card (α × β) : ℝ) * (Fintype.card γ : ℝ) * Real.log ((m : ℝ) + 1) ≤
      (m : ℝ) * (ν₁ / 4))
    (x : Fin m → α × β) (hcard_x : ∀ p, (Finset.univ.filter fun i : Fin m ↦ x i = p).card = N p)
    (ex : ∀ p : α × β, Fin (N p) ≃ {i : Fin m // i ∈ Finset.univ.filter fun i : Fin m ↦ x i = p}) :
    ENNReal.ofReal (Real.exp (-((m : ℝ) * (R + 3 * ν₁ / 4)))) ≤
      (Measure.pi fun _ : Fin m ↦ q'.toMeasure)
        {y : Fin m → γ | ∀ p (hp : p ∈ H),
          (fun j : Fin ((Finset.univ.filter fun i : Fin m ↦ x i = p).card - 1 + 1) ↦
            y (ex p (j.cast ((Nat.sub_add_cancel (by rw [hcard_x p]; exact hN_ge_one p hp)).trans
              (hcard_x p))))) ∈
            typeClass ((Finset.univ.filter fun i : Fin m ↦ x i = p).card - 1) (V p)} := by
  let q'Prob : ProbabilityMeasure γ := ⟨q'.toMeasure, inferInstance⟩
  let ex' : ∀ p : α × β, Fin ((Finset.univ.filter fun i : Fin m ↦ x i = p).card) ≃
      {i : Fin m // i ∈ Finset.univ.filter fun i : Fin m ↦ x i = p} :=
    fun p ↦ (finCongr (hcard_x p)).trans (ex p)
  have hV_sanov_lt : ∀ p : α × β, sanovRate q'Prob (V p) < ∞ := fun p ↦ by
    rw [sanovRate_def, lt_top_iff_ne_top]
    exact klDiv_ne_top (TauCeti.absolutelyContinuous_of_forall_singleton_ne_zero hq'Prob_pos)
      Integrable.of_finite
  have hGx_eq_aux := pi_block_product_typeClass x H q'.toMeasure
    (fun p hp ↦ by rw [hcard_x p]; exact hN_ge_one p hp) ex' V
  have hex_eq : ∀ (p : α × β)
      (h1 : (Finset.univ.filter fun i : Fin m ↦ x i = p).card - 1 + 1 =
        (Finset.univ.filter fun i : Fin m ↦ x i = p).card)
      (j : Fin ((Finset.univ.filter fun i : Fin m ↦ x i = p).card - 1 + 1)),
      ex' p (j.cast h1) = ex p (j.cast (h1.trans (hcard_x p))) :=
    fun p h1 j ↦ congrArg (ex p) (Fin.ext rfl)
  have hGx_set : {y : Fin m → γ | ∀ p (hp : p ∈ H),
      (fun j : Fin ((Finset.univ.filter fun i : Fin m ↦ x i = p).card - 1 + 1) ↦
        y (ex' p (j.cast (Nat.sub_add_cancel (by rw [hcard_x p]; exact hN_ge_one p hp))))) ∈
        typeClass ((Finset.univ.filter fun i : Fin m ↦ x i = p).card - 1) (V p)} =
      {y : Fin m → γ | ∀ p (hp : p ∈ H),
      (fun j : Fin ((Finset.univ.filter fun i : Fin m ↦ x i = p).card - 1 + 1) ↦
        y (ex p (j.cast ((Nat.sub_add_cancel (by rw [hcard_x p]; exact hN_ge_one p hp)).trans
          (hcard_x p))))) ∈
        typeClass ((Finset.univ.filter fun i : Fin m ↦ x i = p).card - 1) (V p)} := by
    ext y; simp only [Set.mem_ofPred_eq, hex_eq]
  rw [hGx_set] at hGx_eq_aux
  have hfactor_ge : ∀ p ∈ H,
      ENNReal.ofReal (((m + 1 : ℝ) ^ Fintype.card γ)⁻¹ *
        Real.exp (-((N p : ℝ)) * (sanovRate q'Prob (V p)).toReal)) ≤
        (Measure.pi fun _ : Fin ((Finset.univ.filter fun i : Fin m ↦ x i = p).card - 1 + 1) ↦
          q'.toMeasure)
          (typeClass ((Finset.univ.filter fun i : Fin m ↦ x i = p).card - 1) (V p)) := fun p hp ↦ by
    have hVmem' :
        V p ∈ empiricalTypes γ ((Finset.univ.filter fun i : Fin m ↦ x i = p).card - 1) := by
      rw [hcard_x p]; exact hV_mem p hp
    have hlow := inv_pow_mul_exp_neg_mul_sanovRate_le_pi_typeClass q'Prob hVmem'
    have hcard_pos : 1 ≤ (Finset.univ.filter fun i : Fin m ↦ x i = p).card :=
      (hcard_x p).symm ▸ hN_ge_one p hp
    have hcard_eq : (Finset.univ.filter fun i : Fin m ↦ x i = p).card - 1 + 1 = N p :=
      (Nat.sub_add_cancel hcard_pos).trans (hcard_x p)
    have hbase_le : ENNReal.ofReal (((m + 1 : ℝ) ^ Fintype.card γ)⁻¹) ≤
        ((((Finset.univ.filter fun i : Fin m ↦ x i = p).card - 1 : ℕ) + 2 : ℝ≥0∞) ^
          Fintype.card γ)⁻¹ := by
      have hsx_le : (Finset.univ.filter fun i : Fin m ↦ x i = p).card - 1 + 2 ≤ m + 1 := by
        have := hN_le_m p; rw [← hcard_x p] at this; omega
      rw [ENNReal.ofReal_inv_of_pos (by positivity)]
      have hcast_eq : ((m : ℝ≥0∞) + 1) ^ Fintype.card γ =
          ENNReal.ofReal ((m + 1 : ℝ) ^ Fintype.card γ) := by
        rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_add (by positivity) zero_le_one,
          ENNReal.ofReal_natCast, ENNReal.ofReal_one]
      rw [← hcast_eq]; exact ENNReal.inv_le_inv.mpr (pow_le_pow_left' (by norm_cast) _)
    have hexp_eq : EReal.exp
          (-((((Finset.univ.filter fun i : Fin m ↦ x i = p).card - 1 : ℕ) + 1 : ℝ) : EReal) *
            (sanovRate q'Prob (V p) : EReal)) =
        ENNReal.ofReal (Real.exp (-((N p : ℝ)) * (sanovRate q'Prob (V p)).toReal)) := by
      have hnat : (((Finset.univ.filter fun i : Fin m ↦ x i = p).card - 1 : ℕ) : ℝ) + 1 =
          (N p : ℝ) := by exact_mod_cast hcard_eq
      rw [(EReal.coe_ennreal_toReal (hV_sanov_lt p).ne).symm,
        show -((((Finset.univ.filter fun i : Fin m ↦ x i = p).card - 1 : ℕ) + 1 : ℝ) : EReal) *
            ((sanovRate q'Prob (V p)).toReal : EReal) =
          ((-((N p : ℝ)) * (sanovRate q'Prob (V p)).toReal : ℝ) : EReal) by
          rw [hnat, ← EReal.coe_neg, ← EReal.coe_mul], EReal.exp_coe]
    rw [ENNReal.ofReal_mul (by positivity)]
    simp only [q'Prob, ProbabilityMeasure.coe_mk] at hlow
    exact (mul_le_mul' hbase_le hexp_eq.ge).trans hlow
  rw [hGx_eq_aux]
  calc ENNReal.ofReal (Real.exp (-((m : ℝ) * (R + 3 * ν₁ / 4))))
      ≤ ENNReal.ofReal (Real.exp (-((m : ℝ) * (R + ν₁ / 2) +
          (Fintype.card (α × β) : ℝ) * (Fintype.card γ : ℝ) * Real.log ((m : ℝ) + 1)))) :=
        ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith))
    _ ≤ ENNReal.ofReal (Real.exp (-(∑ p ∈ H, (N p : ℝ) * (sanovRate q'Prob (V p)).toReal)) *
          (((m + 1 : ℝ) ^ Fintype.card γ)⁻¹) ^ H.card) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hpow_exp : (((m + 1 : ℝ) ^ Fintype.card γ)⁻¹) ^ H.card =
            Real.exp (-((H.card : ℝ) * (Fintype.card γ : ℝ) * Real.log ((m : ℝ) + 1))) := by
          rw [inv_pow, Real.exp_neg]; congr 1
          rw [← pow_mul, mul_comm (Fintype.card γ), ← Nat.cast_mul, Real.exp_nat_mul,
            Real.exp_log (by positivity)]
        rw [hpow_exp, ← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have hcard_le : (H.card : ℝ) ≤ Fintype.card (α × β) := by exact_mod_cast H.card_le_univ
        have hlog_nonneg : 0 ≤ Real.log ((m : ℝ) + 1) :=
          Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) m])
        nlinarith [hkl_V_sum, mul_le_mul_of_nonneg_right hcard_le
          (mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card γ)) hlog_nonneg)]
    _ = ENNReal.ofReal (∏ p ∈ H, ((m + 1 : ℝ) ^ Fintype.card γ)⁻¹ *
          Real.exp (-((N p : ℝ)) * (sanovRate q'Prob (V p)).toReal)) := by
        rw [← Finset.sum_neg_distrib]; simp_rw [← neg_mul]
        rw [Real.exp_sum, Finset.prod_mul_distrib, Finset.prod_const, mul_comm]
    _ = ∏ p ∈ H, ENNReal.ofReal (((m + 1 : ℝ) ^ Fintype.card γ)⁻¹ *
          Real.exp (-((N p : ℝ)) * (sanovRate q'Prob (V p)).toReal)) := by
        rw [ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ by positivity]
    _ ≤ ∏ p ∈ H, (Measure.pi fun _ :
            Fin ((Finset.univ.filter fun i : Fin m ↦ x i = p).card - 1 + 1) ↦ q'.toMeasure)
          (typeClass ((Finset.univ.filter fun i : Fin m ↦ x i = p).card - 1) (V p)) :=
        Finset.prod_le_prod hfactor_ge

end TypeCoverHelpers

/-! ### 4. Berger's finite-alphabet conditional and marginal type-covering lemmas -/

section TypeCovering

/-- **Berger's finite-alphabet conditional type-covering lemma**: uniformly across all empirical
joint types `Q` on `α × β`, conditional test channels `κ : α → PMF γ`, reference distributions
`q : PMF γ`, and distortion/rate bounds `(ε, R)` with `0 ≤ R`, expected distortion `≤ ε`, and
conditional KL divergence `klDiv (Q_X ⊗ₘ pmfKernel κ) (Q_X × q) ≤ R`, every blocklength
`m ≥ m₀` admits a codebook of size `≤ exp (m * (R + ν₁))` covering `typeClass (m - 1) Q` within
distortion `ε + ν₂`. -/
theorem exists_conditionalTypeCover {α β γ : Type*}
    [Fintype α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Fintype β] [Nonempty β] [MeasurableSpace β] [MeasurableSingletonClass β]
    [Fintype γ] [Nonempty γ] [MeasurableSpace γ] [MeasurableSingletonClass γ]
    (d : α → β → γ → ℝ) {ν₁ ν₂ : ℝ} (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) :
    ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ m ≥ m₀,
      ∀ Q ∈ empiricalTypes (α × β) (m - 1),
      ∀ (κ : α → PMF γ) (q : PMF γ) (ε R : ℝ),
      0 ≤ R →
      (∑ p : α × β, (Q : Measure (α × β)).real {p} *
        ∑ c : γ, (κ p.1 c).toReal * d p.1 p.2 c) ≤ ε →
      klDiv (((Q : Measure (α × β)).map Prod.fst) ⊗ₘ pmfKernel κ)
        (((Q : Measure (α × β)).map Prod.fst).prod q.toMeasure) ≤ ENNReal.ofReal R →
      ∃ l : ℕ, (l : ℝ) ≤ Real.exp ((m : ℝ) * (R + ν₁)) ∧
        ∃ code : Fin l → (Fin m → γ),
          ∀ x : Fin m → α × β,
            (∃ h : m - 1 + 1 = m, x ∘ Fin.cast h ∈ typeClass (m - 1) Q) →
            ∃ j : Fin l, ((1 : ℝ) / m) * ∑ i : Fin m, d (x i).1 (x i).2 (code j i) ≤ ε + ν₂ := by
  classical
  let η : ℝ := 1 - Real.exp (-ν₁ / 4)
  have hη0 : 0 < η := by dsimp [η]; linarith [Real.exp_lt_one_iff.mpr (by linarith : -ν₁ / 4 < 0)]
  have hη1 : η < 1 := by dsimp [η]; linarith [Real.exp_pos (-ν₁ / 4)]
  have hlog_η : -Real.log (1 - η) = ν₁ / 4 := by dsimp [η]; rw [sub_sub_cancel, Real.log_exp]; ring
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := exists_l1_delta_klDiv (γ := γ) hν₁ hη0 hη1
  let Md : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun t : α × β × γ ↦ |d t.1 t.2.1 t.2.2|) + 1
  have hMd_bound : ∀ a b c, |d a b c| ≤ Md := fun a b c ↦ by
    have hle := Finset.le_sup' (fun t : α × β × γ ↦ |d t.1 t.2.1 t.2.2|) (Finset.mem_univ (a, b, c))
    dsimp [Md]; linarith
  obtain ⟨m₀, hm₀_ge, hm₀⟩ :=
    eventually_typeCover_m (α := α) (β := β) (γ := γ) Md δ₀ ν₁ ν₂ hν₁ hν₂ hδ₀_pos
  refine ⟨m₀, hm₀_ge, fun m hm Q hQ κ q ε R hR hdist hkl ↦ ?_⟩
  have hm1 : 1 ≤ m := hm₀_ge.trans hm
  have hm_sub_add : m - 1 + 1 = m := Nat.sub_add_cancel hm1
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
  obtain ⟨hbound_dist, hbound_l1, hbound_poly, hbound_size⟩ := hm₀ m hm
  let q' : PMF γ := smoothedPMF q η hη0 hη1
  let q'Prob : ProbabilityMeasure γ := ⟨q'.toMeasure, inferInstance⟩
  let μm : Measure (Fin m → γ) := Measure.pi fun _ : Fin m ↦ q'.toMeasure
  let N : α × β → ℕ := fun p ↦ ⌊(m : ℝ) * (Q : Measure (α × β)).real {p} + (1 / 2 : ℝ)⌋₊
  have hN_eq : ∀ (x : Fin m → α × β),
      (∃ h : m - 1 + 1 = m, x ∘ Fin.cast h ∈ typeClass (m - 1) Q) →
      ∀ p : α × β, (Finset.univ.filter fun i : Fin m ↦ x i = p).card = N p :=
    fun x ⟨hcast, hx⟩ p ↦ type_count_eq_round hm1 x hcast hx p
  have hQ_real_eq : ∀ p : α × β, (Q : Measure (α × β)).real {p} = (N p : ℝ) / m := by
    obtain ⟨x₀, hx₀⟩ := typeClass_nonempty_iff.mpr hQ
    let x : Fin m → α × β := x₀ ∘ Fin.cast hm_sub_add.symm
    have hx_mem : ∃ h : m - 1 + 1 = m, x ∘ Fin.cast h ∈ typeClass (m - 1) Q :=
      ⟨hm_sub_add, (funext fun i ↦ by simp [x] : x ∘ Fin.cast hm_sub_add = x₀).symm ▸ hx₀⟩
    intro p; rw [← hN_eq x hx_mem p]
    exact type_card_eq_of_mem_typeClass x hm_sub_add hx_mem.2 p
  have hN_sum : ∑ p : α × β, N p = m := by
    exact_mod_cast (by
      calc ∑ p : α × β, (N p : ℝ)
          = (m : ℝ) * ∑ p : α × β, (Q : Measure (α × β)).real {p} := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ ↦ ?_
            rw [hQ_real_eq p]; field_simp [hm_pos.ne']
        _ = m := by rw [sum_measureReal_singleton_univ Q, mul_one] :
      ∑ p : α × β, (N p : ℝ) = m)
  have hN_le_m : ∀ p : α × β, N p ≤ m := fun p ↦
    hN_sum ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ p)
  let H : Finset (α × β) := Finset.univ.filter fun p ↦ Real.sqrt (m : ℝ) < (N p : ℝ)
  have hN_ge_one : ∀ p ∈ H, 1 ≤ N p := fun p hp ↦
    (Nat.one_lt_cast.mp ((Real.one_le_sqrt.mpr (by exact_mod_cast hm1)).trans_lt
      (Finset.mem_filter.mp hp).2)).le
  have hV_choose : ∀ p : α × β, ∃ V : ProbabilityMeasure γ,
      p ∈ H → V ∈ empiricalTypes γ (N p - 1) ∧ (V : Measure γ) ≪ (κ p.1).toMeasure ∧
      ∑ c : γ, |(V : Measure γ).real {c} - (κ p.1).toMeasure.real {c}| ≤
        (Fintype.card γ : ℝ) / (N p : ℝ) := fun p ↦ by
    obtain ⟨V, hVmem, hVac, hl1⟩ :=
      exists_empiricalTypes_absolutelyContinuous_l1_le ⟨(κ p.1).toMeasure, inferInstance⟩ (N p - 1)
    exact ⟨V, fun hp ↦ ⟨hVmem, hVac, by
      rwa [Nat.cast_sub (hN_ge_one p hp), Nat.cast_one, sub_add_cancel] at hl1⟩⟩
  choose V hV_spec using hV_choose
  have hq'Prob_pos : ∀ c : γ, (q'Prob : Measure γ) {c} ≠ 0 := fun c hc ↦ by
    have hpos := smoothedPMF_pos_real q hη0 hη1 c
    rw [← pmf_toMeasure_singleton_toReal] at hpos
    change 0 < (q'.toMeasure {c}).toReal at hpos
    rw [show (q'Prob : Measure γ) = q'.toMeasure from rfl] at hc
    rw [hc, ENNReal.toReal_zero] at hpos; exact lt_irrefl 0 hpos
  have hkl_V_sum := klDiv_smoothed_sum_bound hm1 Q κ q hη0 hη1 hlog_η hν₁ hR hδ₀ hbound_l1 hkl
    N hQ_real_eq hN_sum H rfl hN_ge_one V (fun p hp ↦ (hV_spec p hp).2.2)
  let p₀ : ℝ := Real.exp (-((m : ℝ) * (R + 3 * ν₁ / 4)))
  have hp₀_pos : 0 < p₀ := Real.exp_pos _
  have hp₀_le1 : p₀ ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  let T : Finset (Fin m → α × β) :=
    Finset.univ.filter fun x ↦ ∃ h : m - 1 + 1 = m, x ∘ Fin.cast h ∈ typeClass (m - 1) Q
  let C : (Fin m → α × β) → Finset (Fin m → γ) := fun x ↦
    Finset.univ.filter fun y ↦ ((1 : ℝ) / m) * ∑ i : Fin m, d (x i).1 (x i).2 (y i) ≤ ε + ν₂
  have hcov : ∀ x ∈ T, p₀ ≤ ∑ y ∈ C x, (μm {y}).toReal := by
    intro x hxT
    let Sx (p : α × β) : Finset (Fin m) := Finset.univ.filter fun i ↦ x i = p
    have hcard_x : ∀ p, (Sx p).card = N p := fun p ↦ hN_eq x (Finset.mem_filter.mp hxT).2 p
    let ex : ∀ p : α × β, Fin (N p) ≃ {i : Fin m // i ∈ Sx p} := fun p ↦
      (finCongr (hcard_x p).symm).trans (Sx p).equivFin.symm
    let Gx : Set (Fin m → γ) :=
      {y | ∀ p (hp : p ∈ H),
        (fun j : Fin ((Sx p).card - 1 + 1) ↦
          y (ex p (j.cast ((Nat.sub_add_cancel (by rw [hcard_x p]; exact hN_ge_one p hp)).trans
            (hcard_x p))))) ∈
          typeClass ((Sx p).card - 1) (V p)}
    have hGx_sub : ∀ y ∈ Gx, y ∈ C x := fun y hyGx ↦ by
      simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]
      exact block_distortion_le hm1 d hMd_bound Q κ hdist hbound_dist N hQ_real_eq H rfl
        hN_ge_one V (fun p hp ↦ (hV_spec p hp).2.2) x hcard_x ex y hyGx
    have hGx_prob : ENNReal.ofReal p₀ ≤ μm Gx :=
      block_prob_ge q' N H V R ν₁ hN_le_m hN_ge_one (fun p hp ↦ (hV_spec p hp).1) hq'Prob_pos
        hkl_V_sum hbound_poly x hcard_x ex
    have hGx_toReal : p₀ ≤ (μm Gx).toReal := by
      have h1 := ENNReal.toReal_mono (measure_ne_top μm Gx) hGx_prob
      rwa [ENNReal.toReal_ofReal hp₀_pos.le] at h1
    refine hGx_toReal.trans ?_
    have h_toReal := ENNReal.toReal_mono (measure_ne_top μm _) (measure_mono hGx_sub)
    have hsum_cx : μm (C x : Set (Fin m → γ)) = ∑ y ∈ C x, μm {y} := by rw [← sum_measure_singleton]
    rwa [hsum_cx, ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top μm _)] at h_toReal
  have hw0 : ∀ y : Fin m → γ, 0 ≤ (μm {y}).toReal := fun _ ↦ ENNReal.toReal_nonneg
  have hw1 : ∑ y : Fin m → γ, (μm {y}).toReal = 1 := by
    rw [← ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top μm _),
      sum_measure_singleton (s := (Finset.univ : Finset (Fin m → γ))), Finset.coe_univ,
      measure_univ, ENNReal.toReal_one]
  let l : ℕ := ⌊((m : ℝ) * Real.log (Fintype.card (α × β) : ℝ) + 1) / p₀⌋₊ + 1
  obtain ⟨U, code, _, hcovered, hUcard⟩ :=
    greedy_cover T (fun y ↦ (μm {y}).toReal) hw0 hw1 C hp₀_le1 hcov l
  have hl_le : (l : ℝ) ≤ Real.exp ((m : ℝ) * (R + ν₁)) := by
    have hlog_ab_nonneg : 0 ≤ Real.log (Fintype.card (α × β) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
    have hfloor := Nat.floor_le (by positivity :
      0 ≤ ((m : ℝ) * Real.log (Fintype.card (α × β) : ℝ) + 1) / p₀)
    have h1p₀ : 1 ≤ 1 / p₀ := (one_le_div hp₀_pos).mpr hp₀_le1
    calc (l : ℝ)
        ≤ ((m : ℝ) * Real.log (Fintype.card (α × β) : ℝ) + 1) / p₀ + 1 / p₀ := by
          dsimp [l]; push_cast; linarith
      _ = ((m : ℝ) * Real.log (Fintype.card (α × β) : ℝ) + 2) *
            Real.exp ((m : ℝ) * (R + 3 * ν₁ / 4)) := by
          simp only [p₀, div_eq_mul_inv, Real.exp_neg, inv_inv]; ring
      _ ≤ Real.exp ((m : ℝ) * (ν₁ / 4)) * Real.exp ((m : ℝ) * (R + 3 * ν₁ / 4)) :=
          mul_le_mul_of_nonneg_right hbound_size (Real.exp_pos _).le
      _ = Real.exp ((m : ℝ) * (R + ν₁)) := by rw [← Real.exp_add]; congr 1; ring
  have hU_empty : U = ∅ := by
    by_contra hne
    have hUpos : (1 : ℝ) ≤ U.card := by
      exact_mod_cast (Finset.nonempty_iff_ne_empty.mpr hne).card_pos
    have hT_le : (T.card : ℝ) ≤ (Fintype.card (α × β) : ℝ) ^ m := by
      simpa [Fintype.card_fun, Fintype.card_fin] using (by exact_mod_cast T.card_le_univ :
        (T.card : ℝ) ≤ (Fintype.card (Fin m → α × β) : ℝ))
    have hlt_l : ((m : ℝ) * Real.log (Fintype.card (α × β) : ℝ) + 1) / p₀ < l := by
      dsimp [l]; push_cast; exact Nat.lt_floor_add_one _
    have hl_mul : (m : ℝ) * Real.log (Fintype.card (α × β) : ℝ) < (l : ℝ) * p₀ := by
      linarith [(div_lt_iff₀ hp₀_pos).mp hlt_l]
    have hpow_exp : (Fintype.card (α × β) : ℝ) ^ m =
        Real.exp ((m : ℝ) * Real.log (Fintype.card (α × β) : ℝ)) := by
      rw [Real.exp_nat_mul, Real.exp_log (Nat.cast_pos.mpr Fintype.card_pos)]
    have hcard_lt : (U.card : ℝ) < 1 := calc (U.card : ℝ)
        ≤ (1 - p₀) ^ l * (T.card : ℝ) := hUcard
      _ ≤ (Real.exp (-p₀)) ^ l * (Fintype.card (α × β) : ℝ) ^ m :=
          mul_le_mul (pow_le_pow_left₀ (sub_nonneg.mpr hp₀_le1)
            (by linarith [Real.add_one_le_exp (-p₀)]) l) hT_le
            (Nat.cast_nonneg _) (pow_nonneg (Real.exp_pos _).le l)
      _ = Real.exp (-((l : ℝ) * p₀) + (m : ℝ) * Real.log (Fintype.card (α × β) : ℝ)) := by
          rw [← Real.exp_nat_mul, hpow_exp, ← Real.exp_add]; ring_nf
      _ < Real.exp 0 := Real.exp_lt_exp.mpr (by linarith)
      _ = 1 := Real.exp_zero
    linarith
  refine ⟨l, hl_le, code, fun x hx ↦ ?_⟩
  obtain ⟨j, hj⟩ := hcovered x (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩)
    (by rw [hU_empty]; exact Finset.notMem_empty x)
  exact ⟨j, (Finset.mem_filter.mp hj).2⟩

/-- **Unconditional finite-alphabet type-covering lemma**: marginal `β = Unit` specialization of
`exists_conditionalTypeCover`, yielding codebooks of size `≤ exp (m * (R + ν₁))` covering
`typeClass (m - 1) Q` within distortion `ε + ν₂`. -/
theorem exists_typeCover {α γ : Type*}
    [Fintype α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Fintype γ] [Nonempty γ] [MeasurableSpace γ] [MeasurableSingletonClass γ]
    (d : α → γ → ℝ) {ν₁ ν₂ : ℝ} (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) :
    ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ m ≥ m₀,
      ∀ Q ∈ empiricalTypes α (m - 1),
      ∀ (κ : α → PMF γ) (q : PMF γ) (ε R : ℝ),
      0 ≤ R →
      (∑ a : α, (Q : Measure α).real {a} * ∑ c : γ, (κ a c).toReal * d a c) ≤ ε →
      klDiv ((Q : Measure α) ⊗ₘ pmfKernel κ) ((Q : Measure α).prod q.toMeasure) ≤
        ENNReal.ofReal R →
      ∃ l : ℕ, (l : ℝ) ≤ Real.exp ((m : ℝ) * (R + ν₁)) ∧
        ∃ code : Fin l → (Fin m → γ),
          ∀ x : Fin m → α,
            (∃ h : m - 1 + 1 = m, x ∘ Fin.cast h ∈ typeClass (m - 1) Q) →
            ∃ j : Fin l, ((1 : ℝ) / m) * ∑ i : Fin m, d (x i) (code j i) ≤ ε + ν₂ := by
  obtain ⟨m₀, hm₀, hcov⟩ := exists_conditionalTypeCover (α := α) (β := Unit) (γ := γ)
    (fun a _ c ↦ d a c) hν₁ hν₂
  refine ⟨m₀, hm₀, fun m hm Q hQ κ q ε R hR hdist hkl ↦ ?_⟩
  let Q' : ProbabilityMeasure (α × Unit) := Q.map (fun a ↦ (a, ()))
  have hpair : Measurable (fun a : α ↦ (a, ())) := measurable_id.prodMk measurable_const
  have hQ' : Q' ∈ empiricalTypes (α × Unit) (m - 1) := by
    obtain ⟨x₀, rfl⟩ := hQ
    exact ⟨fun i ↦ (x₀ i, ()), (map_empiricalMeasureOfFintype hpair x₀).symm⟩
  have hQ'_fst : (Q' : Measure (α × Unit)).map Prod.fst = (Q : Measure α) := by
    dsimp [Q']; rw [Measure.map_map measurable_fst hpair]; exact Measure.map_id
  have hQ'_real : ∀ a : α, (Q' : Measure (α × Unit)).real {(a, ())} = (Q : Measure α).real {a} := by
    intro a; dsimp [Q']
    rw [measureReal_def, Measure.map_apply hpair (measurableSet_singleton (a, ())), measureReal_def]
    congr 2; ext a'; simp
  obtain ⟨l, hl, code, hcode⟩ := hcov m hm Q' hQ' κ q ε R hR
    (by simpa [Fintype.sum_prod_type, hQ'_real] using hdist) (by simpa [hQ'_fst] using hkl)
  refine ⟨l, hl, code, fun x ⟨hcast, hx⟩ ↦ ?_⟩
  let x' : Fin m → α × Unit := fun i ↦ (x i, ())
  have hx' : x' ∘ Fin.cast hcast ∈ typeClass (m - 1) Q' := by
    rw [mem_typeClass_iff, show x' ∘ Fin.cast hcast = (fun a ↦ (a, ())) ∘ (x ∘ Fin.cast hcast)
      from rfl, ← map_empiricalMeasureOfFintype hpair, mem_typeClass_iff.mp hx]
  obtain ⟨j, hj⟩ := hcode x' ⟨hcast, hx'⟩
  exact ⟨j, by simpa [x'] using hj⟩

end TypeCovering

/-! ### 5. Domain-authentic `[Nontrivial Bool]` separation and covering witnesses -/

section Witnesses

/-- Active `[Nontrivial Bool]` witness jointly verifying the Sanov KL-sublevel complement bound
for fair Bernoulli trials and Berger's conditional type-covering lemma on a non-Dirac empirical
type under a binary symmetric test channel with positive distortion `1 / 4` and strictly positive
conditional KL divergence bounded by `log 2`. -/
theorem exists_nontrivial_typeCovering_witness :
    let P := boolBernoulliProbMeasure ⟨1 / 2, by norm_num, by norm_num⟩
    (∀ᶠ n : ℕ in atTop,
      Measure.pi (fun _ : Fin (n + 1) ↦ (P : Measure Bool))
          {x | (Real.log 2 : EReal) < (sanovRate P (empiricalMeasureOfFintype x) : EReal)} ≤
        ENNReal.ofReal (Real.exp (-((n + 1 : ℝ)) * (Real.log 2 - 1 / 4)))) ∧
    (∃ m₀ : ℕ, ∀ (m : ℕ) (hm : m₀ + 2 ≤ m),
      let d : Bool → Bool → Bool → ℝ := fun a _ c ↦ if a = c then 0 else 1
      let κ : Bool → PMF Bool := fun a ↦ PMF.ofFintype
        (fun c ↦ if a = c then ((3 / 4 : ℝ≥0) : ℝ≥0∞) else ((1 / 4 : ℝ≥0) : ℝ≥0∞))
        (by
          cases a <;> simp only [Fintype.sum_bool, Bool.true_eq_false, ↓reduceIte,
            Bool.false_eq_true, ← ENNReal.coe_add] <;> norm_cast <;> norm_num)
      let q : PMF Bool := PMF.ofFintype (fun _ ↦ ((1 / 2 : ℝ≥0) : ℝ≥0∞))
        (by simp only [Fintype.sum_bool, ← ENNReal.coe_add]; norm_cast; norm_num)
      let x₀ : Fin m → Bool × Bool := fun i ↦ if i.val = 0 then (true, false) else (false, true)
      have : Nonempty (Fin m) := ⟨⟨0, Nat.zero_lt_of_lt (Nat.lt_of_succ_le hm)⟩⟩
      let Q : ProbabilityMeasure (Bool × Bool) := empiricalMeasureOfFintype x₀
      Q ∈ empiricalTypes (Bool × Bool) (m - 1) ∧
      0 < klDiv (((Q : Measure (Bool × Bool)).map Prod.fst) ⊗ₘ pmfKernel κ)
        (((Q : Measure (Bool × Bool)).map Prod.fst).prod q.toMeasure) ∧
      klDiv (((Q : Measure (Bool × Bool)).map Prod.fst) ⊗ₘ pmfKernel κ)
        (((Q : Measure (Bool × Bool)).map Prod.fst).prod q.toMeasure) ≤
        ENNReal.ofReal (Real.log 2) ∧
      (∑ p : Bool × Bool, (Q : Measure (Bool × Bool)).real {p} *
        ∑ c : Bool, (κ p.1 c).toReal * d p.1 p.2 c) = 1 / 4 ∧
      ∃ l : ℕ, (l : ℝ) ≤ Real.exp ((m : ℝ) * (Real.log 2 + 1 / 4)) ∧
        ∃ code : Fin l → (Fin m → Bool),
          ∀ x : Fin m → Bool × Bool,
            (∃ h : m - 1 + 1 = m, x ∘ Fin.cast h ∈ typeClass (m - 1) Q) →
            ∃ j : Fin l, ((1 : ℝ) / m) * ∑ i : Fin m, d (x i).1 (x i).2 (code j i) ≤ 1 / 2) := by
  refine ⟨?_, ?_⟩
  · simpa using eventually_pi_empiricalMeasure_klDiv_gt_le
      (boolBernoulliProbMeasure ⟨1 / 2, by norm_num, by norm_num⟩)
      (δ := (1 / 2 : ℝ)) (η := (1 / 4 : ℝ)) (by norm_num) (by norm_num)
  · let d : Bool → Bool → Bool → ℝ := fun a _ c ↦ if a = c then 0 else 1
    obtain ⟨m₀, hm₀, hcov⟩ := exists_conditionalTypeCover d (ν₁ := (1 / 4 : ℝ)) (ν₂ := (1 / 4 : ℝ))
      (by norm_num) (by norm_num)
    refine ⟨m₀, fun m hm ↦ ?_⟩
    have hm₀_m : m₀ ≤ m := by omega
    have hm_sub_add : m - 1 + 1 = m := Nat.sub_add_cancel (by omega)
    let κ : Bool → PMF Bool := fun a ↦ PMF.ofFintype
      (fun c ↦ if a = c then ((3 / 4 : ℝ≥0) : ℝ≥0∞) else ((1 / 4 : ℝ≥0) : ℝ≥0∞))
      (by
        cases a <;> simp only [Fintype.sum_bool, Bool.true_eq_false, ↓reduceIte,
          Bool.false_eq_true, ← ENNReal.coe_add] <;> norm_cast <;> norm_num)
    let q : PMF Bool := PMF.ofFintype (fun _ ↦ ((1 / 2 : ℝ≥0) : ℝ≥0∞))
      (by simp only [Fintype.sum_bool, ← ENNReal.coe_add]; norm_cast; norm_num)
    let x₀ : Fin m → Bool × Bool := fun i ↦ if i.val = 0 then (true, false) else (false, true)
    have : Nonempty (Fin m) := ⟨⟨0, Nat.zero_lt_of_lt (Nat.lt_of_succ_le hm)⟩⟩
    let Q : ProbabilityMeasure (Bool × Bool) := empiricalMeasureOfFintype x₀
    have hQ : Q ∈ empiricalTypes (Bool × Bool) (m - 1) :=
      ⟨x₀ ∘ Fin.cast hm_sub_add, empiricalMeasureOfFintype_comp_equiv (finCongr hm_sub_add) x₀⟩
    let Qx : ProbabilityMeasure Bool := Q.map Prod.fst
    have hQx_coe : (Qx : Measure Bool) = (Q : Measure (Bool × Bool)).map Prod.fst := rfl
    have hq_ne0 : ∀ c : Bool, q.toMeasure {c} ≠ 0 := fun c ↦ by
      rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]; simp [q]
    have hkl_a_pos : ∀ a : Bool, 0 < klDiv (κ a).toMeasure q.toMeasure := fun a ↦ by
      rw [pos_iff_ne_zero, ne_eq, klDiv_eq_zero_iff]
      intro heq
      have h1 : (κ a).toMeasure {a} = q.toMeasure {a} := by rw [heq]
      simp only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), κ, q,
        PMF.ofFintype_apply, ↓reduceIte] at h1
      have h1' : (3 / 4 : ℝ≥0) = (1 / 2 : ℝ≥0) := ENNReal.coe_inj.mp h1
      norm_num at h1'
    have hkl_a_le : ∀ a : Bool,
        klDiv (κ a).toMeasure q.toMeasure ≤ ENNReal.ofReal (Real.log 2) := fun a ↦ by
      rw [TauCeti.klDiv_eq_ofReal_sum_log_singleton hq_ne0]
      simp only [measureReal_def, measure_univ, ENNReal.toReal_one, add_sub_cancel_right]
      refine ENNReal.ofReal_le_ofReal <| (Finset.sum_le_sum fun c _ ↦ ?_).trans_eq
        (by rw [← Finset.sum_mul, sum_pmf_real_eq_one (κ a), one_mul])
      rw [pmf_toMeasure_singleton_toReal, pmf_toMeasure_singleton_toReal]
      have hq_half : (q c).toReal = 1 / 2 := by simp [q]
      have hκ_le1 : (κ a c).toReal ≤ 1 := by cases a <;> cases c <;> simp [κ] <;> norm_num
      have hpos : 0 < (κ a c).toReal := by cases a <;> cases c <;> simp [κ]
      rw [hq_half]
      exact mul_le_mul_of_nonneg_left
        (Real.log_le_log (div_pos hpos (by norm_num)) (by linarith)) hpos.le
    have hkl_pos : 0 < klDiv (((Q : Measure (Bool × Bool)).map Prod.fst) ⊗ₘ pmfKernel κ)
        (((Q : Measure (Bool × Bool)).map Prod.fst).prod q.toMeasure) := by
      rw [← hQx_coe, klDiv_compProd_pmf_eq_sum]
      obtain ⟨a₀, ha₀⟩ : ∃ a : Bool, (Qx : Measure Bool) {a} ≠ 0 := by
        by_contra! hall
        have h0 : (Qx : Measure Bool) Set.univ = 0 := by
          rw [← Finset.coe_univ, ← sum_measure_singleton]; exact Finset.sum_eq_zero fun a _ ↦ hall a
        rw [measure_univ] at h0; exact one_ne_zero h0
      exact (ENNReal.mul_pos ha₀ (hkl_a_pos a₀).ne').trans_le
        (Finset.single_le_sum (f := fun a : Bool ↦ (Qx : Measure Bool) {a} *
          klDiv (κ a).toMeasure q.toMeasure) (fun _ _ ↦ bot_le) (Finset.mem_univ a₀))
    have hkl_le : klDiv (((Q : Measure (Bool × Bool)).map Prod.fst) ⊗ₘ pmfKernel κ)
        (((Q : Measure (Bool × Bool)).map Prod.fst).prod q.toMeasure) ≤
        ENNReal.ofReal (Real.log 2) := by
      rw [← hQx_coe, klDiv_compProd_pmf_eq_sum]
      exact (Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (hkl_a_le a) bot_le).trans_eq
        (by rw [← Finset.sum_mul, sum_measure_singleton, Finset.coe_univ, measure_univ, one_mul])
    have hdist_eq : (∑ p : Bool × Bool, (Q : Measure (Bool × Bool)).real {p} *
        ∑ c : Bool, (κ p.1 c).toReal * d p.1 p.2 c) = 1 / 4 := by
      have hrow : ∀ a b : Bool, ∑ c : Bool, (κ a c).toReal * d a b c = 1 / 4 := fun a b ↦ by
        cases a <;> simp [κ, d]
      simp_rw [hrow]
      rw [← Finset.sum_mul, sum_measureReal_singleton_univ Q, one_mul]
    obtain ⟨l, hl, code, hcode⟩ := hcov m hm₀_m Q hQ κ q (1 / 4) (Real.log 2)
      (Real.log_nonneg (by norm_num)) hdist_eq.le hkl_le
    refine ⟨hQ, hkl_pos, hkl_le, hdist_eq, l, hl, code, fun x hx ↦ ?_⟩
    obtain ⟨j, hj⟩ := hcode x hx
    exact ⟨j, by linarith⟩
end Witnesses
end ProbabilityTheory
