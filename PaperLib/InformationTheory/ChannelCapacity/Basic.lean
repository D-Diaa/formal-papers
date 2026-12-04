module

public import PaperLib.InformationTheory.ChannelCapacity.Defs
public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import PaperLib.InformationTheory.RateDistortion.Defs
public import PaperLib.Probability.ProbabilityMassFunction.Basic

import PaperLib.InformationTheory.KullbackLeibler.JointConvexity
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import TauCeti.InformationTheory.KullbackLeibler.ChangeOfReference
import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Discrete Relative Entropy (`pmfEKLDiv`), Natural-Base Mutual Information, and the Golden Formula

Foundations of discrete memoryless channel information theory built over Mathlib's `PMF`,
`InformationTheory.klDiv`, and canonical `InformationTheory.DiscreteChannel` /
`InformationTheory.channelOutputPMF` / `InformationTheory.channelJointPMF` from
`PaperLib.InformationTheory.ChannelCapacity.Defs`:

1. **Discrete relative entropy (`InformationTheory.pmfEKLDiv`)**: measurable-space-free relative
   entropy on `PMF Y` bridged to `klDiv` and `discreteKLDiv`, Gibbs' identity
   `pmfEKLDiv_eq_zero_iff`, data processing `pmfEKLDiv_map_le`, joint convexity, and the finite-sum
   characterization `pmfEKLDiv_ne_top_iff` and `pmfEKLDiv_eq_ofReal_sum`.
2. **Channel output support API**: `InformationTheory.support_channelOutputPMF` and
   `InformationTheory.support_le_support_channelOutputPMF` on `channelOutputPMF`.
3. **Natural-base channel mutual information and Golden Formula**:
   `InformationTheory.channelMutualInfoReal` (for `[Fintype X]` and arbitrary output type `Y`,
   bridged to `InformationTheory.channelMutualInfoNat` and `Real.log 2 * channelMutualInfo p W`
   when `[Fintype Y]`), domination and input-entropy bound
   `InformationTheory.channelMutualInfoReal_le_pmfShannonEntropyReal`,
   finite-alphabet entropy decomposition and mutual-information bridge
   `InformationTheory.channelMutualInfoReal_eq_toReal_mutualInfo`, the Golden Formula centroid
   identity (`ofReal_channelMutualInfoReal_add_pmfEKLDiv_eq` and
   `channelMutualInfoReal_add_toReal_pmfEKLDiv_eq`), concavity with exact Jensen–Shannon divergence
   defect (`channelMutualInfoReal_mix_sub_eq`), and zero-information characterization
   (`channelMutualInfoReal_eq_zero_iff`).

## Main declarations

- `InformationTheory.pmfEKLDiv`, `InformationTheory.pmfEKLDiv_eq_klDiv`,
  `InformationTheory.pmfEKLDiv_eq_zero_iff`, `InformationTheory.pmfEKLDiv_map_le`,
  `InformationTheory.pmfEKLDiv_ne_top_iff`, `InformationTheory.pmfEKLDiv_eq_ofReal_sum`,
  `InformationTheory.pmfEKLDiv_eq_ofReal_discreteKLDiv`.
- `InformationTheory.support_channelOutputPMF`,
  `InformationTheory.support_le_support_channelOutputPMF`,
  `InformationTheory.channelMutualInfoReal`,
  `InformationTheory.channelMutualInfoReal_eq_channelMutualInfoNat`,
  `InformationTheory.channelMutualInfoReal_eq_log_two_mul_channelMutualInfo`,
  `InformationTheory.channelMutualInfoReal_le_pmfShannonEntropyReal`,
  `InformationTheory.channelMutualInfoReal_eq_sub_sum_pmfShannonEntropyReal`,
  `InformationTheory.channelMutualInfoReal_eq_toReal_mutualInfo`.
- `InformationTheory.channelMutualInfoReal_add_toReal_pmfEKLDiv_eq`,
  `InformationTheory.ofReal_channelMutualInfoReal_add_pmfEKLDiv_eq`,
  `InformationTheory.ofReal_channelMutualInfoReal_le_sum_pmfEKLDiv`,
  `InformationTheory.channelMutualInfoReal_le_sum_toReal_pmfEKLDiv`,
  `InformationTheory.channelMutualInfoReal_mix_sub_eq`,
  `InformationTheory.add_mul_channelMutualInfoReal_le_mix`,
  `InformationTheory.channelMutualInfoReal_eq_zero_iff`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace InformationTheory

/-! ### 1. Discrete Relative Entropy, Output Support, and Mutual Information -/

section PMFKLDiv

variable {X Y Z : Type*}

/-- Relative entropy between two probability mass functions on an arbitrary type `Y`, valued in
`ℝ≥0∞`, defined via the discrete measurable space `⊤` on `Y`. -/
def pmfEKLDiv (p q : PMF Y) : ℝ≥0∞ :=
  @klDiv Y ⊤ (@PMF.toMeasure Y ⊤ p) (@PMF.toMeasure Y ⊤ q)

/-- Definitional unfolding of `pmfEKLDiv`. -/
theorem pmfEKLDiv_def (p q : PMF Y) :
    pmfEKLDiv p q = @klDiv Y ⊤ (@PMF.toMeasure Y ⊤ p) (@PMF.toMeasure Y ⊤ q) := by rfl

private lemma pmf_ac_iff_support [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (p q : PMF Y) : p.toMeasure ≪ q.toMeasure ↔ p.support ⊆ q.support := by
  refine ⟨fun hac y hy ↦ ?_, fun hsub ↦ Measure.AbsolutelyContinuous.mk fun s hs hqs ↦ ?_⟩
  · rw [PMF.mem_support_iff] at hy ⊢
    intro hqy
    apply hy
    have hq0 : q.toMeasure {y} = 0 := by
      rw [q.toMeasure_apply_singleton y (measurableSet_singleton y), hqy]
    have hp0 := hac hq0
    rwa [p.toMeasure_apply_singleton y (measurableSet_singleton y)] at hp0
  · rw [p.toMeasure_apply hs]
    rw [q.toMeasure_apply hs, tsum_eq_zero_iff] at hqs
    refine tsum_eq_zero_iff.mpr fun y ↦ ?_
    by_cases hys : y ∈ s
    · have hqy : q y = 0 := by simpa [hys] using hqs y
      have hpy : p y = 0 := by by_contra hne; exact (hsub ((p.mem_support_iff y).2 hne)) hqy
      simp [hys, hpy]
    · simp [hys]

private lemma pmf_lintegral_eq_tsum [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (q : PMF Y) (f : Y → ℝ≥0∞) : ∫⁻ y, f y ∂q.toMeasure = ∑' y, q y * f y := by
  rw [← q.restrict_toMeasure_support, lintegral_countable f q.support_countable]
  have h1 : (∑' y : q.support, f y * q.toMeasure {y.1}) = ∑' y : q.support, q y.1 * f y.1 :=
    tsum_congr fun y ↦ by
      rw [q.toMeasure_apply_singleton y.1 (measurableSet_singleton y.1), mul_comm]
  rw [h1]
  exact tsum_subtype_eq_of_support_subset (f := fun y ↦ q y * f y) fun y hy ↦ by
    rw [Function.mem_support] at hy
    exact (q.mem_support_iff y).2 fun hqy ↦ hy (by rw [hqy, zero_mul])

private lemma klDiv_pmf_eq_tsum_of_support_subset [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {p q : PMF Y} (hsub : p.support ⊆ q.support) :
    klDiv p.toMeasure q.toMeasure = ∑' y : Y, q y * ENNReal.ofReal (klFun (p y / q y).toReal) := by
  rw [klDiv_eq_lintegral_klFun_of_ac ((pmf_ac_iff_support p q).2 hsub), pmf_lintegral_eq_tsum]
  refine tsum_congr fun y ↦ ?_
  by_cases hqy : q y = 0
  · simp [hqy]
  · have hq_meas : q.toMeasure {y} ≠ 0 := by
      rwa [q.toMeasure_apply_singleton y (measurableSet_singleton y)]
    have hrn : p.toMeasure.rnDeriv q.toMeasure y = p y / q y := by
      rw [Measure.rnDeriv_eq_measure_singleton_div hq_meas (measure_ne_top _ _),
        p.toMeasure_apply_singleton y (measurableSet_singleton y),
        q.toMeasure_apply_singleton y (measurableSet_singleton y)]
    rw [hrn]

private lemma klDiv_pmf_eq_top_of_not_support_subset [MeasurableSpace Y]
    [MeasurableSingletonClass Y] {p q : PMF Y} (hnot : ¬ p.support ⊆ q.support) :
    klDiv p.toMeasure q.toMeasure = ∞ :=
  klDiv_of_not_ac fun hac ↦ hnot ((pmf_ac_iff_support p q).1 hac)

/-- On any measurable singleton space `Y`, `pmfEKLDiv p q` coincides with `klDiv p.toMeasure
q.toMeasure`. -/
theorem pmfEKLDiv_eq_klDiv [MeasurableSpace Y] [MeasurableSingletonClass Y] (p q : PMF Y) :
    pmfEKLDiv p q = klDiv p.toMeasure q.toMeasure := by
  by_cases hsub : p.support ⊆ q.support
  · rw [pmfEKLDiv_def,
      @klDiv_pmf_eq_tsum_of_support_subset Y ⊤ (@MeasurableSingletonClass.mk Y ⊤ fun _ ↦ trivial)
        p q hsub,
      klDiv_pmf_eq_tsum_of_support_subset hsub]
  · rw [pmfEKLDiv_def,
      @klDiv_pmf_eq_top_of_not_support_subset Y ⊤
        (@MeasurableSingletonClass.mk Y ⊤ fun _ ↦ trivial) p q hsub,
      klDiv_pmf_eq_top_of_not_support_subset hsub]

/-- Self-divergence vanishes: `pmfEKLDiv p p = 0`. -/
@[simp, grind =]
theorem pmfEKLDiv_self (p : PMF Y) : pmfEKLDiv p p = 0 := by
  let _ : MeasurableSpace Y := ⊤
  rw [pmfEKLDiv_def, klDiv_self]

/-- Gibbs identity: `pmfEKLDiv p q = 0` if and only if `p = q`. -/
@[simp, grind =]
theorem pmfEKLDiv_eq_zero_iff (p q : PMF Y) : pmfEKLDiv p q = 0 ↔ p = q := by
  let _ : MeasurableSpace Y := ⊤
  rw [pmfEKLDiv_def, klDiv_eq_zero_iff, PMF.toMeasure_inj]

/-- On a finite type `Y`, `pmfEKLDiv p q = ∞` iff `¬ p.support ⊆ q.support`. -/
theorem pmfEKLDiv_eq_top_iff [Finite Y] (p q : PMF Y) :
    pmfEKLDiv p q = ∞ ↔ ¬ p.support ⊆ q.support := by
  let _ : MeasurableSpace Y := ⊤
  have _ : MeasurableSingletonClass Y := ⟨fun _ ↦ trivial⟩
  rw [pmfEKLDiv_eq_klDiv, klDiv_eq_top_iff, pmf_ac_iff_support]
  exact ⟨fun h hsub ↦ h hsub Integrable.of_finite, fun h hsub _ ↦ h hsub⟩

/-- On a finite type `Y`, `pmfEKLDiv p q ≠ ∞` iff `p.support ⊆ q.support`. -/
theorem pmfEKLDiv_ne_top_iff [Finite Y] (p q : PMF Y) :
    pmfEKLDiv p q ≠ ∞ ↔ p.support ⊆ q.support := by
  rw [ne_eq, pmfEKLDiv_eq_top_iff, not_not]

/-- Explicit finite-sum evaluation of `pmfEKLDiv p q` when `p.support ⊆ q.support`. -/
theorem pmfEKLDiv_eq_ofReal_sum [Fintype Y] {p q : PMF Y} (hsub : p.support ⊆ q.support) :
    pmfEKLDiv p q =
      ENNReal.ofReal (∑ y : Y, (p y).toReal * Real.log ((p y).toReal / (q y).toReal)) := by
  let _ : MeasurableSpace Y := ⊤
  have _ : MeasurableSingletonClass Y := ⟨fun _ ↦ trivial⟩
  rw [pmfEKLDiv_eq_klDiv, klDiv_of_ac_of_integrable ((pmf_ac_iff_support p q).2 hsub)
    Integrable.of_finite, integral_fintype Integrable.of_finite, probReal_univ, probReal_univ,
    add_sub_cancel_right]
  congr 1
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  simp only [smul_eq_mul]
  by_cases hpy : p y = 0
  · simp [Measure.real, p.toMeasure_apply_singleton y (measurableSet_singleton y), hpy]
  · have hqy : q y ≠ 0 := hsub ((p.mem_support_iff y).2 hpy)
    have hq_meas : q.toMeasure {y} ≠ 0 := by
      rwa [q.toMeasure_apply_singleton y (measurableSet_singleton y)]
    rw [Measure.llr_eq_log_real_div_real_singleton _ _ y hq_meas (measure_ne_top _ _),
      measureReal_def, measureReal_def,
      p.toMeasure_apply_singleton y (measurableSet_singleton y),
      q.toMeasure_apply_singleton y (measurableSet_singleton y)]

/-- Bridge from `pmfEKLDiv p q` to `discreteKLDiv` on finite types under support domination. -/
theorem pmfEKLDiv_eq_ofReal_discreteKLDiv [Fintype Y] {p q : PMF Y} (hsub : p.support ⊆ q.support) :
    pmfEKLDiv p q =
      ENNReal.ofReal (discreteKLDiv (fun y ↦ (p y).toReal) (fun y ↦ (q y).toReal)) := by
  rw [pmfEKLDiv_eq_ofReal_sum hsub, discreteKLDiv_eq_sum]

/-- Real-valued finite-sum evaluation of `(pmfEKLDiv p q).toReal` when `p.support ⊆ q.support`. -/
theorem toReal_pmfEKLDiv_eq_sum [Fintype Y] {p q : PMF Y} (hsub : p.support ⊆ q.support) :
    (pmfEKLDiv p q).toReal = ∑ y : Y, (p y).toReal * Real.log ((p y).toReal / (q y).toReal) := by
  let _ : MeasurableSpace Y := ⊤
  have _ : MeasurableSingletonClass Y := ⟨fun _ ↦ trivial⟩
  have hfin : pmfEKLDiv p q ≠ ∞ := (pmfEKLDiv_ne_top_iff p q).2 hsub
  have hnn : 0 ≤ ∑ y : Y, (p y).toReal * Real.log ((p y).toReal / (q y).toReal) := by
    rw [← discreteKLDiv_eq_sum]
    exact discreteKLDiv_nonneg (fun _ ↦ ENNReal.toReal_nonneg) (fun _ ↦ ENNReal.toReal_nonneg)
      p.sum_toReal_eq_one q.sum_toReal_eq_one fun y hy ↦ by
        have hqy : q y = 0 := ((ENNReal.toReal_eq_zero_iff _).1 hy).resolve_right (q.apply_ne_top y)
        have hpy : p y = 0 := by by_contra hne; exact (hsub ((p.mem_support_iff y).2 hne)) hqy
        simp [hpy]
  have heq := pmfEKLDiv_eq_ofReal_sum hsub
  exact (ENNReal.ofReal_eq_ofReal_iff ENNReal.toReal_nonneg hnn).1
    (by simpa [ENNReal.ofReal_toReal hfin] using heq)

/-- Data processing inequality for `pmfEKLDiv` under pushforward by any map `f : Y → Z`. -/
theorem pmfEKLDiv_map_le (p q : PMF Y) (f : Y → Z) :
    pmfEKLDiv (p.map f) (q.map f) ≤ pmfEKLDiv p q := by
  let _ : MeasurableSpace Y := ⊤
  let _ : MeasurableSpace Z := ⊤
  rw [pmfEKLDiv_def, pmfEKLDiv_def, ← PMF.toMeasure_map f p measurable_from_top,
    ← PMF.toMeasure_map f q measurable_from_top]
  exact klDiv_map_le p.toMeasure q.toMeasure measurable_from_top

/-- Unconditional cross-entropy decomposition via `pmfEKLDiv`. -/
theorem pmfCrossEntropy_eq_pmfShannonEntropy_add_pmfEKLDiv (p q : PMF Y) :
    pmfCrossEntropy p q = pmfShannonEntropy p + pmfEKLDiv p q :=
  pmfCrossEntropy_eq_pmfShannonEntropy_add_klDiv_top p q

/-- Joint convexity of `pmfEKLDiv` under `PMF.mix`. -/
theorem pmfEKLDiv_mix_le {a b : ℝ≥0} (hab : a + b = 1) (p₁ p₂ q₁ q₂ : PMF Y) :
    pmfEKLDiv (p₁.mix hab p₂) (q₁.mix hab q₂) ≤
      (a : ℝ≥0∞) * pmfEKLDiv p₁ q₁ + (b : ℝ≥0∞) * pmfEKLDiv p₂ q₂ := by
  let _ : MeasurableSpace Y := ⊤
  rw [pmfEKLDiv_def, pmfEKLDiv_def, pmfEKLDiv_def, PMF.toMeasure_mix hab p₁ p₂,
    PMF.toMeasure_mix hab q₁ q₂]
  exact klDiv_smul_add_smul_le_add hab

end PMFKLDiv

section ChannelOutputSupport

variable {X Y : Type*}

/-- The support of `channelOutputPMF p W` is the union of `(W x).support` over `x ∈ p.support`. -/
theorem support_channelOutputPMF (p : PMF X) (W : DiscreteChannel X Y) :
    (channelOutputPMF p W).support = ⋃ x ∈ p.support, (W x).support :=
  PMF.support_bind p W

/-- Every input `x ∈ p.support` has `(W x).support ⊆ (channelOutputPMF p W).support`. -/
theorem support_le_support_channelOutputPMF {p : PMF X} {x : X} (hx : x ∈ p.support)
    (W : DiscreteChannel X Y) :
    (W x).support ⊆ (channelOutputPMF p W).support := by
  rw [support_channelOutputPMF]
  exact Set.subset_biUnion_of_mem (u := fun x' ↦ (W x').support) hx

end ChannelOutputSupport

section ChannelMutualInfo

variable {X Y : Type*}

/-- Natural-base channel mutual information `I(p, W) = ∑ x, p(x) D(W(·|x) ‖ pW)` between input
`p : PMF X` and channel `W : DiscreteChannel X Y` for `[Fintype X]` and arbitrary `Y`.
When `[Fintype Y]`, this agrees with `channelMutualInfoNat p W` and
`Real.log 2 * channelMutualInfo p W`. -/
def channelMutualInfoReal [Fintype X] (p : PMF X) (W : DiscreteChannel X Y) : ℝ :=
  ∑ x : X, (p x).toReal * (pmfEKLDiv (W x) (channelOutputPMF p W)).toReal

/-- Definitional unfolding of `channelMutualInfoReal`. -/
theorem channelMutualInfoReal_def [Fintype X] (p : PMF X) (W : DiscreteChannel X Y) :
    channelMutualInfoReal p W =
      ∑ x : X, (p x).toReal * (pmfEKLDiv (W x) (channelOutputPMF p W)).toReal := by
  rfl

/-- Channel mutual information is always nonnegative. -/
theorem channelMutualInfoReal_nonneg [Fintype X] (p : PMF X) (W : DiscreteChannel X Y) :
    0 ≤ channelMutualInfoReal p W :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

/-- A deterministic input `PMF.pure a` yields zero channel mutual information. -/
@[simp]
theorem channelMutualInfoReal_pure [Fintype X] (a : X) (W : DiscreteChannel X Y) :
    channelMutualInfoReal (PMF.pure a) W = 0 := by
  classical
  rw [channelMutualInfoReal_def, channelOutputPMF_pure]
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  by_cases hx : x = a
  · subst hx; simp
  · simp [PMF.pure_apply, hx]

/-- Domination bound for each input slice `W x` (`x ∈ p.support`) relative to
`channelOutputPMF p W`. -/
theorem pmfEKLDiv_channelOutputPMF_le_of_mem_support [Finite X] {p : PMF X} {x : X}
    (hx : x ∈ p.support) (W : DiscreteChannel X Y) :
    pmfEKLDiv (W x) (channelOutputPMF p W) ≤ ENNReal.ofReal (-Real.log (p x).toReal) := by
  let _ : Fintype X := Fintype.ofFinite X
  let _ : MeasurableSpace Y := ⊤
  have _ : MeasurableSingletonClass Y := ⟨fun _ ↦ trivial⟩
  have hpx0 : p x ≠ 0 := (p.mem_support_iff x).1 hx
  have hpx_pos : 0 < (p x).toReal := ENNReal.toReal_pos hpx0 (p.apply_ne_top x)
  have hpx_le1 : (p x).toReal ≤ 1 := ENNReal.toReal_mono ENNReal.one_ne_top (p.coe_le_one x)
  have hlog_nn : 0 ≤ -Real.log (p x).toReal := neg_nonneg.mpr (Real.log_nonpos hpx_pos.le hpx_le1)
  let Q := (W x).toMeasure
  let R := (channelOutputPMF p W).toMeasure
  have hsmul : p x • Q ≤ R := Measure.le_iff'.mpr fun s ↦ by
    rw [smul_apply, smul_eq_mul, (W x).toMeasure_apply_eq_tsum,
      (channelOutputPMF p W).toMeasure_apply_eq_tsum, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun y ↦ ?_
    by_cases hys : y ∈ s
    · simp only [Set.indicator_of_mem hys]
      rw [channelOutputPMF_apply_fintype]
      exact Finset.single_le_sum (f := fun x' ↦ p x' * W x' y) (fun _ _ ↦ zero_le)
        (Finset.mem_univ x)
    · simp [hys]
  have hQR : Q ≪ R :=
    (Measure.absolutelyContinuous_smul hpx0).trans (Measure.absolutelyContinuous_of_le hsmul)
  have hrn_le : ∀ᵐ y ∂R, (Q.rnDeriv R y).toReal ≤ (p x).toReal⁻¹ := by
    have hmul : ∀ᵐ y ∂R, p x * Q.rnDeriv R y ≤ 1 := by
      refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (by fun_prop) fun A _ _ ↦ ?_
      rw [lintegral_const_mul _ (by fun_prop), Measure.setLIntegral_rnDeriv hQR]
      simpa [smul_apply, smul_eq_mul] using hsmul A
    filter_upwards [hmul] with y hy
    have hy' : Q.rnDeriv R y ≤ (p x)⁻¹ :=
      ENNReal.le_inv_iff_mul_le.mpr (mul_comm (Q.rnDeriv R y) _ ▸ hy)
    simpa [ENNReal.toReal_inv] using
      ENNReal.toReal_mono (ENNReal.inv_ne_top.mpr hpx0) hy'
  have hpt : ∀ᵐ y ∂R, klFun (Q.rnDeriv R y).toReal ≤
      (Q.rnDeriv R y).toReal * (-Real.log (p x).toReal) + 1 - (Q.rnDeriv R y).toReal := by
    filter_upwards [hrn_le] with y hy
    rw [klFun_apply]
    have hnn : 0 ≤ (Q.rnDeriv R y).toReal := ENNReal.toReal_nonneg
    rcases hnn.eq_or_lt with hu0 | hu_pos
    · simp [← hu0]
    · have hlog : Real.log (Q.rnDeriv R y).toReal ≤ -Real.log (p x).toReal := by
        simpa [Real.log_inv] using Real.log_le_log hu_pos hy
      nlinarith [mul_le_mul_of_nonneg_left hlog hu_pos.le]
  have hint_kl : Integrable (fun y ↦ klFun (Q.rnDeriv R y).toReal) R := by
    refine integrable_of_le_of_le (f := fun y ↦ klFun (Q.rnDeriv R y).toReal)
      (g₁ := fun _ ↦ 0)
      (g₂ := fun y ↦ (Q.rnDeriv R y).toReal * (-Real.log (p x).toReal) + 1)
      measurable_from_top.aestronglyMeasurable
      (ae_of_all _ fun _ ↦ klFun_nonneg ENNReal.toReal_nonneg) ?_
      (integrable_const 0)
      ((Measure.integrable_toReal_rnDeriv.mul_const _).add (integrable_const 1))
    filter_upwards [hpt] with y hy
    have hnn : 0 ≤ (Q.rnDeriv R y).toReal := ENNReal.toReal_nonneg
    linarith
  have hint_rhs : Integrable
      (fun y ↦ (Q.rnDeriv R y).toReal * (-Real.log (p x).toReal) + 1 - (Q.rnDeriv R y).toReal) R :=
    ((Measure.integrable_toReal_rnDeriv.mul_const _).add (integrable_const 1)).sub
      Measure.integrable_toReal_rnDeriv
  have hI_le : ∫ y, klFun (Q.rnDeriv R y).toReal ∂R ≤ -Real.log (p x).toReal := by
    refine (integral_mono_ae hint_kl hint_rhs hpt).trans_eq ?_
    calc ∫ y, (Q.rnDeriv R y).toReal * (-Real.log (p x).toReal) + 1 - (Q.rnDeriv R y).toReal ∂R
        = (∫ y, (Q.rnDeriv R y).toReal * (-Real.log (p x).toReal) + 1 ∂R) -
            ∫ y, (Q.rnDeriv R y).toReal ∂R :=
          integral_sub ((Measure.integrable_toReal_rnDeriv.mul_const _).add (integrable_const 1))
            Measure.integrable_toReal_rnDeriv
      _ = ((∫ y, (Q.rnDeriv R y).toReal ∂R) * (-Real.log (p x).toReal) + ∫ _ : Y, (1 : ℝ) ∂R) -
            ∫ y, (Q.rnDeriv R y).toReal ∂R := by
          rw [integral_add (Measure.integrable_toReal_rnDeriv.mul_const _) (integrable_const 1),
            integral_mul_const]
      _ = -Real.log (p x).toReal := by
          have hrn_int : ∫ y, (Q.rnDeriv R y).toReal ∂R = 1 := by
            have h1 := Measure.integral_toReal_rnDeriv hQR
            simpa [measureReal_def] using h1
          rw [hrn_int, integral_const, smul_eq_mul, probReal_univ, one_mul, one_mul]
          ring
  rw [pmfEKLDiv_eq_klDiv, klDiv_eq_lintegral_klFun_of_ac hQR,
    ← ofReal_integral_eq_lintegral_ofReal hint_kl
      (ae_of_all _ fun _ ↦ klFun_nonneg ENNReal.toReal_nonneg)]
  exact ENNReal.ofReal_le_ofReal hI_le

/-- On a finite input type `X`, `pmfEKLDiv (W x) (channelOutputPMF p W)` is finite for all
`x ∈ p.support`. -/
theorem pmfEKLDiv_channelOutputPMF_ne_top [Finite X] {p : PMF X} {x : X} (hx : x ∈ p.support)
    (W : DiscreteChannel X Y) : pmfEKLDiv (W x) (channelOutputPMF p W) ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (pmfEKLDiv_channelOutputPMF_le_of_mem_support hx W)

/-- Channel mutual information is bounded above by the input Shannon entropy `H(p)`. -/
theorem channelMutualInfoReal_le_pmfShannonEntropyReal [Fintype X] (p : PMF X)
    (W : DiscreteChannel X Y) :
    channelMutualInfoReal p W ≤ pmfShannonEntropyReal p := by
  rw [channelMutualInfoReal_def, pmfShannonEntropyReal_def]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  by_cases hpx : p x = 0
  · simp [hpx]
  · have hx : x ∈ p.support := (p.mem_support_iff x).2 hpx
    have hlog_nn : 0 ≤ -Real.log (p x).toReal :=
      neg_nonneg.mpr (Real.log_nonpos ENNReal.toReal_nonneg
        (ENNReal.toReal_mono ENNReal.one_ne_top (p.coe_le_one x)))
    have hkl : (pmfEKLDiv (W x) (channelOutputPMF p W)).toReal ≤ -Real.log (p x).toReal := by
      have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top
        (pmfEKLDiv_channelOutputPMF_le_of_mem_support hx W)
      rwa [ENNReal.toReal_ofReal hlog_nn] at h
    calc (p x).toReal * (pmfEKLDiv (W x) (channelOutputPMF p W)).toReal
        ≤ (p x).toReal * (-Real.log (p x).toReal) :=
            mul_le_mul_of_nonneg_left hkl ENNReal.toReal_nonneg
      _ = Real.negMulLog (p x).toReal := by rw [Real.negMulLog]; ring

/-- Channel mutual information is bounded above by `Real.log (Fintype.card X)`. -/
theorem channelMutualInfoReal_le_log_card [Fintype X] (p : PMF X) (W : DiscreteChannel X Y) :
    channelMutualInfoReal p W ≤ Real.log (Fintype.card X) :=
  (channelMutualInfoReal_le_pmfShannonEntropyReal p W).trans (pmfShannonEntropyReal_le_log_card p)

/-- On finite input and output alphabets, `channelMutualInfoReal p W = channelMutualInfoNat p W`. -/
theorem channelMutualInfoReal_eq_channelMutualInfoNat [Fintype X] [Fintype Y]
    (p : PMF X) (W : DiscreteChannel X Y) :
    channelMutualInfoReal p W = channelMutualInfoNat p W := by
  rw [channelMutualInfoReal_def, channelMutualInfoNat_eq_sum_discreteKLDiv]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hpx : p x = 0
  · simp [hpx]
  · have hsub := support_le_support_channelOutputPMF ((p.mem_support_iff x).2 hpx) W
    rw [toReal_pmfEKLDiv_eq_sum hsub, discreteKLDiv_eq_sum]

/-- On finite input and output alphabets,
`channelMutualInfoReal p W = Real.log 2 * channelMutualInfo p W`. -/
theorem channelMutualInfoReal_eq_log_two_mul_channelMutualInfo [Fintype X] [Fintype Y]
    (p : PMF X) (W : DiscreteChannel X Y) :
    channelMutualInfoReal p W = Real.log 2 * channelMutualInfo p W := by
  rw [channelMutualInfoReal_eq_channelMutualInfoNat,
    channelMutualInfoNat_eq_log_two_mul_channelMutualInfo]

/-- On finite input and output alphabets, `channelMutualInfoReal p W = H(pW) - ∑ x, p(x) H(W x)`. -/
theorem channelMutualInfoReal_eq_sub_sum_pmfShannonEntropyReal [Fintype X] [Fintype Y]
    (p : PMF X) (W : DiscreteChannel X Y) :
    channelMutualInfoReal p W =
      pmfShannonEntropyReal (channelOutputPMF p W) -
        ∑ x : X, (p x).toReal * pmfShannonEntropyReal (W x) := by
  rw [channelMutualInfoReal_eq_channelMutualInfoNat,
    channelMutualInfoNat_eq_sub_pmfShannonEntropyReal]

/-- Channel mutual information is bounded above by the output Shannon entropy `H(pW)`. -/
theorem channelMutualInfoReal_le_pmfShannonEntropyReal_output [Fintype X] [Fintype Y]
    (p : PMF X) (W : DiscreteChannel X Y) :
    channelMutualInfoReal p W ≤ pmfShannonEntropyReal (channelOutputPMF p W) := by
  rw [channelMutualInfoReal_eq_sub_sum_pmfShannonEntropyReal]
  have hnn : 0 ≤ ∑ x : X, (p x).toReal * pmfShannonEntropyReal (W x) :=
    Finset.sum_nonneg fun x _ ↦ mul_nonneg ENNReal.toReal_nonneg (pmfShannonEntropyReal_nonneg _)
  linarith

/-- Channel mutual information is bounded above by `Real.log (Fintype.card Y)`. -/
theorem channelMutualInfoReal_le_log_card_output [Fintype X] [Fintype Y]
    (p : PMF X) (W : DiscreteChannel X Y) :
    channelMutualInfoReal p W ≤ Real.log (Fintype.card Y) :=
  (channelMutualInfoReal_le_pmfShannonEntropyReal_output p W).trans
    (pmfShannonEntropyReal_le_log_card _)

/-- Bridge between `channelMutualInfoReal p W` and the measure-theoretic `mutualInfo` of
`channelJointPMF p W`. -/
theorem channelMutualInfoReal_eq_toReal_mutualInfo [Fintype X] [Finite Y]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (p : PMF X) (W : DiscreteChannel X Y) :
    channelMutualInfoReal p W = (mutualInfo (channelJointPMF p W).toMeasure).toReal := by
  let _ : Fintype Y := Fintype.ofFinite Y
  rw [channelMutualInfoReal_eq_channelMutualInfoNat,
    toReal_mutualInfo_channelJointPMF_eq_channelMutualInfoNat]

private lemma toMeasure_channelOutputPMF_eq_sum [Fintype X] [MeasurableSpace Y]
    (p : PMF X) (W : DiscreteChannel X Y) :
    (channelOutputPMF p W).toMeasure = ∑ x : X, p x • (W x).toMeasure := by
  ext s hs
  rw [(channelOutputPMF p W).toMeasure_apply hs, FunLike.coe_sum, Finset.sum_apply]
  simp only [smul_apply, smul_eq_mul]
  have hsum : ∑ x : X, p x * (W x).toMeasure s =
      ∑ x : X, ∑' y : Y, p x * s.indicator (W x) y :=
    Finset.sum_congr rfl fun x _ ↦ by rw [(W x).toMeasure_apply hs, ENNReal.tsum_mul_left]
  rw [hsum, ← Summable.tsum_finsetSum (fun _ _ ↦ CompleteLattice.summable)]
  refine tsum_congr fun y ↦ ?_
  by_cases hys : y ∈ s <;> simp [hys, channelOutputPMF_apply_fintype]

private lemma integrable_finset_sum_measure [MeasurableSpace Y] {μ : X → Measure Y}
    {f : Y → ℝ} (s : Finset X) :
    Integrable f (∑ x ∈ s, μ x) ↔ ∀ x ∈ s, Integrable f (μ x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x t hx ih => rw [Finset.sum_insert hx, integrable_add_measure, ih]; simp

private lemma integral_finset_sum_measure [MeasurableSpace Y] {μ : X → Measure Y}
    {f : Y → ℝ} (s : Finset X) (h : ∀ x ∈ s, Integrable f (μ x)) :
    ∫ y, f y ∂(∑ x ∈ s, μ x) = ∑ x ∈ s, ∫ y, f y ∂(μ x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x t hx ih =>
    have hrest : ∀ y ∈ t, Integrable f (μ y) := fun y hy ↦ h y (Finset.mem_insert_of_mem hy)
    rw [Finset.sum_insert hx, Finset.sum_insert hx,
      integral_add_measure (h x (Finset.mem_insert_self x t))
        ((integrable_finset_sum_measure t).2 hrest),
      ih hrest]

private lemma integrable_channelOutputPMF_iff [Finite X] [MeasurableSpace Y]
    (p : PMF X) (W : DiscreteChannel X Y) {f : Y → ℝ} :
    Integrable f (channelOutputPMF p W).toMeasure ↔
      ∀ x : X, p x ≠ 0 → Integrable f (W x).toMeasure := by
  let _ : Fintype X := Fintype.ofFinite X
  rw [toMeasure_channelOutputPMF_eq_sum, integrable_finset_sum_measure]
  refine ⟨fun h x hx ↦ ?_, fun h x _ ↦ ?_⟩
  · exact (integrable_smul_measure hx (p.apply_ne_top x)).1 (h x (Finset.mem_univ x))
  · by_cases hpx : p x = 0
    · simp [hpx]
    · exact (integrable_smul_measure hpx (p.apply_ne_top x)).2 (h x hpx)

private lemma integral_channelOutputPMF [Fintype X] [MeasurableSpace Y]
    (p : PMF X) (W : DiscreteChannel X Y) {f : Y → ℝ}
    (hf : Integrable f (channelOutputPMF p W).toMeasure) :
    ∫ y, f y ∂(channelOutputPMF p W).toMeasure =
      ∑ x : X, (p x).toReal * ∫ y, f y ∂(W x).toMeasure := by
  have hcomp := (integrable_channelOutputPMF_iff p W).1 hf
  rw [toMeasure_channelOutputPMF_eq_sum, integral_finset_sum_measure]
  · refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [integral_smul_measure, smul_eq_mul]
  · intro x _
    by_cases hpx : p x = 0
    · simp [hpx]
    · exact (integrable_smul_measure hpx (p.apply_ne_top x)).2 (hcomp x hpx)

/-- **Golden Formula (real form)** for discrete channels: whenever
`pmfEKLDiv (channelOutputPMF p W) r ≠ ∞`,
`I(p, W) + D(pW ‖ r) = ∑ x, p(x) D(W(·|x) ‖ r)`. -/
theorem channelMutualInfoReal_add_toReal_pmfEKLDiv_eq [Fintype X] (p : PMF X)
    (W : DiscreteChannel X Y) {r : PMF Y} (hfin : pmfEKLDiv (channelOutputPMF p W) r ≠ ∞) :
    channelMutualInfoReal p W + (pmfEKLDiv (channelOutputPMF p W) r).toReal =
      ∑ x : X, (p x).toReal * (pmfEKLDiv (W x) r).toReal := by
  let _ : MeasurableSpace Y := ⊤
  have _ : MeasurableSingletonClass Y := ⟨fun _ ↦ trivial⟩
  set Pbar := channelOutputPMF p W
  rw [pmfEKLDiv_eq_klDiv] at hfin
  obtain ⟨hPbar_r, hint_Pbar⟩ := klDiv_ne_top_iff.mp hfin
  have hint_Wx := (integrable_channelOutputPMF_iff p W).1 hint_Pbar
  have hterm : ∀ x : X,
      (p x).toReal * (pmfEKLDiv (W x) Pbar).toReal +
          (p x).toReal * ∫ y, llr Pbar.toMeasure r.toMeasure y ∂(W x).toMeasure =
        (p x).toReal * (pmfEKLDiv (W x) r).toReal := fun x ↦ by
    by_cases hpx : p x = 0
    · simp [hpx]
    · have hx : x ∈ p.support := (p.mem_support_iff x).2 hpx
      have hWxP : (W x).toMeasure ≪ Pbar.toMeasure :=
        (pmf_ac_iff_support (W x) Pbar).2 (support_le_support_channelOutputPMF hx W)
      have hWx_fin : klDiv (W x).toMeasure Pbar.toMeasure ≠ ∞ := by
        rw [← pmfEKLDiv_eq_klDiv]
        exact pmfEKLDiv_channelOutputPMF_ne_top hx W
      have hint_WxP : Integrable (llr (W x).toMeasure Pbar.toMeasure) (W x).toMeasure :=
        (klDiv_ne_top_iff.mp hWx_fin).2
      have hWx_r : (W x).toMeasure ≪ r.toMeasure := hWxP.trans hPbar_r
      have hchain := TauCeti.llr_add_llr hWxP hWx_r
      have hint_eq : ∫ y, llr (W x).toMeasure Pbar.toMeasure y +
            llr Pbar.toMeasure r.toMeasure y ∂(W x).toMeasure =
          ∫ y, llr (W x).toMeasure r.toMeasure y ∂(W x).toMeasure :=
        integral_congr_ae hchain
      rw [pmfEKLDiv_eq_klDiv, pmfEKLDiv_eq_klDiv,
        toReal_klDiv_of_measure_eq hWxP (by simp),
        toReal_klDiv_of_measure_eq hWx_r (by simp),
        ← mul_add, ← integral_add hint_WxP (hint_Wx x hpx), hint_eq]
  rw [pmfEKLDiv_eq_klDiv, toReal_klDiv_of_measure_eq hPbar_r (by simp),
    integral_channelOutputPMF p W hint_Pbar, channelMutualInfoReal_def, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ ↦ hterm x

/-- **Golden Formula (extended `ℝ≥0∞` form)** for discrete channels: unconditionally for any
reference distribution `r : PMF Y`,
`ENNReal.ofReal (I(p, W)) + D(pW ‖ r) = ∑ x, p(x) D(W(·|x) ‖ r)`. -/
theorem ofReal_channelMutualInfoReal_add_pmfEKLDiv_eq [Fintype X] (p : PMF X)
    (W : DiscreteChannel X Y) (r : PMF Y) :
    ENNReal.ofReal (channelMutualInfoReal p W) + pmfEKLDiv (channelOutputPMF p W) r =
      ∑ x : X, p x * pmfEKLDiv (W x) r := by
  let _ : MeasurableSpace Y := ⊤
  have _ : MeasurableSingletonClass Y := ⟨fun _ ↦ trivial⟩
  set Pbar := channelOutputPMF p W
  by_cases hfin : pmfEKLDiv Pbar r = ∞
  · rw [hfin, add_top]
    symm
    refine eq_top_iff.mpr (le_of_not_gt fun hlt ↦ ?_)
    have hsum_ne : (∑ x : X, p x * pmfEKLDiv (W x) r) ≠ ∞ := hlt.ne
    have hcomp_ne : ∀ x : X, p x ≠ 0 → klDiv (W x).toMeasure r.toMeasure ≠ ∞ := fun x hpx ↦ by
      have hle : p x * pmfEKLDiv (W x) r ≤ ∑ x' : X, p x' * pmfEKLDiv (W x') r :=
        Finset.single_le_sum (f := fun x' ↦ p x' * pmfEKLDiv (W x') r) (fun _ _ ↦ zero_le)
          (Finset.mem_univ x)
      have hmul_ne : p x * pmfEKLDiv (W x) r ≠ ∞ := ne_top_of_le_ne_top hsum_ne hle
      rw [← pmfEKLDiv_eq_klDiv]
      intro htop
      rw [htop, ENNReal.mul_top hpx] at hmul_ne
      exact hmul_ne rfl
    let w : X → ℝ≥0 := fun x ↦ (p x).toNNReal
    have hw : ∑ x : X, w x = 1 := by
      have hcoe : (∑ x : X, (w x : ℝ)) = 1 := by
        change ∑ x : X, (p x).toReal = 1
        exact p.sum_toReal_eq_one
      exact_mod_cast hcoe
    have hmix : Pbar.toMeasure = ∑ x : X, w x • (W x).toMeasure := by
      rw [toMeasure_channelOutputPMF_eq_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [← Measure.coe_nnreal_smul, ENNReal.coe_toNNReal (p.apply_ne_top x)]
    have hr_sum : r.toMeasure = ∑ x : X, w x • r.toMeasure := by
      rw [← Finset.sum_smul, hw, one_smul]
    have hle := klDiv_finset_sum_le (s := Finset.univ) (w := w) hw
      (μ := fun x ↦ (W x).toMeasure) (ν := fun _ ↦ r.toMeasure)
    rw [← hmix, ← hr_sum] at hle
    have hrhs_ne : (∑ x : X, (w x : ℝ≥0∞) * klDiv (W x).toMeasure r.toMeasure) ≠ ∞ := by
      refine (ENNReal.sum_lt_top.mpr fun x _ ↦ ?_).ne
      by_cases hpx : p x = 0
      · simp [w, hpx]
      · exact (ENNReal.mul_ne_top ENNReal.coe_ne_top (hcomp_ne x hpx)).lt_top
    have hbar_ne : pmfEKLDiv Pbar r ≠ ∞ := by
      rw [pmfEKLDiv_eq_klDiv]
      exact ne_top_of_le_ne_top hrhs_ne hle
    exact hbar_ne hfin
  · have hPbar_r : Pbar.toMeasure ≪ r.toMeasure := by
      rw [pmfEKLDiv_eq_klDiv] at hfin
      exact (klDiv_ne_top_iff.mp hfin).1
    have hcomp_ne : ∀ x : X, p x ≠ 0 → pmfEKLDiv (W x) r ≠ ∞ := fun x hpx ↦ by
      have hx : x ∈ p.support := (p.mem_support_iff x).2 hpx
      have hWxP : (W x).toMeasure ≪ Pbar.toMeasure :=
        (pmf_ac_iff_support (W x) Pbar).2 (support_le_support_channelOutputPMF hx W)
      have hWx_fin : klDiv (W x).toMeasure Pbar.toMeasure ≠ ∞ := by
        rw [← pmfEKLDiv_eq_klDiv]
        exact pmfEKLDiv_channelOutputPMF_ne_top hx W
      have hint_Wx := (integrable_channelOutputPMF_iff p W).1
        (klDiv_ne_top_iff.mp (by rwa [pmfEKLDiv_eq_klDiv] at hfin)).2 x hpx
      have hWx_r : (W x).toMeasure ≪ r.toMeasure := hWxP.trans hPbar_r
      have hchain := TauCeti.llr_add_llr hWxP hWx_r
      rw [pmfEKLDiv_eq_klDiv]
      exact klDiv_ne_top hWx_r
        ((integrable_congr hchain).1 ((klDiv_ne_top_iff.mp hWx_fin).2.add hint_Wx))
    have hreal := channelMutualInfoReal_add_toReal_pmfEKLDiv_eq p W hfin
    have hof := congrArg ENNReal.ofReal hreal
    rw [ENNReal.ofReal_add (channelMutualInfoReal_nonneg p W) ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hfin,
      ENNReal.ofReal_sum_of_nonneg (fun x _ ↦
        mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)] at hof
    refine hof.trans (Finset.sum_congr rfl fun x _ ↦ ?_)
    by_cases hpx : p x = 0
    · simp [hpx]
    · rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (p.apply_ne_top x),
        ENNReal.ofReal_toReal (hcomp_ne x hpx)]

/-- Centroid optimality (`ℝ≥0∞` form):
`ENNReal.ofReal (I(p, W)) ≤ ∑ x, p(x) D(W(·|x) ‖ r)`. -/
theorem ofReal_channelMutualInfoReal_le_sum_pmfEKLDiv [Fintype X] (p : PMF X)
    (W : DiscreteChannel X Y) (r : PMF Y) :
    ENNReal.ofReal (channelMutualInfoReal p W) ≤ ∑ x : X, p x * pmfEKLDiv (W x) r := by
  rw [← ofReal_channelMutualInfoReal_add_pmfEKLDiv_eq p W r]
  exact le_self_add

/-- Centroid optimality (real form): whenever `pmfEKLDiv (W x) r ≠ ∞` for all `x ∈ p.support`,
`I(p, W) ≤ ∑ x, p(x) D(W(·|x) ‖ r)`. -/
theorem channelMutualInfoReal_le_sum_toReal_pmfEKLDiv [Fintype X] (p : PMF X)
    (W : DiscreteChannel X Y) (r : PMF Y) :
    (∀ x ∈ p.support, pmfEKLDiv (W x) r ≠ ∞) →
      channelMutualInfoReal p W ≤ ∑ x : X, (p x).toReal * (pmfEKLDiv (W x) r).toReal := by
  intro hfin
  have hle := ofReal_channelMutualInfoReal_le_sum_pmfEKLDiv p W r
  have hsum_eq : ∑ x : X, p x * pmfEKLDiv (W x) r =
      ENNReal.ofReal (∑ x : X, (p x).toReal * (pmfEKLDiv (W x) r).toReal) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun x _ ↦
      mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hpx : p x = 0
    · simp [hpx]
    · rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (p.apply_ne_top x),
        ENNReal.ofReal_toReal (hfin x ((p.mem_support_iff x).2 hpx))]
  rw [hsum_eq, ENNReal.ofReal_le_ofReal_iff
    (Finset.sum_nonneg fun x _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)] at hle
  exact hle

/-- **Jensen–Shannon mixture defect identity** for channel mutual information: for `a, b > 0`
with `a + b = 1` and `pₘ = a p + b q`,
`I(pₘ, W) - (a I(p, W) + b I(q, W)) = a D(pW ‖ pₘW) + b D(qW ‖ pₘW)`. -/
theorem channelMutualInfoReal_mix_sub_eq [Fintype X] {a b : ℝ≥0} (ha : 0 < a) (hb : 0 < b)
    (hab : a + b = 1) (p q : PMF X) (W : DiscreteChannel X Y) :
    channelMutualInfoReal (p.mix hab q) W -
        ((a : ℝ) * channelMutualInfoReal p W + (b : ℝ) * channelMutualInfoReal q W) =
      (a : ℝ) * (pmfEKLDiv (channelOutputPMF p W) (channelOutputPMF (p.mix hab q) W)).toReal +
        (b : ℝ) * (pmfEKLDiv (channelOutputPMF q W) (channelOutputPMF (p.mix hab q) W)).toReal := by
  set pm := p.mix hab q
  set r := channelOutputPMF pm W
  have hp_gold := ofReal_channelMutualInfoReal_add_pmfEKLDiv_eq p W r
  have hq_gold := ofReal_channelMutualInfoReal_add_pmfEKLDiv_eq q W r
  have hpm_gold : ENNReal.ofReal (channelMutualInfoReal pm W) =
      ∑ x : X, pm x * pmfEKLDiv (W x) r := by
    simpa [r] using ofReal_channelMutualInfoReal_add_pmfEKLDiv_eq pm W r
  have hcomb : (a : ℝ≥0∞) * (ENNReal.ofReal (channelMutualInfoReal p W) +
        pmfEKLDiv (channelOutputPMF p W) r) +
      (b : ℝ≥0∞) * (ENNReal.ofReal (channelMutualInfoReal q W) +
        pmfEKLDiv (channelOutputPMF q W) r) =
      ENNReal.ofReal (channelMutualInfoReal pm W) := by
    rw [hp_gold, hq_gold, hpm_gold, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [pm, PMF.mix_apply]
    ring
  have hne_top : (a : ℝ≥0∞) * (ENNReal.ofReal (channelMutualInfoReal p W) +
        pmfEKLDiv (channelOutputPMF p W) r) +
      (b : ℝ≥0∞) * (ENNReal.ofReal (channelMutualInfoReal q W) +
        pmfEKLDiv (channelOutputPMF q W) r) ≠ ∞ :=
    hcomb ▸ ENNReal.ofReal_ne_top
  have hp_ne : pmfEKLDiv (channelOutputPMF p W) r ≠ ∞ := by
    intro htop
    rw [htop, add_top, ENNReal.mul_top (ENNReal.coe_ne_zero.mpr ha.ne'), top_add] at hne_top
    exact hne_top rfl
  have hq_ne : pmfEKLDiv (channelOutputPMF q W) r ≠ ∞ := by
    intro htop
    rw [htop, add_top, ENNReal.mul_top (ENNReal.coe_ne_zero.mpr hb.ne'), add_top] at hne_top
    exact hne_top rfl
  have hp_r := channelMutualInfoReal_add_toReal_pmfEKLDiv_eq p W hp_ne
  have hq_r := channelMutualInfoReal_add_toReal_pmfEKLDiv_eq q W hq_ne
  have hpm_r : channelMutualInfoReal pm W =
      ∑ x : X, (pm x).toReal * (pmfEKLDiv (W x) r).toReal := by
    have hself := channelMutualInfoReal_add_toReal_pmfEKLDiv_eq pm W (r := r) (by simp [r])
    simpa [r] using hself
  have hsum_real : (a : ℝ) * (channelMutualInfoReal p W +
        (pmfEKLDiv (channelOutputPMF p W) r).toReal) +
      (b : ℝ) * (channelMutualInfoReal q W + (pmfEKLDiv (channelOutputPMF q W) r).toReal) =
      channelMutualInfoReal pm W := by
    rw [hp_r, hq_r, hpm_r, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [PMF.mix_apply,
      ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top (p.apply_ne_top x))
        (ENNReal.mul_ne_top ENNReal.coe_ne_top (q.apply_ne_top x)),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal]
    ring
  linarith

/-- **Concavity of channel mutual information** in the input law `p`:
`a I(p, W) + b I(q, W) ≤ I(a p + b q, W)`. -/
theorem add_mul_channelMutualInfoReal_le_mix [Fintype X] {a b : ℝ≥0} (hab : a + b = 1)
    (p q : PMF X) (W : DiscreteChannel X Y) :
    (a : ℝ) * channelMutualInfoReal p W + (b : ℝ) * channelMutualInfoReal q W ≤
      channelMutualInfoReal (p.mix hab q) W := by
  rcases eq_or_ne a 0 with rfl | ha0
  · have hb1 : b = 1 := by simpa using hab
    subst hb1
    rw [show p.mix hab q = q by ext x; simp]
    simp
  rcases eq_or_ne b 0 with rfl | hb0
  · have ha1 : a = 1 := by simpa using hab
    subst ha1
    rw [show p.mix hab q = p by ext x; simp]
    simp
  have hgap := channelMutualInfoReal_mix_sub_eq (pos_iff_ne_zero.2 ha0) (pos_iff_ne_zero.2 hb0)
    hab p q W
  have hnn : 0 ≤ (a : ℝ) *
        (pmfEKLDiv (channelOutputPMF p W) (channelOutputPMF (p.mix hab q) W)).toReal +
      (b : ℝ) * (pmfEKLDiv (channelOutputPMF q W) (channelOutputPMF (p.mix hab q) W)).toReal := by
    positivity
  linarith

/-- Channel mutual information `I(p, W)` vanishes if and only if every input `x ∈ p.support`
produces the exact same output distribution `W x = channelOutputPMF p W`. -/
theorem channelMutualInfoReal_eq_zero_iff [Fintype X] (p : PMF X) (W : DiscreteChannel X Y) :
    channelMutualInfoReal p W = 0 ↔ ∀ x ∈ p.support, W x = channelOutputPMF p W := by
  rw [channelMutualInfoReal_def, Finset.sum_eq_zero_iff_of_nonneg
    fun x _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg]
  refine ⟨fun h x hx ↦ ?_, fun h x _ ↦ ?_⟩
  · have hx0 : p x ≠ 0 := (p.mem_support_iff x).1 hx
    have hterm := mul_eq_zero.mp (h x (Finset.mem_univ x))
    have hp_pos : (p x).toReal ≠ 0 := (ENNReal.toReal_pos hx0 (p.apply_ne_top x)).ne'
    have hkl0 : pmfEKLDiv (W x) (channelOutputPMF p W) = 0 :=
      ((ENNReal.toReal_eq_zero_iff _).1 (hterm.resolve_left hp_pos)).resolve_right
        (pmfEKLDiv_channelOutputPMF_ne_top hx W)
    exact (pmfEKLDiv_eq_zero_iff _ _).1 hkl0
  · by_cases hpx : p x = 0
    · simp [hpx]
    · rw [h x ((p.mem_support_iff x).2 hpx), pmfEKLDiv_self]
      simp

end ChannelMutualInfo

end InformationTheory
