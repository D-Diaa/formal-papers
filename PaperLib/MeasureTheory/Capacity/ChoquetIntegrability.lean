module

public import PaperLib.MeasureTheory.Capacity.Normalized
public import PaperLib.MeasureTheory.Capacity.ChoquetIntegral

import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Topology.Order.Monotone
import Mathlib.Tactic.Linarith

/-!
# Unbounded Choquet Integrability, Elementary Calculus, and Probability Agreement

This module bridges normalized capacities (`ProbabilityTheory.IsCapacity`,
`ProbabilityTheory.IsSubmodularCapacity`) with `MeasureTheory.IsMonotoneCapacity` and
`MeasureTheory.IsSubmodularCapacity`, proves the strict-superlevel tail representation of
`MeasureTheory.choquetSetIntegral` for arbitrary measurable functions, develops improper Choquet
integrability (`MeasureTheory.ChoquetIntegrable`) and the extended-nonnegative Choquet integral
(`MeasureTheory.choquetIntegralE`) together with their unbounded calculus (monotonicity,
calibration, positive homogeneity, translation invariance, union subadditivity, and null-set
excision), and proves exact agreement with Lebesgue and Bochner integration for probability
measures, all under standard Lean axioms.

## Main declarations

* `ProbabilityTheory.IsCapacity.isMonotoneCapacity`,
  `ProbabilityTheory.IsSubmodularCapacity.isSubmodularCapacity`: bridges to unnormalized capacities.
* `MeasureTheory.choquetIntegralE`, `MeasureTheory.ChoquetIntegrable`,
  `MeasureTheory.choquetSetIntegral_eq_strict_tail`: extended Choquet integral, improper Choquet
  integrability, and strict-tail formula for `MeasureTheory.choquetSetIntegral`.
* `MeasureTheory.choquetIntegralE_ofReal_lt_top_iff`, `MeasureTheory.choquetIntegralE_ofReal`,
  `MeasureTheory.choquetSetIntegral_eq_toReal_choquetIntegralE`: bridge between real nonnegative and
  extended Choquet integrals.
* `MeasureTheory.choquetIntegralE_mono`, `MeasureTheory.choquetSetIntegral_mono_of_integrable`,
  `MeasureTheory.choquetSetIntegral_const_of_isCapacity`,
  `MeasureTheory.choquetIntegralE_const_mul`, `MeasureTheory.choquetSetIntegral_const_mul`,
  `MeasureTheory.choquetSetIntegral_add_const_of_integrable`,
  `MeasureTheory.choquetSetIntegral_union_le_of_nonneg`,
  `MeasureTheory.choquetSetIntegral_sdiff_of_measure_zero`: unbounded Choquet calculus.
* `MeasureTheory.choquetIntegralE_eq_setLIntegral_of_isProbabilityMeasure`,
  `MeasureTheory.choquetIntegrable_measureReal_iff`,
  `MeasureTheory.choquetSetIntegral_eq_setIntegral_of_isProbabilityMeasure`,
  `MeasureTheory.choquetSetIntegral_eq_integral_of_isProbabilityMeasure`: agreement with Lebesgue
  and Bochner integration for probability measures.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-- Every normalized capacity is a monotone capacity in the sense of
`MeasureTheory.IsMonotoneCapacity`. -/
theorem IsCapacity.isMonotoneCapacity {Ω : Type*} [MeasurableSpace Ω] {μ : Set Ω → ℝ}
    (hμ : IsCapacity μ) : MeasureTheory.IsMonotoneCapacity μ :=
  ⟨hμ.map_empty, fun _ _ hA hB hAB ↦ hμ.mono hA hB hAB⟩

/-- Every submodular normalized capacity is a submodular capacity in the sense of
`MeasureTheory.IsSubmodularCapacity`. -/
theorem IsSubmodularCapacity.isSubmodularCapacity {Ω : Type*} [MeasurableSpace Ω] {μ : Set Ω → ℝ}
    (hμ : ProbabilityTheory.IsSubmodularCapacity μ) : MeasureTheory.IsSubmodularCapacity μ :=
  ⟨hμ.toIsCapacity.isMonotoneCapacity, fun _ _ hA hB ↦ hμ.union_add_inter_le hA hB⟩

end ProbabilityTheory

namespace MeasureTheory

open ProbabilityTheory

section ChoquetDef

variable {Ω : Type*}

/-- Extended-nonnegative **Choquet integral** of `f : Ω → ℝ≥0∞` over `A : Set Ω` with respect to
`μ`: `∫⁻ t in (0, ∞), ENNReal.ofReal (μ({ENNReal.ofReal t < f} ∩ A)) dt`. -/
noncomputable def choquetIntegralE (μ : Set Ω → ℝ) (A : Set Ω) (f : Ω → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (μ ({ω | ENNReal.ofReal t < f ω} ∩ A))

/-- Definitional unfolding of `MeasureTheory.choquetIntegralE`. -/
theorem choquetIntegralE_def (μ : Set Ω → ℝ) (A : Set Ω) (f : Ω → ℝ≥0∞) :
    choquetIntegralE μ A f =
      ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (μ ({ω | ENNReal.ofReal t < f ω} ∩ A)) := rfl

variable [MeasurableSpace Ω]

/-- Integrability predicate for the real-valued Choquet integral: `f` is measurable and both
the positive and negative tail integrands are Lebesgue integrable on `(0, ∞)` and `(-∞, 0)`. -/
def ChoquetIntegrable (μ : Set Ω → ℝ) (A : Set Ω) (f : Ω → ℝ) : Prop :=
  Measurable f ∧
    IntegrableOn (fun t ↦ μ ({ω | t < f ω} ∩ A)) (Set.Ioi 0) ∧
    IntegrableOn (fun t ↦ μ ({ω | t < f ω} ∩ A) - μ A) (Set.Iio 0)

/-- Definitional unfolding of `MeasureTheory.ChoquetIntegrable`. -/
theorem choquetIntegrable_def (μ : Set Ω → ℝ) (A : Set Ω) (f : Ω → ℝ) :
    ChoquetIntegrable μ A f ↔
      Measurable f ∧
        IntegrableOn (fun t ↦ μ ({ω | t < f ω} ∩ A)) (Set.Ioi 0) ∧
        IntegrableOn (fun t ↦ μ ({ω | t < f ω} ∩ A) - μ A) (Set.Iio 0) := Iff.rfl

/-- Logical characterization of `MeasureTheory.ChoquetIntegrable`. -/
@[simp, grind =] theorem choquetIntegrable_iff {μ : Set Ω → ℝ} {A : Set Ω} {f : Ω → ℝ} :
    ChoquetIntegrable μ A f ↔
      Measurable f ∧
        IntegrableOn (fun t ↦ μ ({ω | t < f ω} ∩ A)) (Set.Ioi 0) ∧
        IntegrableOn (fun t ↦ μ ({ω | t < f ω} ∩ A) - μ A) (Set.Iio 0) := Iff.rfl

omit [MeasurableSpace Ω] in
private lemma integrableOn_tail_Iio_of_nonneg {μ : Set Ω → ℝ} {A : Set Ω} {f : Ω → ℝ}
    (hf0 : ∀ ω ∈ A, 0 ≤ f ω) :
    Set.EqOn (fun t ↦ μ ({ω | t < f ω} ∩ A) - μ A) (fun _ ↦ 0) (Set.Iio 0) := by
  intro t ht
  dsimp only
  have heq : {ω | t < f ω} ∩ A = A := by
    ext ω; exact ⟨fun h ↦ h.2, fun h ↦ ⟨lt_of_lt_of_le ht (hf0 ω h), h⟩⟩
  rw [heq, sub_self]

private lemma measurableSet_ge_inter {A : Set Ω} (hA : MeasurableSet A) {f : Ω → ℝ}
    (hf : Measurable f) (t : ℝ) : MeasurableSet ({ω | t ≤ f ω} ∩ A) :=
  (hf measurableSet_Ici).inter hA

private lemma measurableSet_gt_inter {A : Set Ω} (hA : MeasurableSet A) {f : Ω → ℝ}
    (hf : Measurable f) (t : ℝ) : MeasurableSet ({ω | t < f ω} ∩ A) :=
  (hf measurableSet_Ioi).inter hA

private lemma measurableSet_gt_interE {A : Set Ω} (hA : MeasurableSet A) {f : Ω → ℝ≥0∞}
    (hf : Measurable f) (t : ℝ) : MeasurableSet ({ω | ENNReal.ofReal t < f ω} ∩ A) :=
  (hf measurableSet_Ioi).inter hA

private lemma antitone_closed_tail {μ : Set Ω → ℝ} (hμ : IsCapacity μ) {A : Set Ω}
    (hA : MeasurableSet A) {f : Ω → ℝ} (hf : Measurable f) :
    Antitone (fun t : ℝ ↦ μ ({ω | t ≤ f ω} ∩ A)) :=
  fun _ _ hst ↦ hμ.mono (measurableSet_ge_inter hA hf _) (measurableSet_ge_inter hA hf _)
    fun _ ⟨h, ha⟩ ↦ ⟨hst.trans h, ha⟩

private lemma antitone_tail {μ : Set Ω → ℝ} (hμ : IsCapacity μ) {A : Set Ω} (hA : MeasurableSet A)
    {f : Ω → ℝ} (hf : Measurable f) : Antitone (fun t : ℝ ↦ μ ({ω | t < f ω} ∩ A)) :=
  fun _ _ hst ↦ hμ.mono (measurableSet_gt_inter hA hf _) (measurableSet_gt_inter hA hf _)
    fun _ ⟨h, ha⟩ ↦ ⟨hst.trans_lt h, ha⟩

private lemma antitone_tailE {μ : Set Ω → ℝ} (hμ : IsCapacity μ) {A : Set Ω} (hA : MeasurableSet A)
    {f : Ω → ℝ≥0∞} (hf : Measurable f) :
    Antitone (fun t : ℝ ↦ μ ({ω | ENNReal.ofReal t < f ω} ∩ A)) :=
  fun _ _ hst ↦ hμ.mono (measurableSet_gt_interE hA hf _) (measurableSet_gt_interE hA hf _)
    fun _ ⟨h, ha⟩ ↦ ⟨(ENNReal.ofReal_le_ofReal hst).trans_lt h, ha⟩

private lemma measurable_tail {μ : Set Ω → ℝ} (hμ : IsCapacity μ) {A : Set Ω} (hA : MeasurableSet A)
    {f : Ω → ℝ} (hf : Measurable f) : Measurable (fun t : ℝ ↦ μ ({ω | t < f ω} ∩ A)) :=
  (antitone_tail hμ hA hf).measurable

private lemma closed_tail_ae_eq_strict_tail {μ : Set Ω → ℝ} (hμ : IsCapacity μ) {A : Set Ω}
    (hA : MeasurableSet A) {f : Ω → ℝ} (hf : Measurable f) :
    (fun t : ℝ ↦ μ ({ω | t ≤ f ω} ∩ A)) =ᵐ[volume] fun t : ℝ ↦ μ ({ω | t < f ω} ∩ A) := by
  let g₁ : ℝ → ℝ := fun t ↦ μ ({ω | t ≤ f ω} ∩ A)
  let g₂ : ℝ → ℝ := fun t ↦ μ ({ω | t < f ω} ∩ A)
  have hcnt : {t : ℝ | ¬ContinuousAt g₁ t}.Countable :=
    (antitone_closed_tail hμ hA hf).countable_not_continuousAt
  rw [Filter.EventuallyEq, ae_iff]
  refine measure_mono_null (fun t ht ↦ ?_) (hcnt.measure_zero volume)
  intro hcont
  apply ht
  have hle : g₂ t ≤ g₁ t :=
    hμ.mono (measurableSet_gt_inter hA hf t) (measurableSet_ge_inter hA hf t)
      fun ω ⟨h, ha⟩ ↦ ⟨by change t ≤ f ω; exact le_of_lt (show t < f ω from h), ha⟩
  by_contra hne
  have hpos : 0 < g₁ t - g₂ t := sub_pos.mpr (lt_of_le_of_ne hle (Ne.symm hne))
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp hcont (g₁ t - g₂ t) hpos
  have hdist : dist (t + δ / 2) t < δ := by
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hδ)]
    linarith
  have hlt := hclose hdist
  rw [Real.dist_eq] at hlt
  have hstep : g₁ (t + δ / 2) ≤ g₂ t :=
    hμ.mono (measurableSet_ge_inter hA hf (t + δ / 2)) (measurableSet_gt_inter hA hf t)
      fun ω ⟨h, ha⟩ ↦ ⟨by change t < f ω; linarith [show t + δ / 2 ≤ f ω from h], ha⟩
  linarith [(abs_lt.mp hlt).1]

/-- Strict-superlevel tail representation of `MeasureTheory.choquetSetIntegral` for any measurable
function `f : Ω → ℝ` and measurable set `A` with respect to a normalized capacity `μ`. -/
theorem choquetSetIntegral_eq_strict_tail {μ : Set Ω → ℝ} (hμ : IsCapacity μ) {A : Set Ω}
    (hA : MeasurableSet A) {f : Ω → ℝ} (hf : Measurable f) :
    choquetSetIntegral μ A f =
      (∫ t in Set.Ioi (0 : ℝ), μ ({ω | t < f ω} ∩ A)) +
        ∫ t in Set.Iio (0 : ℝ), (μ ({ω | t < f ω} ∩ A) - μ A) := by
  have hae := closed_tail_ae_eq_strict_tail hμ hA hf
  rw [choquetSetIntegral_def, choquetIntegral_def, Set.univ_inter, integral_Iic_eq_integral_Iio]
  congr 1
  · exact integral_congr_ae (ae_restrict_of_ae hae)
  · exact integral_congr_ae (ae_restrict_of_ae (hae.mono fun t ht ↦ congrArg (· - μ A) ht))

/-- For measurable functions nonnegative on `A`, the negative-part integral vanishes and
`choquetSetIntegral μ A f` equals `∫ t in Set.Ioi 0, μ ({ω | t < f ω} ∩ A)`. -/
theorem choquetSetIntegral_eq_setIntegral_Ioi_of_nonneg {μ : Set Ω → ℝ} (hμ : IsCapacity μ)
    {A : Set Ω} (hA : MeasurableSet A) {f : Ω → ℝ} (hf : Measurable f)
    (hf0 : ∀ ω ∈ A, 0 ≤ f ω) :
    choquetSetIntegral μ A f = ∫ t in Set.Ioi (0 : ℝ), μ ({ω | t < f ω} ∩ A) := by
  have h0 : ∫ t in Set.Iio (0 : ℝ), (μ ({ω | t < f ω} ∩ A) - μ A) = 0 := by
    rw [setIntegral_congr_fun measurableSet_Iio (integrableOn_tail_Iio_of_nonneg hf0),
      integral_zero]
  rw [choquetSetIntegral_eq_strict_tail hμ hA hf, h0, add_zero]

/-- Characterization of `ChoquetIntegrable` for functions nonnegative on `A`. -/
theorem choquetIntegrable_iff_of_nonneg {μ : Set Ω → ℝ} {A : Set Ω} {f : Ω → ℝ}
    (hf0 : ∀ ω ∈ A, 0 ≤ f ω) :
    ChoquetIntegrable μ A f ↔
      Measurable f ∧ IntegrableOn (fun t ↦ μ ({ω | t < f ω} ∩ A)) (Set.Ioi 0) := by
  rw [choquetIntegrable_iff]
  refine and_congr_right fun _ ↦ and_iff_left ?_
  exact (integrableOn_zero (μ := volume) (s := Set.Iio (0 : ℝ))).congr_fun
    (fun t ht ↦ (integrableOn_tail_Iio_of_nonneg hf0 ht).symm) measurableSet_Iio

/-- Nonnegativity of `choquetSetIntegral μ A f` when `f ≥ 0` on `A`. -/
theorem choquetSetIntegral_nonneg_of_isCapacity {μ : Set Ω → ℝ} (hμ : IsCapacity μ) {A : Set Ω}
    (hA : MeasurableSet A) {f : Ω → ℝ} (hf : Measurable f) (hf0 : ∀ ω ∈ A, 0 ≤ f ω) :
    0 ≤ choquetSetIntegral μ A f := by
  rw [choquetSetIntegral_eq_setIntegral_Ioi_of_nonneg hμ hA hf hf0]
  exact setIntegral_nonneg measurableSet_Ioi fun t _ ↦ hμ.nonneg (measurableSet_gt_inter hA hf t)

/-- Bridge from real nonnegative `choquetSetIntegral` to `choquetIntegralE`: finiteness of
`choquetIntegralE μ A (ENNReal.ofReal ∘ f)` is equivalent to `ChoquetIntegrable μ A f`. -/
theorem choquetIntegralE_ofReal_lt_top_iff {μ : Set Ω → ℝ} (hμ : IsCapacity μ) {A : Set Ω}
    (hA : MeasurableSet A) {f : Ω → ℝ} (hf : Measurable f) (hf0 : ∀ ω ∈ A, 0 ≤ f ω) :
    choquetIntegralE μ A (fun ω ↦ ENNReal.ofReal (f ω)) < ⊤ ↔ ChoquetIntegrable μ A f := by
  rw [choquetIntegrable_iff_of_nonneg hf0, and_iff_right hf, choquetIntegralE_def]
  have heq : Set.EqOn
      (fun t ↦ ENNReal.ofReal (μ ({ω | ENNReal.ofReal t < ENNReal.ofReal (f ω)} ∩ A)))
      (fun t ↦ ENNReal.ofReal (μ ({ω | t < f ω} ∩ A))) (Set.Ioi 0) := fun t ht ↦ by
    dsimp only
    have hs : {ω | ENNReal.ofReal t < ENNReal.ofReal (f ω)} ∩ A = {ω | t < f ω} ∩ A := by
      ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq,
        ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht.le]
    rw [hs]
  rw [setLIntegral_congr_fun measurableSet_Ioi heq]
  have hm : AEStronglyMeasurable (fun t ↦ μ ({ω | t < f ω} ∩ A)) (volume.restrict (Set.Ioi 0)) :=
    (measurable_tail hμ hA hf).aestronglyMeasurable
  have hnn : ∀ t, 0 ≤ μ ({ω | t < f ω} ∩ A) := fun t ↦ hμ.nonneg (measurableSet_gt_inter hA hf t)
  have heq_enorm : (fun t ↦ ‖μ ({ω | t < f ω} ∩ A)‖ₑ) =
      fun t ↦ ENNReal.ofReal (μ ({ω | t < f ω} ∩ A)) :=
    funext fun t ↦ Real.eNorm_of_nonneg (hnn t)
  constructor
  · intro hlt
    exact ⟨hm, by rwa [hasFiniteIntegral_iff_eNorm, heq_enorm]⟩
  · intro hint
    have hfin := hint.2
    rwa [hasFiniteIntegral_iff_eNorm, heq_enorm] at hfin

/-- Exact equality
`choquetIntegralE μ A (ENNReal.ofReal ∘ f) = ENNReal.ofReal (choquetSetIntegral μ A f)` for
nonnegative Choquet-integrable `f`. -/
theorem choquetIntegralE_ofReal {μ : Set Ω → ℝ} (hμ : IsCapacity μ) {A : Set Ω}
    (hA : MeasurableSet A) {f : Ω → ℝ} (hf : ChoquetIntegrable μ A f) (hf0 : ∀ ω ∈ A, 0 ≤ f ω) :
    choquetIntegralE μ A (fun ω ↦ ENNReal.ofReal (f ω)) =
      ENNReal.ofReal (choquetSetIntegral μ A f) := by
  rw [choquetIntegralE_def, choquetSetIntegral_eq_setIntegral_Ioi_of_nonneg hμ hA hf.1 hf0]
  have heq : Set.EqOn
      (fun t ↦ ENNReal.ofReal (μ ({ω | ENNReal.ofReal t < ENNReal.ofReal (f ω)} ∩ A)))
      (fun t ↦ ENNReal.ofReal (μ ({ω | t < f ω} ∩ A))) (Set.Ioi 0) := fun t ht ↦ by
    dsimp only
    have hs : {ω | ENNReal.ofReal t < ENNReal.ofReal (f ω)} ∩ A = {ω | t < f ω} ∩ A := by
      ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq,
        ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht.le]
    rw [hs]
  rw [setLIntegral_congr_fun measurableSet_Ioi heq]
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi 0)] (fun t ↦ μ ({ω | t < f ω} ∩ A)) :=
    Eventually.of_forall fun t ↦ hμ.nonneg (measurableSet_gt_inter hA hf.1 t)
  exact (ofReal_integral_eq_lintegral_ofReal hf.2.1 hnn).symm

/-- Recovery `choquetSetIntegral μ A f = (choquetIntegralE μ A (ENNReal.ofReal ∘ f)).toReal` for
nonnegative Choquet-integrable `f`. -/
theorem choquetSetIntegral_eq_toReal_choquetIntegralE {μ : Set Ω → ℝ} (hμ : IsCapacity μ)
    {A : Set Ω} (hA : MeasurableSet A) {f : Ω → ℝ} (hf : ChoquetIntegrable μ A f)
    (hf0 : ∀ ω ∈ A, 0 ≤ f ω) :
    choquetSetIntegral μ A f = (choquetIntegralE μ A (fun ω ↦ ENNReal.ofReal (f ω))).toReal := by
  rw [choquetIntegralE_ofReal hμ hA hf hf0,
    ENNReal.toReal_ofReal (choquetSetIntegral_nonneg_of_isCapacity hμ hA hf.1 hf0)]

/-- Dominated integrability for nonnegative measurable functions: if `0 ≤ f ≤ g` on `A` and `g` is
Choquet integrable on `A`, then `f` is Choquet integrable on `A`. -/
theorem ChoquetIntegrable.of_nonneg_le {μ : Set Ω → ℝ} (hμ : IsCapacity μ) {A : Set Ω}
    (hA : MeasurableSet A) {f g : Ω → ℝ} (hf : Measurable f) (hf0 : ∀ ω ∈ A, 0 ≤ f ω)
    (hfg : ∀ ω ∈ A, f ω ≤ g ω) (hg : ChoquetIntegrable μ A g) : ChoquetIntegrable μ A f := by
  rw [choquetIntegrable_iff_of_nonneg hf0]
  refine ⟨hf, hg.2.1.mono' (measurable_tail hμ hA hf).aestronglyMeasurable ?_⟩
  filter_upwards with t
  rw [Real.norm_of_nonneg (hμ.nonneg (measurableSet_gt_inter hA hf t))]
  exact hμ.mono (measurableSet_gt_inter hA hf t) (measurableSet_gt_inter hA hg.1 t)
    fun ω ⟨ht, ha⟩ ↦ ⟨ht.trans_le (hfg ω ha), ha⟩

end ChoquetDef

section BasicProperties

variable {Ω : Type*} [MeasurableSpace Ω]

/-- `choquetIntegralE μ A 0 = 0`. -/
@[simp, grind =] theorem choquetIntegralE_zero (μ : Set Ω → ℝ) (hμ : IsCapacity μ) (A : Set Ω) :
    choquetIntegralE μ A 0 = 0 := by
  have he : Set.EqOn
      (fun t ↦ ENNReal.ofReal (μ ({ω | ENNReal.ofReal t < (0 : Ω → ℝ≥0∞) ω} ∩ A)))
      (fun _ ↦ 0) (Set.Ioi 0) := fun t _ ↦ by
    dsimp only
    have hs : {ω : Ω | ENNReal.ofReal t < (0 : Ω → ℝ≥0∞) ω} ∩ A = ∅ := by ext ω; simp
    rw [hs, hμ.map_empty, ENNReal.ofReal_zero]
  rw [choquetIntegralE_def, setLIntegral_congr_fun measurableSet_Ioi he, lintegral_zero]

private lemma eq_indicator_const_le_Ioi {μ : Set Ω → ℝ} (hμ : IsCapacity μ) (A : Set Ω) (c : ℝ) :
    Set.EqOn (fun t ↦ μ ({_ω : Ω | t ≤ c} ∩ A))
      ((Set.Ioc (0 : ℝ) (max c 0)).indicator (fun _ ↦ μ A)) (Set.Ioi 0) := by
  intro t ht
  dsimp only
  by_cases htc : t ≤ c
  · have hmem : t ∈ Set.Ioc (0 : ℝ) (max c 0) := ⟨ht, le_max_of_le_left htc⟩
    have heq : {_ω : Ω | t ≤ c} ∩ A = A := by ext; simp [htc]
    rw [Set.indicator_of_mem hmem, heq]
  · have hmem : t ∉ Set.Ioc (0 : ℝ) (max c 0) := by
      simp only [Set.mem_Ioc, max_lt_iff, not_and, not_le]
      exact fun _ ↦ ⟨lt_of_not_ge htc, ht⟩
    have heq : {_ω : Ω | t ≤ c} ∩ A = ∅ := by ext; simp [htc]
    rw [Set.indicator_of_notMem hmem, heq, hμ.map_empty]

private lemma eq_indicator_const_le_Iio {μ : Set Ω → ℝ} (hμ : IsCapacity μ) (A : Set Ω) (c : ℝ) :
    Set.EqOn (fun t ↦ μ ({_ω : Ω | t ≤ c} ∩ A) - μ A)
      ((Set.Ioo (min c 0) (0 : ℝ)).indicator (fun _ ↦ -μ A)) (Set.Iio 0) := by
  intro t ht
  dsimp only
  by_cases htc : t ≤ c
  · have hmem : t ∉ Set.Ioo (min c 0) (0 : ℝ) := fun ⟨h1, _⟩ ↦
      (le_min htc ht.le).not_gt h1
    have heq : {_ω : Ω | t ≤ c} ∩ A = A := by ext; simp [htc]
    rw [Set.indicator_of_notMem hmem, heq, sub_self]
  · have hmem : t ∈ Set.Ioo (min c 0) (0 : ℝ) :=
      ⟨lt_of_le_of_lt (min_le_left c 0) (lt_of_not_ge htc), ht⟩
    have heq : {_ω : Ω | t ≤ c} ∩ A = ∅ := by ext; simp [htc]
    rw [Set.indicator_of_mem hmem, heq, hμ.map_empty, zero_sub]

/-- Calibration `(C)∫_A c dμ = c * μ A` for any normalized capacity `μ`, subset `A`, and constant
`c : ℝ`. -/
theorem choquetSetIntegral_const_of_isCapacity {μ : Set Ω → ℝ} (hμ : IsCapacity μ) (A : Set Ω)
    (c : ℝ) :
    choquetSetIntegral μ A (fun _ ↦ c) = c * μ A := by
  have h1 : ∫ t in Set.Ioi (0 : ℝ), μ ({_ω | t ≤ c} ∩ A) = max c 0 * μ A := by
    rw [setIntegral_congr_fun measurableSet_Ioi (eq_indicator_const_le_Ioi hμ A c),
      ← integral_indicator measurableSet_Ioi, Set.indicator_indicator,
      Set.inter_eq_self_of_subset_right Set.Ioc_subset_Ioi_self,
      integral_indicator measurableSet_Ioc, setIntegral_const,
      Real.volume_real_Ioc_of_le (le_max_right c 0), sub_zero, smul_eq_mul]
  have h2 : ∫ t in Set.Iio (0 : ℝ), (μ ({_ω | t ≤ c} ∩ A) - μ A) = min c 0 * μ A := by
    rw [setIntegral_congr_fun measurableSet_Iio (eq_indicator_const_le_Iio hμ A c)]
    have hsub : Set.Ioo (min c 0) (0 : ℝ) ⊆ Set.Iio 0 := fun _ hx ↦ hx.2
    rw [← integral_indicator measurableSet_Iio, Set.indicator_indicator,
      Set.inter_eq_self_of_subset_right hsub, integral_indicator measurableSet_Ioo,
      setIntegral_const, Real.volume_real_Ioo_of_le (min_le_right c 0),
      zero_sub, smul_eq_mul]
    ring
  rw [choquetSetIntegral_def, choquetIntegral_def, Set.univ_inter, integral_Iic_eq_integral_Iio,
    h1, h2, ← add_mul, max_add_min, add_zero]

/-- `choquetSetIntegral μ A 0 = 0` for any normalized capacity `μ` and subset `A`. -/
@[simp, grind =]
theorem choquetSetIntegral_zero_of_isCapacity (μ : Set Ω → ℝ) (hμ : IsCapacity μ) (A : Set Ω) :
    choquetSetIntegral μ A 0 = 0 := by
  change choquetSetIntegral μ A (fun _ ↦ (0 : ℝ)) = 0
  rw [choquetSetIntegral_const_of_isCapacity hμ A 0, zero_mul]

/-- Monotonicity of `choquetIntegralE` on measurable sets `A`. -/
theorem choquetIntegralE_mono {μ : Set Ω → ℝ} (hμ : IsCapacity μ) {A : Set Ω}
    (hA : MeasurableSet A) {f g : Ω → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    (hfg : ∀ ω ∈ A, f ω ≤ g ω) : choquetIntegralE μ A f ≤ choquetIntegralE μ A g := by
  refine setLIntegral_mono' measurableSet_Ioi fun t _ ↦ ENNReal.ofReal_le_ofReal ?_
  exact hμ.mono (measurableSet_gt_interE hA hf t) (measurableSet_gt_interE hA hg t)
    fun ω ⟨ht, ha⟩ ↦ ⟨ht.trans_le (hfg ω ha), ha⟩

/-- Monotonicity of `choquetSetIntegral` for Choquet-integrable functions on `A`. -/
theorem choquetSetIntegral_mono_of_integrable {μ : Set Ω → ℝ} (hμ : IsCapacity μ) {A : Set Ω}
    (hA : MeasurableSet A) {f g : Ω → ℝ} (hf : ChoquetIntegrable μ A f)
    (hg : ChoquetIntegrable μ A g) (hfg : ∀ ω ∈ A, f ω ≤ g ω) :
    choquetSetIntegral μ A f ≤ choquetSetIntegral μ A g := by
  rw [choquetSetIntegral_eq_strict_tail hμ hA hf.1, choquetSetIntegral_eq_strict_tail hμ hA hg.1]
  have hm : ∀ t : ℝ, μ ({ω | t < f ω} ∩ A) ≤ μ ({ω | t < g ω} ∩ A) := fun t ↦
    hμ.mono (measurableSet_gt_inter hA hf.1 t) (measurableSet_gt_inter hA hg.1 t)
      fun ω ⟨ht, ha⟩ ↦ ⟨ht.trans_le (hfg ω ha), ha⟩
  exact add_le_add
    (setIntegral_mono_on hf.2.1 hg.2.1 measurableSet_Ioi fun t _ ↦ hm t)
    (setIntegral_mono_on hf.2.2 hg.2.2 measurableSet_Iio fun t _ ↦ sub_le_sub_right (hm t) _)

private lemma eq_indicator_const_Ioi {μ : Set Ω → ℝ} (hμ : IsCapacity μ) (A : Set Ω) (c : ℝ) :
    Set.EqOn (fun t ↦ μ ({_ω : Ω | t < c} ∩ A))
      ((Set.Ioo (0 : ℝ) (max c 0)).indicator (fun _ ↦ μ A)) (Set.Ioi 0) := by
  intro t ht
  dsimp only
  by_cases htc : t < c
  · have hmem : t ∈ Set.Ioo (0 : ℝ) (max c 0) := ⟨ht, lt_max_of_lt_left htc⟩
    have heq : {_ω : Ω | t < c} ∩ A = A := by ext; simp [htc]
    rw [Set.indicator_of_mem hmem, heq]
  · have hmem : t ∉ Set.Ioo (0 : ℝ) (max c 0) := by
      simp only [Set.mem_Ioo, lt_max_iff, not_and, not_or, not_lt]
      exact fun _ ↦ ⟨le_of_not_gt htc, ht.le⟩
    have heq : {_ω : Ω | t < c} ∩ A = ∅ := by ext; simp [htc]
    rw [Set.indicator_of_notMem hmem, heq, hμ.map_empty]

private lemma eq_indicator_const_Iio {μ : Set Ω → ℝ} (hμ : IsCapacity μ) (A : Set Ω) (c : ℝ) :
    Set.EqOn (fun t ↦ μ ({_ω : Ω | t < c} ∩ A) - μ A)
      ((Set.Ico (min c 0) (0 : ℝ)).indicator (fun _ ↦ -μ A)) (Set.Iio 0) := by
  intro t ht
  dsimp only
  by_cases htc : t < c
  · have hmem : t ∉ Set.Ico (min c 0) (0 : ℝ) := by
      rw [Set.mem_Ico, min_le_iff]
      rintro ⟨h1 | h2, _⟩
      · exact htc.not_ge h1
      · exact ht.not_ge h2
    have heq : {_ω : Ω | t < c} ∩ A = A := by ext; simp [htc]
    rw [Set.indicator_of_notMem hmem, heq, sub_self]
  · have hmem : t ∈ Set.Ico (min c 0) (0 : ℝ) := ⟨min_le_of_left_le (le_of_not_gt htc), ht⟩
    have heq : {_ω : Ω | t < c} ∩ A = ∅ := by ext; simp [htc]
    rw [Set.indicator_of_mem hmem, heq, hμ.map_empty, zero_sub]

/-- Constant functions are Choquet integrable on any set. -/
theorem choquetIntegrable_const {μ : Set Ω → ℝ} (hμ : IsCapacity μ) (A : Set Ω) (c : ℝ) :
    ChoquetIntegrable μ A (fun _ ↦ c) := by
  refine ⟨measurable_const, ?_, ?_⟩
  · have hint : Integrable ((Set.Ioo (0 : ℝ) (max c 0)).indicator (fun _ ↦ μ A)) volume :=
      (integrableOn_const
        (hs := (Real.volume_Ioo.trans_lt ENNReal.ofReal_lt_top).ne)).integrable_indicator
        measurableSet_Ioo
    exact hint.integrableOn.congr_fun (fun t ht ↦ (eq_indicator_const_Ioi hμ A c ht).symm)
      measurableSet_Ioi
  · have hint : Integrable ((Set.Ico (min c 0) (0 : ℝ)).indicator (fun _ ↦ -μ A)) volume :=
      (integrableOn_const
        (hs := (Real.volume_Ico.trans_lt ENNReal.ofReal_lt_top).ne)).integrable_indicator
        measurableSet_Ico
    exact hint.integrableOn.congr_fun (fun t ht ↦ (eq_indicator_const_Iio hμ A c ht).symm)
      measurableSet_Iio

/-- Positive homogeneity of `choquetIntegralE` for finite `c : ℝ≥0∞` (`c ≠ ⊤`). -/
theorem choquetIntegralE_const_mul {μ : Set Ω → ℝ} (hμ : IsCapacity μ) (A : Set Ω)
    {c : ℝ≥0∞} (hc : c ≠ ⊤) (f : Ω → ℝ≥0∞) :
    choquetIntegralE μ A (fun ω ↦ c * f ω) = c * choquetIntegralE μ A f := by
  rcases eq_or_ne c 0 with rfl | hc0
  · simp only [zero_mul]
    exact choquetIntegralE_zero μ hμ A
  · have hr : 0 < c.toReal := ENNReal.toReal_pos hc0 hc
    have hcr : ENNReal.ofReal c.toReal = c := ENNReal.ofReal_toReal hc
    let e : ℝ ≃ᵐ ℝ := (Homeomorph.mulLeft₀ c.toReal⁻¹ (inv_ne_zero hr.ne')).toMeasurableEquiv
    have he_apply : ∀ t : ℝ, e t = c.toReal⁻¹ * t := fun _ ↦ rfl
    have he_map : Measure.map e volume = ENNReal.ofReal c.toReal • volume := by
      have h := Measure.map_addHaar_smul (volume : Measure ℝ) (inv_ne_zero hr.ne')
      simpa [e, Homeomorph.toMeasurableEquiv, smul_eq_mul, inv_inv, abs_of_pos hr] using h
    have he_pre : e ⁻¹' Set.Ioi (0 : ℝ) = Set.Ioi 0 := by
      ext t; simp [he_apply, mul_pos_iff_of_pos_left (inv_pos.mpr hr)]
    have hset : ∀ t : ℝ,
        {ω | ENNReal.ofReal t < c * f ω} ∩ A = {ω | ENNReal.ofReal (e t) < f ω} ∩ A := fun t ↦ by
      ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]; apply and_congr_left; intro _
      rw [he_apply, ENNReal.ofReal_mul (inv_nonneg.mpr hr.le), ENNReal.ofReal_inv_of_pos hr, hcr,
        ← not_le, ← not_le]
      refine not_congr ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · calc f ω = c⁻¹ * (c * f ω) := by
              rw [← mul_assoc, ENNReal.inv_mul_cancel hc0 hc, one_mul]
          _ ≤ c⁻¹ * ENNReal.ofReal t := mul_le_mul' le_rfl h
      · calc c * f ω ≤ c * (c⁻¹ * ENNReal.ofReal t) := mul_le_mul' le_rfl h
          _ = ENNReal.ofReal t := by rw [← mul_assoc, ENNReal.mul_inv_cancel hc0 hc, one_mul]
    calc choquetIntegralE μ A (fun ω ↦ c * f ω)
        = ∫⁻ t, (Set.Ioi (0 : ℝ)).indicator
            (fun s ↦ ENNReal.ofReal (μ ({ω | ENNReal.ofReal s < f ω} ∩ A))) (e t) ∂volume := by
          rw [choquetIntegralE_def, ← lintegral_indicator measurableSet_Ioi]
          congr 1; ext t
          by_cases ht : t ∈ Set.Ioi (0 : ℝ)
          · have het : e t ∈ Set.Ioi (0 : ℝ) := by rwa [← he_pre] at ht
            simp [ht, het, hset t]
          · have het : e t ∉ Set.Ioi (0 : ℝ) := fun h ↦ ht (by rwa [← he_pre])
            simp [ht, het]
      _ = ∫⁻ s, (Set.Ioi (0 : ℝ)).indicator
            (fun s ↦ ENNReal.ofReal (μ ({ω | ENNReal.ofReal s < f ω} ∩ A))) s
            ∂(Measure.map e volume) := (e.measurableEmbedding.lintegral_map _).symm
      _ = c * choquetIntegralE μ A f := by
          rw [he_map, lintegral_smul_measure, lintegral_indicator measurableSet_Ioi,
            ← choquetIntegralE_def, hcr, smul_eq_mul]

private lemma integrableOn_comp_mul_inv_iff {G : ℝ → ℝ} {S : Set ℝ} (hS : MeasurableSet S)
    {a : ℝ} (ha : 0 < a) (hpre : (fun t ↦ a⁻¹ * t) ⁻¹' S = S) :
    IntegrableOn (fun t ↦ G (a⁻¹ * t)) S volume ↔ IntegrableOn G S volume := by
  rw [← integrable_indicator_iff hS, ← integrable_indicator_iff hS]
  have heq : Set.indicator S (fun t ↦ G (a⁻¹ * t)) = fun t ↦ Set.indicator S G (a⁻¹ * t) := by
    ext t
    by_cases ht : t ∈ S
    · have hmt : a⁻¹ * t ∈ S := by rwa [← hpre] at ht
      rw [Set.indicator_of_mem ht, Set.indicator_of_mem hmt]
    · have hmt : a⁻¹ * t ∉ S := fun h ↦ ht (by rwa [← hpre])
      rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem hmt]
  rw [heq]
  exact integrable_comp_mul_left_iff (Set.indicator S G) (inv_ne_zero ha.ne')

private lemma setIntegral_comp_mul_inv (G : ℝ → ℝ) {S : Set ℝ} {a : ℝ} (ha : 0 < a)
    (hpre : (fun t ↦ a⁻¹ * t) ⁻¹' S = S) :
    ∫ t in S, G (a⁻¹ * t) ∂volume = a * ∫ s in S, G s ∂volume := by
  let e : ℝ ≃ᵐ ℝ := (Homeomorph.mulLeft₀ a⁻¹ (inv_ne_zero ha.ne')).toMeasurableEquiv
  have he_map : Measure.map e volume = ENNReal.ofReal a • volume := by
    have h := Measure.map_addHaar_smul (volume : Measure ℝ) (inv_ne_zero ha.ne')
    simpa [e, Homeomorph.toMeasurableEquiv, smul_eq_mul, inv_inv, abs_of_pos ha] using h
  have he_pre : e ⁻¹' S = S := hpre
  calc ∫ t in S, G (a⁻¹ * t) ∂volume
      = ∫ t in e ⁻¹' S, G (e t) ∂volume := by rw [he_pre]; rfl
    _ = ∫ s in S, G s ∂(Measure.map e volume) :=
        (e.measurableEmbedding.setIntegral_map G S).symm
    _ = a * ∫ s in S, G s ∂volume := by
        rw [he_map, Measure.restrict_smul, integral_smul_measure, ENNReal.toReal_ofReal ha.le,
          smul_eq_mul]

/-- Positive homogeneity of `ChoquetIntegrable` for `a ≥ 0`. -/
theorem ChoquetIntegrable.const_mul {μ : Set Ω → ℝ} (hμ : IsCapacity μ) (A : Set Ω)
    {f : Ω → ℝ} (hf : ChoquetIntegrable μ A f) {a : ℝ} (ha : 0 ≤ a) :
    ChoquetIntegrable μ A (fun ω ↦ a * f ω) := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simpa only [zero_mul] using choquetIntegrable_const hμ A 0
  · have hpre_pos : (fun t ↦ a⁻¹ * t) ⁻¹' Set.Ioi (0 : ℝ) = Set.Ioi 0 := by
      ext t; simp [mul_pos_iff_of_pos_left (inv_pos.mpr ha_pos)]
    have hpre_neg : (fun t ↦ a⁻¹ * t) ⁻¹' Set.Iio (0 : ℝ) = Set.Iio 0 := by
      ext t; exact ⟨fun h ↦ neg_of_mul_neg_right h (inv_pos.mpr ha_pos).le,
        fun h ↦ mul_neg_of_pos_of_neg (inv_pos.mpr ha_pos) h⟩
    have hset : ∀ t : ℝ, {ω | t < a * f ω} ∩ A = {ω | a⁻¹ * t < f ω} ∩ A := fun t ↦ by
      ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]; apply and_congr_left; intro _
      exact (inv_mul_lt_iff₀ ha_pos).symm
    refine ⟨measurable_const.mul hf.1, ?_, ?_⟩
    · simp_rw [hset]
      exact (integrableOn_comp_mul_inv_iff measurableSet_Ioi ha_pos hpre_pos).mpr hf.2.1
    · simp_rw [hset]
      exact (integrableOn_comp_mul_inv_iff measurableSet_Iio ha_pos hpre_neg).mpr hf.2.2

/-- Positive homogeneity `(C)∫_A (a * f) dμ = a * (C)∫_A f dμ` for `a ≥ 0`. -/
theorem choquetSetIntegral_const_mul {μ : Set Ω → ℝ} (hμ : IsCapacity μ) (A : Set Ω)
    {f : Ω → ℝ} {a : ℝ} (ha : 0 ≤ a) :
    choquetSetIntegral μ A (fun ω ↦ a * f ω) = a * choquetSetIntegral μ A f := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp only [zero_mul]
    exact choquetSetIntegral_zero_of_isCapacity μ hμ A
  · have hpre_pos : (fun t ↦ a⁻¹ * t) ⁻¹' Set.Ioi (0 : ℝ) = Set.Ioi 0 := by
      ext t; simp [mul_pos_iff_of_pos_left (inv_pos.mpr ha_pos)]
    have hpre_neg : (fun t ↦ a⁻¹ * t) ⁻¹' Set.Iic (0 : ℝ) = Set.Iic 0 := by
      ext t; exact ⟨fun h ↦ nonpos_of_mul_nonpos_right h (inv_pos.mpr ha_pos),
        fun h ↦ mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr ha_pos).le h⟩
    have hset : ∀ t : ℝ, {ω | t ≤ a * f ω} ∩ A = {ω | a⁻¹ * t ≤ f ω} ∩ A := fun t ↦ by
      ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]; apply and_congr_left; intro _
      exact (inv_mul_le_iff₀ ha_pos).symm
    simp_rw [choquetSetIntegral_def, choquetIntegral_def, hset]
    rw [setIntegral_comp_mul_inv (fun s ↦ μ ({ω | s ≤ f ω} ∩ A)) ha_pos hpre_pos,
      setIntegral_comp_mul_inv (fun s ↦ μ ({ω | s ≤ f ω} ∩ A) - μ (Set.univ ∩ A)) ha_pos hpre_neg,
      ← mul_add]

private lemma integrableOn_tail_interval {μ : Set Ω → ℝ} (hμ : IsCapacity μ) {A : Set Ω}
    (hA : MeasurableSet A) {f : Ω → ℝ} (hf : Measurable f) (a b : ℝ) :
    IntegrableOn (fun t ↦ μ ({ω | t < f ω} ∩ A)) (Set.Ioc a b) volume := by
  refine (integrableOn_const
    (hs := (Real.volume_Ioc.trans_lt ENNReal.ofReal_lt_top).ne) (C := (1 : ℝ))).mono'
    (measurable_tail hμ hA hf).aestronglyMeasurable ?_
  filter_upwards with t
  rw [Real.norm_of_nonneg (hμ.nonneg (measurableSet_gt_inter hA hf t))]
  exact hμ.le_one (measurableSet_gt_inter hA hf t)

private lemma integrableOn_tail_sub_interval {μ : Set Ω → ℝ} (hμ : IsCapacity μ) {A : Set Ω}
    (hA : MeasurableSet A) {f : Ω → ℝ} (hf : Measurable f) (a b : ℝ) :
    IntegrableOn (fun t ↦ μ ({ω | t < f ω} ∩ A) - μ A) (Set.Ioc a b) volume :=
  (integrableOn_tail_interval hμ hA hf a b).sub
    (integrableOn_const (hs := (Real.volume_Ioc.trans_lt ENNReal.ofReal_lt_top).ne))

private lemma integrableOn_shift_Ioi_iff {G : ℝ → ℝ}
    (hloc : ∀ a b : ℝ, IntegrableOn G (Set.Ioc a b) volume) (c : ℝ) :
    IntegrableOn (fun t ↦ G (t - c)) (Set.Ioi 0) volume ↔ IntegrableOn G (Set.Ioi 0) volume := by
  let e : ℝ ≃ᵐ ℝ := (Homeomorph.subRight c).toMeasurableEquiv
  have he_mp : MeasurePreserving e volume volume := measurePreserving_sub_right volume c
  have he_pre : e ⁻¹' Set.Ioi (-c) = Set.Ioi 0 := by ext t; simp [e, sub_eq_add_neg]
  have hiff : IntegrableOn (fun t ↦ G (t - c)) (Set.Ioi 0) volume ↔
      IntegrableOn G (Set.Ioi (-c)) volume := by
    rw [← he_pre]; exact he_mp.integrableOn_comp_preimage e.measurableEmbedding
  rw [hiff]
  rcases le_total 0 c with hc | hc
  · rw [show Set.Ioi (-c) = Set.Ioc (-c) 0 ∪ Set.Ioi 0 from by
      ext t; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
      exact ⟨fun h ↦ (le_or_gt t 0).imp (fun h0 ↦ ⟨h, h0⟩) id,
        fun h ↦ h.elim (fun h1 ↦ h1.1) fun h2 ↦ (neg_nonpos.mpr hc).trans_lt h2⟩,
      integrableOn_union]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hloc (-c) 0, h⟩⟩
  · rw [show Set.Ioi 0 = Set.Ioc 0 (-c) ∪ Set.Ioi (-c) from by
      ext t; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
      exact ⟨fun h ↦ (le_or_gt t (-c)).imp (fun h0 ↦ ⟨h, h0⟩) id,
        fun h ↦ h.elim (fun h1 ↦ h1.1) fun h2 ↦ (neg_nonneg.mpr hc).trans_lt h2⟩,
      integrableOn_union]
    exact ⟨fun h ↦ ⟨hloc 0 (-c), h⟩, fun h ↦ h.2⟩

private lemma integrableOn_Ico_of_Ioc {H : ℝ → ℝ}
    (hloc : ∀ a b : ℝ, IntegrableOn H (Set.Ioc a b) volume) (a b : ℝ) :
    IntegrableOn H (Set.Ico a b) volume :=
  (hloc (a - 1) b).mono_set fun _ hx ↦ ⟨by linarith [hx.1], hx.2.le⟩

private lemma integrableOn_shift_Iio_iff {H : ℝ → ℝ}
    (hloc : ∀ a b : ℝ, IntegrableOn H (Set.Ioc a b) volume) (c : ℝ) :
    IntegrableOn (fun t ↦ H (t - c)) (Set.Iio 0) volume ↔ IntegrableOn H (Set.Iio 0) volume := by
  let e : ℝ ≃ᵐ ℝ := (Homeomorph.subRight c).toMeasurableEquiv
  have he_mp : MeasurePreserving e volume volume := measurePreserving_sub_right volume c
  have he_pre : e ⁻¹' Set.Iio (-c) = Set.Iio 0 := by ext t; simp [e, sub_eq_add_neg]
  have hiff : IntegrableOn (fun t ↦ H (t - c)) (Set.Iio 0) volume ↔
      IntegrableOn H (Set.Iio (-c)) volume := by
    rw [← he_pre]; exact he_mp.integrableOn_comp_preimage e.measurableEmbedding
  rw [hiff]
  rcases le_total 0 c with hc | hc
  · rw [show Set.Iio 0 = Set.Iio (-c) ∪ Set.Ico (-c) 0 from by
      ext t; simp only [Set.mem_Iio, Set.mem_union, Set.mem_Ico]
      exact ⟨fun h ↦ (lt_or_ge t (-c)).imp id fun h0 ↦ ⟨h0, h⟩,
        fun h ↦ h.elim (fun h1 ↦ h1.trans_le (neg_nonpos.mpr hc)) fun h2 ↦ h2.2⟩,
      integrableOn_union]
    exact ⟨fun h ↦ ⟨h, integrableOn_Ico_of_Ioc hloc (-c) 0⟩, fun h ↦ h.1⟩
  · rw [show Set.Iio (-c) = Set.Iio 0 ∪ Set.Ico 0 (-c) from by
      ext t; simp only [Set.mem_Iio, Set.mem_union, Set.mem_Ico]
      exact ⟨fun h ↦ (lt_or_ge t 0).imp id fun h0 ↦ ⟨h0, h⟩,
        fun h ↦ h.elim (fun h1 ↦ h1.trans_le (neg_nonneg.mpr hc)) fun h2 ↦ h2.2⟩,
      integrableOn_union]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, integrableOn_Ico_of_Ioc hloc 0 (-c)⟩⟩

/-- Translation invariance of `ChoquetIntegrable`: `f + c` is Choquet integrable iff `f` is. -/
theorem choquetIntegrable_add_const_iff {μ : Set Ω → ℝ} (hμ : IsCapacity μ) {A : Set Ω}
    (hA : MeasurableSet A) {f : Ω → ℝ} (hf : Measurable f) (c : ℝ) :
    ChoquetIntegrable μ A (fun ω ↦ f ω + c) ↔ ChoquetIntegrable μ A f := by
  have hset : ∀ t : ℝ, {ω | t < f ω + c} ∩ A = {ω | t - c < f ω} ∩ A := fun t ↦ by
    ext ω; simp [sub_lt_iff_lt_add]
  simp_rw [choquetIntegrable_iff, hset]
  refine ⟨fun ⟨_, h1, h2⟩ ↦ ⟨hf, ?_, ?_⟩, fun ⟨_, h1, h2⟩ ↦ ⟨hf.add_const c, ?_, ?_⟩⟩
  · exact (integrableOn_shift_Ioi_iff (integrableOn_tail_interval hμ hA hf) c).mp h1
  · exact (integrableOn_shift_Iio_iff (integrableOn_tail_sub_interval hμ hA hf) c).mp h2
  · exact (integrableOn_shift_Ioi_iff (integrableOn_tail_interval hμ hA hf) c).mpr h1
  · exact (integrableOn_shift_Iio_iff (integrableOn_tail_sub_interval hμ hA hf) c).mpr h2

/-- Translation invariance `(C)∫_A (f + c) dμ = (C)∫_A f dμ + c * μ A` for Choquet-integrable
`f`. -/
theorem choquetSetIntegral_add_const_of_integrable {μ : Set Ω → ℝ} (hμ : IsCapacity μ) {A : Set Ω}
    (hA : MeasurableSet A) {f : Ω → ℝ} (hf : ChoquetIntegrable μ A f) (c : ℝ) :
    choquetSetIntegral μ A (fun ω ↦ f ω + c) = choquetSetIntegral μ A f + c * μ A := by
  let G : ℝ → ℝ := fun t ↦ μ ({ω | t < f ω} ∩ A)
  let H : ℝ → ℝ := fun t ↦ G t - μ A
  have hGloc : ∀ a b, IntegrableOn G (Set.Ioc a b) volume := integrableOn_tail_interval hμ hA hf.1
  have hHloc : ∀ a b, IntegrableOn H (Set.Ioc a b) volume :=
    integrableOn_tail_sub_interval hμ hA hf.1
  let e : ℝ ≃ᵐ ℝ := (Homeomorph.subRight c).toMeasurableEquiv
  have he_mp : MeasurePreserving e volume volume := measurePreserving_sub_right volume c
  have he_pre1 : e ⁻¹' Set.Ioi (-c) = Set.Ioi 0 := by ext t; simp [e, sub_eq_add_neg]
  have he_pre2 : e ⁻¹' Set.Iio (-c) = Set.Iio 0 := by ext t; simp [e, sub_eq_add_neg]
  have hset : ∀ t : ℝ, {ω | t < f ω + c} ∩ A = {ω | t - c < f ω} ∩ A := fun t ↦ by
    ext ω; simp [sub_lt_iff_lt_add]
  have h1 : ∫ t in Set.Ioi (0 : ℝ), G (t - c) = ∫ s in Set.Ioi (-c), G s := by
    rw [← he_pre1]; exact he_mp.setIntegral_preimage_emb e.measurableEmbedding G (Set.Ioi (-c))
  have h2 : ∫ t in Set.Iio (0 : ℝ), H (t - c) = ∫ s in Set.Iio (-c), H s := by
    rw [← he_pre2]; exact he_mp.setIntegral_preimage_emb e.measurableEmbedding H (Set.Iio (-c))
  rw [choquetSetIntegral_eq_strict_tail hμ hA (hf.1.add_const c),
    choquetSetIntegral_eq_strict_tail hμ hA hf.1]
  simp_rw [hset]
  change (∫ t in Set.Ioi (0 : ℝ), G (t - c)) + ∫ t in Set.Iio (0 : ℝ), H (t - c) =
    ((∫ s in Set.Ioi (0 : ℝ), G s) + ∫ s in Set.Iio (0 : ℝ), H s) + c * μ A
  rw [h1, h2]
  rcases le_total 0 c with hc | hc
  · have hu1 : Set.Ioi (-c) = Set.Ioc (-c) 0 ∪ Set.Ioi (0 : ℝ) := by
      ext s; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
      exact ⟨fun h ↦ (le_or_gt s 0).imp (fun h0 ↦ ⟨h, h0⟩) id,
        fun h ↦ h.elim (fun h1 ↦ h1.1) fun h2 ↦ (neg_nonpos.mpr hc).trans_lt h2⟩
    have hIoi : ∫ s in Set.Ioi (-c), G s =
        (∫ s in Set.Ioc (-c) 0, G s) + ∫ s in Set.Ioi (0 : ℝ), G s := by
      rw [hu1, setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi (hGloc (-c) 0) hf.2.1]
    have hu2 : Set.Iio (0 : ℝ) = Set.Iio (-c) ∪ Set.Ico (-c) 0 := by
      ext s; simp only [Set.mem_Iio, Set.mem_union, Set.mem_Ico]
      exact ⟨fun h ↦ (lt_or_ge s (-c)).imp id fun h0 ↦ ⟨h0, h⟩,
        fun h ↦ h.elim (fun h1 ↦ h1.trans_le (neg_nonpos.mpr hc)) fun h2 ↦ h2.2⟩
    have hH_neg : IntegrableOn H (Set.Iio (-c)) volume :=
      hf.2.2.mono_set (Set.Iio_subset_Iio (neg_nonpos.mpr hc))
    have hdisj : Disjoint (Set.Iio (-c)) (Set.Ico (-c) 0) :=
      Set.disjoint_left.2 fun _ h1 h2 ↦ h2.1.not_gt h1
    have hIio : ∫ s in Set.Iio (0 : ℝ), H s =
        (∫ s in Set.Iio (-c), H s) + ∫ s in Set.Ioc (-c) 0, H s := by
      rw [hu2, setIntegral_union hdisj measurableSet_Ico hH_neg
        (integrableOn_Ico_of_Ioc hHloc (-c) 0), integral_Ico_eq_integral_Ioc]
    have hdiff : (∫ s in Set.Ioc (-c) 0, G s) - ∫ s in Set.Ioc (-c) 0, H s = c * μ A := by
      rw [← integral_sub (hGloc (-c) 0) (hHloc (-c) 0)]
      simp only [H, sub_sub_cancel, setIntegral_const,
        Real.volume_real_Ioc_of_le (neg_nonpos.mpr hc), sub_neg_eq_add, zero_add, smul_eq_mul]
    rw [hIoi, hIio, ← hdiff]
    abel
  · have hu1 : Set.Ioi (0 : ℝ) = Set.Ioc 0 (-c) ∪ Set.Ioi (-c) := by
      ext s; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
      exact ⟨fun h ↦ (le_or_gt s (-c)).imp (fun h0 ↦ ⟨h, h0⟩) id,
        fun h ↦ h.elim (fun h1 ↦ h1.1) fun h2 ↦ (neg_nonneg.mpr hc).trans_lt h2⟩
    have hG_neg : IntegrableOn G (Set.Ioi (-c)) volume :=
      hf.2.1.mono_set (Set.Ioi_subset_Ioi (neg_nonneg.mpr hc))
    have hIoi : ∫ s in Set.Ioi (0 : ℝ), G s =
        (∫ s in Set.Ioc 0 (-c), G s) + ∫ s in Set.Ioi (-c), G s := by
      rw [hu1, setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi (hGloc 0 (-c)) hG_neg]
    have hu2 : Set.Iio (-c) = Set.Iio 0 ∪ Set.Ico 0 (-c) := by
      ext s; simp only [Set.mem_Iio, Set.mem_union, Set.mem_Ico]
      exact ⟨fun h ↦ (lt_or_ge s 0).imp id fun h0 ↦ ⟨h0, h⟩,
        fun h ↦ h.elim (fun h1 ↦ h1.trans_le (neg_nonneg.mpr hc)) fun h2 ↦ h2.2⟩
    have hdisj : Disjoint (Set.Iio (0 : ℝ)) (Set.Ico 0 (-c)) :=
      Set.disjoint_left.2 fun _ h1 h2 ↦ h2.1.not_gt h1
    have hIio : ∫ s in Set.Iio (-c), H s =
        (∫ s in Set.Iio (0 : ℝ), H s) + ∫ s in Set.Ioc 0 (-c), H s := by
      rw [hu2, setIntegral_union hdisj measurableSet_Ico hf.2.2
        (integrableOn_Ico_of_Ioc hHloc 0 (-c)), integral_Ico_eq_integral_Ioc]
    have hdiff : (∫ s in Set.Ioc 0 (-c), H s) - ∫ s in Set.Ioc 0 (-c), G s = c * μ A := by
      rw [← integral_sub (hHloc 0 (-c)) (hGloc 0 (-c))]
      simp only [H, sub_sub_cancel_left, setIntegral_const,
        Real.volume_real_Ioc_of_le (neg_nonneg.mpr hc), sub_zero, smul_eq_mul]
      ring
    rw [hIoi, hIio, ← hdiff]
    abel

/-- Union subadditivity for nonnegative Choquet-integrable functions under a subadditive
capacity. -/
theorem choquetSetIntegral_union_le_of_nonneg {μ : Set Ω → ℝ} (hμ : IsSubadditiveCapacity μ)
    {A B : Set Ω} (hA : MeasurableSet A) (hB : MeasurableSet B) {f : Ω → ℝ}
    (hf0 : ∀ ω ∈ A ∪ B, 0 ≤ f ω) (hfA : ChoquetIntegrable μ A f)
    (hfB : ChoquetIntegrable μ B f) :
    ChoquetIntegrable μ (A ∪ B) f ∧
      choquetSetIntegral μ (A ∪ B) f ≤ choquetSetIntegral μ A f + choquetSetIntegral μ B f := by
  have hpt : ∀ t : ℝ, μ ({ω | t < f ω} ∩ (A ∪ B)) ≤
      μ ({ω | t < f ω} ∩ A) + μ ({ω | t < f ω} ∩ B) := fun t ↦ by
    rw [Set.inter_union_distrib_left]
    exact hμ.union_le (measurableSet_gt_inter hA hfA.1 t) (measurableSet_gt_inter hB hfA.1 t)
  have hfA0 : ∀ ω ∈ A, 0 ≤ f ω := fun ω h ↦ hf0 ω (Or.inl h)
  have hfB0 : ∀ ω ∈ B, 0 ≤ f ω := fun ω h ↦ hf0 ω (Or.inr h)
  have hint_sum : IntegrableOn (fun t ↦ μ ({ω | t < f ω} ∩ A) + μ ({ω | t < f ω} ∩ B))
      (Set.Ioi 0) volume := hfA.2.1.add hfB.2.1
  have hint_AB : IntegrableOn (fun t ↦ μ ({ω | t < f ω} ∩ (A ∪ B))) (Set.Ioi 0) volume := by
    refine hint_sum.mono'
      (measurable_tail hμ.toIsCapacity (hA.union hB) hfA.1).aestronglyMeasurable ?_
    filter_upwards with t
    rw [Real.norm_of_nonneg (hμ.nonneg (measurableSet_gt_inter (hA.union hB) hfA.1 t))]
    exact hpt t
  refine ⟨(choquetIntegrable_iff_of_nonneg hf0).mpr ⟨hfA.1, hint_AB⟩, ?_⟩
  rw [choquetSetIntegral_eq_setIntegral_Ioi_of_nonneg hμ.toIsCapacity (hA.union hB) hfA.1 hf0,
    choquetSetIntegral_eq_setIntegral_Ioi_of_nonneg hμ.toIsCapacity hA hfA.1 hfA0,
    choquetSetIntegral_eq_setIntegral_Ioi_of_nonneg hμ.toIsCapacity hB hfA.1 hfB0,
    ← integral_add hfA.2.1 hfB.2.1]
  exact setIntegral_mono_on hint_AB hint_sum measurableSet_Ioi fun t _ ↦ hpt t

/-- Null-set vanishing: if `μ E = 0` and `f ≥ 0` on `E`, then `choquetSetIntegral μ E f = 0`. -/
theorem choquetSetIntegral_eq_zero_of_measure_zero {μ : Set Ω → ℝ} (hμ : IsCapacity μ) {E : Set Ω}
    (hE : MeasurableSet E) (hμE : μ E = 0) {f : Ω → ℝ} (hf : Measurable f)
    (hf0 : ∀ ω ∈ E, 0 ≤ f ω) :
    ChoquetIntegrable μ E f ∧ choquetSetIntegral μ E f = 0 := by
  have hzero : ∀ t : ℝ, μ ({ω | t < f ω} ∩ E) = 0 := fun t ↦ by
    have h1 := hμ.nonneg (measurableSet_gt_inter hE hf t)
    have h2 := hμ.mono (measurableSet_gt_inter hE hf t) hE Set.inter_subset_right
    linarith
  refine ⟨(choquetIntegrable_iff_of_nonneg hf0).mpr ⟨hf, ?_⟩, ?_⟩
  · exact (integrableOn_zero (μ := volume) (s := Set.Ioi (0 : ℝ))).congr_fun
      (fun t _ ↦ (hzero t).symm) measurableSet_Ioi
  · rw [choquetSetIntegral_eq_setIntegral_Ioi_of_nonneg hμ hE hf hf0,
      setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ hzero t, integral_zero]

/-- Null-set invariance for subadditive capacities: removing a measurable null set `E` (`μ E = 0`)
preserves Choquet integrability and the Choquet integral. -/
theorem choquetSetIntegral_sdiff_of_measure_zero {μ : Set Ω → ℝ} (hμ : IsSubadditiveCapacity μ)
    {A E : Set Ω} (hA : MeasurableSet A) (hE : MeasurableSet E) (hμE : μ E = 0)
    {f : Ω → ℝ} (hf : Measurable f) :
    (ChoquetIntegrable μ A f ↔ ChoquetIntegrable μ (A \ E) f) ∧
      choquetSetIntegral μ A f = choquetSetIntegral μ (A \ E) f := by
  have hμ_eq : ∀ ⦃S : Set Ω⦄, MeasurableSet S → μ S = μ (S \ E) := fun S hS ↦ by
    apply le_antisymm
    · have hunion : S = (S \ E) ∪ (S ∩ E) := by ext ω; simp
      have hle : μ (S ∩ E) ≤ μ E := hμ.mono (hS.inter hE) hE Set.inter_subset_right
      calc μ S = μ ((S \ E) ∪ (S ∩ E)) := by rw [← hunion]
        _ ≤ μ (S \ E) + μ (S ∩ E) := hμ.union_le (hS.diff hE) (hS.inter hE)
        _ ≤ μ (S \ E) + 0 := add_le_add_right (hle.trans_eq hμE) _
        _ = μ (S \ E) := add_zero _
    · exact hμ.mono (hS.diff hE) hS Set.sdiff_subset
  have hA_eq : μ A = μ (A \ E) := hμ_eq hA
  have hpt : ∀ t : ℝ, μ ({ω | t < f ω} ∩ A) = μ ({ω | t < f ω} ∩ (A \ E)) := fun t ↦ by
    have heq : ({ω | t < f ω} ∩ A) \ E = {ω | t < f ω} ∩ (A \ E) := by ext ω; simp; tauto
    rw [← heq]
    exact hμ_eq (measurableSet_gt_inter hA hf t)
  refine ⟨?_, ?_⟩
  · simp only [choquetIntegrable_def, hpt, hA_eq]
  · rw [choquetSetIntegral_eq_strict_tail hμ.toIsCapacity hA hf,
      choquetSetIntegral_eq_strict_tail hμ.toIsCapacity (hA.diff hE) hf]
    simp only [hpt, hA_eq]

end BasicProperties

section ProbabilityAgreement

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma ennreal_eq_setLIntegral_Ioi_gt (c : ℝ≥0∞) :
    c = ∫⁻ t in Set.Ioi (0 : ℝ), Set.indicator {s : ℝ | ENNReal.ofReal s < c} (fun _ ↦ 1) t := by
  have hm : MeasurableSet {s : ℝ | ENNReal.ofReal s < c} :=
    measurableSet_lt ENNReal.measurable_ofReal measurable_const
  have hinter : Set.Ioi (0 : ℝ) ∩ {s : ℝ | ENNReal.ofReal s < c} =
      if c = ⊤ then Set.Ioi 0 else Set.Ioo 0 c.toReal := by
    split_ifs with hc
    · subst hc; ext s; simp [ENNReal.ofReal_lt_top]
    · ext s; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_ofPred_eq, Set.mem_Ioo]
      exact and_congr_right fun hs ↦ ENNReal.ofReal_lt_iff_lt_toReal hs.le hc
  rw [lintegral_indicator hm, lintegral_one, Measure.restrict_apply_univ, Measure.restrict_apply hm,
    Set.inter_comm, hinter]
  split_ifs with hc
  · simp [hc]
  · rw [Real.volume_Ioo, sub_zero, ENNReal.ofReal_toReal hc]

/-- For a probability measure `P`, `choquetIntegralE P.real A f` equals the Lebesgue integral
`∫⁻ ω in A, f ω ∂P`. -/
theorem choquetIntegralE_eq_setLIntegral_of_isProbabilityMeasure (P : Measure Ω)
    [IsProbabilityMeasure P] {A : Set Ω} (hA : MeasurableSet A) {f : Ω → ℝ≥0∞}
    (hf : Measurable f) :
    choquetIntegralE (fun S ↦ P.real S) A f = ∫⁻ ω in A, f ω ∂P := by
  have hmeas_prod : MeasurableSet {p : Ω × ℝ | ENNReal.ofReal p.2 < f p.1} :=
    measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_snd) (hf.comp measurable_fst)
  have heq : ∫⁻ ω in A, f ω ∂P =
      ∫⁻ ω in A, ∫⁻ t in Set.Ioi (0 : ℝ),
        Set.indicator {p : Ω × ℝ | ENNReal.ofReal p.2 < f p.1} (fun _ ↦ 1) (ω, t) ∂volume ∂P := by
    refine setLIntegral_congr_fun hA fun ω _ ↦ ?_
    simpa only [Set.indicator_apply, Set.mem_ofPred_eq] using ennreal_eq_setLIntegral_Ioi_gt (f ω)
  rw [heq, lintegral_lintegral_swap]
  · rw [choquetIntegralE_def]
    refine setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    have hm : MeasurableSet {ω : Ω | ENNReal.ofReal t < f ω} := hf measurableSet_Ioi
    have hset : (fun ω ↦ Set.indicator {p : Ω × ℝ | ENNReal.ofReal p.2 < f p.1}
        (fun _ ↦ (1 : ℝ≥0∞)) (ω, t)) =
        Set.indicator {ω : Ω | ENNReal.ofReal t < f ω} (fun _ ↦ 1) := by
      ext ω; simp [Set.indicator_apply]
    rw [hset, lintegral_indicator hm, lintegral_one, Measure.restrict_apply_univ,
      Measure.restrict_apply hm, Set.inter_comm, measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top P _)]
  · exact (measurable_const.indicator hmeas_prod).aemeasurable

private lemma neg_tail_eq_measureReal_fneg (P : Measure Ω) [IsProbabilityMeasure P] {A : Set Ω}
    (hA : MeasurableSet A) {f : Ω → ℝ} (hf : Measurable f) {t : ℝ} (ht : t < 0) :
    P.real ({ω | t < f ω} ∩ A) - P.real A =
      -P.real ({ω | -t ≤ max (-f ω) 0} ∩ A) := by
  have hsub : {ω | t < f ω} ∩ A ⊆ A := Set.inter_subset_right
  have hm : MeasurableSet ({ω | t < f ω} ∩ A) := (hf measurableSet_Ioi).inter hA
  have hsdiff : A \ ({ω | t < f ω} ∩ A) = {ω | -t ≤ max (-f ω) 0} ∩ A := by
    ext ω
    simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_ofPred_eq, not_and, le_max_iff]
    refine ⟨fun ⟨ha, h⟩ ↦ ⟨Or.inl (neg_le_neg (not_lt.mp fun hlt ↦ h hlt ha)), ha⟩,
      fun ⟨h, ha⟩ ↦ ⟨ha, fun hlt _ ↦ ?_⟩⟩
    rcases h with h1 | h2
    · exact (neg_lt_neg hlt).not_ge h1
    · exact ht.not_ge (neg_nonpos.mp h2)
  rw [← hsdiff, measureReal_sdiff hsub hm]
  ring

omit [MeasurableSpace Ω] in
private lemma fpos_tail_eq {A : Set Ω} {f : Ω → ℝ} {t : ℝ} (ht : 0 < t) :
    {ω | t < f ω} ∩ A = {ω | t < max (f ω) 0} ∩ A := by
  ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, lt_max_iff]
  refine ⟨fun ⟨h, ha⟩ ↦ ⟨Or.inl h, ha⟩, fun ⟨h, ha⟩ ↦ ⟨?_, ha⟩⟩
  exact h.elim id fun h0 ↦ (ht.trans h0).false.elim

private lemma measurePreserving_neg_real :
    MeasurePreserving (fun t : ℝ ↦ (-1 : ℝ) * t) volume volume := by
  let e : ℝ ≃ᵐ ℝ := (Homeomorph.mulLeft₀ (-1 : ℝ) (by norm_num)).toMeasurableEquiv
  have he_map : Measure.map e volume = volume := by
    have h := Measure.map_addHaar_smul (volume : Measure ℝ) (by norm_num : (-1 : ℝ) ≠ 0)
    simpa [e, Homeomorph.toMeasurableEquiv, smul_eq_mul] using h
  exact ⟨e.measurable, he_map⟩

private lemma integrableOn_neg_tail_iff (P : Measure Ω) [IsProbabilityMeasure P] {A : Set Ω}
    (hA : MeasurableSet A) {f : Ω → ℝ} (hf : Measurable f) :
    IntegrableOn (fun t ↦ P.real ({ω | t < f ω} ∩ A) - P.real A) (Set.Iio 0) ↔
      IntegrableOn (fun ω ↦ max (-f ω) 0) A P := by
  let fneg : Ω → ℝ := fun ω ↦ max (-f ω) 0
  have hfneg_m : Measurable fneg := hf.neg.max measurable_const
  have hfneg0 : ∀ ω ∈ A, 0 ≤ fneg ω := fun _ _ ↦ le_max_right _ _
  let e : ℝ ≃ᵐ ℝ := (Homeomorph.mulLeft₀ (-1 : ℝ) (by norm_num)).toMeasurableEquiv
  have he_mp : MeasurePreserving e volume volume := measurePreserving_neg_real
  have he_apply : ∀ t : ℝ, e t = -t := fun t ↦ neg_one_mul t
  have hpre : e ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio 0 := by ext t; simp [he_apply]
  have h1 : IntegrableOn (fun t ↦ P.real ({ω | t < f ω} ∩ A) - P.real A) (Set.Iio 0) ↔
      IntegrableOn (fun t ↦ -P.real ({ω | -t ≤ fneg ω} ∩ A)) (Set.Iio 0) :=
    integrableOn_congr_fun (fun t ht ↦ neg_tail_eq_measureReal_fneg P hA hf ht) measurableSet_Iio
  have h2 : IntegrableOn (fun t ↦ -P.real ({ω | -t ≤ fneg ω} ∩ A)) (Set.Iio 0) ↔
      IntegrableOn (fun s ↦ P.real ({ω | s ≤ fneg ω} ∩ A)) (Set.Ioi 0) := by
    have h1' : IntegrableOn (fun t ↦ -P.real ({ω | -t ≤ fneg ω} ∩ A)) (Set.Iio 0) ↔
        IntegrableOn (fun t ↦ P.real ({ω | e t ≤ fneg ω} ∩ A)) (Set.Iio 0) := by
      have hneg_eq : (fun t ↦ -P.real ({ω | -t ≤ fneg ω} ∩ A)) =
          -fun t ↦ P.real ({ω | e t ≤ fneg ω} ∩ A) := funext fun t ↦ by simp [he_apply]
      rw [hneg_eq, integrableOn_neg_iff]
    rw [h1', ← hpre]
    exact he_mp.integrableOn_comp_preimage (f := fun s ↦ P.real ({ω | s ≤ fneg ω} ∩ A))
      e.measurableEmbedding
  have hae : (fun s : ℝ ↦ P.real ({ω | s ≤ fneg ω} ∩ A)) =ᵐ[volume.restrict (Set.Ioi 0)]
      fun s ↦ P.real ({ω | s < fneg ω} ∩ A) := by
    filter_upwards [meas_le_ae_eq_meas_lt (P.restrict A) (volume.restrict (Set.Ioi 0)) fneg]
      with s hs
    have h1' : (P.restrict A).real {a | s ≤ fneg a} = P.real ({ω | s ≤ fneg ω} ∩ A) := by
      have hm : MeasurableSet {a | s ≤ fneg a} := hfneg_m measurableSet_Ici
      rw [measureReal_def, Measure.restrict_apply hm, Set.inter_comm]; rfl
    have h2' : (P.restrict A).real {a | s < fneg a} = P.real ({ω | s < fneg ω} ∩ A) := by
      have hm : MeasurableSet {a | s < fneg a} := hfneg_m measurableSet_Ioi
      rw [measureReal_def, Measure.restrict_apply hm, Set.inter_comm]; rfl
    rw [← h1', ← h2']
    exact congrArg ENNReal.toReal hs
  have h3 : IntegrableOn (fun s ↦ P.real ({ω | s ≤ fneg ω} ∩ A)) (Set.Ioi 0) ↔
      IntegrableOn (fun s ↦ P.real ({ω | s < fneg ω} ∩ A)) (Set.Ioi 0) :=
    integrable_congr hae
  have h4 : IntegrableOn (fun s ↦ P.real ({ω | s < fneg ω} ∩ A)) (Set.Ioi 0) ↔
      IntegrableOn fneg A P := by
    have ha : IntegrableOn (fun s ↦ P.real ({ω | s < fneg ω} ∩ A)) (Set.Ioi 0) ↔
        ChoquetIntegrable (fun S ↦ P.real S) A fneg :=
      (and_iff_right hfneg_m).symm.trans (choquetIntegrable_iff_of_nonneg hfneg0).symm
    have hb := (choquetIntegralE_ofReal_lt_top_iff
      (ProbabilityTheory.isSubmodularCapacity_measureReal P).toIsCapacity hA hfneg_m hfneg0).symm
    have hc : choquetIntegralE (fun S ↦ P.real S) A (fun ω ↦ ENNReal.ofReal (fneg ω)) =
        ∫⁻ ω in A, ENNReal.ofReal (fneg ω) ∂P :=
      choquetIntegralE_eq_setLIntegral_of_isProbabilityMeasure P hA
        (ENNReal.measurable_ofReal.comp hfneg_m)
    have heq : (fun ω ↦ ‖fneg ω‖ₑ) = fun ω ↦ ENNReal.ofReal (fneg ω) :=
      funext fun ω ↦ Real.eNorm_of_nonneg (le_max_right _ _)
    have hd : (∫⁻ ω in A, ENNReal.ofReal (fneg ω) ∂P < ⊤) ↔ IntegrableOn fneg A P :=
      ⟨fun hlt ↦ ⟨hfneg_m.aestronglyMeasurable, by rwa [hasFiniteIntegral_iff_eNorm, heq]⟩,
        fun hint ↦ by have hfin := hint.2; rwa [hasFiniteIntegral_iff_eNorm, heq] at hfin⟩
    exact (ha.trans hb).trans (hc ▸ hd)
  exact ((h1.trans h2).trans h3).trans h4

/-- For a measurable real function `f` and probability measure `P`, Choquet integrability with
respect to `P.real` is equivalent to `IntegrableOn f A P`. -/
theorem choquetIntegrable_measureReal_iff (P : Measure Ω) [IsProbabilityMeasure P] {A : Set Ω}
    (hA : MeasurableSet A) {f : Ω → ℝ} (hf : Measurable f) :
    ChoquetIntegrable (fun S ↦ P.real S) A f ↔ IntegrableOn f A P := by
  let fpos : Ω → ℝ := fun ω ↦ max (f ω) 0
  let fneg : Ω → ℝ := fun ω ↦ max (-f ω) 0
  have hfpos_m : Measurable fpos := hf.max measurable_const
  have hfneg_m : Measurable fneg := hf.neg.max measurable_const
  have hfpos0 : ∀ ω ∈ A, 0 ≤ fpos ω := fun _ _ ↦ le_max_right _ _
  have hpos_iff : IntegrableOn (fun t ↦ P.real ({ω | t < f ω} ∩ A)) (Set.Ioi 0) ↔
      IntegrableOn fpos A P := by
    have h0 : IntegrableOn (fun t ↦ P.real ({ω | t < f ω} ∩ A)) (Set.Ioi 0) ↔
        IntegrableOn (fun t ↦ P.real ({ω | t < fpos ω} ∩ A)) (Set.Ioi 0) :=
      integrableOn_congr_fun (fun t ht ↦ by rw [fpos_tail_eq ht]) measurableSet_Ioi
    have ha : IntegrableOn (fun t ↦ P.real ({ω | t < fpos ω} ∩ A)) (Set.Ioi 0) ↔
        ChoquetIntegrable (fun S ↦ P.real S) A fpos :=
      (and_iff_right hfpos_m).symm.trans (choquetIntegrable_iff_of_nonneg hfpos0).symm
    have hb := (choquetIntegralE_ofReal_lt_top_iff
      (ProbabilityTheory.isSubmodularCapacity_measureReal P).toIsCapacity hA hfpos_m hfpos0).symm
    have hc : choquetIntegralE (fun S ↦ P.real S) A (fun ω ↦ ENNReal.ofReal (fpos ω)) =
        ∫⁻ ω in A, ENNReal.ofReal (fpos ω) ∂P :=
      choquetIntegralE_eq_setLIntegral_of_isProbabilityMeasure P hA
        (ENNReal.measurable_ofReal.comp hfpos_m)
    have heq : (fun ω ↦ ‖fpos ω‖ₑ) = fun ω ↦ ENNReal.ofReal (fpos ω) :=
      funext fun ω ↦ Real.eNorm_of_nonneg (le_max_right _ _)
    have hd : (∫⁻ ω in A, ENNReal.ofReal (fpos ω) ∂P < ⊤) ↔ IntegrableOn fpos A P :=
      ⟨fun hlt ↦ ⟨hfpos_m.aestronglyMeasurable, by rwa [hasFiniteIntegral_iff_eNorm, heq]⟩,
        fun hint ↦ by have hfin := hint.2; rwa [hasFiniteIntegral_iff_eNorm, heq] at hfin⟩
    exact ((h0.trans ha).trans hb).trans (hc ▸ hd)
  rw [choquetIntegrable_iff, and_iff_right hf, hpos_iff, integrableOn_neg_tail_iff P hA hf]
  constructor
  · intro ⟨hp, hn⟩
    have hsub : f = fun ω ↦ fpos ω - fneg ω := funext fun ω ↦ by
      rcases le_total 0 (f ω) with h | h <;> simp [fpos, fneg, h]
    rw [hsub]
    exact hp.sub hn
  · intro hfi
    refine ⟨(hfi.integrable.mono hfpos_m.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)),
      (hfi.integrable.mono hfneg_m.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_))⟩
    · change ‖max (f ω) 0‖ ≤ ‖f ω‖
      rw [Real.norm_of_nonneg (le_max_right _ _), Real.norm_eq_abs]
      exact max_le (le_abs_self _) (abs_nonneg _)
    · change ‖max (-f ω) 0‖ ≤ ‖f ω‖
      rw [Real.norm_of_nonneg (le_max_right _ _), Real.norm_eq_abs]
      exact max_le (neg_le_abs _) (abs_nonneg _)

/-- For a measurable `P`-integrable function `f` on `A`, `choquetSetIntegral P.real A f` agrees
with the Bochner set integral `∫ ω in A, f ω ∂P`. -/
theorem choquetSetIntegral_eq_setIntegral_of_isProbabilityMeasure (P : Measure Ω)
    [IsProbabilityMeasure P] {A : Set Ω} (hA : MeasurableSet A) {f : Ω → ℝ}
    (hf : Measurable f) (hfi : IntegrableOn f A P) :
    choquetSetIntegral (fun S ↦ P.real S) A f = ∫ ω in A, f ω ∂P := by
  let fpos : Ω → ℝ := fun ω ↦ max (f ω) 0
  let fneg : Ω → ℝ := fun ω ↦ max (-f ω) 0
  have hfpos_m : Measurable fpos := hf.max measurable_const
  have hfneg_m : Measurable fneg := hf.neg.max measurable_const
  have hfpos_i : IntegrableOn fpos A P :=
    hfi.integrable.mono hfpos_m.aestronglyMeasurable (Eventually.of_forall fun ω ↦ by
      change ‖max (f ω) 0‖ ≤ ‖f ω‖
      rw [Real.norm_of_nonneg (le_max_right _ _), Real.norm_eq_abs]
      exact max_le (le_abs_self _) (abs_nonneg _))
  have hfneg_i : IntegrableOn fneg A P :=
    hfi.integrable.mono hfneg_m.aestronglyMeasurable (Eventually.of_forall fun ω ↦ by
      change ‖max (-f ω) 0‖ ≤ ‖f ω‖
      rw [Real.norm_of_nonneg (le_max_right _ _), Real.norm_eq_abs]
      exact max_le (neg_le_abs _) (abs_nonneg _))
  have hpos_int : ∫ t in Set.Ioi (0 : ℝ), P.real ({ω | t < f ω} ∩ A) = ∫ ω in A, fpos ω ∂P := by
    have hc : ∫ t in Set.Ioi (0 : ℝ), P.real ({ω | t < f ω} ∩ A) =
        ∫ t in Set.Ioi (0 : ℝ), P.real ({ω | t < fpos ω} ∩ A) :=
      setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by rw [fpos_tail_eq ht]
    rw [hc, hfpos_i.integral_eq_integral_meas_lt (Eventually.of_forall fun _ ↦ le_max_right _ _)]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    have hm : MeasurableSet {a | t < fpos a} := hfpos_m measurableSet_Ioi
    symm
    rw [measureReal_def, Measure.restrict_apply hm, Set.inter_comm]; rfl
  have hneg_int : ∫ t in Set.Iio (0 : ℝ), (P.real ({ω | t < f ω} ∩ A) - P.real A) =
      -∫ ω in A, fneg ω ∂P := by
    let e : ℝ ≃ᵐ ℝ := (Homeomorph.mulLeft₀ (-1 : ℝ) (by norm_num)).toMeasurableEquiv
    have he_mp : MeasurePreserving e volume volume := measurePreserving_neg_real
    have he_apply : ∀ t : ℝ, e t = -t := fun t ↦ neg_one_mul t
    have hpre : e ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio 0 := by ext t; simp [he_apply]
    have hc1 : ∫ t in Set.Iio (0 : ℝ), (P.real ({ω | t < f ω} ∩ A) - P.real A) =
        -∫ s in Set.Ioi (0 : ℝ), P.real ({ω | s ≤ fneg ω} ∩ A) := by
      rw [setIntegral_congr_fun measurableSet_Iio fun t ht ↦
        neg_tail_eq_measureReal_fneg P hA hf ht, integral_neg]
      congr 1
      have heq : (fun t ↦ P.real ({ω | -t ≤ fneg ω} ∩ A)) =
          fun t ↦ P.real ({ω | e t ≤ fneg ω} ∩ A) := funext fun t ↦ by simp [he_apply]
      rw [heq, ← hpre]
      exact he_mp.setIntegral_preimage_emb e.measurableEmbedding
        (fun s ↦ P.real ({ω | s ≤ fneg ω} ∩ A)) (Set.Ioi 0)
    have hae : (fun s : ℝ ↦ P.real ({ω | s ≤ fneg ω} ∩ A)) =ᵐ[volume.restrict (Set.Ioi 0)]
        fun s ↦ P.real ({ω | s < fneg ω} ∩ A) := by
      filter_upwards [meas_le_ae_eq_meas_lt (P.restrict A) (volume.restrict (Set.Ioi 0)) fneg]
        with s hs
      have h1' : (P.restrict A).real {a | s ≤ fneg a} = P.real ({ω | s ≤ fneg ω} ∩ A) := by
        have hm : MeasurableSet {a | s ≤ fneg a} := hfneg_m measurableSet_Ici
        rw [measureReal_def, Measure.restrict_apply hm, Set.inter_comm]; rfl
      have h2' : (P.restrict A).real {a | s < fneg a} = P.real ({ω | s < fneg ω} ∩ A) := by
        have hm : MeasurableSet {a | s < fneg a} := hfneg_m measurableSet_Ioi
        rw [measureReal_def, Measure.restrict_apply hm, Set.inter_comm]; rfl
      rw [← h1', ← h2']
      exact congrArg ENNReal.toReal hs
    rw [hc1, integral_congr_ae hae,
      hfneg_i.integral_eq_integral_meas_lt (Eventually.of_forall fun _ ↦ le_max_right _ _)]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
    have hm : MeasurableSet {a | s < fneg a} := hfneg_m measurableSet_Ioi
    symm
    rw [measureReal_def, Measure.restrict_apply hm, Set.inter_comm]; rfl
  rw [choquetSetIntegral_eq_strict_tail
      (ProbabilityTheory.isSubmodularCapacity_measureReal P).toIsCapacity hA hf,
    hpos_int, hneg_int, ← sub_eq_add_neg, ← integral_sub hfpos_i hfneg_i]
  congr 1
  ext ω
  rcases le_total 0 (f ω) with h | h <;> simp [fpos, fneg, h]

/-- Global probability agreement: for a measurable `P`-integrable `f`,
`choquetSetIntegral (fun S ↦ P.real S) Set.univ f = ∫ ω, f ω ∂P`. -/
theorem choquetSetIntegral_eq_integral_of_isProbabilityMeasure (P : Measure Ω)
    [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : Measurable f) (hfi : Integrable f P) :
    choquetSetIntegral (fun S ↦ P.real S) Set.univ f = ∫ ω, f ω ∂P := by
  rw [choquetSetIntegral_eq_setIntegral_of_isProbabilityMeasure P MeasurableSet.univ hf
    hfi.integrableOn, setIntegral_univ]

end ProbabilityAgreement

end MeasureTheory

end
