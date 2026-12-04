module

public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import PaperLib.Probability.SpikedSampleCovariance.MarchenkoPastur

import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Analysis.Complex.Pick.Nevanlinna
import TauCeti.MeasureTheory.Measure.ResolventTransform.Atoms
import TauCeti.MeasureTheory.Measure.ResolventTransform.Inversion
import TauCeti.Probability.Distributions.MarchenkoPastur.ResolventTransform

/-!
# Generalized Marchenko–Pastur Distributions and the Silverstein Equation

For a compactly supported Borel probability measure `H` on `[0, ∞)`
(`ProbabilityTheory.IsCompactNonnegProbMeasure`) with upper support edge
`ProbabilityTheory.upperSupportEdge H = sSup H.support` and aspect ratio `c ≥ 0`, the Silverstein
fixed-point equation `-(m(z))⁻¹ = z - c ∫ t / (1 + t m(z)) dH(t)` (`Im z > 0`, `Im m(z) > 0`)
admits a unique holomorphic solution `ProbabilityTheory.generalizedCompanionMPStieltjes c H` on
`ℂ⁺`, via a Poincaré-ratio contraction on `{s : ℂ | z.im ≤ s.im}`. Via Nevanlinna's representation
(`TauCeti.exists_isFiniteMeasure_eq_nevanlinnaKernel_add`) and `-i y m(i y) → 1`, it is the
resolvent transform of a unique compactly supported nonnegative probability measure
`ProbabilityTheory.generalizedCompanionMPMeasure c H`. For `0 < c`, adjusting the atom at `0`
yields `ProbabilityTheory.generalizedMarchenkoPasturMeasure c H`, recovering the scaled standard
Marchenko–Pastur law at `H = δ_{σ²}` and obeying the Silverstein right-edge bound.

## Main declarations

- `ProbabilityTheory.IsCompactNonnegProbMeasure`, `ProbabilityTheory.upperSupportEdge`: compactly
  supported nonnegative probability measures, `t ↦ t ^ 2` pushforward, and Stieltjes
  support-exclusion lemmas (`measure_Ioo_eq_zero_of_im_resolventTransform_le_mul`,
  `support_subset_Icc_of_measure_Ioo_eq_zero`).
- `ProbabilityTheory.generalizedCompanionMPStieltjes`: unique holomorphic Silverstein solution on
  `ℂ⁺` (`differentiableOn_generalizedCompanionMPStieltjes`), vertical asymptotic
  (`tendsto_neg_I_mul_generalizedCompanionMPStieltjes_atTop`), and left/right support estimates.
- `ProbabilityTheory.existsUnique_isProbabilityMeasure_resolventTransform_eq`: Pick-function
  Nevanlinna-to-probability-measure representation under `-i y F(i y) → 1`.
- `ProbabilityTheory.generalizedCompanionMPMeasure`,
  `ProbabilityTheory.generalizedMarchenkoPasturMeasure`: companion and generalized MP measures,
  piecewise formulas (`_of_one_le`, `_of_lt_one`), resolvent identity, Dirac specializations, and
  right-edge bound (`upperSupportEdge_generalizedMarchenkoPasturMeasure_le_of_threshold_lt_one`).
-/

public section

open Complex Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Real

namespace ProbabilityTheory

section CompactNonnegProbMeasure

/-- A Borel probability measure on `ℝ` with compact topological support in `[0, ∞)`. -/
def IsCompactNonnegProbMeasure (H : Measure ℝ) : Prop :=
  IsProbabilityMeasure H ∧ IsCompact H.support ∧ H.support ⊆ Ici 0

/-- Characterization of `IsCompactNonnegProbMeasure` in terms of probability, compact support,
and nonnegativity. -/
@[simp, grind =] theorem isCompactNonnegProbMeasure_iff {H : Measure ℝ} :
    IsCompactNonnegProbMeasure H ↔
      IsProbabilityMeasure H ∧ IsCompact H.support ∧ H.support ⊆ Ici 0 := Iff.rfl

/-- A compactly supported nonnegative probability measure is a probability measure. -/
theorem IsCompactNonnegProbMeasure.isProbabilityMeasure {H : Measure ℝ}
    (hH : IsCompactNonnegProbMeasure H) : IsProbabilityMeasure H := hH.1

/-- A compactly supported nonnegative probability measure has compact support. -/
theorem IsCompactNonnegProbMeasure.isCompact_support {H : Measure ℝ}
    (hH : IsCompactNonnegProbMeasure H) : IsCompact H.support := hH.2.1

/-- The support of a compactly supported nonnegative probability measure lies in `[0, ∞)`. -/
theorem IsCompactNonnegProbMeasure.support_subset_Ici {H : Measure ℝ}
    (hH : IsCompactNonnegProbMeasure H) : H.support ⊆ Ici 0 := hH.2.2

/-- A compactly supported nonnegative probability measure has nonempty support. -/
theorem IsCompactNonnegProbMeasure.support_nonempty {H : Measure ℝ}
    (hH : IsCompactNonnegProbMeasure H) : H.support.Nonempty :=
  Measure.nonempty_support hH.isProbabilityMeasure.ne_zero

/-- The support of a compactly supported nonnegative probability measure is bounded above. -/
theorem IsCompactNonnegProbMeasure.bddAbove_support {H : Measure ℝ}
    (hH : IsCompactNonnegProbMeasure H) : BddAbove H.support := hH.isCompact_support.bddAbove

private theorem support_dirac_real (a : ℝ) : (Measure.dirac a).support = {a} := by
  ext x; rw [Measure.mem_support_iff_forall, mem_singleton_iff]
  exact ⟨fun hx ↦ by_contra fun hne ↦ by
      have h0 := hx {a}ᶜ (isOpen_compl_singleton.mem_nhds hne); simp at h0,
    by rintro rfl U hU; rw [Measure.dirac_apply_of_mem (mem_of_mem_nhds hU)]; exact zero_lt_one⟩

private theorem isProbabilityMeasure_map_continuous {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hf : Continuous f) : IsProbabilityMeasure (μ.map f) :=
  ⟨by rw [Measure.map_apply hf.measurable MeasurableSet.univ, preimage_univ, measure_univ]⟩

/-- Every Dirac measure at `a ≥ 0` satisfies `IsCompactNonnegProbMeasure`. -/
theorem isCompactNonnegProbMeasure_dirac {a : ℝ} (ha : 0 ≤ a) :
    IsCompactNonnegProbMeasure (Measure.dirac a) :=
  ⟨inferInstance, by rw [support_dirac_real]; exact isCompact_singleton,
    by rw [support_dirac_real]; exact singleton_subset_iff.mpr ha⟩

/-- Upper support edge `u_H = sSup H.support` of a Borel measure `H` on `ℝ`. -/
noncomputable def upperSupportEdge (H : Measure ℝ) : ℝ := sSup H.support

/-- Definitional formula `upperSupportEdge H = sSup H.support`. -/
theorem upperSupportEdge_def (H : Measure ℝ) : upperSupportEdge H = sSup H.support := (rfl)

/-- The upper support edge of `Measure.dirac a` equals `a`. -/
@[simp, grind =] theorem upperSupportEdge_dirac (a : ℝ) : upperSupportEdge (Measure.dirac a) = a :=
  by rw [upperSupportEdge_def, support_dirac_real, csSup_singleton]

/-- The upper support edge of a compactly supported nonnegative probability measure is `≥ 0`. -/
theorem IsCompactNonnegProbMeasure.upperSupportEdge_nonneg {H : Measure ℝ}
    (hH : IsCompactNonnegProbMeasure H) : 0 ≤ upperSupportEdge H := by
  obtain ⟨x, hx⟩ := hH.support_nonempty
  exact (hH.support_subset_Ici hx).trans (le_csSup hH.bddAbove_support hx)

/-- The upper support edge belongs to the support of `H`. -/
theorem IsCompactNonnegProbMeasure.mem_support_upperSupportEdge {H : Measure ℝ}
    (hH : IsCompactNonnegProbMeasure H) : upperSupportEdge H ∈ H.support :=
  hH.isCompact_support.sSup_mem hH.support_nonempty

/-- The support of `H` lies in `[0, upperSupportEdge H]`. -/
theorem IsCompactNonnegProbMeasure.support_subset_Icc_upperSupportEdge {H : Measure ℝ}
    (hH : IsCompactNonnegProbMeasure H) : H.support ⊆ Icc 0 (upperSupportEdge H) :=
  fun _ hx ↦ ⟨hH.support_subset_Ici hx, le_csSup hH.bddAbove_support hx⟩

/-- Almost every point under `H` lies in `[0, upperSupportEdge H]`. -/
theorem IsCompactNonnegProbMeasure.ae_mem_Icc_upperSupportEdge {H : Measure ℝ}
    (hH : IsCompactNonnegProbMeasure H) : ∀ᵐ t ∂H, t ∈ Icc 0 (upperSupportEdge H) :=
  ae_iff.mpr <| measure_mono_null (compl_subset_compl.mpr hH.support_subset_Icc_upperSupportEdge)
    Measure.measure_compl_support

/-- Every function continuous on `[0, upperSupportEdge H]` is Bochner-integrable against `H`. -/
theorem IsCompactNonnegProbMeasure.integrable_of_continuousOn {E : Type*} [NormedAddCommGroup E]
    {H : Measure ℝ} (hH : IsCompactNonnegProbMeasure H) {f : ℝ → E}
    (hf : ContinuousOn f (Icc 0 (upperSupportEdge H))) : Integrable f H := by
  have := hH.isProbabilityMeasure; obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  have hr := hf.aestronglyMeasurable measurableSet_Icc (μ := H)
  rw [Measure.restrict_eq_self_of_ae_mem hH.ae_mem_Icc_upperSupportEdge] at hr
  exact Integrable.of_bound hr C (hH.ae_mem_Icc_upperSupportEdge.mono hC)

private theorem support_map_continuous_of_isCompact {H : Measure ℝ}
    (hH : IsCompact H.support) {f : ℝ → ℝ} (hf : Continuous f) :
    (H.map f).support = f '' H.support := by
  have hcl := (hH.image hf).isClosed; ext y; constructor
  · intro hy; by_contra hnot
    have h0 : (H.map f) (f '' H.support)ᶜ = 0 := by
      rw [Measure.map_apply hf.measurable hcl.isOpen_compl.measurableSet]
      exact measure_mono_null (show f ⁻¹' (f '' H.support)ᶜ ⊆ H.supportᶜ from
        fun t ht hmem ↦ ht ⟨t, hmem, rfl⟩) Measure.measure_compl_support
    exact absurd h0
      (ne_of_gt ((Measure.mem_support_iff_forall y).mp hy _ (hcl.isOpen_compl.mem_nhds hnot)))
  · rintro ⟨t, ht, rfl⟩; rw [Measure.mem_support_iff_forall]; intro U hU
    obtain ⟨V, hV_sub, hV_open, hV_mem⟩ := mem_nhds_iff.mp hU
    have hpos := (Measure.mem_support_iff_forall t).mp ht _ ((hV_open.preimage hf).mem_nhds hV_mem)
    rw [← Measure.map_apply hf.measurable hV_open.measurableSet] at hpos
    exact hpos.trans_le (measure_mono hV_sub)

/-- Pushing forward a compactly supported nonnegative probability measure by `t ↦ t ^ 2` preserves
`IsCompactNonnegProbMeasure`. -/
theorem IsCompactNonnegProbMeasure.map_sq {H : Measure ℝ} (hH : IsCompactNonnegProbMeasure H) :
    IsCompactNonnegProbMeasure (H.map (fun t : ℝ ↦ t ^ 2)) := by
  have := hH.isProbabilityMeasure; have hcont : Continuous (fun t : ℝ ↦ t ^ 2) := by fun_prop
  refine ⟨isProbabilityMeasure_map_continuous hcont, ?_, ?_⟩ <;>
    rw [support_map_continuous_of_isCompact hH.isCompact_support hcont]
  · exact hH.isCompact_support.image hcont
  · rintro _ ⟨t, -, rfl⟩; exact sq_nonneg t

/-- `upperSupportEdge (H.map (· ^ 2)) = upperSupportEdge H ^ 2`. -/
theorem IsCompactNonnegProbMeasure.upperSupportEdge_map_sq {H : Measure ℝ}
    (hH : IsCompactNonnegProbMeasure H) :
    upperSupportEdge (H.map (fun t : ℝ ↦ t ^ 2)) = upperSupportEdge H ^ 2 := by
  have hcont : Continuous (fun t : ℝ ↦ t ^ 2) := by fun_prop
  rw [upperSupportEdge_def, support_map_continuous_of_isCompact hH.isCompact_support hcont]
  refine le_antisymm (csSup_le (hH.support_nonempty.image _) ?_)
    (le_csSup (hH.isCompact_support.image hcont).bddAbove
      ⟨upperSupportEdge H, hH.mem_support_upperSupportEdge, rfl⟩)
  rintro _ ⟨t, ht, rfl⟩
  have hm := hH.support_subset_Icc_upperSupportEdge ht; exact pow_le_pow_left₀ hm.1 hm.2 2

/-- **Stieltjes support exclusion on an open interval**: if `|Im m_μ(u + i η)| ≤ C η` uniformly
on `u ∈ [a, b]` and `η ∈ (0, 1)`, then `μ (a, b) = 0`. -/
theorem measure_Ioo_eq_zero_of_im_resolventTransform_le_mul {μ : Measure ℝ} [IsFiniteMeasure μ]
    {a b : ℝ} (hab : a < b)
    (hbound : ∃ C > 0, ∀ η ∈ Ioo (0 : ℝ) 1, ∀ u ∈ Icc a b,
      |(resolventTransform μ ((u : ℂ) + (η : ℂ) * I)).im| ≤ C * η) :
    μ (Ioo a b) = 0 := by
  obtain ⟨C, _, hle⟩ := hbound
  have hzero :
      Tendsto (fun η : ℝ ↦ π⁻¹ * ∫ x in a..b, (resolventTransform μ (x + η * I)).im)
        (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun η : ℝ ↦ π⁻¹ * (C * η * (b - a))) ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with η hη
      rw [Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos Real.pi_pos]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr Real.pi_pos.le)
      have hint := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
        (C := C * η) (f := fun x : ℝ ↦ (resolventTransform μ ((x : ℂ) + (η : ℂ) * I)).im)
        fun x hx ↦ by
          rw [uIoc_of_le hab.le] at hx
          simpa only [Real.norm_eq_abs] using hle η hη x (Ioc_subset_Icc_self hx)
      rwa [Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hab)] at hint
    · have hid : Tendsto (fun η : ℝ ↦ η) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
      simpa using (((tendsto_const_nhds (x := C)).mul hid).mul
        (tendsto_const_nhds (x := b - a))).const_mul π⁻¹
  have heq := tendsto_nhds_unique
    (MeasureTheory.tendsto_intervalIntegral_im_resolventTransform (μ := μ) hab) hzero
  exact (measureReal_eq_zero_iff (measure_ne_top μ _)).mp (by
    linarith [measureReal_nonneg (μ := μ) (s := Ioo a b),
      measureReal_nonneg (μ := μ) (s := {a}), measureReal_nonneg (μ := μ) (s := {b})])

/-- If `μ` vanishes on every open interval strictly left of `α` and strictly right of `β`, then
`μ.support ⊆ [α, β]`. -/
theorem support_subset_Icc_of_measure_Ioo_eq_zero {μ : Measure ℝ} {α β : ℝ}
    (hleft : ∀ a b : ℝ, a < b → b < α → μ (Ioo a b) = 0)
    (hright : ∀ a b : ℝ, β < a → a < b → μ (Ioo a b) = 0) :
    μ.support ⊆ Icc α β := by
  intro x hx; constructor <;> (by_contra h; push Not at h)
  · exact absurd (hleft (x - 1) ((x + α) / 2) (by linarith) (by linarith))
      (ne_of_gt ((Measure.mem_support_iff_forall x).mp hx _
        (isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩)))
  · exact absurd (hright ((β + x) / 2) (x + 1) (by linarith) (by linarith))
      (ne_of_gt ((Measure.mem_support_iff_forall x).mp hx _
        (isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩)))

end CompactNonnegProbMeasure

section SilversteinFixedPoint

private theorem ne_zero_of_im_pos {w : ℂ} (hw : 0 < w.im) : w ≠ 0 :=
  fun h ↦ by rw [h, zero_im] at hw; exact lt_irrefl _ hw

private theorem im_neg_inv (w : ℂ) : (-w⁻¹).im = w.im / Complex.normSq w := by simp [neg_div]

private theorem im_neg_inv_pos {w : ℂ} (hw : 0 < w.im) : 0 < (-w⁻¹).im := by
  rw [im_neg_inv]; exact div_pos hw (Complex.normSq_pos.mpr (ne_zero_of_im_pos hw))

private theorem integral_mul_sq_le_mul_integral_sq {H : Measure ℝ}
    (hH : IsCompactNonnegProbMeasure H) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 (upperSupportEdge H)))
    (hg : ContinuousOn g (Icc 0 (upperSupportEdge H))) :
    (∫ t, f t * g t ∂H) ^ 2 ≤ (∫ t, f t ^ 2 ∂H) * (∫ t, g t ^ 2 ∂H) := by
  have hif2 : Integrable (fun t ↦ f t ^ 2) H := hH.integrable_of_continuousOn (hf.pow 2)
  have hig2 : Integrable (fun t ↦ g t ^ 2) H := hH.integrable_of_continuousOn (hg.pow 2)
  have hifg : Integrable (fun t ↦ f t * g t) H := hH.integrable_of_continuousOn (hf.mul hg)
  set P := ∫ t, f t ^ 2 ∂H; set Q := ∫ t, f t * g t ∂H; set R := ∫ t, g t ^ 2 ∂H
  have hquad : ∀ a b : ℝ, 0 ≤ a ^ 2 * P - 2 * a * b * Q + b ^ 2 * R := fun a b ↦ by
    have hnn : 0 ≤ ∫ t, (a * f t - b * g t) ^ 2 ∂H := integral_nonneg fun _ ↦ sq_nonneg _
    have hsub : Integrable (fun t ↦ a ^ 2 * f t ^ 2 - 2 * a * b * (f t * g t)) H :=
      (hif2.const_mul _).sub (hifg.const_mul _)
    rw [integral_congr_ae (ae_of_all _ fun t ↦ (by ring :
        (a * f t - b * g t) ^ 2 = (a ^ 2 * f t ^ 2 - 2 * a * b * (f t * g t)) + b ^ 2 * g t ^ 2)),
      integral_add hsub (hig2.const_mul (b ^ 2)),
      integral_sub (hif2.const_mul (a ^ 2)) (hifg.const_mul (2 * a * b)),
      integral_const_mul, integral_const_mul, integral_const_mul] at hnn; exact hnn
  have hP : 0 ≤ P := integral_nonneg fun _ ↦ sq_nonneg _; rcases hP.eq_or_lt with hP0 | hPpos
  · have hQ0 : Q = 0 := by_contra fun hQne ↦ by
      have h1 := hquad ((R + 1) / (2 * Q)) 1; rw [← hP0] at h1
      have : 2 * ((R + 1) / (2 * Q)) * 1 * Q = R + 1 := by field_simp
      linarith
    rw [hQ0, ← hP0]; norm_num
  · have := hquad Q P; nlinarith

private theorem sub_ofReal_ne_zero {s : ℂ} (hs : s.im ≠ 0) (t : ℝ) : s - (t : ℂ) ≠ 0 :=
  fun h ↦ hs (by simpa using congrArg Complex.im h)

private theorem normSq_sub_ofReal_pos {s : ℂ} (hs : s.im ≠ 0) (t : ℝ) :
    0 < Complex.normSq (s - (t : ℂ)) := Complex.normSq_pos.mpr (sub_ofReal_ne_zero hs t)

private theorem im_sq_le_normSq_sub_ofReal (s : ℂ) (t : ℝ) :
    s.im ^ 2 ≤ Complex.normSq (s - (t : ℂ)) := by
  simp only [Complex.normSq_apply, sub_re, sub_im, ofReal_re, ofReal_im, sub_zero, ← sq]
  linarith [sq_nonneg (s.re - t)]

private theorem abs_im_le_norm_sub_ofReal (s : ℂ) (t : ℝ) : |s.im| ≤ ‖s - (t : ℂ)‖ := by
  simpa using Complex.abs_im_le_norm (s - (t : ℂ))

private noncomputable def silversteinA (c : ℝ) (H : Measure ℝ) (s : ℂ) : ℝ :=
  c * ∫ t : ℝ, t ^ 2 / Complex.normSq (s - (t : ℂ)) ∂H

private noncomputable def silversteinPhi (c : ℝ) (H : Measure ℝ) (z s : ℂ) : ℂ :=
  z - (c : ℂ) * ∫ t : ℝ, (t : ℂ) * s / (s - (t : ℂ)) ∂H

private theorem silversteinA_nonneg {c : ℝ} (hc : 0 ≤ c) (H : Measure ℝ) (s : ℂ) :
    0 ≤ silversteinA c H s :=
  mul_nonneg hc (integral_nonneg fun t ↦ div_nonneg (sq_nonneg t) (Complex.normSq_nonneg _))

private theorem continuous_sub_ofReal_inv {s : ℂ} (hs : s.im ≠ 0) :
    Continuous (fun t : ℝ ↦ (s - (t : ℂ))⁻¹) :=
  Continuous.inv₀ (continuous_const.sub Complex.continuous_ofReal) (sub_ofReal_ne_zero hs)

private theorem integrable_sq_div_normSq {H : Measure ℝ} (hH : IsCompactNonnegProbMeasure H)
    {s : ℂ} (hs : s.im ≠ 0) :
    Integrable (fun t : ℝ ↦ t ^ 2 / Complex.normSq (s - (t : ℂ))) H := by
  have hcont : Continuous (fun t : ℝ ↦ t ^ 2 * (Complex.normSq (s - (t : ℂ)))⁻¹) :=
    (continuous_pow 2).mul <| Continuous.inv₀ (Complex.continuous_normSq.comp
      (continuous_const.sub Complex.continuous_ofReal)) fun t ↦ (normSq_sub_ofReal_pos hs t).ne'
  simpa only [div_eq_mul_inv] using hH.integrable_of_continuousOn hcont.continuousOn

private theorem silversteinA_le {c : ℝ} (hc : 0 ≤ c) {H : Measure ℝ}
    (hH : IsCompactNonnegProbMeasure H) {s : ℂ} (hs : 0 < s.im) :
    silversteinA c H s ≤ c * upperSupportEdge H ^ 2 / s.im ^ 2 := by
  have := hH.isProbabilityMeasure
  have hle : ∫ t : ℝ, t ^ 2 / Complex.normSq (s - (t : ℂ)) ∂H ≤
      upperSupportEdge H ^ 2 / s.im ^ 2 := by
    simpa [probReal_univ] using integral_mono_ae (integrable_sq_div_normSq hH hs.ne')
      (integrable_const (upperSupportEdge H ^ 2 / s.im ^ 2)) <|
      hH.ae_mem_Icc_upperSupportEdge.mono fun t ht ↦
        div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ ht.1 ht.2 2) (sq_pos_of_pos hs)
          (im_sq_le_normSq_sub_ofReal s t)
  rw [silversteinA, mul_div_assoc]; exact mul_le_mul_of_nonneg_left hle hc

private theorem integrable_silversteinKernel {H : Measure ℝ} (hH : IsCompactNonnegProbMeasure H)
    {s : ℂ} (hs : s.im ≠ 0) :
    Integrable (fun t : ℝ ↦ (t : ℂ) * s / (s - (t : ℂ))) H := by
  have hcont : Continuous (fun t : ℝ ↦ (t : ℂ) * s * (s - (t : ℂ))⁻¹) :=
    (Complex.continuous_ofReal.mul continuous_const).mul (continuous_sub_ofReal_inv hs)
  simpa only [div_eq_mul_inv] using hH.integrable_of_continuousOn hcont.continuousOn

private theorem norm_integral_silversteinKernel_le {H : Measure ℝ}
    (hH : IsCompactNonnegProbMeasure H) {y : ℝ} {s : ℂ} (hy : 0 < y) (hs : y ≤ s.im) :
    ‖∫ t : ℝ, (t : ℂ) * s / (s - (t : ℂ)) ∂H‖ ≤
      upperSupportEdge H + upperSupportEdge H ^ 2 / y := by
  have := hH.isProbabilityMeasure; have hspos := hy.trans_le hs
  refine (norm_integral_le_of_norm_le_const ?_).trans_eq (by rw [probReal_univ, mul_one])
  filter_upwards [hH.ae_mem_Icc_upperSupportEdge] with t ht
  rw [show (t : ℂ) * s / (s - (t : ℂ)) = (t : ℂ) + (t : ℂ) ^ 2 / (s - (t : ℂ)) by
    field_simp [sub_ofReal_ne_zero hspos.ne' t]; ring]
  have hden : y ≤ ‖s - (t : ℂ)‖ := hs.trans <| by
    have := abs_im_le_norm_sub_ofReal s t; rwa [abs_of_pos hspos] at this
  refine (norm_add_le _ _).trans ?_
  rw [norm_real, norm_div, norm_pow, norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
  exact add_le_add ht.2 (div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ ht.1 ht.2 2) hy hden)

private theorem im_silversteinPhi (c : ℝ) {H : Measure ℝ} (hH : IsCompactNonnegProbMeasure H)
    (z : ℂ) {s : ℂ} (hs : s.im ≠ 0) :
    (silversteinPhi c H z s).im = z.im + s.im * silversteinA c H s := by
  have hswap : (∫ t : ℝ, (t : ℂ) * s / (s - (t : ℂ)) ∂H).im =
      ∫ t : ℝ, ((t : ℂ) * s / (s - (t : ℂ))).im ∂H := by
    simpa using (Complex.imCLM.integral_comp_comm (integrable_silversteinKernel hH hs)).symm
  have hpt : (fun t : ℝ ↦ ((t : ℂ) * s / (s - (t : ℂ))).im) =
      fun t : ℝ ↦ -(s.im * (t ^ 2 / Complex.normSq (s - (t : ℂ)))) := by
    ext t; simp only [div_im, mul_re, mul_im, ofReal_re, ofReal_im, sub_re, sub_im, zero_mul,
      sub_zero, add_zero]; ring
  rw [silversteinPhi, sub_im, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, hswap, hpt,
    integral_neg, integral_const_mul, silversteinA]; ring

private theorem re_silversteinPhi (c : ℝ) {H : Measure ℝ} (hH : IsCompactNonnegProbMeasure H)
    (z : ℂ) {s : ℂ} (hs : s.im ≠ 0) :
    (silversteinPhi c H z s).re =
      z.re - c * ∫ t : ℝ, ((t : ℂ) * s / (s - (t : ℂ))).re ∂H := by
  have hswap : (∫ t : ℝ, (t : ℂ) * s / (s - (t : ℂ)) ∂H).re =
      ∫ t : ℝ, ((t : ℂ) * s / (s - (t : ℂ))).re ∂H := by
    simpa using (Complex.reCLM.integral_comp_comm (integrable_silversteinKernel hH hs)).symm
  rw [silversteinPhi, sub_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, hswap]

private theorem re_mul_one_sub_silversteinA_le {c : ℝ} (hc : 0 ≤ c) {H : Measure ℝ}
    (hH : IsCompactNonnegProbMeasure H) {z s : ℂ} (hs : s.im ≠ 0)
    (hfix : silversteinPhi c H z s = s) :
    s.re * (1 - silversteinA c H s) ≤ z.re := by
  have hre := congrArg Complex.re hfix; rw [re_silversteinPhi c hH z hs] at hre
  have hle : -(s.re * ∫ t : ℝ, t ^ 2 / Complex.normSq (s - (t : ℂ)) ∂H) ≤
      ∫ t : ℝ, ((t : ℂ) * s / (s - (t : ℂ))).re ∂H := by
    rw [← integral_const_mul, ← integral_neg]
    refine integral_mono_ae ((integrable_sq_div_normSq hH hs).const_mul _).neg
      (integrable_silversteinKernel hH hs).re <|
      hH.ae_mem_Icc_upperSupportEdge.mono fun t ht ↦ ?_
    dsimp only
    rw [show ((t : ℂ) * s / (s - (t : ℂ))).re =
        Complex.normSq s * (t / Complex.normSq (s - (t : ℂ))) -
          s.re * (t ^ 2 / Complex.normSq (s - (t : ℂ))) by
      simp only [div_re, mul_re, mul_im, ofReal_re, ofReal_im, sub_re, sub_im, zero_mul,
        sub_zero, add_zero, Complex.normSq_apply]; ring]
    linarith [mul_nonneg (Complex.normSq_nonneg s)
      (div_nonneg ht.1 (Complex.normSq_nonneg (s - (t : ℂ))))]
  rw [silversteinA]; nlinarith [mul_le_mul_of_nonneg_left hle hc]

private theorem silversteinPhi_sub_silversteinPhi (c : ℝ) {H : Measure ℝ}
    (hH : IsCompactNonnegProbMeasure H) (z₁ z₂ : ℂ) {s₁ s₂ : ℂ} (hs₁ : s₁.im ≠ 0)
    (hs₂ : s₂.im ≠ 0) :
    silversteinPhi c H z₁ s₁ - silversteinPhi c H z₂ s₂ =
      (z₁ - z₂) + (c : ℂ) * (s₁ - s₂) *
        ∫ t : ℝ, (t : ℂ) ^ 2 / ((s₁ - (t : ℂ)) * (s₂ - (t : ℂ))) ∂H := by
  have hdiff : ∫ t : ℝ, (t : ℂ) * s₁ / (s₁ - (t : ℂ)) ∂H -
      ∫ t : ℝ, (t : ℂ) * s₂ / (s₂ - (t : ℂ)) ∂H = -(s₁ - s₂) *
        ∫ t : ℝ, (t : ℂ) ^ 2 / ((s₁ - (t : ℂ)) * (s₂ - (t : ℂ))) ∂H := by
    rw [← integral_sub (integrable_silversteinKernel hH hs₁)
      (integrable_silversteinKernel hH hs₂), ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    field_simp [sub_ofReal_ne_zero hs₁ t, sub_ofReal_ne_zero hs₂ t]; ring
  rw [silversteinPhi, silversteinPhi]; linear_combination -(c : ℂ) * hdiff

private theorem normSq_mul_integral_div_mul_le {c : ℝ} (hc : 0 ≤ c) {H : Measure ℝ}
    (hH : IsCompactNonnegProbMeasure H) {s₁ s₂ : ℂ} (hs₁ : s₁.im ≠ 0)
    (hs₂ : s₂.im ≠ 0) :
    Complex.normSq ((c : ℂ) * ∫ t : ℝ, (t : ℂ) ^ 2 /
        ((s₁ - (t : ℂ)) * (s₂ - (t : ℂ))) ∂H) ≤
      silversteinA c H s₁ * silversteinA c H s₂ := by
  let f : ℝ → ℝ := fun t ↦ |t| / ‖s₁ - (t : ℂ)‖
  let g : ℝ → ℝ := fun t ↦ |t| / ‖s₂ - (t : ℂ)‖
  have hcont : ∀ s : ℂ, s.im ≠ 0 → Continuous (fun t : ℝ ↦ |t| / ‖s - (t : ℂ)‖) :=
    fun s hs ↦ continuous_abs.div (continuous_norm.comp
      (continuous_const.sub Complex.continuous_ofReal))
      fun t ↦ norm_ne_zero_iff.mpr (sub_ofReal_ne_zero hs t)
  have hnorm_le :
      ‖∫ t : ℝ, (t : ℂ) ^ 2 / ((s₁ - (t : ℂ)) * (s₂ - (t : ℂ))) ∂H‖ ≤ ∫ t : ℝ, f t * g t ∂H :=
    (norm_integral_le_integral_norm _).trans_eq <| integral_congr_ae <| ae_of_all _ fun t ↦ by
      simp only [f, g, norm_div, norm_pow, norm_mul, norm_real, Real.norm_eq_abs]; ring
  have hcs := integral_mul_sq_le_mul_integral_sq hH (hcont s₁ hs₁).continuousOn
    (hcont s₂ hs₂).continuousOn
  have hsq : ∀ s : ℂ, (fun t : ℝ ↦ (|t| / ‖s - (t : ℂ)‖) ^ 2) =
      fun t : ℝ ↦ t ^ 2 / Complex.normSq (s - (t : ℂ)) := fun s ↦
    funext fun t ↦ by simp only [div_pow, sq_abs, Complex.normSq_eq_norm_sq]
  rw [hsq s₁, hsq s₂] at hcs
  rw [Complex.normSq_eq_norm_sq, norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg hc, mul_pow,
    silversteinA, silversteinA]
  refine (mul_le_mul_of_nonneg_left
    ((pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2).trans hcs) (sq_nonneg c)).trans_eq (by ring)

private theorem normSq_silversteinPhi_sub_le {c : ℝ} (hc : 0 ≤ c) {H : Measure ℝ}
    (hH : IsCompactNonnegProbMeasure H) (z : ℂ) {s₁ s₂ : ℂ} (hs₁ : s₁.im ≠ 0)
    (hs₂ : s₂.im ≠ 0) :
    Complex.normSq (silversteinPhi c H z s₁ - silversteinPhi c H z s₂) ≤
      Complex.normSq (s₁ - s₂) * silversteinA c H s₁ * silversteinA c H s₂ := by
  rw [silversteinPhi_sub_silversteinPhi c hH z z hs₁ hs₂, sub_self, zero_add,
    mul_assoc, mul_left_comm (c : ℂ), map_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (normSq_mul_integral_div_mul_le hc hH hs₁ hs₂)
    (Complex.normSq_nonneg _)

private theorem exists_silverstein_fixedPoint {c : ℝ} (hc : 0 ≤ c) {H : Measure ℝ}
    (hH : IsCompactNonnegProbMeasure H) {z : ℂ} (hz : 0 < z.im) :
    ∃ s : ℂ, 0 < s.im ∧ silversteinPhi c H z s = s := by
  let M : ℝ := c * upperSupportEdge H ^ 2 / z.im; have hM : 0 ≤ M := by positivity
  let κ : ℝ := M / (z.im + M)
  have hκ0 : 0 ≤ κ := div_nonneg hM (by linarith)
  have hκ1 : κ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  let B : ℝ := ‖z‖ + c * (upperSupportEdge H + upperSupportEdge H ^ 2 / z.im)
  have hB_ge : ‖z‖ ≤ B := by
    have := hH.upperSupportEdge_nonneg; dsimp only [B]; linarith [show 0 ≤ c *
      (upperSupportEdge H + upperSupportEdge H ^ 2 / z.im) by positivity]
  have hB_pos : 0 < B := hz.trans_le <| (by
    have := Complex.abs_im_le_norm z; rwa [abs_of_pos hz] at this : z.im ≤ ‖z‖).trans hB_ge
  let s : ℕ → ℂ := Nat.rec z (fun _ w ↦ silversteinPhi c H z w)
  have hs_im : ∀ n, z.im ≤ (s n).im := fun n ↦ by
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      change z.im ≤ (silversteinPhi c H z (s n)).im
      rw [im_silversteinPhi c hH z (hz.trans_le ih).ne']
      linarith [mul_nonneg (hz.trans_le ih).le (silversteinA_nonneg hc H (s n))]
  have hs_pos : ∀ n, 0 < (s n).im := fun n ↦ hz.trans_le (hs_im n)
  have hs_im_le : ∀ n, (s n).im ≤ B := fun n ↦
    (le_abs_self _).trans <| (Complex.abs_im_le_norm _).trans <| match n with
      | 0 => hB_ge
      | n + 1 => (norm_sub_le _ _).trans <| by
          rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg hc]; dsimp only [B]
          gcongr; exact norm_integral_silversteinKernel_le hH hz (hs_im n)
  let ρ (w₁ w₂ : ℂ) : ℝ := Complex.normSq (w₁ - w₂) / (w₁.im * w₂.im)
  have hratio : ∀ w : ℂ, z.im ≤ w.im →
      w.im * silversteinA c H w / (silversteinPhi c H z w).im ≤ κ := fun w hw ↦ by
    have hwpos := hz.trans_le hw
    have hA_le : w.im * silversteinA c H w ≤ M :=
      (mul_le_mul_of_nonneg_left (silversteinA_le hc hH hwpos) hwpos.le).trans <|
        (by field_simp [hwpos.ne'] : w.im * (c * upperSupportEdge H ^ 2 / w.im ^ 2) =
          c * upperSupportEdge H ^ 2 / w.im).trans_le
          (div_le_div_of_nonneg_left (mul_nonneg hc (sq_nonneg _)) hz hw)
    have hA_nn := mul_nonneg hwpos.le (silversteinA_nonneg hc H w)
    rw [im_silversteinPhi c hH z hwpos.ne', div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have hstep : ∀ n, ρ (s (n + 1)) (s n) ≤ (κ ^ 2) ^ n * ρ (s 1) (s 0) := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      set a := s (n + 1); set b := s n; set d := s (n + 2)
      have h1 : 0 < a.im := hs_pos (n + 1)
      have h2 : 0 < b.im := hs_pos n
      have h3 : 0 < d.im := hs_pos (n + 2)
      have hρ_nn := div_nonneg (Complex.normSq_nonneg (a - b)) (mul_pos h1 h2).le
      have hr2_nn := div_nonneg (mul_nonneg h2.le (silversteinA_nonneg hc H b)) h1.le
      have hcon : ρ d a ≤ κ ^ 2 * ρ a b := by
        dsimp only [ρ]
        refine (div_le_div_of_nonneg_right
          (normSq_silversteinPhi_sub_le hc hH z h1.ne' h2.ne') (mul_pos h3 h1).le).trans <|
          (show _ = (Complex.normSq (a - b) / (a.im * b.im)) *
              (a.im * silversteinA c H a / d.im) * (b.im * silversteinA c H b / a.im) by
            field_simp [h1.ne', h2.ne', h3.ne']).trans_le <|
          (mul_le_mul (mul_le_mul_of_nonneg_left (hratio a (hs_im (n + 1))) hρ_nn)
            (hratio b (hs_im n)) hr2_nn (mul_nonneg hρ_nn hκ0)).trans_eq (by ring)
      exact hcon.trans <| (mul_le_mul_of_nonneg_left ih (sq_nonneg κ)).trans_eq
        (by rw [pow_succ']; ring)
  have hcauchy : CauchySeq s := by
    refine SeminormedAddCommGroup.cauchySeq_of_le_geometric (C := B * Real.sqrt (ρ (s 1) (s 0)))
      hκ1 fun n ↦ ?_
    have hρ0 := div_nonneg (Complex.normSq_nonneg (s 1 - s 0)) (mul_pos (hs_pos 1) (hs_pos 0)).le
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [norm_sub_rev, ← Complex.normSq_eq_norm_sq,
      show Complex.normSq (s (n + 1) - s n) = (s (n + 1)).im * (s n).im * ρ (s (n + 1)) (s n) by
        dsimp only [ρ]; field_simp [(hs_pos (n + 1)).ne', (hs_pos n).ne'],
      mul_pow, mul_pow, Real.sq_sqrt hρ0]
    have him_prod : (s (n + 1)).im * (s n).im ≤ B ^ 2 := by
      rw [sq]; exact mul_le_mul (hs_im_le (n + 1)) (hs_im_le n) (hs_pos n).le hB_pos.le
    exact (mul_le_mul him_prod (hstep n)
      (div_nonneg (Complex.normSq_nonneg _) (mul_pos (hs_pos (n + 1)) (hs_pos n)).le)
      (sq_nonneg B)).trans_eq (by rw [← pow_mul, mul_comm 2 n, pow_mul]; ring)
  obtain ⟨sStar, hsStar⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hsStar_im : z.im ≤ sStar.im :=
    ge_of_tendsto (Complex.continuous_im.continuousAt.tendsto.comp hsStar)
      (Eventually.of_forall hs_im)
  have hsStar_pos : 0 < sStar.im := hz.trans_le hsStar_im
  have hphi_tend : Tendsto (fun n ↦ silversteinPhi c H z (s n)) atTop
      (𝓝 (silversteinPhi c H z sStar)) := by
    let L : ℝ := c * upperSupportEdge H ^ 2 / z.im ^ 2 + 1; have hL : 0 < L := by positivity
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (g := fun n ↦ L * ‖s n - sStar‖)
      (fun n ↦ ?_) (by simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hsStar).const_mul L)
    have hA_bound : ∀ w : ℂ, z.im ≤ w.im → silversteinA c H w ≤ L := fun w hw ↦
      (silversteinA_le hc hH (hz.trans_le hw)).trans <|
        (div_le_div_of_nonneg_left (mul_nonneg hc (sq_nonneg _)) (sq_pos_of_pos hz)
          (pow_le_pow_left₀ hz.le hw 2)).trans (by dsimp only [L]; linarith)
    have hns := normSq_silversteinPhi_sub_le hc hH z (hs_pos n).ne' hsStar_pos.ne'
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [← Complex.normSq_eq_norm_sq, mul_pow, ← Complex.normSq_eq_norm_sq]
    have hprod : silversteinA c H (s n) * silversteinA c H sStar ≤ L ^ 2 := by
      rw [sq]; exact mul_le_mul (hA_bound _ (hs_im n)) (hA_bound _ hsStar_im)
        (silversteinA_nonneg hc H _) hL.le
    have := Complex.normSq_nonneg (s n - sStar); nlinarith
  exact ⟨sStar, hsStar_pos,
    tendsto_nhds_unique hphi_tend ((tendsto_add_atTop_iff_nat 1).mpr hsStar)⟩

private theorem fixedPoint_m_iff_s {c : ℝ} {H : Measure ℝ} {z m : ℂ} (hm : 0 < m.im) :
    -m⁻¹ = z - (c : ℂ) * ∫ t : ℝ, (t : ℂ) / (1 + (t : ℂ) * m) ∂H ↔
      silversteinPhi c H z (-m⁻¹) = -m⁻¹ := by
  have hm0 := ne_zero_of_im_pos hm; set s := -m⁻¹; have hsim := im_neg_inv_pos hm
  have hpt : (fun t : ℝ ↦ (t : ℂ) / (1 + (t : ℂ) * m)) =
      fun t : ℝ ↦ (t : ℂ) * s / (s - (t : ℂ)) := by
    ext t; have hst := sub_ofReal_ne_zero hsim.ne' t
    have h1tm : 1 + (t : ℂ) * m ≠ 0 := by
      rw [show 1 + (t : ℂ) * m = (s - (t : ℂ)) * (-m) by dsimp only [s]; field_simp [hm0]; ring]
      exact mul_ne_zero hst (neg_ne_zero.mpr hm0)
    have hsm : s * m = -1 := by dsimp only [s]; field_simp [hm0]
    rw [div_eq_div_iff h1tm hst]; linear_combination -(t : ℂ) ^ 2 * hsm
  rw [silversteinPhi, hpt, eq_comm]

private theorem exists_companionStieltjes {c : ℝ} (hc : 0 ≤ c) {H : Measure ℝ}
    (hH : IsCompactNonnegProbMeasure H) {z : ℂ} (hz : 0 < z.im) :
    ∃ m : ℂ, 0 < m.im ∧
      -m⁻¹ = z - (c : ℂ) * ∫ t : ℝ, (t : ℂ) / (1 + (t : ℂ) * m) ∂H := by
  obtain ⟨s, hs, hfix⟩ := exists_silverstein_fixedPoint hc hH hz
  have hm := im_neg_inv_pos hs; refine ⟨-s⁻¹, hm, (fixedPoint_m_iff_s hm).mpr ?_⟩
  simpa [inv_neg, neg_neg, inv_inv] using hfix

/-- Unique upper-half-plane solution `m(z)` (`Im m(z) > 0`) of the Silverstein fixed-point equation
`-(m(z))⁻¹ = z - c ∫ t / (1 + t m(z)) dH(t)` for `0 ≤ c`, `IsCompactNonnegProbMeasure H`, and
`0 < z.im` (`0` outside that domain). -/
noncomputable def generalizedCompanionMPStieltjes (c : ℝ) (H : Measure ℝ) (z : ℂ) : ℂ := by
  classical
  exact if h : 0 ≤ c ∧ IsCompactNonnegProbMeasure H ∧ 0 < z.im then
    Classical.choose (exists_companionStieltjes h.1 h.2.1 h.2.2)
  else 0

/-- Off-domain default `0` for `generalizedCompanionMPStieltjes`. -/
theorem generalizedCompanionMPStieltjes_of_not {c : ℝ} {H : Measure ℝ} {z : ℂ}
    (h : ¬ (0 ≤ c ∧ IsCompactNonnegProbMeasure H ∧ 0 < z.im)) :
    generalizedCompanionMPStieltjes c H z = 0 := by
  classical
  simp only [generalizedCompanionMPStieltjes, h, ↓reduceDIte]

/-- For `0 ≤ c`, `IsCompactNonnegProbMeasure H`, and `0 < z.im`,
`0 < (generalizedCompanionMPStieltjes c H z).im`. -/
theorem im_generalizedCompanionMPStieltjes_pos {c : ℝ} {H : Measure ℝ} {z : ℂ} (hc : 0 ≤ c)
    (hH : IsCompactNonnegProbMeasure H) (hz : 0 < z.im) :
    0 < (generalizedCompanionMPStieltjes c H z).im := by
  classical
  have h : 0 ≤ c ∧ IsCompactNonnegProbMeasure H ∧ 0 < z.im := ⟨hc, hH, hz⟩
  simp only [generalizedCompanionMPStieltjes, h]
  exact (Classical.choose_spec (exists_companionStieltjes h.1 h.2.1 h.2.2)).1

/-- **Silverstein fixed-point equation**: for `0 ≤ c`, `IsCompactNonnegProbMeasure H`, and
`0 < z.im`, `-(m(z))⁻¹ = z - c ∫ t / (1 + t m(z)) dH(t)`. -/
theorem neg_inv_generalizedCompanionMPStieltjes_eq {c : ℝ} {H : Measure ℝ} {z : ℂ}
    (hc : 0 ≤ c) (hH : IsCompactNonnegProbMeasure H) (hz : 0 < z.im) :
    -(generalizedCompanionMPStieltjes c H z)⁻¹ =
      z - (c : ℂ) * ∫ t : ℝ,
        (t : ℂ) / (1 + (t : ℂ) * generalizedCompanionMPStieltjes c H z) ∂H := by
  classical
  have h : 0 ≤ c ∧ IsCompactNonnegProbMeasure H ∧ 0 < z.im := ⟨hc, hH, hz⟩
  simp only [generalizedCompanionMPStieltjes, h]
  exact (Classical.choose_spec (exists_companionStieltjes h.1 h.2.1 h.2.2)).2

/-- **Uniqueness of the Silverstein solution on `ℂ⁺`**. -/
theorem eq_generalizedCompanionMPStieltjes_of_fixedPoint {c : ℝ} {H : Measure ℝ} {z m : ℂ}
    (hc : 0 ≤ c) (hH : IsCompactNonnegProbMeasure H) (hz : 0 < z.im) (hm : 0 < m.im)
    (hfix : -m⁻¹ = z - (c : ℂ) * ∫ t : ℝ, (t : ℂ) / (1 + (t : ℂ) * m) ∂H) :
    m = generalizedCompanionMPStieltjes c H z := by
  set m₂ := generalizedCompanionMPStieltjes c H z
  have hm₂ := im_generalizedCompanionMPStieltjes_pos hc hH hz; set s₁ := -m⁻¹; set s₂ := -m₂⁻¹
  have hs₁ := im_neg_inv_pos hm; have hs₂ := im_neg_inv_pos hm₂
  have hf₁ := (fixedPoint_m_iff_s hm).mp hfix
  have hf₂ := (fixedPoint_m_iff_s hm₂).mp (neg_inv_generalizedCompanionMPStieltjes_eq hc hH hz)
  have hA₁ : silversteinA c H s₁ < 1 := by
    have := congrArg Complex.im hf₁; rw [im_silversteinPhi c hH z hs₁.ne'] at this; nlinarith
  have hA₂ : silversteinA c H s₂ < 1 := by
    have := congrArg Complex.im hf₂; rw [im_silversteinPhi c hH z hs₂.ne'] at this; nlinarith
  have hprod : silversteinA c H s₁ * silversteinA c H s₂ < 1 := by
    have := silversteinA_nonneg hc H s₁; have := silversteinA_nonneg hc H s₂; nlinarith
  have hns := normSq_silversteinPhi_sub_le hc hH z hs₁.ne' hs₂.ne'
  rw [hf₁, hf₂, mul_assoc] at hns
  have h0 : Complex.normSq (s₁ - s₂) = 0 := by_contra fun hne ↦ by
    have := lt_of_le_of_ne (Complex.normSq_nonneg _) (Ne.symm hne); nlinarith
  exact inv_inj.mp (neg_inj.mp (sub_eq_zero.mp (Complex.normSq_eq_zero.mp h0)))

private theorem silversteinS_spec {c : ℝ} {H : Measure ℝ} {z : ℂ} (hc : 0 ≤ c)
    (hH : IsCompactNonnegProbMeasure H) (hz : 0 < z.im) :
    let s := -(generalizedCompanionMPStieltjes c H z)⁻¹
    0 < s.im ∧ z.im ≤ s.im ∧ silversteinPhi c H z s = s ∧ silversteinA c H s < 1 := by
  set m := generalizedCompanionMPStieltjes c H z
  have hm := im_generalizedCompanionMPStieltjes_pos hc hH hz
  set s := -m⁻¹; have hs := im_neg_inv_pos hm
  have hfix := (fixedPoint_m_iff_s hm).mp (neg_inv_generalizedCompanionMPStieltjes_eq hc hH hz)
  have him := congrArg Complex.im hfix; rw [im_silversteinPhi c hH z hs.ne'] at him
  exact ⟨hs, by linarith [mul_nonneg hs.le (silversteinA_nonneg hc H s)], hfix, by nlinarith⟩

/-- **Holomorphicity of the Silverstein solution** on the open upper half-plane. -/
theorem differentiableOn_generalizedCompanionMPStieltjes {c : ℝ} {H : Measure ℝ} (hc : 0 ≤ c)
    (hH : IsCompactNonnegProbMeasure H) :
    DifferentiableOn ℂ (generalizedCompanionMPStieltjes c H)
      UpperHalfPlane.upperHalfPlaneSet := by
  intro z₀ hz₀; have hz₀_pos : 0 < z₀.im := hz₀
  let s : ℂ → ℂ := fun z ↦ -(generalizedCompanionMPStieltjes c H z)⁻¹
  obtain ⟨hs₀, _, hfix₀, hA₀⟩ := silversteinS_spec hc hH hz₀_pos
  let J : ℂ → ℂ := fun z ↦
    (c : ℂ) * ∫ t : ℝ, (t : ℂ) ^ 2 / ((s z - (t : ℂ)) * (s z₀ - (t : ℂ))) ∂H
  have hJ_bound : ∀ z : ℂ, 0 < z.im → ‖J z‖ ≤ Real.sqrt (silversteinA c H (s z₀)) :=
    fun z hz ↦ by
      obtain ⟨hsz, _, _, hAz⟩ := silversteinS_spec hc hH hz
      refine Real.le_sqrt_of_sq_le ?_; rw [← Complex.normSq_eq_norm_sq]
      exact (normSq_mul_integral_div_mul_le hc hH hsz.ne' hs₀.ne').trans
        (by nlinarith [silversteinA_nonneg hc H (s z₀)])
  have hsqrt_lt : Real.sqrt (silversteinA c H (s z₀)) < 1 :=
    (Real.sqrt_lt' zero_lt_one).mpr (by simpa using hA₀)
  have hJ_eq : ∀ z : ℂ, 0 < z.im → (1 - J z) * (s z - s z₀) = z - z₀ := fun z hz ↦ by
    obtain ⟨hsz, _, hfixz, _⟩ := silversteinS_spec hc hH hz
    have hsub := silversteinPhi_sub_silversteinPhi c hH z z₀ hsz.ne' hs₀.ne'
    rw [hfixz, hfix₀] at hsub; dsimp only [s, J]; linear_combination hsub
  have hs_cont : ContinuousAt s z₀ := by
    rw [Metric.continuousAt_iff]; intro ε hε
    let δ₀ := 1 - Real.sqrt (silversteinA c H (s z₀))
    have hδ₀ : 0 < δ₀ := sub_pos.mpr hsqrt_lt
    refine ⟨min z₀.im (ε * δ₀), lt_min hz₀_pos (mul_pos hε hδ₀), fun z hz ↦ ?_⟩
    have hdist : ‖z - z₀‖ < min z₀.im (ε * δ₀) := by simpa [dist_eq_norm] using hz
    have hz_im : 0 < z.im := by
      have h1 : |z.im - z₀.im| < z₀.im :=
        ((by simp : |z.im - z₀.im| = |(z - z₀).im|).trans_le
          (Complex.abs_im_le_norm _)).trans_lt (hdist.trans_le (min_le_left _ _))
      linarith [(abs_lt.mp h1).1]
    have h1J : δ₀ ≤ ‖1 - J z‖ := by
      have := norm_sub_norm_le (1 : ℂ) (J z); rw [norm_one] at this; linarith [hJ_bound z hz_im]
    have hmul := congrArg norm (hJ_eq z hz_im); rw [norm_mul] at hmul
    have hlt := hdist.trans_le (min_le_right _ _); rw [dist_eq_norm]
    have := (mul_le_mul_of_nonneg_right h1J (norm_nonneg (s z - s z₀))).trans_eq hmul; nlinarith
  have hJ_tend : Tendsto J (𝓝 z₀) (𝓝 (J z₀)) := by
    have := hH.isProbabilityMeasure; refine Tendsto.const_mul (c : ℂ) ?_
    have hball : ∀ᶠ z in 𝓝 z₀, z₀.im / 2 < z.im :=
      (isOpen_lt continuous_const Complex.continuous_im).mem_nhds (show z₀.im / 2 < z₀.im by
        linarith)
    refine tendsto_integral_filter_of_dominated_convergence
      (fun _ : ℝ ↦ upperSupportEdge H ^ 2 / ((z₀.im / 2) * (s z₀).im)) ?_ ?_
      (integrable_const _) ?_
    · filter_upwards [hball] with z hz
      obtain ⟨hsz, _, _, _⟩ := silversteinS_spec hc hH ((half_pos hz₀_pos).trans hz)
      have hcont : Continuous (fun t : ℝ ↦
          (t : ℂ) ^ 2 * ((s z₀ - (t : ℂ))⁻¹ * (s z - (t : ℂ))⁻¹)) :=
        (Complex.continuous_ofReal.pow 2).mul
          ((continuous_sub_ofReal_inv hs₀.ne').mul (continuous_sub_ofReal_inv hsz.ne'))
      simpa only [div_eq_mul_inv, mul_inv_rev] using hcont.aestronglyMeasurable
    · filter_upwards [hball] with z hz
      obtain ⟨hsz, hle_im, _, _⟩ := silversteinS_spec hc hH ((half_pos hz₀_pos).trans hz)
      filter_upwards [hH.ae_mem_Icc_upperSupportEdge] with t ht
      have h1 : z₀.im / 2 ≤ ‖s z - (t : ℂ)‖ := by
        have := abs_im_le_norm_sub_ofReal (s z) t; rw [abs_of_pos hsz] at this; linarith
      have h2 : (s z₀).im ≤ ‖s z₀ - (t : ℂ)‖ := by
        have := abs_im_le_norm_sub_ofReal (s z₀) t; rwa [abs_of_pos hs₀] at this
      simp only [norm_div, norm_pow, norm_mul, norm_real, Real.norm_eq_abs, sq_abs]
      exact div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ ht.1 ht.2 2)
        (mul_pos (half_pos hz₀_pos) hs₀)
        (mul_le_mul h1 h2 hs₀.le ((half_pos hz₀_pos).le.trans h1))
    · exact ae_of_all _ fun t ↦ tendsto_const_nhds.div
        ((hs_cont.tendsto.sub tendsto_const_nhds).mul tendsto_const_nhds)
        (mul_ne_zero (sub_ofReal_ne_zero hs₀.ne' t) (sub_ofReal_ne_zero hs₀.ne' t))
  have h1J_ne : ∀ z : ℂ, 0 < z.im → 1 - J z ≠ 0 := fun z hz h ↦ by
    have hnorm := (hJ_bound z hz).trans_lt hsqrt_lt
    rw [show J z = 1 by linear_combination -h, norm_one] at hnorm; exact lt_irrefl _ hnorm
  have hs_deriv : HasDerivAt s (1 - J z₀)⁻¹ z₀ := by
    rw [hasDerivAt_iff_tendsto_slope]
    refine (((tendsto_const_nhds.sub hJ_tend).inv₀ (h1J_ne z₀ hz₀_pos)).mono_left
      nhdsWithin_le_nhds).congr' ?_
    filter_upwards [nhdsWithin_le_nhds (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hz₀),
      self_mem_nhdsWithin] with z hz hne
    rw [slope_def_field]; have hsub := hJ_eq z hz
    field_simp [h1J_ne z hz, sub_ne_zero.mpr hne]; linear_combination -hsub
  exact (((hs_deriv.inv (ne_zero_of_im_pos hs₀)).neg).congr_of_eventuallyEq
    (Eventually.of_forall fun z ↦ by simp [s])).differentiableAt.differentiableWithinAt

/-- **Vertical asymptotic at infinity**: `-i y m(i y) → 1` as `y → ∞`. -/
theorem tendsto_neg_I_mul_generalizedCompanionMPStieltjes_atTop {c : ℝ} {H : Measure ℝ}
    (hc : 0 ≤ c) (hH : IsCompactNonnegProbMeasure H) :
    Tendsto (fun y : ℝ ↦ -((y : ℂ) * I) * generalizedCompanionMPStieltjes c H ((y : ℂ) * I))
      atTop (𝓝 1) := by
  let s : ℝ → ℂ := fun y ↦ -(generalizedCompanionMPStieltjes c H ((y : ℂ) * I))⁻¹
  have hdiv_tend : Tendsto (fun y : ℝ ↦ s y / ((y : ℂ) * I)) atTop (𝓝 1) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (g := fun y : ℝ ↦ c * (upperSupportEdge H + upperSupportEdge H ^ 2 / y) / y) ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
      have hz : 0 < ((y : ℂ) * I).im := by simpa using hy
      obtain ⟨_, hyle, hfix, _⟩ := silversteinS_spec hc hH hz
      have hsub : s y / ((y : ℂ) * I) - 1 =
          -((c : ℂ) * ∫ t : ℝ, (t : ℂ) * s y / (s y - (t : ℂ)) ∂H) /
            ((y : ℂ) * I) := by
        rw [div_sub_one (mul_ne_zero (ofReal_ne_zero.mpr hy.ne') I_ne_zero)]; congr 1
        dsimp only [silversteinPhi] at hfix; linear_combination -hfix
      have hint := norm_integral_silversteinKernel_le hH hy
        (le_trans (by simp : y ≤ ((y : ℂ) * I).im) hyle)
      rw [hsub, norm_div, norm_neg, norm_mul, norm_mul, norm_real, norm_real, norm_I, mul_one,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hc, abs_of_pos hy]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hint hc) hy.le
    · simpa [div_eq_mul_inv] using
        (((tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_inv_atTop_zero)).const_mul c).mul
          tendsto_inv_atTop_zero)
  refine (by simpa using hdiv_tend.inv₀ one_ne_zero :
      Tendsto (fun y : ℝ ↦ (s y / ((y : ℂ) * I))⁻¹) atTop (𝓝 1)).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with y _
  simp only [s, inv_div, div_neg, div_inv_eq_mul, neg_mul]

private theorem im_companionStieltjes_eq_div {c : ℝ} {H : Measure ℝ} (hc : 0 ≤ c)
    (hH : IsCompactNonnegProbMeasure H) {u η : ℝ} (hη : 0 < η) :
    let z : ℂ := (u : ℂ) + (η : ℂ) * I
    let s := -(generalizedCompanionMPStieltjes c H z)⁻¹
    (generalizedCompanionMPStieltjes c H z).im =
      η / (Complex.normSq s * (1 - silversteinA c H s)) := by
  dsimp only; set z : ℂ := (u : ℂ) + (η : ℂ) * I
  have hz : 0 < z.im := by simpa [z] using hη
  set m := generalizedCompanionMPStieltjes c H z; set s := -m⁻¹
  obtain ⟨hs, _, hfix, hA⟩ := silversteinS_spec hc hH hz
  have him_eq : s.im * (1 - silversteinA c H s) = η := by
    have := congrArg Complex.im hfix; rw [im_silversteinPhi c hH z hs.ne'] at this
    simp only [z, add_im, ofReal_im, mul_im, ofReal_re, I_re, mul_zero, I_im, mul_one, zero_add,
      add_zero] at this; linarith
  have hm_eq : m.im = s.im / Complex.normSq s := by rw [show m = -s⁻¹ by simp [s], im_neg_inv]
  rw [hm_eq, ← him_eq, mul_div_mul_right _ _ (sub_pos.mpr hA).ne']

/-- **Left-axis support estimate**: for `u < 0` and `0 < η`, `Im m(u + i η) ≤ η / u ^ 2`. -/
theorem im_generalizedCompanionMPStieltjes_le_of_re_neg {c : ℝ} {H : Measure ℝ} (hc : 0 ≤ c)
    (hH : IsCompactNonnegProbMeasure H) {u η : ℝ} (hu : u < 0) (hη : 0 < η) :
    (generalizedCompanionMPStieltjes c H ((u : ℂ) + (η : ℂ) * I)).im ≤ η / u ^ 2 := by
  set z : ℂ := (u : ℂ) + (η : ℂ) * I; have hz : 0 < z.im := by simpa [z] using hη
  set s := -(generalizedCompanionMPStieltjes c H z)⁻¹
  obtain ⟨hs, _, hfix, hA⟩ := silversteinS_spec hc hH hz
  have hA_nn := silversteinA_nonneg hc H s
  have hre_le : s.re * (1 - silversteinA c H s) ≤ u := by
    have := re_mul_one_sub_silversteinA_le hc hH hs.ne' hfix
    rwa [show z.re = u by simp [z]] at this
  have hre2 : s.re ^ 2 ≤ Complex.normSq s := by
    simp only [Complex.normSq_apply, ← sq]; linarith [sq_nonneg s.im]
  have hu2_le : u ^ 2 ≤ Complex.normSq s * (1 - silversteinA c H s) :=
    (show u ^ 2 ≤ s.re ^ 2 * (1 - silversteinA c H s) ^ 2 by nlinarith).trans
      (mul_le_mul hre2 (by nlinarith) (sq_nonneg _) (Complex.normSq_nonneg s))
  rw [im_companionStieltjes_eq_div hc hH hη]
  exact div_le_div_of_nonneg_left hη.le (sq_pos_of_neg hu) hu2_le

private theorem sre_ge_of_threshold_lt_one {c : ℝ} {H : Measure ℝ} (hc : 0 ≤ c)
    (hH : IsCompactNonnegProbMeasure H) {x₀ u η : ℝ} (hx₀ : upperSupportEdge H < x₀)
    (hJ : c * ∫ t : ℝ, (t / (x₀ - t)) ^ 2 ∂H < 1)
    (hu : x₀ * (1 + c * ∫ t : ℝ, t / (x₀ - t) ∂H) ≤ u) (hη : 0 < η) :
    x₀ ≤ (-(generalizedCompanionMPStieltjes c H ((u : ℂ) + (η : ℂ) * I))⁻¹).re := by
  set z : ℂ := (u : ℂ) + (η : ℂ) * I; have hz : 0 < z.im := by simpa [z] using hη
  set s := -(generalizedCompanionMPStieltjes c H z)⁻¹
  obtain ⟨hs, _, hfix, hA⟩ := silversteinS_spec hc hH hz; by_contra hlt; push Not at hlt
  have hxt_ne : ∀ t ∈ Icc 0 (upperSupportEdge H), x₀ - t ≠ 0 :=
    fun t ht ↦ sub_ne_zero.mpr (ht.2.trans_lt hx₀).ne'
  let f (t : ℝ) : ℝ := t / (x₀ - t); let g (t : ℝ) : ℝ := t / ‖s - (t : ℂ)‖
  have hf : ContinuousOn f (Icc 0 (upperSupportEdge H)) :=
    continuousOn_id.div (continuousOn_const.sub continuousOn_id) hxt_ne
  have hg : ContinuousOn g (Icc 0 (upperSupportEdge H)) :=
    (continuous_id.div (continuous_norm.comp (continuous_const.sub Complex.continuous_ofReal))
      fun t ↦ norm_ne_zero_iff.mpr (sub_ofReal_ne_zero hs.ne' t)).continuousOn
  have hden_cont : ContinuousOn (fun t : ℝ ↦ (x₀ - t) * Complex.normSq (s - (t : ℂ)))
      (Icc 0 (upperSupportEdge H)) := (continuousOn_const.sub continuousOn_id).mul
    (Complex.continuous_normSq.comp (continuous_const.sub Complex.continuous_ofReal)).continuousOn
  have hden_ne : ∀ t ∈ Icc 0 (upperSupportEdge H),
      (x₀ - t) * Complex.normSq (s - (t : ℂ)) ≠ 0 :=
    fun t ht ↦ mul_ne_zero (hxt_ne t ht) (normSq_sub_ofReal_pos hs.ne' t).ne'
  have hi1 : Integrable
      (fun t : ℝ ↦ t ^ 2 * (s.re - t) / ((x₀ - t) * Complex.normSq (s - (t : ℂ)))) H :=
    hH.integrable_of_continuousOn <|
      ((continuousOn_pow 2).mul (continuousOn_const.sub continuousOn_id)).div hden_cont hden_ne
  have hi2 : Integrable (fun t : ℝ ↦ t ^ 2 / ((x₀ - t) * Complex.normSq (s - (t : ℂ)))) H :=
    hH.integrable_of_continuousOn <| (continuousOn_pow 2).div hden_cont hden_ne
  have hdiff : x₀ * (1 + c * ∫ t : ℝ, t / (x₀ - t) ∂H) - u =
      (x₀ - s.re) * (1 - c * ∫ t : ℝ,
        t ^ 2 * (s.re - t) / ((x₀ - t) * Complex.normSq (s - (t : ℂ))) ∂H) +
      c * s.im ^ 2 * ∫ t : ℝ, t ^ 2 / ((x₀ - t) * Complex.normSq (s - (t : ℂ))) ∂H := by
    have hu_eq : u = s.re + c * ∫ t : ℝ, ((t : ℂ) * s / (s - (t : ℂ))).re ∂H := by
      have := congrArg Complex.re hfix; rw [re_silversteinPhi c hH z hs.ne'] at this
      simp only [z, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, zero_mul,
        sub_zero, add_zero] at this; linarith
    have hi_f : Integrable (fun t : ℝ ↦ x₀ * (t / (x₀ - t))) H :=
      (hH.integrable_of_continuousOn hf).const_mul x₀
    have hi_k : Integrable (fun t : ℝ ↦ ((t : ℂ) * s / (s - (t : ℂ))).re) H :=
      (integrable_silversteinKernel hH hs.ne').re
    have hsub_int : x₀ * ∫ t : ℝ, t / (x₀ - t) ∂H -
        ∫ t : ℝ, ((t : ℂ) * s / (s - (t : ℂ))).re ∂H =
        -(x₀ - s.re) *
          ∫ t : ℝ, t ^ 2 * (s.re - t) / ((x₀ - t) * Complex.normSq (s - (t : ℂ))) ∂H +
        s.im ^ 2 * ∫ t : ℝ, t ^ 2 / ((x₀ - t) * Complex.normSq (s - (t : ℂ))) ∂H := by
      rw [← integral_const_mul, ← integral_sub hi_f hi_k, ← integral_const_mul,
        ← integral_const_mul, ← integral_add (hi1.const_mul (-(x₀ - s.re))) (hi2.const_mul _)]
      refine integral_congr_ae (hH.ae_mem_Icc_upperSupportEdge.mono fun t ht ↦ ?_); dsimp only
      have hne2 : Complex.normSq (s - (t : ℂ)) ≠ 0 := (normSq_sub_ofReal_pos hs.ne' t).ne'
      have hns : Complex.normSq (s - (t : ℂ)) = (s.re - t) ^ 2 + s.im ^ 2 := by
        simp only [Complex.normSq_apply, sub_re, sub_im, ofReal_re, ofReal_im, sub_zero, ← sq]
      simp only [div_re, mul_re, mul_im, ofReal_re, ofReal_im, sub_re, sub_im, zero_mul,
        sub_zero, add_zero]
      field_simp [hxt_ne t ht, hne2]; linear_combination t * x₀ * hns
    linear_combination c * hsub_int - hu_eq
  have hcs := integral_mul_sq_le_mul_integral_sq hH hf hg
  rw [show (fun t : ℝ ↦ g t ^ 2) = fun t : ℝ ↦ t ^ 2 / Complex.normSq (s - (t : ℂ)) from
    funext fun t ↦ by simp only [g, div_pow, Complex.normSq_eq_norm_sq]] at hcs
  have hfg_lt : c * ∫ t, f t * g t ∂H < 1 := by
    have hfg_nn : 0 ≤ c * ∫ t, f t * g t ∂H := mul_nonneg hc <| integral_nonneg_of_ae <|
      hH.ae_mem_Icc_upperSupportEdge.mono fun t ht ↦ mul_nonneg
        (div_nonneg ht.1 (sub_pos.mpr (ht.2.trans_lt hx₀)).le) (div_nonneg ht.1 (norm_nonneg _))
    have h1 : (c * ∫ t, f t * g t ∂H) ^ 2 ≤
        (c * ∫ t, (t / (x₀ - t)) ^ 2 ∂H) * silversteinA c H s := by
      rw [mul_pow, silversteinA]
      exact (mul_le_mul_of_nonneg_left hcs (sq_nonneg c)).trans_eq (by ring)
    have := mul_nonneg hc (integral_nonneg (μ := H) fun t ↦ sq_nonneg (t / (x₀ - t)))
    have := silversteinA_nonneg hc H s; nlinarith
  have hdom : c * ∫ t : ℝ, t ^ 2 * (s.re - t) /
      ((x₀ - t) * Complex.normSq (s - (t : ℂ))) ∂H ≤ c * ∫ t, f t * g t ∂H := by
    refine mul_le_mul_of_nonneg_left
      (integral_mono_ae hi1 (hH.integrable_of_continuousOn (hf.mul hg)) ?_) hc
    filter_upwards [hH.ae_mem_Icc_upperSupportEdge] with t ht
    have hxt := sub_pos.mpr (ht.2.trans_lt hx₀)
    have hnp := norm_pos_iff.mpr (sub_ofReal_ne_zero hs.ne' t)
    have hre_le : s.re - t ≤ ‖s - (t : ℂ)‖ :=
      (le_abs_self _).trans (by simpa using Complex.abs_re_le_norm (s - (t : ℂ)))
    simp only [f, g, Complex.normSq_eq_norm_sq]
    rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hxt (sq_pos_of_pos hnp)) (mul_pos hxt hnp)]
    linarith [mul_le_mul_of_nonneg_left hre_le
      (show (0 : ℝ) ≤ t ^ 2 * ((x₀ - t) * ‖s - (t : ℂ)‖) by positivity)]
  have hterm2_nn : 0 ≤ c * s.im ^ 2 *
      ∫ t : ℝ, t ^ 2 / ((x₀ - t) * Complex.normSq (s - (t : ℂ))) ∂H :=
    mul_nonneg (mul_nonneg hc (sq_nonneg _)) <| integral_nonneg_of_ae <|
      hH.ae_mem_Icc_upperSupportEdge.mono fun t ht ↦ div_nonneg (sq_nonneg _)
        (mul_nonneg (sub_pos.mpr (ht.2.trans_lt hx₀)).le (Complex.normSq_nonneg _))
  nlinarith

/-- **Right-edge support estimate**: for `x₀ > u_H`, `J(x₀) = c ∫ (t / (x₀ - t))² dH < 1`,
`u ≥ x₀ (1 + c ∫ t / (x₀ - t) dH)`, `0 < η`: `Im m(u + i η) ≤ η / ((1 - J(x₀)) x₀²)`. -/
theorem im_generalizedCompanionMPStieltjes_le_of_threshold_lt_one {c : ℝ} {H : Measure ℝ}
    (hc : 0 ≤ c) (hH : IsCompactNonnegProbMeasure H) {x₀ u η : ℝ}
    (hx₀ : upperSupportEdge H < x₀)
    (hJ : c * ∫ t : ℝ, (t / (x₀ - t)) ^ 2 ∂H < 1)
    (hu : x₀ * (1 + c * ∫ t : ℝ, t / (x₀ - t) ∂H) ≤ u) (hη : 0 < η) :
    (generalizedCompanionMPStieltjes c H ((u : ℂ) + (η : ℂ) * I)).im ≤
      η / ((1 - c * ∫ t : ℝ, (t / (x₀ - t)) ^ 2 ∂H) * x₀ ^ 2) := by
  have hx₀_pos := hH.upperSupportEdge_nonneg.trans_lt hx₀
  set z : ℂ := (u : ℂ) + (η : ℂ) * I; have hz : 0 < z.im := by simpa [z] using hη
  set s := -(generalizedCompanionMPStieltjes c H z)⁻¹
  obtain ⟨hs, _, _, _⟩ := silversteinS_spec hc hH hz
  have hsre_ge := sre_ge_of_threshold_lt_one hc hH hx₀ hJ hu hη
  have hA_le_J : silversteinA c H s ≤ c * ∫ t : ℝ, (t / (x₀ - t)) ^ 2 ∂H := by
    refine mul_le_mul_of_nonneg_left
      (integral_mono_ae (integrable_sq_div_normSq hH hs.ne') ?_ ?_) hc
    · exact hH.integrable_of_continuousOn <|
        (continuousOn_id.div (continuousOn_const.sub continuousOn_id) fun t ht ↦
          sub_ne_zero.mpr (ht.2.trans_lt hx₀).ne').pow 2
    · filter_upwards [hH.ae_mem_Icc_upperSupportEdge] with t ht
      have hxt := sub_pos.mpr (ht.2.trans_lt hx₀)
      have hle_ns : (x₀ - t) ^ 2 ≤ Complex.normSq (s - (t : ℂ)) := by
        simp only [Complex.normSq_apply, sub_re, sub_im, ofReal_re, ofReal_im, sub_zero, ← sq]
        linarith [pow_le_pow_left₀ hxt.le (by linarith : x₀ - t ≤ s.re - t) 2, sq_nonneg s.im]
      rw [div_pow]; exact div_le_div_of_nonneg_left (sq_nonneg t) (sq_pos_of_pos hxt) hle_ns
  have hns_ge : x₀ ^ 2 ≤ Complex.normSq s := by
    simp only [Complex.normSq_apply, ← sq]
    linarith [pow_le_pow_left₀ hx₀_pos.le hsre_ge 2, sq_nonneg s.im]
  rw [im_companionStieltjes_eq_div hc hH hη]
  refine div_le_div_of_nonneg_left hη.le (mul_pos (sub_pos.mpr hJ) (sq_pos_of_pos hx₀_pos)) ?_
  rw [mul_comm]
  exact mul_le_mul hns_ge (by linarith) (sub_pos.mpr hJ).le (Complex.normSq_nonneg s)

end SilversteinFixedPoint

section CompanionAndGeneralizedMP

private theorem lintegral_one_add_sq_eq_one {F : ℂ → ℂ} {rho : Measure ℝ} [IsFiniteMeasure rho]
    (hre_lim : Tendsto (fun y : ℝ ↦ y * (F ((y : ℂ) * I)).im) atTop (𝓝 1))
    (hFy_im : ∀ {y : ℝ}, 0 < y →
      (F ((y : ℂ) * I)).im = ∫ x : ℝ, y * (1 + x ^ 2) / (x ^ 2 + y ^ 2) ∂rho) :
    ∫⁻ x, ENNReal.ofReal (1 + x ^ 2) ∂rho = 1 := by
  let g (n : ℕ) (x : ℝ) : ℝ := (n : ℝ) ^ 2 * (1 + x ^ 2) / (x ^ 2 + (n : ℝ) ^ 2)
  have hg_mono : Monotone fun n x ↦ ENNReal.ofReal (g n x) := fun m n hmn x ↦ by
    refine ENNReal.ofReal_le_ofReal ?_; dsimp only [g]
    rcases eq_or_ne m 0 with rfl | hm0
    · simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        zero_mul, zero_div]; positivity
    · have hm : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
      have hn : (0 : ℝ) < n := hm.trans_le (Nat.cast_le.mpr hmn)
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hsq : (m : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := pow_le_pow_left₀ hm.le (Nat.cast_le.mpr hmn) 2
      have : 0 ≤ ((n : ℝ) ^ 2 - (m : ℝ) ^ 2) * x ^ 2 * (1 + x ^ 2) :=
        mul_nonneg (mul_nonneg (sub_nonneg.mpr hsq) (sq_nonneg x)) (by positivity)
      nlinarith
  have hg_iSup : ∀ x : ℝ, ⨆ n : ℕ, ENNReal.ofReal (g n x) = ENNReal.ofReal (1 + x ^ 2) :=
    fun x ↦ by
      have hinv : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ 2) atTop (𝓝 0) := by
        simpa using (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).pow 2
      have h1 := tendsto_const_nhds (x := 1 + x ^ 2) |>.div
        ((tendsto_const_nhds.mul hinv).add tendsto_const_nhds) (by norm_num : x ^ 2 * 0 + 1 ≠ 0)
      rw [mul_zero, zero_add, div_one] at h1
      refine tendsto_nhds_unique (tendsto_atTop_iSup fun m n h ↦ hg_mono h x)
        (ENNReal.continuous_ofReal.continuousAt.tendsto.comp <| h1.congr' ?_)
      filter_upwards [eventually_ge_atTop 1] with n hn
      dsimp only [g, Pi.div_apply]; field_simp [Nat.cast_ne_zero.mpr (by omega : n ≠ 0)]
  rw [show (fun x : ℝ ↦ ENNReal.ofReal (1 + x ^ 2)) =
      fun x : ℝ ↦ ⨆ n : ℕ, ENNReal.ofReal (g n x) from funext fun x ↦ (hg_iSup x).symm,
    lintegral_iSup (fun n ↦ by dsimp only [g]; fun_prop) hg_mono]
  refine tendsto_nhds_unique (tendsto_atTop_iSup fun m n h ↦ lintegral_mono (hg_mono h)) ?_
  have h1 := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    (hre_lim.comp tendsto_natCast_atTop_atTop)
  rw [ENNReal.ofReal_one] at h1; refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hz : ((n : ℂ) * I) ∈ UpperHalfPlane.upperHalfPlaneSet := by
    simpa [UpperHalfPlane.upperHalfPlaneSet] using hn_pos
  have hint_g : Integrable (g n) rho :=
    ((TauCeti.integrable_nevanlinnaKernel hz rho).im.const_mul (n : ℝ)).congr <| ae_of_all _
      fun x ↦ by
        dsimp only; rw [RCLike.im_eq_complex_im, TauCeti.nevanlinnaKernel_im]
        simp only [g, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_zero, mul_one,
          Complex.normSq_apply, sub_re, sub_im, mul_re, sub_zero, zero_sub, natCast_re, natCast_im]
        ring
  rw [← ofReal_integral_eq_lintegral_ofReal hint_g
    (ae_of_all _ fun x ↦ by dsimp only [g]; positivity)]
  dsimp only [Function.comp_apply]; congr 1; rw [hFy_im hn_pos, ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun _ ↦ by dsimp only [g]; ring)

/-- **Pick-to-probability-measure representation**: a function holomorphic on `ℂ⁺` with nonnegative
imaginary part and `-i y F(i y) → 1` (`y → ∞`) is the resolvent transform of a unique Borel
probability measure on `ℝ`. -/
theorem existsUnique_isProbabilityMeasure_resolventTransform_eq {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F UpperHalfPlane.upperHalfPlaneSet)
    (him : ∀ z : ℂ, 0 < z.im → 0 ≤ (F z).im)
    (hasymp : Tendsto (fun y : ℝ ↦ -((y : ℂ) * I) * F ((y : ℂ) * I)) atTop (𝓝 1)) :
    ∃! μ : Measure ℝ, IsProbabilityMeasure μ ∧
      ∀ z : ℂ, 0 < z.im → resolventTransform μ z = F z := by
  obtain ⟨rho, b, hrho, hb, hrep⟩ :=
    TauCeti.exists_isFiniteMeasure_eq_nevanlinnaKernel_add hF (fun z hz ↦ him z hz)
  have hre_lim : Tendsto (fun y : ℝ ↦ y * (F ((y : ℂ) * I)).im) atTop (𝓝 1) :=
    ((Complex.continuous_re.continuousAt.tendsto).comp hasymp).congr fun y ↦ by
      simp [Function.comp_apply]
  have hFy_im : ∀ {y : ℝ}, 0 < y →
      (F ((y : ℂ) * I)).im = b * y + ∫ x : ℝ, y * (1 + x ^ 2) / (x ^ 2 + y ^ 2) ∂rho := by
    intro y hy
    have hz : (y : ℂ) * I ∈ UpperHalfPlane.upperHalfPlaneSet := by
      simpa [UpperHalfPlane.upperHalfPlaneSet] using hy
    have hswap : (∫ x, TauCeti.nevanlinnaKernel ((y : ℂ) * I) x ∂rho).im =
        ∫ x, (TauCeti.nevanlinnaKernel ((y : ℂ) * I) x).im ∂rho := by
      simpa using (Complex.imCLM.integral_comp_comm
        (TauCeti.integrable_nevanlinnaKernel hz rho)).symm
    rw [hrep ((y : ℂ) * I) hz]
    simp only [add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_zero, mul_one, zero_mul,
      add_zero, hswap]
    congr 1; refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only; rw [TauCeti.nevanlinnaKernel_im]
    simp only [mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_zero, mul_one,
      Complex.normSq_apply, sub_re, sub_im, mul_re, sub_zero, zero_sub]; ring
  have hb0 : b = 0 := by
    have hble : b ≤ 0 := ge_of_tendsto
        (by simpa using hre_lim.mul (tendsto_inv_atTop_zero.pow 2) :
          Tendsto (fun y : ℝ ↦ y * (F ((y : ℂ) * I)).im * y⁻¹ ^ 2) atTop (𝓝 0)) <| by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
      have hint_nn : 0 ≤ ∫ x : ℝ, y * (1 + x ^ 2) / (x ^ 2 + y ^ 2) ∂rho :=
        integral_nonneg fun x ↦ div_nonneg (mul_nonneg hy.le (by positivity)) (by positivity)
      have h1 : b * y ^ 2 ≤ y * (F ((y : ℂ) * I)).im := by rw [hFy_im hy]; nlinarith
      exact (by field_simp [hy.ne'] : b = b * y ^ 2 * y⁻¹ ^ 2).trans_le (by gcongr)
    linarith
  have hlint_one := lintegral_one_add_sq_eq_one hre_lim fun {y} hy ↦ by
    have := hFy_im hy; rwa [hb0, zero_mul, zero_add] at this
  let μ : Measure ℝ := rho.withDensity (fun x : ℝ ↦ ENNReal.ofReal (1 + x ^ 2))
  have hμ_prob : IsProbabilityMeasure μ :=
    ⟨by rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, hlint_one]⟩
  have hint_x : Integrable (fun x : ℝ ↦ (x : ℂ)) rho := by
    have hint_w : Integrable (fun x : ℝ ↦ 1 + x ^ 2) rho :=
      ⟨(by fun_prop : Continuous fun x : ℝ ↦ 1 + x ^ 2).aestronglyMeasurable, by
        rw [HasFiniteIntegral,
          lintegral_congr fun x ↦ Real.eNorm_eq_ofReal (by positivity : (0 : ℝ) ≤ 1 + x ^ 2),
          hlint_one]; exact ENNReal.one_lt_top⟩
    refine hint_w.mono' Complex.continuous_ofReal.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith [sq_nonneg (x - 1), sq_nonneg (x + 1)]
  have hres_diff : ∀ z : ℂ, 0 < z.im →
      F z - resolventTransform μ z = ((F I).re : ℂ) - ∫ x : ℝ, (x : ℂ) ∂rho := fun z hz ↦ by
    have hz_mem : z ∈ UpperHalfPlane.upperHalfPlaneSet := hz
    have hwd : resolventTransform μ z =
        ∫ x : ℝ, (1 + x ^ 2) • resolvent (R := ℝ) z x ∂rho := by
      rw [resolventTransform_apply]
      exact (integral_withDensity_eq_integral_toReal_smul (μ := rho)
        (f := fun x : ℝ ↦ ENNReal.ofReal (1 + x ^ 2)) (by fun_prop)
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) (resolvent (R := ℝ) z)).trans
        (integral_congr_ae (ae_of_all _ fun x ↦ by
          dsimp only; rw [ENNReal.toReal_ofReal (by positivity)]))
    have hpt : ∫ x : ℝ, TauCeti.nevanlinnaKernel z x ∂rho + ∫ x : ℝ, (x : ℂ) ∂rho =
        resolventTransform μ z := by
      rw [hwd, ← integral_add (TauCeti.integrable_nevanlinnaKernel hz_mem rho) hint_x]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_); dsimp only
      have hxz : (x : ℂ) - z ≠ 0 :=
        fun h ↦ hz.ne' (by simpa using (congrArg Complex.im h).symm)
      rw [TauCeti.nevanlinnaKernel_def, real_smul, resolvent, Ring.inverse_eq_inv',
        Complex.coe_algebraMap]; push_cast; field_simp [hxz]; ring
    rw [hrep z hz_mem, hb0, ofReal_zero, zero_mul, zero_add]; linear_combination hpt
  have hc0 : ((F I).re : ℂ) - ∫ x : ℝ, (x : ℂ) ∂rho = 0 := by
    have hF0 : Tendsto (fun y : ℝ ↦ F ((y : ℂ) * I)) atTop (𝓝 0) := by
      have hinv : Tendsto (fun y : ℝ ↦ (-((y : ℂ) * I))⁻¹) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]; refine tendsto_inv_atTop_zero.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy; simp [abs_of_pos hy]
      have hmul := hinv.mul hasymp; rw [zero_mul] at hmul; refine hmul.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
      exact inv_mul_cancel_left₀ (neg_ne_zero.mpr
        (mul_ne_zero (ofReal_ne_zero.mpr hy.ne') I_ne_zero)) _
    have hR0 : Tendsto (fun y : ℝ ↦ resolventTransform μ ((y : ℂ) * I)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (g := fun y : ℝ ↦ y⁻¹) ?_ tendsto_inv_atTop_zero
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
      simpa [abs_of_pos hy, probReal_univ] using MeasureTheory.norm_resolventTransform_le
        (μ := μ) (z := (y : ℂ) * I) (by simpa using hy.ne')
    have hdiff0 := hF0.sub hR0; rw [sub_zero] at hdiff0
    exact tendsto_nhds_unique (tendsto_const_nhds.congr' (by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
      exact (hres_diff _ (by simpa using hy)).symm)) hdiff0
  refine ⟨μ, ⟨hμ_prob, fun z hz ↦ ?_⟩, fun ν ⟨_, hν_eq⟩ ↦ ?_⟩
  · have := hres_diff z hz; rw [hc0] at this; linear_combination -this
  · exact Measure.ext_of_resolventTransform fun z hz ↦ by
      rw [hν_eq z hz]; have := hres_diff z hz; rw [hc0] at this; linear_combination this

private theorem existsUnique_companionMPMeasure {c : ℝ} (hc : 0 ≤ c) {H : Measure ℝ}
    (hH : IsCompactNonnegProbMeasure H) :
    ∃! μ : Measure ℝ, IsProbabilityMeasure μ ∧
      ∀ z : ℂ, 0 < z.im → resolventTransform μ z = generalizedCompanionMPStieltjes c H z :=
  existsUnique_isProbabilityMeasure_resolventTransform_eq
    (differentiableOn_generalizedCompanionMPStieltjes hc hH)
    (fun _ hz ↦ (im_generalizedCompanionMPStieltjes_pos hc hH hz).le)
    (tendsto_neg_I_mul_generalizedCompanionMPStieltjes_atTop hc hH)

/-- Companion generalized Marchenko–Pastur probability measure whose resolvent transform on `ℂ⁺` is
`generalizedCompanionMPStieltjes c H` (`0` off `0 ≤ c ∧ IsCompactNonnegProbMeasure H`). -/
noncomputable def generalizedCompanionMPMeasure (c : ℝ) (H : Measure ℝ) : Measure ℝ := by
  classical
  exact if h : 0 ≤ c ∧ IsCompactNonnegProbMeasure H then
    Classical.choose (existsUnique_companionMPMeasure h.1 h.2)
  else 0

/-- Outside `0 ≤ c ∧ IsCompactNonnegProbMeasure H`, `generalizedCompanionMPMeasure c H = 0`. -/
theorem generalizedCompanionMPMeasure_of_not {c : ℝ} {H : Measure ℝ}
    (h : ¬ (0 ≤ c ∧ IsCompactNonnegProbMeasure H)) :
    generalizedCompanionMPMeasure c H = 0 := by
  classical
  simp only [generalizedCompanionMPMeasure, h, ↓reduceDIte]

/-- For `0 ≤ c` and `IsCompactNonnegProbMeasure H`, `generalizedCompanionMPMeasure c H` is a
probability measure. -/
theorem isProbabilityMeasure_generalizedCompanionMPMeasure {c : ℝ} {H : Measure ℝ}
    (hc : 0 ≤ c) (hH : IsCompactNonnegProbMeasure H) :
    IsProbabilityMeasure (generalizedCompanionMPMeasure c H) := by
  classical
  have h : 0 ≤ c ∧ IsCompactNonnegProbMeasure H := ⟨hc, hH⟩
  simp only [generalizedCompanionMPMeasure, h]
  exact (Classical.choose_spec (existsUnique_companionMPMeasure h.1 h.2)).1.1

/-- On `ℂ⁺`, the resolvent transform of `generalizedCompanionMPMeasure c H` is
`generalizedCompanionMPStieltjes c H`. -/
theorem resolventTransform_generalizedCompanionMPMeasure {c : ℝ} {H : Measure ℝ} (hc : 0 ≤ c)
    (hH : IsCompactNonnegProbMeasure H) {z : ℂ} (hz : 0 < z.im) :
    resolventTransform (generalizedCompanionMPMeasure c H) z =
      generalizedCompanionMPStieltjes c H z := by
  classical
  have h : 0 ≤ c ∧ IsCompactNonnegProbMeasure H := ⟨hc, hH⟩
  simp only [generalizedCompanionMPMeasure, h]
  exact (Classical.choose_spec (existsUnique_companionMPMeasure h.1 h.2)).1.2 z hz

/-- Support containment for the companion law under the Silverstein threshold condition. -/
theorem support_generalizedCompanionMPMeasure_subset_of_threshold_lt_one {c : ℝ} {H : Measure ℝ}
    (hc : 0 ≤ c) (hH : IsCompactNonnegProbMeasure H) {x₀ : ℝ}
    (hx₀ : upperSupportEdge H < x₀) (hJ : c * ∫ t : ℝ, (t / (x₀ - t)) ^ 2 ∂H < 1) :
    (generalizedCompanionMPMeasure c H).support ⊆
      Icc 0 (x₀ * (1 + c * ∫ t : ℝ, t / (x₀ - t) ∂H)) := by
  have := isProbabilityMeasure_generalizedCompanionMPMeasure hc hH
  refine support_subset_Icc_of_measure_Ioo_eq_zero (fun a b hab hb0 ↦ ?_) (fun a b ha hab ↦ ?_)
  · refine measure_Ioo_eq_zero_of_im_resolventTransform_le_mul hab
      ⟨(b ^ 2)⁻¹, inv_pos.mpr (sq_pos_of_neg hb0), fun η hη u hu ↦ ?_⟩
    have hz : 0 < ((u : ℂ) + (η : ℂ) * I).im := by simpa using hη.1
    rw [resolventTransform_generalizedCompanionMPMeasure hc hH hz,
      abs_of_pos (im_generalizedCompanionMPStieltjes_pos hc hH hz)]
    exact (im_generalizedCompanionMPStieltjes_le_of_re_neg hc hH (hu.2.trans_lt hb0) hη.1).trans <|
      (div_le_div_of_nonneg_left hη.1.le (sq_pos_of_neg hb0) (by nlinarith [hu.2])).trans_eq
        (by ring)
  · refine measure_Ioo_eq_zero_of_im_resolventTransform_le_mul hab
      ⟨((1 - c * ∫ t : ℝ, (t / (x₀ - t)) ^ 2 ∂H) * x₀ ^ 2)⁻¹,
        inv_pos.mpr (mul_pos (sub_pos.mpr hJ) (sq_pos_of_pos
          (hH.upperSupportEdge_nonneg.trans_lt hx₀))), fun η hη u hu ↦ ?_⟩
    have hz : 0 < ((u : ℂ) + (η : ℂ) * I).im := by simpa using hη.1
    rw [resolventTransform_generalizedCompanionMPMeasure hc hH hz,
      abs_of_pos (im_generalizedCompanionMPStieltjes_pos hc hH hz), inv_mul_eq_div]
    exact im_generalizedCompanionMPStieltjes_le_of_threshold_lt_one hc hH hx₀ hJ
      (ha.le.trans hu.1) hη.1

private theorem exists_threshold_lt_one {c : ℝ} (hc : 0 ≤ c) {H : Measure ℝ}
    (hH : IsCompactNonnegProbMeasure H) :
    ∃ x₀, upperSupportEdge H < x₀ ∧ c * ∫ t : ℝ, (t / (x₀ - t)) ^ 2 ∂H < 1 := by
  have := hH.isProbabilityMeasure; have hu := hH.upperSupportEdge_nonneg
  let x₀ := upperSupportEdge H + 1 + Real.sqrt c * upperSupportEdge H
  have hx₀ : upperSupportEdge H < x₀ := by
    dsimp only [x₀]; linarith [mul_nonneg (Real.sqrt_nonneg c) hu]
  have hgap : 0 < 1 + Real.sqrt c * upperSupportEdge H := by positivity
  refine ⟨x₀, hx₀, ?_⟩
  have hint : Integrable (fun t : ℝ ↦ (t / (x₀ - t)) ^ 2) H :=
    hH.integrable_of_continuousOn <| (continuousOn_id.div (continuousOn_const.sub continuousOn_id)
      fun t ht ↦ sub_ne_zero.mpr (ht.2.trans_lt hx₀).ne').pow 2
  have hle : ∫ t : ℝ, (t / (x₀ - t)) ^ 2 ∂H ≤
      (upperSupportEdge H / (1 + Real.sqrt c * upperSupportEdge H)) ^ 2 := by
    simpa [probReal_univ] using integral_mono_ae hint (integrable_const _) <|
      hH.ae_mem_Icc_upperSupportEdge.mono fun t ht ↦
        pow_le_pow_left₀ (div_nonneg ht.1 (sub_pos.mpr (ht.2.trans_lt hx₀)).le)
          (div_le_div₀ hu ht.2 hgap (by dsimp only [x₀]; linarith [ht.2])) 2
  rw [div_pow] at hle
  refine ((mul_le_mul_of_nonneg_left hle hc).trans_eq (mul_div_assoc ..).symm).trans_lt <|
    (div_lt_one (sq_pos_of_pos hgap)).mpr ?_
  have hsq : (Real.sqrt c * upperSupportEdge H) ^ 2 = c * upperSupportEdge H ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hc]
  nlinarith [mul_nonneg (Real.sqrt_nonneg c) hu]

/-- `generalizedCompanionMPMeasure c H` satisfies `IsCompactNonnegProbMeasure`. -/
theorem isCompactNonnegProbMeasure_generalizedCompanionMPMeasure {c : ℝ} {H : Measure ℝ}
    (hc : 0 ≤ c) (hH : IsCompactNonnegProbMeasure H) :
    IsCompactNonnegProbMeasure (generalizedCompanionMPMeasure c H) := by
  obtain ⟨x₀, hx₀, hJ⟩ := exists_threshold_lt_one hc hH
  have hsub := support_generalizedCompanionMPMeasure_subset_of_threshold_lt_one hc hH hx₀ hJ
  exact ⟨isProbabilityMeasure_generalizedCompanionMPMeasure hc hH,
    isCompact_Icc.of_isClosed_subset Measure.isClosed_support hsub,
    hsub.trans Icc_subset_Ici_self⟩

/-- **Lower bound on the zero atom of the companion law**:
`1 - c ≤ (generalizedCompanionMPMeasure c H).real {0}`. -/
theorem one_sub_le_generalizedCompanionMPMeasure_real_singleton_zero {c : ℝ} {H : Measure ℝ}
    (hc : 0 ≤ c) (hH : IsCompactNonnegProbMeasure H) :
    1 - c ≤ (generalizedCompanionMPMeasure c H).real {0} := by
  have := isProbabilityMeasure_generalizedCompanionMPMeasure hc hH; have := hH.isProbabilityMeasure
  refine ge_of_tendsto (MeasureTheory.tendsto_mul_im_resolventTransform
    (μ := generalizedCompanionMPMeasure c H) 0) ?_
  filter_upwards [self_mem_nhdsWithin] with η hη
  have hη_pos : 0 < η := hη; set z : ℂ := ((0 : ℝ) : ℂ) + (η : ℂ) * I
  have hz : 0 < z.im := by simpa [z] using hη_pos
  rw [resolventTransform_generalizedCompanionMPMeasure hc hH hz]
  set m := generalizedCompanionMPStieltjes c H z; set s := -m⁻¹
  have hm := im_generalizedCompanionMPStieltjes_pos hc hH hz; have hm0 := ne_zero_of_im_pos hm
  obtain ⟨hs, _, hfix, hA⟩ := silversteinS_spec hc hH hz
  have hsre_le : s.re ≤ 0 := by
    have := re_mul_one_sub_silversteinA_le hc hH hs.ne' hfix
    rw [show z.re = 0 by simp [z]] at this; nlinarith
  have hmre_nn : 0 ≤ m.re := by
    rw [show m = -s⁻¹ by simp [s], neg_re, inv_re]
    exact neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg hsre_le (Complex.normSq_nonneg s))
  have hmul_m : (-1 : ℂ) =
      z * m - (c : ℂ) * ∫ t : ℝ, (t : ℂ) * m / (1 + (t : ℂ) * m) ∂H := by
    have h1 := congrArg (· * m) (neg_inv_generalizedCompanionMPStieltjes_eq hc hH hz)
    rw [neg_mul, inv_mul_cancel₀ hm0, sub_mul, mul_assoc, ← integral_mul_const] at h1
    exact h1.trans (by congr 2; exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring))
  have hint_tm : Integrable (fun t : ℝ ↦ (t : ℂ) * m / (1 + (t : ℂ) * m)) H := by
    refine hH.integrable_of_continuousOn <| Continuous.continuousOn <|
      (Complex.continuous_ofReal.mul continuous_const).div
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)) fun t ht ↦ by
          have h1 : t * m.im = 0 := by simpa using congrArg Complex.im ht
          have h2 : 1 + t * m.re = 0 := by simpa using congrArg Complex.re ht
          rcases mul_eq_zero.mp h1 with rfl | h0 <;> [norm_num at h2; exact hm.ne' h0]
  have hre_eq := congrArg Complex.re hmul_m
  have hswap : (∫ t : ℝ, (t : ℂ) * m / (1 + (t : ℂ) * m) ∂H).re =
      ∫ t : ℝ, ((t : ℂ) * m / (1 + (t : ℂ) * m)).re ∂H := by
    simpa using (Complex.reCLM.integral_comp_comm hint_tm).symm
  rw [neg_re, one_re, sub_re, (by simp [z] : (z * m).re = -(η * m.im)), mul_re, ofReal_re,
    ofReal_im, zero_mul, sub_zero, hswap] at hre_eq
  have hint_le : ∫ t : ℝ, ((t : ℂ) * m / (1 + (t : ℂ) * m)).re ∂H ≤ 1 := by
    simpa [probReal_univ] using integral_mono_ae hint_tm.re (integrable_const (1 : ℝ)) <|
      hH.ae_mem_Icc_upperSupportEdge.mono fun t ht ↦ by
        dsimp only; rw [RCLike.re_eq_complex_re]
        have h1tm : 1 + (t : ℂ) * m ≠ 0 := fun h ↦ by
          have := congrArg Complex.re h; simp at this; nlinarith [ht.1]
        rw [show (t : ℂ) * m / (1 + (t : ℂ) * m) = 1 - (1 + (t : ℂ) * m)⁻¹ by
          field_simp [h1tm]; ring, sub_re, one_re, inv_re]
        have hre1 : 0 ≤ (1 + (t : ℂ) * m).re := by simp; nlinarith [ht.1]
        linarith [div_nonneg hre1 (Complex.normSq_nonneg (1 + (t : ℂ) * m))]
  nlinarith

/-- Generalized Marchenko–Pastur probability measure associated to aspect ratio `0 < c` and
population spectral law `H` (`0` outside `0 < c ∧ IsCompactNonnegProbMeasure H`). -/
noncomputable def generalizedMarchenkoPasturMeasure (c : ℝ) (H : Measure ℝ) : Measure ℝ := by
  classical
  exact if 0 < c ∧ IsCompactNonnegProbMeasure H then
    if 1 ≤ c then
      ENNReal.ofReal (1 - c⁻¹) • Measure.dirac 0 +
        ENNReal.ofReal c⁻¹ • generalizedCompanionMPMeasure c H
    else
      ENNReal.ofReal c⁻¹ • ((generalizedCompanionMPMeasure c H).restrict ({0}ᶜ) +
        ENNReal.ofReal ((generalizedCompanionMPMeasure c H).real {0} - (1 - c)) • Measure.dirac 0)
  else 0

/-- Outside `0 < c ∧ IsCompactNonnegProbMeasure H`,
`generalizedMarchenkoPasturMeasure c H = 0`. -/
theorem generalizedMarchenkoPasturMeasure_of_not {c : ℝ} {H : Measure ℝ}
    (h : ¬ (0 < c ∧ IsCompactNonnegProbMeasure H)) :
    generalizedMarchenkoPasturMeasure c H = 0 := by
  classical
  simp only [generalizedMarchenkoPasturMeasure, h, ↓reduceIte]

/-- For `1 ≤ c`, `generalizedMarchenkoPasturMeasure c H` adds the `(1 - c⁻¹)` origin atom to
`c⁻¹ • generalizedCompanionMPMeasure c H`. -/
theorem generalizedMarchenkoPasturMeasure_of_one_le {c : ℝ} {H : Measure ℝ}
    (hc1 : 1 ≤ c) (hH : IsCompactNonnegProbMeasure H) :
    generalizedMarchenkoPasturMeasure c H = ENNReal.ofReal (1 - c⁻¹) • Measure.dirac 0 +
      ENNReal.ofReal c⁻¹ • generalizedCompanionMPMeasure c H := by
  classical
  have hc : 0 < c := zero_lt_one.trans_le hc1
  simp only [generalizedMarchenkoPasturMeasure, hc, hH, and_self, hc1, ↓reduceIte]

/-- For `0 < c < 1`, `generalizedMarchenkoPasturMeasure c H` removes the `(1 - c)` origin atom from
`generalizedCompanionMPMeasure c H` and rescales by `c⁻¹`. -/
theorem generalizedMarchenkoPasturMeasure_of_lt_one {c : ℝ} {H : Measure ℝ} (hc : 0 < c)
    (hc1 : c < 1) (hH : IsCompactNonnegProbMeasure H) :
    generalizedMarchenkoPasturMeasure c H =
      ENNReal.ofReal c⁻¹ • ((generalizedCompanionMPMeasure c H).restrict ({0}ᶜ) +
        ENNReal.ofReal ((generalizedCompanionMPMeasure c H).real {0} - (1 - c)) •
          Measure.dirac 0) := by
  classical
  have hnot : ¬ (1 ≤ c) := not_le.mpr hc1
  simp only [generalizedMarchenkoPasturMeasure, hc, hH, and_self, hnot, ↓reduceIte]

private theorem support_generalizedMarchenkoPasturMeasure_subset_insert {c : ℝ} {H : Measure ℝ}
    (hc : 0 < c) (hH : IsCompactNonnegProbMeasure H) :
    (generalizedMarchenkoPasturMeasure c H).support ⊆
      insert 0 (generalizedCompanionMPMeasure c H).support := by
  set μ := generalizedCompanionMPMeasure c H
  have hcl : IsClosed (insert (0 : ℝ) μ.support) :=
    isClosed_singleton.union Measure.isClosed_support
  have h0_zero : generalizedMarchenkoPasturMeasure c H (insert 0 μ.support)ᶜ = 0 := by
    have h0 : (0 : ℝ) ∉ (insert 0 μ.support)ᶜ := fun h ↦ h (mem_insert 0 _)
    have hμ0 : (generalizedCompanionMPMeasure c H) (insert 0 μ.support)ᶜ = 0 :=
      measure_mono_null (show (insert 0 μ.support)ᶜ ⊆ μ.supportᶜ from
        fun _ hx hmem ↦ hx (mem_insert_of_mem 0 hmem)) Measure.measure_compl_support
    rcases le_or_gt 1 c with hc1 | hc1
    · rw [generalizedMarchenkoPasturMeasure_of_one_le hc1 hH]
      simp [Measure.dirac_apply' _ hcl.isOpen_compl.measurableSet, h0, hμ0]
    · rw [generalizedMarchenkoPasturMeasure_of_lt_one hc hc1 hH]
      have hr0 :
          (generalizedCompanionMPMeasure c H).restrict ({0}ᶜ) (insert 0 μ.support)ᶜ = 0 := by
        rw [Measure.restrict_apply hcl.isOpen_compl.measurableSet]
        exact measure_mono_null inter_subset_left hμ0
      simp [Measure.dirac_apply' _ hcl.isOpen_compl.measurableSet, h0, hr0]
  intro x hx; by_contra hnot
  exact absurd h0_zero (ne_of_gt ((Measure.mem_support_iff_forall x).mp hx _
    (hcl.isOpen_compl.mem_nhds hnot)))

/-- For `0 < c` and `IsCompactNonnegProbMeasure H`, `generalizedMarchenkoPasturMeasure c H` is a
compactly supported nonnegative probability measure. -/
theorem isCompactNonnegProbMeasure_generalizedMarchenkoPasturMeasure {c : ℝ} {H : Measure ℝ}
    (hc : 0 < c) (hH : IsCompactNonnegProbMeasure H) :
    IsCompactNonnegProbMeasure (generalizedMarchenkoPasturMeasure c H) := by
  set μ := generalizedCompanionMPMeasure c H
  have hμ_cnp := isCompactNonnegProbMeasure_generalizedCompanionMPMeasure hc.le hH
  have := hμ_cnp.isProbabilityMeasure
  have hprob : IsProbabilityMeasure (generalizedMarchenkoPasturMeasure c H) := ⟨by
    rcases le_or_gt 1 c with hc1 | hc1
    · rw [generalizedMarchenkoPasturMeasure_of_one_le hc1 hH]
      simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        measure_univ, mul_one]
      rw [← ENNReal.ofReal_add (sub_nonneg.mpr (inv_le_one_of_one_le₀ hc1))
        (inv_nonneg.mpr hc.le)]
      simp
    · rw [generalizedMarchenkoPasturMeasure_of_lt_one hc hc1 hH]
      have hatom := one_sub_le_generalizedCompanionMPMeasure_real_singleton_zero hc.le hH
      have hcompl : (generalizedCompanionMPMeasure c H) {0}ᶜ =
          ENNReal.ofReal (1 - μ.real {0}) := by
        rw [measure_compl (measurableSet_singleton 0) (measure_ne_top μ _), measure_univ,
          ENNReal.ofReal_sub _ measureReal_nonneg, ENNReal.ofReal_one, measureReal_def,
          ENNReal.ofReal_toReal (measure_ne_top μ _)]
      have h1 : 0 ≤ 1 - μ.real {0} := sub_nonneg.mpr <|
        (measureReal_mono (subset_univ _)).trans_eq probReal_univ
      simp only [FunLike.coe_smul, FunLike.coe_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        Measure.restrict_apply MeasurableSet.univ, univ_inter, measure_univ, mul_one, hcompl]
      rw [← ENNReal.ofReal_add h1 (sub_nonneg.mpr hatom),
        ← ENNReal.ofReal_mul (inv_nonneg.mpr hc.le),
        show c⁻¹ * (1 - μ.real {0} + (μ.real {0} - (1 - c))) = 1 by field_simp [hc.ne']; ring,
        ENNReal.ofReal_one]⟩
  have hsub := support_generalizedMarchenkoPasturMeasure_subset_insert hc hH
  exact ⟨hprob, (isCompact_singleton.union hμ_cnp.isCompact_support).of_isClosed_subset
    Measure.isClosed_support hsub, hsub.trans (insert_subset le_rfl hμ_cnp.support_subset_Ici)⟩

private theorem resolventTransform_dirac_zero (z : ℂ) :
    resolventTransform (Measure.dirac (0 : ℝ)) z = -z⁻¹ := by
  rw [resolventTransform_dirac]; simp [resolvent, Ring.inverse_eq_inv']

/-- **Companion-to-generalized-MP resolvent identity**:
`m_{comp}(z) = c * m_{GMP}(z) + (c - 1) / z` for `0 < c`, `hH`, and `0 < z.im`. -/
theorem resolventTransform_generalizedCompanionMPMeasure_eq_add_div {c : ℝ} {H : Measure ℝ}
    (hc : 0 < c) (hH : IsCompactNonnegProbMeasure H) {z : ℂ} (hz : 0 < z.im) :
    resolventTransform (generalizedCompanionMPMeasure c H) z =
      (c : ℂ) * resolventTransform (generalizedMarchenkoPasturMeasure c H) z +
        ((c : ℂ) - 1) / z := by
  set μ := generalizedCompanionMPMeasure c H
  have := isProbabilityMeasure_generalizedCompanionMPMeasure hc.le hH
  have hz0 := ne_zero_of_im_pos hz
  have hint_d : Integrable (resolvent (R := ℝ) z) (Measure.dirac (0 : ℝ)) :=
    integrable_resolvent_of_im_ne_zero hz.ne'
  have hint_μ : Integrable (resolvent (R := ℝ) z) μ := integrable_resolvent_of_im_ne_zero hz.ne'
  rcases le_or_gt 1 c with hc1 | hc1
  · rw [generalizedMarchenkoPasturMeasure_of_one_le hc1 hH]
    have hres : resolventTransform (ENNReal.ofReal (1 - c⁻¹) • Measure.dirac (0 : ℝ) +
        ENNReal.ofReal c⁻¹ • μ) z = ((1 - c⁻¹ : ℝ) : ℂ) * (-z⁻¹) +
          ((c⁻¹ : ℝ) : ℂ) * resolventTransform μ z := by
      rw [resolventTransform_apply,
        integral_add_measure (hint_d.smul_measure ENNReal.ofReal_ne_top)
          (hint_μ.smul_measure ENNReal.ofReal_ne_top),
        integral_smul_measure, integral_smul_measure,
        ENNReal.toReal_ofReal (sub_nonneg.mpr (inv_le_one_of_one_le₀ hc1)),
        ENNReal.toReal_ofReal (inv_nonneg.mpr hc.le), ← resolventTransform_apply,
        ← resolventTransform_apply, resolventTransform_dirac_zero, real_smul, real_smul]
    rw [hres]; push_cast; field_simp [hc.ne', hz0]; ring
  · rw [generalizedMarchenkoPasturMeasure_of_lt_one hc hc1 hH]
    have hatom := one_sub_le_generalizedCompanionMPMeasure_real_singleton_zero hc.le hH
    have hsplit : resolventTransform μ z =
        resolventTransform (μ.restrict ({0}ᶜ)) z + (μ.real {0} : ℂ) * (-z⁻¹) := by
      conv_lhs =>
        rw [resolventTransform_apply,
          ← Measure.restrict_add_restrict_compl (μ := μ) (measurableSet_singleton 0)]
      rw [integral_add_measure hint_μ.restrict hint_μ.restrict, integral_singleton,
        ← resolventTransform_apply, real_smul, add_comm,
        show resolvent (R := ℝ) z (0 : ℝ) = -z⁻¹ by simp [resolvent, Ring.inverse_eq_inv']]
    have hres : resolventTransform (ENNReal.ofReal c⁻¹ • (μ.restrict ({0}ᶜ) +
        ENNReal.ofReal (μ.real {0} - (1 - c)) • Measure.dirac (0 : ℝ))) z =
        ((c⁻¹ : ℝ) : ℂ) * (resolventTransform (μ.restrict ({0}ᶜ)) z +
          ((μ.real {0} - (1 - c) : ℝ) : ℂ) * (-z⁻¹)) := by
      rw [resolventTransform_apply, integral_smul_measure,
        ENNReal.toReal_ofReal (inv_nonneg.mpr hc.le), real_smul,
        integral_add_measure hint_μ.restrict (hint_d.smul_measure ENNReal.ofReal_ne_top),
        integral_smul_measure, ENNReal.toReal_ofReal (sub_nonneg.mpr hatom), real_smul,
        ← resolventTransform_apply, ← resolventTransform_apply, resolventTransform_dirac_zero]
    rw [hres, hsplit]; push_cast; field_simp [hc.ne', hz0]; ring

/-- **Zero-variance Dirac specialization**:
`generalizedMarchenkoPasturMeasure c (Measure.dirac 0) = Measure.dirac 0` (`0 < c`). -/
theorem generalizedMarchenkoPasturMeasure_dirac_zero {c : ℝ} (hc : 0 < c) :
    generalizedMarchenkoPasturMeasure c (Measure.dirac 0) = Measure.dirac 0 := by
  have hH := isCompactNonnegProbMeasure_dirac (a := 0) le_rfl
  have := (isCompactNonnegProbMeasure_generalizedMarchenkoPasturMeasure hc hH).isProbabilityMeasure
  refine Measure.ext_of_resolventTransform fun z hz ↦ ?_
  have hcomp : generalizedCompanionMPStieltjes c (Measure.dirac 0) z = -z⁻¹ :=
    (eq_generalizedCompanionMPStieltjes_of_fixedPoint hc.le hH hz (im_neg_inv_pos hz)
      (by rw [integral_dirac]; simp)).symm
  have hrel := resolventTransform_generalizedCompanionMPMeasure_eq_add_div hc hH hz
  rw [resolventTransform_generalizedCompanionMPMeasure hc.le hH hz, hcomp] at hrel
  rw [resolventTransform_dirac_zero]; apply mul_left_cancel₀ (ofReal_ne_zero.mpr hc.ne')
  have h2 : (c : ℂ) *
      resolventTransform (generalizedMarchenkoPasturMeasure c (Measure.dirac 0)) z =
      -z⁻¹ - ((c : ℂ) - 1) / z := by linear_combination -hrel
  rw [h2]; field_simp [ne_zero_of_im_pos hz]; ring

/-- **Point-mass specialization to standard Marchenko–Pastur**: for `0 < c` and `0 ≤ σSq`,
`generalizedMarchenkoPasturMeasure c (Measure.dirac σSq)` equals
`(marchenkoPasturMeasure c).map (σSq * ·)`. -/
theorem generalizedMarchenkoPasturMeasure_dirac {c σSq : ℝ} (hc : 0 < c) (hσ : 0 ≤ σSq) :
    generalizedMarchenkoPasturMeasure c (Measure.dirac σSq) =
      (marchenkoPasturMeasure c).map (fun x : ℝ ↦ σSq * x) := by
  rcases hσ.eq_or_lt with rfl | hσ_pos
  · have := isProbabilityMeasure_marchenkoPasturMeasure hc.le
    rw [generalizedMarchenkoPasturMeasure_dirac_zero hc]
    simp only [zero_mul, Measure.map_const, measure_univ, one_smul]
  · have hH := isCompactNonnegProbMeasure_dirac hσ_pos.le
    have :=
      (isCompactNonnegProbMeasure_generalizedMarchenkoPasturMeasure hc hH).isProbabilityMeasure
    have := isProbabilityMeasure_marchenkoPasturMeasure hc.le
    have := isProbabilityMeasure_map_continuous (μ := marchenkoPasturMeasure c)
      (f := fun x : ℝ ↦ σSq * x) (by fun_prop)
    refine Measure.ext_of_resolventTransform fun z hz ↦ ?_
    have hz0 := ne_zero_of_im_pos hz
    have hσ0 : (σSq : ℂ) ≠ 0 := ofReal_ne_zero.mpr hσ_pos.ne'
    let y : ℝ≥0 := ⟨c, hc.le⟩; let w : ℂ := z / (σSq : ℂ)
    have hw_im : 0 < w.im := by
      rw [show w = (σSq⁻¹ : ℝ) * z by simp only [w, ofReal_inv, div_eq_mul_inv, mul_comm],
        im_ofReal_mul]
      exact mul_pos (inv_pos.mpr hσ_pos) hz
    have hmap : resolventTransform ((marchenkoPasturMeasure c).map (fun x : ℝ ↦ σSq * x)) z =
        (σSq : ℂ)⁻¹ * resolventTransform (TauCeti.Probability.marchenkoPastur y) w := by
      have haff := MeasureTheory.resolventTransform_map_affine (μ := marchenkoPasturMeasure c)
        0 σSq hσ_pos.ne' z
      simp only [zero_add, ofReal_zero, sub_zero] at haff
      exact haff.trans (by rw [marchenkoPasturMeasure_eq_marchenkoPastur hc.le])
    set mMP := resolventTransform (TauCeti.Probability.marchenkoPastur y) w
    set mρ := (σSq : ℂ)⁻¹ * mMP; set mC := (c : ℂ) * mρ + ((c : ℂ) - 1) / z
    have hquad' : (c : ℂ) * w * (mMP * mMP) + (w + (c : ℂ) - 1) * mMP + 1 = 0 :=
      TauCeti.Probability.resolventTransform_marchenkoPastur_quadratic_eq_zero (y := y) (z := w)
        fun ⟨_, _, hx⟩ ↦ hw_im.ne' (by simpa using (congrArg Complex.im hx).symm)
    have hzmMP := TauCeti.Probability.im_mul_resolventTransform_marchenkoPastur_pos (y := y) hw_im
    have hwm_ne := ne_zero_of_im_pos hzmMP
    have h1σ : 1 + (σSq : ℂ) * mC = -(w * mMP)⁻¹ := by
      apply mul_left_cancel₀ hwm_ne; rw [mul_neg, mul_inv_cancel₀ hwm_ne]
      simp only [mC, mρ, w]; field_simp [hz0, hσ0]
      have hq : (c : ℂ) * (z / (σSq : ℂ)) * (mMP * mMP) +
          (z / (σSq : ℂ) + (c : ℂ) - 1) * mMP + 1 = 0 := hquad'
      field_simp [hσ0] at hq; linear_combination hq
    have hmC_im : 0 < mC.im := by
      have h1 := congrArg Complex.im h1σ
      rw [add_im, one_im, zero_add, im_ofReal_mul] at h1
      have := im_neg_inv_pos hzmMP; nlinarith
    have hfix_mC : -mC⁻¹ =
        z - (c : ℂ) * ∫ t : ℝ, (t : ℂ) / (1 + (t : ℂ) * mC) ∂Measure.dirac σSq := by
      rw [integral_dirac]; apply mul_left_cancel₀ (ne_zero_of_im_pos hmC_im)
      rw [mul_neg, mul_inv_cancel₀ (ne_zero_of_im_pos hmC_im),
        show z - (c : ℂ) * ((σSq : ℂ) / (1 + (σSq : ℂ) * mC)) = z * (1 + (c : ℂ) * mMP) by
          rw [h1σ, div_neg, div_inv_eq_mul]; simp only [w]; field_simp [hσ0]; ring,
        show mC * (z * (1 + (c : ℂ) * mMP)) = (1 + (c : ℂ) * mMP) * (z * mC) by ring,
        show z * mC = (c : ℂ) * (w * mMP) + ((c : ℂ) - 1) by
          simp only [mC, mρ, w]; field_simp [hz0, hσ0]]
      linear_combination -(c : ℂ) * hquad'
    have hrel := resolventTransform_generalizedCompanionMPMeasure_eq_add_div hc hH hz
    rw [resolventTransform_generalizedCompanionMPMeasure hc.le hH hz,
      ← eq_generalizedCompanionMPStieltjes_of_fixedPoint hc.le hH hz hmC_im hfix_mC] at hrel
    rw [hmap]; apply mul_left_cancel₀ (ofReal_ne_zero.mpr hc.ne')
    dsimp only [mC] at hrel; linear_combination -hrel

/-- **Silverstein right-edge bound for the generalized Marchenko–Pastur law**: if `0 < c`, `hH`,
`upperSupportEdge H < x₀`, and `c * ∫ (t / (x₀ - t))² dH(t) < 1`, then
`upperSupportEdge (generalizedMarchenkoPasturMeasure c H)` is at most
`x₀ * (1 + c * ∫ t / (x₀ - t) dH(t))`. -/
theorem upperSupportEdge_generalizedMarchenkoPasturMeasure_le_of_threshold_lt_one {c : ℝ}
    {H : Measure ℝ} (hc : 0 < c) (hH : IsCompactNonnegProbMeasure H) {x₀ : ℝ}
    (hx₀ : upperSupportEdge H < x₀) (hJ : c * ∫ t : ℝ, (t / (x₀ - t)) ^ 2 ∂H < 1) :
    upperSupportEdge (generalizedMarchenkoPasturMeasure c H) ≤
      x₀ * (1 + c * ∫ t : ℝ, t / (x₀ - t) ∂H) := by
  have hν := isCompactNonnegProbMeasure_generalizedMarchenkoPasturMeasure hc hH
  have hβ_nn : 0 ≤ x₀ * (1 + c * ∫ t : ℝ, t / (x₀ - t) ∂H) :=
    mul_nonneg (hH.upperSupportEdge_nonneg.trans_lt hx₀).le <| add_nonneg zero_le_one <|
      mul_nonneg hc.le <| integral_nonneg_of_ae <| hH.ae_mem_Icc_upperSupportEdge.mono fun t ht ↦
        div_nonneg ht.1 (sub_pos.mpr (ht.2.trans_lt hx₀)).le
  have hsub : (generalizedMarchenkoPasturMeasure c H).support ⊆
      Icc 0 (x₀ * (1 + c * ∫ t : ℝ, t / (x₀ - t) ∂H)) :=
    (support_generalizedMarchenkoPasturMeasure_subset_insert hc hH).trans <|
      insert_subset ⟨le_rfl, hβ_nn⟩
        (support_generalizedCompanionMPMeasure_subset_of_threshold_lt_one hc.le hH hx₀ hJ)
  rw [upperSupportEdge_def]; exact csSup_le hν.support_nonempty fun _ hx ↦ (hsub hx).2

end CompanionAndGeneralizedMP

section Witnesses

/-- Positive non-vacuity witness: `Measure.dirac 1` satisfies `IsCompactNonnegProbMeasure`. -/
theorem isCompactNonnegProbMeasure_dirac_one :
    IsCompactNonnegProbMeasure (Measure.dirac 1) := isCompactNonnegProbMeasure_dirac zero_le_one

/-- Negative non-vacuity witness: `0` does not satisfy `IsCompactNonnegProbMeasure`. -/
theorem not_isCompactNonnegProbMeasure_zero : ¬ IsCompactNonnegProbMeasure (0 : Measure ℝ) :=
  fun h ↦ h.isProbabilityMeasure.ne_zero (μ := (0 : Measure ℝ)) rfl

/-- Negative non-vacuity witness: `Measure.dirac (-1)` fails `IsCompactNonnegProbMeasure`. -/
theorem not_isCompactNonnegProbMeasure_dirac_neg_one :
    ¬ IsCompactNonnegProbMeasure (Measure.dirac (-1 : ℝ)) := fun h ↦ by
  exact absurd (h.support_subset_Ici (by rw [support_dirac_real]; rfl)) (by norm_num)

/-- Active witness: `generalizedMarchenkoPasturMeasure 1 (dirac 1) = marchenkoPasturMeasure 1`. -/
theorem generalizedMarchenkoPasturMeasure_one_dirac_one :
    generalizedMarchenkoPasturMeasure 1 (Measure.dirac 1) = marchenkoPasturMeasure 1 := by
  rw [generalizedMarchenkoPasturMeasure_dirac zero_lt_one zero_le_one,
    show (fun x : ℝ ↦ (1 : ℝ) * x) = id by ext x; simp, Measure.map_id]

end Witnesses

end ProbabilityTheory
