module

public import Mathlib.Probability.ConditionalProbability
public import TauCeti.Probability.Distributions.Gumbel.PDF
public import TauCeti.Probability.Distributions.Logistic.Basic

import TauCeti.Probability.Distributions.Logistic.Gumbel

/-!
# Truncated Gumbel Distributions, Gumbel-Max Shifts, and Logistic Anticoncentration

This module develops quantitative properties of the standard and shifted Gumbel laws
`TauCeti.Probability.gumbelMeasure m s`, the $A$-truncated standard Gumbel law obtained by
conditioning `gumbelMeasure 0 1` on $[-A, A]$, the Gumbel-max trick for finite maxima of
independent shifted standard Gumbel variables, logistic anticoncentration for differences of
independent shifted standard Gumbel variables, and preservation of independence under
product-rectangle conditioning.

## Main declarations

- `ProbabilityTheory.gumbelPDFReal_le_inv_exp`,
  `ProbabilityTheory.gumbelPDFReal_std_le_inv_exp`,
  `ProbabilityTheory.gumbelPDFReal_std_lt_half`,
  `ProbabilityTheory.gumbelPDFReal_std_le_half`,
  `ProbabilityTheory.gumbelPDFReal_self`,
  `ProbabilityTheory.gumbelPDFReal_std_self`,
  `ProbabilityTheory.sSup_range_gumbelPDFReal`,
  `ProbabilityTheory.sSup_range_gumbelPDFReal_std`:
  density supremum and attainment for Gumbel laws.
- `ProbabilityTheory.gumbelMeasure_abs_gt_le`,
  `ProbabilityTheory.measureReal_abs_gt_le_of_gumbel`,
  `ProbabilityTheory.gumbelMeasure_Icc_pos`,
  `ProbabilityTheory.gumbelMeasure_Icc_ne_zero`,
  `ProbabilityTheory.gumbelMeasure_real_Icc_pos`:
  two-sided exponential tail bound and strict positivity on symmetric intervals $[-A, A]$.
- `ProbabilityTheory.hasLaw_sup'_add_gumbelMeasure`,
  `ProbabilityTheory.measureReal_sup'_add_le_of_gumbel`:
  the Gumbel-max trick for finite nonempty maxima of independent shifted standard Gumbel
  variables.
- `ProbabilityTheory.logisticPDFReal_le_inv_four_div`,
  `ProbabilityTheory.logisticPDFReal_std_le_inv_four`,
  `ProbabilityTheory.logisticPDFReal_std_le_half`,
  `ProbabilityTheory.logisticMeasure_le_volume_mul`,
  `ProbabilityTheory.logisticMeasure_real_Ioo_le`,
  `ProbabilityTheory.logisticMeasure_real_Icc_le`,
  `ProbabilityTheory.logisticMeasure_real_Ico_le`,
  `ProbabilityTheory.logisticMeasure_real_Ioc_le`,
  `ProbabilityTheory.measureReal_sub_mem_Ioo_le_quarter_of_gumbel`,
  `ProbabilityTheory.measureReal_sub_mem_Ioo_le_of_gumbel`,
  `ProbabilityTheory.measureReal_sub_mem_Icc_le_quarter_of_gumbel`,
  `ProbabilityTheory.measureReal_sub_mem_Icc_le_of_gumbel`,
  `ProbabilityTheory.measureReal_abs_add_mul_sub_lt_le_half_of_gumbel`,
  `ProbabilityTheory.measureReal_abs_add_mul_sub_lt_le_of_gumbel`:
  density and interval anticoncentration bounds for logistic laws and differences of independent
  shifted standard Gumbel variables.
- `ProbabilityTheory.truncatedGumbelMeasure`,
  `ProbabilityTheory.truncatedGumbelMeasure_def`,
  `ProbabilityTheory.truncatedGumbelMeasure_apply`,
  `ProbabilityTheory.truncatedGumbelMeasure_of_nonpos`,
  `ProbabilityTheory.isProbabilityMeasure_truncatedGumbelMeasure`,
  `ProbabilityTheory.ae_abs_le_truncatedGumbelMeasure`,
  `ProbabilityTheory.truncatedGumbelMeasure_Icc_eq_one`,
  `ProbabilityTheory.truncatedGumbelMeasure_compl_Icc_eq_zero`:
  the $A$-truncated standard Gumbel distribution and its core measure API.
- `ProbabilityTheory.cond_pi_univ_pi_eq_pi_cond`,
  `ProbabilityTheory.hasLaw_pi_cond_biInter`,
  `ProbabilityTheory.hasLaw_cond_biInter`,
  `ProbabilityTheory.iIndepFun_cond_biInter`,
  `ProbabilityTheory.hasLaw_pi_cond_abs_le_gumbel`,
  `ProbabilityTheory.hasLaw_cond_abs_le_gumbel`,
  `ProbabilityTheory.iIndepFun_cond_abs_le_gumbel`,
  `ProbabilityTheory.measureReal_cond_le_div`:
  independence preservation under product-set conditioning, its specialization to truncated
  Gumbel variables, and the elementary conditional-probability upper bound.
- `ProbabilityTheory.gumbelPDFReal_std_zero_eq`,
  `ProbabilityTheory.truncatedGumbelMeasure_one_Ioi_eq_zero`,
  `ProbabilityTheory.gumbelMeasure_std_Ioi_one_pos`,
  `ProbabilityTheory.truncatedGumbelMeasure_one_ne_gumbelMeasure`:
  non-vacuity and sharpness witnesses separating truncated and untruncated standard Gumbel laws.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set TauCeti.Probability
open scoped ENNReal ProbabilityTheory BigOperators

namespace ProbabilityTheory

/-! ### Standard Gumbel density supremum and tail bounds -/

section GumbelDensityAndTails

/-- The Gumbel density with location `m` and positive scale `s` is bounded above by
`(Real.exp 1)⁻¹ / s` at every real point. -/
theorem gumbelPDFReal_le_inv_exp {s : ℝ} (hs : 0 < s) (m x : ℝ) :
    gumbelPDFReal m s x ≤ (Real.exp 1)⁻¹ / s := by
  rw [gumbelPDFReal_of_pos hs]
  refine div_le_div_of_nonneg_right ?_ hs.le
  set u : ℝ := Real.exp (-((x - m) / s))
  have h1 : u ≤ Real.exp (u - 1) := by
    simpa [sub_add_cancel] using Real.add_one_le_exp (u - 1)
  have h2 : u * Real.exp (-u) ≤ Real.exp (u - 1) * Real.exp (-u) :=
    mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-u)).le
  calc
    u * Real.exp (-u) ≤ Real.exp (u - 1) * Real.exp (-u) := h2
    _ = Real.exp ((u - 1) + (-u)) := (Real.exp_add (u - 1) (-u)).symm
    _ = Real.exp (-1) := by ring_nf
    _ = (Real.exp 1)⁻¹ := Real.exp_neg 1

/-- Any shifted standard Gumbel density `gumbelPDFReal m 1` is bounded above by `(Real.exp 1)⁻¹`. -/
theorem gumbelPDFReal_std_le_inv_exp (m x : ℝ) :
    gumbelPDFReal m 1 x ≤ (Real.exp 1)⁻¹ := by
  simpa using gumbelPDFReal_le_inv_exp one_pos m x

/-- Any shifted standard Gumbel density `gumbelPDFReal m 1` is strictly bounded above by `1 / 2`. -/
theorem gumbelPDFReal_std_lt_half (m x : ℝ) :
    gumbelPDFReal m 1 x < 1 / 2 := by
  have hexp : (2 : ℝ) < Real.exp 1 := by
    have h := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
    linarith
  have hinv : (Real.exp 1)⁻¹ < 1 / 2 := by
    rw [one_div]
    exact inv_strictAnti₀ (by positivity) hexp
  exact (gumbelPDFReal_std_le_inv_exp m x).trans_lt hinv

/-- Any shifted standard Gumbel density `gumbelPDFReal m 1` is bounded above by `1 / 2`. -/
theorem gumbelPDFReal_std_le_half (m x : ℝ) :
    gumbelPDFReal m 1 x ≤ 1 / 2 :=
  (gumbelPDFReal_std_lt_half m x).le

/-- The Gumbel density with location `m` and positive scale `s` attains `(Real.exp 1)⁻¹ / s` at its
mode `x = m`. -/
theorem gumbelPDFReal_self {s : ℝ} (hs : 0 < s) (m : ℝ) :
    gumbelPDFReal m s m = (Real.exp 1)⁻¹ / s := by
  rw [gumbelPDFReal_of_pos hs, sub_self, zero_div, neg_zero, Real.exp_zero, one_mul, Real.exp_neg]

/-- The shifted standard Gumbel density `gumbelPDFReal m 1` attains `(Real.exp 1)⁻¹` at `x = m`. -/
theorem gumbelPDFReal_std_self (m : ℝ) :
    gumbelPDFReal m 1 m = (Real.exp 1)⁻¹ := by
  simpa using gumbelPDFReal_self one_pos m

/-- The supremum of the Gumbel density with location `m` and positive scale `s` equals
`(Real.exp 1)⁻¹ / s`. -/
theorem sSup_range_gumbelPDFReal {s : ℝ} (hs : 0 < s) (m : ℝ) :
    sSup (Set.range (gumbelPDFReal m s)) = (Real.exp 1)⁻¹ / s := by
  refine le_antisymm ?_ ?_
  · refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨x, rfl⟩
    exact gumbelPDFReal_le_inv_exp hs m x
  · refine le_csSup ?_ ⟨m, gumbelPDFReal_self hs m⟩
    exact ⟨(Real.exp 1)⁻¹ / s, by rintro _ ⟨x, rfl⟩; exact gumbelPDFReal_le_inv_exp hs m x⟩

/-- The supremum of any shifted standard Gumbel density `gumbelPDFReal m 1` equals
`(Real.exp 1)⁻¹`. -/
theorem sSup_range_gumbelPDFReal_std (m : ℝ) :
    sSup (Set.range (gumbelPDFReal m 1)) = (Real.exp 1)⁻¹ := by
  simpa using sSup_range_gumbelPDFReal one_pos m

/-- Two-sided exponential tail bound for the standard Gumbel law: for every `A : ℝ`,
`(gumbelMeasure 0 1).real {t : ℝ | A < |t|} ≤ 2 * Real.exp (-A)`. -/
theorem gumbelMeasure_abs_gt_le (A : ℝ) :
    (gumbelMeasure 0 1).real {t : ℝ | A < |t|} ≤ 2 * Real.exp (-A) := by
  let _ := isProbabilityMeasure_gumbelMeasure one_pos 0
  have hsub : {t : ℝ | A < |t|} ⊆ Iic (-A) ∪ Ioi A := by
    intro t ht
    rw [mem_ofPred_eq, lt_abs] at ht
    rcases ht with hgt | hlt
    · exact Or.inr hgt
    · exact Or.inl (show t ≤ -A by linarith)
  have hunion : (gumbelMeasure 0 1).real {t : ℝ | A < |t|} ≤
      (gumbelMeasure 0 1).real (Iic (-A)) + (gumbelMeasure 0 1).real (Ioi A) :=
    (measureReal_mono hsub).trans (measureReal_union_le _ _)
  have hlow : (gumbelMeasure 0 1).real (Iic (-A)) ≤ Real.exp (-A) := by
    rw [← cdf_eq_real, cdf_gumbelMeasure_eq one_pos 0 (-A)]
    have harg : -((-A - 0) / 1) = A := by ring
    rw [harg]
    refine Real.exp_le_exp.mpr ?_
    have hexp : A ≤ Real.exp A := by linarith [Real.add_one_le_exp A]
    linarith
  have hhigh : (gumbelMeasure 0 1).real (Ioi A) ≤ Real.exp (-A) := by
    rw [← compl_Iic, measureReal_compl measurableSet_Iic, probReal_univ,
      ← cdf_eq_real, cdf_gumbelMeasure_eq one_pos 0 A]
    have harg : -((A - 0) / 1) = -A := by ring
    rw [harg]
    have h1 := Real.add_one_le_exp (-Real.exp (-A))
    linarith
  linarith

/-- Two-sided exponential tail bound for a standard Gumbel random variable `ζ`: for every `A : ℝ`,
`P.real {ω | A < |ζ ω|} ≤ 2 * Real.exp (-A)`. -/
theorem measureReal_abs_gt_le_of_gumbel {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ζ : Ω → ℝ} (hζ : HasLaw ζ (gumbelMeasure 0 1) P) (A : ℝ) :
    P.real {ω | A < |ζ ω|} ≤ 2 * Real.exp (-A) := by
  have hmeas : MeasurableSet {t : ℝ | A < |t|} :=
    measurableSet_lt measurable_const continuous_abs.measurable
  rw [hζ.measureReal_eq (p := fun t ↦ A < |t|) hmeas]
  exact gumbelMeasure_abs_gt_le A

/-- For every `A > 0`, the standard Gumbel measure assigns strictly positive mass to `[-A, A]`. -/
theorem gumbelMeasure_Icc_pos {A : ℝ} (hA : 0 < A) :
    0 < gumbelMeasure 0 1 (Icc (-A) A) := by
  let _ := isProbabilityMeasure_gumbelMeasure one_pos 0
  have hlt : cdf (gumbelMeasure 0 1) (-A) < cdf (gumbelMeasure 0 1) A :=
    strictMono_cdf_gumbelMeasure one_pos 0 (by linarith)
  have hset : Ioc (-A) A = Iic A \ Iic (-A) := by
    ext x
    simp
  have hdiff : 0 < (gumbelMeasure 0 1).real (Ioc (-A) A) := by
    rw [hset, measureReal_sdiff (Iic_subset_Iic.mpr (by linarith)) measurableSet_Iic,
      ← cdf_eq_real, ← cdf_eq_real]
    linarith
  have hpos_Ioc : 0 < gumbelMeasure 0 1 (Ioc (-A) A) := by
    by_contra h
    have h0 : gumbelMeasure 0 1 (Ioc (-A) A) = 0 := le_antisymm (not_lt.mp h) zero_le
    rw [measureReal_def, h0, ENNReal.toReal_zero] at hdiff
    exact lt_irrefl 0 hdiff
  exact hpos_Ioc.trans_le (measure_mono Ioc_subset_Icc_self)

/-- For every `A > 0`, the standard Gumbel measure of `[-A, A]` is nonzero. -/
theorem gumbelMeasure_Icc_ne_zero {A : ℝ} (hA : 0 < A) :
    gumbelMeasure 0 1 (Icc (-A) A) ≠ 0 :=
  (gumbelMeasure_Icc_pos hA).ne'

/-- For every `A > 0`, the real-valued standard Gumbel probability of `[-A, A]` is strictly
positive. -/
theorem gumbelMeasure_real_Icc_pos {A : ℝ} (hA : 0 < A) :
    0 < (gumbelMeasure 0 1).real (Icc (-A) A) := by
  let _ := isProbabilityMeasure_gumbelMeasure one_pos 0
  exact ENNReal.toReal_pos (gumbelMeasure_Icc_ne_zero hA) (measure_ne_top _ _)

end GumbelDensityAndTails

/-! ### Maxima of shifted independent standard Gumbel variables -/

section GumbelMaxTrick

private lemma aemeasurable_sup'_add {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {J : Finset ι} (hJ : J.Nonempty) {ζ : ι → Ω → ℝ} {c : ι → ℝ}
    (hmeas : ∀ z ∈ J, AEMeasurable (ζ z) P) :
    AEMeasurable (fun ω ↦ J.sup' hJ fun z ↦ ζ z ω + c z) P := by
  classical
  refine Finset.Nonempty.cons_induction (s := J) (hs := hJ) ?_ ?_ hmeas
  · intro a ha
    simpa using (ha a (Finset.mem_singleton_self a)).add_const (c a)
  · intro a s has hs ih hms
    have h1 : AEMeasurable (fun ω ↦ ζ a ω + c a) P :=
      (hms a (Finset.mem_cons_self a s)).add_const (c a)
    have h2 : AEMeasurable (fun ω ↦ s.sup' hs fun z ↦ ζ z ω + c z) P :=
      ih fun z hz ↦ hms z (Finset.mem_cons_of_mem hz)
    have hfun : (fun ω ↦ (s.cons a has).sup' (Finset.cons_nonempty has)
        fun z ↦ ζ z ω + c z) =
        fun ω ↦ (ζ a ω + c a) ⊔ (s.sup' hs fun z ↦ ζ z ω + c z) := by
      funext ω
      exact Finset.sup'_cons (f := fun z ↦ ζ z ω + c z) hs
    rw [hfun]
    exact h1.sup h2

/-- **Gumbel-max trick.** Let `J` be a nonempty finite set, `(ζ z)_{z ∈ J}` independent standard
Gumbel variables, and `c : ι → ℝ` arbitrary deterministic shifts. Then the maximum
`J.sup' hJ (fun z ↦ ζ z ω + c z)` has the shifted standard Gumbel law
`gumbelMeasure (Real.log (∑ z ∈ J, Real.exp (c z))) 1`. -/
theorem hasLaw_sup'_add_gumbelMeasure {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {J : Finset ι} (hJ : J.Nonempty) {ζ : ι → Ω → ℝ} {c : ι → ℝ}
    (hindep : iIndepFun ζ P)
    (hlaw : ∀ z ∈ J, HasLaw (ζ z) (gumbelMeasure 0 1) P) :
    HasLaw (fun ω ↦ J.sup' hJ fun z ↦ ζ z ω + c z)
      (gumbelMeasure (Real.log (∑ z ∈ J, Real.exp (c z))) 1) P := by
  let _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  let _ := isProbabilityMeasure_gumbelMeasure one_pos 0
  let _ := isProbabilityMeasure_gumbelMeasure one_pos (Real.log (∑ z ∈ J, Real.exp (c z)))
  have hM : AEMeasurable (fun ω ↦ J.sup' hJ fun z ↦ ζ z ω + c z) P :=
    aemeasurable_sup'_add hJ fun z hz ↦ (hlaw z hz).aemeasurable
  let _ : IsProbabilityMeasure (P.map fun ω ↦ J.sup' hJ fun z ↦ ζ z ω + c z) :=
    (hasLaw_map hM).isProbabilityMeasure_iff.mp inferInstance
  refine ⟨hM, Measure.eq_of_cdf _ _ ?_⟩
  ext t
  have hpre : (fun ω ↦ J.sup' hJ fun z ↦ ζ z ω + c z) ⁻¹' Iic t =
      ⋂ z ∈ J, ζ z ⁻¹' Iic (t - c z) := by
    ext ω
    simp [Finset.sup'_le_iff, le_sub_iff_add_le]
  have hSpos : 0 < ∑ z ∈ J, Real.exp (c z) :=
    Finset.sum_pos (fun z _ ↦ Real.exp_pos (c z)) hJ
  have hmeas_eq : P ((fun ω ↦ J.sup' hJ fun z ↦ ζ z ω + c z) ⁻¹' Iic t) =
      ∏ z ∈ J, ENNReal.ofReal (Real.exp (-Real.exp (-(t - c z)))) := by
    rw [hpre, hindep.measure_inter_preimage_eq_mul J (sets := fun z ↦ Iic (t - c z))
      (fun _ _ ↦ measurableSet_Iic)]
    refine Finset.prod_congr rfl fun z hz ↦ ?_
    rw [← Measure.map_apply_of_aemeasurable (hlaw z hz).aemeasurable measurableSet_Iic,
      (hlaw z hz).map_eq, gumbelMeasure_Iic one_pos 0 (t - c z), sub_zero, div_one]
  rw [cdf_eq_real, map_measureReal_apply_of_aemeasurable hM measurableSet_Iic,
    measureReal_def, hmeas_eq, ENNReal.toReal_prod, cdf_gumbelMeasure_eq one_pos]
  have hprod : (∏ z ∈ J, (ENNReal.ofReal (Real.exp (-Real.exp (-(t - c z))))).toReal) =
      ∏ z ∈ J, Real.exp (-Real.exp (-(t - c z))) :=
    Finset.prod_congr rfl fun _ _ ↦ ENNReal.toReal_ofReal (Real.exp_nonneg _)
  rw [hprod, ← Real.exp_sum]
  congr 1
  have hsum : (∑ z ∈ J, -Real.exp (-(t - c z))) = -(Real.exp (-t) * ∑ z ∈ J, Real.exp (c z)) := by
    rw [Finset.sum_neg_distrib, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hsum]
  congr 1
  have harg : -((t - Real.log (∑ z ∈ J, Real.exp (c z))) / 1) =
      -t + Real.log (∑ z ∈ J, Real.exp (c z)) := by ring
  rw [harg, Real.exp_add, Real.exp_log hSpos]

/-- Cumulative distribution function formula for the maximum of independent shifted standard
Gumbel variables. -/
theorem measureReal_sup'_add_le_of_gumbel {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {J : Finset ι} (hJ : J.Nonempty) {ζ : ι → Ω → ℝ} {c : ι → ℝ}
    (hindep : iIndepFun ζ P)
    (hlaw : ∀ z ∈ J, HasLaw (ζ z) (gumbelMeasure 0 1) P) (t : ℝ) :
    P.real {ω | (J.sup' hJ fun z ↦ ζ z ω + c z) ≤ t} =
      Real.exp (-Real.exp (-(t - Real.log (∑ z ∈ J, Real.exp (c z))))) := by
  have hM := hasLaw_sup'_add_gumbelMeasure (c := c) hJ hindep hlaw
  let _ := isProbabilityMeasure_gumbelMeasure one_pos (Real.log (∑ z ∈ J, Real.exp (c z)))
  rw [hM.measureReal_eq (p := fun y ↦ y ≤ t) measurableSet_Iic]
  change (gumbelMeasure (Real.log (∑ z ∈ J, Real.exp (c z))) 1).real (Iic t) = _
  rw [← cdf_eq_real, cdf_gumbelMeasure_eq one_pos, div_one]

end GumbelMaxTrick

/-! ### Logistic density bounds and anticoncentration for Gumbel differences -/

section LogisticAnticoncentration

/-- The logistic density with location `m` and positive scale `s` is bounded above by
`(1 / 4) / s` at every real point. -/
theorem logisticPDFReal_le_inv_four_div {s : ℝ} (hs : 0 < s) (m x : ℝ) :
    logisticPDFReal m s x ≤ (1 / 4) / s := by
  rw [logisticPDFReal_eq_sigmoid hs]
  refine div_le_div_of_nonneg_right ?_ hs.le
  nlinarith [sq_nonneg (Real.sigmoid ((x - m) / s) - 1 / 2)]

/-- Any unit-scale logistic density `logisticPDFReal m 1` is bounded above by `1 / 4`. -/
theorem logisticPDFReal_std_le_inv_four (m x : ℝ) :
    logisticPDFReal m 1 x ≤ 1 / 4 := by
  simpa using logisticPDFReal_le_inv_four_div one_pos m x

/-- Any unit-scale logistic density `logisticPDFReal m 1` is bounded above by `1 / 2`. -/
theorem logisticPDFReal_std_le_half (m x : ℝ) :
    logisticPDFReal m 1 x ≤ 1 / 2 :=
  (logisticPDFReal_std_le_inv_four m x).trans (by norm_num)

/-- Every measurable set `S ⊆ ℝ` has logistic measure at most
`ENNReal.ofReal (1 / (4 * s)) * volume S` for positive scale `s`. -/
theorem logisticMeasure_le_volume_mul {s : ℝ} (hs : 0 < s) (m : ℝ) {S : Set ℝ}
    (hS : MeasurableSet S) :
    logisticMeasure m s S ≤ ENNReal.ofReal (1 / (4 * s)) * volume S := by
  rw [logisticMeasure_eq_withDensity, withDensity_apply _ hS]
  have hle : ∀ x : ℝ, logisticPDF m s x ≤ ENNReal.ofReal (1 / (4 * s)) := fun x ↦ by
    rw [logisticPDF_eq_ofReal]
    refine ENNReal.ofReal_le_ofReal ?_
    have h := logisticPDFReal_le_inv_four_div hs m x
    rwa [div_div] at h
  calc
    ∫⁻ x in S, logisticPDF m s x ≤ ∫⁻ _ in S, ENNReal.ofReal (1 / (4 * s)) :=
      lintegral_mono hle
    _ = ENNReal.ofReal (1 / (4 * s)) * volume S := by
      rw [setLIntegral_const]

/-- Anticoncentration for a logistic law on a closed interval `[a, b]` with `a ≤ b`:
`(logisticMeasure m s).real (Icc a b) ≤ (b - a) / (4 * s)`. -/
theorem logisticMeasure_real_Icc_le {s : ℝ} (hs : 0 < s) (m : ℝ) {a b : ℝ} (hab : a ≤ b) :
    (logisticMeasure m s).real (Icc a b) ≤ (b - a) / (4 * s) := by
  have hle := logisticMeasure_le_volume_mul hs m (S := Icc a b) measurableSet_Icc
  rw [Real.volume_Icc] at hle
  have hne : ENNReal.ofReal (1 / (4 * s)) * ENNReal.ofReal (b - a) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  rw [measureReal_def]
  calc
    (logisticMeasure m s (Icc a b)).toReal ≤
        (ENNReal.ofReal (1 / (4 * s)) * ENNReal.ofReal (b - a)).toReal :=
      ENNReal.toReal_mono hne hle
    _ = (1 / (4 * s)) * (b - a) := by
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
        ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
    _ = (b - a) / (4 * s) := by ring

/-- Anticoncentration for a logistic law on an open interval `(a, b)` with `a ≤ b`:
`(logisticMeasure m s).real (Ioo a b) ≤ (b - a) / (4 * s)`. -/
theorem logisticMeasure_real_Ioo_le {s : ℝ} (hs : 0 < s) (m : ℝ) {a b : ℝ} (hab : a ≤ b) :
    (logisticMeasure m s).real (Ioo a b) ≤ (b - a) / (4 * s) := by
  let _ := isProbabilityMeasure_logisticMeasure hs m
  exact (measureReal_mono Ioo_subset_Icc_self).trans (logisticMeasure_real_Icc_le hs m hab)

/-- Anticoncentration for a logistic law on a half-open interval `[a, b)` with `a ≤ b`:
`(logisticMeasure m s).real (Ico a b) ≤ (b - a) / (4 * s)`. -/
theorem logisticMeasure_real_Ico_le {s : ℝ} (hs : 0 < s) (m : ℝ) {a b : ℝ} (hab : a ≤ b) :
    (logisticMeasure m s).real (Ico a b) ≤ (b - a) / (4 * s) := by
  let _ := isProbabilityMeasure_logisticMeasure hs m
  exact (measureReal_mono Ico_subset_Icc_self).trans (logisticMeasure_real_Icc_le hs m hab)

/-- Anticoncentration for a logistic law on a half-open interval `(a, b]` with `a ≤ b`:
`(logisticMeasure m s).real (Ioc a b) ≤ (b - a) / (4 * s)`. -/
theorem logisticMeasure_real_Ioc_le {s : ℝ} (hs : 0 < s) (m : ℝ) {a b : ℝ} (hab : a ≤ b) :
    (logisticMeasure m s).real (Ioc a b) ≤ (b - a) / (4 * s) := by
  let _ := isProbabilityMeasure_logisticMeasure hs m
  exact (measureReal_mono Ioc_subset_Icc_self).trans (logisticMeasure_real_Icc_le hs m hab)

/-- Sharp anticoncentration for the difference of two independent shifted standard Gumbel
variables on an open interval `(a, b)` with `a ≤ b`:
`P.real {ω | Y₁ ω - Y₂ ω ∈ Ioo a b} ≤ (b - a) / 4`. -/
theorem measureReal_sub_mem_Ioo_le_quarter_of_gumbel {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y₁ Y₂ : Ω → ℝ} {b₁ b₂ a b : ℝ} (hY : IndepFun Y₁ Y₂ P)
    (hY₁ : HasLaw Y₁ (gumbelMeasure b₁ 1) P) (hY₂ : HasLaw Y₂ (gumbelMeasure b₂ 1) P)
    (hab : a ≤ b) :
    P.real {ω | Y₁ ω - Y₂ ω ∈ Ioo a b} ≤ (b - a) / 4 := by
  have hsub := hY.hasLaw_sub_gumbelMeasure one_pos hY₁ hY₂
  rw [hsub.measureReal_eq (p := fun t ↦ t ∈ Ioo a b) measurableSet_Ioo]
  change (logisticMeasure (b₁ - b₂) 1).real (Ioo a b) ≤ (b - a) / 4
  simpa only [mul_one] using logisticMeasure_real_Ioo_le one_pos (b₁ - b₂) hab

/-- Anticoncentration for the difference of two independent shifted standard Gumbel variables on
an open interval `(a, b)` with `a ≤ b`: `P.real {ω | Y₁ ω - Y₂ ω ∈ Ioo a b} ≤ (b - a) / 2`. -/
theorem measureReal_sub_mem_Ioo_le_of_gumbel {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y₁ Y₂ : Ω → ℝ} {b₁ b₂ a b : ℝ} (hY : IndepFun Y₁ Y₂ P)
    (hY₁ : HasLaw Y₁ (gumbelMeasure b₁ 1) P) (hY₂ : HasLaw Y₂ (gumbelMeasure b₂ 1) P)
    (hab : a ≤ b) :
    P.real {ω | Y₁ ω - Y₂ ω ∈ Ioo a b} ≤ (b - a) / 2 := by
  have h := measureReal_sub_mem_Ioo_le_quarter_of_gumbel hY hY₁ hY₂ hab
  linarith

/-- Sharp anticoncentration for the difference of two independent shifted standard Gumbel
variables on a closed interval `[a, b]` with `a ≤ b`:
`P.real {ω | Y₁ ω - Y₂ ω ∈ Icc a b} ≤ (b - a) / 4`. -/
theorem measureReal_sub_mem_Icc_le_quarter_of_gumbel {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y₁ Y₂ : Ω → ℝ} {b₁ b₂ a b : ℝ} (hY : IndepFun Y₁ Y₂ P)
    (hY₁ : HasLaw Y₁ (gumbelMeasure b₁ 1) P) (hY₂ : HasLaw Y₂ (gumbelMeasure b₂ 1) P)
    (hab : a ≤ b) :
    P.real {ω | Y₁ ω - Y₂ ω ∈ Icc a b} ≤ (b - a) / 4 := by
  have hsub := hY.hasLaw_sub_gumbelMeasure one_pos hY₁ hY₂
  rw [hsub.measureReal_eq (p := fun t ↦ t ∈ Icc a b) measurableSet_Icc]
  change (logisticMeasure (b₁ - b₂) 1).real (Icc a b) ≤ (b - a) / 4
  simpa only [mul_one] using logisticMeasure_real_Icc_le one_pos (b₁ - b₂) hab

/-- Anticoncentration for the difference of two independent shifted standard Gumbel variables on
a closed interval `[a, b]` with `a ≤ b`: `P.real {ω | Y₁ ω - Y₂ ω ∈ Icc a b} ≤ (b - a) / 2`. -/
theorem measureReal_sub_mem_Icc_le_of_gumbel {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y₁ Y₂ : Ω → ℝ} {b₁ b₂ a b : ℝ} (hY : IndepFun Y₁ Y₂ P)
    (hY₁ : HasLaw Y₁ (gumbelMeasure b₁ 1) P) (hY₂ : HasLaw Y₂ (gumbelMeasure b₂ 1) P)
    (hab : a ≤ b) :
    P.real {ω | Y₁ ω - Y₂ ω ∈ Icc a b} ≤ (b - a) / 2 := by
  have h := measureReal_sub_mem_Icc_le_quarter_of_gumbel hY hY₁ hY₂ hab
  linarith

/-- Sharp affine-scaled anticoncentration for the difference of independent shifted standard Gumbel
variables: for `0 < U`, `0 ≤ r`, and `g : ℝ`,
`P.real {ω | |g + U * (Y₁ ω - Y₂ ω)| < r} ≤ r / (2 * U)`. -/
theorem measureReal_abs_add_mul_sub_lt_le_half_of_gumbel {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y₁ Y₂ : Ω → ℝ} {b₁ b₂ U r : ℝ} (hY : IndepFun Y₁ Y₂ P)
    (hY₁ : HasLaw Y₁ (gumbelMeasure b₁ 1) P) (hY₂ : HasLaw Y₂ (gumbelMeasure b₂ 1) P)
    (hU : 0 < U) (hr : 0 ≤ r) (g : ℝ) :
    P.real {ω | |g + U * (Y₁ ω - Y₂ ω)| < r} ≤ r / (2 * U) := by
  have hset : {ω | |g + U * (Y₁ ω - Y₂ ω)| < r} =
      {ω | Y₁ ω - Y₂ ω ∈ Ioo ((-r - g) / U) ((r - g) / U)} := by
    ext ω
    simp only [mem_ofPred_eq, abs_lt, mem_Ioo, div_lt_iff₀ hU, lt_div_iff₀ hU]
    constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hab : (-r - g) / U ≤ (r - g) / U := div_le_div_of_nonneg_right (by linarith) hU.le
  rw [hset]
  have h := measureReal_sub_mem_Ioo_le_quarter_of_gumbel hY hY₁ hY₂ hab
  have hlen : ((r - g) / U - (-r - g) / U) / 4 = r / (2 * U) := by
    field_simp [hU.ne']
    ring
  rwa [hlen] at h

/-- Affine-scaled anticoncentration for the difference of independent shifted standard Gumbel
variables: for `0 < U`, `0 ≤ r`, and `g : ℝ`,
`P.real {ω | |g + U * (Y₁ ω - Y₂ ω)| < r} ≤ r / U`. -/
theorem measureReal_abs_add_mul_sub_lt_le_of_gumbel {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y₁ Y₂ : Ω → ℝ} {b₁ b₂ U r : ℝ} (hY : IndepFun Y₁ Y₂ P)
    (hY₁ : HasLaw Y₁ (gumbelMeasure b₁ 1) P) (hY₂ : HasLaw Y₂ (gumbelMeasure b₂ 1) P)
    (hU : 0 < U) (hr : 0 ≤ r) (g : ℝ) :
    P.real {ω | |g + U * (Y₁ ω - Y₂ ω)| < r} ≤ r / U := by
  have h := measureReal_abs_add_mul_sub_lt_le_half_of_gumbel hY hY₁ hY₂ hU hr g
  have hle : r / (2 * U) ≤ r / U := by
    have : r / (2 * U) = (1 / 2) * (r / U) := by ring
    rw [this]
    have hnn : 0 ≤ r / U := div_nonneg hr hU.le
    linarith
  exact h.trans hle

end LogisticAnticoncentration

/-! ### Truncated standard Gumbel distribution and product conditioning -/

section TruncatedGumbelAndConditioning

/-- The `A`-truncated standard Gumbel distribution, obtained by conditioning the standard Gumbel
measure `gumbelMeasure 0 1` on the closed interval `[-A, A]`. For `A ≤ 0`, the conditioning set
has zero standard Gumbel measure and the measure vanishes. -/
def truncatedGumbelMeasure (A : ℝ) : Measure ℝ :=
  (gumbelMeasure 0 1)[|Icc (-A) A]

/-- Definitional unfolding of `truncatedGumbelMeasure`. -/
theorem truncatedGumbelMeasure_def (A : ℝ) :
    truncatedGumbelMeasure A = (gumbelMeasure 0 1)[|Icc (-A) A] :=
  rfl

/-- Explicit set evaluation of `truncatedGumbelMeasure A`. -/
theorem truncatedGumbelMeasure_apply (A : ℝ) (s : Set ℝ) :
    truncatedGumbelMeasure A s =
      (gumbelMeasure 0 1 (Icc (-A) A))⁻¹ * gumbelMeasure 0 1 (Icc (-A) A ∩ s) := by
  rw [truncatedGumbelMeasure_def, cond_apply measurableSet_Icc]

/-- For nonpositive truncation level `A ≤ 0`, `truncatedGumbelMeasure A` is the zero measure. -/
@[simp]
theorem truncatedGumbelMeasure_of_nonpos {A : ℝ} (hA : A ≤ 0) :
    truncatedGumbelMeasure A = 0 := by
  rw [truncatedGumbelMeasure_def]
  apply cond_eq_zero_of_meas_eq_zero
  rcases hA.lt_or_eq with hlt | rfl
  · rw [Icc_eq_empty (by linarith), measure_empty]
  · rw [neg_zero, Icc_self, gumbelMeasure_eq_withDensity]
    exact withDensity_absolutelyContinuous volume _ (measure_singleton 0)

/-- For every `A > 0`, `truncatedGumbelMeasure A` is a probability measure. -/
theorem isProbabilityMeasure_truncatedGumbelMeasure {A : ℝ} (hA : 0 < A) :
    IsProbabilityMeasure (truncatedGumbelMeasure A) := by
  rw [truncatedGumbelMeasure_def]
  let _ := isProbabilityMeasure_gumbelMeasure one_pos 0
  exact cond_isProbabilityMeasure (gumbelMeasure_Icc_ne_zero hA)

/-- Almost every point under `truncatedGumbelMeasure A` satisfies `|x| ≤ A`. -/
theorem ae_abs_le_truncatedGumbelMeasure (A : ℝ) :
    ∀ᵐ x ∂truncatedGumbelMeasure A, |x| ≤ A := by
  rw [truncatedGumbelMeasure_def]
  exact ae_cond_of_forall_mem measurableSet_Icc fun _ hx ↦ abs_le.mpr hx

/-- For every `A > 0`, `truncatedGumbelMeasure A` assigns full mass `1` to `[-A, A]`. -/
@[simp]
theorem truncatedGumbelMeasure_Icc_eq_one {A : ℝ} (hA : 0 < A) :
    truncatedGumbelMeasure A (Icc (-A) A) = 1 := by
  rw [truncatedGumbelMeasure_def]
  let _ := isProbabilityMeasure_gumbelMeasure one_pos 0
  exact cond_apply_self (gumbelMeasure_Icc_ne_zero hA) (measure_ne_top _ _)

/-- For every `A : ℝ`, `truncatedGumbelMeasure A` assigns measure zero to the complement of
`[-A, A]`. -/
@[simp]
theorem truncatedGumbelMeasure_compl_Icc_eq_zero (A : ℝ) :
    truncatedGumbelMeasure A (Icc (-A) A)ᶜ = 0 := by
  rw [truncatedGumbelMeasure_apply, inter_compl_self, measure_empty, mul_zero]

/-- Conditioning a finite product of probability measures on a measurable product rectangle
`Set.univ.pi S` of positive coordinate masses yields the product of the coordinatewise conditional
probability measures. -/
theorem cond_pi_univ_pi_eq_pi_cond {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] {μ : ∀ i, Measure (α i)}
    [∀ i, IsProbabilityMeasure (μ i)] {S : ∀ i, Set (α i)}
    (hSm : ∀ i, MeasurableSet (S i)) (hS0 : ∀ i, μ i (S i) ≠ 0) :
    (Measure.pi μ)[|Set.univ.pi S] = Measure.pi (fun i ↦ (μ i)[|S i]) := by
  let _ : ∀ i, IsProbabilityMeasure ((μ i)[|S i]) :=
    fun i ↦ cond_isProbabilityMeasure (hS0 i)
  refine (Measure.pi_eq fun t _ ↦ ?_).symm
  rw [cond_apply (MeasurableSet.univ_pi hSm), ← Set.pi_inter_distrib,
    Measure.pi_pi, Measure.pi_pi,
    ENNReal.prod_inv_distrib (fun _ _ i _ _ ↦ Or.inr (measure_ne_top (μ i) (S i))),
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [cond_apply (hSm i)]

/-- Conditioning a finite mutually independent family `(ζ i)_i` on the product event
`⋂ i, ζ i ⁻¹' S i` preserves the product structure: the joint law under `P[|⋂ i, ζ i ⁻¹' S i]`
is `Measure.pi (fun i ↦ (μ i)[|S i])`. -/
theorem hasLaw_pi_cond_biInter {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {P : Measure Ω}
    {α : ι → Type*} [∀ i, MeasurableSpace (α i)] {μ : ∀ i, Measure (α i)}
    [∀ i, IsProbabilityMeasure (μ i)] {ζ : ∀ i, Ω → α i} {S : ∀ i, Set (α i)}
    (hindep : iIndepFun ζ P) (hlaw : ∀ i, HasLaw (ζ i) (μ i) P)
    (hSm : ∀ i, MeasurableSet (S i)) (hS0 : ∀ i, μ i (S i) ≠ 0) :
    HasLaw (fun ω i ↦ ζ i ω) (Measure.pi fun i ↦ (μ i)[|S i]) (P[|⋂ i, ζ i ⁻¹' S i]) := by
  let _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  let Z : Ω → ∀ i, α i := fun ω i ↦ ζ i ω
  have hZ : HasLaw Z (Measure.pi μ) P := hindep.hasLaw_pi hlaw
  let Z' : Ω → ∀ i, α i := hZ.aemeasurable.mk Z
  have hZ'_meas : Measurable Z' := hZ.aemeasurable.measurable_mk
  have hZZ' : Z =ᵐ[P] Z' := hZ.aemeasurable.ae_eq_mk
  have hCeq : (⋂ i, ζ i ⁻¹' S i) = Z ⁻¹' Set.univ.pi S := by
    ext ω
    simp [Z]
  let C' : Set Ω := Z' ⁻¹' Set.univ.pi S
  have hC'_meas : MeasurableSet C' := hZ'_meas (MeasurableSet.univ_pi hSm)
  have hCC' : (⋂ i, ζ i ⁻¹' S i) =ᵐ[P] C' := by
    rw [hCeq]
    filter_upwards [hZZ'] with ω hω
    simp [C', hω]
  have hcond_eq : P[|⋂ i, ζ i ⁻¹' S i] = P[|C'] := by
    simp only [ProbabilityTheory.cond, measure_congr hCC', Measure.restrict_congr_set hCC']
  refine ⟨hZ.aemeasurable.mono_ac cond_absolutelyContinuous, ?_⟩
  have hZZ'_cond : Z =ᵐ[P[|⋂ i, ζ i ⁻¹' S i]] Z' := cond_absolutelyContinuous.ae_eq hZZ'
  rw [Measure.map_congr hZZ'_cond, hcond_eq, ← cond_pi_univ_pi_eq_pi_cond hSm hS0]
  ext t ht
  rw [Measure.map_apply hZ'_meas ht, cond_apply hC'_meas, cond_apply (MeasurableSet.univ_pi hSm)]
  have hinter : C' ∩ Z' ⁻¹' t = Z' ⁻¹' (Set.univ.pi S ∩ t) := rfl
  rw [hinter, ← Measure.map_apply hZ'_meas (MeasurableSet.univ_pi hSm),
    ← Measure.map_apply hZ'_meas ((MeasurableSet.univ_pi hSm).inter ht),
    ← Measure.map_congr hZZ', hZ.map_eq]

/-- Under product-set conditioning `C := ⋂ i, ζ i ⁻¹' S i` of a finite independent family,
each coordinate `ζ i` has marginal law `(μ i)[|S i]`. -/
theorem hasLaw_cond_biInter {ι Ω : Type*} [Finite ι] [MeasurableSpace Ω] {P : Measure Ω}
    {α : ι → Type*} [∀ i, MeasurableSpace (α i)] {μ : ∀ i, Measure (α i)}
    [∀ i, IsProbabilityMeasure (μ i)] {ζ : ∀ i, Ω → α i} {S : ∀ i, Set (α i)}
    (hindep : iIndepFun ζ P) (hlaw : ∀ i, HasLaw (ζ i) (μ i) P)
    (hSm : ∀ i, MeasurableSet (S i)) (hS0 : ∀ i, μ i (S i) ≠ 0) :
    ∀ i, HasLaw (ζ i) ((μ i)[|S i]) (P[|⋂ i, ζ i ⁻¹' S i]) := by
  let _ := Fintype.ofFinite ι
  let _ : ∀ i, IsProbabilityMeasure ((μ i)[|S i]) :=
    fun i ↦ cond_isProbabilityMeasure (hS0 i)
  have hpi := hasLaw_pi_cond_biInter hindep hlaw hSm hS0
  intro i
  exact (measurePreserving_eval (fun j ↦ (μ j)[|S j]) i).hasLaw.comp hpi

/-- Under product-set conditioning `C := ⋂ i, ζ i ⁻¹' S i`, a finite independent family `(ζ i)_i`
remains mutually independent. -/
theorem iIndepFun_cond_biInter {ι Ω : Type*} [Finite ι] [MeasurableSpace Ω] {P : Measure Ω}
    {α : ι → Type*} [∀ i, MeasurableSpace (α i)] {μ : ∀ i, Measure (α i)}
    [∀ i, IsProbabilityMeasure (μ i)] {ζ : ∀ i, Ω → α i} {S : ∀ i, Set (α i)}
    (hindep : iIndepFun ζ P) (hlaw : ∀ i, HasLaw (ζ i) (μ i) P)
    (hSm : ∀ i, MeasurableSet (S i)) (hS0 : ∀ i, μ i (S i) ≠ 0) :
    iIndepFun ζ (P[|⋂ i, ζ i ⁻¹' S i]) := by
  let _ := Fintype.ofFinite ι
  let _ : ∀ i, IsProbabilityMeasure ((μ i)[|S i]) :=
    fun i ↦ cond_isProbabilityMeasure (hS0 i)
  have hpi := hasLaw_pi_cond_biInter hindep hlaw hSm hS0
  let _ : IsProbabilityMeasure (P[|⋂ i, ζ i ⁻¹' S i]) := hpi.isProbabilityMeasure
  exact (iIndepFun_iff_hasLaw_pi_pi (hasLaw_cond_biInter hindep hlaw hSm hS0)).mpr hpi

/-- Conditioning a finite family of independent standard Gumbel variables on
`⋂ i, {ω | |ζ i ω| ≤ A}` (for `A > 0`) gives joint product law
`Measure.pi (fun _ ↦ truncatedGumbelMeasure A)`. -/
theorem hasLaw_pi_cond_abs_le_gumbel {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {P : Measure Ω} {ζ : ι → Ω → ℝ} {A : ℝ} (hA : 0 < A) (hindep : iIndepFun ζ P)
    (hlaw : ∀ i, HasLaw (ζ i) (gumbelMeasure 0 1) P) :
    HasLaw (fun ω i ↦ ζ i ω) (Measure.pi fun _ : ι ↦ truncatedGumbelMeasure A)
      (P[|⋂ i, {ω | |ζ i ω| ≤ A}]) := by
  let _ := isProbabilityMeasure_gumbelMeasure one_pos 0
  have hset : (⋂ i, {ω | |ζ i ω| ≤ A}) = ⋂ i, ζ i ⁻¹' Icc (-A) A := by
    ext ω
    simp [abs_le]
  rw [hset]
  simpa [truncatedGumbelMeasure_def] using hasLaw_pi_cond_biInter hindep hlaw
    (S := fun _ : ι ↦ Icc (-A) A) (fun _ ↦ measurableSet_Icc)
    (fun _ ↦ gumbelMeasure_Icc_ne_zero hA)

/-- Conditionally on `⋂ i, {ω | |ζ i ω| ≤ A}` (for `A > 0`), each coordinate of a finite
independent standard Gumbel family has the `A`-truncated standard Gumbel law. -/
theorem hasLaw_cond_abs_le_gumbel {ι Ω : Type*} [Finite ι] [MeasurableSpace Ω]
    {P : Measure Ω} {ζ : ι → Ω → ℝ} {A : ℝ} (hA : 0 < A) (hindep : iIndepFun ζ P)
    (hlaw : ∀ i, HasLaw (ζ i) (gumbelMeasure 0 1) P) :
    ∀ i, HasLaw (ζ i) (truncatedGumbelMeasure A) (P[|⋂ i, {ω | |ζ i ω| ≤ A}]) := by
  let _ := isProbabilityMeasure_gumbelMeasure one_pos 0
  have hset : (⋂ i, {ω | |ζ i ω| ≤ A}) = ⋂ i, ζ i ⁻¹' Icc (-A) A := by
    ext ω
    simp [abs_le]
  rw [hset]
  simpa [truncatedGumbelMeasure_def] using hasLaw_cond_biInter hindep hlaw
    (S := fun _ : ι ↦ Icc (-A) A) (fun _ ↦ measurableSet_Icc)
    (fun _ ↦ gumbelMeasure_Icc_ne_zero hA)

/-- Conditionally on `⋂ i, {ω | |ζ i ω| ≤ A}` (for `A > 0`), a finite family of independent
standard Gumbel variables remains mutually independent. -/
theorem iIndepFun_cond_abs_le_gumbel {ι Ω : Type*} [Finite ι] [MeasurableSpace Ω]
    {P : Measure Ω} {ζ : ι → Ω → ℝ} {A : ℝ} (hA : 0 < A) (hindep : iIndepFun ζ P)
    (hlaw : ∀ i, HasLaw (ζ i) (gumbelMeasure 0 1) P) :
    iIndepFun ζ (P[|⋂ i, {ω | |ζ i ω| ≤ A}]) := by
  let _ := isProbabilityMeasure_gumbelMeasure one_pos 0
  have hset : (⋂ i, {ω | |ζ i ω| ≤ A}) = ⋂ i, ζ i ⁻¹' Icc (-A) A := by
    ext ω
    simp [abs_le]
  rw [hset]
  exact iIndepFun_cond_biInter hindep hlaw (S := fun _ : ι ↦ Icc (-A) A)
    (fun _ ↦ measurableSet_Icc) (fun _ ↦ gumbelMeasure_Icc_ne_zero hA)

/-- Elementary conditional probability upper bound: for any finite measure `P` and event `C` with
`0 < P.real C`, `(P[|C]).real B ≤ P.real B / P.real C`. -/
theorem measureReal_cond_le_div {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {C B : Set Ω} (hC : 0 < P.real C) :
    (P[|C]).real B ≤ P.real B / P.real C := by
  rw [measureReal_def, ProbabilityTheory.cond, smul_apply, smul_eq_mul,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ← measureReal_def, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left
    (ENNReal.toReal_mono (measure_ne_top P B) (Measure.restrict_le_self B))
    (inv_nonneg.mpr hC.le)

end TruncatedGumbelAndConditioning

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Non-vacuity witness: the standard Gumbel density evaluates to `(Real.exp 1)⁻¹` at `0`. -/
theorem gumbelPDFReal_std_zero_eq :
    gumbelPDFReal 0 1 0 = (Real.exp 1)⁻¹ :=
  gumbelPDFReal_std_self 0

/-- Truncation boundary witness: `truncatedGumbelMeasure 1` assigns mass `0` to `(1, ∞)`. -/
theorem truncatedGumbelMeasure_one_Ioi_eq_zero :
    truncatedGumbelMeasure 1 (Ioi 1) = 0 := by
  rw [truncatedGumbelMeasure_apply]
  have hinter : Icc (-1 : ℝ) 1 ∩ Ioi 1 = ∅ := by
    ext x
    simp only [mem_inter_iff, mem_Icc, mem_Ioi, mem_empty_iff_false, iff_false, not_and]
    intro hx hgt
    linarith [hx.2]
  rw [hinter, measure_empty, mul_zero]

/-- Sharpness witness: the untruncated standard Gumbel measure assigns strictly positive mass to
`(1, ∞)`. -/
theorem gumbelMeasure_std_Ioi_one_pos :
    0 < gumbelMeasure 0 1 (Ioi 1) := by
  let _ := isProbabilityMeasure_gumbelMeasure one_pos 0
  rw [← compl_Iic, measure_compl measurableSet_Iic (measure_ne_top _ _), measure_univ,
    gumbelMeasure_Iic one_pos 0 1]
  refine tsub_pos_of_lt ?_
  rw [← ENNReal.ofReal_one]
  refine (ENNReal.ofReal_lt_ofReal_iff one_pos).mpr ?_
  rw [Real.exp_lt_one_iff]
  exact neg_neg_of_pos (Real.exp_pos _)

/-- Separation witness: the `1`-truncated standard Gumbel measure is distinct from the untruncated
standard Gumbel measure. -/
theorem truncatedGumbelMeasure_one_ne_gumbelMeasure :
    truncatedGumbelMeasure 1 ≠ gumbelMeasure 0 1 := by
  intro h
  have hpos := gumbelMeasure_std_Ioi_one_pos
  rw [← h, truncatedGumbelMeasure_one_Ioi_eq_zero] at hpos
  exact lt_irrefl 0 hpos

end Witnesses

end ProbabilityTheory
