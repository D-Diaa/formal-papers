/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import PaperLib.Analysis.HarmonicAnalysis.MuckenhouptWeight.CubeEquivalence

import Mathlib.Analysis.MeanInequalitiesPow
import PaperLib.Analysis.HarmonicAnalysis.MuckenhouptWeight.WeightedMaximal

/-!
# Muckenhoupt Cube Duality and Weighted Local Integrability

This module establishes two foundational properties of Muckenhoupt `A_p` weights under standard
Lean axioms:

1. **Conjugate-exponent `1 - q` duality and Euclidean cube monotonicity**: for Hölder-conjugate
   exponents `p, q` (`1/p + 1/q = 1`), the dual weight `w ^ (1 - q)` satisfies exact characteristic
   duality `[w ^ (1 - q)]_{A_q} = [w]_{A_p} ^ (q - 1)` and class equivalence both on general
   pseudometric measure spaces and for axis-aligned cube Muckenhoupt weights on
   `EuclideanSpace ℝ (Fin n)`, together with the cube inclusions `A_1 ⊆ A_r ⊆ A_s` (`1 < r ≤ s`).
2. **Weighted `L^p(w) ⊆ L^1_{loc}(μ)` local integrability**: on any Borel pseudometric space
   `(X, μ)` with `w ∈ A_p(μ)` (`1 < p`), every `f ∈ L^p(X, μ.withDensity w)` is `μ`-integrable on
   every open ball of finite `μ`-measure, and hence locally `μ`-integrable when `μ` is locally
   finite.

## Main results

- `PaperLib.Analysis.HarmonicAnalysis.muckenhouptConst_rpow_one_sub_eq`,
  `PaperLib.Analysis.HarmonicAnalysis.isMuckenhouptWeight_rpow_one_sub_iff`: conjugate-exponent
  `w ^ (1 - q)` characteristic identity and `A_p`/`A_q` duality on pseudometric measure spaces.
- `PaperLib.Analysis.HarmonicAnalysis.cubeMuckenhouptConst_dual_eq`,
  `PaperLib.Analysis.HarmonicAnalysis.isCubeMuckenhouptWeight_dual_iff`: exact Euclidean cube
  Muckenhoupt characteristic duality and class equivalence.
- `PaperLib.Analysis.HarmonicAnalysis.isCubeMuckenhouptWeight_of_isCubeMuckenhouptOne`,
  `PaperLib.Analysis.HarmonicAnalysis.isCubeMuckenhouptWeight_mono_exponent`: Euclidean cube
  inclusions `A_1 ⊆ A_p ⊆ A_q` (`n ≥ 1`, `1 < p ≤ q`).
- `PaperLib.Analysis.HarmonicAnalysis.absolutelyContinuous_of_ae_pos_withDensity`: absolute
  continuity `μ ≪ μ.withDensity w` for `μ`-almost-everywhere strictly positive measurable weights.
- `PaperLib.Analysis.HarmonicAnalysis.integrableOn_ball_of_isMuckenhouptWeight`,
  `PaperLib.Analysis.HarmonicAnalysis.integrableOn_ball_of_memLp_withDensity`,
  `PaperLib.Analysis.HarmonicAnalysis.locallyIntegrable_of_isMuckenhouptWeight`,
  `PaperLib.Analysis.HarmonicAnalysis.locallyIntegrable_of_memLp_withDensity`: ball integrability
  and local integrability `L^p(w) ⊆ L^1_{loc}(μ)` for `w ∈ A_p(μ)`.

## References

- L. Grafakos, *Classical Fourier Analysis*, 3rd Edition, Graduate Texts in Mathematics 249,
  Springer, New York, 2014, Section 7.1, Proposition 7.1.5, doi:10.1007/978-1-4939-1194-3.
- R. R. Coifman and C. Fefferman, *Weighted norm inequalities for maximal functions and singular
  integrals*, Studia Math. 51 (1974), 241–250, doi:10.4064/sm-51-3-241-250.
- R. Hunt, B. Muckenhoupt, and R. Wheeden, *Weighted norm inequalities for the conjugate function
  and Hilbert transform*, Trans. Amer. Math. Soc. 176 (1973), 227–251,
  doi:10.1090/s0002-9947-1973-0312139-8.

## Tags

Muckenhoupt weight, cube Muckenhoupt class, weight duality, weighted Lp space, local integrability
-/

public section

namespace PaperLib.Analysis.HarmonicAnalysis

open Set Filter Metric Topology MeasureTheory
open scoped NNReal ENNReal

/-! ### Section 1: Conjugate-Exponent `1 - q` Duality and Euclidean Cube Monotonicity -/

section CubeDualityAndMonotonicity

private lemma one_sub_eq_neg_one_div_sub_one {p q : ℝ} (hpq : p.HolderConjugate q) :
    1 - q = -(1 / (p - 1)) := by
  have hp1 : p - 1 ≠ 0 := hpq.sub_one_pos.ne'
  have hmul : (p - 1) * (q - 1) = 1 := by nlinarith [hpq.mul_eq_add]
  field_simp [hp1]
  linarith [hmul]

/-- Exact ball Muckenhoupt characteristic identity `[w ^ (1 - q)]_{A_q(μ)} = [w]_{A_p(μ)} ^ (q - 1)`
for Hölder-conjugate exponents `p, q`. -/
theorem muckenhouptConst_rpow_one_sub_eq {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    {μ : Measure X} {p q : ℝ} (hpq : p.HolderConjugate q) {w : X → ℝ≥0∞}
    (hw : ∀ᵐ x ∂μ, 0 < w x ∧ w x < ∞) :
    muckenhouptConst μ q (fun x ↦ w x ^ (1 - q)) = muckenhouptConst μ p w ^ (q - 1) := by
  simpa only [one_sub_eq_neg_one_div_sub_one hpq] using muckenhouptConst_dual_eq hpq hw

/-- Conjugate-exponent duality `w ^ (1 - q) ∈ A_q(μ) ↔ w ∈ A_p(μ)` for Hölder-conjugate exponents
`p, q` on a pseudometric measure space. -/
theorem isMuckenhouptWeight_rpow_one_sub_iff {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    {μ : Measure X} {p q : ℝ} (hpq : p.HolderConjugate q) {w : X → ℝ≥0∞}
    (hw_meas : AEMeasurable w μ) (hw : ∀ᵐ x ∂μ, 0 < w x ∧ w x < ∞) :
    IsMuckenhouptWeight μ q (fun x ↦ w x ^ (1 - q)) ↔ IsMuckenhouptWeight μ p w := by
  simpa only [one_sub_eq_neg_one_div_sub_one hpq] using isMuckenhouptWeight_dual_iff hpq hw_meas hw

/-- Exact Euclidean cube Muckenhoupt characteristic duality:
`cubeMuckenhouptConst q (fun x ↦ w x ^ (1 - q)) = cubeMuckenhouptConst p w ^ (q - 1)`. -/
theorem cubeMuckenhouptConst_dual_eq {n : ℕ} {p q : ℝ} (hpq : p.HolderConjugate q)
    {w : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hw : ∀ᵐ x ∂volume, 0 < w x ∧ w x < ∞) :
    cubeMuckenhouptConst q (fun x ↦ w x ^ (1 - q)) = cubeMuckenhouptConst p w ^ (q - 1) := by
  have hq1 : 0 < q - 1 := hpq.symm.sub_one_pos
  have hmul1 : (p - 1) * (q - 1) = 1 := by nlinarith [hpq.mul_eq_add]
  have hexp : 1 - q = -(1 / (p - 1)) := one_sub_eq_neg_one_div_sub_one hpq
  let σ : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := fun x ↦ w x ^ (1 - q)
  have hdual_inv : (fun y ↦ σ y ^ (-(1 / (q - 1)))) =ᵐ[volume] w := by
    filter_upwards [hw] with y _
    dsimp only [σ]
    rw [hexp, ← ENNReal.rpow_mul,
      show -(1 / (p - 1)) * -(1 / (q - 1)) = 1 by
        rw [neg_mul_neg, one_div_mul_one_div, hmul1, div_one],
      ENNReal.rpow_one]
  rw [cubeMuckenhouptConst_def, cubeMuckenhouptConst_def, ENNReal.iSup_rpow_of_pos hq1]
  refine iSup_congr fun x ↦ ?_
  rw [ENNReal.iSup_rpow_of_pos hq1]
  refine iSup_congr fun r ↦ ?_
  rw [ENNReal.iSup_rpow_of_pos hq1]
  refine iSup_congr fun _ ↦ ?_
  rw [show (fun y ↦ (w y ^ (1 - q)) ^ (-(1 / (q - 1)))) =
      fun y ↦ σ y ^ (-(1 / (q - 1))) from rfl,
    laverage_congr (ae_restrict_of_ae hdual_inv), ENNReal.mul_rpow_of_nonneg _ _ hq1.le,
    ← ENNReal.rpow_mul, hmul1, ENNReal.rpow_one, mul_comm, hexp]

/-- Euclidean cube Muckenhoupt weight duality (`n ≥ 1`):
`IsCubeMuckenhouptWeight q (fun x ↦ w x ^ (1 - q)) ↔ IsCubeMuckenhouptWeight p w`
for Hölder-conjugate exponents `p, q`. -/
theorem isCubeMuckenhouptWeight_dual_iff {n : ℕ} [NeZero n] {p q : ℝ} (hpq : p.HolderConjugate q)
    {w : EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hw_meas : AEMeasurable w volume) (hw : ∀ᵐ x ∂volume, 0 < w x ∧ w x < ∞) :
    IsCubeMuckenhouptWeight q (fun x ↦ w x ^ (1 - q)) ↔ IsCubeMuckenhouptWeight p w := by
  have hp : 1 < p := (Real.holderConjugate_iff.mp hpq).1
  have hq : 1 < q := (Real.holderConjugate_iff.mp hpq.symm).1
  rw [isCubeMuckenhouptWeight_iff_isMuckenhouptWeight hq,
    isCubeMuckenhouptWeight_iff_isMuckenhouptWeight hp]
  exact isMuckenhouptWeight_rpow_one_sub_iff hpq hw_meas hw

/-- Euclidean cube Muckenhoupt inclusion `A_1 ⊆ A_p` (`n ≥ 1`, `1 < p`). -/
theorem isCubeMuckenhouptWeight_of_isCubeMuckenhouptOne {n : ℕ} [NeZero n] {p : ℝ} (hp : 1 < p)
    {w : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (h1 : IsCubeMuckenhouptOne w) :
    IsCubeMuckenhouptWeight p w :=
  (isCubeMuckenhouptWeight_iff_isMuckenhouptWeight hp).mpr
    ((isCubeMuckenhouptOne_iff_isMuckenhouptOne.mp h1).isMuckenhouptWeight hp)

/-- Euclidean cube Muckenhoupt exponent monotonicity `A_p ⊆ A_q` (`n ≥ 1`, `1 < p ≤ q`). -/
theorem isCubeMuckenhouptWeight_mono_exponent {n : ℕ} [NeZero n] {p q : ℝ}
    (hp : 1 < p) (hpq : p ≤ q) {w : EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hw : IsCubeMuckenhouptWeight p w) :
    IsCubeMuckenhouptWeight q w :=
  (isCubeMuckenhouptWeight_iff_isMuckenhouptWeight (hp.trans_le hpq)).mpr
    (((isCubeMuckenhouptWeight_iff_isMuckenhouptWeight hp).mp hw).mono_exponent hp hpq)

end CubeDualityAndMonotonicity

/-! ### Section 2: Weighted `L^p(w) ⊆ L^1_{loc}(μ)` Local Integrability -/

section LocalIntegrability

/-- If `w : X → ℝ≥0∞` is `μ`-almost-everywhere measurable and `0 < w y` `μ`-almost everywhere,
then `μ` is absolutely continuous with respect to `μ.withDensity w`. -/
theorem absolutelyContinuous_of_ae_pos_withDensity {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {w : X → ℝ≥0∞} (hw_meas : AEMeasurable w μ)
    (hw_pos : ∀ᵐ y ∂μ, 0 < w y) : μ ≪ μ.withDensity w := by
  refine Measure.AbsolutelyContinuous.mk fun s hs hzero ↦ ?_
  rw [withDensity_apply _ hs, lintegral_eq_zero_iff' hw_meas.restrict] at hzero
  have hfalse : ∀ᵐ _ ∂μ.restrict s, False := by
    filter_upwards [hzero, ae_restrict_of_ae hw_pos] with y hy0 hypos
    exact hypos.ne' hy0
  rw [ae_iff] at hfalse
  have huniv : μ.restrict s Set.univ = 0 := by
    convert hfalse using 2; ext _; simp
  simpa only [Measure.restrict_apply_univ] using huniv

/-- Weighted `L^p(w)` implies local ball integrability: if `w ∈ A_p(μ)` (`1 < p`),
`μ (Metric.ball x r) < ∞` (`r > 0`), and `∫⁻ y, ‖f y‖ₑ ^ p * w y ∂μ < ∞`, then `f` is
`μ`-integrable on `Metric.ball x r`. -/
theorem integrableOn_ball_of_isMuckenhouptWeight {X E : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] [NormedAddCommGroup E]
    {μ : Measure X} {p : ℝ} (hp : 1 < p) {w : X → ℝ≥0∞} (hw : IsMuckenhouptWeight μ p w)
    {x : X} {r : ℝ} (hr : 0 < r) (hB_top : μ (Metric.ball x r) < ∞)
    {f : X → E} (hf_meas : AEStronglyMeasurable f μ)
    (hf_lp : ∫⁻ y, ‖f y‖ₑ ^ p * w y ∂μ < ∞) :
    IntegrableOn f (Metric.ball x r) μ := by
  obtain ⟨hw_meas, hw_pos, _⟩ := isMuckenhouptWeight_iff.mp hw
  have hpq : p.HolderConjugate (Real.conjExponent p) := Real.HolderConjugate.conjExponent hp
  set q : ℝ := Real.conjExponent p
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hq : 1 < q := (Real.holderConjugate_iff.mp hpq.symm).1
  have h_eq : (fun y ↦ ‖f y‖ₑ) =ᵐ[μ.restrict (Metric.ball x r)]
      fun y ↦ (‖f y‖ₑ * w y ^ (1 / p)) * w y ^ (-(1 / p)) := by
    filter_upwards [ae_restrict_of_ae hw_pos] with y ⟨hy0, hy_top⟩
    rw [mul_assoc, ← ENNReal.rpow_add _ _ hy0.ne' hy_top.ne, add_neg_cancel,
      ENNReal.rpow_zero, mul_one]
  have hg1_meas : AEMeasurable (fun y ↦ ‖f y‖ₑ * w y ^ (1 / p)) (μ.restrict (Metric.ball x r)) :=
    hf_meas.restrict.eNorm.mul (hw_meas.restrict.pow_const _)
  have hg2_meas : AEMeasurable (fun y ↦ w y ^ (-(1 / p))) (μ.restrict (Metric.ball x r)) :=
    hw_meas.restrict.pow_const _
  have h_holder := ENNReal.lintegral_mul_le_Lp_mul_Lq (μ.restrict (Metric.ball x r))
    hpq hg1_meas hg2_meas
  have h_fac1_eq : (fun y ↦ (‖f y‖ₑ * w y ^ (1 / p)) ^ p) =
      fun y ↦ ‖f y‖ₑ ^ p * w y := by
    ext y
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le, ← ENNReal.rpow_mul,
      one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one]
  have h_fac2_eq : (fun y ↦ (w y ^ (-(1 / p))) ^ q) =
      fun y ↦ w y ^ (-(1 / (p - 1))) := by
    ext y
    rw [← ENNReal.rpow_mul]
    congr 1
    have hp1 : p - 1 ≠ 0 := hpq.sub_one_pos.ne'
    have hmul : (p - 1) * (q - 1) = 1 := by nlinarith [hpq.mul_eq_add]
    have hq_eq : q = p / (p - 1) := by
      field_simp [hp1]; linarith [hmul]
    rw [hq_eq]
    field_simp [hp_pos.ne', hp1]
  have h_int1_lt : ∫⁻ y in Metric.ball x r, (‖f y‖ₑ * w y ^ (1 / p)) ^ p ∂μ < ∞ := by
    rw [h_fac1_eq]
    exact (setLIntegral_le_lintegral (Metric.ball x r) _).trans_lt hf_lp
  have hw_dual : IsMuckenhouptWeight μ q (fun y ↦ w y ^ (-(1 / (p - 1)))) :=
    (isMuckenhouptWeight_dual_iff hpq hw_meas hw_pos).mpr hw
  have h_int2_lt : ∫⁻ y in Metric.ball x r, (w y ^ (-(1 / p))) ^ q ∂μ < ∞ := by
    rw [h_fac2_eq, ← withDensity_apply _ measurableSet_ball]
    exact hw_dual.withDensity_ball_lt_top hq hr hB_top
  refine ⟨hf_meas.restrict, ?_⟩
  rw [HasFiniteIntegral, lintegral_congr_ae h_eq]
  exact h_holder.trans_lt (ENNReal.mul_lt_top
    (ENNReal.rpow_lt_top_of_nonneg (by positivity) h_int1_lt.ne)
    (ENNReal.rpow_lt_top_of_nonneg (by positivity) h_int2_lt.ne))

/-- `MemLp` form of weighted ball integrability: if `w ∈ A_p(μ)` (`1 < p`), `r > 0`,
`μ (Metric.ball x r) < ∞`, and `MemLp f (ENNReal.ofReal p) (μ.withDensity w)`, then `f` is
`μ`-integrable on `Metric.ball x r`. -/
theorem integrableOn_ball_of_memLp_withDensity {X E : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] [NormedAddCommGroup E]
    {μ : Measure X} {p : ℝ} (hp : 1 < p) {w : X → ℝ≥0∞} (hw : IsMuckenhouptWeight μ p w)
    {x : X} {r : ℝ} (hr : 0 < r) (hB_top : μ (Metric.ball x r) < ∞)
    {f : X → E} (hf : MemLp f (ENNReal.ofReal p) (μ.withDensity w)) :
    IntegrableOn f (Metric.ball x r) μ := by
  obtain ⟨hw_meas, hw_pos, _⟩ := isMuckenhouptWeight_iff.mp hw
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hac : μ ≪ μ.withDensity w :=
    absolutelyContinuous_of_ae_pos_withDensity hw_meas (hw_pos.mono fun _ h ↦ h.1)
  have hf_meas : AEStronglyMeasurable f μ := hf.aestronglyMeasurable.mono_ac hac
  have h_lp_ne0 : ENNReal.ofReal p ≠ 0 := by
    simpa [ENNReal.ofReal_eq_zero] using hp_pos
  have h_eLp : eLpNorm f (ENNReal.ofReal p) (μ.withDensity w) < ∞ := hf.eLpNorm_lt_top
  rw [eLpNorm_eq_eLpNorm' h_lp_ne0 ENNReal.ofReal_ne_top hf.aestronglyMeasurable,
    eLpNorm'_eq_lintegral_eNorm, ENNReal.toReal_ofReal hp_pos.le] at h_eLp
  have h_lint_w : ∫⁻ y, ‖f y‖ₑ ^ p ∂μ.withDensity w < ∞ := by
    by_contra hge
    rw [not_lt, top_le_iff] at hge
    rw [hge, ENNReal.top_rpow_of_pos (one_div_pos.mpr hp_pos)] at h_eLp
    exact lt_irrefl ∞ h_eLp
  have h_lint : ∫⁻ y, ‖f y‖ₑ ^ p * w y ∂μ < ∞ := by
    have hrew : ∫⁻ y, ‖f y‖ₑ ^ p ∂μ.withDensity w = ∫⁻ y, ‖f y‖ₑ ^ p * w y ∂μ := by
      rw [lintegral_withDensity_eq_lintegral_mul₀ hw_meas (hf_meas.eNorm.pow_const p)]
      exact lintegral_congr fun _ ↦ mul_comm _ _
    rwa [← hrew]
  exact integrableOn_ball_of_isMuckenhouptWeight hp hw hr hB_top hf_meas h_lint

/-- Weighted `L^p(w) ⊆ L^1_{loc}(μ)` for any locally finite Borel measure `μ` on a pseudometric
space and any `w ∈ A_p(μ)` (`1 < p`). -/
theorem locallyIntegrable_of_isMuckenhouptWeight {X E : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] [NormedAddCommGroup E]
    {μ : Measure X} [IsLocallyFiniteMeasure μ] {p : ℝ} (hp : 1 < p)
    {w : X → ℝ≥0∞} (hw : IsMuckenhouptWeight μ p w) {f : X → E}
    (hf_meas : AEStronglyMeasurable f μ) (hf_lp : ∫⁻ y, ‖f y‖ₑ ^ p * w y ∂μ < ∞) :
    LocallyIntegrable f μ := by
  intro x
  obtain ⟨s, hs_nhds, hs_lt⟩ := μ.finiteAt_nhds x
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hs_nhds
  have hB_top : μ (Metric.ball x r) < ∞ := (measure_mono hball).trans_lt hs_lt
  exact ⟨Metric.ball x r, Metric.ball_mem_nhds x hr,
    integrableOn_ball_of_isMuckenhouptWeight hp hw hr hB_top hf_meas hf_lp⟩

/-- `MemLp` form of `L^p(w) ⊆ L^1_{loc}(μ)` for any locally finite Borel measure `μ` on a
pseudometric space and any `w ∈ A_p(μ)` (`1 < p`). -/
theorem locallyIntegrable_of_memLp_withDensity {X E : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] [NormedAddCommGroup E]
    {μ : Measure X} [IsLocallyFiniteMeasure μ] {p : ℝ} (hp : 1 < p)
    {w : X → ℝ≥0∞} (hw : IsMuckenhouptWeight μ p w) {f : X → E}
    (hf : MemLp f (ENNReal.ofReal p) (μ.withDensity w)) :
    LocallyIntegrable f μ := by
  intro x
  obtain ⟨s, hs_nhds, hs_lt⟩ := μ.finiteAt_nhds x
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hs_nhds
  have hB_top : μ (Metric.ball x r) < ∞ := (measure_mono hball).trans_lt hs_lt
  exact ⟨Metric.ball x r, Metric.ball_mem_nhds x hr,
    integrableOn_ball_of_memLp_withDensity hp hw hr hB_top hf⟩

end LocalIntegrability

section NonVacuity

private theorem muckenhoupt_const_duality_locallyIntegrable {n : ℕ} [NeZero n] {p q : ℝ}
    (hpq : p.HolderConjugate q) {c : ℝ≥0∞} (hc₀ : 0 < c) (hc_top : c < ∞) :
    let w : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := fun _ ↦ c
    let f : EuclideanSpace ℝ (Fin n) → ℝ := Set.indicator (Metric.ball 0 1) (fun _ ↦ 1)
    IsMuckenhouptWeight volume p w ∧
    IsCubeMuckenhouptWeight p w ∧
    IsMuckenhouptWeight volume q (fun x ↦ w x ^ (1 - q)) ∧
    IsCubeMuckenhouptWeight q (fun x ↦ w x ^ (1 - q)) ∧
    muckenhouptConst volume q (fun x ↦ w x ^ (1 - q)) = muckenhouptConst volume p w ^ (q - 1) ∧
    cubeMuckenhouptConst q (fun x ↦ w x ^ (1 - q)) = cubeMuckenhouptConst p w ^ (q - 1) ∧
    f 0 = 1 ∧
    MemLp f (ENNReal.ofReal p) (volume.withDensity w) ∧
    LocallyIntegrable f volume := by
  let w : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := fun _ ↦ c
  let f : EuclideanSpace ℝ (Fin n) → ℝ := Set.indicator (Metric.ball 0 1) (fun _ ↦ 1)
  have hp : 1 < p := (Real.holderConjugate_iff.mp hpq).1
  have hw_ball : IsMuckenhouptWeight volume p w :=
    isMuckenhouptWeight_const volume hp hc₀ hc_top
  obtain ⟨hw_meas, hw_pos, _⟩ := isMuckenhouptWeight_iff.mp hw_ball
  have hw_cube : IsCubeMuckenhouptWeight p w :=
    (isCubeMuckenhouptWeight_iff_isMuckenhouptWeight hp).mpr hw_ball
  have hw_dual_ball : IsMuckenhouptWeight volume q (fun x ↦ w x ^ (1 - q)) :=
    (isMuckenhouptWeight_rpow_one_sub_iff hpq hw_meas hw_pos).mpr hw_ball
  have hw_dual_cube : IsCubeMuckenhouptWeight q (fun x ↦ w x ^ (1 - q)) :=
    (isCubeMuckenhouptWeight_dual_iff hpq hw_meas hw_pos).mpr hw_cube
  have hf0 : f 0 = 1 := by simp [f]
  have hball_fin : (volume.withDensity w) (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) < ∞ :=
    hw_ball.withDensity_ball_lt_top hp zero_lt_one measure_ball_lt_top
  have hf_memLp : MemLp f (ENNReal.ofReal p) (volume.withDensity w) :=
    memLp_indicator_const (ENNReal.ofReal p) measurableSet_ball.nullMeasurableSet (1 : ℝ)
      (.inr hball_fin.ne)
  have hf_loc : LocallyIntegrable f volume :=
    locallyIntegrable_of_memLp_withDensity hp hw_ball hf_memLp
  exact ⟨hw_ball, hw_cube, hw_dual_ball, hw_dual_cube,
    muckenhouptConst_rpow_one_sub_eq hpq hw_pos, cubeMuckenhouptConst_dual_eq hpq hw_pos,
    hf0, hf_memLp, hf_loc⟩

end NonVacuity

end PaperLib.Analysis.HarmonicAnalysis
