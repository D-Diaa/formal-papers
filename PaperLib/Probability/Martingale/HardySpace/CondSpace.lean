module

public import PaperLib.Probability.Martingale.HardySpace.Basic
public import PaperLib.Probability.Martingale.HardySpace.Inequalities
public import PaperLib.Probability.Martingale.HardySpace.SeqLp
public import TauCeti.Analysis.Convex.Uniform.Basic

import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Convex.Uniform.Rpow
import TauCeti.MeasureTheory.Function.Holder

/-!
# Conditional Martingale Hardy Space $H_p^s$, Completeness, and Uniform Convexity

This module constructs the Banach space `MeasureTheory.HardyCondSpace p ℱ μ` ($H_p^s$) of
discrete-time martingales with `f 0 =ᵐ[μ] 0` and finite conditional square-function $L^p$
norm ($1 \le p \le \infty$), together with conditional monotone convergence and Fatou bounds
for `extCondExp`, completeness for $1 \le p < \infty$, uniform convexity for all
$1 < p < \infty$ via the conditional quadratic-variation parallelogram law and two-dimensional
Euclidean realization, and reflexivity via Milman–Pettis.

## Main declarations

* `MeasureTheory.MemHardyCond`, `MeasureTheory.HardyCondSpace`.
* `MeasureTheory.HardyCondSpace.completeSpace`.
* `MeasureTheory.HardyCondSpace.uniformConvexSpace`,
  `MeasureTheory.HardyCondSpace.surjective_inclusionInDoubleDual`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped NNReal ENNReal MeasureTheory ProbabilityTheory Topology

namespace MeasureTheory

/-! ### 1. Conditional-expectation Fatou, Cauchy–Schwarz, parallelogram, and 2D realization -/

section CondHelpers

variable {Ω : Type*} {m0 : MeasurableSpace Ω}

/-- Hölder's inequality for `lintegral` and `eLpNorm` on `ℝ≥0∞`-valued functions. -/
theorem lintegral_mul_le_eLpNorm_mul_eLpNorm {μ : Measure Ω} {p q : ℝ≥0∞}
    [p.HolderConjugate q] {F G : Ω → ℝ≥0∞} (hF : AEMeasurable F μ) (hG : AEMeasurable G μ) :
    ∫⁻ ω, F ω * G ω ∂μ ≤ eLpNorm F p μ * eLpNorm G q μ := by
  rcases eq_or_ne p 1 with rfl | hp1
  · obtain rfl : q = ∞ := (ENNReal.HolderConjugate.eq_top_iff_eq_one q 1).2 rfl
    rw [eLpNorm_one_eq_lintegral_eNorm, eLpNorm_exponent_top hG.aestronglyMeasurable]
    · simp only [eNorm_eq_self]
      exact (lintegral_mono_ae ((eNorm_ae_le_eLpNormEssSup G μ).mono fun ω hω ↦
        mul_le_mul_right (by simpa using hω) _)).trans_eq (lintegral_mul_const'' _ hF)
    · exact hF.aestronglyMeasurable
  rcases eq_or_ne p ∞ with rfl | hp_top
  · obtain rfl : q = 1 := (ENNReal.HolderConjugate.eq_top_iff_eq_one ∞ q).1 rfl
    rw [eLpNorm_exponent_top hF.aestronglyMeasurable, eLpNorm_one_eq_lintegral_eNorm, mul_comm]
    · simp only [eNorm_eq_self]
      exact (lintegral_mono_ae ((eNorm_ae_le_eLpNormEssSup F μ).mono fun ω hω ↦
        mul_le_mul_left (by simpa using hω) _)).trans_eq
        ((lintegral_const_mul'' _ hG).trans (mul_comm _ _))
    · exact hG.aestronglyMeasurable
  have hp_gt : 1 < p := lt_of_le_of_ne (ENNReal.HolderConjugate.one_le p q) (Ne.symm hp1)
  have hq : q ≠ ∞ := ((ENNReal.HolderConjugate.lt_top_iff_one_lt q p).2 hp_gt).ne
  have hpq : p.toReal.HolderConjugate q.toReal :=
    ENNReal.HolderConjugate.toReal_of_ne_top hp_top hq
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (zero_lt_one.trans hp_gt).ne' hp_top
      hF.aestronglyMeasurable, eLpNorm_eq_lintegral_rpow_eNorm_toReal
      (ENNReal.HolderConjugate.ne_zero q p) hq hG.aestronglyMeasurable]
  simp only [eNorm_eq_self]; exact ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq hF hG

/-- Monotone convergence a.e. for `extCondExp`. -/
theorem extCondExp_iSup_ae_eq {m : MeasurableSpace Ω} (hm : m ≤ m0) {μ : Measure[m0] Ω}
    [IsFiniteMeasure μ] {X : ℕ → Ω → ℝ≥0∞} (hXm : ∀ n, Measurable[m0] (X n))
    (hmono : ∀ ω, Monotone (fun n ↦ X n ω)) :
    extCondExp m μ (fun ω ↦ ⨆ n : ℕ, X n ω) =ᵐ[μ]
      fun ω ↦ ⨆ n : ℕ, extCondExp m μ (X n) ω := by
  have hL_meas : Measurable[m] (extCondExp m μ (fun ω ↦ ⨆ n : ℕ, X n ω)) :=
    measurable_extCondExp m μ _
  have hR_meas : Measurable[m] (fun ω ↦ ⨆ n : ℕ, extCondExp m μ (X n) ω) :=
    Measurable.iSup fun n ↦ measurable_extCondExp m μ (X n)
  refine ae_eq_of_ae_eq_trim (hm := hm) ?_
  refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite hL_meas hR_meas fun s hs _ ↦ ?_
  have hsup_ae : AEMeasurable (fun ω ↦ ⨆ n : ℕ, X n ω) μ :=
    (Measurable.iSup hXm).aemeasurable
  have hX_ae : ∀ n, AEMeasurable (X n) μ := fun n ↦ (hXm n).aemeasurable
  rw [setLIntegral_trim hm hL_meas hs, setLIntegral_trim hm hR_meas hs,
    setLIntegral_extCondExp hm hsup_ae hs,
    lintegral_iSup hXm (fun _ _ hmn ω ↦ hmono ω hmn)]
  have hR_mono : ∀ n, ∀ᵐ ω ∂(μ.restrict s),
      extCondExp m μ (X n) ω ≤ extCondExp m μ (X (n + 1)) ω := fun n ↦
    ae_restrict_of_ae (extCondExp_mono_ae m (hX_ae n) (hX_ae (n + 1))
      (.of_forall fun ω ↦ hmono ω (Nat.le_succ n)))
  rw [lintegral_iSup_ae (fun n ↦ (measurable_extCondExp m μ (X n)).mono hm le_rfl) hR_mono]
  exact iSup_congr fun n ↦ (setLIntegral_extCondExp hm (hX_ae n) hs).symm

/-- Conditional Fatou's lemma a.e. for `extCondExp`. -/
theorem extCondExp_liminf_le_ae {m : MeasurableSpace Ω} (hm : m ≤ m0) {μ : Measure[m0] Ω}
    [IsFiniteMeasure μ] {X : ℕ → Ω → ℝ≥0∞} (hXm : ∀ n, Measurable[m0] (X n)) :
    extCondExp m μ (fun ω ↦ atTop.liminf (fun n ↦ X n ω)) ≤ᵐ[μ]
      fun ω ↦ atTop.liminf (fun n ↦ extCondExp m μ (X n) ω) := by
  let Y : ℕ → Ω → ℝ≥0∞ := fun M ω ↦ ⨅ k : ℕ, X (M + k) ω
  have hYm : ∀ M, Measurable[m0] (Y M) := fun M ↦ Measurable.iInf fun k ↦ hXm (M + k)
  have hY_ae : ∀ M, AEMeasurable (Y M) μ := fun M ↦ (hYm M).aemeasurable
  have hX_ae : ∀ n, AEMeasurable (X n) μ := fun n ↦ (hXm n).aemeasurable
  have hY_mono : ∀ ω, Monotone (fun M ↦ Y M ω) := fun ω M N hMN ↦
    le_iInf fun k ↦ iInf_le_of_le (k + (N - M)) (by
      have h : M + (k + (N - M)) = N + k := by omega
      rw [h])
  have hY_sup : (fun ω ↦ atTop.liminf (fun n ↦ X n ω)) = fun ω ↦ ⨆ M : ℕ, Y M ω := funext fun ω ↦ by
    rw [Filter.liminf_eq_iSup_iInf_of_nat]
    refine iSup_congr fun M ↦ le_antisymm
      (le_iInf fun k ↦ iInf_le_of_le (M + k) (iInf_le_of_le (Nat.le_add_right _ _) le_rfl))
      (le_iInf fun k ↦ le_iInf fun hk ↦ ?_)
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
    exact iInf_le (fun j ↦ X (M + j) ω) j
  have hY_le : ∀ M, ∀ᵐ ω ∂μ, extCondExp m μ (Y M) ω ≤
      atTop.liminf (fun n ↦ extCondExp m μ (X n) ω) := fun M ↦ by
    have hM_all : ∀ k, extCondExp m μ (Y M) ≤ᵐ[μ] extCondExp m μ (X (M + k)) := fun k ↦
      extCondExp_mono_ae m (hY_ae M) (hX_ae (M + k))
        (.of_forall fun ω ↦ iInf_le (fun j ↦ X (M + j) ω) k)
    filter_upwards [ae_all_iff.2 hM_all] with ω hω
    rw [← Filter.liminf_nat_add (fun n ↦ extCondExp m μ (X n) ω) M]
    exact le_liminf_of_le (by isBoundedDefault) (.of_forall fun k ↦ by simpa [add_comm] using hω k)
  filter_upwards [hY_sup ▸ extCondExp_iSup_ae_eq hm hYm hY_mono,
    ae_all_iff.2 hY_le] with ω h1 h2
  exact h1.trans_le (iSup_le h2)

private lemma two_mul_le_ofReal_rat_sq' {q : ℚ} (hq : 0 < q) (u v : ℝ≥0∞) :
    2 * u * v ≤ ENNReal.ofReal (q : ℝ) * u ^ 2 + ENNReal.ofReal (q⁻¹ : ℝ) * v ^ 2 := by
  have hqr : (0 : ℝ) < q := Rat.cast_pos.2 hq
  rcases eq_or_ne u 0 with rfl | hu0; · simp
  rcases eq_or_ne v 0 with rfl | hv0; · simp
  rcases eq_top_or_lt_top u with rfl | hu; · simp [(ENNReal.ofReal_pos.2 hqr).ne']
  rcases eq_top_or_lt_top v with rfl | hv; · simp [hqr]
  rw [← ENNReal.ofReal_toReal hu.ne, ← ENNReal.ofReal_toReal hv.ne,
    ← ENNReal.ofReal_pow ENNReal.toReal_nonneg, ← ENNReal.ofReal_pow ENNReal.toReal_nonneg,
    ← ENNReal.ofReal_mul hqr.le, ← ENNReal.ofReal_mul (inv_nonneg.2 hqr.le),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hsq : 0 ≤ (q : ℝ)⁻¹ * ((q : ℝ) * u.toReal - v.toReal) ^ 2 := by positivity
  have hid : (q : ℝ) * u.toReal ^ 2 + (q : ℝ)⁻¹ * v.toReal ^ 2 - 2 * u.toReal * v.toReal =
      (q : ℝ)⁻¹ * ((q : ℝ) * u.toReal - v.toReal) ^ 2 := by field_simp; ring
  linarith

/-- Conditional Cauchy–Schwarz inequality a.e. for `extCondExp`. -/
theorem extCondExp_mul_le_extCondExp_sq {m : MeasurableSpace Ω} (hm : m ≤ m0)
    {μ : Measure[m0] Ω} [IsFiniteMeasure μ] {X Y : Ω → ℝ≥0∞}
    (hX : Measurable[m0] X) (hY : Measurable[m0] Y) :
    extCondExp m μ (fun ω ↦ X ω * Y ω) ≤ᵐ[μ]
      fun ω ↦ extCondExp m μ (fun ω' ↦ X ω' ^ 2) ω ^ (1 / 2 : ℝ) *
        extCondExp m μ (fun ω' ↦ Y ω' ^ 2) ω ^ (1 / 2 : ℝ) := by
  let A : Ω → ℝ≥0∞ := extCondExp m μ (fun ω' ↦ X ω' ^ 2)
  let B : Ω → ℝ≥0∞ := extCondExp m μ (fun ω' ↦ Y ω' ^ 2)
  let C : Ω → ℝ≥0∞ := extCondExp m μ (fun ω' ↦ X ω' * Y ω')
  have hX2_ae : AEMeasurable (fun ω' ↦ X ω' ^ 2) μ := (hX.pow_const 2).aemeasurable
  have hY2_ae : AEMeasurable (fun ω' ↦ Y ω' ^ 2) μ := (hY.pow_const 2).aemeasurable
  have hXY_ae : AEMeasurable (fun ω' ↦ X ω' * Y ω') μ := (hX.mul hY).aemeasurable
  have hAm : Measurable[m] A := measurable_extCondExp m μ _
  have hBm : Measurable[m] B := measurable_extCondExp m μ _
  have hCm : Measurable[m] C := measurable_extCondExp m μ _
  have hzeroA : ∀ᵐ ω ∂μ, A ω = 0 → C ω = 0 := by
    have hs : MeasurableSet[m] {ω | A ω = 0} := hAm (measurableSet_singleton 0)
    have hX0 : ∫⁻ ω in {ω | A ω = 0}, X ω ^ 2 ∂μ = 0 := by
      rw [← setLIntegral_extCondExp hm hX2_ae hs]
      exact setLIntegral_eq_zero (hm _ hs) fun _ hω ↦ hω
    have hXae : ∀ᵐ ω ∂(μ.restrict {ω | A ω = 0}), X ω = 0 :=
      ((lintegral_eq_zero_iff (hX.pow_const 2)).1 hX0).mono fun ω hω ↦ sq_eq_zero_iff.1 hω
    have hC0 : ∫⁻ ω in {ω | A ω = 0}, C ω ∂μ = 0 := by
      rw [setLIntegral_extCondExp hm hXY_ae hs]
      exact lintegral_eq_zero_of_ae_eq_zero (hXae.mono fun ω hω ↦ by simp [hω])
    have hCae : ∀ᵐ ω ∂(μ.restrict {ω | A ω = 0}), C ω = 0 :=
      (lintegral_eq_zero_iff (hCm.mono hm le_rfl)).1 hC0
    rwa [ae_restrict_iff' (hm _ hs)] at hCae
  have hzeroB : ∀ᵐ ω ∂μ, B ω = 0 → C ω = 0 := by
    have hs : MeasurableSet[m] {ω | B ω = 0} := hBm (measurableSet_singleton 0)
    have hY0 : ∫⁻ ω in {ω | B ω = 0}, Y ω ^ 2 ∂μ = 0 := by
      rw [← setLIntegral_extCondExp hm hY2_ae hs]
      exact setLIntegral_eq_zero (hm _ hs) fun _ hω ↦ hω
    have hYae : ∀ᵐ ω ∂(μ.restrict {ω | B ω = 0}), Y ω = 0 :=
      ((lintegral_eq_zero_iff (hY.pow_const 2)).1 hY0).mono fun ω hω ↦ sq_eq_zero_iff.1 hω
    have hC0 : ∫⁻ ω in {ω | B ω = 0}, C ω ∂μ = 0 := by
      rw [setLIntegral_extCondExp hm hXY_ae hs]
      exact lintegral_eq_zero_of_ae_eq_zero (hYae.mono fun ω hω ↦ by simp [hω])
    have hCae : ∀ᵐ ω ∂(μ.restrict {ω | B ω = 0}), C ω = 0 :=
      (lintegral_eq_zero_iff (hCm.mono hm le_rfl)).1 hC0
    rwa [ae_restrict_iff' (hm _ hs)] at hCae
  have hrat : ∀ q : {q : ℚ // 0 < q}, ∀ᵐ ω ∂μ,
      (2 : ℝ≥0∞) * C ω ≤ ENNReal.ofReal (q.1 : ℝ) * A ω + ENNReal.ofReal ((q.1)⁻¹ : ℝ) * B ω := by
    intro q
    have hq0 : (0 : ℝ) ≤ q.1 := Rat.cast_nonneg.2 q.2.le
    set c1 : ℝ≥0 := ⟨q.1, hq0⟩
    set c2 : ℝ≥0 := ⟨(q.1)⁻¹, inv_nonneg.2 hq0⟩
    have hc1 : (c1 : ℝ≥0∞) = ENNReal.ofReal (q.1 : ℝ) := (ENNReal.ofReal_eq_coe_nnreal hq0).symm
    have hc2 : (c2 : ℝ≥0∞) = ENNReal.ofReal ((q.1)⁻¹ : ℝ) :=
      (ENNReal.ofReal_eq_coe_nnreal (inv_nonneg.2 hq0)).symm
    have hpt : (fun ω ↦ (2 : ℝ≥0∞) * (X ω * Y ω)) ≤
        fun ω ↦ (c1 : ℝ≥0∞) * X ω ^ 2 + (c2 : ℝ≥0∞) * Y ω ^ 2 := fun ω ↦ by
      dsimp only; rw [hc1, hc2, ← mul_assoc]; exact two_mul_le_ofReal_rat_sq' q.2 (X ω) (Y ω)
    filter_upwards [extCondExp_mono_ae m (hXY_ae.const_mul 2)
        ((hX2_ae.const_mul (c1 : ℝ≥0∞)).add (hY2_ae.const_mul (c2 : ℝ≥0∞))) (.of_forall hpt),
      extCondExp_const_mul_ae_eq m 2 hXY_ae,
      extCondExp_add_ae_eq m (hX2_ae.const_mul (c1 : ℝ≥0∞)) (hY2_ae.const_mul (c2 : ℝ≥0∞)),
      extCondExp_const_mul_ae_eq m c1 hX2_ae,
      extCondExp_const_mul_ae_eq m c2 hY2_ae] with ω h1 h2 h3 h4 h5
    have h2' : extCondExp m μ (fun ω' ↦ (2 : ℝ≥0∞) * (X ω' * Y ω')) ω =
        (2 : ℝ≥0∞) * C ω := by simpa [C] using h2
    dsimp only [Pi.add_apply] at h3 h4 h5
    rw [h2'] at h1
    exact h1.trans (h3.trans_le (by rw [h4, h5, hc1, hc2]))
  filter_upwards [hzeroA, hzeroB, ae_all_iff.2 hrat] with ω hA0 hB0 hq_le
  change C ω ≤ A ω ^ (1 / 2 : ℝ) * B ω ^ (1 / 2 : ℝ)
  by_cases ha0 : A ω = 0; · simp [hA0 ha0]
  by_cases hb0 : B ω = 0; · simp [hB0 hb0]
  rcases eq_or_ne (A ω) ∞ with ha_top | ha_fin
  · rw [ha_top, ENNReal.top_rpow_of_pos (by norm_num), ENNReal.top_mul]
    · exact le_top
    · intro hb_r; rw [ENNReal.rpow_eq_zero_iff] at hb_r
      rcases hb_r with ⟨hbz, _⟩ | ⟨_, hb_neg⟩
      · exact hb0 hbz
      · norm_num at hb_neg
  rcases eq_or_ne (B ω) ∞ with hb_top | hb_fin
  · rw [hb_top, ENNReal.top_rpow_of_pos (by norm_num), ENNReal.mul_top]
    · exact le_top
    · intro ha_r; rw [ENNReal.rpow_eq_zero_iff] at ha_r
      rcases ha_r with ⟨haz, _⟩ | ⟨_, ha_neg⟩
      · exact ha0 haz
      · norm_num at ha_neg
  have hC_lt : C ω < ∞ := by
    have h1 := hq_le ⟨1, one_pos⟩
    have hsum_lt : ENNReal.ofReal (1 : ℝ) * A ω + ENNReal.ofReal ((1 : ℝ)⁻¹) * B ω < ∞ :=
      ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top ha_fin.lt_top,
        ENNReal.mul_lt_top ENNReal.ofReal_lt_top hb_fin.lt_top⟩
    by_contra! hctop; rw [top_le_iff.1 hctop] at h1
    simp only [ENNReal.mul_top (by norm_num : (2 : ℝ≥0∞) ≠ 0), Rat.cast_one] at h1
    exact hsum_lt.not_ge h1
  set a := (A ω).toReal; set b := (B ω).toReal; set c := (C ω).toReal
  have ha_pos : 0 < a := ENNReal.toReal_pos ha0 ha_fin
  have hb_pos : 0 < b := ENNReal.toReal_pos hb0 hb_fin
  have hreal : ∀ q : ℚ, 0 < q → 2 * c ≤ (q : ℝ) * a + (q : ℝ)⁻¹ * b := fun q hq ↦ by
    have h1 := hq_le ⟨q, hq⟩
    rw [← ENNReal.ofReal_toReal ha_fin, ← ENNReal.ofReal_toReal hb_fin,
      ← ENNReal.ofReal_toReal hC_lt.ne, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (Rat.cast_nonneg.2 hq.le),
      ← ENNReal.ofReal_mul (inv_nonneg.2 (Rat.cast_nonneg.2 hq.le)),
      ← ENNReal.ofReal_add (by positivity) (by positivity)] at h1
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h1
  have hc_le : c ≤ Real.sqrt a * Real.sqrt b := by
    by_contra! hlt
    let r : ℝ := Real.sqrt b / Real.sqrt a
    have hr_pos : 0 < r := div_pos (Real.sqrt_pos.2 hb_pos) (Real.sqrt_pos.2 ha_pos)
    let φ : ℝ → ℝ := fun t ↦ (t * a + t⁻¹ * b) / 2
    have hφ_cont : ContinuousAt φ r := by fun_prop (disch := exact hr_pos.ne')
    have hφ_val : φ r = Real.sqrt a * Real.sqrt b := by
      dsimp only [φ, r]
      have h1 : Real.sqrt b / Real.sqrt a * a = Real.sqrt a * Real.sqrt b := by
        conv_lhs => rhs; rw [← Real.sq_sqrt ha_pos.le]
        field_simp [(Real.sqrt_pos.2 ha_pos).ne']
      have h2 : (Real.sqrt b / Real.sqrt a)⁻¹ * b = Real.sqrt a * Real.sqrt b := by
        rw [inv_div]; conv_lhs => rhs; rw [← Real.sq_sqrt hb_pos.le]
        field_simp [(Real.sqrt_pos.2 hb_pos).ne']
      rw [h1, h2]; ring
    obtain ⟨δ, _, hsub⟩ := Metric.mem_nhds_iff.1
      (Filter.inter_mem (Ioi_mem_nhds hr_pos) (hφ_cont.eventually (Iio_mem_nhds (hφ_val ▸ hlt))))
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show r < r + δ / 2 by linarith)
    obtain ⟨hq_pos, hq_lt⟩ := hsub (Metric.mem_ball.2
      (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith))
    have hqr := hreal q (Rat.cast_pos.1 hq_pos)
    simp only [Set.mem_ofPred_eq, φ] at hq_lt; linarith
  rw [← ENNReal.ofReal_toReal ha_fin, ← ENNReal.ofReal_toReal hb_fin,
    ← ENNReal.ofReal_toReal hC_lt.ne]
  rw [show ENNReal.ofReal a ^ (1 / 2 : ℝ) = ENNReal.ofReal (Real.sqrt a) by
      rw [Real.sqrt_eq_rpow, ENNReal.ofReal_rpow_of_nonneg ha_pos.le (by norm_num)],
    show ENNReal.ofReal b ^ (1 / 2 : ℝ) = ENNReal.ofReal (Real.sqrt b) by
      rw [Real.sqrt_eq_rpow, ENNReal.ofReal_rpow_of_nonneg hb_pos.le (by norm_num)],
    ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  exact ENNReal.ofReal_le_ofReal hc_le

private lemma exists_euclidean2_realization {A B C S M : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hS : 0 ≤ S) (hM : 0 ≤ M)
    (hC : |C| ≤ A * B) (hS_sq : S ^ 2 = A ^ 2 + 2 * C + B ^ 2)
    (hM_sq : M ^ 2 = A ^ 2 - 2 * C + B ^ 2) :
    ∃ x y : EuclideanSpace ℝ (Fin 2),
      ‖x‖ = A ∧ ‖y‖ = B ∧ ‖x + y‖ = S ∧ ‖x - y‖ = M := by
  let e := (EuclideanSpace.equiv (Fin 2) ℝ).symm
  have hnorm_sq : ∀ a b : ℝ, ‖e ![a, b]‖ ^ 2 = a ^ 2 + b ^ 2 := fun a b ↦ by
    rw [PiLp.norm_sq_eq_of_L2]; simp [e, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  have hnorm_eq : ∀ a b : ℝ, 0 ≤ a → b = 0 → ‖e ![a, b]‖ = a := fun a b ha hb ↦ by
    subst hb; rw [← sq_eq_sq₀ (norm_nonneg _) ha, hnorm_sq]; ring
  rcases hA.eq_or_lt with rfl | hA_pos
  · have hC0 : C = 0 := abs_nonpos_iff.1 (hC.trans_eq (zero_mul B))
    refine ⟨0, e ![B, 0], by simp, hnorm_eq B 0 hB rfl, ?_, ?_⟩
    · rw [zero_add, hnorm_eq B 0 hB rfl, ← sq_eq_sq₀ hB hS, hS_sq, hC0]; ring
    · rw [zero_sub, norm_neg, hnorm_eq B 0 hB rfl, ← sq_eq_sq₀ hB hM, hM_sq, hC0]; ring
  · have hB_ge : (C / A) ^ 2 ≤ B ^ 2 := by
      rw [div_pow, div_le_iff₀ (sq_pos_of_pos hA_pos), mul_comm (B ^ 2), ← mul_pow]
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hC 2
    set d := Real.sqrt (B ^ 2 - (C / A) ^ 2)
    let x := e ![A, 0]; let y := e ![C / A, d]
    refine ⟨x, y, hnorm_eq A 0 hA_pos.le rfl, ?_, ?_, ?_⟩
    · rw [← sq_eq_sq₀ (norm_nonneg _) hB, hnorm_sq, Real.sq_sqrt (sub_nonneg.2 hB_ge)]; ring
    · have hxy : x + y = e ![A + C / A, d] := by ext i; fin_cases i <;> simp [x, y, e]
      rw [← sq_eq_sq₀ (norm_nonneg _) hS, hxy, hnorm_sq, Real.sq_sqrt (sub_nonneg.2 hB_ge), hS_sq]
      field_simp [hA_pos.ne']; ring
    · have hxy : x - y = e ![A - C / A, -d] := by ext i; fin_cases i <;> simp [x, y, e]
      rw [← sq_eq_sq₀ (norm_nonneg _) hM, hxy, hnorm_sq, neg_sq,
        Real.sq_sqrt (sub_nonneg.2 hB_ge), hM_sq]
      field_simp [hA_pos.ne']; ring

/-- Two-dimensional Euclidean realization gives the $p$-power uniform convexity inequality for
any non-negative tuple satisfying the parallelogram law. -/
theorem rpow_add_add_mul_sub_le_of_parallelogram {p η : ℝ} (hp : 1 < p) (hη : 0 < η) :
    ∃ δ > 0, ∀ A B C S M : ℝ, 0 ≤ A → 0 ≤ B → 0 ≤ S → 0 ≤ M →
      |C| ≤ A * B → S ^ 2 = A ^ 2 + 2 * C + B ^ 2 → M ^ 2 = A ^ 2 - 2 * C + B ^ 2 →
      S ^ p + δ * M ^ p ≤ (2 ^ (p - 1) + δ * η) * (A ^ p + B ^ p) := by
  obtain ⟨δ, hδ, hineq⟩ :=
    TauCeti.exists_forall_norm_add_rpow_add_mul_norm_sub_rpow_le
      (E := EuclideanSpace ℝ (Fin 2)) hp hη
  refine ⟨δ, hδ, fun A B C S M hA hB hS hM hC hS_sq hM_sq ↦ ?_⟩
  obtain ⟨x, y, rfl, rfl, rfl, rfl⟩ := exists_euclidean2_realization hA hB hS hM hC hS_sq hM_sq
  exact hineq x y

private lemma iSup_add_iSup_of_monotone {a b : ℕ → ℝ≥0∞}
    (ha : Monotone a) (hb : Monotone b) : (⨆ n : ℕ, a n) + (⨆ n : ℕ, b n) = ⨆ n : ℕ, a n + b n :=
  le_antisymm (by
    rw [ENNReal.iSup_add]; refine iSup_le fun i ↦ ?_; rw [ENNReal.add_iSup]
    exact iSup_le fun j ↦ le_iSup_of_le (max i j) (add_le_add (ha (le_max_left _ _))
      (hb (le_max_right _ _))))
    (iSup_le fun n ↦ add_le_add (le_iSup a n) (le_iSup b n))

private lemma martingaleCondQuadVarUpTo_sq_parallelogram_ae {ℱ : Filtration ℕ m0} {μ : Measure Ω}
    [IsFiniteMeasure μ] {f g : ℕ → Ω → ℝ} (hf : StronglyAdapted ℱ f) (hg : StronglyAdapted ℱ g)
    (N : ℕ) :
    (fun ω ↦ martingaleCondQuadVarUpTo (f + g) ℱ μ N ω ^ (2 : ℝ) +
        martingaleCondQuadVarUpTo (f - g) ℱ μ N ω ^ (2 : ℝ)) =ᵐ[μ]
      fun ω ↦ 2 * (martingaleCondQuadVarUpTo f ℱ μ N ω ^ (2 : ℝ) +
        martingaleCondQuadVarUpTo g ℱ μ N ω ^ (2 : ℝ)) := by
  have hterm : ∀ k : ℕ, (fun ω ↦
      extCondExp (ℱ k) μ (fun ω' ↦ ‖(f + g) (k + 1) ω' - (f + g) k ω'‖ₑ ^ 2) ω +
      extCondExp (ℱ k) μ (fun ω' ↦ ‖(f - g) (k + 1) ω' - (f - g) k ω'‖ₑ ^ 2) ω) =ᵐ[μ]
      fun ω ↦ 2 * (extCondExp (ℱ k) μ (fun ω' ↦ ‖f (k + 1) ω' - f k ω'‖ₑ ^ 2) ω +
        extCondExp (ℱ k) μ (fun ω' ↦ ‖g (k + 1) ω' - g k ω'‖ₑ ^ 2) ω) := fun k ↦ by
    have hXf : AEMeasurable (fun ω' ↦ ‖f (k + 1) ω' - f k ω'‖ₑ ^ 2) μ :=
      ((((hf (k + 1)).mono (ℱ.le (k + 1))).sub ((hf k).mono (ℱ.le k))).eNorm.pow_const
        2).aemeasurable
    have hXg : AEMeasurable (fun ω' ↦ ‖g (k + 1) ω' - g k ω'‖ₑ ^ 2) μ :=
      ((((hg (k + 1)).mono (ℱ.le (k + 1))).sub ((hg k).mono (ℱ.le k))).eNorm.pow_const
        2).aemeasurable
    have hXfg_add : AEMeasurable (fun ω' ↦ ‖(f + g) (k + 1) ω' - (f + g) k ω'‖ₑ ^ 2) μ :=
      (((((hf (k + 1)).add (hg (k + 1))).mono (ℱ.le (k + 1))).sub
        (((hf k).add (hg k)).mono (ℱ.le k))).eNorm.pow_const 2).aemeasurable
    have hXfg_sub : AEMeasurable (fun ω' ↦ ‖(f - g) (k + 1) ω' - (f - g) k ω'‖ₑ ^ 2) μ :=
      (((((hf (k + 1)).sub (hg (k + 1))).mono (ℱ.le (k + 1))).sub
        (((hf k).sub (hg k)).mono (ℱ.le k))).eNorm.pow_const 2).aemeasurable
    have heq : (fun ω' ↦ ‖(f + g) (k + 1) ω' - (f + g) k ω'‖ₑ ^ 2 +
          ‖(f - g) (k + 1) ω' - (f - g) k ω'‖ₑ ^ 2) =
        fun ω' ↦ ((2 : ℝ≥0) : ℝ≥0∞) * (‖f (k + 1) ω' - f k ω'‖ₑ ^ 2 +
          ‖g (k + 1) ω' - g k ω'‖ₑ ^ 2) := funext fun ω' ↦ by
      set a := f (k + 1) ω' - f k ω'; set b := g (k + 1) ω' - g k ω'
      have ha : (f + g) (k + 1) ω' - (f + g) k ω' = a + b := by dsimp [a, b]; ring
      have hb : (f - g) (k + 1) ω' - (f - g) k ω' = a - b := by dsimp [a, b]; ring
      rw [ha, hb]
      simp only [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs,
        ENNReal.coe_ofNat, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
        ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
        ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1; ring
    have hc := extCondExp_congr_ae (ℱ k) (hXfg_add.add hXfg_sub)
      ((hXf.add hXg).const_mul ((2 : ℝ≥0) : ℝ≥0∞)) (.of_eq heq)
    filter_upwards [extCondExp_add_ae_eq (ℱ k) hXfg_add hXfg_sub, hc,
      extCondExp_const_mul_ae_eq (ℱ k) 2 (hXf.add hXg),
      extCondExp_add_ae_eq (ℱ k) hXf hXg] with ω h1 h2 h3 h4
    simp only [Pi.add_apply] at h1 h2 h3 h4 ⊢; rw [← h1, h2, h3, h4]; norm_num
  filter_upwards [ae_ball_iff (Finset.countable_toSet (Finset.range N)) |>.2 fun k _ ↦
    hterm k] with ω hω
  simp only [martingaleCondQuadVarUpTo_sq]
  rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun k hk ↦ hω k hk, ← Finset.mul_sum,
    Finset.sum_add_distrib]

/-- Pointwise a.e. parallelogram identity for `martingaleCondQuadVar`. -/
theorem martingaleCondQuadVar_sq_parallelogram_ae {ℱ : Filtration ℕ m0} {μ : Measure Ω}
    [IsFiniteMeasure μ] {f g : ℕ → Ω → ℝ} (hf : StronglyAdapted ℱ f) (hg : StronglyAdapted ℱ g) :
    (fun ω ↦ martingaleCondQuadVar (f + g) ℱ μ ω ^ (2 : ℝ) +
        martingaleCondQuadVar (f - g) ℱ μ ω ^ (2 : ℝ)) =ᵐ[μ]
      fun ω ↦ 2 * (martingaleCondQuadVar f ℱ μ ω ^ (2 : ℝ) +
        martingaleCondQuadVar g ℱ μ ω ^ (2 : ℝ)) := by
  filter_upwards [ae_all_iff.2 (martingaleCondQuadVarUpTo_sq_parallelogram_ae hf hg)] with ω hω
  have hsq : ∀ u : ℕ → Ω → ℝ, martingaleCondQuadVar u ℱ μ ω ^ (2 : ℝ) =
      ⨆ N : ℕ, martingaleCondQuadVarUpTo u ℱ μ N ω ^ (2 : ℝ) := fun u ↦ by
    rw [martingaleCondQuadVar_def, ENNReal.iSup_rpow_of_nonneg (by norm_num)]
  have hmono : ∀ u : ℕ → Ω → ℝ, Monotone (fun N ↦ martingaleCondQuadVarUpTo u ℱ μ N ω ^ (2 : ℝ)) :=
    fun u m n hmn ↦ ENNReal.rpow_le_rpow (monotone_martingaleCondQuadVarUpTo u ℱ μ ω hmn)
      (by norm_num)
  rw [hsq (f + g), hsq (f - g), hsq f, hsq g,
    iSup_add_iSup_of_monotone (hmono (f + g)) (hmono (f - g)),
    iSup_add_iSup_of_monotone (hmono f) (hmono g), ENNReal.mul_iSup]
  exact iSup_congr fun N ↦ hω N

/-- Conditional expectation of the `(k + 1)`-th martingale difference given `ℱ k` vanishes a.e. -/
theorem Martingale.condExp_martingaleDiff {μ : Measure Ω} [IsFiniteMeasure μ]
    {ℱ : Filtration ℕ m0} {f : ℕ → Ω → ℝ} (hf : Martingale f ℱ μ) (k : ℕ) :
    μ[martingaleDiff f (k + 1) | ℱ k] =ᵐ[μ] 0 := by
  simp only [martingaleDiff_succ]
  have hsub := condExp_sub (hf.integrable (k + 1)) (hf.integrable k) (ℱ k)
  filter_upwards [hsub, hf.2 k (k + 1) (Nat.le_succ k)] with ω h1 h2
  have hce : μ[f k | ℱ k] = f k :=
    condExp_of_stronglyMeasurable (ℱ.le k) (hf.stronglyMeasurable k) (hf.integrable k)
  rw [h1]; dsimp only [Pi.sub_apply]; rw [h2, hce, sub_self]; rfl

/-- Pointwise a.e. conditional Cauchy–Schwarz bound for martingale difference products. -/
theorem martingaleCondQuadVar_mul_bound_ae {μ : Measure Ω} [IsFiniteMeasure μ]
    {ℱ : Filtration ℕ m0} {f g : ℕ → Ω → ℝ} (hf : StronglyAdapted ℱ f)
    (hg : StronglyAdapted ℱ g) :
    (fun ω ↦ ∑' k : ℕ, extCondExp (ℱ k) μ
        (fun ω' ↦ ‖martingaleDiff f (k + 1) ω' * martingaleDiff g (k + 1) ω'‖ₑ) ω) ≤ᵐ[μ]
      fun ω ↦ martingaleCondQuadVar f ℱ μ ω * martingaleCondQuadVar g ℱ μ ω := by
  have hstep : ∀ k : ℕ, extCondExp (ℱ k) μ
      (fun ω' ↦ ‖martingaleDiff f (k + 1) ω' * martingaleDiff g (k + 1) ω'‖ₑ) ≤ᵐ[μ]
      fun ω ↦ extCondExp (ℱ k) μ (fun ω' ↦ ‖f (k + 1) ω' - f k ω'‖ₑ ^ 2) ω ^ (1 / 2 : ℝ) *
        extCondExp (ℱ k) μ (fun ω' ↦ ‖g (k + 1) ω' - g k ω'‖ₑ ^ 2) ω ^ (1 / 2 : ℝ) := by
    intro k
    have hXf : Measurable (fun ω' ↦ ‖f (k + 1) ω' - f k ω'‖ₑ) :=
      (((hf (k + 1)).mono (ℱ.le (k + 1))).sub ((hf k).mono (ℱ.le k))).measurable.eNorm
    have hXg : Measurable (fun ω' ↦ ‖g (k + 1) ω' - g k ω'‖ₑ) :=
      (((hg (k + 1)).mono (ℱ.le (k + 1))).sub ((hg k).mono (ℱ.le k))).measurable.eNorm
    have heq : (fun ω' ↦ ‖martingaleDiff f (k + 1) ω' * martingaleDiff g (k + 1) ω'‖ₑ) =
        fun ω' ↦ ‖f (k + 1) ω' - f k ω'‖ₑ * ‖g (k + 1) ω' - g k ω'‖ₑ :=
      funext fun ω' ↦ by simp [martingaleDiff_succ, eNorm_mul]
    rw [heq]; exact extCondExp_mul_le_extCondExp_sq (ℱ.le k) hXf hXg
  filter_upwards [ae_all_iff.2 hstep] with ω hω
  refine (tsum_le_tsum hω).trans ?_
  have hs_sq : ∀ u : ℕ → Ω → ℝ, martingaleCondQuadVar u ℱ μ ω ^ (2 : ℝ) =
      ∑' k : ℕ, extCondExp (ℱ k) μ (fun ω' ↦ ‖u (k + 1) ω' - u k ω'‖ₑ ^ 2) ω := fun u ↦ by
    rw [martingaleCondQuadVar_def, ENNReal.iSup_rpow_of_nonneg (by norm_num),
      ENNReal.tsum_eq_iSup_nat]
    exact iSup_congr fun N ↦ martingaleCondQuadVarUpTo_sq u ℱ μ N ω
  rw [ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun N ↦ ?_
  have hcs := ENNReal.inner_le_Lp_mul_Lq (Finset.range N)
    (fun k ↦ extCondExp (ℱ k) μ (fun ω' ↦ ‖f (k + 1) ω' - f k ω'‖ₑ ^ 2) ω ^ (1 / 2 : ℝ))
    (fun k ↦ extCondExp (ℱ k) μ (fun ω' ↦ ‖g (k + 1) ω' - g k ω'‖ₑ ^ 2) ω ^ (1 / 2 : ℝ))
    (by constructor <;> norm_num : (2 : ℝ).HolderConjugate 2)
  refine hcs.trans ?_
  simp only [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one]
  have hbd : ∀ u : ℕ → Ω → ℝ,
      (∑ k ∈ Finset.range N, extCondExp (ℱ k) μ (fun ω' ↦ ‖u (k + 1) ω' - u k ω'‖ₑ ^ 2) ω) ^
          (1 / 2 : ℝ) ≤
        martingaleCondQuadVar u ℱ μ ω := fun u ↦ by
    have hle : ∑ k ∈ Finset.range N, extCondExp (ℱ k) μ
          (fun ω' ↦ ‖u (k + 1) ω' - u k ω'‖ₑ ^ 2) ω ≤
        martingaleCondQuadVar u ℱ μ ω ^ (2 : ℝ) :=
      (sum_le_tsum (Finset.range N)).trans_eq (hs_sq u).symm
    exact (ENNReal.rpow_le_rpow hle (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans_eq (by
      rw [← ENNReal.rpow_mul, mul_one_div_cancel (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one])
  exact mul_le_mul' (hbd f) (hbd g)

/-- A.e. congruence of `martingaleCondQuadVar` under coordinatewise a.e. equality. -/
theorem martingaleCondQuadVar_congr_ae {μ : Measure Ω} [IsFiniteMeasure μ]
    {ℱ : Filtration ℕ m0} {f g : ℕ → Ω → ℝ}
    (hf : ∀ k, AEStronglyMeasurable (f k) μ) (hg : ∀ k, AEStronglyMeasurable (g k) μ)
    (h : ∀ k, f k =ᵐ[μ] g k) :
    martingaleCondQuadVar f ℱ μ =ᵐ[μ] martingaleCondQuadVar g ℱ μ := by
  have hstep : ∀ k, extCondExp (ℱ k) μ (fun ω' ↦ ‖f (k + 1) ω' - f k ω'‖ₑ ^ 2) =ᵐ[μ]
      extCondExp (ℱ k) μ (fun ω' ↦ ‖g (k + 1) ω' - g k ω'‖ₑ ^ 2) := fun k ↦
    extCondExp_congr_ae (ℱ k)
      (((hf (k + 1)).sub (hf k)).aemeasurable.eNorm.pow_const 2)
      (((hg (k + 1)).sub (hg k)).aemeasurable.eNorm.pow_const 2)
      (((h (k + 1)).sub (h k)).mono fun ω hω ↦ by dsimp only [Pi.sub_apply] at hω; simp [hω])
  filter_upwards [ae_all_iff.2 hstep] with ω hω
  simp only [martingaleCondQuadVar_def, martingaleCondQuadVarUpTo_def]
  exact iSup_congr fun n ↦ congrArg (· ^ (1 / 2 : ℝ)) (Finset.sum_congr rfl fun k _ ↦ hω k)

/-- A.e. congruence of `eMartingaleHardysNorm` under coordinatewise a.e. equality. -/
theorem eMartingaleHardysNorm_congr_ae {μ : Measure Ω} [IsFiniteMeasure μ]
    {ℱ : Filtration ℕ m0} (p : ℝ≥0∞) {f g : ℕ → Ω → ℝ}
    (hf : ∀ k, AEStronglyMeasurable (f k) μ) (hg : ∀ k, AEStronglyMeasurable (g k) μ)
    (h : ∀ k, f k =ᵐ[μ] g k) :
    eMartingaleHardysNorm f ℱ μ p = eMartingaleHardysNorm g ℱ μ p :=
  eLpNorm_congr_ae (martingaleCondQuadVar_congr_ae hf hg h)

end CondHelpers

/-! ### 2. Conditional Hardy space $H_p^s$, completeness, uniform convexity, and reflexivity -/

section HardyCond

variable {Ω : Type*} {m0 : MeasurableSpace Ω}

/-- Membership predicate for the conditional Hardy space $H_p^s(\mathcal{F}, \mu)$
of martingales starting a.e. at `0` with finite `eMartingaleHardysNorm`. -/
def MemHardyCond (f : ℕ → Ω → ℝ) (p : ℝ≥0∞) (ℱ : Filtration ℕ m0) (μ : Measure Ω) : Prop :=
  Martingale f ℱ μ ∧ f 0 =ᵐ[μ] 0 ∧ eMartingaleHardysNorm f ℱ μ p < ⊤

theorem memHardyCond_def (f : ℕ → Ω → ℝ) (p : ℝ≥0∞) (ℱ : Filtration ℕ m0) (μ : Measure Ω) :
    MemHardyCond f p ℱ μ ↔
      Martingale f ℱ μ ∧ f 0 =ᵐ[μ] 0 ∧ eMartingaleHardysNorm f ℱ μ p < ⊤ := Iff.rfl

/-- The conditional martingale Hardy Banach space $H_p^s(\mathcal{F}, \mu)$ for $1 \le p \le \infty$
consisting of discrete-time martingales with `f 0 =ᵐ[μ] 0` and finite `‖s(f)‖_p`, quotiented by
a.e.-equality at every time step. -/
structure HardyCondSpace (p : ℝ≥0∞) (ℱ : Filtration ℕ m0) (μ : Measure Ω) [Fact (1 ≤ p)] where
  /-- Underlying sequence of a.e.-equivalence classes. -/
  toFun : ℕ → (Ω →ₘ[μ] ℝ)
  /-- Existence of an adapted martingale representative starting a.e. at `0`. -/
  exists_martingale' : ∃ rep : ℕ → Ω → ℝ,
    Martingale rep ℱ μ ∧ rep 0 =ᵐ[μ] 0 ∧ ∀ k, rep k =ᵐ[μ] ⇑(toFun k)
  /-- Finiteness of the conditional square-function $L^p$ norm. -/
  eMartingaleHardysNorm_lt_top' :
    eMartingaleHardysNorm (fun k ↦ ⇑(toFun k)) ℱ μ p < ⊤

namespace HardyCondSpace

section BasicOps

variable {p : ℝ≥0∞} {ℱ : Filtration ℕ m0} {μ : Measure Ω} [Fact (1 ≤ p)]

instance instCoeFun : CoeFun (HardyCondSpace p ℱ μ) (fun _ ↦ ℕ → Ω → ℝ) where
  coe f k := ⇑(f.toFun k)

@[simp] theorem coe_mk (toFun : ℕ → (Ω →ₘ[μ] ℝ))
    (h1 : ∃ rep : ℕ → Ω → ℝ, Martingale rep ℱ μ ∧ rep 0 =ᵐ[μ] 0 ∧ ∀ k, rep k =ᵐ[μ] ⇑(toFun k))
    (h2 : eMartingaleHardysNorm (fun k ↦ ⇑(toFun k)) ℱ μ p < ⊤) (k : ℕ) :
    ((⟨toFun, h1, h2⟩ : HardyCondSpace p ℱ μ) k) = ⇑(toFun k) := rfl

@[ext] theorem ext {f₁ f₂ : HardyCondSpace p ℱ μ} (h : ∀ k, f₁ k =ᵐ[μ] f₂ k) : f₁ = f₂ := by
  cases f₁; cases f₂; congr 1; exact funext fun k ↦ AEEqFun.ext (h k)

theorem ext_toFun {f₁ f₂ : HardyCondSpace p ℱ μ} (h : f₁.toFun = f₂.toFun) : f₁ = f₂ := by
  cases f₁; cases f₂; subst h; rfl

/-- An adapted martingale representative for `f : HardyCondSpace p ℱ μ`. -/
def rep (f : HardyCondSpace p ℱ μ) : ℕ → Ω → ℝ := Classical.choose f.exists_martingale'

theorem martingale_rep (f : HardyCondSpace p ℱ μ) : Martingale f.rep ℱ μ :=
  (Classical.choose_spec f.exists_martingale').1

theorem stronglyAdapted_rep (f : HardyCondSpace p ℱ μ) : StronglyAdapted ℱ f.rep :=
  f.martingale_rep.stronglyAdapted

theorem rep_aestronglyMeasurable (f : HardyCondSpace p ℱ μ) (k : ℕ) :
    AEStronglyMeasurable (f.rep k) μ :=
  ((f.stronglyAdapted_rep k).mono (ℱ.le k)).aestronglyMeasurable

theorem rep_zero_ae (f : HardyCondSpace p ℱ μ) : f.rep 0 =ᵐ[μ] 0 :=
  (Classical.choose_spec f.exists_martingale').2.1

theorem coeFn_rep (f : HardyCondSpace p ℱ μ) (k : ℕ) : f.rep k =ᵐ[μ] f k :=
  (Classical.choose_spec f.exists_martingale').2.2 k

theorem aestronglyMeasurable_coord (f : HardyCondSpace p ℱ μ) (k : ℕ) :
    AEStronglyMeasurable (f k) μ := (f.toFun k).aestronglyMeasurable

end BasicOps

variable {p : ℝ≥0∞} {ℱ : Filtration ℕ m0} {μ : Measure Ω} [Fact (1 ≤ p)] [IsFiniteMeasure μ]

theorem eMartingaleHardysNorm_rep (f : HardyCondSpace p ℱ μ) :
    eMartingaleHardysNorm f.rep ℱ μ p = eMartingaleHardysNorm f ℱ μ p :=
  eMartingaleHardysNorm_congr_ae p f.rep_aestronglyMeasurable
    f.aestronglyMeasurable_coord f.coeFn_rep

noncomputable instance instSMul : SMul ℝ (HardyCondSpace p ℱ μ) :=
  ⟨fun c f ↦ ⟨fun k ↦ c • f.toFun k,
    ⟨c • f.rep, f.martingale_rep.smul c, by
      filter_upwards [f.rep_zero_ae] with ω h1; simp [h1],
      fun k ↦ (f.coeFn_rep k).const_smul c |>.trans (AEEqFun.coeFn_smul c (f.toFun k)).symm⟩, by
    have hae : ∀ k, ⇑(c • f.toFun k) =ᵐ[μ] (c • f.rep) k := fun k ↦
      (AEEqFun.coeFn_smul c (f.toFun k)).trans ((f.coeFn_rep k).symm.const_smul c)
    rw [eMartingaleHardysNorm_congr_ae p (fun k ↦ (c • f.toFun k).aestronglyMeasurable)
        (fun k ↦ ((f.stronglyAdapted_rep.smul c k).mono (ℱ.le k)).aestronglyMeasurable) hae,
      eMartingaleHardysNorm_smul c f.stronglyAdapted_rep p, f.eMartingaleHardysNorm_rep]
    exact ENNReal.mul_lt_top eNorm_lt_top f.eMartingaleHardysNorm_lt_top'⟩⟩

noncomputable instance instZero : Zero (HardyCondSpace p ℱ μ) :=
  ⟨⟨(0 : ℕ → (Ω →ₘ[μ] ℝ)),
    ⟨(0 : ℕ → Ω → ℝ), martingale_zero (E := ℝ) ℱ μ, .rfl,
      fun _ ↦ AEEqFun.coeFn_zero.symm⟩, by
    have h0 : eMartingaleHardysNorm (fun _ ↦ (0 : Ω → ℝ)) ℱ μ p = 0 :=
      eMartingaleHardysNorm_zero ℱ μ p
    have heq : eMartingaleHardysNorm (fun k ↦ ⇑((0 : ℕ → (Ω →ₘ[μ] ℝ)) k)) ℱ μ p =
        eMartingaleHardysNorm (fun _ ↦ (0 : Ω → ℝ)) ℱ μ p :=
      eMartingaleHardysNorm_congr_ae p (fun _ ↦ (0 : Ω →ₘ[μ] ℝ).aestronglyMeasurable)
        (fun _ ↦ (aestronglyMeasurable_zero : AEStronglyMeasurable (0 : Ω → ℝ) μ))
        (fun _ ↦ AEEqFun.coeFn_zero)
    rw [heq, h0]; exact ENNReal.zero_lt_top⟩⟩

noncomputable instance instAdd : Add (HardyCondSpace p ℱ μ) :=
  ⟨fun f g ↦ ⟨f.toFun + g.toFun,
    ⟨f.rep + g.rep, f.martingale_rep.add g.martingale_rep, by
      filter_upwards [f.rep_zero_ae, g.rep_zero_ae] with ω h1 h2; simp [h1, h2],
      fun k ↦ ((f.coeFn_rep k).add (g.coeFn_rep k)).trans
        (AEEqFun.coeFn_add (f.toFun k) (g.toFun k)).symm⟩, by
    have hae : ∀ k, ⇑((f.toFun + g.toFun) k) =ᵐ[μ] (f.rep + g.rep) k := fun k ↦
      (AEEqFun.coeFn_add (f.toFun k) (g.toFun k)).trans
        ((f.coeFn_rep k).symm.add (g.coeFn_rep k).symm)
    rw [eMartingaleHardysNorm_congr_ae p (fun k ↦ ((f.toFun + g.toFun) k).aestronglyMeasurable)
        (fun k ↦ (((f.stronglyAdapted_rep.add g.stronglyAdapted_rep) k).mono
          (ℱ.le k)).aestronglyMeasurable) hae]
    refine (eMartingaleHardysNorm_add_le f.stronglyAdapted_rep g.stronglyAdapted_rep p).trans_lt ?_
    rw [f.eMartingaleHardysNorm_rep, g.eMartingaleHardysNorm_rep]
    exact ENNReal.mul_lt_top (ENNReal.LpAddConst_lt_top p) (ENNReal.add_lt_top.2
      ⟨f.eMartingaleHardysNorm_lt_top', g.eMartingaleHardysNorm_lt_top'⟩)⟩⟩

noncomputable instance instNeg : Neg (HardyCondSpace p ℱ μ) :=
  ⟨fun f ↦ ⟨-f.toFun,
    ⟨-f.rep, f.martingale_rep.neg, by
      filter_upwards [f.rep_zero_ae] with ω h1; simp [h1],
      fun k ↦ (f.coeFn_rep k).neg.trans (AEEqFun.coeFn_neg (f.toFun k)).symm⟩, by
    have hae : ∀ k, ⇑((-f.toFun) k) =ᵐ[μ] (-f.rep) k := fun k ↦
      (AEEqFun.coeFn_neg (f.toFun k)).trans (f.coeFn_rep k).symm.neg
    rw [eMartingaleHardysNorm_congr_ae p (fun k ↦ ((-f.toFun) k).aestronglyMeasurable)
        (fun k ↦ ((f.stronglyAdapted_rep.neg k).mono (ℱ.le k)).aestronglyMeasurable) hae,
      eMartingaleHardysNorm_def, show martingaleCondQuadVar (-f.rep) ℱ μ =
        martingaleCondQuadVar f.rep ℱ μ from funext (martingaleCondQuadVar_neg f.rep ℱ μ),
      ← eMartingaleHardysNorm_def, f.eMartingaleHardysNorm_rep]
    exact f.eMartingaleHardysNorm_lt_top'⟩⟩

noncomputable instance instSub : Sub (HardyCondSpace p ℱ μ) :=
  ⟨fun f g ↦ ⟨f.toFun - g.toFun,
    ⟨f.rep - g.rep, f.martingale_rep.sub g.martingale_rep, by
      filter_upwards [f.rep_zero_ae, g.rep_zero_ae] with ω h1 h2; simp [h1, h2],
      fun k ↦ ((f.coeFn_rep k).sub (g.coeFn_rep k)).trans
        (AEEqFun.coeFn_sub (f.toFun k) (g.toFun k)).symm⟩, by
    have hae : ∀ k, ⇑((f.toFun - g.toFun) k) =ᵐ[μ] (f.rep - g.rep) k := fun k ↦
      (AEEqFun.coeFn_sub (f.toFun k) (g.toFun k)).trans
        ((f.coeFn_rep k).symm.sub (g.coeFn_rep k).symm)
    rw [eMartingaleHardysNorm_congr_ae p (fun k ↦ ((f.toFun - g.toFun) k).aestronglyMeasurable)
        (fun k ↦ (((f.stronglyAdapted_rep.sub g.stronglyAdapted_rep) k).mono
          (ℱ.le k)).aestronglyMeasurable) hae]
    have hsub : f.rep - g.rep = f.rep + (-g.rep) := sub_eq_add_neg _ _
    rw [hsub]
    refine (eMartingaleHardysNorm_add_le
      f.stronglyAdapted_rep g.stronglyAdapted_rep.neg p).trans_lt ?_
    simp_rw [eMartingaleHardysNorm_def]
    rw [show martingaleCondQuadVar (-g.rep) ℱ μ = martingaleCondQuadVar g.rep ℱ μ from
      funext (martingaleCondQuadVar_neg g.rep ℱ μ)]
    simp_rw [← eMartingaleHardysNorm_def, f.eMartingaleHardysNorm_rep, g.eMartingaleHardysNorm_rep]
    exact ENNReal.mul_lt_top (ENNReal.LpAddConst_lt_top p) (ENNReal.add_lt_top.2
      ⟨f.eMartingaleHardysNorm_lt_top', g.eMartingaleHardysNorm_lt_top'⟩)⟩⟩

theorem coeFn_zero (k : ℕ) : (0 : HardyCondSpace p ℱ μ) k =ᵐ[μ] 0 := AEEqFun.coeFn_zero

theorem coeFn_neg (f : HardyCondSpace p ℱ μ) (k : ℕ) : (-f) k =ᵐ[μ] -(f k) := AEEqFun.coeFn_neg _

theorem coeFn_add (f g : HardyCondSpace p ℱ μ) (k : ℕ) :
    (f + g) k =ᵐ[μ] f k + g k := AEEqFun.coeFn_add _ _

theorem coeFn_sub (f g : HardyCondSpace p ℱ μ) (k : ℕ) :
    (f - g) k =ᵐ[μ] f k - g k := AEEqFun.coeFn_sub _ _

theorem coeFn_smul (c : ℝ) (f : HardyCondSpace p ℱ μ) (k : ℕ) :
    (c • f) k =ᵐ[μ] c • f k := AEEqFun.coeFn_smul c (f.toFun k)

noncomputable instance instAddCommGroup : AddCommGroup (HardyCondSpace p ℱ μ) where
  nsmul := nsmulRec; zsmul := zsmulRec
  add_assoc a b c := ext_toFun (add_assoc a.toFun b.toFun c.toFun)
  zero_add a := ext_toFun (zero_add a.toFun)
  add_zero a := ext_toFun (add_zero a.toFun)
  add_comm a b := ext_toFun (add_comm a.toFun b.toFun)
  sub_eq_add_neg a b := ext_toFun (sub_eq_add_neg a.toFun b.toFun)
  neg_add_cancel a := ext_toFun (neg_add_cancel a.toFun)

noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (HardyCondSpace p ℱ μ) :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun := fun f ↦ (eMartingaleHardysNorm f ℱ μ p).toReal
      map_zero' := by
        have h0 : eMartingaleHardysNorm (fun _ ↦ (0 : Ω → ℝ)) ℱ μ p = 0 :=
          eMartingaleHardysNorm_zero ℱ μ p
        have heq : eMartingaleHardysNorm (0 : HardyCondSpace p ℱ μ) ℱ μ p =
            eMartingaleHardysNorm (fun _ ↦ (0 : Ω → ℝ)) ℱ μ p :=
          eMartingaleHardysNorm_congr_ae p
            (fun k ↦ (0 : HardyCondSpace p ℱ μ).aestronglyMeasurable_coord k)
            (fun _ ↦ (aestronglyMeasurable_zero : AEStronglyMeasurable (0 : Ω → ℝ) μ))
            (coeFn_zero (p := p) (ℱ := ℱ) (μ := μ))
        rw [heq, h0, ENNReal.toReal_zero]
      add_le' := fun f g ↦ by
        have hp1 : 1 ≤ p := Fact.out
        have htri : eMartingaleHardysNorm (f + g) ℱ μ p ≤
            eMartingaleHardysNorm f ℱ μ p + eMartingaleHardysNorm g ℱ μ p := by
          rw [eMartingaleHardysNorm_congr_ae p (fun k ↦ (f + g).aestronglyMeasurable_coord k)
            (fun k ↦ (((f.stronglyAdapted_rep.add g.stronglyAdapted_rep) k).mono
              (ℱ.le k)).aestronglyMeasurable)
            (fun k ↦ (coeFn_add f g k).trans ((f.coeFn_rep k).symm.add (g.coeFn_rep k).symm)),
            eMartingaleHardysNorm_def]
          refine (eLpNorm_mono_eNorm_ae (aestronglyMeasurable_martingaleCondQuadVar _ ℱ μ)
            ((martingaleCondQuadVar_add_le_ae f.stronglyAdapted_rep g.stronglyAdapted_rep).mono
              fun ω hω ↦ by rw [eNorm_eq_self, eNorm_eq_self]; exact hω)).trans
            ((eLpNorm_add_le hp1).trans ?_)
          rw [← eMartingaleHardysNorm_def, ← eMartingaleHardysNorm_def,
            f.eMartingaleHardysNorm_rep, g.eMartingaleHardysNorm_rep]
        rw [← ENNReal.toReal_add f.eMartingaleHardysNorm_lt_top'.ne
          g.eMartingaleHardysNorm_lt_top'.ne]
        exact ENNReal.toReal_mono (ENNReal.add_lt_top.2
          ⟨f.eMartingaleHardysNorm_lt_top', g.eMartingaleHardysNorm_lt_top'⟩).ne htri
      neg' := fun f ↦ by
        rw [eMartingaleHardysNorm_congr_ae p (fun k ↦ (-f).aestronglyMeasurable_coord k)
          (fun k ↦ ((f.stronglyAdapted_rep.neg k).mono (ℱ.le k)).aestronglyMeasurable)
          (fun k ↦ (coeFn_neg f k).trans (f.coeFn_rep k).symm.neg),
          eMartingaleHardysNorm_def, show martingaleCondQuadVar (-f.rep) ℱ μ =
            martingaleCondQuadVar f.rep ℱ μ from funext (martingaleCondQuadVar_neg f.rep ℱ μ),
          ← eMartingaleHardysNorm_def, f.eMartingaleHardysNorm_rep]
      eq_zero_of_map_eq_zero' := fun f hf ↦ by
        have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
        have he0 : eMartingaleHardysNorm f.rep ℱ μ p = 0 := by
          rw [f.eMartingaleHardysNorm_rep]
          exact (ENNReal.toReal_eq_zero_iff _).1 hf |>.resolve_right
            f.eMartingaleHardysNorm_lt_top'.ne
        have hs0 : martingaleCondQuadVar f.rep ℱ μ =ᵐ[μ] 0 :=
          (eLpNorm_eq_zero_iff (p := p) hp0).1 he0
        have hdiff0 : ∀ k : ℕ, f.rep (k + 1) - f.rep k =ᵐ[μ] 0 := fun k ↦ by
          have hc0 : extCondExp (ℱ k) μ (fun ω' ↦ ‖f.rep (k + 1) ω' - f.rep k ω'‖ₑ ^ 2)
              =ᵐ[μ] 0 := hs0.mono fun ω hω ↦ by
            have hω0 : martingaleCondQuadVar f.rep ℱ μ ω = 0 := hω
            have hle : extCondExp (ℱ k) μ (fun ω' ↦ ‖f.rep (k + 1) ω' - f.rep k ω'‖ₑ ^ 2) ω ≤
                martingaleCondQuadVar f.rep ℱ μ ω ^ (2 : ℝ) := by
              have hle1 : extCondExp (ℱ k) μ (fun ω' ↦
                    ‖f.rep (k + 1) ω' - f.rep k ω'‖ₑ ^ 2) ω ≤
                  ∑ j ∈ Finset.range (k + 1), extCondExp (ℱ j) μ
                    (fun ω' ↦ ‖f.rep (j + 1) ω' - f.rep j ω'‖ₑ ^ 2) ω :=
                Finset.single_le_sum
                  (f := fun j ↦ extCondExp (ℱ j) μ
                    (fun ω' ↦ ‖f.rep (j + 1) ω' - f.rep j ω'‖ₑ ^ 2) ω)
                  (fun _ _ ↦ zero_le) (Finset.mem_range.2 (Nat.lt_succ_self k))
              rw [← martingaleCondQuadVarUpTo_sq f.rep ℱ μ (k + 1) ω] at hle1
              exact hle1.trans (ENNReal.rpow_le_rpow
                (martingaleCondQuadVarUpTo_le_martingaleCondQuadVar f.rep ℱ μ (k + 1) ω)
                (by norm_num))
            have h0' : martingaleCondQuadVar f.rep ℱ μ ω ^ (2 : ℝ) = 0 := by simp [hω0]
            exact le_antisymm (hle.trans_eq h0') zero_le
          have hXm : Measurable (fun ω' ↦ ‖f.rep (k + 1) ω' - f.rep k ω'‖ₑ ^ 2) :=
            ((((f.stronglyAdapted_rep (k + 1)).mono (ℱ.le (k + 1))).sub
              ((f.stronglyAdapted_rep k).mono (ℱ.le k))).measurable.eNorm).pow_const 2
          have hint0 : ∫⁻ ω, ‖f.rep (k + 1) ω - f.rep k ω‖ₑ ^ 2 ∂μ = 0 := by
            rw [← lintegral_extCondExp (ℱ.le k) hXm.aemeasurable]
            exact lintegral_eq_zero_of_ae_eq_zero hc0
          exact ((lintegral_eq_zero_iff hXm).1 hint0).mono fun ω hω ↦
            eNorm_eq_zero.1 (sq_eq_zero_iff.1 hω)
        have hrep0 : ∀ k : ℕ, f.rep k =ᵐ[μ] 0 := fun k ↦ by
          induction k with
          | zero => exact f.rep_zero_ae
          | succ j ih =>
            filter_upwards [ih, hdiff0 j] with ω h1 h2
            dsimp only [Pi.sub_apply, Pi.zero_apply] at h1 h2 ⊢; linarith
        ext k
        filter_upwards [f.coeFn_rep k, hrep0 k, coeFn_zero (p := p) (ℱ := ℱ) (μ := μ) k] with
          ω h1 h2 h3
        rw [← h1, h2, h3] }

theorem norm_def (f : HardyCondSpace p ℱ μ) :
    ‖f‖ = (eMartingaleHardysNorm f ℱ μ p).toReal := rfl

theorem enorm_def (f : HardyCondSpace p ℱ μ) :
    ‖f‖ₑ = eMartingaleHardysNorm f ℱ μ p := by
  rw [← ofReal_norm f, norm_def, ENNReal.ofReal_toReal f.eMartingaleHardysNorm_lt_top'.ne]

noncomputable instance instNormedSpace : NormedSpace ℝ (HardyCondSpace p ℱ μ) where
  one_smul f := ext_toFun (one_smul ℝ f.toFun)
  mul_smul a b f := ext_toFun (mul_smul a b f.toFun)
  smul_zero a := ext_toFun (smul_zero a)
  smul_add a f₁ f₂ := ext_toFun (smul_add a f₁.toFun f₂.toFun)
  add_smul a b f := ext_toFun (add_smul a b f.toFun)
  zero_smul f := ext_toFun (zero_smul ℝ f.toFun)
  norm_smul_le c f := by
    change (eMartingaleHardysNorm (c • f) ℱ μ p).toReal ≤ ‖c‖ * ‖f‖
    rw [eMartingaleHardysNorm_congr_ae p
        (fun k ↦ (c • f).aestronglyMeasurable_coord k)
        (fun k ↦ ((f.stronglyAdapted_rep.smul c k).mono (ℱ.le k)).aestronglyMeasurable)
        (fun k ↦ (coeFn_smul c f k).trans ((f.coeFn_rep k).symm.const_smul c)),
      eMartingaleHardysNorm_smul c f.stronglyAdapted_rep p, f.eMartingaleHardysNorm_rep,
      ENNReal.toReal_mul, ← norm_def]
    simp [Real.eNorm_eq_ofReal_abs]

/-- Embed a `MemHardyCond` martingale into `HardyCondSpace p ℱ μ`. -/
def ofMem {f : ℕ → Ω → ℝ} (hf : MemHardyCond f p ℱ μ) : HardyCondSpace p ℱ μ :=
  ⟨fun k ↦ AEEqFun.mk (f k) (((hf.1.stronglyAdapted k).mono (ℱ.le k)).aestronglyMeasurable),
    ⟨f, hf.1, hf.2.1, fun k ↦ (AEEqFun.coeFn_mk _ _).symm⟩, by
    rw [← eMartingaleHardysNorm_congr_ae p
      (fun k ↦ ((hf.1.stronglyAdapted k).mono (ℱ.le k)).aestronglyMeasurable)
      (fun k ↦ (AEEqFun.mk (f k) _).aestronglyMeasurable) (fun k ↦ (AEEqFun.coeFn_mk _ _).symm)]
    exact hf.2.2⟩

@[simp] theorem toFun_ofMem {f : ℕ → Ω → ℝ} (hf : MemHardyCond f p ℱ μ) (k : ℕ) :
    (ofMem hf).toFun k =
      AEEqFun.mk (f k) (((hf.1.stronglyAdapted k).mono (ℱ.le k)).aestronglyMeasurable) := rfl

theorem coeFn_ofMem {f : ℕ → Ω → ℝ} (hf : MemHardyCond f p ℱ μ) (k : ℕ) :
    ofMem hf k =ᵐ[μ] f k := AEEqFun.coeFn_mk _ _

theorem norm_ofMem {f : ℕ → Ω → ℝ} (hf : MemHardyCond f p ℱ μ) :
    ‖ofMem hf‖ = (eMartingaleHardysNorm f ℱ μ p).toReal := by
  rw [norm_def, eMartingaleHardysNorm_congr_ae p (fun k ↦ (ofMem hf).aestronglyMeasurable_coord k)
    (fun k ↦ ((hf.1.stronglyAdapted k).mono (ℱ.le k)).aestronglyMeasurable) (coeFn_ofMem hf)]

theorem lintegral_martingaleDiff_le_eMartingaleHardysNorm (f : HardyCondSpace p ℱ μ) (k : ℕ) :
    ∫⁻ ω, ‖martingaleDiff f.rep (k + 1) ω‖ₑ ∂μ ≤
      eLpNorm (martingaleCondQuadVar f.rep ℱ μ) 1 μ := by
  have hXm : Measurable[m0] (fun ω' ↦ ‖martingaleDiff f.rep (k + 1) ω'‖ₑ) :=
    (((f.stronglyAdapted_rep (k + 1)).mono (ℱ.le (k + 1))).sub
      ((f.stronglyAdapted_rep k).mono (ℱ.le k))).measurable.eNorm
  have h1 : ∫⁻ ω, ‖martingaleDiff f.rep (k + 1) ω‖ₑ ∂μ =
      ∫⁻ ω, extCondExp (ℱ k) μ (fun ω' ↦ ‖martingaleDiff f.rep (k + 1) ω'‖ₑ * 1) ω ∂μ := by
    simp only [mul_one]; exact (lintegral_extCondExp (ℱ.le k) hXm.aemeasurable).symm
  rw [h1]
  have hcs := extCondExp_mul_le_extCondExp_sq (ℱ.le k) (μ := μ) hXm
    (measurable_const (a := (1 : ℝ≥0∞)))
  have hce1 : extCondExp (ℱ k) μ (fun _ ↦ (1 : ℝ≥0∞) ^ 2) =ᵐ[μ] 1 := by
    filter_upwards [extCondExp_ofReal_ae_eq (ℱ.le k) (μ := μ)
      (.of_forall fun _ ↦ zero_le_one) (integrable_const (1 : ℝ))] with ω hω
    simpa [condExp_const (ℱ.le k)] using hω
  refine (lintegral_mono_ae (g := martingaleCondQuadVar f.rep ℱ μ)
    (hcs.trans (hce1.mono fun ω hω ↦ ?_))).trans ?_
  · simp only [hω, Pi.one_apply, ENNReal.one_rpow, mul_one, martingaleDiff_succ]
    have hle : extCondExp (ℱ k) μ (fun ω' ↦ ‖f.rep (k + 1) ω' - f.rep k ω'‖ₑ ^ 2) ω ≤
        martingaleCondQuadVar f.rep ℱ μ ω ^ (2 : ℝ) := by
      have hle1 : extCondExp (ℱ k) μ (fun ω' ↦ ‖f.rep (k + 1) ω' - f.rep k ω'‖ₑ ^ 2) ω ≤
          ∑ j ∈ Finset.range (k + 1), extCondExp (ℱ j) μ
            (fun ω' ↦ ‖f.rep (j + 1) ω' - f.rep j ω'‖ₑ ^ 2) ω :=
        Finset.single_le_sum
          (f := fun j ↦ extCondExp (ℱ j) μ
            (fun ω' ↦ ‖f.rep (j + 1) ω' - f.rep j ω'‖ₑ ^ 2) ω)
          (fun _ _ ↦ zero_le) (Finset.mem_range.2 (Nat.lt_succ_self k))
      rw [← martingaleCondQuadVarUpTo_sq f.rep ℱ μ (k + 1) ω] at hle1
      exact hle1.trans (ENNReal.rpow_le_rpow
        (martingaleCondQuadVarUpTo_le_martingaleCondQuadVar f.rep ℱ μ (k + 1) ω) (by norm_num))
    exact (ENNReal.rpow_le_rpow hle (by norm_num)).trans_eq (by
      rw [← ENNReal.rpow_mul, mul_one_div_cancel (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one])
  · rw [eLpNorm_one_eq_lintegral_eNorm (aestronglyMeasurable_martingaleCondQuadVar _ ℱ μ)]
    simp only [eNorm_eq_self, le_rfl]

theorem eLpNorm_coord_one_le (f : HardyCondSpace p ℱ μ) (k : ℕ) :
    eLpNorm (f.rep k) 1 μ ≤
      (k : ℝ≥0∞) * (μ univ ^ (1 - 1 / p.toReal)) * eMartingaleHardysNorm f ℱ μ p := by
  have hp1 : (1 : ℝ≥0∞) ≤ p := Fact.out
  have h1p : eLpNorm (martingaleCondQuadVar f.rep ℱ μ) 1 μ ≤
      eLpNorm (martingaleCondQuadVar f.rep ℱ μ) p μ * μ univ ^ (1 - 1 / p.toReal) := by
    simpa only [one_div, ENNReal.toReal_one, inv_one] using
      eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp1
        (aestronglyMeasurable_martingaleCondQuadVar _ ℱ μ)
  change eLpNorm (martingaleCondQuadVar f.rep ℱ μ) 1 μ ≤
    eMartingaleHardysNorm f.rep ℱ μ p * μ univ ^ (1 - 1 / p.toReal) at h1p
  rw [f.eMartingaleHardysNorm_rep] at h1p
  induction k with
  | zero =>
    have he0 : eLpNorm (f.rep 0) 1 μ = 0 :=
      (eLpNorm_eq_zero_iff (p := 1) one_ne_zero).2 f.rep_zero_ae
    simp [he0]
  | succ j ih =>
    have hsplit : f.rep (j + 1) = f.rep j + martingaleDiff f.rep (j + 1) := by
      ext ω; simp [martingaleDiff_succ]
    rw [hsplit]
    have hadd := eLpNorm_add_le (le_rfl : (1 : ℝ≥0∞) ≤ 1)
      (f := f.rep j) (g := martingaleDiff f.rep (j + 1)) (μ := μ)
    have hmeas_diff : AEStronglyMeasurable (martingaleDiff f.rep (j + 1)) μ :=
      ((f.rep_aestronglyMeasurable (j + 1)).sub (f.rep_aestronglyMeasurable j)).congr
        (.of_forall fun ω ↦ by simp [martingaleDiff_succ])
    have hdiff : eLpNorm (martingaleDiff f.rep (j + 1)) 1 μ ≤
        μ univ ^ (1 - 1 / p.toReal) * eMartingaleHardysNorm f ℱ μ p := by
      rw [eLpNorm_one_eq_lintegral_eNorm hmeas_diff]
      exact (f.lintegral_martingaleDiff_le_eMartingaleHardysNorm j).trans
        (h1p.trans_eq (mul_comm _ _))
    calc eLpNorm (f.rep j + martingaleDiff f.rep (j + 1)) 1 μ
        ≤ eLpNorm (f.rep j) 1 μ + eLpNorm (martingaleDiff f.rep (j + 1)) 1 μ := hadd
      _ ≤ (j : ℝ≥0∞) * μ univ ^ (1 - 1 / p.toReal) * eMartingaleHardysNorm f ℱ μ p +
            μ univ ^ (1 - 1 / p.toReal) * eMartingaleHardysNorm f ℱ μ p := add_le_add ih hdiff
      _ = ((j + 1 : ℕ) : ℝ≥0∞) * μ univ ^ (1 - 1 / p.toReal) * eMartingaleHardysNorm f ℱ μ p := by
          push_cast; ring

private lemma ennreal_liminf_eq_iSup_iInf_add (a : ℕ → ℝ≥0∞) :
    atTop.liminf a = ⨆ M : ℕ, ⨅ k : ℕ, a (M + k) := by
  rw [Filter.liminf_eq_iSup_iInf_of_nat]
  refine iSup_congr fun M ↦ le_antisymm
    (le_iInf fun k ↦ iInf_le_of_le (M + k) (iInf_le_of_le (Nat.le_add_right _ _) le_rfl))
    (le_iInf fun k ↦ le_iInf fun hk ↦ ?_)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  exact iInf_le (fun j ↦ a (M + j)) j

private lemma ennreal_liminf_add_le (a b : ℕ → ℝ≥0∞) :
    atTop.liminf a + atTop.liminf b ≤ atTop.liminf (fun m ↦ a m + b m) := by
  simp only [ennreal_liminf_eq_iSup_iInf_add]
  have hmono : ∀ u : ℕ → ℝ≥0∞, Monotone (fun M : ℕ ↦ ⨅ k : ℕ, u (M + k)) := fun u M N hMN ↦
    le_iInf fun k ↦ iInf_le_of_le (k + (N - M)) (by
      have h : M + (k + (N - M)) = N + k := by omega
      rw [h])
  rw [iSup_add_iSup_of_monotone (hmono a) (hmono b)]
  exact iSup_le fun M ↦ le_iSup_of_le M (le_iInf fun k ↦ add_le_add (iInf_le _ k) (iInf_le _ k))

private lemma finset_sum_liminf_le {ι : Type*} (s : Finset ι) (F : ι → ℕ → ℝ≥0∞) :
    ∑ i ∈ s, atTop.liminf (F i) ≤ atTop.liminf (fun m ↦ ∑ i ∈ s, F i m) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    simp_rw [Finset.sum_insert has]
    exact (add_le_add le_rfl ih).trans (ennreal_liminf_add_le (F a) (fun m ↦ ∑ i ∈ s, F i m))

/-- Completeness of the conditional Hardy space $H_p^s(\mathcal{F}, \mu)$ (`1 ≤ p < ∞`). -/
theorem completeSpace (hp_top : p ≠ ∞) : CompleteSpace (HardyCondSpace p ℱ μ) := by
  let B : ℕ → ℝ := fun n ↦ (1 / 2 : ℝ) ^ n
  refine Metric.complete_of_convergent_controlled_sequences B
    (fun n ↦ pow_pos (by norm_num) n) fun f hf ↦ ?_
  let B1 : ℕ → ℝ≥0∞ := fun n ↦ ENNReal.ofReal (B n)
  have hB1_ne : ∑' i : ℕ, B1 i ≠ ⊤ := by
    rw [(ENNReal.ofReal_tsum_of_nonneg (fun n ↦ pow_nonneg (by norm_num) n)
      summable_geometric_two).symm]; exact ENNReal.ofReal_ne_top
  have hC_ne : ∀ k : ℕ, ((k : ℝ≥0∞) + 1) * (μ univ ^ (1 - 1 / p.toReal) + 1) ≠ ∞ := fun k ↦
    ENNReal.mul_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.natCast_ne_top k, ENNReal.one_ne_top⟩)
      (ENNReal.add_ne_top.2 ⟨ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.2 (by
        have h1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top (Fact.out : 1 ≤ p)
        exact div_le_one_of_le₀ h1 (zero_le_one.trans h1))) (measure_ne_top μ univ),
        ENNReal.one_ne_top⟩)
  have hC_pos : ∀ k : ℕ, (0 : ℝ≥0∞) < ((k : ℝ≥0∞) + 1) * (μ univ ^ (1 - 1 / p.toReal) + 1) :=
    fun k ↦ ENNReal.mul_pos (by positivity) (by positivity)
  have hcauchy_k : ∀ k : ℕ, ∃ ηk : Ω → ℝ, StronglyMeasurable[ℱ k] ηk ∧
      (∀ᵐ ω ∂μ, Tendsto (fun m ↦ (f m).rep k ω) atTop (𝓝 (ηk ω))) := fun k ↦ by
    let Ck : ℝ≥0∞ := ((k : ℝ≥0∞) + 1) * (μ univ ^ (1 - 1 / p.toReal) + 1)
    have hCk_sum : ∑' i : ℕ, Ck * B1 i ≠ ∞ := by
      rw [ENNReal.tsum_mul_left]; exact ENNReal.mul_ne_top (hC_ne k) hB1_ne
    have htrim := Lp.ae_tendsto_of_cauchy_eLpNorm (p := 1) (μ := μ.trim (ℱ.le k))
      (fun m ↦ ((f m).martingale_rep.stronglyMeasurable k).aestronglyMeasurable) le_rfl hCk_sum
      fun N n m hn hm ↦ by
        rw [eLpNorm_trim (ℱ.le k)
          (((f n).martingale_rep.stronglyMeasurable k).sub
            ((f m).martingale_rep.stronglyMeasurable k))]
        have heq : (f n).rep k - (f m).rep k =ᵐ[μ] (f n - f m).rep k := by
          filter_upwards [(f n).coeFn_rep k, (f m).coeFn_rep k, (f n - f m).coeFn_rep k,
            coeFn_sub (f n) (f m) k] with ω h1 h2 h3 h4
          dsimp only [Pi.sub_apply] at h4 ⊢; linarith
        have hle : eLpNorm ((f n).rep k - (f m).rep k) 1 μ ≤ Ck * ‖f n - f m‖ₑ := by
          rw [eLpNorm_congr_ae heq, (f n - f m).enorm_def]
          refine ((f n - f m).eLpNorm_coord_one_le k).trans ?_
          dsimp only [Ck]
          exact mul_le_mul' (mul_le_mul' le_self_add le_self_add) le_rfl
        have hlt := hf N n m hn hm
        rw [dist_eq_norm, norm_def, ← ENNReal.lt_ofReal_iff_toReal_lt
          (f n - f m).eMartingaleHardysNorm_lt_top'.ne, ← (f n - f m).enorm_def] at hlt
        rw [mul_comm Ck] at *
        exact hle.trans_lt (ENNReal.mul_lt_mul_left (hC_pos k).ne' (hC_ne k) hlt)
    obtain ⟨ηk, hηk_sm, hηk_lim⟩ := exists_stronglyMeasurable_limit_of_tendsto_ae (m₀ := ℱ k)
      (μ := μ.trim (ℱ.le k))
      (fun m ↦ ((f m).martingale_rep.stronglyMeasurable k).aestronglyMeasurable) htrim
    exact ⟨ηk, hηk_sm, ae_of_ae_trim (ℱ.le k) hηk_lim⟩
  choose η hη_sm hη_lim using hcauchy_k
  have hη_L1 : ∀ k n N : ℕ, N ≤ n → eLpNorm ((f n).rep k - η k) 1 μ ≤
      ((k : ℝ≥0∞) + 1) * (μ univ ^ (1 - 1 / p.toReal) + 1) * B1 N := fun k n N hnN ↦ by
    rw [eLpNorm_one_eq_lintegral_eNorm (((f n).rep_aestronglyMeasurable k).sub
      ((hη_sm k).mono (ℱ.le k)).aestronglyMeasurable)]
    refine (lintegral_mono_ae
      (g := fun ω ↦ atTop.liminf fun m ↦ ‖(f n).rep k ω - (f (max N m)).rep k ω‖ₑ)
      ((hη_lim k).mono fun ω hω ↦ ?_)).trans
      ((lintegral_liminf_le' fun m ↦ (((f n).rep_aestronglyMeasurable k).sub
        ((f (max N m)).rep_aestronglyMeasurable k)).eNorm).trans ?_)
    · have ht : Tendsto (fun m ↦ ‖(f n).rep k ω - (f (max N m)).rep k ω‖ₑ) atTop
          (𝓝 ‖(f n).rep k ω - η k ω‖ₑ) := continuous_eNorm.continuousAt.tendsto.comp
        (tendsto_const_nhds.sub
          (hω.comp (tendsto_atTop_atTop.2 fun K ↦ ⟨K, fun m hm ↦ hm.trans (le_max_right _ _)⟩)))
      exact ht.liminf_eq.ge
    · refine liminf_le_of_frequently_le (Eventually.frequently (.of_forall fun m ↦ ?_))
      rw [← eLpNorm_one_eq_lintegral_eNorm (((f n).rep_aestronglyMeasurable k).sub
        ((f (max N m)).rep_aestronglyMeasurable k))]
      have heq : (f n).rep k - (f (max N m)).rep k =ᵐ[μ] (f n - f (max N m)).rep k := by
        filter_upwards [(f n).coeFn_rep k, (f (max N m)).coeFn_rep k,
          (f n - f (max N m)).coeFn_rep k, coeFn_sub (f n) (f (max N m)) k] with ω h1 h2 h3 h4
        dsimp only [Pi.sub_apply] at h4 ⊢; linarith
      have hle : eLpNorm ((f n).rep k - (f (max N m)).rep k) 1 μ ≤
          ((k : ℝ≥0∞) + 1) * (μ univ ^ (1 - 1 / p.toReal) + 1) * ‖f n - f (max N m)‖ₑ := by
        rw [eLpNorm_congr_ae heq, (f n - f (max N m)).enorm_def]
        refine ((f n - f (max N m)).eLpNorm_coord_one_le k).trans ?_
        exact mul_le_mul' (mul_le_mul' le_self_add le_self_add) le_rfl
      have hlt := (hf N n (max N m) hnN (le_max_left _ _)).le
      rw [dist_eq_norm, norm_def] at hlt
      have hle_b := ENNReal.ofReal_le_ofReal hlt
      rw [ENNReal.ofReal_toReal (f n - f (max N m)).eMartingaleHardysNorm_lt_top'.ne,
        ← (f n - f (max N m)).enorm_def] at hle_b
      exact hle.trans (mul_le_mul' le_rfl hle_b)
  have hη_L1_tend : ∀ k, Tendsto (fun n ↦ eLpNorm ((f n).rep k - η k) 1 μ) atTop (𝓝 0) :=
    fun k ↦ by
    have hB_t : Tendsto B atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hbound : Tendsto (fun n ↦ ((k : ℝ≥0∞) + 1) * (μ univ ^ (1 - 1 / p.toReal) + 1) * B1 n)
        atTop (𝓝 0) := by
      simpa [B1] using ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal hB_t) (Or.inr (hC_ne k))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound
      (.of_forall fun _ ↦ zero_le) (eventually_atTop.2 ⟨0, fun n _ ↦ hη_L1 k n n le_rfl⟩)
  have hη_int : ∀ k, Integrable (η k) μ := fun k ↦ by
    refine ⟨((hη_sm k).mono (ℱ.le k)).aestronglyMeasurable, ?_⟩
    have htri := eLpNorm_add_le (le_rfl : (1 : ℝ≥0∞) ≤ 1)
      (f := (f 0).rep k) (g := η k - (f 0).rep k) (μ := μ)
    rw [add_sub_cancel] at htri
    have hlt_e : eLpNorm (η k) 1 μ < ⊤ := by
      refine htri.trans_lt (ENNReal.add_lt_top.2
        ⟨(memLp_one_iff_integrable.2 ((f 0).martingale_rep.integrable k)).eLpNorm_lt_top, ?_⟩)
      rw [← neg_sub ((f 0).rep k) (η k), eLpNorm_neg]
      exact (hη_L1 k 0 0 le_rfl).trans_lt
        (ENNReal.mul_lt_top (hC_ne k).lt_top ENNReal.ofReal_lt_top)
    rw [eLpNorm_one_eq_lintegral_eNorm ((hη_sm k).mono (ℱ.le k)).aestronglyMeasurable] at hlt_e
    exact hlt_e
  have hη_mart : Martingale η ℱ μ := ⟨hη_sm, fun i j hij ↦ by
    rw [← sub_ae_eq_zero, ← eLpNorm_eq_zero_iff (p := 1) one_ne_zero]
    have heq_neg : ∀ n, eLpNorm (η j - (f n).rep j) 1 μ = eLpNorm ((f n).rep j - η j) 1 μ :=
      fun n ↦ by rw [← neg_sub ((f n).rep j) (η j), eLpNorm_neg]
    have hj : Tendsto (fun n ↦ eLpNorm (η j - (f n).rep j) 1 μ) atTop (𝓝 0) := by
      simp_rw [heq_neg]; exact hη_L1_tend j
    have hbound : Tendsto (fun n ↦ eLpNorm (η j - (f n).rep j) 1 μ +
        eLpNorm ((f n).rep i - η i) 1 μ) atTop (𝓝 0) := by
      simpa only [add_zero] using hj.add (hη_L1_tend i)
    have hdiff_tend : Tendsto (fun _ : ℕ ↦ eLpNorm (μ[η j | ℱ i] - η i) 1 μ) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound
        (.of_forall fun _ ↦ zero_le) (.of_forall fun n ↦ ?_)
      have heq : μ[η j | ℱ i] - η i =ᵐ[μ]
          μ[η j - (f n).rep j | ℱ i] + ((f n).rep i - η i) := by
        filter_upwards [condExp_sub (hη_int j) ((f n).martingale_rep.integrable j) (ℱ i),
          (f n).martingale_rep.2 i j hij] with ω h1 h2
        dsimp only [Pi.sub_apply, Pi.add_apply] at h1 h2 ⊢; linarith [h1, h2]
      rw [eLpNorm_congr_ae heq]
      exact (eLpNorm_add_le (le_rfl : (1 : ℝ≥0∞) ≤ 1)).trans (add_le_add
        (eLpNorm_condExp_le_eLpNorm _ le_rfl) le_rfl)
    exact tendsto_nhds_unique tendsto_const_nhds hdiff_tend⟩
  have hη_zero : η 0 =ᵐ[μ] 0 := by
    have hae : ∀ n, (f n).rep 0 =ᵐ[μ] 0 := fun n ↦ (f n).rep_zero_ae
    filter_upwards [hη_lim 0, ae_all_iff.2 hae] with ω h1 h2
    exact tendsto_nhds_unique h1 (tendsto_const_nhds.congr fun n ↦ (h2 n).symm)
  have hdiff : ∀ n N : ℕ, N ≤ n → eMartingaleHardysNorm ((f n).rep - η) ℱ μ p ≤ B1 N := by
    intro n N hnN
    rw [eMartingaleHardysNorm_def]
    let d_lim : ℕ → Ω → ℝ := fun k ω ↦ (f n).rep k ω - η k ω
    have hd_lim_sa : StronglyAdapted ℱ d_lim :=
      (f n).stronglyAdapted_rep.sub hη_mart.stronglyAdapted
    have hK_le : ∀ K : ℕ, eLpNorm (martingaleCondQuadVarUpTo d_lim ℱ μ K) p μ ≤ B1 N := by
      intro K
      have hterm_lim : ∀ k : ℕ,
          extCondExp (ℱ k) μ (fun ω' ↦ ‖d_lim (k + 1) ω' - d_lim k ω'‖ₑ ^ 2) ≤ᵐ[μ]
          fun ω ↦ atTop.liminf (fun m ↦ extCondExp (ℱ k) μ (fun ω' ↦
            ‖((f n).rep - (f (max N m)).rep) (k + 1) ω' -
              ((f n).rep - (f (max N m)).rep) k ω'‖ₑ ^ 2) ω) := fun k ↦ by
        let Xm : ℕ → Ω → ℝ≥0∞ := fun m ω' ↦
          ‖((f n).rep - (f (max N m)).rep) (k + 1) ω' -
            ((f n).rep - (f (max N m)).rep) k ω'‖ₑ ^ 2
        have hXm_meas : ∀ m, Measurable (Xm m) := fun m ↦
          ((((((f n).stronglyAdapted_rep (k + 1)).sub
            ((f (max N m)).stronglyAdapted_rep (k + 1))).mono (ℱ.le (k + 1))).sub
            ((((f n).stronglyAdapted_rep k).sub
              ((f (max N m)).stronglyAdapted_rep k)).mono (ℱ.le k))).measurable.eNorm).pow_const 2
        have hpt : (fun ω' ↦ ‖d_lim (k + 1) ω' - d_lim k ω'‖ₑ ^ 2) ≤ᵐ[μ]
            fun ω' ↦ atTop.liminf (fun m ↦ Xm m ω') := by
          filter_upwards [hη_lim (k + 1), hη_lim k] with ω' h1 h2
          have hidx : Tendsto (fun m ↦ max N m) atTop atTop :=
            tendsto_atTop_atTop.2 fun L ↦ ⟨L, fun m hm ↦ hm.trans (le_max_right _ _)⟩
          have ht : Tendsto (fun m ↦ Xm m ω') atTop
              (𝓝 (‖d_lim (k + 1) ω' - d_lim k ω'‖ₑ ^ 2)) := by
            have hlin : Tendsto (fun m ↦
                ((f n).rep (k + 1) ω' - (f (max N m)).rep (k + 1) ω') -
                  ((f n).rep k ω' - (f (max N m)).rep k ω'))
                atTop (𝓝 (d_lim (k + 1) ω' - d_lim k ω')) :=
              (tendsto_const_nhds.sub (h1.comp hidx)).sub (tendsto_const_nhds.sub (h2.comp hidx))
            have hrpow := ((ENNReal.continuous_rpow_const (y := (2 : ℝ))).continuousAt.tendsto.comp
              (continuous_eNorm.continuousAt.tendsto.comp hlin))
            simp only [Function.comp_def, ENNReal.rpow_two] at hrpow
            exact hrpow
          exact ht.liminf_eq.ge
        have hX0_ae : AEMeasurable (fun ω' ↦ ‖d_lim (k + 1) ω' - d_lim k ω'‖ₑ ^ 2) μ :=
          ((((hd_lim_sa (k + 1)).mono (ℱ.le (k + 1))).sub
            ((hd_lim_sa k).mono (ℱ.le k))).eNorm.pow_const 2).aemeasurable
        exact (extCondExp_mono_ae (ℱ k) hX0_ae
          (Measurable.liminf hXm_meas).aemeasurable hpt).trans
          (extCondExp_liminf_le_ae (ℱ.le k) hXm_meas)
      have hsK_lim : martingaleCondQuadVarUpTo d_lim ℱ μ K ≤ᵐ[μ]
          fun ω ↦ atTop.liminf (fun m ↦ martingaleCondQuadVarUpTo
            ((f n).rep - (f (max N m)).rep) ℱ μ K ω) := by
        filter_upwards [ae_ball_iff (Finset.countable_toSet (Finset.range K)) |>.2 fun k _ ↦
          hterm_lim k] with ω hω
        rw [martingaleCondQuadVarUpTo_def]
        have hsum_le : ∑ k ∈ Finset.range K, extCondExp (ℱ k) μ
              (fun ω' ↦ ‖d_lim (k + 1) ω' - d_lim k ω'‖ₑ ^ 2) ω ≤
            atTop.liminf (fun m ↦ ∑ k ∈ Finset.range K, extCondExp (ℱ k) μ
              (fun ω' ↦ ‖((f n).rep - (f (max N m)).rep) (k + 1) ω' -
                ((f n).rep - (f (max N m)).rep) k ω'‖ₑ ^ 2) ω) :=
          (Finset.sum_le_sum fun k hk ↦ hω k hk).trans (finset_sum_liminf_le (Finset.range K) _)
        let hord :=
          (ENNReal.strictMono_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2)).orderIsoOfSurjective
            _ (ENNReal.rpow_left_bijective (by norm_num : (1 / 2 : ℝ) ≠ 0)).2
        refine (ENNReal.rpow_le_rpow hsum_le (by norm_num)).trans_eq ?_
        calc (atTop.liminf fun m ↦ ∑ k ∈ Finset.range K, extCondExp (ℱ k) μ
              (fun ω' ↦ ‖((f n).rep - (f (max N m)).rep) (k + 1) ω' -
                ((f n).rep - (f (max N m)).rep) k ω'‖ₑ ^ 2) ω) ^ (1 / 2 : ℝ)
            = atTop.liminf fun m ↦ (∑ k ∈ Finset.range K, extCondExp (ℱ k) μ
                (fun ω' ↦ ‖((f n).rep - (f (max N m)).rep) (k + 1) ω' -
                  ((f n).rep - (f (max N m)).rep) k ω'‖ₑ ^ 2) ω) ^ (1 / 2 : ℝ) :=
              hord.liminf_apply (by isBoundedDefault) (by isBoundedDefault)
                (by isBoundedDefault) (by isBoundedDefault)
          _ = atTop.liminf fun m ↦ martingaleCondQuadVarUpTo
                ((f n).rep - (f (max N m)).rep) ℱ μ K ω := by
              simp only [martingaleCondQuadVarUpTo_def]
      refine eLpNorm_le_of_le_liminf
        (fun m ↦ ((measurable_martingaleCondQuadVarUpTo _ ℱ μ K).mono
          (ℱ.le K) le_rfl).aestronglyMeasurable)
        ((measurable_martingaleCondQuadVarUpTo _ ℱ μ K).mono (ℱ.le K) le_rfl).aestronglyMeasurable
        hsK_lim fun m ↦ ?_
      have hle_s :
          eLpNorm (martingaleCondQuadVarUpTo ((f n).rep - (f (max N m)).rep) ℱ μ K) p μ ≤
            eMartingaleHardysNorm ((f n).rep - (f (max N m)).rep) ℱ μ p :=
        eLpNorm_mono_eNorm (((measurable_martingaleCondQuadVarUpTo _ ℱ μ K).mono
          (ℱ.le K) le_rfl).aestronglyMeasurable) fun ω ↦ by
          rw [eNorm_eq_self, eNorm_eq_self]
          exact martingaleCondQuadVarUpTo_le_martingaleCondQuadVar _ ℱ μ K ω
      have hcongr : eMartingaleHardysNorm ((f n).rep - (f (max N m)).rep) ℱ μ p =
          eMartingaleHardysNorm (f n - f (max N m)) ℱ μ p :=
        eMartingaleHardysNorm_congr_ae p
          (fun k ↦ ((f n).rep_aestronglyMeasurable k).sub
            ((f (max N m)).rep_aestronglyMeasurable k))
          (fun k ↦ (f n - f (max N m)).aestronglyMeasurable_coord k) fun k ↦ by
          filter_upwards [(f n).coeFn_rep k, (f (max N m)).coeFn_rep k,
            coeFn_sub (f n) (f (max N m)) k] with ω h1 h2 h3
          dsimp only [Pi.sub_apply] at h3 ⊢; linarith
      have hlt := (hf N n (max N m) hnN (le_max_left _ _)).le
      rw [dist_eq_norm, norm_def] at hlt
      have hle_b := ENNReal.ofReal_le_ofReal hlt
      rw [ENNReal.ofReal_toReal (f n - f (max N m)).eMartingaleHardysNorm_lt_top'.ne] at hle_b
      exact hle_s.trans (hcongr.trans_le hle_b)
    have hsup_eq : martingaleCondQuadVar d_lim ℱ μ =
        fun ω ↦ ⨆ K : ℕ, martingaleCondQuadVarUpTo d_lim ℱ μ K ω :=
      funext fun ω ↦ martingaleCondQuadVar_def _ ℱ μ ω
    change eLpNorm (martingaleCondQuadVar d_lim ℱ μ) p μ ≤ B1 N
    rw [hsup_eq, eLpNorm_iSup_eq (fun K ↦ (measurable_martingaleCondQuadVarUpTo _ ℱ μ K).mono
        (ℱ.le K) le_rfl) (monotone_martingaleCondQuadVarUpTo _ ℱ μ)
        (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp_top]
    exact iSup_le hK_le
  have hη_mem : MemHardyCond η p ℱ μ := ⟨hη_mart, hη_zero, by
    have heq : η = (f 0).rep + (η - (f 0).rep) := (add_sub_cancel _ _).symm
    rw [heq]
    refine (eMartingaleHardysNorm_add_le (f 0).stronglyAdapted_rep
      (hη_mart.stronglyAdapted.sub (f 0).stronglyAdapted_rep) p).trans_lt ?_
    have hneg : eMartingaleHardysNorm (η - (f 0).rep) ℱ μ p =
        eMartingaleHardysNorm ((f 0).rep - η) ℱ μ p := by
      rw [← neg_sub ((f 0).rep) η, eMartingaleHardysNorm_def,
        show martingaleCondQuadVar (-((f 0).rep - η)) ℱ μ =
          martingaleCondQuadVar ((f 0).rep - η) ℱ μ from
            funext (martingaleCondQuadVar_neg _ ℱ μ), ← eMartingaleHardysNorm_def]
    rw [(f 0).eMartingaleHardysNorm_rep, hneg]
    exact ENNReal.mul_lt_top (ENNReal.LpAddConst_lt_top p) (ENNReal.add_lt_top.2
      ⟨(f 0).eMartingaleHardysNorm_lt_top', (hdiff 0 0 le_rfl).trans_lt ENNReal.ofReal_lt_top⟩)⟩
  refine ⟨ofMem hη_mem, Metric.tendsto_atTop.2 fun δ hδ ↦ ?_⟩
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [dist_eq_norm, norm_def, eMartingaleHardysNorm_congr_ae p
    (fun k ↦ (f n - ofMem hη_mem).aestronglyMeasurable_coord k)
    (fun k ↦ ((f n).rep_aestronglyMeasurable k).sub ((hη_sm k).mono (ℱ.le k)).aestronglyMeasurable)
    (fun k ↦ (coeFn_sub (f n) (ofMem hη_mem) k).trans
      ((f n).coeFn_rep k |>.symm.sub (coeFn_ofMem hη_mem k)))]
  have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ N := pow_nonneg (by norm_num) N
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hdiff n N hn)).trans_lt
    (by simpa [B, B1, ENNReal.toReal_ofReal hnn] using hN)

private lemma exists_euclidean2_realization {A B C S M : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hS : 0 ≤ S) (hM : 0 ≤ M)
    (hC : |C| ≤ A * B) (hS_sq : S ^ 2 = A ^ 2 + 2 * C + B ^ 2)
    (hM_sq : M ^ 2 = A ^ 2 - 2 * C + B ^ 2) :
    ∃ x y : EuclideanSpace ℝ (Fin 2),
      ‖x‖ = A ∧ ‖y‖ = B ∧ ‖x + y‖ = S ∧ ‖x - y‖ = M := by
  let e := (EuclideanSpace.equiv (Fin 2) ℝ).symm
  have hnorm_sq : ∀ a b : ℝ, ‖e ![a, b]‖ ^ 2 = a ^ 2 + b ^ 2 := fun a b ↦ by
    rw [PiLp.norm_sq_eq_of_L2]
    simp [e, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  have hnorm_eq : ∀ a b : ℝ, 0 ≤ a → b = 0 → ‖e ![a, b]‖ = a := fun a b ha hb ↦ by
    subst hb; rw [← sq_eq_sq₀ (norm_nonneg _) ha, hnorm_sq]; ring
  rcases hA.eq_or_lt with rfl | hA_pos
  · have hC0 : C = 0 := abs_nonpos_iff.1 (hC.trans_eq (zero_mul B))
    refine ⟨0, e ![B, 0], by simp, hnorm_eq B 0 hB rfl, ?_, ?_⟩
    · rw [zero_add, hnorm_eq B 0 hB rfl, ← sq_eq_sq₀ hB hS, hS_sq, hC0]; ring
    · rw [zero_sub, norm_neg, hnorm_eq B 0 hB rfl, ← sq_eq_sq₀ hB hM, hM_sq, hC0]; ring
  · have hB_ge : (C / A) ^ 2 ≤ B ^ 2 := by
      rw [div_pow, div_le_iff₀ (sq_pos_of_pos hA_pos), mul_comm (B ^ 2), ← mul_pow]
      have h1 : |C| ^ 2 ≤ (A * B) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hC 2
      simpa only [sq_abs] using h1
    set d := Real.sqrt (B ^ 2 - (C / A) ^ 2)
    let x := e ![A, 0]
    let y := e ![C / A, d]
    have hx : ‖x‖ = A := hnorm_eq A 0 hA_pos.le rfl
    have hy : ‖y‖ = B := by
      rw [← sq_eq_sq₀ (norm_nonneg _) hB, hnorm_sq, Real.sq_sqrt (sub_nonneg.2 hB_ge)]; ring
    have hxy_add : x + y = e ![A + C / A, d] := by
      ext i; fin_cases i <;> simp [x, y, e]
    have hxy_sub : x - y = e ![A - C / A, -d] := by
      ext i; fin_cases i <;> simp [x, y, e]
    refine ⟨x, y, hx, hy, ?_, ?_⟩
    · rw [← sq_eq_sq₀ (norm_nonneg _) hS, hxy_add, hnorm_sq,
        Real.sq_sqrt (sub_nonneg.2 hB_ge), hS_sq]
      field_simp [hA_pos.ne']; ring
    · rw [← sq_eq_sq₀ (norm_nonneg _) hM, hxy_sub, hnorm_sq, neg_sq,
        Real.sq_sqrt (sub_nonneg.2 hB_ge), hM_sq]
      field_simp [hA_pos.ne']; ring

private lemma rpow_add_add_mul_sub_le_of_parallelogram {p η : ℝ} (hp : 1 < p) (hη : 0 < η) :
    ∃ δ > 0, ∀ A B C S M : ℝ, 0 ≤ A → 0 ≤ B → 0 ≤ S → 0 ≤ M →
      |C| ≤ A * B → S ^ 2 = A ^ 2 + 2 * C + B ^ 2 → M ^ 2 = A ^ 2 - 2 * C + B ^ 2 →
      S ^ p + δ * M ^ p ≤ (2 ^ (p - 1) + δ * η) * (A ^ p + B ^ p) := by
  obtain ⟨δ, hδ, hineq⟩ :=
    TauCeti.exists_forall_norm_add_rpow_add_mul_norm_sub_rpow_le
      (E := EuclideanSpace ℝ (Fin 2)) hp hη
  refine ⟨δ, hδ, fun A B C S M hA hB hS hM hC hS_sq hM_sq ↦ ?_⟩
  obtain ⟨x, y, rfl, rfl, rfl, rfl⟩ := exists_euclidean2_realization hA hB hS hM hC hS_sq hM_sq
  exact hineq x y

/-- **Uniform convexity of $H_p^s$** (`1 < p < ∞`) via the conditional quadratic-variation
parallelogram law and two-dimensional Euclidean realization. -/
theorem uniformConvexSpace (hp1 : 1 < p) (hp_top : p ≠ ∞) :
    UniformConvexSpace (HardyCondSpace p ℱ μ) where
  uniform_convex ε hε := by
    have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
    have hp_r : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp1
    have hp_pos : 0 < p.toReal := zero_lt_one.trans hp_r
    by_cases hε2 : 2 < ε
    · refine ⟨1, zero_lt_one, fun f hf g hg hfg ↦ ?_⟩
      have h1 : ‖f - g‖ ≤ 2 := by
        calc ‖f - g‖ ≤ ‖f‖ + ‖g‖ := norm_sub_le f g
          _ ≤ 1 + 1 := add_le_add hf.le hg.le
          _ = 2 := by norm_num
      exact False.elim (hε2.not_ge (hfg.trans h1))
    let η : ℝ := ε ^ p.toReal / 4
    have hη : 0 < η := div_pos (Real.rpow_pos_of_pos hε _) (by norm_num)
    obtain ⟨δ, hδ, hrpow⟩ := rpow_add_add_mul_sub_le_of_parallelogram hp_r hη
    let c : ℝ := 2 ^ p.toReal - δ * ε ^ p.toReal / 2
    have hc_lt : c < 2 ^ p.toReal := by
      dsimp [c]; linarith [mul_pos hδ (Real.rpow_pos_of_pos hε p.toReal)]
    let κ : ℝ := 2 - (max 0 c) ^ (1 / p.toReal)
    have hκ : 0 < κ := by
      have hmax_lt : max 0 c < 2 ^ p.toReal := max_lt (Real.rpow_pos_of_pos two_pos _) hc_lt
      have hpow_lt : (max 0 c) ^ (1 / p.toReal) < (2 ^ p.toReal) ^ (1 / p.toReal) :=
        Real.rpow_lt_rpow (le_max_left _ _) hmax_lt (one_div_pos.2 hp_pos)
      rw [← Real.rpow_mul (by norm_num), mul_one_div_cancel hp_pos.ne', Real.rpow_one] at hpow_lt
      linarith
    refine ⟨κ, hκ, fun f hf g hg hfg ↦ ?_⟩
    have hpow_sum : ‖f + g‖ ^ p.toReal + δ * ‖f - g‖ ^ p.toReal ≤
        (2 ^ (p.toReal - 1) + δ * η) * (‖f‖ ^ p.toReal + ‖g‖ ^ p.toReal) := by
      have hint_norm : ∀ u : HardyCondSpace p ℱ μ,
          Integrable (fun ω ↦ (martingaleCondQuadVar u.rep ℱ μ ω).toReal ^ p.toReal) μ ∧
          ∫ ω, (martingaleCondQuadVar u.rep ℱ μ ω).toReal ^ p.toReal ∂μ = ‖u‖ ^ p.toReal ∧
          (∀ᵐ ω ∂μ, martingaleCondQuadVar u.rep ℱ μ ω < ∞) := fun u ↦ by
        have hmeas :
            AEStronglyMeasurable (fun ω ↦ (martingaleCondQuadVar u.rep ℱ μ ω).toReal) μ :=
          (ENNReal.measurable_toReal.comp
            (measurable_martingaleCondQuadVar u.rep ℱ μ)).aestronglyMeasurable
        have hmem : MemLp (fun ω ↦ (martingaleCondQuadVar u.rep ℱ μ ω).toReal) p μ :=
          (eLpNorm_mono_eNorm (g := martingaleCondQuadVar u.rep ℱ μ) hmeas fun ω ↦ by
            simpa only [eNorm_eq_self, Real.eNorm_eq_ofReal_abs,
              abs_of_nonneg ENNReal.toReal_nonneg] using ENNReal.ofReal_toReal_le).trans_lt
            (by simpa only [← eMartingaleHardysNorm_def, u.eMartingaleHardysNorm_rep] using
              u.eMartingaleHardysNorm_lt_top')
        have hint : Integrable (fun ω ↦ (martingaleCondQuadVar u.rep ℱ μ ω).toReal ^ p.toReal) μ :=
          ((integrable_norm_rpow_iff hmeas hp0 hp_top).2 hmem).congr
            (.of_forall fun ω ↦ by simp [Real.norm_of_nonneg ENNReal.toReal_nonneg])
        have hlt_pow : ∫⁻ ω, martingaleCondQuadVar u.rep ℱ μ ω ^ p.toReal ∂μ < ∞ := by
          have h1 := ENNReal.rpow_lt_top_of_nonneg hp_pos.le
            (u.eMartingaleHardysNorm_rep ▸ u.eMartingaleHardysNorm_lt_top').ne
          rwa [eMartingaleHardysNorm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top
            (aestronglyMeasurable_martingaleCondQuadVar _ ℱ μ), ← ENNReal.rpow_mul,
            one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one] at h1
        have hae_fin : ∀ᵐ ω ∂μ, martingaleCondQuadVar u.rep ℱ μ ω < ∞ :=
          (ae_lt_top ((measurable_martingaleCondQuadVar u.rep ℱ μ).pow_const p.toReal)
            hlt_pow.ne).mono fun ω hω ↦ lt_top_iff_ne_top.2 fun htop ↦ by
            rw [htop, ENNReal.top_rpow_of_pos hp_pos] at hω; exact hω.false
        have heq_int : ∫ ω, (martingaleCondQuadVar u.rep ℱ μ ω).toReal ^ p.toReal ∂μ =
            ‖u‖ ^ p.toReal := by
          have hof : ENNReal.ofReal (∫ ω, (martingaleCondQuadVar u.rep ℱ μ ω).toReal ^ p.toReal ∂μ)
              = ENNReal.ofReal (‖u‖ ^ p.toReal) := by
            rw [ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦
              Real.rpow_nonneg ENNReal.toReal_nonneg _)]
            have hl : ∫⁻ ω, ENNReal.ofReal
                  ((martingaleCondQuadVar u.rep ℱ μ ω).toReal ^ p.toReal) ∂μ =
                ∫⁻ ω, martingaleCondQuadVar u.rep ℱ μ ω ^ p.toReal ∂μ :=
              lintegral_congr_ae (hae_fin.mono fun ω hω ↦ by
                dsimp only
                rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp_pos.le,
                  ENNReal.ofReal_toReal hω.ne])
            rw [hl, norm_def, ← u.eMartingaleHardysNorm_rep, eMartingaleHardysNorm_def,
              ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp_pos.le,
              ENNReal.ofReal_toReal
                (u.eMartingaleHardysNorm_rep ▸ u.eMartingaleHardysNorm_lt_top').ne,
              eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top
                (aestronglyMeasurable_martingaleCondQuadVar _ ℱ μ),
              ← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one]
            simp only [eNorm_eq_self]
          exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ ↦
            Real.rpow_nonneg ENNReal.toReal_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)).1 hof
        exact ⟨hint, heq_int, hae_fin⟩
      obtain ⟨hIf, hEf, hFf⟩ := hint_norm f
      obtain ⟨hIg, hEg, hFg⟩ := hint_norm g
      obtain ⟨hIadd, hEadd, hFadd⟩ := hint_norm (f + g)
      obtain ⟨hIsub, hEsub, hFsub⟩ := hint_norm (f - g)
      have hcongr_s : ∀ (u : HardyCondSpace p ℱ μ) (rep2 : ℕ → Ω → ℝ),
          (∀ k, AEStronglyMeasurable (rep2 k) μ) → (∀ k, u.rep k =ᵐ[μ] rep2 k) →
          martingaleCondQuadVar u.rep ℱ μ =ᵐ[μ] martingaleCondQuadVar rep2 ℱ μ :=
        fun u rep2 hr2 h ↦ martingaleCondQuadVar_congr_ae u.rep_aestronglyMeasurable hr2 h
      have hadd_s := hcongr_s (f + g) (f.rep + g.rep)
        (fun k ↦ (f.rep_aestronglyMeasurable k).add (g.rep_aestronglyMeasurable k))
        fun k ↦ ((f + g).coeFn_rep k).trans ((coeFn_add f g k).trans
          ((f.coeFn_rep k).symm.add (g.coeFn_rep k).symm))
      have hsub_s := hcongr_s (f - g) (f.rep - g.rep)
        (fun k ↦ (f.rep_aestronglyMeasurable k).sub (g.rep_aestronglyMeasurable k))
        fun k ↦ ((f - g).coeFn_rep k).trans ((coeFn_sub f g k).trans
          ((f.coeFn_rep k).symm.sub (g.coeFn_rep k).symm))
      have hpt : ∀ᵐ ω ∂μ,
          (martingaleCondQuadVar (f + g).rep ℱ μ ω).toReal ^ p.toReal +
            δ * (martingaleCondQuadVar (f - g).rep ℱ μ ω).toReal ^ p.toReal ≤
          (2 ^ (p.toReal - 1) + δ * η) *
            ((martingaleCondQuadVar f.rep ℱ μ ω).toReal ^ p.toReal +
              (martingaleCondQuadVar g.rep ℱ μ ω).toReal ^ p.toReal) := by
        filter_upwards [hFf, hFg, hFadd, hFsub, hadd_s, hsub_s,
          martingaleCondQuadVar_sq_parallelogram_ae f.stronglyAdapted_rep g.stronglyAdapted_rep,
          martingaleCondQuadVar_add_le_ae f.stronglyAdapted_rep g.stronglyAdapted_rep,
          martingaleCondQuadVar_add_le_ae (f.stronglyAdapted_rep.add g.stronglyAdapted_rep)
            g.stronglyAdapted_rep.neg,
          martingaleCondQuadVar_add_le_ae (f.stronglyAdapted_rep.add g.stronglyAdapted_rep)
            f.stronglyAdapted_rep.neg] with ω h1 h2 h3 h4 h5 h6 hpar htri1 htri2 htri3
        set A := (martingaleCondQuadVar f.rep ℱ μ ω).toReal
        set B := (martingaleCondQuadVar g.rep ℱ μ ω).toReal
        set S := (martingaleCondQuadVar (f + g).rep ℱ μ ω).toReal
        set M := (martingaleCondQuadVar (f - g).rep ℱ μ ω).toReal
        set C := (S ^ 2 - A ^ 2 - B ^ 2) / 2
        have hS_le : S ≤ A + B := by
          have h1' : martingaleCondQuadVar (f + g).rep ℱ μ ω ≤
              martingaleCondQuadVar f.rep ℱ μ ω + martingaleCondQuadVar g.rep ℱ μ ω :=
            h5.symm ▸ htri1
          simpa [S, A, B, ← ENNReal.toReal_add h1.ne h2.ne] using
            ENNReal.toReal_mono (ENNReal.add_lt_top.2 ⟨h1, h2⟩).ne h1'
        have hA_le : A ≤ S + B := by
          have htri := htri2
          rw [add_neg_cancel_right f.rep g.rep, Pi.add_apply, ← h5,
            martingaleCondQuadVar_neg g.rep ℱ μ ω] at htri
          simpa [S, A, B, ← ENNReal.toReal_add h3.ne h2.ne] using
            ENNReal.toReal_mono (ENNReal.add_lt_top.2 ⟨h3, h2⟩).ne htri
        have hB_le : B ≤ S + A := by
          have htri := htri3
          have hg_eq : f.rep + g.rep + -f.rep = g.rep := by
            ext k ω'; dsimp only [Pi.add_apply, Pi.neg_apply]; ring
          rw [hg_eq, Pi.add_apply, ← h5, martingaleCondQuadVar_neg f.rep ℱ μ ω] at htri
          simpa [S, A, B, ← ENNReal.toReal_add h3.ne h1.ne] using
            ENNReal.toReal_mono (ENNReal.add_lt_top.2 ⟨h3, h1⟩).ne htri
        have hC_abs : |C| ≤ A * B := by
          rw [abs_le]
          constructor
          · have hdiff_le : A - B ≤ S := by linarith
            have hdiff2 : B - A ≤ S := by linarith
            have hab : |A - B| ≤ S := abs_le.2 ⟨by linarith, by linarith⟩
            have hsq : (A - B) ^ 2 ≤ S ^ 2 := by
              rw [← sq_abs (A - B)]; exact pow_le_pow_left₀ (abs_nonneg _) hab 2
            dsimp [C]; linarith
          · have hsq : S ^ 2 ≤ (A + B) ^ 2 := pow_le_pow_left₀ ENNReal.toReal_nonneg hS_le 2
            dsimp [C]; linarith
        have hpar_r : S ^ 2 + M ^ 2 = 2 * (A ^ 2 + B ^ 2) := by
          have h5' : martingaleCondQuadVar (f + g).rep ℱ μ ω ^ (2 : ℝ) =
              martingaleCondQuadVar (f.rep + g.rep) ℱ μ ω ^ (2 : ℝ) := by rw [h5]
          have h6' : martingaleCondQuadVar (f - g).rep ℱ μ ω ^ (2 : ℝ) =
              martingaleCondQuadVar (f.rep - g.rep) ℱ μ ω ^ (2 : ℝ) := by rw [h6]
          have hpar' : martingaleCondQuadVar (f + g).rep ℱ μ ω ^ (2 : ℝ) +
              martingaleCondQuadVar (f - g).rep ℱ μ ω ^ (2 : ℝ) =
              2 * (martingaleCondQuadVar f.rep ℱ μ ω ^ (2 : ℝ) +
                martingaleCondQuadVar g.rep ℱ μ ω ^ (2 : ℝ)) := by
            rw [h5', h6']; exact hpar
          have hto := congrArg ENNReal.toReal hpar'
          have hfin1 : martingaleCondQuadVar (f + g).rep ℱ μ ω ^ (2 : ℝ) ≠ ∞ :=
            (ENNReal.rpow_lt_top_of_nonneg (by norm_num) h3.ne).ne
          have hfin2 : martingaleCondQuadVar (f - g).rep ℱ μ ω ^ (2 : ℝ) ≠ ∞ :=
            (ENNReal.rpow_lt_top_of_nonneg (by norm_num) h4.ne).ne
          have hfin3 : martingaleCondQuadVar f.rep ℱ μ ω ^ (2 : ℝ) ≠ ∞ :=
            (ENNReal.rpow_lt_top_of_nonneg (by norm_num) h1.ne).ne
          have hfin4 : martingaleCondQuadVar g.rep ℱ μ ω ^ (2 : ℝ) ≠ ∞ :=
            (ENNReal.rpow_lt_top_of_nonneg (by norm_num) h2.ne).ne
          rw [ENNReal.toReal_add hfin1 hfin2, ENNReal.toReal_mul, ENNReal.toReal_add hfin3 hfin4]
            at hto
          simpa [S, M, A, B, ← ENNReal.toReal_rpow, Real.rpow_natCast] using hto
        refine hrpow A B C S M ENNReal.toReal_nonneg ENNReal.toReal_nonneg
          ENNReal.toReal_nonneg ENNReal.toReal_nonneg hC_abs (by dsimp [C]; ring)
          (by dsimp [C]; linarith)
      have hint := integral_mono_ae (hIadd.add (hIsub.const_mul δ))
        ((hIf.add hIg).const_mul (2 ^ (p.toReal - 1) + δ * η)) hpt
      dsimp only [Pi.add_apply] at hint
      rw [integral_add hIadd (hIsub.const_mul δ), integral_const_mul, integral_const_mul,
        integral_add hIf hIg, hEadd, hEsub, hEf, hEg] at hint
      exact hint
    have hf1 : ‖f‖ ^ p.toReal ≤ 1 := Real.rpow_le_one (norm_nonneg _) hf.le hp_pos.le
    have hg1 : ‖g‖ ^ p.toReal ≤ 1 := Real.rpow_le_one (norm_nonneg _) hg.le hp_pos.le
    have hfg1 : ε ^ p.toReal ≤ ‖f - g‖ ^ p.toReal :=
      Real.rpow_le_rpow hε.le hfg hp_pos.le
    have h2p : (2 : ℝ) ^ (p.toReal - 1) * 2 = 2 ^ p.toReal := by
      conv_lhs => rhs; rw [← Real.rpow_one 2]
      rw [← Real.rpow_add two_pos, sub_add_cancel]
    have hnorm_p : ‖f + g‖ ^ p.toReal ≤ c := by
      have h1 : (2 ^ (p.toReal - 1) + δ * η) * (‖f‖ ^ p.toReal + ‖g‖ ^ p.toReal) ≤
          (2 ^ (p.toReal - 1) + δ * η) * 2 :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have h2 : δ * ε ^ p.toReal ≤ δ * ‖f - g‖ ^ p.toReal := mul_le_mul_of_nonneg_left hfg1 hδ.le
      dsimp [c, η] at *; linarith
    have hnorm_le : ‖f + g‖ ≤ (max 0 c) ^ (1 / p.toReal) := by
      calc ‖f + g‖ = (‖f + g‖ ^ p.toReal) ^ (1 / p.toReal) := by
            rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp_pos.ne', Real.rpow_one]
        _ ≤ (max 0 c) ^ (1 / p.toReal) :=
            Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _)
              (hnorm_p.trans (le_max_right _ _)) (one_div_nonneg.2 hp_pos.le)
    linarith

/-- **Reflexivity of $H_p^s$** (`1 < p < ∞`) by Milman–Pettis. -/
theorem surjective_inclusionInDoubleDual (hp1 : 1 < p) (hp_top : p ≠ ∞) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (HardyCondSpace p ℱ μ)) :=
  let _ : UniformConvexSpace (HardyCondSpace p ℱ μ) := uniformConvexSpace hp1 hp_top
  let _ : CompleteSpace (HardyCondSpace p ℱ μ) := completeSpace hp_top
  TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace

end HardyCondSpace

end HardyCond

end MeasureTheory
