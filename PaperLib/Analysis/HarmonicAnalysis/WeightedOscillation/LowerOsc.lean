module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import TauCeti.MeasureTheory.Function.BoundedMeanOscillation

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.MetricSpace.ProperSpace.Real
import Mathlib.Topology.Order.Real
import TauCeti.Analysis.SpecialFunctions.Integrability.Log
import TauCeti.Data.EReal.Operations
import TauCeti.MeasureTheory.Function.BoundedMeanOscillation.Log
import TauCeti.MeasureTheory.Integral.Average

/-!
# Unweighted Lower Oscillation, Metric $\mathrm{BLO}$, and Logarithmic Witnesses

Defines the extended-nonnegative lower oscillation `eLowerOsc`, the unweighted metric
`metricBLOSeminorm` and `MemMetricBLO` space on a pseudometric measure space, proves their
seminorm API, the inclusion `BLO ⊆ BMO` (`bmoSeminorm_le_two_mul_metricBLOSeminorm`),
`L^∞ ⊆ BLO` (`metricBLOSeminorm_le_two_mul_eLpNorm_top`), the `BLO` squaring inequality
(`sq_metricBLOSeminorm_le_metricBLOSeminorm_sq`), and the strict-inclusion witnesses
`± Real.log |·|` separating `L^∞ ⊊ BLO ⊊ BMO`.
-/

public section

open Filter MeasureTheory Metric Module Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-! ### 1. Extended-Nonnegative Lower Oscillation -/

section LowerOsc

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {f g : X → ℝ}

/-- The extended-nonnegative lower oscillation `(f x - essInf_S f)₊` of `f : X → ℝ` on `S`,
computed via `EReal` `essInf` so essentially unbounded-below functions evaluate to `⊤`. -/
noncomputable def eLowerOsc (f : X → ℝ) (S : Set X) (μ : Measure X) (x : X) : ℝ≥0∞ :=
  ((f x : EReal) - essInf (fun y ↦ (f y : EReal)) (μ.restrict S)).toENNReal

/-- Definitional unfolding of `MeasureTheory.eLowerOsc`. -/
theorem eLowerOsc_def (f : X → ℝ) (S : Set X) (μ : Measure X) (x : X) :
    eLowerOsc f S μ x =
      ((f x : EReal) - essInf (fun y ↦ (f y : EReal)) (μ.restrict S)).toENNReal := by rfl

private lemma essInf_ereal_add_const (f : X → ℝ) (b : ℝ) (ν : Measure X) :
    essInf (fun y ↦ (f y : EReal) + b) ν = essInf (fun y ↦ (f y : EReal)) ν + b :=
  le_antisymm (EReal.sub_add_cancel.symm.trans_le (add_le_add (le_essInf_of_ae_le _
    (Eventually.mono ae_essInf_le fun _ hy ↦
      (EReal.sub_le_sub hy le_rfl).trans_eq EReal.add_sub_cancel_right)) le_rfl))
    (le_essInf_of_ae_le _ (Eventually.mono ae_essInf_le fun _ h ↦ add_le_add h le_rfl))

private lemma essInf_ereal_const_mul_of_pos (f : X → ℝ) {k : ℝ} (hk : 0 < k) (ν : Measure X) :
    essInf (fun y ↦ (k : EReal) * (f y : EReal)) ν =
      (k : EReal) * essInf (fun y ↦ (f y : EReal)) ν := by
  have hk0 : (0 : EReal) ≤ k := EReal.coe_nonneg.mpr hk.le
  refine le_antisymm ?_ (le_essInf_of_ae_le _
    (Eventually.mono ae_essInf_le fun _ hy ↦ mul_le_mul_of_nonneg_left hy hk0))
  have hle : ((k⁻¹ : ℝ) : EReal) * essInf (fun y ↦ (k : EReal) * (f y : EReal)) ν ≤
      essInf (fun y ↦ (f y : EReal)) ν := le_essInf_of_ae_le _ (Eventually.mono
    (ae_essInf_le (f := fun y ↦ (k : EReal) * (f y : EReal)) (μ := ν)) fun _ hy ↦ by
      have hm := mul_le_mul_of_nonneg_left hy (EReal.coe_nonneg.mpr (inv_pos.mpr hk).le)
      rwa [← mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ hk.ne', EReal.coe_one, one_mul] at hm)
  have hm := mul_le_mul_of_nonneg_left hle hk0
  rwa [← mul_assoc, ← EReal.coe_mul, mul_inv_cancel₀ hk.ne', EReal.coe_one, one_mul] at hm

private lemma ereal_essInf_ne_top_of_ne_zero (f : X → ℝ) {ν : Measure X} (hν : ν ≠ 0) :
    essInf (fun y ↦ (f y : EReal)) ν ≠ ⊤ := fun htop ↦
  let _ : NeBot (ae ν) := ae_neBot.2 hν
  let ⟨y, hy⟩ := (htop ▸ ae_essInf_le : ∀ᵐ y ∂ν, (⊤ : EReal) ≤ (f y : EReal)).exists
  (EReal.coe_lt_top (f y)).not_ge hy

private lemma exists_coe_of_ereal_ne {x : EReal} (htop : x ≠ ⊤) (hbot : x ≠ ⊥) :
    ∃ r : ℝ, x = (r : EReal) := by lift x to ℝ using ⟨htop, hbot⟩; exact ⟨x, rfl⟩

/-- `eLowerOsc f S μ` is a.e. measurable on `μ.restrict S` whenever `f` is. -/
theorem aemeasurable_eLowerOsc {S : Set X} (hf : AEMeasurable f (μ.restrict S)) :
    AEMeasurable (eLowerOsc f S μ) (μ.restrict S) :=
  EReal.continuous_toENNReal.measurable.comp_aemeasurable
    ((continuous_coe_real_ereal.measurable.comp_aemeasurable hf).sub_const _)

/-- If `eLowerOsc f S μ` is integrable on `S` of finite positive measure, then `f` is integrable
on `S` and `‖f y - essInf_S f‖ₑ = eLowerOsc f S μ y` a.e. on `S`. -/
theorem integrableOn_of_setLIntegral_eLowerOsc_lt_top {S : Set X}
    (hf : AEStronglyMeasurable f μ) (hS₀ : μ S ≠ 0) (hS_top : μ S ≠ ∞)
    (hint : ∫⁻ y in S, eLowerOsc f S μ y ∂μ < ∞) :
    ∃ m₀ : ℝ, IntegrableOn f S μ ∧ (∀ᵐ y ∂μ.restrict S, ‖f y - m₀‖ₑ = eLowerOsc f S μ y) := by
  have hm_top : essInf (fun y ↦ (f y : EReal)) (μ.restrict S) ≠ ⊤ :=
    ereal_essInf_ne_top_of_ne_zero f (by simpa [Measure.restrict_eq_zero])
  have hm_bot : essInf (fun y ↦ (f y : EReal)) (μ.restrict S) ≠ ⊥ := fun hbot ↦ hint.ne <| by
    have hall : ∀ y, eLowerOsc f S μ y = ⊤ := fun y ↦ by simp [eLowerOsc_def, hbot, sub_eq_add_neg]
    simp [hall, hS₀]
  obtain ⟨m₀, hm_eq⟩ := exists_coe_of_ereal_ne hm_top hm_bot
  have hm_ae : ∀ᵐ y ∂μ.restrict S, m₀ ≤ f y :=
    Eventually.mono ae_essInf_le fun _ hy ↦ EReal.coe_le_coe_iff.mp (hm_eq ▸ hy)
  have heq : ∀ᵐ y ∂μ.restrict S, ‖f y - m₀‖ₑ = eLowerOsc f S μ y := hm_ae.mono fun y hy ↦ by
    rw [eLowerOsc_def, hm_eq, ← EReal.coe_sub, EReal.real_coe_toENNReal,
      Real.eNorm_eq_ofReal (sub_nonneg.mpr hy)]
  have hsub : IntegrableOn (fun y ↦ f y - m₀) S μ :=
    ⟨(hf.sub (aestronglyMeasurable_const (b := m₀))).restrict,
      hasFiniteIntegral_iff_eNorm.2 ((lintegral_congr_ae heq).trans_lt hint)⟩
  exact ⟨m₀, (hsub.add (integrableOn_const hS_top)).congr (.of_forall fun _ ↦ sub_add_cancel _ _),
    heq⟩

@[simp] theorem eLowerOsc_const (b : ℝ) (S : Set X) (μ : Measure X) (x : X) :
    eLowerOsc (fun _ ↦ b) S μ x = 0 := by
  rw [eLowerOsc_def]; rcases eq_or_ne (μ.restrict S) 0 with h0 | h0
  · simp [h0]
  · rw [essInf_const _ h0, EReal.sub_self (EReal.coe_ne_top b) (EReal.coe_ne_bot b),
      EReal.toENNReal_zero]

@[simp] theorem eLowerOsc_zero (S : Set X) (μ : Measure X) (x : X) :
    eLowerOsc (0 : X → ℝ) S μ x = 0 := eLowerOsc_const 0 S μ x

theorem eLowerOsc_congr_ae {S : Set X} (h : f =ᵐ[μ.restrict S] g) :
    ∀ᵐ x ∂μ.restrict S, eLowerOsc f S μ x = eLowerOsc g S μ x := by
  have hess := essInf_congr_ae (h.mono fun _ hy ↦ congrArg Real.toEReal hy)
  filter_upwards [h] with x hx; simp only [eLowerOsc_def, hx, hess]

@[simp] theorem eLowerOsc_add_const (f : X → ℝ) (b : ℝ) (S : Set X) (μ : Measure X) (x : X) :
    eLowerOsc (fun y ↦ f y + b) S μ x = eLowerOsc f S μ x := by
  rw [eLowerOsc_def, eLowerOsc_def]; simp_rw [EReal.coe_add]; rw [essInf_ereal_add_const]
  cases essInf (fun y ↦ (f y : EReal)) (μ.restrict S) with
  | bot | top => simp [sub_eq_add_neg]
  | coe m => simp only [← EReal.coe_add, ← EReal.coe_sub]; congr 2; ring

@[simp] theorem eLowerOsc_const_smul_of_nonneg {k : ℝ} (hk : 0 ≤ k) (f : X → ℝ) (S : Set X)
    (μ : Measure X) (x : X) :
    eLowerOsc (fun y ↦ k * f y) S μ x = ENNReal.ofReal k * eLowerOsc f S μ x := by
  rcases eq_or_lt_of_le hk with rfl | hk_pos; · simp
  rw [eLowerOsc_def, eLowerOsc_def]; simp_rw [EReal.coe_mul]
  rw [essInf_ereal_const_mul_of_pos f hk_pos]
  have hsub : (k : EReal) * (f x : EReal) -
      (k : EReal) * essInf (fun y ↦ (f y : EReal)) (μ.restrict S) =
      (k : EReal) * ((f x : EReal) - essInf (fun y ↦ (f y : EReal)) (μ.restrict S)) := by
    cases essInf (fun y ↦ (f y : EReal)) (μ.restrict S) with
    | bot => simp [sub_eq_add_neg, EReal.coe_mul_bot_of_pos hk_pos,
        EReal.coe_mul_top_of_pos hk_pos, ← EReal.coe_mul]
    | coe m => simp only [← EReal.coe_mul, ← EReal.coe_sub]; congr 1; ring
    | top => simp [sub_eq_add_neg, EReal.coe_mul_top_of_pos hk_pos, EReal.coe_mul_bot_of_pos hk_pos]
  rw [hsub, EReal.toENNReal_mul (EReal.coe_nonneg.mpr hk_pos.le), EReal.real_coe_toENNReal]

theorem eLowerOsc_mono_set (f : X → ℝ) {S T : Set X} (hST : S ⊆ T) (μ : Measure X) (x : X) :
    eLowerOsc f S μ x ≤ eLowerOsc f T μ x :=
  EReal.toENNReal_le_toENNReal (EReal.sub_le_sub le_rfl (essInf_antitone_measure
    (Measure.absolutelyContinuous_of_le (Measure.restrict_mono hST le_rfl))))

theorem eLowerOsc_le_essSup_abs_sub (f : X → ℝ) (c : ℝ) (S : Set X) :
    ∀ᵐ x ∂μ.restrict S, eLowerOsc f S μ x ≤ 2 * essSup (fun y ↦ ‖f y - c‖ₑ) (μ.restrict S) := by
  let M := essSup (fun y ↦ ‖f y - c‖ₑ) (μ.restrict S)
  rcases eq_or_ne M ∞ with hM | hM; · exact .of_forall fun _ ↦ by simp [M, hM]
  have hreal : ∀ᵐ y ∂μ.restrict S, |f y - c| ≤ M.toReal :=
    (ENNReal.ae_le_essSup (fun y ↦ ‖f y - c‖ₑ) (μ := μ.restrict S)).mono fun y hy ↦ by
      change ‖f y - c‖ₑ ≤ M at hy
      rwa [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_toReal hM,
        ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg] at hy
  have hlo : ((c - M.toReal : ℝ) : EReal) ≤ essInf (fun y ↦ (f y : EReal)) (μ.restrict S) :=
    le_essInf_of_ae_le _ (hreal.mono fun _ hy ↦ EReal.coe_le_coe (by linarith [(abs_le.mp hy).1]))
  refine hreal.mono fun x hx ↦ ?_
  have hx_up : (f x : EReal) ≤ ((c + M.toReal : ℝ) : EReal) :=
    EReal.coe_le_coe (by linarith [(abs_le.mp hx).2])
  have hsub : (f x : EReal) - essInf (fun y ↦ (f y : EReal)) (μ.restrict S) ≤
      ((2 * M.toReal : ℝ) : EReal) :=
    (EReal.sub_le_sub hx_up hlo).trans_eq (by rw [← EReal.coe_sub]; congr 1; ring)
  exact (EReal.toENNReal_le_toENNReal hsub).trans_eq <| by
    rw [EReal.real_coe_toENNReal, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_toReal hM]
    norm_num; rfl

theorem eLowerOsc_le_essSup_of_nonneg {f : X → ℝ} {S : Set X} (hf : ∀ᵐ y ∂μ.restrict S, 0 ≤ f y) :
    ∀ᵐ x ∂μ.restrict S, eLowerOsc f S μ x ≤ essSup (fun y ↦ ‖f y‖ₑ) (μ.restrict S) := by
  let M := essSup (fun y ↦ ‖f y‖ₑ) (μ.restrict S)
  rcases eq_or_ne M ∞ with hM | hM; · exact .of_forall fun _ ↦ by simp [M, hM]
  have hlo : (0 : EReal) ≤ essInf (fun y ↦ (f y : EReal)) (μ.restrict S) :=
    le_essInf_of_ae_le _ (hf.mono fun _ hy ↦ EReal.coe_le_coe hy)
  filter_upwards [hf, ENNReal.ae_le_essSup (fun y ↦ ‖f y‖ₑ) (μ := μ.restrict S)] with x hx0 hxM
  change ‖f x‖ₑ ≤ M at hxM
  rw [Real.eNorm_eq_ofReal hx0, ← ENNReal.ofReal_toReal hM,
    ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg] at hxM
  exact (EReal.toENNReal_le_toENNReal ((EReal.sub_le_sub (EReal.coe_le_coe hxM) hlo).trans_eq
    (sub_zero _))).trans_eq (by rw [EReal.real_coe_toENNReal, ENNReal.ofReal_toReal hM])

end LowerOsc

/-! ### 2. Unweighted Metric `BLO` Seminorm and `MemMetricBLO` Space -/

section BLO

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] {μ : Measure X} {f g : X → ℝ}
  {a : ℝ≥0∞}

/-- The **metric BLO seminorm** (bounded lower oscillation over metric balls) of `f : X → ℝ` with
respect to `μ`. -/
noncomputable def metricBLOSeminorm (f : X → ℝ) (μ : Measure X) : ℝ≥0∞ :=
  ⨆ (c : X) (r : ℝ), ⨍⁻ y in ball c r, eLowerOsc f (ball c r) μ y ∂μ

/-- Definitional unfolding of `MeasureTheory.metricBLOSeminorm`. -/
theorem metricBLOSeminorm_def (f : X → ℝ) (μ : Measure X) :
    metricBLOSeminorm f μ =
      ⨆ (c : X) (r : ℝ), ⨍⁻ y in ball c r, eLowerOsc f (ball c r) μ y ∂μ := by rfl

theorem setLAverage_eLowerOsc_le_metricBLOSeminorm (f : X → ℝ) (μ : Measure X) (c : X) (r : ℝ) :
    ⨍⁻ y in ball c r, eLowerOsc f (ball c r) μ y ∂μ ≤ metricBLOSeminorm f μ :=
  le_iSup₂_of_le c r le_rfl

theorem metricBLOSeminorm_le_iff :
    metricBLOSeminorm f μ ≤ a ↔ ∀ c r, ⨍⁻ y in ball c r, eLowerOsc f (ball c r) μ y ∂μ ≤ a :=
  iSup₂_le_iff

theorem metricBLOSeminorm_le
    (h : ∀ c r, ⨍⁻ y in ball c r, eLowerOsc f (ball c r) μ y ∂μ ≤ a) :
    metricBLOSeminorm f μ ≤ a :=
  metricBLOSeminorm_le_iff.2 h

@[simp] theorem metricBLOSeminorm_const (b : ℝ) (μ : Measure X) :
    metricBLOSeminorm (fun _ : X ↦ b) μ = 0 := by simp [metricBLOSeminorm_def]

@[simp] theorem metricBLOSeminorm_zero (μ : Measure X) :
    metricBLOSeminorm (0 : X → ℝ) μ = 0 :=
  metricBLOSeminorm_const 0 μ

theorem metricBLOSeminorm_congr_ae (h : f =ᵐ[μ] g) :
    metricBLOSeminorm f μ = metricBLOSeminorm g μ :=
  iSup_congr fun _ ↦ iSup_congr fun _ ↦ laverage_congr (eLowerOsc_congr_ae (ae_restrict_of_ae h))

@[simp] theorem metricBLOSeminorm_add_const (f : X → ℝ) (b : ℝ) (μ : Measure X) :
    metricBLOSeminorm (fun y ↦ f y + b) μ = metricBLOSeminorm f μ := by
  simp [metricBLOSeminorm_def]

@[simp] theorem metricBLOSeminorm_const_smul_of_nonneg {k : ℝ} (hk : 0 ≤ k) (f : X → ℝ)
    (μ : Measure X) :
    metricBLOSeminorm (fun y ↦ k * f y) μ = ENNReal.ofReal k * metricBLOSeminorm f μ := by
  simp only [metricBLOSeminorm_def, eLowerOsc_const_smul_of_nonneg hk,
    TauCeti.laverage_const_mul ENNReal.ofReal_ne_top, ENNReal.mul_iSup]

/-- Bounded functions have finite lower oscillation: `metricBLOSeminorm f μ ≤ 2 * eLpNorm f ∞ μ`. -/
theorem metricBLOSeminorm_le_two_mul_eLpNorm_top (f : X → ℝ) (μ : Measure X) :
    metricBLOSeminorm f μ ≤ 2 * eLpNorm f ∞ μ := by
  let M := eLpNorm f ∞ μ; rcases eq_or_ne M ∞ with hM | hM; · simp [M, hM]
  refine metricBLOSeminorm_le fun c r ↦ ?_
  have hreal : ∀ᵐ y ∂μ.restrict (ball c r), |f y| ≤ M.toReal := by
    filter_upwards [ae_restrict_of_ae ((ae_le_eLpNormEssSup (f := f)).mono fun _ hy ↦
      hy.trans eLpNormEssSup_le_eLpNorm_top)] with y hy
    change ‖f y‖ₑ ≤ M at hy
    rwa [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_toReal hM,
      ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg] at hy
  have hlo : ((-M.toReal : ℝ) : EReal) ≤ essInf (fun y ↦ (f y : EReal)) (μ.restrict (ball c r)) :=
    le_essInf_of_ae_le _ (hreal.mono fun _ hy ↦ EReal.coe_le_coe (neg_le_of_abs_le hy))
  refine (laverage_le_essSup _).trans (essSup_le_of_ae_le _ (hreal.mono fun y hy ↦ ?_))
  have hsub : (f y : EReal) - essInf (fun z ↦ (f z : EReal)) (μ.restrict (ball c r)) ≤
      ((2 * M.toReal : ℝ) : EReal) :=
    (EReal.sub_le_sub (EReal.coe_le_coe (le_of_abs_le hy)) hlo).trans_eq
      (by rw [← EReal.coe_sub]; congr 1; ring)
  exact (EReal.toENNReal_le_toENNReal hsub).trans_eq <| by
    rw [EReal.real_coe_toENNReal, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_toReal hM]
    dsimp [M]; norm_num

/-- **BMO is controlled by twice BLO**:
`TauCeti.bmoSeminorm f μ ≤ 2 * metricBLOSeminorm f μ`. -/
theorem bmoSeminorm_le_two_mul_metricBLOSeminorm {f : X → ℝ} (μ : Measure X)
    (hf : AEStronglyMeasurable f μ) : TauCeti.bmoSeminorm f μ ≤ 2 * metricBLOSeminorm f μ := by
  refine TauCeti.bmoSeminorm_le fun c r ↦ ?_; set B := ball c r
  rcases eq_or_ne (μ B) 0 with h0 | h0; · simp [Measure.restrict_eq_zero.2 h0]
  rcases eq_or_ne (μ B) ∞ with htop | htop; · simp [setLAverage_eq, htop]
  rcases eq_or_lt_of_le (le_top : metricBLOSeminorm f μ ≤ ∞) with hblo | hblo; · simp [hblo]
  have hint_lt : ∫⁻ y in B, eLowerOsc f B μ y ∂μ < ∞ := by
    rw [← measure_mul_setLAverage _ htop]
    exact ENNReal.mul_lt_top htop.lt_top
      ((setLAverage_eLowerOsc_le_metricBLOSeminorm f μ c r).trans_lt hblo)
  obtain ⟨m₀, hf_int, heq⟩ := integrableOn_of_setLIntegral_eLowerOsc_lt_top hf h0 htop hint_lt
  calc ⨍⁻ y in B, ‖f y - ⨍ z in B, f z ∂μ‖ₑ ∂μ
    _ ≤ 2 * ⨍⁻ y in B, ‖f y - m₀‖ₑ ∂μ := TauCeti.setLAverage_enorm_sub_setAverage_le hf_int m₀
    _ = 2 * ⨍⁻ y in B, eLowerOsc f B μ y ∂μ := by rw [laverage_congr heq]
    _ ≤ 2 * metricBLOSeminorm f μ :=
        mul_le_mul_right (setLAverage_eLowerOsc_le_metricBLOSeminorm f μ c r) 2

/-- A function `f : X → ℝ` has **metric bounded lower oscillation** (`MemMetricBLO f μ`). -/
def MemMetricBLO (f : X → ℝ) (μ : Measure X) : Prop :=
  LocallyIntegrable f μ ∧ metricBLOSeminorm f μ < ∞

/-- Definitional unfolding of `MeasureTheory.MemMetricBLO`. -/
theorem memMetricBLO_def (f : X → ℝ) (μ : Measure X) :
    MemMetricBLO f μ = (LocallyIntegrable f μ ∧ metricBLOSeminorm f μ < ∞) := by rfl

@[simp, grind =] theorem memMetricBLO_iff :
    MemMetricBLO f μ ↔ LocallyIntegrable f μ ∧ metricBLOSeminorm f μ < ∞ := Iff.rfl

theorem MemMetricBLO.locallyIntegrable (hf : MemMetricBLO f μ) : LocallyIntegrable f μ := hf.1

theorem MemMetricBLO.metricBLOSeminorm_lt_top (hf : MemMetricBLO f μ) :
    metricBLOSeminorm f μ < ∞ := hf.2

theorem MemMetricBLO.metricBLOSeminorm_ne_top (hf : MemMetricBLO f μ) :
    metricBLOSeminorm f μ ≠ ∞ := hf.2.ne

theorem MemMetricBLO.congr_ae (hf : MemMetricBLO f μ) (h : f =ᵐ[μ] g) : MemMetricBLO g μ :=
  ⟨hf.1.congr h, metricBLOSeminorm_congr_ae h ▸ hf.2⟩

theorem memMetricBLO_const [IsLocallyFiniteMeasure μ] (b : ℝ) :
    MemMetricBLO (fun _ : X ↦ b) μ :=
  ⟨locallyIntegrable_const b, by simp⟩

theorem memMetricBLO_zero : MemMetricBLO (0 : X → ℝ) μ := ⟨locallyIntegrable_zero, by simp⟩

theorem MemMetricBLO.add_const [IsLocallyFiniteMeasure μ] (hf : MemMetricBLO f μ) (b : ℝ) :
    MemMetricBLO (fun y ↦ f y + b) μ := ⟨hf.1.add (locallyIntegrable_const b), by simpa using hf.2⟩

theorem MemMetricBLO.const_smul_of_nonneg (hf : MemMetricBLO f μ) {k : ℝ} (hk : 0 ≤ k) :
    MemMetricBLO (fun y ↦ k * f y) μ :=
  ⟨hf.1.smul k, by
    rw [metricBLOSeminorm_const_smul_of_nonneg hk]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.2⟩

/-- Every function in `MemMetricBLO` belongs to `BMO` (`MemMetricBLO.memBMO`). -/
theorem MemMetricBLO.memBMO [SecondCountableTopology X] (hf : MemMetricBLO f μ) :
    TauCeti.MemBMO f μ :=
  TauCeti.memBMO_iff.2 ⟨hf.1,
    (bmoSeminorm_le_two_mul_metricBLOSeminorm μ hf.1.aestronglyMeasurable).trans_lt
      (ENNReal.mul_lt_top (by simp) hf.2)⟩

/-- Essentially bounded functions have metric bounded lower oscillation (`L^∞ ⊆ BLO`). -/
theorem MemLp.memMetricBLO [IsLocallyFiniteMeasure μ] (hf : MemLp f ∞ μ) : MemMetricBLO f μ :=
  ⟨hf.locallyIntegrable le_top, (metricBLOSeminorm_le_two_mul_eLpNorm_top f μ).trans_lt
    (ENNReal.mul_lt_top (by simp) hf.eLpNorm_lt_top)⟩

/-- **Squaring inequality for nonnegative `BLO` functions**: if `0 ≤ F` a.e., then
`(metricBLOSeminorm F μ) ^ 2 ≤ metricBLOSeminorm (fun x ↦ F x ^ 2) μ`. -/
theorem sq_metricBLOSeminorm_le_metricBLOSeminorm_sq {F : X → ℝ} (hF : ∀ᵐ x ∂μ, 0 ≤ F x) :
    metricBLOSeminorm F μ ^ 2 ≤ metricBLOSeminorm (fun x ↦ F x ^ 2) μ := by
  have hhalf : metricBLOSeminorm F μ ≤ metricBLOSeminorm (fun x ↦ F x ^ 2) μ ^ (1 / 2 : ℝ) := by
    refine metricBLOSeminorm_le fun c r ↦ ?_; set B := ball c r
    rcases eq_or_ne (μ B) 0 with h0 | h0; · simp [Measure.restrict_eq_zero.2 h0]
    rcases eq_or_ne (μ B) ∞ with htop | htop; · simp [setLAverage_eq, htop]
    have hν : μ.restrict B ≠ 0 := by simpa [Measure.restrict_eq_zero]
    have hFB : ∀ᵐ y ∂μ.restrict B, 0 ≤ F y := ae_restrict_of_ae hF
    have hm₁_nn : (0 : EReal) ≤ essInf (fun y ↦ (F y : EReal)) (μ.restrict B) :=
      le_essInf_of_ae_le _ (hFB.mono fun _ hy ↦ EReal.coe_le_coe hy)
    have hm₂_nn : (0 : EReal) ≤ essInf (fun y ↦ ((F y ^ 2 : ℝ) : EReal)) (μ.restrict B) :=
      le_essInf_of_ae_le _ (hFB.mono fun _ _ ↦ EReal.coe_le_coe (sq_nonneg _))
    obtain ⟨a₁, hm₁_eq⟩ := exists_coe_of_ereal_ne (ereal_essInf_ne_top_of_ne_zero F hν)
      (fun h ↦ absurd (h ▸ hm₁_nn) (by decide))
    obtain ⟨a₂, hm₂_eq⟩ := exists_coe_of_ereal_ne
      (ereal_essInf_ne_top_of_ne_zero (fun y ↦ F y ^ 2) hν)
      (fun h ↦ absurd (h ▸ hm₂_nn) (by decide))
    have ha₁ : 0 ≤ a₁ := EReal.coe_le_coe_iff.mp (hm₁_eq ▸ hm₁_nn)
    have ha₂ : 0 ≤ a₂ := EReal.coe_le_coe_iff.mp (hm₂_eq ▸ hm₂_nn)
    have ha₁_ae : ∀ᵐ y ∂μ.restrict B, a₁ ≤ F y :=
      Eventually.mono ae_essInf_le fun _ hy ↦ EReal.coe_le_coe_iff.mp (hm₁_eq ▸ hy)
    have ha₂_ae : ∀ᵐ y ∂μ.restrict B, a₂ ≤ F y ^ 2 :=
      Eventually.mono ae_essInf_le fun _ hy ↦ EReal.coe_le_coe_iff.mp (hm₂_eq ▸ hy)
    have ha₂_le : a₂ ≤ a₁ ^ 2 := (Real.sq_sqrt ha₂).symm.trans_le
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) (EReal.coe_le_coe_iff.mp (hm₁_eq ▸ le_essInf_of_ae_le _
        (by filter_upwards [ha₂_ae, hFB] with y hy2 hy0
            exact EReal.coe_le_coe (Real.sqrt_le_iff.mpr ⟨hy0, hy2⟩)))) 2)
    have hpt : ∀ᵐ y ∂μ.restrict B,
        eLowerOsc F B μ y ^ (2 : ℝ) ≤ eLowerOsc (fun z ↦ F z ^ 2) B μ y := by
      filter_upwards [ha₁_ae] with y hy
      rw [eLowerOsc_def, eLowerOsc_def, hm₁_eq, hm₂_eq, ← EReal.coe_sub, ← EReal.coe_sub,
        EReal.real_coe_toENNReal, EReal.real_coe_toENNReal, ENNReal.rpow_two,
        ← ENNReal.ofReal_pow (sub_nonneg.mpr hy) 2]
      exact ENNReal.ofReal_le_ofReal (by nlinarith)
    have hsq_b := ENNReal.rpow_le_rpow ((TauCeti.rpow_laverage_le_laverage_rpow one_le_two).trans
      ((laverage_mono_ae hpt).trans
        (setLAverage_eLowerOsc_le_metricBLOSeminorm (fun z ↦ F z ^ 2) μ c r)))
      (by positivity : (0 : ℝ) ≤ 1 / 2)
    rwa [← ENNReal.rpow_mul, mul_one_div_cancel (by norm_num : (2 : ℝ) ≠ 0),
      ENNReal.rpow_one] at hsq_b
  have hsq := ENNReal.rpow_le_rpow hhalf zero_le_two
  rwa [← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one,
    ENNReal.rpow_two] at hsq

end BLO

/-! ### 3. Non-Vacuity and Strict-Inclusion Witnesses: $\pm \log |\cdot|$ on $\mathbb{R}$ -/

section LogWitnesses

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- **`-log ‖x‖` has bounded lower oscillation**, with `metricBLOSeminorm (-log ‖·‖) μ ≤ 3ⁿ`. -/
theorem metricBLOSeminorm_neg_log_norm_le :
    metricBLOSeminorm (fun x : E ↦ -Real.log ‖x‖) μ ≤ 3 ^ finrank ℝ E := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · have h0 : (fun x : E ↦ -Real.log ‖x‖) = fun _ ↦ 0 := by
      funext x; rw [Subsingleton.elim x 0, norm_zero, Real.log_zero, neg_zero]
    rw [h0, metricBLOSeminorm_const]; exact zero_le
  refine metricBLOSeminorm_le fun c r ↦ ?_
  rcases le_or_gt r 0 with hr | hr; · simp [ball_eq_empty.2 hr]
  rcases le_or_gt (2 * r) ‖c‖ with hc | hc
  · have h1_le : (2 : ℝ≥0∞) ≤ 3 ^ finrank ℝ E :=
      (by norm_num : (2 : ℝ≥0∞) ≤ 3 ^ 1).trans (pow_le_pow_right₀ (by norm_num) finrank_pos)
    have hess : essSup (fun y ↦ ‖(-Real.log ‖y‖) - (-Real.log ‖c‖)‖ₑ)
        (μ.restrict (ball c r)) ≤ 1 := by
      refine essSup_le_of_ae_le _ ?_
      filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
      have hc0 : 0 < ‖c‖ := by linarith
      have hyd : ‖y - c‖ < r := mem_ball_iff_norm.1 hy
      have h1 := norm_sub_norm_le c y; rw [norm_sub_rev] at h1
      have h2 := norm_sub_norm_le y c
      have hlo : ‖c‖ / 2 < ‖y‖ := by linarith
      have hhi : ‖y‖ < 3 / 2 * ‖c‖ := by linarith
      have hy0 : 0 < ‖y‖ := by linarith
      rw [Real.eNorm_eq_ofReal_abs, neg_sub_neg, abs_sub_comm, ENNReal.ofReal_le_one,
        ← Real.log_div hy0.ne' hc0.ne', abs_le]
      exact ⟨by have : (‖y‖ / ‖c‖)⁻¹ ≤ 2 := by rw [inv_div, div_le_iff₀ hy0]; linarith
                linarith [Real.one_sub_inv_le_log_of_pos (div_pos hy0 hc0)],
             by have : ‖y‖ / ‖c‖ ≤ 2 := by rw [div_le_iff₀ hc0]; linarith
                linarith [Real.log_le_sub_one_of_pos (div_pos hy0 hc0)]⟩
    exact (laverage_le_essSup _).trans ((essSup_le_of_ae_le _
      (eLowerOsc_le_essSup_abs_sub _ (-Real.log ‖c‖) (ball c r))).trans
      ((mul_le_mul_right hess 2).trans (by simpa using h1_le)))
  · have hsub : ball c r ⊆ ball (0 : E) (3 * r) := fun y hy ↦ by
      rw [mem_ball_zero_iff]; linarith [norm_sub_norm_le y c, mem_ball_iff_norm.1 hy]
    have h0ae : ∀ᵐ y ∂μ.restrict (ball c r), y ∉ ({0} : Set E) :=
      ae_restrict_of_ae (compl_mem_ae_iff.2 (measure_singleton (0 : E)))
    have hlo : ((-Real.log (3 * r) : ℝ) : EReal) ≤
        essInf (fun y ↦ (-Real.log ‖y‖ : EReal)) (μ.restrict (ball c r)) :=
      le_essInf_of_ae_le _ (by
        filter_upwards [ae_restrict_mem measurableSet_ball, h0ae] with y hy hy0
        exact EReal.coe_le_coe (neg_le_neg (Real.log_le_log
          (norm_pos_iff.2 (by simpa using hy0)) (mem_ball_zero_iff.1 (hsub hy)).le)))
    have hpt : ∀ᵐ y ∂μ.restrict (ball c r), eLowerOsc (fun z ↦ -Real.log ‖z‖) (ball c r) μ y ≤
        ‖Real.log ‖y‖ - Real.log (3 * r)‖ₑ := by
      filter_upwards [ae_restrict_mem measurableSet_ball, h0ae] with y hy hy0
      have hle_R := Real.log_le_log (norm_pos_iff.2 (by simpa using hy0))
        (mem_ball_zero_iff.1 (hsub hy)).le
      have hsub_er : (-Real.log ‖y‖ : EReal) - essInf (fun z ↦ (-Real.log ‖z‖ : EReal))
          (μ.restrict (ball c r)) ≤ ((Real.log (3 * r) - Real.log ‖y‖ : ℝ) : EReal) :=
        (EReal.sub_le_sub le_rfl hlo).trans_eq
          (by rw [← EReal.coe_neg, ← EReal.coe_sub]; congr 1; ring)
      exact (EReal.toENNReal_le_toENNReal hsub_er).trans_eq <| by
        rw [EReal.real_coe_toENNReal, ← Real.eNorm_eq_ofReal (sub_nonneg.mpr hle_R),
          ← eNorm_neg, neg_sub]
    rw [setLAverage_eq]; refine ENNReal.div_le_of_le_mul ?_
    calc ∫⁻ y in ball c r, eLowerOsc (fun z ↦ -Real.log ‖z‖) (ball c r) μ y ∂μ
      _ ≤ ∫⁻ y in ball (0 : E) (3 * r), ‖Real.log ‖y‖ - Real.log (3 * r)‖ₑ ∂μ :=
          (lintegral_mono_ae hpt).trans (lintegral_mono_set hsub)
      _ ≤ μ (ball (0 : E) (3 * r)) := TauCeti.setLIntegral_enorm_log_norm_sub_log_le (by positivity)
      _ = 3 ^ finrank ℝ E * μ (ball c r) := by
          rw [μ.addHaar_ball_mul_of_pos 0 three_pos r, Measure.addHaar_ball_center μ c,
            ENNReal.ofReal_pow zero_le_three]; norm_num

/-- **`-log ‖x‖` belongs to `MemMetricBLO`**. -/
theorem memMetricBLO_neg_log_norm : MemMetricBLO (fun x : E ↦ -Real.log ‖x‖) μ :=
  ⟨TauCeti.locallyIntegrable_log_norm.neg,
    metricBLOSeminorm_neg_log_norm_le.trans_lt (by finiteness)⟩

/-- Strict inclusion `L^∞ ⊊ BLO` on `ℝ`: `-log |x|` belongs to `MemMetricBLO` and not `L^∞`. -/
theorem memMetricBLO_neg_log_abs :
    MemMetricBLO (fun x : ℝ ↦ -Real.log |x|) volume ∧
      ¬ MemLp (fun x : ℝ ↦ -Real.log |x|) ∞ volume :=
  ⟨memMetricBLO_neg_log_norm, fun h ↦ TauCeti.not_memLp_top_log_norm (E := ℝ) (μ := volume)
    ((show (fun x : ℝ ↦ Real.log ‖x‖) = -(fun x : ℝ ↦ -Real.log |x|) from by
      ext x; simp [Real.norm_eq_abs]) ▸ h.neg)⟩

/-- **`log ‖x‖` does not belong to `MemMetricBLO`** on a nontrivial finite-dimensional space. -/
theorem not_memMetricBLO_log_norm [Nontrivial E] :
    ¬ MemMetricBLO (fun x : E ↦ Real.log ‖x‖) μ := by
  intro hblo; let B : Set E := ball 0 1; have hB0 := (measure_ball_pos μ 0 one_pos).ne'
  have hbot : essInf (fun y : E ↦ (Real.log ‖y‖ : EReal)) (μ.restrict B) = ⊥ := by
    by_contra hne
    obtain ⟨m₀, hm₀⟩ := exists_coe_of_ereal_ne (ereal_essInf_ne_top_of_ne_zero
      (fun y : E ↦ Real.log ‖y‖) (by simpa [Measure.restrict_eq_zero] using hB0)) hne
    let δ := min (Real.exp (m₀ - 1)) 1; have hδ : 0 < δ := lt_min (Real.exp_pos _) one_pos
    let U : Set E := ball 0 δ \ {0}
    have hUB : U ⊆ B := fun _ hy ↦
      mem_ball_zero_iff.2 ((mem_ball_zero_iff.1 hy.1).trans_le (min_le_right _ _))
    have hU_pos : 0 < μ U := by
      have hsub : ball (0 : E) δ ⊆ U ∪ {0} := fun y hy ↦ by
        by_cases hy0 : y = 0 <;> simp [U, hy, hy0]
      have hle := (measure_mono hsub).trans (measure_union_le (μ := μ) U ({0} : Set E))
      rw [measure_singleton (μ := μ) (0 : E), add_zero] at hle
      exact (measure_ball_pos μ 0 hδ).trans_le hle
    have hnull : μ.restrict B {y | ¬ ((m₀ : EReal) ≤ (Real.log ‖y‖ : EReal))} = 0 := by
      simpa [ae_iff] using Eventually.mono ae_essInf_le fun _ hy ↦ hm₀.symm.le.trans hy
    have hU_zero : μ U = 0 := by
      have h1 := measure_mono_null (fun y (hy : y ∈ U) ↦ not_le.mpr (EReal.coe_lt_coe_iff.2 (by
        linarith [(Real.log_lt_iff_lt_exp (norm_pos_iff.2 (by simpa using hy.2))).2
          ((mem_ball_zero_iff.1 hy.1).trans_le (min_le_left _ _))]))) hnull
      rwa [Measure.restrict_apply₀
        (measurableSet_ball.diff (measurableSet_singleton _)).nullMeasurableSet,
        Set.inter_eq_left.mpr hUB] at h1
    exact hU_pos.ne' hU_zero
  have hall : ∀ y, eLowerOsc (fun z : E ↦ Real.log ‖z‖) B μ y = ⊤ := fun y ↦ by
    simp [eLowerOsc_def, hbot, sub_eq_add_neg]
  have havg_top : ⨍⁻ y in B, eLowerOsc (fun z : E ↦ Real.log ‖z‖) B μ y ∂μ = ⊤ := by
    simp_rw [hall]; rw [setLAverage_eq, setLIntegral_const, ENNReal.top_mul hB0,
      ENNReal.top_div_of_ne_top measure_ball_lt_top.ne]
  exact hblo.2.ne
    (top_le_iff.mp (havg_top ▸ setLAverage_eLowerOsc_le_metricBLOSeminorm _ μ 0 1))

/-- Strict inclusion `BLO ⊊ BMO` on `ℝ`: `log |x|` belongs to `BMO` and not `MemMetricBLO`. -/
theorem memBMO_log_abs_not_memMetricBLO :
    TauCeti.MemBMO (fun x : ℝ ↦ Real.log |x|) volume ∧
      ¬ MemMetricBLO (fun x : ℝ ↦ Real.log |x|) volume :=
  ⟨TauCeti.memBMO_log_norm, not_memMetricBLO_log_norm⟩

end LogWitnesses

end MeasureTheory

end
