/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
public import Mathlib.NumberTheory.Harmonic.GammaDeriv
public import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.Fourier.ChangeOfVariables

/-!
# Real Archimedean Principal Value and Log-Norm Pairing (Section B.4.3)

Foundational definitions, integrability, limit characterizations, `ℝˣ`-scaling law, and exact
Gaussian evaluations for the real Archimedean logarithmic Weil distribution on `𝓢(ℝ, ℂ)`.

## Main declarations

* `TauCeti.HeckeAnalytic.realPrincipalValue`, `TauCeti.HeckeAnalytic.realPrincipalValue_def`:
  regularized principal-value functional on `𝓢(ℝ, ℂ)`.
* `TauCeti.HeckeAnalytic.realLogFourierPairing`, `TauCeti.HeckeAnalytic.realLogFourierPairing_def`:
  logarithmic Fourier pairing `f ↦ ∫ x, log |x| * 𝓕 f x`.
* `TauCeti.HeckeAnalytic.realMulAction`, `TauCeti.HeckeAnalytic.realMulAction_def`,
  `TauCeti.HeckeAnalytic.realMulAction_apply`, `TauCeti.HeckeAnalytic.realMulAction_apply_eq`:
  multiplicative dilation action of `ℝˣ` on `𝓢(ℝ, ℂ)`.
* `TauCeti.HeckeAnalytic.integrableOn_sub_zero_div_abs`,
  `TauCeti.HeckeAnalytic.integrableOn_div_abs_of_pos`,
  `TauCeti.HeckeAnalytic.integrableOn_div_abs_gt_one`,
  `TauCeti.HeckeAnalytic.integrable_log_abs_mul_schwartz`: integrability estimates on `𝓢(ℝ, ℂ)`.
* `TauCeti.HeckeAnalytic.tendsto_realPrincipalValue`: `ε → 0⁺` cutoff limit characterization.
* `TauCeti.HeckeAnalytic.realLogFourierPairing_eq_fourierInv`,
  `TauCeti.HeckeAnalytic.realLogFourierPairing_dilation`: Fourier-inversion symmetry and `ℝˣ`
  scaling law.
* `TauCeti.HeckeAnalytic.integral_exp_neg_sub_one_div_add_Ioi`,
  `TauCeti.HeckeAnalytic.integral_log_abs_mul_gaussian_pi`,
  `TauCeti.HeckeAnalytic.realPrincipalValue_gaussian_pi`: Euler--Mascheroni integral identity and
  exact evaluations on the self-dual Gaussian `x ↦ exp (-π x²)`.

## Source correspondence

* Real Archimedean principal value, `ℝˣ`-dilation action, and self-dual Gaussian evaluation
  (Section B.4.3, Proposition B.4.3.2 (1) prerequisites).
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Real Set Topology
open scoped FourierTransform SchwartzMap

namespace TauCeti.HeckeAnalytic

/-! ### Principal value, log-Fourier pairing, and `ℝˣ` action on `𝓢(ℝ, ℂ)` -/

/-- The regularized principal-value integral on `𝓢(ℝ, ℂ)`:
`∫_{[-1, 1]} (f x - f 0) / |x| dx + ∫_{|x| > 1} f x / |x| dx`. -/
def realPrincipalValue (f : 𝓢(ℝ, ℂ)) : ℂ :=
  (∫ x in Set.Icc (-1 : ℝ) 1, (f x - f 0) / ((|x| : ℝ) : ℂ)) +
    ∫ x in {x : ℝ | 1 < |x|}, f x / ((|x| : ℝ) : ℂ)

/-- Definitional formula for `realPrincipalValue`. -/
theorem realPrincipalValue_def (f : 𝓢(ℝ, ℂ)) :
    realPrincipalValue f =
      (∫ x in Set.Icc (-1 : ℝ) 1, (f x - f 0) / ((|x| : ℝ) : ℂ)) +
        ∫ x in {x : ℝ | 1 < |x|}, f x / ((|x| : ℝ) : ℂ) :=
  rfl

/-- The logarithmic Fourier pairing `f ↦ ∫ x : ℝ, log |x| * 𝓕 f x` on `𝓢(ℝ, ℂ)`. -/
def realLogFourierPairing (f : 𝓢(ℝ, ℂ)) : ℂ :=
  ∫ x : ℝ, (Real.log |x| : ℂ) * 𝓕 f x

/-- Definitional formula for `realLogFourierPairing`. -/
theorem realLogFourierPairing_def (f : 𝓢(ℝ, ℂ)) :
    realLogFourierPairing f = ∫ x : ℝ, (Real.log |x| : ℂ) * 𝓕 f x :=
  rfl

/-- The multiplicative dilation action `(g • f)(x) = f(g⁻¹ * x)` of `ℝˣ` on `𝓢(ℝ, ℂ)`. -/
def realMulAction (g : ℝˣ) : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.smulLeft g⁻¹)

/-- Definitional formula for `realMulAction`. -/
theorem realMulAction_def (g : ℝˣ) :
    realMulAction g =
      SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.smulLeft g⁻¹) :=
  rfl

@[simp]
theorem realMulAction_apply (g : ℝˣ) (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    realMulAction g f x = f ((g⁻¹ : ℝˣ) • x) :=
  rfl

/-- Coordinate form of `realMulAction`: `realMulAction g f x = f (g⁻¹ * x)`. -/
theorem realMulAction_apply_eq (g : ℝˣ) (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    realMulAction g f x = f ((g : ℝ)⁻¹ * x) := by
  simp [realMulAction_apply, Units.smul_def]

/-! ### Integrability of `(f x - f 0) / |x|`, `f x / |x|`, and `log |x| * f x` -/

private lemma norm_sub_zero_le_mul_abs (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    ‖f x - f 0‖ ≤ (SchwartzMap.seminorm ℝ 0 1 f) * |x| := by
  have hlip : LipschitzWith ⟨SchwartzMap.seminorm ℝ 0 1 f, apply_nonneg _ _⟩ (f : ℝ → ℂ) :=
    lipschitzWith_of_nnNorm_deriv_le f.differentiable fun y ↦ by
      change ‖deriv (f : ℝ → ℂ) y‖ ≤ SchwartzMap.seminorm ℝ 0 1 f
      simpa only [pow_zero, one_mul, iteratedDeriv_one] using SchwartzMap.le_seminorm' ℝ 0 1 f y
  have h := hlip.dist_le_mul x 0
  simp only [dist_eq_norm, sub_zero, Real.norm_eq_abs] at h
  exact h

private lemma ae_ne_zero : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by rw [ae_iff]; simp

private lemma integral_fourier_eq_apply_zero (f : 𝓢(ℝ, ℂ)) : ∫ x : ℝ, 𝓕 f x = f 0 := by
  have h0 := congrArg (fun h : 𝓢(ℝ, ℂ) ↦ h 0)
    (FourierTransform.fourierInv_fourier_eq (E := 𝓢(ℝ, ℂ)) (F := 𝓢(ℝ, ℂ)) f)
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq] at h0
  simpa [Real.fourierChar_apply] using h0

private lemma integral_even_Icc_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {a b : ℝ} (hab : 0 ≤ a) (hf : ∀ x, f (-x) = f x)
    (hint : IntegrableOn f (Set.Ioc a b)) :
    ∫ x in {x : ℝ | a ≤ |x| ∧ |x| ≤ b}, f x = (2 : ℝ) • ∫ x in Set.Ioc a b, f x := by
  have hae :
      ({x : ℝ | a ≤ |x| ∧ |x| ≤ b} : Set ℝ) =ᵐ[volume] Set.Ico (-b) (-a) ∪ Set.Ioc a b := by
    have h1 : (Set.Ico (-b) (-a) ∪ Set.Ioc a b : Set ℝ) \ {x : ℝ | a ≤ |x| ∧ |x| ≤ b} = ∅ := by
      ext x; simp only [Set.mem_sdiff, Set.mem_union, Set.mem_Ico, Set.mem_Ioc, Set.mem_ofPred_eq,
        Set.mem_empty_iff_false, iff_false]
      rintro ⟨⟨h1, h2⟩ | ⟨h1, h2⟩, hnot⟩
      · exact hnot (by rw [abs_of_nonpos (by linarith)]; exact ⟨by linarith, by linarith⟩)
      · exact hnot (by rw [abs_of_nonneg (by linarith)]; exact ⟨by linarith, h2⟩)
    have h2 :
        {x : ℝ | a ≤ |x| ∧ |x| ≤ b} \ (Set.Ico (-b) (-a) ∪ Set.Ioc a b) ⊆ ({-a, a} : Set ℝ) := by
      intro x ⟨hx, hnot⟩
      simp only [Set.mem_ofPred_eq] at hx
      simp only [Set.mem_union, Set.mem_Ico, Set.mem_Ioc, not_or, not_and_or,
        not_le, not_lt] at hnot
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      rcases le_total 0 x with h0 | h0
      · rw [abs_of_nonneg h0] at hx; rcases hnot.2 with h | h <;> [right; exfalso] <;> linarith
      · rw [abs_of_nonpos h0] at hx; rcases hnot.1 with h | h <;> [exfalso; left] <;> linarith
    exact (ae_eq_set.mpr ⟨by rw [h1]; simp,
      measure_mono_null h2 (Set.Finite.measure_zero (Set.toFinite _) volume)⟩).symm
  have hpre : (fun x : ℝ ↦ -x) ⁻¹' Set.Ioc a b = Set.Ico (-b) (-a) := by
    ext x; simp only [Set.mem_preimage, Set.mem_Ioc, Set.mem_Ico]
    constructor <;> intro ⟨u, v⟩ <;> constructor <;> linarith
  have hIco : IntegrableOn f (Set.Ico (-b) (-a)) := by
    have h := ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding).mpr hint
    rw [hpre] at h; exact h.congr_fun (fun x _ ↦ hf x) measurableSet_Ico
  have hneg : ∫ x in Set.Ico (-b) (-a), f x = ∫ x in Set.Ioc a b, f x := by
    have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
      (Homeomorph.neg ℝ).measurableEmbedding f (Set.Ioc a b)
    rw [hpre] at h; simpa only [hf] using h
  rw [setIntegral_congr_set hae, setIntegral_union
    (Set.disjoint_left.mpr fun _ h1 h2 ↦ by linarith [h1.2, h2.1]) measurableSet_Ioc hIco hint,
    hneg, ← two_smul ℝ]

private lemma integral_even_abs_gt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {a : ℝ} (ha : 0 ≤ a) (hf : ∀ x, f (-x) = f x)
    (hint : IntegrableOn f (Set.Ioi a)) :
    ∫ x in {x : ℝ | a < |x|}, f x = (2 : ℝ) • ∫ x in Set.Ioi a, f x := by
  have hset : {x : ℝ | a < |x|} = Set.Iio (-a) ∪ Set.Ioi a := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Iio, Set.mem_Ioi, lt_abs]
    constructor <;> rintro (h | h) <;> [exact Or.inr h; exact Or.inl (by linarith);
      exact Or.inr (by linarith); exact Or.inl h]
  have hIio : IntegrableOn f (Set.Iio (-a)) := by
    have h := ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding).mpr hint
    have hpre : (fun x : ℝ ↦ -x) ⁻¹' Set.Ioi a = Set.Iio (-a) := by
      ext x; simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_Iio]
      constructor <;> intro h <;> linarith
    rw [hpre] at h; exact h.congr_fun (fun x _ ↦ hf x) measurableSet_Iio
  have hneg : ∫ x in Set.Iio (-a), f x = ∫ x in Set.Ioi a, f x := by
    rw [setIntegral_congr_set Iio_ae_eq_Iic]
    simpa only [hf] using (integral_comp_neg_Ioi a f).symm
  rw [hset, setIntegral_union (Set.disjoint_left.mpr fun _ h1 h2 ↦ by linarith [h1.out, h2.out])
    measurableSet_Ioi hIio hint, hneg, ← two_smul ℝ]

private lemma tendsto_const_mul_sq_nhdsGT {c : ℝ} (hc : 0 < c) :
    Tendsto (fun ε : ℝ ↦ c * ε ^ 2) (𝓝[>] 0) (𝓝[>] 0) := by
  have hc0 : Continuous (fun ε : ℝ ↦ c * ε ^ 2) := by fun_prop
  have h0 : Tendsto (fun ε : ℝ ↦ c * ε ^ 2) (𝓝 0) (𝓝 0) := by simpa using hc0.tendsto 0
  exact tendsto_nhdsWithin_iff.mpr ⟨h0.mono_left nhdsWithin_le_nhds,
    mem_of_superset self_mem_nhdsWithin fun _ hε ↦ mul_pos hc (sq_pos_of_pos hε)⟩

/-- On `[-1, 1]`, `(f x - f 0) / |x|` is integrable for any Schwartz function `f : 𝓢(ℝ, ℂ)`. -/
theorem integrableOn_sub_zero_div_abs (f : 𝓢(ℝ, ℂ)) :
    IntegrableOn (fun x : ℝ ↦ (f x - f 0) / ((|x| : ℝ) : ℂ)) (Set.Icc (-1 : ℝ) 1) := by
  refine (integrableOn_const (C := SchwartzMap.seminorm ℝ 0 1 f)
    (hs := measure_Icc_lt_top.ne)).mono'
    (((f.continuous.measurable.sub measurable_const).div
      (Complex.measurable_ofReal.comp continuous_abs.measurable)).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x _
  by_cases hx : x = 0
  · subst hx; simp only [sub_self, zero_div, norm_zero]; exact apply_nonneg _ _
  · rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_abs]
    exact (div_le_iff₀ (abs_pos.mpr hx)).mpr (norm_sub_zero_le_mul_abs f x)

/-- On `{x | ε ≤ |x|}` (`ε > 0`), `f x / |x|` is integrable for any `f : 𝓢(ℝ, ℂ)`. -/
theorem integrableOn_div_abs_of_pos (f : 𝓢(ℝ, ℂ)) {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn (fun x : ℝ ↦ f x / ((|x| : ℝ) : ℂ)) {x : ℝ | ε ≤ |x|} := by
  refine ((f.integrable.norm.const_mul ε⁻¹).integrableOn).mono'
    ((f.continuous.measurable.div
      (Complex.measurable_ofReal.comp continuous_abs.measurable)).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem (isClosed_le continuous_const continuous_abs).measurableSet]
    with x hx
  have hxp : 0 < |x| := hε.trans_le hx
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_abs, div_eq_inv_mul]; gcongr

/-- On `{x | 1 < |x|}`, `f x / |x|` is integrable for any `f : 𝓢(ℝ, ℂ)`. -/
theorem integrableOn_div_abs_gt_one (f : 𝓢(ℝ, ℂ)) :
    IntegrableOn (fun x : ℝ ↦ f x / ((|x| : ℝ) : ℂ)) {x : ℝ | 1 < |x|} :=
  (integrableOn_div_abs_of_pos f one_pos).mono_set (fun _ (hx : 1 < _) ↦ le_of_lt hx)

/-- For every Schwartz function `f : 𝓢(ℝ, ℂ)`, `x ↦ log |x| * f x` is integrable on `ℝ`. -/
theorem integrable_log_abs_mul_schwartz (f : 𝓢(ℝ, ℂ)) :
    Integrable (fun x : ℝ ↦ (Real.log |x| : ℂ) * f x) := by
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ (Real.log |x| : ℂ) * f x) volume :=
    ((Complex.measurable_ofReal.comp (Real.measurable_log.comp continuous_abs.measurable)).mul
      f.continuous.measurable).aestronglyMeasurable
  have h1 : IntegrableOn (fun x : ℝ ↦ (Real.log |x| : ℂ) * f x) (Set.Icc (-1 : ℝ) 1) := by
    have hIoc0 : IntegrableOn (fun x : ℝ ↦ ‖Real.log x‖) (Set.Ioc (0 : ℝ) 1) :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        intervalIntegral.intervalIntegrable_log').norm
    have hIoc : IntegrableOn (fun x : ℝ ↦ |Real.log (|x|)|) (Set.Ioc (0 : ℝ) 1) :=
      hIoc0.congr_fun
        (fun _ hx ↦ by dsimp only; rw [Real.norm_eq_abs, abs_of_pos hx.1]) measurableSet_Ioc
    have hIco : IntegrableOn (fun x : ℝ ↦ |Real.log (|x|)|) (Set.Ico (-1 : ℝ) 0) := by
      have h := ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
        (Homeomorph.neg ℝ).measurableEmbedding).mpr hIoc
      have hpre : (fun x : ℝ ↦ -x) ⁻¹' Set.Ioc (0 : ℝ) 1 = Set.Ico (-1 : ℝ) 0 := by
        ext x; simp only [Set.mem_preimage, Set.mem_Ioc, Set.mem_Ico]
        constructor <;> intro ⟨a, b⟩ <;> constructor <;> linarith
      rw [hpre] at h; exact h.congr_fun (fun _ _ ↦ by simp) measurableSet_Ico
    have hunion : Set.Icc (-1 : ℝ) 1 = Set.Ico (-1 : ℝ) 0 ∪ ({0} ∪ Set.Ioc (0 : ℝ) 1) := by
      ext x; simp only [Set.mem_Icc, Set.mem_union, Set.mem_Ico, Set.mem_singleton_iff, Set.mem_Ioc]
      constructor
      · intro ⟨a, b⟩; rcases lt_trichotomy x 0 with h | rfl | h
        · exact Or.inl ⟨a, h⟩
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr ⟨h, b⟩)
      · rintro (⟨a, b⟩ | rfl | ⟨a, b⟩) <;> constructor <;> linarith
    have hlog_int : IntegrableOn (fun x : ℝ ↦ |Real.log (|x|)|) (Set.Icc (-1 : ℝ) 1) := by
      rw [hunion]; exact hIco.union ((integrableOn_singleton (hx := by simp)).union hIoc)
    refine (hlog_int.mul_const (SchwartzMap.seminorm ℝ 0 0 f)).mono' hmeas.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x _
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (SchwartzMap.norm_le_seminorm ℝ f x) (abs_nonneg _)
  have h2 : IntegrableOn (fun x : ℝ ↦ (Real.log |x| : ℂ) * f x) (Set.Icc (-1 : ℝ) 1)ᶜ := by
    refine (by simpa using f.integrable_pow_mul volume 1 :
      Integrable (fun x : ℝ ↦ ‖x‖ * ‖f x‖)).integrableOn.mono' hmeas.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc.compl] with x hx
    have hgt : 1 < |x| := by
      rw [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le, not_le] at hx
      rcases hx with h | h <;> [rw [abs_of_neg (by linarith)]; rw [abs_of_pos (by linarith)]] <;>
        linarith
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hgt.le),
      Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (Real.log_le_self (by linarith)) (norm_nonneg _)
  rw [← integrableOn_univ, ← Set.union_compl_self (Set.Icc (-1 : ℝ) 1)]
  exact h1.union h2

/-! ### Limit characterization of `realPrincipalValue` -/

private lemma integral_inv_abs_annulus {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∫ x in {x : ℝ | ε ≤ |x| ∧ |x| ≤ 1}, ((|x| : ℝ) : ℂ)⁻¹ = -(2 : ℂ) * (Real.log ε : ℂ) := by
  have hint : IntegrableOn (fun x : ℝ ↦ ((|x| : ℝ) : ℂ)⁻¹) (Set.Ioc ε 1) :=
    (ContinuousOn.inv₀ (Complex.continuous_ofReal.comp continuous_abs).continuousOn fun _ hx ↦
      Complex.ofReal_ne_zero.mpr (abs_pos.mpr (by linarith [hx.1])).ne').integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self
  rw [integral_even_Icc_neg hε.le (fun _ ↦ by rw [abs_neg]) hint,
    ← intervalIntegral.integral_of_le hε1]
  have hcongr : ∫ x in ε..1, ((|x| : ℝ) : ℂ)⁻¹ = ∫ x in ε..1, ((x⁻¹ : ℝ) : ℂ) :=
    intervalIntegral.integral_congr fun _ hx ↦ by
      rw [Set.uIcc_of_le hε1] at hx; rw [abs_of_pos (lt_of_lt_of_le hε hx.1), Complex.ofReal_inv]
  rw [hcongr, intervalIntegral.integral_ofReal, integral_inv_of_pos hε one_pos, one_div,
    Real.log_inv, Complex.ofReal_neg, Complex.real_smul]; push_cast; ring

/-- Limit characterization of `realPrincipalValue`:
`(∫_{|x| ≥ ε} f x / |x|) + 2 f(0) log ε → realPrincipalValue f` as `ε → 0⁺`. -/
theorem tendsto_realPrincipalValue (f : 𝓢(ℝ, ℂ)) :
    Tendsto (fun ε : ℝ ↦ (∫ x in {x : ℝ | ε ≤ |x|}, f x / ((|x| : ℝ) : ℂ)) +
      2 * f 0 * (Real.log ε : ℂ)) (𝓝[>] 0) (𝓝 (realPrincipalValue f)) := by
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (∫ x in {x : ℝ | ε ≤ |x|}, f x / ((|x| : ℝ) : ℂ)) + 2 * f 0 * (Real.log ε : ℂ) =
      (∫ x in Set.Icc (-1 : ℝ) 1,
        Set.indicator {x : ℝ | ε ≤ |x|} (fun x : ℝ ↦ (f x - f 0) / ((|x| : ℝ) : ℂ)) x) +
      ∫ x in {x : ℝ | 1 < |x|}, f x / ((|x| : ℝ) : ℂ) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε ⟨hε0, hε1⟩
    have hm_ann : MeasurableSet {x : ℝ | ε ≤ |x| ∧ |x| ≤ 1} :=
      ((isClosed_le continuous_const continuous_abs).inter
        (isClosed_le continuous_abs continuous_const)).measurableSet
    have hsub_ann : {x : ℝ | ε ≤ |x| ∧ |x| ≤ 1} ⊆ Set.Icc (-1 : ℝ) 1 := fun _ hx ↦ abs_le.mp hx.2
    have hconst_int : IntegrableOn (fun x : ℝ ↦ f 0 / ((|x| : ℝ) : ℂ))
        {x : ℝ | ε ≤ |x| ∧ |x| ≤ 1} := by
      refine (integrableOn_const (C := ‖f 0‖ / ε)
        (hs := ((measure_mono hsub_ann).trans_lt measure_Icc_lt_top).ne)).mono'
        ((measurable_const.div
          (Complex.measurable_ofReal.comp continuous_abs.measurable)).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem hm_ann] with x hx
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_abs]; gcongr; exact hx.1
    have hdecomp : ∫ x in {x : ℝ | ε ≤ |x| ∧ |x| ≤ 1}, f x / ((|x| : ℝ) : ℂ) =
        (∫ x in {x : ℝ | ε ≤ |x| ∧ |x| ≤ 1}, (f x - f 0) / ((|x| : ℝ) : ℂ)) -
          2 * f 0 * (Real.log ε : ℂ) := by
      have heq : ∫ x in {x : ℝ | ε ≤ |x| ∧ |x| ≤ 1}, f x / ((|x| : ℝ) : ℂ) =
          ∫ x in {x : ℝ | ε ≤ |x| ∧ |x| ≤ 1},
            ((f x - f 0) / ((|x| : ℝ) : ℂ) + f 0 / ((|x| : ℝ) : ℂ)) :=
        setIntegral_congr_fun hm_ann fun _ _ ↦ by ring
      rw [heq, integral_add ((integrableOn_sub_zero_div_abs f).mono_set hsub_ann) hconst_int]
      simp_rw [div_eq_mul_inv, integral_const_mul, integral_inv_abs_annulus hε0 hε1.le]; ring
    have hind : ∫ x in Set.Icc (-1 : ℝ) 1,
          Set.indicator {x : ℝ | ε ≤ |x|} (fun x : ℝ ↦ (f x - f 0) / ((|x| : ℝ) : ℂ)) x =
        ∫ x in {x : ℝ | ε ≤ |x| ∧ |x| ≤ 1}, (f x - f 0) / ((|x| : ℝ) : ℂ) := by
      rw [setIntegral_indicator (isClosed_le continuous_const continuous_abs).measurableSet]
      have hset : Set.Icc (-1 : ℝ) 1 ∩ {x : ℝ | ε ≤ |x|} = {x : ℝ | ε ≤ |x| ∧ |x| ≤ 1} := by
        ext x
        exact ⟨fun ⟨hx1, hx2⟩ ↦ ⟨hx2, abs_le.mpr hx1⟩,
          fun ⟨hx1, hx2⟩ ↦ ⟨abs_le.mp hx2, hx1⟩⟩
      rw [hset]
    have hsplit : {x : ℝ | ε ≤ |x|} = {x : ℝ | ε ≤ |x| ∧ |x| ≤ 1} ∪ {x : ℝ | 1 < |x|} := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_union]
      exact ⟨fun hx ↦ (le_or_gt |x| 1).imp (⟨hx, ·⟩) id,
        fun h ↦ h.elim And.left fun h' ↦ by linarith⟩
    rw [hind, hsplit]
    rw [setIntegral_union (s := {x : ℝ | ε ≤ |x| ∧ |x| ≤ 1}) (t := {x : ℝ | 1 < |x|})
      (Set.disjoint_left.mpr fun x (h1 : ε ≤ |x| ∧ |x| ≤ 1) (h2 : 1 < |x|) ↦
        not_lt_of_ge h1.2 h2)
      (isOpen_lt continuous_const continuous_abs).measurableSet
      ((integrableOn_div_abs_of_pos f hε0).mono_set fun x (hx : ε ≤ |x| ∧ |x| ≤ 1) ↦ hx.1)
      (integrableOn_div_abs_gt_one f), hdecomp]; ring
  rw [tendsto_congr' hev]
  refine (tendsto_integral_filter_of_dominated_convergence
    (bound := fun _ ↦ SchwartzMap.seminorm ℝ 0 1 f)
    (Filter.Eventually.of_forall fun _ ↦
      (integrableOn_sub_zero_div_abs f).aestronglyMeasurable.indicator
        (isClosed_le continuous_const continuous_abs).measurableSet)
    (Filter.Eventually.of_forall fun ε ↦ by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x _
      by_cases hmem : x ∈ {x : ℝ | ε ≤ |x|}
      · rw [Set.indicator_of_mem hmem]
        by_cases hx : x = 0
        · subst hx; simp [apply_nonneg]
        · rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_abs]
          exact (div_le_iff₀ (abs_pos.mpr hx)).mpr (norm_sub_zero_le_mul_abs f x)
      · rw [Set.indicator_of_notMem hmem, norm_zero]; exact apply_nonneg _ _)
    (integrableOn_const (hs := measure_Icc_lt_top.ne)) ?_).add tendsto_const_nhds
  filter_upwards [ae_restrict_of_ae ae_ne_zero] with x hx
  exact tendsto_const_nhds.congr' <|
    mem_of_superset (Ioo_mem_nhdsGT (abs_pos.mpr hx)) fun _ hεx ↦
      (Set.indicator_of_mem (show _ ≤ |x| from hεx.2.le) _).symm

/-! ### Symmetry and scaling law for `realLogFourierPairing` -/

/-- Because `log |·|` is even, the logarithmic Fourier pairing is the same for `𝓕` and `𝓕⁻`. -/
theorem realLogFourierPairing_eq_fourierInv (f : 𝓢(ℝ, ℂ)) :
    realLogFourierPairing f = ∫ x : ℝ, (Real.log |x| : ℂ) * 𝓕⁻ f x := by
  rw [realLogFourierPairing_def,
    ← (Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp
      (Homeomorph.neg ℝ).measurableEmbedding (fun x : ℝ ↦ (Real.log |x| : ℂ) * 𝓕 f x)]
  congr 1 with x
  rw [abs_neg, SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_neg, SchwartzMap.fourier_coe]

/-- Scaling law for `realLogFourierPairing` under `g ∈ ℝˣ`:
`realLogFourierPairing (realMulAction g f) = realLogFourierPairing f - log |g| * f 0`. -/
theorem realLogFourierPairing_dilation (g : ℝˣ) (f : 𝓢(ℝ, ℂ)) :
    realLogFourierPairing (realMulAction g f) =
      realLogFourierPairing f - (Real.log |(g : ℝ)| : ℂ) * f 0 := by
  have hg : (g : ℝ) ≠ 0 := g.ne_zero
  have hF : ∀ x : ℝ,
      𝓕 (realMulAction g f) x = ((|(g : ℝ)| : ℝ) : ℂ) * 𝓕 f ((g : ℝ) * x) := fun x ↦ by
    have hfn : ((realMulAction g f : 𝓢(ℝ, ℂ)) : ℝ → ℂ) = fun t : ℝ ↦ f ((g : ℝ)⁻¹ • t) :=
      funext (realMulAction_apply_eq g f)
    rw [SchwartzMap.fourier_coe, hfn, TauCeti.fourier_comp_smul (f : ℝ → ℂ) (g : ℝ)⁻¹ x]
    simp only [Module.finrank_self, pow_one, abs_inv, inv_inv, smul_eq_mul,
      Complex.real_smul, SchwartzMap.fourier_coe]
  rw [realLogFourierPairing_def]
  simp_rw [hF, mul_left_comm (Real.log _ : ℂ)]
  rw [integral_const_mul]
  have hcov := Measure.integral_comp_mul_left
    (fun y : ℝ ↦ (Real.log |(g : ℝ)⁻¹ * y| : ℂ) * 𝓕 f y) (g : ℝ)
  have hsimp : (fun x : ℝ ↦ (Real.log |(g : ℝ)⁻¹ * ((g : ℝ) * x)| : ℂ) * 𝓕 f ((g : ℝ) * x)) =
      fun x : ℝ ↦ (Real.log |x| : ℂ) * 𝓕 f ((g : ℝ) * x) :=
    funext fun _ ↦ by rw [← mul_assoc, inv_mul_cancel₀ hg, one_mul]
  rw [hsimp, abs_inv, Complex.real_smul, Complex.ofReal_inv] at hcov
  rw [hcov, ← mul_assoc,
    mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (abs_pos.mpr hg).ne'), one_mul]
  have hsplit : (fun y : ℝ ↦ (Real.log |(g : ℝ)⁻¹ * y| : ℂ) * 𝓕 f y) =ᵐ[volume]
      fun y : ℝ ↦ (Real.log |y| : ℂ) * 𝓕 f y - (Real.log |(g : ℝ)| : ℂ) * 𝓕 f y := by
    filter_upwards [ae_ne_zero] with y hy
    rw [abs_mul, abs_inv, Real.log_mul (inv_ne_zero (abs_pos.mpr hg).ne') (abs_pos.mpr hy).ne',
      Real.log_inv, Complex.ofReal_add, Complex.ofReal_neg]; ring
  rw [integral_congr_ae hsplit,
    integral_sub (integrable_log_abs_mul_schwartz (𝓕 f)) ((𝓕 f).integrable.const_mul _),
    integral_const_mul, integral_fourier_eq_apply_zero, realLogFourierPairing_def]

/-! ### Self-dual Gaussian evaluations -/

private lemma gaussian_pi_apply (x : ℝ) :
    SchwartzMap.gaussian (V := ℝ) (b := (Real.pi : ℂ)) (by simpa using Real.pi_pos) x =
      (Real.exp (-Real.pi * x ^ 2) : ℂ) := by
  rw [SchwartzMap.gaussian_apply]
  have hsq : ((‖x‖ : ℝ) : ℂ) ^ 2 = (x : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, Real.norm_eq_abs, sq_abs]
  rw [hsq]
  simp only [Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_neg,
    Complex.ofReal_pow, neg_mul]

/-- Exact evaluation of `∫ x : ℝ, log |x| * exp (-π x²) dx`:
`-((γ + log (4π)) / 2)`. -/
theorem integral_log_abs_mul_gaussian_pi :
    ∫ x : ℝ, (Real.log |x| : ℂ) *
        SchwartzMap.gaussian (V := ℝ) (b := (Real.pi : ℂ)) (by simpa using Real.pi_pos) x =
      -(((Real.eulerMascheroniConstant + Real.log (4 * Real.pi)) / 2 : ℝ) : ℂ) := by
  have hreal_eq : ∀ x : ℝ, (Real.log |x| : ℂ) *
        SchwartzMap.gaussian (V := ℝ) (b := (Real.pi : ℂ)) (by simpa using Real.pi_pos) x =
      ((Real.log |x| * Real.exp (-Real.pi * x ^ 2) : ℝ) : ℂ) := fun x ↦ by
    rw [gaussian_pi_apply, Complex.ofReal_mul]
  simp_rw [hreal_eq]
  rw [integral_complex_ofReal, ← Complex.ofReal_neg]
  congr 1
  have hInt : Integrable (fun x : ℝ ↦ Real.log |x| * Real.exp (-Real.pi * x ^ 2)) :=
    (Complex.reCLM.integrable_comp ((integrable_log_abs_mul_schwartz
      (SchwartzMap.gaussian (V := ℝ) (b := (Real.pi : ℂ)) (by simpa using Real.pi_pos))).congr
      (Filter.Eventually.of_forall hreal_eq))).congr (Filter.Eventually.of_forall fun _ ↦ rfl)
  have heven : ∫ x : ℝ, Real.log |x| * Real.exp (-Real.pi * x ^ 2) =
      2 * ∫ x in Set.Ioi (0 : ℝ), Real.log x * Real.exp (-Real.pi * x ^ 2) := by
    rw [← integral_add_compl (s := Set.Ioi (0 : ℝ)) measurableSet_Ioi hInt, Set.compl_Ioi]
    have hneg : ∫ x in Set.Iic (0 : ℝ), Real.log |x| * Real.exp (-Real.pi * x ^ 2) =
        ∫ x in Set.Ioi (0 : ℝ), Real.log |x| * Real.exp (-Real.pi * x ^ 2) := by
      have h := integral_comp_neg_Ioi (0 : ℝ)
        (fun x : ℝ ↦ Real.log |x| * Real.exp (-Real.pi * x ^ 2))
      simpa [neg_zero, abs_neg, neg_sq] using h.symm
    rw [hneg, ← two_mul]
    congr 1; exact setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by rw [abs_of_pos hx]
  rw [heven]
  have hsub1 : ∫ t in Set.Ioi (0 : ℝ),
        t ^ (-(1 / 2 : ℝ)) * (Real.log t * Real.exp (-t)) =
      -Real.sqrt Real.pi * (Real.eulerMascheroniConstant + 2 * Real.log 2) := by
    have h1 := (Real.hasDerivAt_Gamma_of_pos (by norm_num : (0 : ℝ) < 1 / 2)).deriv
    have h2 := Real.hasDerivAt_Gamma_one_half.deriv
    have h3 : ∫ t in Set.Ioi (0 : ℝ), t ^ ((1 / 2 : ℝ) - 1) * (Real.log t * Real.exp (-t)) =
        -Real.sqrt Real.pi * (Real.eulerMascheroniConstant + 2 * Real.log 2) := by linarith
    convert h3 using 4; norm_num
  have hcov : ∫ t in Set.Ioi (0 : ℝ),
        t ^ (-(1 / 2 : ℝ)) * (Real.log t * Real.exp (-t)) =
      2 * Real.sqrt Real.pi *
        (∫ x in Set.Ioi (0 : ℝ),
          (Real.log Real.pi + 2 * Real.log x) * Real.exp (-Real.pi * x ^ 2)) := by
    have h1 := MeasureTheory.integral_comp_mul_left_Ioi
      (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ)) * (Real.log t * Real.exp (-t))) 0 Real.pi_pos
    simp only [mul_zero, smul_eq_mul] at h1
    have h2 := MeasureTheory.integral_comp_rpow_Ioi_of_pos
      (g := fun u : ℝ ↦ (Real.pi * u) ^ (-(1 / 2 : ℝ)) *
        (Real.log (Real.pi * u) * Real.exp (-(Real.pi * u)))) two_pos
    have hstep : ∫ t in Set.Ioi (0 : ℝ),
          t ^ (-(1 / 2 : ℝ)) * (Real.log t * Real.exp (-t)) =
        Real.pi * ∫ x in Set.Ioi (0 : ℝ),
          (2 * x ^ (2 - 1 : ℝ)) • ((Real.pi * x ^ (2 : ℝ)) ^ (-(1 / 2 : ℝ)) *
            (Real.log (Real.pi * x ^ (2 : ℝ)) * Real.exp (-(Real.pi * x ^ (2 : ℝ))))) := by
      rw [h2, h1, mul_inv_cancel_left₀ Real.pi_ne_zero]
    rw [hstep, ← integral_const_mul, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    have hxpos : 0 < x := hx
    have h1' : x ^ (2 - 1 : ℝ) = x := by norm_num
    have hpow : (Real.pi * x ^ 2) ^ (-(1 / 2 : ℝ)) = (Real.sqrt Real.pi)⁻¹ * x⁻¹ := by
      rw [Real.mul_rpow Real.pi_pos.le (sq_nonneg x), Real.rpow_neg Real.pi_pos.le,
        Real.rpow_neg (sq_nonneg x), ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
        Real.sqrt_sq hxpos.le]
    have hlog : Real.log (Real.pi * x ^ 2) = Real.log Real.pi + 2 * Real.log x := by
      rw [Real.log_mul Real.pi_ne_zero (pow_ne_zero 2 hxpos.ne'), Real.log_pow]; push_cast; rfl
    have hpi : Real.pi * (Real.sqrt Real.pi)⁻¹ = Real.sqrt Real.pi := by
      rw [mul_inv_eq_iff_eq_mul₀ (Real.sqrt_ne_zero'.mpr Real.pi_pos),
        Real.mul_self_sqrt Real.pi_pos.le]
    have hneg : -(Real.pi * x ^ 2) = -Real.pi * x ^ 2 := by ring
    rw [smul_eq_mul, Real.rpow_two, h1', hpow, hlog, hneg]
    calc Real.pi * (2 * x * ((Real.sqrt Real.pi)⁻¹ * x⁻¹ *
            ((Real.log Real.pi + 2 * Real.log x) * Real.exp (-Real.pi * x ^ 2))))
        = 2 * (Real.pi * (Real.sqrt Real.pi)⁻¹) * (x * x⁻¹) *
            ((Real.log Real.pi + 2 * Real.log x) * Real.exp (-Real.pi * x ^ 2)) := by ring
      _ = 2 * Real.sqrt Real.pi *
            ((Real.log Real.pi + 2 * Real.log x) * Real.exp (-Real.pi * x ^ 2)) := by
          rw [hpi, mul_inv_cancel₀ hxpos.ne', mul_one]
  have hsplit : ∫ x in Set.Ioi (0 : ℝ),
        (Real.log Real.pi + 2 * Real.log x) * Real.exp (-Real.pi * x ^ 2) =
      Real.log Real.pi * (1 / 2) +
      2 * (∫ x in Set.Ioi (0 : ℝ), Real.log x * Real.exp (-Real.pi * x ^ 2)) := by
    have hgauss : ∫ x in Set.Ioi (0 : ℝ), Real.exp (-Real.pi * x ^ 2) = 1 / 2 := by
      rw [integral_gaussian_Ioi Real.pi, div_self Real.pi_ne_zero, Real.sqrt_one]
    have hlog_pos : IntegrableOn (fun x : ℝ ↦ Real.log x * Real.exp (-Real.pi * x ^ 2))
        (Set.Ioi 0) :=
      hInt.integrableOn.congr_fun (fun x hx ↦ by dsimp only; rw [abs_of_pos hx]) measurableSet_Ioi
    simp_rw [add_mul, mul_assoc]
    rw [integral_add ((integrable_exp_neg_mul_sq Real.pi_pos).integrableOn.const_mul _)
        (hlog_pos.const_mul _),
      integral_const_mul, integral_const_mul, hgauss]
  rw [hsub1, hsplit] at hcov
  have hlog4 : Real.log (4 * Real.pi) = 2 * Real.log 2 + Real.log Real.pi := by
    rw [Real.log_mul (by norm_num) Real.pi_ne_zero,
      show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; push_cast; ring
  have hcancel := mul_left_cancel₀ (Real.sqrt_pos.mpr Real.pi_pos).ne' (show Real.sqrt Real.pi *
    (-(Real.eulerMascheroniConstant + 2 * Real.log 2)) =
    Real.sqrt Real.pi * (2 * (Real.log Real.pi * (1 / 2) +
      2 * ∫ x in Set.Ioi (0 : ℝ), Real.log x * Real.exp (-Real.pi * x ^ 2))) by linarith)
  rw [hlog4]; linarith

private lemma integrableOn_exp_neg_sub_one_div_Ioc (b : ℝ) :
    IntegrableOn (fun u : ℝ ↦ (Real.exp (-u) - 1) / u) (Set.Ioc (0 : ℝ) b) := by
  refine (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne)).mono'
    ((((Real.continuous_exp.comp continuous_neg).measurable.sub measurable_const).div
      measurable_id).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hu.1, div_le_one hu.1]
  have hle1 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hu.1])
  have hge : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
  rw [abs_of_nonpos (by linarith)]; linarith

private lemma integrableOn_exp_neg_div_Ioi {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun u : ℝ ↦ Real.exp (-u) / u) (Set.Ioi c) := by
  refine ((integrableOn_exp_neg_Ioi c).const_mul c⁻¹).mono'
    (((Real.continuous_exp.comp continuous_neg).measurable.div
      measurable_id).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hcu : c < u := hu; have hup : 0 < u := lt_trans hc hcu
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.exp_pos _), abs_of_pos hup,
    div_eq_inv_mul]; gcongr

private lemma tendsto_intervalIntegral_left_of_integrableOn {f : ℝ → ℝ} {b : ℝ} (hb : 0 < b)
    (hf : IntegrableOn f (Set.Ioc (0 : ℝ) b)) :
    Tendsto (fun δ : ℝ ↦ ∫ x in δ..b, f x) (𝓝[>] 0) (𝓝 (∫ x in (0 : ℝ)..b, f x)) := by
  have hIcc : IntegrableOn f (Set.uIcc (0 : ℝ) b) := by
    rw [Set.uIcc_of_le hb.le, integrableOn_Icc_iff_integrableOn_Ioc]; exact hf
  exact (intervalIntegral.continuousOn_primitive_interval_left hIcc 0 Set.left_mem_uIcc).mono_left
    (nhdsWithin_le_iff.mpr (mem_of_superset (Ioo_mem_nhdsGT hb)
      (fun x hx ↦ Set.mem_uIcc.mpr (Or.inl ⟨hx.1.le, hx.2.le⟩))))

/-- Euler--Mascheroni integral representation:
`∫_{0}^1 (e^{-u} - 1)/u du + ∫_{1}^∞ e^{-u}/u du = -γ`. -/
theorem integral_exp_neg_sub_one_div_add_Ioi :
    (∫ u in Set.Ioc (0 : ℝ) 1, (Real.exp (-u) - 1) / u) +
      (∫ u in Set.Ioi (1 : ℝ), Real.exp (-u) / u) = -Real.eulerMascheroniConstant := by
  have hlog_01 : IntegrableOn (fun u : ℝ ↦ Real.log u * Real.exp (-u)) (Set.Ioc (0 : ℝ) 1) := by
    refine ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      intervalIntegral.intervalIntegrable_log').norm.mono'
      ((Real.measurable_log.mul
        (Real.continuous_exp.comp continuous_neg).measurable).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.exp_le_one_iff.mpr (by linarith [hu.1]))
  have hlog_1inf : IntegrableOn (fun u : ℝ ↦ Real.log u * Real.exp (-u)) (Set.Ioi (1 : ℝ)) := by
    have h1 : IntegrableOn (fun u : ℝ ↦ u * Real.exp (-u)) (Set.Ioi (0 : ℝ)) :=
      (Real.GammaIntegral_convergent (s := 2) (by norm_num)).congr_fun
        (fun _ _ ↦ by norm_num [mul_comm]) measurableSet_Ioi
    refine (h1.mono_set (Set.Ioi_subset_Ioi zero_le_one)).mono'
      ((Real.measurable_log.mul
        (Real.continuous_exp.comp continuous_neg).measurable).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _),
      abs_of_nonneg (Real.log_nonneg hu.le)]
    exact mul_le_mul_of_nonneg_right (Real.log_le_self (by linarith [hu.out])) (Real.exp_pos _).le
  have hibp_01 : ∫ u in Set.Ioc (0 : ℝ) 1, (Real.exp (-u) - 1) / u =
      ∫ u in Set.Ioc (0 : ℝ) 1, Real.log u * Real.exp (-u) := by
    have hL : Tendsto (fun δ : ℝ ↦ ∫ u in δ..1, (Real.exp (-u) - 1) / u) (𝓝[>] 0)
        (𝓝 (∫ u in Set.Ioc (0 : ℝ) 1, (Real.exp (-u) - 1) / u)) := by
      rw [← intervalIntegral.integral_of_le zero_le_one]
      exact tendsto_intervalIntegral_left_of_integrableOn one_pos
        (integrableOn_exp_neg_sub_one_div_Ioc 1)
    have hR : Tendsto (fun δ : ℝ ↦ -(Real.log δ * (Real.exp (-δ) - 1)) +
          ∫ u in δ..1, Real.log u * Real.exp (-u)) (𝓝[>] 0)
        (𝓝 (0 + ∫ u in Set.Ioc (0 : ℝ) 1, Real.log u * Real.exp (-u))) := by
      refine Tendsto.add ?_ ?_
      · have h0 : Tendsto (fun δ : ℝ ↦ Real.log δ * (Real.exp (-δ) - 1)) (𝓝[>] 0) (𝓝 0) := by
          rw [tendsto_zero_iff_norm_tendsto_zero]
          have hmul0 : Tendsto (fun δ : ℝ ↦ |Real.log δ * δ|) (𝓝[>] 0) (𝓝 0) := by
            simpa only [Real.rpow_one, abs_zero] using
              (tendsto_log_mul_rpow_nhdsGT_zero one_pos).abs
          refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hmul0
          filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with δ ⟨hδ0, _⟩
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hδ0]; gcongr
          have hle1 : Real.exp (-δ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
          have hge : 1 - δ ≤ Real.exp (-δ) := by linarith [Real.add_one_le_exp (-δ)]
          rw [abs_of_nonpos (by linarith)]; linarith
        simpa using h0.neg
      · rw [← intervalIntegral.integral_of_le zero_le_one]
        exact tendsto_intervalIntegral_left_of_integrableOn one_pos hlog_01
    rw [zero_add] at hR
    refine tendsto_nhds_unique hL (hR.congr' ?_)
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with δ ⟨hδ0, hδ1⟩
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := δ) (b := 1)
      (u := fun x : ℝ ↦ Real.exp (-x) - 1) (u' := fun x : ℝ ↦ -Real.exp (-x))
      (v := Real.log) (v' := fun x : ℝ ↦ x⁻¹)
      (hu := fun x _ ↦ by simpa using ((hasDerivAt_id x).neg.exp).sub_const 1)
      (hv := fun x hx ↦ by
        rw [Set.uIcc_of_le hδ1.le] at hx; exact Real.hasDerivAt_log (lt_of_lt_of_le hδ0 hx.1).ne')
      (hu' := by apply Continuous.intervalIntegrable; fun_prop)
      (hv' := ContinuousOn.intervalIntegrable <| continuousOn_inv₀.mono fun x hx ↦ by
        rw [Set.uIcc_of_le hδ1.le] at hx; exact (lt_of_lt_of_le hδ0 hx.1).ne')
    simp only [Real.log_one, mul_zero, zero_sub, neg_mul, intervalIntegral.integral_neg] at hibp
    have hr1 : ∫ x in δ..1, (Real.exp (-x) - 1) * x⁻¹ = ∫ x in δ..1, (Real.exp (-x) - 1) / x :=
      intervalIntegral.integral_congr fun _ _ ↦ by rw [div_eq_mul_inv]
    have hr2 : ∫ x in δ..1, Real.exp (-x) * Real.log x = ∫ x in δ..1, Real.log x * Real.exp (-x) :=
      intervalIntegral.integral_congr fun _ _ ↦ mul_comm _ _
    rw [hr1, hr2] at hibp; linarith
  have hibp_1inf : ∫ u in Set.Ioi (1 : ℝ), Real.exp (-u) / u =
      ∫ u in Set.Ioi (1 : ℝ), Real.log u * Real.exp (-u) := by
    have hL := MeasureTheory.intervalIntegral_tendsto_integral_Ioi (a := (1 : ℝ))
      (integrableOn_exp_neg_div_Ioi one_pos) tendsto_id
    have hRi := MeasureTheory.intervalIntegral_tendsto_integral_Ioi (a := (1 : ℝ)) hlog_1inf
      tendsto_id
    have hbdry : Tendsto (fun R : ℝ ↦ Real.exp (-R) * Real.log R) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have h0 : Tendsto (fun R : ℝ ↦ R * Real.exp (-R)) atTop (𝓝 0) := by
        simpa [Real.exp_neg, div_eq_mul_inv, mul_comm] using
          Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
      refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ h0
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _),
        abs_of_nonneg (Real.log_nonneg hR), mul_comm]
      exact mul_le_mul_of_nonneg_right (Real.log_le_self (by linarith)) (Real.exp_pos _).le
    have hR := hbdry.add hRi; rw [zero_add] at hR
    refine tendsto_nhds_unique hL (hR.congr' ?_)
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 1) (b := R)
      (u := fun x : ℝ ↦ Real.exp (-x)) (u' := fun x : ℝ ↦ -Real.exp (-x))
      (v := Real.log) (v' := fun x : ℝ ↦ x⁻¹)
      (hu := fun x _ ↦ by simpa using (hasDerivAt_id x).neg.exp)
      (hv := fun x hx ↦ by
        rw [Set.uIcc_of_le hR] at hx; exact Real.hasDerivAt_log (lt_of_lt_of_le one_pos hx.1).ne')
      (hu' := by apply Continuous.intervalIntegrable; fun_prop)
      (hv' := ContinuousOn.intervalIntegrable <| continuousOn_inv₀.mono fun x hx ↦ by
        rw [Set.uIcc_of_le hR] at hx; exact (lt_of_lt_of_le one_pos hx.1).ne')
    simp only [Real.log_one, mul_zero, sub_zero, neg_mul, intervalIntegral.integral_neg] at hibp
    have hr1 : ∫ x in (1 : ℝ)..R, Real.exp (-x) * x⁻¹ = ∫ x in (1 : ℝ)..R, Real.exp (-x) / x :=
      intervalIntegral.integral_congr fun _ _ ↦ by rw [div_eq_mul_inv]
    have hr2 : ∫ x in (1 : ℝ)..R, Real.exp (-x) * Real.log x =
        ∫ x in (1 : ℝ)..R, Real.log x * Real.exp (-x) :=
      intervalIntegral.integral_congr fun _ _ ↦ mul_comm _ _
    rw [hr1, hr2] at hibp; dsimp only [id_eq]; linarith
  rw [hibp_01, hibp_1inf, ← setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
    hlog_01 hlog_1inf, Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
  linarith [Real.eulerMascheroniConstant_eq_neg_integral_log]

/-- Exact evaluation of `realPrincipalValue` on the self-dual Gaussian `x ↦ exp (-π x²)`:
`-(log π + γ)`. -/
theorem realPrincipalValue_gaussian_pi :
    realPrincipalValue
        (SchwartzMap.gaussian (V := ℝ) (b := (Real.pi : ℂ)) (by simpa using Real.pi_pos)) =
      -((Real.log Real.pi + Real.eulerMascheroniConstant : ℝ) : ℂ) := by
  let g := SchwartzMap.gaussian (V := ℝ) (b := (Real.pi : ℂ)) (by simpa using Real.pi_pos)
  have hsub_ofReal : ∀ x : ℝ, (g x - g 0) / ((|x| : ℝ) : ℂ) =
      (((Real.exp (-Real.pi * x ^ 2) - 1) / |x| : ℝ) : ℂ) := fun x ↦ by
    dsimp only [g]; rw [gaussian_pi_apply x, gaussian_pi_apply 0]; simp
  have hdiv_ofReal : ∀ x : ℝ, g x / ((|x| : ℝ) : ℂ) =
      ((Real.exp (-Real.pi * x ^ 2) / |x| : ℝ) : ℂ) := fun x ↦ by
    dsimp only [g]; rw [gaussian_pi_apply x]; simp
  have hInt_Icc : IntegrableOn (fun x : ℝ ↦ (Real.exp (-Real.pi * x ^ 2) - 1) / |x|)
      (Set.Icc (-1 : ℝ) 1) :=
    (Complex.reCLM.integrable_comp ((integrableOn_sub_zero_div_abs g).congr_fun
      (fun x _ ↦ hsub_ofReal x) measurableSet_Icc)).congr (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hInt_Ioc : IntegrableOn (fun x : ℝ ↦ (Real.exp (-Real.pi * x ^ 2) - 1) / x)
      (Set.Ioc (0 : ℝ) 1) :=
    (hInt_Icc.mono_set (fun x (hx : x ∈ Set.Ioc (0 : ℝ) 1) ↦ ⟨by linarith [hx.1], hx.2⟩)).congr_fun
      (fun x hx ↦ by dsimp only; rw [abs_of_pos hx.1]) measurableSet_Ioc
  have hInt_gt : IntegrableOn (fun x : ℝ ↦ Real.exp (-Real.pi * x ^ 2) / |x|) {x : ℝ | 1 < |x|} :=
    (Complex.reCLM.integrable_comp ((integrableOn_div_abs_gt_one g).congr_fun
      (fun x _ ↦ hdiv_ofReal x)
      (isOpen_lt continuous_const continuous_abs).measurableSet)).congr
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hInt_Ioi : IntegrableOn (fun x : ℝ ↦ Real.exp (-Real.pi * x ^ 2) / |x|) (Set.Ioi (1 : ℝ)) :=
    hInt_gt.mono_set fun x hx ↦ by
      simp only [Set.mem_ofPred_eq, abs_of_pos (lt_trans one_pos hx)]; exact hx
  have hpv_eq : realPrincipalValue g =
      (((∫ x in Set.Ioc (0 : ℝ) 1, 2 * ((Real.exp (-Real.pi * x ^ 2) - 1) / x)) +
        ∫ x in Set.Ioi (1 : ℝ), 2 * (Real.exp (-Real.pi * x ^ 2) / x) : ℝ) : ℂ) := by
    rw [realPrincipalValue_def, Complex.ofReal_add]
    congr 1
    · rw [setIntegral_congr_fun measurableSet_Icc fun x _ ↦ hsub_ofReal x,
        integral_complex_ofReal]
      congr 1
      have hset : Set.Icc (-1 : ℝ) 1 = {x : ℝ | (0 : ℝ) ≤ |x| ∧ |x| ≤ 1} := by
        ext x; simp [abs_le]
      rw [hset, integral_even_Icc_neg le_rfl (fun _ ↦ by simp)
        (hInt_Ioc.congr_fun (fun x hx ↦ by dsimp only; rw [abs_of_pos hx.1]) measurableSet_Ioc),
        smul_eq_mul, ← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ by rw [abs_of_pos hx.1]
    · rw [setIntegral_congr_fun (isOpen_lt continuous_const continuous_abs).measurableSet
        fun x _ ↦ hdiv_ofReal x, integral_complex_ofReal]
      congr 1
      rw [integral_even_abs_gt zero_le_one (fun _ ↦ by simp) hInt_Ioi, smul_eq_mul,
        ← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by
        rw [abs_of_pos (lt_trans one_pos hx)]
  rw [hpv_eq, ← Complex.ofReal_neg]; congr 1
  have h1 : ∫ x in Set.Ioc (0 : ℝ) 1, 2 * ((Real.exp (-Real.pi * x ^ 2) - 1) / x) =
      ∫ u in Set.Ioc (0 : ℝ) Real.pi, (Real.exp (-u) - 1) / u := by
    rw [← intervalIntegral.integral_of_le zero_le_one,
      ← intervalIntegral.integral_of_le Real.pi_pos.le]
    have hL := tendsto_intervalIntegral_left_of_integrableOn one_pos (hInt_Ioc.const_mul 2)
    have hR : Tendsto (fun δ : ℝ ↦ ∫ u in (Real.pi * δ ^ 2)..Real.pi, (Real.exp (-u) - 1) / u)
        (𝓝[>] 0) (𝓝 (∫ u in (0 : ℝ)..Real.pi, (Real.exp (-u) - 1) / u)) :=
      (tendsto_intervalIntegral_left_of_integrableOn Real.pi_pos
        (integrableOn_exp_neg_sub_one_div_Ioc Real.pi)).comp
        (tendsto_const_mul_sq_nhdsGT Real.pi_pos)
    refine tendsto_nhds_unique hL (hR.congr' ?_)
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with δ ⟨hδ0, hδ1⟩
    have hcomp := intervalIntegral.integral_comp_mul_deriv' (a := δ) (b := 1)
      (f := fun x : ℝ ↦ Real.pi * x ^ 2) (f' := fun x : ℝ ↦ 2 * Real.pi * x)
      (g := fun u : ℝ ↦ (Real.exp (-u) - 1) / u)
      (h := fun x _ ↦ by convert (hasDerivAt_pow 2 x).const_mul Real.pi using 1; ring)
      (h' := by fun_prop)
      (hg := ContinuousOn.div
        ((Real.continuous_exp.comp continuous_neg).sub continuous_const).continuousOn
        continuousOn_id fun _ ⟨x, hx, he⟩ ↦ by
          subst he; rw [Set.uIcc_of_le hδ1.le] at hx
          exact mul_ne_zero Real.pi_ne_zero (pow_ne_zero 2 (lt_of_lt_of_le hδ0 hx.1).ne'))
    rw [one_pow, mul_one] at hcomp; rw [← hcomp]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le hδ1.le] at hx
    have hneg : -(Real.pi * x ^ 2) = -Real.pi * x ^ 2 := by ring
    simp only [Function.comp_apply, hneg]
    field_simp [(lt_of_lt_of_le hδ0 hx.1).ne', Real.pi_ne_zero]
  have h2 : ∫ x in Set.Ioi (1 : ℝ), 2 * (Real.exp (-Real.pi * x ^ 2) / x) =
      ∫ u in Set.Ioi Real.pi, Real.exp (-u) / u := by
    have hcomp := MeasureTheory.integral_comp_rpow_Ioi_of_pos'
      (g := fun u : ℝ ↦ Real.exp (-Real.pi * u) / u) two_pos (zero_le_one : (0 : ℝ) ≤ 1)
    rw [Real.one_rpow] at hcomp
    have hstep1 : ∫ x in Set.Ioi (1 : ℝ), 2 * (Real.exp (-Real.pi * x ^ 2) / x) =
        ∫ u in Set.Ioi (1 : ℝ), Real.exp (-Real.pi * u) / u := by
      rw [← hcomp]
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
      have h1' : x ^ (2 - 1 : ℝ) = x := by norm_num
      rw [smul_eq_mul, Real.rpow_two, h1']; field_simp [(lt_trans one_pos hx).ne']
    rw [hstep1]
    have hmul := MeasureTheory.integral_comp_mul_left_Ioi
      (fun u : ℝ ↦ Real.exp (-u) / u) 1 Real.pi_pos
    rw [mul_one] at hmul
    have heq : ∫ u in Set.Ioi (1 : ℝ), Real.exp (-Real.pi * u) / u =
        Real.pi * ∫ u in Set.Ioi (1 : ℝ), Real.exp (-(Real.pi * u)) / (Real.pi * u) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
      have hneg : -(Real.pi * u) = -Real.pi * u := by ring
      rw [hneg]; field_simp [Real.pi_ne_zero, (lt_trans one_pos hu).ne']
    rw [heq, hmul, smul_eq_mul, mul_inv_cancel_left₀ Real.pi_ne_zero]
  rw [h1, h2]
  have hpi_gt : (1 : ℝ) < Real.pi := by linarith [Real.pi_gt_three]
  have hdisj : Disjoint (Set.Ioc (0 : ℝ) 1) (Set.Ioc (1 : ℝ) Real.pi) := by
    rw [Set.disjoint_left]; intro x h1 h2; linarith [h1.2, h2.1]
  have hsplit1 : ∫ u in Set.Ioc (0 : ℝ) Real.pi, (Real.exp (-u) - 1) / u =
      (∫ u in Set.Ioc (0 : ℝ) 1, (Real.exp (-u) - 1) / u) +
      ∫ u in Set.Ioc (1 : ℝ) Real.pi, (Real.exp (-u) - 1) / u := by
    rw [← Set.Ioc_union_Ioc_eq_Ioc zero_le_one hpi_gt.le,
      setIntegral_union hdisj measurableSet_Ioc
        ((integrableOn_exp_neg_sub_one_div_Ioc Real.pi).mono_set
          (Set.Ioc_subset_Ioc_right hpi_gt.le))
        ((integrableOn_exp_neg_sub_one_div_Ioc Real.pi).mono_set
          (Set.Ioc_subset_Ioc_left zero_le_one))]
  have hsplit2 : ∫ u in Set.Ioi (1 : ℝ), Real.exp (-u) / u =
      (∫ u in Set.Ioc (1 : ℝ) Real.pi, Real.exp (-u) / u) +
      ∫ u in Set.Ioi Real.pi, Real.exp (-u) / u := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi hpi_gt.le,
      setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
        ((integrableOn_exp_neg_div_Ioi one_pos).mono_set Set.Ioc_subset_Ioi_self)
        ((integrableOn_exp_neg_div_Ioi one_pos).mono_set (Set.Ioi_subset_Ioi hpi_gt.le))]
  have h1pi : (∫ u in Set.Ioc (1 : ℝ) Real.pi, (Real.exp (-u) - 1) / u) =
      (∫ u in Set.Ioc (1 : ℝ) Real.pi, Real.exp (-u) / u) - Real.log Real.pi := by
    have hinv_int : IntegrableOn (fun u : ℝ ↦ (u : ℝ)⁻¹) (Set.Ioc (1 : ℝ) Real.pi) :=
      (continuousOn_inv₀.mono fun u (hu : u ∈ Set.Icc (1 : ℝ) Real.pi) ↦
        (lt_of_lt_of_le one_pos hu.1).ne').integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have hsub : ∫ u in Set.Ioc (1 : ℝ) Real.pi, (Real.exp (-u) - 1) / u =
        (∫ u in Set.Ioc (1 : ℝ) Real.pi, Real.exp (-u) / u) -
        ∫ u in Set.Ioc (1 : ℝ) Real.pi, u⁻¹ := by
      rw [← integral_sub ((integrableOn_exp_neg_div_Ioi one_pos).mono_set Set.Ioc_subset_Ioi_self)
        hinv_int]
      exact setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ by rw [sub_div, one_div]
    have hlog_pi : ∫ u in Set.Ioc (1 : ℝ) Real.pi, u⁻¹ = Real.log Real.pi := by
      rw [← intervalIntegral.integral_of_le hpi_gt.le, integral_inv_of_pos one_pos Real.pi_pos,
        div_one]
    rw [hsub, hlog_pi]
  linarith [integral_exp_neg_sub_one_div_add_Ioi]

end TauCeti.HeckeAnalytic
