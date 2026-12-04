module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Centered and Smooth Inviscid Burgers Rarefaction Waves

This module constructs the centered inviscid Burgers rarefaction wave and its smooth Cauchy-profile
approximation via the method of characteristics, proving smoothness, strict monotonicity, exact
space and time derivatives up to fourth order, far-field limits with algebraic tail decay, and
uniqueness of $C^1$ classical solutions to $\partial_t u + u\,\partial_x u = 0$.

## Main declarations

* `PaperLib.PDE.centeredBurgersRarefaction`, `PaperLib.PDE.centeredBurgersRarefactionDerivX`:
  centered inviscid Burgers rarefaction wave $w^r(t, x; w_-, w_+)$ and piecewise spatial derivative.
* `PaperLib.PDE.cauchyProfileWeight`, `PaperLib.PDE.cauchyProfileNormConst`,
  `PaperLib.PDE.smoothBurgersInit`: algebraic kernel $g_q(y) = (1 + y^2)^{-q}$ ($q > 1/2$),
  normalization $K_q$ ($K_1 = 2/\pi$), and smooth monotone initial profile $w_0(x)$ with algebraic
  tail decay.
* `PaperLib.PDE.smoothBurgersCharMap`, `PaperLib.PDE.smoothBurgersRarefaction`:
  characteristic foot $x_0(t, x)$ and smooth Burgers rarefaction wave $w(t, x) = w_0(x_0(t, x))$.
* `PaperLib.PDE.hasDerivAt_smoothBurgersRarefaction_x`,
  `PaperLib.PDE.hasDerivAt_smoothBurgersRarefaction_t`,
  `PaperLib.PDE.smoothBurgersRarefaction_pde`,
  `PaperLib.PDE.iteratedDeriv_two_smoothBurgersRarefaction`,
  `PaperLib.PDE.iteratedDeriv_three_smoothBurgersRarefaction`,
  `PaperLib.PDE.iteratedDeriv_four_smoothBurgersRarefaction`:
  exact space/time derivatives up to fourth order and $\partial_t w + w\,\partial_x w = 0$.
* `PaperLib.PDE.contDiff_smoothBurgersRarefaction`,
  `PaperLib.PDE.contDiffOn_smoothBurgersRarefaction_joint`,
  `PaperLib.PDE.smoothBurgersRarefaction_unique_along_char`,
  `PaperLib.PDE.smoothBurgersRarefaction_unique_classical`:
  $C^\infty$ regularity in $x$ and jointly on $[0, \infty) \times \mathbb{R}$, far-field limits,
  and uniqueness of $C^1$ classical solutions.
-/

open Filter Set Topology MeasureTheory

namespace PaperLib.PDE

public section

/-! ### 1. Centered Burgers rarefaction wave -/

/-- Centered inviscid Burgers rarefaction wave connecting `wMinus` to `wPlus`. -/
@[expose] noncomputable def centeredBurgersRarefaction (wMinus wPlus t x : ℝ) : ℝ :=
  if x ≤ wMinus * t then wMinus else if x ≤ wPlus * t then x / t else wPlus

/-- Piecewise spatial derivative of `centeredBurgersRarefaction`: `1 / t` on the open fan and `0`
outside. -/
@[expose] noncomputable def centeredBurgersRarefactionDerivX (wMinus wPlus t x : ℝ) : ℝ :=
  if wMinus * t < x ∧ x < wPlus * t then 1 / t else 0

lemma centeredBurgersRarefaction_def (wMinus wPlus t x : ℝ) :
    centeredBurgersRarefaction wMinus wPlus t x =
      if x ≤ wMinus * t then wMinus else if x ≤ wPlus * t then x / t else wPlus := rfl

lemma centeredBurgersRarefactionDerivX_def (wMinus wPlus t x : ℝ) :
    centeredBurgersRarefactionDerivX wMinus wPlus t x =
      if wMinus * t < x ∧ x < wPlus * t then 1 / t else 0 := rfl

@[simp] lemma centeredBurgersRarefaction_of_le {wMinus wPlus t x : ℝ} (hx : x ≤ wMinus * t) :
    centeredBurgersRarefaction wMinus wPlus t x = wMinus := by
  simp [centeredBurgersRarefaction_def, hx]

lemma centeredBurgersRarefaction_of_mem {wMinus wPlus t x : ℝ}
    (h1 : wMinus * t < x) (h2 : x ≤ wPlus * t) :
    centeredBurgersRarefaction wMinus wPlus t x = x / t := by
  simp [centeredBurgersRarefaction_def, not_le.mpr h1, h2]

lemma centeredBurgersRarefaction_of_ge {wMinus wPlus t x : ℝ}
    (hw : wMinus ≤ wPlus) (ht : 0 ≤ t) (hx : wPlus * t < x) :
    centeredBurgersRarefaction wMinus wPlus t x = wPlus := by
  have h1 : wMinus * t < x := lt_of_le_of_lt (mul_le_mul_of_nonneg_right hw ht) hx
  simp [centeredBurgersRarefaction_def, not_le.mpr h1, not_le.mpr hx]

lemma centeredBurgersRarefaction_of_le_ge {wMinus wPlus t x : ℝ}
    (hw : wMinus ≤ wPlus) (ht : 0 < t) (hx : wPlus * t ≤ x) :
    centeredBurgersRarefaction wMinus wPlus t x = wPlus := by
  rcases eq_or_lt_of_le hx with rfl | hlt
  · rcases eq_or_lt_of_le hw with rfl | hwlt
    · simp
    · rw [centeredBurgersRarefaction_of_mem (mul_lt_mul_of_pos_right hwlt ht) le_rfl,
        mul_div_cancel_right₀ _ ht.ne']
  · exact centeredBurgersRarefaction_of_ge hw ht.le hlt

@[simp] lemma centeredBurgersRarefactionDerivX_of_mem {wMinus wPlus t x : ℝ}
    (h1 : wMinus * t < x) (h2 : x < wPlus * t) :
    centeredBurgersRarefactionDerivX wMinus wPlus t x = 1 / t := by
  simp [centeredBurgersRarefactionDerivX_def, h1, h2]

@[simp] lemma centeredBurgersRarefactionDerivX_of_le {wMinus wPlus t x : ℝ} (hx : x ≤ wMinus * t) :
    centeredBurgersRarefactionDerivX wMinus wPlus t x = 0 := by
  simp [centeredBurgersRarefactionDerivX_def, not_lt.mpr hx]

@[simp] lemma centeredBurgersRarefactionDerivX_of_ge {wMinus wPlus t x : ℝ} (hx : wPlus * t ≤ x) :
    centeredBurgersRarefactionDerivX wMinus wPlus t x = 0 := by
  simp [centeredBurgersRarefactionDerivX_def, not_lt.mpr hx]

/-- Range bounds `wMinus ≤ w^r(t, x) ≤ wPlus` for `wMinus ≤ wPlus` and `0 < t`. -/
theorem centeredBurgersRarefaction_mem_Icc {wMinus wPlus t : ℝ}
    (hw : wMinus ≤ wPlus) (ht : 0 < t) (x : ℝ) :
    centeredBurgersRarefaction wMinus wPlus t x ∈ Icc wMinus wPlus := by
  rw [centeredBurgersRarefaction_def]; split_ifs with h1 h2
  · exact ⟨le_rfl, hw⟩
  · exact ⟨(le_div_iff₀ ht).mpr (le_of_not_ge h1), (div_le_iff₀ ht).mpr h2⟩
  · exact ⟨hw, le_rfl⟩

/-! ### 2. Cauchy-type profile kernel and smooth initial datum -/

/-- Algebraic profile kernel $g_q(y) = (1 + y^2)^{-q}$. -/
@[expose] noncomputable def cauchyProfileWeight (q y : ℝ) : ℝ := (1 + y ^ 2) ^ (-q)

/-- Normalization constant $K_q = (\int_0^\infty (1 + y^2)^{-q}\,dy)^{-1}$. -/
@[expose] noncomputable def cauchyProfileNormConst (q : ℝ) : ℝ :=
  (∫ y in Ioi (0 : ℝ), cauchyProfileWeight q y)⁻¹

lemma cauchyProfileWeight_def (q y : ℝ) : cauchyProfileWeight q y = (1 + y ^ 2) ^ (-q) := rfl

lemma cauchyProfileNormConst_def (q : ℝ) :
    cauchyProfileNormConst q = (∫ y in Ioi (0 : ℝ), cauchyProfileWeight q y)⁻¹ := rfl

lemma cauchyProfileWeight_pos (q y : ℝ) : 0 < cauchyProfileWeight q y :=
  Real.rpow_pos_of_pos (by positivity) _

lemma cauchyProfileWeight_le_one {q : ℝ} (hq : 0 ≤ q) (y : ℝ) : cauchyProfileWeight q y ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (by linarith [sq_nonneg y]) (by linarith)

@[simp] lemma cauchyProfileWeight_zero (q : ℝ) : cauchyProfileWeight q 0 = 1 := by
  simp [cauchyProfileWeight_def]

@[simp] lemma cauchyProfileWeight_neg (q y : ℝ) :
    cauchyProfileWeight q (-y) = cauchyProfileWeight q y := by simp [cauchyProfileWeight_def]

/-- Smoothness of `cauchyProfileWeight q`. -/
theorem contDiff_cauchyProfileWeight (q : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (cauchyProfileWeight q) :=
  (contDiff_const.add (contDiff_id.pow 2)).rpow_const_of_ne (fun _ ↦ by positivity)

/-- Integrability of `cauchyProfileWeight q` on `ℝ` for `q > 1/2`. -/
theorem integrable_cauchyProfileWeight {q : ℝ} (hq : 1 / 2 < q) :
    Integrable (cauchyProfileWeight q) :=
  (integrable_rpow_neg_one_add_norm_sq (E := ℝ) (μ := volume) (r := 2 * q)
    (by simp; linarith)).congr
    (Eventually.of_forall fun _ ↦ by simp [cauchyProfileWeight_def, neg_div])

lemma integral_Ioi_cauchyProfileWeight_pos {q : ℝ} (hq : 1 / 2 < q) :
    0 < ∫ y in Ioi (0 : ℝ), cauchyProfileWeight q y := by
  have hle : (∫ y in Icc (0 : ℝ) 1, cauchyProfileWeight q y) ≤
      ∫ y in Ioi (0 : ℝ), cauchyProfileWeight q y := by
    rw [integral_Icc_eq_integral_Ioo]
    exact setIntegral_mono_set (integrable_cauchyProfileWeight hq).integrableOn
      (Eventually.of_forall fun y ↦ (cauchyProfileWeight_pos q y).le)
      (Eventually.of_forall fun _ hy ↦ hy.1)
  have hlow : (2 : ℝ) ^ (-q) ≤ ∫ y in Icc (0 : ℝ) 1, cauchyProfileWeight q y := by
    rw [← show ∫ _ in Icc (0 : ℝ) 1, (2 : ℝ) ^ (-q) = (2 : ℝ) ^ (-q) by simp]
    exact setIntegral_mono_on (integrableOn_const (by simp))
      (integrable_cauchyProfileWeight hq).integrableOn measurableSet_Icc fun y hy ↦
      Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith [hy.1, hy.2]) (by linarith)
  exact lt_of_lt_of_le (Real.rpow_pos_of_pos zero_lt_two (-q)) (hlow.trans hle)

/-- Positivity of `cauchyProfileNormConst q` for `q > 1/2`. -/
theorem cauchyProfileNormConst_pos {q : ℝ} (hq : 1 / 2 < q) : 0 < cauchyProfileNormConst q :=
  inv_pos.mpr (integral_Ioi_cauchyProfileWeight_pos hq)

/-- Exact normalization identity `K_q * ∫_0^∞ (1 + y^2)^(-q) dy = 1` for `q > 1/2`. -/
theorem cauchyProfileNormConst_mul_integral_Ioi {q : ℝ} (hq : 1 / 2 < q) :
    cauchyProfileNormConst q * ∫ y in Ioi (0 : ℝ), cauchyProfileWeight q y = 1 :=
  inv_mul_cancel₀ (integral_Ioi_cauchyProfileWeight_pos hq).ne'

/-- For `q = 1`, `cauchyProfileNormConst 1 = 2 / π`. -/
theorem cauchyProfileNormConst_one : cauchyProfileNormConst 1 = 2 / Real.pi := by
  have hint : ∫ y in Ioi (0 : ℝ), cauchyProfileWeight 1 y = Real.pi / 2 := by
    rw [show cauchyProfileWeight 1 = fun y : ℝ ↦ (1 + y ^ 2)⁻¹ from
      funext fun y ↦ by simp [cauchyProfileWeight_def, Real.rpow_neg_one],
      integral_Ioi_inv_one_add_sq]; simp
  rw [cauchyProfileNormConst_def, hint, inv_div]

private lemma hasDerivAt_one_add_sq (y : ℝ) : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) (2 * y) y := by
  simpa using (hasDerivAt_pow 2 y).const_add (1 : ℝ)

/-- Exact first derivative of `cauchyProfileWeight q`. -/
theorem hasDerivAt_cauchyProfileWeight (q y : ℝ) :
    HasDerivAt (cauchyProfileWeight q) (-2 * q * y * (1 + y ^ 2) ^ (-q - 1)) y :=
  ((hasDerivAt_one_add_sq y).rpow_const (p := -q) (Or.inl (by positivity))).congr_deriv (by ring)

/-- Exact second derivative of `cauchyProfileWeight q`. -/
theorem hasDerivAt_deriv_cauchyProfileWeight (q y : ℝ) :
    HasDerivAt (deriv (cauchyProfileWeight q))
      (-2 * q * (1 + y ^ 2) ^ (-q - 1) + 4 * q * (q + 1) * y ^ 2 * (1 + y ^ 2) ^ (-q - 2)) y := by
  rw [show deriv (cauchyProfileWeight q) = fun t ↦ -2 * q * t * (1 + t ^ 2) ^ (-q - 1) from
    funext fun t ↦ (hasDerivAt_cauchyProfileWeight q t).deriv]
  refine ((show HasDerivAt (fun t : ℝ ↦ -2 * q * t) (-2 * q) y by
      simpa using (hasDerivAt_id y).const_mul (-2 * q)).mul
    ((hasDerivAt_one_add_sq y).rpow_const (p := -q - 1) (Or.inl (by positivity)))).congr_deriv ?_
  rw [show (-q - 1 - 1 : ℝ) = -q - 2 by ring]; ring

/-- Exact third derivative of `cauchyProfileWeight q`. -/
theorem hasDerivAt_iteratedDeriv_two_cauchyProfileWeight (q y : ℝ) :
    HasDerivAt (iteratedDeriv 2 (cauchyProfileWeight q))
      (12 * q * (q + 1) * y * (1 + y ^ 2) ^ (-q - 2) -
        8 * q * (q + 1) * (q + 2) * y ^ 3 * (1 + y ^ 2) ^ (-q - 3)) y := by
  rw [show iteratedDeriv 2 (cauchyProfileWeight q) =
      fun t ↦ -2 * q * (1 + t ^ 2) ^ (-q - 1) +
        4 * q * (q + 1) * t ^ 2 * (1 + t ^ 2) ^ (-q - 2) from funext fun t ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact (hasDerivAt_deriv_cauchyProfileWeight q t).deriv]
  have hT1 := ((hasDerivAt_one_add_sq y).rpow_const (p := -q - 1)
    (Or.inl (by positivity))).const_mul (-2 * q)
  have hP : HasDerivAt (fun t : ℝ ↦ 4 * q * (q + 1) * t ^ 2) (4 * q * (q + 1) * (2 * y)) y := by
    simpa using (hasDerivAt_pow 2 y).const_mul (4 * q * (q + 1))
  refine (hT1.add (hP.mul ((hasDerivAt_one_add_sq y).rpow_const (p := -q - 2)
    (Or.inl (by positivity))))).congr_deriv ?_
  rw [show (-q - 1 - 1 : ℝ) = -q - 2 by ring, show (-q - 2 - 1 : ℝ) = -q - 3 by ring]; ring

/-- Smooth monotone initial profile $w_0(x)$ connecting `wMinus` to `wPlus`. -/
@[expose] noncomputable def smoothBurgersInit (q ε wMinus wPlus x : ℝ) : ℝ :=
  (wMinus + wPlus) / 2 + ((wPlus - wMinus) / 2) * cauchyProfileNormConst q *
    ∫ y in (0 : ℝ)..(ε * x), cauchyProfileWeight q y

lemma smoothBurgersInit_def (q ε wMinus wPlus x : ℝ) :
    smoothBurgersInit q ε wMinus wPlus x =
      (wMinus + wPlus) / 2 + ((wPlus - wMinus) / 2) * cauchyProfileNormConst q *
        ∫ y in (0 : ℝ)..(ε * x), cauchyProfileWeight q y := rfl

@[simp] lemma smoothBurgersInit_zero (q ε wMinus wPlus : ℝ) :
    smoothBurgersInit q ε wMinus wPlus 0 = (wMinus + wPlus) / 2 := by simp [smoothBurgersInit_def]

/-- Exact first derivative of `smoothBurgersInit`. -/
theorem hasDerivAt_smoothBurgersInit (q ε wMinus wPlus x : ℝ) :
    HasDerivAt (smoothBurgersInit q ε wMinus wPlus)
      (ε * ((wPlus - wMinus) / 2) * cauchyProfileNormConst q *
        cauchyProfileWeight q (ε * x)) x := by
  have hc : Continuous (cauchyProfileWeight q) := (contDiff_cauchyProfileWeight q).continuous
  have hint := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 (ε * x))
    (hc.stronglyMeasurableAtFilter volume (𝓝 (ε * x))) hc.continuousAt
  exact (((hint.comp x (by simpa using (hasDerivAt_id x).const_mul ε)).const_mul
    (((wPlus - wMinus) / 2) * cauchyProfileNormConst q)).const_add
    ((wMinus + wPlus) / 2)).congr_deriv (by ring)

lemma deriv_smoothBurgersInit (q ε wMinus wPlus x : ℝ) :
    deriv (smoothBurgersInit q ε wMinus wPlus) x =
      ε * ((wPlus - wMinus) / 2) * cauchyProfileNormConst q * cauchyProfileWeight q (ε * x) :=
  (hasDerivAt_smoothBurgersInit q ε wMinus wPlus x).deriv

/-- `smoothBurgersInit` is $C^\infty$ on `ℝ`. -/
theorem contDiff_smoothBurgersInit (q ε wMinus wPlus : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (smoothBurgersInit q ε wMinus wPlus) := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun x ↦ (hasDerivAt_smoothBurgersInit q ε wMinus wPlus x).differentiableAt, ?_⟩
  rw [show deriv (smoothBurgersInit q ε wMinus wPlus) =
      fun x ↦ ε * ((wPlus - wMinus) / 2) * cauchyProfileNormConst q *
        cauchyProfileWeight q (ε * x) from funext (deriv_smoothBurgersInit q ε wMinus wPlus)]
  exact contDiff_const.mul ((contDiff_cauchyProfileWeight q).comp (contDiff_const.mul contDiff_id))

/-- Higher derivatives of `smoothBurgersInit` expressed via `cauchyProfileWeight`. -/
theorem iteratedDeriv_succ_smoothBurgersInit (q ε wMinus wPlus : ℝ) (k : ℕ) (x : ℝ) :
    iteratedDeriv (k + 1) (smoothBurgersInit q ε wMinus wPlus) x =
      ε ^ (k + 1) * ((wPlus - wMinus) / 2) * cauchyProfileNormConst q *
        iteratedDeriv k (cauchyProfileWeight q) (ε * x) := by
  induction k generalizing x with
  | zero => simp [iteratedDeriv_one, deriv_smoothBurgersInit]
  | succ k ih =>
    rw [iteratedDeriv_succ, show iteratedDeriv (k + 1) (smoothBurgersInit q ε wMinus wPlus) =
        fun t ↦ ε ^ (k + 1) * ((wPlus - wMinus) / 2) * cauchyProfileNormConst q *
          iteratedDeriv k (cauchyProfileWeight q) (ε * t) from funext ih]
    have hd : HasDerivAt (iteratedDeriv k (cauchyProfileWeight q))
        (iteratedDeriv (k + 1) (cauchyProfileWeight q) (ε * x)) (ε * x) := by
      rw [iteratedDeriv_succ]
      exact ((contDiff_cauchyProfileWeight q).differentiable_iteratedDeriv k
        (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top k)) _).hasDerivAt
    have hcomp := (hd.comp x (by simpa using (hasDerivAt_id x).const_mul ε)).const_mul
      (ε ^ (k + 1) * ((wPlus - wMinus) / 2) * cauchyProfileNormConst q)
    change deriv (fun y ↦ ε ^ (k + 1) * ((wPlus - wMinus) / 2) * cauchyProfileNormConst q *
      (iteratedDeriv k (cauchyProfileWeight q) ∘ fun t ↦ ε * t) y) x = _
    rw [hcomp.deriv]; ring

lemma deriv_smoothBurgersInit_pos {q ε wMinus wPlus : ℝ}
    (hq : 1 / 2 < q) (hε : 0 < ε) (hw : wMinus < wPlus) (x : ℝ) :
    0 < deriv (smoothBurgersInit q ε wMinus wPlus) x := by
  rw [deriv_smoothBurgersInit]
  have := cauchyProfileNormConst_pos hq; have := cauchyProfileWeight_pos q (ε * x)
  have : 0 < (wPlus - wMinus) / 2 := by linarith
  positivity

/-- Strict monotonicity of `smoothBurgersInit`. -/
theorem strictMono_smoothBurgersInit {q ε wMinus wPlus : ℝ}
    (hq : 1 / 2 < q) (hε : 0 < ε) (hw : wMinus < wPlus) :
    StrictMono (smoothBurgersInit q ε wMinus wPlus) :=
  strictMono_of_deriv_pos (deriv_smoothBurgersInit_pos hq hε hw)

lemma integral_Iic_cauchyProfileWeight_eq_Ioi (q : ℝ) :
    ∫ y in Iic (0 : ℝ), cauchyProfileWeight q y = ∫ y in Ioi (0 : ℝ), cauchyProfileWeight q y := by
  have hcomp := integral_comp_neg_Ioi (0 : ℝ) (cauchyProfileWeight q)
  simp only [neg_zero, cauchyProfileWeight_neg] at hcomp; exact hcomp.symm

/-- Far-field limit of `smoothBurgersInit` as $x \to +\infty$. -/
theorem tendsto_smoothBurgersInit_atTop {q ε wMinus wPlus : ℝ} (hq : 1 / 2 < q) (hε : 0 < ε) :
    Tendsto (smoothBurgersInit q ε wMinus wPlus) atTop (𝓝 wPlus) := by
  have hI := (intervalIntegral_tendsto_integral_Ioi (0 : ℝ)
    (integrable_cauchyProfileWeight hq).integrableOn tendsto_id).comp
    (Tendsto.const_mul_atTop hε tendsto_id)
  have h := tendsto_const_nhds (x := (wMinus + wPlus) / 2) |>.add
    (hI.const_mul (((wPlus - wMinus) / 2) * cauchyProfileNormConst q))
  have hlim : (wMinus + wPlus) / 2 + ((wPlus - wMinus) / 2) * cauchyProfileNormConst q *
      ∫ y in Ioi (0 : ℝ), cauchyProfileWeight q y = wPlus := by
    rw [mul_assoc, cauchyProfileNormConst_mul_integral_Ioi hq]; ring
  rwa [hlim] at h

/-- Far-field limit of `smoothBurgersInit` as $x \to -\infty$. -/
theorem tendsto_smoothBurgersInit_atBot {q ε wMinus wPlus : ℝ} (hq : 1 / 2 < q) (hε : 0 < ε) :
    Tendsto (smoothBurgersInit q ε wMinus wPlus) atBot (𝓝 wMinus) := by
  have hI := (intervalIntegral_tendsto_integral_Iic (0 : ℝ)
    (integrable_cauchyProfileWeight hq).integrableOn tendsto_id).comp
    (Tendsto.const_mul_atBot hε tendsto_id)
  have hIneg : Tendsto (fun x : ℝ ↦ ∫ y in (0 : ℝ)..(ε * x), cauchyProfileWeight q y)
      atBot (𝓝 (-(∫ y in Ioi (0 : ℝ), cauchyProfileWeight q y))) := by
    rw [show (fun x : ℝ ↦ ∫ y in (0 : ℝ)..(ε * x), cauchyProfileWeight q y) =
        fun x ↦ -(∫ y in (ε * x)..(0 : ℝ), cauchyProfileWeight q y) from
      funext fun x ↦ intervalIntegral.integral_symm _ _]
    rw [← integral_Iic_cauchyProfileWeight_eq_Ioi q]; exact hI.neg
  have h := tendsto_const_nhds (x := (wMinus + wPlus) / 2) |>.add
    (hIneg.const_mul (((wPlus - wMinus) / 2) * cauchyProfileNormConst q))
  have hlim : (wMinus + wPlus) / 2 + ((wPlus - wMinus) / 2) * cauchyProfileNormConst q *
      -(∫ y in Ioi (0 : ℝ), cauchyProfileWeight q y) = wMinus := by
    rw [mul_neg, mul_assoc, cauchyProfileNormConst_mul_integral_Ioi hq]; ring
  rwa [hlim] at h

/-- Strict range bounds `wMinus < w₀(x) < wPlus` for all `x ∈ ℝ`. -/
theorem smoothBurgersInit_mem_Ioo {q ε wMinus wPlus : ℝ}
    (hq : 1 / 2 < q) (hε : 0 < ε) (hw : wMinus < wPlus) (x : ℝ) :
    smoothBurgersInit q ε wMinus wPlus x ∈ Ioo wMinus wPlus := by
  have hmono := strictMono_smoothBurgersInit hq hε hw
  refine ⟨?_, ?_⟩
  · have hlt := hmono (show x - 1 < x by linarith)
    have hle := le_of_tendsto (tendsto_smoothBurgersInit_atBot hq hε)
      ((eventually_le_atBot (x - 1)).mono fun _ hy ↦ hmono.monotone hy)
    linarith
  · have hlt := hmono (show x < x + 1 by linarith)
    have hle := ge_of_tendsto (tendsto_smoothBurgersInit_atTop hq hε)
      ((eventually_ge_atTop (x + 1)).mono fun _ hy ↦ hmono.monotone hy)
    linarith

/-- Quantitative upper-tail decay of the Cauchy profile weight integral on `(a, ∞)`. -/
lemma integral_Ioi_cauchyProfileWeight_le {q a : ℝ} (hq : 1 / 2 < q) (ha : 0 ≤ a) :
    ∫ y in Ioi a, cauchyProfileWeight q y ≤
      (2 ^ q / (2 * q - 1)) * (1 + a ^ 2) ^ (1 / 2 - q) := by
  have hq' : 0 < 2 * q - 1 := by linarith
  have hbound : ∀ y ∈ Ioi a, cauchyProfileWeight q y ≤ 2 ^ q * (y + 1) ^ (-2 * q) := fun y hy ↦ by
    have h1y : 0 < y + 1 := by linarith [lt_of_le_of_lt ha hy]
    have hpow : (2 * (1 + y ^ 2)) ^ (-q) ≤ (y + 1) ^ (-2 * q) := by
      rw [show (y + 1) ^ (-2 * q) = ((y + 1) ^ 2) ^ (-q) by
        rw [← Real.rpow_natCast (y + 1) 2, ← Real.rpow_mul h1y.le]; push_cast; ring_nf]
      exact Real.rpow_le_rpow_of_nonpos (by positivity)
        (by nlinarith [sq_nonneg (y - 1)]) (by linarith)
    rw [Real.mul_rpow (by positivity) (by positivity)] at hpow
    have h2 : (2 : ℝ) ^ q * (2 : ℝ) ^ (-q) = 1 := by
      rw [← Real.rpow_add zero_lt_two, add_neg_cancel, Real.rpow_zero]
    calc cauchyProfileWeight q y = (2 : ℝ) ^ q * ((2 : ℝ) ^ (-q) * (1 + y ^ 2) ^ (-q)) := by
          rw [cauchyProfileWeight_def, ← mul_assoc, h2, one_mul]
      _ ≤ (2 : ℝ) ^ q * (y + 1) ^ (-2 * q) := mul_le_mul_of_nonneg_left hpow (by positivity)
  have hintR : IntegrableOn (fun y : ℝ ↦ (y + 1) ^ (-2 * q)) (Ioi a) :=
    integrableOn_add_rpow_Ioi_of_lt (by linarith) (by linarith)
  have hval : ∫ y in Ioi a, (y + 1) ^ (-2 * q) = (a + 1) ^ (1 - 2 * q) / (2 * q - 1) := by
    rw [← integral_indicator measurableSet_Ioi,
      show (fun y : ℝ ↦ (Ioi a).indicator (fun z : ℝ ↦ (z + 1) ^ (-2 * q)) y) =
        fun y ↦ (Ioi (a + 1)).indicator (fun z : ℝ ↦ z ^ (-2 * q)) (y + 1) from funext fun y ↦ by
          by_cases hy : a < y <;> simp [hy],
      integral_add_right_eq_self, integral_indicator measurableSet_Ioi,
      integral_Ioi_rpow_of_lt (by linarith) (by linarith),
      show (-2 * q + 1 : ℝ) = 1 - 2 * q by ring]
    field_simp [hq'.ne', show (1 - 2 * q : ℝ) ≠ 0 by linarith]; ring
  have hcmp : (a + 1) ^ (1 - 2 * q) ≤ (1 + a ^ 2) ^ (1 / 2 - q) := by
    rw [show (a + 1) ^ (1 - 2 * q) = ((a + 1) ^ 2) ^ (1 / 2 - q) by
      rw [← Real.rpow_natCast (a + 1) 2, ← Real.rpow_mul (by linarith)]; push_cast; ring_nf]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith) (by linarith)
  calc ∫ y in Ioi a, cauchyProfileWeight q y
      ≤ ∫ y in Ioi a, 2 ^ q * (y + 1) ^ (-2 * q) :=
        setIntegral_mono_on (integrable_cauchyProfileWeight hq).integrableOn
          (hintR.const_mul _) measurableSet_Ioi hbound
    _ = (2 : ℝ) ^ q * ((a + 1) ^ (1 - 2 * q) / (2 * q - 1)) := by rw [integral_const_mul, hval]
    _ ≤ (2 : ℝ) ^ q * ((1 + a ^ 2) ^ (1 / 2 - q) / (2 * q - 1)) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hcmp hq'.le) (by positivity)
    _ = (2 ^ q / (2 * q - 1)) * (1 + a ^ 2) ^ (1 / 2 - q) := by ring

/-- Quantitative algebraic decay of `w₀(x) - wPlus` for `x ≥ 0`. -/
theorem abs_smoothBurgersInit_sub_right_le {q ε wMinus wPlus x : ℝ}
    (hq : 1 / 2 < q) (hε : 0 < ε) (hw : wMinus < wPlus) (hx : 0 ≤ x) :
    |smoothBurgersInit q ε wMinus wPlus x - wPlus| ≤
      ((wPlus - wMinus) / 2) * cauchyProfileNormConst q * (2 ^ q / (2 * q - 1)) *
        (1 + (ε * x) ^ 2) ^ (1 / 2 - q) := by
  have hεx : 0 ≤ ε * x := mul_nonneg hε.le hx
  have hsplit : ∫ y in Ioi (0 : ℝ), cauchyProfileWeight q y =
      (∫ y in (0 : ℝ)..(ε * x), cauchyProfileWeight q y) +
        ∫ y in Ioi (ε * x), cauchyProfileWeight q y := by
    rw [intervalIntegral.integral_of_le hεx, ← Ioc_union_Ioi_eq_Ioi hεx,
      setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
        (integrable_cauchyProfileWeight hq).integrableOn
        (integrable_cauchyProfileWeight hq).integrableOn]
  have hdiff : smoothBurgersInit q ε wMinus wPlus x - wPlus =
      -(((wPlus - wMinus) / 2) * cauchyProfileNormConst q *
        ∫ y in Ioi (ε * x), cauchyProfileWeight q y) := by
    have h1 : ((wPlus - wMinus) / 2) * cauchyProfileNormConst q *
        (∫ y in Ioi (0 : ℝ), cauchyProfileWeight q y) = (wPlus - wMinus) / 2 := by
      rw [mul_assoc, cauchyProfileNormConst_mul_integral_Ioi hq, mul_one]
    rw [hsplit, mul_add] at h1; rw [smoothBurgersInit_def]; linarith
  rw [hdiff, abs_neg, abs_of_nonneg (mul_nonneg (mul_nonneg (by linarith)
    (cauchyProfileNormConst_pos hq).le)
    (setIntegral_nonneg measurableSet_Ioi fun y _ ↦ (cauchyProfileWeight_pos q y).le))]
  calc ((wPlus - wMinus) / 2) * cauchyProfileNormConst q *
        ∫ y in Ioi (ε * x), cauchyProfileWeight q y
      ≤ ((wPlus - wMinus) / 2) * cauchyProfileNormConst q *
          ((2 ^ q / (2 * q - 1)) * (1 + (ε * x) ^ 2) ^ (1 / 2 - q)) :=
        mul_le_mul_of_nonneg_left (integral_Ioi_cauchyProfileWeight_le hq hεx)
          (mul_nonneg (by linarith) (cauchyProfileNormConst_pos hq).le)
    _ = _ := by ring

/-- Quantitative algebraic decay of `w₀(x) - wMinus` for `x ≤ 0`. -/
theorem abs_smoothBurgersInit_sub_left_le {q ε wMinus wPlus x : ℝ}
    (hq : 1 / 2 < q) (hε : 0 < ε) (hw : wMinus < wPlus) (hx : x ≤ 0) :
    |smoothBurgersInit q ε wMinus wPlus x - wMinus| ≤
      ((wPlus - wMinus) / 2) * cauchyProfileNormConst q * (2 ^ q / (2 * q - 1)) *
        (1 + (ε * x) ^ 2) ^ (1 / 2 - q) := by
  have hsym : smoothBurgersInit q ε wMinus wPlus x - wMinus =
      -(smoothBurgersInit q ε wMinus wPlus (-x) - wPlus) := by
    rw [smoothBurgersInit_def, smoothBurgersInit_def]
    have hcomp := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := ε * x)
      (f := cauchyProfileWeight q)
    simp only [neg_zero, cauchyProfileWeight_neg] at hcomp
    rw [show ε * (-x) = -(ε * x) by ring, intervalIntegral.integral_symm (-(ε * x)) 0, hcomp]; ring
  rw [hsym, abs_neg]
  simpa [mul_neg] using abs_smoothBurgersInit_sub_right_le hq hε hw (neg_nonneg.mpr hx)

/-! ### 3. Characteristic foot and smooth Burgers rarefaction wave -/

lemma strictMono_charForward {q ε wMinus wPlus t : ℝ}
    (hq : 1 / 2 < q) (hε : 0 < ε) (hw : wMinus < wPlus) (ht : 0 ≤ t) :
    StrictMono (fun x₀ : ℝ ↦ x₀ + smoothBurgersInit q ε wMinus wPlus x₀ * t) := fun _ _ hab ↦ by
  have := (strictMono_smoothBurgersInit hq hε hw hab).le; nlinarith

lemma existsUnique_smoothBurgersCharMap {q ε wMinus wPlus t : ℝ}
    (hq : 1 / 2 < q) (hε : 0 < ε) (hw : wMinus < wPlus) (ht : 0 ≤ t) (x : ℝ) :
    ∃! x₀ : ℝ, x₀ + smoothBurgersInit q ε wMinus wPlus x₀ * t = x := by
  have hcont : Continuous (fun x₀ : ℝ ↦ x₀ + smoothBurgersInit q ε wMinus wPlus x₀ * t) :=
    continuous_id.add
      (((contDiff_smoothBurgersInit q ε wMinus wPlus).continuous).mul continuous_const)
  have htop : Tendsto (fun x₀ : ℝ ↦ x₀ + smoothBurgersInit q ε wMinus wPlus x₀ * t) atTop atTop :=
    tendsto_atTop_mono (fun x₀ ↦ by
      have := (smoothBurgersInit_mem_Ioo hq hε hw x₀).1.le; dsimp; nlinarith)
      (tendsto_id.atTop_add (tendsto_const_nhds (x := wMinus * t)))
  have hbot : Tendsto (fun x₀ : ℝ ↦ x₀ + smoothBurgersInit q ε wMinus wPlus x₀ * t) atBot atBot :=
    tendsto_atBot_mono (fun x₀ ↦ by
      have := (smoothBurgersInit_mem_Ioo hq hε hw x₀).2.le; dsimp; nlinarith)
      (tendsto_id.atBot_add (tendsto_const_nhds (x := wPlus * t)))
  obtain ⟨x₀, hx₀⟩ := hcont.surjective htop hbot x
  exact ⟨x₀, hx₀, fun _ hy ↦ (strictMono_charForward hq hε hw ht).injective (hy.trans hx₀.symm)⟩

/-- Characteristic foot `x₀(t, x)` solving `x₀ + w₀(x₀) * t = x`. -/
@[expose] noncomputable def smoothBurgersCharMap (q ε wMinus wPlus t x : ℝ) : ℝ :=
  Classical.epsilon fun x₀ ↦ x₀ + smoothBurgersInit q ε wMinus wPlus x₀ * t = x

/-- Smooth inviscid Burgers rarefaction wave $w(t, x) = w_0(x_0(t, x))$. -/
@[expose] noncomputable def smoothBurgersRarefaction (q ε wMinus wPlus t x : ℝ) : ℝ :=
  smoothBurgersInit q ε wMinus wPlus (smoothBurgersCharMap q ε wMinus wPlus t x)

lemma smoothBurgersRarefaction_def (q ε wMinus wPlus t x : ℝ) :
    smoothBurgersRarefaction q ε wMinus wPlus t x =
      smoothBurgersInit q ε wMinus wPlus (smoothBurgersCharMap q ε wMinus wPlus t x) := rfl

/-- Defining characteristic identity `x₀(t, x) + w₀(x₀(t, x)) * t = x`. -/
theorem smoothBurgersCharMap_spec {q ε wMinus wPlus t : ℝ}
    (hq : 1 / 2 < q) (hε : 0 < ε) (hw : wMinus < wPlus) (ht : 0 ≤ t) (x : ℝ) :
    smoothBurgersCharMap q ε wMinus wPlus t x +
      smoothBurgersInit q ε wMinus wPlus (smoothBurgersCharMap q ε wMinus wPlus t x) * t = x := by
  obtain ⟨x₀, hx₀, _⟩ := existsUnique_smoothBurgersCharMap hq hε hw ht x
  exact Classical.epsilon_spec (p := fun y ↦ y + smoothBurgersInit q ε wMinus wPlus y * t = x)
    ⟨x₀, hx₀⟩

/-- Uniqueness of the characteristic foot `smoothBurgersCharMap`. -/
theorem smoothBurgersCharMap_unique {q ε wMinus wPlus t x x₀ : ℝ}
    (hq : 1 / 2 < q) (hε : 0 < ε) (hw : wMinus < wPlus) (ht : 0 ≤ t)
    (hx₀ : x₀ + smoothBurgersInit q ε wMinus wPlus x₀ * t = x) :
    smoothBurgersCharMap q ε wMinus wPlus t x = x₀ :=
  (strictMono_charForward hq hε hw ht).injective
    ((smoothBurgersCharMap_spec hq hε hw ht x).trans hx₀.symm)

lemma smoothBurgersCharMap_zero {q ε wMinus wPlus : ℝ}
    (hq : 1 / 2 < q) (hε : 0 < ε) (hw : wMinus < wPlus) (x : ℝ) :
    smoothBurgersCharMap q ε wMinus wPlus 0 x = x :=
  smoothBurgersCharMap_unique hq hε hw le_rfl (by simp)

lemma smoothBurgersRarefaction_zero {q ε wMinus wPlus : ℝ}
    (hq : 1 / 2 < q) (hε : 0 < ε) (hw : wMinus < wPlus) (x : ℝ) :
    smoothBurgersRarefaction q ε wMinus wPlus 0 x = smoothBurgersInit q ε wMinus wPlus x := by
  rw [smoothBurgersRarefaction_def, smoothBurgersCharMap_zero hq hε hw x]

lemma smoothBurgersCharMap_eq_sub_mul {q ε wMinus wPlus t : ℝ}
    (hq : 1 / 2 < q) (hε : 0 < ε) (hw : wMinus < wPlus) (ht : 0 ≤ t) (x : ℝ) :
    smoothBurgersCharMap q ε wMinus wPlus t x =
      x - smoothBurgersRarefaction q ε wMinus wPlus t x * t := by
  have h := smoothBurgersCharMap_spec hq hε hw ht x; rw [smoothBurgersRarefaction_def]; linarith

/-- Strict range bounds `wMinus < w(t, x) < wPlus` for all `t, x`. -/
theorem smoothBurgersRarefaction_mem_Ioo {q ε wMinus wPlus t : ℝ}
    (hq : 1 / 2 < q) (hε : 0 < ε) (hw : wMinus < wPlus) (x : ℝ) :
    smoothBurgersRarefaction q ε wMinus wPlus t x ∈ Ioo wMinus wPlus :=
  smoothBurgersInit_mem_Ioo hq hε hw _

lemma strictMono_smoothBurgersCharMap {q ε wMinus wPlus t : ℝ}
    (hq : 1 / 2 < q) (hε : 0 < ε) (hw : wMinus < wPlus) (ht : 0 ≤ t) :
    StrictMono (smoothBurgersCharMap q ε wMinus wPlus t) := fun x₁ x₂ hx ↦ by
  by_contra hle; push Not at hle
  have h1 := smoothBurgersCharMap_spec hq hε hw ht x₁
  have h2 := smoothBurgersCharMap_spec hq hε hw ht x₂
  have hF := (strictMono_charForward hq hε hw ht).monotone hle; linarith

lemma smoothBurgersCharMap_apply_forward {q ε wMinus wPlus t : ℝ}
    (hq : 1 / 2 < q) (hε : 0 < ε) (hw : wMinus < wPlus) (ht : 0 ≤ t) (x₀ : ℝ) :
    smoothBurgersCharMap q ε wMinus wPlus t
      (x₀ + smoothBurgersInit q ε wMinus wPlus x₀ * t) = x₀ :=
  smoothBurgersCharMap_unique hq hε hw ht rfl

lemma tendsto_smoothBurgersCharMap_atTop {q ε wMinus wPlus t : ℝ}
    (hq : 1 / 2 < q) (hε : 0 < ε) (hw : wMinus < wPlus) (ht : 0 ≤ t) :
    Tendsto (smoothBurgersCharMap q ε wMinus wPlus t) atTop atTop :=
  tendsto_atTop_mono (fun x ↦ by
    have := smoothBurgersCharMap_eq_sub_mul hq hε hw ht x
    have := (smoothBurgersRarefaction_mem_Ioo hq hε hw (t := t) x).2.le; dsimp; nlinarith)
    (tendsto_id.atTop_add (tendsto_const_nhds (x := -wPlus * t)))

lemma tendsto_smoothBurgersCharMap_atBot {q ε wMinus wPlus t : ℝ}
    (hq : 1 / 2 < q) (hε : 0 < ε) (hw : wMinus < wPlus) (ht : 0 ≤ t) :
    Tendsto (smoothBurgersCharMap q ε wMinus wPlus t) atBot atBot :=
  tendsto_atBot_mono (fun x ↦ by
    have := smoothBurgersCharMap_eq_sub_mul hq hε hw ht x
    have := (smoothBurgersRarefaction_mem_Ioo hq hε hw (t := t) x).1.le; dsimp; nlinarith)
    (tendsto_id.atBot_add (tendsto_const_nhds (x := -wMinus * t)))

/-- Far-field limit of `smoothBurgersRarefaction` as $x \to +\infty$ for `t ≥ 0`. -/
theorem tendsto_smoothBurgersRarefaction_atTop {q ε wMinus wPlus t : ℝ}
    (hq : 1 / 2 < q) (hε : 0 < ε) (hw : wMinus < wPlus) (ht : 0 ≤ t) :
    Tendsto (smoothBurgersRarefaction q ε wMinus wPlus t) atTop (𝓝 wPlus) :=
  (tendsto_smoothBurgersInit_atTop hq hε).comp (tendsto_smoothBurgersCharMap_atTop hq hε hw ht)

/-- Far-field limit of `smoothBurgersRarefaction` as $x \to -\infty$ for `t ≥ 0`. -/
theorem tendsto_smoothBurgersRarefaction_atBot {q ε wMinus wPlus t : ℝ}
    (hq : 1 / 2 < q) (hε : 0 < ε) (hw : wMinus < wPlus) (ht : 0 ≤ t) :
    Tendsto (smoothBurgersRarefaction q ε wMinus wPlus t) atBot (𝓝 wMinus) :=
  (tendsto_smoothBurgersInit_atBot hq hε).comp (tendsto_smoothBurgersCharMap_atBot hq hε hw ht)

/-! ### 4. Smoothness and exact derivatives via the inverse function theorem -/

lemma one_le_one_add_mul_deriv_smoothBurgersInit {q ε wMinus wPlus t : ℝ}
    (hq : 1 / 2 < q) (hε : 0 < ε) (hw : wMinus < wPlus) (ht : 0 ≤ t) (x₀ : ℝ) :
    1 ≤ 1 + t * deriv (smoothBurgersInit q ε wMinus wPlus) x₀ := by
  have := (deriv_smoothBurgersInit_pos hq hε hw x₀).le; nlinarith

private noncomputable def charJointForward (q ε wMinus wPlus : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1, p.2 + smoothBurgersInit q ε wMinus wPlus p.2 * p.1)

private lemma contDiff_charJointForward (q ε wMinus wPlus : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (charJointForward q ε wMinus wPlus) :=
  contDiff_fst.prodMk (contDiff_snd.add
    (((contDiff_smoothBurgersInit q ε wMinus wPlus).comp contDiff_snd).mul contDiff_fst))

private noncomputable def charJointDerivEquiv {q ε wMinus wPlus t : ℝ}
    (hq : 1 / 2 < q) (hε : 0 < ε) (hw : wMinus < wPlus) (ht : 0 ≤ t) (x₀ : ℝ) :
    (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
  let w := smoothBurgersInit q ε wMinus wPlus x₀
  let D := 1 + t * deriv (smoothBurgersInit q ε wMinus wPlus) x₀
  have hD : D ≠ 0 := (lt_of_lt_of_le zero_lt_one
    (one_le_one_add_mul_deriv_smoothBurgersInit hq hε hw ht x₀)).ne'
  { toFun := fun v ↦ (v.1, w * v.1 + D * v.2)
    map_add' := fun u v ↦ Prod.ext rfl (by simp only [Prod.fst_add, Prod.snd_add]; ring)
    map_smul' := fun c v ↦ Prod.ext rfl <| by
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]; ring
    invFun := fun v ↦ (v.1, (v.2 - w * v.1) / D)
    left_inv := fun v ↦ Prod.ext rfl (by dsimp; field_simp [hD]; ring)
    right_inv := fun v ↦ Prod.ext rfl (by dsimp; field_simp [hD]; ring)
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }

private lemma hasFDerivAt_charJointForward {q ε wMinus wPlus t : ℝ}
    (hq : 1 / 2 < q) (hε : 0 < ε) (hw : wMinus < wPlus) (ht : 0 ≤ t) (x₀ : ℝ) :
    HasFDerivAt (charJointForward q ε wMinus wPlus)
      (charJointDerivEquiv hq hε hw ht x₀ : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (t, x₀) := by
  have h1 : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (t, x₀) :=
    hasFDerivAt_fst
  have h2 : HasFDerivAt (fun p : ℝ × ℝ ↦ p.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (t, x₀) :=
    hasFDerivAt_snd
  have hw0 := (hasDerivAt_smoothBurgersInit q ε wMinus wPlus x₀).hasFDerivAt.comp (t, x₀) h2
  have hall := h1.prodMk (h2.add (hw0.mul h1))
  refine hall.congr_fderiv ?_
  apply ContinuousLinearMap.ext; rintro ⟨v₁, v₂⟩; apply Prod.ext
  · rfl
  · simp [charJointDerivEquiv, deriv_smoothBurgersInit]; ring

/-- Joint $C^\infty$ regularity of `smoothBurgersCharMap` on `[0, ∞) × ℝ`. -/
theorem contDiffOn_smoothBurgersCharMap_joint {q ε wMinus wPlus : ℝ}
    (hq : 1 / 2 < q) (hε : 0 < ε) (hw : wMinus < wPlus) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ smoothBurgersCharMap q ε wMinus wPlus p.1 p.2)
      (Ici (0 : ℝ) ×ˢ univ) := by
  intro ⟨t, x⟩ ⟨ht, _⟩
  let x₀ := smoothBurgersCharMap q ε wMinus wPlus t x
  have hF : charJointForward q ε wMinus wPlus (t, x₀) = (t, x) :=
    Prod.ext rfl (smoothBurgersCharMap_spec hq hε hw ht x)
  have hcd : ContDiffAt ℝ (⊤ : ℕ∞) (charJointForward q ε wMinus wPlus) (t, x₀) :=
    (contDiff_charJointForward q ε wMinus wPlus).contDiffAt
  have hf' := hasFDerivAt_charJointForward hq hε hw ht x₀
  have hne : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0 := by simp
  have hinv : ContDiffAt ℝ (⊤ : ℕ∞) (hcd.localInverse hf' hne) (t, x) := by
    simpa [hF] using hcd.to_localInverse hf' hne
  have hright : ∀ᶠ p in 𝓝 (t, x),
      charJointForward q ε wMinus wPlus (hcd.localInverse hf' hne p) = p := by
    have h0 := (hcd.hasStrictFDerivAt hf' hne).eventually_right_inverse; rwa [hF] at h0
  have heq : (fun p : ℝ × ℝ ↦ smoothBurgersCharMap q ε wMinus wPlus p.1 p.2)
      =ᶠ[𝓝[Ici (0 : ℝ) ×ˢ univ] (t, x)] (fun p ↦ (hcd.localInverse hf' hne p).2) := by
    refine (eventually_nhdsWithin_of_eventually_nhds hright).mp
      (eventually_nhdsWithin_of_forall fun p hp hfp ↦ ?_)
    have hp1 : (hcd.localInverse hf' hne p).1 = p.1 := by
      simpa [charJointForward] using congrArg Prod.fst hfp
    have hp2 : (hcd.localInverse hf' hne p).2 +
        smoothBurgersInit q ε wMinus wPlus (hcd.localInverse hf' hne p).2 * p.1 = p.2 := by
      have h := congrArg Prod.snd hfp; dsimp [charJointForward] at h; rwa [hp1] at h
    exact smoothBurgersCharMap_unique hq hε hw hp.1 hp2
  exact (contDiffAt_snd.comp (t, x) hinv).contDiffWithinAt.congr_of_eventuallyEq heq <| by
    have h0 := hcd.localInverse_apply_image hf' hne
    rw [hF] at h0; exact (congrArg Prod.snd h0).symm

/-- Joint $C^\infty$ regularity of `smoothBurgersRarefaction` on `[0, ∞) × ℝ`. -/
theorem contDiffOn_smoothBurgersRarefaction_joint {q ε wMinus wPlus : ℝ}
    (hq : 1 / 2 < q) (hε : 0 < ε) (hw : wMinus < wPlus) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ smoothBurgersRarefaction q ε wMinus wPlus p.1 p.2)
      (Ici (0 : ℝ) ×ˢ univ) :=
  (contDiff_smoothBurgersInit q ε wMinus wPlus).comp_contDiffOn
    (contDiffOn_smoothBurgersCharMap_joint hq hε hw)

/-- Smoothness of `smoothBurgersCharMap` in `x` for every fixed `t ≥ 0`. -/
theorem contDiff_smoothBurgersCharMap {q ε wMinus wPlus t : ℝ}
    (hq : 1 / 2 < q) (hε : 0 < ε) (hw : wMinus < wPlus) (ht : 0 ≤ t) :
    ContDiff ℝ (⊤ : ℕ∞) (smoothBurgersCharMap q ε wMinus wPlus t) :=
  contDiffOn_univ.mp <| (contDiffOn_smoothBurgersCharMap_joint hq hε hw).comp (s := univ)
    (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ _ ↦ ⟨ht, trivial⟩)

/-- Smoothness of `smoothBurgersRarefaction` in `x` for every fixed `t ≥ 0`. -/
theorem contDiff_smoothBurgersRarefaction {q ε wMinus wPlus t : ℝ}
    (hq : 1 / 2 < q) (hε : 0 < ε) (hw : wMinus < wPlus) (ht : 0 ≤ t) :
    ContDiff ℝ (⊤ : ℕ∞) (smoothBurgersRarefaction q ε wMinus wPlus t) :=
  (contDiff_smoothBurgersInit q ε wMinus wPlus).comp
    (contDiff_smoothBurgersCharMap hq hε hw ht)

/-- Exact spatial derivative of the characteristic foot:
`∂_x x₀(t, x) = (1 + t * w₀'(x₀(t, x)))⁻¹`. -/
theorem hasDerivAt_smoothBurgersCharMap_x {q ε wMinus wPlus t : ℝ}
    (hq : 1 / 2 < q) (hε : 0 < ε) (hw : wMinus < wPlus) (ht : 0 ≤ t) (x : ℝ) :
    HasDerivAt (smoothBurgersCharMap q ε wMinus wPlus t)
      (1 / (1 + t * deriv (smoothBurgersInit q ε wMinus wPlus)
        (smoothBurgersCharMap q ε wMinus wPlus t x))) x := by
  let x₀ := smoothBurgersCharMap q ε wMinus wPlus t x
  let D := 1 + t * deriv (smoothBurgersInit q ε wMinus wPlus) x₀
  have hF : HasDerivAt (fun y : ℝ ↦ y + smoothBurgersInit q ε wMinus wPlus y * t) D x₀ :=
    ((hasDerivAt_id x₀).add
      ((hasDerivAt_smoothBurgersInit q ε wMinus wPlus x₀).mul_const t)).congr_deriv
      (by dsimp [D]; rw [deriv_smoothBurgersInit]; ring)
  have hdx : DifferentiableAt ℝ (smoothBurgersCharMap q ε wMinus wPlus t) x :=
    ((contDiff_smoothBurgersCharMap hq hε hw ht).differentiable (by simp)).differentiableAt
  have hcomp := hF.comp x hdx.hasDerivAt
  rw [show ((fun y : ℝ ↦ y + smoothBurgersInit q ε wMinus wPlus y * t) ∘
      smoothBurgersCharMap q ε wMinus wPlus t) = id from
    funext (smoothBurgersCharMap_spec hq hε hw ht)] at hcomp
  exact hdx.hasDerivAt.congr_deriv
    (eq_one_div_of_mul_eq_one_right (hcomp.unique (hasDerivAt_id x)))

/-- Exact time derivative of the characteristic foot for `t > 0`:
`∂_t x₀(t, x) = -w(t, x) / (1 + t * w₀'(x₀(t, x)))`. -/
theorem hasDerivAt_smoothBurgersCharMap_t {q ε wMinus wPlus t : ℝ}
    (hq : 1 / 2 < q) (hε : 0 < ε) (hw : wMinus < wPlus) (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun s ↦ smoothBurgersCharMap q ε wMinus wPlus s x)
      (-smoothBurgersRarefaction q ε wMinus wPlus t x /
        (1 + t * deriv (smoothBurgersInit q ε wMinus wPlus)
          (smoothBurgersCharMap q ε wMinus wPlus t x))) t := by
  let x₀ := smoothBurgersCharMap q ε wMinus wPlus t x
  let D := 1 + t * deriv (smoothBurgersInit q ε wMinus wPlus) x₀
  have hD : D ≠ 0 := (lt_of_lt_of_le zero_lt_one
    (one_le_one_add_mul_deriv_smoothBurgersInit hq hε hw ht.le x₀)).ne'
  have hcd : ContDiffOn ℝ (⊤ : ℕ∞) (fun s : ℝ ↦ smoothBurgersCharMap q ε wMinus wPlus s x)
      (Ici 0) :=
    (contDiffOn_smoothBurgersCharMap_joint hq hε hw).comp
      (s := Ici 0) (contDiff_id.prodMk contDiff_const).contDiffOn (fun s hs ↦ ⟨hs, trivial⟩)
  have hdt : DifferentiableAt ℝ (fun s ↦ smoothBurgersCharMap q ε wMinus wPlus s x) t :=
    (hcd.contDiffAt (Ici_mem_nhds ht)).differentiableAt (by simp)
  have hw0 : HasDerivAt
      (smoothBurgersInit q ε wMinus wPlus ∘ fun s ↦ smoothBurgersCharMap q ε wMinus wPlus s x)
      (deriv (smoothBurgersInit q ε wMinus wPlus) x₀ *
        deriv (fun s ↦ smoothBurgersCharMap q ε wMinus wPlus s x) t) t := by
    have hd := hasDerivAt_smoothBurgersInit q ε wMinus wPlus x₀
    rw [← deriv_smoothBurgersInit] at hd; exact hd.comp t hdt.hasDerivAt
  have hconst : (fun _ : ℝ ↦ x) =ᶠ[𝓝 t]
      ((fun s ↦ smoothBurgersCharMap q ε wMinus wPlus s x) +
        (smoothBurgersInit q ε wMinus wPlus ∘ fun s ↦ smoothBurgersCharMap q ε wMinus wPlus s x) *
          id) :=
    Filter.eventually_of_mem (Ici_mem_nhds ht) fun s hs ↦
      (smoothBurgersCharMap_spec hq hε hw hs x).symm
  have hzero := ((hdt.hasDerivAt.add (hw0.mul (hasDerivAt_id t))).congr_of_eventuallyEq
    hconst).unique (hasDerivAt_const t x)
  exact hdt.hasDerivAt.congr_deriv (eq_div_of_mul_eq hD (by
    rw [smoothBurgersRarefaction_def]; dsimp [D, x₀] at hzero ⊢; linarith))

/-- Exact spatial derivative of `smoothBurgersRarefaction`:
`∂_x w(t, x) = w₀'(x₀(t, x)) / (1 + t * w₀'(x₀(t, x)))`. -/
theorem hasDerivAt_smoothBurgersRarefaction_x {q ε wMinus wPlus t : ℝ}
    (hq : 1 / 2 < q) (hε : 0 < ε) (hw : wMinus < wPlus) (ht : 0 ≤ t) (x : ℝ) :
    HasDerivAt (smoothBurgersRarefaction q ε wMinus wPlus t)
      (deriv (smoothBurgersInit q ε wMinus wPlus) (smoothBurgersCharMap q ε wMinus wPlus t x) /
        (1 + t * deriv (smoothBurgersInit q ε wMinus wPlus)
          (smoothBurgersCharMap q ε wMinus wPlus t x))) x := by
  have hd := hasDerivAt_smoothBurgersInit q ε wMinus wPlus
    (smoothBurgersCharMap q ε wMinus wPlus t x)
  rw [← deriv_smoothBurgersInit] at hd
  exact (hd.comp x (hasDerivAt_smoothBurgersCharMap_x hq hε hw ht x)).congr_deriv (by ring)

lemma deriv_smoothBurgersRarefaction_x {q ε wMinus wPlus t : ℝ}
    (hq : 1 / 2 < q) (hε : 0 < ε) (hw : wMinus < wPlus) (ht : 0 ≤ t) (x : ℝ) :
    deriv (smoothBurgersRarefaction q ε wMinus wPlus t) x =
      deriv (smoothBurgersInit q ε wMinus wPlus) (smoothBurgersCharMap q ε wMinus wPlus t x) /
        (1 + t * deriv (smoothBurgersInit q ε wMinus wPlus)
          (smoothBurgersCharMap q ε wMinus wPlus t x)) :=
  (hasDerivAt_smoothBurgersRarefaction_x hq hε hw ht x).deriv

/-- Strict positivity of `∂_x w(t, x)` for every `t ≥ 0` and `x ∈ ℝ`. -/
theorem deriv_smoothBurgersRarefaction_x_pos {q ε wMinus wPlus t : ℝ}
    (hq : 1 / 2 < q) (hε : 0 < ε) (hw : wMinus < wPlus) (ht : 0 ≤ t) (x : ℝ) :
    0 < deriv (smoothBurgersRarefaction q ε wMinus wPlus t) x := by
  rw [deriv_smoothBurgersRarefaction_x hq hε hw ht x]
  exact div_pos (deriv_smoothBurgersInit_pos hq hε hw _)
    (lt_of_lt_of_le zero_lt_one (one_le_one_add_mul_deriv_smoothBurgersInit hq hε hw ht _))

/-- Exact time derivative of `smoothBurgersRarefaction` for `t > 0`:
`∂_t w(t, x) = -w(t, x) * ∂_x w(t, x)`. -/
theorem hasDerivAt_smoothBurgersRarefaction_t {q ε wMinus wPlus t : ℝ}
    (hq : 1 / 2 < q) (hε : 0 < ε) (hw : wMinus < wPlus) (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun s ↦ smoothBurgersRarefaction q ε wMinus wPlus s x)
      (-smoothBurgersRarefaction q ε wMinus wPlus t x *
        deriv (smoothBurgersRarefaction q ε wMinus wPlus t) x) t := by
  have hd := hasDerivAt_smoothBurgersInit q ε wMinus wPlus
    (smoothBurgersCharMap q ε wMinus wPlus t x)
  rw [← deriv_smoothBurgersInit] at hd
  refine (hd.comp t (hasDerivAt_smoothBurgersCharMap_t hq hε hw ht x)).congr_deriv ?_
  rw [deriv_smoothBurgersRarefaction_x hq hε hw ht.le x]; ring

/-- `smoothBurgersRarefaction` solves the inviscid Burgers equation `∂_t w + w ∂_x w = 0`
classically for all `t > 0` and `x ∈ ℝ`. -/
theorem smoothBurgersRarefaction_pde {q ε wMinus wPlus t : ℝ}
    (hq : 1 / 2 < q) (hε : 0 < ε) (hw : wMinus < wPlus) (ht : 0 < t) (x : ℝ) :
    deriv (fun s ↦ smoothBurgersRarefaction q ε wMinus wPlus s x) t +
      smoothBurgersRarefaction q ε wMinus wPlus t x *
        deriv (smoothBurgersRarefaction q ε wMinus wPlus t) x = 0 := by
  rw [(hasDerivAt_smoothBurgersRarefaction_t hq hε hw ht x).deriv]; ring

/-- Closed-form first spatial derivative in terms of `cauchyProfileWeight` and
`A = ε * ((wPlus - wMinus) / 2) * K_q * t`. -/
theorem deriv_smoothBurgersRarefaction_eq_weight {q ε wMinus wPlus t : ℝ}
    (hq : 1 / 2 < q) (hε : 0 < ε) (hw : wMinus < wPlus) (ht : 0 ≤ t) (x : ℝ) :
    deriv (smoothBurgersRarefaction q ε wMinus wPlus t) x =
      ε * ((wPlus - wMinus) / 2) * cauchyProfileNormConst q *
        cauchyProfileWeight q (ε * smoothBurgersCharMap q ε wMinus wPlus t x) /
        (1 + ε * ((wPlus - wMinus) / 2) * cauchyProfileNormConst q * t *
          cauchyProfileWeight q (ε * smoothBurgersCharMap q ε wMinus wPlus t x)) := by
  rw [deriv_smoothBurgersRarefaction_x hq hε hw ht x, deriv_smoothBurgersInit]; congr 1; ring

private lemma hasDerivAt_iteratedDeriv_cauchyProfileWeight_comp {q ε wMinus wPlus t : ℝ}
    (hq : 1 / 2 < q) (hε : 0 < ε) (hw : wMinus < wPlus) (ht : 0 ≤ t) (k : ℕ) (x : ℝ) :
    HasDerivAt (fun u ↦ iteratedDeriv k (cauchyProfileWeight q)
        (ε * smoothBurgersCharMap q ε wMinus wPlus t u))
      (iteratedDeriv (k + 1) (cauchyProfileWeight q)
        (ε * smoothBurgersCharMap q ε wMinus wPlus t x) *
        (ε * (1 / (1 + ε * ((wPlus - wMinus) / 2) * cauchyProfileNormConst q * t *
          cauchyProfileWeight q (ε * smoothBurgersCharMap q ε wMinus wPlus t x))))) x := by
  have hx0 : HasDerivAt (smoothBurgersCharMap q ε wMinus wPlus t)
      (1 / (1 + ε * ((wPlus - wMinus) / 2) * cauchyProfileNormConst q * t *
        cauchyProfileWeight q (ε * smoothBurgersCharMap q ε wMinus wPlus t x))) x := by
    have h := hasDerivAt_smoothBurgersCharMap_x hq hε hw ht x
    rw [deriv_smoothBurgersInit] at h; exact h.congr_deriv (by ring)
  have hd : HasDerivAt (iteratedDeriv k (cauchyProfileWeight q))
      (iteratedDeriv (k + 1) (cauchyProfileWeight q)
        (ε * smoothBurgersCharMap q ε wMinus wPlus t x))
      (ε * smoothBurgersCharMap q ε wMinus wPlus t x) := by
    rw [iteratedDeriv_succ]
    exact ((contDiff_cauchyProfileWeight q).differentiable_iteratedDeriv k
      (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top k)) _).hasDerivAt
  exact hd.comp x (hx0.const_mul ε)

private lemma one_add_charJac_pos {q ε wMinus wPlus t : ℝ}
    (hq : 1 / 2 < q) (hε : 0 < ε) (hw : wMinus < wPlus) (ht : 0 ≤ t) (x : ℝ) :
    0 < 1 + ε * ((wPlus - wMinus) / 2) * cauchyProfileNormConst q * t *
      cauchyProfileWeight q (ε * smoothBurgersCharMap q ε wMinus wPlus t x) := by
  have h1 := one_le_one_add_mul_deriv_smoothBurgersInit hq hε hw ht
    (smoothBurgersCharMap q ε wMinus wPlus t x)
  rw [deriv_smoothBurgersInit] at h1; linarith

private lemma deriv_alg_two {C A ε g g1 D : ℝ} (hD : D ≠ 0) (hDeq : D = 1 + A * g) :
    (C * (g1 * (ε * (1 / D))) * D - C * g * (A * (g1 * (ε * (1 / D))))) / D ^ 2 =
      ε * C * g1 / D ^ 3 := by
  have h1 : D - g * A = 1 := by linarith
  field_simp [hD]; rw [h1, mul_one]

private lemma deriv_alg_three {C A ε g1 g2 D : ℝ} (hD : D ≠ 0) :
    (ε * C * (g2 * (ε * (1 / D))) * D ^ 3 -
        ε * C * g1 * (3 * D ^ 2 * (A * (g1 * (ε * (1 / D)))))) / (D ^ 3) ^ 2 =
      ε ^ 2 * C * (g2 / D ^ 4 - 3 * A * g1 ^ 2 / D ^ 5) := by field_simp [hD]

private lemma deriv_alg_four {C A ε g1 g2 g3 D : ℝ} (hD : D ≠ 0) :
    ε ^ 2 * C *
      ((g3 * (ε * (1 / D)) * D ^ 4 -
          g2 * (4 * D ^ 3 * (A * (g1 * (ε * (1 / D)))))) / (D ^ 4) ^ 2 -
        (3 * A * (2 * g1 * (g2 * (ε * (1 / D)))) * D ^ 5 -
          3 * A * g1 ^ 2 * (5 * D ^ 4 * (A * (g1 * (ε * (1 / D)))))) / (D ^ 5) ^ 2) =
      ε ^ 3 * C * (g3 / D ^ 5 - 10 * A * g1 * g2 / D ^ 6 + 15 * A ^ 2 * g1 ^ 3 / D ^ 7) := by
  field_simp [hD]; ring

/-- Exact second spatial derivative formula:
`∂_x^2 w(t, x) = ε^2 * w̃ * K_q * g_q'(y) / D^3`. -/
theorem iteratedDeriv_two_smoothBurgersRarefaction {q ε wMinus wPlus t : ℝ}
    (hq : 1 / 2 < q) (hε : 0 < ε) (hw : wMinus < wPlus) (ht : 0 ≤ t) (x : ℝ) :
    iteratedDeriv 2 (smoothBurgersRarefaction q ε wMinus wPlus t) x =
      ε ^ 2 * ((wPlus - wMinus) / 2) * cauchyProfileNormConst q *
        deriv (cauchyProfileWeight q) (ε * smoothBurgersCharMap q ε wMinus wPlus t x) /
        (1 + ε * ((wPlus - wMinus) / 2) * cauchyProfileNormConst q * t *
          cauchyProfileWeight q (ε * smoothBurgersCharMap q ε wMinus wPlus t x)) ^ 3 := by
  let C := ε * ((wPlus - wMinus) / 2) * cauchyProfileNormConst q
  let A := C * t; let x₀ := smoothBurgersCharMap q ε wMinus wPlus t
  have hfun : deriv (smoothBurgersRarefaction q ε wMinus wPlus t) =
      (fun u ↦ C * cauchyProfileWeight q (ε * x₀ u)) /
      (fun u ↦ 1 + A * cauchyProfileWeight q (ε * x₀ u)) :=
    funext fun u ↦ by simpa [C, A, x₀] using deriv_smoothBurgersRarefaction_eq_weight hq hε hw ht u
  rw [iteratedDeriv_succ, iteratedDeriv_one, hfun]
  have hDpos := one_add_charJac_pos hq hε hw ht x
  have hg := hasDerivAt_iteratedDeriv_cauchyProfileWeight_comp hq hε hw ht 0 x
  simp only [iteratedDeriv_zero, Nat.zero_add, iteratedDeriv_one] at hg
  rw [((hg.const_mul C).div ((hg.const_mul A).const_add 1) hDpos.ne').deriv]
  have hAeq : A = ε * ((wPlus - wMinus) / 2) * cauchyProfileNormConst q * t := rfl
  have hCeq : ε * C = ε ^ 2 * ((wPlus - wMinus) / 2) * cauchyProfileNormConst q := by
    dsimp [C]; ring
  simpa only [hAeq, hCeq, x₀] using deriv_alg_two (C := C) (A := A) (ε := ε)
    (g := cauchyProfileWeight q (ε * x₀ x)) (g1 := deriv (cauchyProfileWeight q) (ε * x₀ x))
    (D := 1 + A * cauchyProfileWeight q (ε * x₀ x)) hDpos.ne' rfl

/-- Exact third spatial derivative formula:
`∂_x^3 w(t, x) = ε^3 * w̃ * K_q * (g_q''(y) / D^4 - 3 * A * (g_q'(y))^2 / D^5)`. -/
theorem iteratedDeriv_three_smoothBurgersRarefaction {q ε wMinus wPlus t : ℝ}
    (hq : 1 / 2 < q) (hε : 0 < ε) (hw : wMinus < wPlus) (ht : 0 ≤ t) (x : ℝ) :
    iteratedDeriv 3 (smoothBurgersRarefaction q ε wMinus wPlus t) x =
      ε ^ 3 * ((wPlus - wMinus) / 2) * cauchyProfileNormConst q *
        (iteratedDeriv 2 (cauchyProfileWeight q) (ε * smoothBurgersCharMap q ε wMinus wPlus t x) /
          (1 + ε * ((wPlus - wMinus) / 2) * cauchyProfileNormConst q * t *
            cauchyProfileWeight q (ε * smoothBurgersCharMap q ε wMinus wPlus t x)) ^ 4 -
          3 * (ε * ((wPlus - wMinus) / 2) * cauchyProfileNormConst q * t) *
            (deriv (cauchyProfileWeight q) (ε * smoothBurgersCharMap q ε wMinus wPlus t x)) ^ 2 /
          (1 + ε * ((wPlus - wMinus) / 2) * cauchyProfileNormConst q * t *
            cauchyProfileWeight q (ε * smoothBurgersCharMap q ε wMinus wPlus t x)) ^ 5) := by
  let C := ε * ((wPlus - wMinus) / 2) * cauchyProfileNormConst q
  let A := C * t; let x₀ := smoothBurgersCharMap q ε wMinus wPlus t
  have hfun : iteratedDeriv 2 (smoothBurgersRarefaction q ε wMinus wPlus t) =
      (fun u ↦ ε * C * deriv (cauchyProfileWeight q) (ε * x₀ u)) /
      ((fun u ↦ 1 + A * cauchyProfileWeight q (ε * x₀ u)) ^ 3) := funext fun u ↦ by
    rw [iteratedDeriv_two_smoothBurgersRarefaction hq hε hw ht u]; dsimp [C, A, x₀]; ring
  rw [iteratedDeriv_succ, hfun]
  have hDpos := one_add_charJac_pos hq hε hw ht x
  have hg := hasDerivAt_iteratedDeriv_cauchyProfileWeight_comp hq hε hw ht 0 x
  have hg' := hasDerivAt_iteratedDeriv_cauchyProfileWeight_comp hq hε hw ht 1 x
  simp only [iteratedDeriv_zero, Nat.zero_add, iteratedDeriv_one] at hg hg'
  rw [((hg'.const_mul (ε * C)).div (((hg.const_mul A).const_add 1).pow 3)
    (pow_ne_zero 3 hDpos.ne')).deriv]
  have hAeq : A = ε * ((wPlus - wMinus) / 2) * cauchyProfileNormConst q * t := rfl
  have hCeq : ε ^ 2 * C = ε ^ 3 * ((wPlus - wMinus) / 2) * cauchyProfileNormConst q := by
    dsimp [C]; ring
  simpa only [hAeq, hCeq, x₀, Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub] using
    deriv_alg_three (C := C) (A := A) (ε := ε)
      (g1 := deriv (cauchyProfileWeight q) (ε * x₀ x))
      (g2 := iteratedDeriv 2 (cauchyProfileWeight q) (ε * x₀ x))
      (D := 1 + A * cauchyProfileWeight q (ε * x₀ x)) hDpos.ne'

/-- Exact fourth spatial derivative formula:
`∂_x^4 w(t, x) = ε^4 * w̃ * K_q * (g_q'''/D^5 - 10*A*g_q'*g_q''/D^6 + 15*A^2*(g_q')^3/D^7)`. -/
theorem iteratedDeriv_four_smoothBurgersRarefaction {q ε wMinus wPlus t : ℝ}
    (hq : 1 / 2 < q) (hε : 0 < ε) (hw : wMinus < wPlus) (ht : 0 ≤ t) (x : ℝ) :
    iteratedDeriv 4 (smoothBurgersRarefaction q ε wMinus wPlus t) x =
      ε ^ 4 * ((wPlus - wMinus) / 2) * cauchyProfileNormConst q *
        (iteratedDeriv 3 (cauchyProfileWeight q) (ε * smoothBurgersCharMap q ε wMinus wPlus t x) /
          (1 + ε * ((wPlus - wMinus) / 2) * cauchyProfileNormConst q * t *
            cauchyProfileWeight q (ε * smoothBurgersCharMap q ε wMinus wPlus t x)) ^ 5 -
          10 * (ε * ((wPlus - wMinus) / 2) * cauchyProfileNormConst q * t) *
            deriv (cauchyProfileWeight q) (ε * smoothBurgersCharMap q ε wMinus wPlus t x) *
            iteratedDeriv 2 (cauchyProfileWeight q)
              (ε * smoothBurgersCharMap q ε wMinus wPlus t x) /
          (1 + ε * ((wPlus - wMinus) / 2) * cauchyProfileNormConst q * t *
            cauchyProfileWeight q (ε * smoothBurgersCharMap q ε wMinus wPlus t x)) ^ 6 +
          15 * (ε * ((wPlus - wMinus) / 2) * cauchyProfileNormConst q * t) ^ 2 *
            (deriv (cauchyProfileWeight q) (ε * smoothBurgersCharMap q ε wMinus wPlus t x)) ^ 3 /
          (1 + ε * ((wPlus - wMinus) / 2) * cauchyProfileNormConst q * t *
            cauchyProfileWeight q (ε * smoothBurgersCharMap q ε wMinus wPlus t x)) ^ 7) := by
  let C := ε * ((wPlus - wMinus) / 2) * cauchyProfileNormConst q
  let A := C * t; let x₀ := smoothBurgersCharMap q ε wMinus wPlus t
  have hfun : iteratedDeriv 3 (smoothBurgersRarefaction q ε wMinus wPlus t) =
      fun u ↦ ε ^ 2 * C *
        (((fun u ↦ iteratedDeriv 2 (cauchyProfileWeight q) (ε * x₀ u)) /
            ((fun u ↦ 1 + A * cauchyProfileWeight q (ε * x₀ u)) ^ 4)) -
          ((fun u ↦ 3 * A * ((fun v ↦ deriv (cauchyProfileWeight q) (ε * x₀ v)) ^ 2) u) /
            ((fun u ↦ 1 + A * cauchyProfileWeight q (ε * x₀ u)) ^ 5))) u := funext fun u ↦ by
    rw [iteratedDeriv_three_smoothBurgersRarefaction hq hε hw ht u]; dsimp [C, A, x₀]; ring
  rw [iteratedDeriv_succ, hfun]
  have hDpos := one_add_charJac_pos hq hε hw ht x
  have hg := hasDerivAt_iteratedDeriv_cauchyProfileWeight_comp hq hε hw ht 0 x
  have hg1 := hasDerivAt_iteratedDeriv_cauchyProfileWeight_comp hq hε hw ht 1 x
  have hg2 := hasDerivAt_iteratedDeriv_cauchyProfileWeight_comp hq hε hw ht 2 x
  simp only [iteratedDeriv_zero, Nat.zero_add, iteratedDeriv_one] at hg hg1
  have hD := (hg.const_mul A).const_add (1 : ℝ)
  have hT1 := hg2.div (hD.pow 4) (pow_ne_zero 4 hDpos.ne')
  have hT2 := ((hg1.pow 2).const_mul (3 * A)).div (hD.pow 5) (pow_ne_zero 5 hDpos.ne')
  rw [((hT1.sub hT2).const_mul (ε ^ 2 * C)).deriv]
  have hAeq : A = ε * ((wPlus - wMinus) / 2) * cauchyProfileNormConst q * t := rfl
  have hCeq : ε ^ 3 * C = ε ^ 4 * ((wPlus - wMinus) / 2) * cauchyProfileNormConst q := by
    dsimp [C]; ring
  simpa only [hAeq, hCeq, x₀, Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one] using
    deriv_alg_four (C := C) (A := A) (ε := ε)
      (g1 := deriv (cauchyProfileWeight q) (ε * x₀ x))
      (g2 := iteratedDeriv 2 (cauchyProfileWeight q) (ε * x₀ x))
      (g3 := iteratedDeriv 3 (cauchyProfileWeight q) (ε * x₀ x))
      (D := 1 + A * cauchyProfileWeight q (ε * x₀ x)) hDpos.ne'

/-! ### 5. Uniqueness of classical solutions along characteristics -/

private lemma eq_of_continuousOn_Icc_hasDerivAt_zero {f : ℝ → ℝ} {a b : ℝ}
    (hf_cont : ContinuousOn f (Icc a b)) (hf_deriv : ∀ s ∈ Ioo a b, HasDerivAt f 0 s)
    {s : ℝ} (hs : s ∈ Icc a b) : f s = f a := by
  rcases eq_or_lt_of_le hs.1 with rfl | hlt
  · rfl
  obtain ⟨_, _, hslope⟩ := exists_hasDerivAt_eq_slope f (fun _ ↦ 0) hlt
    (hf_cont.mono (Icc_subset_Icc_right hs.2))
    (fun r hr ↦ hf_deriv r ⟨hr.1, lt_of_lt_of_le hr.2 hs.2⟩)
  have h0 : (f s - f a) / (s - a) = 0 := hslope.symm
  rw [div_eq_zero_iff] at h0; linarith [h0.resolve_right (sub_ne_zero.mpr hlt.ne')]

/-- Along any differentiable characteristic curve `γ` with `γ'(s) = u(s, γ(s))` on `[0, t]`, any
classical solution of `∂_t u + u ∂_x u = 0` matching `w₀` at `t = 0` equals
`smoothBurgersRarefaction` at `(t, γ(t))`. -/
theorem smoothBurgersRarefaction_unique_along_char {q ε wMinus wPlus : ℝ}
    (hq : 1 / 2 < q) (hε : 0 < ε) (hw : wMinus < wPlus)
    {u : ℝ × ℝ → ℝ} {γ : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hu_cont : ContinuousOn u (Ici (0 : ℝ) ×ˢ univ))
    (hu_diff : ∀ s ∈ Ioo 0 t, DifferentiableAt ℝ u (s, γ s))
    (hu_pde : ∀ s ∈ Ioo 0 t,
      deriv (fun r ↦ u (r, γ s)) s + u (s, γ s) * deriv (fun y ↦ u (s, y)) (γ s) = 0)
    (hu_init : ∀ x : ℝ, u (0, x) = smoothBurgersInit q ε wMinus wPlus x)
    (hγ_cont : ContinuousOn γ (Icc 0 t))
    (hγ_deriv : ∀ s ∈ Ioo 0 t, HasDerivAt γ (u (s, γ s)) s) :
    u (t, γ t) = smoothBurgersRarefaction q ε wMinus wPlus t (γ t) := by
  rcases eq_or_lt_of_le ht with rfl | _
  · rw [hu_init, smoothBurgersRarefaction_zero hq hε hw (γ 0)]
  let φ : ℝ → ℝ := fun s ↦ u (s, γ s)
  have hφ_const : ∀ s ∈ Icc 0 t, φ s = φ 0 := fun s hs ↦
    eq_of_continuousOn_Icc_hasDerivAt_zero
      (hu_cont.comp (continuousOn_id.prodMk hγ_cont) (fun _ hr ↦ ⟨hr.1, trivial⟩))
      (fun r hr ↦ by
        have hdu := (hu_diff r hr).hasFDerivAt
        have hcomp := hdu.comp_hasDerivAt r ((hasDerivAt_id r).prodMk (hγ_deriv r hr))
        have hdt : HasDerivAt (fun s ↦ u (s, γ r)) (fderiv ℝ u (r, γ r) (1, 0)) r :=
          hdu.comp_hasDerivAt r ((hasDerivAt_id r).prodMk (hasDerivAt_const r (γ r)))
        have hdx : HasDerivAt (fun y ↦ u (r, y)) (fderiv ℝ u (r, γ r) (0, 1)) (γ r) :=
          hdu.comp_hasDerivAt (γ r) ((hasDerivAt_const (γ r) r).prodMk (hasDerivAt_id (γ r)))
        have hlin : fderiv ℝ u (r, γ r) (1, u (r, γ r)) =
            fderiv ℝ u (r, γ r) (1, 0) + u (r, γ r) * fderiv ℝ u (r, γ r) (0, 1) := by
          rw [show ((1 : ℝ), u (r, γ r)) = (1, 0) + u (r, γ r) • (0, 1) by ext <;> simp,
            map_add, map_smul, smul_eq_mul]
        rwa [hlin, ← hdt.deriv, ← hdx.deriv, hu_pde r hr] at hcomp) hs
  have hγ_line : γ t = γ 0 + φ 0 * t := by
    have hψ_eq := eq_of_continuousOn_Icc_hasDerivAt_zero
      (hγ_cont.sub (continuousOn_const.mul continuousOn_id))
      (fun r hr ↦ ((hγ_deriv r hr).sub ((hasDerivAt_id r).const_mul (φ 0))).congr_deriv
        (by rw [show u (r, γ r) = φ 0 from hφ_const r ⟨hr.1.le, hr.2.le⟩]; ring))
      (right_mem_Icc.mpr ht)
    dsimp at hψ_eq; linarith
  have hfoot : γ 0 + smoothBurgersInit q ε wMinus wPlus (γ 0) * t = γ t := by
    rw [show smoothBurgersInit q ε wMinus wPlus (γ 0) = φ 0 from (hu_init (γ 0)).symm, ← hγ_line]
  calc u (t, γ t) = φ 0 := hφ_const t (right_mem_Icc.mpr ht)
    _ = smoothBurgersInit q ε wMinus wPlus (γ 0) := hu_init (γ 0)
    _ = smoothBurgersRarefaction q ε wMinus wPlus t (γ t) := by
        rw [smoothBurgersRarefaction_def, smoothBurgersCharMap_unique hq hε hw ht hfoot]

/-- Uniqueness of classical bounded $C^1$ solutions to $\partial_t u + u\,\partial_x u = 0$ on
$[0, \infty) \times \mathbb{R}$ matching `smoothBurgersInit` at $t = 0$. -/
theorem smoothBurgersRarefaction_unique_classical {q ε wMinus wPlus : ℝ}
    (hq : 1 / 2 < q) (hε : 0 < ε) (hw : wMinus < wPlus)
    {u : ℝ × ℝ → ℝ} {M : ℝ}
    (hu_cont : ContinuousOn u (Ici (0 : ℝ) ×ˢ univ))
    (hu_diff : ∀ p : ℝ × ℝ, 0 < p.1 → DifferentiableAt ℝ u p)
    (hu_bdd : ∀ t x : ℝ, 0 ≤ t → |u (t, x)| ≤ M)
    (hu_pde : ∀ t x : ℝ, 0 < t →
      deriv (fun s ↦ u (s, x)) t + u (t, x) * deriv (fun y ↦ u (t, y)) x = 0)
    (hu_init : ∀ x : ℝ, u (0, x) = smoothBurgersInit q ε wMinus wPlus x)
    {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    u (t, x) = smoothBurgersRarefaction q ε wMinus wPlus t x := by
  rcases eq_or_lt_of_le ht with rfl | htpos
  · rw [hu_init, smoothBurgersRarefaction_zero hq hε hw x]
  let w : ℝ × ℝ → ℝ := fun p ↦ smoothBurgersRarefaction q ε wMinus wPlus p.1 p.2
  have hw_cont : ContinuousOn w (Ici (0 : ℝ) ×ˢ univ) :=
    (contDiffOn_smoothBurgersRarefaction_joint hq hε hw).continuousOn
  have hw_diff : ∀ p : ℝ × ℝ, 0 < p.1 → DifferentiableAt ℝ w p := fun p hp ↦
    ((contDiffOn_smoothBurgersRarefaction_joint hq hε hw).contDiffAt
      (Filter.mem_of_superset ((isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨hp, trivial⟩)
        fun _ hr ↦ ⟨le_of_lt hr.1, trivial⟩)).differentiableAt (by simp)
  let c : ℝ := max M 0 + 1
  have hc_pos : 0 < c := by positivity
  suffices hle : ∀ sgn : ℝ, (sgn = 1 ∨ sgn = -1) → sgn * (u (t, x) - w (t, x)) ≤ 0 by
    have h1 := hle 1 (Or.inl rfl); have h2 := hle (-1) (Or.inr rfl); dsimp [w] at h1 h2; linarith
  intro sgn _; by_contra hpos; push Not at hpos
  let K : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ p.1 ≤ t ∧ |p.2 - x| ≤ c * (t - p.1)}
  have hK_cpt : IsCompact K := by
    have hsub : K ⊆ Icc (0 : ℝ) t ×ˢ Icc (x - c * t) (x + c * t) := fun p ⟨h1, h2, h3⟩ ↦ by
      have := abs_le.mp h3; exact ⟨⟨h1, h2⟩, by nlinarith, by nlinarith⟩
    refine (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset ?_ hsub
    rw [show K = {p : ℝ × ℝ | 0 ≤ p.1} ∩ ({p : ℝ × ℝ | p.1 ≤ t} ∩
      {p : ℝ × ℝ | |p.2 - x| ≤ c * (t - p.1)}) by ext; simp [K]]
    exact (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_fst continuous_const).inter
        (isClosed_le (continuous_snd.sub continuous_const).abs
          (continuous_const.mul (continuous_const.sub continuous_fst))))
  let Φ : ℝ × ℝ → ℝ := fun p ↦ Real.exp (-p.1) * (sgn * (u p - w p))
  have hK_sub : K ⊆ Ici (0 : ℝ) ×ˢ univ := fun _ hp ↦ ⟨hp.1, trivial⟩
  have hΦ_cont : ContinuousOn Φ K :=
    (Real.continuous_exp.comp (continuous_neg.comp continuous_fst)).continuousOn.mul
      (continuousOn_const.mul ((hu_cont.mono hK_sub).sub (hw_cont.mono hK_sub)))
  have htx_mem : (t, x) ∈ K := ⟨htpos.le, le_rfl, by simp⟩
  obtain ⟨p, hpK, hpmax⟩ := hK_cpt.exists_isMaxOn ⟨(t, x), htx_mem⟩ hΦ_cont
  have hval_pos : 0 < sgn * (u p - w p) := pos_of_mul_pos_right
    (lt_of_lt_of_le (mul_pos (Real.exp_pos _) hpos) (hpmax htx_mem)) (Real.exp_pos _).le
  have hp1_pos : 0 < p.1 := lt_of_le_of_ne hpK.1 fun h0 ↦ by
    rcases p with ⟨p1, p2⟩; dsimp at h0; subst h0; dsimp [w] at hval_pos
    rw [hu_init p2, smoothBurgersRarefaction_zero hq hε hw p2, sub_self, mul_zero] at hval_pos
    exact lt_irrefl 0 hval_pos
  let v : ℝ × ℝ → ℝ := fun r ↦ sgn * (u r - w r)
  have hΦ_diff : DifferentiableAt ℝ Φ p :=
    (Real.differentiableAt_exp.comp p differentiableAt_fst.neg).mul
      (((hu_diff p hp1_pos).sub (hw_diff p hp1_pos)).const_mul sgn)
  have hp1 : HasDerivAt (fun s : ℝ ↦ (s, p.2)) (1, 0) p.1 :=
    (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
  have hp2 : HasDerivAt (fun y : ℝ ↦ (p.1, y)) (0, 1) p.2 :=
    (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
  have hv_t : HasDerivAt (fun s ↦ v (s, p.2))
      (sgn * (deriv (fun s ↦ u (s, p.2)) p.1 - deriv (fun s ↦ w (s, p.2)) p.1)) p.1 :=
    ((((hu_diff p hp1_pos).hasFDerivAt.comp_hasDerivAt p.1 hp1).differentiableAt.hasDerivAt).sub
      (hasDerivAt_smoothBurgersRarefaction_t hq hε hw hp1_pos p.2).differentiableAt.hasDerivAt
      ).const_mul sgn
  have hv_x : HasDerivAt (fun y ↦ v (p.1, y))
      (sgn * (deriv (fun y ↦ u (p.1, y)) p.2 - deriv (fun y ↦ w (p.1, y)) p.2)) p.2 :=
    ((((hu_diff p hp1_pos).hasFDerivAt.comp_hasDerivAt p.2 hp2).differentiableAt.hasDerivAt).sub
      (hasDerivAt_smoothBurgersRarefaction_x hq hε hw hp1_pos.le p.2).differentiableAt.hasDerivAt
      ).const_mul sgn
  let vt := deriv (fun s ↦ v (s, p.2)) p.1; let vx := deriv (fun y ↦ v (p.1, y)) p.2
  have hv_pde : vt + u p * vx +
      deriv (smoothBurgersRarefaction q ε wMinus wPlus p.1) p.2 * v p = 0 := by
    have h1 := hu_pde p.1 p.2 hp1_pos; have h2 := smoothBurgersRarefaction_pde hq hε hw hp1_pos p.2
    have hvt := hv_t.deriv; have hvx := hv_x.deriv; dsimp [vt, vx, v, w] at hvt hvx ⊢
    rw [hvt, hvx, show deriv (fun s ↦ smoothBurgersRarefaction q ε wMinus wPlus s p.2) p.1 =
      -(smoothBurgersRarefaction q ε wMinus wPlus p.1 p.2 *
        deriv (smoothBurgersRarefaction q ε wMinus wPlus p.1) p.2) by linarith,
      show deriv (fun s ↦ u (s, p.2)) p.1 = -(u p * deriv (fun y ↦ u (p.1, y)) p.2) by linarith]
    ring
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-p.1)) p.1 :=
    ((Real.hasDerivAt_exp (-p.1)).comp p.1 (hasDerivAt_id p.1).neg).congr_deriv (by ring)
  have hΦ1 : HasDerivAt (fun s ↦ Φ (s, p.2)) (Real.exp (-p.1) * (vt - v p)) p.1 :=
    (hexp.mul (hv_t.congr_deriv hv_t.deriv.symm)).congr_deriv (by ring)
  have hdt' : fderiv ℝ Φ p (1, 0) = Real.exp (-p.1) * (vt - v p) := by
    have hc := hΦ_diff.hasFDerivAt.comp_hasDerivAt p.1 hp1; exact hc.unique hΦ1
  have hdx' : fderiv ℝ Φ p (0, 1) = Real.exp (-p.1) * vx := by
    have hc := hΦ_diff.hasFDerivAt.comp_hasDerivAt p.2 hp2
    exact hc.unique ((hv_x.congr_deriv hv_x.deriv.symm).const_mul (Real.exp (-p.1)))
  let m := u p
  have hcomp : HasDerivAt (fun r : ℝ ↦ Φ (p.1 - r, p.2 - m * r))
      (fderiv ℝ Φ p (-1, -m)) (0 : ℝ) := by
    have h0 : (p.1 - (0 : ℝ), p.2 - m * 0) = p := by ext <;> simp
    have hray : HasDerivAt (fun r : ℝ ↦ (p.1 - r, p.2 - m * r)) (-1, -m) (0 : ℝ) :=
      (((hasDerivAt_id (0 : ℝ)).neg.const_add p.1).congr_of_eventuallyEq
        (Eventually.of_forall fun r ↦ by dsimp; ring)).prodMk
      ((((hasDerivAt_id (0 : ℝ)).const_mul (-m)).const_add p.2).congr_of_eventuallyEq
        (Eventually.of_forall fun r ↦ by dsimp; ring) |>.congr_deriv (by ring))
    exact (show HasFDerivAt Φ (fderiv ℝ Φ p) (p.1 - (0 : ℝ), p.2 - m * 0) by
      rw [h0]; exact hΦ_diff.hasFDerivAt).comp_hasDerivAt (0 : ℝ) hray
  have hle0 : fderiv ℝ Φ p (-1, -m) ≤ 0 := by
    by_contra hgt; push Not at hgt
    have htend : Tendsto (fun r : ℝ ↦ r⁻¹ * (Φ (p.1 - r, p.2 - m * r) - Φ p)) (𝓝[>] 0)
        (𝓝 (fderiv ℝ Φ p (-1, -m))) := by
      simpa [smul_eq_mul] using hcomp.tendsto_slope_zero_right
    have hmax : ∀ᶠ r in 𝓝[>] (0 : ℝ), Φ (p.1 - r, p.2 - m * r) ≤ Φ p := by
      filter_upwards [Ioo_mem_nhdsGT hp1_pos] with r ⟨hr0, hr1⟩
      have hub : |m| ≤ c :=
        ((hu_bdd p.1 p.2 hpK.1).trans (le_max_left M 0)).trans (by dsimp [c]; linarith)
      exact hpmax ⟨by linarith, by linarith [hpK.2.1], by
        calc |p.2 - m * r - x| = |(p.2 - x) - m * r| := by ring_nf
          _ ≤ |p.2 - x| + |m| * r := by
              simpa [abs_mul, abs_of_nonneg hr0.le] using abs_sub (p.2 - x) (m * r)
          _ ≤ c * (t - (p.1 - r)) := by nlinarith [hpK.2.2]⟩
    obtain ⟨r, hr_pos, hr_le, hr_gt⟩ :=
      ((htend.eventually (Ioi_mem_nhds hgt)).and (hmax.and self_mem_nhdsWithin)).exists
    have hneg := mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hr_gt.le) (sub_nonpos.mpr hr_le)
    linarith
  have hexp_eq : fderiv ℝ Φ p (-1, -m) = -(Real.exp (-p.1) * (vt - v p + m * vx)) := by
    rw [show ((-1 : ℝ), -m) = (-1 : ℝ) • (1, 0) + (-m) • (0, 1) by ext <;> simp,
      map_add, map_smul, map_smul, hdt', hdx', smul_eq_mul, smul_eq_mul]; ring
  rw [hexp_eq, neg_nonpos] at hle0
  have hinner := nonneg_of_mul_nonneg_right hle0 (Real.exp_pos (-p.1))
  have hprod_pos := mul_pos (deriv_smoothBurgersRarefaction_x_pos hq hε hw hpK.1 p.2) hval_pos
  linarith

/-! ### 6. Non-vacuity and concrete witnesses -/

/-- Concrete witness showing that the centered rarefaction wave takes an intermediate fan value. -/
theorem exists_centeredBurgersRarefaction_strict_between :
    ∃ (wMinus wPlus t x : ℝ), wMinus < wPlus ∧ 0 < t ∧
      wMinus < centeredBurgersRarefaction wMinus wPlus t x ∧
      centeredBurgersRarefaction wMinus wPlus t x < wPlus := by
  refine ⟨0, 2, 1, 1, by norm_num, by norm_num, ?_, ?_⟩ <;>
    rw [centeredBurgersRarefaction_of_mem (by norm_num) (by norm_num)] <;> norm_num

/-- Concrete witness showing that `smoothBurgersRarefaction` is a nontrivial classical solution. -/
theorem exists_smoothBurgersRarefaction_nontrivial :
    ∃ (q ε wMinus wPlus t x : ℝ),
      1 / 2 < q ∧ 0 < ε ∧ wMinus < wPlus ∧ 0 < t ∧
      wMinus < smoothBurgersRarefaction q ε wMinus wPlus t x ∧
      smoothBurgersRarefaction q ε wMinus wPlus t x < wPlus ∧
      0 < deriv (smoothBurgersRarefaction q ε wMinus wPlus t) x :=
  ⟨1, 1, -1, 1, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num,
    (smoothBurgersRarefaction_mem_Ioo (by norm_num) (by norm_num) (by norm_num) 0).1,
    (smoothBurgersRarefaction_mem_Ioo (by norm_num) (by norm_num) (by norm_num) 0).2,
    deriv_smoothBurgersRarefaction_x_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num) 0⟩

end

end PaperLib.PDE
