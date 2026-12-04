module

public import PaperLib.Analysis.CylinderFunction.Hankel
public import PaperLib.Analysis.SpecialFunctions.ComplexBesselK

import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Upper-Half-Plane Macdonald Connection and Exponential Decay for Hankel Functions

This module develops the upper-half-plane Macdonald connection formulas and uniform exponential
decay estimates linking `Complex.hankelH1` on `{z : ℂ | 0 < z.im}` with `Complex.besselK` on
`{w : ℂ | 0 < w.re}` and `Real.besselK` on `(0, ∞)`:

1. **Upper-half-plane domain embeddings and Macdonald connection**:
   `Complex.upperHalfPlane_subset_slitPlane`, `Complex.neg_I_mul_mem_rightHalfPlane`, the rotated
   modified Bessel identity `I_ν(-i z) = exp(-i π ν / 2) J_ν(z)` (`Complex.besselI_neg_I_mul`),
   and the reciprocal connection formulas `Complex.hankelH1_eq_besselK` and
   `Complex.besselK_neg_I_mul_eq_hankelH1` valid for all real orders `ν : ℝ` and `0 < z.im`
   (extended across integer orders by dominated convergence on Schläfli's integral).
2. **Exponential decay bounds**: horizontal-strip exponential decay `Real.besselK_le_exp_neg_mul`,
   `Complex.norm_besselK_le_exp_neg_re`, `Complex.norm_hankelH1_le_besselK_im`,
   `Complex.norm_hankelH1_le_exp_neg_im`, and `Complex.exists_norm_hankelH1_le_exp_neg_im` on
   `{z : ℂ | y₀ ≤ z.im}` for any `0 < y₀`.
3. **Holomorphy and imaginary-axis evaluations**: `Complex.analyticOnNhd_hankelH1_upperHalfPlane`,
   `Complex.hankelH1_I_mul_pos`, `Complex.hankelH1_I_mul_ne_zero`,
   `Complex.hankelH1_zero_I_mul_pos`, and `Complex.hankelH1_zero_I_ne_zero`.

## Main declarations

* `Complex.upperHalfPlane_subset_slitPlane`, `Complex.neg_I_mul_mem_rightHalfPlane`,
  `Complex.besselI_neg_I_mul`, `Complex.hankelH1_eq_besselK`,
  `Complex.besselK_neg_I_mul_eq_hankelH1`.
* `Real.besselK_le_exp_neg_mul`, `Complex.norm_besselK_le_exp_neg_re`,
  `Complex.norm_hankelH1_le_besselK_im`, `Complex.norm_hankelH1_le_exp_neg_im`,
  `Complex.exists_norm_hankelH1_le_exp_neg_im`.
* `Complex.analyticOnNhd_hankelH1_upperHalfPlane`, `Complex.hankelH1_I_mul_pos`,
  `Complex.hankelH1_I_mul_ne_zero`, `Complex.hankelH1_zero_I_mul_pos`,
  `Complex.hankelH1_zero_I_ne_zero`.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace Complex

/-! ### Upper-half-plane domain embeddings and Macdonald connection -/

/-- The open upper half-plane `{z : ℂ | 0 < z.im}` is contained in `Complex.slitPlane`. -/
theorem upperHalfPlane_subset_slitPlane : {z : ℂ | 0 < z.im} ⊆ slitPlane :=
  fun _ hz ↦ mem_slitPlane_iff.mpr (Or.inr hz.ne')

/-- Multiplication by `-I` maps the open upper half-plane `{z : ℂ | 0 < z.im}` into the open
right half-plane `{w : ℂ | 0 < w.re}`. -/
theorem neg_I_mul_mem_rightHalfPlane {z : ℂ} (hz : 0 < z.im) : 0 < (-I * z).re := by
  simpa using hz

/-- Rotated modified Bessel identity `I_ν(-i z) = exp(-i π ν / 2) J_ν(z)` for all `ν : ℂ` and
`z : ℂ` with `0 < z.im`. -/
theorem besselI_neg_I_mul (ν : ℂ) {z : ℂ} (hz : 0 < z.im) :
    besselI ν (-I * z) = exp (-I * (Real.pi / 2) * ν) * besselJ ν z := by
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz
  have hz2 : z / 2 ≠ 0 := div_ne_zero hz0 two_ne_zero
  have hnI : (-I : ℂ) ≠ 0 := neg_ne_zero.mpr I_ne_zero
  have harg_nonneg : 0 ≤ arg (z / 2) := arg_nonneg_iff.mpr (by simp; linarith)
  have harg_ne : arg (z / 2) ≠ 0 :=
    fun h ↦ hz.ne' (by simpa using (arg_eq_zero_iff.mp h).2)
  have harg_pos : 0 < arg (z / 2) := harg_nonneg.lt_of_ne' harg_ne
  have harg_lt : arg (z / 2) < Real.pi := arg_lt_pi_iff.mpr (Or.inr (by simp [hz.ne']))
  have harg_mem : arg (-I) + arg (z / 2) ∈ Ioc (-Real.pi) Real.pi := by
    rw [arg_neg_I]
    exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hlog : log ((-I * z) / 2) = -(Real.pi / 2) * I + log (z / 2) := by
    rw [show (-I * z) / 2 = -I * (z / 2) by ring, log_mul hnI hz2 harg_mem, log_neg_I]
  have hpow : ((-I * z) / 2) ^ ν = exp (-I * (Real.pi / 2) * ν) * (z / 2) ^ ν := by
    rw [cpow_def_of_ne_zero (div_ne_zero (mul_ne_zero hnI hz0) two_ne_zero),
      cpow_def_of_ne_zero hz2, hlog, ← exp_add]
    congr 1
    ring
  have hsq : ((-I * z) / 2) ^ 2 = -(z / 2) ^ 2 := by
    ring_nf
    rw [I_sq]
    ring
  rw [besselI_def, besselJ_def, hpow, hsq, mul_assoc]

private lemma hankelH1_eq_besselK_of_sin_ne_zero {ν : ℝ}
    (hsin : Real.sin (Real.pi * ν) ≠ 0) {z : ℂ} (hz : 0 < z.im) :
    hankelH1 (ν : ℂ) z =
      -(2 * I / Real.pi) * exp (-I * (Real.pi / 2) * (ν : ℂ)) * besselK ν (-I * z) := by
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz
  have hsinC : sin ((Real.pi : ℂ) * (ν : ℂ)) ≠ 0 := by
    rw [← ofReal_mul, ← ofReal_sin]
    exact ofReal_ne_zero.mpr hsin
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [hankelH1_eq_of_sin_ne_zero hz0 hsinC,
    besselK_eq_pi_div_two_mul_sin hsin (neg_I_mul_mem_rightHalfPlane hz),
    show -(ν : ℂ) = ((-ν : ℝ) : ℂ) by push_cast; ring,
    besselI_neg_I_mul ((-ν : ℝ) : ℂ) hz, besselI_neg_I_mul (ν : ℂ) hz]
  set ePos : ℂ := exp (I * ((Real.pi : ℂ) / 2) * (ν : ℂ))
  set eNeg : ℂ := exp (-I * ((Real.pi : ℂ) / 2) * (ν : ℂ))
  have he_neg : exp (-I * ((Real.pi : ℂ) / 2) * ((-ν : ℝ) : ℂ)) = ePos := by
    simp only [ePos]
    congr 1
    push_cast
    ring
  have he1 : eNeg * ePos = 1 := by
    simp only [eNeg, ePos, ← exp_add]
    rw [show -I * ((Real.pi : ℂ) / 2) * (ν : ℂ) + I * ((Real.pi : ℂ) / 2) * (ν : ℂ) = 0 by ring,
      exp_zero]
  have he2 : eNeg * eNeg = exp (-I * (Real.pi : ℂ) * (ν : ℂ)) := by
    simp only [eNeg, ← exp_add]
    congr 1
    ring
  rw [he_neg, show ((-ν : ℝ) : ℂ) = -(ν : ℂ) by push_cast; ring]
  change (besselJ (-(ν : ℂ)) z - exp (-I * (Real.pi : ℂ) * (ν : ℂ)) * besselJ (ν : ℂ) z) /
      (I * sin ((Real.pi : ℂ) * (ν : ℂ))) =
    -(2 * I / (Real.pi : ℂ)) * eNeg *
      ((Real.pi : ℂ) / (2 * sin ((Real.pi : ℂ) * (ν : ℂ))) *
        (ePos * besselJ (-(ν : ℂ)) z - eNeg * besselJ (ν : ℂ) z))
  have hmul_exp :
      eNeg * (ePos * besselJ (-(ν : ℂ)) z - eNeg * besselJ (ν : ℂ) z) =
        besselJ (-(ν : ℂ)) z - exp (-I * (Real.pi : ℂ) * (ν : ℂ)) * besselJ (ν : ℂ) z := by
    rw [mul_sub, ← mul_assoc, ← mul_assoc, he1, one_mul, he2]
  have hcoeff :
      (1 : ℂ) / (I * sin ((Real.pi : ℂ) * (ν : ℂ))) =
        -(2 * I / (Real.pi : ℂ)) * ((Real.pi : ℂ) / (2 * sin ((Real.pi : ℂ) * (ν : ℂ)))) := by
    field_simp [hsinC, hpi, I_ne_zero]
    rw [I_sq]
    ring
  rw [← hmul_exp, div_eq_mul_inv, ← one_div, hcoeff]
  ring

private lemma cosh_le_cosh_of_abs_le {a b : ℝ} (hab : |a| ≤ b) :
    Real.cosh a ≤ Real.cosh b := by
  rw [← Real.cosh_abs a]
  have ha : 0 ≤ |a| := abs_nonneg a
  have hdiff : Real.cosh b - Real.cosh |a| =
      (Real.exp b - Real.exp |a|) * (1 - Real.exp (-(|a| + b))) / 2 := by
    have he1 : Real.exp b * Real.exp (-(|a| + b)) = Real.exp (-|a|) := by
      rw [← Real.exp_add]; congr 1; ring
    have he2 : Real.exp |a| * Real.exp (-(|a| + b)) = Real.exp (-b) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [Real.cosh_eq, Real.cosh_eq, sub_mul, mul_sub, mul_one, mul_sub, mul_one, he1, he2]
    ring
  have h1 : 0 ≤ Real.exp b - Real.exp |a| := sub_nonneg.mpr (Real.exp_le_exp.mpr hab)
  have h2 : 0 ≤ 1 - Real.exp (-(|a| + b)) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
  linarith [mul_nonneg h1 h2]

/-- **Upper-half-plane Macdonald connection formula**: for every real order `ν : ℝ` and every
`z : ℂ` with `0 < z.im`,
`H_ν^{(1)}(z) = -(2 i / π) exp(-i π ν / 2) K_ν(-i z)`. -/
theorem hankelH1_eq_besselK {ν : ℝ} {z : ℂ} (hz : 0 < z.im) :
    hankelH1 (ν : ℂ) z =
      -(2 * I / Real.pi) * exp (-I * (Real.pi / 2) * (ν : ℂ)) * besselK ν (-I * z) := by
  by_cases hsin : Real.sin (Real.pi * ν) = 0
  · let u : ℕ → ℝ := fun n ↦ ν + 1 / ((n : ℝ) + 2)
    have hu_sin : ∀ n : ℕ, Real.sin (Real.pi * u n) ≠ 0 := fun n ↦ by
      have hpi_lt : Real.pi / ((n : ℝ) + 2) < Real.pi := div_lt_self Real.pi_pos (by linarith)
      have hsin_pos : 0 < Real.sin (Real.pi / ((n : ℝ) + 2)) :=
        Real.sin_pos_of_pos_of_lt_pi (by positivity) hpi_lt
      have hcos_ne : Real.cos (Real.pi * ν) ≠ 0 := by
        intro hcos
        have h1 := Real.sin_sq_add_cos_sq (Real.pi * ν)
        rw [hsin, hcos] at h1
        norm_num at h1
      rw [show Real.pi * u n = Real.pi * ν + Real.pi / ((n : ℝ) + 2) by dsimp [u]; ring,
        Real.sin_add, hsin, zero_mul, zero_add]
      exact mul_ne_zero hcos_ne hsin_pos.ne'
    have hu_lim : Tendsto u atTop (𝓝 ν) := by
      have ht : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 (0 : ℝ)) :=
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ).comp
          (tendsto_add_atTop_nat 1)).congr fun n ↦ by
            dsimp only [Function.comp_apply]
            congr 1
            push_cast
            ring
      simpa [u] using (tendsto_const_nhds (x := ν)).add ht
    have huC_lim : Tendsto (fun n : ℕ ↦ (u n : ℂ)) atTop (𝓝 (ν : ℂ)) :=
      (continuous_ofReal.tendsto ν).comp hu_lim
    have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz
    have hLHS : Tendsto (fun n : ℕ ↦ hankelH1 (u n : ℂ) z) atTop (𝓝 (hankelH1 (ν : ℂ) z)) :=
      ((differentiable_hankelH1_order hz0).continuous.tendsto (ν : ℂ)).comp huC_lim
    have hK_lim : Tendsto (fun n : ℕ ↦ besselK (u n) (-I * z)) atTop (𝓝 (besselK ν (-I * z))) := by
      simp_rw [besselK_def]
      refine tendsto_integral_filter_of_dominated_convergence
        (bound := fun t : ℝ ↦ Real.exp (-z.im * Real.cosh t) * Real.cosh ((|ν| + 1) * t))
        (Eventually.of_forall fun n ↦ (by fun_prop : Continuous _).aestronglyMeasurable) ?_
        (Real.integrableOn_exp_neg_mul_cosh_mul_cosh (|ν| + 1) hz) ?_
      · refine Eventually.of_forall fun n ↦ ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
        rw [norm_mul, Complex.norm_exp, norm_real, Real.norm_eq_abs,
          abs_of_pos (Real.cosh_pos _),
          show (-(-I * z) * (Real.cosh t : ℂ)).re = -z.im * Real.cosh t by simp]
        have hu_abs : |u n| ≤ |ν| + 1 := by
          have h1 : (0 : ℝ) ≤ 1 / ((n : ℝ) + 2) := by positivity
          have h2 : 1 / ((n : ℝ) + 2) ≤ 1 :=
            div_le_one_of_le₀ (by linarith) (by positivity)
          calc |u n| = |ν + 1 / ((n : ℝ) + 2)| := rfl
            _ ≤ |ν| + |1 / ((n : ℝ) + 2)| := abs_add_le _ _
            _ = |ν| + 1 / ((n : ℝ) + 2) := by rw [abs_of_nonneg h1]
            _ ≤ |ν| + 1 := by linarith
        have hcosh : Real.cosh (u n * t) ≤ Real.cosh ((|ν| + 1) * t) := by
          refine cosh_le_cosh_of_abs_le ?_
          rw [abs_mul, abs_of_pos ht]
          exact mul_le_mul_of_nonneg_right hu_abs ht.le
        exact mul_le_mul_of_nonneg_left hcosh (Real.exp_pos _).le
      · refine ae_of_all _ fun t ↦ ?_
        have hcont : Continuous fun κ : ℝ ↦
            exp (-(-I * z) * (Real.cosh t : ℂ)) * (Real.cosh (κ * t) : ℂ) := by fun_prop
        exact (hcont.tendsto ν).comp hu_lim
    have hRHS : Tendsto
        (fun n : ℕ ↦ -(2 * I / Real.pi) * exp (-I * (Real.pi / 2) * (u n : ℂ)) *
          besselK (u n) (-I * z))
        atTop
        (𝓝 (-(2 * I / Real.pi) * exp (-I * (Real.pi / 2) * (ν : ℂ)) *
          besselK ν (-I * z))) := by
      have hexp_lim : Tendsto (fun n : ℕ ↦ exp (-I * (Real.pi / 2) * (u n : ℂ)))
          atTop (𝓝 (exp (-I * (Real.pi / 2) * (ν : ℂ)))) := by
        have hc : Continuous fun κ : ℂ ↦ exp (-I * (Real.pi / 2) * κ) := by fun_prop
        exact (hc.tendsto (ν : ℂ)).comp huC_lim
      exact (tendsto_const_nhds.mul hexp_lim).mul hK_lim
    exact tendsto_nhds_unique hLHS (hRHS.congr' (Eventually.of_forall fun n ↦
      (hankelH1_eq_besselK_of_sin_ne_zero (hu_sin n) hz).symm))
  · exact hankelH1_eq_besselK_of_sin_ne_zero hsin hz

/-- **Inverse upper-half-plane Macdonald connection formula**: for every real order `ν : ℝ` and
every `z : ℂ` with `0 < z.im`,
`K_ν(-i z) = (π i / 2) exp(i π ν / 2) H_ν^{(1)}(z)`. -/
theorem besselK_neg_I_mul_eq_hankelH1 {ν : ℝ} {z : ℂ} (hz : 0 < z.im) :
    besselK ν (-I * z) =
      (Real.pi * I / 2) * exp (I * (Real.pi / 2) * (ν : ℂ)) * hankelH1 (ν : ℂ) z := by
  rw [hankelH1_eq_besselK hz]
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hexp :
      exp (I * ((Real.pi : ℂ) / 2) * (ν : ℂ)) * exp (-I * ((Real.pi : ℂ) / 2) * (ν : ℂ)) = 1 := by
    rw [← exp_add,
      show I * ((Real.pi : ℂ) / 2) * (ν : ℂ) + -I * ((Real.pi : ℂ) / 2) * (ν : ℂ) = 0 by ring,
      exp_zero]
  set e1 : ℂ := exp (I * ((Real.pi : ℂ) / 2) * (ν : ℂ))
  set e2 : ℂ := exp (-I * ((Real.pi : ℂ) / 2) * (ν : ℂ))
  change besselK ν (-I * z) =
    ((Real.pi : ℂ) * I / 2) * e1 * (-(2 * I / (Real.pi : ℂ)) * e2 * besselK ν (-I * z))
  calc besselK ν (-I * z)
      = -I ^ 2 * 1 * besselK ν (-I * z) := by rw [I_sq]; ring
    _ = -I ^ 2 * (e1 * e2) * besselK ν (-I * z) := by rw [hexp]
    _ = ((Real.pi : ℂ) * I / 2) * e1 * (-(2 * I / (Real.pi : ℂ)) * e2 * besselK ν (-I * z)) := by
        field_simp [hpi]

end Complex

/-! ### Exponential decay bounds on half-planes -/

namespace Real

/-- Quantitative exponential decay bound for `Real.besselK`: for all `ν : ℝ` and `0 < y₀ ≤ y`,
`K_ν(y) ≤ (exp y₀ * K_ν(y₀)) * exp (-y)`. -/
theorem besselK_le_exp_neg_mul (ν : ℝ) {y₀ y : ℝ} (hy₀ : 0 < y₀) (hy : y₀ ≤ y) :
    besselK ν y ≤ (exp y₀ * besselK ν y₀) * exp (-y) := by
  have hy_pos : 0 < y := hy₀.trans_le hy
  rw [besselK_def, besselK_def]
  have hmono :
      ∫ t in Ioi (0 : ℝ), exp (-y * cosh t) * cosh (ν * t) ≤
        ∫ t in Ioi (0 : ℝ), exp (-y + y₀) * (exp (-y₀ * cosh t) * cosh (ν * t)) := by
    refine setIntegral_mono_on (integrableOn_exp_neg_mul_cosh_mul_cosh ν hy_pos)
      ((integrableOn_exp_neg_mul_cosh_mul_cosh ν hy₀).const_mul (exp (-y + y₀)))
      measurableSet_Ioi fun t _ ↦ ?_
    have h1le : 1 ≤ cosh t := by rw [cosh_eq]; linarith [add_one_le_exp t, add_one_le_exp (-t)]
    have hcosh_le : y - y₀ ≤ (y - y₀) * cosh t :=
      le_mul_of_one_le_right (sub_nonneg.mpr hy) h1le
    have hexp_le : exp (-y * cosh t) ≤ exp (-y + y₀) * exp (-y₀ * cosh t) := by
      rw [← exp_add]
      exact exp_le_exp.mpr (by linarith)
    exact (mul_le_mul_of_nonneg_right hexp_le (cosh_pos _).le).trans_eq (by ring)
  rw [integral_const_mul] at hmono
  refine hmono.trans_eq ?_
  rw [show exp (-y + y₀) = exp y₀ * exp (-y) by rw [← exp_add]; ring_nf]
  ring

end Real

namespace Complex

/-- Quantitative exponential decay bound for `Complex.besselK`: for all `ν : ℝ`, `0 < x₀`, and
`w : ℂ` with `x₀ ≤ w.re`, `‖besselK ν w‖ ≤ (Real.exp x₀ * Real.besselK ν x₀) * Real.exp (-w.re)`. -/
theorem norm_besselK_le_exp_neg_re (ν : ℝ) {x₀ : ℝ} (hx₀ : 0 < x₀) {w : ℂ} (hw : x₀ ≤ w.re) :
    ‖besselK ν w‖ ≤ (Real.exp x₀ * Real.besselK ν x₀) * Real.exp (-w.re) :=
  (norm_besselK_le ν w).trans (Real.besselK_le_exp_neg_mul ν hx₀ hw)

/-- Upper-half-plane Macdonald modulus bound: for all `ν : ℝ` and `z : ℂ` with `0 < z.im`,
`‖H_ν^{(1)}(z)‖ ≤ (2 / π) * K_ν(z.im)`. -/
theorem norm_hankelH1_le_besselK_im (ν : ℝ) {z : ℂ} (hz : 0 < z.im) :
    ‖hankelH1 (ν : ℂ) z‖ ≤ (2 / Real.pi) * Real.besselK ν z.im := by
  have hexp : ‖exp (-I * (Real.pi / 2) * (ν : ℂ))‖ = 1 := by
    rw [show -I * (Real.pi / 2) * (ν : ℂ) = ((-(Real.pi / 2 * ν) : ℝ) : ℂ) * I by
      push_cast; ring, norm_exp_ofReal_mul_I]
  rw [hankelH1_eq_besselK hz, norm_mul, norm_mul, hexp, mul_one, norm_neg, norm_div, norm_mul,
    show (2 : ℂ) = ((2 : ℝ) : ℂ) by rfl, Complex.norm_real, Complex.norm_real, norm_I, mul_one,
    Real.norm_of_nonneg zero_le_two, Real.norm_of_nonneg Real.pi_pos.le]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  simpa using norm_besselK_le ν (-I * z)

/-- Quantitative horizontal-half-plane exponential decay for `Complex.hankelH1`: for all `ν : ℝ`,
`0 < y₀`, and `z : ℂ` with `y₀ ≤ z.im`,
`‖H_ν^{(1)}(z)‖ ≤ (2 / π * exp y₀ * K_ν(y₀)) * exp (-z.im)`. -/
theorem norm_hankelH1_le_exp_neg_im (ν : ℝ) {y₀ : ℝ} (hy₀ : 0 < y₀) {z : ℂ} (hz : y₀ ≤ z.im) :
    ‖hankelH1 (ν : ℂ) z‖ ≤ (2 / Real.pi * Real.exp y₀ * Real.besselK ν y₀) * Real.exp (-z.im) := by
  calc ‖hankelH1 (ν : ℂ) z‖
      ≤ (2 / Real.pi) * Real.besselK ν z.im := norm_hankelH1_le_besselK_im ν (hy₀.trans_le hz)
    _ ≤ (2 / Real.pi) * ((Real.exp y₀ * Real.besselK ν y₀) * Real.exp (-z.im)) :=
        mul_le_mul_of_nonneg_left (Real.besselK_le_exp_neg_mul ν hy₀ hz) (by positivity)
    _ = (2 / Real.pi * Real.exp y₀ * Real.besselK ν y₀) * Real.exp (-z.im) := by ring

/-- Existential horizontal-half-plane exponential decay bound for `Complex.hankelH1`: for every
`ν : ℝ` and `0 < y₀`, there exists `C > 0` such that
`‖H_ν^{(1)}(z)‖ ≤ C * exp (-z.im)` whenever `y₀ ≤ z.im`. -/
theorem exists_norm_hankelH1_le_exp_neg_im (ν : ℝ) {y₀ : ℝ} (hy₀ : 0 < y₀) :
    ∃ C > 0, ∀ z : ℂ, y₀ ≤ z.im → ‖hankelH1 (ν : ℂ) z‖ ≤ C * Real.exp (-z.im) :=
  ⟨2 / Real.pi * Real.exp y₀ * Real.besselK ν y₀,
    mul_pos (mul_pos (div_pos two_pos Real.pi_pos) (Real.exp_pos y₀)) (Real.besselK_pos ν hy₀),
    fun _ hz ↦ norm_hankelH1_le_exp_neg_im ν hy₀ hz⟩

/-! ### Upper-half-plane holomorphy and imaginary-axis evaluations -/

/-- For every complex order `ν : ℂ`, `Complex.hankelH1 ν` is `ℂ`-analytic on the open upper
half-plane `{z : ℂ | 0 < z.im}`. -/
@[fun_prop]
theorem analyticOnNhd_hankelH1_upperHalfPlane (ν : ℂ) :
    AnalyticOnNhd ℂ (hankelH1 ν) {z : ℂ | 0 < z.im} :=
  (analyticOnNhd_hankelH1 ν).mono upperHalfPlane_subset_slitPlane

/-- Exact imaginary-axis evaluation for real order `ν : ℝ` and `0 < y`:
`H_ν^{(1)}(i y) = -(2 i / π) exp(-i π ν / 2) K_ν(y)`. -/
theorem hankelH1_I_mul_pos (ν : ℝ) {y : ℝ} (hy : 0 < y) :
    hankelH1 (ν : ℂ) (I * (y : ℂ)) =
      -(2 * I / Real.pi) * exp (-I * (Real.pi / 2) * (ν : ℂ)) * (Real.besselK ν y : ℂ) := by
  have him : 0 < (I * (y : ℂ)).im := by simpa using hy
  have h := hankelH1_eq_besselK (ν := ν) him
  rw [show -I * (I * (y : ℂ)) = (y : ℂ) by
      calc -I * (I * (y : ℂ)) = -I ^ 2 * (y : ℂ) := by ring
        _ = (y : ℂ) := by rw [I_sq]; ring,
    besselK_ofReal] at h
  exact h

/-- Nonvanishing on the positive imaginary axis: `H_ν^{(1)}(i y) ≠ 0` for all `ν : ℝ` and
`0 < y`. -/
theorem hankelH1_I_mul_ne_zero (ν : ℝ) {y : ℝ} (hy : 0 < y) :
    hankelH1 (ν : ℂ) (I * (y : ℂ)) ≠ 0 := by
  rw [hankelH1_I_mul_pos ν hy]
  refine mul_ne_zero (mul_ne_zero ?_ (exp_ne_zero _)) ?_
  · exact neg_ne_zero.mpr (div_ne_zero (mul_ne_zero two_ne_zero I_ne_zero)
      (ofReal_ne_zero.mpr Real.pi_ne_zero))
  · exact ofReal_ne_zero.mpr (Real.besselK_pos ν hy).ne'

/-- Exact imaginary-axis evaluation at order `0`: for `0 < y`,
`H_0^{(1)}(i y) = -(2 i / π) K_0(y)`. -/
theorem hankelH1_zero_I_mul_pos {y : ℝ} (hy : 0 < y) :
    hankelH1 0 (I * (y : ℂ)) = -(2 * I / Real.pi) * (Real.besselK 0 y : ℂ) := by
  have h := hankelH1_I_mul_pos 0 hy
  rwa [ofReal_zero, mul_zero, exp_zero, mul_one] at h

/-- Nonvanishing at order `0` and `z = i`: `H_0^{(1)}(i) ≠ 0`. -/
theorem hankelH1_zero_I_ne_zero : hankelH1 0 I ≠ 0 := by
  have h := hankelH1_I_mul_ne_zero 0 zero_lt_one
  rwa [ofReal_zero, ofReal_one, mul_one] at h

end Complex

end
