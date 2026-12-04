module

public import PaperLib.Probability.Concentration.WittmannLil.Upper
public import Mathlib.MeasureTheory.Measure.Tilted

import PaperLib.Probability.CentralLimitTheorem.BerryEsseen.KatzPetrov
import PaperLib.Probability.GaussianTail.MillsRatio
import PaperLib.Probability.Independence.BorelCantelli
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.MeasureTheory.Measure.PiWithDensity

/-!
# Esscher Exponential Tilting and Wittmann's Exact Law of the Iterated Logarithm

Esscher exponential tilting, Katz–Petrov lower-tail Gaussian comparison, and Wittmann's exact law
of the iterated logarithm:

1. **Esscher exponential tilting and Katz–Petrov lower tail**: tilted coordinate moment bounds
   `ProbabilityTheory.tilted_coord_moments` for bounded centered real laws under `ν.tilted (t * ·)`
   (`t * b ≤ 1 / 6`), and the finite-block Esscher–Katz–Petrov lower-tail inequality
   `ProbabilityTheory.esscher_katz_petrov_finset_lower_bound`.
2. **Wittmann's lower and exact LIL**: combining polynomially decaying truncation levels
   `u_m = θ(n_{m + 1}) * m ^ (-δ₀)`, Esscher–Katz–Petrov block lower bounds, the pairwise
   independent second Borel–Cantelli lemma, and the upper Wittmann LIL yields almost surely
   `limsup ((∑ i < n, X i ω) / wittmannScale sSq n) = 1` and `liminf = -1`.

## Main declarations

- `ProbabilityTheory.tilted_coord_moments`,
  `ProbabilityTheory.esscher_katz_petrov_finset_lower_bound`.
- `ProbabilityTheory.iIndepFun.ae_one_le_limsup_sum_div_wittmannScale`,
  `ProbabilityTheory.iIndepFun.ae_limsup_sum_div_wittmannScale_eq_one`,
  `ProbabilityTheory.iIndepFun.ae_liminf_sum_div_wittmannScale_eq_neg_one`.
-/

public section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace ProbabilityTheory

/-! ### 1. Esscher exponential tilting and Katz–Petrov block lower tail -/

section EsscherKatzPetrov

private lemma exp_ge_quadratic_sub_two_ninths_abs_cube {x : ℝ} (hx : |x| ≤ 1) :
    1 + x + x ^ 2 / 2 - 2 / 9 * |x| ^ 3 ≤ Real.exp x := by
  have hb := Real.exp_bound hx (n := 3) (by omega)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hb
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
    Nat.factorial_two, Nat.cast_ofNat] at hb
  norm_num [Nat.factorial] at hb; linarith [(abs_sub_le_iff.mp hb).2]

private lemma exp_sub_sq_div_two_le_one_add {w : ℝ} (hw : 0 ≤ w) :
    Real.exp (w - w ^ 2 / 2) ≤ 1 + w := by
  rw [← Real.exp_log (by linarith : 0 < 1 + w)]
  refine Real.exp_le_exp.mpr (le_trans ?_ (Real.le_log_one_add_of_nonneg hw))
  rw [le_div_iff₀ (by linarith)]; nlinarith [pow_nonneg hw 3]

/-- Coordinatewise moment and cumulant bounds for the Esscher-tilted probability measure
`ν.tilted (fun z ↦ t * z)` of a centered probability measure `ν` on `ℝ` supported on `[-b, b]`
with `0 < b`, `0 < t`, and `t * b ≤ 1 / 6`. -/
theorem tilted_coord_moments {ν : Measure ℝ} [IsProbabilityMeasure ν] {b t : ℝ}
    (hmean : ∫ z, z ∂ν = 0) (hb_ae : ∀ᵐ z ∂ν, |z| ≤ b) (hb : 0 < b) (ht : 0 < t)
    (htb : t * b ≤ 1 / 6) :
    let σSq := ∫ z, z ^ 2 ∂ν
    let φ := ∫ z, Real.exp (t * z) ∂ν
    let ν_t := ν.tilted (fun z ↦ t * z)
    let μ_t := ∫ z, z ∂ν_t
    let v_t := ∫ z, (z - μ_t) ^ 2 ∂ν_t
    IsProbabilityMeasure ν_t ∧ 0 < φ ∧ Real.exp ((1 / 2 - t * b / 3) * t ^ 2 * σSq) ≤ φ ∧
      (1 - 2 * t * b) * t * σSq ≤ μ_t ∧ μ_t ≤ (1 + t * b) * t * σSq ∧ |μ_t| ≤ b ∧
      1 / 4 * σSq ≤ v_t ∧ v_t ≤ 2 * σSq ∧ ∫ z, |z - μ_t| ^ 3 ∂ν_t ≤ 2 * b * v_t := by
  intro σSq φ ν_t μ_t v_t
  have hz_int : Integrable (fun z : ℝ ↦ z) ν := integrable_of_ae_abs_le measurable_id hb_ae
  have hz2_int : Integrable (fun z : ℝ ↦ z ^ 2) ν := integrable_of_ae_abs_le (by fun_prop)
    (hb_ae.mono fun z hz ↦ by
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hz 2)
  have hexp_ae : ∀ᵐ z ∂ν, Real.exp (t * z) ≤ 2 := hb_ae.mono fun z hz ↦ by
    have htz : |t * z| ≤ 1 / 2 := by
      rw [abs_mul, abs_of_pos ht]; linarith [mul_le_mul_of_nonneg_left hz ht.le]
    nlinarith [(le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le (htz.trans (by norm_num))),
      abs_le.mp htz]
  have hexp_int : Integrable (fun z : ℝ ↦ Real.exp (t * z)) ν :=
    integrable_of_ae_abs_le (by fun_prop)
      (hexp_ae.mono fun z hz ↦ by rw [abs_of_pos (Real.exp_pos _)]; exact hz)
  have hprob_t : IsProbabilityMeasure ν_t := isProbabilityMeasure_tilted hexp_int
  have hσSq_nn : 0 ≤ σSq := integral_nonneg fun _ ↦ sq_nonneg _
  have hσSq_le : σSq ≤ b ^ 2 := (integral_mono_ae hz2_int (integrable_const (b ^ 2))
    (hb_ae.mono fun z hz ↦ by
      dsimp only; rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hz 2)).trans_eq (by simp)
  have hi_lin : Integrable (fun z : ℝ ↦ 1 + t * z) ν :=
    (integrable_const 1).add (hz_int.const_mul t)
  have hφ_ge_one : 1 ≤ φ := by
    have hm := integral_mono hi_lin hexp_int fun z ↦ by
      dsimp only; linarith [Real.add_one_le_exp (t * z)]
    rwa [integral_add (integrable_const 1) (hz_int.const_mul t), integral_const, probReal_univ,
      one_smul, integral_const_mul, hmean, mul_zero, add_zero] at hm
  have hφ_pos : 0 < φ := lt_of_lt_of_le zero_lt_one hφ_ge_one
  have hφ_le : φ ≤ 1 + (t * b) ^ 2 := by
    have hi_q : Integrable (fun z : ℝ ↦ (1 + t * z) + t ^ 2 * z ^ 2) ν :=
      hi_lin.add (hz2_int.const_mul (t ^ 2))
    have hm := integral_mono_ae hexp_int hi_q (hb_ae.mono fun z hz ↦ by
      have htz1 : |t * z| ≤ 1 := by
        rw [abs_mul, abs_of_pos ht]; linarith [mul_le_mul_of_nonneg_left hz ht.le]
      dsimp only; linarith [(le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le htz1),
        show (t * z) ^ 2 = t ^ 2 * z ^ 2 by ring])
    rw [integral_add hi_lin (hz2_int.const_mul _),
      integral_add (integrable_const 1) (hz_int.const_mul t), integral_const, probReal_univ,
      one_smul, integral_const_mul, hmean, mul_zero, add_zero, integral_const_mul] at hm
    nlinarith [mul_le_mul_of_nonneg_left hσSq_le (sq_nonneg t), mul_pow t b 2]
  have hφ_exp_ge : Real.exp ((1 / 2 - t * b / 3) * t ^ 2 * σSq) ≤ φ := by
    let c_w := (1 / 2 - 2 / 9 * (t * b)) * t ^ 2
    have hi_cw : Integrable (fun z : ℝ ↦ (1 + t * z) + c_w * z ^ 2) ν :=
      hi_lin.add (hz2_int.const_mul c_w)
    have hm := integral_mono_ae hi_cw hexp_int (hb_ae.mono fun z hz ↦ by
      have htz1 : |t * z| ≤ 1 := by
        rw [abs_mul, abs_of_pos ht]; linarith [mul_le_mul_of_nonneg_left hz ht.le]
      have habs : |t * z| ^ 3 ≤ (t * b) * t ^ 2 * z ^ 2 := by
        calc |t * z| ^ 3 = t ^ 3 * |z| * z ^ 2 := by
              rw [abs_mul, abs_of_pos ht, mul_pow, pow_succ |z| 2, sq_abs]; ring
          _ ≤ t ^ 3 * b * z ^ 2 := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hz (by positivity)) (sq_nonneg z)
          _ = (t * b) * t ^ 2 * z ^ 2 := by ring
      dsimp only [c_w]
      linarith [exp_ge_quadratic_sub_two_ninths_abs_cube htz1,
        show (t * z) ^ 2 = t ^ 2 * z ^ 2 by ring])
    rw [integral_add hi_lin (hz2_int.const_mul c_w),
      integral_add (integrable_const 1) (hz_int.const_mul t), integral_const, probReal_univ,
      one_smul, integral_const_mul, hmean, mul_zero, add_zero, integral_const_mul] at hm
    let w := c_w * σSq
    have hw_nn : 0 ≤ w := mul_nonneg (mul_nonneg (by linarith) (sq_nonneg t)) hσSq_nn
    have hw2 : w ≤ 1 / 2 * t ^ 2 * σSq := by
      have hpos_tb : 0 ≤ (2 / 9 * (t * b)) * (t ^ 2 * σSq) := by positivity
      dsimp only [w, c_w]; linarith
    have hw_le : w ≤ 1 / 2 * (t * b) ^ 2 :=
      hw2.trans ((mul_le_mul_of_nonneg_left hσSq_le (by positivity)).trans_eq (by ring))
    have hw_sq : (1 / 2 - t * b / 3) * t ^ 2 * σSq ≤ w - w ^ 2 / 2 := by
      have hw1 : w ^ 2 / 2 ≤ 1 / 4 * (t * b) ^ 2 * w := by
        have hmul := mul_le_mul_of_nonneg_right hw_le hw_nn
        linarith [show w * w = w ^ 2 by ring]
      have hw3 : 1 / 4 * (t * b) ^ 2 * w ≤ 1 / 9 * (t * b) * t ^ 2 * σSq := by
        calc 1 / 4 * (t * b) ^ 2 * w ≤ 1 / 4 * (t * b) ^ 2 * (1 / 2 * t ^ 2 * σSq) :=
              mul_le_mul_of_nonneg_left hw2 (by positivity)
          _ = (1 / 8 * (t * b)) * ((t * b) * t ^ 2 * σSq) := by ring
          _ ≤ (1 / 9) * ((t * b) * t ^ 2 * σSq) :=
              mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ = 1 / 9 * (t * b) * t ^ 2 * σSq := by ring
      have hw_sub : w - w ^ 2 / 2 = c_w * σSq - (w ^ 2 / 2) := rfl
      have hcw_eq : c_w * σSq = 1 / 2 * t ^ 2 * σSq - 2 / 9 * (t * b) * t ^ 2 * σSq := by
        dsimp only [c_w]; ring
      linarith
    exact (Real.exp_le_exp.mpr hw_sq).trans ((exp_sub_sq_div_two_le_one_add hw_nn).trans hm)
  have hz_exp_int : Integrable (fun z : ℝ ↦ z * Real.exp (t * z)) ν :=
    integrable_of_ae_abs_le (by fun_prop) ((hb_ae.and hexp_ae).mono fun z ⟨hz, he⟩ ↦ by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul hz he (by positivity) (by positivity))
  have hμ_eq : μ_t = (∫ z, z * Real.exp (t * z) ∂ν) / φ := by
    dsimp only [μ_t, ν_t]; rw [integral_tilted]
    simp only [smul_eq_mul]
    rw [show (fun z : ℝ ↦ Real.exp (t * z) / φ * z) = fun z ↦ (z * Real.exp (t * z)) / φ by
      ext z; ring]
    exact integral_div φ _
  have hnum_abs : |∫ z, z * Real.exp (t * z) ∂ν - t * σSq| ≤ (t * b) * t * σSq := by
    have hi_zp : Integrable (fun z : ℝ ↦ z + t * z ^ 2) ν := hz_int.add (hz2_int.const_mul t)
    have hi_diff : Integrable (fun z : ℝ ↦ z * Real.exp (t * z) - (z + t * z ^ 2)) ν :=
      hz_exp_int.sub hi_zp
    rw [show ∫ z, z * Real.exp (t * z) ∂ν - t * σSq =
        ∫ z, (z * Real.exp (t * z) - (z + t * z ^ 2)) ∂ν by
      rw [integral_sub hz_exp_int hi_zp,
        integral_add hz_int (hz2_int.const_mul t), hmean, zero_add, integral_const_mul]]
    exact abs_integral_le_integral_abs.trans ((integral_mono_ae
      hi_diff.abs (hz2_int.const_mul (b * t ^ 2)) (hb_ae.mono fun z hz ↦ by
        have htz1 : |t * z| ≤ 1 := by
          rw [abs_mul, abs_of_pos ht]; linarith [mul_le_mul_of_nonneg_left hz ht.le]
        dsimp only
        calc |z * Real.exp (t * z) - (z + t * z ^ 2)|
            = |z| * |Real.exp (t * z) - 1 - t * z| := by rw [← abs_mul]; congr 1; ring
          _ ≤ b * (t * z) ^ 2 :=
            mul_le_mul hz (Real.abs_exp_sub_one_sub_id_le htz1) (abs_nonneg _) hb.le
          _ = b * t ^ 2 * z ^ 2 := by ring)).trans_eq (by rw [integral_const_mul]; ring))
  have hμ_low : (1 - 2 * t * b) * t * σSq ≤ μ_t := by
    rw [hμ_eq, le_div_iff₀ hφ_pos]
    have h1 : (1 - 2 * t * b) * φ ≤ 1 - t * b :=
      (mul_le_mul_of_nonneg_left hφ_le (by linarith)).trans
        (by nlinarith [show 0 ≤ t * b by positivity])
    nlinarith [(abs_le.mp hnum_abs).1, mul_le_mul_of_nonneg_right h1 (mul_nonneg ht.le hσSq_nn)]
  have hμ_high : μ_t ≤ (1 + t * b) * t * σSq := by
    rw [hμ_eq, div_le_iff₀ hφ_pos]
    have htb_nn : 0 ≤ t * b := mul_nonneg ht.le hb.le
    exact (by linarith [(abs_le.mp hnum_abs).2] : ∫ z, z * Real.exp (t * z) ∂ν ≤
      (1 + t * b) * t * σSq).trans
      (le_mul_of_one_le_right (mul_nonneg (mul_nonneg (by linarith) ht.le) hσSq_nn) hφ_ge_one)
  have hμ_abs_le_b : |μ_t| ≤ b := by
    have hμ_nn : 0 ≤ μ_t :=
      le_trans (mul_nonneg (mul_nonneg (by linarith) ht.le) hσSq_nn) hμ_low
    rw [abs_of_nonneg hμ_nn]
    have h1 : (1 + t * b) * t * σSq ≤ (1 + 1 / 6) * (t * b) * b := by
      have h2 : (1 + t * b) * t * σSq ≤ (1 + t * b) * t * b ^ 2 :=
        mul_le_mul_of_nonneg_left hσSq_le (mul_nonneg (by linarith [mul_nonneg ht.le hb.le]) ht.le)
      have h3 : (1 + t * b) * t * b ^ 2 = (1 + t * b) * (t * b) * b := by ring
      nlinarith [mul_nonneg (mul_nonneg ht.le hb.le) hb.le]
    nlinarith [mul_nonneg ht.le hb.le]
  have hb_ae_t : ∀ᵐ z ∂ν_t, |z| ≤ b := (withDensity_absolutelyContinuous ν _) hb_ae
  have hz_int_t : Integrable (fun z : ℝ ↦ z) ν_t := integrable_of_ae_abs_le measurable_id hb_ae_t
  have hz2_int_t : Integrable (fun z : ℝ ↦ z ^ 2) ν_t := integrable_of_ae_abs_le (by fun_prop)
    (hb_ae_t.mono fun z hz ↦ by
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hz 2)
  have hv_eq : v_t = ∫ z, z ^ 2 ∂ν_t - μ_t ^ 2 := by
    have hexp : (fun z : ℝ ↦ (z - μ_t) ^ 2) = fun z ↦ (z ^ 2 - 2 * μ_t * z) + μ_t ^ 2 := by
      ext z; ring
    have hi_v : Integrable (fun z : ℝ ↦ z ^ 2 - 2 * μ_t * z) ν_t :=
      hz2_int_t.sub (hz_int_t.const_mul _)
    dsimp only [v_t]
    rw [hexp, integral_add hi_v (integrable_const _),
      integral_sub hz2_int_t (hz_int_t.const_mul _), integral_const_mul, integral_const,
      probReal_univ, one_smul]
    change ∫ z, z ^ 2 ∂ν_t - 2 * μ_t * μ_t + μ_t ^ 2 = _; ring
  have hz2_exp_int : Integrable (fun z : ℝ ↦ z ^ 2 * Real.exp (t * z)) ν :=
    integrable_of_ae_abs_le (by fun_prop) ((hb_ae.and hexp_ae).mono fun z ⟨hz, he⟩ ↦ by
      rw [abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_pos (Real.exp_pos _), ← sq_abs]
      exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hz 2) he (by positivity) (by positivity))
  have hz2_t_eq : ∫ z, z ^ 2 ∂ν_t = (∫ z, z ^ 2 * Real.exp (t * z) ∂ν) / φ := by
    dsimp only [ν_t]; rw [integral_tilted]
    simp only [smul_eq_mul]
    rw [← integral_div]
    congr 1; ext z; ring
  have hv_high : v_t ≤ 2 * σSq := by
    have hnum_le := (integral_mono_ae hz2_exp_int (hz2_int.const_mul 2) (hexp_ae.mono fun z he ↦ by
      dsimp only; linarith [mul_le_mul_of_nonneg_left he (sq_nonneg z)])).trans_eq
      (integral_const_mul 2 _)
    have hz2_t_le : ∫ z, z ^ 2 ∂ν_t ≤ 2 * σSq := by
      rw [hz2_t_eq, div_le_iff₀ hφ_pos]
      exact hnum_le.trans (le_mul_of_one_le_right (by positivity) hφ_ge_one)
    rw [hv_eq]; linarith [sq_nonneg μ_t]
  have hv_low : 1 / 4 * σSq ≤ v_t := by
    have hnum_ge : (5 / 6 : ℝ) * σSq ≤ ∫ z, z ^ 2 * Real.exp (t * z) ∂ν := by
      have hm := integral_mono_ae (hz2_int.const_mul (5 / 6)) hz2_exp_int
        (hb_ae.mono fun z hz ↦ by
          have hexp_ge : 5 / 6 ≤ Real.exp (t * z) := by
            have := neg_le_abs (t * z); rw [abs_mul, abs_of_pos ht] at this
            linarith [Real.add_one_le_exp (t * z), mul_le_mul_of_nonneg_left hz ht.le]
          dsimp only; linarith [mul_le_mul_of_nonneg_right hexp_ge (sq_nonneg z)])
      rwa [integral_const_mul] at hm
    have hz2_t_ge : (1 / 2 : ℝ) * σSq ≤ ∫ z, z ^ 2 ∂ν_t := by
      rw [hz2_t_eq, le_div_iff₀ hφ_pos]
      have hφ_53 : φ ≤ 5 / 3 := by nlinarith [htb, show 0 ≤ t * b by positivity]
      nlinarith [mul_le_mul_of_nonneg_left hφ_53 hσSq_nn]
    have htb_sq : t ^ 2 * σSq ≤ (1 / 6) ^ 2 :=
      (mul_le_mul_of_nonneg_left hσSq_le (sq_nonneg t)).trans
        ((mul_pow t b 2).symm.le.trans (pow_le_pow_left₀ (by positivity) htb 2))
    have hμ_nn : 0 ≤ μ_t :=
      le_trans (mul_nonneg (mul_nonneg (by linarith) ht.le) hσSq_nn) hμ_low
    have hμ_76 : μ_t ≤ 7 / 6 * t * σSq := by
      have h0 : 0 ≤ t * σSq := mul_nonneg ht.le hσSq_nn
      nlinarith
    have hμ_sq : μ_t ^ 2 ≤ 1 / 4 * σSq :=
      (pow_le_pow_left₀ hμ_nn hμ_76 2).trans
        (by nlinarith [mul_le_mul_of_nonneg_right htb_sq hσSq_nn])
    rw [hv_eq]; linarith
  have hm3 : ∫ z, |z - μ_t| ^ 3 ∂ν_t ≤ 2 * b * v_t := by
    have hsub2_int : Integrable (fun z : ℝ ↦ (z - μ_t) ^ 2) ν_t := by
      have hfn : (fun z : ℝ ↦ (z - μ_t) ^ 2) = fun z ↦ (z ^ 2 - 2 * μ_t * z) + μ_t ^ 2 := by
        ext z; ring
      rw [hfn]; exact (hz2_int_t.sub (hz_int_t.const_mul _)).add (integrable_const _)
    have hm3_int : Integrable (fun z : ℝ ↦ |z - μ_t| ^ 3) ν_t :=
      integrable_of_ae_abs_le (C := (2 * b) ^ 3) (by fun_prop) (hb_ae_t.mono fun z hz ↦ by
        rw [abs_of_nonneg (pow_nonneg (abs_nonneg _) 3)]
        exact pow_le_pow_left₀ (abs_nonneg _)
          ((abs_sub z μ_t).trans (by linarith [abs_le.mp hz, abs_le.mp hμ_abs_le_b])) 3)
    have hsub_le_2b : ∀ z, |z| ≤ b → |z - μ_t| ≤ 2 * b := fun z hz ↦
      (abs_sub z μ_t).trans (by linarith [abs_le.mp hz, abs_le.mp hμ_abs_le_b])
    have hmono : ∫ z, |z - μ_t| ^ 3 ∂ν_t ≤ ∫ z, 2 * b * (z - μ_t) ^ 2 ∂ν_t :=
      integral_mono_ae hm3_int (hsub2_int.const_mul (2 * b)) (hb_ae_t.mono fun z hz ↦ by
        dsimp only
        calc |z - μ_t| ^ 3
            = |z - μ_t| * (z - μ_t) ^ 2 := by rw [pow_succ', sq_abs]
          _ ≤ 2 * b * (z - μ_t) ^ 2 :=
            mul_le_mul_of_nonneg_right (hsub_le_2b z hz) (sq_nonneg _))
    exact hmono.trans_eq (integral_const_mul (2 * b) _)
  exact ⟨hprob_t, hφ_pos, hφ_exp_ge, hμ_low, hμ_high, hμ_abs_le_b, hv_low, hv_high, hm3⟩

/-- **Esscher–Katz–Petrov finite-block lower-tail bound**: for mutually independent, measurable,
centered random variables `Z` uniformly bounded by `b > 0` on `s : Finset ℕ` with total variance
`B_Z = ∑ i ∈ s, ∫ (Z i)^2 ∂μ > 0`, `9216 * b ≤ √B_Z`, `0 < t`, and `t * b ≤ 1 / 6`,
`(1 / 12) * exp (-(1 / 2 + 4 / 3 * (t * b)) * t^2 * B_Z - 2 * t * √B_Z) ≤
  μ.real {(1 - 2 * t * b) * t * B_Z ≤ ∑ i ∈ s, Z i ω}`. -/
theorem esscher_katz_petrov_finset_lower_bound {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : ℕ → Ω → ℝ} {s : Finset ℕ} {b t B_Z : ℝ}
    (hind : iIndepFun Z μ) (hZ : ∀ i, Measurable (Z i))
    (hmean : ∀ i ∈ s, ∫ ω, Z i ω ∂μ = 0) (hb_le : ∀ i ∈ s, ∀ ω, |Z i ω| ≤ b)
    (hb : 0 < b) (ht : 0 < t) (htb : t * b ≤ 1 / 6)
    (hBZ_def : B_Z = ∑ i ∈ s, ∫ ω, Z i ω ^ 2 ∂μ) (hBZ_pos : 0 < B_Z)
    (hb_small : 9216 * b ≤ Real.sqrt B_Z) :
    (1 / 12 : ℝ) * Real.exp (-(1 / 2 + 4 / 3 * (t * b)) * t ^ 2 * B_Z - 2 * t * Real.sqrt B_Z) ≤
      μ.real {ω | (1 - 2 * t * b) * t * B_Z ≤ ∑ i ∈ s, Z i ω} := by
  let ν : s → Measure ℝ := fun i ↦ μ.map (Z i.1)
  let _ (i : s) : IsProbabilityMeasure (ν i) :=
    (Measure.isProbabilityMeasure_map_iff (hZ i.1).aemeasurable).mpr inferInstance
  have hν_mean (i : s) : ∫ z, z ∂(ν i) = 0 :=
    (integral_map (hZ i.1).aemeasurable aestronglyMeasurable_id).trans (hmean i.1 i.2)
  have hν_b (i : s) : ∀ᵐ z ∂(ν i), |z| ≤ b :=
    (ae_map_iff (hZ i.1).aemeasurable (measurableSet_le (by fun_prop) measurable_const)).mpr
      (ae_of_all _ (hb_le i.1 i.2))
  have hν_sq (i : s) : ∫ z, z ^ 2 ∂(ν i) = ∫ ω, Z i.1 ω ^ 2 ∂μ :=
    integral_map (hZ i.1).aemeasurable (by fun_prop)
  have hcoord (i : s) := tilted_coord_moments (hν_mean i) (hν_b i) hb ht htb
  let ν_t : s → Measure ℝ := fun i ↦ (ν i).tilted (fun z ↦ t * z)
  let _ (i : s) : IsProbabilityMeasure (ν_t i) := (hcoord i).1
  let P_pi : Measure (s → ℝ) := Measure.pi ν
  let Q_pi : Measure (s → ℝ) := Measure.pi ν_t
  let φ : s → ℝ := fun i ↦ ∫ z, Real.exp (t * z) ∂(ν i)
  let μ_t : s → ℝ := fun i ↦ ∫ z, z ∂(ν_t i)
  let v_t : s → ℝ := fun i ↦ ∫ z, (z - μ_t i) ^ 2 ∂(ν_t i)
  let m_Q : ℝ := ∑ i : s, μ_t i
  let V_Q : ℝ := ∑ i : s, v_t i
  have hBZ_eq : ∑ i : s, ∫ z, z ^ 2 ∂(ν i) = B_Z := by
    simp_rw [hν_sq]; rw [hBZ_def]; exact Finset.sum_attach s fun i ↦ ∫ ω, Z i ω ^ 2 ∂μ
  have hVQ_low : 1 / 4 * B_Z ≤ V_Q := by
    rw [← hBZ_eq, Finset.mul_sum]; exact Finset.sum_le_sum fun i _ ↦ (hcoord i).2.2.2.2.2.2.1
  have hVQ_high : V_Q ≤ 2 * B_Z :=
    (Finset.sum_le_sum fun i _ ↦ (hcoord i).2.2.2.2.2.2.2.1).trans_eq
      (by rw [← Finset.mul_sum, hBZ_eq])
  have hVQ_pos : 0 < V_Q := lt_of_lt_of_le (by positivity) hVQ_low
  have hmQ_low : (1 - 2 * t * b) * t * B_Z ≤ m_Q := by
    rw [← hBZ_eq, Finset.mul_sum]; exact Finset.sum_le_sum fun i _ ↦ (hcoord i).2.2.2.1
  have hmQ_high : m_Q ≤ (1 + t * b) * t * B_Z :=
    (Finset.sum_le_sum fun i _ ↦ (hcoord i).2.2.2.2.1).trans_eq (by rw [← Finset.mul_sum, hBZ_eq])
  let W : s → (s → ℝ) → ℝ := fun i z ↦ z i - μ_t i
  have hindW : iIndepFun W Q_pi :=
    (iIndepFun_pi (μ := ν_t) (X := fun _ ↦ id) fun _ ↦ aemeasurable_id).comp
      (fun i x ↦ x - μ_t i) fun _ ↦ measurable_id.sub_const _
  have hmp_Q (i : s) : MeasurePreserving (fun z : s → ℝ ↦ z i) Q_pi (ν_t i) :=
    measurePreserving_eval ν_t i
  have hW_map_int (i : s) (g : ℝ → ℝ) (hg : Measurable g) :
      ∫ z, g (z i) ∂Q_pi = ∫ x, g x ∂(ν_t i) := by
    rw [← (hmp_Q i).map_eq,
      integral_map (measurable_pi_apply i).aemeasurable hg.aestronglyMeasurable]
  have hW_mean (i : s) : ∫ z, W i z ∂Q_pi = 0 := by
    have hb_t : ∀ᵐ x ∂(ν_t i), |x| ≤ b := (withDensity_absolutelyContinuous (ν i) _) (hν_b i)
    have hx_int : Integrable (fun x : ℝ ↦ x) (ν_t i) := integrable_of_ae_abs_le measurable_id hb_t
    change ∫ z, (fun x : ℝ ↦ x - μ_t i) (z i) ∂Q_pi = 0
    rw [hW_map_int i (fun x ↦ x - μ_t i) (by fun_prop), integral_sub hx_int (integrable_const _),
      integral_const, probReal_univ, one_smul]
    exact sub_self (μ_t i)
  have hW_sq (i : s) : ∫ z, W i z ^ 2 ∂Q_pi = v_t i :=
    hW_map_int i (fun x ↦ (x - μ_t i) ^ 2) (by fun_prop)
  have hW_m3 (i : s) : ∫ z, |W i z| ^ (2 + (1 : ℝ)) ∂Q_pi = ∫ x, |x - μ_t i| ^ 3 ∂(ν_t i) := by
    simpa only [show (2 : ℝ) + 1 = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] using
      hW_map_int i (fun x ↦ |x - μ_t i| ^ 3) (by fun_prop)
  have hW_int3 (i : s) : Integrable (fun z ↦ |W i z| ^ (2 + (1 : ℝ))) Q_pi := by
    have hb_t : ∀ᵐ x ∂(ν_t i), |x| ≤ b := (withDensity_absolutelyContinuous (ν i) _) (hν_b i)
    rw [← (hmp_Q i).map_eq] at hb_t
    have hpre := ae_of_ae_map (measurable_pi_apply i).aemeasurable hb_t
    have hμ_b : |μ_t i| ≤ b := (hcoord i).2.2.2.2.2.1
    refine Integrable.of_bound (by fun_prop) ((2 * b) ^ (2 + (1 : ℝ))) (hpre.mono fun z hz ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact Real.rpow_le_rpow (abs_nonneg _)
      ((abs_sub _ _).trans (by linarith [abs_le.mp hμ_b])) (by norm_num)
  have hVQ_sum : ∑ i ∈ (Finset.univ : Finset s), ∫ z, W i z ^ 2 ∂Q_pi = V_Q := by
    simp_rw [hW_sq]; rfl
  have hindW_r : iIndepFun ((Finset.univ : Finset s).restrict W) Q_pi :=
    (hindW.precomp Subtype.val_injective).congr fun i ↦ ae_of_all _ fun _ ↦ rfl
  have hbe1 := abs_measureReal_finset_sum_le_sub_cdf_gaussianReal_le_rpow Finset.univ
    zero_lt_one le_rfl (fun i _ ↦ (measurable_pi_apply i |>.sub_const _).aemeasurable) hindW_r
    (fun i _ ↦ hW_int3 i) (fun i _ ↦ hW_mean i) (by rw [hVQ_sum]; exact hVQ_pos) 1
  have hbe0 := abs_measureReal_finset_sum_le_sub_cdf_gaussianReal_le_rpow Finset.univ
    zero_lt_one le_rfl (fun i _ ↦ (measurable_pi_apply i |>.sub_const _).aemeasurable) hindW_r
    (fun i _ ↦ hW_int3 i) (fun i _ ↦ hW_mean i) (by rw [hVQ_sum]; exact hVQ_pos) 0
  rw [hVQ_sum] at hbe1 hbe0
  let err : ℝ := 96 * V_Q ^ (-(2 + (1 : ℝ)) / 2) * ∑ i ∈ (Finset.univ : Finset s),
    ∫ z, |W i z| ^ (2 + (1 : ℝ)) ∂Q_pi
  have herr_le : err ≤ 1 / 24 := by
    have hm3_sum : ∑ i ∈ (Finset.univ : Finset s), ∫ z, |W i z| ^ (2 + (1 : ℝ)) ∂Q_pi ≤
        2 * b * V_Q := by
      simp_rw [hW_m3]
      exact (Finset.sum_le_sum fun i _ ↦ (hcoord i).2.2.2.2.2.2.2.2).trans_eq
        (Finset.mul_sum _ _ _).symm
    have hsqrt_VQ_pos : 0 < Real.sqrt V_Q := Real.sqrt_pos.mpr hVQ_pos
    have hVQ_rpow : V_Q ^ (-(2 + (1 : ℝ)) / 2) * V_Q = (Real.sqrt V_Q)⁻¹ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hVQ_pos.le, ← Real.rpow_add_one hVQ_pos.ne']
      congr 1; ring
    have herr1 : err ≤ 192 * b / Real.sqrt V_Q :=
      (mul_le_mul_of_nonneg_left hm3_sum (by positivity)).trans_eq
        (by rw [show 96 * V_Q ^ (-(2 + (1 : ℝ)) / 2) * (2 * b * V_Q) =
          192 * b * (V_Q ^ (-(2 + (1 : ℝ)) / 2) * V_Q) by ring, hVQ_rpow, div_eq_mul_inv])
    have hsqrt_rel : 1 / 2 * Real.sqrt B_Z ≤ Real.sqrt V_Q := by
      refine le_of_sq_le_sq ?_ hsqrt_VQ_pos.le
      rw [mul_pow, Real.sq_sqrt hBZ_pos.le, Real.sq_sqrt hVQ_pos.le]; linarith
    exact herr1.trans ((div_le_iff₀ hsqrt_VQ_pos).mpr (by linarith))
  have hcdf_diff : 1 / 6 ≤ cdf (gaussianReal 0 1) 1 - cdf (gaussianReal 0 1) 0 := by
    have hcdf0 : cdf (gaussianReal 0 1) 0 = 1 / 2 := by
      have := gaussianQ_eq_one_sub_cdf 0; rw [gaussianQ_zero] at this; linarith
    have hexp_half : Real.exp (-1 ^ 2 / 2) ≤ 2 / 3 := by
      have : Real.exp (-1 ^ 2 / 2) * Real.exp (1 / 2) = 1 := by rw [← Real.exp_add]; norm_num
      nlinarith [Real.add_one_le_exp (1 / 2 : ℝ), Real.exp_pos (-1 ^ 2 / 2)]
    linarith [gaussianQ_le_half_mul_exp_neg_sq_div_two (x := 1) zero_le_one,
      gaussianQ_eq_one_sub_cdf 1]
  let H : Set (s → ℝ) := {z | m_Q ≤ ∑ i : s, z i ∧ ∑ i : s, z i ≤ m_Q + Real.sqrt V_Q}
  have hsum_pi_meas : Measurable (fun z : s → ℝ ↦ ∑ i : s, z i) :=
    Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i
  have hH_meas : MeasurableSet H :=
    (measurableSet_le measurable_const hsum_pi_meas).inter
      (measurableSet_le hsum_pi_meas measurable_const)
  have hQ_H : 1 / 12 ≤ Q_pi.real H := by
    let A1 := {z : s → ℝ | (Real.sqrt V_Q)⁻¹ * ∑ i : s, W i z ≤ 1}
    let A0 := {z : s → ℝ | (Real.sqrt V_Q)⁻¹ * ∑ i : s, W i z ≤ 0}
    have hdiff_sub : A1 \ A0 ⊆ H := fun z ⟨hz1, hz0⟩ ↦ by
      simp only [A1, A0, Set.mem_ofPred_eq, not_le, W, Finset.sum_sub_distrib] at hz1 hz0
      have hsqrt_pos : 0 < Real.sqrt V_Q := Real.sqrt_pos.mpr hVQ_pos
      have hgt0 := mul_pos hsqrt_pos hz0
      have hle1 := mul_le_mul_of_nonneg_left hz1 hsqrt_pos.le
      rw [← mul_assoc, mul_inv_cancel₀ hsqrt_pos.ne', one_mul] at hgt0
      rw [← mul_assoc, mul_inv_cancel₀ hsqrt_pos.ne', one_mul, mul_one] at hle1
      exact ⟨by linarith, by linarith⟩
    change |Q_pi.real A1 - cdf (gaussianReal 0 1) 1| ≤ err at hbe1
    change |Q_pi.real A0 - cdf (gaussianReal 0 1) 0| ≤ err at hbe0
    have hQ_sub : Q_pi.real A1 - Q_pi.real A0 ≤ Q_pi.real H := by
      have hsub : A1 ⊆ H ∪ A0 := fun z hz ↦ by
        by_cases hz0 : z ∈ A0
        · exact Or.inr hz0
        · exact Or.inl (hdiff_sub ⟨hz, hz0⟩)
      have hle : Q_pi.real A1 ≤ Q_pi.real H + Q_pi.real A0 :=
        (measureReal_mono hsub (measure_ne_top Q_pi _)).trans (measureReal_union_le H A0)
      linarith
    exact (by linarith [(abs_le.mp hbe1).1, (abs_le.mp hbe0).2] : 1 / 12 ≤
      Q_pi.real A1 - Q_pi.real A0).trans hQ_sub
  have hQ_eq : Q_pi = P_pi.withDensity
      (fun z ↦ ∏ i : s, ENNReal.ofReal (Real.exp (t * z i) / φ i)) :=
    TauCeti.pi_withDensity ν fun _ ↦ by fun_prop
  let M_den : ℝ := Real.exp (t * (m_Q + Real.sqrt V_Q)) / ∏ i : s, φ i
  have hφ_prod_pos : 0 < ∏ i : s, φ i := Finset.prod_pos fun i _ ↦ (hcoord i).2.1
  have hM_den_pos : 0 < M_den := div_pos (Real.exp_pos _) hφ_prod_pos
  have hQP : Q_pi.real H ≤ M_den * P_pi.real H := by
    have hle_enn : Q_pi H ≤ ENNReal.ofReal M_den * P_pi H := by
      rw [hQ_eq, withDensity_apply _ hH_meas]
      have hpt : ∀ z ∈ H, (∏ i : s, ENNReal.ofReal (Real.exp (t * z i) / φ i)) ≤
          ENNReal.ofReal M_den := fun z hz ↦ by
        have hnn : ∀ i ∈ (Finset.univ : Finset s), 0 ≤ Real.exp (t * z i) / φ i :=
          fun i _ ↦ div_nonneg (Real.exp_pos _).le (hcoord i).2.1.le
        rw [← ENNReal.ofReal_prod_of_nonneg hnn]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [Finset.prod_div_distrib, ← Real.exp_sum, ← Finset.mul_sum]
        exact div_le_div_of_nonneg_right
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hz.2 ht.le)) hφ_prod_pos.le
      exact (setLIntegral_mono (by fun_prop) hpt).trans_eq (by rw [setLIntegral_const, mul_comm])
    simpa only [measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_ofReal hM_den_pos.le] using
      ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top P_pi H)) hle_enn
  have hP_H :
      (∏ i : s, φ i) * Real.exp (-t * (m_Q + Real.sqrt V_Q)) * (1 / 12) ≤ P_pi.real H := by
    have hinv : M_den⁻¹ = (∏ i : s, φ i) * Real.exp (-t * (m_Q + Real.sqrt V_Q)) := by
      dsimp only [M_den]; rw [inv_div, div_eq_mul_inv, ← Real.exp_neg, neg_mul]
    calc (∏ i : s, φ i) * Real.exp (-t * (m_Q + Real.sqrt V_Q)) * (1 / 12)
        ≤ M_den⁻¹ * Q_pi.real H := by
          rw [← hinv]; exact mul_le_mul_of_nonneg_left hQ_H (by positivity)
      _ ≤ M_den⁻¹ * (M_den * P_pi.real H) := mul_le_mul_of_nonneg_left hQP (by positivity)
      _ = P_pi.real H := inv_mul_cancel_left₀ hM_den_pos.ne' _
  have hmap_pi : μ.map (fun ω (i : s) ↦ Z i.1 ω) = P_pi :=
    (hind.precomp Subtype.val_injective).map_fun_eq_pi_map fun i ↦ (hZ i.1).aemeasurable
  have hP_le_μ : P_pi.real H ≤ μ.real {ω | (1 - 2 * t * b) * t * B_Z ≤ ∑ i ∈ s, Z i ω} := by
    let G : Set (s → ℝ) := {z | (1 - 2 * t * b) * t * B_Z ≤ ∑ i : s, z i}
    have hG_meas : MeasurableSet G := measurableSet_le measurable_const hsum_pi_meas
    refine (measureReal_mono (s₁ := H) (s₂ := G) (fun z hz ↦ hmQ_low.trans hz.1)
      (measure_ne_top P_pi G)).trans_eq ?_
    rw [← hmap_pi, map_measureReal_apply (measurable_pi_iff.mpr fun i ↦ hZ i.1) hG_meas]
    congr 1; ext ω; simp only [G, Set.mem_preimage, Set.mem_ofPred_eq]
    rw [Finset.sum_coe_sort s fun i ↦ Z i ω]
  have hφ_prod_ge : Real.exp ((1 / 2 - t * b / 3) * t ^ 2 * B_Z) ≤ ∏ i : s, φ i := by
    rw [← hBZ_eq, Finset.mul_sum, Real.exp_sum]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) fun i _ ↦ (hcoord i).2.2.1
  have hsqrt_VQ_le : Real.sqrt V_Q ≤ 2 * Real.sqrt B_Z := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [Real.sq_sqrt hVQ_pos.le, mul_pow, Real.sq_sqrt hBZ_pos.le]; linarith
  have hexp_comb : Real.exp (-(1 / 2 + 4 / 3 * (t * b)) * t ^ 2 * B_Z - 2 * t * Real.sqrt B_Z) ≤
      (∏ i : s, φ i) * Real.exp (-t * (m_Q + Real.sqrt V_Q)) := by
    have hlin_id : -(1 / 2 + 4 / 3 * (t * b)) * t ^ 2 * B_Z - 2 * t * Real.sqrt B_Z =
        (1 / 2 - t * b / 3) * t ^ 2 * B_Z +
          (-t * ((1 + t * b) * t * B_Z + 2 * Real.sqrt B_Z)) := by ring
    rw [hlin_id, Real.exp_add]
    exact mul_le_mul hφ_prod_ge (Real.exp_le_exp.mpr (by nlinarith [hmQ_high, hsqrt_VQ_le]))
      (Real.exp_pos _).le hφ_prod_pos.le
  calc (1 / 12 : ℝ) * Real.exp (-(1 / 2 + 4 / 3 * (t * b)) * t ^ 2 * B_Z - 2 * t * Real.sqrt B_Z)
      ≤ (1 / 12 : ℝ) * ((∏ i : s, φ i) * Real.exp (-t * (m_Q + Real.sqrt V_Q))) :=
        mul_le_mul_of_nonneg_left hexp_comb (by norm_num)
    _ = (∏ i : s, φ i) * Real.exp (-t * (m_Q + Real.sqrt V_Q)) * (1 / 12) := by ring
    _ ≤ μ.real {ω | (1 - 2 * t * b) * t * B_Z ≤ ∑ i ∈ s, Z i ω} := hP_H.trans hP_le_μ

end EsscherKatzPetrov

/-! ### 2. Factored block lower-tail helpers -/

section LowerBlockHelpers

private lemma log_le_rpow_div {y r : ℝ} (hy : 0 < y) (hr : 0 < r) : Real.log y ≤ y ^ r / r := by
  rw [le_div_iff₀ hr, mul_comm, ← Real.log_rpow hy]
  exact (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hy r)).trans (by linarith)

private lemma indepSet_sum_ge_of_disjoint {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X' : ℕ → Ω → ℝ} (hind : iIndepFun X' μ)
    (hmeas : ∀ i, Measurable (X' i)) {S T : Finset ℕ} (hST : Disjoint S T) (c₁ c₂ : ℝ) :
    IndepSet {ω | c₁ ≤ ∑ i ∈ S, X' i ω} {ω | c₂ ≤ ∑ i ∈ T, X' i ω} μ := by
  have h1 : Measurable (fun v : S → ℝ ↦ ∑ i : S, v i) :=
    Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i
  have h2 : Measurable (fun v : T → ℝ ↦ ∑ i : T, v i) :=
    Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i
  have hind_sum : IndepFun (fun ω ↦ ∑ i ∈ S, X' i ω) (fun ω ↦ ∑ i ∈ T, X' i ω) μ :=
    ((hind.indepFun_finset S T hST hmeas).comp h1 h2).congr
      (ae_of_all _ fun ω ↦ Finset.sum_attach S fun i ↦ X' i ω)
      (ae_of_all _ fun ω ↦ Finset.sum_attach T fun i ↦ X' i ω)
  exact (indepFun_iff_indepSet_preimage (Finset.measurable_sum _ fun i _ ↦ hmeas i)
    (Finset.measurable_sum _ fun i _ ↦ hmeas i)).mp hind_sum (Ici c₁) (Ici c₂)
    measurableSet_Ici measurableSet_Ici

private lemma wittmann_xm4_rpow_zero {V1 : ℕ → ℝ} {ρ q : ℝ} {K_seq : ℕ}
    (hρ : 1 < ρ) (hq : 0 < q) (hV1_top : Tendsto V1 atTop atTop)
    (hV1_high : ∀ m ≥ K_seq, V1 m ≤ ρ ^ (6 * m)) :
    Tendsto (fun m : ℕ ↦
      (Real.sqrt (2 * Real.log (Real.log (V1 m)))) ^ 4 * (m : ℝ) ^ (-q)) atTop (𝓝 0) := by
  let r : ℝ := q / 4
  have hr : 0 < r := by dsimp only [r]; positivity
  let C_q : ℝ := (2 * (6 * Real.log ρ) ^ r / r) ^ 2
  have hdom : Tendsto (fun m : ℕ ↦ C_q * (m : ℝ) ^ (-(q / 2))) atTop (𝓝 0) := by
    have h1 :=
      ((tendsto_rpow_neg_atTop (half_pos hq)).comp tendsto_natCast_atTop_atTop).const_mul C_q
    simpa only [Function.comp_apply, mul_zero] using h1
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_ hdom
  filter_upwards [eventually_ge_atTop (max K_seq 1),
    hV1_top.eventually_gt_atTop (Real.exp (Real.exp 1))] with m hm hV1_exp
  have hm_pos : (0 : ℝ) < (m : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans hm))
  have hV1_le : V1 m ≤ ρ ^ (6 * m) := hV1_high m ((le_max_left _ _).trans hm)
  have hlogV1_pos : 0 < Real.log (V1 m) := lt_trans (Real.exp_pos 1)
    ((Real.lt_log_iff_exp_lt (lt_trans (Real.exp_pos _) hV1_exp)).mpr hV1_exp)
  have hlogV1_le : Real.log (V1 m) ≤ 6 * Real.log ρ * (m : ℝ) :=
    (Real.log_le_log (lt_trans (Real.exp_pos _) hV1_exp) hV1_le).trans_eq
      (by rw [Real.log_pow]; push_cast; ring)
  let xm : ℝ := Real.sqrt (2 * Real.log (Real.log (V1 m)))
  change xm ^ 4 * (m : ℝ) ^ (-q) ≤ C_q * (m : ℝ) ^ (-(q / 2))
  have hxm2 : xm ^ 2 ≤ (2 * (6 * Real.log ρ) ^ r / r) * (m : ℝ) ^ r := by
    dsimp only [xm]
    rw [Real.sq_sqrt (mul_nonneg (by norm_num)
      (lt_trans zero_lt_one (one_lt_log_log_of_exp_exp_one_lt hV1_exp)).le)]
    have h1 := log_le_rpow_div hlogV1_pos hr
    have h2 := (Real.rpow_le_rpow hlogV1_pos.le hlogV1_le hr.le).trans_eq
      (Real.mul_rpow (mul_nonneg (by norm_num) (Real.log_pos hρ).le) hm_pos.le)
    calc 2 * Real.log (Real.log (V1 m))
        ≤ 2 * (((6 * Real.log ρ) ^ r * (m : ℝ) ^ r) / r) :=
          mul_le_mul_of_nonneg_left ((div_le_div_of_nonneg_right h2 hr.le).trans' h1) (by norm_num)
      _ = (2 * (6 * Real.log ρ) ^ r / r) * (m : ℝ) ^ r := by ring
  have hxm4 : xm ^ 4 ≤ C_q * (m : ℝ) ^ (2 * r) := by
    calc xm ^ 4 = (xm ^ 2) ^ 2 := by ring
      _ ≤ ((2 * (6 * Real.log ρ) ^ r / r) * (m : ℝ) ^ r) ^ 2 :=
        pow_le_pow_left₀ (sq_nonneg _) hxm2 2
      _ = C_q * (m : ℝ) ^ (2 * r) := by
        dsimp only [C_q]
        rw [mul_pow, ← Real.rpow_natCast ((m : ℝ) ^ r) 2, ← Real.rpow_mul hm_pos.le]
        congr 2; norm_num; ring
  calc xm ^ 4 * (m : ℝ) ^ (-q) ≤ C_q * (m : ℝ) ^ (2 * r) * (m : ℝ) ^ (-q) :=
        mul_le_mul_of_nonneg_right hxm4 (Real.rpow_nonneg hm_pos.le _)
    _ = C_q * (m : ℝ) ^ (-(q / 2)) := by
        rw [mul_assoc, ← Real.rpow_add hm_pos]; congr 2; dsimp only [r]; ring

private lemma wittmann_lower_esscher_tail_bound {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Z_u : ℕ → Ω → ℝ} {I : Finset ℕ}
    {V1 L1 xm θ1 u_m B_Z η ρ γ δ_gap δ₀ c_low : ℝ} {m : ℕ}
    (hindZu : iIndepFun Z_u μ) (hZu_meas : ∀ i, Measurable (Z_u i))
    (hZu_mean : ∀ i ∈ I, ∫ ω, Z_u i ω ∂μ = 0) (hZu_bdd : ∀ i ∈ I, ∀ ω, |Z_u i ω| ≤ 2 * u_m)
    (hBZ_def : B_Z = ∑ i ∈ I, ∫ ω, Z_u i ω ^ 2 ∂μ) (hBZ_low : (1 - η / 128) * V1 ≤ B_Z)
    (hV1_exp : Real.exp (Real.exp 1) < V1) (hV1_le : V1 ≤ ρ ^ (6 * m))
    (hL1_def : L1 = Real.log (Real.log V1)) (hxm_def : xm = Real.sqrt (2 * L1))
    (hθ1_eq : θ1 = Real.sqrt V1 * xm) (hu_def : u_m = θ1 * (m : ℝ) ^ (-δ₀))
    (hxm_ge : max 2 (16 / δ_gap) ≤ xm)
    (h2_small : xm ^ 4 * (m : ℝ) ^ (-δ₀) ≤
      min (min (1 / 24) (η / 512)) (min (δ_gap / 32) (1 / 36864)))
    (hc_low_def : c_low = (1 / 12 : ℝ) * (6 * Real.log ρ) ^ (-γ))
    (hγ_def : γ = (1 + (1 - η / 4) ^ 2) / 2) (hδ_gap_def : δ_gap = (1 - (1 - η / 4) ^ 2) / 2)
    (hη_pos : 0 < η) (hη_lt : η < 1 / 4) (hρ : 1 < ρ) (hm_pos : (0 : ℝ) < (m : ℝ)) :
    c_low * (m : ℝ) ^ (-γ) ≤ μ.real {ω | (1 - η / 2) * θ1 ≤ ∑ i ∈ I, Z_u i ω} := by
  have hV1_pos : 0 < V1 := lt_trans (Real.exp_pos _) hV1_exp
  have hL1_pos : 0 < L1 := hL1_def ▸ lt_trans zero_lt_one (one_lt_log_log_of_exp_exp_one_lt hV1_exp)
  have hxm_ge2 : 2 ≤ xm := (le_max_left _ _).trans hxm_ge
  have hxm_pos : 0 < xm := by linarith
  have hθ1_pos : 0 < θ1 := hθ1_eq ▸ mul_pos (Real.sqrt_pos.mpr hV1_pos) hxm_pos
  have hu_pos : 0 < u_m := hu_def ▸ mul_pos hθ1_pos (Real.rpow_pos_of_pos hm_pos _)
  have hδ_gap_pos : 0 < δ_gap := by rw [hδ_gap_def]; nlinarith
  have hγ_pos : 0 < γ := by rw [hγ_def]; nlinarith
  have hxm2_4 : xm ^ 2 ≤ xm ^ 4 := by
    nlinarith [sq_nonneg (xm ^ 2 - 2), show 4 ≤ xm ^ 2 by nlinarith [hxm_ge2]]
  have hxm1_4 : xm ≤ xm ^ 4 := (by nlinarith [hxm_ge2] : xm ≤ xm ^ 2).trans hxm2_4
  have hBZ_half : 1 / 2 * V1 ≤ B_Z :=
    (mul_le_mul_of_nonneg_right (by linarith : (1 / 2 : ℝ) ≤ 1 - η / 128) hV1_pos.le).trans hBZ_low
  have hBZ_pos : 0 < B_Z := lt_of_lt_of_le (by positivity) hBZ_half
  have hsqrt_BZ_low : (1 - η / 64) * Real.sqrt V1 ≤ Real.sqrt B_Z := by
    have hsq_η : (1 - η / 64) ^ 2 ≤ 1 - η / 128 := by
      have hnn : 0 ≤ η * (3 / 128 - η / 4096) := mul_nonneg hη_pos.le (by linarith)
      linarith [show (1 - η / 64) ^ 2 = 1 - η / 128 - η * (3 / 128 - η / 4096) by ring]
    refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
    rw [mul_pow, Real.sq_sqrt hV1_pos.le, Real.sq_sqrt hBZ_pos.le]
    exact (mul_le_mul_of_nonneg_right hsq_η hV1_pos.le).trans hBZ_low
  have hsqrt_half : (1 / 2 : ℝ) * Real.sqrt V1 ≤ Real.sqrt B_Z :=
    (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)).trans hsqrt_BZ_low
  let b_u : ℝ := 2 * u_m
  have hbu_pos : 0 < b_u := by dsimp only [b_u]; positivity
  let t_m : ℝ := (1 - η / 4) * xm / Real.sqrt B_Z
  have htm_pos : 0 < t_m := div_pos (mul_pos (by linarith) hxm_pos) (Real.sqrt_pos.mpr hBZ_pos)
  have htbu_bound : t_m * b_u ≤ 4 * (xm ^ 4 * (m : ℝ) ^ (-δ₀)) := by
    have hdiv_le : Real.sqrt V1 / Real.sqrt B_Z ≤ 2 :=
      (div_le_iff₀ (Real.sqrt_pos.mpr hBZ_pos)).mpr (by linarith)
    have h4_le : 2 * (1 - η / 4) * (Real.sqrt V1 / Real.sqrt B_Z) ≤ 4 :=
      (mul_le_mul (by linarith : 2 * (1 - η / 4) ≤ 2) hdiv_le
        (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (by norm_num)).trans_eq (by norm_num)
    have htbu_eq : t_m * b_u = 2 * (1 - η / 4) * (Real.sqrt V1 / Real.sqrt B_Z) *
        (xm ^ 2 * (m : ℝ) ^ (-δ₀)) := by
      dsimp only [t_m, b_u]; rw [hu_def, hθ1_eq]; field_simp [(Real.sqrt_pos.mpr hBZ_pos).ne']
    rw [htbu_eq]
    exact mul_le_mul h4_le (mul_le_mul_of_nonneg_right hxm2_4 (Real.rpow_nonneg hm_pos.le _))
      (by positivity) (by norm_num)
  have h2_1 := (h2_small.trans (min_le_left _ _)).trans (min_le_left _ _)
  have h2_2 := (h2_small.trans (min_le_left _ _)).trans (min_le_right _ _)
  have h2_3 := (h2_small.trans (min_le_right _ _)).trans (min_le_left _ _)
  have h2_4 := (h2_small.trans (min_le_right _ _)).trans (min_le_right _ _)
  have hbu_small : 9216 * b_u ≤ Real.sqrt B_Z := by
    calc 9216 * b_u = 36864 * (xm * (m : ℝ) ^ (-δ₀)) * (1 / 2 * Real.sqrt V1) := by
          dsimp only [b_u]; rw [hu_def, hθ1_eq]; ring
      _ ≤ 36864 * (xm ^ 4 * (m : ℝ) ^ (-δ₀)) * Real.sqrt B_Z :=
          mul_le_mul (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hxm1_4 (Real.rpow_nonneg hm_pos.le _)) (by norm_num))
            hsqrt_half (by positivity) (by positivity)
      _ ≤ 1 * Real.sqrt B_Z := mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
      _ = Real.sqrt B_Z := one_mul _
  have hekp := esscher_katz_petrov_finset_lower_bound hindZu hZu_meas hZu_mean hZu_bdd
    hbu_pos htm_pos (by linarith) hBZ_def hBZ_pos hbu_small
  have hthresh_ge : (1 - η / 2) * θ1 ≤ (1 - 2 * t_m * b_u) * t_m * B_Z := by
    have htm_BZ : t_m * B_Z = (1 - η / 4) * xm * Real.sqrt B_Z := by
      dsimp only [t_m]; nth_rw 2 [← Real.sq_sqrt hBZ_pos.le]
      field_simp [(Real.sqrt_pos.mpr hBZ_pos).ne']
    rw [mul_assoc, htm_BZ]
    have hcoef : 1 - η / 2 ≤ (1 - η / 64) * (1 - η / 4) * (1 - η / 64) := by
      have hη3 : η ^ 3 ≤ η ^ 2 := by
        linarith [mul_le_mul_of_nonneg_right (by linarith : η ≤ 1) (sq_nonneg η),
          show η * η ^ 2 = η ^ 3 by ring]
      linarith [sq_nonneg η, show (1 - η / 64) * (1 - η / 4) * (1 - η / 64) =
        1 - (9 / 32) * η + (33 / 4096) * η ^ 2 - (1 / 16384) * η ^ 3 by ring]
    calc (1 - η / 2) * θ1
        ≤ ((1 - η / 64) * (1 - η / 4) * (1 - η / 64)) * (Real.sqrt V1 * xm) := by
          rw [← hθ1_eq]; exact mul_le_mul_of_nonneg_right hcoef hθ1_pos.le
      _ = (1 - η / 64) * ((1 - η / 4) * xm * ((1 - η / 64) * Real.sqrt V1)) := by ring
      _ ≤ (1 - 2 * t_m * b_u) * ((1 - η / 4) * xm * Real.sqrt B_Z) :=
          mul_le_mul (by linarith)
            (mul_le_mul_of_nonneg_left hsqrt_BZ_low (mul_nonneg (by linarith) hxm_pos.le))
            (mul_nonneg (mul_nonneg (by linarith) hxm_pos.le)
              (mul_nonneg (by linarith) (Real.sqrt_nonneg _))) (by linarith)
  have hexp_ge :
      -γ * L1 ≤ -(1 / 2 + 4 / 3 * (t_m * b_u)) * t_m ^ 2 * B_Z - 2 * t_m * Real.sqrt B_Z := by
    have htm2_BZ : t_m ^ 2 * B_Z = 2 * (1 - η / 4) ^ 2 * L1 := by
      dsimp only [t_m]
      rw [hxm_def, div_pow, Real.sq_sqrt hBZ_pos.le, div_mul_cancel₀ _ hBZ_pos.ne',
        mul_pow, Real.sq_sqrt (by positivity)]; ring
    have htm_sqrt : 2 * t_m * Real.sqrt B_Z = 2 * (1 - η / 4) * xm := by
      dsimp only [t_m]; field_simp [(Real.sqrt_pos.mpr hBZ_pos).ne']
    rw [mul_assoc (-(1 / 2 + 4 / 3 * (t_m * b_u))), htm2_BZ, htm_sqrt]
    have hxm_L1 : 2 * (1 - η / 4) * xm ≤ (δ_gap / 2) * L1 := by
      have h16 := mul_le_mul_of_nonneg_left ((le_max_right _ _).trans hxm_ge) hδ_gap_pos.le
      rw [mul_div_cancel₀ _ hδ_gap_pos.ne'] at h16
      have hmul_xm := mul_le_mul_of_nonneg_right h16 hxm_pos.le
      rw [mul_assoc, ← sq, show xm ^ 2 = 2 * L1 by
        rw [hxm_def]; exact Real.sq_sqrt (mul_nonneg (by norm_num) hL1_pos.le)] at hmul_xm
      linarith [mul_le_mul_of_nonneg_right (by linarith : 2 * (1 - η / 4) ≤ 2) hxm_pos.le]
    have htbu_L1 : 4 / 3 * (t_m * b_u) * (2 * (1 - η / 4) ^ 2 * L1) ≤ (δ_gap / 2) * L1 := by
      have hsq1 : (1 - η / 4) ^ 2 ≤ 1 := by
        have hnn : 0 ≤ η / 4 * (2 - η / 4) := mul_nonneg (by linarith) (by linarith)
        linarith [show (1 - η / 4) ^ 2 = 1 - η / 4 * (2 - η / 4) by ring]
      have h1 : 4 / 3 * (t_m * b_u) * (2 * (1 - η / 4) ^ 2) ≤ 4 / 3 * (t_m * b_u) * 2 :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      calc 4 / 3 * (t_m * b_u) * (2 * (1 - η / 4) ^ 2 * L1)
          = (4 / 3 * (t_m * b_u) * (2 * (1 - η / 4) ^ 2)) * L1 := by ring
        _ ≤ (δ_gap / 2) * L1 := mul_le_mul_of_nonneg_right (by linarith) hL1_pos.le
    rw [hδ_gap_def] at htbu_L1 hxm_L1
    rw [hγ_def]
    linarith
  have hexp_m : c_low * (m : ℝ) ^ (-γ) ≤ (1 / 12 : ℝ) * Real.exp (-γ * L1) := by
    have hlogV1_pos : 0 < Real.log V1 := lt_trans (Real.exp_pos 1)
      ((Real.lt_log_iff_exp_lt (lt_trans (Real.exp_pos _) hV1_exp)).mpr hV1_exp)
    have hlogV1_le : Real.log V1 ≤ 6 * Real.log ρ * (m : ℝ) :=
      (Real.log_le_log (lt_trans (Real.exp_pos _) hV1_exp) hV1_le).trans_eq
        (by rw [Real.log_pow]; push_cast; ring)
    rw [hc_low_def, hL1_def,
      show Real.exp (-γ * Real.log (Real.log V1)) = (Real.log V1) ^ (-γ) by
        rw [Real.rpow_def_of_pos hlogV1_pos]; congr 1; ring]
    calc (1 / 12 : ℝ) * (6 * Real.log ρ) ^ (-γ) * (m : ℝ) ^ (-γ)
        = (1 / 12 : ℝ) * (6 * Real.log ρ * (m : ℝ)) ^ (-γ) := by
          rw [mul_assoc,
            ← Real.mul_rpow (mul_nonneg (by norm_num) (Real.log_pos hρ).le) hm_pos.le]
      _ ≤ (1 / 12 : ℝ) * (Real.log V1) ^ (-γ) := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos hlogV1_pos hlogV1_le (by linarith)) (by norm_num)
  exact hexp_m.trans ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_ge)
    (by norm_num)).trans (hekp.trans (measureReal_mono fun _ hω ↦ hthresh_ge.trans hω)))

private lemma wittmann_lower_block_prob_bound {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X' : ℕ → Ω → ℝ} {sSq : ℕ → ℝ} {nSeq : ℕ → ℕ}
    {α η ρ γ γ' δ_gap δ₀ c_low : ℝ} {m : ℕ}
    (hind' : iIndepFun X' μ) (hX'_meas : ∀ i, Measurable (X' i))
    (hmean' : ∀ i, ∫ ω, X' i ω ∂μ = 0) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hint' : ∀ i, Integrable (fun ω ↦ |X' i ω| ^ (2 + α)) μ)
    (hsSq_diff : sSq (nSeq (m + 1)) - sSq (nSeq m) =
      ∑ i ∈ Finset.Ico (nSeq m) (nSeq (m + 1)), ∫ ω, X' i ω ^ 2 ∂μ)
    (hη_pos : 0 < η) (hη_lt : η < 1 / 4) (hρ_def : ρ = (8 / η) ^ 2)
    (hγ_def : γ = (1 + (1 - η / 4) ^ 2) / 2) (hγ'_def : γ' = (1 + γ) / 2)
    (hδ_gap_def : δ_gap = (1 - (1 - η / 4) ^ 2) / 2) (hδ₀_def : δ₀ = (1 - γ) / (4 * (2 + α)))
    (hc_low_def : c_low = (1 / 12 : ℝ) * (6 * Real.log ρ) ^ (-γ))
    (hm1 : 1 ≤ m) (hhigh_m : sSq (nSeq m) ≤ ρ ^ (2 * m + 1))
    (hlow_m1 : ρ ^ (2 * (m + 1)) ≤ sSq (nSeq (m + 1)))
    (hhigh_m1 : sSq (nSeq (m + 1)) ≤ ρ ^ (2 * (m + 1) + 1))
    (hV1_exp : Real.exp (Real.exp 1) < sSq (nSeq (m + 1)))
    (hxm_ge : max 2 (16 / δ_gap) ≤ Real.sqrt (2 * Real.log (Real.log (sSq (nSeq (m + 1))))))
    (h1_small : (Real.sqrt (2 * Real.log (Real.log (sSq (nSeq (m + 1)))))) ^ 4 * (m : ℝ) ^ (-γ) ≤
      (η / 256) / c_low)
    (h2_small : (Real.sqrt (2 * Real.log (Real.log (sSq (nSeq (m + 1)))))) ^ 4 * (m : ℝ) ^ (-δ₀) ≤
      min (min (1 / 24) (η / 512)) (min (δ_gap / 32) (1 / 36864)))
    (hm_γ_small : (m : ℝ) ^ (-γ) ≤ η / c_low) :
    let I := Finset.Ico (nSeq m) (nSeq (m + 1))
    let θ1 := wittmannScale sSq (nSeq (m + 1))
    let a_m := θ1 ^ (-(2 + α)) * ∑ i ∈ I, ∫ ω, |X' i ω| ^ (2 + α) ∂μ
    (c_low / 2) * (m : ℝ) ^ (-γ') ≤ μ.real {ω | (1 - η) * θ1 ≤ ∑ i ∈ I, X' i ω} + a_m := by
  intro I θ1 a_m
  let d : ℕ → ℝ := fun i ↦ ∫ ω, |X' i ω| ^ (2 + α) ∂μ
  have hd_nn (i : ℕ) : 0 ≤ d i := integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have ha_nn : 0 ≤ a_m :=
    mul_nonneg (Real.rpow_nonneg (wittmannScale_nonneg _ _) _) (Finset.sum_nonneg fun i _ ↦ hd_nn i)
  let E_m : Set Ω := {ω | (1 - η) * θ1 ≤ ∑ i ∈ I, X' i ω}
  by_cases hbad : (c_low / 2) * (m : ℝ) ^ (-γ') < a_m
  · linarith [measureReal_nonneg (μ := μ) (s := E_m)]
  have ha_good : a_m ≤ (c_low / 2) * (m : ℝ) ^ (-γ') := not_lt.mp hbad
  have hρ : 1 < ρ := by rw [hρ_def]; nlinarith [(lt_div_iff₀ hη_pos).mpr (by linarith : 32 * η < 8)]
  have hγ_lt_one : γ < 1 := by rw [hγ_def]; nlinarith
  have hδ₀_pos : 0 < δ₀ := by rw [hδ₀_def]; exact div_pos (by linarith) (by positivity)
  have hc_low_pos : 0 < c_low := by
    rw [hc_low_def]
    exact mul_pos (by norm_num) (Real.rpow_pos_of_pos (mul_pos (by norm_num) (Real.log_pos hρ)) _)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
  let V1 : ℝ := sSq (nSeq (m + 1))
  let L1 : ℝ := Real.log (Real.log V1)
  let xm : ℝ := Real.sqrt (2 * L1)
  have hV1_pos : 0 < V1 := lt_trans (Real.exp_pos _) hV1_exp
  have hL1_pos : 0 < L1 := lt_trans zero_lt_one (one_lt_log_log_of_exp_exp_one_lt hV1_exp)
  have hθ1_pos : 0 < θ1 := wittmannScale_pos_of_exp_exp_one_lt hV1_exp
  have hxm_ge2 : 2 ≤ xm := (le_max_left _ _).trans hxm_ge
  have hxm2_4 : xm ^ 2 ≤ xm ^ 4 := by
    nlinarith [sq_nonneg (xm ^ 2 - 2), show 4 ≤ xm ^ 2 by nlinarith [hxm_ge2]]
  have hθ1_sq : θ1 ^ 2 = V1 * xm ^ 2 := by
    dsimp only [θ1, xm, L1, V1]
    rw [sq_wittmannScale_of_exp_exp_one_lt hV1_exp,
      Real.sq_sqrt (mul_nonneg (by norm_num) hL1_pos.le)]; ring
  have hθ1_eq : θ1 = Real.sqrt V1 * xm :=
    (sq_eq_sq₀ hθ1_pos.le (mul_nonneg (Real.sqrt_nonneg _) (by linarith))).mp
      (by rw [hθ1_sq, mul_pow, Real.sq_sqrt hV1_pos.le])
  let u_m : ℝ := θ1 * (m : ℝ) ^ (-δ₀)
  have hu_pos : 0 < u_m := mul_pos hθ1_pos (Real.rpow_pos_of_pos hm_pos _)
  have hm_a_bound (p : ℝ) (hp : p ≤ 2 + α) :
      (m : ℝ) ^ (δ₀ * p) * a_m ≤ (c_low / 2) * (m : ℝ) ^ (-γ) := by
    have h1 : (m : ℝ) ^ (δ₀ * p) ≤ (m : ℝ) ^ (δ₀ * (2 + α)) :=
      Real.rpow_le_rpow_of_exponent_le hm_ge1 (mul_le_mul_of_nonneg_left hp hδ₀_pos.le)
    have h2 : δ₀ * (2 + α) - γ' ≤ -γ := by
      have hprod : δ₀ * (2 + α) = (1 - γ) / 4 := by
        rw [hδ₀_def]; field_simp [show (2 : ℝ) + α ≠ 0 by linarith]
      rw [hprod, hγ'_def]; linarith
    calc (m : ℝ) ^ (δ₀ * p) * a_m
        ≤ (m : ℝ) ^ (δ₀ * (2 + α)) * ((c_low / 2) * (m : ℝ) ^ (-γ')) :=
          mul_le_mul h1 ha_good ha_nn (Real.rpow_nonneg hm_pos.le _)
      _ = (c_low / 2) * (m : ℝ) ^ (δ₀ * (2 + α) - γ') := by
          rw [mul_left_comm, ← Real.rpow_add hm_pos, sub_eq_add_neg]
      _ ≤ (c_low / 2) * (m : ℝ) ^ (-γ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hm_ge1 h2) (by positivity)
  let Z_u : ℕ → Ω → ℝ := fun i ↦ truncClosedBallCentered μ u_m (X' i)
  have hZu_meas (i : ℕ) : Measurable (Z_u i) :=
    measurable_truncClosedBallCentered μ u_m (hX'_meas i)
  have hindZu : iIndepFun Z_u μ := hind'.truncClosedBallCentered_comp u_m
  have hbu (i : ℕ) :=
    truncClosedBallCentered_bounds (hX'_meas i) (hmean' i) hα0 hα1 (hint' i) hu_pos
  let B_Z : ℝ := ∑ i ∈ I, ∫ ω, Z_u i ω ^ 2 ∂μ
  have hinc_var : (1 - η / 256) * V1 ≤ sSq (nSeq (m + 1)) - sSq (nSeq m) := by
    have hpow_eq : ρ ^ (2 * m + 1) = (1 / ρ) * ρ ^ (2 * (m + 1)) := by
      have hρ_ne : ρ ≠ 0 := by linarith
      calc ρ ^ (2 * m + 1)
          = (1 / ρ) * (ρ * ρ ^ (2 * m + 1)) := by
            rw [one_div, inv_mul_cancel_left₀ hρ_ne]
        _ = (1 / ρ) * ρ ^ (2 * (m + 1)) := by
            rw [← pow_succ', show 2 * (m + 1) = 2 * m + 1 + 1 by omega]
    have hsm_le : sSq (nSeq m) ≤ (1 / ρ) * V1 :=
      hhigh_m.trans (hpow_eq.le.trans (mul_le_mul_of_nonneg_left hlow_m1 (by positivity)))
    have hρ_inv : 1 / ρ ≤ η / 256 := by
      rw [show 1 / ρ = η ^ 2 / 64 by rw [hρ_def]; field_simp [hη_pos.ne']; ring]
      linarith [mul_le_mul_of_nonneg_right hη_lt.le hη_pos.le]
    have hle := hsm_le.trans (mul_le_mul_of_nonneg_right hρ_inv hV1_pos.le)
    dsimp only [V1] at hle ⊢; linarith
  have hd_eq : ∑ i ∈ I, d i = a_m * θ1 ^ (2 + α) := by
    dsimp only [a_m, d]
    rw [mul_comm (θ1 ^ (-(2 + α))), mul_assoc, ← Real.rpow_add hθ1_pos,
      neg_add_cancel, Real.rpow_zero, mul_one]
  have hloss_Z : (sSq (nSeq (m + 1)) - sSq (nSeq m)) - B_Z ≤ (η / 256) * V1 := by
    rw [hsSq_diff, ← Finset.sum_sub_distrib]
    have hle1 : ∑ i ∈ I, (∫ ω, X' i ω ^ 2 ∂μ - ∫ ω, Z_u i ω ^ 2 ∂μ) ≤
        2 * u_m ^ (-α) * ∑ i ∈ I, d i := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ ↦ (hbu i).2.2.2.2.2.1
    have hu_rpow : u_m ^ (-α) = θ1 ^ (-α) * (m : ℝ) ^ (δ₀ * α) := by
      dsimp only [u_m]
      rw [Real.mul_rpow hθ1_pos.le (Real.rpow_nonneg hm_pos.le _),
        ← Real.rpow_mul hm_pos.le, neg_mul_neg]
    have hθ_comb : θ1 ^ (-α) * θ1 ^ (2 + α) = V1 * xm ^ 2 := by
      rw [← Real.rpow_add hθ1_pos, show -α + (2 + α) = (2 : ℝ) by ring, Real.rpow_two, hθ1_sq]
    have hc_h1 : c_low * (xm ^ 4 * (m : ℝ) ^ (-γ)) ≤ η / 256 := by
      have hmul := mul_le_mul_of_nonneg_left
        (show xm ^ 4 * (m : ℝ) ^ (-γ) ≤ (η / 256) / c_low from h1_small) hc_low_pos.le
      rwa [mul_div_cancel₀ _ hc_low_pos.ne'] at hmul
    calc ∑ i ∈ I, (∫ ω, X' i ω ^ 2 ∂μ - ∫ ω, Z_u i ω ^ 2 ∂μ)
        ≤ 2 * ((m : ℝ) ^ (δ₀ * α) * a_m) * (xm ^ 2 * V1) :=
          hle1.trans_eq (by rw [hd_eq, hu_rpow, show 2 * (θ1 ^ (-α) * (m : ℝ) ^ (δ₀ * α)) *
            (a_m * θ1 ^ (2 + α)) = 2 * ((m : ℝ) ^ (δ₀ * α) * a_m) *
            (θ1 ^ (-α) * θ1 ^ (2 + α)) by ring, hθ_comb]; ring)
      _ ≤ 2 * ((c_low / 2) * (m : ℝ) ^ (-γ)) * (xm ^ 4 * V1) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hm_a_bound α (by linarith)) (by norm_num))
            (mul_le_mul_of_nonneg_right hxm2_4 hV1_pos.le) (by positivity) (by positivity)
      _ = (c_low * (xm ^ 4 * (m : ℝ) ^ (-γ))) * V1 := by ring
      _ ≤ (η / 256) * V1 := mul_le_mul_of_nonneg_right hc_h1 hV1_pos.le
  have hBZ_low : (1 - η / 128) * V1 ≤ B_Z := by linarith
  have hV1_le : V1 ≤ ρ ^ (6 * m) := hhigh_m1.trans (pow_le_pow_right₀ hρ.le (by omega))
  have hZu_tail_ge : c_low * (m : ℝ) ^ (-γ) ≤
      μ.real {ω | (1 - η / 2) * θ1 ≤ ∑ i ∈ I, Z_u i ω} :=
    wittmann_lower_esscher_tail_bound hindZu hZu_meas
      (fun i _ ↦ (hbu i).2.2.2.1) (fun i _ ω ↦ (hbu i).2.2.1 ω) rfl hBZ_low hV1_exp hV1_le
      rfl rfl hθ1_eq rfl hxm_ge h2_small hc_low_def hγ_def hδ_gap_def hη_pos hη_lt hρ hm_pos
  let Out_u : Set Ω := {ω | ∃ i ∈ I, u_m < |X' i ω|}
  have hOut_u_le : μ.real Out_u ≤ (c_low / 2) * (m : ℝ) ^ (-γ) := by
    rw [show Out_u = ⋃ i ∈ I, {ω | u_m < |X' i ω|} by ext ω; simp [Out_u]]
    calc μ.real (⋃ i ∈ I, {ω | u_m < |X' i ω|})
        ≤ u_m ^ (-(2 + α)) * ∑ i ∈ I, d i := by
          rw [Finset.mul_sum]
          exact (measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun i _ ↦ (hbu i).1)
      _ = (m : ℝ) ^ (δ₀ * (2 + α)) * a_m := by
          dsimp only [u_m, a_m, d]
          rw [Real.mul_rpow hθ1_pos.le (Real.rpow_nonneg hm_pos.le _),
            ← Real.rpow_mul hm_pos.le, neg_mul_neg]; ring
      _ ≤ (c_low / 2) * (m : ℝ) ^ (-γ) := hm_a_bound (2 + α) le_rfl
  have hshift_u : |∑ i ∈ I, ∫ ω', truncClosedBall u_m (X' i ω') ∂μ| ≤ (η / 2) * θ1 := by
    have hc_γ : (c_low / 2) * (m : ℝ) ^ (-γ) ≤ η / 2 := by
      have hmul := mul_le_mul_of_nonneg_left hm_γ_small hc_low_pos.le
      rw [mul_div_cancel₀ _ hc_low_pos.ne'] at hmul; linarith
    calc |∑ i ∈ I, ∫ ω', truncClosedBall u_m (X' i ω') ∂μ|
        ≤ u_m ^ (-(1 + α)) * ∑ i ∈ I, d i := by
          rw [Finset.mul_sum]
          exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ (hbu i).2.1)
      _ = ((m : ℝ) ^ (δ₀ * (1 + α)) * a_m) * θ1 := by
          rw [hd_eq]; dsimp only [u_m]
          rw [Real.mul_rpow hθ1_pos.le (Real.rpow_nonneg hm_pos.le _),
            ← Real.rpow_mul hm_pos.le, neg_mul_neg]
          have hθp : θ1 ^ (-(1 + α)) * θ1 ^ (2 + α) = θ1 := by
            rw [← Real.rpow_add hθ1_pos, show -(1 + α) + (2 + α) = (1 : ℝ) by ring, Real.rpow_one]
          calc θ1 ^ (-(1 + α)) * (m : ℝ) ^ (δ₀ * (1 + α)) * (a_m * θ1 ^ (2 + α))
              = ((m : ℝ) ^ (δ₀ * (1 + α)) * a_m) * (θ1 ^ (-(1 + α)) * θ1 ^ (2 + α)) := by ring
            _ = ((m : ℝ) ^ (δ₀ * (1 + α)) * a_m) * θ1 := by rw [hθp]
      _ ≤ (η / 2) * θ1 :=
          mul_le_mul_of_nonneg_right ((hm_a_bound (1 + α) (by linarith)).trans hc_γ) hθ1_pos.le
  have hinc_sub : {ω | (1 - η / 2) * θ1 ≤ ∑ i ∈ I, Z_u i ω} ⊆ E_m ∪ Out_u := by
    intro ω hω
    by_cases hout : ω ∈ Out_u
    · exact Or.inr hout
    · refine Or.inl ?_
      have hle_u : ∀ i ∈ I, |X' i ω| ≤ u_m := fun i hi ↦ by
        by_contra hgt; exact hout ⟨i, hi, lt_of_not_ge hgt⟩
      have hsum_X : ∑ i ∈ I, X' i ω =
          ∑ i ∈ I, Z_u i ω + ∑ i ∈ I, ∫ ω', truncClosedBall u_m (X' i ω') ∂μ := by
        rw [Finset.sum_congr rfl fun i hi ↦
          (truncClosedBall_of_le (by simpa [Real.norm_eq_abs] using hle_u i hi)).symm]
        dsimp only [Z_u]; simp only [truncClosedBallCentered_apply, Finset.sum_sub_distrib]; ring
      simp only [E_m, Set.mem_ofPred_eq] at hω ⊢; linarith [(abs_le.mp hshift_u).1]
  have hprob_u : c_low * (m : ℝ) ^ (-γ) ≤ μ.real E_m + (c_low / 2) * (m : ℝ) ^ (-γ) :=
    hZu_tail_ge.trans ((measureReal_mono hinc_sub).trans
      ((measureReal_union_le _ _).trans (add_le_add_right hOut_u_le (μ.real E_m))))
  have hm_γ'_le : (m : ℝ) ^ (-γ') ≤ (m : ℝ) ^ (-γ) :=
    Real.rpow_le_rpow_of_exponent_le hm_ge1 (by rw [hγ'_def]; linarith)
  linarith [ha_nn, mul_le_mul_of_nonneg_left hm_γ'_le (half_pos hc_low_pos).le]

end LowerBlockHelpers

/-! ### 3. Wittmann's lower and exact LIL theorems -/

namespace iIndepFun

section WittmannExactLil

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : ℕ → Ω → ℝ} {α : ℝ}
  (hind : iIndepFun X μ) (hX : ∀ i, AEMeasurable (X i) μ)
  (hmean : ∀ i, ∫ ω, X i ω ∂μ = 0) (hα0 : 0 < α) (hα1 : α ≤ 1)
  (hint : ∀ i, Integrable (fun ω ↦ |X i ω| ^ (2 + α)) μ)
  (hs_top : Tendsto (fun n ↦ ∑ i ∈ Finset.range n, ∫ ω, X i ω ^ 2 ∂μ) atTop atTop)
  (hs_bdd : Filter.IsBoundedUnder (· ≤ ·) atTop
    (fun n ↦ Real.sqrt (∑ i ∈ Finset.range (n + 1), ∫ ω, X i ω ^ 2 ∂μ) /
      Real.sqrt (∑ i ∈ Finset.range n, ∫ ω, X i ω ^ 2 ∂μ)))
  (hs_ratio : Filter.limsup
    (fun n ↦ Real.sqrt (∑ i ∈ Finset.range (n + 1), ∫ ω, X i ω ^ 2 ∂μ) /
      Real.sqrt (∑ i ∈ Finset.range n, ∫ ω, X i ω ^ 2 ∂μ)) atTop ≤ 1)
  (hs_summ : ∃ N : ℕ, Real.exp (Real.exp 1) < (∑ i ∈ Finset.range N, ∫ ω, X i ω ^ 2 ∂μ) ∧
    Summable (fun k : ℕ ↦
      (wittmannScale (fun n ↦ ∑ i ∈ Finset.range n, ∫ ω, X i ω ^ 2 ∂μ) (k + N)) ^ (-(2 + α)) *
        ∫ ω, |X (k + N) ω| ^ (2 + α) ∂μ))

include hind hX hmean hα0 hα1 hint hs_top hs_bdd hs_ratio hs_summ

private lemma ae_frequently_sum_ge_one_sub_mul_wittmannScale {ε₀ : ℝ}
    (hε₀_pos : 0 < ε₀) (hε₀_lt : ε₀ < 1 / 2) :
    ∀ᵐ ω ∂μ, ∃ᶠ n in atTop,
      (1 - ε₀) * wittmannScale (fun m ↦ ∑ i ∈ Finset.range m, ∫ ω', X i ω' ^ 2 ∂μ) n ≤
        ∑ i ∈ Finset.range n, X i ω := by
  let sSq : ℕ → ℝ := fun m ↦ ∑ i ∈ Finset.range m, ∫ ω', X i ω' ^ 2 ∂μ
  let θ : ℕ → ℝ := wittmannScale sSq
  have hs_mono : Monotone sSq := fun m n hmn ↦
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hmn)
      fun _ _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hs_div : Tendsto (fun n ↦ sSq (n + 1) / sSq n) atTop (𝓝 1) :=
    tendsto_div_succ_of_limsup_sqrt_div_le_one hs_mono hs_top hs_bdd hs_ratio
  let X' : ℕ → Ω → ℝ := fun i ↦ (hX i).mk (X i)
  have hX'_meas (i : ℕ) : Measurable (X' i) := (hX i).measurable_mk
  have hX'_ae (i : ℕ) : X' i =ᵐ[μ] X i := (hX i).ae_eq_mk.symm
  have hind' : iIndepFun X' μ := hind.congr fun i ↦ (hX i).ae_eq_mk
  have hmean' (i : ℕ) : ∫ ω, X' i ω ∂μ = 0 := (integral_congr_ae (hX'_ae i)).trans (hmean i)
  have hsq_eq (i : ℕ) : ∫ ω, X' i ω ^ 2 ∂μ = ∫ ω, X i ω ^ 2 ∂μ :=
    integral_congr_ae ((hX'_ae i).mono fun _ h ↦ by dsimp only; rw [h])
  have hrpow_eq (i : ℕ) : ∫ ω, |X' i ω| ^ (2 + α) ∂μ = ∫ ω, |X i ω| ^ (2 + α) ∂μ :=
    integral_congr_ae ((hX'_ae i).mono fun _ h ↦ by dsimp only; rw [h])
  have hint' (i : ℕ) : Integrable (fun ω ↦ |X' i ω| ^ (2 + α)) μ :=
    (hint i).congr ((hX'_ae i).symm.mono fun _ h ↦ by dsimp only; rw [h])
  let d : ℕ → ℝ := fun i ↦ ∫ ω, |X' i ω| ^ (2 + α) ∂μ
  have hd_nn (i : ℕ) : 0 ≤ d i := integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  let η : ℝ := ε₀ / 2
  have hη_pos : 0 < η := half_pos hε₀_pos
  have hη_lt : η < 1 / 4 := by dsimp only [η]; linarith
  let ρ : ℝ := (8 / η) ^ 2
  have hρ : 1 < ρ := by
    have h32 : 32 < 8 / η := (lt_div_iff₀ hη_pos).mpr (by linarith)
    dsimp only [ρ]; nlinarith
  obtain ⟨N₀, hN₀_exp, hN₀_summ⟩ := hs_summ
  have hN₀_summ' : Summable (fun j : ℕ ↦ θ (j + N₀) ^ (-(2 + α)) * d (j + N₀)) :=
    hN₀_summ.congr fun j ↦ by dsimp only [θ, sSq, d]; rw [hrpow_eq]
  obtain ⟨nSeq, hn_mono, hn_top, hlow, hev_seq⟩ :=
    exists_geometric_subseq_of_tendsto_div_succ hρ hs_mono hs_top hs_div
  obtain ⟨K_seq, hK_seq⟩ := eventually_atTop.mp
    ((eventually_ge_atTop 1).and <| (hn_top.eventually_ge_atTop N₀).and <|
      hev_seq.and ((tendsto_add_atTop_nat 1).eventually hev_seq))
  let I_blk : ℕ → Finset ℕ := fun m ↦ Finset.Ico (nSeq m) (nSeq (m + 1))
  let a_blk : ℕ → ℝ := fun m ↦ θ (nSeq (m + 1)) ^ (-(2 + α)) * ∑ i ∈ I_blk m, d i
  have ha_nn (m : ℕ) : 0 ≤ a_blk m :=
    mul_nonneg (Real.rpow_nonneg (wittmannScale_nonneg _ _) _)
      (Finset.sum_nonneg fun i _ ↦ hd_nn i)
  have ha_summ : Summable (fun k : ℕ ↦ a_blk (k + K_seq)) := by
    have hpref := summable_wittmann_block_prefix_rpow hρ hα0 hs_mono hd_nn hn_mono hN₀_exp
      (hK_seq K_seq le_rfl).2.1 hlow (fun k hk ↦ (hK_seq k hk).2.2.1.1) hN₀_summ'
    refine Summable.of_nonneg_of_le (fun k ↦ ha_nn (k + K_seq)) (fun k ↦ ?_)
      (hpref.comp_injective (add_left_injective 1))
    dsimp only [Function.comp_apply, a_blk, θ]
    rw [show k + 1 + K_seq = k + K_seq + 1 by omega]
    exact mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg
        (fun i hi ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2) fun _ _ _ ↦ hd_nn _)
      (Real.rpow_nonneg (wittmannScale_nonneg _ _) _)
  let γ : ℝ := (1 + (1 - η / 4) ^ 2) / 2
  let δ_gap : ℝ := (1 - (1 - η / 4) ^ 2) / 2
  have hδ_gap_pos : 0 < δ_gap := by dsimp only [δ_gap]; nlinarith
  have hγ_pos : 0 < γ := by dsimp only [γ]; nlinarith
  have hγ_lt_one : γ < 1 := by dsimp only [γ]; nlinarith
  let γ' : ℝ := (1 + γ) / 2
  have hγ'_lt_one : γ' < 1 := by dsimp only [γ']; linarith
  let δ₀ : ℝ := (1 - γ) / (4 * (2 + α))
  have hδ₀_pos : 0 < δ₀ := div_pos (by linarith) (by positivity)
  let c_low : ℝ := (1 / 12 : ℝ) * (6 * Real.log ρ) ^ (-γ)
  have hc_low_pos : 0 < c_low :=
    mul_pos (by norm_num) (Real.rpow_pos_of_pos (mul_pos (by norm_num) (Real.log_pos hρ)) _)
  let V1 : ℕ → ℝ := fun m ↦ sSq (nSeq (m + 1))
  let xm : ℕ → ℝ := fun m ↦ Real.sqrt (2 * Real.log (Real.log (V1 m)))
  have hV1_top : Tendsto V1 atTop atTop := hs_top.comp (hn_top.comp (tendsto_add_atTop_nat 1))
  have hxm_top : Tendsto xm atTop atTop :=
    Real.tendsto_sqrt_atTop.comp
      (((Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).comp hV1_top).const_mul_atTop
        (by norm_num))
  have hV1_high (m : ℕ) (hm : K_seq ≤ m) : V1 m ≤ ρ ^ (6 * m) := by
    have hk_ev : sSq (nSeq (m + 1)) ≤ ρ ^ (2 * (m + 1) + 1) ∧ nSeq (m + 1) < nSeq (m + 2) :=
      (hK_seq m hm).2.2.2
    have hm1 : 1 ≤ m := (hK_seq m hm).1
    exact hk_ev.1.trans (pow_le_pow_right₀ hρ.le (by omega))
  have h1_zero := wittmann_xm4_rpow_zero hρ hγ_pos hV1_top hV1_high
  have h2_zero := wittmann_xm4_rpow_zero hρ hδ₀_pos hV1_top hV1_high
  have hm_γ_zero : Tendsto (fun m : ℕ ↦ (m : ℝ) ^ (-γ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hγ_pos).comp tendsto_natCast_atTop_atTop
  obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp <|
    (eventually_ge_atTop (K_seq + 2)).and <|
    (hV1_top.eventually_gt_atTop (Real.exp (Real.exp 1))).and <|
    (hxm_top.eventually_ge_atTop (max 2 (16 / δ_gap))).and <|
    (h1_zero.eventually (Iic_mem_nhds (div_pos (by positivity : 0 < η / 256) hc_low_pos))).and <|
    (h2_zero.eventually (Iic_mem_nhds (lt_min (lt_min (by norm_num : (0 : ℝ) < 1 / 24)
      (by positivity : 0 < η / 512)) (lt_min (by positivity : 0 < δ_gap / 32)
      (by norm_num : (0 : ℝ) < 1 / 36864))))).and
    (hm_γ_zero.eventually (Iic_mem_nhds (div_pos hη_pos hc_low_pos)))
  let E_X : ℕ → Set Ω := fun m ↦ {ω | (1 - η) * θ (nSeq (m + 1)) ≤ ∑ i ∈ I_blk m, X' i ω}
  have h_block_bound (m : ℕ) (hm : M₁ ≤ m) :
      (c_low / 2) * (m : ℝ) ^ (-γ') ≤ μ.real (E_X m) + a_blk m := by
    obtain ⟨hm_ge, hV1_exp, hxm_ge, h1_small, h2_small, hm_γ_small⟩ := hM₁ m hm
    have hsSq_diff : sSq (nSeq (m + 1)) - sSq (nSeq m) =
        ∑ i ∈ I_blk m, ∫ ω, X' i ω ^ 2 ∂μ := by
      dsimp only [sSq, I_blk]; rw [← Finset.sum_Ico_eq_sub _ (hn_mono (Nat.le_succ m))]
      exact Finset.sum_congr rfl fun i _ ↦ (hsq_eq i).symm
    have hk_ev1 : sSq (nSeq (m + 1)) ≤ ρ ^ (2 * (m + 1) + 1) ∧ nSeq (m + 1) < nSeq (m + 2) :=
      (hK_seq m (by omega)).2.2.2
    exact wittmann_lower_block_prob_bound hind' hX'_meas hmean' hα0 hα1 hint' hsSq_diff
      hη_pos hη_lt rfl rfl rfl rfl rfl rfl (by omega) (hK_seq m (by omega)).2.2.1.1 (hlow (m + 1))
      hk_ev1.1 hV1_exp hxm_ge h1_small h2_small hm_γ_small
  have hdiv_EX : (∑' k : ℕ, μ (E_X (k + K_seq))) = ∞ := by
    by_contra hne_top
    have hM1_ge : K_seq ≤ M₁ := by have := (hM₁ M₁ le_rfl).1; omega
    have hsumm_EX_M₁ : Summable (fun k : ℕ ↦ μ.real (E_X (k + M₁))) := by
      have h1 : Summable (fun k : ℕ ↦ μ.real (E_X (k + (M₁ - K_seq) + K_seq))) :=
        (summable_nat_add_iff (M₁ - K_seq)).mpr
          (NNReal.summable_coe.mpr (ENNReal.summable_toNNReal_of_tsum_ne_top hne_top))
      exact h1.congr fun k ↦ congrArg (fun n ↦ μ.real (E_X n)) (by omega)
    have ha_M₁ : Summable (fun k : ℕ ↦ a_blk (k + M₁)) :=
      ((summable_nat_add_iff (M₁ - K_seq)).mpr ha_summ).congr fun k ↦
        congrArg a_blk (by omega)
    have hγ'_summ_shift : Summable (fun k : ℕ ↦ (c_low / 2) * ((k + M₁ : ℕ) : ℝ) ^ (-γ')) :=
      Summable.of_nonneg_of_le (fun _ ↦ by positivity)
        (fun k ↦ h_block_bound (k + M₁) (Nat.le_add_left M₁ k)) (hsumm_EX_M₁.add ha_M₁)
    have hγ'_summ : Summable (fun m : ℕ ↦ (m : ℝ) ^ (-γ')) :=
      (summable_nat_add_iff M₁).mp
        ((hγ'_summ_shift.mul_left (c_low / 2)⁻¹).congr fun _ ↦
          inv_mul_cancel_left₀ (half_pos hc_low_pos).ne' _)
    exact mt Real.summable_nat_rpow_inv.mp (not_lt.mpr hγ'_lt_one.le)
      (hγ'_summ.congr fun m ↦ Real.rpow_neg (Nat.cast_nonneg m) γ')
  have hmeas_EX (k : ℕ) : MeasurableSet (E_X (k + K_seq)) :=
    measurableSet_le measurable_const (Finset.measurable_sum _ fun i _ ↦ hX'_meas i)
  have hpair_EX : Pairwise (fun i j ↦ IndepSet (E_X (i + K_seq)) (E_X (j + K_seq)) μ) := by
    intro i j hij
    refine indepSet_sum_ge_of_disjoint hind' hX'_meas
      (Finset.disjoint_left.mpr fun x hxi hxj ↦ ?_) _ _
    simp only [I_blk, Finset.mem_Ico] at hxi hxj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have := hn_mono (show i + K_seq + 1 ≤ j + K_seq by omega); omega
    · have := hn_mono (show j + K_seq + 1 ≤ i + K_seq by omega); omega
  have hbc2 : ∀ᵐ ω ∂μ, ∀ N : ℕ, ∃ k ≥ N, ω ∈ E_X (k + K_seq) := by
    have hmeas_ls : MeasurableSet (limsup (fun k ↦ E_X (k + K_seq)) atTop) := by
      rw [limsup_eq_iInf_iSup_of_nat]; simp only [iInf_eq_iInter, iSup_eq_iUnion]
      exact MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun _ ↦
        MeasurableSet.iUnion fun _ ↦ hmeas_EX _
    have hcompl : μ (limsup (fun k ↦ E_X (k + K_seq)) atTop)ᶜ = 0 := by
      rw [measure_compl hmeas_ls (measure_ne_top μ _),
        measure_limsup_eq_one_of_pairwise_indepSet hmeas_EX hpair_EX hdiv_EX,
        measure_univ, tsub_self]
    filter_upwards [ae_iff.mpr hcompl] with ω hω
    rw [limsup_eq_iInf_iSup_of_nat] at hω
    intro N_bc
    have hmem := (mem_iInter.mp hω) N_bc
    obtain ⟨k, hk, hmem_k⟩ := mem_iUnion₂.mp hmem
    exact ⟨k, hk, hmem_k⟩
  have hupper := hind.ae_eventually_abs_sum_range_le_wittmannScale hX hmean hα0 hα1 hint
    hs_top hs_bdd hs_ratio ⟨N₀, hN₀_exp, hN₀_summ⟩ (ε := 1) zero_lt_one
  filter_upwards [ae_all_iff.mpr hX'_ae, hbc2, hupper] with ω hω_eq hω_freq hω_up
  obtain ⟨N_up, hN_up⟩ := eventually_atTop.mp
    ((hn_top.eventually_ge_atTop 1).and <|
      ((hs_top.comp hn_top).eventually_gt_atTop (Real.exp (Real.exp 1))).and
      (hn_top.eventually hω_up))
  rw [frequently_atTop]; intro N_target
  obtain ⟨k, hk_ge, hk_mem⟩ := hω_freq (max N_target N_up)
  let m : ℕ := k + K_seq
  have hm_N : max N_target N_up ≤ m := le_trans hk_ge (Nat.le_add_right k K_seq)
  have hm_Kseq : K_seq ≤ m := Nat.le_add_left K_seq k
  have hstrict' : ∀ d : ℕ, d ≤ nSeq (K_seq + d) := fun d ↦ by
    induction d with
    | zero => exact Nat.zero_le _
    | succ d ih =>
      have := (hK_seq (K_seq + d) (Nat.le_add_right _ _)).2.2.1.2
      rw [show K_seq + (d + 1) = (K_seq + d) + 1 by omega]
      omega
  have hm_le_nSeq : k + 1 ≤ nSeq (m + 1) := by
    have h1 := hstrict' (k + 1)
    rwa [show K_seq + (k + 1) = m + 1 by dsimp [m]; omega] at h1
  refine ⟨nSeq (m + 1), (le_max_left _ _).trans (hk_ge.trans (le_trans (Nat.le_succ k) hm_le_nSeq)),
    ?_⟩
  obtain ⟨_, hsm_exp, hup_m⟩ := hN_up m ((le_max_right _ _).trans hm_N)
  dsimp only [Function.comp_apply] at hsm_exp
  have hθ_rel : 2 * θ (nSeq m) ≤ η * θ (nSeq (m + 1)) := by
    have hpow_eq : ρ ^ (2 * m + 1) = (1 / ρ) * ρ ^ (2 * (m + 1)) := by
      have hρ_ne : ρ ≠ 0 := by linarith
      calc ρ ^ (2 * m + 1)
          = (1 / ρ) * (ρ * ρ ^ (2 * m + 1)) := by
            rw [one_div, inv_mul_cancel_left₀ hρ_ne]
        _ = (1 / ρ) * ρ ^ (2 * (m + 1)) := by
            rw [← pow_succ', show 2 * (m + 1) = 2 * m + 1 + 1 by omega]
    have hsm_le : sSq (nSeq m) ≤ (1 / ρ) * sSq (nSeq (m + 1)) :=
      (hK_seq m hm_Kseq).2.2.1.1.trans
        (hpow_eq.le.trans (mul_le_mul_of_nonneg_left (hlow (m + 1)) (by positivity)))
    have hs1_exp := hsm_exp.trans_le (hs_mono (hn_mono (Nat.le_succ m)))
    have hs1_pos : 0 < sSq (nSeq (m + 1)) := lt_trans (Real.exp_pos _) hs1_exp
    have hll1_pos : 0 < Real.log (Real.log (sSq (nSeq (m + 1)))) :=
      lt_trans zero_lt_one (one_lt_log_log_of_exp_exp_one_lt hs1_exp)
    have hll_le := log_log_mono_of_exp_exp_one_lt hsm_exp (hs_mono (hn_mono (Nat.le_succ m)))
    refine le_of_sq_le_sq ?_ (mul_nonneg hη_pos.le (wittmannScale_nonneg _ _))
    rw [mul_pow, sq_wittmannScale_of_exp_exp_one_lt hsm_exp, mul_pow,
      sq_wittmannScale_of_exp_exp_one_lt hs1_exp]
    have hρ_η : 4 * (1 / ρ) ≤ η ^ 2 := by
      dsimp only [ρ]
      rw [one_div, div_pow, inv_div]
      calc 4 * (η ^ 2 / 8 ^ 2) = (1 / 16 : ℝ) * η ^ 2 := by ring
        _ ≤ 1 * η ^ 2 := mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg η)
        _ = η ^ 2 := one_mul _
    have hmul := mul_le_mul hsm_le hll_le
      (lt_trans zero_lt_one (one_lt_log_log_of_exp_exp_one_lt hsm_exp)).le
      (mul_nonneg (by positivity) hs1_pos.le)
    calc (2 : ℝ) ^ 2 * (2 * sSq (nSeq m) * Real.log (Real.log (sSq (nSeq m))))
        ≤ (4 * (1 / ρ)) *
            (2 * sSq (nSeq (m + 1)) * Real.log (Real.log (sSq (nSeq (m + 1))))) := by linarith
      _ ≤ η ^ 2 * (2 * sSq (nSeq (m + 1)) * Real.log (Real.log (sSq (nSeq (m + 1))))) :=
          mul_le_mul_of_nonneg_right hρ_η (mul_nonneg (by positivity) hll1_pos.le)
  have hsum_split : ∑ i ∈ Finset.range (nSeq (m + 1)), X i ω =
      ∑ i ∈ Finset.range (nSeq m), X i ω + ∑ i ∈ I_blk m, X' i ω := by
    rw [← Finset.sum_range_add_sum_Ico _ (hn_mono (Nat.le_succ m))]
    exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ (hω_eq i).symm)
  have hprefix_ge : -(2 * θ (nSeq m)) ≤ ∑ i ∈ Finset.range (nSeq m), X i ω :=
    (abs_le.mp (by simpa only [show (1 : ℝ) + 1 = 2 by norm_num] using hup_m)).1
  have hblk_ge : (1 - η) * θ (nSeq (m + 1)) ≤ ∑ i ∈ I_blk m, X' i ω := hk_mem
  rw [hsum_split]; dsimp only [η] at hθ_rel hblk_ge; linarith

/-- **Lower Wittmann law of the iterated logarithm**: under Wittmann's hypotheses, almost surely
`(1 - ε) * wittmannScale sSq n ≤ ∑ i < n, X i ω` occurs infinitely often for every `ε > 0`, and
`1 ≤ Filter.limsup (fun n ↦ (∑ i < n, X i ω) / wittmannScale sSq n) atTop`. -/
theorem ae_one_le_limsup_sum_div_wittmannScale :
    ∀ᵐ ω ∂μ,
      (∀ ε > 0, ∃ᶠ n in atTop,
        (1 - ε) * wittmannScale (fun m ↦ ∑ i ∈ Finset.range m, ∫ ω', X i ω' ^ 2 ∂μ) n ≤
          ∑ i ∈ Finset.range n, X i ω) ∧
      1 ≤ Filter.limsup
        (fun n ↦ (∑ i ∈ Finset.range n, X i ω) /
          wittmannScale (fun m ↦ ∑ i ∈ Finset.range m, ∫ ω', X i ω' ^ 2 ∂μ) n) atTop := by
  let sSq : ℕ → ℝ := fun m ↦ ∑ i ∈ Finset.range m, ∫ ω', X i ω' ^ 2 ∂μ
  let θ : ℕ → ℝ := wittmannScale sSq
  have hae_seq : ∀ᵐ ω ∂μ, ∀ k : ℕ, ∃ᶠ n in atTop,
      (1 - 1 / ((k : ℝ) + 3)) * θ n ≤ ∑ i ∈ Finset.range n, X i ω :=
    ae_all_iff.mpr fun k ↦ hind.ae_frequently_sum_ge_one_sub_mul_wittmannScale hX hmean hα0 hα1
      hint hs_top hs_bdd hs_ratio hs_summ (by positivity)
      (by rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith [Nat.cast_nonneg (α := ℝ) k])
  have hθ_pos_ev : ∀ᶠ n in atTop, 0 < θ n :=
    (hs_top.eventually_gt_atTop (Real.exp (Real.exp 1))).mono fun _ hn ↦
      wittmannScale_pos_of_exp_exp_one_lt hn
  have hup_one := hind.ae_eventually_abs_sum_range_le_wittmannScale hX hmean hα0 hα1 hint
    hs_top hs_bdd hs_ratio hs_summ zero_lt_one
  filter_upwards [hae_seq, hup_one] with ω hω_seq hω_up1
  have h_all_eps : ∀ ε > 0, ∃ᶠ n in atTop, (1 - ε) * θ n ≤ ∑ i ∈ Finset.range n, X i ω := by
    intro ε hε
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
    have hk_le : 1 / ((k : ℝ) + 3) ≤ ε :=
      (div_le_iff₀ (by positivity)).mpr (by linarith [(div_lt_iff₀ hε).mp hk])
    exact (hω_seq k).mp (Eventually.of_forall fun n hn ↦
      (mul_le_mul_of_nonneg_right (by linarith) (wittmannScale_nonneg _ _)).trans hn)
  refine ⟨h_all_eps, ?_⟩
  let q : ℕ → ℝ := fun n ↦ (∑ i ∈ Finset.range n, X i ω) / θ n
  have hbdd_q : Filter.IsBoundedUnder (· ≤ ·) atTop q := by
    refine ⟨2, eventually_map.mpr ?_⟩
    filter_upwards [hω_up1, hθ_pos_ev] with n hn hθ
    exact (div_le_iff₀ hθ).mpr ((le_abs_self _).trans
      (by simpa only [show (1 : ℝ) + 1 = 2 by norm_num] using hn))
  have hlim_ge (k : ℕ) : 1 - 1 / ((k : ℝ) + 3) ≤ Filter.limsup q atTop :=
    Filter.le_limsup_of_frequently_le
      (((hω_seq k).and_eventually hθ_pos_ev).mono fun n ⟨hn, hθ⟩ ↦ (le_div_iff₀ hθ).mpr hn) hbdd_q
  have htend : Tendsto (fun k : ℕ ↦ 1 - 1 / ((k : ℝ) + 3)) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub ((tendsto_one_div_add_atTop_nhds_zero_nat.comp
      (tendsto_add_atTop_nat 2)).congr fun k ↦ by dsimp only [Function.comp_apply]; push_cast; ring)
  rw [sub_zero] at htend
  exact le_of_tendsto htend (Eventually.of_forall hlim_ge)

/-- **Exact Wittmann law of the iterated logarithm (`limsup = 1`)**: under Wittmann's hypotheses,
almost surely `(∑ i < n, X i ω) / wittmannScale sSq n` is bounded above and below along `atTop`
and satisfies `Filter.limsup ... atTop = 1`. -/
theorem ae_limsup_sum_div_wittmannScale_eq_one :
    ∀ᵐ ω ∂μ,
      Filter.IsBoundedUnder (· ≤ ·) atTop
        (fun n ↦ (∑ i ∈ Finset.range n, X i ω) /
          wittmannScale (fun m ↦ ∑ i ∈ Finset.range m, ∫ ω', X i ω' ^ 2 ∂μ) n) ∧
      Filter.IsBoundedUnder (· ≥ ·) atTop
        (fun n ↦ (∑ i ∈ Finset.range n, X i ω) /
          wittmannScale (fun m ↦ ∑ i ∈ Finset.range m, ∫ ω', X i ω' ^ 2 ∂μ) n) ∧
      Filter.limsup
        (fun n ↦ (∑ i ∈ Finset.range n, X i ω) /
          wittmannScale (fun m ↦ ∑ i ∈ Finset.range m, ∫ ω', X i ω' ^ 2 ∂μ) n) atTop = 1 := by
  have hup := hind.ae_limsup_abs_sum_div_wittmannScale_le_one hX hmean hα0 hα1 hint
    hs_top hs_bdd hs_ratio hs_summ
  have hlow := hind.ae_one_le_limsup_sum_div_wittmannScale hX hmean hα0 hα1 hint
    hs_top hs_bdd hs_ratio hs_summ
  filter_upwards [hup, hlow] with ω ⟨⟨B, hB⟩, hlim_abs⟩ ⟨_, hlim_ge⟩
  let sSq : ℕ → ℝ := fun m ↦ ∑ i ∈ Finset.range m, ∫ ω', X i ω' ^ 2 ∂μ
  let θ : ℕ → ℝ := wittmannScale sSq
  let q : ℕ → ℝ := fun n ↦ (∑ i ∈ Finset.range n, X i ω) / θ n
  have hB' : ∀ᶠ n in atTop, |∑ i ∈ Finset.range n, X i ω| / θ n ≤ B := eventually_map.mp hB
  have hbdd_le : Filter.IsBoundedUnder (· ≤ ·) atTop q :=
    ⟨B, eventually_map.mpr (hB'.mono fun n hn ↦
      (div_le_div_of_nonneg_right (le_abs_self _) (wittmannScale_nonneg _ _)).trans hn)⟩
  have hbdd_ge : Filter.IsBoundedUnder (· ≥ ·) atTop q :=
    ⟨-B, eventually_map.mpr (hB'.mono fun n hn ↦ by
      have := (div_le_div_of_nonneg_right (neg_le_abs _) (wittmannScale_nonneg sSq n)).trans hn
      rwa [neg_div, neg_le] at this)⟩
  have hlim_le : Filter.limsup q atTop ≤ 1 :=
    (Filter.limsup_le_limsup (Eventually.of_forall fun n ↦
      div_le_div_of_nonneg_right (le_abs_self _) (wittmannScale_nonneg _ _))
      hbdd_ge.isCobounded_le ⟨B, hB⟩).trans hlim_abs
  exact ⟨hbdd_le, hbdd_ge, le_antisymm hlim_le hlim_ge⟩

/-- **Exact Wittmann law of the iterated logarithm (`liminf = -1`)**: under Wittmann's hypotheses,
almost surely `(∑ i < n, X i ω) / wittmannScale sSq n` is bounded above and below along `atTop`
and satisfies `Filter.liminf ... atTop = -1`. -/
theorem ae_liminf_sum_div_wittmannScale_eq_neg_one :
    ∀ᵐ ω ∂μ,
      Filter.IsBoundedUnder (· ≤ ·) atTop
        (fun n ↦ (∑ i ∈ Finset.range n, X i ω) /
          wittmannScale (fun m ↦ ∑ i ∈ Finset.range m, ∫ ω', X i ω' ^ 2 ∂μ) n) ∧
      Filter.IsBoundedUnder (· ≥ ·) atTop
        (fun n ↦ (∑ i ∈ Finset.range n, X i ω) /
          wittmannScale (fun m ↦ ∑ i ∈ Finset.range m, ∫ ω', X i ω' ^ 2 ∂μ) n) ∧
      Filter.liminf
        (fun n ↦ (∑ i ∈ Finset.range n, X i ω) /
          wittmannScale (fun m ↦ ∑ i ∈ Finset.range m, ∫ ω', X i ω' ^ 2 ∂μ) n) atTop = -1 := by
  let Xneg : ℕ → Ω → ℝ := fun i ω ↦ -X i ω
  have hind_neg : iIndepFun Xneg μ := hind.comp (fun _ ↦ Neg.neg) fun _ ↦ measurable_neg
  have hX_neg (i : ℕ) : AEMeasurable (Xneg i) μ := (hX i).neg
  have hmean_neg (i : ℕ) : ∫ ω, Xneg i ω ∂μ = 0 := by
    dsimp only [Xneg]; rw [integral_neg, hmean i, neg_zero]
  have hint_neg (i : ℕ) : Integrable (fun ω ↦ |Xneg i ω| ^ (2 + α)) μ := by
    simpa only [Xneg, abs_neg] using hint i
  have hsq_pt (i : ℕ) : ∫ ω, Xneg i ω ^ 2 ∂μ = ∫ ω, X i ω ^ 2 ∂μ := by simp [Xneg]
  have hlow_neg := hind_neg.ae_one_le_limsup_sum_div_wittmannScale hX_neg hmean_neg hα0 hα1 hint_neg
    (by simp_rw [hsq_pt]; exact hs_top) (by simp_rw [hsq_pt]; exact hs_bdd)
    (by simp_rw [hsq_pt]; exact hs_ratio) (by simp_rw [hsq_pt, Xneg, abs_neg]; exact hs_summ)
  have hup_seq : ∀ᵐ ω ∂μ, ∀ k : ℕ, ∀ᶠ n in atTop,
      |∑ i ∈ Finset.range n, X i ω| ≤
        (1 + 1 / ((k : ℝ) + 1)) *
          wittmannScale (fun m ↦ ∑ i ∈ Finset.range m, ∫ ω', X i ω' ^ 2 ∂μ) n :=
    ae_all_iff.mpr fun k ↦ hind.ae_eventually_abs_sum_range_le_wittmannScale hX hmean hα0 hα1 hint
      hs_top hs_bdd hs_ratio hs_summ (by positivity)
  have hpos := hind.ae_limsup_sum_div_wittmannScale_eq_one hX hmean hα0 hα1 hint
    hs_top hs_bdd hs_ratio hs_summ
  have hθ_pos_ev : ∀ᶠ n in atTop,
      0 < wittmannScale (fun m ↦ ∑ i ∈ Finset.range m, ∫ ω', X i ω' ^ 2 ∂μ) n :=
    (hs_top.eventually_gt_atTop (Real.exp (Real.exp 1))).mono fun _ hn ↦
      wittmannScale_pos_of_exp_exp_one_lt hn
  filter_upwards [hpos, hlow_neg, hup_seq] with ω ⟨hbdd_le, hbdd_ge, _⟩ ⟨hfreq_neg, _⟩ hω_up
  refine ⟨hbdd_le, hbdd_ge, le_antisymm ?_ ?_⟩
  · let q : ℕ → ℝ := fun n ↦ (∑ i ∈ Finset.range n, X i ω) /
      wittmannScale (fun m ↦ ∑ i ∈ Finset.range m, ∫ ω', X i ω' ^ 2 ∂μ) n
    have hle_k (k : ℕ) : Filter.liminf q atTop ≤ -(1 - 1 / ((k : ℝ) + 3)) := by
      have hf := hfreq_neg (1 / ((k : ℝ) + 3)) (by positivity)
      simp_rw [hsq_pt, Xneg, Finset.sum_neg_distrib] at hf
      exact Filter.liminf_le_of_frequently_le
        ((hf.and_eventually hθ_pos_ev).mono fun n ⟨hn, hθ⟩ ↦ (div_le_iff₀ hθ).mpr (by linarith))
        hbdd_ge
    have htend : Tendsto (fun k : ℕ ↦ -(1 - 1 / ((k : ℝ) + 3))) atTop (𝓝 (-(1 - 0))) :=
      (tendsto_const_nhds.sub ((tendsto_one_div_add_atTop_nhds_zero_nat.comp
        (tendsto_add_atTop_nat 2)).congr fun k ↦ by
          dsimp only [Function.comp_apply]; push_cast; ring)).neg
    rw [sub_zero] at htend; exact ge_of_tendsto htend (Eventually.of_forall hle_k)
  · let q : ℕ → ℝ := fun n ↦ (∑ i ∈ Finset.range n, X i ω) /
      wittmannScale (fun m ↦ ∑ i ∈ Finset.range m, ∫ ω', X i ω' ^ 2 ∂μ) n
    have hge_k (k : ℕ) : -(1 + 1 / ((k : ℝ) + 1)) ≤ Filter.liminf q atTop := by
      refine Filter.le_liminf_of_le hbdd_le.isCobounded_ge ?_
      filter_upwards [hω_up k, hθ_pos_ev] with n hn hθ
      exact (le_div_iff₀ hθ).mpr (by linarith [(abs_le.mp hn).1])
    have htend : Tendsto (fun k : ℕ ↦ -(1 + 1 / ((k : ℝ) + 1))) atTop (𝓝 (-(1 + 0))) :=
      (tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat).neg
    rw [add_zero] at htend; exact le_of_tendsto htend (Eventually.of_forall hge_k)

end WittmannExactLil

end iIndepFun

end ProbabilityTheory
