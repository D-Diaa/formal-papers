module

public import PaperLib.Probability.SelfNormalized.BoundedTail

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure

/-!
# Bounded-Increment Endpoint Maximal Bound

Fixed-threshold maximal probability inequality for i.i.d. bounded real random variables with
controlled first three moments (`ProbabilityTheory.bounded_endpoint_max_bound`), proved via the
completion inequality (`bounded_completion_bound`) and linear Cramér tilting combined with
Berry–Esseen slab bounds.

## Main declarations

- `ProbabilityTheory.exp_le_one_add_add_sq_div_two_of_nonpos`
- `ProbabilityTheory.abs_exp_sub_one_le_of_nonpos`
- `ProbabilityTheory.abs_integral_pow_three_le`
- `ProbabilityTheory.exp_neg_sq_div_two_div_le_gaussianQ`
- `ProbabilityTheory.gaussianQ_le_two_mul_exp_div`
- `ProbabilityTheory.gaussianQ_le_ratio_mul_gaussianQ`
- `ProbabilityTheory.bounded_endpoint_max_bound`
-/

@[expose] public section

open Finset Filter MeasureTheory PaperLib.Probability Set
open scoped NNReal ENNReal

namespace ProbabilityTheory

/-! ### Elementary Taylor and Mills ratio helpers -/

section MillsHelpers

/-- For `u ≤ 0`, `exp u ≤ 1 + u + u ^ 2 / 2`. -/
theorem exp_le_one_add_add_sq_div_two_of_nonpos {u : ℝ} (hu : u ≤ 0) :
    Real.exp u ≤ 1 + u + u ^ 2 / 2 := by
  let h : ℝ → ℝ := fun t ↦ 1 + t + t ^ 2 / 2 - Real.exp t
  have hanti : AntitoneOn h (Set.Icc u 0) :=
    antitoneOn_of_deriv_nonpos (convex_Icc u 0)
      (by fun_prop : Continuous h).continuousOn
      (fun s _ ↦ (by fun_prop : Differentiable ℝ h).differentiableAt.differentiableWithinAt)
      (fun s _ ↦ by
        have hd : HasDerivAt h (1 + s - Real.exp s) s := by
          have h1 : HasDerivAt (fun r : ℝ ↦ 1 + r) 1 s :=
            (hasDerivAt_const s (1 : ℝ)).add (hasDerivAt_id s) |>.congr_deriv (by ring)
          have h2 : HasDerivAt (fun r : ℝ ↦ r ^ 2 / 2) s s := by
            simpa using (hasDerivAt_pow 2 s).div_const (2 : ℝ)
          exact (h1.add h2).sub (Real.hasDerivAt_exp s)
        rw [hd.deriv]
        linarith [Real.add_one_le_exp s])
  have h0 : h 0 = 0 := by simp [h]
  have hhu : 0 ≤ h u := h0 ▸ hanti ⟨le_rfl, hu⟩ ⟨hu, le_rfl⟩ hu
  dsimp only [h] at hhu
  linarith

/-- Third-order exponential upper bound on `[-M, M]`:
`exp u ≤ 1 + u + u^2 / 2 + exp M * |u|^3 / 6` for `|u| ≤ M`. -/
private lemma exp_le_taylor3 {u M : ℝ} (hu : |u| ≤ M) :
    Real.exp u ≤ 1 + u + u ^ 2 / 2 + Real.exp M * |u| ^ 3 / 6 := by
  rcases le_or_gt 0 u with hu0 | hu0
  · rw [abs_of_nonneg hu0] at hu ⊢
    let g : ℝ → ℝ := fun t ↦ 1 + t + t ^ 2 / 2 + Real.exp M * t ^ 3 / 6 - Real.exp t
    let g1 : ℝ → ℝ := fun t ↦ 1 + t + Real.exp M * t ^ 2 / 2 - Real.exp t
    let g2 : ℝ → ℝ := fun t ↦ 1 + Real.exp M * t - Real.exp t
    have hg2_nonneg : ∀ t ∈ Set.Icc (0 : ℝ) u, 0 ≤ g2 t := fun t ht ↦ by
      have hmono : MonotoneOn g2 (Set.Icc 0 u) :=
        monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
          (by fun_prop : Continuous g2).continuousOn
          (fun s _ ↦ (by fun_prop : Differentiable ℝ g2).differentiableAt.differentiableWithinAt)
          (fun s hs ↦ by
            have hd : HasDerivAt g2 (Real.exp M - Real.exp s) s := by
              have h1 : HasDerivAt (fun r : ℝ ↦ 1 + Real.exp M * r) (Real.exp M) s := by
                have := (hasDerivAt_const s (1 : ℝ)).add
                  ((hasDerivAt_id s).const_mul (Real.exp M))
                exact this.congr_deriv (by ring)
              exact h1.sub (Real.hasDerivAt_exp s)
            rw [hd.deriv]
            linarith [Real.exp_le_exp.mpr ((interior_subset hs).2.trans hu)])
      have h0 : g2 0 = 0 := by simp [g2]
      exact h0 ▸ hmono ⟨le_rfl, hu0⟩ ht ht.1
    have hg1_nonneg : ∀ t ∈ Set.Icc (0 : ℝ) u, 0 ≤ g1 t := fun t ht ↦ by
      have hmono : MonotoneOn g1 (Set.Icc 0 u) :=
        monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
          (by fun_prop : Continuous g1).continuousOn
          (fun s _ ↦ (by fun_prop : Differentiable ℝ g1).differentiableAt.differentiableWithinAt)
          (fun s hs ↦ by
            have hd : HasDerivAt g1 (g2 s) s := by
              have h1 : HasDerivAt (fun r : ℝ ↦ 1 + r) 1 s :=
                (hasDerivAt_const s (1 : ℝ)).add (hasDerivAt_id s) |>.congr_deriv (by ring)
              have h2 : HasDerivAt (fun r : ℝ ↦ Real.exp M * r ^ 2 / 2) (Real.exp M * s) s :=
                (((hasDerivAt_pow 2 s).const_mul (Real.exp M)).div_const (2 : ℝ)).congr_deriv
                  (by ring)
              exact (h1.add h2).sub (Real.hasDerivAt_exp s)
            rw [hd.deriv]
            exact hg2_nonneg s (interior_subset hs))
      have h0 : g1 0 = 0 := by simp [g1]
      exact h0 ▸ hmono ⟨le_rfl, hu0⟩ ht ht.1
    have hg_mono : MonotoneOn g (Set.Icc 0 u) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
        (by fun_prop : Continuous g).continuousOn
        (fun s _ ↦ (by fun_prop : Differentiable ℝ g).differentiableAt.differentiableWithinAt)
        (fun s hs ↦ by
          have hd : HasDerivAt g (g1 s) s := by
            have h1 : HasDerivAt (fun r : ℝ ↦ 1 + r) 1 s :=
              (hasDerivAt_const s (1 : ℝ)).add (hasDerivAt_id s) |>.congr_deriv (by ring)
            have h2 : HasDerivAt (fun r : ℝ ↦ r ^ 2 / 2) s s := by
              simpa using (hasDerivAt_pow 2 s).div_const (2 : ℝ)
            have h3 : HasDerivAt (fun r : ℝ ↦ Real.exp M * r ^ 3 / 6)
                (Real.exp M * s ^ 2 / 2) s :=
              (((hasDerivAt_pow 3 s).const_mul (Real.exp M)).div_const (6 : ℝ)).congr_deriv
                (by ring)
            exact ((h1.add h2).add h3).sub (Real.hasDerivAt_exp s)
          rw [hd.deriv]
          exact hg1_nonneg s (interior_subset hs))
    have h0 : g 0 = 0 := by simp [g]
    have hgu : 0 ≤ g u := h0 ▸ hg_mono ⟨le_rfl, hu0⟩ ⟨hu0, le_rfl⟩ hu0
    dsimp only [g] at hgu
    linarith
  · have hneg := exp_le_one_add_add_sq_div_two_of_nonpos hu0.le
    have hnn : 0 ≤ Real.exp M * |u| ^ 3 / 6 := by positivity
    linarith

/-- For `u ≤ 0`, `|exp u - 1| ≤ |u|`. -/
theorem abs_exp_sub_one_le_of_nonpos {u : ℝ} (hu : u ≤ 0) :
    |Real.exp u - 1| ≤ |u| := by
  have h1 : Real.exp u ≤ 1 := Real.exp_le_one_iff.mpr hu
  have h2 : u + 1 ≤ Real.exp u := Real.add_one_le_exp u
  rw [abs_of_nonpos (sub_nonpos.mpr h1), abs_of_nonpos hu]
  linarith

/-- Elementary Jensen bound `|∫ f| ^ 3 ≤ ∫ |f| ^ 3` on a probability space, proved via Young's
inequality `3 * c^2 * y ≤ y^3 + 2 * c^3`. -/
theorem abs_integral_pow_three_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → ℝ} (hf1 : Integrable f μ)
    (hf3 : Integrable (fun x ↦ |f x| ^ 3) μ) :
    |∫ x, f x ∂μ| ^ 3 ≤ ∫ x, |f x| ^ 3 ∂μ := by
  set c := |∫ x, f x ∂μ|
  have hc_nn : 0 ≤ c := abs_nonneg _
  have hc_le : c ≤ ∫ x, |f x| ∂μ := abs_integral_le_integral_abs
  have hyoung : ∀ x, 3 * c ^ 2 * |f x| ≤ |f x| ^ 3 + 2 * c ^ 3 := fun x ↦ by
    have ha : 0 ≤ |f x| := abs_nonneg _
    nlinarith [sq_nonneg (|f x| - c),
      mul_nonneg (sq_nonneg (|f x| - c)) (show 0 ≤ |f x| + 2 * c by linarith)]
  have hint : 3 * c ^ 2 * ∫ x, |f x| ∂μ ≤ (∫ x, |f x| ^ 3 ∂μ) + 2 * c ^ 3 := by
    have hrhs : ∫ x, (|f x| ^ 3 + 2 * c ^ 3) ∂μ = (∫ x, |f x| ^ 3 ∂μ) + 2 * c ^ 3 := by
      rw [integral_add hf3 (integrable_const _), integral_const, probReal_univ, one_smul]
    have hm := integral_mono (hf1.abs.const_mul (3 * c ^ 2))
      (hf3.add (integrable_const (2 * c ^ 3))) hyoung
    change ∫ x, 3 * c ^ 2 * |f x| ∂μ ≤ ∫ x, (|f x| ^ 3 + 2 * c ^ 3) ∂μ at hm
    rw [integral_const_mul, hrhs] at hm
    exact hm
  have h1 : 3 * c ^ 3 ≤ 3 * c ^ 2 * ∫ x, |f x| ∂μ := by
    calc 3 * c ^ 3 = 3 * c ^ 2 * c := by ring
      _ ≤ 3 * c ^ 2 * ∫ x, |f x| ∂μ := mul_le_mul_of_nonneg_left hc_le (by positivity)
  linarith

/-- Centered third-moment bound `∫ |f - ∫ f| ^ 3 ≤ 8 * ∫ |f| ^ 3` on a probability space. -/
private lemma integral_abs_sub_mean_pow_three_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → ℝ} (hf1 : Integrable f μ)
    (hf3 : Integrable (fun x ↦ |f x| ^ 3) μ)
    (hfc3 : Integrable (fun x ↦ |f x - ∫ y, f y ∂μ| ^ 3) μ) :
    ∫ x, |f x - ∫ y, f y ∂μ| ^ 3 ∂μ ≤ 8 * ∫ x, |f x| ^ 3 ∂μ := by
  set m := ∫ y, f y ∂μ
  have hjen : |m| ^ 3 ≤ ∫ x, |f x| ^ 3 ∂μ := abs_integral_pow_three_le hf1 hf3
  have hpt : ∀ x, |f x - m| ^ 3 ≤ 4 * |f x| ^ 3 + 4 * |m| ^ 3 := fun x ↦ by
    have h1 : |f x - m| ≤ |f x| + |m| := abs_sub _ _
    have h2 : (|f x| + |m|) ^ 3 ≤ 4 * |f x| ^ 3 + 4 * |m| ^ 3 := by
      nlinarith [sq_nonneg (|f x| - |m|), abs_nonneg (f x), abs_nonneg m]
    exact (pow_le_pow_left₀ (abs_nonneg _) h1 3).trans h2
  have hrhs : ∫ x, (4 * |f x| ^ 3 + 4 * |m| ^ 3) ∂μ =
      4 * (∫ x, |f x| ^ 3 ∂μ) + 4 * |m| ^ 3 := by
    rw [integral_add (hf3.const_mul 4) (integrable_const _), integral_const_mul,
      integral_const, probReal_univ, one_smul]
  have hm := integral_mono hfc3 ((hf3.const_mul 4).add (integrable_const (4 * |m| ^ 3))) hpt
  change _ ≤ ∫ x, (4 * |f x| ^ 3 + 4 * |m| ^ 3) ∂μ at hm
  rw [hrhs] at hm
  linarith

/-- Mills lower bound: for `0 ≤ x`,
`exp (-x^2 / 2) / (1 + x) ≤ 6 * gaussianQ x`. -/
theorem exp_neg_sq_div_two_div_le_gaussianQ {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x ^ 2 / 2) / (1 + x) ≤ 6 * gaussianQ x := by
  have hbirn := two_mul_gaussianPDFReal_div_sqrt_add_lt_gaussianQ x
  rw [gaussianPDFReal_def] at hbirn
  simp only [NNReal.coe_one, mul_one, sub_zero] at hbirn
  have hsqrt_le : Real.sqrt (x ^ 2 + 4) ≤ x + 2 := by
    rw [Real.sqrt_le_iff]
    exact ⟨by linarith, by nlinarith⟩
  have hden_le : x + Real.sqrt (x ^ 2 + 4) ≤ 2 * (1 + x) := by linarith
  have hden_pos : 0 < x + Real.sqrt (x ^ 2 + 4) := by
    have : 0 < Real.sqrt (x ^ 2 + 4) := Real.sqrt_pos.mpr (by positivity)
    linarith
  have hsp_le3 : Real.sqrt (2 * Real.pi) ≤ 3 := by
    rw [Real.sqrt_le_iff]
    exact ⟨by norm_num, by linarith [Real.pi_lt_four]⟩
  have hinv_ge : (1 / 3 : ℝ) ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by
    rw [one_div, inv_le_inv₀ (by norm_num) (Real.sqrt_pos.mpr (by positivity))]
    exact hsp_le3
  have hnum : (2 / 3 : ℝ) * Real.exp (-x ^ 2 / 2) ≤
      2 * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2)) := by
    nlinarith [Real.exp_pos (-x ^ 2 / 2)]
  have hfrac : (2 / 3 : ℝ) * Real.exp (-x ^ 2 / 2) / (2 * (1 + x)) ≤
      2 * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2)) /
        (x + Real.sqrt (x ^ 2 + 4)) := by
    calc (2 / 3 : ℝ) * Real.exp (-x ^ 2 / 2) / (2 * (1 + x))
        ≤ (2 / 3 : ℝ) * Real.exp (-x ^ 2 / 2) / (x + Real.sqrt (x ^ 2 + 4)) :=
          div_le_div_of_nonneg_left (by positivity) hden_pos hden_le
      _ ≤ 2 * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2)) /
          (x + Real.sqrt (x ^ 2 + 4)) :=
          div_le_div_of_nonneg_right hnum hden_pos.le
  have hstep : Real.exp (-x ^ 2 / 2) / (3 * (1 + x)) ≤ gaussianQ x := by
    have h1x_ne : 1 + x ≠ 0 := by linarith
    have heq : (2 / 3 : ℝ) * Real.exp (-x ^ 2 / 2) / (2 * (1 + x)) =
        Real.exp (-x ^ 2 / 2) / (3 * (1 + x)) := by
      field_simp [h1x_ne]
    have hbirn' : 2 * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2)) /
        (x + Real.sqrt (x ^ 2 + 4)) < gaussianQ x := by
      convert hbirn using 2
      ring
    linarith [hfrac.trans hbirn'.le]
  have hstep3 : Real.exp (-x ^ 2 / 2) / (1 + x) ≤ 3 * gaussianQ x := by
    rw [div_le_iff₀ (by linarith)] at hstep ⊢
    linarith
  linarith [gaussianQ_nonneg x]

/-- Mills upper bound: for `0 ≤ x`, `gaussianQ x ≤ 2 * exp (-x^2 / 2) / (1 + x)`. -/
theorem gaussianQ_le_two_mul_exp_div {x : ℝ} (hx : 0 ≤ x) :
    gaussianQ x ≤ 2 * Real.exp (-x ^ 2 / 2) / (1 + x) := by
  rcases le_or_gt x 1 with hx1 | hx1
  · have hhalf := gaussianQ_le_half_mul_exp_neg_sq_div_two hx
    have h1 : (1 / 2 : ℝ) ≤ 2 / (1 + x) := by
      rw [div_le_div_iff₀ two_pos (by linarith)]; linarith
    calc gaussianQ x ≤ 1 / 2 * Real.exp (-x ^ 2 / 2) := hhalf
      _ ≤ (2 / (1 + x)) * Real.exp (-x ^ 2 / 2) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)
      _ = 2 * Real.exp (-x ^ 2 / 2) / (1 + x) := by ring
  · have hmul := mul_gaussianQ_lt_gaussianPDFReal x
    rw [gaussianPDFReal_def] at hmul
    simp only [NNReal.coe_one, mul_one, sub_zero] at hmul
    have hx_pos : 0 < x := by linarith
    have hq_le : gaussianQ x ≤ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) / x := by
      rw [le_div_iff₀ hx_pos, mul_comm]
      exact (hmul.trans_eq (by ring)).le
    have hsp_ge2 : (2 : ℝ) ≤ Real.sqrt (2 * Real.pi) := by
      rw [Real.le_sqrt zero_le_two (by positivity)]; linarith [Real.pi_gt_three]
    have hinv_le : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 / 2 := by
      rw [one_div, inv_le_inv₀ (Real.sqrt_pos.mpr (by positivity)) two_pos]; exact hsp_ge2
    have hratio : (1 / 2 : ℝ) / x ≤ 2 / (1 + x) := by
      rw [div_le_div_iff₀ hx_pos (by linarith)]; linarith
    calc gaussianQ x ≤ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) / x := hq_le
      _ ≤ (1 / 2) * Real.exp (-x ^ 2 / 2) / x :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right hinv_le (Real.exp_nonneg _)) hx_pos.le
      _ = ((1 / 2) / x) * Real.exp (-x ^ 2 / 2) := by ring
      _ ≤ (2 / (1 + x)) * Real.exp (-x ^ 2 / 2) :=
          mul_le_mul_of_nonneg_right hratio (Real.exp_nonneg _)
      _ = 2 * Real.exp (-x ^ 2 / 2) / (1 + x) := by ring

/-- Mills ratio comparison: for `0 ≤ y` and `0 ≤ x`,
`gaussianQ y ≤ 12 * ((1 + x) / (1 + y)) * exp ((x^2 - y^2) / 2) * gaussianQ x`. -/
theorem gaussianQ_le_ratio_mul_gaussianQ {y x : ℝ} (hy : 0 ≤ y) (hx : 0 ≤ x) :
    gaussianQ y ≤ 12 * ((1 + x) / (1 + y)) * Real.exp ((x ^ 2 - y ^ 2) / 2) * gaussianQ x := by
  have hup := gaussianQ_le_two_mul_exp_div hy
  have hlo := exp_neg_sq_div_two_div_le_gaussianQ hx
  have hlo' : Real.exp (-x ^ 2 / 2) ≤ 6 * (1 + x) * gaussianQ x := by
    have := (div_le_iff₀ (by linarith : (0 : ℝ) < 1 + x)).mp hlo
    linarith
  have hexp_eq : Real.exp (-y ^ 2 / 2) =
      Real.exp ((x ^ 2 - y ^ 2) / 2) * Real.exp (-x ^ 2 / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  calc gaussianQ y ≤ 2 * Real.exp (-y ^ 2 / 2) / (1 + y) := hup
    _ = 2 * (Real.exp ((x ^ 2 - y ^ 2) / 2) * Real.exp (-x ^ 2 / 2)) / (1 + y) := by rw [hexp_eq]
    _ ≤ 2 * (Real.exp ((x ^ 2 - y ^ 2) / 2) * (6 * (1 + x) * gaussianQ x)) / (1 + y) := by
        gcongr
    _ = 12 * ((1 + x) / (1 + y)) * Real.exp ((x ^ 2 - y ^ 2) / 2) * gaussianQ x := by ring

end MillsHelpers

/-! ### 1. Fixed-threshold bounded-increment maximal bound -/

section BoundedEndpoint

/-- Helper for the Cramér-tilted tail bound of a centered bounded i.i.d. sum on `Fin k → ℝ`. -/
private lemma pi_sum_ge_cramer_le {μY : Measure ℝ} [IsProbabilityMeasure μY]
    {k : ℕ} (hk : 1 ≤ k) {D x t : ℝ} (hD : 1 ≤ D) (hx : 1 ≤ x)
    (hY_supp : ∀ᵐ u ∂μY, |u| ≤ 2 / x) (hY_mean : ∫ u, u ∂μY = 0)
    (hY_var_lo : 1 / 8 ≤ (k : ℝ) * Var[id; μY]) (hY_var_hi : (k : ℝ) * Var[id; μY] ≤ 4)
    (hY_cube : (k : ℝ) * ∫ u, |u| ^ 3 ∂μY ≤ 8 * D / x ^ 3)
    (ht_pos : 0 < t) (ht_le : t ≤ 4 * x)
    (hz_gt : 1 < t / Real.sqrt ((k : ℝ) * Var[id; μY])) :
    let v := (k : ℝ) * Var[id; μY]
    let z := t / Real.sqrt v
    (Measure.pi (fun _ : Fin k ↦ μY)).real {y : Fin k → ℝ | t ≤ ∑ i, y i} ≤
      Real.exp (Real.exp 64 * 44000 * D) * (Real.exp 1 / (Real.exp 1 - 1)) *
        (16 * Real.exp 64 + 6912 * Real.exp 384 * D) * (Real.exp (-z ^ 2 / 2) / (1 + z)) := by
  intro v z
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hx_pos : 0 < x := by linarith
  have hv_pos : 0 < v := by linarith
  have hvar_pos : 0 < Var[id; μY] := pos_of_mul_pos_right hv_pos hk_pos.le
  have hsqv_pos : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv_pos
  set lam := t / v
  have hlam_pos : 0 < lam := div_pos ht_pos hv_pos
  have hlam_le : lam ≤ 32 * x := by
    have : t / v ≤ (4 * x) / (1 / 8) :=
      div_le_div₀ (by positivity) ht_le (by norm_num) hY_var_lo
    linarith
  have hlam_ge : (1 / 2 : ℝ) * z ≤ lam := by
    have hsqv_le2 : Real.sqrt v ≤ 2 := by
      rw [Real.sqrt_le_iff]; exact ⟨by norm_num, by linarith⟩
    have hlam_eq : lam = z / Real.sqrt v := by
      dsimp only [lam, z]; rw [div_div, Real.mul_self_sqrt hv_pos.le]
    rw [hlam_eq]
    calc (1 / 2 : ℝ) * z = z / 2 := by ring
      _ ≤ z / Real.sqrt v := div_le_div_of_nonneg_left (by linarith) hsqv_pos hsqv_le2
  let φ : ℝ → ℝ := fun u ↦ lam * max (-(2 / x)) (min (2 / x) u)
  have hφ_meas : Measurable φ :=
    (measurable_const.max (measurable_const.min measurable_id)).const_mul lam
  have hφ_bd : ∀ u, |φ u| ≤ 64 := fun u ↦ by
    have hclip : |max (-(2 / x)) (min (2 / x) u)| ≤ 2 / x := by
      rw [abs_le]
      refine ⟨le_max_left _ _, max_le (by linarith [div_pos two_pos hx_pos]) (min_le_left _ _)⟩
    dsimp only [φ]
    rw [abs_mul, abs_of_pos hlam_pos]
    calc lam * |max (-(2 / x)) (min (2 / x) u)| ≤ (32 * x) * (2 / x) :=
          mul_le_mul hlam_le hclip (abs_nonneg _) (by positivity)
      _ = 64 := by field_simp [hx_pos.ne']; ring
  have hφ_ae : ∀ᵐ u ∂μY, φ u = lam * u :=
    hY_supp.mono fun u hu ↦ by
      have hle := abs_le.mp hu
      dsimp only [φ]
      rw [min_eq_right hle.2, max_eq_right hle.1]
  set Z := ∫ u, Real.exp (φ u) ∂μY
  set ν := μY.withDensity fun u ↦ ENNReal.ofReal (Real.exp (φ u) / Z)
  have : IsProbabilityMeasure ν := isProbabilityMeasure_expTilted hφ_meas hφ_bd
  have hY_int1 : Integrable (fun u : ℝ ↦ u) μY :=
    Integrable.of_bound aestronglyMeasurable_id (2 / x)
      (hY_supp.mono fun u hu ↦ by rwa [Real.norm_eq_abs])
  have hY_int2 : Integrable (fun u : ℝ ↦ u ^ 2) μY :=
    Integrable.of_bound (continuous_pow 2).aestronglyMeasurable ((2 / x) ^ 2)
      (hY_supp.mono fun u hu ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hu 2)
  have hY_int3 : Integrable (fun u : ℝ ↦ |u| ^ 3) μY :=
    Integrable.of_bound (continuous_abs.pow 3).aestronglyMeasurable ((2 / x) ^ 3)
      (hY_supp.mono fun u hu ↦ by
        rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) 3)]
        exact pow_le_pow_left₀ (abs_nonneg _) hu 3)
  have hZ_int : Integrable (fun u ↦ Real.exp (φ u)) μY :=
    Integrable.of_bound (Real.continuous_exp.measurable.comp hφ_meas).aestronglyMeasurable
      (Real.exp 64) (Eventually.of_forall fun u ↦ by
        rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
        exact Real.exp_le_exp.mpr (abs_le.mp (hφ_bd u)).2)
  have hZ_pos : 0 < Z :=
    (Real.exp_pos (-64)).trans_le <|
      (by simp : Real.exp (-64) = ∫ _u, Real.exp (-64) ∂μY).trans_le
        (integral_mono (integrable_const _) hZ_int fun u ↦
          Real.exp_le_exp.mpr (abs_le.mp (hφ_bd u)).1)
  have hZ_ge : Real.exp (-64) ≤ Z :=
    (by simp : Real.exp (-64) = ∫ _u, Real.exp (-64) ∂μY).trans_le
      (integral_mono (integrable_const _) hZ_int fun u ↦
        Real.exp_le_exp.mpr (abs_le.mp (hφ_bd u)).1)
  have hZ_le : Z ≤ 1 + lam ^ 2 / 2 * Var[id; μY] +
      Real.exp 64 * lam ^ 3 / 6 * ∫ u, |u| ^ 3 ∂μY := by
    have hpt : ∀ᵐ u ∂μY, Real.exp (φ u) ≤
        (1 : ℝ) + lam * u + lam ^ 2 / 2 * u ^ 2 + Real.exp 64 * lam ^ 3 / 6 * |u| ^ 3 := by
      filter_upwards [hY_supp, hφ_ae] with u hu hφu
      have hlamu : |lam * u| ≤ 64 := by
        rw [abs_mul, abs_of_pos hlam_pos]
        calc lam * |u| ≤ (32 * x) * (2 / x) :=
              mul_le_mul hlam_le hu (abs_nonneg _) (by positivity)
          _ = 64 := by field_simp [hx_pos.ne']; ring
      have ht3 := exp_le_taylor3 hlamu
      rw [hφu]
      rw [abs_mul, abs_of_pos hlam_pos, mul_pow] at ht3
      linarith [show (lam * u) ^ 2 / 2 = lam ^ 2 / 2 * u ^ 2 by ring,
        show Real.exp 64 * (lam ^ 3 * |u| ^ 3) / 6 = Real.exp 64 * lam ^ 3 / 6 * |u| ^ 3 by ring]
    have hrhs_int : Integrable (fun u : ℝ ↦
        (1 : ℝ) + lam * u + lam ^ 2 / 2 * u ^ 2 + Real.exp 64 * lam ^ 3 / 6 * |u| ^ 3) μY :=
      (((integrable_const (1 : ℝ)).add (hY_int1.const_mul lam)).add
        (hY_int2.const_mul _)).add (hY_int3.const_mul _)
    have hmono := integral_mono_ae hZ_int hrhs_int hpt
    have h12 : Integrable (fun u : ℝ ↦ (1 : ℝ) + lam * u) μY :=
      (integrable_const (1 : ℝ)).add (hY_int1.const_mul lam)
    have h123 : Integrable (fun u : ℝ ↦ (1 : ℝ) + lam * u + lam ^ 2 / 2 * u ^ 2) μY :=
      h12.add (hY_int2.const_mul _)
    rw [integral_add h123 (hY_int3.const_mul _), integral_add h12 (hY_int2.const_mul _),
      integral_add (integrable_const (1 : ℝ)) (hY_int1.const_mul lam), integral_const,
      probReal_univ, one_smul, integral_const_mul, hY_mean, mul_zero, add_zero,
      integral_const_mul, integral_const_mul] at hmono
    have hsq_eq : ∫ u, u ^ 2 ∂μY = Var[id; μY] := by
      rw [variance_eq_integral aemeasurable_id]
      simp only [id_eq, hY_mean, sub_zero]
    rwa [hsq_eq] at hmono
  have hZk_le : Z ^ k ≤ Real.exp (lam ^ 2 * v / 2 + Real.exp 64 * 44000 * D) := by
    have h1 : Z ≤ Real.exp (lam ^ 2 / 2 * Var[id; μY] +
        Real.exp 64 * lam ^ 3 / 6 * ∫ u, |u| ^ 3 ∂μY) :=
      hZ_le.trans (by
        have := Real.add_one_le_exp (lam ^ 2 / 2 * Var[id; μY] +
          Real.exp 64 * lam ^ 3 / 6 * ∫ u, |u| ^ 3 ∂μY)
        linarith)
    calc Z ^ k ≤ (Real.exp (lam ^ 2 / 2 * Var[id; μY] +
            Real.exp 64 * lam ^ 3 / 6 * ∫ u, |u| ^ 3 ∂μY)) ^ k :=
          pow_le_pow_left₀ hZ_pos.le h1 k
      _ = Real.exp ((k : ℝ) * (lam ^ 2 / 2 * Var[id; μY] +
            Real.exp 64 * lam ^ 3 / 6 * ∫ u, |u| ^ 3 ∂μY)) := (Real.exp_nat_mul _ k).symm
      _ ≤ Real.exp (lam ^ 2 * v / 2 + Real.exp 64 * 44000 * D) := by
          refine Real.exp_le_exp.mpr ?_
          have hterm1 : (k : ℝ) * (lam ^ 2 / 2 * Var[id; μY]) = lam ^ 2 * v / 2 := by
            dsimp only [v]; ring
          have hlam3 : lam ^ 3 ≤ (32 * x) ^ 3 := pow_le_pow_left₀ hlam_pos.le hlam_le 3
          have hterm2 : (k : ℝ) * (Real.exp 64 * lam ^ 3 / 6 * ∫ u, |u| ^ 3 ∂μY) ≤
              Real.exp 64 * 44000 * D := by
            calc (k : ℝ) * (Real.exp 64 * lam ^ 3 / 6 * ∫ u, |u| ^ 3 ∂μY)
                = Real.exp 64 * lam ^ 3 / 6 * ((k : ℝ) * ∫ u, |u| ^ 3 ∂μY) := by ring
              _ ≤ Real.exp 64 * (32 * x) ^ 3 / 6 * (8 * D / x ^ 3) := by gcongr
              _ = Real.exp 64 * (32 ^ 3 * 8 / 6) * D := by field_simp [hx_pos.ne']
              _ ≤ Real.exp 64 * 44000 * D := by
                  have hnn : 0 ≤ Real.exp 64 * D := by positivity
                  nlinarith
          linarith
  -- Support, variance, and third central moment under ν
  have hν_ac : ν ≪ μY := withDensity_absolutelyContinuous _ _
  have hν_supp : ∀ᵐ u ∂ν, |u| ≤ 2 / x := hν_ac hY_supp
  have hν_var_ge : Real.exp (-128) * Var[id; μY] ≤ Var[id; ν] := by
    have := variance_expTilted_ge (μ := μY) hφ_meas hφ_bd hY_supp
    simpa [Z, ν, show (-2 : ℝ) * 64 = -128 by norm_num] using this
  have hν_var_pos : 0 < Var[id; ν] :=
    (mul_pos (Real.exp_pos _) hvar_pos).trans_le hν_var_ge
  set σν := Real.sqrt ((k : ℝ) * Var[id; ν])
  have hσν_ge : Real.exp (-64) / 4 ≤ σν := by
    have hk_var_ge : (Real.exp (-64) / 4) ^ 2 ≤ (k : ℝ) * Var[id; ν] := by
      have hsq : (Real.exp (-64) / 4) ^ 2 = Real.exp (-128) / 16 := by
        rw [div_pow, ← Real.exp_nat_mul]; norm_num
      rw [hsq]
      calc Real.exp (-128) / 16 ≤ Real.exp (-128) * (1 / 8) := by
            nlinarith [Real.exp_pos (-128 : ℝ)]
        _ ≤ Real.exp (-128) * v := mul_le_mul_of_nonneg_left hY_var_lo (Real.exp_nonneg _)
        _ = (k : ℝ) * (Real.exp (-128) * Var[id; μY]) := by dsimp only [v]; ring
        _ ≤ (k : ℝ) * Var[id; ν] := mul_le_mul_of_nonneg_left hν_var_ge hk_pos.le
    rw [Real.le_sqrt (by positivity) (by positivity)]
    exact hk_var_ge
  have hσν_pos : 0 < σν := lt_of_lt_of_le (by positivity) hσν_ge
  have hν_cube_le : (k : ℝ) * ∫ u, |u - ν[id]| ^ 3 ∂ν ≤ 64 * Real.exp 128 * D / x ^ 3 := by
    have hν_int3 : Integrable (fun u : ℝ ↦ |u| ^ 3) ν :=
      Integrable.of_bound (continuous_abs.pow 3).aestronglyMeasurable ((2 / x) ^ 3)
        (hν_supp.mono fun u hu ↦ by
          rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) 3)]
          exact pow_le_pow_left₀ (abs_nonneg _) hu 3)
    have hν_int1 : Integrable (fun u : ℝ ↦ u) ν :=
      Integrable.of_bound aestronglyMeasurable_id (2 / x)
        (hν_supp.mono fun u hu ↦ by rwa [Real.norm_eq_abs])
    have hci : Integrable (fun u : ℝ ↦ |u - ν[id]| ^ 3) ν :=
      Integrable.of_bound ((continuous_id.sub continuous_const).abs.pow 3).aestronglyMeasurable
        ((2 / x + |ν[id]|) ^ 3) (hν_supp.mono fun u hu ↦ by
          rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) 3)]
          exact pow_le_pow_left₀ (abs_nonneg _)
            ((abs_sub _ _).trans (add_le_add hu le_rfl)) 3)
    have hcent_le : ∫ u, |u - ν[id]| ^ 3 ∂ν ≤ 8 * ∫ u, |u| ^ 3 ∂ν :=
      integral_abs_sub_mean_pow_three_le (f := id) hν_int1 hν_int3 hci
    have hraw_le : ∫ u, |u| ^ 3 ∂ν ≤ Real.exp 128 * ∫ u, |u| ^ 3 ∂μY := by
      rw [integral_expTilted (μ := μY) hφ_meas hφ_bd (fun u ↦ |u| ^ 3)]
      have hnum : ∫ u, Real.exp (φ u) * |u| ^ 3 ∂μY ≤ Real.exp 64 * ∫ u, |u| ^ 3 ∂μY := by
        have hint : Integrable (fun u ↦ Real.exp (φ u) * |u| ^ 3) μY :=
          Integrable.mono' (hY_int3.const_mul (Real.exp 64))
            ((Real.continuous_exp.measurable.comp hφ_meas).mul
              (continuous_abs.pow 3).measurable).aestronglyMeasurable
            (Eventually.of_forall fun u ↦ by
              rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (by positivity))]
              exact mul_le_mul_of_nonneg_right
                (Real.exp_le_exp.mpr (abs_le.mp (hφ_bd u)).2) (pow_nonneg (abs_nonneg _) 3))
        calc ∫ u, Real.exp (φ u) * |u| ^ 3 ∂μY
            ≤ ∫ u, Real.exp 64 * |u| ^ 3 ∂μY :=
              integral_mono hint (hY_int3.const_mul _) fun u ↦
                mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (abs_le.mp (hφ_bd u)).2)
                  (pow_nonneg (abs_nonneg _) 3)
          _ = Real.exp 64 * ∫ u, |u| ^ 3 ∂μY := integral_const_mul _ _
      calc (∫ u, Real.exp (φ u) * |u| ^ 3 ∂μY) / Z
          ≤ (Real.exp 64 * ∫ u, |u| ^ 3 ∂μY) / Real.exp (-64) :=
            div_le_div₀ (by positivity) hnum (Real.exp_pos _) hZ_ge
        _ = Real.exp 128 * ∫ u, |u| ^ 3 ∂μY := by
            rw [div_eq_mul_inv, Real.exp_neg, inv_inv, mul_comm, ← mul_assoc, ← Real.exp_add]
            norm_num
    calc (k : ℝ) * ∫ u, |u - ν[id]| ^ 3 ∂ν
        ≤ (k : ℝ) * (8 * (Real.exp 128 * ∫ u, |u| ^ 3 ∂μY)) :=
          mul_le_mul_of_nonneg_left
            (hcent_le.trans (mul_le_mul_of_nonneg_left hraw_le (by norm_num))) hk_pos.le
      _ = 8 * Real.exp 128 * ((k : ℝ) * ∫ u, |u| ^ 3 ∂μY) := by ring
      _ ≤ 8 * Real.exp 128 * (8 * D / x ^ 3) :=
          mul_le_mul_of_nonneg_left hY_cube (by positivity)
      _ = 64 * Real.exp 128 * D / x ^ 3 := by ring
  -- Change of measure and slab bound
  let A : Set (Fin k → ℝ) := {y : Fin k → ℝ | t ≤ ∑ i, y i}
  have hA_meas : MeasurableSet A :=
    measurableSet_le measurable_const (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i)
  rw [pi_measureReal_eq_expTilted k hφ_meas hφ_bd hA_meas]
  set Pν := Measure.pi (fun _ : Fin k ↦ ν)
  have hφ_sum_ae : ∀ᵐ y ∂Pν, ∑ i : Fin k, φ (y i) = lam * ∑ i : Fin k, y i := by
    have hcoord : ∀ i : Fin k, ∀ᵐ y ∂Pν, φ (y i) = lam * y i := fun i ↦ by
      have hmp := MeasureTheory.measurePreserving_eval (fun _ : Fin k ↦ ν) i
      exact hmp.quasiMeasurePreserving.ae (hν_ac hφ_ae)
    filter_upwards [ae_all_iff.mpr hcoord] with y hy
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ hy i
  have hint_eq : ∫ y in A, Real.exp (-(∑ i, φ (y i))) ∂Pν =
      Real.exp (-(lam * t)) * ∫ y in A, Real.exp (-(lam * ((∑ i, y i) - t))) ∂Pν := by
    rw [← integral_const_mul]
    refine setIntegral_congr_ae hA_meas ?_
    filter_upwards [hφ_sum_ae] with y hy _
    rw [hy, ← Real.exp_add]
    congr 1; ring
  rw [hint_eq]
  -- Bound each slab by Berry–Esseen
  set B_slab : ℝ := (16 * Real.exp 64 + 6912 * Real.exp 384 * D) / (1 + z)
  have hterm1 : lam⁻¹ / σν ≤ 16 * Real.exp 64 / (1 + z) := by
    have h1 : lam⁻¹ ≤ 4 / (1 + z) := by
      rw [inv_eq_one_div, div_le_div_iff₀ hlam_pos (by linarith)]
      linarith
    calc lam⁻¹ / σν ≤ (4 / (1 + z)) / (Real.exp (-64) / 4) :=
          div_le_div₀ (by positivity) h1 (by positivity) hσν_ge
      _ = 16 * Real.exp 64 / (1 + z) := by
          rw [Real.exp_neg]
          field_simp [(Real.exp_pos 64).ne', (by linarith : 1 + z ≠ 0)]
          norm_num
  have hterm2 : 54 * ((k : ℝ) * ∫ u, |u - ν[id]| ^ 3 ∂ν) / σν ^ 3 ≤
      6912 * Real.exp 384 * D / (1 + z) := by
    have hσν3 : (Real.exp (-64) / 4) ^ 3 ≤ σν ^ 3 :=
      pow_le_pow_left₀ (by positivity) hσν_ge 3
    have hz_le_x : 1 + z ≤ 17 * x := by
      have hsqv_ge : (1 / 4 : ℝ) ≤ Real.sqrt v := by
        rw [Real.le_sqrt (by norm_num) hv_pos.le]; linarith
      have hz_le : z ≤ 16 * x := by
        calc z = t / Real.sqrt v := rfl
          _ ≤ (4 * x) / (1 / 4) := div_le_div₀ (by positivity) ht_le (by norm_num) hsqv_ge
          _ = 16 * x := by ring
      linarith
    have hinvx3 : (1 : ℝ) / x ^ 3 ≤ 17 / (1 + z) := by
      have hx3_ge : x ≤ x ^ 3 := by nlinarith [sq_nonneg (x - 1)]
      calc (1 : ℝ) / x ^ 3 ≤ 1 / x :=
            div_le_div_of_nonneg_left zero_le_one hx_pos hx3_ge
        _ = 17 / (17 * x) := by field_simp [hx_pos.ne']
        _ ≤ 17 / (1 + z) := div_le_div_of_nonneg_left (by norm_num) (by linarith) hz_le_x
    have hpow_exp : ((Real.exp (-64) / 4) ^ 3)⁻¹ = 64 * Real.exp 192 := by
      rw [div_pow, inv_div, ← Real.exp_nat_mul]
      have he : (Real.exp (-(192 : ℝ)))⁻¹ = Real.exp 192 := by rw [Real.exp_neg, inv_inv]
      norm_num [div_eq_mul_inv, he]
    have hcube_num : 54 * ((k : ℝ) * ∫ u, |u - ν[id]| ^ 3 ∂ν) ≤
        3456 * Real.exp 128 * D / x ^ 3 := by
      calc 54 * ((k : ℝ) * ∫ u, |u - ν[id]| ^ 3 ∂ν)
          ≤ 54 * (64 * Real.exp 128 * D / x ^ 3) :=
            mul_le_mul_of_nonneg_left hν_cube_le (by norm_num)
        _ = 3456 * Real.exp 128 * D / x ^ 3 := by ring
    have he_mul : Real.exp 128 * Real.exp 192 = Real.exp 320 := by
      rw [← Real.exp_add]; norm_num
    have he64 : (1024 : ℝ) ≤ Real.exp 64 := by
      have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have h2 : (2 : ℝ) ^ 10 ≤ (Real.exp 1) ^ 10 := pow_le_pow_left₀ (by norm_num) h1 10
      rw [← Real.exp_nat_mul] at h2
      have h3 : Real.exp 10 ≤ Real.exp 64 := Real.exp_le_exp.mpr (by norm_num)
      norm_num at h2
      linarith
    have hprod : Real.exp 320 * Real.exp 64 = Real.exp 384 := by
      rw [← Real.exp_add]; norm_num
    have hcoef : 221184 * 17 * Real.exp 320 * D ≤ 6912 * Real.exp 384 * D := by
      have hnn : 0 ≤ Real.exp 320 * D := by positivity
      rw [← hprod]
      nlinarith
    calc 54 * ((k : ℝ) * ∫ u, |u - ν[id]| ^ 3 ∂ν) / σν ^ 3
        ≤ (3456 * Real.exp 128 * D / x ^ 3) / (Real.exp (-64) / 4) ^ 3 :=
          div_le_div₀ (by positivity) hcube_num (by positivity) hσν3
      _ = (3456 * Real.exp 128 * D) * ((Real.exp (-64) / 4) ^ 3)⁻¹ * (1 / x ^ 3) := by ring
      _ = (3456 * Real.exp 128 * D) * (64 * Real.exp 192) * (1 / x ^ 3) := by rw [hpow_exp]
      _ = 221184 * (Real.exp 128 * Real.exp 192) * D * (1 / x ^ 3) := by ring
      _ ≤ 221184 * Real.exp 320 * D * (17 / (1 + z)) := by
          rw [he_mul]
          exact mul_le_mul_of_nonneg_left hinvx3 (by positivity)
      _ = (221184 * 17 * Real.exp 320 * D) / (1 + z) := by ring
      _ ≤ 6912 * Real.exp 384 * D / (1 + z) := div_le_div_of_nonneg_right hcoef (by linarith)
  have hslab : ∀ j : ℕ,
      Pν.real {y : Fin k → ℝ | t + (j : ℝ) * lam⁻¹ ≤ ∑ i, y i ∧
        ∑ i, y i < t + ((j + 1 : ℕ) : ℝ) * lam⁻¹} ≤ B_slab := by
    intro j
    have hbe := pi_interval_prob_le_berryEsseen (ν := ν) hk hν_supp hν_var_pos
      (inv_pos.mpr hlam_pos) (t + (j : ℝ) * lam⁻¹)
    have hshift : t + (j : ℝ) * lam⁻¹ + lam⁻¹ = t + ((j + 1 : ℕ) : ℝ) * lam⁻¹ := by
      push_cast; ring
    rw [hshift] at hbe
    have hsum_eq : 16 * Real.exp 64 / (1 + z) + 6912 * Real.exp 384 * D / (1 + z) = B_slab := by
      dsimp only [B_slab]; ring
    linarith [hbe]
  have hslab_int := setIntegral_exp_slab_le (Pν := Pν) (t := t) hlam_pos hslab
  -- Combine Z^k * exp (-lam * t) with slab bound using lam^2 * v / 2 - lam * t = -z^2 / 2
  have hexp_comb : lam ^ 2 * v / 2 - lam * t = -z ^ 2 / 2 := by
    have hsq : Real.sqrt v ^ 2 = v := Real.sq_sqrt hv_pos.le
    dsimp only [lam, z]
    rw [div_pow, div_pow, hsq]
    field_simp [hv_pos.ne']
    ring
  have hpref : Z ^ k * Real.exp (-(lam * t)) ≤
      Real.exp (Real.exp 64 * 44000 * D) * Real.exp (-z ^ 2 / 2) := by
    calc Z ^ k * Real.exp (-(lam * t))
        ≤ Real.exp (lam ^ 2 * v / 2 + Real.exp 64 * 44000 * D) * Real.exp (-(lam * t)) :=
          mul_le_mul_of_nonneg_right hZk_le (Real.exp_nonneg _)
      _ = Real.exp ((lam ^ 2 * v / 2 - lam * t) + Real.exp 64 * 44000 * D) := by
          rw [← Real.exp_add]; congr 1; ring
      _ = Real.exp (-z ^ 2 / 2 + Real.exp 64 * 44000 * D) := by rw [hexp_comb]
      _ = Real.exp (Real.exp 64 * 44000 * D) * Real.exp (-z ^ 2 / 2) := by
          rw [add_comm, Real.exp_add]
  have hint_nn : 0 ≤ ∫ y in A, Real.exp (-(lam * ((∑ i, y i) - t))) ∂Pν :=
    setIntegral_nonneg hA_meas fun _ _ ↦ Real.exp_nonneg _
  rw [← mul_assoc]
  calc (Z ^ k * Real.exp (-(lam * t))) *
        ∫ y in A, Real.exp (-(lam * ((∑ i, y i) - t))) ∂Pν
      ≤ (Real.exp (Real.exp 64 * 44000 * D) * Real.exp (-z ^ 2 / 2)) *
        ((Real.exp 1 / (Real.exp 1 - 1)) * B_slab) :=
        mul_le_mul hpref hslab_int hint_nn (by positivity)
    _ = Real.exp (Real.exp 64 * 44000 * D) * (Real.exp 1 / (Real.exp 1 - 1)) *
        (16 * Real.exp 64 + 6912 * Real.exp 384 * D) * (Real.exp (-z ^ 2 / 2) / (1 + z)) := by
        dsimp only [B_slab]; ring

/-- **Fixed-threshold bounded-increment maximal bound**: for any `D ≥ 1`, there exists `C > 0`
(depending only on `D`) such that for every probability space `(Ω, P)`, `k ≥ 1`, `x ≥ 1`,
`0 ≤ b ≤ 3 * x`, and i.i.d. `B : ℕ → Ω → ℝ` satisfying `|B 0| ≤ x⁻¹` a.s.,
`1/4 ≤ k * E[B 0^2] ≤ 4`, `k * |E[B 0]| ≤ D / x`, and `k * E[|B 0|^3] ≤ D / x^3`,
`P.real {ω | b ≤ walkPrefixMax B k ω} ≤ C * gaussianQ (b / √(k * E[B 0^2]))`. -/
theorem bounded_endpoint_max_bound {D : ℝ} (hD : 1 ≤ D) :
    ∃ C > 0, ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {k : ℕ}, 1 ≤ k → ∀ {x b : ℝ}, 1 ≤ x → 0 ≤ b → b ≤ 3 * x →
      ∀ {B : ℕ → Ω → ℝ}, iIndepFun B P →
      (∀ j, IdentDistrib (B j) (B 0) P P) →
      (∀ᵐ ω ∂P, |B 0 ω| ≤ x⁻¹) →
      1 / 4 ≤ (k : ℝ) * ∫ ω, B 0 ω ^ 2 ∂P →
      (k : ℝ) * ∫ ω, B 0 ω ^ 2 ∂P ≤ 4 →
      (k : ℝ) * |P[B 0]| ≤ D / x →
      (k : ℝ) * ∫ ω, |B 0 ω| ^ 3 ∂P ≤ D / x ^ 3 →
      P.real {ω | b ≤ walkPrefixMax B k ω} ≤
        C * gaussianQ (b / Real.sqrt ((k : ℝ) * ∫ ω, B 0 ω ^ 2 ∂P)) := by
  set x0 : ℝ := max 8 (30000 * D)
  have hx0_pos : 0 < x0 := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  set C_cram : ℝ := 4 * (Real.exp (Real.exp 64 * 44000 * D) * (Real.exp 1 / (Real.exp 1 - 1)) *
    (16 * Real.exp 64 + 6912 * Real.exp 384 * D)) * (6 * 6 * Real.exp (400000 * D))
  set C : ℝ := max ((gaussianQ (6 * x0))⁻¹) (max ((gaussianQ 12)⁻¹) C_cram)
  have hC_pos : 0 < C :=
    lt_of_lt_of_le (inv_pos.mpr (gaussianQ_pos _)) (le_max_left _ _)
  refine ⟨C, hC_pos, ?_⟩
  intro Ω _ P _ k hk x b hx hb0 hb3 B hind hident hbd hnu_lo hnu_hi hmean hcube
  set ν := (k : ℝ) * ∫ ω, B 0 ω ^ 2 ∂P
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hx_pos : 0 < x := by linarith
  have hν_pos : 0 < ν := by linarith
  have hsqν_pos : 0 < Real.sqrt ν := Real.sqrt_pos.mpr hν_pos
  have hsqν_ge : (1 / 2 : ℝ) ≤ Real.sqrt ν := by
    rw [Real.le_sqrt (by norm_num) hν_pos.le]; linarith
  have hsqν_le : Real.sqrt ν ≤ 2 := by
    rw [Real.sqrt_le_iff]; exact ⟨by norm_num, by linarith⟩
  have hb_div_le : b / Real.sqrt ν ≤ 6 * x := by
    calc b / Real.sqrt ν ≤ (3 * x) / (1 / 2) :=
          div_le_div₀ (by positivity) hb3 (by norm_num) hsqν_ge
      _ = 6 * x := by ring
  -- Case 1: x ≤ x0
  by_cases hsmall : x ≤ x0
  · have hq_ge : gaussianQ (6 * x0) ≤ gaussianQ (b / Real.sqrt ν) :=
      antitone_gaussianQ (hb_div_le.trans (by linarith))
    have h1 : (1 : ℝ) ≤ C * gaussianQ (b / Real.sqrt ν) :=
      calc (1 : ℝ) = (gaussianQ (6 * x0))⁻¹ * gaussianQ (6 * x0) :=
            (inv_mul_cancel₀ (gaussianQ_ne_zero _)).symm
        _ ≤ C * gaussianQ (b / Real.sqrt ν) :=
            mul_le_mul (le_max_left _ _) hq_ge (gaussianQ_nonneg _) hC_pos.le
    exact measureReal_le_one.trans h1
  -- Case 2: x > x0
  push Not at hsmall
  have hx_ge8 : 8 ≤ x := (le_max_left _ _).trans hsmall.le
  have hx_geD : 30000 * D ≤ x := (le_max_right _ _).trans hsmall.le
  set μB := P[B 0]
  have hB_aem : ∀ j, AEMeasurable (B j) P := fun j ↦ (hident j).aemeasurable_fst
  have hB0_int1 : Integrable (B 0) P :=
    Integrable.of_bound (hB_aem 0).aestronglyMeasurable x⁻¹
      (hbd.mono fun ω hω ↦ by rwa [Real.norm_eq_abs])
  have hB0_int2 : Integrable (fun ω ↦ B 0 ω ^ 2) P :=
    Integrable.of_bound ((hB_aem 0).pow_const 2).aestronglyMeasurable (x⁻¹ ^ 2)
      (hbd.mono fun ω hω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hω 2)
  have hB0_int3 : Integrable (fun ω ↦ |B 0 ω| ^ 3) P :=
    Integrable.of_bound ((hB_aem 0).norm.pow_const 3).aestronglyMeasurable (x⁻¹ ^ 3)
      (hbd.mono fun ω hω ↦ by
        rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) 3)]
        exact pow_le_pow_left₀ (abs_nonneg _) hω 3)
  have hμB_le : |μB| ≤ x⁻¹ := by
    calc |μB| ≤ ∫ ω, |B 0 ω| ∂P := abs_integral_le_integral_abs
      _ ≤ ∫ _ω, x⁻¹ ∂P := integral_mono_ae hB0_int1.abs (integrable_const _) hbd
      _ = x⁻¹ := by simp
  have hkμB2 : (k : ℝ) * μB ^ 2 ≤ D / x ^ 2 := by
    have h1 : (k : ℝ) * μB ^ 2 = ((k : ℝ) * |μB|) * |μB| := by rw [mul_assoc, ← sq, sq_abs]
    rw [h1]
    calc ((k : ℝ) * |μB|) * |μB| ≤ (D / x) * x⁻¹ :=
          mul_le_mul hmean hμB_le (abs_nonneg _) (by positivity)
      _ = D / x ^ 2 := by field_simp [hx_pos.ne']
  have hvar_eq : (k : ℝ) * Var[B 0; P] = ν - (k : ℝ) * μB ^ 2 := by
    have hmem : MemLp (B 0) 2 P :=
      memLp_of_bounded (hbd.mono fun _ hω ↦ abs_le.mp hω) (hB_aem 0).aestronglyMeasurable 2
    rw [variance_eq_sub hmem, mul_sub]
    rfl
  set v := (k : ℝ) * Var[B 0; P]
  have hv_lo : 1 / 8 ≤ v := by
    have hD_x2 : D / x ^ 2 ≤ 1 / 8 := by
      have : 8 * D ≤ x ^ 2 := by nlinarith
      rw [div_le_iff₀ (by positivity)]
      linarith
    linarith [hvar_eq, hkμB2, hnu_lo]
  have hv_hi : v ≤ 4 := by
    have : 0 ≤ (k : ℝ) * μB ^ 2 := by positivity
    linarith [hvar_eq, hnu_hi]
  have hv_pos : 0 < v := by linarith
  have hvar_pos : 0 < Var[B 0; P] := pos_of_mul_pos_right hv_pos hk_pos.le
  have hY_cube : (k : ℝ) * ∫ ω, |B 0 ω - μB| ^ 3 ∂P ≤ 8 * D / x ^ 3 := by
    have hci : Integrable (fun ω ↦ |B 0 ω - μB| ^ 3) P :=
      Integrable.of_bound (((hB_aem 0).sub_const μB).norm.pow_const 3).aestronglyMeasurable
        ((2 / x) ^ 3) (hbd.mono fun ω hω ↦ by
          rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) 3)]
          have h2x : |B 0 ω - μB| ≤ 2 / x := by
            have := (abs_sub (B 0 ω) μB).trans (add_le_add hω hμB_le)
            linarith [show x⁻¹ + x⁻¹ = 2 / x by ring]
          exact pow_le_pow_left₀ (abs_nonneg _) h2x 3)
    have hcent := integral_abs_sub_mean_pow_three_le hB0_int1 hB0_int3 hci
    calc (k : ℝ) * ∫ ω, |B 0 ω - μB| ^ 3 ∂P
        ≤ (k : ℝ) * (8 * ∫ ω, |B 0 ω| ^ 3 ∂P) :=
          mul_le_mul_of_nonneg_left hcent hk_pos.le
      _ = 8 * ((k : ℝ) * ∫ ω, |B 0 ω| ^ 3 ∂P) := by ring
      _ ≤ 8 * (D / x ^ 3) := mul_le_mul_of_nonneg_left hcube (by norm_num)
      _ = 8 * D / x ^ 3 := by ring
  -- Apply completion inequality
  have hcomp := bounded_completion_bound hk hind hident hB0_int3 hvar_pos b
  set a := 2 * (k : ℝ) * |μB| + 432 * (∫ ω, |B 0 ω - μB| ^ 3 ∂P) / Var[B 0; P]
  have ha_le : a ≤ 28000 * D / x := by
    have h1 : 2 * (k : ℝ) * |μB| ≤ 2 * D / x := by
      have := mul_le_mul_of_nonneg_left hmean (by norm_num : (0 : ℝ) ≤ 2)
      linarith [show 2 * (D / x) = 2 * D / x by ring]
    have h2 : 432 * (∫ ω, |B 0 ω - μB| ^ 3 ∂P) / Var[B 0; P] ≤ 27648 * D / x ^ 3 := by
      have heq : 432 * (∫ ω, |B 0 ω - μB| ^ 3 ∂P) / Var[B 0; P] =
          432 * ((k : ℝ) * ∫ ω, |B 0 ω - μB| ^ 3 ∂P) / v := by
        dsimp only [v]; field_simp [hk_pos.ne', hvar_pos.ne']
      rw [heq]
      calc 432 * ((k : ℝ) * ∫ ω, |B 0 ω - μB| ^ 3 ∂P) / v
          ≤ 432 * (8 * D / x ^ 3) / (1 / 8) :=
            div_le_div₀ (by positivity)
              (mul_le_mul_of_nonneg_left hY_cube (by norm_num)) (by norm_num) hv_lo
        _ = 27648 * D / x ^ 3 := by ring
    have hx3_ge : x ≤ x ^ 3 := by nlinarith [sq_nonneg (x - 1)]
    have h3 : 27648 * D / x ^ 3 ≤ 27648 * D / x :=
      div_le_div_of_nonneg_left (by positivity) hx_pos hx3_ge
    have hsum_le : 2 * D / x + 27648 * D / x ≤ 28000 * D / x := by
      have : (0 : ℝ) ≤ 350 * (D / x) := by positivity
      linarith [show 2 * D / x + 27648 * D / x = 27650 * (D / x) by ring,
        show 28000 * D / x = 28000 * (D / x) by ring]
    dsimp only [a]
    linarith
  set t := b - a - (k : ℝ) * μB
  have htb_abs : |t - b| ≤ 28001 * D / x := by
    have h1 : t - b = -(a + (k : ℝ) * μB) := by dsimp only [t]; ring
    rw [h1, abs_neg]
    have ha_nn : 0 ≤ a := by
      dsimp only [a]
      exact add_nonneg (by positivity)
        (div_nonneg (mul_nonneg (by norm_num) (integral_nonneg fun _ ↦ by positivity)) hvar_pos.le)
    calc |a + (k : ℝ) * μB| ≤ |a| + |(k : ℝ) * μB| := abs_add_le _ _
      _ = a + (k : ℝ) * |μB| := by rw [abs_of_nonneg ha_nn, abs_mul, abs_of_pos hk_pos]
      _ ≤ 28000 * D / x + D / x := add_le_add ha_le hmean
      _ = 28001 * D / x := by ring
  have htb_le1 : |t - b| ≤ 1 := by
    have : 28001 * D / x ≤ 1 := by
      rw [div_le_one hx_pos]; linarith
    exact htb_abs.trans this
  set z := t / Real.sqrt v
  -- Case 2a: z ≤ 1
  by_cases hz_le1 : z ≤ 1
  · have hb_le_6 : b ≤ 6 := by
      have hsqv_le2 : Real.sqrt v ≤ 2 := by
        rw [Real.sqrt_le_iff]; exact ⟨by norm_num, by linarith⟩
      have ht_le2 : t ≤ 2 := by
        have := (div_le_iff₀ (Real.sqrt_pos.mpr hv_pos)).mp hz_le1
        linarith
      linarith [(abs_le.mp htb_le1).1]
    have hb_div_le12 : b / Real.sqrt ν ≤ 12 := by
      calc b / Real.sqrt ν ≤ 6 / (1 / 2) :=
            div_le_div₀ (by norm_num) hb_le_6 (by norm_num) hsqν_ge
        _ = 12 := by ring
    have hq_ge : gaussianQ 12 ≤ gaussianQ (b / Real.sqrt ν) := antitone_gaussianQ hb_div_le12
    have hC_ge : (gaussianQ 12)⁻¹ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
    exact measureReal_le_one.trans <|
      calc (1 : ℝ) = (gaussianQ 12)⁻¹ * gaussianQ 12 :=
            (inv_mul_cancel₀ (gaussianQ_ne_zero _)).symm
        _ ≤ C * gaussianQ (b / Real.sqrt ν) :=
            mul_le_mul hC_ge hq_ge (gaussianQ_nonneg _) hC_pos.le
  -- Case 2b: z > 1
  push Not at hz_le1
  have ht_pos : 0 < t := by
    have := (lt_div_iff₀ (Real.sqrt_pos.mpr hv_pos)).mp hz_le1
    linarith [Real.sqrt_pos.mpr hv_pos]
  have ht_le4x : t ≤ 4 * x := by linarith [(abs_le.mp htb_le1).2]
  -- Push forward centered tuple (B_0 - μB, ..., B_{k-1} - μB) to Measure.pi μY
  let Y : ℕ → Ω → ℝ := fun j ω ↦ B j ω - μB
  let μY : Measure ℝ := P.map (Y 0)
  have hY_aem : ∀ j, AEMeasurable (Y j) P := fun j ↦ (hB_aem j).sub_const μB
  have : IsProbabilityMeasure μY :=
    (Measure.isProbabilityMeasure_map_iff (hY_aem 0)).mpr inferInstance
  have hY_ind : iIndepFun (fun (i : Fin k) ω ↦ Y i.val ω) P := by
    have h1 : iIndepFun Y P := hind.comp (fun _ u ↦ u - μB) (fun _ ↦ measurable_id.sub_const μB)
    exact h1.precomp Fin.val_injective
  have hY_map : ∀ i : Fin k, P.map (Y i.val) = μY := fun i ↦ by
    have hi : IdentDistrib (Y i.val) (Y 0) P P :=
      (hident i.val).comp (measurable_id.sub_const μB)
    exact hi.map_eq
  have hpi_map : P.map (fun ω (i : Fin k) ↦ Y i.val ω) = Measure.pi (fun _ : Fin k ↦ μY) := by
    have h1 := hY_ind.map_fun_eq_infinitePi_map₀' (fun (i : Fin k) ↦ hY_aem i.val)
    rw [Measure.infinitePi_eq_pi] at h1
    simpa only [hY_map] using h1
  have htail_eq : P.real {ω | b - a ≤ walkSum B k ω} =
      (Measure.pi (fun _ : Fin k ↦ μY)).real {y : Fin k → ℝ | t ≤ ∑ i, y i} := by
    rw [← hpi_map]
    simp only [Measure.real]
    congr 1
    rw [Measure.map_apply_of_aemeasurable (aemeasurable_pi_iff.mpr fun (i : Fin k) ↦ hY_aem i.val)
        (measurableSet_le measurable_const
          (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i))]
    congr 1; ext ω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, walkSum_def, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, t]
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ B i ω) k]
    constructor <;> intro h <;> linarith
  -- Transfer μY properties from Y 0
  have hY_supp : ∀ᵐ u ∂μY, |u| ≤ 2 / x := by
    have h1 : ∀ᵐ ω ∂P, |Y 0 ω| ≤ 2 / x := hbd.mono fun ω hω ↦ by
      have := (abs_sub (B 0 ω) μB).trans (add_le_add hω hμB_le)
      linarith [show x⁻¹ + x⁻¹ = 2 / x by ring]
    exact (ae_map_iff (hY_aem 0)
      (measurableSet_le continuous_abs.measurable measurable_const)).mpr h1
  have hY_mean : ∫ u, u ∂μY = 0 := by
    have hm := integral_map (μ := P) (φ := Y 0) (f := fun u : ℝ ↦ u) (hY_aem 0)
      aestronglyMeasurable_id
    rw [hm]
    simp only [Y]
    rw [integral_sub hB0_int1 (integrable_const _), integral_const, probReal_univ, one_smul]
    exact sub_self μB
  have hY_var_eq : Var[id; μY] = Var[B 0; P] := by
    rw [variance_eq_integral aemeasurable_id, variance_eq_integral (hB_aem 0)]
    simp only [id_eq, hY_mean, sub_zero]
    exact integral_map (μ := P) (φ := Y 0) (f := fun u : ℝ ↦ u ^ 2) (hY_aem 0)
      (continuous_pow 2).aestronglyMeasurable
  have hY_cube_eq : ∫ u, |u| ^ 3 ∂μY = ∫ ω, |B 0 ω - μB| ^ 3 ∂P :=
    integral_map (μ := P) (φ := Y 0) (f := fun u : ℝ ↦ |u| ^ 3) (hY_aem 0)
      (continuous_abs.pow 3).aestronglyMeasurable
  have hcram := pi_sum_ge_cramer_le (μY := μY) hk hD hx hY_supp hY_mean
    (by rwa [hY_var_eq]) (by rwa [hY_var_eq]) (by rwa [hY_cube_eq]) ht_pos ht_le4x
    (by rwa [hY_var_eq])
  simp only [hY_var_eq] at hcram
  -- Compare exp(-z^2/2)/(1+z) with gaussianQ (b / sqrt ν)
  set w := b / Real.sqrt ν
  have hw_nn : 0 ≤ w := div_nonneg hb0 hsqν_pos.le
  have hv_le_ν : v ≤ ν := by
    have : 0 ≤ (k : ℝ) * μB ^ 2 := by positivity
    linarith [hvar_eq]
  have hz2_diff : w ^ 2 - z ^ 2 ≤ 800000 * D := by
    have hdiff_split : w ^ 2 - z ^ 2 ≤ (b ^ 2 - t ^ 2) / ν := by
      have hw2 : w ^ 2 = b ^ 2 / ν := by
        dsimp only [w]; rw [div_pow, Real.sq_sqrt hν_pos.le]
      have hz2 : z ^ 2 = t ^ 2 / v := by
        dsimp only [z]; rw [div_pow, Real.sq_sqrt hv_pos.le]
      rw [hw2, hz2]
      have hdiv : t ^ 2 / ν ≤ t ^ 2 / v :=
        div_le_div_of_nonneg_left (sq_nonneg t) hv_pos hv_le_ν
      linarith [show b ^ 2 / ν - t ^ 2 / ν = (b ^ 2 - t ^ 2) / ν by ring]
    have hbt_sum : b + t ≤ 7 * x := by linarith
    have hbt_diff : b - t ≤ 28001 * D / x := by linarith [(abs_le.mp htb_abs).1]
    have hbt_prod : b ^ 2 - t ^ 2 ≤ 196007 * D := by
      calc b ^ 2 - t ^ 2 = (b + t) * (b - t) := by ring
        _ ≤ (7 * x) * (28001 * D / x) := by
            rcases le_or_gt 0 (b - t) with hbt0 | hbt0
            · exact mul_le_mul hbt_sum hbt_diff hbt0 (by positivity)
            · exact (mul_nonpos_of_nonneg_of_nonpos (by linarith) hbt0.le).trans (by positivity)
        _ = 196007 * D := by field_simp [hx_pos.ne']; norm_num
    calc w ^ 2 - z ^ 2 ≤ (b ^ 2 - t ^ 2) / ν := hdiff_split
      _ ≤ (196007 * D) / (1 / 4) := by
          rcases le_or_gt 0 (b ^ 2 - t ^ 2) with h0 | h0
          · exact div_le_div₀ (by positivity) hbt_prod (by norm_num) hnu_lo
          · exact (div_nonpos_of_nonpos_of_nonneg h0.le hν_pos.le).trans (by positivity)
      _ = 784028 * D := by ring
      _ ≤ 800000 * D := by linarith
  have hw_le_z : 1 + w ≤ 6 * (1 + z) := by
    have ht_ge_b : b - 1 ≤ t := by linarith [(abs_le.mp htb_le1).1]
    have hsqv_le_sqν : Real.sqrt v ≤ Real.sqrt ν := Real.sqrt_le_sqrt hv_le_ν
    have hw_le : w ≤ z + 2 := by
      have h1 : (b - 1) / Real.sqrt ν ≤ t / Real.sqrt v := by
        calc (b - 1) / Real.sqrt ν ≤ t / Real.sqrt ν :=
              div_le_div_of_nonneg_right ht_ge_b hsqν_pos.le
          _ ≤ t / Real.sqrt v := div_le_div_of_nonneg_left ht_pos.le (Real.sqrt_pos.mpr hv_pos)
              hsqv_le_sqν
      have h2 : 1 / Real.sqrt ν ≤ 2 := by
        calc (1 : ℝ) / Real.sqrt ν ≤ 1 / (1 / 2) :=
              div_le_div_of_nonneg_left zero_le_one (by norm_num) hsqν_ge
          _ = 2 := by ring
      have h3 : w = (b - 1) / Real.sqrt ν + 1 / Real.sqrt ν := by dsimp only [w]; ring
      linarith
    linarith
  have hcomp_exp : Real.exp (-z ^ 2 / 2) / (1 + z) ≤
      6 * 6 * Real.exp (400000 * D) * gaussianQ w := by
    have hmills := exp_neg_sq_div_two_div_le_gaussianQ hw_nn
    have hratio : (1 + w) / (1 + z) ≤ 6 := (div_le_iff₀ (by linarith)).mpr hw_le_z
    have hexp_le : Real.exp (-z ^ 2 / 2) ≤ Real.exp (400000 * D) * Real.exp (-w ^ 2 / 2) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    calc Real.exp (-z ^ 2 / 2) / (1 + z)
        ≤ (Real.exp (400000 * D) * Real.exp (-w ^ 2 / 2)) / (1 + z) :=
          div_le_div_of_nonneg_right hexp_le (by linarith)
      _ = Real.exp (400000 * D) * ((1 + w) / (1 + z)) * (Real.exp (-w ^ 2 / 2) / (1 + w)) := by
          field_simp [(by linarith : 1 + z ≠ 0), (by linarith : 1 + w ≠ 0)]
      _ ≤ Real.exp (400000 * D) * 6 * (6 * gaussianQ w) := by
          gcongr
      _ = 6 * 6 * Real.exp (400000 * D) * gaussianQ w := by ring
  have hC_ge_cram : C_cram ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hpref_nn : 0 ≤ Real.exp (Real.exp 64 * 44000 * D) * (Real.exp 1 / (Real.exp 1 - 1)) *
      (16 * Real.exp 64 + 6912 * Real.exp 384 * D) := by
    have he1 : 1 < Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hdiv_nn : 0 ≤ Real.exp 1 / (Real.exp 1 - 1) := div_nonneg (Real.exp_nonneg _) (by linarith)
    positivity
  calc P.real {ω | b ≤ walkPrefixMax B k ω}
      ≤ 4 * P.real {ω | b - a ≤ walkSum B k ω} := hcomp
    _ = 4 * (Measure.pi (fun _ : Fin k ↦ μY)).real {y : Fin k → ℝ | t ≤ ∑ i, y i} := by
        rw [htail_eq]
    _ ≤ 4 * (Real.exp (Real.exp 64 * 44000 * D) * (Real.exp 1 / (Real.exp 1 - 1)) *
          (16 * Real.exp 64 + 6912 * Real.exp 384 * D) * (Real.exp (-z ^ 2 / 2) / (1 + z))) :=
        mul_le_mul_of_nonneg_left hcram (by norm_num)
    _ ≤ 4 * (Real.exp (Real.exp 64 * 44000 * D) * (Real.exp 1 / (Real.exp 1 - 1)) *
          (16 * Real.exp 64 + 6912 * Real.exp 384 * D) *
          (6 * 6 * Real.exp (400000 * D) * gaussianQ w)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcomp_exp hpref_nn) (by norm_num)
    _ = C_cram * gaussianQ w := by dsimp only [C_cram]; ring
    _ ≤ C * gaussianQ w := mul_le_mul_of_nonneg_right hC_ge_cram (gaussianQ_nonneg _)

end BoundedEndpoint


end ProbabilityTheory
