module

public import PaperLib.Analysis.Sobolev.PeriodicBox.Embedding
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.MeanValue
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Two-Dimensional Periodic Ladyzhenskaya Inequality and `H¹ × H¹ → L²` Bilinear Multiplication

This module establishes the two-dimensional periodic Ladyzhenskaya `L⁴` inequality on rectangular
boxes `Ω = (a 0, b 0) × (a 1, b 1)` and constructs the continuous bilinear multiplication operator
`mulH1ToL2 : PeriodicBoxSobolev L 1 →L[ℂ] PeriodicBoxSobolev L 1 →L[ℂ] PeriodicBoxSobolev L 0`:

1. **One-dimensional periodic Agmon inequality**: for `C¹` periodic functions `φ : ℝ → ℂ` on
   `[a, b]` (`a < b`, `φ b = φ a`), the supremum of `‖φ x‖ ^ 2` is controlled by
   `(b - a)⁻¹ * ∫ s in a..b, ‖φ s‖ ^ 2 + √((∫ s in a..b, ‖φ s‖ ^ 2) * (∫ s in a..b, ‖φ' s‖ ^ 2))`
   (and hence with factor `2` as well).
2. **Two-dimensional trigonometric polynomial `L⁴` Ladyzhenskaya bound**: applying the 1D periodic
   Agmon inequality slicewise along `x₀` and `x₁` via Fubini and Cauchy–Schwarz yields
   `∫ x in boxDomain a b, ‖eval a b (projLift _ 1 2 N u) x‖ ^ 4 ≤
     (ladyzhenskayaConst _ * ‖proj _ 1 N u‖ ^ 2) ^ 2`
   and the `L²(Ω)` product estimate `norm_toL2_proj_mul_le`.
3. **Continuous bilinear `H¹ × H¹ → L²` multiplication**: passing to the `L²`-Cauchy limit of
   truncated products `(P_N u)(P_N v)` as `N → ∞` yields `mulH1ToL2 L hL`, together with its
   operator bound `norm_mulH1ToL2_le`, absolutely summable Fourier convolution formula
   `mulH1ToL2_coeff`, commutativity, conjugation equivariance, compatibility with the
   supercritical Banach algebra product `mul`, `L²(Ω)` pointwise identification
   `toL2_mulH1ToL2_ae_eq`, and concrete single-mode evaluation.

## Main declarations

* Constant: `PaperLib.PeriodicBox.ladyzhenskayaConst`,
  `PaperLib.PeriodicBox.ladyzhenskayaConst_def`, `PaperLib.PeriodicBox.ladyzhenskayaConst_pos`,
  `PaperLib.PeriodicBox.ladyzhenskayaConst_nonneg`.
* 1D periodic Agmon bound: `PaperLib.PeriodicBox.agmon_periodic_interval_norm_sq_le_sharp`,
  `PaperLib.PeriodicBox.agmon_periodic_interval_norm_sq_le`.
* 2D trigonometric polynomial Ladyzhenskaya estimates:
  `PaperLib.PeriodicBox.integral_norm_pow_four_eval_projLift_le_l2_h1`,
  `PaperLib.PeriodicBox.integral_norm_pow_four_eval_projLift_le`,
  `PaperLib.PeriodicBox.integral_norm_mul_eval_projLift_sq_le`,
  `PaperLib.PeriodicBox.norm_toL2_proj_mul_le`.
* Bilinear `H¹ × H¹ → L²` product: `PaperLib.PeriodicBox.tendsto_mul_projLift_limUnder`,
  `PaperLib.PeriodicBox.mulH1ToL2`, `PaperLib.PeriodicBox.mulH1ToL2_def`,
  `PaperLib.PeriodicBox.tendsto_proj_mul_mulH1ToL2`, `PaperLib.PeriodicBox.norm_mulH1ToL2_le`,
  `PaperLib.PeriodicBox.summable_coeff_mul_sub_h1`, `PaperLib.PeriodicBox.mulH1ToL2_coeff`,
  `PaperLib.PeriodicBox.mulH1ToL2_comm`, `PaperLib.PeriodicBox.conj_mulH1ToL2`,
  `PaperLib.PeriodicBox.inclusion_mul_eq_mulH1ToL2`, `PaperLib.PeriodicBox.toL2_mulH1ToL2_ae_eq`,
  `PaperLib.PeriodicBox.mulH1ToL2_single`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology _root_.PeriodicBox
open scoped ENNReal InnerProductSpace

namespace PaperLib.PeriodicBox

/-! ### 1. The Two-Dimensional Ladyzhenskaya Constant -/

section Constant

/-- The two-dimensional periodic Ladyzhenskaya constant
`√(((safeLen (L 0))⁻¹ + 2) * ((safeLen (L 1))⁻¹ + 2))`. -/
def ladyzhenskayaConst (L : Fin 2 → ℝ) : ℝ :=
  Real.sqrt (((safeLen (L 0))⁻¹ + 2) * ((safeLen (L 1))⁻¹ + 2))

theorem ladyzhenskayaConst_def (L : Fin 2 → ℝ) :
    ladyzhenskayaConst L = Real.sqrt (((safeLen (L 0))⁻¹ + 2) * ((safeLen (L 1))⁻¹ + 2)) := by
  rfl

/-- `ladyzhenskayaConst L` is strictly positive for every `L : Fin 2 → ℝ`. -/
theorem ladyzhenskayaConst_pos (L : Fin 2 → ℝ) : 0 < ladyzhenskayaConst L := by
  rw [ladyzhenskayaConst_def, Real.sqrt_pos]
  have h0 : 0 < (safeLen (L 0))⁻¹ + 2 := by have := safeLen_pos (L 0); positivity
  have h1 : 0 < (safeLen (L 1))⁻¹ + 2 := by have := safeLen_pos (L 1); positivity
  exact mul_pos h0 h1

/-- `ladyzhenskayaConst L` is nonnegative for every `L : Fin 2 → ℝ`. -/
theorem ladyzhenskayaConst_nonneg (L : Fin 2 → ℝ) : 0 ≤ ladyzhenskayaConst L :=
  (ladyzhenskayaConst_pos L).le

private theorem ladyzhenskayaConst_sq (L : Fin 2 → ℝ) :
    ladyzhenskayaConst L ^ 2 = ((safeLen (L 0))⁻¹ + 2) * ((safeLen (L 1))⁻¹ + 2) := by
  rw [ladyzhenskayaConst_def, Real.sq_sqrt]
  have h0 : 0 < (safeLen (L 0))⁻¹ + 2 := by have := safeLen_pos (L 0); positivity
  have h1 : 0 < (safeLen (L 1))⁻¹ + 2 := by have := safeLen_pos (L 1); positivity
  exact (mul_pos h0 h1).le

end Constant

/-! ### 2. One-Dimensional Periodic Agmon Supremum Bound -/

section AgmonOneDim

private lemma intervalIntegral_mul_le_sqrt_mul_of_nonneg {a b : ℝ} (hab : a ≤ b)
    {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b)) :
    ∫ s in a..b, f s * g s ≤
      Real.sqrt ((∫ s in a..b, f s ^ 2) * (∫ s in a..b, g s ^ 2)) := by
  let A : ℝ := ∫ s in a..b, f s ^ 2
  let B : ℝ := ∫ s in a..b, g s ^ 2
  let C : ℝ := ∫ s in a..b, f s * g s
  have hf2_int : IntervalIntegrable (fun s ↦ f s ^ 2) volume a b :=
    (hf.pow 2).intervalIntegrable_of_Icc hab
  have hg2_int : IntervalIntegrable (fun s ↦ g s ^ 2) volume a b :=
    (hg.pow 2).intervalIntegrable_of_Icc hab
  have hfg_int : IntervalIntegrable (fun s ↦ f s * g s) volume a b :=
    (hf.mul hg).intervalIntegrable_of_Icc hab
  have hdisc : discrim A (-2 * C) B ≤ 0 := by
    refine discrim_le_zero fun t ↦ ?_
    have hnn : 0 ≤ ∫ s in a..b, (t * f s - g s) ^ 2 :=
      intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _
    have hexp : (fun s ↦ (t * f s - g s) ^ 2) =
        fun s ↦ t ^ 2 * (f s ^ 2) + (-2 * t) * (f s * g s) + g s ^ 2 := by ext s; ring
    have hlin : ∫ s in a..b, (t * f s - g s) ^ 2 = t ^ 2 * A + (-2 * t) * C + B := by
      rw [hexp, intervalIntegral.integral_add ((hf2_int.const_mul _).add (hfg_int.const_mul _))
        hg2_int, intervalIntegral.integral_add (hf2_int.const_mul _) (hfg_int.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    linarith
  have hsq : C ^ 2 ≤ A * B := by rw [discrim] at hdisc; linarith
  exact Real.le_sqrt_of_sq_le hsq

private lemma complex_norm_sq_sub_eq_intervalIntegral {a b : ℝ} {φ φ' : ℝ → ℂ}
    (hφ : ContinuousOn φ (Icc a b)) (hφ' : ContinuousOn φ' (Icc a b))
    (hderiv : ∀ y ∈ Ioo a b, HasDerivAt φ (φ' y) y)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    ‖φ t‖ ^ 2 - ‖φ s‖ ^ 2 =
      ∫ y in s..t, 2 * ((φ y).re * (φ' y).re + (φ y).im * (φ' y).im) := by
  have hsub : uIcc s t ⊆ Icc a b := uIcc_subset_Icc hs ht
  have hcont : ContinuousOn (fun y ↦ ‖φ y‖ ^ 2) (uIcc s t) := ((hφ.mono hsub).norm).pow 2
  have hd : ∀ y ∈ Ioo (min s t) (max s t),
      HasDerivWithinAt (fun z ↦ ‖φ z‖ ^ 2)
        (2 * ((φ y).re * (φ' y).re + (φ y).im * (φ' y).im)) (Ioi y) y := by
    intro y hy
    have hy_ab : y ∈ Ioo a b :=
      ⟨lt_of_le_of_lt (le_min hs.1 ht.1) hy.1, lt_of_lt_of_le hy.2 (max_le hs.2 ht.2)⟩
    have hAt := hderiv y hy_ab
    have hre : HasDerivAt (fun z ↦ (φ z).re) (φ' y).re y :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt y hAt
    have him : HasDerivAt (fun z ↦ (φ z).im) (φ' y).im y :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt y hAt
    have hsq := (hre.pow 2).add (him.pow 2)
    have hsq2 : HasDerivAt (fun z ↦ ‖φ z‖ ^ 2)
        (↑(2 : ℕ) * (φ y).re ^ (2 - 1) * (φ' y).re +
          ↑(2 : ℕ) * (φ y).im ^ (2 - 1) * (φ' y).im) y :=
      hsq.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ by
        dsimp only [Pi.add_apply, Pi.pow_apply]
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring)
    refine (hsq2.congr_deriv ?_).hasDerivWithinAt
    simp only [Nat.cast_ofNat]; ring
  have hre_cont : ContinuousOn (fun y ↦ (φ y).re * (φ' y).re + (φ y).im * (φ' y).im) (Icc a b) :=
    ((Complex.continuous_re.comp_continuousOn hφ).mul
      (Complex.continuous_re.comp_continuousOn hφ')).add
      ((Complex.continuous_im.comp_continuousOn hφ).mul
      (Complex.continuous_im.comp_continuousOn hφ'))
  have hint : IntervalIntegrable
      (fun y ↦ 2 * ((φ y).re * (φ' y).re + (φ y).im * (φ' y).im)) volume s t :=
    (continuousOn_const.mul (hre_cont.mono hsub)).intervalIntegrable
  exact (intervalIntegral.integral_eq_sub_of_hasDeriv_right hcont hd hint).symm

private lemma complex_re_inner_abs_le (z w : ℂ) : |z.re * w.re + z.im * w.im| ≤ ‖z‖ * ‖w‖ := by
  have hsq : (z.re * w.re + z.im * w.im) ^ 2 ≤ (‖z‖ * ‖w‖) ^ 2 := by
    have hz : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have hw : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    rw [mul_pow, hz, hw]
    nlinarith [sq_nonneg (z.re * w.im - z.im * w.re)]
  exact abs_le.2 (abs_le_of_sq_le_sq' hsq (mul_nonneg (norm_nonneg z) (norm_nonneg w)))

private lemma intervalIntegral_two_inner_abs_le {a b s t : ℝ} {φ φ' : ℝ → ℂ}
    (hφ : ContinuousOn φ (Icc a b)) (hφ' : ContinuousOn φ' (Icc a b))
    (hs : a ≤ s) (hst : s ≤ t) (ht : t ≤ b) :
    |∫ y in s..t, 2 * ((φ y).re * (φ' y).re + (φ y).im * (φ' y).im)| ≤
      2 * ∫ y in s..t, ‖φ y‖ * ‖φ' y‖ := by
  have hsub : Icc s t ⊆ Icc a b := Icc_subset_Icc hs ht
  have hre_cont : ContinuousOn (fun y ↦ (φ y).re * (φ' y).re + (φ y).im * (φ' y).im) (Icc a b) :=
    ((Complex.continuous_re.comp_continuousOn hφ).mul
      (Complex.continuous_re.comp_continuousOn hφ')).add
      ((Complex.continuous_im.comp_continuousOn hφ).mul
      (Complex.continuous_im.comp_continuousOn hφ'))
  have hint1 : IntervalIntegrable
      (fun y ↦ 2 * ((φ y).re * (φ' y).re + (φ y).im * (φ' y).im)) volume s t :=
    ((continuousOn_const.mul hre_cont).mono hsub).intervalIntegrable_of_Icc hst
  have hint2 : IntervalIntegrable (fun y ↦ 2 * (‖φ y‖ * ‖φ' y‖)) volume s t :=
    ((continuousOn_const.mul (hφ.norm.mul hφ'.norm)).mono hsub).intervalIntegrable_of_Icc hst
  have hle : ∫ y in s..t, |2 * ((φ y).re * (φ' y).re + (φ y).im * (φ' y).im)| ≤
      ∫ y in s..t, 2 * (‖φ y‖ * ‖φ' y‖) := by
    refine intervalIntegral.integral_mono_on hst hint1.abs hint2 fun y _ ↦ ?_
    rw [abs_mul, abs_of_pos two_pos]
    exact mul_le_mul_of_nonneg_left (complex_re_inner_abs_le (φ y) (φ' y)) two_pos.le
  rw [intervalIntegral.integral_const_mul] at hle
  exact (intervalIntegral.abs_integral_le_integral_abs hst).trans hle

/-- **Sharp one-dimensional periodic Agmon supremum bound**: for `a < b` and `φ : ℝ → ℂ`
continuous on `[a, b]` with continuous derivative `φ'` and periodic boundary condition
`φ b = φ a`,
`‖φ x‖ ^ 2 ≤ (b - a)⁻¹ * ∫ s in a..b, ‖φ s‖ ^ 2 +`
`√((∫ s in a..b, ‖φ s‖ ^ 2) * (∫ s in a..b, ‖φ' s‖ ^ 2))` for all `x ∈ [a, b]`. -/
theorem agmon_periodic_interval_norm_sq_le_sharp {a b : ℝ} (hab : a < b) {φ φ' : ℝ → ℂ}
    (hφ : ContinuousOn φ (Icc a b)) (hφ' : ContinuousOn φ' (Icc a b))
    (hderiv : ∀ y ∈ Ioo a b, HasDerivAt φ (φ' y) y) (hper : φ b = φ a)
    {x : ℝ} (hx : x ∈ Icc a b) :
    ‖φ x‖ ^ 2 ≤ (b - a)⁻¹ * (∫ s in a..b, ‖φ s‖ ^ 2) +
      Real.sqrt ((∫ s in a..b, ‖φ s‖ ^ 2) * (∫ s in a..b, ‖φ' s‖ ^ 2)) := by
  have hφ_uIcc : ContinuousOn (fun s ↦ ‖φ s‖ ^ 2) (uIcc a b) := by
    rw [uIcc_of_le hab.le]; exact hφ.norm.pow 2
  obtain ⟨y₀, hy₀, hy₀_eq⟩ := exists_eq_const_mul_intervalIntegral_of_nonneg
    hφ_uIcc (intervalIntegrable_const (μ := volume)) (fun _ _ ↦ zero_le_one)
  rw [uIcc_of_le hab.le] at hy₀
  simp only [mul_one, intervalIntegral.integral_const, smul_eq_mul] at hy₀_eq
  have hmean : ‖φ y₀‖ ^ 2 = (b - a)⁻¹ * ∫ s in a..b, ‖φ s‖ ^ 2 := by
    have hba : b - a ≠ 0 := sub_ne_zero.2 hab.ne'
    calc
      ‖φ y₀‖ ^ 2 = (b - a)⁻¹ * (‖φ y₀‖ ^ 2 * (b - a)) := by field_simp
      _ = (b - a)⁻¹ * ∫ s in a..b, ‖φ s‖ ^ 2 := by rw [← hy₀_eq]
  have ha_mem : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have hb_mem : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  have hprod_int {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
      IntervalIntegrable (fun y ↦ ‖φ y‖ * ‖φ' y‖) volume s t :=
    ((hφ.norm.mul hφ'.norm).mono (uIcc_subset_Icc hs ht)).intervalIntegrable
  have h2bound : 2 * ‖φ x‖ ^ 2 ≤ 2 * ‖φ y₀‖ ^ 2 + 2 * ∫ s in a..b, ‖φ s‖ * ‖φ' s‖ := by
    have hper_norm : ‖φ b‖ ^ 2 = ‖φ a‖ ^ 2 := by rw [hper]
    rcases le_total y₀ x with hyx | hxy
    · have h1 := complex_norm_sq_sub_eq_intervalIntegral hφ hφ' hderiv hy₀ hx
      have h2 := complex_norm_sq_sub_eq_intervalIntegral hφ hφ' hderiv ha_mem hy₀
      have h3 := complex_norm_sq_sub_eq_intervalIntegral hφ hφ' hderiv hx hb_mem
      have ha1 := intervalIntegral_two_inner_abs_le hφ hφ' hy₀.1 hyx hx.2
      have ha2 := intervalIntegral_two_inner_abs_le hφ hφ' le_rfl hy₀.1 hy₀.2
      have ha3 := intervalIntegral_two_inner_abs_le hφ hφ' hx.1 hx.2 le_rfl
      have hsum : (∫ s in a..y₀, ‖φ s‖ * ‖φ' s‖) +
          ((∫ s in y₀..x, ‖φ s‖ * ‖φ' s‖) + ∫ s in x..b, ‖φ s‖ * ‖φ' s‖) =
          ∫ s in a..b, ‖φ s‖ * ‖φ' s‖ := by
        rw [intervalIntegral.integral_add_adjacent_intervals (hprod_int hy₀ hx)
            (hprod_int hx hb_mem),
          intervalIntegral.integral_add_adjacent_intervals (hprod_int ha_mem hy₀)
            (hprod_int hy₀ hb_mem)]
      linarith [(abs_le.1 ha1).2, (abs_le.1 ha2).1, (abs_le.1 ha3).1]
    · have h1 := complex_norm_sq_sub_eq_intervalIntegral hφ hφ' hderiv hx hy₀
      have h2 := complex_norm_sq_sub_eq_intervalIntegral hφ hφ' hderiv ha_mem hx
      have h3 := complex_norm_sq_sub_eq_intervalIntegral hφ hφ' hderiv hy₀ hb_mem
      have ha1 := intervalIntegral_two_inner_abs_le hφ hφ' hx.1 hxy hy₀.2
      have ha2 := intervalIntegral_two_inner_abs_le hφ hφ' le_rfl hx.1 hx.2
      have ha3 := intervalIntegral_two_inner_abs_le hφ hφ' hy₀.1 hy₀.2 le_rfl
      have hsum : (∫ s in a..x, ‖φ s‖ * ‖φ' s‖) +
          ((∫ s in x..y₀, ‖φ s‖ * ‖φ' s‖) + ∫ s in y₀..b, ‖φ s‖ * ‖φ' s‖) =
          ∫ s in a..b, ‖φ s‖ * ‖φ' s‖ := by
        rw [intervalIntegral.integral_add_adjacent_intervals (hprod_int hx hy₀)
            (hprod_int hy₀ hb_mem),
          intervalIntegral.integral_add_adjacent_intervals (hprod_int ha_mem hx)
            (hprod_int hx hb_mem)]
      linarith [(abs_le.1 ha1).1, (abs_le.1 ha2).2, (abs_le.1 ha3).2]
  have hcs := intervalIntegral_mul_le_sqrt_mul_of_nonneg hab.le hφ.norm hφ'.norm
  linarith

/-- **One-dimensional periodic Agmon supremum bound**: for `a < b` and `φ : ℝ → ℂ`
continuous on `[a, b]` with continuous derivative `φ'` and `φ b = φ a`,
`‖φ x‖ ^ 2 ≤ (b - a)⁻¹ * ∫ s in a..b, ‖φ s‖ ^ 2 +`
`2 * √((∫ s in a..b, ‖φ s‖ ^ 2) * (∫ s in a..b, ‖φ' s‖ ^ 2))` for all `x ∈ [a, b]`. -/
theorem agmon_periodic_interval_norm_sq_le {a b : ℝ} (hab : a < b) {φ φ' : ℝ → ℂ}
    (hφ : ContinuousOn φ (Icc a b)) (hφ' : ContinuousOn φ' (Icc a b))
    (hderiv : ∀ y ∈ Ioo a b, HasDerivAt φ (φ' y) y) (hper : φ b = φ a)
    {x : ℝ} (hx : x ∈ Icc a b) :
    ‖φ x‖ ^ 2 ≤ (b - a)⁻¹ * (∫ s in a..b, ‖φ s‖ ^ 2) +
      2 * Real.sqrt ((∫ s in a..b, ‖φ s‖ ^ 2) * (∫ s in a..b, ‖φ' s‖ ^ 2)) := by
  have hsharp := agmon_periodic_interval_norm_sq_le_sharp hab hφ hφ' hderiv hper hx
  linarith [Real.sqrt_nonneg ((∫ s in a..b, ‖φ s‖ ^ 2) * (∫ s in a..b, ‖φ' s‖ ^ 2))]

end AgmonOneDim

/-! ### 3. Two-Dimensional Trigonometric Polynomial `L⁴` Ladyzhenskaya Inequality -/

section TrigPolyLadyzhenskaya

private def projDerivLift (L : Fin 2 → ℝ) (N : ℕ) (j : Fin 2)
    (u : PeriodicBoxSobolev L 1) : PeriodicBoxSobolev L 2 :=
  ∑ k ∈ modeBox 2 N, single L 2 k (Complex.I * (freq L k j : ℂ) * u.coeff k)

private lemma projDerivLift_coeff (L : Fin 2 → ℝ) (N : ℕ) (j : Fin 2)
    (u : PeriodicBoxSobolev L 1) (k : Fin 2 → ℤ) :
    (projDerivLift L N j u).coeff k =
      if k ∈ modeBox 2 N then Complex.I * (freq L k j : ℂ) * u.coeff k else 0 := by
  simp [projDerivLift]

private lemma eval_projDerivLift (a b : Fin 2 → ℝ) (N : ℕ) (j : Fin 2)
    (u : PeriodicBoxSobolev (fun i ↦ b i - a i) 1) (x : Fin 2 → ℝ) :
    eval a b (projDerivLift (fun i ↦ b i - a i) N j u) x =
      ∑ k ∈ modeBox 2 N, (Complex.I * (freq (fun i ↦ b i - a i) k j : ℂ) * u.coeff k) *
        boxChar a b k x := by
  rw [eval_def, tsum_eq_sum (s := modeBox 2 N) fun k hk ↦ by simp [projDerivLift_coeff, hk]]
  exact Finset.sum_congr rfl fun k hk ↦ by simp [projDerivLift_coeff, hk]

private lemma norm_inclusion_projDerivLift_le (L : Fin 2 → ℝ) (N : ℕ) (j : Fin 2)
    (u : PeriodicBoxSobolev L 1) :
    ‖inclusion (by norm_num : (0 : ℝ) ≤ 2) (projDerivLift L N j u)‖ ≤ ‖proj L 1 N u‖ := by
  have hsq : ‖inclusion (by norm_num : (0 : ℝ) ≤ 2) (projDerivLift L N j u)‖ ^ 2 ≤
      ‖proj L 1 N u‖ ^ 2 := by
    refine hasSum_le (fun k ↦ ?_)
      (hasSum_norm_sq (inclusion (by norm_num : (0 : ℝ) ≤ 2) (projDerivLift L N j u)))
      (hasSum_norm_sq (proj L 1 N u))
    simp only [inclusion_coeff, projDerivLift_coeff, proj_coeff, Real.rpow_zero, Real.rpow_one,
      mul_one]
    by_cases hk : k ∈ modeBox 2 N
    · simp only [hk, ↓reduceIte, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, mul_pow, sq_abs]
      have hfreq : freq L k j ^ 2 ≤ 1 + freqSq L k := by
        rw [freqSq_def]
        linarith [Finset.single_le_sum (fun i _ ↦ sq_nonneg (freq L k i)) (Finset.mem_univ j)]
      have hpos : 0 ≤ boxVol L * ‖u.coeff k‖ ^ 2 := mul_nonneg (boxVol_pos L).le (sq_nonneg _)
      calc
        boxVol L * (freq L k j ^ 2 * ‖u.coeff k‖ ^ 2)
            = (boxVol L * ‖u.coeff k‖ ^ 2) * freq L k j ^ 2 := by ring
        _ ≤ (boxVol L * ‖u.coeff k‖ ^ 2) * (1 + freqSq L k) :=
            mul_le_mul_of_nonneg_left hfreq hpos
        _ = boxVol L * (1 + freqSq L k) * ‖u.coeff k‖ ^ 2 := by ring
    · simp [hk]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 hsq

private lemma hasDerivAt_boxChar_zero (a b : Fin 2 → ℝ) (k : Fin 2 → ℤ) (t x₁ : ℝ) :
    HasDerivAt (fun s ↦ boxChar a b k ![s, x₁])
      (Complex.I * (freq (fun i ↦ b i - a i) k 0 : ℂ) * boxChar a b k ![t, x₁]) t := by
  let L := fun i ↦ b i - a i
  have harg : (fun s ↦ boxChar a b k ![s, x₁]) = fun s ↦ Complex.exp (Complex.I *
      (((freq L k 0 * (s - a 0) + freq L k 1 * (x₁ - a 1) : ℝ) : ℂ))) := by
    ext s; rw [boxChar_def, Fin.sum_univ_two]; rfl
  rw [harg]
  have hlin : HasDerivAt (fun s : ℝ ↦ freq L k 0 * (s - a 0) + freq L k 1 * (x₁ - a 1))
      (freq L k 0) t := by
    simpa using (((hasDerivAt_id t).sub_const (a 0)).const_mul (freq L k 0)).add_const
      (freq L k 1 * (x₁ - a 1))
  have hc : HasDerivAt (fun s : ℝ ↦
      Complex.I * ((freq L k 0 * (s - a 0) + freq L k 1 * (x₁ - a 1) : ℝ) : ℂ))
      (Complex.I * (freq L k 0 : ℂ)) t := by
    simpa only [Function.comp_def, Complex.ofRealCLM_apply, smul_eq_mul, mul_one] using
      (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hlin).const_mul Complex.I
  convert hc.cexp using 1
  dsimp only [L]
  rw [boxChar_def, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_add, Complex.ofReal_mul,
    Complex.ofReal_sub]
  ring

private lemma hasDerivAt_boxChar_one (a b : Fin 2 → ℝ) (k : Fin 2 → ℤ) (x₀ t : ℝ) :
    HasDerivAt (fun s ↦ boxChar a b k ![x₀, s])
      (Complex.I * (freq (fun i ↦ b i - a i) k 1 : ℂ) * boxChar a b k ![x₀, t]) t := by
  let L := fun i ↦ b i - a i
  have harg : (fun s ↦ boxChar a b k ![x₀, s]) = fun s ↦ Complex.exp (Complex.I *
      (((freq L k 0 * (x₀ - a 0) + freq L k 1 * (s - a 1) : ℝ) : ℂ))) := by
    ext s; rw [boxChar_def, Fin.sum_univ_two]; rfl
  rw [harg]
  have hlin : HasDerivAt (fun s : ℝ ↦ freq L k 0 * (x₀ - a 0) + freq L k 1 * (s - a 1))
      (freq L k 1) t := by
    simpa using (((hasDerivAt_id t).sub_const (a 1)).const_mul (freq L k 1)).const_add
      (freq L k 0 * (x₀ - a 0))
  have hc : HasDerivAt (fun s : ℝ ↦
      Complex.I * ((freq L k 0 * (x₀ - a 0) + freq L k 1 * (s - a 1) : ℝ) : ℂ))
      (Complex.I * (freq L k 1 : ℂ)) t := by
    simpa only [Function.comp_def, Complex.ofRealCLM_apply, smul_eq_mul, mul_one] using
      (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hlin).const_mul Complex.I
  convert hc.cexp using 1
  dsimp only [L]
  rw [boxChar_def, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_add, Complex.ofReal_mul,
    Complex.ofReal_sub]
  ring

private lemma hasDerivAt_eval_projLift_zero (a b : Fin 2 → ℝ) (N : ℕ)
    (u : PeriodicBoxSobolev (fun i ↦ b i - a i) 1) (t x₁ : ℝ) :
    HasDerivAt (fun s ↦ eval a b (projLift (fun i ↦ b i - a i) 1 2 N u) ![s, x₁])
      (eval a b (projDerivLift (fun i ↦ b i - a i) N 0 u) ![t, x₁]) t := by
  have hfn : (fun s ↦ eval a b (projLift (fun i ↦ b i - a i) 1 2 N u) ![s, x₁]) =
      fun s ↦ ∑ k ∈ modeBox 2 N, u.coeff k * boxChar a b k ![s, x₁] :=
    funext fun s ↦ eval_projLift a b 1 2 N u ![s, x₁]
  rw [hfn, eval_projDerivLift]
  refine (HasDerivAt.fun_sum fun k _ ↦
    (hasDerivAt_boxChar_zero a b k t x₁).const_mul (u.coeff k)).congr_deriv ?_
  refine Finset.sum_congr rfl fun k _ ↦ by ring

private lemma hasDerivAt_eval_projLift_one (a b : Fin 2 → ℝ) (N : ℕ)
    (u : PeriodicBoxSobolev (fun i ↦ b i - a i) 1) (x₀ t : ℝ) :
    HasDerivAt (fun s ↦ eval a b (projLift (fun i ↦ b i - a i) 1 2 N u) ![x₀, s])
      (eval a b (projDerivLift (fun i ↦ b i - a i) N 1 u) ![x₀, t]) t := by
  have hfn : (fun s ↦ eval a b (projLift (fun i ↦ b i - a i) 1 2 N u) ![x₀, s]) =
      fun s ↦ ∑ k ∈ modeBox 2 N, u.coeff k * boxChar a b k ![x₀, s] :=
    funext fun s ↦ eval_projLift a b 1 2 N u ![x₀, s]
  rw [hfn, eval_projDerivLift]
  refine (HasDerivAt.fun_sum fun k _ ↦
    (hasDerivAt_boxChar_one a b k x₀ t).const_mul (u.coeff k)).congr_deriv ?_
  refine Finset.sum_congr rfl fun k _ ↦ by ring

private lemma boxDomain_integral_eq_iterated_01 (a b : Fin 2 → ℝ) (hab : ∀ j, a j < b j)
    {f : (Fin 2 → ℝ) → ℝ} (hf : Continuous f) :
    ∫ x in boxDomain a b, f x = ∫ x₀ in a 0..b 0, ∫ x₁ in a 1..b 1, f ![x₀, x₁] := by
  let e := (MeasurableEquiv.finTwoArrow (α := ℝ))
  have hmp := (volume_preserving_finTwoArrow ℝ).symm
  have he_pre : e.symm ⁻¹' boxDomain a b = Ioo (a 0) (b 0) ×ˢ Ioo (a 1) (b 1) := by
    ext ⟨x₀, x₁⟩
    have hvec : e.symm (x₀, x₁) = ![x₀, x₁] := by ext j; fin_cases j <;> rfl
    simp [hvec, mem_boxDomain, Fin.forall_fin_two]
  have hpre := (hmp.setIntegral_preimage_emb e.symm.measurableEmbedding f (boxDomain a b)).symm
  rw [he_pre] at hpre
  have hint_prod : IntegrableOn (fun p : ℝ × ℝ ↦ f ![p.1, p.2])
      (Ioc (a 0) (b 0) ×ˢ Ioc (a 1) (b 1)) volume := by
    have hcont : Continuous (fun p : ℝ × ℝ ↦ f ![p.1, p.2]) :=
      hf.comp (continuous_pi fun j ↦ by
        fin_cases j <;> [exact continuous_fst; exact continuous_snd])
    exact (hcont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have hint_prod' : Integrable (fun p : ℝ × ℝ ↦ f ![p.1, p.2])
      ((volume.restrict (Ioc (a 0) (b 0))).prod (volume.restrict (Ioc (a 1) (b 1)))) := by
    dsimp only [IntegrableOn] at hint_prod
    rwa [Measure.volume_eq_prod, ← Measure.prod_restrict] at hint_prod
  have hrest :
      (volume : Measure (ℝ × ℝ)).restrict (Ioo (a 0) (b 0) ×ˢ Ioo (a 1) (b 1)) =
        (volume.restrict (Ioc (a 0) (b 0))).prod (volume.restrict (Ioc (a 1) (b 1))) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
      Measure.restrict_congr_set Ioo_ae_eq_Ioc, Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  have hcongr : ∫ p in Ioo (a 0) (b 0) ×ˢ Ioo (a 1) (b 1), f (e.symm p) =
      ∫ p, f ![p.1, p.2]
        ∂((volume.restrict (Ioc (a 0) (b 0))).prod (volume.restrict (Ioc (a 1) (b 1)))) := by
    rw [hrest]
    refine integral_congr_ae (Eventually.of_forall fun ⟨x₀, x₁⟩ ↦ ?_)
    have hvec : e.symm (x₀, x₁) = ![x₀, x₁] := by ext j; fin_cases j <;> rfl
    dsimp only; rw [hvec]
  rw [hpre, hcongr, integral_prod _ hint_prod', intervalIntegral.integral_of_le (hab 0).le]
  exact setIntegral_congr_fun measurableSet_Ioc fun x₀ _ ↦
    (intervalIntegral.integral_of_le (hab 1).le).symm

private lemma boxDomain_integral_eq_iterated_10 (a b : Fin 2 → ℝ) (hab : ∀ j, a j < b j)
    {f : (Fin 2 → ℝ) → ℝ} (hf : Continuous f) :
    ∫ x in boxDomain a b, f x = ∫ x₁ in a 1..b 1, ∫ x₀ in a 0..b 0, f ![x₀, x₁] := by
  rw [boxDomain_integral_eq_iterated_01 a b hab hf]
  have hcont : Continuous (Function.uncurry fun x₀ x₁ ↦ f ![x₀, x₁]) :=
    hf.comp (continuous_pi fun j ↦ by fin_cases j <;> [exact continuous_fst; exact continuous_snd])
  have hint : IntegrableOn (Function.uncurry fun x₀ x₁ ↦ f ![x₀, x₁])
      (uIoc (a 0) (b 0) ×ˢ uIoc (a 1) (b 1)) :=
    (hcont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono (uIoc_subset_uIcc.trans (by rw [uIcc_of_le (hab 0).le]))
        (uIoc_subset_uIcc.trans (by rw [uIcc_of_le (hab 1).le])))
  exact intervalIntegral_intervalIntegral_swap hint

private lemma norm_sq_Lp_eq_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : Lp ℂ 2 μ) : ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  have h1 : ((‖f‖ ^ 2 : ℝ) : ℂ) = ⟪f, f⟫_ℂ := by
    rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ) f]
    norm_cast
  have h2 : ⟪f, f⟫_ℂ = ((∫ x, ‖f x‖ ^ 2 ∂μ : ℝ) : ℂ) := by
    rw [L2.inner_def, ← Complex.ofRealCLM_apply,
      ← Complex.ofRealCLM.integral_comp_comm (Lp.memLp f).norm.integrable_sq]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp only [Complex.ofRealCLM_apply, inner_self_eq_norm_sq_to_K]
    norm_cast
  exact Complex.ofReal_injective (h1.trans h2)

private lemma integral_norm_sq_eval_eq_norm_sq (a b : Fin 2 → ℝ) (hab : ∀ j, a j < b j)
    (w : PeriodicBoxSobolev (fun j ↦ b j - a j) 2) :
    ∫ x in boxDomain a b, ‖eval a b w x‖ ^ 2 =
      ‖inclusion (nonneg_of_div_two_lt (by norm_num : (2 : ℝ) / 2 < 2)) w‖ ^ 2 := by
  have hs : (2 : ℝ) / 2 < 2 := by norm_num
  let w₀ := inclusion (nonneg_of_div_two_lt hs) w
  rw [← norm_toL2 a b hab w₀, norm_sq_Lp_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [toL2_inclusion_ae_eq_eval a b hab hs w] with x hx
  rw [hx]

private lemma agmon_slice_integral_le {c d : ℝ} (hcd : c ≤ d) (lenInv : ℝ)
    {A B : ℝ → ℝ} (hA_cont : Continuous A) (hB_cont : Continuous B)
    (hA_nn : ∀ t, 0 ≤ A t) (hB_nn : ∀ t, 0 ≤ B t) (IA IB : ℝ)
    (hIA : ∫ t in c..d, A t = IA) (hIB : ∫ t in c..d, B t = IB) :
    ∫ t in c..d, (lenInv * A t + 2 * Real.sqrt (A t * B t)) ≤
      lenInv * IA + 2 * Real.sqrt IA * Real.sqrt IB := by
  have hi1 : IntervalIntegrable (fun t ↦ lenInv * A t) volume c d :=
    (continuous_const.mul hA_cont).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun t ↦ 2 * Real.sqrt (A t * B t)) volume c d :=
    (continuous_const.mul (hA_cont.mul hB_cont).sqrt).intervalIntegrable _ _
  have hsplit : ∫ t in c..d, (lenInv * A t + 2 * Real.sqrt (A t * B t)) =
      lenInv * IA + 2 * ∫ t in c..d, Real.sqrt (A t) * Real.sqrt (B t) := by
    rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul, hIA,
      intervalIntegral.integral_const_mul]
    congr 2
    exact intervalIntegral.integral_congr fun t _ ↦ Real.sqrt_mul (hA_nn t) (B t)
  have hcs := intervalIntegral_mul_le_sqrt_mul_of_nonneg hcd
    hA_cont.sqrt.continuousOn hB_cont.sqrt.continuousOn
  have hA_int : ∫ t in c..d, (Real.sqrt (A t)) ^ 2 = IA := by
    rw [intervalIntegral.integral_congr fun t _ ↦ Real.sq_sqrt (hA_nn t), hIA]
  have hB_int : ∫ t in c..d, (Real.sqrt (B t)) ^ 2 = IB := by
    rw [intervalIntegral.integral_congr fun t _ ↦ Real.sq_sqrt (hB_nn t), hIB]
  have hIA_nn : 0 ≤ IA := by
    rw [← hIA]; exact intervalIntegral.integral_nonneg hcd fun t _ ↦ hA_nn t
  rw [hA_int, hB_int, Real.sqrt_mul hIA_nn] at hcs
  rw [hsplit]
  linarith

private lemma continuous_slice_0 {F : (Fin 2 → ℝ) → ℂ} (hF : Continuous F) (c d : ℝ) :
    Continuous fun x₁ : ℝ ↦ ∫ s in c..d, ‖F ![s, x₁]‖ ^ 2 :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (show Continuous (fun p : ℝ × ℝ ↦ ‖F ![p.2, p.1]‖ ^ 2) from
      (hF.comp (continuous_pi fun j ↦ by
        fin_cases j <;> [exact continuous_snd; exact continuous_fst])).norm.pow 2) c d

private lemma continuous_slice_1 {F : (Fin 2 → ℝ) → ℂ} (hF : Continuous F) (c d : ℝ) :
    Continuous fun x₀ : ℝ ↦ ∫ t in c..d, ‖F ![x₀, t]‖ ^ 2 :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (show Continuous (fun p : ℝ × ℝ ↦ ‖F ![p.1, p.2]‖ ^ 2) from
      (hF.comp (continuous_pi fun j ↦ by
        fin_cases j <;> [exact continuous_fst; exact continuous_snd])).norm.pow 2) c d

private theorem integral_norm_pow_four_eval_projLift_le_slice (a b : Fin 2 → ℝ)
    (hab : ∀ j, a j < b j) (N : ℕ) (u : PeriodicBoxSobolev (fun j ↦ b j - a j) 1) :
    ∫ x in boxDomain a b, ‖eval a b (projLift (fun j ↦ b j - a j) 1 2 N u) x‖ ^ 4 ≤
      ((b 0 - a 0)⁻¹ * ‖inclusion zero_le_one (proj (fun j ↦ b j - a j) 1 N u)‖ ^ 2 +
        2 * ‖inclusion zero_le_one (proj (fun j ↦ b j - a j) 1 N u)‖ *
          ‖inclusion (by norm_num : (0 : ℝ) ≤ 2)
            (projDerivLift (fun j ↦ b j - a j) N 0 u)‖) *
      ((b 1 - a 1)⁻¹ * ‖inclusion zero_le_one (proj (fun j ↦ b j - a j) 1 N u)‖ ^ 2 +
        2 * ‖inclusion zero_le_one (proj (fun j ↦ b j - a j) 1 N u)‖ *
          ‖inclusion (by norm_num : (0 : ℝ) ≤ 2)
            (projDerivLift (fun j ↦ b j - a j) N 1 u)‖) := by
  let L := fun j ↦ b j - a j
  let U : (Fin 2 → ℝ) → ℂ := eval a b (projLift L 1 2 N u)
  let d₀U : (Fin 2 → ℝ) → ℂ := eval a b (projDerivLift L N 0 u)
  let d₁U : (Fin 2 → ℝ) → ℂ := eval a b (projDerivLift L N 1 u)
  have hs2 : (2 : ℝ) / 2 < 2 := by norm_num
  have hU_cont : Continuous U := continuous_eval a b hs2 (projLift L 1 2 N u)
  have hd₀_cont : Continuous d₀U := continuous_eval a b hs2 (projDerivLift L N 0 u)
  have hd₁_cont : Continuous d₁U := continuous_eval a b hs2 (projDerivLift L N 1 u)
  let A₀ (x₁ : ℝ) : ℝ := ∫ s in a 0..b 0, ‖U ![s, x₁]‖ ^ 2
  let B₀ (x₁ : ℝ) : ℝ := ∫ s in a 0..b 0, ‖d₀U ![s, x₁]‖ ^ 2
  let A₁ (x₀ : ℝ) : ℝ := ∫ t in a 1..b 1, ‖U ![x₀, t]‖ ^ 2
  let B₁ (x₀ : ℝ) : ℝ := ∫ t in a 1..b 1, ‖d₁U ![x₀, t]‖ ^ 2
  let M₀ (x₁ : ℝ) : ℝ := (b 0 - a 0)⁻¹ * A₀ x₁ + 2 * Real.sqrt (A₀ x₁ * B₀ x₁)
  let M₁ (x₀ : ℝ) : ℝ := (b 1 - a 1)⁻¹ * A₁ x₀ + 2 * Real.sqrt (A₁ x₀ * B₁ x₀)
  have hU_per₀ (x₁ : ℝ) : U ![b 0, x₁] = U ![a 0, x₁] := by
    have h := eval_periodic hab (projLift L 1 2 N u) ![a 0, x₁] ![1, 0]
    convert h using 2; ext j; fin_cases j <;> simp
  have hU_per₁ (x₀ : ℝ) : U ![x₀, b 1] = U ![x₀, a 1] := by
    have h := eval_periodic hab (projLift L 1 2 N u) ![x₀, a 1] ![0, 1]
    convert h using 2; ext j; fin_cases j <;> simp
  have hslice₀ (x₀ : ℝ) (hx₀ : x₀ ∈ Icc (a 0) (b 0)) (x₁ : ℝ) :
      ‖U ![x₀, x₁]‖ ^ 2 ≤ M₀ x₁ := by
    have hcU : Continuous fun s ↦ U ![s, x₁] :=
      hU_cont.comp (continuous_pi fun j ↦ by
        fin_cases j <;> [exact continuous_id; exact continuous_const])
    have hcd : Continuous fun s ↦ d₀U ![s, x₁] :=
      hd₀_cont.comp (continuous_pi fun j ↦ by
        fin_cases j <;> [exact continuous_id; exact continuous_const])
    exact agmon_periodic_interval_norm_sq_le (hab 0) hcU.continuousOn hcd.continuousOn
      (fun y _ ↦ hasDerivAt_eval_projLift_zero a b N u y x₁) (hU_per₀ x₁) hx₀
  have hslice₁ (x₀ x₁ : ℝ) (hx₁ : x₁ ∈ Icc (a 1) (b 1)) : ‖U ![x₀, x₁]‖ ^ 2 ≤ M₁ x₀ := by
    have hcU : Continuous fun t ↦ U ![x₀, t] :=
      hU_cont.comp (continuous_pi fun j ↦ by
        fin_cases j <;> [exact continuous_const; exact continuous_id])
    have hcd : Continuous fun t ↦ d₁U ![x₀, t] :=
      hd₁_cont.comp (continuous_pi fun j ↦ by
        fin_cases j <;> [exact continuous_const; exact continuous_id])
    exact agmon_periodic_interval_norm_sq_le (hab 1) hcU.continuousOn hcd.continuousOn
      (fun y _ ↦ hasDerivAt_eval_projLift_one a b N u x₀ y) (hU_per₁ x₀) hx₁
  have hA₀_cont : Continuous A₀ := continuous_slice_0 hU_cont (a 0) (b 0)
  have hB₀_cont : Continuous B₀ := continuous_slice_0 hd₀_cont (a 0) (b 0)
  have hA₁_cont : Continuous A₁ := continuous_slice_1 hU_cont (a 1) (b 1)
  have hB₁_cont : Continuous B₁ := continuous_slice_1 hd₁_cont (a 1) (b 1)
  have hM₀_cont : Continuous M₀ :=
    (continuous_const.mul hA₀_cont).add (continuous_const.mul (hA₀_cont.mul hB₀_cont).sqrt)
  have hM₁_cont : Continuous M₁ :=
    (continuous_const.mul hA₁_cont).add (continuous_const.mul (hA₁_cont.mul hB₁_cont).sqrt)
  have hpt : ∀ x ∈ boxDomain a b, ‖U x‖ ^ 4 ≤ M₁ (x 0) * M₀ (x 1) := by
    intro x hx
    have hx0 : x 0 ∈ Icc (a 0) (b 0) := ⟨(mem_boxDomain.1 hx 0).1.le, (mem_boxDomain.1 hx 0).2.le⟩
    have hx1 : x 1 ∈ Icc (a 1) (b 1) := ⟨(mem_boxDomain.1 hx 1).1.le, (mem_boxDomain.1 hx 1).2.le⟩
    have hvec : ![x 0, x 1] = x := by ext j; fin_cases j <;> rfl
    have h0 := hslice₀ (x 0) hx0 (x 1)
    have h1 := hslice₁ (x 0) (x 1) hx1
    rw [hvec] at h0 h1
    rw [show ‖U x‖ ^ 4 = ‖U x‖ ^ 2 * ‖U x‖ ^ 2 by ring]
    exact mul_le_mul h1 h0 (sq_nonneg _) ((sq_nonneg _).trans h1)
  have hM_prod_cont : Continuous fun x : Fin 2 → ℝ ↦ M₁ (x 0) * M₀ (x 1) :=
    (hM₁_cont.comp (continuous_apply 0)).mul (hM₀_cont.comp (continuous_apply 1))
  have hsub : boxDomain a b ⊆ Set.univ.pi fun j : Fin 2 ↦ Icc (a j) (b j) :=
    fun x hx j _ ↦ ⟨(mem_boxDomain.1 hx j).1.le, (mem_boxDomain.1 hx j).2.le⟩
  have hcomp : IsCompact (Set.univ.pi fun j : Fin 2 ↦ Icc (a j) (b j)) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hbox_le : ∫ x in boxDomain a b, ‖U x‖ ^ 4 ≤ ∫ x in boxDomain a b, M₁ (x 0) * M₀ (x 1) :=
    setIntegral_mono_on
      (((hU_cont.norm.pow 4).continuousOn.integrableOn_compact hcomp).mono_set hsub)
      ((hM_prod_cont.continuousOn.integrableOn_compact hcomp).mono_set hsub)
      (measurableSet_boxDomain a b) hpt
  have hbox_prod : ∫ x in boxDomain a b, M₁ (x 0) * M₀ (x 1) =
      (∫ x₀ in a 0..b 0, M₁ x₀) * (∫ x₁ in a 1..b 1, M₀ x₁) := by
    rw [boxDomain_integral_eq_iterated_01 a b hab hM_prod_cont]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const]
  have hU_L2 : ∫ x in boxDomain a b, ‖U x‖ ^ 2 = ‖inclusion zero_le_one (proj L 1 N u)‖ ^ 2 := by
    rw [integral_norm_sq_eval_eq_norm_sq a b hab (projLift L 1 2 N u)]
    rw [show inclusion (nonneg_of_div_two_lt (by norm_num : (2 : ℝ) / 2 < 2)) (projLift L 1 2 N u) =
      inclusion zero_le_one (proj L 1 N u) by ext k; simp]
  have hd₀_L2 : ∫ x in boxDomain a b, ‖d₀U x‖ ^ 2 =
      ‖inclusion (by norm_num : (0 : ℝ) ≤ 2) (projDerivLift L N 0 u)‖ ^ 2 :=
    integral_norm_sq_eval_eq_norm_sq a b hab (projDerivLift L N 0 u)
  have hd₁_L2 : ∫ x in boxDomain a b, ‖d₁U x‖ ^ 2 =
      ‖inclusion (by norm_num : (0 : ℝ) ≤ 2) (projDerivLift L N 1 u)‖ ^ 2 :=
    integral_norm_sq_eval_eq_norm_sq a b hab (projDerivLift L N 1 u)
  have hU_cont_sq : Continuous fun x ↦ ‖U x‖ ^ 2 := hU_cont.norm.pow 2
  have hd₀_cont_sq : Continuous fun x ↦ ‖d₀U x‖ ^ 2 := hd₀_cont.norm.pow 2
  have hd₁_cont_sq : Continuous fun x ↦ ‖d₁U x‖ ^ 2 := hd₁_cont.norm.pow 2
  have hI₀_le := agmon_slice_integral_le (hab 1).le (b 0 - a 0)⁻¹ hA₀_cont hB₀_cont
    (fun x₁ ↦ intervalIntegral.integral_nonneg (hab 0).le fun _ _ ↦ sq_nonneg _)
    (fun x₁ ↦ intervalIntegral.integral_nonneg (hab 0).le fun _ _ ↦ sq_nonneg _)
    (‖inclusion zero_le_one (proj L 1 N u)‖ ^ 2)
    (‖inclusion (by norm_num : (0 : ℝ) ≤ 2) (projDerivLift L N 0 u)‖ ^ 2)
    (by rw [← hU_L2, boxDomain_integral_eq_iterated_10 a b hab hU_cont_sq])
    (by rw [← hd₀_L2, boxDomain_integral_eq_iterated_10 a b hab hd₀_cont_sq])
  have hI₁_le := agmon_slice_integral_le (hab 0).le (b 1 - a 1)⁻¹ hA₁_cont hB₁_cont
    (fun x₀ ↦ intervalIntegral.integral_nonneg (hab 1).le fun _ _ ↦ sq_nonneg _)
    (fun x₀ ↦ intervalIntegral.integral_nonneg (hab 1).le fun _ _ ↦ sq_nonneg _)
    (‖inclusion zero_le_one (proj L 1 N u)‖ ^ 2)
    (‖inclusion (by norm_num : (0 : ℝ) ≤ 2) (projDerivLift L N 1 u)‖ ^ 2)
    (by rw [← hU_L2, boxDomain_integral_eq_iterated_01 a b hab hU_cont_sq])
    (by rw [← hd₁_L2, boxDomain_integral_eq_iterated_01 a b hab hd₁_cont_sq])
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hI₀_le hI₁_le
  have hM₁_nn : 0 ≤ ∫ x₀ in a 0..b 0, M₁ x₀ :=
    intervalIntegral.integral_nonneg (hab 0).le fun x₀ _ ↦
      add_nonneg (mul_nonneg (inv_nonneg.2 (sub_pos.2 (hab 1)).le)
        (intervalIntegral.integral_nonneg (hab 1).le fun _ _ ↦ sq_nonneg _))
        (mul_nonneg two_pos.le (Real.sqrt_nonneg _))
  have hb0 : 0 ≤ (b 0 - a 0)⁻¹ := inv_nonneg.2 (sub_pos.2 (hab 0)).le
  calc
    ∫ x in boxDomain a b, ‖U x‖ ^ 4 ≤ (∫ x₀ in a 0..b 0, M₁ x₀) * (∫ x₁ in a 1..b 1, M₀ x₁) :=
      hbox_le.trans_eq hbox_prod
    _ ≤ _ := by
      rw [_root_.mul_comm (∫ x₀ in a 0..b 0, M₁ x₀)]
      refine mul_le_mul ?_ ?_ hM₁_nn (by positivity)
      · exact hI₀_le.trans_eq (by ring)
      · exact hI₁_le.trans_eq (by ring)

/-- **Two-dimensional `L²`–`H¹` Ladyzhenskaya bound for trigonometric polynomials**:
`∫ x in boxDomain a b, ‖eval a b (projLift _ 1 2 N u) x‖ ^ 4 ≤
  ladyzhenskayaConst _ ^ 2 * ‖inclusion zero_le_one (proj _ 1 N u)‖ ^ 2 * ‖proj _ 1 N u‖ ^ 2`. -/
theorem integral_norm_pow_four_eval_projLift_le_l2_h1 (a b : Fin 2 → ℝ) (hab : ∀ j, a j < b j)
    (N : ℕ) (u : PeriodicBoxSobolev (fun j ↦ b j - a j) 1) :
    ∫ x in boxDomain a b, ‖eval a b (projLift (fun j ↦ b j - a j) 1 2 N u) x‖ ^ 4 ≤
      ladyzhenskayaConst (fun j ↦ b j - a j) ^ 2 *
        ‖inclusion zero_le_one (proj (fun j ↦ b j - a j) 1 N u)‖ ^ 2 *
        ‖proj (fun j ↦ b j - a j) 1 N u‖ ^ 2 := by
  let L := fun j ↦ b j - a j
  let u₀ := inclusion zero_le_one (proj L 1 N u)
  let u₁ := proj L 1 N u
  have hfactor (j : Fin 2) (w : PeriodicBoxSobolev L 0) (hw : ‖w‖ ≤ ‖u₁‖) :
      (b j - a j)⁻¹ * ‖u₀‖ ^ 2 + 2 * ‖u₀‖ * ‖w‖ ≤
        ((safeLen (L j))⁻¹ + 2) * (‖u₀‖ * ‖u₁‖) := by
    rw [safeLen_of_pos (sub_pos.2 (hab j)), _root_.add_mul]
    have h1 : (b j - a j)⁻¹ * ‖u₀‖ ^ 2 ≤ (b j - a j)⁻¹ * (‖u₀‖ * ‖u₁‖) := by
      rw [sq]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (norm_inclusion_le zero_le_one u₁) (norm_nonneg _))
        (inv_nonneg.2 (sub_pos.2 (hab j)).le)
    have h2 : 2 * ‖u₀‖ * ‖w‖ ≤ 2 * (‖u₀‖ * ‖u₁‖) := by
      rw [_root_.mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw (norm_nonneg _)) zero_le_two
    linarith
  have h0 := hfactor 0 _ (norm_inclusion_projDerivLift_le L N 0 u)
  have h1 := hfactor 1 _ (norm_inclusion_projDerivLift_le L N 1 u)
  have hba1 : 0 ≤ (b 1 - a 1)⁻¹ := inv_nonneg.2 (sub_pos.2 (hab 1)).le
  have hb0 : 0 ≤ (safeLen (L 0))⁻¹ + 2 := by have := safeLen_pos (L 0); positivity
  refine (integral_norm_pow_four_eval_projLift_le_slice a b hab N u).trans ?_
  refine (mul_le_mul h0 h1 (by positivity) (by positivity)).trans_eq ?_
  rw [ladyzhenskayaConst_sq]; ring

/-- **Two-dimensional `H¹` Ladyzhenskaya bound for trigonometric polynomials**:
`∫ x in boxDomain a b, ‖eval a b (projLift _ 1 2 N u) x‖ ^ 4 ≤
  (ladyzhenskayaConst _ * ‖proj _ 1 N u‖ ^ 2) ^ 2`. -/
theorem integral_norm_pow_four_eval_projLift_le (a b : Fin 2 → ℝ) (hab : ∀ j, a j < b j)
    (N : ℕ) (u : PeriodicBoxSobolev (fun j ↦ b j - a j) 1) :
    ∫ x in boxDomain a b, ‖eval a b (projLift (fun j ↦ b j - a j) 1 2 N u) x‖ ^ 4 ≤
      (ladyzhenskayaConst (fun j ↦ b j - a j) *
        ‖proj (fun j ↦ b j - a j) 1 N u‖ ^ 2) ^ 2 := by
  refine (integral_norm_pow_four_eval_projLift_le_l2_h1 a b hab N u).trans ?_
  have hu₀ : ‖inclusion zero_le_one (proj (fun j ↦ b j - a j) 1 N u)‖ ^ 2 ≤
      ‖proj (fun j ↦ b j - a j) 1 N u‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_inclusion_le zero_le_one _) 2
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hu₀ (sq_nonneg _)) (sq_nonneg _)).trans_eq ?_
  ring

private lemma boxDomain_integral_mul_sq_le (a b : Fin 2 → ℝ) (hab : ∀ j, a j < b j)
    {f g : (Fin 2 → ℝ) → ℂ} (hf : Continuous f) (hg : Continuous g) :
    ∫ x in boxDomain a b, ‖f x * g x‖ ^ 2 ≤
      Real.sqrt ((∫ x in boxDomain a b, ‖f x‖ ^ 4) * (∫ x in boxDomain a b, ‖g x‖ ^ 4)) := by
  have : IsFiniteMeasure (volume.restrict (boxDomain a b)) := isFiniteMeasure_boxDomain hab
  let μ := volume.restrict (boxDomain a b)
  let A : ℝ := ∫ x, ‖f x‖ ^ 4 ∂μ
  let B : ℝ := ∫ x, ‖g x‖ ^ 4 ∂μ
  let C : ℝ := ∫ x, ‖f x * g x‖ ^ 2 ∂μ
  have hcomp : IsCompact (Set.univ.pi fun j : Fin 2 ↦ Icc (a j) (b j)) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hsub : boxDomain a b ⊆ Set.univ.pi fun j : Fin 2 ↦ Icc (a j) (b j) :=
    fun x hx j _ ↦ ⟨(mem_boxDomain.1 hx j).1.le, (mem_boxDomain.1 hx j).2.le⟩
  have hf4_int : Integrable (fun x ↦ ‖f x‖ ^ 4) μ :=
    ((hf.norm.pow 4).continuousOn.integrableOn_compact hcomp).mono_set hsub
  have hg4_int : Integrable (fun x ↦ ‖g x‖ ^ 4) μ :=
    ((hg.norm.pow 4).continuousOn.integrableOn_compact hcomp).mono_set hsub
  have hfg2_int : Integrable (fun x ↦ ‖f x * g x‖ ^ 2) μ :=
    (((hf.mul hg).norm.pow 2).continuousOn.integrableOn_compact hcomp).mono_set hsub
  have hdisc : discrim A (-2 * C) B ≤ 0 := by
    refine discrim_le_zero fun t ↦ ?_
    have hnn : 0 ≤ ∫ x, (t * ‖f x‖ ^ 2 - ‖g x‖ ^ 2) ^ 2 ∂μ :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hexp : (fun x ↦ (t * ‖f x‖ ^ 2 - ‖g x‖ ^ 2) ^ 2) =
        fun x ↦ (t ^ 2 * ‖f x‖ ^ 4 + (-2 * t) * ‖f x * g x‖ ^ 2) + ‖g x‖ ^ 4 := by
      ext x; rw [norm_mul]; ring
    have hi1 : Integrable (fun x ↦ t ^ 2 * ‖f x‖ ^ 4 + (-2 * t) * ‖f x * g x‖ ^ 2) μ :=
      (hf4_int.const_mul _).add (hfg2_int.const_mul _)
    have hi2 : Integrable (fun x ↦ t ^ 2 * ‖f x‖ ^ 4) μ := hf4_int.const_mul _
    have hi3 : Integrable (fun x ↦ (-2 * t) * ‖f x * g x‖ ^ 2) μ := hfg2_int.const_mul _
    have hlin : ∫ x, (t * ‖f x‖ ^ 2 - ‖g x‖ ^ 2) ^ 2 ∂μ = t ^ 2 * A + (-2 * t) * C + B := by
      rw [hexp, integral_add hi1 hg4_int, integral_add hi2 hi3,
        integral_const_mul, integral_const_mul]
    linarith
  have hsq : C ^ 2 ≤ A * B := by rw [discrim] at hdisc; linarith
  exact Real.le_sqrt_of_sq_le hsq

/-- **Integrated `L²` Ladyzhenskaya product bound for trigonometric polynomials**:
`∫ x in boxDomain a b, ‖eval a b (projLift _ 1 2 N u) x * eval a b (projLift _ 1 2 N v) x‖ ^ 2 ≤
  (ladyzhenskayaConst _ * ‖proj _ 1 N u‖ * ‖proj _ 1 N v‖) ^ 2`. -/
theorem integral_norm_mul_eval_projLift_sq_le (a b : Fin 2 → ℝ) (hab : ∀ j, a j < b j) (N : ℕ)
    (u v : PeriodicBoxSobolev (fun j ↦ b j - a j) 1) :
    ∫ x in boxDomain a b,
      ‖eval a b (projLift (fun j ↦ b j - a j) 1 2 N u) x *
        eval a b (projLift (fun j ↦ b j - a j) 1 2 N v) x‖ ^ 2 ≤
      (ladyzhenskayaConst (fun j ↦ b j - a j) *
        ‖proj (fun j ↦ b j - a j) 1 N u‖ *
        ‖proj (fun j ↦ b j - a j) 1 N v‖) ^ 2 := by
  let L := fun j ↦ b j - a j
  have hs2 : (2 : ℝ) / 2 < 2 := by norm_num
  have hu := integral_norm_pow_four_eval_projLift_le a b hab N u
  have hv := integral_norm_pow_four_eval_projLift_le a b hab N v
  have hcs := boxDomain_integral_mul_sq_le a b hab
    (continuous_eval a b hs2 (projLift L 1 2 N u))
    (continuous_eval a b hs2 (projLift L 1 2 N v))
  refine hcs.trans ?_
  have hprod :
      (∫ x in boxDomain a b, ‖eval a b (projLift L 1 2 N u) x‖ ^ 4) *
          (∫ x in boxDomain a b, ‖eval a b (projLift L 1 2 N v) x‖ ^ 4) ≤
        ((ladyzhenskayaConst L * ‖proj L 1 N u‖ * ‖proj L 1 N v‖) ^ 2) ^ 2 := by
    refine (mul_le_mul hu hv (integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) 4)
      (sq_nonneg _)).trans_eq ?_
    ring
  exact (Real.sqrt_le_sqrt hprod).trans_eq (Real.sqrt_sq (sq_nonneg _))

/-- **Two-dimensional `L²` Ladyzhenskaya product estimate for truncated projections**:
for `u, v ∈ PeriodicBoxSobolev (fun j ↦ b j - a j) 1`, the `L²(boxDomain a b)` norm of the product
`(eval a b (projLift _ 1 2 N u)) * (eval a b (projLift _ 1 2 N v))` (identified with
`inclusion _ (mul _ (projLift _ 1 2 N u) (projLift _ 1 2 N v))`) is at most
`ladyzhenskayaConst (fun j ↦ b j - a j) * ‖proj _ 1 N u‖ * ‖proj _ 1 N v‖`. -/
theorem norm_toL2_proj_mul_le (a b : Fin 2 → ℝ) (hab : ∀ j, a j < b j) (N : ℕ)
    (u v : PeriodicBoxSobolev (fun j ↦ b j - a j) 1) :
    ‖inclusion (nonneg_of_div_two_lt (by norm_num : (2 : ℝ) / 2 < 2))
      (mul (by norm_num : (2 : ℝ) / 2 < 2)
        (projLift (fun j ↦ b j - a j) 1 2 N u)
        (projLift (fun j ↦ b j - a j) 1 2 N v))‖ ≤
      ladyzhenskayaConst (fun j ↦ b j - a j) *
        ‖proj (fun j ↦ b j - a j) 1 N u‖ *
        ‖proj (fun j ↦ b j - a j) 1 N v‖ := by
  let L := fun j ↦ b j - a j
  have hs2 : (2 : ℝ) / 2 < 2 := by norm_num
  let w := inclusion (nonneg_of_div_two_lt hs2)
    (mul hs2 (projLift L 1 2 N u) (projLift L 1 2 N v))
  have hsq : ‖w‖ ^ 2 ≤ (ladyzhenskayaConst L * ‖proj L 1 N u‖ * ‖proj L 1 N v‖) ^ 2 := by
    rw [← norm_toL2 a b hab w, norm_sq_Lp_eq_integral]
    have hae : (fun x ↦ ‖(toL2 a b hab w) x‖ ^ 2) =ᵐ[volume.restrict (boxDomain a b)]
        fun x ↦ ‖eval a b (projLift L 1 2 N u) x * eval a b (projLift L 1 2 N v) x‖ ^ 2 := by
      filter_upwards [toL2_inclusion_ae_eq_eval a b hab hs2
        (mul hs2 (projLift L 1 2 N u) (projLift L 1 2 N v))] with x hx
      rw [hx, eval_mul a b hs2]
    rw [integral_congr_ae hae]
    exact integral_norm_mul_eval_projLift_sq_le a b hab N u v
  exact (pow_le_pow_iff_left₀ (norm_nonneg _)
    (mul_nonneg (mul_nonneg (ladyzhenskayaConst_nonneg L) (norm_nonneg _)) (norm_nonneg _))
    two_ne_zero).1 hsq

end TrigPolyLadyzhenskaya

/-! ### 4. Continuous Bilinear `H¹ × H¹ → L²` Multiplication (`mulH1ToL2`) -/

section BilinearMultiplication

private def projMul (L : Fin 2 → ℝ) (N : ℕ) (u v : PeriodicBoxSobolev L 1) :
    PeriodicBoxSobolev L 0 :=
  inclusion (nonneg_of_div_two_lt (by norm_num : (2 : ℝ) / 2 < 2))
    (mul (by norm_num : (2 : ℝ) / 2 < 2) (projLift L 1 2 N u) (projLift L 1 2 N v))

private lemma projMul_sub_left (L : Fin 2 → ℝ) (N : ℕ) (u₁ u₂ v : PeriodicBoxSobolev L 1) :
    projMul L N (u₁ - u₂) v = projMul L N u₁ v - projMul L N u₂ v := by
  have hl : projLift L 1 2 N (u₁ - u₂) = projLift L 1 2 N u₁ - projLift L 1 2 N u₂ := by
    ext k; simp only [projLift_coeff, sub_coeff]; split_ifs <;> simp
  rw [projMul, hl, sub_mul, map_sub]; rfl

private lemma projMul_sub_right (L : Fin 2 → ℝ) (N : ℕ) (u v₁ v₂ : PeriodicBoxSobolev L 1) :
    projMul L N u (v₁ - v₂) = projMul L N u v₁ - projMul L N u v₂ := by
  have hl : projLift L 1 2 N (v₁ - v₂) = projLift L 1 2 N v₁ - projLift L 1 2 N v₂ := by
    ext k; simp only [projLift_coeff, sub_coeff]; split_ifs <;> simp
  rw [projMul, hl, mul_sub, map_sub]; rfl

private lemma projMul_proj_of_le (L : Fin 2 → ℝ) {M N : ℕ} (hMN : M ≤ N)
    (u v : PeriodicBoxSobolev L 1) :
    projMul L N (proj L 1 M u) (proj L 1 M v) = projMul L M u v := by
  have hl (w : PeriodicBoxSobolev L 1) : projLift L 1 2 N (proj L 1 M w) = projLift L 1 2 M w := by
    ext k; simp only [projLift_coeff, proj_coeff]
    by_cases hM : k ∈ modeBox 2 M
    · simp [hM, modeBox_mono hMN hM]
    · simp [hM]
  rw [projMul, hl u, hl v]; rfl

private lemma norm_projMul_le_norm (L : Fin 2 → ℝ) (hL : ∀ j, 0 < L j) (N : ℕ)
    (u v : PeriodicBoxSobolev L 1) :
    ‖projMul L N u v‖ ≤ ladyzhenskayaConst L * ‖u‖ * ‖v‖ := by
  have h1 : ∀ a b : PeriodicBoxSobolev L 1,
      ‖projMul L N a b‖ ≤ ladyzhenskayaConst L * ‖proj L 1 N a‖ * ‖proj L 1 N b‖ := by
    have hba : (fun j ↦ L j - (0 : Fin 2 → ℝ) j) = L := funext fun j ↦ sub_zero (L j)
    rw [← hba]
    exact norm_toL2_proj_mul_le 0 L (fun j ↦ by simpa using hL j) N
  refine (h1 u v).trans ?_
  have hC := ladyzhenskayaConst_nonneg L
  exact mul_le_mul (mul_le_mul_of_nonneg_left (norm_proj_le L 1 N u) hC)
    (norm_proj_le L 1 N v) (norm_nonneg _) (mul_nonneg hC (norm_nonneg u))

/-- Convergence of truncated Fourier products `P_N u * P_N v` in `PeriodicBoxSobolev L 0` as
`N → ∞` via the `L²` Cauchy property. -/
theorem tendsto_mul_projLift_limUnder (L : Fin 2 → ℝ) (hL : ∀ j, 0 < L j)
    (u v : PeriodicBoxSobolev L 1) :
    Tendsto (fun N ↦
        inclusion (nonneg_of_div_two_lt (by norm_num : (2 : ℝ) / 2 < 2))
          (mul (by norm_num : (2 : ℝ) / 2 < 2) (projLift L 1 2 N u) (projLift L 1 2 N v)))
      atTop
      (𝓝 (limUnder atTop fun N ↦
        inclusion (nonneg_of_div_two_lt (by norm_num : (2 : ℝ) / 2 < 2))
          (mul (by norm_num : (2 : ℝ) / 2 < 2) (projLift L 1 2 N u) (projLift L 1 2 N v)))) := by
  refine tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete ?_)
  rw [Metric.cauchySeq_iff]
  intro ε hε
  let C : ℝ := ladyzhenskayaConst L
  have hCpos : 0 < C := ladyzhenskayaConst_pos L
  let B : ℝ := C * (‖u‖ + ‖v‖ + 1)
  have hBpos : 0 < B := by positivity
  have hu_lim : Tendsto (fun M ↦ ‖u - proj L 1 M u‖) atTop (𝓝 0) := by
    simpa [norm_sub_rev] using ((tendsto_proj L 1 u).sub_const u).norm
  have hv_lim : Tendsto (fun M ↦ ‖v - proj L 1 M v‖) atTop (𝓝 0) := by
    simpa [norm_sub_rev] using ((tendsto_proj L 1 v).sub_const v).norm
  obtain ⟨M₁, hM₁⟩ := Metric.tendsto_atTop.1 hu_lim (ε / (4 * B)) (by positivity)
  obtain ⟨M₂, hM₂⟩ := Metric.tendsto_atTop.1 hv_lim (ε / (4 * B)) (by positivity)
  refine ⟨max M₁ M₂, fun m hm n hn ↦ ?_⟩
  let M₀ : ℕ := max M₁ M₂
  have hdiff (k : ℕ) (hk : M₀ ≤ k) : dist (projMul L k u v) (projMul L M₀ u v) < ε / 2 := by
    have hsub : projMul L k u v - projMul L M₀ u v =
        projMul L k (u - proj L 1 M₀ u) v + projMul L k (proj L 1 M₀ u) (v - proj L 1 M₀ v) := by
      rw [← projMul_proj_of_le L hk u v, projMul_sub_left, projMul_sub_right]; abel
    have h1 := norm_projMul_le_norm L hL k (u - proj L 1 M₀ u) v
    have h2 := norm_projMul_le_norm L hL k (proj L 1 M₀ u) (v - proj L 1 M₀ v)
    have hpu : ‖proj L 1 M₀ u‖ ≤ ‖u‖ := norm_proj_le L 1 M₀ u
    have hu0 : ‖u - proj L 1 M₀ u‖ < ε / (4 * B) := by
      simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hM₁ M₀ (le_max_left _ _)
    have hv0 : ‖v - proj L 1 M₀ v‖ < ε / (4 * B) := by
      simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hM₂ M₀ (le_max_right _ _)
    have hb1 : C * ‖u - proj L 1 M₀ u‖ * ‖v‖ < ε / 4 := by
      have hCv : C * ‖v‖ < B := by dsimp [B]; nlinarith [norm_nonneg u]
      have hlt : C * ‖v‖ * ‖u - proj L 1 M₀ u‖ < B * (ε / (4 * B)) := by
        nlinarith [norm_nonneg (u - proj L 1 M₀ u)]
      have hEq : B * (ε / (4 * B)) = ε / 4 := by field_simp [hBpos.ne']
      linarith
    have hb2 : C * ‖proj L 1 M₀ u‖ * ‖v - proj L 1 M₀ v‖ < ε / 4 := by
      have hCu : C * ‖proj L 1 M₀ u‖ < B := by dsimp [B]; nlinarith [norm_nonneg v]
      have hlt : C * ‖proj L 1 M₀ u‖ * ‖v - proj L 1 M₀ v‖ < B * (ε / (4 * B)) := by
        nlinarith [norm_nonneg (v - proj L 1 M₀ v)]
      have hEq : B * (ε / (4 * B)) = ε / 4 := by field_simp [hBpos.ne']
      linarith
    rw [dist_eq_norm, hsub]
    exact (norm_add_le _ _).trans_lt (by linarith)
  exact (dist_triangle_right (projMul L m u v) (projMul L n u v) (projMul L M₀ u v)).trans_lt
    (by linarith [hdiff m hm, hdiff n hn])

/-- **Continuous bilinear `H¹ × H¹ → L²` multiplication** on a 2D periodic box `L : Fin 2 → ℝ`
with `0 < L j`, constructed as the `L²`-Cauchy limit of truncated Fourier products. -/
def mulH1ToL2 (L : Fin 2 → ℝ) (hL : ∀ j, 0 < L j) :
    PeriodicBoxSobolev L 1 →L[ℂ] PeriodicBoxSobolev L 1 →L[ℂ] PeriodicBoxSobolev L 0 :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℂ
      (fun u v ↦ limUnder atTop fun N ↦
        inclusion (nonneg_of_div_two_lt (by norm_num : (2 : ℝ) / 2 < 2))
          (mul (by norm_num : (2 : ℝ) / 2 < 2) (projLift L 1 2 N u) (projLift L 1 2 N v)))
      (fun u₁ u₂ v ↦ by
        have h := (tendsto_mul_projLift_limUnder L hL u₁ v).add
          (tendsto_mul_projLift_limUnder L hL u₂ v)
        refine tendsto_nhds_unique (tendsto_mul_projLift_limUnder L hL (u₁ + u₂) v)
          (h.congr fun N ↦ ?_)
        have hl : projLift L 1 2 N (u₁ + u₂) = projLift L 1 2 N u₁ + projLift L 1 2 N u₂ := by
          ext k; simp only [projLift_coeff, add_coeff]; split_ifs <;> simp
        rw [hl, add_mul, map_add])
      (fun c u v ↦ by
        have h := (tendsto_mul_projLift_limUnder L hL u v).const_smul c
        refine tendsto_nhds_unique (tendsto_mul_projLift_limUnder L hL (c • u) v)
          (h.congr fun N ↦ ?_)
        have hl : projLift L 1 2 N (c • u) = c • projLift L 1 2 N u := by
          ext k; simp only [projLift_coeff, smul_coeff]; split_ifs <;> simp
        rw [hl, smul_mul, map_smul])
      (fun u v₁ v₂ ↦ by
        have h := (tendsto_mul_projLift_limUnder L hL u v₁).add
          (tendsto_mul_projLift_limUnder L hL u v₂)
        refine tendsto_nhds_unique (tendsto_mul_projLift_limUnder L hL u (v₁ + v₂))
          (h.congr fun N ↦ ?_)
        have hl : projLift L 1 2 N (v₁ + v₂) = projLift L 1 2 N v₁ + projLift L 1 2 N v₂ := by
          ext k; simp only [projLift_coeff, add_coeff]; split_ifs <;> simp
        rw [hl, mul_add, map_add])
      (fun c u v ↦ by
        have h := (tendsto_mul_projLift_limUnder L hL u v).const_smul c
        refine tendsto_nhds_unique (tendsto_mul_projLift_limUnder L hL u (c • v))
          (h.congr fun N ↦ ?_)
        have hl : projLift L 1 2 N (c • v) = c • projLift L 1 2 N v := by
          ext k; simp only [projLift_coeff, smul_coeff]; split_ifs <;> simp
        rw [hl, mul_smul, map_smul]))
    (ladyzhenskayaConst L)
    (fun u v ↦ by
      refine le_of_tendsto (tendsto_mul_projLift_limUnder L hL u v).norm
        (Eventually.of_forall fun N ↦ ?_)
      have hba : (fun j ↦ L j - (0 : Fin 2 → ℝ) j) = L := funext fun j ↦ sub_zero (L j)
      have hproj : ∀ a b : PeriodicBoxSobolev L 1,
          ‖inclusion (nonneg_of_div_two_lt (by norm_num : (2 : ℝ) / 2 < 2))
            (mul (by norm_num : (2 : ℝ) / 2 < 2) (projLift L 1 2 N a) (projLift L 1 2 N b))‖ ≤
            ladyzhenskayaConst L * ‖proj L 1 N a‖ * ‖proj L 1 N b‖ := by
        rw [← hba]
        exact norm_toL2_proj_mul_le 0 L (fun j ↦ by simpa using hL j) N
      refine (hproj u v).trans ?_
      have hC := ladyzhenskayaConst_nonneg L
      exact mul_le_mul (mul_le_mul_of_nonneg_left (norm_proj_le L 1 N u) hC)
        (norm_proj_le L 1 N v) (norm_nonneg _) (mul_nonneg hC (norm_nonneg u)))

theorem mulH1ToL2_def (L : Fin 2 → ℝ) (hL : ∀ j, 0 < L j) (u v : PeriodicBoxSobolev L 1) :
    mulH1ToL2 L hL u v =
      limUnder atTop (fun N ↦
        inclusion (nonneg_of_div_two_lt (by norm_num : (2 : ℝ) / 2 < 2))
          (mul (by norm_num : (2 : ℝ) / 2 < 2) (projLift L 1 2 N u) (projLift L 1 2 N v))) := by
  rfl

/-- Convergence of the truncated Fourier products to `mulH1ToL2 L hL u v` in
`PeriodicBoxSobolev L 0`. -/
theorem tendsto_proj_mul_mulH1ToL2 (L : Fin 2 → ℝ) (hL : ∀ j, 0 < L j)
    (u v : PeriodicBoxSobolev L 1) :
    Tendsto (fun N ↦
        inclusion (nonneg_of_div_two_lt (by norm_num : (2 : ℝ) / 2 < 2))
          (mul (by norm_num : (2 : ℝ) / 2 < 2) (projLift L 1 2 N u) (projLift L 1 2 N v)))
      atTop (𝓝 (mulH1ToL2 L hL u v)) := by
  rw [mulH1ToL2_def]
  exact tendsto_mul_projLift_limUnder L hL u v

/-- **Two-dimensional `H¹ × H¹ → L²` Ladyzhenskaya operator norm bound**:
`‖mulH1ToL2 L hL u v‖ ≤ ladyzhenskayaConst L * ‖u‖ * ‖v‖`. -/
theorem norm_mulH1ToL2_le (L : Fin 2 → ℝ) (hL : ∀ j, 0 < L j) (u v : PeriodicBoxSobolev L 1) :
    ‖mulH1ToL2 L hL u v‖ ≤ ladyzhenskayaConst L * ‖u‖ * ‖v‖ := by
  refine le_of_tendsto (tendsto_proj_mul_mulH1ToL2 L hL u v).norm (Eventually.of_forall fun N ↦ ?_)
  exact norm_projMul_le_norm L hL N u v

/-- For `u, v ∈ PeriodicBoxSobolev L 1`, the Fourier convolution series
`m ↦ u.coeff m * v.coeff (k - m)` is summable by Cauchy–Schwarz on `ℓ²` coefficients. -/
theorem summable_coeff_mul_sub_h1 {d : ℕ} {L : Fin d → ℝ}
    (u v : PeriodicBoxSobolev L 1) (k : Fin d → ℤ) :
    Summable fun m : Fin d → ℤ ↦ u.coeff m * v.coeff (k - m) := by
  have hsq_sum (w : PeriodicBoxSobolev L 1) : Summable fun m : Fin d → ℤ ↦ ‖w.coeff m‖ ^ 2 := by
    have hV : 0 < boxVol L := boxVol_pos L
    refine ((hasSum_norm_sq w).summable.mul_left (boxVol L)⁻¹).of_nonneg_of_le
      (fun _ ↦ sq_nonneg _) fun m ↦ ?_
    have hweight : 1 ≤ (1 + freqSq L m) ^ (1 : ℝ) := by
      rw [Real.rpow_one]; exact le_add_of_nonneg_right (freqSq_nonneg L m)
    have hmul : boxVol L * ‖w.coeff m‖ ^ 2 ≤
        boxVol L * (1 + freqSq L m) ^ (1 : ℝ) * ‖w.coeff m‖ ^ 2 := by
      have h0 : 0 ≤ boxVol L * ‖w.coeff m‖ ^ 2 := mul_nonneg hV.le (sq_nonneg _)
      calc
        boxVol L * ‖w.coeff m‖ ^ 2 ≤ (boxVol L * ‖w.coeff m‖ ^ 2) * (1 + freqSq L m) ^ (1 : ℝ) :=
          le_mul_of_one_le_right h0 hweight
        _ = boxVol L * (1 + freqSq L m) ^ (1 : ℝ) * ‖w.coeff m‖ ^ 2 := by ring
    have hdiv := mul_le_mul_of_nonneg_left hmul (inv_nonneg.2 hV.le)
    rwa [inv_mul_cancel_left₀ hV.ne'] at hdiv
  have hv_sum : Summable fun m : Fin d → ℤ ↦ ‖v.coeff (k - m)‖ ^ 2 :=
    (Equiv.subLeft k).summable_iff.2 (hsq_sum v)
  refine Summable.of_norm_bounded (((hsq_sum u).add hv_sum).div_const 2) fun m ↦ ?_
  rw [norm_mul]; nlinarith [sq_nonneg (‖u.coeff m‖ - ‖v.coeff (k - m)‖)]

/-- Exact Fourier convolution formula for `mulH1ToL2`:
`(mulH1ToL2 L hL u v).coeff k = ∑' m : Fin 2 → ℤ, u.coeff m * v.coeff (k - m)`. -/
@[simp] theorem mulH1ToL2_coeff (L : Fin 2 → ℝ) (hL : ∀ j, 0 < L j)
    (u v : PeriodicBoxSobolev L 1) (k : Fin 2 → ℤ) :
    (mulH1ToL2 L hL u v).coeff k = ∑' m : Fin 2 → ℤ, u.coeff m * v.coeff (k - m) := by
  have hcoeff_lim :
      Tendsto (fun N ↦ (projMul L N u v).coeff k) atTop (𝓝 ((mulH1ToL2 L hL u v).coeff k)) := by
    dsimp only [projMul]
    have h1 := ((coeffCLM L 0 k).continuous.tendsto (mulH1ToL2 L hL u v)).comp
      (tendsto_proj_mul_mulH1ToL2 L hL u v)
    simpa only [Function.comp_def, coeffCLM_apply] using h1
  have hexists_box (m : Fin 2 → ℤ) : ∃ N₀ : ℕ, m ∈ modeBox 2 N₀ := by
    refine ⟨2 * max (m 0).natAbs (m 1).natAbs, ?_⟩
    rw [mem_modeBox]; intro j
    have hle : (m j).natAbs ≤ max (m 0).natAbs (m 1).natAbs := by
      fin_cases j <;> [exact le_max_left _ _; exact le_max_right _ _]
    rw [Nat.mul_div_cancel_left _ two_pos, ← Int.natCast_natAbs]; exact_mod_cast hle
  have hbound : Summable fun m : Fin 2 → ℤ ↦ ‖u.coeff m * v.coeff (k - m)‖ :=
    (summable_coeff_mul_sub_h1 u v k).norm
  have hterm_lim (m : Fin 2 → ℤ) :
      Tendsto (fun N ↦ (projLift L 1 2 N u).coeff m * (projLift L 1 2 N v).coeff (k - m))
        atTop (𝓝 (u.coeff m * v.coeff (k - m))) := by
    obtain ⟨N₁, hN₁⟩ := hexists_box m
    obtain ⟨N₂, hN₂⟩ := hexists_box (k - m)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (max N₁ N₂)] with N hN
    simp [modeBox_mono ((le_max_left _ _).trans hN) hN₁,
      modeBox_mono ((le_max_right _ _).trans hN) hN₂]
  have hdom_le : ∀ N : ℕ, ∀ m : Fin 2 → ℤ,
      ‖(projLift L 1 2 N u).coeff m * (projLift L 1 2 N v).coeff (k - m)‖ ≤
        ‖u.coeff m * v.coeff (k - m)‖ := by
    intro N m; simp only [projLift_coeff, norm_mul]; split_ifs <;> simp [mul_nonneg]
  have hsum_lim :
      Tendsto (fun N ↦ (projMul L N u v).coeff k) atTop
        (𝓝 (∑' m : Fin 2 → ℤ, u.coeff m * v.coeff (k - m))) := by
    refine (tendsto_tsum_of_dominated_convergence hbound hterm_lim
      (Eventually.of_forall hdom_le)).congr fun N ↦ ?_
    simp [projMul]
  exact tendsto_nhds_unique hcoeff_lim hsum_lim

/-- Commutativity of `mulH1ToL2`. -/
theorem mulH1ToL2_comm (L : Fin 2 → ℝ) (hL : ∀ j, 0 < L j) (u v : PeriodicBoxSobolev L 1) :
    mulH1ToL2 L hL u v = mulH1ToL2 L hL v u := by
  ext k; simp only [mulH1ToL2_coeff]
  rw [← (Equiv.subLeft k).tsum_eq]
  exact tsum_congr fun m ↦ by simp [_root_.mul_comm]

/-- Equivariance of `mulH1ToL2` under complex conjugation `PeriodicBox.conj`. -/
theorem conj_mulH1ToL2 (L : Fin 2 → ℝ) (hL : ∀ j, 0 < L j) (u v : PeriodicBoxSobolev L 1) :
    conj (mulH1ToL2 L hL u v) = mulH1ToL2 L hL (conj u) (conj v) := by
  ext k; simp only [conj_coeff, mulH1ToL2_coeff]
  rw [← Complex.conjCLE_apply, Complex.conjCLE.map_tsum, ← (Equiv.neg (Fin 2 → ℤ)).tsum_eq]
  refine tsum_congr fun m ↦ ?_
  simp only [Equiv.neg_apply, Complex.conjCLE_apply, map_mul]; congr 2; abel_nf

/-- Compatibility of `mulH1ToL2` with the supercritical algebra product `mul` for `s > 1`. -/
theorem inclusion_mul_eq_mulH1ToL2 {L : Fin 2 → ℝ} (hL : ∀ j, 0 < L j) {s : ℝ}
    (hs : (2 : ℝ) / 2 < s) (u v : PeriodicBoxSobolev L s) :
    inclusion (nonneg_of_div_two_lt hs) (mul hs u v) =
      mulH1ToL2 L hL (inclusion (by linarith : (1 : ℝ) ≤ s) u)
        (inclusion (by linarith : (1 : ℝ) ≤ s) v) := by
  ext k; simp

private lemma integral_norm_mul_le_norm_Lp (μ : Measure (Fin 2 → ℝ)) (f g : Lp ℂ 2 μ) :
    ∫ x, ‖f x‖ * ‖g x‖ ∂μ ≤ ‖f‖ * ‖g‖ := by
  have hf_lp : MemLp (fun x ↦ ‖f x‖) (ENNReal.ofReal 2) μ := by
    simpa using (Lp.memLp f).norm
  have hg_lp : MemLp (fun x ↦ ‖g x‖) (ENNReal.ofReal 2) μ := by
    simpa using (Lp.memLp g).norm
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Eventually.of_forall fun x ↦ norm_nonneg (f x))
    (Eventually.of_forall fun x ↦ norm_nonneg (g x)) hf_lp hg_lp
  simp only [Real.rpow_two] at hcs
  refine hcs.trans_eq ?_
  rw [← norm_sq_Lp_eq_integral f, ← norm_sq_Lp_eq_integral g,
    ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
    Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]

private lemma integral_norm_le_sqrt_measure_mul_norm {a b : Fin 2 → ℝ} (hab : ∀ j, a j < b j)
    (f : Lp ℂ 2 (volume.restrict (boxDomain a b))) :
    ∫ x, ‖f x‖ ∂(volume.restrict (boxDomain a b)) ≤
      Real.sqrt ((volume.restrict (boxDomain a b)).real Set.univ) * ‖f‖ := by
  let μ := volume.restrict (boxDomain a b)
  have : IsFiniteMeasure μ := isFiniteMeasure_boxDomain hab
  have h1_lp : MemLp (fun _ : Fin 2 → ℝ ↦ (1 : ℝ)) (ENNReal.ofReal 2) μ := by
    simpa using memLp_const (1 : ℝ)
  have hf_lp : MemLp (fun x ↦ ‖f x‖) (ENNReal.ofReal 2) μ := by
    simpa using (Lp.memLp f).norm
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Eventually.of_forall fun _ ↦ zero_le_one)
    (Eventually.of_forall fun x ↦ norm_nonneg (f x)) h1_lp hf_lp
  simp only [one_mul, Real.rpow_two, one_pow, integral_const, smul_eq_mul, mul_one] at hcs
  rw [← norm_sq_Lp_eq_integral f, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
    Real.sqrt_sq (norm_nonneg f)] at hcs
  exact hcs

/-- **Pointwise `L²(Ω)` identification for `mulH1ToL2`**: on any 2D open rectangular box
`boxDomain a b` (`a j < b j`), `toL2 a b hab (mulH1ToL2 _ hL u v)` agrees almost everywhere with
the pointwise product `(toL2 a b hab (inclusion zero_le_one u)) *
(toL2 a b hab (inclusion zero_le_one v))`. -/
theorem toL2_mulH1ToL2_ae_eq (a b : Fin 2 → ℝ) (hab : ∀ j, a j < b j)
    (hL : ∀ j, 0 < b j - a j) (u v : PeriodicBoxSobolev (fun j ↦ b j - a j) 1) :
    (toL2 a b hab (mulH1ToL2 (fun j ↦ b j - a j) hL u v) : (Fin 2 → ℝ) → ℂ) =ᵐ[
      volume.restrict (boxDomain a b)]
      fun x ↦ (toL2 a b hab (inclusion zero_le_one u) x) *
        (toL2 a b hab (inclusion zero_le_one v) x) := by
  let L := fun j ↦ b j - a j
  let μ := volume.restrict (boxDomain a b)
  have : IsFiniteMeasure μ := isFiniteMeasure_boxDomain hab
  let u₀ : PeriodicBoxSobolev L 0 := inclusion zero_le_one u
  let v₀ : PeriodicBoxSobolev L 0 := inclusion zero_le_one v
  let w : PeriodicBoxSobolev L 0 := mulH1ToL2 L hL u v
  let F : (Fin 2 → ℝ) → ℂ := toL2 a b hab w
  let G : (Fin 2 → ℝ) → ℂ := fun x ↦ toL2 a b hab u₀ x * toL2 a b hab v₀ x
  have hF_int : Integrable F μ := (Lp.memLp (toL2 a b hab w)).integrable one_le_two
  have hG_int : Integrable G μ :=
    (Lp.memLp (toL2 a b hab u₀)).integrable_mul (Lp.memLp (toL2 a b hab v₀))
  have hFG_int : Integrable (fun x ↦ ‖F x - G x‖) μ := (hF_int.sub hG_int).norm
  let uN (N : ℕ) : PeriodicBoxSobolev L 0 := proj L 0 N u₀
  let vN (N : ℕ) : PeriodicBoxSobolev L 0 := proj L 0 N v₀
  have hproj_ae (N : ℕ) :
      (toL2 a b hab (projMul L N u v) : (Fin 2 → ℝ) → ℂ) =ᵐ[μ]
        fun x ↦ toL2 a b hab (uN N) x * toL2 a b hab (vN N) x := by
    have hs2 : (2 : ℝ) / 2 < 2 := by norm_num
    have hu_eq : inclusion (nonneg_of_div_two_lt hs2) (projLift L 1 2 N u) = uN N := by
      ext k; simp [uN, u₀]
    have hv_eq : inclusion (nonneg_of_div_two_lt hs2) (projLift L 1 2 N v) = vN N := by
      ext k; simp [vN, v₀]
    simpa only [projMul, hu_eq, hv_eq] using
      toL2_inclusion_mul_ae_eq a b hab hs2 (projLift L 1 2 N u) (projLift L 1 2 N v)
  have h1_lim :
      Tendsto (fun N ↦ ∫ x, ‖(toL2 a b hab (projMul L N u v)) x - F x‖ ∂μ) atTop (𝓝 0) := by
    have hnorm_lim : Tendsto (fun N ↦ Real.sqrt (μ.real Set.univ) * ‖projMul L N u v - w‖)
        atTop (𝓝 0) := by
      have hsub : Tendsto (fun N ↦ ‖projMul L N u v - w‖) atTop (𝓝 0) := by
        simpa only [w, projMul, sub_self, norm_zero] using
          ((tendsto_proj_mul_mulH1ToL2 L hL u v).sub_const w).norm
      simpa using hsub.const_mul (Real.sqrt (μ.real Set.univ))
    refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun N ↦ ?_) hnorm_lim
    have hae : (fun x ↦ ‖(toL2 a b hab (projMul L N u v)) x - F x‖) =ᵐ[μ]
        fun x ↦ ‖(toL2 a b hab (projMul L N u v - w)) x‖ := by
      filter_upwards [Lp.coeFn_sub (toL2 a b hab (projMul L N u v)) (toL2 a b hab w)] with x hx
      rw [← map_sub] at hx; rw [hx, Pi.sub_apply]
    rw [integral_congr_ae hae, ← norm_toL2 a b hab (projMul L N u v - w)]
    exact integral_norm_le_sqrt_measure_mul_norm hab (toL2 a b hab (projMul L N u v - w))
  have h2_lim :
      Tendsto (fun N ↦ ∫ x, ‖toL2 a b hab (uN N) x * toL2 a b hab (vN N) x - G x‖ ∂μ)
        atTop (𝓝 0) := by
    have hbound_lim :
        Tendsto (fun N ↦ ‖uN N - u₀‖ * ‖vN N‖ + ‖u₀‖ * ‖vN N - v₀‖) atTop (𝓝 0) := by
      have hu_sub : Tendsto (fun N ↦ ‖uN N - u₀‖) atTop (𝓝 0) := by
        simpa [sub_self, norm_zero] using ((tendsto_proj L 0 u₀).sub_const u₀).norm
      have hv_sub : Tendsto (fun N ↦ ‖vN N - v₀‖) atTop (𝓝 0) := by
        simpa [sub_self, norm_zero] using ((tendsto_proj L 0 v₀).sub_const v₀).norm
      simpa using (hu_sub.mul (tendsto_proj L 0 v₀).norm).add (hv_sub.const_mul ‖u₀‖)
    refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun N ↦ ?_) hbound_lim
    have hpt_ae :
        (fun x ↦ ‖toL2 a b hab (uN N) x * toL2 a b hab (vN N) x - G x‖) ≤ᵐ[μ]
          fun x ↦ ‖(toL2 a b hab (uN N - u₀)) x‖ * ‖(toL2 a b hab (vN N)) x‖ +
            ‖(toL2 a b hab u₀) x‖ * ‖(toL2 a b hab (vN N - v₀)) x‖ := by
      filter_upwards [Lp.coeFn_sub (toL2 a b hab (uN N)) (toL2 a b hab u₀),
        Lp.coeFn_sub (toL2 a b hab (vN N)) (toL2 a b hab v₀)] with x hux hvx
      rw [← map_sub] at hux hvx; rw [hux, hvx, Pi.sub_apply, Pi.sub_apply]
      have hid : toL2 a b hab (uN N) x * toL2 a b hab (vN N) x - G x =
          (toL2 a b hab (uN N) x - toL2 a b hab u₀ x) * toL2 a b hab (vN N) x +
            toL2 a b hab u₀ x * (toL2 a b hab (vN N) x - toL2 a b hab v₀ x) := by dsimp [G]; ring
      rw [hid]; refine (norm_add_le _ _).trans ?_; rw [norm_mul, norm_mul]
    have hiA : Integrable
        (fun x ↦ ‖(toL2 a b hab (uN N - u₀)) x‖ * ‖(toL2 a b hab (vN N)) x‖) μ :=
      ((Lp.memLp (toL2 a b hab (uN N - u₀))).norm).integrable_mul
        ((Lp.memLp (toL2 a b hab (vN N))).norm)
    have hiB : Integrable
        (fun x ↦ ‖(toL2 a b hab u₀) x‖ * ‖(toL2 a b hab (vN N - v₀)) x‖) μ :=
      ((Lp.memLp (toL2 a b hab u₀)).norm).integrable_mul
        ((Lp.memLp (toL2 a b hab (vN N - v₀))).norm)
    have hiL := (((Lp.memLp (toL2 a b hab (uN N))).integrable_mul
      (Lp.memLp (toL2 a b hab (vN N)))).sub hG_int).norm
    have hadd :
        ∫ x, ‖(toL2 a b hab (uN N - u₀)) x‖ * ‖(toL2 a b hab (vN N)) x‖ +
            ‖(toL2 a b hab u₀) x‖ * ‖(toL2 a b hab (vN N - v₀)) x‖ ∂μ =
          (∫ x, ‖(toL2 a b hab (uN N - u₀)) x‖ * ‖(toL2 a b hab (vN N)) x‖ ∂μ) +
            (∫ x, ‖(toL2 a b hab u₀) x‖ * ‖(toL2 a b hab (vN N - v₀)) x‖ ∂μ) :=
      integral_add hiA hiB
    refine (integral_mono_ae hiL (hiA.add hiB) hpt_ae).trans ?_
    change ∫ x, ‖(toL2 a b hab (uN N - u₀)) x‖ * ‖(toL2 a b hab (vN N)) x‖ +
      ‖(toL2 a b hab u₀) x‖ * ‖(toL2 a b hab (vN N - v₀)) x‖ ∂μ ≤ _
    rw [hadd, ← norm_toL2 a b hab (uN N - u₀), ← norm_toL2 a b hab (vN N),
      ← norm_toL2 a b hab u₀, ← norm_toL2 a b hab (vN N - v₀)]
    exact add_le_add (integral_norm_mul_le_norm_Lp μ _ _) (integral_norm_mul_le_norm_Lp μ _ _)
  have hzero : ∫ x, ‖F x - G x‖ ∂μ = 0 := by
    have hle_sum (N : ℕ) : ∫ x, ‖F x - G x‖ ∂μ ≤
        (∫ x, ‖(toL2 a b hab (projMul L N u v)) x - F x‖ ∂μ) +
          (∫ x, ‖toL2 a b hab (uN N) x * toL2 a b hab (vN N) x - G x‖ ∂μ) := by
      have htri : (fun x ↦ ‖F x - G x‖) ≤ᵐ[μ]
          fun x ↦ ‖(toL2 a b hab (projMul L N u v)) x - F x‖ +
            ‖toL2 a b hab (uN N) x * toL2 a b hab (vN N) x - G x‖ := by
        filter_upwards [hproj_ae N] with x hx
        rw [← hx, show F x - G x = -((toL2 a b hab (projMul L N u v)) x - F x) +
          ((toL2 a b hab (projMul L N u v)) x - G x) by ring]
        exact (norm_add_le _ _).trans_eq (by rw [norm_neg])
      have hi1 := ((Lp.memLp (toL2 a b hab (projMul L N u v))).integrable one_le_two
        |>.sub hF_int).norm
      have hi2 := (((Lp.memLp (toL2 a b hab (uN N))).integrable_mul
        (Lp.memLp (toL2 a b hab (vN N)))).sub hG_int).norm
      exact (integral_mono_ae hFG_int (hi1.add hi2) htri).trans_eq (integral_add hi1 hi2)
    have hsum_lim := h1_lim.add h2_lim
    rw [add_zero] at hsum_lim
    exact le_antisymm (ge_of_tendsto hsum_lim (Eventually.of_forall hle_sum))
      (integral_nonneg fun _ ↦ norm_nonneg _)
  have hae_zero : (fun x ↦ ‖F x - G x‖) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ norm_nonneg _) hFG_int).1 hzero
  filter_upwards [hae_zero] with x hx
  exact sub_eq_zero.1 (norm_eq_zero.1 hx)

/-- `mulH1ToL2` on single Fourier modes:
`mulH1ToL2 L hL (single L 1 k₁ c₁) (single L 1 k₂ c₂) = single L 0 (k₁ + k₂) (c₁ * c₂)`. -/
@[simp] theorem mulH1ToL2_single (L : Fin 2 → ℝ) (hL : ∀ j, 0 < L j) (k₁ k₂ : Fin 2 → ℤ)
    (c₁ c₂ : ℂ) :
    mulH1ToL2 L hL (single L 1 k₁ c₁) (single L 1 k₂ c₂) = single L 0 (k₁ + k₂) (c₁ * c₂) := by
  ext k
  rw [mulH1ToL2_coeff, tsum_eq_single k₁]
  · simp only [single_coeff, ↓reduceIte]
    by_cases hk : k = k₁ + k₂
    · subst hk; simp
    · have hsub : k - k₁ ≠ k₂ := fun h ↦ hk (eq_add_of_sub_eq' h)
      simp [hk, hsub]
  · intro m hm; simp [single_coeff, hm]

/-- **Concrete nontrivial witness on Fourier `single` modes**: on the standard `2π × 2π` torus,
`mulH1ToL2` maps `(single L 1 ![1, 0] 1, single L 1 ![0, 1] 1)` to `single L 0 ![1, 1] 1 ≠ 0`
with exact `L²` norm `2 * π`, strictly satisfying the Ladyzhenskaya estimate. -/
private theorem mulH1ToL2_single_witness :
    let L : Fin 2 → ℝ := fun _ ↦ 2 * Real.pi
    have hL : ∀ j, 0 < L j := fun _ ↦ by positivity
    let p := mulH1ToL2 L hL (single L 1 ![1, 0] 1) (single L 1 ![0, 1] 1)
    p = single L 0 ![1, 1] 1 ∧ p ≠ 0 ∧ ‖p‖ = 2 * Real.pi ∧
      ‖p‖ ≤ ladyzhenskayaConst L * ‖single L 1 ![1, 0] 1‖ * ‖single L 1 ![0, 1] 1‖ := by
  intro L hL p
  have hp : p = single L 0 ![1, 1] 1 := by
    dsimp [p]; rw [mulH1ToL2_single]; congr 1
    · ext j; fin_cases j <;> norm_num
    · norm_num
  have hne : p ≠ 0 := by
    intro h
    have hc := congrArg (fun w : PeriodicBoxSobolev L 0 ↦ w.coeff ![1, 1]) h
    rw [hp] at hc; simp at hc
  have hnorm : ‖p‖ = 2 * Real.pi := by
    rw [hp, norm_single, normWeight_def, sobolevWeight_zero_left, mul_one, norm_one, mul_one,
      boxVol_eq_prod hL, Fin.prod_univ_two]
    dsimp [L]; rw [← sq, Real.sqrt_sq (by positivity)]
  exact ⟨hp, hne, hnorm, norm_mulH1ToL2_le L hL _ _⟩

end BilinearMultiplication

end PaperLib.PeriodicBox
