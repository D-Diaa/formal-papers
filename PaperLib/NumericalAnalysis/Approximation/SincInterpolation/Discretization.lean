module

public import PaperLib.NumericalAnalysis.Approximation.SincInterpolation.Basic

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.Contour.Residue.Cycle
import TauCeti.Analysis.Contour.Residue.Quotient
import TauCeti.Analysis.Contour.Winding.Number.Rectangle

/-!
# Infinite Sinc Discretization Error Bound via Contour Residue Integration

This module establishes the Stenger infinite Sinc discretization error estimate for functions in
the strip Hardy space $H^1(\mathscr{D}_d)$ (`Approximation.IsStripHardyOne`) with real-line
exponential decay (`Approximation.norm_sub_sincInfC_le`), proved by rectangular contour integration
and Cauchy's residue theorem.

## Main declarations

* `Approximation.norm_sub_sincInfC_le`: for `f ∈ H^1(𝒟_d)` (`0 < d`) with uniform horizontal
  $L^1(\mathbb{R})$ bound `M ≥ 0` and exponential decay on `ℝ`,
  `‖f x - sincInfC f h x‖ ≤ (2 * M / (π * d * (1 - exp (-2 * π * d / h)))) * exp (-π * d / h)`
  for every step size `h > 0` and `x : ℝ`.
-/

@[expose] public section

open Complex MeasureTheory Filter Set
open scoped Topology Interval

namespace Approximation

private noncomputable def sincContourKer (f : ℂ → ℂ) (h x ζ : ℂ) : ℂ :=
  (f ζ * Complex.sin ((Real.pi : ℂ) * x / h)) /
    ((ζ - x) * Complex.sin ((Real.pi : ℂ) * ζ / h))

private lemma sq_norm_sin_complex (z : ℂ) :
    ‖Complex.sin z‖ ^ 2 = Real.sin z.re ^ 2 + Real.sinh z.im ^ 2 := by
  have hsin : Complex.sin z =
      ((Real.sin z.re * Real.cosh z.im : ℝ) : ℂ) +
        ((Real.cos z.re * Real.sinh z.im : ℝ) : ℂ) * Complex.I := by
    have hz := Complex.sin_add_mul_I (z.re : ℂ) (z.im : ℂ)
    rw [Complex.re_add_im] at hz
    rw [hz, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sinh,
      ← Complex.ofReal_cosh]
    push_cast
    ring
  rw [Complex.sq_norm, hsin, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.add_im, Complex.ofReal_im, Complex.mul_im, mul_zero, mul_one, sub_zero, add_zero,
    zero_add]
  have h1 : Real.cos z.re ^ 2 + Real.sin z.re ^ 2 = 1 := Real.cos_sq_add_sin_sq z.re
  have h2 : Real.cosh z.im ^ 2 = 1 + Real.sinh z.im ^ 2 := Real.cosh_sq' z.im
  nlinarith

private lemma abs_sinh_im_le_norm_sin_c (z : ℂ) : |Real.sinh z.im| ≤ ‖Complex.sin z‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [sq_abs, sq_norm_sin_complex]
  linarith [sq_nonneg (Real.sin z.re)]

private lemma one_le_norm_sin_of_abs_sin_re (z : ℂ) (h : |Real.sin z.re| = 1) :
    1 ≤ ‖Complex.sin z‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [one_pow, sq_norm_sin_complex, ← sq_abs (Real.sin z.re), h, one_pow]
  linarith [sq_nonneg (Real.sinh z.im)]

private lemma norm_sin_pi_div_le_one (x h : ℝ) :
    ‖Complex.sin ((Real.pi : ℂ) * (x : ℂ) / (h : ℂ))‖ ≤ 1 := by
  rw [show (Real.pi : ℂ) * (x : ℂ) / (h : ℂ) = ((Real.pi * x / h : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_sin, Complex.norm_real, Real.norm_eq_abs]
  exact Real.abs_sin_le_one _

private lemma sinh_pi_div_le_norm_sin_c (t y h : ℝ) (hh : 0 < h) :
    Real.sinh (Real.pi * |y| / h) ≤
      ‖Complex.sin ((Real.pi : ℂ) * ((t : ℂ) + (y : ℂ) * Complex.I) / (h : ℂ))‖ := by
  have him := abs_sinh_im_le_norm_sin_c
    ((Real.pi : ℂ) * ((t : ℂ) + (y : ℂ) * Complex.I) / (h : ℂ))
  have him_eq : ((Real.pi : ℂ) * ((t : ℂ) + (y : ℂ) * Complex.I) / (h : ℂ)).im =
      Real.pi * y / h := by
    rw [show (Real.pi : ℂ) * ((t : ℂ) + (y : ℂ) * Complex.I) / (h : ℂ) =
      ((Real.pi * t / h : ℝ) : ℂ) + ((Real.pi * y / h : ℝ) : ℂ) * Complex.I by push_cast; ring]
    simp
  have hsinh_eq : Real.sinh (Real.pi * |y| / h) = |Real.sinh (Real.pi * y / h)| := by
    rcases le_total 0 y with hy | hy
    · rw [abs_of_nonneg hy, abs_of_nonneg (Real.sinh_nonneg_iff.mpr (by positivity))]
    · have hnp : Real.pi * y / h ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos Real.pi_pos.le hy) hh.le
      rw [abs_of_nonpos hy, mul_neg, neg_div, Real.sinh_neg,
        abs_of_nonpos (Real.sinh_nonpos_iff.mpr hnp)]
  rwa [him_eq, ← hsinh_eq] at him

private lemma tendsto_sum_symmIcc {α : Type*} [NormedAddCommGroup α] {a : ℤ → α}
    (ha : Summable a) :
    Tendsto (fun K : ℕ ↦ ∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), a k) atTop (𝓝 (∑' k : ℤ, a k)) := by
  have hIcc : Tendsto (fun K : ℕ ↦ Finset.Icc (-(K : ℤ)) (K : ℤ)) atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro s
    refine ⟨s.sup Int.natAbs, fun K hK k hk ↦ Finset.mem_Icc.mpr ?_⟩
    have hnat : k.natAbs ≤ K := (Finset.le_sup hk).trans hK
    omega
  exact ha.hasSum.comp hIcc

private lemma analyticAt_strip_mem {f : ℂ → ℂ} {d : ℝ}
    (hf : DifferentiableOn ℂ f {ζ : ℂ | |ζ.im| < d}) {ζ : ℂ} (hζ : |ζ.im| < d) :
    AnalyticAt ℂ f ζ :=
  hf.analyticAt
    ((isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const).mem_nhds hζ)

private lemma analyticAt_sin_pi_div (h : ℝ) (hh : 0 < h) (ζ : ℂ) :
    AnalyticAt ℂ (fun w : ℂ ↦ Complex.sin ((Real.pi : ℂ) * w / (h : ℂ))) ζ :=
  Complex.analyticAt_sin.comp
    ((analyticAt_const.mul analyticAt_id).div analyticAt_const (Complex.ofReal_ne_zero.mpr hh.ne'))

private lemma sincKer_residue_x {f : ℂ → ℂ} {d h x : ℝ}
    (hf : DifferentiableOn ℂ f {ζ : ℂ | |ζ.im| < d}) (hd0 : 0 < d) (hh : 0 < h)
    (hsin_x_ne : Complex.sin ((Real.pi : ℂ) * (x : ℂ) / (h : ℂ)) ≠ 0) :
    MeromorphicAt (sincContourKer f h x) (x : ℂ) ∧
      TauCeti.Contour.residue (sincContourKer f h x) (x : ℂ) = f (x : ℂ) := by
  have hG_eq : sincContourKer f h x = fun ζ ↦
      (f ζ * Complex.sin ((Real.pi : ℂ) * (x : ℂ) / (h : ℂ)) /
        Complex.sin ((Real.pi : ℂ) * ζ / (h : ℂ))) / (ζ - (x : ℂ)) := by
    ext ζ; dsimp [sincContourKer]; rw [div_div, mul_comm (ζ - (x : ℂ))]
  have hg_ana : AnalyticAt ℂ
      (fun ζ ↦ f ζ * Complex.sin ((Real.pi : ℂ) * (x : ℂ) / (h : ℂ)) /
        Complex.sin ((Real.pi : ℂ) * ζ / (h : ℂ))) (x : ℂ) :=
    ((analyticAt_strip_mem hf (by simpa using hd0)).mul analyticAt_const).div
      (analyticAt_sin_pi_div h hh (x : ℂ)) hsin_x_ne
  have hh_ana : AnalyticAt ℂ (fun ζ : ℂ ↦ ζ - (x : ℂ)) (x : ℂ) :=
    analyticAt_id.sub analyticAt_const
  have hder : deriv (fun ζ : ℂ ↦ ζ - (x : ℂ)) (x : ℂ) = 1 :=
    ((hasDerivAt_id (x : ℂ)).sub_const (x : ℂ)).deriv
  rw [hG_eq]
  refine ⟨hg_ana.meromorphicAt.fun_div hh_ana.meromorphicAt, ?_⟩
  rw [TauCeti.Contour.residue_div_of_zero_deriv_ne_zero hg_ana hh_ana (sub_self _)
    (by rw [hder]; exact one_ne_zero), hder, div_one]
  field_simp [hsin_x_ne]

private lemma sincKer_residue_node {f : ℂ → ℂ} {d h x : ℝ}
    (hf : DifferentiableOn ℂ f {ζ : ℂ | |ζ.im| < d}) (hd0 : 0 < d) (hh : 0 < h)
    (hx : ∀ k : ℤ, x ≠ k * h) (k : ℤ) :
    MeromorphicAt (sincContourKer f h x) ((k * h : ℝ) : ℂ) ∧
      TauCeti.Contour.residue (sincContourKer f h x) ((k * h : ℝ) : ℂ) =
        -(f ((k * h : ℝ) : ℂ) * (sincSeries k h x : ℂ)) := by
  have hG_eq : sincContourKer f h x = fun ζ ↦
      (f ζ * Complex.sin ((Real.pi : ℂ) * (x : ℂ) / (h : ℂ)) / (ζ - (x : ℂ))) /
        Complex.sin ((Real.pi : ℂ) * ζ / (h : ℂ)) := by
    ext ζ; dsimp [sincContourKer]; rw [div_div]
  have hsx : ((k * h : ℝ) : ℂ) - (x : ℂ) ≠ 0 :=
    fun h0 ↦ hx k (Complex.ofReal_inj.mp (sub_eq_zero.mp h0)).symm
  have hg_ana : AnalyticAt ℂ
      (fun ζ ↦ f ζ * Complex.sin ((Real.pi : ℂ) * (x : ℂ) / (h : ℂ)) / (ζ - (x : ℂ)))
      ((k * h : ℝ) : ℂ) :=
    ((analyticAt_strip_mem hf (by simpa using hd0)).mul analyticAt_const).div
      (analyticAt_id.sub analyticAt_const) hsx
  have hh_ana := analyticAt_sin_pi_div h hh ((k * h : ℝ) : ℂ)
  rw [hG_eq]
  refine ⟨hg_ana.meromorphicAt.fun_div hh_ana.meromorphicAt, ?_⟩
  have harg_k : (Real.pi : ℂ) * ((k * h : ℝ) : ℂ) / (h : ℂ) = (k : ℂ) * (Real.pi : ℂ) := by
    push_cast; field_simp [Complex.ofReal_ne_zero.mpr hh.ne']
  have hh0 : Complex.sin ((Real.pi : ℂ) * ((k * h : ℝ) : ℂ) / (h : ℂ)) = 0 := by
    rw [harg_k]; exact_mod_cast Real.sin_int_mul_pi k
  have hlin : HasDerivAt (fun ζ : ℂ ↦ (Real.pi : ℂ) * ζ / (h : ℂ))
      ((Real.pi : ℂ) / (h : ℂ)) ((k * h : ℝ) : ℂ) := by
    convert (hasDerivAt_id ((k * h : ℝ) : ℂ)).const_mul ((Real.pi : ℂ) / (h : ℂ)) using 1
    · ext ζ; dsimp; ring
    · ring
  have hhd : HasDerivAt (fun ζ : ℂ ↦ Complex.sin ((Real.pi : ℂ) * ζ / (h : ℂ)))
      (Complex.cos ((Real.pi : ℂ) * ((k * h : ℝ) : ℂ) / (h : ℂ)) * ((Real.pi : ℂ) / (h : ℂ)))
      ((k * h : ℝ) : ℂ) := (Complex.hasDerivAt_sin _).comp _ hlin
  set c : ℂ := Complex.cos ((Real.pi : ℂ) * ((k * h : ℝ) : ℂ) / (h : ℂ))
  have hcos_ne : c ≠ 0 := by
    dsimp [c]
    rw [harg_k, ← Complex.ofReal_intCast, ← Complex.ofReal_mul, ← Complex.ofReal_cos]
    intro h0; have hc0 := Complex.ofReal_eq_zero.mp h0
    have h1 := Real.abs_cos_int_mul_pi k; rw [hc0, abs_zero] at h1; norm_num at h1
  have hder_ne : deriv (fun ζ : ℂ ↦ Complex.sin ((Real.pi : ℂ) * ζ / (h : ℂ)))
      ((k * h : ℝ) : ℂ) ≠ 0 := by
    rw [hhd.deriv]
    exact mul_ne_zero hcos_ne (div_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
      (Complex.ofReal_ne_zero.mpr hh.ne'))
  rw [TauCeti.Contour.residue_div_of_zero_deriv_ne_zero hg_ana hh_ana hh0 hder_ne, hhd.deriv]
  have hsin_shift : Complex.sin ((Real.pi : ℂ) * (x : ℂ) / (h : ℂ)) =
      Complex.sin ((Real.pi * ((x - k * h) / h) : ℝ) : ℂ) * c := by
    have hsplit : (Real.pi : ℂ) * (x : ℂ) / (h : ℂ) =
        ((Real.pi * ((x - k * h) / h) : ℝ) : ℂ) +
          (Real.pi : ℂ) * ((k * h : ℝ) : ℂ) / (h : ℂ) := by
      push_cast; field_simp [Complex.ofReal_ne_zero.mpr hh.ne']; ring
    rw [hsplit, Complex.sin_add, hh0, mul_zero, add_zero]
  rw [sincSeries_def, normSinc_of_ne_zero (div_ne_zero (sub_ne_zero.mpr (hx k)) hh.ne'),
    Complex.ofReal_div, Complex.ofReal_sin, hsin_shift]
  have hpi_c : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hh_c : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  have hxkh_c : (x : ℂ) - (k : ℂ) * (h : ℂ) ≠ 0 :=
    fun h0 ↦ hx k (Complex.ofReal_inj.mp (by push_cast; linear_combination h0))
  have hden_c : ((Real.pi * ((x - k * h) / h) : ℝ) : ℂ) =
      (Real.pi : ℂ) * (((x : ℂ) - (k : ℂ) * (h : ℂ)) / (h : ℂ)) := by push_cast; rfl
  rw [hden_c, show ((k * h : ℝ) : ℂ) - (x : ℂ) = -((x : ℂ) - (k : ℂ) * (h : ℂ)) by push_cast; ring,
    show ((k * h : ℝ) : ℂ) = (k : ℂ) * (h : ℂ) by push_cast; rfl]
  field_simp [hcos_ne, hpi_c, hh_c, hxkh_c]

private lemma sincKer_rect_eq {f : ℂ → ℂ} {d h x b : ℝ}
    (hf : DifferentiableOn ℂ f {ζ : ℂ | |ζ.im| < d}) (hh : 0 < h) (hx : ∀ k : ℤ, x ≠ k * h)
    (hb : b ∈ Set.Ioo 0 d) (hsin_x_ne : Complex.sin ((Real.pi : ℂ) * (x : ℂ) / (h : ℂ)) ≠ 0)
    {K : ℕ} (hXK : |x| < ((K : ℝ) + 1 / 2) * h) :
    let X := ((K : ℝ) + 1 / 2) * h
    f (x : ℂ) - ∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
        f ((k * h : ℝ) : ℂ) * (sincSeries k h x : ℂ) =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        ((∫ t in (-X)..X, sincContourKer f h x ((t : ℂ) + (-(b : ℂ) * Complex.I))) -
          (∫ t in (-X)..X, sincContourKer f h x ((t : ℂ) + (b : ℂ) * Complex.I)) +
          Complex.I * (∫ y in (-b)..b, sincContourKer f h x ((X : ℂ) + (y : ℂ) * Complex.I)) -
          Complex.I * (∫ y in (-b)..b,
            sincContourKer f h x (((-X : ℝ) : ℂ) + (y : ℂ) * Complex.I))) := by
  intro X
  have hX_pos : 0 < X := by dsimp [X]; positivity
  let zK : ℂ := -(X : ℂ) - (b : ℂ) * Complex.I
  let wK : ℂ := (X : ℂ) + (b : ℂ) * Complex.I
  let U : Set ℂ := {ζ : ℂ | |ζ.re| < ((K : ℝ) + 3 / 4) * h ∧ |ζ.im| < d}
  let S : Finset ℂ :=
    insert (x : ℂ) ((Finset.Icc (-(K : ℤ)) (K : ℤ)).image (fun k : ℤ ↦ ((k * h : ℝ) : ℂ)))
  have hU_open : IsOpen U :=
    (isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const).inter
      (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const)
  have hRect_sub : Complex.Rectangle zK wK ⊆ U := fun ζ hζ ↦
    ⟨(abs_le.mpr (by simpa [zK, wK, Set.uIcc_of_le (by linarith : -X ≤ X)] using hζ.1)).trans_lt
        (by dsimp [X]; linarith),
      (abs_le.mpr (by
        simpa [zK, wK, Set.uIcc_of_le (by linarith [hb.1] : -b ≤ b)] using hζ.2)).trans_lt hb.2⟩
  have hsin_zero_mem : ∀ {ζ : ℂ}, ζ ∈ U → Complex.sin ((Real.pi : ℂ) * ζ / (h : ℂ)) = 0 →
      ζ ∈ (Finset.Icc (-(K : ℤ)) (K : ℤ)).image (fun k : ℤ ↦ ((k * h : ℝ) : ℂ)) := by
    intro ζ hζU hsin0; rw [Complex.sin_eq_zero_iff] at hsin0; obtain ⟨k, hk⟩ := hsin0
    have hζ_eq : ζ = ((k * h : ℝ) : ℂ) := by
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hh' : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
      push_cast; field_simp [hpi, hh'] at hk ⊢; rw [hk]
    have hre_lt : |(k : ℝ)| * h < ((K : ℝ) + 3 / 4) * h := by
      simpa [hζ_eq, abs_mul, abs_of_pos hh] using hζU.1
    have hk_abs : |(k : ℝ)| < (K : ℝ) + 3 / 4 := by
      simpa [mul_div_cancel_right₀ _ hh.ne'] using (lt_div_iff₀ hh).mpr hre_lt
    have hnat : k.natAbs < K + 1 := by
      have hreal : (k.natAbs : ℝ) < (K : ℝ) + 1 := by
        have hcast : |(k : ℝ)| = (k.natAbs : ℝ) := by simp [← Int.cast_abs]
        linarith
      exact_mod_cast hreal
    exact Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr (by omega), hζ_eq.symm⟩
  have hG_diff : DifferentiableOn ℂ (sincContourKer f h x) (U \ (S : Set ℂ)) := fun ζ hζ ↦ by
    have hζ_ne_x : ζ - (x : ℂ) ≠ 0 := sub_ne_zero.mpr fun heq ↦ hζ.2 (by simp [S, heq])
    have hζ_sin_ne : Complex.sin ((Real.pi : ℂ) * ζ / (h : ℂ)) ≠ 0 :=
      fun h0 ↦ hζ.2 (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (hsin_zero_mem hζ.1 h0)))
    have hF_diff := hf.differentiableAt
      ((isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const).mem_nhds hζ.1.2)
    exact ((hF_diff.mul (differentiableAt_const _)).div
      ((differentiableAt_id.sub (differentiableAt_const _)).mul
        (analyticAt_sin_pi_div h hh ζ).differentiableAt)
      (mul_ne_zero hζ_ne_x hζ_sin_ne)).differentiableWithinAt
  have hG_mero : ∀ s ∈ S, s ∈ U → MeromorphicAt (sincContourKer f h x) s := fun s hs _ ↦ by
    rcases Finset.mem_insert.mp hs with rfl | hs_img
    · exact (sincKer_residue_x hf (hb.1.trans hb.2) hh hsin_x_ne).1
    · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hs_img
      exact (sincKer_residue_node hf (hb.1.trans hb.2) hh hx k).1
  have hS_interior : ∀ s ∈ S, s ∈ Set.Ioo zK.re wK.re ×ℂ Set.Ioo zK.im wK.im := fun s hs ↦ by
    have hzre : zK.re = -X := by simp [zK]
    have hwre : wK.re = X := by simp [wK]
    have hzim : zK.im = -b := by simp [zK]
    have hwim : wK.im = b := by simp [wK]
    rw [Complex.mem_reProdIm, hzre, hwre, hzim, hwim]
    dsimp [X] at *
    rcases Finset.mem_insert.mp hs with rfl | hs_img
    · exact ⟨⟨by simpa using (abs_lt.mp hXK).1, by simpa using (abs_lt.mp hXK).2⟩,
        ⟨by simpa using neg_lt_zero.mpr hb.1, by simpa using hb.1⟩⟩
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hs_img
      have hk_nat : (k.natAbs : ℝ) ≤ K := by
        obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk; exact_mod_cast (by omega : k.natAbs ≤ K)
      have hkh_abs : |(k : ℝ) * h| < ((K : ℝ) + 1 / 2) * h := by
        rw [abs_mul, abs_of_pos hh]
        have hkab : |(k : ℝ)| ≤ K := by simpa [← Int.cast_abs] using hk_nat
        nlinarith
      exact ⟨⟨by simpa using (abs_lt.mp hkh_abs).1, by simpa using (abs_lt.mp hkh_abs).2⟩,
        ⟨by simpa using neg_lt_zero.mpr hb.1, by simpa using hb.1⟩⟩
  have hoff :
      ∀ t ∈ Set.uIcc (0 : ℝ) 4, Complex.rectBoundary zK wK t ∉ (S : Set ℂ) := fun t _ hmem ↦ by
    have hint : Complex.rectBoundary zK wK t ∈ interior (Complex.Rectangle zK wK) := by
      rw [Complex.interior_rectangle (by simp [zK, wK]; linarith)
        (by simp [zK, wK]; linarith [hb.1])]
      exact hS_interior _ hmem
    exact disjoint_left.1 disjoint_interior_frontier hint (Complex.rectBoundary_mem_frontier t)
  have hres_thm := TauCeti.Contour.classicalResidueTheorem_nullHomologous hU_open hG_diff hG_mero
    (Complex.isPiecewiseC1On_rectBoundary zK wK)
    (fun t _ ↦ hRect_sub (Complex.rectBoundary_mem_rectangle t)) (by simp) hoff
    (TauCeti.Contour.isNullHomologous_rectBoundary hRect_sub)
  have hx_not_img : (x : ℂ) ∉
      (Finset.Icc (-(K : ℤ)) (K : ℤ)).image (fun k : ℤ ↦ ((k * h : ℝ) : ℂ)) := by
    intro hmem
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hmem
    exact hx k (Complex.ofReal_inj.mp hk).symm
  have hinj : Function.Injective (fun k : ℤ ↦ ((k * h : ℝ) : ℂ)) := fun _ _ heq ↦ by
    exact_mod_cast mul_right_cancel₀ hh.ne' (Complex.ofReal_inj.mp heq)
  have hsum_eval :
      (∑ s ∈ S, TauCeti.Contour.windingNumber (Complex.rectBoundary zK wK) 0 4 s *
          TauCeti.Contour.residue (sincContourKer f h x) s) =
        f (x : ℂ) - ∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
          f ((k * h : ℝ) : ℂ) * (sincSeries k h x : ℂ) := by
    have hwn : ∀ s ∈ S, TauCeti.Contour.windingNumber (Complex.rectBoundary zK wK) 0 4 s *
        TauCeti.Contour.residue (sincContourKer f h x) s =
        TauCeti.Contour.residue (sincContourKer f h x) s := fun s hs ↦ by
      rw [TauCeti.Contour.windingNumber_rectBoundary_eq_one (hS_interior s hs), one_mul]
    rw [Finset.sum_congr rfl hwn, Finset.sum_insert hx_not_img,
      Finset.sum_image (fun _ _ _ _ heq ↦ hinj heq),
      (sincKer_residue_x hf (hb.1.trans hb.2) hh hsin_x_ne).2]
    simp_rw [(sincKer_residue_node hf (hb.1.trans hb.2) hh hx _).2,
      Finset.sum_neg_distrib, sub_eq_add_neg]
  have hrect_split := Complex.integral_rectBoundary (z := zK) (w := wK)
    (f := sincContourKer f h x) (hG_diff.continuousOn.mono fun ζ hζ ↦
      ⟨hRect_sub ((Complex.isClosed_rectangle _ _).frontier_subset hζ), fun hS ↦ by
        have := hS_interior ζ (Finset.mem_coe.mp hS)
        rw [← Complex.interior_rectangle (by simp [zK, wK]; linarith)
          (by simp [zK, wK]; linarith [hb.1])] at this
        exact disjoint_left.1 disjoint_interior_frontier this hζ⟩)
  have hzre : zK.re = -X := by simp [zK]
  have hwre : wK.re = X := by simp [wK]
  have hzim : zK.im = -b := by simp [zK]
  have hwim : wK.im = b := by simp [wK]
  rw [hres_thm, hsum_eval, hzre, hwre, hzim, hwim] at hrect_split
  have hrect_clean :
      (2 * (Real.pi : ℂ) * Complex.I) *
          (f (x : ℂ) - ∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
            f ((k * h : ℝ) : ℂ) * (sincSeries k h x : ℂ)) =
        (∫ t in (-X)..X, sincContourKer f h x ((t : ℂ) + (-(b : ℂ) * Complex.I))) -
          (∫ t in (-X)..X, sincContourKer f h x ((t : ℂ) + (b : ℂ) * Complex.I)) +
          Complex.I * (∫ y in (-b)..b, sincContourKer f h x ((X : ℂ) + (y : ℂ) * Complex.I)) -
          Complex.I * (∫ y in (-b)..b,
            sincContourKer f h x (((-X : ℝ) : ℂ) + (y : ℂ) * Complex.I)) := by
    simpa [sub_eq_add_neg, neg_mul, smul_eq_mul, Complex.ofReal_mul] using hrect_split
  rw [← hrect_clean, inv_mul_cancel_left₀ Complex.two_pi_I_ne_zero]

private lemma sincKer_horiz_bound {f : ℂ → ℂ} {d M h x b sgn : ℝ}
    (hf : IsStripHardyOne f d)
    (hM : ∀ y ∈ Set.Ioo (-d) d, ∫ t : ℝ, ‖f ((t : ℂ) + (y : ℂ) * I)‖ ≤ M)
    (hh : 0 < h) (hb : b ∈ Set.Ioo 0 d) (hsgn : |sgn| = 1) :
    Integrable
        (fun t : ℝ ↦ sincContourKer f h x ((t : ℂ) + ((sgn * b : ℝ) : ℂ) * Complex.I)) ∧
      ∫ t : ℝ, ‖sincContourKer f h x ((t : ℂ) + ((sgn * b : ℝ) : ℂ) * Complex.I)‖ ≤
        M / (b * Real.sinh (Real.pi * b / h)) := by
  have hb_pos : 0 < b := hb.1
  have hb_abs : |b| = b := abs_of_pos hb_pos
  have hsb_abs : |sgn * b| = b := by rw [abs_mul, hsgn, one_mul, hb_abs]
  have hsb_lt : |sgn * b| < d := hsb_abs.symm ▸ hb.2
  have hsb_Ioo : sgn * b ∈ Set.Ioo (-d) d := abs_lt.mp hsb_lt
  have hsinh_pos : 0 < Real.sinh (Real.pi * b / h) := Real.sinh_pos_iff.mpr (by positivity)
  have hintF := hf.integrable_horiz hsb_Ioo
  have hcontG : Continuous
      (fun t : ℝ ↦ sincContourKer f h x ((t : ℂ) + ((sgn * b : ℝ) : ℂ) * Complex.I)) := by
    refine Continuous.div (Continuous.mul
        (hf.continuousOn_strip.comp_continuous (by fun_prop) fun t ↦ by simpa using hsb_lt)
        continuous_const)
      (Continuous.mul (by fun_prop) (Complex.continuous_sin.comp (by fun_prop))) fun t ↦ ?_
    have hne1 : ((t : ℂ) + ((sgn * b : ℝ) : ℂ) * Complex.I) - (x : ℂ) ≠ 0 := by
      intro h0; have him := congrArg Complex.im h0
      simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
        Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero, zero_add, sub_zero] at him
      rcases mul_eq_zero.mp him with hs0 | hb_zero
      · simp [hs0] at hsgn
      · exact hb.1.ne' hb_zero
    have hne2 : Complex.sin ((Real.pi : ℂ) * ((t : ℂ) + ((sgn * b : ℝ) : ℂ) * Complex.I) /
        (h : ℂ)) ≠ 0 := by
      intro h0
      have hlb := sinh_pi_div_le_norm_sin_c t (sgn * b) h hh
      rw [h0, norm_zero, hsb_abs] at hlb
      linarith
    exact mul_ne_zero hne1 hne2
  have hpt_G : ∀ t : ℝ,
      ‖sincContourKer f h x ((t : ℂ) + ((sgn * b : ℝ) : ℂ) * Complex.I)‖ ≤
        (b * Real.sinh (Real.pi * b / h))⁻¹ *
          ‖f ((t : ℂ) + ((sgn * b : ℝ) : ℂ) * Complex.I)‖ := fun t ↦ by
    dsimp [sincContourKer]; rw [norm_div, norm_mul, norm_mul]
    have hsub_ge : b ≤ ‖((t : ℂ) + ((sgn * b : ℝ) : ℂ) * Complex.I) - (x : ℂ)‖ := by
      simpa [hsb_abs] using
        Complex.abs_im_le_norm (((t : ℂ) + ((sgn * b : ℝ) : ℂ) * Complex.I) - (x : ℂ))
    have hsin_ge : Real.sinh (Real.pi * b / h) ≤
        ‖Complex.sin ((Real.pi : ℂ) * ((t : ℂ) + ((sgn * b : ℝ) : ℂ) * Complex.I) /
          (h : ℂ))‖ := by
      simpa [hsb_abs] using sinh_pi_div_le_norm_sin_c t (sgn * b) h hh
    have hnum_le := mul_le_of_le_one_right
      (norm_nonneg (f ((t : ℂ) + ((sgn * b : ℝ) : ℂ) * Complex.I)))
      (norm_sin_pi_div_le_one x h)
    have hden_ge := mul_le_mul hsub_ge hsin_ge hsinh_pos.le (norm_nonneg _)
    exact (div_le_div₀ (norm_nonneg _) hnum_le (mul_pos hb.1 hsinh_pos) hden_ge).trans_eq
      (div_eq_inv_mul _ _)
  have hintG := (hintF.norm.const_mul (b * Real.sinh (Real.pi * b / h))⁻¹).mono'
    hcontG.aestronglyMeasurable (ae_of_all _ hpt_G)
  refine ⟨hintG, ?_⟩
  have hmono := integral_mono hintG.norm
    (hintF.norm.const_mul (b * Real.sinh (Real.pi * b / h))⁻¹) hpt_G
  rw [integral_const_mul] at hmono
  exact hmono.trans ((mul_le_mul_of_nonneg_left (hM (sgn * b) hsb_Ioo)
    (inv_nonneg.mpr (mul_pos hb.1 hsinh_pos).le)).trans_eq (inv_mul_eq_div _ _))

private lemma sincKer_vert_tendsto_zero {f : ℂ → ℂ} {d h x b : ℝ}
    (hf : IsStripHardyOne f d) (hh : 0 < h) (hb : b ∈ Set.Ioo 0 d)
    {sgn : ℝ} (hsgn : |sgn| = 1) :
    Tendsto (fun K : ℕ ↦
        ∫ y in (-b)..b, sincContourKer f h x (((sgn * (((K : ℝ) + 1 / 2) * h) : ℝ) : ℂ) +
          (y : ℂ) * Complex.I)) atTop (𝓝 0) := by
  let X : ℕ → ℝ := fun K ↦ ((K : ℝ) + 1 / 2) * h
  have hb_pos : 0 < b := hb.1
  have hd0 : 0 < d := hb_pos.trans hb.2
  have hX_top : Tendsto X atTop atTop :=
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_mul_const hh
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ : ℝ := ε / (4 * b + 1)
  have hδ_pos : 0 < δ := by positivity
  obtain ⟨R, hR⟩ := hf.tendsto_horiz hd0 b hb δ hδ_pos
  have hR_event : ∀ᶠ K : ℕ in atTop, max |x| R + 1 ≤ X K :=
    hX_top (Filter.Ici_mem_atTop (max |x| R + 1))
  obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp hR_event
  refine ⟨K₀, fun K hK ↦ ?_⟩
  have hXK_big : max |x| R + 1 ≤ X K := hK₀ K hK
  have hXK : |x| < X K := by linarith [le_max_left |x| R]
  have hRXK : R ≤ |sgn * X K| := by
    rw [abs_mul, hsgn, one_mul, abs_of_pos (by dsimp [X]; positivity)]
    linarith [le_max_right |x| R]
  have hside : ∀ y ∈ Set.uIoc (-b) b,
      ‖sincContourKer f h x (((sgn * X K : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖ ≤ δ / (X K - |x|) := by
    intro y hy
    rw [Set.uIoc_of_le (by linarith [hb.1])] at hy
    have hF_le := hR (sgn * X K) hRXK y ⟨hy.1.le, hy.2⟩
    have hsub_ge : X K - |x| ≤ ‖((sgn * X K : ℝ) : ℂ) + (y : ℂ) * Complex.I - (x : ℂ)‖ := by
      have hre := Complex.abs_re_le_norm (((sgn * X K : ℝ) : ℂ) + (y : ℂ) * Complex.I - (x : ℂ))
      rw [show (((sgn * X K : ℝ) : ℂ) + (y : ℂ) * Complex.I - (x : ℂ)).re = sgn * X K - x by
        simp] at hre
      have htri := abs_sub_abs_le_abs_sub (sgn * X K) x
      rw [abs_mul, hsgn, one_mul, abs_of_pos (by dsimp [X]; positivity)] at htri
      exact htri.trans hre
    have hsin_ge : 1 ≤ ‖Complex.sin ((Real.pi : ℂ) *
        (((sgn * X K : ℝ) : ℂ) + (y : ℂ) * Complex.I) / (h : ℂ))‖ := by
      refine one_le_norm_sin_of_abs_sin_re _ ?_
      have hre_eq : ((Real.pi : ℂ) * (((sgn * X K : ℝ) : ℂ) + (y : ℂ) * Complex.I) / (h : ℂ)).re =
          sgn * (Real.pi * ((K : ℝ) + 1 / 2)) := by
        have hce : (Real.pi : ℂ) * (((sgn * X K : ℝ) : ℂ) + (y : ℂ) * Complex.I) / (h : ℂ) =
            ((sgn * (Real.pi * ((K : ℝ) + 1 / 2)) : ℝ) : ℂ) +
              ((Real.pi * y / h : ℝ) : ℂ) * Complex.I := by
          dsimp [X]; push_cast; field_simp [Complex.ofReal_ne_zero.mpr hh.ne']
        rw [hce]
        simp
      have hsin_sgn : |Real.sin (sgn * (Real.pi * ((K : ℝ) + 1 / 2)))| =
          |Real.sin (Real.pi * ((K : ℝ) + 1 / 2))| := by
        rcases abs_eq (by positivity : (0 : ℝ) ≤ 1) |>.mp hsgn with rfl | rfl <;> simp
      rw [hre_eq, hsin_sgn, mul_add, mul_one_div, mul_comm Real.pi (K : ℝ),
        Real.sin_add_pi_div_two]
      simpa using Real.abs_cos_int_mul_pi K
    dsimp [sincContourKer]; rw [norm_div, norm_mul, norm_mul]
    exact div_le_div₀ hδ_pos.le ((mul_le_of_le_one_right (norm_nonneg _)
      (norm_sin_pi_div_le_one x h)).trans hF_le) (sub_pos.mpr hXK)
      ((le_mul_of_one_le_right (sub_pos.mpr hXK).le hsin_ge).trans
        (mul_le_mul_of_nonneg_right hsub_ge (norm_nonneg _)))
  rw [dist_zero_right]
  have hint_le := (intervalIntegral.norm_integral_le_of_norm_le_const hside).trans_eq
    (by rw [show |b - -b| = 2 * b by rw [sub_neg_eq_add, abs_of_pos (by linarith [hb.1])]; ring])
  have h1_le : 1 ≤ X K - |x| := by linarith [le_max_left |x| R]
  calc ‖∫ y in (-b)..b, sincContourKer f h x (((sgn * X K : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖
      ≤ δ / (X K - |x|) * (2 * b) := hint_le
    _ ≤ δ / 1 * (2 * b) := by gcongr
    _ = (2 * b) / (4 * b + 1) * ε := by dsimp [δ]; ring
    _ < 1 * ε := by
        gcongr
        rw [div_lt_one (by positivity)]
        linarith [hb.1]
    _ = ε := one_mul ε

private lemma inv_two_sinh_eq_exp (u : ℝ) :
    (2 * Real.sinh u)⁻¹ = Real.exp (-u) / (1 - Real.exp (-2 * u)) := by
  have hsinh_exp : 2 * Real.sinh u = Real.exp u * (1 - Real.exp (-2 * u)) := by
    rw [Real.sinh_eq]
    have h1 : Real.exp u * Real.exp (-2 * u) = Real.exp (-u) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [show 2 * ((Real.exp u - Real.exp (-u)) / 2) = Real.exp u - Real.exp (-u) by ring,
      mul_sub, mul_one, h1]
  rw [hsinh_exp, Real.exp_neg, div_eq_mul_inv, mul_inv, mul_comm (Real.exp u)⁻¹]

private lemma norm_sub_sincInfC_le_of_mem_Ioo {f : ℂ → ℂ} {d M α β h x b : ℝ}
    (hα : 0 ≤ α) (hβ : 0 < β) (hf : IsStripHardyOne f d)
    (hM : ∀ y ∈ Set.Ioo (-d) d, ∫ t : ℝ, ‖f ((t : ℂ) + (y : ℂ) * I)‖ ≤ M)
    (hfexp : ∀ x : ℝ, ‖f (x : ℂ)‖ ≤ α * Real.exp (-β * |x|))
    (hh : 0 < h) (hx : ∀ k : ℤ, x ≠ k * h) (hb : b ∈ Set.Ioo 0 d) :
    ‖f (x : ℂ) - sincInfC f h x‖ ≤
      (2 * M / (Real.pi * b * (1 - Real.exp (-2 * Real.pi * b / h)))) *
        Real.exp (-Real.pi * b / h) := by
  have hb_pos : 0 < b := hb.1
  have hsinh_pos : 0 < Real.sinh (Real.pi * b / h) := Real.sinh_pos_iff.mpr (by positivity)
  have hsin_x_ne : Complex.sin ((Real.pi : ℂ) * (x : ℂ) / (h : ℂ)) ≠ 0 := by
    intro h0; rw [Complex.sin_eq_zero_iff] at h0; obtain ⟨k, hk⟩ := h0
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hh' : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
    have hceq : (x : ℂ) = ((k * h : ℝ) : ℂ) := by
      push_cast; field_simp [hpi, hh'] at hk ⊢; rw [hk]
    exact hx k (Complex.ofReal_inj.mp hceq)
  obtain ⟨hint_bot, hL1_bot⟩ := sincKer_horiz_bound (x := x) hf hM hh hb (sgn := -1) (by norm_num)
  obtain ⟨hint_top, hL1_top⟩ := sincKer_horiz_bound (x := x) hf hM hh hb (sgn := 1) (by norm_num)
  simp only [neg_one_mul, one_mul, Complex.ofReal_neg] at hint_bot hL1_bot hint_top hL1_top
  let X : ℕ → ℝ := fun K ↦ ((K : ℝ) + 1 / 2) * h
  have hX_top : Tendsto X atTop atTop :=
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_mul_const hh
  have hrect_id : ∀ᶠ K : ℕ in atTop,
      f (x : ℂ) - ∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
          f ((k * h : ℝ) : ℂ) * (sincSeries k h x : ℂ) =
        (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          ((∫ t in (-X K)..(X K), sincContourKer f h x ((t : ℂ) + (-(b : ℂ) * Complex.I))) -
            (∫ t in (-X K)..(X K), sincContourKer f h x ((t : ℂ) + (b : ℂ) * Complex.I)) +
            Complex.I * (∫ y in (-b)..b, sincContourKer f h x ((X K : ℂ) + (y : ℂ) * Complex.I)) -
            Complex.I * (∫ y in (-b)..b,
              sincContourKer f h x (((-X K : ℝ) : ℂ) + (y : ℂ) * Complex.I))) := by
    filter_upwards [hX_top (Filter.Ioi_mem_atTop |x|)] with K hXK
    exact sincKer_rect_eq hf.differentiableOn hh hx hb hsin_x_ne hXK
  have hvert_p := sincKer_vert_tendsto_zero (x := x) hf hh hb (sgn := 1) (by norm_num)
  have hvert_m := sincKer_vert_tendsto_zero (x := x) hf hh hb (sgn := -1) (by norm_num)
  have hlim_rhs :
      Tendsto (fun K : ℕ ↦ (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          ((∫ t in (-X K)..(X K), sincContourKer f h x ((t : ℂ) + (-(b : ℂ) * Complex.I))) -
            (∫ t in (-X K)..(X K), sincContourKer f h x ((t : ℂ) + (b : ℂ) * Complex.I)) +
            Complex.I * (∫ y in (-b)..b, sincContourKer f h x ((X K : ℂ) + (y : ℂ) * Complex.I)) -
            Complex.I * (∫ y in (-b)..b,
              sincContourKer f h x (((-X K : ℝ) : ℂ) + (y : ℂ) * Complex.I))))
        atTop (𝓝 ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          ((∫ t : ℝ, sincContourKer f h x ((t : ℂ) + (-(b : ℂ) * Complex.I))) -
            ∫ t : ℝ, sincContourKer f h x ((t : ℂ) + (b : ℂ) * Complex.I)))) := by
    have hbot_eq : (fun t : ℝ ↦ sincContourKer f h x ((t : ℂ) + (-(b : ℂ) * Complex.I))) =
        fun t : ℝ ↦ sincContourKer f h x ((t : ℂ) + (-(b : ℝ) : ℂ) * Complex.I) := by
      ext t; simp [neg_mul]
    rw [hbot_eq]
    have h3 : Tendsto (fun K : ℕ ↦ Complex.I * ∫ y in (-b)..b,
        sincContourKer f h x ((X K : ℂ) + (y : ℂ) * Complex.I)) atTop (𝓝 0) := by
      simpa [X, mul_zero] using (tendsto_const_nhds (x := Complex.I)).mul hvert_p
    have h4 : Tendsto (fun K : ℕ ↦ Complex.I * ∫ y in (-b)..b,
        sincContourKer f h x (((-X K : ℝ) : ℂ) + (y : ℂ) * Complex.I)) atTop (𝓝 0) := by
      simpa [X, mul_zero] using (tendsto_const_nhds (x := Complex.I)).mul hvert_m
    simpa [add_zero, sub_zero] using (((intervalIntegral_tendsto_integral hint_bot
        (tendsto_neg_atTop_atBot.comp hX_top) hX_top).sub
      (intervalIntegral_tendsto_integral hint_top
        (tendsto_neg_atTop_atBot.comp hX_top) hX_top)).add h3 |>.sub h4).const_mul
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹
  have heq_lim := tendsto_nhds_unique ((tendsto_const_nhds.sub (tendsto_sum_symmIcc
    (summable_sincInfC_of_expDecay hα hβ hh hfexp x))).congr' hrect_id) hlim_rhs
  have hnorm_2piI : ‖2 * (Real.pi : ℂ) * Complex.I‖ = 2 * Real.pi := by
    rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
  rw [sincInfC_def, heq_lim, norm_mul, norm_inv, hnorm_2piI]
  have hnorm_diff : ‖(∫ t : ℝ, sincContourKer f h x ((t : ℂ) + (-(b : ℂ) * Complex.I))) -
        ∫ t : ℝ, sincContourKer f h x ((t : ℂ) + (b : ℂ) * Complex.I)‖ ≤
      (∫ t : ℝ, ‖sincContourKer f h x ((t : ℂ) + (-(b : ℝ) : ℂ) * Complex.I)‖) +
        ∫ t : ℝ, ‖sincContourKer f h x ((t : ℂ) + (b : ℂ) * Complex.I)‖ := by
    simpa [neg_mul] using (norm_sub_le _ _).trans (add_le_add (norm_integral_le_integral_norm _)
      (norm_integral_le_integral_norm _))
  have hkey := inv_two_sinh_eq_exp (Real.pi * b / h)
  rw [show -(Real.pi * b / h) = -Real.pi * b / h by ring,
    show -2 * (Real.pi * b / h) = -2 * Real.pi * b / h by ring] at hkey
  have hexp_ne : 1 - Real.exp (-2 * Real.pi * b / h) ≠ 0 :=
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by
      rw [show -2 * Real.pi * b / h = -(2 * Real.pi * b / h) by ring]
      exact neg_lt_zero.mpr (by positivity)))).ne'
  calc (2 * Real.pi)⁻¹ * ‖(∫ t : ℝ, sincContourKer f h x ((t : ℂ) + (-(b : ℂ) * Complex.I))) -
          ∫ t : ℝ, sincContourKer f h x ((t : ℂ) + (b : ℂ) * Complex.I)‖
      ≤ (2 * Real.pi)⁻¹ * ((M / (b * Real.sinh (Real.pi * b / h))) +
          (M / (b * Real.sinh (Real.pi * b / h)))) :=
        mul_le_mul_of_nonneg_left (hnorm_diff.trans (add_le_add hL1_bot hL1_top)) (by positivity)
    _ = (2 * M / (Real.pi * b)) * (2 * Real.sinh (Real.pi * b / h))⁻¹ := by
        field_simp [Real.pi_ne_zero, hb.1.ne', hsinh_pos.ne']
        ring
    _ = (2 * M / (Real.pi * b * (1 - Real.exp (-2 * Real.pi * b / h)))) *
          Real.exp (-Real.pi * b / h) := by
        rw [hkey]
        field_simp [Real.pi_ne_zero, hb.1.ne', hexp_ne]

/-- **Infinite Sinc discretization error bound** (Stenger, Theorem 3.1.3): for `f ∈ H^1(𝒟_d)`
(`0 < d`) with uniform horizontal $L^1(\mathbb{R})$ slice bound `M ≥ 0` and exponential decay
on `ℝ`,
$$\left|f(x) - \sum_{j \in \mathbb{Z}} f(j h)\,S(j, h)(x)\right|
\le \frac{2 M}{\pi d (1 - \mathrm{e}^{-2\pi d / h})}\,\mathrm{e}^{-\pi d / h}$$
for every step size `h > 0` and every `x : ℝ`. -/
theorem norm_sub_sincInfC_le {f : ℂ → ℂ} {d M α β : ℝ}
    (hd : 0 < d) (hM0 : 0 ≤ M) (hα : 0 ≤ α) (hβ : 0 < β)
    (hf : IsStripHardyOne f d)
    (hM : ∀ y ∈ Set.Ioo (-d) d, ∫ t : ℝ, ‖f ((t : ℂ) + (y : ℂ) * I)‖ ≤ M)
    (hfexp : ∀ x : ℝ, ‖f (x : ℂ)‖ ≤ α * Real.exp (-β * |x|))
    {h : ℝ} (hh : 0 < h) (x : ℝ) :
    ‖f (x : ℂ) - sincInfC f h x‖ ≤
      (2 * M / (Real.pi * d * (1 - Real.exp (-2 * Real.pi * d / h)))) *
        Real.exp (-Real.pi * d / h) := by
  have hexp_pos : 0 < 1 - Real.exp (-2 * Real.pi * d / h) := sub_pos.mpr
    (Real.exp_lt_one_iff.mpr (by
      rw [show -2 * Real.pi * d / h = -(2 * Real.pi * d / h) by ring]
      exact neg_lt_zero.mpr (by positivity)))
  by_cases hx : ∃ k : ℤ, x = k * h
  · obtain ⟨k, rfl⟩ := hx
    rw [sincInfC_intCast_mul hh.ne' k, sub_self, norm_zero]
    positivity
  · push Not at hx
    let B : ℝ → ℝ := fun b ↦
      (2 * M / (Real.pi * b * (1 - Real.exp (-2 * Real.pi * b / h)))) *
        Real.exp (-Real.pi * b / h)
    have hcont_B : ContinuousAt B d := by
      refine ContinuousAt.mul (ContinuousAt.div continuousAt_const ?_ (by positivity)) (by fun_prop)
      exact (continuous_const.mul continuous_id).continuousAt.mul
        (ContinuousAt.sub continuousAt_const (Real.continuous_exp.continuousAt.comp (by fun_prop)))
    exact ge_of_tendsto hcont_B.continuousWithinAt
      (Filter.eventually_of_mem (Ioo_mem_nhdsLT hd) fun b hb ↦
        norm_sub_sincInfC_le_of_mem_Ioo hα hβ hf hM hfexp hh hx hb)

end Approximation

end
