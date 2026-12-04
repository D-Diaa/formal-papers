/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.NumberTheory.LSeries.RiemannZeta

import PaperLib.NumberTheory.LSeries.ZetaStripBounds
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaBounds
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaFourthMoment
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaGrowthBounds
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaSquareApprox
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Good Horizontal Contour Heights for the Riemann Zeta Function

This module proves unconditionally under standard Lean axioms the existence of good horizontal
contour heights `Tstar ∈ (U, 2 * U)` for the Riemann zeta function `riemannZeta`:

1. **Gaussian-smoothed Cauchy vertical-strip shifts** for `PaperLib.RiemannZeta.poleCanceledZeta`
   (`(s - 1) * ζ(s) / (s + 2)`), yielding uniform convolution bounds on `Re s ∈ [α + δ, 5 / 2]`
   in terms of the boundary line `Re s = α`.
2. **Dyadic averaging against Ingham's critical-line fourth moment**
   (`RiemannZeta.exists_integral_norm_riemannZeta_pow_four_le`) via the asymmetric functional
   equation across `Re s = 1 / 2 ± 1 / log U` and Fubini–Tonelli Gaussian truncation:
   - `PaperLib.RiemannZeta.exists_good_horizontal_height_polylog`:
     `‖ζ(σ ± i Tstar)‖ ≤ C₀ * (Real.log U) ^ 6` uniformly for all `σ ≥ 1 / 2`.
   - `PaperLib.RiemannZeta.exists_good_horizontal_height_in_Ioo` (Ramachandra–Sankaranarayanan):
     `‖ζ(σ ± i Tstar)‖ ≤ Real.exp (C * (Real.log (Real.log U)) ^ 2)` for all `σ ≥ 1 / 2`.
   - `PaperLib.RiemannZeta.exists_good_horizontal_height_rpow`:
     `‖ζ(σ ± i Tstar)‖ ≤ M * Tstar ^ ε` for all `σ ≥ 1 / 2`.

## Main definitions

None.

## Main results

* `PaperLib.RiemannZeta.exists_good_horizontal_height_polylog`
* `PaperLib.RiemannZeta.exists_good_horizontal_height_in_Ioo`
* `PaperLib.RiemannZeta.exists_good_horizontal_height_rpow`

## References

* E. C. Titchmarsh, *The Theory of the Riemann Zeta-Function*, 2nd ed. (revised by
  D. R. Heath-Brown), Oxford University Press, Oxford, 1986.
* A. E. Ingham, *Mean-value theorems in the theory of the Riemann zeta-function*,
  Proc. London Math. Soc. (2) **27** (1928), 273–300, `doi:10.1112/plms/s2-27.1.273`.
* D. R. Heath-Brown, *The fourth power moment of the Riemann zeta function*,
  Proc. London Math. Soc. (3) **38** (1979), no. 3, 385–422, `doi:10.1112/plms/s3-38.3.385`.
* K. Ramachandra and A. Sankaranarayanan, *Notes on the Riemann zeta-function*,
  J. Indian Math. Soc. **57** (1991), 67–77.

## Tags

Riemann zeta function, horizontal contour heights, fourth moment, Cauchy integral,
Gaussian smoothing
-/

public section

open Complex Real Filter Set MeasureTheory
open scoped Topology ComplexConjugate

namespace PaperLib.RiemannZeta

open _root_.RiemannZeta

/-! ### Section 1: Cauchy residue shift and Gaussian vertical-strip convolution -/

/-- Residue-shift identity for `w ↦ H w / w` across `[a, b]` (`a < 0 < b`) under Gaussian
vertical decay. -/
private lemma vertical_shift_simple_pole_aux {H : ℂ → ℂ} {a b C B : ℝ}
    (ha : a < 0) (hb : 0 < b) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hdiff : DifferentiableOn ℂ H {w : ℂ | a - 1 / 8 < w.re ∧ w.re < b + 1 / 8})
    (hbound : ∀ x y : ℝ, a ≤ x → x ≤ b → 1 ≤ |y| →
      ‖H ((x : ℂ) + (y : ℂ) * I)‖ ≤ C * (1 + |y|) ^ B * Real.exp (-(y ^ 2))) :
    (1 / (2 * (π : ℂ))) *
        (∫ y : ℝ, H ((b : ℂ) + (y : ℂ) * I) / ((b : ℂ) + (y : ℂ) * I)) -
      (1 / (2 * (π : ℂ))) *
        (∫ y : ℝ, H ((a : ℂ) + (y : ℂ) * I) / ((a : ℂ) + (y : ℂ) * I)) =
      H 0 := by
  set F : ℂ → ℂ := fun w ↦ H w / w
  set U0 : Set ℂ := {w : ℂ | a - 1 / 8 < w.re ∧ w.re < b + 1 / 8}
  have hU0_open : IsOpen U0 :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  have h0U0 : (0 : ℂ) ∈ U0 := by
    simp only [U0, Set.mem_ofPred_eq, zero_re]
    exact ⟨by linarith, by linarith⟩
  set R : ℂ → ℂ := fun w ↦ if w = 0 then dslope H 0 0 else F w - H 0 * w⁻¹
  have hR_diff : DifferentiableOn ℂ R U0 := fun w hw ↦ by
    by_cases hw0 : w = 0
    · subst hw0
      have hd := ((Complex.differentiableOn_dslope (hU0_open.mem_nhds h0U0)).mpr
        hdiff).differentiableAt (hU0_open.mem_nhds h0U0)
      refine (hd.congr_of_eventuallyEq ?_).differentiableWithinAt
      filter_upwards [hU0_open.mem_nhds h0U0] with z _
      by_cases hz0 : z = 0
      · subst hz0; simp [R]
      · dsimp only [R, F]; simp only [hz0, ↓reduceIte]
        rw [dslope_of_ne _ hz0, slope_def_field, sub_zero]; field_simp [hz0]
    · have hopen : IsOpen (U0 ∩ ({0}ᶜ : Set ℂ)) :=
        hU0_open.inter isClosed_singleton.isOpen_compl
      have hmem : w ∈ U0 ∩ ({0}ᶜ : Set ℂ) := ⟨hw, hw0⟩
      have hHd : DifferentiableAt ℂ H w := (hdiff w hw).differentiableAt (hU0_open.mem_nhds hw)
      have hFd : DifferentiableAt ℂ F w := hHd.div differentiableAt_id hw0
      have hPd : DifferentiableAt ℂ (fun z : ℂ ↦ H 0 * z⁻¹) w :=
        (differentiableAt_const _).mul (differentiableAt_id.inv hw0)
      refine ((hFd.sub hPd).congr_of_eventuallyEq ?_).differentiableWithinAt
      filter_upwards [hopen.mem_nhds hmem] with z hz
      have hz0 : z ≠ 0 := hz.2
      dsimp only [R]; simp only [hz0, ↓reduceIte]; rfl
  have hrect_U : ∀ U : ℝ, 1 ≤ U → rectInt F a b (-U) U = 2 * (π : ℂ) * I * H 0 := fun U hU ↦ by
    have hsub : Set.Icc a b ×ℂ Set.Icc (-U) U ⊆ U0 := fun z hz ↦ by
      rcases Complex.mem_reProdIm.mp hz with ⟨hre, _⟩
      exact ⟨by linarith [hre.1], by linarith [hre.2]⟩
    have hcongr : rectInt F a b (-U) U =
        rectInt (fun z ↦ R z + H 0 * (z - 0)⁻¹) a b (-U) U := by
      refine rectInt_congr (fun x _ ↦ ?_) (fun x _ ↦ ?_) (fun y _ ↦ ?_) (fun y _ ↦ ?_)
      · have hne : (x : ℂ) + ((-U : ℝ) : ℂ) * I ≠ 0 := fun h ↦ by
          have := congrArg Complex.im h; simp at this; linarith
        dsimp only [R]; simp only [hne, ↓reduceIte, sub_zero]; ring
      · have hne : (x : ℂ) + (U : ℂ) * I ≠ 0 := fun h ↦ by
          have := congrArg Complex.im h; simp at this; linarith
        dsimp only [R]; simp only [hne, ↓reduceIte, sub_zero]; ring
      · have hne : (b : ℂ) + (y : ℂ) * I ≠ 0 := fun h ↦ by
          have := congrArg Complex.re h; simp at this; linarith
        dsimp only [R]; simp only [hne, ↓reduceIte, sub_zero]; ring
      · have hne : (a : ℂ) + (y : ℂ) * I ≠ 0 := fun h ↦ by
          have := congrArg Complex.re h; simp at this; linarith
        dsimp only [R]; simp only [hne, ↓reduceIte, sub_zero]; ring
    have hc_inv : ContinuousOn (fun z : ℂ ↦ H 0 * (z - 0)⁻¹)
        (Set.uIcc a b ×ℂ {-U, U} ∪ {a, b} ×ℂ Set.uIcc (-U) U) :=
      continuousOn_const.mul (continuousOn_rectEdges_inv_sub (p := (0 : ℂ)) (a := a) (b := b)
        (c := -U) (d := U) (by simp [ha.ne']) (by simp [hb.ne])
        (by intro h; simp at h; linarith) (by intro h; simp at h; linarith))
    have hR_cont : ContinuousOn R (Set.uIcc a b ×ℂ {-U, U} ∪ {a, b} ×ℂ Set.uIcc (-U) U) := by
      refine (hR_diff.continuousOn).mono fun z hz ↦ ?_
      rw [Set.uIcc_of_le (by linarith : a ≤ b), Set.uIcc_of_le (by linarith : -U ≤ U)] at hz
      rcases hz with h | h
      · have hre := (Complex.mem_reProdIm.mp h).1; exact ⟨by linarith [hre.1], by linarith [hre.2]⟩
      · have hre := (Complex.mem_reProdIm.mp h).1
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hre
        rcases hre with h1 | h1 <;> exact ⟨by linarith, by linarith⟩
    rw [hcongr, rectInt_add_continuous hR_cont hc_inv,
      rectInt_eq_zero_of_diff (by linarith) (by linarith) (hR_diff.mono hsub), zero_add,
      rectInt_const_mul, rectInt_inv_sub (by simp [ha]) (by simp [hb])
        (by simp; linarith) (by simp; linarith)]
    ring
  have hF_bd : ∀ x y : ℝ, a ≤ x → x ≤ b → 1 ≤ |y| →
      ‖F ((x : ℂ) + (y : ℂ) * I)‖ ≤ C * ((1 + |y|) ^ B * Real.exp (-(y ^ 2))) :=
    fun x y hxa hxb hy ↦ by
      dsimp only [F]; rw [norm_div]
      have hden : 1 ≤ ‖(x : ℂ) + (y : ℂ) * I‖ := by
        have := Complex.abs_im_le_norm ((x : ℂ) + (y : ℂ) * I)
        simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
          Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add] at this
        linarith
      calc ‖H ((x : ℂ) + (y : ℂ) * I)‖ / ‖(x : ℂ) + (y : ℂ) * I‖
          ≤ ‖H ((x : ℂ) + (y : ℂ) * I)‖ := div_le_self (norm_nonneg _) hden
        _ ≤ C * (1 + |y|) ^ B * Real.exp (-(y ^ 2)) := hbound x y hxa hxb hy
        _ = C * ((1 + |y|) ^ B * Real.exp (-(y ^ 2))) := by ring
  have hF_vert : ∀ x : ℝ, a ≤ x → x ≤ b → x ≠ 0 →
      Integrable (fun y : ℝ ↦ F ((x : ℂ) + (y : ℂ) * I)) := fun x hxa hxb hx0 ↦ by
    have hcont : Continuous (fun y : ℝ ↦ F ((x : ℂ) + (y : ℂ) * I)) :=
      continuous_iff_continuousAt.mpr fun y ↦ by
        have hmem : (x : ℂ) + (y : ℂ) * I ∈ U0 := by
          simp only [U0, Set.mem_ofPred_eq, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
            Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero]
          exact ⟨by linarith, by linarith⟩
        have hne : (x : ℂ) + (y : ℂ) * I ≠ 0 := fun h ↦
          hx0 (by simpa using congrArg Complex.re h)
        have hHc : ContinuousAt (fun v : ℝ ↦ H ((x : ℂ) + (v : ℂ) * I)) y :=
          ContinuousAt.comp (g := H) (f := fun v : ℝ ↦ (x : ℂ) + (v : ℂ) * I)
            ((hdiff _ hmem).differentiableAt (hU0_open.mem_nhds hmem)).continuousAt (by fun_prop)
        exact hHc.div (by fun_prop) hne
    obtain ⟨Mc, hMc⟩ :=
      (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn hcont.continuousOn
    set Cdom : ℝ := max C (Mc * Real.exp 1)
    refine ((integrable_rpow_mul_exp_neg_sq B).const_mul Cdom).mono'
      hcont.aestronglyMeasurable (Eventually.of_forall fun y ↦ ?_)
    by_cases hy : 1 ≤ |y|
    · exact (hF_bd x y hxa hxb hy).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    · push Not at hy
      have hym : y ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp hy.le
      have hbd := hMc y hym
      have h1p : (1 : ℝ) ≤ (1 + |y|) ^ B := Real.one_le_rpow (by linarith [abs_nonneg y]) hB
      have hexp1 : Real.exp (-1) ≤ Real.exp (-(y ^ 2)) :=
        Real.exp_le_exp.mpr (by nlinarith [sq_le_sq' (by linarith [hym.1]) hym.2])
      have _hMc_nn : 0 ≤ Mc := (norm_nonneg _).trans hbd
      calc ‖F ((x : ℂ) + (y : ℂ) * I)‖ ≤ Mc := hbd
        _ = Mc * Real.exp 1 * (1 * Real.exp (-1)) := by
            rw [one_mul, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
        _ ≤ Cdom * ((1 + |y|) ^ B * Real.exp (-(y ^ 2))) :=
            mul_le_mul (le_max_right _ _)
              (mul_le_mul h1p hexp1 (Real.exp_pos _).le (by positivity))
              (by positivity) (by positivity)
  have hint_b := hF_vert b (by linarith) le_rfl hb.ne'
  have hint_a := hF_vert a le_rfl (by linarith) ha.ne
  have hhoriz : ∀ σ : ℝ, |σ| = 1 →
      Tendsto (fun U : ℝ ↦ ∫ x : ℝ in a..b, F ((x : ℂ) + ((σ * U : ℝ) : ℂ) * I))
        atTop (𝓝 0) := fun σ hσ ↦ by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    set k : ℕ := ⌈B⌉₊
    set Ch : ℝ := (b - a) * C * (k.factorial : ℝ) * Real.exp 2
    have htail : Tendsto (fun U : ℝ ↦ Ch * Real.exp (-(U ^ 2 / 2))) atTop (𝓝 0) := by
      have hlim : Tendsto (fun U : ℝ ↦ Real.exp (-(U ^ 2 / 2))) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
          ((tendsto_pow_atTop two_ne_zero).atTop_div_const (by norm_num)))
      simpa using hlim.const_mul Ch
    refine squeeze_zero_norm' ?_ htail
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with U hU
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    have hσU : |σ * U| = U := by rw [abs_mul, hσ, one_mul, abs_of_nonneg (by linarith)]
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
      (C := C * ((1 + U) ^ B * Real.exp (-(U ^ 2)))) fun x hx ↦ by
        rw [Set.uIoc_of_le (by linarith : a ≤ b)] at hx
        have h := hF_bd x (σ * U) hx.1.le hx.2 (by rw [hσU]; exact hU)
        have hsq : (σ * U) ^ 2 = U ^ 2 := by rw [← sq_abs (σ * U), hσU]
        simpa only [hσU, hsq] using h
    have hpow : (1 + U) ^ B * Real.exp (-(U ^ 2)) ≤
        (k.factorial : ℝ) * Real.exp 2 * Real.exp (-(U ^ 2 / 2)) := by
      have h1 : (1 + U) ^ B ≤ (1 + U) ^ k := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) (Nat.le_ceil _)
      have h2 : (1 + U) ^ k ≤ (k.factorial : ℝ) * Real.exp (1 + U) :=
        ((div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k))).mp
          (Real.pow_div_factorial_le_exp (1 + U) (by linarith) k)).trans_eq (mul_comm _ _)
      calc (1 + U) ^ B * Real.exp (-(U ^ 2))
          ≤ (k.factorial : ℝ) * Real.exp (1 + U) * Real.exp (-(U ^ 2)) :=
            mul_le_mul_of_nonneg_right (h1.trans h2) (Real.exp_pos _).le
        _ = (k.factorial : ℝ) * Real.exp (1 + U + -(U ^ 2)) := by rw [mul_assoc, ← Real.exp_add]
        _ ≤ (k.factorial : ℝ) * Real.exp (2 + -(U ^ 2 / 2)) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
              (by nlinarith [sq_nonneg (U - 1)])) (by positivity)
        _ = (k.factorial : ℝ) * Real.exp 2 * Real.exp (-(U ^ 2 / 2)) := by
            rw [Real.exp_add, mul_assoc]
    refine hbd.trans ?_
    rw [abs_of_nonneg (by linarith : 0 ≤ b - a)]
    calc C * ((1 + U) ^ B * Real.exp (-(U ^ 2))) * (b - a)
        = (b - a) * C * ((1 + U) ^ B * Real.exp (-(U ^ 2))) := by ring
      _ ≤ (b - a) * C * ((k.factorial : ℝ) * Real.exp 2 * Real.exp (-(U ^ 2 / 2))) :=
          mul_le_mul_of_nonneg_left hpow (mul_nonneg (by linarith) hC)
      _ = Ch * Real.exp (-(U ^ 2 / 2)) := by dsimp only [Ch]; ring
  have hlim : Tendsto (fun U : ℝ ↦ rectInt F a b (-U) U) atTop
      (𝓝 (I * (∫ y : ℝ, F ((b : ℂ) + (y : ℂ) * I)) -
        I * (∫ y : ℝ, F ((a : ℂ) + (y : ℂ) * I)))) := by
    have hbot : Tendsto (fun U : ℝ ↦ ∫ x : ℝ in a..b, F ((x : ℂ) + ((-U : ℝ) : ℂ) * I))
        atTop (𝓝 0) := by simpa [neg_one_mul] using hhoriz (-1) (by norm_num)
    have htop : Tendsto (fun U : ℝ ↦ ∫ x : ℝ in a..b, F ((x : ℂ) + (U : ℂ) * I))
        atTop (𝓝 0) := by simpa [one_mul] using hhoriz 1 (by norm_num)
    have hright :=
      (intervalIntegral_tendsto_integral hint_b tendsto_neg_atTop_atBot tendsto_id).const_mul I
    have hleft :=
      (intervalIntegral_tendsto_integral hint_a tendsto_neg_atTop_atBot tendsto_id).const_mul I
    simpa only [rectInt_def, Complex.ofReal_neg, sub_zero, zero_add, id_eq] using
      ((hbot.sub htop).add hright).sub hleft
  have hEq := tendsto_nhds_unique (tendsto_const_nhds.congr' (by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with _ hU
    exact (hrect_U _ hU).symm)) hlim
  have h2piI : (2 * (π : ℂ) * I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  apply mul_left_cancel₀ h2piI
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  set Ab : ℂ := ∫ y : ℝ, F ((b : ℂ) + (y : ℂ) * I)
  set Aa : ℂ := ∫ y : ℝ, F ((a : ℂ) + (y : ℂ) * I)
  change 2 * (π : ℂ) * I * ((1 / (2 * (π : ℂ))) * Ab - (1 / (2 * (π : ℂ))) * Aa) =
    2 * (π : ℂ) * I * H 0
  calc 2 * (π : ℂ) * I * ((1 / (2 * (π : ℂ))) * Ab - (1 / (2 * (π : ℂ))) * Aa)
      = I * Ab - I * Aa := by field_simp [hpi]
    _ = 2 * (π : ℂ) * I * H 0 := hEq.symm

/-- Uniform Gaussian convolution bound for `‖poleCanceledZeta (σ + τ * I)‖` across
`σ ∈ [α + δ, 5 / 2]` in terms of the boundary line `Re z = α`. -/
private lemma norm_poleCanceledZeta_le_gaussian_conv {α δ σ : ℝ}
    (hα0 : 0 ≤ α) (hδ : 0 < δ) (hσ_lo : α + δ ≤ σ) (hσ_hi : σ ≤ 5 / 2) (τ : ℝ) :
    ‖poleCanceledZeta ((σ : ℂ) + (τ : ℂ) * I)‖ ≤
      8 * Real.exp 9 +
        (Real.exp 9 / δ) *
          ∫ y : ℝ, ‖poleCanceledZeta ((α : ℂ) + ((τ + y : ℝ) : ℂ) * I)‖ * Real.exp (-(y ^ 2)) := by
  obtain ⟨C_G, A_G, hCG, hAG, hG_bd⟩ := exists_norm_poleCanceledZeta_le_on_strip
  set z : ℂ := (σ : ℂ) + (τ : ℂ) * I
  set a : ℝ := α - σ
  set b : ℝ := 3 - σ
  have ha : a < 0 := by dsimp only [a]; linarith
  have hb : 0 < b := by dsimp only [b]; linarith
  have _ha_lo : (-5 / 2 : ℝ) ≤ a := by dsimp only [a]; linarith
  have _hb_hi : b ≤ 3 := by dsimp only [b]; linarith
  set H : ℂ → ℂ := fun w ↦ poleCanceledZeta (z + w) * Complex.exp (w ^ 2)
  have hH_diff : DifferentiableOn ℂ H {w : ℂ | a - 1 / 8 < w.re ∧ w.re < b + 1 / 8} := by
    intro w hw
    have hzw : (-3 / 2 : ℝ) < (z + w).re := by
      simp only [z, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero,
        add_zero]
      dsimp only [a] at hw
      linarith [hw.1]
    have hopen : IsOpen {u : ℂ | (-3 / 2 : ℝ) < u.re} :=
      isOpen_lt continuous_const Complex.continuous_re
    exact (((differentiableOn_poleCanceledZeta _ hzw).differentiableAt (hopen.mem_nhds hzw)).comp w
      (differentiableAt_id.const_add z) |>.mul
      (Complex.differentiable_exp.differentiableAt.comp w
        (differentiableAt_id.pow 2))).differentiableWithinAt
  have hH_bd : ∀ x y : ℝ, a ≤ x → x ≤ b → 1 ≤ |y| →
      ‖H ((x : ℂ) + (y : ℂ) * I)‖ ≤
        (C_G * Real.exp 9 * (1 + |τ|) ^ A_G) * (1 + |y|) ^ A_G * Real.exp (-(y ^ 2)) := by
    intro x y hxa hxb _
    have hx_sq : x ^ 2 ≤ 9 := by nlinarith
    have hexp : ‖Complex.exp (((x : ℂ) + (y : ℂ) * I) ^ 2)‖ ≤
        Real.exp 9 * Real.exp (-(y ^ 2)) := by
      have hre : (((x : ℂ) + (y : ℂ) * I) ^ 2).re = x ^ 2 - y ^ 2 := by
        simp [sq, Complex.mul_re]
      rw [Complex.norm_exp, hre, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    have hzw_lo : (-1 / 2 : ℝ) ≤ (z + ((x : ℂ) + (y : ℂ) * I)).re := by
      simp only [z, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero,
        add_zero]
      dsimp only [a] at hxa; linarith
    have hzw_hi : (z + ((x : ℂ) + (y : ℂ) * I)).re ≤ 7 / 2 := by
      simp only [z, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero,
        add_zero]
      dsimp only [b] at hxb; linarith
    have him : (z + ((x : ℂ) + (y : ℂ) * I)).im = τ + y := by simp [z]
    have h1y : 1 + |(z + ((x : ℂ) + (y : ℂ) * I)).im| ≤ (1 + |τ|) * (1 + |y|) := by
      rw [him]
      have := abs_add_le τ y
      nlinarith [abs_nonneg τ, abs_nonneg y]
    have hG := (hG_bd _ hzw_lo hzw_hi).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) h1y (by linarith)) hCG.le)
    rw [Real.mul_rpow (by positivity) (by positivity)] at hG
    dsimp only [H]
    rw [norm_mul]
    calc ‖poleCanceledZeta (z + ((x : ℂ) + (y : ℂ) * I))‖ *
            ‖Complex.exp (((x : ℂ) + (y : ℂ) * I) ^ 2)‖
        ≤ (C_G * ((1 + |τ|) ^ A_G * (1 + |y|) ^ A_G)) *
            (Real.exp 9 * Real.exp (-(y ^ 2))) :=
          mul_le_mul hG hexp (norm_nonneg _) (by positivity)
      _ = (C_G * Real.exp 9 * (1 + |τ|) ^ A_G) *
            (1 + |y|) ^ A_G * Real.exp (-(y ^ 2)) := by ring
  have hshift := vertical_shift_simple_pole_aux ha hb (by positivity) (by linarith) hH_diff hH_bd
  have hH0 : H 0 = poleCanceledZeta z := by simp [H]
  rw [hH0] at hshift
  have h2pi_le : ‖(1 : ℂ) / (2 * (π : ℂ))‖ ≤ 1 := by
    rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
    exact div_le_one_of_le₀ (by linarith [Real.two_le_pi]) (by positivity)
  have hright_bd : ‖(1 / (2 * (π : ℂ))) *
      (∫ y : ℝ, H ((b : ℂ) + (y : ℂ) * I) / ((b : ℂ) + (y : ℂ) * I))‖ ≤ 8 * Real.exp 9 := by
    rw [norm_mul]
    have hdom_int : Integrable (fun y : ℝ ↦ 4 * Real.exp 9 * Real.exp (-(y ^ 2))) := by
      simpa only [neg_one_mul] using
        (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)).const_mul (4 * Real.exp 9)
    have hpt : ∀ y : ℝ, ‖H ((b : ℂ) + (y : ℂ) * I) / ((b : ℂ) + (y : ℂ) * I)‖ ≤
        4 * Real.exp 9 * Real.exp (-(y ^ 2)) := fun y ↦ by
      rw [norm_div]
      have hzb : z + ((b : ℂ) + (y : ℂ) * I) = (3 : ℂ) + ((τ + y : ℝ) : ℂ) * I := by
        apply Complex.ext <;> simp [z, b]
      have hG3 : ‖poleCanceledZeta (z + ((b : ℂ) + (y : ℂ) * I))‖ ≤ 2 := by
        rw [hzb]
        have hne1 : (3 : ℂ) + ((τ + y : ℝ) : ℂ) * I ≠ 1 := fun h0 ↦ by
          have := congrArg Complex.re h0; simp at this
        exact (norm_poleCanceledZeta_le_norm_riemannZeta hne1 (by simp; norm_num)).trans
          (ExplicitPrimeAbundancy.norm_riemannZeta_le_two_of_two_le_re (by simp; norm_num))
      have hb_norm : (1 / 2 : ℝ) ≤ ‖(b : ℂ) + (y : ℂ) * I‖ := by
        have := Complex.abs_re_le_norm ((b : ℂ) + (y : ℂ) * I)
        simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero,
          add_zero] at this
        have _hb_ge : (1 / 2 : ℝ) ≤ b := by dsimp only [b]; linarith
        linarith [le_abs_self b]
      have hexp : ‖Complex.exp (((b : ℂ) + (y : ℂ) * I) ^ 2)‖ ≤
          Real.exp 9 * Real.exp (-(y ^ 2)) := by
        have hre : (((b : ℂ) + (y : ℂ) * I) ^ 2).re = b ^ 2 - y ^ 2 := by
          simp [sq, Complex.mul_re]
        rw [Complex.norm_exp, hre, ← Real.exp_add]
        exact Real.exp_le_exp.mpr (by nlinarith)
      dsimp only [H]
      rw [norm_mul]
      calc ‖poleCanceledZeta (z + ((b : ℂ) + (y : ℂ) * I))‖ *
              ‖Complex.exp (((b : ℂ) + (y : ℂ) * I) ^ 2)‖ / ‖(b : ℂ) + (y : ℂ) * I‖
          ≤ (2 * (Real.exp 9 * Real.exp (-(y ^ 2)))) / (1 / 2) :=
            div_le_div₀ (by positivity)
              (mul_le_mul hG3 hexp (norm_nonneg _) zero_le_two) (by norm_num) hb_norm
        _ = 4 * Real.exp 9 * Real.exp (-(y ^ 2)) := by ring
    have hint : Integrable (fun y : ℝ ↦ H ((b : ℂ) + (y : ℂ) * I) / ((b : ℂ) + (y : ℂ) * I)) := by
      refine hdom_int.mono' ?_ (Eventually.of_forall hpt)
      have hzb_eq : (fun y : ℝ ↦ H ((b : ℂ) + (y : ℂ) * I) / ((b : ℂ) + (y : ℂ) * I)) =
          fun y : ℝ ↦ poleCanceledZeta ((3 : ℂ) + ((τ + y : ℝ) : ℂ) * I) *
            Complex.exp (((b : ℂ) + (y : ℂ) * I) ^ 2) / ((b : ℂ) + (y : ℂ) * I) := by
        ext y; dsimp only [H]
        congr 3; apply Complex.ext <;> simp [z, b]
      rw [hzb_eq]
      refine Continuous.aestronglyMeasurable ?_
      refine ((continuous_poleCanceledZeta_line (by norm_num : (-3 / 2 : ℝ) < 3)).comp
        (by fun_prop) |>.mul (by fun_prop)).div (by fun_prop) fun y h0 ↦ ?_
      have := congrArg Complex.re h0; simp at this; linarith
    have hg0 : ∫ y : ℝ, Real.exp (-(y ^ 2)) ≤ 2 := by
      have heq : (fun y : ℝ ↦ Real.exp (-(y ^ 2))) = fun y ↦ Real.exp (-1 * y ^ 2) :=
        funext fun y ↦ by ring_nf
      rw [heq, integral_gaussian 1, div_one]
      exact Real.sqrt_le_iff.mpr ⟨zero_le_two, by linarith [Real.pi_lt_four]⟩
    calc ‖1 / (2 * (π : ℂ))‖ *
            ‖∫ y : ℝ, H ((b : ℂ) + (y : ℂ) * I) / ((b : ℂ) + (y : ℂ) * I)‖
        ≤ 1 * ∫ y : ℝ, 4 * Real.exp 9 * Real.exp (-(y ^ 2)) :=
          mul_le_mul h2pi_le ((norm_integral_le_integral_norm _).trans
            (integral_mono hint.norm hdom_int hpt)) (norm_nonneg _) zero_le_one
      _ = 4 * Real.exp 9 * ∫ y : ℝ, Real.exp (-(y ^ 2)) := by rw [one_mul, integral_const_mul]
      _ ≤ 4 * Real.exp 9 * 2 := mul_le_mul_of_nonneg_left hg0 (by positivity)
      _ = 8 * Real.exp 9 := by ring
  have hleft_bd : ‖(1 / (2 * (π : ℂ))) *
      (∫ y : ℝ, H ((a : ℂ) + (y : ℂ) * I) / ((a : ℂ) + (y : ℂ) * I))‖ ≤
      (Real.exp 9 / δ) *
        ∫ y : ℝ, ‖poleCanceledZeta ((α : ℂ) + ((τ + y : ℝ) : ℂ) * I)‖ * Real.exp (-(y ^ 2)) := by
    rw [norm_mul]
    have hdom_a : Integrable (fun y : ℝ ↦
        ‖poleCanceledZeta ((α : ℂ) + ((τ + y : ℝ) : ℂ) * I)‖ * Real.exp (-(y ^ 2))) := by
      refine ((integrable_rpow_mul_exp_neg_sq A_G).const_mul (C_G * (1 + |τ|) ^ A_G)).mono' ?_
        (Eventually.of_forall fun y ↦ ?_)
      · exact (((continuous_poleCanceledZeta_line (by linarith : (-3 / 2 : ℝ) < α)).comp
          (by fun_prop)).norm.mul (by fun_prop)).aestronglyMeasurable
      · rw [Real.norm_of_nonneg (by positivity)]
        have h1y : 1 + |τ + y| ≤ (1 + |τ|) * (1 + |y|) := by
          have := abs_add_le τ y; nlinarith [abs_nonneg τ, abs_nonneg y]
        have hG := (hG_bd ((α : ℂ) + ((τ + y : ℝ) : ℂ) * I)
          (by simp; linarith) (by simp; linarith)).trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (by positivity) (by simpa using h1y) (by linarith)) hCG.le)
        rw [Real.mul_rpow (by positivity) (by positivity)] at hG
        calc ‖poleCanceledZeta ((α : ℂ) + ((τ + y : ℝ) : ℂ) * I)‖ * Real.exp (-(y ^ 2))
            ≤ (C_G * ((1 + |τ|) ^ A_G * (1 + |y|) ^ A_G)) * Real.exp (-(y ^ 2)) :=
              mul_le_mul_of_nonneg_right hG (Real.exp_pos _).le
          _ = C_G * (1 + |τ|) ^ A_G * ((1 + |y|) ^ A_G * Real.exp (-(y ^ 2))) := by ring
    have hpt : ∀ y : ℝ, ‖H ((a : ℂ) + (y : ℂ) * I) / ((a : ℂ) + (y : ℂ) * I)‖ ≤
        (Real.exp 9 / δ) *
          (‖poleCanceledZeta ((α : ℂ) + ((τ + y : ℝ) : ℂ) * I)‖ * Real.exp (-(y ^ 2))) := fun y ↦ by
      rw [norm_div]
      have hza : z + ((a : ℂ) + (y : ℂ) * I) = (α : ℂ) + ((τ + y : ℝ) : ℂ) * I := by
        apply Complex.ext <;> simp [z, a]
      have ha_norm : δ ≤ ‖(a : ℂ) + (y : ℂ) * I‖ := by
        have := Complex.abs_re_le_norm ((a : ℂ) + (y : ℂ) * I)
        simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero,
          add_zero] at this
        have _ha_le : a ≤ -δ := by dsimp only [a]; linarith
        linarith [neg_le_abs a]
      have hexp : ‖Complex.exp (((a : ℂ) + (y : ℂ) * I) ^ 2)‖ ≤
          Real.exp 9 * Real.exp (-(y ^ 2)) := by
        have hre : (((a : ℂ) + (y : ℂ) * I) ^ 2).re = a ^ 2 - y ^ 2 := by
          simp [sq, Complex.mul_re]
        rw [Complex.norm_exp, hre, ← Real.exp_add]
        exact Real.exp_le_exp.mpr (by nlinarith)
      dsimp only [H]
      rw [hza, norm_mul]
      calc ‖poleCanceledZeta ((α : ℂ) + ((τ + y : ℝ) : ℂ) * I)‖ *
              ‖Complex.exp (((a : ℂ) + (y : ℂ) * I) ^ 2)‖ / ‖(a : ℂ) + (y : ℂ) * I‖
          ≤ (‖poleCanceledZeta ((α : ℂ) + ((τ + y : ℝ) : ℂ) * I)‖ *
              (Real.exp 9 * Real.exp (-(y ^ 2)))) / δ :=
            div_le_div₀ (by positivity)
              (mul_le_mul_of_nonneg_left hexp (norm_nonneg _)) hδ ha_norm
        _ = (Real.exp 9 / δ) *
              (‖poleCanceledZeta ((α : ℂ) + ((τ + y : ℝ) : ℂ) * I)‖ *
                Real.exp (-(y ^ 2))) := by ring
    have hint : Integrable (fun y : ℝ ↦ H ((a : ℂ) + (y : ℂ) * I) / ((a : ℂ) + (y : ℂ) * I)) := by
      refine (hdom_a.const_mul (Real.exp 9 / δ)).mono' ?_ (Eventually.of_forall hpt)
      have hza_eq : (fun y : ℝ ↦ H ((a : ℂ) + (y : ℂ) * I) / ((a : ℂ) + (y : ℂ) * I)) =
          fun y : ℝ ↦ poleCanceledZeta ((α : ℂ) + ((τ + y : ℝ) : ℂ) * I) *
            Complex.exp (((a : ℂ) + (y : ℂ) * I) ^ 2) / ((a : ℂ) + (y : ℂ) * I) := by
        ext y; dsimp only [H]
        congr 3; apply Complex.ext <;> simp [z, a]
      rw [hza_eq]
      refine Continuous.aestronglyMeasurable ?_
      refine ((continuous_poleCanceledZeta_line (by linarith : (-3 / 2 : ℝ) < α)).comp
        (by fun_prop) |>.mul (by fun_prop)).div (by fun_prop) fun y h0 ↦ ?_
      have := congrArg Complex.re h0; simp at this; linarith
    calc ‖1 / (2 * (π : ℂ))‖ *
            ‖∫ y : ℝ, H ((a : ℂ) + (y : ℂ) * I) / ((a : ℂ) + (y : ℂ) * I)‖
        ≤ 1 * ∫ y : ℝ, (Real.exp 9 / δ) *
            (‖poleCanceledZeta ((α : ℂ) + ((τ + y : ℝ) : ℂ) * I)‖ * Real.exp (-(y ^ 2))) :=
          mul_le_mul h2pi_le ((norm_integral_le_integral_norm _).trans
            (integral_mono hint.norm (hdom_a.const_mul _) hpt)) (norm_nonneg _) zero_le_one
      _ = (Real.exp 9 / δ) *
            ∫ y : ℝ,
              ‖poleCanceledZeta ((α : ℂ) + ((τ + y : ℝ) : ℂ) * I)‖ * Real.exp (-(y ^ 2)) := by
          rw [one_mul, integral_const_mul]
  rw [← hshift]
  exact (norm_sub_le _ _).trans (add_le_add hright_bd hleft_bd)

/-! ### Section 2: Fubini–Gaussian convolution bound and good horizontal contour heights -/

private lemma integrable_rpow_mul_exp_neg_half_sq (B : ℝ) :
    Integrable (fun y : ℝ ↦ (1 + |y|) ^ B * Real.exp (-(y ^ 2 / 2))) := by
  set k : ℕ := ⌈B⌉₊
  have hdom : ∀ y : ℝ, (1 + |y|) ^ B * Real.exp (-(y ^ 2 / 2)) ≤
      (k.factorial : ℝ) * Real.exp 2 * Real.exp (-(1 / 4) * y ^ 2) := fun y ↦ by
    have h1 : (1 + |y|) ^ B ≤ (1 + |y|) ^ k := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg y]) (Nat.le_ceil B)
    have h2 : (1 + |y|) ^ k ≤ (k.factorial : ℝ) * Real.exp (1 + |y|) :=
      ((div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k))).mp
        (Real.pow_div_factorial_le_exp (1 + |y|) (by positivity) k)).trans_eq (mul_comm _ _)
    have hq : 1 + |y| + -(y ^ 2 / 2) ≤ 2 + -(1 / 4) * y ^ 2 := by
      have hy2 : |y| ^ 2 = y ^ 2 := sq_abs y
      nlinarith [sq_nonneg (|y| - 2)]
    calc (1 + |y|) ^ B * Real.exp (-(y ^ 2 / 2))
        ≤ (k.factorial : ℝ) * Real.exp (1 + |y|) * Real.exp (-(y ^ 2 / 2)) :=
          mul_le_mul_of_nonneg_right (h1.trans h2) (Real.exp_pos _).le
      _ = (k.factorial : ℝ) * Real.exp (1 + |y| + -(y ^ 2 / 2)) := by
          rw [mul_assoc, ← Real.exp_add]
      _ ≤ (k.factorial : ℝ) * Real.exp (2 + -(1 / 4) * y ^ 2) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hq) (by positivity)
      _ = (k.factorial : ℝ) * Real.exp 2 * Real.exp (-(1 / 4) * y ^ 2) := by
          rw [Real.exp_add, mul_assoc]
  refine ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).const_mul
    ((k.factorial : ℝ) * Real.exp 2)).mono' ?_ (Eventually.of_forall fun y ↦ ?_)
  · refine Continuous.aestronglyMeasurable (Continuous.mul ?_ (by fun_prop))
    exact Continuous.rpow_const (by fun_prop) fun y ↦ Or.inl (by linarith [abs_nonneg y])
  · rw [Real.norm_of_nonneg (by positivity)]; exact hdom y

/-- Continuity and Fubini `L¹` bound for a Gaussian convolution `τ ↦ ∫ y, f (τ + y) * exp (-y^2)`
over an interval `[a₁, b₁]` with truncation radius `R > 0`. -/
private lemma continuousOn_and_integral_gaussian_conv_le {f : ℝ → ℝ} {C_f A_f : ℝ}
    (hCf : 0 ≤ C_f) (hAf : 0 ≤ A_f) (hf_cont : Continuous f) (hf_nn : ∀ v, 0 ≤ f v)
    (hf_bd : ∀ v, f v ≤ C_f * (1 + |v|) ^ A_f) {a₁ b₁ R : ℝ} (hab : a₁ ≤ b₁) (hR : 0 < R) :
    let B_max : ℝ := max |a₁| |b₁|
    let I_tail : ℝ := ∫ y : ℝ, (1 + |y|) ^ A_f * Real.exp (-(y ^ 2 / 2))
    ContinuousOn (fun τ : ℝ ↦ ∫ y : ℝ, f (τ + y) * Real.exp (-(y ^ 2))) (Set.Icc a₁ b₁) ∧
    ∫ τ in a₁..b₁, (∫ y : ℝ, f (τ + y) * Real.exp (-(y ^ 2))) ≤
      2 * (∫ v in (a₁ - R)..(b₁ + R), f v) +
        (b₁ - a₁) * C_f * (1 + B_max) ^ A_f * I_tail * Real.exp (-(R ^ 2 / 2)) := by
  intro B_max I_tail
  have hτ_abs : ∀ τ ∈ Set.Icc a₁ b₁, |τ| ≤ B_max := fun τ hτ ↦ by
    rw [abs_le]
    exact ⟨by linarith [hτ.1, neg_abs_le a₁, le_max_left |a₁| |b₁|],
      by linarith [hτ.2, le_abs_self b₁, le_max_right |a₁| |b₁|]⟩
  have hdom_tau : ∀ τ ∈ Set.Icc a₁ b₁, ∀ y : ℝ,
      f (τ + y) * Real.exp (-(y ^ 2)) ≤
        C_f * (1 + B_max) ^ A_f * ((1 + |y|) ^ A_f * Real.exp (-(y ^ 2))) := fun τ hτ y ↦ by
    have h1y : 1 + |τ + y| ≤ (1 + B_max) * (1 + |y|) := by
      have htri := abs_add_le τ y
      have hBM := hτ_abs τ hτ
      have hBM_nn : 0 ≤ B_max := le_trans (abs_nonneg _) hBM
      nlinarith [abs_nonneg y]
    have hfb := (hf_bd (τ + y)).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) h1y hAf) hCf)
    rw [Real.mul_rpow (by positivity) (by positivity)] at hfb
    calc f (τ + y) * Real.exp (-(y ^ 2))
        ≤ (C_f * ((1 + B_max) ^ A_f * (1 + |y|) ^ A_f)) * Real.exp (-(y ^ 2)) :=
          mul_le_mul_of_nonneg_right hfb (Real.exp_pos _).le
      _ = C_f * (1 + B_max) ^ A_f * ((1 + |y|) ^ A_f * Real.exp (-(y ^ 2))) := by ring
  have hconv_cont : ContinuousOn (fun τ : ℝ ↦ ∫ y : ℝ, f (τ + y) * Real.exp (-(y ^ 2)))
      (Set.Icc a₁ b₁) := by
    refine MeasureTheory.continuousOn_of_dominated
      (bound := fun y : ℝ ↦ C_f * (1 + B_max) ^ A_f * ((1 + |y|) ^ A_f * Real.exp (-(y ^ 2))))
      (fun τ _ ↦ Continuous.aestronglyMeasurable (by fun_prop))
      (fun τ hτ ↦ Eventually.of_forall fun y ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (hf_nn _) (Real.exp_pos _).le)]
        exact hdom_tau τ hτ y)
      ((integrable_rpow_mul_exp_neg_sq A_f).const_mul _)
      (Eventually.of_forall fun y ↦ Continuous.continuousOn (by fun_prop))
  refine ⟨hconv_cont, ?_⟩
  set f_ind : ℝ → ℝ := (Set.Icc (a₁ - R) (b₁ + R)).indicator f
  have hf_ind_nn : ∀ v, 0 ≤ f_ind v := fun v ↦ Set.indicator_nonneg (fun u _ ↦ hf_nn u) v
  have hf_ind_int : Integrable f_ind :=
    (hf_cont.continuousOn.integrableOn_Icc).integrable_indicator measurableSet_Icc
  have hf_ind_meas : Measurable f_ind := hf_cont.measurable.indicator measurableSet_Icc
  have hΦ_int : Integrable (fun p : ℝ × ℝ ↦ f_ind (p.1 + p.2) * Real.exp (-(p.2 ^ 2)))
      (volume.prod volume) := by
    have hm : AEStronglyMeasurable
        (fun p : ℝ × ℝ ↦ f_ind (p.1 + p.2) * Real.exp (-(p.2 ^ 2))) (volume.prod volume) :=
      ((hf_ind_meas.comp measurable_add).mul
        (Real.continuous_exp.measurable.comp (measurable_snd.pow_const 2).neg)).aestronglyMeasurable
    rw [MeasureTheory.integrable_prod_iff' hm]
    refine ⟨Eventually.of_forall fun y ↦ ?_, ?_⟩
    · change Integrable (fun τ : ℝ ↦ f_ind (τ + y) * Real.exp (-(y ^ 2))) volume
      exact (hf_ind_int.comp_add_right y).mul_const _
    have hnorm_eq : (fun y : ℝ ↦ ∫ τ : ℝ, ‖f_ind (τ + y) * Real.exp (-(y ^ 2))‖) =
        fun y : ℝ ↦ (∫ v : ℝ, f_ind v) * Real.exp (-(y ^ 2)) := by
      ext y
      have hpt : (fun τ : ℝ ↦ ‖f_ind (τ + y) * Real.exp (-(y ^ 2))‖) =
          fun τ : ℝ ↦ f_ind (τ + y) * Real.exp (-(y ^ 2)) :=
        funext fun τ ↦ Real.norm_of_nonneg (mul_nonneg (hf_ind_nn _) (Real.exp_pos _).le)
      rw [hpt, integral_mul_const, MeasureTheory.integral_add_right_eq_self f_ind y]
    rw [hnorm_eq]
    simpa only [neg_one_mul] using
      (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)).const_mul (∫ v : ℝ, f_ind v)
  have hpt_split : ∀ τ ∈ Set.Icc a₁ b₁,
      ∫ y : ℝ, f (τ + y) * Real.exp (-(y ^ 2)) ≤
        (∫ y : ℝ, f_ind (τ + y) * Real.exp (-(y ^ 2))) +
          C_f * (1 + B_max) ^ A_f * I_tail * Real.exp (-(R ^ 2 / 2)) := fun τ hτ ↦ by
    have hint_lhs : Integrable (fun y : ℝ ↦ f (τ + y) * Real.exp (-(y ^ 2))) :=
      ((integrable_rpow_mul_exp_neg_sq A_f).const_mul (C_f * (1 + B_max) ^ A_f)).mono'
        (Continuous.aestronglyMeasurable (by fun_prop))
        (Eventually.of_forall fun y ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (hf_nn _) (Real.exp_pos _).le)]
          exact hdom_tau τ hτ y)
    have hint_ind : Integrable (fun y : ℝ ↦ f_ind (τ + y) * Real.exp (-(y ^ 2))) := by
      refine ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)).const_mul
        (C_f * (1 + max |a₁ - R| |b₁ + R|) ^ A_f)).mono'
        ((hf_ind_meas.comp (measurable_const_add τ)).mul
          (Real.continuous_exp.measurable.comp
            (measurable_id.pow_const 2).neg)).aestronglyMeasurable
        (Eventually.of_forall fun y ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (hf_ind_nn _) (Real.exp_pos _).le)]
      by_cases hmem : τ + y ∈ Set.Icc (a₁ - R) (b₁ + R)
      · rw [show f_ind (τ + y) = f (τ + y) by simp [f_ind, hmem]]
        have hv_abs : |τ + y| ≤ max |a₁ - R| |b₁ + R| := by
          rw [abs_le]
          exact ⟨by linarith [hmem.1, neg_abs_le (a₁ - R), le_max_left |a₁ - R| |b₁ + R|],
            by linarith [hmem.2, le_abs_self (b₁ + R), le_max_right |a₁ - R| |b₁ + R|]⟩
        have hfb := (hf_bd (τ + y)).trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (by positivity) (add_le_add_right hv_abs 1) hAf) hCf)
        simpa only [neg_one_mul] using mul_le_mul_of_nonneg_right hfb (Real.exp_pos _).le
      · rw [show f_ind (τ + y) = 0 by simp [f_ind, hmem], zero_mul]; positivity
    have hint_tail : Integrable (fun y : ℝ ↦
        C_f * (1 + B_max) ^ A_f * Real.exp (-(R ^ 2 / 2)) *
          ((1 + |y|) ^ A_f * Real.exp (-(y ^ 2 / 2)))) :=
      (integrable_rpow_mul_exp_neg_half_sq A_f).const_mul _
    have hpt_y : ∀ y : ℝ, f (τ + y) * Real.exp (-(y ^ 2)) ≤
        f_ind (τ + y) * Real.exp (-(y ^ 2)) +
          C_f * (1 + B_max) ^ A_f * Real.exp (-(R ^ 2 / 2)) *
            ((1 + |y|) ^ A_f * Real.exp (-(y ^ 2 / 2))) := fun y ↦ by
      by_cases hyR : |y| ≤ R
      · have hmem : τ + y ∈ Set.Icc (a₁ - R) (b₁ + R) := by
          have := abs_le.mp hyR
          exact ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
        rw [show f_ind (τ + y) = f (τ + y) by simp [f_ind, hmem]]
        exact le_add_of_nonneg_right (by positivity)
      · push Not at hyR
        have h1y : 1 + |τ + y| ≤ (1 + B_max) * (1 + |y|) := by
          have htri := abs_add_le τ y
          have hBM := hτ_abs τ hτ
          have hBM_nn : 0 ≤ B_max := le_trans (abs_nonneg _) hBM
          nlinarith [abs_nonneg y]
        have hfb := (hf_bd (τ + y)).trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (by positivity) h1y hAf) hCf)
        rw [Real.mul_rpow (by positivity) (by positivity)] at hfb
        have hy2 : R ^ 2 ≤ y ^ 2 := by
          have := pow_le_pow_left₀ hR.le hyR.le 2
          rwa [sq_abs] at this
        have hexp : Real.exp (-(y ^ 2)) ≤ Real.exp (-(R ^ 2 / 2)) * Real.exp (-(y ^ 2 / 2)) := by
          rw [← Real.exp_add]
          exact Real.exp_le_exp.mpr (by linarith)
        have hmain_y : f (τ + y) * Real.exp (-(y ^ 2)) ≤
            C_f * (1 + B_max) ^ A_f * Real.exp (-(R ^ 2 / 2)) *
              ((1 + |y|) ^ A_f * Real.exp (-(y ^ 2 / 2))) := by
          calc f (τ + y) * Real.exp (-(y ^ 2))
              ≤ (C_f * ((1 + B_max) ^ A_f * (1 + |y|) ^ A_f)) *
                  (Real.exp (-(R ^ 2 / 2)) * Real.exp (-(y ^ 2 / 2))) :=
                mul_le_mul hfb hexp (Real.exp_pos _).le (by positivity)
            _ = C_f * (1 + B_max) ^ A_f * Real.exp (-(R ^ 2 / 2)) *
                  ((1 + |y|) ^ A_f * Real.exp (-(y ^ 2 / 2))) := by ring
        exact hmain_y.trans (le_add_of_nonneg_left
          (mul_nonneg (hf_ind_nn _) (Real.exp_pos _).le))
    calc ∫ y : ℝ, f (τ + y) * Real.exp (-(y ^ 2))
        ≤ ∫ y : ℝ, (f_ind (τ + y) * Real.exp (-(y ^ 2)) +
            C_f * (1 + B_max) ^ A_f * Real.exp (-(R ^ 2 / 2)) *
              ((1 + |y|) ^ A_f * Real.exp (-(y ^ 2 / 2)))) :=
          integral_mono hint_lhs (hint_ind.add hint_tail) hpt_y
      _ = (∫ y : ℝ, f_ind (τ + y) * Real.exp (-(y ^ 2))) +
            C_f * (1 + B_max) ^ A_f * I_tail * Real.exp (-(R ^ 2 / 2)) := by
          rw [integral_add hint_ind hint_tail, integral_const_mul]
          dsimp only [I_tail]; ring
  have hg_ind_int : Integrable (fun τ : ℝ ↦ ∫ y : ℝ, f_ind (τ + y) * Real.exp (-(y ^ 2))) :=
    hΦ_int.integral_prod_left
  have h_fub : ∫ τ : ℝ, (∫ y : ℝ, f_ind (τ + y) * Real.exp (-(y ^ 2))) ≤
      2 * ∫ v in (a₁ - R)..(b₁ + R), f v := by
    calc ∫ τ : ℝ, (∫ y : ℝ, f_ind (τ + y) * Real.exp (-(y ^ 2)))
        = ∫ y : ℝ, (∫ τ : ℝ, f_ind (τ + y) * Real.exp (-(y ^ 2))) :=
          MeasureTheory.integral_integral_swap hΦ_int
      _ = ∫ y : ℝ, (∫ v : ℝ, f_ind v) * Real.exp (-(y ^ 2)) := by
          refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
          change (∫ τ : ℝ, f_ind (τ + y) * Real.exp (-(y ^ 2))) =
            (∫ v : ℝ, f_ind v) * Real.exp (-(y ^ 2))
          rw [integral_mul_const, MeasureTheory.integral_add_right_eq_self f_ind y]
      _ = (∫ v : ℝ, f_ind v) * ∫ y : ℝ, Real.exp (-(y ^ 2)) := integral_const_mul _ _
      _ ≤ (∫ v : ℝ, f_ind v) * 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (integral_nonneg hf_ind_nn)
          have heq : (fun y : ℝ ↦ Real.exp (-(y ^ 2))) = fun y ↦ Real.exp (-1 * y ^ 2) :=
            funext fun y ↦ by ring_nf
          rw [heq, integral_gaussian 1, div_one]
          exact Real.sqrt_le_iff.mpr ⟨zero_le_two, by linarith [Real.pi_lt_four]⟩
      _ = 2 * ∫ v in (a₁ - R)..(b₁ + R), f v := by
          dsimp only [f_ind]
          rw [MeasureTheory.integral_indicator measurableSet_Icc,
            MeasureTheory.integral_Icc_eq_integral_Ioc,
            ← intervalIntegral.integral_of_le (by linarith)]
          ring
  have h_ind_Ioc : ∫ τ in a₁..b₁, (∫ y : ℝ, f_ind (τ + y) * Real.exp (-(y ^ 2))) ≤
      2 * ∫ v in (a₁ - R)..(b₁ + R), f v := by
    rw [intervalIntegral.integral_of_le hab]
    exact (setIntegral_le_integral hg_ind_int
      (Eventually.of_forall fun τ ↦ integral_nonneg fun y ↦
        mul_nonneg (hf_ind_nn _) (Real.exp_pos _).le)).trans h_fub
  calc ∫ τ in a₁..b₁, (∫ y : ℝ, f (τ + y) * Real.exp (-(y ^ 2)))
      ≤ ∫ τ in a₁..b₁, ((∫ y : ℝ, f_ind (τ + y) * Real.exp (-(y ^ 2))) +
          C_f * (1 + B_max) ^ A_f * I_tail * Real.exp (-(R ^ 2 / 2))) :=
        intervalIntegral.integral_mono_on hab
          ((hconv_cont.mono (by rw [Set.uIcc_of_le hab])).intervalIntegrable)
          (hg_ind_int.intervalIntegrable.add intervalIntegrable_const) hpt_split
    _ = (∫ τ in a₁..b₁, (∫ y : ℝ, f_ind (τ + y) * Real.exp (-(y ^ 2)))) +
          (b₁ - a₁) * C_f * (1 + B_max) ^ A_f * I_tail * Real.exp (-(R ^ 2 / 2)) := by
        rw [intervalIntegral.integral_add hg_ind_int.intervalIntegrable intervalIntegrable_const,
          intervalIntegral.integral_const, smul_eq_mul]
        ring
    _ ≤ 2 * (∫ v in (a₁ - R)..(b₁ + R), f v) +
          (b₁ - a₁) * C_f * (1 + B_max) ^ A_f * I_tail * Real.exp (-(R ^ 2 / 2)) := by
        linarith

private lemma rpow_mul_exp_neg_div_le (A c : ℝ) (hA : 0 ≤ A) (hc : 0 < c) {U : ℝ} (hU : 1 ≤ U) :
    (1 + 2 * U) ^ A * Real.exp (-c * U ^ 2) ≤
      3 ^ A * (⌈A⌉₊.factorial : ℝ) * Real.exp (1 / (4 * c)) := by
  set k : ℕ := ⌈A⌉₊
  have h1 : (1 + 2 * U) ^ A ≤ 3 ^ A * U ^ k := by
    have h3U : 1 + 2 * U ≤ 3 * U := by linarith
    calc (1 + 2 * U) ^ A ≤ (3 * U) ^ A := Real.rpow_le_rpow (by positivity) h3U hA
      _ = 3 ^ A * U ^ A := Real.mul_rpow (by norm_num) (by linarith)
      _ ≤ 3 ^ A * U ^ k := by
          gcongr
          rw [← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_le hU (Nat.le_ceil A)
  have h2 : U ^ k ≤ (k.factorial : ℝ) * Real.exp U :=
    ((div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k))).mp
      (Real.pow_div_factorial_le_exp U (by linarith) k)).trans_eq (mul_comm _ _)
  have hq : U + (-c * U ^ 2) ≤ 1 / (4 * c) := by
    have _hsq : 0 ≤ (2 * c * U - 1) ^ 2 := sq_nonneg _
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  calc (1 + 2 * U) ^ A * Real.exp (-c * U ^ 2)
      ≤ (3 ^ A * ((k.factorial : ℝ) * Real.exp U)) * Real.exp (-c * U ^ 2) :=
        mul_le_mul_of_nonneg_right
          (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))) (Real.exp_pos _).le
    _ = 3 ^ A * (k.factorial : ℝ) * (Real.exp U * Real.exp (-c * U ^ 2)) := by ring
    _ = 3 ^ A * (k.factorial : ℝ) * Real.exp (U + (-c * U ^ 2)) := by rw [← Real.exp_add]
    _ ≤ 3 ^ A * (k.factorial : ℝ) * Real.exp (1 / (4 * c)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hq) (by positivity)

private lemma polylog_stage_one_bound
    {C_G A_G Cχ C₄ I_tail U K α₁ C_t2 : ℝ}
    (hCG : 0 < C_G) (hAG : 1 ≤ A_G)
    (hG_bd : ∀ z : ℂ, (-1 / 2 : ℝ) ≤ z.re → z.re ≤ 7 / 2 →
      ‖poleCanceledZeta z‖ ≤ C_G * (1 + |z.im|) ^ A_G)
    (hCχ : 0 < Cχ)
    (hχ_fac : ∀ s : ℂ, (1 / 2 : ℝ) ≤ s.re → s.re ≤ 2 →
      ‖2 * (2 * (π : ℂ)) ^ (-s) * Complex.Gamma s * Complex.cos (π * s / 2)‖ ≤
        Cχ * (1 + |s.im|) ^ (s.re - 1 / 2))
    (hC₄ : 0 < C₄)
    (hfourth : ∀ T : ℝ, 2 ≤ T →
      ∫ t in (-T)..T, ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 4 ≤
        C₄ * T * (Real.log T) ^ 4)
    (hItail_eq : I_tail = ∫ y : ℝ, (1 + |y|) ^ A_G * Real.exp (-(y ^ 2 / 2)))
    (hU100 : 100 ≤ U) (hK10 : 10 ≤ K) (hK_eq : K = Real.log U)
    (hα₁_eq : α₁ = 1 / 2 - 1 / K)
    (hCt2_eq : C_t2 =
      C_G * 3 ^ A_G * (⌈A_G⌉₊.factorial : ℝ) * Real.exp (1 / (4 * (1 / 8 : ℝ))) * I_tail) :
    ∫ v in U..(2 * U), ‖poleCanceledZeta ((α₁ : ℂ) + (v : ℂ) * I)‖ ≤
      6 * Real.exp 2 * Cχ * (8 * Real.exp 9 + Real.exp 9 * (6 + 96 * C₄ + C_t2)) * U * K ^ 5 := by
  have hU_pos : 0 < U := by linarith
  have hK_pos : 0 < K := by linarith
  have hinvK_pos : 0 < 1 / K := by positivity
  have hinvK_le : 1 / K ≤ 1 / 10 := one_div_le_one_div_of_le (by norm_num) hK10
  have _hα₁_nn : 0 ≤ α₁ := by rw [hα₁_eq]; linarith
  set g₁ : ℝ → ℝ := fun v ↦ ‖poleCanceledZeta ((α₁ : ℂ) + (v : ℂ) * I)‖
  have hg₁_cont : Continuous g₁ :=
    (continuous_poleCanceledZeta_line (by linarith : (-3 / 2 : ℝ) < α₁)).norm
  set g₀ : ℝ → ℝ := fun w ↦ ‖poleCanceledZeta ((1 / 2 : ℂ) + (w : ℂ) * I)‖
  have hg₀_cont : Continuous g₀ := by
    have h := (continuous_poleCanceledZeta_line (by norm_num : (-3 / 2 : ℝ) < 1 / 2)).norm
    simpa only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] using h
  have hg₀_nn : ∀ w, 0 ≤ g₀ w := fun _ ↦ norm_nonneg _
  have hg₀_bd : ∀ w, g₀ w ≤ C_G * (1 + |w|) ^ A_G := fun w ↦ by
    simpa [g₀] using hG_bd ((1 / 2 : ℂ) + (w : ℂ) * I) (by simp; norm_num) (by simp; norm_num)
  obtain ⟨hconv₀_cont, hconv₀_int⟩ := continuousOn_and_integral_gaussian_conv_le
    hCG.le (by linarith) hg₀_cont hg₀_nn hg₀_bd
    (a₁ := U) (b₁ := 2 * U) (R := U / 2) (by linarith) (by positivity)
  have hg₁_pt : ∀ v ∈ Set.Icc U (2 * U),
      g₁ v ≤ 6 * Real.exp 2 * Cχ *
        (8 * Real.exp 9 + K * Real.exp 9 * ∫ y : ℝ, g₀ (v + y) * Real.exp (-(y ^ 2))) := by
    intro v hv
    set z : ℂ := (α₁ : ℂ) + (v : ℂ) * I
    have hz1 : z ≠ 1 := fun h0 ↦ by
      have := congrArg Complex.im h0; simp [z] at this; linarith [hv.1]
    have hG_le_ζ : g₁ v ≤ ‖riemannZeta z‖ :=
      norm_poleCanceledZeta_le_norm_riemannZeta hz1 (by simp; linarith)
    set w : ℂ := 1 - z
    have hw_re : w.re = 1 / 2 + 1 / K := by simp [w, z, hα₁_eq]; ring
    have hw_im : w.im = -v := by simp [w, z]
    have hw_not_neg : ∀ n : ℕ, w ≠ -n := fun n h0 ↦ by
      have := congrArg Complex.re h0
      simp only [neg_re, natCast_re] at this
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hw_ne1 : w ≠ 1 := fun h0 ↦ by
      have := congrArg Complex.im h0; simp [hw_im] at this; linarith [hv.1]
    have hfe := riemannZeta_one_sub hw_not_neg hw_ne1
    rw [show 1 - w = z by simp [w]] at hfe
    have hχ_bd := hχ_fac w (by linarith) (by linarith)
    rw [hw_re, hw_im, abs_neg, show 1 / 2 + 1 / K - 1 / 2 = 1 / K by ring] at hχ_bd
    have hv_pow : (1 + |v|) ^ (1 / K) ≤ Real.exp 2 := by
      have hv_pos : 0 ≤ v := by linarith [hv.1]
      rw [abs_of_nonneg hv_pos]
      have hU2 : 1 + v ≤ U ^ 2 := by nlinarith [hv.2]
      calc (1 + v) ^ (1 / K) ≤ (U ^ 2) ^ (1 / K) :=
            Real.rpow_le_rpow (by positivity) hU2 hinvK_pos.le
        _ = U ^ (2 / K) := by
            rw [← Real.rpow_natCast U 2, ← Real.rpow_mul hU_pos.le]; push_cast; ring_nf
        _ = Real.exp 2 := by
            rw [Real.rpow_def_of_pos hU_pos]
            congr 1; rw [hK_eq, mul_div_assoc', mul_comm (Real.log U) 2, ← hK_eq]
            exact mul_div_cancel_right₀ (2 : ℝ) hK_pos.ne'
    have hconj_w : w = conj (((1 / 2 + 1 / K : ℝ) : ℂ) + (v : ℂ) * I) := by
      apply Complex.ext <;> simp [w, z, hα₁_eq]; ring
    have hw_conj_ne1 : ((1 / 2 + 1 / K : ℝ) : ℂ) + (v : ℂ) * I ≠ 1 := fun h0 ↦ by
      have := congrArg Complex.im h0; simp at this; linarith [hv.1]
    have hζ_conj : ‖riemannZeta w‖ =
        ‖riemannZeta (((1 / 2 + 1 / K : ℝ) : ℂ) + (v : ℂ) * I)‖ := by
      rw [hconj_w, ExplicitPrimeAbundancy.riemannZeta_conj hw_conj_ne1, Complex.norm_conj]
    have hζ_to_G : ‖riemannZeta (((1 / 2 + 1 / K : ℝ) : ℂ) + (v : ℂ) * I)‖ ≤
        6 * ‖poleCanceledZeta (((1 / 2 + 1 / K : ℝ) : ℂ) + (v : ℂ) * I)‖ :=
      norm_riemannZeta_le_six_mul_norm_poleCanceledZeta
        (by
          have hre_eq : (((1 / 2 + 1 / K : ℝ) : ℂ) + (v : ℂ) * I).re = 1 / 2 + 1 / K := by simp
          rw [hre_eq]; linarith [hinvK_pos])
        (by
          have hre_eq : (((1 / 2 + 1 / K : ℝ) : ℂ) + (v : ℂ) * I).re = 1 / 2 + 1 / K := by simp
          rw [hre_eq]; linarith [hinvK_le])
        (by
          have him_eq : (((1 / 2 + 1 / K : ℝ) : ℂ) + (v : ℂ) * I).im = v := by simp
          rw [him_eq, abs_of_pos (by linarith [hv.1])]; linarith [hv.1])
    have hG_shift := norm_poleCanceledZeta_le_gaussian_conv (α := 1 / 2) (δ := 1 / K)
      (σ := 1 / 2 + 1 / K) (by norm_num) hinvK_pos le_rfl (by linarith) v
    have hK_div : Real.exp 9 / (1 / K) = K * Real.exp 9 := by
      rw [div_eq_mul_inv, one_div, inv_inv, mul_comm]
    rw [hK_div] at hG_shift
    have hζz : ‖riemannZeta z‖ ≤ Cχ * Real.exp 2 *
        ‖riemannZeta (((1 / 2 + 1 / K : ℝ) : ℂ) + (v : ℂ) * I)‖ := by
      rw [hfe, norm_mul, hζ_conj]
      exact mul_le_mul (hχ_bd.trans (mul_le_mul_of_nonneg_left hv_pow hCχ.le))
        le_rfl (norm_nonneg _) (by positivity)
    calc g₁ v ≤ ‖riemannZeta z‖ := hG_le_ζ
      _ ≤ Cχ * Real.exp 2 * (6 * ‖poleCanceledZeta (((1 / 2 + 1 / K : ℝ) : ℂ) + (v : ℂ) * I)‖) :=
          hζz.trans (mul_le_mul_of_nonneg_left hζ_to_G (by positivity))
      _ = 6 * Real.exp 2 * Cχ *
            ‖poleCanceledZeta (((1 / 2 + 1 / K : ℝ) : ℂ) + (v : ℂ) * I)‖ := by ring
      _ ≤ 6 * Real.exp 2 * Cχ *
            (8 * Real.exp 9 + K * Real.exp 9 * ∫ y : ℝ, g₀ (v + y) * Real.exp (-(y ^ 2))) :=
          mul_le_mul_of_nonneg_left
            (by simpa [g₀, Complex.ofReal_add, Complex.ofReal_div,
              Complex.ofReal_ofNat] using hG_shift) (by positivity)
  have hg₀_int_le : ∫ w in (U - U / 2)..(2 * U + U / 2), g₀ w ≤ (3 + 48 * C₄) * U * K ^ 4 := by
    have hsub : Set.Ioc (U - U / 2) (2 * U + U / 2) ⊆ Set.Ioc (-3 * U) (3 * U) := fun w hw ↦
      ⟨by linarith [hw.1], by linarith [hw.2]⟩
    have hf4_only : Continuous (fun w : ℝ ↦ ‖riemannZeta ((1 / 2 : ℂ) + (w : ℂ) * I)‖ ^ 4) := by
      refine ((continuous_iff_continuousAt.mpr fun w ↦ ?_).norm).pow 4
      have hne : (1 / 2 : ℂ) + (w : ℂ) * I ≠ 1 := fun h0 ↦ by
        have := congrArg Complex.re h0; simp at this
      exact ContinuousAt.comp (g := riemannZeta) (f := fun u : ℝ ↦ (1 / 2 : ℂ) + (u : ℂ) * I)
        (differentiableAt_riemannZeta hne).continuousAt (by fun_prop)
    have hf4_cont :
        Continuous (fun w : ℝ ↦ 1 + ‖riemannZeta ((1 / 2 : ℂ) + (w : ℂ) * I)‖ ^ 4) :=
      continuous_const.add hf4_only
    have hpt_14 : ∀ w : ℝ, g₀ w ≤ 1 + ‖riemannZeta ((1 / 2 : ℂ) + (w : ℂ) * I)‖ ^ 4 := fun w ↦ by
      have hne : (1 / 2 : ℂ) + (w : ℂ) * I ≠ 1 := fun h0 ↦ by
        have := congrArg Complex.re h0; simp at this
      have hle : g₀ w ≤ ‖riemannZeta ((1 / 2 : ℂ) + (w : ℂ) * I)‖ :=
        norm_poleCanceledZeta_le_norm_riemannZeta hne (by simp; norm_num)
      set r : ℝ := ‖riemannZeta ((1 / 2 : ℂ) + (w : ℂ) * I)‖
      have hr : r ≤ 1 + r ^ 4 := by
        rcases le_total r 1 with h1 | h1
        · linarith [pow_nonneg (norm_nonneg (riemannZeta ((1 / 2 : ℂ) + (w : ℂ) * I))) 4]
        · have : r ≤ r ^ 4 := by
            calc r = r ^ 1 := (pow_one r).symm
              _ ≤ r ^ 4 := pow_le_pow_right₀ h1 (by omega)
          linarith
      exact hle.trans hr
    have h1 : ∫ w in (U - U / 2)..(2 * U + U / 2), g₀ w ≤
        ∫ w in (-3 * U)..(3 * U), (1 + ‖riemannZeta ((1 / 2 : ℂ) + (w : ℂ) * I)‖ ^ 4) := by
      calc ∫ w in (U - U / 2)..(2 * U + U / 2), g₀ w
          ≤ ∫ w in (U - U / 2)..(2 * U + U / 2),
              (1 + ‖riemannZeta ((1 / 2 : ℂ) + (w : ℂ) * I)‖ ^ 4) :=
            intervalIntegral.integral_mono_on (by linarith) (hg₀_cont.intervalIntegrable _ _)
              (hf4_cont.intervalIntegrable _ _) fun w _ ↦ hpt_14 w
        _ = ∫ w in Set.Ioc (U - U / 2) (2 * U + U / 2),
              (1 + ‖riemannZeta ((1 / 2 : ℂ) + (w : ℂ) * I)‖ ^ 4) :=
            intervalIntegral.integral_of_le (by linarith)
        _ ≤ ∫ w in Set.Ioc (-3 * U) (3 * U),
              (1 + ‖riemannZeta ((1 / 2 : ℂ) + (w : ℂ) * I)‖ ^ 4) :=
            setIntegral_mono_set (hf4_cont.continuousOn.integrableOn_Icc.mono_set
              Set.Ioc_subset_Icc_self) (Eventually.of_forall fun _ ↦ by positivity)
              (Eventually.of_forall hsub)
        _ = ∫ w in (-3 * U)..(3 * U),
              (1 + ‖riemannZeta ((1 / 2 : ℂ) + (w : ℂ) * I)‖ ^ 4) :=
            (intervalIntegral.integral_of_le (by linarith)).symm
    have h2 : ∫ w in (-3 * U)..(3 * U), (1 + ‖riemannZeta ((1 / 2 : ℂ) + (w : ℂ) * I)‖ ^ 4) ≤
        6 * U + C₄ * (3 * U) * (Real.log (3 * U)) ^ 4 := by
      rw [intervalIntegral.integral_add intervalIntegrable_const
        (hf4_only.intervalIntegrable _ _), intervalIntegral.integral_const, smul_eq_mul]
      have h4 := hfourth (3 * U) (by linarith)
      rw [neg_mul] at *
      linarith
    have hlog3U : Real.log (3 * U) ≤ 2 * K := by
      have h3U : 3 * U ≤ U ^ 2 := by nlinarith
      calc Real.log (3 * U) ≤ Real.log (U ^ 2) := Real.log_le_log (by positivity) h3U
        _ = 2 * K := by rw [Real.log_pow, hK_eq]; push_cast; ring
    have hK4_ge2 : 2 ≤ K ^ 4 := by
      have : (10 : ℝ) ^ 4 ≤ K ^ 4 := pow_le_pow_left₀ (by norm_num) hK10 4
      linarith
    have hpow4 : (Real.log (3 * U)) ^ 4 ≤ 16 * K ^ 4 := by
      have hnn : 0 ≤ Real.log (3 * U) := Real.log_nonneg (by linarith)
      calc (Real.log (3 * U)) ^ 4 ≤ (2 * K) ^ 4 := pow_le_pow_left₀ hnn hlog3U 4
        _ = 16 * K ^ 4 := by ring
    have hpow4' : C₄ * (3 * U) * (Real.log (3 * U)) ^ 4 ≤ 48 * C₄ * U * K ^ 4 := by
      calc C₄ * (3 * U) * (Real.log (3 * U)) ^ 4
          ≤ C₄ * (3 * U) * (16 * K ^ 4) := by gcongr
        _ = 48 * C₄ * U * K ^ 4 := by ring
    have h6U : 6 * U ≤ 3 * U * K ^ 4 := by nlinarith
    calc ∫ w in (U - U / 2)..(2 * U + U / 2), g₀ w
        ≤ 6 * U + C₄ * (3 * U) * (Real.log (3 * U)) ^ 4 := h1.trans h2
      _ ≤ 3 * U * K ^ 4 + 48 * C₄ * U * K ^ 4 := by linarith
      _ = (3 + 48 * C₄) * U * K ^ 4 := by ring
  have hconv₀_int_le :
      ∫ v in U..(2 * U), (∫ y : ℝ, g₀ (v + y) * Real.exp (-(y ^ 2))) ≤
        (6 + 96 * C₄ + C_t2) * U * K ^ 4 := by
    have hB0 : max |U| |2 * U| = 2 * U := by
      rw [abs_of_pos hU_pos, abs_of_pos (by linarith), max_eq_right (by linarith)]
    have htail0 : (2 * U - U) * C_G * (1 + max |U| |2 * U|) ^ A_G * I_tail *
        Real.exp (-((U / 2) ^ 2 / 2)) ≤ C_t2 * U * K ^ 4 := by
      have hrexp : (1 + 2 * U) ^ A_G * Real.exp (-(1 / 8 : ℝ) * U ^ 2) ≤
          3 ^ A_G * (⌈A_G⌉₊.factorial : ℝ) * Real.exp (1 / (4 * (1 / 8 : ℝ))) :=
        rpow_mul_exp_neg_div_le A_G (1 / 8) (by linarith) (by norm_num) (by linarith)
      have h1K4 : 1 ≤ K ^ 4 := by
        have : (10 : ℝ) ^ 4 ≤ K ^ 4 := pow_le_pow_left₀ (by norm_num) hK10 4
        linarith
      have hItail_nn : 0 ≤ I_tail := by
        rw [hItail_eq]; exact integral_nonneg fun _ ↦ by positivity
      rw [hB0, show -((U / 2) ^ 2 / 2) = -(1 / 8 : ℝ) * U ^ 2 by ring]
      calc (2 * U - U) * C_G * (1 + 2 * U) ^ A_G * I_tail * Real.exp (-(1 / 8 : ℝ) * U ^ 2)
          = U * (C_G * ((1 + 2 * U) ^ A_G * Real.exp (-(1 / 8 : ℝ) * U ^ 2)) * I_tail) := by ring
        _ ≤ U * (C_G * (3 ^ A_G * (⌈A_G⌉₊.factorial : ℝ) *
              Real.exp (1 / (4 * (1 / 8 : ℝ)))) * I_tail) := by gcongr
        _ = C_t2 * U := by rw [hCt2_eq]; ring
        _ ≤ C_t2 * U * K ^ 4 := by
            have hCt2_nn : 0 ≤ C_t2 := by rw [hCt2_eq]; positivity
            exact le_mul_of_one_le_right (mul_nonneg hCt2_nn hU_pos.le) h1K4
    have _h1 : 2 * ∫ w in (U - U / 2)..(2 * U + U / 2), g₀ w ≤ (6 + 96 * C₄) * U * K ^ 4 := by
      linarith [hg₀_int_le]
    have h0 := hconv₀_int
    rw [← hItail_eq] at h0
    linarith
  have hconv₀_ii :
      IntervalIntegrable (fun v : ℝ ↦ ∫ y : ℝ, g₀ (v + y) * Real.exp (-(y ^ 2))) volume
        U (2 * U) :=
    hconv₀_cont.intervalIntegrable_of_Icc (by linarith)
  have hrhs_ii : IntervalIntegrable (fun v : ℝ ↦
      6 * Real.exp 2 * Cχ * (8 * Real.exp 9 + K * Real.exp 9 *
        ∫ y : ℝ, g₀ (v + y) * Real.exp (-(y ^ 2)))) volume U (2 * U) :=
    (intervalIntegrable_const.add (hconv₀_ii.const_mul (K * Real.exp 9))).const_mul _
  have hmono := intervalIntegral.integral_mono_on (by linarith : U ≤ 2 * U)
    (hg₁_cont.intervalIntegrable _ _) hrhs_ii fun v hv ↦ hg₁_pt v hv
  have heval : ∫ v in U..(2 * U),
      6 * Real.exp 2 * Cχ * (8 * Real.exp 9 + K * Real.exp 9 *
        ∫ y : ℝ, g₀ (v + y) * Real.exp (-(y ^ 2))) =
      6 * Real.exp 2 * Cχ * (8 * Real.exp 9 * U + K * Real.exp 9 *
        ∫ v in U..(2 * U), (∫ y : ℝ, g₀ (v + y) * Real.exp (-(y ^ 2)))) := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add intervalIntegrable_const (hconv₀_ii.const_mul _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, smul_eq_mul]
    ring
  rw [heval] at hmono
  have hK5 : 1 ≤ K ^ 5 := by
    have : (10 : ℝ) ^ 5 ≤ K ^ 5 := pow_le_pow_left₀ (by norm_num) hK10 5
    linarith
  have h8U : 8 * Real.exp 9 * U ≤ 8 * Real.exp 9 * U * K ^ 5 := by
    calc 8 * Real.exp 9 * U = 8 * Real.exp 9 * U * 1 := (mul_one _).symm
      _ ≤ 8 * Real.exp 9 * U * K ^ 5 := by gcongr
  have hprod_le : K * Real.exp 9 *
      ∫ v in U..(2 * U), (∫ y : ℝ, g₀ (v + y) * Real.exp (-(y ^ 2))) ≤
      Real.exp 9 * (6 + 96 * C₄ + C_t2) * U * K ^ 5 := by
    calc K * Real.exp 9 * ∫ v in U..(2 * U), (∫ y : ℝ, g₀ (v + y) * Real.exp (-(y ^ 2)))
        ≤ K * Real.exp 9 * ((6 + 96 * C₄ + C_t2) * U * K ^ 4) := by gcongr
      _ = Real.exp 9 * (6 + 96 * C₄ + C_t2) * U * K ^ 5 := by ring
  calc ∫ v in U..(2 * U), g₁ v
      ≤ 6 * Real.exp 2 * Cχ * (8 * Real.exp 9 * U + K * Real.exp 9 *
          ∫ v in U..(2 * U), (∫ y : ℝ, g₀ (v + y) * Real.exp (-(y ^ 2)))) := hmono
    _ ≤ 6 * Real.exp 2 * Cχ *
          (8 * Real.exp 9 * U * K ^ 5 + Real.exp 9 * (6 + 96 * C₄ + C_t2) * U * K ^ 5) := by
        gcongr
    _ = 6 * Real.exp 2 * Cχ * (8 * Real.exp 9 + Real.exp 9 * (6 + 96 * C₄ + C_t2)) *
          U * K ^ 5 := by ring

private lemma exists_good_horizontal_height_polylog_aux
    {C_G A_G Cχ C₄ I_tail C_t1 C_t2 C_mid C₀ : ℝ}
    (hCG : 0 < C_G) (hAG : 1 ≤ A_G)
    (hG_bd : ∀ z : ℂ, (-1 / 2 : ℝ) ≤ z.re → z.re ≤ 7 / 2 →
      ‖poleCanceledZeta z‖ ≤ C_G * (1 + |z.im|) ^ A_G)
    (hCχ : 0 < Cχ)
    (hχ_fac : ∀ s : ℂ, (1 / 2 : ℝ) ≤ s.re → s.re ≤ 2 →
      ‖2 * (2 * (π : ℂ)) ^ (-s) * Complex.Gamma s * Complex.cos (π * s / 2)‖ ≤
        Cχ * (1 + |s.im|) ^ (s.re - 1 / 2))
    (hC₄ : 0 < C₄)
    (hfourth : ∀ T : ℝ, 2 ≤ T →
      ∫ t in (-T)..T, ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 4 ≤
        C₄ * T * (Real.log T) ^ 4)
    (hItail_eq : I_tail = ∫ y : ℝ, (1 + |y|) ^ A_G * Real.exp (-(y ^ 2 / 2)))
    (hItail_nn : 0 ≤ I_tail)
    (hCt1_eq : C_t1 =
      C_G * 3 ^ A_G * (⌈A_G⌉₊.factorial : ℝ) * Real.exp (1 / (4 * (1 / 32 : ℝ))) * I_tail)
    (hCt2_eq : C_t2 =
      C_G * 3 ^ A_G * (⌈A_G⌉₊.factorial : ℝ) * Real.exp (1 / (4 * (1 / 8 : ℝ))) * I_tail)
    (hCmid_eq : C_mid = 1 + 24 * Real.exp 2 * Cχ *
      (8 * Real.exp 9 + Real.exp 9 * (12 + 96 * C₄ + C_t2)) + C_t1)
    (hC0_eq : C₀ = 6 * (8 * Real.exp 9 + 16 * Real.exp 9 * C_mid + 1)) :
    ∃ U₁ : ℝ, 2 ≤ U₁ ∧ ∀ {U : ℝ}, U₁ ≤ U →
      ∃ Tstar ∈ Set.Ioo U (2 * U), ∀ σ : ℝ, 1 / 2 ≤ σ →
        ‖riemannZeta ((σ : ℂ) + (Tstar : ℂ) * Complex.I)‖ ≤ C₀ * (Real.log U) ^ 6 ∧
        ‖riemannZeta ((σ : ℂ) - (Tstar : ℂ) * Complex.I)‖ ≤ C₀ * (Real.log U) ^ 6 := by
  have hCt1_nn : 0 ≤ C_t1 := by rw [hCt1_eq]; positivity
  have hCt2_nn : 0 ≤ C_t2 := by rw [hCt2_eq]; positivity
  have hCmid_ge : 1 ≤ C_mid := by
    rw [hCmid_eq]
    have hnn : 0 ≤ 24 * Real.exp 2 * Cχ *
        (8 * Real.exp 9 + Real.exp 9 * (12 + 96 * C₄ + C_t2)) := by positivity
    linarith
  have hCmid_nn : 0 ≤ C_mid := by linarith
  let U₁ : ℝ := Real.exp 10
  have hU₁_ge100 : 100 ≤ U₁ := by
    dsimp only [U₁]
    have he1 : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have he2 : (7 : ℝ) < Real.exp 2 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith
    have he5 : (100 : ℝ) < Real.exp 5 := by
      rw [show (5 : ℝ) = 2 + 2 + 1 by norm_num, Real.exp_add, Real.exp_add]; nlinarith
    have h510 : Real.exp 5 ≤ Real.exp 10 := Real.exp_le_exp.mpr (by norm_num)
    linarith
  refine ⟨U₁, by linarith, fun {U} hU ↦ ?_⟩
  have hU100 : 100 ≤ U := hU₁_ge100.trans hU
  have hU_pos : 0 < U := by linarith
  set K : ℝ := Real.log U
  have hK10 : 10 ≤ K := by
    dsimp only [K]
    have := Real.log_le_log (Real.exp_pos 10) hU
    rwa [Real.log_exp] at this
  have _hK_pos : 0 < K := by linarith
  have hinvK_pos : 0 < 1 / K := by positivity
  have hinvK_le : 1 / K ≤ 1 / 10 := one_div_le_one_div_of_le (by norm_num) hK10
  set α₁ : ℝ := 1 / 2 - 1 / K
  have hα₁_nn : 0 ≤ α₁ := by dsimp only [α₁]; linarith
  set g₁ : ℝ → ℝ := fun v ↦ ‖poleCanceledZeta ((α₁ : ℂ) + (v : ℂ) * I)‖
  have hg₁_cont : Continuous g₁ :=
    (continuous_poleCanceledZeta_line (by linarith : (-3 / 2 : ℝ) < α₁)).norm
  have hg₁_nn : ∀ v, 0 ≤ g₁ v := fun _ ↦ norm_nonneg _
  have hg₁_bd : ∀ v, g₁ v ≤ C_G * (1 + |v|) ^ A_G := fun v ↦ by
    simpa [g₁] using hG_bd ((α₁ : ℂ) + (v : ℂ) * I) (by simp; linarith)
      (by simp; dsimp only [α₁]; linarith)
  obtain ⟨hconv₁_cont, hconv₁_int⟩ := continuousOn_and_integral_gaussian_conv_le
    hCG.le (by linarith) hg₁_cont hg₁_nn hg₁_bd
    (a₁ := 5 * U / 4) (b₁ := 7 * U / 4) (R := U / 4) (by linarith) (by positivity)
  set M_fn : ℝ → ℝ := fun t ↦ 8 * Real.exp 9 +
    K * Real.exp 9 * ∫ y : ℝ, g₁ (t + y) * Real.exp (-(y ^ 2))
  have hM_cont : ContinuousOn M_fn (Set.Icc (5 * U / 4) (7 * U / 4)) :=
    continuousOn_const.add (continuousOn_const.mul hconv₁_cont)
  have hne_Icc : (Set.Icc (5 * U / 4) (7 * U / 4)).Nonempty :=
    Set.nonempty_Icc.mpr (by linarith)
  obtain ⟨Tstar, hT_mem, hT_min⟩ := isCompact_Icc.exists_isMinOn hne_Icc hM_cont
  have hT_Ioo : Tstar ∈ Set.Ioo U (2 * U) := ⟨by linarith [hT_mem.1], by linarith [hT_mem.2]⟩
  have hg₁_int_le : ∫ v in U..(2 * U), g₁ v ≤
      6 * Real.exp 2 * Cχ * (8 * Real.exp 9 + Real.exp 9 * (6 + 96 * C₄ + C_t2)) * U * K ^ 5 :=
    polylog_stage_one_bound hCG hAG hG_bd hCχ hχ_fac hC₄ hfourth hItail_eq hU100 hK10 rfl rfl
      hCt2_eq
  have hconv₁_int_le :
      ∫ τ in (5 * U / 4)..(7 * U / 4), (∫ y : ℝ, g₁ (τ + y) * Real.exp (-(y ^ 2))) ≤
        (12 * Real.exp 2 * Cχ * (8 * Real.exp 9 + Real.exp 9 * (6 + 96 * C₄ + C_t2)) + C_t1) *
          U * K ^ 5 := by
    have hB1 : max |5 * U / 4| |7 * U / 4| ≤ 2 * U := by
      rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]
      exact max_le (by linarith) (by linarith)
    have htail1 : (7 * U / 4 - 5 * U / 4) * C_G * (1 + max |5 * U / 4| |7 * U / 4|) ^ A_G *
        I_tail * Real.exp (-((U / 4) ^ 2 / 2)) ≤ C_t1 * U * K ^ 5 := by
      have hrexp : (1 + 2 * U) ^ A_G * Real.exp (-(1 / 32 : ℝ) * U ^ 2) ≤
          3 ^ A_G * (⌈A_G⌉₊.factorial : ℝ) * Real.exp (1 / (4 * (1 / 32 : ℝ))) :=
        rpow_mul_exp_neg_div_le A_G (1 / 32) (by linarith) (by norm_num) (by linarith)
      have h1K5 : 1 ≤ K ^ 5 := by
        have : (10 : ℝ) ^ 5 ≤ K ^ 5 := pow_le_pow_left₀ (by norm_num) hK10 5
        linarith
      have hpow_B : (1 + max |5 * U / 4| |7 * U / 4|) ^ A_G ≤ (1 + 2 * U) ^ A_G :=
        Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)
      rw [show -((U / 4) ^ 2 / 2) = -(1 / 32 : ℝ) * U ^ 2 by ring]
      calc (7 * U / 4 - 5 * U / 4) * C_G * (1 + max |5 * U / 4| |7 * U / 4|) ^ A_G *
              I_tail * Real.exp (-(1 / 32 : ℝ) * U ^ 2)
          ≤ U * (C_G * ((1 + 2 * U) ^ A_G * Real.exp (-(1 / 32 : ℝ) * U ^ 2)) * I_tail) := by
            have hnn : 0 ≤ C_G * I_tail * Real.exp (-(1 / 32 : ℝ) * U ^ 2) := by positivity
            calc (7 * U / 4 - 5 * U / 4) * C_G * (1 + max |5 * U / 4| |7 * U / 4|) ^ A_G *
                  I_tail * Real.exp (-(1 / 32 : ℝ) * U ^ 2)
                = (7 * U / 4 - 5 * U / 4) * (1 + max |5 * U / 4| |7 * U / 4|) ^ A_G *
                    (C_G * I_tail * Real.exp (-(1 / 32 : ℝ) * U ^ 2)) := by ring
              _ ≤ U * (1 + 2 * U) ^ A_G *
                    (C_G * I_tail * Real.exp (-(1 / 32 : ℝ) * U ^ 2)) :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul (by linarith) hpow_B (by positivity) (by linarith)) hnn
              _ = U * (C_G * ((1 + 2 * U) ^ A_G * Real.exp (-(1 / 32 : ℝ) * U ^ 2)) * I_tail) := by
                  ring
        _ ≤ U * (C_G * (3 ^ A_G * (⌈A_G⌉₊.factorial : ℝ) *
              Real.exp (1 / (4 * (1 / 32 : ℝ)))) * I_tail) := by gcongr
        _ = C_t1 * U * 1 := by rw [hCt1_eq]; ring
        _ ≤ C_t1 * U * K ^ 5 := by gcongr
    have h1 : 2 * ∫ v in (5 * U / 4 - U / 4)..(7 * U / 4 + U / 4), g₁ v ≤
        12 * Real.exp 2 * Cχ *
          (8 * Real.exp 9 + Real.exp 9 * (6 + 96 * C₄ + C_t2)) * U * K ^ 5 := by
      have heq1 : 5 * U / 4 - U / 4 = U := by ring
      have heq2 : 7 * U / 4 + U / 4 = 2 * U := by ring
      rw [heq1, heq2]
      calc 2 * ∫ v in U..(2 * U), g₁ v
          ≤ 2 * (6 * Real.exp 2 * Cχ * (8 * Real.exp 9 + Real.exp 9 * (6 + 96 * C₄ + C_t2)) *
              U * K ^ 5) := mul_le_mul_of_nonneg_left hg₁_int_le zero_le_two
        _ = 12 * Real.exp 2 * Cχ * (8 * Real.exp 9 + Real.exp 9 * (6 + 96 * C₄ + C_t2)) *
              U * K ^ 5 := by ring
    have h0 := hconv₁_int
    rw [← hItail_eq] at h0
    calc ∫ τ in (5 * U / 4)..(7 * U / 4), (∫ y : ℝ, g₁ (τ + y) * Real.exp (-(y ^ 2)))
        ≤ (2 * ∫ v in (5 * U / 4 - U / 4)..(7 * U / 4 + U / 4), g₁ v) +
            (7 * U / 4 - 5 * U / 4) * C_G * (1 + max |5 * U / 4| |7 * U / 4|) ^ A_G *
              I_tail * Real.exp (-((U / 4) ^ 2 / 2)) := h0
      _ ≤ 12 * Real.exp 2 * Cχ * (8 * Real.exp 9 + Real.exp 9 * (6 + 96 * C₄ + C_t2)) *
              U * K ^ 5 + C_t1 * U * K ^ 5 := add_le_add h1 htail1
      _ = (12 * Real.exp 2 * Cχ * (8 * Real.exp 9 + Real.exp 9 * (6 + 96 * C₄ + C_t2)) + C_t1) *
            U * K ^ 5 := by ring
  have hM_avg : (U / 2) * M_fn Tstar ≤ (8 * Real.exp 9 * C_mid) * U * K ^ 6 := by
    have hconv₁_ii : IntervalIntegrable
        (fun t : ℝ ↦ ∫ y : ℝ, g₁ (t + y) * Real.exp (-(y ^ 2))) volume
        (5 * U / 4) (7 * U / 4) :=
      hconv₁_cont.intervalIntegrable_of_Icc (by linarith)
    have hM_ii : IntervalIntegrable M_fn volume (5 * U / 4) (7 * U / 4) :=
      intervalIntegrable_const.add (hconv₁_ii.const_mul (K * Real.exp 9))
    have hmin_le : (U / 2) * M_fn Tstar ≤ ∫ t in (5 * U / 4)..(7 * U / 4), M_fn t := by
      have h1 : (U / 2) * M_fn Tstar = ∫ _ in (5 * U / 4)..(7 * U / 4), M_fn Tstar := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      rw [h1]
      exact intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const hM_ii
        fun t ht ↦ hT_min ht
    have hM_int : ∫ t in (5 * U / 4)..(7 * U / 4), M_fn t =
        4 * Real.exp 9 * U +
          K * Real.exp 9 * ∫ t in (5 * U / 4)..(7 * U / 4),
            (∫ y : ℝ, g₁ (t + y) * Real.exp (-(y ^ 2))) := by
      have hM_eq : ∫ t in (5 * U / 4)..(7 * U / 4), M_fn t =
          ∫ t in (5 * U / 4)..(7 * U / 4),
            (8 * Real.exp 9 + K * Real.exp 9 * ∫ y : ℝ, g₁ (t + y) * Real.exp (-(y ^ 2))) := rfl
      rw [hM_eq, intervalIntegral.integral_add intervalIntegrable_const (hconv₁_ii.const_mul _),
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul, smul_eq_mul]
      ring
    have hK6 : 1 ≤ K ^ 6 := by
      have : (10 : ℝ) ^ 6 ≤ K ^ 6 := pow_le_pow_left₀ (by norm_num) hK10 6
      linarith
    have hfirst : 4 * Real.exp 9 * U ≤ 4 * Real.exp 9 * C_mid * U * K ^ 6 := by
      calc 4 * Real.exp 9 * U = 4 * Real.exp 9 * 1 * U * 1 := by ring
        _ ≤ 4 * Real.exp 9 * C_mid * U * K ^ 6 := by gcongr
    have hCmid_ub : 12 * Real.exp 2 * Cχ * (8 * Real.exp 9 + Real.exp 9 * (6 + 96 * C₄ + C_t2)) +
        C_t1 ≤ C_mid := by
      rw [hCmid_eq]
      have hnn : 0 ≤ Real.exp 2 * Cχ * Real.exp 9 := by positivity
      have _h6_12 : 6 + 96 * C₄ + C_t2 ≤ 12 + 96 * C₄ + C_t2 := by linarith
      nlinarith
    have hsecond : K * Real.exp 9 *
        ∫ t in (5 * U / 4)..(7 * U / 4), (∫ y : ℝ, g₁ (t + y) * Real.exp (-(y ^ 2))) ≤
        4 * Real.exp 9 * C_mid * U * K ^ 6 := by
      calc K * Real.exp 9 *
            ∫ t in (5 * U / 4)..(7 * U / 4), (∫ y : ℝ, g₁ (t + y) * Real.exp (-(y ^ 2)))
          ≤ K * Real.exp 9 *
              ((12 * Real.exp 2 * Cχ * (8 * Real.exp 9 + Real.exp 9 * (6 + 96 * C₄ + C_t2)) +
                C_t1) * U * K ^ 5) := by gcongr
        _ ≤ K * Real.exp 9 * (C_mid * U * K ^ 5) := by gcongr
        _ = Real.exp 9 * C_mid * U * K ^ 6 := by ring
        _ ≤ 4 * Real.exp 9 * C_mid * U * K ^ 6 := by
            have hnn : 0 ≤ Real.exp 9 * C_mid * U * K ^ 6 := by positivity
            linarith
    calc (U / 2) * M_fn Tstar ≤ ∫ t in (5 * U / 4)..(7 * U / 4), M_fn t := hmin_le
      _ = 4 * Real.exp 9 * U + K * Real.exp 9 *
            ∫ t in (5 * U / 4)..(7 * U / 4), (∫ y : ℝ, g₁ (t + y) * Real.exp (-(y ^ 2))) := hM_int
      _ ≤ 4 * Real.exp 9 * C_mid * U * K ^ 6 + 4 * Real.exp 9 * C_mid * U * K ^ 6 :=
          add_le_add hfirst hsecond
      _ = (8 * Real.exp 9 * C_mid) * U * K ^ 6 := by ring
  have hM_Tstar : M_fn Tstar ≤ 16 * Real.exp 9 * C_mid * K ^ 6 := by
    have hM_mul : U * M_fn Tstar ≤ U * (16 * Real.exp 9 * C_mid * K ^ 6) := by linarith
    exact le_of_mul_le_mul_left hM_mul hU_pos
  refine ⟨Tstar, hT_Ioo, fun σ hσ ↦ ?_⟩
  have hpos_bd : ‖riemannZeta ((σ : ℂ) + (Tstar : ℂ) * Complex.I)‖ ≤ C₀ * K ^ 6 := by
    rcases le_total σ (5 / 2 : ℝ) with hσ_le | hσ_gt
    · have hG := norm_poleCanceledZeta_le_gaussian_conv (α := α₁) (δ := 1 / K) (σ := σ)
        hα₁_nn hinvK_pos (by dsimp only [α₁]; linarith) hσ_le Tstar
      have hK_div : Real.exp 9 / (1 / K) = K * Real.exp 9 := by
        rw [div_eq_mul_inv, one_div, inv_inv, mul_comm]
      rw [hK_div] at hG
      have hG_le_M : ‖poleCanceledZeta ((σ : ℂ) + (Tstar : ℂ) * I)‖ ≤ M_fn Tstar := by
        simpa [M_fn, g₁] using hG
      have hζ_to_G : ‖riemannZeta ((σ : ℂ) + (Tstar : ℂ) * I)‖ ≤
          6 * ‖poleCanceledZeta ((σ : ℂ) + (Tstar : ℂ) * I)‖ :=
        norm_riemannZeta_le_six_mul_norm_poleCanceledZeta (by simp; linarith) (by simp; linarith)
          (by
            simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
              add_zero, zero_add]
            rw [abs_of_pos (by linarith [hT_Ioo.1])]
            linarith [hT_Ioo.1])
      have h1K6 : 1 ≤ K ^ 6 := by
        have : (10 : ℝ) ^ 6 ≤ K ^ 6 := pow_le_pow_left₀ (by norm_num) hK10 6
        linarith
      have hM_le : M_fn Tstar ≤ (8 * Real.exp 9 + 16 * Real.exp 9 * C_mid + 1) * K ^ 6 := by
        have hnn : 0 ≤ Real.exp 9 := (Real.exp_pos 9).le
        have _hcm : 0 ≤ C_mid := hCmid_nn
        have h9_1 : 0 ≤ (8 * Real.exp 9 + 1) * (K ^ 6 - 1) :=
          mul_nonneg (by positivity) (sub_nonneg.mpr h1K6)
        linarith
      calc ‖riemannZeta ((σ : ℂ) + (Tstar : ℂ) * I)‖
          ≤ 6 * M_fn Tstar := hζ_to_G.trans (mul_le_mul_of_nonneg_left hG_le_M (by norm_num))
        _ ≤ 6 * ((8 * Real.exp 9 + 16 * Real.exp 9 * C_mid + 1) * K ^ 6) := by gcongr
        _ = C₀ * K ^ 6 := by rw [hC0_eq]; ring
    · have hζ := ExplicitPrimeAbundancy.norm_riemannZeta_le_two_of_two_le_re
        (s := (σ : ℂ) + (Tstar : ℂ) * I) (by simp; linarith)
      have hK6 : 1 ≤ K ^ 6 := by
        have : (10 : ℝ) ^ 6 ≤ K ^ 6 := pow_le_pow_left₀ (by norm_num) hK10 6
        linarith
      have h2_le_C0 : 2 ≤ C₀ := by
        rw [hC0_eq]
        have _he9 : 0 ≤ Real.exp 9 := (Real.exp_pos 9).le
        have he9_1 : 1 ≤ Real.exp 9 := Real.one_le_exp (by norm_num)
        have hcm_prod : 0 ≤ 16 * Real.exp 9 * C_mid := mul_nonneg (by positivity) hCmid_nn
        calc (2 : ℝ) ≤ 6 * (8 * 1 + 0 + 1) := by norm_num
          _ ≤ 6 * (8 * Real.exp 9 + 16 * Real.exp 9 * C_mid + 1) := by linarith [he9_1, hcm_prod]
      calc ‖riemannZeta ((σ : ℂ) + (Tstar : ℂ) * I)‖ ≤ 2 := hζ
        _ ≤ C₀ * 1 := by linarith only [h2_le_C0]
        _ ≤ C₀ * K ^ 6 := mul_le_mul_of_nonneg_left hK6 (by linarith only [h2_le_C0])
  refine ⟨hpos_bd, ?_⟩
  have hconj : (σ : ℂ) - (Tstar : ℂ) * I = conj ((σ : ℂ) + (Tstar : ℂ) * I) := by
    apply Complex.ext <;> simp
  have hne1 : (σ : ℂ) + (Tstar : ℂ) * I ≠ 1 := fun h0 ↦ by
    have := congrArg Complex.im h0; simp at this; linarith [hT_Ioo.1]
  rw [hconj, ExplicitPrimeAbundancy.riemannZeta_conj hne1, Complex.norm_conj]
  exact hpos_bd

/-- **Polylogarithmic good horizontal contour height in `(U, 2 * U)`**: there exist constants
`U₁ ≥ 2` and `C₀ > 0` such that for every `U ≥ U₁`, there exists `Tstar ∈ Set.Ioo U (2 * U)`
satisfying `‖ζ(σ ± i Tstar)‖ ≤ C₀ * (Real.log U) ^ 6` for all `σ ≥ 1 / 2` (proved under
standard Lean axioms). -/
theorem exists_good_horizontal_height_polylog :
    ∃ U₁ C₀ : ℝ, 2 ≤ U₁ ∧ 0 < C₀ ∧ ∀ {U : ℝ}, U₁ ≤ U →
      ∃ Tstar ∈ Set.Ioo U (2 * U), ∀ σ : ℝ, 1 / 2 ≤ σ →
        ‖riemannZeta ((σ : ℂ) + (Tstar : ℂ) * Complex.I)‖ ≤ C₀ * (Real.log U) ^ 6 ∧
        ‖riemannZeta ((σ : ℂ) - (Tstar : ℂ) * Complex.I)‖ ≤ C₀ * (Real.log U) ^ 6 := by
  obtain ⟨C_G, A_G, hCG, hAG, hG_bd⟩ := exists_norm_poleCanceledZeta_le_on_strip
  obtain ⟨Cχ, hCχ, hχ_fac⟩ := _root_.RiemannZeta.exists_norm_chi_factor_le (B := 2) (by norm_num)
  obtain ⟨C₄, hC₄, hfourth⟩ := _root_.RiemannZeta.exists_integral_norm_riemannZeta_pow_four_le
  set I_tail : ℝ := ∫ y : ℝ, (1 + |y|) ^ A_G * Real.exp (-(y ^ 2 / 2))
  have hItail_nn : 0 ≤ I_tail := integral_nonneg fun _ ↦ by positivity
  set C_t1 : ℝ :=
    C_G * 3 ^ A_G * (⌈A_G⌉₊.factorial : ℝ) * Real.exp (1 / (4 * (1 / 32 : ℝ))) * I_tail
  set C_t2 : ℝ :=
    C_G * 3 ^ A_G * (⌈A_G⌉₊.factorial : ℝ) * Real.exp (1 / (4 * (1 / 8 : ℝ))) * I_tail
  set C_mid : ℝ := 1 + 24 * Real.exp 2 * Cχ *
    (8 * Real.exp 9 + Real.exp 9 * (12 + 96 * C₄ + C_t2)) + C_t1
  set C₀ : ℝ := 6 * (8 * Real.exp 9 + 16 * Real.exp 9 * C_mid + 1)
  obtain ⟨U₁, hU₁, hbound⟩ := exists_good_horizontal_height_polylog_aux hCG hAG hG_bd hCχ hχ_fac
    hC₄ hfourth rfl hItail_nn rfl rfl rfl rfl
  exact ⟨U₁, C₀, hU₁, by positivity, hbound⟩

/-- **Ramachandra–Sankaranarayanan horizontal contour height**: for every `C > 0`, there exists
`U₀ ≥ 2` such that every dyadic window `(U, 2 * U)` (`U ≥ U₀`) contains a height `Tstar` on which
`‖ζ(σ ± i Tstar)‖ ≤ exp (C * (log log U)^2)` uniformly for all `σ ≥ 1 / 2` (proved under standard
Lean axioms). -/
theorem exists_good_horizontal_height_in_Ioo {C : ℝ} (hC : 0 < C) :
    ∃ U₀ : ℝ, 2 ≤ U₀ ∧ ∀ {U : ℝ}, U₀ ≤ U →
      ∃ Tstar ∈ Set.Ioo U (2 * U), ∀ σ : ℝ, 1 / 2 ≤ σ →
        ‖riemannZeta ((σ : ℂ) + (Tstar : ℂ) * Complex.I)‖ ≤
          Real.exp (C * (Real.log (Real.log U)) ^ 2) ∧
        ‖riemannZeta ((σ : ℂ) - (Tstar : ℂ) * Complex.I)‖ ≤
          Real.exp (C * (Real.log (Real.log U)) ^ 2) := by
  obtain ⟨U₁, C₀, hU₁, hC₀, hpoly⟩ := exists_good_horizontal_height_polylog
  set L₀ : ℝ := max 4 ((6 + |Real.log C₀| + 1) / C + 1)
  have hL₀_ge : 4 ≤ L₀ := le_max_left _ _
  have _hL₀_pos : 0 < L₀ := by linarith
  set U₀ : ℝ := max U₁ (Real.exp (Real.exp L₀))
  have hU₀_ge2 : 2 ≤ U₀ := hU₁.trans (le_max_left _ _)
  refine ⟨U₀, hU₀_ge2, fun {U} hU ↦ ?_⟩
  have hU_ge1 : U₁ ≤ U := (le_max_left _ _).trans hU
  obtain ⟨Tstar, hT_mem, hT_bd⟩ := hpoly hU_ge1
  refine ⟨Tstar, hT_mem, fun σ hσ ↦ ?_⟩
  have hU_exp : Real.exp (Real.exp L₀) ≤ U := (le_max_right _ _).trans hU
  have hlogU_ge : Real.exp L₀ ≤ Real.log U := by
    have := Real.log_le_log (Real.exp_pos _) hU_exp
    rwa [Real.log_exp] at this
  have hlogU_pos : 0 < Real.log U := lt_of_lt_of_le (Real.exp_pos _) hlogU_ge
  set L : ℝ := Real.log (Real.log U)
  have hL_ge : L₀ ≤ L := by
    have := Real.log_le_log (Real.exp_pos _) hlogU_ge
    rwa [Real.log_exp] at this
  have hL_ge4 : 4 ≤ L := hL₀_ge.trans hL_ge
  have hL_pos : 0 < L := by linarith
  have _hexp_L : Real.exp L = Real.log U := Real.exp_log hlogU_pos
  have hlog_C0 : C₀ * (Real.log U) ^ 6 ≤ Real.exp (C * L ^ 2) := by
    have h1 : Real.log (C₀ * (Real.log U) ^ 6) = Real.log C₀ + 6 * L := by
      rw [Real.log_mul hC₀.ne' (pow_ne_zero 6 hlogU_pos.ne'), Real.log_pow]
      simp only [L]
      ring
    have h2 : Real.log C₀ + 6 * L ≤ C * L ^ 2 := by
      have hC_div : (6 + |Real.log C₀| + 1) / C ≤ L :=
        ((le_max_right 4 _).trans hL_ge).trans' (le_add_of_nonneg_right zero_le_one)
      have hCL : 6 + |Real.log C₀| + 1 ≤ C * L := by
        simpa only [mul_comm L C] using (div_le_iff₀ hC).mp hC_div
      have h1_le_L : 1 ≤ L := by linarith
      have _hCL_sq : 6 + |Real.log C₀| + 1 ≤ C * L ^ 2 := by
        calc 6 + |Real.log C₀| + 1 = (6 + |Real.log C₀| + 1) * 1 := (mul_one _).symm
          _ ≤ (C * L) * L := mul_le_mul hCL h1_le_L zero_le_one (by positivity)
          _ = C * L ^ 2 := by ring
      have h6_le_L : 6 * L ≤ (6 + |Real.log C₀| + 1) * L := by
        have : (6 : ℝ) ≤ 6 + |Real.log C₀| + 1 := by linarith [abs_nonneg (Real.log C₀)]
        exact mul_le_mul_of_nonneg_right this hL_pos.le
      have hC0_abs : Real.log C₀ ≤ |Real.log C₀| := le_abs_self _
      have hsum_le : Real.log C₀ + 6 * L ≤ (6 + |Real.log C₀| + 1) * L := by
        have : Real.log C₀ ≤ (|Real.log C₀| + 1) * L := by nlinarith [abs_nonneg (Real.log C₀)]
        linarith
      calc Real.log C₀ + 6 * L ≤ (6 + |Real.log C₀| + 1) * L := hsum_le
        _ ≤ (C * L) * L := mul_le_mul_of_nonneg_right hCL hL_pos.le
        _ = C * L ^ 2 := by ring
    calc C₀ * (Real.log U) ^ 6 = Real.exp (Real.log (C₀ * (Real.log U) ^ 6)) :=
          (Real.exp_log (mul_pos hC₀ (pow_pos hlogU_pos 6))).symm
      _ = Real.exp (Real.log C₀ + 6 * L) := by rw [h1]
      _ ≤ Real.exp (C * L ^ 2) := Real.exp_le_exp.mpr h2
  obtain ⟨hp, hm⟩ := hT_bd σ hσ
  exact ⟨hp.trans hlog_C0, hm.trans hlog_C0⟩

/-- **Subpolynomial horizontal contour height**: for every `ε > 0`, there exist `U₀ ≥ 2` and
`M > 0` such that every dyadic window `(U, 2 * U)` (`U ≥ U₀`) contains a height `Tstar` on which
`‖ζ(σ ± i Tstar)‖ ≤ M * Tstar ^ ε` uniformly for all `σ ≥ 1 / 2` (proved under standard Lean
axioms). -/
theorem exists_good_horizontal_height_rpow {ε : ℝ} (hε : 0 < ε) :
    ∃ U₀ : ℝ, 2 ≤ U₀ ∧ ∃ M : ℝ, 0 < M ∧ ∀ {U : ℝ}, U₀ ≤ U →
      ∃ Tstar ∈ Set.Ioo U (2 * U), ∀ σ : ℝ, 1 / 2 ≤ σ →
        ‖riemannZeta ((σ : ℂ) + (Tstar : ℂ) * Complex.I)‖ ≤ M * Tstar ^ ε ∧
        ‖riemannZeta ((σ : ℂ) - (Tstar : ℂ) * Complex.I)‖ ≤ M * Tstar ^ ε := by
  obtain ⟨U₁, C₀, hU₁, hC₀, hpoly⟩ := exists_good_horizontal_height_polylog
  set M : ℝ := C₀ * (6 / ε) ^ 6
  refine ⟨U₁, hU₁, M, by positivity, fun {U} hU ↦ ?_⟩
  obtain ⟨Tstar, hT_mem, hT_bd⟩ := hpoly hU
  refine ⟨Tstar, hT_mem, fun σ hσ ↦ ?_⟩
  have hU_pos : 0 < U := by linarith
  have _hT_pos : 0 < Tstar := hU_pos.trans hT_mem.1
  have hlogU_le : Real.log U ≤ (6 / ε) * U ^ (ε / 6) := by
    have h1 : Real.log (U ^ (ε / 6)) ≤ U ^ (ε / 6) - 1 :=
      Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hU_pos _)
    rw [Real.log_rpow hU_pos] at h1
    have h2 : (ε / 6) * Real.log U ≤ U ^ (ε / 6) := by linarith
    calc Real.log U = (6 / ε) * ((ε / 6) * Real.log U) := by field_simp [hε.ne']
      _ ≤ (6 / ε) * U ^ (ε / 6) := mul_le_mul_of_nonneg_left h2 (by positivity)
  have hlogU_nn : 0 ≤ Real.log U := Real.log_nonneg (by linarith)
  have hpow6 : (Real.log U) ^ 6 ≤ (6 / ε) ^ 6 * U ^ ε := by
    calc (Real.log U) ^ 6 ≤ ((6 / ε) * U ^ (ε / 6)) ^ 6 := pow_le_pow_left₀ hlogU_nn hlogU_le 6
      _ = (6 / ε) ^ 6 * (U ^ (ε / 6)) ^ 6 := by ring
      _ = (6 / ε) ^ 6 * U ^ ε := by
          rw [← Real.rpow_natCast (U ^ (ε / 6)) 6, ← Real.rpow_mul hU_pos.le]
          congr 2; push_cast; ring
  have hU_T : U ^ ε ≤ Tstar ^ ε := Real.rpow_le_rpow hU_pos.le hT_mem.1.le hε.le
  have hC0_le : C₀ * (Real.log U) ^ 6 ≤ M * Tstar ^ ε := by
    calc C₀ * (Real.log U) ^ 6 ≤ C₀ * ((6 / ε) ^ 6 * U ^ ε) := by gcongr
      _ = M * U ^ ε := by dsimp only [M]; ring
      _ ≤ M * Tstar ^ ε := by gcongr
  obtain ⟨hp, hm⟩ := hT_bd σ hσ
  exact ⟨hp.trans hC0_le, hm.trans hC0_le⟩


end PaperLib.RiemannZeta
