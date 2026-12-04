module

public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.DivisorMeanValue
public import Mathlib.MeasureTheory.Integral.Prod

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Gaussian-Smoothed Decomposition of `ζ(1/2 + it) ^ 2`

This module establishes the Gaussian-smoothed approximate functional-equation decomposition
for `ζ(1/2 + it) ^ 2` and a Gaussian-weighted Cauchy–Schwarz/Fubini `L²` bound in
`namespace RiemannZeta`:
- `integrable_rpow_mul_exp_neg_sq`: integrability of `(1 + |y|) ^ B * exp (-y ^ 2)` on `ℝ`.
- `exists_zeta_sq_decomposition`: decomposes `ζ(1/2 + it) ^ 2` into two Dirichlet-polynomial
  main terms, an exponentially small residue term from the double pole at `s = 1`, and four
  rapidly decaying vertical contour integrals along `Re w ∈ {-1/4, 1, 1/4, -1}`.
- `integral_norm_integral_sq_le`: bounds `∫ t ∈ Ioc a b, ‖∫ y, K t y * G t y‖ ^ 2` via
  Cauchy–Schwarz and Fubini for Gaussian-decaying kernels `K`.
-/

@[expose] public section

open Complex Real MeasureTheory Filter Topology Set
open PaperLib.RiemannZeta

namespace RiemannZeta

private lemma norm_nat_cpow_eq {n : ℕ} (hn : 1 ≤ n) (z : ℂ) :
    ‖(n : ℂ) ^ z‖ = (n : ℝ) ^ z.re := by
  rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr hn)]

/-- Integrability of `(1 + |y|) ^ B * exp (-y ^ 2)` on `ℝ` for every real exponent `B`. -/
lemma integrable_rpow_mul_exp_neg_sq (B : ℝ) :
    Integrable (fun y : ℝ ↦ (1 + |y|) ^ B * Real.exp (-(y ^ 2))) := by
  set k : ℕ := ⌈B⌉₊
  have hdom : ∀ y : ℝ, (1 + |y|) ^ B * Real.exp (-(y ^ 2)) ≤
      (k.factorial : ℝ) * Real.exp 2 * Real.exp (-(1 / 2) * y ^ 2) := fun y ↦ by
    have h1 : (1 + |y|) ^ B ≤ (1 + |y|) ^ k := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg y]) (Nat.le_ceil B)
    have h2 : (1 + |y|) ^ k ≤ (k.factorial : ℝ) * Real.exp (1 + |y|) :=
      ((div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k))).mp
        (Real.pow_div_factorial_le_exp (1 + |y|) (by positivity) k)).trans_eq (mul_comm _ _)
    have hq : 1 + |y| + -(y ^ 2) ≤ 2 + -(1 / 2) * y ^ 2 := by
      have hy2 : |y| ^ 2 = y ^ 2 := sq_abs y
      nlinarith [sq_nonneg (|y| - 1)]
    calc (1 + |y|) ^ B * Real.exp (-(y ^ 2))
        ≤ (k.factorial : ℝ) * Real.exp (1 + |y|) * Real.exp (-(y ^ 2)) :=
          mul_le_mul_of_nonneg_right (h1.trans h2) (Real.exp_pos _).le
      _ = (k.factorial : ℝ) * Real.exp (1 + |y| + -(y ^ 2)) := by rw [mul_assoc, ← Real.exp_add]
      _ ≤ (k.factorial : ℝ) * Real.exp (2 + -(1 / 2) * y ^ 2) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hq) (by positivity)
      _ = (k.factorial : ℝ) * Real.exp 2 * Real.exp (-(1 / 2) * y ^ 2) := by
          rw [Real.exp_add, mul_assoc]
  refine ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul
    ((k.factorial : ℝ) * Real.exp 2)).mono' ?_ (Eventually.of_forall fun y ↦ ?_)
  · refine Continuous.aestronglyMeasurable (Continuous.mul ?_ (by fun_prop))
    exact Continuous.rpow_const (by fun_prop) fun y ↦ Or.inl (by linarith [abs_nonneg y])
  · rw [Real.norm_of_nonneg (by positivity)]; exact hdom y

private lemma vertical_shift_simple_pole {H : ℂ → ℂ} {a b C B : ℝ}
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
  have h0U0 : (0 : ℂ) ∈ U0 := by simp [U0]; constructor <;> linarith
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
      have hMc_nn : 0 ≤ Mc := (norm_nonneg _).trans hbd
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

private noncomputable def zetaPoleFactor (z : ℂ) : ℂ :=
  (((z - 1) * completedRiemannZeta₀ z - (z - 1) / z + 1) / Complex.Gammaℝ z) ^ 2

private lemma zetaPoleFactor_one : zetaPoleFactor 1 = 1 := by
  simp [zetaPoleFactor, Complex.Gammaℝ_one]

private lemma differentiableOn_zetaPoleFactor :
    DifferentiableOn ℂ zetaPoleFactor {z : ℂ | 0 < z.re} := fun z hz ↦ by
  have hz' : 0 < z.re := hz
  have hz0 : z ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at hz'; linarith
  have hE : DifferentiableAt ℂ
      (fun w : ℂ ↦ (w - 1) * completedRiemannZeta₀ w - (w - 1) / w + 1) z :=
    (((differentiableAt_id.sub_const 1).mul differentiable_completedZeta₀.differentiableAt).sub
      ((differentiableAt_id.sub_const 1).div differentiableAt_id hz0)).add
      (differentiableAt_const 1)
  have hGR : DifferentiableAt ℂ Complex.Gammaℝ z := by
    have hG : DifferentiableAt ℂ Complex.Gamma (z / 2) :=
      Complex.differentiableAt_Gamma _ fun m hm ↦ by
        have hre := congrArg Complex.re hm
        simp only [Complex.div_ofNat_re, Complex.neg_re, Complex.natCast_re] at hre
        linarith [Nat.cast_nonneg (α := ℝ) m]
    have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hcp : DifferentiableAt ℂ (fun w : ℂ ↦ (π : ℂ) ^ (-w / 2)) z :=
      (differentiableAt_id.neg.div_const 2).const_cpow (Or.inl hpi)
    have hGc : DifferentiableAt ℂ (fun w : ℂ ↦ Complex.Gamma (w / 2)) z :=
      hG.comp z (differentiableAt_id.div_const 2)
    exact (hcp.mul hGc).congr_of_eventuallyEq (Eventually.of_forall fun w ↦ Complex.Gammaℝ_def w)
  exact ((hE.div hGR (Complex.Gammaℝ_ne_zero_of_re_pos hz')).pow 2).differentiableWithinAt

private lemma zetaPoleFactor_eq_mul_sq {z : ℂ} (hz : 0 < z.re) (hz1 : z ≠ 1) :
    (riemannZeta z) ^ 2 = zetaPoleFactor z / (z - 1) ^ 2 := by
  have hz0 : z ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at hz; linarith
  have hE : (z - 1) * completedRiemannZeta₀ z - (z - 1) / z + 1 =
      (z - 1) * completedRiemannZeta z := by
    rw [completedRiemannZeta_eq]
    have h1z : 1 - z ≠ 0 := sub_ne_zero.mpr hz1.symm
    field_simp [hz0, h1z]; ring
  dsimp only [zetaPoleFactor]
  rw [riemannZeta_def_of_ne_zero hz0, hE]
  field_simp [sub_ne_zero.mpr hz1, Complex.Gammaℝ_ne_zero_of_re_pos hz]

private lemma zeta_sq_main_shift {Cs Bs : ℝ} (hCs : 0 < Cs) (hBs : 0 ≤ Bs)
    (hζ_strip : ∀ s : ℂ, -1 / 2 ≤ s.re → s.re ≤ 3 / 2 → 1 ≤ |s.im| →
      ‖riemannZeta s‖ ≤ Cs * (1 + |s.im|) ^ Bs)
    {M : ℕ} (hM : 1 ≤ M) {t : ℝ} (ht : 2 ≤ |t|) :
    let s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * I
    let F : ℂ → ℂ := fun w ↦
      (riemannZeta (s + w)) ^ 2 * (M : ℂ) ^ w * Complex.exp (w ^ 2) / w
    Integrable (fun y : ℝ ↦ F ((1 : ℂ) + (y : ℂ) * I)) ∧
    Integrable (fun y : ℝ ↦ F ((-1 : ℂ) + (y : ℂ) * I)) ∧
    ∃ R : ℂ,
      ‖R‖ ≤ Real.exp (1 / 4) * (‖deriv zetaPoleFactor 1‖ + 4) *
        Real.sqrt M * (1 + Real.log M + |t|) * Real.exp (-(t ^ 2)) ∧
      (riemannZeta s) ^ 2 + R =
        (1 / (2 * (π : ℂ))) * (∫ y : ℝ, F ((1 : ℂ) + (y : ℂ) * I)) -
          (1 / (2 * (π : ℂ))) * (∫ y : ℝ, F ((-1 : ℂ) + (y : ℂ) * I)) := by
  intro s F
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hMne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set Cg : ℝ := ‖deriv zetaPoleFactor 1‖
  set p : ℂ := 1 - s
  have hp_re : p.re = 1 / 2 := by simp [p, s]; norm_num
  have hp_im : p.im = -t := by simp [p, s]
  have hp_ne : p ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at hp_re; norm_num at hp_re
  have hp_norm_ge : 2 ≤ ‖p‖ := by
    have := Complex.abs_im_le_norm p; rw [hp_im, abs_neg] at this; linarith
  set q : ℂ → ℂ := fun w ↦ (M : ℂ) ^ w * Complex.exp (w ^ 2) / w
  set h : ℂ → ℂ := fun w ↦ zetaPoleFactor (s + w) * q w
  have hq_deriv : HasDerivAt q
      ((((M : ℂ) ^ p * Complex.log (M : ℂ) * Complex.exp (p ^ 2) +
        (M : ℂ) ^ p * (Complex.exp (p ^ 2) * (2 * p))) * p -
        (M : ℂ) ^ p * Complex.exp (p ^ 2) * 1) / p ^ 2) p := by
    have h1 : HasDerivAt (fun w : ℂ ↦ (M : ℂ) ^ w) ((M : ℂ) ^ p * Complex.log (M : ℂ)) p := by
      simpa using (hasDerivAt_id p).const_cpow (c := (M : ℂ)) (Or.inl hMne)
    have h2 : HasDerivAt (fun w : ℂ ↦ Complex.exp (w ^ 2))
        (Complex.exp (p ^ 2) * (2 * p)) p := by
      have hsq : HasDerivAt (fun w : ℂ ↦ w ^ 2) (2 * p) p := by
        simpa using hasDerivAt_pow 2 p
      exact (Complex.hasDerivAt_exp (p ^ 2)).comp p hsq
    exact (h1.mul h2).div (hasDerivAt_id p) hp_ne
  have hg_deriv : HasDerivAt (fun w : ℂ ↦ zetaPoleFactor (s + w))
      (deriv zetaPoleFactor 1) p := by
    have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have h1 : (1 : ℂ) ∈ {z : ℂ | 0 < z.re} := by simp
    have hd : HasDerivAt zetaPoleFactor (deriv zetaPoleFactor 1) (s + p) := by
      rw [show s + p = 1 by simp [p]]
      exact ((differentiableOn_zetaPoleFactor 1 h1).differentiableAt (hopen.mem_nhds h1)).hasDerivAt
    have hadd : HasDerivAt (fun w : ℂ ↦ s + w) 1 p := by
      simpa using (hasDerivAt_id p).const_add s
    simpa only [Function.comp_def, mul_one] using hd.comp p hadd
  have hh_deriv : HasDerivAt h (deriv zetaPoleFactor 1 * q p +
      zetaPoleFactor (s + p) *
        ((((M : ℂ) ^ p * Complex.log (M : ℂ) * Complex.exp (p ^ 2) +
          (M : ℂ) ^ p * (Complex.exp (p ^ 2) * (2 * p))) * p -
          (M : ℂ) ^ p * Complex.exp (p ^ 2) * 1) / p ^ 2)) p :=
    hg_deriv.mul hq_deriv
  set L₂ : ℂ := h p
  set L₁ : ℂ := deriv h p
  have hL₁_bd : ‖L₁‖ ≤ Real.exp (1 / 4) * (Cg + 4) * Real.sqrt M *
      (1 + Real.log M + |t|) * Real.exp (-(t ^ 2)) := by
    have hL₁_eq : L₁ = (M : ℂ) ^ p * Complex.exp (p ^ 2) / p *
        (deriv zetaPoleFactor 1 + Complex.log (M : ℂ) + 2 * p - p⁻¹) := by
      rw [show L₁ = _ from hh_deriv.deriv, show s + p = 1 by simp [p], zetaPoleFactor_one, one_mul]
      dsimp only [q]; field_simp [hp_ne]; ring
    have hM_norm : ‖(M : ℂ) ^ p‖ = Real.sqrt M := by
      rw [norm_nat_cpow_eq hM, hp_re, Real.sqrt_eq_rpow]
    have hexp_norm : ‖Complex.exp (p ^ 2)‖ = Real.exp (1 / 4) * Real.exp (-(t ^ 2)) := by
      have hre : (p ^ 2).re = 1 / 4 - t ^ 2 := by
        simp only [sq, Complex.mul_re, hp_re, hp_im]; ring
      rw [Complex.norm_exp, hre, show 1 / 4 - t ^ 2 = 1 / 4 + -(t ^ 2) by ring, Real.exp_add]
    have hlogM_norm : ‖Complex.log (M : ℂ)‖ = Real.log M := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_log hMpos.le, Complex.norm_real,
        Real.norm_of_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr hM))]
    have hp_norm_le : ‖p‖ ≤ 1 + |t| := by
      calc ‖p‖ = ‖((1 / 2 : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * I‖ := by
            congr 1; apply Complex.ext <;> simp [p, s]; norm_num
        _ ≤ ‖((1 / 2 : ℝ) : ℂ)‖ + ‖((-t : ℝ) : ℂ) * I‖ := norm_add_le _ _
        _ = 1 / 2 + |t| := by
            rw [Complex.norm_real, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
              Real.norm_eq_abs, Real.norm_eq_abs, abs_neg]; norm_num
        _ ≤ 1 + |t| := by linarith
    have hfac : ‖deriv zetaPoleFactor 1 + Complex.log (M : ℂ) + 2 * p - p⁻¹‖ ≤
        (Cg + 4) * (1 + Real.log M + |t|) := by
      have hinv : ‖p⁻¹‖ ≤ 1 := by
        rw [norm_inv]; exact inv_le_one_of_one_le₀ (by linarith)
      have h1 := norm_sub_le (deriv zetaPoleFactor 1 + Complex.log (M : ℂ) + 2 * p) p⁻¹
      have h2 := norm_add_le (deriv zetaPoleFactor 1 + Complex.log (M : ℂ)) (2 * p)
      have h3 := norm_add_le (deriv zetaPoleFactor 1) (Complex.log (M : ℂ))
      rw [norm_mul, Complex.norm_ofNat] at h2
      rw [hlogM_norm] at h3
      have hCg_nn : 0 ≤ Cg := norm_nonneg _
      nlinarith [abs_nonneg t, Real.log_nonneg (Nat.one_le_cast (α := ℝ).mpr hM)]
    rw [hL₁_eq, norm_mul, norm_div, norm_mul, hM_norm, hexp_norm]
    have hdiv_le : Real.sqrt M * (Real.exp (1 / 4) * Real.exp (-(t ^ 2))) / ‖p‖ ≤
        Real.sqrt M * (Real.exp (1 / 4) * Real.exp (-(t ^ 2))) :=
      div_le_self (by positivity) (by linarith)
    calc Real.sqrt M * (Real.exp (1 / 4) * Real.exp (-(t ^ 2))) / ‖p‖ *
          ‖deriv zetaPoleFactor 1 + Complex.log (M : ℂ) + 2 * p - p⁻¹‖
        ≤ (Real.sqrt M * (Real.exp (1 / 4) * Real.exp (-(t ^ 2)))) *
            ((Cg + 4) * (1 + Real.log M + |t|)) :=
          mul_le_mul hdiv_le hfac (norm_nonneg _) (by positivity)
      _ = Real.exp (1 / 4) * (Cg + 4) * Real.sqrt M *
            (1 + Real.log M + |t|) * Real.exp (-(t ^ 2)) := by ring
  set G0 : ℂ → ℂ := fun w ↦ (riemannZeta (s + w)) ^ 2 * (M : ℂ) ^ w * Complex.exp (w ^ 2)
  set R_main : ℂ → ℂ := fun w ↦
    if w = 0 then dslope G0 0 0 - L₂ * ((0 - p) ^ 2)⁻¹ - L₁ * (0 - p)⁻¹
    else if w = p then dslope (dslope h p) p p - (riemannZeta s) ^ 2 * p⁻¹
    else F w - (riemannZeta s) ^ 2 * w⁻¹ - L₂ * ((w - p) ^ 2)⁻¹ - L₁ * (w - p)⁻¹
  have hR_main_diff : Differentiable ℂ R_main := fun w ↦ by
    by_cases hw0 : w = 0
    · subst hw0
      have hopen : IsOpen ({p}ᶜ : Set ℂ) := isClosed_singleton.isOpen_compl
      have h0p : (0 : ℂ) ∈ ({p}ᶜ : Set ℂ) := hp_ne.symm
      have hG0_diff : DifferentiableOn ℂ G0 ({p}ᶜ : Set ℂ) := fun z hz ↦ by
        have hzp : z ≠ p := hz
        have hsz1 : s + z ≠ 1 := fun h1 ↦ hzp (by dsimp only [p]; linear_combination h1)
        have h1 : DifferentiableAt ℂ (fun w : ℂ ↦ (riemannZeta (s + w)) ^ 2) z :=
          ((differentiableAt_riemannZeta hsz1).comp z
            (differentiableAt_id.const_add s)).fun_pow 2
        have h2 : DifferentiableAt ℂ (fun w : ℂ ↦ (M : ℂ) ^ w) z :=
          differentiableAt_id.const_cpow (c := (M : ℂ)) (Or.inl hMne)
        have h3 : DifferentiableAt ℂ (fun w : ℂ ↦ Complex.exp (w ^ 2)) z :=
          Complex.differentiable_exp.differentiableAt.comp z (differentiableAt_id.fun_pow 2)
        exact ((h1.mul h2).mul h3).differentiableWithinAt
      have hd1 := ((Complex.differentiableOn_dslope (hopen.mem_nhds h0p)).mpr
        hG0_diff).differentiableAt (hopen.mem_nhds h0p)
      have hd2 : DifferentiableAt ℂ
          (fun z : ℂ ↦ L₂ * ((z - p) ^ 2)⁻¹ + L₁ * (z - p)⁻¹) 0 :=
        ((differentiableAt_const L₂).mul (((differentiableAt_id.sub_const p).pow 2).inv
          (pow_ne_zero 2 (sub_ne_zero.mpr hp_ne.symm)))).add
          ((differentiableAt_const L₁).mul ((differentiableAt_id.sub_const p).inv
            (sub_ne_zero.mpr hp_ne.symm)))
      refine (hd1.sub hd2).congr_of_eventuallyEq ?_
      filter_upwards [hopen.mem_nhds h0p] with z hz
      have hzp : z ≠ p := hz
      change R_main z = dslope G0 0 z - (L₂ * ((z - p) ^ 2)⁻¹ + L₁ * (z - p)⁻¹)
      by_cases hz0 : z = 0
      · subst hz0; dsimp only [R_main]; simp only [↓reduceIte]; ring
      · dsimp only [R_main, F]; simp only [hz0, hzp, ↓reduceIte]
        rw [dslope_of_ne _ hz0, slope_def_field, sub_zero]
        have hG00 : G0 0 = (riemannZeta s) ^ 2 := by simp [G0]
        rw [hG00]; dsimp only [G0]; field_simp [hz0]; ring
    · by_cases hwp : w = p
      · subst hwp
        set Up : Set ℂ := {z : ℂ | 0 < (s + z).re} ∩ ({0}ᶜ : Set ℂ)
        have hUp_open : IsOpen Up :=
          (isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_const.add
            continuous_id))).inter isClosed_singleton.isOpen_compl
        have hpUp : p ∈ Up := ⟨by simp [p], hp_ne⟩
        have hh_diff : DifferentiableOn ℂ h Up := fun z hz ↦ by
          have hsz : 0 < (s + z).re := hz.1
          have hz0 : z ≠ 0 := hz.2
          have hopen0 : IsOpen {u : ℂ | 0 < u.re} :=
            isOpen_lt continuous_const Complex.continuous_re
          have h1 : DifferentiableAt ℂ (fun u : ℂ ↦ zetaPoleFactor (s + u)) z :=
            ((differentiableOn_zetaPoleFactor _ hsz).differentiableAt
              (hopen0.mem_nhds hsz)).comp z (differentiableAt_id.const_add s)
          have h2 : DifferentiableAt ℂ q z :=
            ((differentiableAt_id.const_cpow (c := (M : ℂ)) (Or.inl hMne)).mul
              (Complex.differentiable_exp.differentiableAt.comp z
                (differentiableAt_id.pow 2))).div differentiableAt_id hz0
          exact (h1.mul h2).differentiableWithinAt
        have hd1 : DifferentiableOn ℂ (dslope h p) Up :=
          (Complex.differentiableOn_dslope (hUp_open.mem_nhds hpUp)).mpr hh_diff
        have hd2 : DifferentiableAt ℂ (dslope (dslope h p) p) p :=
          ((Complex.differentiableOn_dslope (hUp_open.mem_nhds hpUp)).mpr hd1).differentiableAt
            (hUp_open.mem_nhds hpUp)
        have hd3 : DifferentiableAt ℂ (fun z : ℂ ↦ (riemannZeta s) ^ 2 * z⁻¹) p :=
          (differentiableAt_const _).mul (differentiableAt_id.inv hp_ne)
        refine (hd2.sub hd3).congr_of_eventuallyEq ?_
        filter_upwards [hUp_open.mem_nhds hpUp] with z hz
        have hz0 : z ≠ 0 := hz.2
        change R_main z = dslope (dslope h p) p z - (riemannZeta s) ^ 2 * z⁻¹
        by_cases hzp : z = p
        · subst hzp; dsimp only [R_main]; simp only [hp_ne, ↓reduceIte]
        · dsimp only [R_main]; simp only [hz0, hzp, ↓reduceIte]
          rw [dslope_of_ne _ hzp, slope_def_field, dslope_of_ne _ hzp, slope_def_field,
            dslope_same]
          have hFz : F z = h z / (z - p) ^ 2 := by
            have hsz1 : s + z ≠ 1 := fun h1 ↦ hzp (by dsimp only [p]; linear_combination h1)
            dsimp only [F, h, q]
            rw [zetaPoleFactor_eq_mul_sq hz.1 hsz1, show s + z - 1 = z - p by simp [p]; ring]
            ring
          rw [hFz]
          have hzp_ne : z - p ≠ 0 := sub_ne_zero.mpr hzp
          dsimp only [L₁, L₂]; field_simp [hzp_ne]; ring
      · have hopen : IsOpen (({0, p} : Set ℂ)ᶜ) :=
          (isClosed_singleton.union isClosed_singleton).isOpen_compl
        have hw_mem : w ∈ (({0, p} : Set ℂ)ᶜ) := by simp [hw0, hwp]
        have hsz1 : s + w ≠ 1 := fun h1 ↦ hwp (by dsimp only [p]; linear_combination h1)
        have hFd : DifferentiableAt ℂ F w := by
          have h1 : DifferentiableAt ℂ (fun z : ℂ ↦ (riemannZeta (s + z)) ^ 2) w :=
            ((differentiableAt_riemannZeta hsz1).comp w
              (differentiableAt_id.const_add s)).fun_pow 2
          have h2 : DifferentiableAt ℂ (fun z : ℂ ↦ (M : ℂ) ^ z) w :=
            differentiableAt_id.const_cpow (c := (M : ℂ)) (Or.inl hMne)
          have h3 : DifferentiableAt ℂ (fun z : ℂ ↦ Complex.exp (z ^ 2)) w :=
            Complex.differentiable_exp.differentiableAt.comp w (differentiableAt_id.fun_pow 2)
          exact ((h1.mul h2).mul h3).div differentiableAt_id hw0
        have hP0 : DifferentiableAt ℂ (fun z : ℂ ↦ (riemannZeta s) ^ 2 * z⁻¹) w :=
          (differentiableAt_const _).mul (differentiableAt_id.inv hw0)
        have hP2 : DifferentiableAt ℂ (fun z : ℂ ↦ L₂ * ((z - p) ^ 2)⁻¹) w :=
          (differentiableAt_const _).mul
            (((differentiableAt_id.sub_const p).pow 2).inv (pow_ne_zero 2 (sub_ne_zero.mpr hwp)))
        have hP1 : DifferentiableAt ℂ (fun z : ℂ ↦ L₁ * (z - p)⁻¹) w :=
          (differentiableAt_const _).mul
            ((differentiableAt_id.sub_const p).inv (sub_ne_zero.mpr hwp))
        refine (((hFd.sub hP0).sub hP2).sub hP1).congr_of_eventuallyEq ?_
        filter_upwards [hopen.mem_nhds hw_mem] with z hz
        simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hz
        dsimp only [R_main]; simp only [hz.1, hz.2, ↓reduceIte]; rfl
  have hrect_F : ∀ U : ℝ, |t| + 1 ≤ U →
      rectInt F (-1) 1 (-U) U = 2 * (π : ℂ) * I * ((riemannZeta s) ^ 2 + L₁) := fun U hU ↦ by
    have hpu1 : -U < p.im := by rw [hp_im]; linarith [le_abs_self t]
    have hpu2 : p.im < U := by rw [hp_im]; linarith [neg_abs_le t]
    have hUpos : 0 < U := by linarith [abs_nonneg t]
    set E := Set.uIcc (-1 : ℝ) 1 ×ℂ {-U, U} ∪ {-1, 1} ×ℂ Set.uIcc (-U) U
    have hoff : ∀ z ∈ E, z ≠ 0 ∧ z ≠ p := fun z hz ↦ by
      simp only [E, Set.mem_union, Complex.mem_reProdIm, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hz
      constructor
      · rintro rfl; rcases hz with ⟨_, h1 | h1⟩ | ⟨h1 | h1, _⟩ <;> simp at h1 <;> linarith
      · rintro rfl; rcases hz with ⟨_, h1 | h1⟩ | ⟨h1 | h1, _⟩ <;> linarith
    have hcongr : rectInt F (-1) 1 (-U) U =
        rectInt (fun z ↦ R_main z + (riemannZeta s) ^ 2 * (z - 0)⁻¹ +
          (L₂ * ((z - p) ^ 2)⁻¹ + L₁ * (z - p)⁻¹)) (-1) 1 (-U) U := by
      refine rectInt_congr (fun x hx ↦ ?_) (fun x hx ↦ ?_) (fun y hy ↦ ?_) (fun y hy ↦ ?_)
      · have hne := hoff ((x : ℂ) + ((-U : ℝ) : ℂ) * I)
          (Or.inl (Complex.mem_reProdIm.mpr ⟨by simpa using hx, by simp⟩))
        dsimp only [R_main]; simp only [hne.1, hne.2, ↓reduceIte, sub_zero]; ring
      · have hne := hoff ((x : ℂ) + (U : ℂ) * I)
          (Or.inl (Complex.mem_reProdIm.mpr ⟨by simpa using hx, by simp⟩))
        dsimp only [R_main]; simp only [hne.1, hne.2, ↓reduceIte, sub_zero]; ring
      · have hne := hoff (((1 : ℝ) : ℂ) + (y : ℂ) * I)
          (Or.inr (Complex.mem_reProdIm.mpr ⟨by simp, by simpa using hy⟩))
        dsimp only [R_main]; simp only [hne.1, hne.2, ↓reduceIte, sub_zero]; ring
      · have hne := hoff (((-1 : ℝ) : ℂ) + (y : ℂ) * I)
          (Or.inr (Complex.mem_reProdIm.mpr ⟨by simp, by simpa using hy⟩))
        dsimp only [R_main]; simp only [hne.1, hne.2, ↓reduceIte, sub_zero]; ring
    have hc0 : ContinuousOn (fun z : ℂ ↦ (riemannZeta s) ^ 2 * (z - 0)⁻¹) E :=
      continuousOn_const.mul (continuousOn_rectEdges_inv_sub (p := (0 : ℂ)) (a := -1) (b := 1)
        (c := -U) (d := U) (by norm_num) (by norm_num)
        (by intro h; simp at h; linarith) (by intro h; simp at h; linarith))
    have hcp_base : ContinuousOn (fun z : ℂ ↦ (z - p)⁻¹) E :=
      continuousOn_rectEdges_inv_sub (p := p) (a := -1) (b := 1) (c := -U) (d := U)
        (by linarith) (by linarith) hpu1.ne' hpu2.ne
    have hcp : ContinuousOn (fun z : ℂ ↦ L₁ * (z - p)⁻¹) E :=
      continuousOn_const.mul hcp_base
    have hcp2 : ContinuousOn (fun z : ℂ ↦ L₂ * ((z - p) ^ 2)⁻¹) E :=
      continuousOn_const.mul ((hcp_base.pow 2).congr fun z _ ↦ by simp [inv_pow])
    have hRc : ContinuousOn R_main E := hR_main_diff.continuous.continuousOn
    have hRc0 : ContinuousOn (fun z : ℂ ↦ R_main z + (riemannZeta s) ^ 2 * (z - 0)⁻¹) E :=
      hRc.add hc0
    have hcp12 : ContinuousOn (fun z : ℂ ↦ L₂ * ((z - p) ^ 2)⁻¹ + L₁ * (z - p)⁻¹) E :=
      hcp2.add hcp
    rw [hcongr,
      rectInt_add_continuous hRc0 hcp12,
      rectInt_add_continuous hRc hc0,
      rectInt_add_continuous hcp2 hcp,
      rectInt_eq_zero_of_diff (by norm_num) (by linarith) hR_main_diff.differentiableOn, zero_add,
      rectInt_const_mul, rectInt_const_mul, rectInt_const_mul,
      rectInt_inv_sub (by norm_num) (by norm_num) (by simp; linarith) (by simp; linarith),
      rectInt_inv_sub_sq (by linarith) (by linarith) hpu1.ne' hpu2.ne,
      rectInt_inv_sub (by linarith) (by linarith) hpu1 hpu2]
    ring
  have hF_strip : ∀ x y : ℝ, -1 ≤ x → x ≤ 1 → |t| + 1 ≤ |y| →
      ‖F ((x : ℂ) + (y : ℂ) * I)‖ ≤
        Real.exp 1 * (M : ℝ) * Cs ^ 2 * (1 + |t|) ^ (2 * Bs) *
          ((1 + |y|) ^ (2 * Bs) * Real.exp (-(y ^ 2))) := fun x y hx_lo hx_hi hy ↦ by
    set w : ℂ := (x : ℂ) + (y : ℂ) * I
    have him : (s + w).im = t + y := by simp [s, w]
    have him1 : 1 ≤ |(s + w).im| := by
      rw [him]
      have := abs_add_le (t + y) (-t); rw [show t + y + -t = y by ring, abs_neg] at this; linarith
    have hre_lo : (-1 / 2 : ℝ) ≤ (s + w).re := by simp [s, w]; linarith
    have hre_hi : (s + w).re ≤ 3 / 2 := by simp [s, w]; linarith
    have hζ_bd := hζ_strip (s + w) hre_lo hre_hi him1
    have h1y : 1 + |(s + w).im| ≤ (1 + |t|) * (1 + |y|) := by
      rw [him]; have := abs_add_le t y; nlinarith [abs_nonneg t, abs_nonneg y]
    have hexp : ‖Complex.exp (w ^ 2)‖ ≤ Real.exp 1 * Real.exp (-(y ^ 2)) := by
      have hre : (w ^ 2).re = x ^ 2 - y ^ 2 := by simp [w, sq, Complex.mul_re]
      rw [Complex.norm_exp, hre, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith [sq_le_sq' (by linarith : -1 ≤ x) hx_hi])
    have hMw : ‖(M : ℂ) ^ w‖ ≤ (M : ℝ) := by
      calc ‖(M : ℂ) ^ w‖ = (M : ℝ) ^ x := by rw [norm_nat_cpow_eq hM]; simp [w]
        _ ≤ (M : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hM) hx_hi
        _ = (M : ℝ) := Real.rpow_one _
    have hden : 1 ≤ ‖w‖ := by
      have := Complex.abs_im_le_norm w; simp [w] at this; linarith [abs_nonneg t]
    dsimp only [F]; rw [norm_div, norm_mul, norm_mul, norm_pow]
    calc ‖riemannZeta (s + w)‖ ^ 2 * ‖(M : ℂ) ^ w‖ * ‖Complex.exp (w ^ 2)‖ / ‖w‖
        ≤ ‖riemannZeta (s + w)‖ ^ 2 * ‖(M : ℂ) ^ w‖ * ‖Complex.exp (w ^ 2)‖ :=
          div_le_self (by positivity) hden
      _ ≤ (Cs * ((1 + |t|) * (1 + |y|)) ^ Bs) ^ 2 * (M : ℝ) *
            (Real.exp 1 * Real.exp (-(y ^ 2))) := by
          have hζ2 : ‖riemannZeta (s + w)‖ ^ 2 ≤ (Cs * ((1 + |t|) * (1 + |y|)) ^ Bs) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _)
              (hζ_bd.trans (mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow (by positivity) h1y hBs) hCs.le)) 2
          exact mul_le_mul (mul_le_mul hζ2 hMw (norm_nonneg _) (by positivity))
            hexp (norm_nonneg _) (by positivity)
      _ = Real.exp 1 * (M : ℝ) * Cs ^ 2 * (1 + |t|) ^ (2 * Bs) *
            ((1 + |y|) ^ (2 * Bs) * Real.exp (-(y ^ 2))) := by
          rw [mul_pow, Real.mul_rpow (by positivity) (by positivity), mul_pow,
            ← Real.rpow_natCast ((1 + |t|) ^ Bs), ← Real.rpow_natCast ((1 + |y|) ^ Bs),
            ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity),
            show Bs * (2 : ℕ) = 2 * Bs by push_cast; ring]
          ring
  have hF_vert : ∀ x : ℝ, -1 ≤ x → x ≤ 1 → x ≠ 0 → x ≠ 1 / 2 →
      Integrable (fun y : ℝ ↦ F ((x : ℂ) + (y : ℂ) * I)) := fun x hx_lo hx_hi hx0 hxh ↦ by
    have hcont : Continuous (fun y : ℝ ↦ F ((x : ℂ) + (y : ℂ) * I)) :=
      continuous_iff_continuousAt.mpr fun y ↦ by
        have hne1 : s + ((x : ℂ) + (y : ℂ) * I) ≠ 1 := fun h1 ↦
          hxh (by have := congrArg Complex.re h1; simp [s] at this; linarith)
        have hne0 : (x : ℂ) + (y : ℂ) * I ≠ 0 := fun h0 ↦
          hx0 (by simpa using congrArg Complex.re h0)
        have h1 : ContinuousAt (fun v : ℝ ↦
            (riemannZeta (s + ((x : ℂ) + (v : ℂ) * I))) ^ 2) y :=
          (ContinuousAt.comp (g := riemannZeta)
            (f := fun v : ℝ ↦ s + ((x : ℂ) + (v : ℂ) * I))
            (differentiableAt_riemannZeta hne1).continuousAt (by fun_prop)).pow 2
        have h2 : ContinuousAt (fun v : ℝ ↦ (M : ℂ) ^ ((x : ℂ) + (v : ℂ) * I)) y :=
          (Continuous.const_cpow (by fun_prop) (Or.inl hMne)).continuousAt
        have h3 : ContinuousAt (fun v : ℝ ↦
            Complex.exp (((x : ℂ) + (v : ℂ) * I) ^ 2)) y := by fun_prop
        exact ((h1.mul h2).mul h3).div (by fun_prop) hne0
    set R₀ : ℝ := |t| + 1
    obtain ⟨Mc, hMc⟩ :=
      (isCompact_Icc (a := -R₀) (b := R₀)).exists_bound_of_continuousOn hcont.continuousOn
    set Cdom : ℝ := max (Real.exp 1 * (M : ℝ) * Cs ^ 2 * (1 + |t|) ^ (2 * Bs))
      (Mc * Real.exp (R₀ ^ 2))
    refine ((integrable_rpow_mul_exp_neg_sq (2 * Bs)).const_mul Cdom).mono'
      hcont.aestronglyMeasurable (Eventually.of_forall fun y ↦ ?_)
    by_cases hy : R₀ ≤ |y|
    · exact (hF_strip x y hx_lo hx_hi hy).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    · push Not at hy
      have hym : y ∈ Set.Icc (-R₀) R₀ := abs_le.mp hy.le
      have hbd := hMc y hym
      have h1p : (1 : ℝ) ≤ (1 + |y|) ^ (2 * Bs) :=
        Real.one_le_rpow (by linarith [abs_nonneg y]) (by linarith)
      have hexpR : Real.exp (-(R₀ ^ 2)) ≤ Real.exp (-(y ^ 2)) :=
        Real.exp_le_exp.mpr (by nlinarith [sq_le_sq' (by linarith [hym.1]) hym.2])
      have hMc_nn : 0 ≤ Mc := (norm_nonneg _).trans hbd
      calc ‖F ((x : ℂ) + (y : ℂ) * I)‖ ≤ Mc := hbd
        _ = Mc * Real.exp (R₀ ^ 2) * (1 * Real.exp (-(R₀ ^ 2))) := by
            rw [one_mul, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
        _ ≤ Cdom * ((1 + |y|) ^ (2 * Bs) * Real.exp (-(y ^ 2))) :=
            mul_le_mul (le_max_right _ _)
              (mul_le_mul h1p hexpR (Real.exp_pos _).le (by positivity))
              (by positivity) (by positivity)
  have hint_pos := hF_vert 1 (by norm_num) le_rfl (by norm_num) (by norm_num)
  have hint_neg := hF_vert (-1) le_rfl (by norm_num) (by norm_num) (by norm_num)
  have hhoriz_F : ∀ σ : ℝ, |σ| = 1 →
      Tendsto (fun U : ℝ ↦ ∫ x : ℝ in (-1 : ℝ)..1, F ((x : ℂ) + ((σ * U : ℝ) : ℂ) * I))
        atTop (𝓝 0) := fun σ hσ ↦ by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    set k : ℕ := ⌈2 * Bs⌉₊
    set Ch : ℝ := 2 * (Real.exp 1 * (M : ℝ) * Cs ^ 2 * (1 + |t|) ^ (2 * Bs)) *
      (k.factorial : ℝ) * Real.exp 2
    have htail : Tendsto (fun U : ℝ ↦ Ch * Real.exp (-(U ^ 2 / 2))) atTop (𝓝 0) := by
      have hlim : Tendsto (fun U : ℝ ↦ Real.exp (-(U ^ 2 / 2))) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
          ((tendsto_pow_atTop two_ne_zero).atTop_div_const (by norm_num)))
      simpa using hlim.const_mul Ch
    refine squeeze_zero_norm' ?_ htail
    filter_upwards [eventually_ge_atTop (|t| + 1)] with U hU
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    have hσU : |σ * U| = U := by
      rw [abs_mul, hσ, one_mul, abs_of_nonneg (by linarith [abs_nonneg t])]
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := (-1 : ℝ)) (b := 1)
      (C := Real.exp 1 * (M : ℝ) * Cs ^ 2 * (1 + |t|) ^ (2 * Bs) *
        ((1 + U) ^ (2 * Bs) * Real.exp (-(U ^ 2)))) fun x hx ↦ by
        rw [Set.uIoc_of_le (by norm_num)] at hx
        have h := hF_strip x (σ * U) hx.1.le hx.2 (by rw [hσU]; exact hU)
        have hsq : (σ * U) ^ 2 = U ^ 2 := by rw [← sq_abs (σ * U), hσU]
        simpa only [hσU, hsq] using h
    have hpow : (1 + U) ^ (2 * Bs) * Real.exp (-(U ^ 2)) ≤
        (k.factorial : ℝ) * Real.exp 2 * Real.exp (-(U ^ 2 / 2)) := by
      have h1 : (1 + U) ^ (2 * Bs) ≤ (1 + U) ^ k := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg t]) (Nat.le_ceil _)
      have h2 : (1 + U) ^ k ≤ (k.factorial : ℝ) * Real.exp (1 + U) :=
        ((div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k))).mp
          (Real.pow_div_factorial_le_exp (1 + U) (by linarith [abs_nonneg t]) k)).trans_eq
          (mul_comm _ _)
      calc (1 + U) ^ (2 * Bs) * Real.exp (-(U ^ 2))
          ≤ (k.factorial : ℝ) * Real.exp (1 + U) * Real.exp (-(U ^ 2)) :=
            mul_le_mul_of_nonneg_right (h1.trans h2) (Real.exp_pos _).le
        _ = (k.factorial : ℝ) * Real.exp (1 + U + -(U ^ 2)) := by rw [mul_assoc, ← Real.exp_add]
        _ ≤ (k.factorial : ℝ) * Real.exp (2 + -(U ^ 2 / 2)) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
              (by nlinarith [sq_nonneg (U - 1)])) (by positivity)
        _ = (k.factorial : ℝ) * Real.exp 2 * Real.exp (-(U ^ 2 / 2)) := by
            rw [Real.exp_add, mul_assoc]
    refine hbd.trans ?_
    rw [show |(1 : ℝ) - -1| = 2 by norm_num]
    calc Real.exp 1 * (M : ℝ) * Cs ^ 2 * (1 + |t|) ^ (2 * Bs) *
          ((1 + U) ^ (2 * Bs) * Real.exp (-(U ^ 2))) * 2
        = 2 * (Real.exp 1 * (M : ℝ) * Cs ^ 2 * (1 + |t|) ^ (2 * Bs)) *
            ((1 + U) ^ (2 * Bs) * Real.exp (-(U ^ 2))) := by ring
      _ ≤ 2 * (Real.exp 1 * (M : ℝ) * Cs ^ 2 * (1 + |t|) ^ (2 * Bs)) *
            ((k.factorial : ℝ) * Real.exp 2 * Real.exp (-(U ^ 2 / 2))) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = Ch * Real.exp (-(U ^ 2 / 2)) := by dsimp only [Ch]; ring
  have hlim_F : Tendsto (fun U : ℝ ↦ rectInt F (-1) 1 (-U) U) atTop
      (𝓝 (I * (∫ y : ℝ, F ((1 : ℂ) + (y : ℂ) * I)) -
        I * (∫ y : ℝ, F ((-1 : ℂ) + (y : ℂ) * I)))) := by
    have hbot : Tendsto (fun U : ℝ ↦ ∫ x : ℝ in (-1 : ℝ)..1, F ((x : ℂ) + ((-U : ℝ) : ℂ) * I))
        atTop (𝓝 0) := by simpa [neg_one_mul] using hhoriz_F (-1) (by norm_num)
    have htop : Tendsto (fun U : ℝ ↦ ∫ x : ℝ in (-1 : ℝ)..1, F ((x : ℂ) + (U : ℂ) * I))
        atTop (𝓝 0) := by simpa [one_mul] using hhoriz_F 1 (by norm_num)
    have hright :=
      (intervalIntegral_tendsto_integral hint_pos tendsto_neg_atTop_atBot tendsto_id).const_mul I
    have hleft :=
      (intervalIntegral_tendsto_integral hint_neg tendsto_neg_atTop_atBot tendsto_id).const_mul I
    simpa only [rectInt_def, Complex.ofReal_one, Complex.ofReal_neg, sub_zero, zero_add, id_eq]
      using ((hbot.sub htop).add hright).sub hleft
  have hEq_F := tendsto_nhds_unique (tendsto_const_nhds.congr' (by
    filter_upwards [eventually_ge_atTop (|t| + 1)] with _ hU
    exact (hrect_F _ hU).symm)) hlim_F
  have hmain : (riemannZeta s) ^ 2 + L₁ =
      (1 / (2 * (π : ℂ))) * (∫ y : ℝ, F ((1 : ℂ) + (y : ℂ) * I)) -
        (1 / (2 * (π : ℂ))) * (∫ y : ℝ, F ((-1 : ℂ) + (y : ℂ) * I)) := by
    have h2piI : (2 * (π : ℂ) * I) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    apply mul_left_cancel₀ h2piI
    have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    set A1 : ℂ := ∫ y : ℝ, F ((1 : ℂ) + (y : ℂ) * I)
    set A2 : ℂ := ∫ y : ℝ, F ((-1 : ℂ) + (y : ℂ) * I)
    rw [hEq_F]; field_simp [hpi]
  exact ⟨by simpa only [Complex.ofReal_one] using hint_pos,
    by simpa only [Complex.ofReal_neg, Complex.ofReal_one] using hint_neg,
    L₁, hL₁_bd, hmain⟩

private lemma zeta_sq_headDiv_shift {M : ℕ} (hM : 1 ≤ M) (t : ℝ) :
    let s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * I
    let H₁ : ℂ → ℂ := fun w ↦ headDiv M (s + w) * (M : ℂ) ^ w * Complex.exp (w ^ 2)
    Integrable (fun y : ℝ ↦ H₁ ((1 : ℂ) + (y : ℂ) * I) / ((1 : ℂ) + (y : ℂ) * I)) ∧
    (1 / (2 * (π : ℂ))) *
        (∫ y : ℝ, H₁ ((1 : ℂ) + (y : ℂ) * I) / ((1 : ℂ) + (y : ℂ) * I)) -
      (1 / (2 * (π : ℂ))) *
        (∫ y : ℝ, H₁ ((-(1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) /
          ((-(1 / 4 : ℝ) : ℂ) + (y : ℂ) * I)) = headDiv M s := by
  intro s H₁
  have hMne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hlogM_nn : 0 ≤ 1 + Real.log M := by
    linarith [Real.log_nonneg (Nat.one_le_cast (α := ℝ).mpr hM)]
  have hH₁_bd : ∀ x y : ℝ, -(1 / 4 : ℝ) ≤ x → x ≤ 1 →
      ‖H₁ ((x : ℂ) + (y : ℂ) * I)‖ ≤
        ((M : ℝ) * (1 + Real.log M)) * (M : ℝ) * Real.exp 1 * Real.exp (-(y ^ 2)) :=
    fun x y hx_lo hx_hi ↦ by
      have hhead : ‖headDiv M (s + ((x : ℂ) + (y : ℂ) * I))‖ ≤ (M : ℝ) * (1 + Real.log M) :=
        norm_headDiv_le_of_re_nonneg hM (by simp [s]; linarith)
      have hMw : ‖(M : ℂ) ^ ((x : ℂ) + (y : ℂ) * I)‖ ≤ (M : ℝ) := by
        calc ‖(M : ℂ) ^ ((x : ℂ) + (y : ℂ) * I)‖ = (M : ℝ) ^ x := by
              rw [norm_nat_cpow_eq hM]; simp
          _ ≤ (M : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hM) hx_hi
          _ = (M : ℝ) := Real.rpow_one _
      have hexp : ‖Complex.exp (((x : ℂ) + (y : ℂ) * I) ^ 2)‖ ≤
          Real.exp 1 * Real.exp (-(y ^ 2)) := by
        have hre : (((x : ℂ) + (y : ℂ) * I) ^ 2).re = x ^ 2 - y ^ 2 := by
          simp [sq, Complex.mul_re]
        rw [Complex.norm_exp, hre, ← Real.exp_add]
        exact Real.exp_le_exp.mpr (by nlinarith [sq_le_sq' (by linarith : -1 ≤ x) hx_hi])
      dsimp only [H₁]; rw [norm_mul, norm_mul]
      calc ‖headDiv M (s + ((x : ℂ) + (y : ℂ) * I))‖ * ‖(M : ℂ) ^ ((x : ℂ) + (y : ℂ) * I)‖ *
            ‖Complex.exp (((x : ℂ) + (y : ℂ) * I) ^ 2)‖
          ≤ ((M : ℝ) * (1 + Real.log M)) * (M : ℝ) * (Real.exp 1 * Real.exp (-(y ^ 2))) :=
            mul_le_mul (mul_le_mul hhead hMw (norm_nonneg _) (by positivity))
              hexp (norm_nonneg _) (by positivity)
        _ = _ := by ring
  refine ⟨?_, ?_⟩
  · have hcont : Continuous
        (fun y : ℝ ↦ H₁ ((1 : ℂ) + (y : ℂ) * I) / ((1 : ℂ) + (y : ℂ) * I)) :=
      continuous_iff_continuousAt.mpr fun y ↦ by
        have hne : (1 : ℂ) + (y : ℂ) * I ≠ 0 := fun h0 ↦ by
          have := congrArg Complex.re h0; simp at this
        have h1 : ContinuousAt (fun v : ℝ ↦ headDiv M (s + ((1 : ℂ) + (v : ℂ) * I))) y :=
          (differentiable_headDiv M).continuous.continuousAt.comp (by fun_prop)
        have h2 : ContinuousAt (fun v : ℝ ↦ (M : ℂ) ^ ((1 : ℂ) + (v : ℂ) * I)) y :=
          (Continuous.const_cpow (by fun_prop) (Or.inl hMne)).continuousAt
        have h3 : ContinuousAt (fun v : ℝ ↦ Complex.exp (((1 : ℂ) + (v : ℂ) * I) ^ 2)) y := by
          fun_prop
        exact ((h1.mul h2).mul h3).div (by fun_prop) hne
    refine ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)).const_mul
      (((M : ℝ) * (1 + Real.log M)) * (M : ℝ) * Real.exp 1)).mono'
      hcont.aestronglyMeasurable (Eventually.of_forall fun y ↦ ?_)
    have hden : 1 ≤ ‖(1 : ℂ) + (y : ℂ) * I‖ := by
      simpa using Complex.abs_re_le_norm ((1 : ℂ) + (y : ℂ) * I)
    rw [norm_div]
    refine (div_le_self (norm_nonneg _) hden).trans ?_
    have h := hH₁_bd 1 y (by norm_num) le_rfl
    simpa only [Complex.ofReal_one, neg_mul, one_mul] using h
  · have hH₁_diff : DifferentiableOn ℂ H₁
        {w : ℂ | -(1 / 4 : ℝ) - 1 / 8 < w.re ∧ w.re < 1 + 1 / 8} := fun w _ ↦
      ((((differentiable_headDiv M).differentiableAt.comp w (differentiableAt_id.const_add s)).mul
        (differentiableAt_id.const_cpow (c := (M : ℂ)) (Or.inl hMne))).mul
        (Complex.differentiable_exp.differentiableAt.comp w
          (differentiableAt_id.pow 2))).differentiableWithinAt
    have h := vertical_shift_simple_pole (H := H₁) (a := -(1 / 4 : ℝ)) (b := 1)
      (C := ((M : ℝ) * (1 + Real.log M)) * (M : ℝ) * Real.exp 1) (B := 0)
      (by norm_num) (by norm_num) (by positivity) le_rfl hH₁_diff fun x y hxa hxb _ ↦ by
        rw [Real.rpow_zero, mul_one]; exact hH₁_bd x y hxa hxb
    have h0 : H₁ 0 = headDiv M s := by simp [H₁]
    simpa only [Complex.ofReal_one, Complex.ofReal_neg, h0] using h

private lemma zeta_sq_chi_headDiv_shift {Cχ : ℝ} (hCχ : 0 < Cχ)
    (hχ_bd : ∀ z : ℂ, -(1 / 2 : ℝ) ≤ z.re → z.re ≤ 3 / 4 →
      ‖chiFactor z‖ ≤ Cχ * (1 + |z.im|) ^ (1 / 2 - z.re))
    {M : ℕ} (hM : 1 ≤ M) (t : ℝ) :
    let s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * I
    let H₂ : ℂ → ℂ := fun w ↦
      (chiFactor (s + w)) ^ 2 * headDiv M (1 - s - w) * (M : ℂ) ^ w * Complex.exp (w ^ 2)
    Integrable (fun y : ℝ ↦ H₂ ((-1 : ℂ) + (y : ℂ) * I) / ((-1 : ℂ) + (y : ℂ) * I)) ∧
    (1 / (2 * (π : ℂ))) *
        (∫ y : ℝ, H₂ (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) / (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I)) -
      (1 / (2 * (π : ℂ))) *
        (∫ y : ℝ, H₂ ((-1 : ℂ) + (y : ℂ) * I) / ((-1 : ℂ) + (y : ℂ) * I)) =
      (chiFactor s) ^ 2 * headDiv M (1 - s) := by
  intro s H₂
  have hMne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hlogM_nn : 0 ≤ 1 + Real.log M := by
    linarith [Real.log_nonneg (Nat.one_le_cast (α := ℝ).mpr hM)]
  have hH₂_bd : ∀ x y : ℝ, -1 ≤ x → x ≤ 1 / 4 →
      ‖H₂ ((x : ℂ) + (y : ℂ) * I)‖ ≤
        (Cχ ^ 2 * (1 + |t|) ^ 2 * ((M : ℝ) * (1 + Real.log M)) * (M : ℝ) * Real.exp 1) *
          (1 + |y|) ^ (2 : ℝ) * Real.exp (-(y ^ 2)) := fun x y hx_lo hx_hi ↦ by
    set w : ℂ := (x : ℂ) + (y : ℂ) * I
    have hsw_lo : -(1 / 2 : ℝ) ≤ (s + w).re := by simp [s, w]; linarith
    have hsw_hi : (s + w).re ≤ 3 / 4 := by simp [s, w]; linarith
    have hchi := hχ_bd (s + w) hsw_lo hsw_hi
    have hchi2 : ‖(chiFactor (s + w)) ^ 2‖ ≤ Cχ ^ 2 * (1 + |t|) ^ 2 * (1 + |y|) ^ (2 : ℝ) := by
      have hexp_le : 1 / 2 - (s + w).re ≤ 1 := by simp [s, w]; linarith
      have h1y : 1 + |(s + w).im| ≤ (1 + |t|) * (1 + |y|) := by
        rw [show (s + w).im = t + y by simp [s, w]]
        have := abs_add_le t y; nlinarith [abs_nonneg t, abs_nonneg y]
      have hrp : (1 + |(s + w).im|) ^ (1 / 2 - (s + w).re) ≤ (1 + |t|) * (1 + |y|) := by
        calc (1 + |(s + w).im|) ^ (1 / 2 - (s + w).re)
            ≤ (1 + |(s + w).im|) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg (s + w).im]) hexp_le
          _ = 1 + |(s + w).im| := Real.rpow_one _
          _ ≤ (1 + |t|) * (1 + |y|) := h1y
      rw [norm_pow]
      have hsq := pow_le_pow_left₀ (norm_nonneg _)
        (hchi.trans (mul_le_mul_of_nonneg_left hrp hCχ.le)) 2
      rw [mul_pow, mul_pow, ← Real.rpow_two (1 + |y|)] at hsq
      linarith
    have hhead : ‖headDiv M (1 - s - w)‖ ≤ (M : ℝ) * (1 + Real.log M) :=
      norm_headDiv_le_of_re_nonneg hM (by simp [s, w]; linarith)
    have hMw : ‖(M : ℂ) ^ w‖ ≤ (M : ℝ) := by
      calc ‖(M : ℂ) ^ w‖ = (M : ℝ) ^ x := by rw [norm_nat_cpow_eq hM]; simp [w]
        _ ≤ (M : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hM) (by linarith)
        _ = (M : ℝ) := Real.rpow_one _
    have hexp : ‖Complex.exp (w ^ 2)‖ ≤ Real.exp 1 * Real.exp (-(y ^ 2)) := by
      have hre : (w ^ 2).re = x ^ 2 - y ^ 2 := by simp [w, sq, Complex.mul_re]
      rw [Complex.norm_exp, hre, ← Real.exp_add]
      exact Real.exp_le_exp.mpr
        (by nlinarith [sq_le_sq' (by linarith : -1 ≤ x) (by linarith : x ≤ 1)])
    dsimp only [H₂]; rw [norm_mul, norm_mul, norm_mul]
    calc ‖chiFactor (s + w) ^ 2‖ * ‖headDiv M (1 - s - w)‖ * ‖(M : ℂ) ^ w‖ * ‖Complex.exp (w ^ 2)‖
        ≤ (Cχ ^ 2 * (1 + |t|) ^ 2 * (1 + |y|) ^ (2 : ℝ)) *
            ((M : ℝ) * (1 + Real.log M)) * (M : ℝ) * (Real.exp 1 * Real.exp (-(y ^ 2))) := by
          gcongr
      _ = _ := by ring
  refine ⟨?_, ?_⟩
  · have hcont : Continuous
        (fun y : ℝ ↦ H₂ ((-1 : ℂ) + (y : ℂ) * I) / ((-1 : ℂ) + (y : ℂ) * I)) :=
      continuous_iff_continuousAt.mpr fun y ↦ by
        have hne : (-1 : ℂ) + (y : ℂ) * I ≠ 0 := fun h0 ↦ by
          have := congrArg Complex.re h0; simp at this
        have hopen : IsOpen {z : ℂ | z.re < 1} := isOpen_lt Complex.continuous_re continuous_const
        have hmem : s + ((-1 : ℂ) + (y : ℂ) * I) ∈ {z : ℂ | z.re < 1} := by simp [s]; norm_num
        have h1 : ContinuousAt
            (fun v : ℝ ↦ (chiFactor (s + ((-1 : ℂ) + (v : ℂ) * I))) ^ 2) y :=
          (ContinuousAt.comp (g := chiFactor)
            (f := fun v : ℝ ↦ s + ((-1 : ℂ) + (v : ℂ) * I))
            ((differentiableOn_chiFactor _ hmem).differentiableAt
              (hopen.mem_nhds hmem)).continuousAt (by fun_prop)).pow 2
        have h2 : ContinuousAt (fun v : ℝ ↦ headDiv M (1 - s - ((-1 : ℂ) + (v : ℂ) * I))) y :=
          (differentiable_headDiv M).continuous.continuousAt.comp (by fun_prop)
        have h3 : ContinuousAt (fun v : ℝ ↦ (M : ℂ) ^ ((-1 : ℂ) + (v : ℂ) * I)) y :=
          (Continuous.const_cpow (by fun_prop) (Or.inl hMne)).continuousAt
        have h4 : ContinuousAt (fun v : ℝ ↦ Complex.exp (((-1 : ℂ) + (v : ℂ) * I) ^ 2)) y := by
          fun_prop
        exact (((h1.mul h2).mul h3).mul h4).div (by fun_prop) hne
    refine ((integrable_rpow_mul_exp_neg_sq 2).const_mul
      (Cχ ^ 2 * (1 + |t|) ^ 2 * ((M : ℝ) * (1 + Real.log M)) * (M : ℝ) * Real.exp 1)).mono'
      hcont.aestronglyMeasurable (Eventually.of_forall fun y ↦ ?_)
    have hden : 1 ≤ ‖(-1 : ℂ) + (y : ℂ) * I‖ := by
      simpa using Complex.abs_re_le_norm ((-1 : ℂ) + (y : ℂ) * I)
    rw [norm_div]
    refine (div_le_self (norm_nonneg _) hden).trans ?_
    have h := hH₂_bd (-1) y le_rfl (by norm_num)
    simpa only [Complex.ofReal_neg, Complex.ofReal_one, mul_assoc] using h
  · have hH₂_diff : DifferentiableOn ℂ H₂
        {w : ℂ | (-1 : ℝ) - 1 / 8 < w.re ∧ w.re < 1 / 4 + 1 / 8} := fun w hw ↦ by
      have hopen : IsOpen {z : ℂ | z.re < 1} := isOpen_lt Complex.continuous_re continuous_const
      have hsw : s + w ∈ {z : ℂ | z.re < 1} := by simp [s]; linarith [hw.2]
      have h1 : DifferentiableAt ℂ (fun z : ℂ ↦ (chiFactor (s + z)) ^ 2) w :=
        (((differentiableOn_chiFactor _ hsw).differentiableAt (hopen.mem_nhds hsw)).comp w
          (differentiableAt_id.const_add s)).pow 2
      have h2 : DifferentiableAt ℂ (fun z : ℂ ↦ headDiv M (1 - s - z)) w :=
        (differentiable_headDiv M).differentiableAt.comp w
          ((differentiableAt_const _).sub differentiableAt_id)
      have h3 : DifferentiableAt ℂ (fun z : ℂ ↦ (M : ℂ) ^ z) w :=
        differentiableAt_id.const_cpow (Or.inl hMne)
      have h4 : DifferentiableAt ℂ (fun z : ℂ ↦ Complex.exp (z ^ 2)) w :=
        Complex.differentiable_exp.differentiableAt.comp w (differentiableAt_id.pow 2)
      exact (((h1.mul h2).mul h3).mul h4).differentiableWithinAt
    have h := vertical_shift_simple_pole (H := H₂) (a := -1) (b := 1 / 4)
      (C := Cχ ^ 2 * (1 + |t|) ^ 2 * ((M : ℝ) * (1 + Real.log M)) * (M : ℝ) * Real.exp 1)
      (B := 2) (by norm_num) (by norm_num) (by positivity) (by norm_num) hH₂_diff
      fun x y hxa hxb _ ↦ hH₂_bd x y hxa hxb
    have h0 : H₂ 0 = (chiFactor s) ^ 2 * headDiv M (1 - s) := by simp [H₂]
    simpa only [Complex.ofReal_neg, Complex.ofReal_one, h0] using h

/-- Gaussian-smoothed vertical contour decomposition of `ζ(1/2 + it) ^ 2` for `|t| ≥ 2` and
truncation parameter `M ≥ 1`, with an exponentially small residue bound at `s = 1`. -/
theorem exists_zeta_sq_decomposition :
    ∃ C_res : ℝ, 0 < C_res ∧ ∀ (M : ℕ), 1 ≤ M → ∀ t : ℝ, 2 ≤ |t| →
      let s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * I
      ∃ R : ℂ, ‖R‖ ≤ C_res * Real.sqrt M * (1 + Real.log M + |t|) * Real.exp (-(t ^ 2)) ∧
        (riemannZeta s) ^ 2 =
          headDiv M s + (chiFactor s) ^ 2 * headDiv M (1 - s) - R +
          (1 / (2 * (π : ℂ))) *
            (∫ y : ℝ, headDiv M (s + (-(1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) *
              (M : ℂ) ^ ((-(1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) *
              Complex.exp (((-(1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) ^ 2) /
              ((-(1 / 4 : ℝ) : ℂ) + (y : ℂ) * I)) +
          (1 / (2 * (π : ℂ))) *
            (∫ y : ℝ, tailDiv M (s + (1 : ℂ) + (y : ℂ) * I) *
              (M : ℂ) ^ ((1 : ℂ) + (y : ℂ) * I) *
              Complex.exp (((1 : ℂ) + (y : ℂ) * I) ^ 2) /
              ((1 : ℂ) + (y : ℂ) * I)) -
          (1 / (2 * (π : ℂ))) *
            (∫ y : ℝ, (chiFactor (s + ((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I)) ^ 2 *
              headDiv M (1 - s - (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I)) *
              (M : ℂ) ^ (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) *
              Complex.exp ((((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) ^ 2) /
              (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I)) -
          (1 / (2 * (π : ℂ))) *
            (∫ y : ℝ, (chiFactor (s + (-1 : ℂ) + (y : ℂ) * I)) ^ 2 *
              tailDiv M (1 - s - ((-1 : ℂ) + (y : ℂ) * I)) *
              (M : ℂ) ^ ((-1 : ℂ) + (y : ℂ) * I) *
              Complex.exp (((-1 : ℂ) + (y : ℂ) * I) ^ 2) /
              ((-1 : ℂ) + (y : ℂ) * I)) := by
  obtain ⟨Cs, Bs, hCs, hBs, hζ_strip⟩ := exists_norm_riemannZeta_le_on_strip (-1 / 2) (3 / 2)
  obtain ⟨Cχ, hCχ, hχ_bd⟩ := exists_norm_chiFactor_le
  refine ⟨Real.exp (1 / 4) * (‖deriv zetaPoleFactor 1‖ + 4), by positivity, fun M hM t ht ↦ ?_⟩
  intro s
  set F : ℂ → ℂ := fun w ↦
    (riemannZeta (s + w)) ^ 2 * (M : ℂ) ^ w * Complex.exp (w ^ 2) / w
  set H₁ : ℂ → ℂ := fun w ↦ headDiv M (s + w) * (M : ℂ) ^ w * Complex.exp (w ^ 2)
  set H₂ : ℂ → ℂ := fun w ↦
    (chiFactor (s + w)) ^ 2 * headDiv M (1 - s - w) * (M : ℂ) ^ w * Complex.exp (w ^ 2)
  obtain ⟨hint_pos, hint_neg, L₁, hL₁_bd, hmain⟩ :=
    zeta_sq_main_shift hCs hBs hζ_strip hM ht
  obtain ⟨hint_H1_pos, hshift1⟩ := zeta_sq_headDiv_shift hM t
  obtain ⟨hint_H2_neg, hshift2⟩ := zeta_sq_chi_headDiv_shift hCχ hχ_bd hM t
  change Integrable (fun y : ℝ ↦ F ((1 : ℂ) + (y : ℂ) * I)) at hint_pos
  change Integrable (fun y : ℝ ↦ F ((-1 : ℂ) + (y : ℂ) * I)) at hint_neg
  change (riemannZeta s) ^ 2 + L₁ =
    (1 / (2 * (π : ℂ))) * (∫ y : ℝ, F ((1 : ℂ) + (y : ℂ) * I)) -
      (1 / (2 * (π : ℂ))) * (∫ y : ℝ, F ((-1 : ℂ) + (y : ℂ) * I)) at hmain
  change Integrable
      (fun y : ℝ ↦ H₁ ((1 : ℂ) + (y : ℂ) * I) / ((1 : ℂ) + (y : ℂ) * I)) at hint_H1_pos
  change (1 / (2 * (π : ℂ))) *
        (∫ y : ℝ, H₁ ((1 : ℂ) + (y : ℂ) * I) / ((1 : ℂ) + (y : ℂ) * I)) -
      (1 / (2 * (π : ℂ))) *
        (∫ y : ℝ, H₁ ((-(1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) /
          ((-(1 / 4 : ℝ) : ℂ) + (y : ℂ) * I)) = headDiv M s at hshift1
  change Integrable
      (fun y : ℝ ↦ H₂ ((-1 : ℂ) + (y : ℂ) * I) / ((-1 : ℂ) + (y : ℂ) * I)) at hint_H2_neg
  change (1 / (2 * (π : ℂ))) *
        (∫ y : ℝ, H₂ (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) / (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I)) -
      (1 / (2 * (π : ℂ))) *
        (∫ y : ℝ, H₂ ((-1 : ℂ) + (y : ℂ) * I) / ((-1 : ℂ) + (y : ℂ) * I)) =
      (chiFactor s) ^ 2 * headDiv M (1 - s) at hshift2
  have hsplit_pos : ∫ y : ℝ, F ((1 : ℂ) + (y : ℂ) * I) =
      (∫ y : ℝ, H₁ ((1 : ℂ) + (y : ℂ) * I) / ((1 : ℂ) + (y : ℂ) * I)) +
      (∫ y : ℝ, tailDiv M (s + (1 : ℂ) + (y : ℂ) * I) * (M : ℂ) ^ ((1 : ℂ) + (y : ℂ) * I) *
        Complex.exp (((1 : ℂ) + (y : ℂ) * I) ^ 2) / ((1 : ℂ) + (y : ℂ) * I)) := by
    have hpt : ∀ y : ℝ, F ((1 : ℂ) + (y : ℂ) * I) -
        H₁ ((1 : ℂ) + (y : ℂ) * I) / ((1 : ℂ) + (y : ℂ) * I) =
        tailDiv M (s + (1 : ℂ) + (y : ℂ) * I) * (M : ℂ) ^ ((1 : ℂ) + (y : ℂ) * I) *
          Complex.exp (((1 : ℂ) + (y : ℂ) * I) ^ 2) / ((1 : ℂ) + (y : ℂ) * I) := fun y ↦ by
      dsimp only [F, H₁]
      have hre : 1 < (s + ((1 : ℂ) + (y : ℂ) * I)).re := by simp [s]
      rw [riemannZeta_sq_eq_headDiv_add_tailDiv M hre,
        show s + ((1 : ℂ) + (y : ℂ) * I) = s + (1 : ℂ) + (y : ℂ) * I by ring]
      ring
    have hsub := integral_sub hint_pos hint_H1_pos
    simp_rw [hpt] at hsub
    linear_combination -hsub
  have hsplit_neg : ∫ y : ℝ, F ((-1 : ℂ) + (y : ℂ) * I) =
      (∫ y : ℝ, H₂ ((-1 : ℂ) + (y : ℂ) * I) / ((-1 : ℂ) + (y : ℂ) * I)) +
      (∫ y : ℝ, (chiFactor (s + (-1 : ℂ) + (y : ℂ) * I)) ^ 2 *
        tailDiv M (1 - s - ((-1 : ℂ) + (y : ℂ) * I)) *
        (M : ℂ) ^ ((-1 : ℂ) + (y : ℂ) * I) * Complex.exp (((-1 : ℂ) + (y : ℂ) * I) ^ 2) /
        ((-1 : ℂ) + (y : ℂ) * I)) := by
    have hpt : ∀ y : ℝ, F ((-1 : ℂ) + (y : ℂ) * I) -
        H₂ ((-1 : ℂ) + (y : ℂ) * I) / ((-1 : ℂ) + (y : ℂ) * I) =
        (chiFactor (s + (-1 : ℂ) + (y : ℂ) * I)) ^ 2 *
          tailDiv M (1 - s - ((-1 : ℂ) + (y : ℂ) * I)) *
          (M : ℂ) ^ ((-1 : ℂ) + (y : ℂ) * I) * Complex.exp (((-1 : ℂ) + (y : ℂ) * I) ^ 2) /
          ((-1 : ℂ) + (y : ℂ) * I) := fun y ↦ by
      dsimp only [F, H₂]
      set z : ℂ := s + ((-1 : ℂ) + (y : ℂ) * I)
      have hz_lt : z.re < 1 := by simp [z, s]; norm_num
      have hz_ne0 : z ≠ 0 := fun h0 ↦ by
        have := congrArg Complex.re h0; simp [z, s] at this; norm_num at this
      have h1z_gt : 1 < (1 - z).re := by simp [z, s]; norm_num
      have h1z_eq : 1 - z = 1 - s - ((-1 : ℂ) + (y : ℂ) * I) := by simp [z]; ring
      rw [riemannZeta_eq_chiFactor_mul hz_lt hz_ne0, mul_pow,
        riemannZeta_sq_eq_headDiv_add_tailDiv M h1z_gt, h1z_eq,
        show z = s + (-1 : ℂ) + (y : ℂ) * I by simp [z]; ring]
      ring
    have hsub := integral_sub hint_neg hint_H2_neg
    simp_rw [hpt] at hsub
    linear_combination -hsub
  have h1' : (1 / (2 * (π : ℂ))) *
      (∫ y : ℝ, H₁ ((-(1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) /
        ((-(1 / 4 : ℝ) : ℂ) + (y : ℂ) * I)) =
      (1 / (2 * (π : ℂ))) *
        (∫ y : ℝ, headDiv M (s + (-(1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) *
          (M : ℂ) ^ ((-(1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) *
          Complex.exp (((-(1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) ^ 2) /
          ((-(1 / 4 : ℝ) : ℂ) + (y : ℂ) * I)) := by
    congr 1; refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only [H₁]
    rw [show s + ((-(1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) = s + (-(1 / 4 : ℝ) : ℂ) + (y : ℂ) * I by ring]
  have h2' : (1 / (2 * (π : ℂ))) *
      (∫ y : ℝ, H₂ (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) /
        (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I)) =
      (1 / (2 * (π : ℂ))) *
        (∫ y : ℝ, (chiFactor (s + ((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I)) ^ 2 *
          headDiv M (1 - s - (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I)) *
          (M : ℂ) ^ (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) *
          Complex.exp ((((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) ^ 2) /
          (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I)) := by
    congr 1; refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only [H₂]
    rw [show s + (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) = s + ((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I by ring]
  refine ⟨L₁, hL₁_bd, ?_⟩
  rw [hsplit_pos, hsplit_neg] at hmain
  linear_combination hmain + hshift1 + hshift2 + h1' - h2'

/-! ### Section 6: Gaussian-weighted Cauchy–Schwarz / Fubini `L²` bound -/

private lemma sq_integral_mul_le {f g : ℝ → ℝ} (hf : Integrable (fun y ↦ f y ^ 2))
    (hg : Integrable (fun y ↦ g y ^ 2)) (hfg : Integrable (fun y ↦ f y * g y)) :
    (∫ y : ℝ, f y * g y) ^ 2 ≤ (∫ y : ℝ, f y ^ 2) * (∫ y : ℝ, g y ^ 2) := by
  set A : ℝ := ∫ y : ℝ, f y ^ 2
  set B : ℝ := ∫ y : ℝ, f y * g y
  set C : ℝ := ∫ y : ℝ, g y ^ 2
  have hq : ∀ r : ℝ, 0 ≤ A * r ^ 2 + 2 * B * r + C := fun r ↦ by
    have h12 : Integrable (fun y ↦ f y ^ 2 * r ^ 2 + 2 * (f y * g y) * r) :=
      (hf.mul_const (r ^ 2)).add ((hfg.const_mul 2).mul_const r)
    have hfun : (fun y : ℝ ↦ (f y * r + g y) ^ 2) =
        fun y ↦ (f y ^ 2 * r ^ 2 + 2 * (f y * g y) * r) + g y ^ 2 :=
      funext fun y ↦ by ring
    have hnn : 0 ≤ ∫ y : ℝ, (f y * r + g y) ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
    have heq : ∫ y : ℝ, (f y * r + g y) ^ 2 = A * r ^ 2 + 2 * B * r + C := by
      rw [hfun, integral_add h12 hg,
        integral_add (hf.mul_const _) ((hfg.const_mul 2).mul_const r),
        integral_mul_const, integral_mul_const, integral_const_mul]
    linarith
  have hA_nn : 0 ≤ A := integral_nonneg fun _ ↦ sq_nonneg _
  by_cases hA0 : A = 0
  · by_contra hgt; push Not at hgt
    rw [hA0, zero_mul] at hgt
    have hBne : B ≠ 0 := fun hB ↦ by rw [hB, zero_pow two_ne_zero] at hgt; exact lt_irrefl 0 hgt
    have hbad := hq (-(C + 1) / (2 * B))
    rw [hA0, zero_mul, zero_add] at hbad
    have hsimp : 2 * B * (-(C + 1) / (2 * B)) + C = -1 := by field_simp [hBne]; ring
    linarith
  · have hA_pos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
    have hmin := hq (-B / A)
    have hval : A * (-B / A) ^ 2 + 2 * B * (-B / A) + C = (A * C - B ^ 2) / A := by
      field_simp [hA_pos.ne']; ring
    rw [hval, div_nonneg_iff] at hmin
    rcases hmin with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith

/-- **Gaussian-weighted Cauchy–Schwarz / Fubini `L²` bound**: if `‖K t y‖` decays like
`A * (1 + |y|) ^ m * exp (-y ^ 2)` and `G t y` is uniformly bounded with `L²`-norm at most `B`
in `t ∈ Ioc a b` uniformly in `y`, then `t ↦ ‖∫ y, K t y * G t y‖ ^ 2` is integrable on `Ioc a b`
with integral at most `√π * A ^ 2 * (∫ y, (1 + |y|) ^ (2 * m) * exp (-y ^ 2)) * B`. -/
lemma integral_norm_integral_sq_le {a b A B m C_G : ℝ} (hA : 0 ≤ A)
    {K G : ℝ → ℝ → ℂ}
    (hK_meas : AEStronglyMeasurable (Function.uncurry K)
      ((volume.restrict (Set.Ioc a b)).prod volume))
    (hG_meas : AEStronglyMeasurable (Function.uncurry G)
      ((volume.restrict (Set.Ioc a b)).prod volume))
    (hK_meas_t : ∀ t ∈ Set.Ioc a b, AEStronglyMeasurable (K t) volume)
    (hG_meas_t : ∀ t ∈ Set.Ioc a b, AEStronglyMeasurable (G t) volume)
    (hK_bd : ∀ t ∈ Set.Ioc a b, ∀ y : ℝ,
      ‖K t y‖ ≤ A * (1 + |y|) ^ m * Real.exp (-(y ^ 2)))
    (hG_bd : ∀ t ∈ Set.Ioc a b, ∀ y : ℝ, ‖G t y‖ ≤ C_G)
    (hG_L2 : ∀ y : ℝ, ∫ t in Set.Ioc a b, ‖G t y‖ ^ 2 ≤ B) :
    IntegrableOn (fun t : ℝ ↦ ‖∫ y : ℝ, K t y * G t y‖ ^ 2) (Set.Ioc a b) ∧
    ∫ t in Set.Ioc a b, ‖∫ y : ℝ, K t y * G t y‖ ^ 2 ≤
      Real.sqrt π * A ^ 2 * (∫ y : ℝ, (1 + |y|) ^ (2 * m) * Real.exp (-(y ^ 2))) * B := by
  have hg0 : ∫ y : ℝ, (Real.exp (-(y ^ 2 / 2))) ^ 2 = Real.sqrt π := by
    have heq : (fun y : ℝ ↦ (Real.exp (-(y ^ 2 / 2))) ^ 2) = fun y ↦ Real.exp (-1 * y ^ 2) :=
      funext fun y ↦ by rw [sq, ← Real.exp_add]; congr 1; ring
    rw [heq, integral_gaussian (1 : ℝ), div_one]
  have hf_int : Integrable (fun y : ℝ ↦ (Real.exp (-(y ^ 2 / 2))) ^ 2) := by
    refine (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)).congr
      (Eventually.of_forall fun y ↦ ?_)
    exact (show (Real.exp (-(y ^ 2 / 2))) ^ 2 = Real.exp (-1 * y ^ 2) by
      rw [sq, ← Real.exp_add]; congr 1; ring).symm
  have hprod_dom : Integrable (fun p : ℝ × ℝ ↦
      (1 + |p.2|) ^ (2 * m) * Real.exp (-(p.2 ^ 2)) * ‖G p.1 p.2‖ ^ 2)
      ((volume.restrict (Set.Ioc a b)).prod volume) := by
    have hconst_t : Integrable (fun _ : ℝ ↦ C_G ^ 2) (volume.restrict (Set.Ioc a b)) :=
      integrableOn_const (by simp)
    have hprod_mul := hconst_t.mul_prod (integrable_rpow_mul_exp_neg_sq (2 * m))
    refine hprod_mul.mono' ?_ ?_
    · have h1 : AEStronglyMeasurable
          (fun p : ℝ × ℝ ↦ (1 + |p.2|) ^ (2 * m) * Real.exp (-(p.2 ^ 2)))
          ((volume.restrict (Set.Ioc a b)).prod volume) :=
        (Continuous.mul (Continuous.rpow_const (by fun_prop)
          fun p ↦ Or.inl (by linarith [abs_nonneg p.2])) (by fun_prop)).aestronglyMeasurable
      exact h1.mul ((hG_meas.norm).pow 2)
    · have hae : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Set.Ioc a b)).prod volume), p.1 ∈ Set.Ioc a b :=
        Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
      filter_upwards [hae] with p hp
      rw [Real.norm_of_nonneg (by positivity)]
      have hsq : ‖G p.1 p.2‖ ^ 2 ≤ C_G ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hG_bd p.1 hp p.2) 2
      have hnn : 0 ≤ (1 + |p.2|) ^ (2 * m) * Real.exp (-(p.2 ^ 2)) := by positivity
      calc (1 + |p.2|) ^ (2 * m) * Real.exp (-(p.2 ^ 2)) * ‖G p.1 p.2‖ ^ 2
          ≤ (1 + |p.2|) ^ (2 * m) * Real.exp (-(p.2 ^ 2)) * C_G ^ 2 :=
            mul_le_mul_of_nonneg_left hsq hnn
        _ = C_G ^ 2 * ((1 + |p.2|) ^ (2 * m) * Real.exp (-(p.2 ^ 2))) := by ring
  have hpoint : ∀ t ∈ Set.Ioc a b,
      ‖∫ y : ℝ, K t y * G t y‖ ^ 2 ≤
        Real.sqrt π * A ^ 2 *
          ∫ y : ℝ, (1 + |y|) ^ (2 * m) * Real.exp (-(y ^ 2)) * ‖G t y‖ ^ 2 := fun t ht ↦ by
    set g : ℝ → ℝ := fun y ↦ A * (1 + |y|) ^ m * Real.exp (-(y ^ 2 / 2)) * ‖G t y‖
    have hg_sq_eq : ∀ y : ℝ, g y ^ 2 =
        A ^ 2 * ((1 + |y|) ^ (2 * m) * Real.exp (-(y ^ 2)) * ‖G t y‖ ^ 2) := fun y ↦ by
      dsimp only [g]
      have hpow : ((1 + |y|) ^ m) ^ 2 = (1 + |y|) ^ (2 * m) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; push_cast; ring_nf
      have hexp : (Real.exp (-(y ^ 2 / 2))) ^ 2 = Real.exp (-(y ^ 2)) := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      calc (A * (1 + |y|) ^ m * Real.exp (-(y ^ 2 / 2)) * ‖G t y‖) ^ 2
          = A ^ 2 * ((1 + |y|) ^ m) ^ 2 * (Real.exp (-(y ^ 2 / 2))) ^ 2 * ‖G t y‖ ^ 2 := by ring
        _ = A ^ 2 * ((1 + |y|) ^ (2 * m) * Real.exp (-(y ^ 2)) * ‖G t y‖ ^ 2) := by
            rw [hpow, hexp]; ring
    have hg_int : Integrable (fun y : ℝ ↦ g y ^ 2) := by
      refine ((integrable_rpow_mul_exp_neg_sq (2 * m)).const_mul (A ^ 2 * C_G ^ 2)).mono' ?_
        (Eventually.of_forall fun y ↦ ?_)
      · simp_rw [hg_sq_eq]
        have hc : Continuous (fun y : ℝ ↦ (1 + |y|) ^ (2 * m) * Real.exp (-(y ^ 2))) :=
          Continuous.mul (Continuous.rpow_const (by fun_prop)
            fun y ↦ Or.inl (by linarith [abs_nonneg y])) (by fun_prop)
        exact ((hc.aestronglyMeasurable.mul ((hG_meas_t t ht).norm.pow 2)).const_mul _)
      · rw [Real.norm_of_nonneg (sq_nonneg _), hg_sq_eq]
        have hsq : ‖G t y‖ ^ 2 ≤ C_G ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hG_bd t ht y) 2
        have hnn : 0 ≤ (1 + |y|) ^ (2 * m) * Real.exp (-(y ^ 2)) := by positivity
        calc A ^ 2 * ((1 + |y|) ^ (2 * m) * Real.exp (-(y ^ 2)) * ‖G t y‖ ^ 2)
            ≤ A ^ 2 * ((1 + |y|) ^ (2 * m) * Real.exp (-(y ^ 2)) * C_G ^ 2) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq hnn) (sq_nonneg A)
          _ = A ^ 2 * C_G ^ 2 * ((1 + |y|) ^ (2 * m) * Real.exp (-(y ^ 2))) := by ring
    have hfg_eq : ∀ y : ℝ, Real.exp (-(y ^ 2 / 2)) * g y =
        A * (1 + |y|) ^ m * Real.exp (-(y ^ 2)) * ‖G t y‖ := fun y ↦ by
      dsimp only [g]
      have hexp : Real.exp (-(y ^ 2 / 2)) * Real.exp (-(y ^ 2 / 2)) = Real.exp (-(y ^ 2)) := by
        rw [← Real.exp_add]; congr 1; ring
      calc Real.exp (-(y ^ 2 / 2)) * (A * (1 + |y|) ^ m * Real.exp (-(y ^ 2 / 2)) * ‖G t y‖)
          = A * (1 + |y|) ^ m * (Real.exp (-(y ^ 2 / 2)) * Real.exp (-(y ^ 2 / 2))) *
              ‖G t y‖ := by ring
        _ = _ := by rw [hexp]
    have hfg_int : Integrable (fun y : ℝ ↦ Real.exp (-(y ^ 2 / 2)) * g y) := by
      refine ((integrable_rpow_mul_exp_neg_sq m).const_mul (A * C_G)).mono' ?_
        (Eventually.of_forall fun y ↦ ?_)
      · simp_rw [hfg_eq]
        have hc : Continuous (fun y : ℝ ↦ A * (1 + |y|) ^ m * Real.exp (-(y ^ 2))) :=
          Continuous.mul (continuous_const.mul (Continuous.rpow_const (by fun_prop)
            fun y ↦ Or.inl (by linarith [abs_nonneg y]))) (by fun_prop)
        exact hc.aestronglyMeasurable.mul (hG_meas_t t ht).norm
      · rw [Real.norm_of_nonneg (by dsimp only [g]; positivity), hfg_eq]
        calc A * (1 + |y|) ^ m * Real.exp (-(y ^ 2)) * ‖G t y‖
            ≤ A * (1 + |y|) ^ m * Real.exp (-(y ^ 2)) * C_G :=
              mul_le_mul_of_nonneg_left (hG_bd t ht y) (by positivity)
          _ = A * C_G * ((1 + |y|) ^ m * Real.exp (-(y ^ 2))) := by ring
    have hKG_int : Integrable (fun y : ℝ ↦ K t y * G t y) := by
      refine hfg_int.mono' ((hK_meas_t t ht).mul (hG_meas_t t ht)) (Eventually.of_forall fun y ↦ ?_)
      rw [norm_mul, hfg_eq]
      exact mul_le_mul_of_nonneg_right (hK_bd t ht y) (norm_nonneg _)
    have hnorm_le : ‖∫ y : ℝ, K t y * G t y‖ ≤ ∫ y : ℝ, Real.exp (-(y ^ 2 / 2)) * g y := by
      refine (norm_integral_le_integral_norm _).trans
        (integral_mono hKG_int.norm hfg_int fun y ↦ ?_)
      rw [norm_mul, hfg_eq]
      exact mul_le_mul_of_nonneg_right (hK_bd t ht y) (norm_nonneg _)
    have hcs := sq_integral_mul_le hf_int hg_int hfg_int
    rw [hg0] at hcs
    simp_rw [hg_sq_eq, integral_const_mul] at hcs
    calc ‖∫ y : ℝ, K t y * G t y‖ ^ 2
        ≤ (∫ y : ℝ, Real.exp (-(y ^ 2 / 2)) * g y) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
      _ ≤ Real.sqrt π * (A ^ 2 * ∫ y : ℝ,
            (1 + |y|) ^ (2 * m) * Real.exp (-(y ^ 2)) * ‖G t y‖ ^ 2) := hcs
      _ = Real.sqrt π * A ^ 2 *
            ∫ y : ℝ, (1 + |y|) ^ (2 * m) * Real.exp (-(y ^ 2)) * ‖G t y‖ ^ 2 := by ring
  have hrhs_int : IntegrableOn
      (fun t : ℝ ↦ Real.sqrt π * A ^ 2 *
        ∫ y : ℝ, (1 + |y|) ^ (2 * m) * Real.exp (-(y ^ 2)) * ‖G t y‖ ^ 2) (Set.Ioc a b) :=
    hprod_dom.integral_prod_left.const_mul _
  have hLHS_int : IntegrableOn (fun t : ℝ ↦ ‖∫ y : ℝ, K t y * G t y‖ ^ 2) (Set.Ioc a b) := by
    refine hrhs_int.mono' ?_ ?_
    · have hm_int : AEStronglyMeasurable (fun t : ℝ ↦ ∫ y : ℝ, K t y * G t y)
          (volume.restrict (Set.Ioc a b)) :=
        (hK_meas.mul hG_meas).integral_prod_right'
      exact hm_int.norm.pow 2
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hpoint t ht
  refine ⟨hLHS_int, ?_⟩
  calc ∫ t in Set.Ioc a b, ‖∫ y : ℝ, K t y * G t y‖ ^ 2
      ≤ ∫ t in Set.Ioc a b, Real.sqrt π * A ^ 2 *
          ∫ y : ℝ, (1 + |y|) ^ (2 * m) * Real.exp (-(y ^ 2)) * ‖G t y‖ ^ 2 :=
        integral_mono_ae hLHS_int hrhs_int
          (ae_restrict_of_forall_mem measurableSet_Ioc hpoint)
    _ = Real.sqrt π * A ^ 2 *
          ∫ y : ℝ, ∫ t in Set.Ioc a b,
            (1 + |y|) ^ (2 * m) * Real.exp (-(y ^ 2)) * ‖G t y‖ ^ 2 := by
        rw [integral_const_mul, MeasureTheory.integral_integral_swap hprod_dom]
    _ = Real.sqrt π * A ^ 2 *
          ∫ y : ℝ, ((1 + |y|) ^ (2 * m) * Real.exp (-(y ^ 2))) *
            (∫ t in Set.Ioc a b, ‖G t y‖ ^ 2) := by
        congr 1; refine integral_congr_ae (Eventually.of_forall fun y ↦ integral_const_mul _ _)
    _ ≤ Real.sqrt π * A ^ 2 *
          ∫ y : ℝ, ((1 + |y|) ^ (2 * m) * Real.exp (-(y ^ 2))) * B := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hint_lhs : Integrable (fun y : ℝ ↦
            ((1 + |y|) ^ (2 * m) * Real.exp (-(y ^ 2))) *
              (∫ t in Set.Ioc a b, ‖G t y‖ ^ 2)) := by
          have h := hprod_dom.integral_prod_right
          exact h.congr (Eventually.of_forall fun y ↦ by dsimp only; exact integral_const_mul _ _)
        exact integral_mono hint_lhs ((integrable_rpow_mul_exp_neg_sq (2 * m)).mul_const B)
          fun y ↦ mul_le_mul_of_nonneg_left (hG_L2 y) (by positivity)
    _ = Real.sqrt π * A ^ 2 * (∫ y : ℝ, (1 + |y|) ^ (2 * m) * Real.exp (-(y ^ 2))) * B := by
        rw [integral_mul_const]; ring

end RiemannZeta
