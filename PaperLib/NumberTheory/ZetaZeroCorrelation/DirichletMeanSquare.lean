/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.ZetaZeroCorrelation.MontgomeryExplicit

import PaperLib.NumberTheory.ZetaZeroCorrelation.HilbertInequality

/-!
# Mean Square of Montgomery's Explicit-Formula Main Term

Evaluates the `L^2([0, T])` mean square of `montgomeryExplicitMain (T ^ α)` uniformly on
`[0, 1 - δ]` under `RiemannHypothesis`, combining oscillatory integration by parts on the cross
term, Montgomery–Vaughan's mean-value theorem for Dirichlet series, and Stieltjes integration by
parts against `Ψ₂(u) = ∑_{n ≤ u} Λ(n)^2`.

## Main declarations

* `RiemannZeta.PairCorrelation.montgomeryDirichletCoeff`,
  `RiemannZeta.PairCorrelation.montgomeryDirichletCoeff_def`,
  `RiemannZeta.PairCorrelation.montgomeryDirichletCoeff_zero`,
  `RiemannZeta.PairCorrelation.montgomeryDirichletCoeff_one`,
  `RiemannZeta.PairCorrelation.montgomeryDirichletCoeff_nonneg`,
  `RiemannZeta.PairCorrelation.summable_montgomeryDirichletCoeff`,
  `RiemannZeta.PairCorrelation.montgomeryDirichletSum_eq_tsum_montgomeryDirichletCoeff`
* `RiemannZeta.PairCorrelation.exists_abs_tsum_montgomeryDirichletCoeff_sq_sub_log_le`
* `RiemannZeta.PairCorrelation.exists_integral_norm_montgomeryExplicitMain_sq_sub_le`
-/

public section

open Complex Real Filter Finset MeasureTheory
open scoped Topology ArithmeticFunction

namespace RiemannZeta.PairCorrelation

/-! ## Section 1: Coefficients of `montgomeryDirichletSum` and Cross-Term Integral -/

/-- Real Dirichlet coefficient `a_n(x) = Λ(n) min(n / x, x / n) n^{-1/2}` appearing in
`montgomeryDirichletSum x t = ∑' n, a_n(x) n^{-it}`. -/
noncomputable def montgomeryDirichletCoeff (x : ℝ) (n : ℕ) : ℝ :=
  (Λ n : ℝ) * min ((n : ℝ) / x) (x / (n : ℝ)) * (n : ℝ) ^ (-(1 / 2 : ℝ))

/-- Definitional unfolding of `montgomeryDirichletCoeff`. -/
theorem montgomeryDirichletCoeff_def (x : ℝ) (n : ℕ) :
    montgomeryDirichletCoeff x n =
      (Λ n : ℝ) * min ((n : ℝ) / x) (x / (n : ℝ)) * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by rfl

@[simp, grind =]
theorem montgomeryDirichletCoeff_zero (x : ℝ) : montgomeryDirichletCoeff x 0 = 0 := by
  simp [montgomeryDirichletCoeff, ArithmeticFunction.map_zero]

@[simp, grind =]
theorem montgomeryDirichletCoeff_one (x : ℝ) : montgomeryDirichletCoeff x 1 = 0 := by
  simp [montgomeryDirichletCoeff]

/-- Nonnegativity of `montgomeryDirichletCoeff x n` for `x > 0`. -/
theorem montgomeryDirichletCoeff_nonneg {x : ℝ} (hx : 0 < x) (n : ℕ) :
    0 ≤ montgomeryDirichletCoeff x n :=
  mul_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
    (le_min (by positivity) (by positivity))) (by positivity)

private lemma cpow_ofReal_mul_I_of_pos {x : ℝ} (hx : 0 < x) (θ : ℝ) :
    (x : ℂ) ^ ((θ : ℂ) * Complex.I) = Complex.exp (((θ * Real.log x : ℝ) : ℂ) * Complex.I) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'), ← Complex.ofReal_log hx.le]
  congr 1; push_cast; ring

private lemma log_le_inv_rpow {y p : ℝ} (hy : 0 < y) (hp : 0 < p) : Real.log y ≤ p⁻¹ * y ^ p := by
  have hle : p * Real.log y ≤ y ^ p := by
    linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hy p), Real.log_rpow hy p]
  rwa [← le_inv_mul_iff₀ hp] at hle

private lemma rpow_neg_half_sq {u : ℝ} (hu : 0 < u) : (u ^ (-(1 / 2 : ℝ))) ^ 2 = u⁻¹ := by
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hu.le,
    show -(1 / 2 : ℝ) * (2 : ℕ) = -1 by norm_num, Real.rpow_neg_one]

private lemma vonMangoldt_sq_le_four_mul (n : ℕ) : (Λ n : ℝ) ^ 2 ≤ 4 * (n : ℝ) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [ArithmeticFunction.map_zero]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hlog : (Λ n : ℝ) ≤ 2 * (n : ℝ) ^ (1 / 2 : ℝ) :=
    ArithmeticFunction.vonMangoldt_le_log.trans
      ((log_le_inv_rpow hn_pos (p := 1 / 2) (by norm_num)).trans_eq (by ring))
  exact (pow_le_pow_left₀ ArithmeticFunction.vonMangoldt_nonneg hlog 2).trans_eq (by
    rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hn_pos.le,
      show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, Real.rpow_one]; ring)

private lemma summable_vonMangoldt_div_three_halves :
    Summable fun n : ℕ ↦ (Λ n : ℝ) / (n : ℝ) ^ (3 / 2 : ℝ) := by
  refine (((Real.summable_nat_rpow_inv (p := 5 / 4)).mpr (by norm_num)).mul_left 4).of_nonneg_of_le
    (fun _ ↦ div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)) fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp [ArithmeticFunction.map_zero]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hlog : (Λ n : ℝ) ≤ 4 * (n : ℝ) ^ (1 / 4 : ℝ) :=
    ArithmeticFunction.vonMangoldt_le_log.trans
      ((log_le_inv_rpow hn_pos (p := 1 / 4) (by norm_num)).trans_eq (by ring))
  calc (Λ n : ℝ) / (n : ℝ) ^ (3 / 2 : ℝ)
      ≤ (4 * (n : ℝ) ^ (1 / 4 : ℝ)) * (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg hn_pos.le]; gcongr
    _ = 4 * ((n : ℝ) ^ (5 / 4 : ℝ))⁻¹ := by
        rw [mul_assoc, ← Real.rpow_add hn_pos, ← Real.rpow_neg hn_pos.le]; congr 2; norm_num

private lemma inv_mul_montgomeryDirichletCoeff_le {x : ℝ} (hx : 0 < x) (n : ℕ) :
    x⁻¹ * montgomeryDirichletCoeff x n ≤ (Λ n : ℝ) / (n : ℝ) ^ (3 / 2 : ℝ) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [ArithmeticFunction.map_zero]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hmin : min ((n : ℝ) / x) (x / (n : ℝ)) ≤ x / (n : ℝ) := min_le_right _ _
  have hpow : (n : ℝ)⁻¹ * (n : ℝ) ^ (-(1 / 2 : ℝ)) = ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
    rw [← Real.rpow_neg_one (n : ℝ), ← Real.rpow_add hn_pos, ← Real.rpow_neg hn_pos.le]
    congr 1; norm_num
  calc x⁻¹ * ((Λ n : ℝ) * min ((n : ℝ) / x) (x / (n : ℝ)) * (n : ℝ) ^ (-(1 / 2 : ℝ)))
      ≤ x⁻¹ * ((Λ n : ℝ) * (x / (n : ℝ)) * (n : ℝ) ^ (-(1 / 2 : ℝ))) := by
        have := ArithmeticFunction.vonMangoldt_nonneg (n := n); gcongr
    _ = (Λ n : ℝ) * ((n : ℝ)⁻¹ * (n : ℝ) ^ (-(1 / 2 : ℝ))) := by field_simp [hx.ne']
    _ = (Λ n : ℝ) / (n : ℝ) ^ (3 / 2 : ℝ) := by rw [hpow, ← div_eq_mul_inv]

/-- Absolute summability of `montgomeryDirichletCoeff x` for every `x > 0`. -/
theorem summable_montgomeryDirichletCoeff {x : ℝ} (hx : 0 < x) :
    Summable (montgomeryDirichletCoeff x) :=
  (summable_vonMangoldt_div_three_halves.mul_left x).of_nonneg_of_le
    (montgomeryDirichletCoeff_nonneg hx) fun n ↦
      (by field_simp [hx.ne'] :
        montgomeryDirichletCoeff x n = x * (x⁻¹ * montgomeryDirichletCoeff x n)).trans_le
        (mul_le_mul_of_nonneg_left (inv_mul_montgomeryDirichletCoeff_le hx n) hx.le)

/-- Representation of `montgomeryDirichletSum x t` as the Dirichlet series with coefficients
`montgomeryDirichletCoeff x n`. -/
theorem montgomeryDirichletSum_eq_tsum_montgomeryDirichletCoeff (x t : ℝ) :
    montgomeryDirichletSum x t =
      ∑' n : ℕ, (montgomeryDirichletCoeff x n : ℂ) * (n : ℂ) ^ (-(t : ℂ) * Complex.I) := by
  rw [montgomeryDirichletSum_def]; refine tsum_congr fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp [ArithmeticFunction.map_zero]
  rw [montgomeryDirichletCoeff, Complex.ofReal_mul, Complex.ofReal_mul, ← Complex.ofReal_natCast,
    Complex.ofReal_cpow (Nat.cast_nonneg n), Complex.ofReal_natCast,
    show ∀ a b c d : ℂ, a * b * c * d = a * b * (c * d) by intros; ring,
    ← Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr hn)]
  congr 2; push_cast; ring

private lemma inv_mul_norm_montgomeryDirichletSum_le {x : ℝ} (hx : 0 < x) (t : ℝ) :
    x⁻¹ * ‖montgomeryDirichletSum x t‖ ≤ ∑' n : ℕ, (Λ n : ℝ) / (n : ℝ) ^ (3 / 2 : ℝ) := by
  have hterm : ∀ n : ℕ, ‖((Λ n : ℝ) * min ((n : ℝ) / x) (x / (n : ℝ)) : ℂ) *
      (n : ℂ) ^ (-(1 / 2 : ℂ) - (t : ℂ) * Complex.I)‖ ≤ montgomeryDirichletCoeff x n := fun n ↦ by
    rcases eq_or_ne n 0 with rfl | hn
    · simp [ArithmeticFunction.map_zero]
    rw [norm_mul, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_of_nonneg
      (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (le_min (by positivity) (by positivity))),
      ← Complex.ofReal_natCast,
      Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)),
      show (-(1 / 2 : ℂ) - (t : ℂ) * Complex.I).re = -(1 / 2 : ℝ) by simp]
    rfl
  have hsum_norm :=
    (summable_montgomeryDirichletCoeff hx).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm
  rw [montgomeryDirichletSum_def]
  exact ((mul_le_mul_of_nonneg_left ((norm_tsum_le_tsum_norm hsum_norm).trans
    (hsum_norm.tsum_le_tsum hterm (summable_montgomeryDirichletCoeff hx)))
    (by positivity)).trans_eq tsum_mul_left.symm).trans
      (((summable_montgomeryDirichletCoeff hx).mul_left x⁻¹).tsum_le_tsum
        (inv_mul_montgomeryDirichletCoeff_le hx) summable_vonMangoldt_div_three_halves)

private lemma abs_cross_term_le {x : ℝ} (hx : 0 < x) (t : ℝ) :
    |x⁻¹ * Real.log t * (montgomeryDirichletSum x t).re| ≤
      (∑' n : ℕ, (Λ n : ℝ) / (n : ℝ) ^ (3 / 2 : ℝ)) * ((1 + (Real.log t) ^ 2) / 2) := by
  rw [show x⁻¹ * Real.log t * (montgomeryDirichletSum x t).re =
    Real.log t * (x⁻¹ * (montgomeryDirichletSum x t).re) by ring, abs_mul]
  have h1 : |x⁻¹ * (montgomeryDirichletSum x t).re| ≤
      ∑' n : ℕ, (Λ n : ℝ) / (n : ℝ) ^ (3 / 2 : ℝ) := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hx)]
    exact (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by positivity)).trans
      (inv_mul_norm_montgomeryDirichletSum_le hx t)
  have h2 : |Real.log t| ≤ (1 + (Real.log t) ^ 2) / 2 := by
    nlinarith [sq_nonneg (|Real.log t| - 1), sq_abs (Real.log t)]
  exact (mul_le_mul h2 h1 (abs_nonneg _) (by positivity)).trans_eq (by ring)

private lemma intervalIntegrable_cross_term {T x : ℝ} (hT : 0 ≤ T) (hx : 0 < x) :
    IntervalIntegrable (fun t : ℝ ↦ x⁻¹ * Real.log t * (montgomeryDirichletSum x t).re)
      volume 0 T := by
  set S₃ : ℝ := ∑' n : ℕ, (Λ n : ℝ) / (n : ℝ) ^ (3 / 2 : ℝ)
  have hint_maj : IntervalIntegrable (fun t : ℝ ↦ S₃ * ((1 + (Real.log t) ^ 2) / 2)) volume 0 T :=
    ((intervalIntegrable_const.add (intervalIntegrable_log_sq_zero T hT)).div_const 2).const_mul S₃
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT] at hint_maj ⊢
  refine hint_maj.mono' ((measurable_const.mul Real.measurable_log).mul
    (Complex.continuous_re.measurable.comp
      (continuous_montgomeryDirichletSum hx).measurable)).aestronglyMeasurable
    (Eventually.of_forall fun t ↦ (Real.norm_eq_abs _).trans_le (abs_cross_term_le hx t))

private lemma abs_integral_log_mul_cos_le {T ω : ℝ} (hT : 2 ≤ T) (hω : 0 < ω) :
    |∫ t in (2 : ℝ)..T, Real.log t * Real.cos (t * ω)| ≤ 3 * Real.log T / ω := by
  let P : ℝ → ℝ := fun t ↦ Real.log t * (Real.sin (t * ω) / ω)
  let g : ℝ → ℝ := fun t ↦ (t⁻¹ * Real.sin (t * ω)) / ω
  have hderiv : ∀ t ∈ Set.uIcc (2 : ℝ) T,
      HasDerivAt P (g t + Real.log t * Real.cos (t * ω)) t := fun t ht ↦ by
    rw [Set.uIcc_of_le hT] at ht; have ht_pos : 0 < t := by linarith [ht.1]
    have hd_sin : HasDerivAt (fun u : ℝ ↦ Real.sin (u * ω) / ω) (Real.cos (t * ω)) t :=
      ((((hasDerivAt_id t).mul_const ω).sin).div_const ω).congr_deriv
        (by dsimp only [id_eq]; field_simp [hω.ne'])
    exact ((Real.hasDerivAt_log ht_pos.ne').mul hd_sin).congr_deriv (by dsimp [g]; ring)
  have hg_cont : ContinuousOn g (Set.uIcc (2 : ℝ) T) := by
    rw [Set.uIcc_of_le hT]
    exact ((ContinuousOn.inv₀ (continuousOn_id' (Set.Icc 2 T)) fun t ht ↦ by linarith [ht.1]).mul
      (Real.continuous_sin.comp (continuous_id.mul continuous_const)).continuousOn).div_const ω
  have hf_cont : ContinuousOn (fun t : ℝ ↦ Real.log t * Real.cos (t * ω)) (Set.uIcc (2 : ℝ) T) := by
    rw [Set.uIcc_of_le hT]
    exact (Real.continuousOn_log.mono fun t ht ↦ by simp; linarith [ht.1]).mul
      (Real.continuous_cos.comp (continuous_id.mul continuous_const)).continuousOn
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((hg_cont.add hf_cont).intervalIntegrable)
  rw [intervalIntegral.integral_add hg_cont.intervalIntegrable hf_cont.intervalIntegrable] at hFTC
  have hlogT_nn : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  have hlog2_le : Real.log 2 ≤ Real.log T := Real.log_le_log zero_lt_two hT
  have hPT : |P T| ≤ Real.log T / ω := by
    dsimp only [P]; rw [abs_mul, abs_div, abs_of_nonneg hlogT_nn, abs_of_pos hω, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right
      (mul_le_of_le_one_right hlogT_nn (Real.abs_sin_le_one _)) hω.le
  have hP2 : |P 2| ≤ Real.log T / ω := by
    dsimp only [P]; rw [abs_mul, abs_div, abs_of_pos (Real.log_pos one_lt_two), abs_of_pos hω,
      ← mul_div_assoc]
    exact div_le_div_of_nonneg_right
      ((mul_le_of_le_one_right (Real.log_pos one_lt_two).le (Real.abs_sin_le_one _)).trans
        hlog2_le) hω.le
  have hint_g : |∫ t in (2 : ℝ)..T, g t| ≤ Real.log T / ω := by
    have hinv_c : ContinuousOn (fun t : ℝ ↦ t⁻¹) (Set.Icc 2 T) :=
      ContinuousOn.inv₀ (continuousOn_id' (Set.Icc 2 T)) fun t ht ↦ by linarith [ht.1]
    have hmaj : ContinuousOn (fun t : ℝ ↦ t⁻¹ / ω) (Set.uIcc (2 : ℝ) T) := by
      rw [Set.uIcc_of_le hT]; exact hinv_c.div_const ω
    have hint_inv : (∫ t in (2 : ℝ)..T, t⁻¹ / ω) = (Real.log T - Real.log 2) / ω := by
      rw [intervalIntegral.integral_div, intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f' := fun t : ℝ ↦ t⁻¹) (fun t ht ↦ by
          rw [Set.uIcc_of_le hT] at ht; exact Real.hasDerivAt_log (by linarith [ht.1]))
        (hinv_c.intervalIntegrable_of_Icc hT)]
    refine (intervalIntegral.abs_integral_le_integral_abs hT).trans
      ((intervalIntegral.integral_mono_on hT hg_cont.abs.intervalIntegrable
        hmaj.intervalIntegrable fun t ht ↦ ?_).trans ?_)
    · have ht_pos : 0 < t := by linarith [ht.1]
      dsimp only [g]; rw [abs_div, abs_mul, abs_of_pos (inv_pos.mpr ht_pos), abs_of_pos hω]
      exact div_le_div_of_nonneg_right
        (mul_le_of_le_one_right (inv_nonneg.mpr ht_pos.le) (Real.abs_sin_le_one _)) hω.le
    · rw [hint_inv]; exact div_le_div_of_nonneg_right (by linarith [Real.log_pos one_lt_two]) hω.le
  rw [show (∫ t in (2 : ℝ)..T, Real.log t * Real.cos (t * ω)) =
    P T - P 2 - ∫ t in (2 : ℝ)..T, g t by linarith,
    show 3 * Real.log T / ω = Real.log T / ω + Real.log T / ω + Real.log T / ω by ring]
  linarith [abs_sub (P T - P 2) (∫ t in (2 : ℝ)..T, g t), abs_sub (P T) (P 2)]

private lemma exists_abs_integral_cross_le :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 10 ≤ T → ∀ x : ℝ, 0 < x →
      |∫ t in (0 : ℝ)..T, x⁻¹ * Real.log t * (montgomeryDirichletSum x t).re| ≤
        C * Real.log T := by
  set S₃ : ℝ := ∑' n : ℕ, (Λ n : ℝ) / (n : ℝ) ^ (3 / 2 : ℝ)
  have hS₃_nn : 0 ≤ S₃ := tsum_nonneg fun _ ↦
    div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set I₀₂ : ℝ := S₃ * ((2 + 2 * ((Real.log 2) ^ 2 - 2 * Real.log 2 + 2)) / 2)
  set C : ℝ := |I₀₂| / Real.log 2 + 3 * S₃ / Real.log 2 + 1
  refine ⟨C, by positivity, fun T hT x hx ↦ ?_⟩
  let f : ℝ → ℝ := fun t ↦ x⁻¹ * Real.log t * (montgomeryDirichletSum x t).re
  have hf_02 : IntervalIntegrable f volume 0 2 := intervalIntegrable_cross_term zero_le_two hx
  have hf_2T : IntervalIntegrable f volume 2 T :=
    (intervalIntegrable_cross_term (T := T) (x := x) (by linarith) hx).mono_set (by
      rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith)]
      exact Set.Icc_subset_Icc zero_le_two le_rfl)
  rw [← intervalIntegral.integral_add_adjacent_intervals hf_02 hf_2T]
  have hlogT_ge : Real.log 2 ≤ Real.log T := Real.log_le_log zero_lt_two (by linarith)
  have h02_bd : |∫ t in (0 : ℝ)..2, f t| ≤ (|I₀₂| / Real.log 2) * Real.log T := by
    have hmaj : IntervalIntegrable (fun t : ℝ ↦ S₃ * ((1 + (Real.log t) ^ 2) / 2)) volume 0 2 :=
      ((intervalIntegrable_const.add (intervalIntegrable_log_sq_zero 2 zero_le_two)).div_const
        2).const_mul S₃
    have hval : (∫ t in (0 : ℝ)..2, S₃ * ((1 + (Real.log t) ^ 2) / 2)) = I₀₂ := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_div,
        intervalIntegral.integral_add intervalIntegrable_const
          (intervalIntegrable_log_sq_zero 2 zero_le_two),
        intervalIntegral.integral_const, integral_log_sq_zero zero_lt_two]
      dsimp only [I₀₂]; simp [smul_eq_mul]
    exact (((intervalIntegral.abs_integral_le_integral_abs zero_le_two).trans
      ((intervalIntegral.integral_mono_on zero_le_two hf_02.abs hmaj fun t _ ↦
        abs_cross_term_le hx t).trans_eq hval)).trans (le_abs_self _)).trans (by
      rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]
      exact mul_le_mul_of_nonneg_left hlogT_ge (abs_nonneg _))
  have h2T_bd : |∫ t in (2 : ℝ)..T, f t| ≤ (3 * S₃ / Real.log 2) * Real.log T := by
    let g : ℕ → ℝ → ℝ := fun n t ↦
      (x⁻¹ * montgomeryDirichletCoeff x n) * (Real.log t * Real.cos (t * Real.log (n : ℝ)))
    have hf_eq : ∀ t ∈ Set.Icc (2 : ℝ) T, HasSum (fun n ↦ g n t) (f t) := fun t _ ↦ by
      have hs : Summable fun n : ℕ ↦
          (montgomeryDirichletCoeff x n : ℂ) * (n : ℂ) ^ (-(t : ℂ) * Complex.I) :=
        Summable.of_norm_bounded (summable_montgomeryDirichletCoeff hx) fun n ↦ by
          rcases eq_or_ne n 0 with rfl | hn
          · simp
          rw [norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (montgomeryDirichletCoeff_nonneg hx n),
            ← Complex.ofReal_natCast,
            Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))]; simp
      have hre := (Complex.reCLM.hasSum hs.hasSum).mul_left (x⁻¹ * Real.log t)
      rw [← montgomeryDirichletSum_eq_tsum_montgomeryDirichletCoeff x t] at hre
      refine hre.congr_fun fun n ↦ ?_
      rcases eq_or_ne n 0 with rfl | hn
      · simp [g]
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      dsimp only [g, Complex.reCLM_apply]
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        show -(t : ℂ) * Complex.I = ((-t : ℝ) : ℂ) * Complex.I by push_cast; ring,
        ← Complex.ofReal_natCast, cpow_ofReal_mul_I_of_pos hn_pos, Complex.exp_ofReal_mul_I_re,
        show -t * Real.log (n : ℝ) = -(t * Real.log (n : ℝ)) by ring, Real.cos_neg]; ring
    have hg_cont : ∀ n : ℕ, ContinuousOn (g n) (Set.uIcc (2 : ℝ) T) := fun n ↦ by
      rw [Set.uIcc_of_le (by linarith)]
      exact continuousOn_const.mul
        ((Real.continuousOn_log.mono fun t ht ↦ by simp; linarith [ht.1]).mul
          (Real.continuous_cos.comp (continuous_id.mul continuous_const)).continuousOn)
    have hg_le : ∀ n : ℕ, ∀ t ∈ Set.Icc (2 : ℝ) T,
        |g n t| ≤ Real.log T * ((Λ n : ℝ) / (n : ℝ) ^ (3 / 2 : ℝ)) := fun n t ht ↦ by
      have hlog_nn : 0 ≤ Real.log t := Real.log_nonneg (by linarith [ht.1])
      dsimp only [g]
      rw [abs_mul, abs_of_nonneg (mul_nonneg (by positivity)
        (montgomeryDirichletCoeff_nonneg hx n)), abs_mul, abs_of_nonneg hlog_nn]
      exact (mul_le_mul (inv_mul_montgomeryDirichletCoeff_le hx n)
        (mul_le_mul (Real.log_le_log (by linarith [ht.1]) ht.2) (Real.abs_cos_le_one _)
          (abs_nonneg _) (Real.log_nonneg (by linarith))) (by positivity)
        (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity))).trans_eq (by ring)
    have hlim : Tendsto (fun N : ℕ ↦ ∫ t in (2 : ℝ)..T, ∑ n ∈ Finset.range N, g n t)
        atTop (𝓝 (∫ t in (2 : ℝ)..T, f t)) :=
      intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ Real.log T * S₃)
        (Eventually.of_forall fun N ↦ ((continuousOn_finsetSum _ fun n _ ↦ hg_cont n).mono
          Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc)
        (Eventually.of_forall fun N ↦ Eventually.of_forall fun t ht ↦ by
          rw [Set.uIoc_of_le (by linarith)] at ht; rw [Real.norm_eq_abs]
          refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun n _ ↦
            hg_le n t ⟨ht.1.le, ht.2⟩).trans ?_)
          rw [← mul_sum]; exact mul_le_mul_of_nonneg_left
            (summable_vonMangoldt_div_three_halves.sum_le_tsum _ fun _ _ ↦
              div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity))
            (Real.log_nonneg (by linarith)))
        intervalIntegrable_const (Eventually.of_forall fun t ht ↦ by
          rw [Set.uIoc_of_le (by linarith)] at ht; exact (hf_eq t ⟨ht.1.le, ht.2⟩).tendsto_sum_nat)
    refine le_of_tendsto hlim.abs (Eventually.of_forall fun N ↦ ?_)
    rw [intervalIntegral.integral_finsetSum fun n _ ↦ (hg_cont n).intervalIntegrable]
    have hterm_int : ∀ n ∈ Finset.range N, |∫ t in (2 : ℝ)..T, g n t| ≤
        ((3 / Real.log 2) * Real.log T) * ((Λ n : ℝ) / (n : ℝ) ^ (3 / 2 : ℝ)) := fun n _ ↦ by
      rcases lt_or_ge n 2 with hn2 | hn2
      · have hg0 : g n = fun _ ↦ 0 := funext fun _ ↦ by
          rcases eq_or_ne n 0 with rfl | hn0
          · simp [g]
          · obtain rfl : n = 1 := by omega
            simp [g]
        rw [hg0]; simp only [intervalIntegral.integral_zero, abs_zero]
        exact mul_nonneg (mul_nonneg (by positivity) (Real.log_nonneg (by linarith)))
          (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity))
      · dsimp only [g]
        rw [intervalIntegral.integral_const_mul, abs_mul,
          abs_of_nonneg (mul_nonneg (by positivity) (montgomeryDirichletCoeff_nonneg hx n))]
        have hlogn_ge : Real.log 2 ≤ Real.log (n : ℝ) :=
          Real.log_le_log zero_lt_two (by exact_mod_cast hn2)
        have hint_n := (abs_integral_log_mul_cos_le (T := T) (ω := Real.log (n : ℝ))
          (by linarith) (hlog2.trans_le hlogn_ge)).trans
          (div_le_div_of_nonneg_left (mul_nonneg (by norm_num) (Real.log_nonneg (by linarith)))
            hlog2 hlogn_ge)
        exact (mul_le_mul (inv_mul_montgomeryDirichletCoeff_le hx n) hint_n (abs_nonneg _)
          (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity))).trans_eq (by ring)
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hterm_int).trans ?_)
    rw [← mul_sum]
    exact (mul_le_mul_of_nonneg_left (summable_vonMangoldt_div_three_halves.sum_le_tsum _ fun _ _ ↦
      div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity))
      (mul_nonneg (by positivity) (Real.log_nonneg (by linarith)))).trans_eq (by ring)
  have hlogT_nn : 0 ≤ Real.log T := hlog2.le.trans hlogT_ge
  dsimp only [C]; linarith [abs_add_le (∫ t in (0 : ℝ)..2, f t) (∫ t in (2 : ℝ)..T, f t)]

/-! ## Section 2: Diagonal Coefficient Sum and `L^2([0, T])` Mean-Square Asymptotic -/

private lemma summable_and_tsum_mul_montgomeryDirichletCoeff_sq_le {q : ℝ}
    (hq0 : 0 < q) (hq1 : q ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 0 < x →
      Summable (fun n : ℕ ↦ (n : ℝ) * (montgomeryDirichletCoeff x n) ^ 2) ∧
      (∑' n : ℕ, (n : ℝ) * (montgomeryDirichletCoeff x n) ^ 2) ≤ C * x ^ (1 + q) := by
  have hs : Summable fun n : ℕ ↦ ((n : ℝ) ^ (1 + q / 2))⁻¹ :=
    (Real.summable_nat_rpow_inv (p := 1 + q / 2)).mpr (by linarith)
  set S_q : ℝ := ∑' n : ℕ, ((n : ℝ) ^ (1 + q / 2))⁻¹
  have hS_nn : 0 ≤ S_q := tsum_nonneg fun _ ↦ by positivity
  set K : ℝ := (4 / q) ^ 2
  refine ⟨K * S_q + 1, by positivity, fun x hx ↦ ?_⟩
  have hterm : ∀ n : ℕ, (n : ℝ) * (montgomeryDirichletCoeff x n) ^ 2 ≤
      (K * x ^ (1 + q)) * ((n : ℝ) ^ (1 + q / 2))⁻¹ := fun n ↦ by
    rcases eq_or_ne n 0 with rfl | hn
    · simp [Real.zero_rpow (by linarith : 1 + q / 2 ≠ 0)]
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hnsq : (n : ℝ) * ((n : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 = 1 := by
      rw [rpow_neg_half_sq hn_pos, mul_inv_cancel₀ hn_pos.ne']
    have hmin_sq : (min ((n : ℝ) / x) (x / (n : ℝ))) ^ 2 ≤ (x / (n : ℝ)) ^ (1 + q) := by
      rcases le_or_gt (n : ℝ) x with hle | hgt
      · exact (pow_le_pow_left₀ (le_min (by positivity) (by positivity))
          ((min_le_left _ _).trans ((div_le_one hx).mpr hle)) 2).trans
          (by rw [one_pow]; exact Real.one_le_rpow ((one_le_div hn_pos).mpr hle) (by linarith))
      · exact (pow_le_pow_left₀ (le_min (by positivity) (by positivity)) (min_le_right _ _) 2).trans
          (by rw [← Real.rpow_natCast _ 2]
              exact Real.rpow_le_rpow_of_exponent_ge (div_pos hx hn_pos)
                ((div_le_one hn_pos).mpr hgt.le) (by push_cast; linarith))
    have hlam_sq : (Λ n : ℝ) ^ 2 ≤ K * (n : ℝ) ^ (q / 2) := by
      refine (pow_le_pow_left₀ ArithmeticFunction.vonMangoldt_nonneg
        (ArithmeticFunction.vonMangoldt_le_log.trans
          (log_le_inv_rpow hn_pos (p := q / 4) (by linarith))) 2).trans_eq ?_
      dsimp only [K]; rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (q / 4)) 2,
        ← Real.rpow_mul hn_pos.le]
      exact congrArg₂ (· * ·) (by field_simp [hq0.ne']) (by congr 1; push_cast; ring)
    calc (n : ℝ) * (montgomeryDirichletCoeff x n) ^ 2
        = (Λ n : ℝ) ^ 2 * (min ((n : ℝ) / x) (x / (n : ℝ))) ^ 2 *
            ((n : ℝ) * ((n : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2) := by
            dsimp [montgomeryDirichletCoeff]; ring
      _ ≤ (K * (n : ℝ) ^ (q / 2)) * (x / (n : ℝ)) ^ (1 + q) := by
          rw [hnsq, mul_one]; exact mul_le_mul hlam_sq hmin_sq (sq_nonneg _) (by positivity)
      _ = (K * x ^ (1 + q)) * ((n : ℝ) ^ (q / 2) * ((n : ℝ) ^ (1 + q))⁻¹) := by
          rw [Real.div_rpow hx.le hn_pos.le, div_eq_mul_inv]; ring
      _ = (K * x ^ (1 + q)) * ((n : ℝ) ^ (1 + q / 2))⁻¹ := by
          congr 1; rw [← Real.rpow_neg hn_pos.le, ← Real.rpow_add hn_pos,
            ← Real.rpow_neg hn_pos.le]; congr 1; ring
  have hsum := (hs.mul_left (K * x ^ (1 + q))).of_nonneg_of_le (fun _ ↦ by positivity) hterm
  refine ⟨hsum, (hsum.tsum_le_tsum hterm (hs.mul_left (K * x ^ (1 + q)))).trans ?_⟩
  rw [tsum_mul_left]; have hnn : 0 ≤ x ^ (1 + q) := by positivity
  nlinarith

private noncomputable def psiSq (u : ℝ) : ℝ := ∑ n ∈ Finset.Icc 0 ⌊u⌋₊, (Λ n : ℝ) ^ 2

private lemma exists_psiSq_sub_le (hRH : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : ℝ, 1 ≤ u →
      |psiSq u - (u * Real.log u - u)| ≤ C * u ^ (3 / 4 : ℝ) := by
  obtain ⟨C₂, hC₂, hbd⟩ := exists_sum_vonMangoldt_sq_sub_le_of_riemannHypothesis hRH
  refine ⟨2 * 12 ^ 3 * C₂, by positivity, fun u hu ↦ ?_⟩
  have hu_pos : 0 < u := by linarith
  have h01 : psiSq u = ∑ n ∈ Finset.Icc 1 ⌊u⌋₊, (Λ n : ℝ) ^ 2 := by
    rw [psiSq, show Finset.Icc 0 ⌊u⌋₊ = insert 0 (Finset.Icc 1 ⌊u⌋₊) by
      ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      sum_insert (by simp), ArithmeticFunction.map_zero, sq, zero_mul, zero_add]
  have hlog : Real.log (2 * u) ≤ 12 * (2 * u) ^ (1 / 12 : ℝ) :=
    (log_le_inv_rpow (by positivity : 0 < 2 * u) (p := 1 / 12) (by norm_num)).trans_eq (by ring)
  have hcube : (Real.log (2 * u)) ^ 3 ≤ 2 * 12 ^ 3 * u ^ (1 / 4 : ℝ) := by
    have h1 : (Real.log (2 * u)) ^ 3 ≤ 12 ^ 3 * (2 * u) ^ (1 / 4 : ℝ) :=
      (pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlog 3).trans_eq (by
        rw [mul_pow, ← Real.rpow_natCast ((2 * u) ^ (1 / 12 : ℝ)) 3,
          ← Real.rpow_mul (by positivity)]
        congr 2; norm_num)
    rw [Real.mul_rpow zero_le_two hu_pos.le] at h1
    have h2 := (Real.rpow_le_rpow_of_exponent_le one_le_two
      (by norm_num : (1 / 4 : ℝ) ≤ 1)).trans_eq (Real.rpow_one 2)
    have h3 : 0 ≤ u ^ (1 / 4 : ℝ) := by positivity
    nlinarith
  rw [h01]; exact (hbd u hu).trans ((mul_le_mul_of_nonneg_left hcube (by positivity)).trans_eq (by
    rw [show C₂ * u ^ (1 / 2 : ℝ) * (2 * 12 ^ 3 * u ^ (1 / 4 : ℝ)) =
      2 * 12 ^ 3 * C₂ * (u ^ (1 / 2 : ℝ) * u ^ (1 / 4 : ℝ)) by ring, ← Real.rpow_add hu_pos]
    congr 2; norm_num))

private lemma abel_lower_psiSq {x C₃ : ℝ} (hx : 1 ≤ x) (hC₃ : 0 < C₃)
    (hpsi : ∀ u : ℝ, 1 ≤ u → |psiSq u - (u * Real.log u - u)| ≤ C₃ * u ^ (3 / 4 : ℝ)) :
    |(x ^ 2)⁻¹ * (∑ n ∈ Finset.Icc 0 ⌊x⌋₊, (n : ℝ) * (Λ n : ℝ) ^ 2) -
      ((1 / 2) * Real.log x - 1 / 4)| ≤ 2 * C₃ + 1 := by
  have hx_pos : 0 < x := by linarith
  have hab' : (∑ n ∈ Finset.Icc 0 ⌊x⌋₊, (n : ℝ) * (Λ n : ℝ) ^ 2) =
      x * psiSq x - ∫ u in (1 : ℝ)..x, psiSq u := by
    rw [sum_mul_eq_sub_integral_mul₀ (c := fun n : ℕ ↦ (Λ n : ℝ) ^ 2) (f := fun t : ℝ ↦ t)
      (by simp [ArithmeticFunction.map_zero]) x (fun _ _ ↦ differentiableAt_id)
      (by simp [deriv_id'']), psiSq, intervalIntegral.integral_of_le hx]; congr 1
    exact setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ by rw [deriv_id'', one_mul, psiSq]
  have hint_psi : IntervalIntegrable psiSq volume 1 x := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hx]
    exact ((integrableOn_mul_sum_Icc (fun k : ℕ ↦ (Λ k : ℝ) ^ 2) zero_le_one
      ((continuousOn_const (s := Set.Icc 1 x) (c := (1 : ℝ))).integrableOn_Icc)).congr_fun
      (fun u _ ↦ by rw [one_mul, psiSq]) measurableSet_Icc).mono_set Set.Ioc_subset_Icc_self
  have hint_main_i : IntervalIntegrable (fun u : ℝ ↦ u * Real.log u - u) volume 1 x :=
    ContinuousOn.intervalIntegrable_of_Icc hx (((continuousOn_id' _).mul
      (Real.continuousOn_log.mono fun u hu ↦ by simp; linarith [hu.1])).sub (continuousOn_id' _))
  have hint_main : (∫ u in (1 : ℝ)..x, (u * Real.log u - u)) =
      (1 / 2) * x ^ 2 * Real.log x - (3 / 4) * x ^ 2 + 3 / 4 := by
    let P₁ : ℝ → ℝ := fun u ↦ (1 / 2) * u ^ 2 * Real.log u - (3 / 4) * u ^ 2
    have hderiv : ∀ u ∈ Set.uIcc (1 : ℝ) x, HasDerivAt P₁ (u * Real.log u - u) u := fun u hu ↦ by
      rw [Set.uIcc_of_le hx] at hu; have hu_pos : 0 < u := by linarith [hu.1]
      have hd1 : HasDerivAt (fun t : ℝ ↦ (1 / 2) * t ^ 2) u u := by
        simpa using ((hasDerivAt_pow 2 u).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
      have hd2 : HasDerivAt (fun t : ℝ ↦ (3 / 4) * t ^ 2) ((3 / 2) * u) u :=
        ((hasDerivAt_pow 2 u).const_mul (3 / 4 : ℝ)).congr_deriv (by ring)
      exact ((hd1.mul (Real.hasDerivAt_log hu_pos.ne')).sub hd2).congr_deriv
        (by field_simp [hu_pos.ne']; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_main_i]
    dsimp only [P₁]; rw [Real.log_one]; ring
  set R : ℝ → ℝ := fun u ↦ psiSq u - (u * Real.log u - u)
  have hR_int : IntervalIntegrable R volume 1 x := hint_psi.sub hint_main_i
  have hint_split : (∫ u in (1 : ℝ)..x, psiSq u) =
      ((1 / 2) * x ^ 2 * Real.log x - (3 / 4) * x ^ 2 + 3 / 4) + ∫ u in (1 : ℝ)..x, R u := by
    rw [← hint_main, ← intervalIntegral.integral_add hint_main_i hR_int]
    exact intervalIntegral.integral_congr fun _ _ ↦ by dsimp [R]; ring
  have hx_mul_rpow : x * (C₃ * x ^ (3 / 4 : ℝ)) = C₃ * x ^ (7 / 4 : ℝ) := by
    rw [show x * (C₃ * x ^ (3 / 4 : ℝ)) = C₃ * (x ^ (1 : ℝ) * x ^ (3 / 4 : ℝ)) by
      rw [Real.rpow_one]; ring, ← Real.rpow_add hx_pos]; congr 2; norm_num
  have hint_R_le : |∫ u in (1 : ℝ)..x, R u| ≤ C₃ * x ^ (7 / 4 : ℝ) := by
    refine (intervalIntegral.abs_integral_le_integral_abs hx).trans
      ((intervalIntegral.integral_mono_on hx hR_int.abs intervalIntegrable_const
        (g := fun _ ↦ C₃ * x ^ (3 / 4 : ℝ)) fun u (hu : u ∈ Set.Icc 1 x) ↦
          (hpsi u hu.1).trans (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (by linarith [hu.1]) hu.2 (by norm_num)) hC₃.le)).trans ?_)
    rw [intervalIntegral.integral_const, smul_eq_mul, ← hx_mul_rpow]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hxR_le : |x * R x| ≤ C₃ * x ^ (7 / 4 : ℝ) := by
    rw [abs_mul, abs_of_pos hx_pos, ← hx_mul_rpow]
    exact mul_le_mul_of_nonneg_left (hpsi x hx) hx_pos.le
  have hpow_le : (x ^ 2)⁻¹ * x ^ (7 / 4 : ℝ) ≤ 1 := by
    rw [← Real.rpow_natCast x 2, ← Real.rpow_neg hx_pos.le, ← Real.rpow_add hx_pos]
    exact Real.rpow_le_one_of_one_le_of_nonpos hx (by push_cast; norm_num)
  have hinv_le1 : (x ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
  rw [show (x ^ 2)⁻¹ * (∑ n ∈ Finset.Icc 0 ⌊x⌋₊, (n : ℝ) * (Λ n : ℝ) ^ 2) -
      ((1 / 2) * Real.log x - 1 / 4) =
      (x ^ 2)⁻¹ * (x * R x - ∫ u in (1 : ℝ)..x, R u) - (3 / 4) * (x ^ 2)⁻¹ by
    rw [hab', hint_split, show psiSq x = (x * Real.log x - x) + R x by dsimp [R]; ring]
    field_simp [hx_pos.ne']; ring]
  have h1 : |(x ^ 2)⁻¹ * (x * R x - ∫ u in (1 : ℝ)..x, R u)| ≤ 2 * C₃ := by
    rw [abs_mul, abs_of_pos (by positivity)]
    have hsub : |x * R x - ∫ u in (1 : ℝ)..x, R u| ≤ 2 * C₃ * x ^ (7 / 4 : ℝ) :=
      ((abs_sub _ _).trans (add_le_add hxR_le hint_R_le)).trans_eq (by ring)
    exact ((mul_le_mul_of_nonneg_left hsub (by positivity)).trans_eq
      (show (x ^ 2)⁻¹ * (2 * C₃ * x ^ (7 / 4 : ℝ)) = 2 * C₃ * ((x ^ 2)⁻¹ * x ^ (7 / 4 : ℝ)) by
        ring)).trans ((mul_le_mul_of_nonneg_left hpow_le (by positivity)).trans_eq (mul_one _))
  have h2 : |(3 / 4 : ℝ) * (x ^ 2)⁻¹| ≤ 1 := by rw [abs_of_pos (by positivity)]; linarith
  exact (abs_sub _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

private lemma abel_sum_inv_cube_psiSq {y : ℝ} (hy : 1 ≤ y) :
    (∑ n ∈ Finset.Icc 0 ⌊y⌋₊, (Λ n : ℝ) ^ 2 / (n : ℝ) ^ 3) =
      (y ^ 3)⁻¹ * psiSq y + 3 * ∫ u in (1 : ℝ)..y, (u ^ 4)⁻¹ * psiSq u := by
  have hderiv_at : ∀ t : ℝ, 0 < t → HasDerivAt (fun u : ℝ ↦ (u ^ 3)⁻¹) (-3 * (t ^ 4)⁻¹) t :=
    fun t ht ↦ ((hasDerivAt_pow 3 t).inv (by positivity)).congr_deriv (by field_simp [ht.ne']; ring)
  have hcont_d : ContinuousOn (fun t : ℝ ↦ -3 * (t ^ 4)⁻¹) (Set.Icc 1 y) :=
    continuousOn_const.mul (ContinuousOn.inv₀ ((continuousOn_id' (Set.Icc 1 y)).pow 4)
      fun t ht ↦ pow_ne_zero 4 (by linarith [ht.1]))
  have hab := sum_mul_eq_sub_integral_mul₀ (c := fun n : ℕ ↦ (Λ n : ℝ) ^ 2)
    (f := fun t : ℝ ↦ (t ^ 3)⁻¹) (by simp [ArithmeticFunction.map_zero]) y
    (fun t ht ↦ (hderiv_at t (by linarith [ht.1])).differentiableAt)
    (hcont_d.integrableOn_Icc.congr_fun
      (fun t ht ↦ ((hderiv_at t (by linarith [ht.1])).deriv).symm) measurableSet_Icc)
  rw [show (∑ n ∈ Finset.Icc 0 ⌊y⌋₊, (Λ n : ℝ) ^ 2 / (n : ℝ) ^ 3) =
      ∑ k ∈ Finset.Icc 0 ⌊y⌋₊, ((k : ℝ) ^ 3)⁻¹ * (Λ k : ℝ) ^ 2 from
    sum_congr rfl fun _ _ ↦ by ring, hab, ← psiSq, intervalIntegral.integral_of_le hy]
  rw [show (∫ t in Set.Ioc 1 y, deriv (fun u : ℝ ↦ (u ^ 3)⁻¹) t *
      ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, (Λ k : ℝ) ^ 2) = -3 * ∫ u in Set.Ioc 1 y, (u ^ 4)⁻¹ * psiSq u by
    rw [← integral_const_mul]; exact setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by
      rw [(hderiv_at t (by linarith [ht.1])).deriv, ← psiSq]; ring]; ring

private lemma intervalIntegrable_inv_pow4_psiSq {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun u : ℝ ↦ (u ^ 4)⁻¹ * psiSq u) volume a b := by
  have h1b : IntervalIntegrable (fun u : ℝ ↦ (u ^ 4)⁻¹ * psiSq u) volume 1 b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (ha.trans hab)]
    exact ((integrableOn_mul_sum_Icc (fun k : ℕ ↦ (Λ k : ℝ) ^ 2) zero_le_one
      ((ContinuousOn.inv₀ ((continuousOn_id' (Set.Icc 1 b)).pow 4)
        fun t ht ↦ pow_ne_zero 4 (by linarith [ht.1])).integrableOn_Icc)).congr_fun
      (fun _ _ ↦ rfl) measurableSet_Icc).mono_set Set.Ioc_subset_Icc_self
  exact h1b.mono_set (by
    rw [Set.uIcc_of_le hab, Set.uIcc_of_le (ha.trans hab)]; exact Set.Icc_subset_Icc ha le_rfl)

private lemma tendsto_abel_psiSq_boundary_zero (x : ℝ) :
    Tendsto (fun N : ℕ ↦
        x ^ 2 * (((N : ℝ) ^ 3)⁻¹ * psiSq N + (-(3 / 2 : ℝ) * Real.log N + 3 / 4) / (N : ℝ) ^ 2))
      atTop (𝓝 0) := by
  have hinv_nat_lim : Tendsto (fun N : ℕ ↦ 4 * ((N : ℝ))⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul 4
  have h1 : Tendsto (fun N : ℕ ↦ ((N : ℝ) ^ 3)⁻¹ * psiSq N) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using hinv_nat_lim.const_mul 2)
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hpsi_le : psiSq N ≤ 8 * (N : ℝ) ^ 2 := by
      rw [psiSq, Nat.floor_natCast]
      have hsum_le : ∑ n ∈ Finset.Icc 0 N, (Λ n : ℝ) ^ 2 ≤
          ∑ _ ∈ Finset.Icc 0 N, 4 * (N : ℝ) :=
        sum_le_sum fun n hn ↦ (vonMangoldt_sq_le_four_mul n).trans
          (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Finset.mem_Icc.mp hn).2) (by norm_num))
      rw [Finset.sum_const, Nat.card_Icc, Nat.sub_zero, nsmul_eq_mul, Nat.cast_add,
        Nat.cast_one] at hsum_le
      have : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
      nlinarith
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (by rw [psiSq]; positivity))]
    exact (mul_le_mul_of_nonneg_left hpsi_le (by positivity)).trans_eq
      (by field_simp [hN_pos.ne']; ring)
  have h2 : Tendsto (fun N : ℕ ↦ (-(3 / 2 : ℝ) * Real.log N + 3 / 4) / (N : ℝ) ^ 2)
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hinv_nat_lim
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
    have hlog : Real.log (N : ℝ) ≤ 2 * (N : ℝ) :=
      (log_le_inv_rpow hN_pos (p := 1 / 2) (by norm_num)).trans (by
        have := (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num : (1 / 2 : ℝ) ≤ 1)).trans_eq
          (Real.rpow_one _); linarith)
    have hlog_nn := Real.log_nonneg hN1
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (sq_pos_of_pos hN_pos)]
    exact (div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩ :
      |-(3 / 2 : ℝ) * Real.log (N : ℝ) + 3 / 4| ≤ 4 * (N : ℝ)) (by positivity)).trans_eq
      (by rw [sq, mul_div_mul_right _ _ hN_pos.ne', div_eq_mul_inv])
  simpa using (h1.add h2).const_mul (x ^ 2)

private lemma abel_upper_psiSq {x C₃ : ℝ} (hx : 1 ≤ x) (hC₃ : 0 < C₃)
    (hpsi : ∀ u : ℝ, 1 ≤ u → |psiSq u - (u * Real.log u - u)| ≤ C₃ * u ^ (3 / 4 : ℝ)) :
    |x ^ 2 * (∑' n : ℕ, if x < (n : ℝ) then (Λ n : ℝ) ^ 2 / (n : ℝ) ^ 3 else 0) -
      ((1 / 2) * Real.log x + 1 / 4)| ≤ 3 * C₃ := by
  have hx_pos : 0 < x := by linarith
  let term : ℕ → ℝ := fun n ↦ if x < (n : ℝ) then (Λ n : ℝ) ^ 2 / (n : ℝ) ^ 3 else 0
  have hsum_term : Summable term := by
    refine ((Real.summable_nat_pow_inv.mpr one_lt_two).mul_left 4).of_nonneg_of_le
      (fun n ↦ by dsimp [term]; split_ifs <;> positivity) fun n ↦ ?_
    dsimp only [term]; split_ifs with hlt
    · have hn_pos : (0 : ℝ) < n := by linarith
      exact (div_le_div_of_nonneg_right (vonMangoldt_sq_le_four_mul n) (by positivity)).trans_eq
        (by field_simp [hn_pos.ne'])
    · positivity
  let Q : ℝ → ℝ := fun u ↦ (-(3 / 2 : ℝ) * Real.log u + 3 / 4) / u ^ 2
  let bnd : ℕ → ℝ := fun N ↦ x ^ 2 * (((N : ℝ) ^ 3)⁻¹ * psiSq N + Q N)
  have hbnd_lim : Tendsto bnd atTop (𝓝 0) := tendsto_abel_psiSq_boundary_zero x
  refine le_of_tendsto (show Tendsto
      (fun N : ℕ ↦ |x ^ 2 * (∑ n ∈ Finset.range (N + 1), term n) -
        ((1 / 2) * Real.log x + 1 / 4) - bnd N|)
      atTop (𝓝 |x ^ 2 * (∑' n : ℕ, term n) - ((1 / 2) * Real.log x + 1 / 4)|) by
    simpa using ((((hsum_term.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).const_mul
      (x ^ 2)).sub_const ((1 / 2) * Real.log x + 1 / 4)).sub hbnd_lim).abs) ?_
  filter_upwards [eventually_ge_atTop (⌊x⌋₊ + 1)] with N hN
  have hxN : x ≤ (N : ℝ) :=
    (Nat.lt_floor_add_one x).le.trans (by exact_mod_cast hN : (⌊x⌋₊ : ℝ) + 1 ≤ N)
  have h1N : 1 ≤ (N : ℝ) := hx.trans hxN
  have hrange_eq : (∑ n ∈ Finset.range (N + 1), term n) =
      (∑ n ∈ Finset.Icc 0 ⌊(N : ℝ)⌋₊, (Λ n : ℝ) ^ 2 / (n : ℝ) ^ 3) -
        ∑ n ∈ Finset.Icc 0 ⌊x⌋₊, (Λ n : ℝ) ^ 2 / (n : ℝ) ^ 3 := by
    rw [Nat.floor_natCast, ← Finset.sum_sdiff
      (Finset.Icc_subset_Icc_right (by omega) : Finset.Icc 0 ⌊x⌋₊ ⊆ Finset.Icc 0 N),
      add_sub_cancel_right, ← Finset.sum_filter]
    congr 1; ext n
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_sdiff, Finset.mem_Icc, zero_le,
      true_and]
    exact ⟨fun ⟨hlt, hgt⟩ ↦
        ⟨by omega, fun hle ↦ not_le_of_gt hgt ((Nat.le_floor_iff hx_pos.le).mp hle)⟩,
      fun ⟨hnN, hnot⟩ ↦ ⟨by omega, not_le.mp fun hle ↦ hnot ((Nat.le_floor_iff hx_pos.le).mpr hle)⟩⟩
  have hdiff_id : (∑ n ∈ Finset.range (N + 1), term n) =
      ((N : ℝ) ^ 3)⁻¹ * psiSq N - (x ^ 3)⁻¹ * psiSq x +
        3 * ∫ u in x..(N : ℝ), (u ^ 4)⁻¹ * psiSq u := by
    rw [hrange_eq, abel_sum_inv_cube_psiSq h1N, abel_sum_inv_cube_psiSq hx]
    linarith [intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_inv_pow4_psiSq le_rfl hx) (intervalIntegrable_inv_pow4_psiSq hx hxN)]
  let mfun : ℝ → ℝ := fun u ↦ (u ^ 4)⁻¹ * (u * Real.log u - u)
  let rfun : ℝ → ℝ := fun u ↦ (u ^ 4)⁻¹ * (psiSq u - (u * Real.log u - u))
  have hm_int : IntervalIntegrable mfun volume x (N : ℝ) :=
    ContinuousOn.intervalIntegrable_of_Icc hxN
      ((ContinuousOn.inv₀ ((continuousOn_id' (Set.Icc x N)).pow 4)
        fun u hu ↦ pow_ne_zero 4 (by linarith [hu.1])).mul (((continuousOn_id' _).mul
          (Real.continuousOn_log.mono fun u hu ↦ by simp; linarith [hu.1])).sub
          (continuousOn_id' _)))
  have hr_int : IntervalIntegrable rfun volume x (N : ℝ) :=
    ((intervalIntegrable_inv_pow4_psiSq hx hxN).sub hm_int).congr
      fun _ _ ↦ by dsimp [mfun, rfun]; ring
  have hm_val : 3 * (∫ u in x..(N : ℝ), mfun u) = Q N - Q x := by
    have hderiv : ∀ u ∈ Set.uIcc x (N : ℝ), HasDerivAt Q (3 * mfun u) u := fun u hu ↦ by
      rw [Set.uIcc_of_le hxN] at hu; have hu_pos : 0 < u := by linarith [hu.1]
      have hd_num : HasDerivAt (fun t : ℝ ↦ -(3 / 2 : ℝ) * Real.log t + 3 / 4)
          (-(3 / 2 : ℝ) * u⁻¹) u := by
        simpa using ((Real.hasDerivAt_log hu_pos.ne').const_mul (-(3 / 2 : ℝ))).add_const (3 / 4)
      exact (hd_num.div (hasDerivAt_pow 2 u) (by positivity)).congr_deriv
        (by dsimp [mfun]; field_simp [hu_pos.ne']; ring)
    rw [← intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hm_int.const_mul 3)]
  have hint_split : 3 * (∫ u in x..(N : ℝ), (u ^ 4)⁻¹ * psiSq u) =
      Q N - Q x + 3 * ∫ u in x..(N : ℝ), rfun u := by
    rw [show (∫ u in x..(N : ℝ), (u ^ 4)⁻¹ * psiSq u) =
      (∫ u in x..(N : ℝ), mfun u) + ∫ u in x..(N : ℝ), rfun u by
        rw [← intervalIntegral.integral_add hm_int hr_int]
        exact intervalIntegral.integral_congr fun _ _ ↦ by dsimp [mfun, rfun]; ring,
      mul_add, hm_val]
  have hr_bd : 3 * |∫ u in x..(N : ℝ), rfun u| ≤ 2 * C₃ * (x ^ 2)⁻¹ := by
    have hmaj_cont : ContinuousOn (fun u : ℝ ↦ C₃ * u ^ (-(13 / 4 : ℝ))) (Set.uIcc x (N : ℝ)) := by
      rw [Set.uIcc_of_le hxN]; exact continuousOn_const.mul
        ((continuousOn_id' _).rpow_const fun u hu ↦ Or.inl (by linarith [hu.1]))
    have hmaj_val : (∫ u in x..(N : ℝ), C₃ * u ^ (-(13 / 4 : ℝ))) =
        (4 / 9 : ℝ) * C₃ * (x ^ (-(9 / 4 : ℝ)) - (N : ℝ) ^ (-(9 / 4 : ℝ))) := by
      let P₂ : ℝ → ℝ := fun u ↦ -(4 / 9 : ℝ) * C₃ * u ^ (-(9 / 4 : ℝ))
      have hd : ∀ u ∈ Set.uIcc x (N : ℝ), HasDerivAt P₂ (C₃ * u ^ (-(13 / 4 : ℝ))) u :=
        fun u hu ↦ by
          rw [Set.uIcc_of_le hxN] at hu; have hu_pos : 0 < u := by linarith [hu.1]
          exact ((Real.hasDerivAt_rpow_const (Or.inl hu_pos.ne')).const_mul
            (-(4 / 9 : ℝ) * C₃)).congr_deriv
              (by rw [show -(9 / 4 : ℝ) - 1 = -(13 / 4 : ℝ) by norm_num]; ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hmaj_cont.intervalIntegrable]
      dsimp only [P₂]; ring
    have hae : ∀ u ∈ Set.Icc x (N : ℝ), |rfun u| ≤ C₃ * u ^ (-(13 / 4 : ℝ)) := fun u hu ↦ by
      have hu_pos : 0 < u := by linarith [hu.1]
      dsimp only [rfun]; rw [abs_mul, abs_of_pos (by positivity)]
      refine (mul_le_mul_of_nonneg_left (hpsi u (hx.trans hu.1)) (by positivity)).trans_eq ?_
      rw [← Real.rpow_natCast u 4, ← Real.rpow_neg hu_pos.le,
        show u ^ (-(4 : ℕ) : ℝ) * (C₃ * u ^ (3 / 4 : ℝ)) =
          C₃ * (u ^ (-(4 : ℝ)) * u ^ (3 / 4 : ℝ)) by push_cast; ring,
        ← Real.rpow_add hu_pos]; congr 2; norm_num
    have hint_le := ((intervalIntegral.abs_integral_le_integral_abs hxN).trans
      (intervalIntegral.integral_mono_on hxN hr_int.abs hmaj_cont.intervalIntegrable hae)).trans_eq
      hmaj_val
    have hpow_x : x ^ (-(9 / 4 : ℝ)) ≤ (x ^ 2)⁻¹ := by
      rw [← Real.rpow_natCast x 2, ← Real.rpow_neg hx_pos.le]
      exact Real.rpow_le_rpow_of_exponent_le hx (by push_cast; norm_num)
    have hN_nn : 0 ≤ (N : ℝ) ^ (-(9 / 4 : ℝ)) := by positivity
    have hstep1 : 3 * |∫ u in x..(N : ℝ), rfun u| ≤ (4 / 3 : ℝ) * C₃ * x ^ (-(9 / 4 : ℝ)) := by
      nlinarith
    exact hstep1.trans ((mul_le_mul_of_nonneg_left hpow_x (by positivity)).trans
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity)))
  have hxR_bd : |(x ^ 3)⁻¹ * (psiSq x - (x * Real.log x - x))| ≤ C₃ * (x ^ 2)⁻¹ := by
    rw [abs_mul, abs_of_pos (by positivity)]
    have hpow_x : (x ^ 3)⁻¹ * x ^ (3 / 4 : ℝ) ≤ (x ^ 2)⁻¹ := by
      rw [← Real.rpow_natCast x 3, ← Real.rpow_neg hx_pos.le, ← Real.rpow_add hx_pos,
        ← Real.rpow_natCast x 2, ← Real.rpow_neg hx_pos.le]
      exact Real.rpow_le_rpow_of_exponent_le hx (by push_cast; norm_num)
    exact ((mul_le_mul_of_nonneg_left (hpsi x hx) (by positivity)).trans_eq (by ring)).trans
      (mul_le_mul_of_nonneg_left hpow_x hC₃.le)
  rw [show x ^ 2 * (∑ n ∈ Finset.range (N + 1), term n) -
      ((1 / 2) * Real.log x + 1 / 4) - bnd N =
      x ^ 2 * (3 * (∫ u in x..(N : ℝ), rfun u) -
        (x ^ 3)⁻¹ * (psiSq x - (x * Real.log x - x))) by
    have hN_ne : (N : ℝ) ≠ 0 := by linarith
    rw [hdiff_id, hint_split]; dsimp only [bnd, Q]; field_simp [hx_pos.ne', hN_ne]; ring,
    abs_mul, abs_of_pos (by positivity)]
  have hsub : |3 * (∫ u in x..(N : ℝ), rfun u) -
      (x ^ 3)⁻¹ * (psiSq x - (x * Real.log x - x))| ≤ 3 * C₃ * (x ^ 2)⁻¹ :=
    (abs_sub (3 * ∫ u in x..(N : ℝ), rfun u) _).trans
      (by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]; linarith [hr_bd, hxR_bd])
  exact (mul_le_mul_of_nonneg_left hsub (by positivity)).trans_eq (by field_simp [hx_pos.ne'])

/-- Conditional asymptotic `∑' n, (montgomeryDirichletCoeff x n)^2 = log x + O(1)` for `1 ≤ x`
under `RiemannHypothesis`. -/
theorem exists_abs_tsum_montgomeryDirichletCoeff_sq_sub_log_le (hRH : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x →
      |(∑' n : ℕ, (montgomeryDirichletCoeff x n) ^ 2) - Real.log x| ≤ C := by
  obtain ⟨C₃, hC₃, hpsi⟩ := exists_psiSq_sub_le hRH
  refine ⟨5 * C₃ + 1, by positivity, fun x hx ↦ ?_⟩
  have hx_pos : 0 < x := by linarith
  obtain ⟨_, _, hsum_na⟩ :=
    summable_and_tsum_mul_montgomeryDirichletCoeff_sq_le (q := 1 / 2) (by norm_num) (by norm_num)
  have hsum_sq : Summable fun n : ℕ ↦ (montgomeryDirichletCoeff x n) ^ 2 :=
    (hsum_na x hx_pos).1.of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun n ↦ by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · exact le_mul_of_one_le_left (sq_nonneg _) (Nat.one_le_cast.mpr hn)
  let S : Finset ℕ := Finset.Icc 0 ⌊x⌋₊
  have hfin : Summable fun n : ℕ ↦ if n ∈ S then (montgomeryDirichletCoeff x n) ^ 2 else 0 :=
    summable_of_ne_finset_zero (s := S) fun n hn ↦ by simp [hn]
  have hcomp : Summable fun n : ℕ ↦ if n ∈ S then 0 else (montgomeryDirichletCoeff x n) ^ 2 :=
    (hsum_sq.sub hfin).congr fun n ↦ by by_cases hn : n ∈ S <;> simp [hn]
  have hsplit : (∑' n : ℕ, (montgomeryDirichletCoeff x n) ^ 2) =
      (x ^ 2)⁻¹ * (∑ n ∈ S, (n : ℝ) * (Λ n : ℝ) ^ 2) +
        x ^ 2 * ∑' n : ℕ, if x < (n : ℝ) then (Λ n : ℝ) ^ 2 / (n : ℝ) ^ 3 else 0 := by
    rw [show (∑' n : ℕ, (montgomeryDirichletCoeff x n) ^ 2) =
        (∑ n ∈ S, (montgomeryDirichletCoeff x n) ^ 2) +
          ∑' n : ℕ, if n ∈ S then 0 else (montgomeryDirichletCoeff x n) ^ 2 by
      rw [show (∑ n ∈ S, (montgomeryDirichletCoeff x n) ^ 2) =
          ∑' n : ℕ, if n ∈ S then (montgomeryDirichletCoeff x n) ^ 2 else 0 from
        ((tsum_eq_sum (s := S) fun n hn ↦ by simp [hn]).trans
          (sum_congr rfl fun n hn ↦ by simp [hn])).symm, ← hfin.tsum_add hcomp]
      exact tsum_congr fun n ↦ by by_cases hn : n ∈ S <;> simp [hn]]
    congr 1
    · rw [mul_sum]; refine sum_congr rfl fun n hn ↦ ?_
      rcases eq_or_ne n 0 with rfl | hn0
      · simp
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
      have hnx : (n : ℝ) ≤ x := (Nat.le_floor_iff hx_pos.le).mp (Finset.mem_Icc.mp hn).2
      have hmin : min ((n : ℝ) / x) (x / (n : ℝ)) = (n : ℝ) / x :=
        min_eq_left ((div_le_div_iff₀ hx_pos hn_pos).mpr (by nlinarith))
      dsimp only [montgomeryDirichletCoeff]; rw [hmin, mul_pow, mul_pow, rpow_neg_half_sq hn_pos]
      field_simp [hx_pos.ne', hn_pos.ne']
    · rw [← tsum_mul_left]; refine tsum_congr fun n ↦ ?_
      by_cases hnS : n ∈ S
      · simp [hnS, not_lt.mpr ((Nat.le_floor_iff hx_pos.le).mp (Finset.mem_Icc.mp hnS).2)]
      · simp only [hnS, ↓reduceIte]
        have hgt : x < (n : ℝ) := not_le.mp fun hle ↦
          hnS (Finset.mem_Icc.mpr ⟨Nat.zero_le n, (Nat.le_floor_iff hx_pos.le).mpr hle⟩)
        have hn_pos : (0 : ℝ) < n := hx_pos.trans hgt
        have hmin : min ((n : ℝ) / x) (x / (n : ℝ)) = x / (n : ℝ) :=
          min_eq_right ((div_le_div_iff₀ hn_pos hx_pos).mpr (by nlinarith))
        simp only [hgt, ↓reduceIte]; dsimp only [montgomeryDirichletCoeff]
        rw [hmin, mul_pow, mul_pow, rpow_neg_half_sq hn_pos]; field_simp [hn_pos.ne']
  rw [hsplit, show (x ^ 2)⁻¹ * (∑ n ∈ S, (n : ℝ) * (Λ n : ℝ) ^ 2) +
      x ^ 2 * (∑' n : ℕ, if x < (n : ℝ) then (Λ n : ℝ) ^ 2 / (n : ℝ) ^ 3 else 0) - Real.log x =
    ((x ^ 2)⁻¹ * (∑ n ∈ S, (n : ℝ) * (Λ n : ℝ) ^ 2) - ((1 / 2) * Real.log x - 1 / 4)) +
    (x ^ 2 * (∑' n : ℕ, if x < (n : ℝ) then (Λ n : ℝ) ^ 2 / (n : ℝ) ^ 3 else 0) -
      ((1 / 2) * Real.log x + 1 / 4)) by ring]
  exact (abs_add_le _ _).trans ((add_le_add (abel_lower_psiSq hx hC₃ hpsi)
    (abel_upper_psiSq hx hC₃ hpsi)).trans_eq (by ring))

private lemma norm_montgomeryExplicitMain_sq_eq (x t : ℝ) :
    ‖montgomeryExplicitMain x t‖ ^ 2 =
      (x⁻¹) ^ 2 * (Real.log t) ^ 2 +
        (-2 * (x⁻¹ * Real.log t * (montgomeryDirichletSum x t).re)) +
        ‖montgomeryDirichletSum x t‖ ^ 2 := by
  rw [montgomeryExplicitMain_def, show 2 * Real.pi * x⁻¹ * logScale t = x⁻¹ * Real.log t by
    rw [logScale_def]; field_simp [Real.pi_pos.ne'], ← Complex.normSq_eq_norm_sq,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply]; simp; ring

private lemma tendsto_neg_rpow_zero {p : ℝ} (hp : 0 < p) :
    Tendsto (fun y : ℝ ↦ y ^ (-p)) atTop (𝓝 0) :=
  (tendsto_inv_atTop_zero.comp (tendsto_rpow_atTop hp)).congr'
    (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with y hy; exact (Real.rpow_neg hy p).symm)

/-- Conditional uniform `L^2([0, T])` mean-square asymptotic of `montgomeryExplicitMain (T ^ α)`
on `[0, 1 - δ]` under `RiemannHypothesis`. -/
theorem exists_integral_norm_montgomeryExplicitMain_sq_sub_le (hRH : RiemannHypothesis) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ r : ℝ → ℝ, Filter.Tendsto r Filter.atTop (nhds 0) ∧
      (∀ T : ℝ, 10 ≤ T → 0 ≤ r T) ∧
      ∀ T : ℝ, 10 ≤ T → ∀ α ∈ Set.Icc (0 : ℝ) (1 - δ),
        |((T * Real.log T)⁻¹ * ∫ t in (0 : ℝ)..T, ‖montgomeryExplicitMain (T ^ α) t‖ ^ 2) -
          (T ^ (-2 * α) * Real.log T + α)| ≤
        4 * (Real.log T) ^ (-(1 : ℝ)) * (T ^ (-2 * α) * Real.log T) + r T := by
  obtain ⟨C_cross, hC_cross, hcross⟩ := exists_abs_integral_cross_le
  obtain ⟨C₀, hC₀, hMV⟩ := exists_dirichlet_series_mean_value_sub_le
  obtain ⟨C_na, hC_na, hna⟩ :=
    summable_and_tsum_mul_montgomeryDirichletCoeff_sq_le (q := δ / 2) (by linarith) (by linarith)
  obtain ⟨C_asum, hC_asum, hasum⟩ := exists_abs_tsum_montgomeryDirichletCoeff_sq_sub_log_le hRH
  let r : ℝ → ℝ := fun T ↦ 2 * C_cross * T ^ (-(1 : ℝ)) +
    2 * C₀ * C_na * T ^ (-(δ / 2)) + C_asum * (Real.log T) ^ (-(1 : ℝ))
  have hr_lim : Tendsto r atTop (𝓝 0) := by
    have hlog1 : Tendsto (fun T : ℝ ↦ (Real.log T) ^ (-(1 : ℝ))) atTop (𝓝 0) :=
      (tendsto_neg_rpow_zero one_pos).comp Real.tendsto_log_atTop
    simpa [r] using (((tendsto_neg_rpow_zero one_pos).const_mul (2 * C_cross)).add
      ((tendsto_neg_rpow_zero (by linarith : 0 < δ / 2)).const_mul (2 * C₀ * C_na))).add
      (hlog1.const_mul C_asum)
  refine ⟨r, hr_lim, fun T hT ↦ ?_, fun T hT α hα ↦ ?_⟩
  · have := Real.log_pos (by linarith : (1 : ℝ) < T); dsimp only [r]; positivity
  · have hT_pos : 0 < T := by linarith
    have hT1 : 1 < T := by linarith
    have hlog_ge1 : 1 ≤ Real.log T :=
      (Real.le_log_iff_exp_le hT_pos).mpr (by linarith [Real.exp_one_lt_d9])
    have hlog_pos : 0 < Real.log T := by linarith
    set x : ℝ := T ^ α
    have hx1 : 1 ≤ x := Real.one_le_rpow hT1.le hα.1
    have hx_pos : 0 < x := by linarith
    have hx_inv_sq : (x⁻¹) ^ 2 = T ^ (-2 * α) := by
      dsimp only [x]; rw [← Real.rpow_neg hT_pos.le, ← Real.rpow_natCast _ 2,
        ← Real.rpow_mul hT_pos.le]; congr 1; ring
    have hi1 := (intervalIntegrable_log_sq_zero T hT_pos.le).const_mul ((x⁻¹) ^ 2)
    have hi2 := (intervalIntegrable_cross_term hT_pos.le hx_pos).const_mul (-2)
    have hi3 : IntervalIntegrable (fun t : ℝ ↦ ‖montgomeryDirichletSum x t‖ ^ 2) volume 0 T :=
      ((continuous_montgomeryDirichletSum hx_pos).norm.pow 2).intervalIntegrable 0 T
    have hIM_split : (∫ t in (0 : ℝ)..T, ‖montgomeryExplicitMain x t‖ ^ 2) =
        (x⁻¹) ^ 2 * (T * ((Real.log T) ^ 2 - 2 * Real.log T + 2)) +
          (-2 * ∫ t in (0 : ℝ)..T, x⁻¹ * Real.log t * (montgomeryDirichletSum x t).re) +
          ∫ t in (0 : ℝ)..T, ‖montgomeryDirichletSum x t‖ ^ 2 := by
      simp_rw [norm_montgomeryExplicitMain_sq_eq]
      rw [intervalIntegral.integral_add (hi1.add hi2) hi3,
        intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul,
        integral_log_sq_zero hT_pos, intervalIntegral.integral_const_mul]
    have hMV_x : |(∫ t in (0 : ℝ)..T, ‖montgomeryDirichletSum x t‖ ^ 2) - α * T * Real.log T| ≤
        2 * C₀ * C_na * T * T ^ (-(δ / 2)) + C_asum * T := by
      let a : ℕ → ℂ := fun n ↦ (montgomeryDirichletCoeff x n : ℂ)
      have hnorm_a : ∀ n : ℕ, ‖a n‖ = montgomeryDirichletCoeff x n := fun n ↦ by
        simp [a, abs_of_nonneg (montgomeryDirichletCoeff_nonneg hx_pos n)]
      simp_rw [montgomeryDirichletSum_eq_tsum_montgomeryDirichletCoeff x]
      have hm1 := hMV a (by simp [a])
        (by simp_rw [hnorm_a]; exact summable_montgomeryDirichletCoeff hx_pos)
        (by simp_rw [hnorm_a]; exact (hna x hx_pos).1) T
      simp_rw [hnorm_a] at hm1
      have hx_pow : x ^ (1 + δ / 2) ≤ T * T ^ (-(δ / 2)) := by
        dsimp only [x]; rw [← Real.rpow_mul hT_pos.le, show T * T ^ (-(δ / 2)) = T ^ (1 - δ / 2)
          by rw [sub_eq_add_neg, Real.rpow_add hT_pos, Real.rpow_one]]
        exact Real.rpow_le_rpow_of_exponent_le hT1.le (by nlinarith [hα.2, sq_nonneg δ])
      have hm1' : |(∫ t in (0 : ℝ)..T,
          ‖∑' n : ℕ, a n * (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ^ 2) -
          T * ∑' n : ℕ, (montgomeryDirichletCoeff x n) ^ 2| ≤
            2 * C₀ * C_na * T * T ^ (-(δ / 2)) :=
        hm1.trans ((mul_le_mul_of_nonneg_left
          ((hna x hx_pos).2.trans (mul_le_mul_of_nonneg_left hx_pow hC_na.le))
          (by positivity)).trans_eq (by ring))
      have hm2 : |T * (∑' n : ℕ, (montgomeryDirichletCoeff x n) ^ 2) - α * T * Real.log T| ≤
          C_asum * T := by
        rw [show T * (∑' n : ℕ, (montgomeryDirichletCoeff x n) ^ 2) - α * T * Real.log T =
          T * ((∑' n : ℕ, (montgomeryDirichletCoeff x n) ^ 2) - Real.log x) by
            rw [Real.log_rpow hT_pos α]; ring, abs_mul, abs_of_pos hT_pos]
        exact (mul_le_mul_of_nonneg_left (hasum x hx1) hT_pos.le).trans_eq (by ring)
      rw [show (∫ t in (0 : ℝ)..T, ‖∑' n : ℕ, a n * (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ^ 2) -
          α * T * Real.log T =
        ((∫ t in (0 : ℝ)..T, ‖∑' n : ℕ, a n * (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ^ 2) -
          T * ∑' n : ℕ, (montgomeryDirichletCoeff x n) ^ 2) +
        (T * (∑' n : ℕ, (montgomeryDirichletCoeff x n) ^ 2) - α * T * Real.log T) by ring]
      exact (abs_add_le _ _).trans (add_le_add hm1' hm2)
    have hpart1 : |(T * Real.log T)⁻¹ *
        ((x⁻¹) ^ 2 * (T * ((Real.log T) ^ 2 - 2 * Real.log T + 2))) -
        T ^ (-2 * α) * Real.log T| ≤
        4 * (Real.log T) ^ (-(1 : ℝ)) * (T ^ (-2 * α) * Real.log T) := by
      rw [hx_inv_sq, Real.rpow_neg_one, show (T * Real.log T)⁻¹ *
          (T ^ (-2 * α) * (T * ((Real.log T) ^ 2 - 2 * Real.log T + 2))) -
          T ^ (-2 * α) * Real.log T =
        T ^ (-2 * α) * (-2 + 2 / Real.log T) by field_simp [hT_pos.ne', hlog_pos.ne']; ring,
        abs_mul, abs_of_pos (Real.rpow_pos_of_pos hT_pos _)]
      have : 0 < 2 / Real.log T := by positivity
      have : 2 / Real.log T ≤ 2 := div_le_self zero_le_two hlog_ge1
      exact (mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith, by linarith⟩ :
        |-2 + 2 / Real.log T| ≤ 4) (by positivity)).trans_eq (by field_simp [hlog_pos.ne'])
    have hpart2 : |(T * Real.log T)⁻¹ *
        (-2 * ∫ t in (0 : ℝ)..T, x⁻¹ * Real.log t * (montgomeryDirichletSum x t).re)| ≤
        2 * C_cross * T ^ (-(1 : ℝ)) := by
      rw [Real.rpow_neg_one, abs_mul, abs_mul, abs_of_pos (by positivity),
        show |(-2 : ℝ)| = 2 by norm_num]
      exact (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hcross T hT x hx_pos) zero_le_two)
        (by positivity)).trans_eq (by field_simp [hT_pos.ne', hlog_pos.ne'])
    have hpart3 : |(T * Real.log T)⁻¹ *
        ((∫ t in (0 : ℝ)..T, ‖montgomeryDirichletSum x t‖ ^ 2) - α * T * Real.log T)| ≤
        2 * C₀ * C_na * T ^ (-(δ / 2)) + C_asum * (Real.log T) ^ (-(1 : ℝ)) := by
      rw [Real.rpow_neg_one, abs_mul, abs_of_pos (by positivity)]
      exact ((mul_le_mul_of_nonneg_left hMV_x (by positivity)).trans_eq
        (show (T * Real.log T)⁻¹ * (2 * C₀ * C_na * T * T ^ (-(δ / 2)) + C_asum * T) =
          (2 * C₀ * C_na * T ^ (-(δ / 2))) / Real.log T + C_asum * (Real.log T)⁻¹ by
          field_simp [hT_pos.ne', hlog_pos.ne'])).trans
        (add_le_add_left (div_le_self (by positivity) hlog_ge1) _)
    dsimp only [r]
    rw [hIM_split, show (T * Real.log T)⁻¹ *
        ((x⁻¹) ^ 2 * (T * ((Real.log T) ^ 2 - 2 * Real.log T + 2)) +
          -2 * (∫ t in (0 : ℝ)..T, x⁻¹ * Real.log t * (montgomeryDirichletSum x t).re) +
          ∫ t in (0 : ℝ)..T, ‖montgomeryDirichletSum x t‖ ^ 2) -
        (T ^ (-2 * α) * Real.log T + α) =
      ((T * Real.log T)⁻¹ * ((x⁻¹) ^ 2 * (T * ((Real.log T) ^ 2 - 2 * Real.log T + 2))) -
        T ^ (-2 * α) * Real.log T) +
      ((T * Real.log T)⁻¹ *
        (-2 * ∫ t in (0 : ℝ)..T, x⁻¹ * Real.log t * (montgomeryDirichletSum x t).re)) +
      ((T * Real.log T)⁻¹ *
        ((∫ t in (0 : ℝ)..T, ‖montgomeryDirichletSum x t‖ ^ 2) - α * T * Real.log T)) by
        field_simp [hT_pos.ne', hlog_pos.ne']; ring]
    exact ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans
      (by linarith [hpart1, hpart2, hpart3])

end RiemannZeta.PairCorrelation

end
