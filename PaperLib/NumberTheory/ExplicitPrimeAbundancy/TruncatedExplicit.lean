module

public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaZeroBox
public import PaperLib.NumberTheory.LFunctions.HalfJumpChebyshev

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import TauCeti.Analysis.Contour.Curve.Rectangle
import TauCeti.Analysis.Contour.Residue.Cycle
import TauCeti.Analysis.Contour.Residue.LogDeriv
import TauCeti.Analysis.Contour.Residue.SimplePole
import TauCeti.Analysis.Contour.Winding.Number.Rectangle
import TauCeti.Analysis.SpecialFunctions.Gamma.SectorialDigamma
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Perron.Formula

/-!
# Full Truncated Explicit Formula for Chebyshev's `ψ₀` and `ψ`

Proves Montgomery--Vaughan Theorem 12.5 for `Chebyshev.psiZero` and `Chebyshev.psi` for all
`x ≥ c > 1` and `T ≥ 2`. For `2 ≤ x` we specialize
`DirichletCharacter.exists_perron_twist_vonMangoldt_error_le_distOtherPrimePow` at level `1`;
for `c ≤ x < 2` we apply `TauCeti.truncatedPerron_LSeries` at `c₀ = 2`. Shifting the contour
across `0`, `1`, critical-strip zeros, and trivial zeros `-(2 * (k + 1))` yields
`-logDeriv riemannZeta 0 = -Real.log (2 * Real.pi)` and `-(1 / 2) * Real.log (1 - 1 / x ^ 2)`.

## Main declarations

- `Chebyshev.exists_psiZero_truncated_explicit_formula`: complex truncated explicit formula.
- `Chebyshev.exists_abs_psiZero_explicit_formula_le`: real bound for `Chebyshev.psiZero`.
- `Chebyshev.exists_abs_psi_explicit_formula_le`: real bound for `Chebyshev.psi`.
-/

public section

open Complex Real Filter Set Finset MeasureTheory Metric
open scoped Topology ArithmeticFunction

namespace Chebyshev

/-! ### Section 1: Perron error bound for all `x ≥ c > 1` and `T ≥ 2` -/

private lemma LSeriesSummable_vonMangoldt_ofReal {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n ↦ (Λ n : ℂ)) s := by
  simpa only [LSeriesSummable, LSeries.term] using ArithmeticFunction.LSeriesSummable_vonMangoldt hs

private lemma LSeries_vonMangoldt_eq_neg_logDeriv {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n ↦ (Λ n : ℂ)) s = -logDeriv riemannZeta s := by
  rw [logDeriv_apply, ← neg_div]
  simpa only [LSeries] using ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs

private lemma norm_exp_ofReal_mul_I_sub_one_le (u : ℝ) :
    ‖Complex.exp ((u : ℂ) * I) - 1‖ ≤ |u| := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := u)
    (f := fun v : ℝ ↦ Complex.exp ((v : ℂ) * I)) (f' := fun v : ℝ ↦ I * Complex.exp ((v : ℂ) * I))
    (fun v _ ↦ by simpa [mul_comm] using ((Complex.ofRealCLM.hasDerivAt (x := v)).mul_const I).cexp)
    (Continuous.intervalIntegrable (by fun_prop) 0 u)
  rw [show Complex.exp ((u : ℂ) * I) - 1 = ∫ v in (0 : ℝ)..u, I * Complex.exp ((v : ℂ) * I) by
    simpa using h.symm]
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := u) (C := 1)
    (f := fun v : ℝ ↦ I * Complex.exp ((v : ℂ) * I))
    (fun v _ ↦ by rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_exp_ofReal_mul_I])

private lemma norm_truncatedPerronKernel_two_le {y T : ℝ}
    (hy : 0 < y) (hy1 : y < 1) (hT : 0 < T) :
    ‖TauCeti.truncatedPerronKernel y 2 T‖ ≤ 2 := by
  have hy2 : y ^ (2 : ℝ) ≤ 1 := by rw [Real.rpow_two]; nlinarith
  have hy2_nn : 0 ≤ y ^ (2 : ℝ) := Real.rpow_nonneg hy.le 2
  by_cases hbig : 1 ≤ T * |Real.log y|
  · have hbd :=
      TauCeti.norm_truncatedPerronKernel_le_of_lt_one hy hy1 (by norm_num : (0 : ℝ) < 2) hT
    have hden : 1 ≤ π * T * |Real.log y| := by
      have : (1 : ℝ) ≤ π := by linarith [Real.two_le_pi]
      nlinarith
    exact (hbd.trans (div_le_one_of_le₀ (hy2.trans hden) (by positivity))).trans (by norm_num)
  · push Not at hbig
    have hdiff : TauCeti.truncatedPerronKernel y 2 T -
        ((y ^ (2 : ℝ) : ℝ) : ℂ) * TauCeti.truncatedPerronKernel 1 2 T =
        ((2 * π : ℝ) : ℂ)⁻¹ * ∫ t in (-T)..T,
          ((y ^ (2 : ℝ) : ℝ) : ℂ) * (Complex.exp (((t * Real.log y : ℝ) : ℂ) * I) - 1) /
            ((2 : ℂ) + (t : ℂ) * I) := by
      rw [TauCeti.truncatedPerronKernel_def, TauCeti.truncatedPerronKernel_def, mul_left_comm,
        ← mul_sub, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
          (TauCeti.intervalIntegrable_perronIntegrand hy.ne' two_ne_zero _ _)
          ((TauCeti.intervalIntegrable_perronIntegrand one_ne_zero two_ne_zero _ _).const_mul _)]
      congr 1; refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [TauCeti.perronIntegrand_def, TauCeti.perronIntegrand_one,
        Complex.cpow_add _ _ (ofReal_ne_zero.mpr hy.ne'), ← Complex.ofReal_cpow hy.le,
        Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr hy.ne'), ← Complex.ofReal_log hy.le,
        show ((Real.log y : ℝ) : ℂ) * ((t : ℂ) * I) = ((t * Real.log y : ℝ) : ℂ) * I by
          push_cast; ring, inv_eq_one_div]
      push_cast; ring
    have hint_bd : ‖TauCeti.truncatedPerronKernel y 2 T -
        ((y ^ (2 : ℝ) : ℝ) : ℂ) * TauCeti.truncatedPerronKernel 1 2 T‖ ≤ 1 := by
      rw [hdiff, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity : 0 < 2 * π)]
      have hpt : ∀ t ∈ Set.uIoc (-T) T,
          ‖((y ^ (2 : ℝ) : ℝ) : ℂ) * (Complex.exp (((t * Real.log y : ℝ) : ℂ) * I) - 1) /
            ((2 : ℂ) + (t : ℂ) * I)‖ ≤ y ^ (2 : ℝ) * |Real.log y| := fun t _ ↦ by
        rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hy2_nn]
        rcases eq_or_ne t 0 with rfl | ht0
        · simp only [zero_mul, Complex.ofReal_zero, Complex.exp_zero, sub_self, norm_zero, mul_zero,
            zero_div]; positivity
        · have habs_t : 0 < |t| := abs_pos.mpr ht0
          have hexp := norm_exp_ofReal_mul_I_sub_one_le (t * Real.log y)
          rw [abs_mul] at hexp
          exact (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hexp hy2_nn) habs_t
            (by simpa using Complex.abs_im_le_norm ((2 : ℂ) + (t : ℂ) * I))).trans_eq
            (by field_simp [habs_t.ne'])
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hpt
      rw [sub_neg_eq_add, show T + T = 2 * T by ring, abs_of_pos (by linarith : 0 < 2 * T)] at h1
      have h2 : (2 * π)⁻¹ * ‖∫ t in (-T)..T,
          ((y ^ (2 : ℝ) : ℝ) : ℂ) * (Complex.exp (((t * Real.log y : ℝ) : ℂ) * I) - 1) /
            ((2 : ℂ) + (t : ℂ) * I)‖ ≤ y ^ (2 : ℝ) * (T * |Real.log y|) / π :=
        (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq
          (by field_simp [Real.pi_ne_zero])
      exact h2.trans ((div_le_div₀ (by positivity)
        (mul_le_mul hy2 hbig.le (by positivity) zero_le_one) zero_lt_one
        (by linarith [Real.two_le_pi])).trans_eq (by ring))
    have hK1 : ‖((y ^ (2 : ℝ) : ℝ) : ℂ) * TauCeti.truncatedPerronKernel 1 2 T‖ ≤ 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hy2_nn]
      exact (mul_le_mul hy2 (TauCeti.norm_truncatedPerronKernel_one_le (c := 2) (by norm_num) T)
        (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
    linarith [show ‖TauCeti.truncatedPerronKernel y 2 T‖ ≤ _ + _ from by
      simpa only [sub_add_cancel] using norm_add_le (TauCeti.truncatedPerronKernel y 2 T -
        ((y ^ (2 : ℝ) : ℝ) : ℂ) * TauCeti.truncatedPerronKernel 1 2 T)
        (((y ^ (2 : ℝ) : ℝ) : ℂ) * TauCeti.truncatedPerronKernel 1 2 T)]

private lemma exists_perron_vonMangoldt_all_x_error_le {c : ℝ} (hc : 1 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ x T : ℝ, c ≤ x → 2 ≤ T →
      let c₀ : ℝ := if 2 ≤ x then 1 + 1 / Real.log x else 2
      ‖((2 * π : ℝ) : ℂ)⁻¹ *
          (∫ t in (-T)..T, (-logDeriv riemannZeta ((c₀ : ℂ) + (t : ℂ) * I)) *
            TauCeti.perronIntegrand x c₀ t) - (psiZero x : ℂ)‖ ≤
        C * (Real.log x * min 1 (x / (T * Real.distOtherPrimePow x)) +
          x / T * (Real.log (x * T)) ^ 2) := by
  obtain ⟨C₁, hC₁, hper₁⟩ :=
    DirichletCharacter.exists_perron_twist_vonMangoldt_error_le_distOtherPrimePow
  set S₂ : ℝ := ∑' n : ℕ, (Λ n : ℝ) / (n : ℝ) ^ (2 : ℝ)
  have hS₂_sum : Summable fun n : ℕ ↦ (Λ n : ℝ) / (n : ℝ) ^ (2 : ℝ) :=
    DirichletCharacter.summable_vonMangoldt_div_rpow (by norm_num)
  have hS₂_nn : 0 ≤ S₂ := tsum_nonneg fun n ↦
    div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)
  have hlogc_pos : 0 < Real.log c := Real.log_pos hc
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog32_pos : 0 < Real.log (3 / 2 : ℝ) := Real.log_pos (by norm_num)
  set C_two_jump : ℝ := Real.log 2 * max (2 / Real.log c) (2 / (π * c * Real.log c))
  set C_two_tail : ℝ := 2 * S₂ / (π * Real.log (3 / 2) * (Real.log 2) ^ 2)
  refine ⟨C₁ + C_two_jump + C_two_tail + 1, by positivity, fun x T hcx hT ↦ ?_⟩
  have hx_pos : 0 < x := by linarith
  have hT_pos : 0 < T := by linarith
  have hlogx_ge : Real.log c ≤ Real.log x := Real.log_le_log (by linarith) hcx
  have hlogx_pos : 0 < Real.log x := hlogc_pos.trans_le hlogx_ge
  have hlogxT_ge : Real.log 2 ≤ Real.log (x * T) := Real.log_le_log zero_lt_two (by nlinarith)
  have hdist_pos : 0 < Real.distOtherPrimePow x := Real.distOtherPrimePow_pos x
  have hmin_nn : 0 ≤ Real.log x * min 1 (x / (T * Real.distOtherPrimePow x)) :=
    mul_nonneg hlogx_pos.le (le_min zero_le_one (by positivity))
  have htail_nn : 0 ≤ x / T * (Real.log (x * T)) ^ 2 := by positivity
  by_cases hx2 : 2 ≤ x
  · have hspec := hper₁ (1 : DirichletCharacter ℂ 1) x T hx2 hT
    rw [DirichletCharacter.LFunction_modOne_eq, DirichletCharacter.psiZero_modOne] at hspec
    have hlog_le : Real.log x ≤ Real.log (x * T) := Real.log_le_log hx_pos (by nlinarith)
    have htail : x * (Real.log x) ^ 2 / T ≤ x / T * (Real.log (x * T)) ^ 2 :=
      ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlogx_pos.le hlog_le 2)
        (by positivity : 0 ≤ x / T)).trans_eq' (by ring)).trans_eq (by ring)
    simp only [hx2, ↓reduceIte]
    exact hspec.trans (by
      have h1 : 0 ≤ C_two_jump := by dsimp only [C_two_jump]; positivity
      have h2 : 0 ≤ C_two_tail := by dsimp only [C_two_tail]; positivity
      nlinarith)
  · push Not at hx2; dsimp only
    simp only [not_le.mpr hx2, ↓reduceIte, psiZero_of_lt_two hx2, Complex.ofReal_zero, sub_zero]
    have hint_eq : (∫ t in (-T)..T, (-logDeriv riemannZeta (((2 : ℝ) : ℂ) + (t : ℂ) * I)) *
        TauCeti.perronIntegrand x 2 t) =
        ∫ t in (-T)..T, LSeries (fun n ↦ (Λ n : ℂ)) (((2 : ℝ) : ℂ) + (t : ℂ) * I) *
          TauCeti.perronIntegrand x 2 t := intervalIntegral.integral_congr fun t _ ↦ by
      rw [LSeries_vonMangoldt_eq_neg_logDeriv (by simp)]
    rw [hint_eq, TauCeti.truncatedPerron_LSeries hx_pos zero_lt_two (by linarith)
      (LSeriesSummable_vonMangoldt_ofReal (by norm_num))]
    set D : ℕ → ℂ := fun n ↦ (Λ n : ℂ) * TauCeti.truncatedPerronKernel (x / (n : ℝ)) 2 T
    have hD_tail_le : ∀ k : ℕ, ‖D (k + 3)‖ ≤
        (2 * x / (π * T * Real.log (3 / 2))) *
          ((Λ (k + 3) : ℝ) / ((k + 3 : ℕ) : ℝ) ^ (2 : ℝ)) := fun k ↦ by
      have hn_rpos : (0 : ℝ) < ((k + 3 : ℕ) : ℝ) := by positivity
      have hn_ge3 : (3 : ℝ) ≤ ((k + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ k + 3)
      have hbd := TauCeti.norm_truncatedPerronKernel_le_of_lt_one (div_pos hx_pos hn_rpos)
        ((div_lt_one hn_rpos).mpr (by linarith)) (by norm_num : (0 : ℝ) < 2) hT_pos
      have hlog_ge : Real.log (3 / 2 : ℝ) ≤ |Real.log (x / ((k + 3 : ℕ) : ℝ))| := by
        rw [show Real.log (x / ((k + 3 : ℕ) : ℝ)) = -Real.log (((k + 3 : ℕ) : ℝ) / x) by
          rw [← Real.log_inv, inv_div], abs_neg, abs_of_nonneg (Real.log_nonneg (by
          rw [le_div_iff₀ hx_pos]; nlinarith))]
        exact Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hx_pos]; nlinarith)
      have hpow_le : (x / ((k + 3 : ℕ) : ℝ)) ^ (2 : ℝ) ≤ 2 * x / ((k + 3 : ℕ) : ℝ) ^ (2 : ℝ) := by
        rw [Real.div_rpow hx_pos.le hn_rpos.le, Real.rpow_two, Real.rpow_two]
        exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
      dsimp only [D]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      exact (mul_le_mul_of_nonneg_left (hbd.trans (div_le_div₀ (by positivity) hpow_le
        (by positivity) (mul_le_mul_of_nonneg_left hlog_ge (by positivity))))
        ArithmeticFunction.vonMangoldt_nonneg).trans_eq (by ring)
    have hS₂_shift := (summable_nat_add_iff 3).mpr hS₂_sum
    have hD_tail_norm_sum : Summable fun k : ℕ ↦ ‖D (k + 3)‖ :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hD_tail_le (hS₂_shift.mul_left _)
    have hsplit : ∑' n : ℕ, D n = D 2 + ∑' k : ℕ, D (k + 3) := by
      have h := (Summable.of_norm ((summable_nat_add_iff 3).mp
        hD_tail_norm_sum)).sum_add_tsum_nat_add 3
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h
      simp only [D, ArithmeticFunction.map_zero, ArithmeticFunction.vonMangoldt_apply_one,
        Complex.ofReal_zero, zero_mul, zero_add] at h; exact h.symm
    have hD2_bd :
        ‖D 2‖ ≤ C_two_jump * (Real.log x * min 1 (x / (T * Real.distOtherPrimePow x))) := by
      have hΛ2 : (Λ 2 : ℝ) = Real.log 2 := by
        simpa using ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two
      have hx2_pos : 0 < x / 2 := by linarith
      have hx2_lt1 : x / 2 < 1 := by linarith
      have h1_log : (1 : ℝ) ≤ Real.log x / Real.log c := (one_le_div hlogc_pos).mpr hlogx_ge
      have hD2_eq : ‖D 2‖ = Real.log 2 * ‖TauCeti.truncatedPerronKernel (x / 2) 2 T‖ := by
        dsimp only [D]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, hΛ2]; norm_num
      have hbd1 : ‖D 2‖ ≤ Real.log 2 * (2 / Real.log c) * Real.log x := by
        rw [hD2_eq]
        exact ((mul_le_mul_of_nonneg_left (norm_truncatedPerronKernel_two_le hx2_pos hx2_lt1 hT_pos)
          hlog2_pos.le).trans (le_mul_of_one_le_right (by positivity) h1_log)).trans_eq (by ring)
      have hbd2 : ‖D 2‖ ≤ Real.log 2 * (2 / (π * c * Real.log c)) *
          (Real.log x * (x / (T * Real.distOtherPrimePow x))) := by
        have h2ne : ((2 : ℕ) : ℝ) ≠ x := by norm_num; linarith
        have hdist_le : Real.distOtherPrimePow x ≤ |x - 2| := by
          simpa using Real.distOtherPrimePow_le_abs_sub Nat.prime_two.isPrimePow h2ne
        have hlog_x2 : Real.distOtherPrimePow x / 2 ≤ |Real.log (x / 2)| := by
          have h1 := Real.log_le_sub_one_of_pos hx2_pos
          rw [abs_of_neg (Real.log_neg hx2_pos hx2_lt1)]; rw [abs_of_neg (by linarith)] at hdist_le
          linarith
        have hker := TauCeti.norm_truncatedPerronKernel_le_of_lt_one hx2_pos hx2_lt1
          (by norm_num : (0 : ℝ) < 2) hT_pos
        have hpow_le1 : (x / 2) ^ (2 : ℝ) ≤ 1 := by rw [Real.rpow_two]; nlinarith
        rw [hD2_eq]
        have hstep : Real.log 2 * ‖TauCeti.truncatedPerronKernel (x / 2) 2 T‖ ≤
            (Real.log 2 * (2 / π)) * (1 / (T * Real.distOtherPrimePow x)) :=
          (mul_le_mul_of_nonneg_left (hker.trans (div_le_div₀ zero_le_one hpow_le1 (by positivity)
            (mul_le_mul_of_nonneg_left hlog_x2 (by positivity)))) hlog2_pos.le).trans_eq
            (by field_simp)
        exact ((hstep.trans (le_mul_of_one_le_right (by positivity)
          ((one_le_div (by linarith)).mpr hcx))).trans (le_mul_of_one_le_right (by positivity)
          h1_log)).trans_eq (by ring)
      rw [mul_min_of_nonneg _ _ hlogx_pos.le, mul_one,
        mul_min_of_nonneg _ _ (by dsimp only [C_two_jump]; positivity)]
      exact le_min (hbd1.trans (by dsimp only [C_two_jump]; gcongr; exact le_max_left _ _))
        (hbd2.trans (by dsimp only [C_two_jump]; gcongr; exact le_max_right _ _))
    have htail_bd : ‖∑' k : ℕ, D (k + 3)‖ ≤ C_two_tail * (x / T * (Real.log (x * T)) ^ 2) := by
      have htsum_le : ∑' k : ℕ, (Λ (k + 3) : ℝ) / ((k + 3 : ℕ) : ℝ) ^ (2 : ℝ) ≤ S₂ := by
        have hsum_add := hS₂_sum.sum_add_tsum_nat_add 3
        have hnn : 0 ≤ ∑ i ∈ Finset.range 3, (Λ i : ℝ) / (i : ℝ) ^ (2 : ℝ) := Finset.sum_nonneg
          fun i _ ↦ div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)
        linarith
      have hrat : (1 : ℝ) ≤ (Real.log (x * T)) ^ 2 / (Real.log 2) ^ 2 := by
        rw [one_le_div (sq_pos_of_pos hlog2_pos)]; exact sq_le_sq' (by linarith) hlogxT_ge
      have h1 : ‖∑' k : ℕ, D (k + 3)‖ ≤ (2 * S₂ / (π * Real.log (3 / 2))) * (x / T) :=
        (((norm_tsum_le_tsum_norm hD_tail_norm_sum).trans ((Summable.tsum_le_tsum hD_tail_le
          hD_tail_norm_sum (hS₂_shift.mul_left _)).trans_eq tsum_mul_left)).trans
          ((mul_le_mul_of_nonneg_left htsum_le (by positivity)).trans_eq (by ring)))
      exact (h1.trans (le_mul_of_one_le_right (by positivity) hrat)).trans_eq
        (by dsimp only [C_two_tail]; ring)
    rw [hsplit]
    have htri := (norm_add_le _ _).trans (add_le_add hD2_bd htail_bd)
    have hC₁_nn : 0 ≤ C₁ := hC₁.le
    have hCj_nn : 0 ≤ C_two_jump := by dsimp only [C_two_jump]; positivity
    have hCt_nn : 0 ≤ C_two_tail := by dsimp only [C_two_tail]; positivity
    nlinarith

/-! ### Section 2: Trivial zeros, left half-plane `logDeriv` bound, and local residues -/

private lemma nat_eq_of_neg_two_mul_add_two_eq {a b : ℕ}
    (h : -(2 * ((a + 1 : ℕ) : ℂ)) = -(2 * ((b + 1 : ℕ) : ℂ))) : a = b := by
  have hre := congrArg Complex.re h
  rw [neg_re, mul_re, neg_re, mul_re] at hre; norm_num at hre; exact hre

private lemma riemannZeta_eq_zero_iff_of_re_nonpos {s : ℂ} (hs : s.re ≤ 0) :
    riemannZeta s = 0 ↔ ∃ k : ℕ, s = -(2 * ((k + 1 : ℕ) : ℂ)) := by
  constructor
  · intro hζ
    have hre2 : s.re ≤ -2 := by
      by_contra hlt; push Not at hlt
      exact RiemannZeta.riemannZeta_ne_zero_of_neg_two_lt_re_le_zero hlt hs hζ
    set w : ℂ := 1 - s
    have hw_re : 3 ≤ w.re := by simp only [w, sub_re, one_re]; linarith
    have hfe := riemannZeta_one_sub
      (fun n h ↦ by
        have := congrArg Complex.re h; simp only [neg_re, natCast_re] at this
        linarith [Nat.cast_nonneg (α := ℝ) n])
      (fun h ↦ by have := congrArg Complex.re h; simp only [one_re] at this; linarith)
    rw [show 1 - w = s by simp [w]] at hfe; rw [hfe] at hζ
    have hpow : (2 * (π : ℂ)) ^ (-w) ≠ 0 := by
      rw [Complex.cpow_def_of_ne_zero
        (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero))]
      exact Complex.exp_ne_zero _
    have hcos : Complex.cos ((π : ℂ) * w / 2) = 0 := by
      by_contra hnz
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hpow)
        (Complex.Gamma_ne_zero_of_re_pos (by linarith))) hnz)
        (riemannZeta_ne_zero_of_one_le_re (by linarith)) hζ
    obtain ⟨m, hm⟩ := Complex.cos_eq_zero_iff.mp hcos
    have hw_eq : w = 2 * (m : ℂ) + 1 :=
      mul_left_cancel₀ (ofReal_ne_zero.mpr Real.pi_ne_zero) (by linear_combination 2 * hm)
    have hm_re : 3 ≤ 2 * (m : ℝ) + 1 := by
      have := congrArg Complex.re hw_eq
      simp only [add_re, mul_re, re_ofNat, intCast_re, im_ofNat, intCast_im, mul_zero, sub_zero,
        one_re] at this; linarith
    lift (m - 1) to ℕ using (by exact_mod_cast (by linarith : (0 : ℝ) ≤ (m : ℝ) - 1)) with k hk
    refine ⟨k, ?_⟩
    have hm_coe : (m : ℂ) = (k : ℂ) + 1 := by exact_mod_cast (by omega : m = (k : ℤ) + 1)
    rw [show s = 1 - w by simp [w], hw_eq, hm_coe]; push_cast; ring
  · rintro ⟨k, rfl⟩
    simpa [Nat.cast_add, Nat.cast_one] using riemannZeta_neg_two_mul_nat_add_one k

private lemma zetaZeroOrder_neg_two_mul_nat_add_one (k : ℕ) :
    RiemannZeta.zetaZeroOrder (-(2 * ((k + 1 : ℕ) : ℂ))) = 1 := by
  set s₀ : ℂ := -(2 * ((k + 1 : ℕ) : ℂ)); set w₀ : ℂ := 1 - s₀
  have hs₀_re : s₀.re ≤ -2 := by dsimp only [s₀]; rw [neg_re, mul_re]; norm_num
  have hw₀_re : 3 ≤ w₀.re := by simp only [w₀, sub_re, one_re]; linarith
  have hs₀_ne1 : s₀ ≠ 1 := fun h ↦ by have := congrArg Complex.re h; rw [one_re] at this; linarith
  let g : ℂ → ℂ := fun w ↦ 2 * (2 * (π : ℂ)) ^ (-w) * Complex.Gamma w * riemannZeta w
  have h2pi_ne : 2 * (π : ℂ) ≠ 0 := mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hw₀_not_neg : ∀ n : ℕ, w₀ ≠ -(n : ℂ) := fun n h ↦ by
    have := congrArg Complex.re h; simp only [neg_re, natCast_re] at this
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hg_diff : DifferentiableAt ℂ g w₀ :=
    (((differentiableAt_const 2).mul ((hasDerivAt_id w₀).neg.const_cpow
      (Or.inl h2pi_ne)).differentiableAt).mul (Complex.differentiableAt_Gamma w₀ hw₀_not_neg)).mul
      (differentiableAt_riemannZeta fun h ↦ by
        have := congrArg Complex.re h; rw [one_re] at this; linarith)
  have hg_ne : g w₀ ≠ 0 := by
    have hpow : (2 * (π : ℂ)) ^ (-w₀) ≠ 0 := by
      rw [Complex.cpow_def_of_ne_zero h2pi_ne]; exact Complex.exp_ne_zero _
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hpow)
      (Complex.Gamma_ne_zero hw₀_not_neg)) (riemannZeta_ne_zero_of_one_le_re (by linarith))
  have hcos₀ : Complex.cos ((π : ℂ) * w₀ / 2) = 0 :=
    Complex.cos_eq_zero_iff.mpr ⟨(k : ℤ) + 1, by dsimp only [w₀, s₀]; push_cast; ring⟩
  have hsin₀ : Complex.sin ((π : ℂ) * w₀ / 2) ≠ 0 := fun h0 ↦ by
    have hsq := Complex.sin_sq_add_cos_sq ((π : ℂ) * w₀ / 2); rw [h0, hcos₀] at hsq; norm_num at hsq
  have hev : riemannZeta =ᶠ[𝓝 s₀] fun z : ℂ ↦ g (1 - z) * Complex.cos ((π : ℂ) * (1 - z) / 2) := by
    filter_upwards [(isOpen_lt Complex.continuous_re continuous_const).mem_nhds
      (show s₀.re < -1 by linarith)] with z (hz : z.re < -1)
    have hfe := riemannZeta_one_sub (s := 1 - z)
      (fun n h ↦ by
        have hre := congrArg Complex.re h
        rw [sub_re, one_re, neg_re, natCast_re] at hre
        linarith [Nat.cast_nonneg (α := ℝ) n])
      (fun h ↦ by have hre := congrArg Complex.re h; rw [sub_re, one_re] at hre; linarith)
    rw [show 1 - (1 - z) = z by ring] at hfe; rw [hfe]; dsimp only [g]; ring
  have hsub_hd : HasDerivAt (fun z : ℂ ↦ 1 - z) (-1) s₀ := by
    simpa using (hasDerivAt_id s₀).const_sub (1 : ℂ)
  have hcos_hd : HasDerivAt (fun z : ℂ ↦ Complex.cos ((π : ℂ) * (1 - z) / 2))
      (Complex.sin ((π : ℂ) * w₀ / 2) * ((π : ℂ) / 2)) s₀ := by
    have hlin : HasDerivAt (fun z : ℂ ↦ (π : ℂ) * (1 - z) / 2) (-((π : ℂ) / 2)) s₀ := by
      convert (hsub_hd.const_mul (π : ℂ)).div_const 2 using 1; ring
    convert hlin.ccos using 1; rw [show (1 - s₀) = w₀ from rfl]; ring
  have hprod_hd : HasDerivAt (fun z : ℂ ↦ g (1 - z) * Complex.cos ((π : ℂ) * (1 - z) / 2))
      (g w₀ * (Complex.sin ((π : ℂ) * w₀ / 2) * ((π : ℂ) / 2))) s₀ := by
    have h1 := (hg_diff.hasDerivAt.comp s₀ hsub_hd).fun_mul hcos_hd
    dsimp only [Function.comp_def] at h1
    simpa only [show (1 - s₀) = w₀ from rfl, hcos₀, mul_zero, zero_add] using h1
  have hderiv_ζ_ne : deriv riemannZeta s₀ ≠ 0 := by
    rw [hev.deriv_eq, hprod_hd.deriv]
    exact mul_ne_zero hg_ne (mul_ne_zero hsin₀
      (div_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero) two_ne_zero))
  have hζ₀ : riemannZeta s₀ = 0 := (riemannZeta_eq_zero_iff_of_re_nonpos (by linarith)).mpr ⟨k, rfl⟩
  have hζ₁₀ : riemannZeta₁ s₀ = 0 := (RiemannZeta.riemannZeta₁_eq_zero_iff hs₀_ne1).mpr hζ₀
  have hev₁ : riemannZeta₁ =ᶠ[𝓝 s₀] fun z : ℂ ↦ (z - 1) * riemannZeta z := by
    filter_upwards [eventually_ne_nhds hs₀_ne1] with z hz
    rw [riemannZeta_eq_inv_sub_mul hz, ← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr hz), one_mul]
  have hmul_hd : HasDerivAt (fun z : ℂ ↦ (z - 1) * riemannZeta z)
      ((s₀ - 1) * deriv riemannZeta s₀) s₀ := by
    have h1 := ((hasDerivAt_id s₀).sub_const 1).fun_mul
      (differentiableAt_riemannZeta hs₀_ne1).hasDerivAt
    simpa only [id_eq, hζ₀, mul_zero, one_mul, zero_add] using h1
  have hderiv₁ : deriv riemannZeta₁ s₀ ≠ 0 := by
    rw [hev₁.deriv_eq, hmul_hd.deriv]; exact mul_ne_zero (sub_ne_zero.mpr hs₀_ne1) hderiv_ζ_ne
  have hord_an := (RiemannZeta.analyticAt_riemannZeta₁
    s₀).analyticOrderAt_eq_one_of_zero_deriv_ne_zero hζ₁₀ hderiv₁
  have hm_eq := RiemannZeta.meromorphicOrderAt_riemannZeta₁_eq s₀
  rw [(RiemannZeta.analyticAt_riemannZeta₁ s₀).meromorphicOrderAt_eq, hord_an] at hm_eq
  exact_mod_cast (WithTop.coe_eq_coe.mp (by simpa using hm_eq :
    ((1 : ℤ) : WithTop ℤ) = ((RiemannZeta.zetaZeroOrder s₀ : ℤ) : WithTop ℤ))).symm

private lemma norm_cos_div_sin_le {z : ℂ}
    (hz : ∀ k : ℤ, π / 8 ≤ ‖z - (k : ℂ) * π‖) :
    Complex.sin z ≠ 0 ∧ ‖Complex.cos z / Complex.sin z‖ ≤ 9 := by
  set a : ℝ := z.re; set b : ℝ := z.im
  have hz_eq : z = (a : ℂ) + (b : ℂ) * I := (Complex.re_add_im z).symm
  have hnorm_sin_sq : ‖Complex.sin z‖ ^ 2 = (Real.sin a) ^ 2 + (Real.sinh b) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, show Complex.sin z =
      (Real.sin a * Real.cosh b : ℝ) + (Real.cos a * Real.sinh b : ℝ) * I by
      rw [hz_eq, Complex.sin_add, Complex.sin_mul_I, Complex.cos_mul_I, ← Complex.ofReal_sin,
        ← Complex.ofReal_cos, ← Complex.ofReal_sinh, ← Complex.ofReal_cosh]; push_cast; ring]
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero, add_im, mul_im, zero_add]; nlinarith [Real.cosh_sq b, Real.sin_sq_add_cos_sq a]
  have hnorm_cos_sq : ‖Complex.cos z‖ ^ 2 = (Real.cos a) ^ 2 + (Real.sinh b) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, show Complex.cos z =
      (Real.cos a * Real.cosh b : ℝ) + (-(Real.sin a * Real.sinh b) : ℝ) * I by
      rw [hz_eq, Complex.cos_add, Complex.sin_mul_I, Complex.cos_mul_I, ← Complex.ofReal_sin,
        ← Complex.ofReal_cos, ← Complex.ofReal_sinh, ← Complex.ofReal_cosh]; push_cast; ring]
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero, add_im, mul_im, zero_add]; nlinarith [Real.cosh_sq b, Real.sin_sq_add_cos_sq a]
  have hsinh_ge : |b| ≤ |Real.sinh b| := by
    rcases le_or_gt 0 b with hb | hb
    · simpa [abs_of_nonneg hb, abs_of_nonneg (Real.sinh_nonneg_iff.mpr hb)] using
        Real.self_le_sinh_iff.mpr hb
    · simpa [abs_of_neg hb, abs_of_nonpos (Real.sinh_nonpos_iff.mpr hb.le), ← Real.sinh_neg] using
        Real.self_le_sinh_iff.mpr (by linarith : 0 ≤ -b)
  have hsin_lb : (1 / 8 : ℝ) ^ 2 ≤ ‖Complex.sin z‖ ^ 2 := by
    by_cases hb : 1 / 8 ≤ |b|
    · have : (1 / 8 : ℝ) ^ 2 ≤ (Real.sinh b) ^ 2 := by rw [← sq_abs (Real.sinh b)]; nlinarith
      linarith [sq_nonneg (Real.sin a)]
    · push Not at hb; set k : ℤ := round (a / π); set r : ℝ := a - (k : ℝ) * π
      have hr_abs : |r| ≤ π / 2 := by
        have h := abs_sub_round (a / π)
        rw [show r = (a / π - (k : ℝ)) * π by dsimp only [r, k]; field_simp [Real.pi_ne_zero],
          abs_mul, abs_of_pos Real.pi_pos]; nlinarith [Real.pi_pos]
      have htri : ‖z - (k : ℂ) * π‖ ≤ |r| + |b| := by
        rw [show z - (k : ℂ) * π = (r : ℂ) + (b : ℂ) * I by
          rw [hz_eq]; dsimp only [r]; push_cast; ring]
        exact (norm_add_le _ _).trans_eq (by simp [Complex.norm_real, Real.norm_eq_abs])
      have hsin_a : (1 / 8 : ℝ) ≤ |Real.sin a| := by
        rw [show a = r + (k : ℝ) * π by dsimp only [r]; ring, Real.sin_add_int_mul_pi, abs_mul,
          show |((-1 : ℝ) ^ k)| = 1 by simp, one_mul, show |Real.sin r| = Real.sin |r| by
            rcases le_or_gt 0 r with hr | hr
            · rw [abs_of_nonneg hr, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hr
                (by linarith [abs_of_nonneg hr ▸ hr_abs, Real.pi_pos]))]
            · rw [abs_of_neg hr, Real.sin_neg, abs_of_nonpos (by
                have := Real.sin_nonneg_of_nonneg_of_le_pi (x := -r) (by linarith)
                  (by linarith [abs_of_neg hr ▸ hr_abs, Real.pi_pos])
                rw [Real.sin_neg] at this; linarith)]]
        exact ((by field_simp [Real.pi_ne_zero]; ring : (1 / 8 : ℝ) = (2 / π) * (π / 16)).trans_le
          (mul_le_mul_of_nonneg_left (by linarith [hz k, Real.two_le_pi]) (by positivity))).trans
          (Real.mul_le_sin (abs_nonneg r) hr_abs)
      have : (1 / 8 : ℝ) ^ 2 ≤ (Real.sin a) ^ 2 := by rw [← sq_abs (Real.sin a)]; nlinarith
      linarith [sq_nonneg (Real.sinh b)]
  have hsin_ne : Complex.sin z ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hsin_lb; norm_num at hsin_lb
  refine ⟨hsin_ne, ?_⟩
  rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr hsin_ne)]
  have hcos_le : ‖Complex.cos z‖ ^ 2 ≤ 81 * ‖Complex.sin z‖ ^ 2 := by
    nlinarith [Real.sin_sq_add_cos_sq a, sq_nonneg (Real.sin a)]
  nlinarith [norm_nonneg (Complex.cos z), norm_nonneg (Complex.sin z)]

private lemma exists_norm_logDeriv_riemannZeta_left_halfPlane_le :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, z.re ≤ -1 / 2 →
      (∀ n : ℕ, (1 / 4 : ℝ) ≤ ‖z + (n : ℂ)‖) →
      ‖logDeriv riemannZeta z‖ ≤ C * Real.log (‖z‖ + 4) := by
  set C_dir : ℝ := ∑' n : ℕ, (Λ n : ℝ) / (n : ℝ) ^ (3 / 2 : ℝ)
  have hC_dir_nn : 0 ≤ C_dir :=
    tsum_nonneg fun n ↦ div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)
  set C_abs : ℝ := 2 + (5 + π) + 9 * (π / 2) + C_dir
  refine ⟨C_abs / Real.log 2 + 2, by positivity, fun z hz_re hdist ↦ ?_⟩
  have h2pi_pos : (0 : ℝ) < 2 * π := by positivity
  have h2pi_ne : (2 * (π : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)
  set w : ℂ := 1 - z
  have hw_re : (3 / 2 : ℝ) ≤ w.re := by simp only [w, sub_re, one_re]; linarith
  have hw_norm_ge : (3 / 2 : ℝ) ≤ ‖w‖ :=
    hw_re.trans ((le_abs_self w.re).trans (Complex.abs_re_le_norm w))
  have hw_norm_le : ‖w‖ ≤ ‖z‖ + 4 := (norm_sub_le (1 : ℂ) z).trans (by rw [norm_one]; linarith)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog_ge : Real.log 2 ≤ Real.log (‖z‖ + 4) :=
    Real.log_le_log zero_lt_two (by linarith [norm_nonneg z])
  have hlog_2pi : ‖-(Real.log (2 * π) : ℂ)‖ ≤ 2 := by
    rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg
      (by linarith [Real.two_le_pi])), Real.log_le_iff_le_exp h2pi_pos,
      show Real.exp 2 = Real.exp 1 * Real.exp 1 by rw [← Real.exp_add]; norm_num]
    nlinarith [Real.exp_one_gt_d9, Real.pi_lt_d2]
  have hdig_bd : ‖Complex.digamma w‖ ≤ Real.log (‖z‖ + 4) + (5 + π) := by
    have hsect := Complex.norm_digamma_sub_log_le_of_abs_arg_le (s := w)
      (by positivity : (0 : ℝ) < π / 2) (by linarith [Real.pi_pos])
      (by linarith [Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (by linarith : 0 < w.re))])
    rw [Real.cos_pi_div_two, sub_zero, one_pow, div_one] at hsect; norm_num at hsect
    have hsect' : ‖Complex.digamma w - Complex.log w‖ ≤ 5 :=
      hsect.trans ((div_le_iff₀ (by linarith : (0 : ℝ) < ‖w‖)).mpr (by linarith))
    have hlogw : ‖Complex.log w‖ ≤ Real.log ‖w‖ + π :=
      (Complex.norm_le_abs_re_add_abs_im _).trans (by
        rw [Complex.log_re, Complex.log_im, abs_of_nonneg (Real.log_nonneg (by linarith))]
        linarith [abs_le.mpr ⟨(Complex.neg_pi_lt_arg w).le, Complex.arg_le_pi w⟩])
    have hlogw_le := Real.log_le_log (by linarith) hw_norm_le
    linarith [show ‖Complex.digamma w‖ ≤ ‖Complex.digamma w - Complex.log w‖ + ‖Complex.log w‖ by
      simpa only [sub_add_cancel] using norm_add_le (Complex.digamma w - Complex.log w)
        (Complex.log w)]
  have hζ_bd : ‖logDeriv riemannZeta w‖ ≤ C_dir := by
    have hw1 : 1 < w.re := by linarith
    rw [← norm_neg (logDeriv riemannZeta w), ← LSeries_vonMangoldt_eq_neg_logDeriv hw1, LSeries]
    have hsum_w := (LSeriesSummable_vonMangoldt_ofReal hw1).norm
    refine (norm_tsum_le_tsum_norm hsum_w).trans (hsum_w.tsum_le_tsum (fun n ↦ ?_)
      (DirichletCharacter.summable_vonMangoldt_div_rpow (by norm_num)))
    rw [LSeries.norm_term_eq]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [ArithmeticFunction.map_zero]
    · simp only [hn.ne', ↓reduceIte, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      exact div_le_div_of_nonneg_left ArithmeticFunction.vonMangoldt_nonneg (by positivity)
        (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) hw_re)
  have hz_int : ∀ k : ℤ, (1 / 4 : ℝ) ≤ ‖z - (k : ℂ)‖ := fun k ↦ by
    rcases le_or_gt k 0 with hk | hk
    · lift (-k) to ℕ using (by omega) with n hn
      rw [show (k : ℂ) = -(n : ℂ) by exact_mod_cast (by omega : k = -(n : ℤ)), sub_neg_eq_add]
      exact hdist n
    · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hre := Complex.abs_re_le_norm (z - (k : ℂ))
      rw [show (z - (k : ℂ)).re = z.re - (k : ℝ) by simp,
        abs_of_neg (by linarith : z.re - (k : ℝ) < 0)] at hre; linarith
  obtain ⟨hsin_ne, hcot_le⟩ := norm_cos_div_sin_le (z := π * w / 2 - π / 2) fun k ↦ by
    rw [show (π * w / 2 - π / 2) - (k : ℂ) * π =
        -((π : ℂ) / 2) * (z - ((-2 * k : ℤ) : ℂ)) by dsimp only [w]; push_cast; ring,
      norm_mul, norm_neg, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos, Complex.norm_ofNat]
    exact (by ring : π / 8 = (π / 2) * (1 / 4)).trans_le
      (mul_le_mul_of_nonneg_left (hz_int (-2 * k)) (by positivity))
  have hcos_eq : Complex.cos (π * w / 2) = -Complex.sin (π * w / 2 - π / 2) := by
    rw [Complex.sin_sub_pi_div_two]; ring
  have hcos_ne : Complex.cos (π * w / 2) ≠ 0 := by rw [hcos_eq]; exact neg_ne_zero.mpr hsin_ne
  have hwnot : ∀ n : ℕ, w ≠ -(n : ℂ) := fun n h ↦ by
    have := congrArg Complex.re h; simp only [neg_re, natCast_re] at this
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hev : (fun u : ℂ ↦ riemannZeta (1 - u)) =ᶠ[𝓝 w] fun u ↦
      2 * (2 * (π : ℂ)) ^ (-u) * Complex.Gamma u * Complex.cos (π * u / 2) * riemannZeta u := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (1 : ℝ) < w.re by linarith)] with u (hu : 1 < u.re)
    have hu_not : ∀ n : ℕ, u ≠ -(n : ℂ) := fun n h ↦ by
      have := congrArg Complex.re h; simp only [neg_re, natCast_re] at this
      linarith [Nat.cast_nonneg (α := ℝ) n]
    exact riemannZeta_one_sub hu_not (fun h ↦ by
      have := congrArg Complex.re h; rw [one_re] at this; linarith)
  have hsub_hd : HasDerivAt (fun u : ℂ ↦ 1 - u) (-1) w := by
    simpa using (hasDerivAt_id w).const_sub (1 : ℂ)
  have hcos_hd : HasDerivAt (fun u : ℂ ↦ Complex.cos (π * u / 2))
      (-Complex.sin (π * w / 2) * ((π : ℂ) / 2)) w :=
    (((hasDerivAt_id w).const_mul (π : ℂ)).div_const 2 |>.congr_deriv (by ring)).ccos
  have h2pi_hd : HasDerivAt (fun u : ℂ ↦ (2 * (π : ℂ)) ^ (-u))
      ((2 * (π : ℂ)) ^ (-w) * Complex.log (2 * (π : ℂ)) * (-1)) w :=
    (hasDerivAt_id w).neg.const_cpow (Or.inl h2pi_ne)
  have h2pi_pow_ne : (2 * (π : ℂ)) ^ (-w) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero h2pi_ne]; exact Complex.exp_ne_zero _
  have hζ_diff := differentiableAt_riemannZeta (show w ≠ 1 by
    intro h; have := congrArg Complex.re h; rw [one_re] at this; linarith)
  have hG_diff := Complex.differentiableAt_Gamma w hwnot
  have hζz_diff : DifferentiableAt ℂ riemannZeta (1 - w) := differentiableAt_riemannZeta (by
    rw [show 1 - w = z by simp [w]]; intro h; have := congrArg Complex.re h; rw [one_re] at this
    linarith)
  have hfe : -logDeriv riemannZeta z = -(Real.log (2 * π) : ℂ) + Complex.digamma w -
      ((π : ℂ) / 2 * Complex.sin (π * w / 2) / Complex.cos (π * w / 2)) +
      logDeriv riemannZeta w := by
    have hG_ne := Complex.Gamma_ne_zero hwnot
    have hζw_ne := riemannZeta_ne_zero_of_one_le_re (by linarith)
    have hlhs : -logDeriv riemannZeta z = logDeriv (fun u : ℂ ↦ riemannZeta (1 - u)) w := by
      rw [show z = 1 - w by simp [w]]
      change -logDeriv riemannZeta (1 - w) = logDeriv (riemannZeta ∘ fun u : ℂ ↦ 1 - u) w
      rw [logDeriv_comp hζz_diff hsub_hd.differentiableAt, hsub_hd.deriv]; ring
    have hd1 : DifferentiableAt ℂ (fun u : ℂ ↦ 2 * (2 * (π : ℂ)) ^ (-u)) w :=
      (differentiableAt_const 2).mul h2pi_hd.differentiableAt
    have hd2 : DifferentiableAt ℂ (fun u : ℂ ↦ 2 * (2 * (π : ℂ)) ^ (-u) * Complex.Gamma u) w :=
      hd1.mul hG_diff
    have hd3 : DifferentiableAt ℂ (fun u : ℂ ↦
        2 * (2 * (π : ℂ)) ^ (-u) * Complex.Gamma u * Complex.cos (π * u / 2)) w :=
      hd2.mul hcos_hd.differentiableAt
    rw [hlhs, logDeriv_apply, hev.deriv_eq, hev.eq_of_nhds, ← logDeriv_apply,
      logDeriv_fun_mul (f := fun u : ℂ ↦
          2 * (2 * (π : ℂ)) ^ (-u) * Complex.Gamma u * Complex.cos (π * u / 2))
        (g := riemannZeta) w
        (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero h2pi_pow_ne) hG_ne) hcos_ne) hζw_ne
        hd3 hζ_diff,
      logDeriv_fun_mul (f := fun u : ℂ ↦ 2 * (2 * (π : ℂ)) ^ (-u) * Complex.Gamma u)
        (g := fun u : ℂ ↦ Complex.cos (π * u / 2)) w
        (mul_ne_zero (mul_ne_zero two_ne_zero h2pi_pow_ne) hG_ne) hcos_ne
        hd2 hcos_hd.differentiableAt,
      logDeriv_fun_mul (f := fun u : ℂ ↦ 2 * (2 * (π : ℂ)) ^ (-u)) (g := Complex.Gamma) w
        (mul_ne_zero two_ne_zero h2pi_pow_ne) hG_ne hd1 hG_diff,
      logDeriv_const_mul w _ two_ne_zero,
      show logDeriv (fun u : ℂ ↦ (2 * (π : ℂ)) ^ (-u)) w = -(Real.log (2 * π) : ℂ) by
        rw [logDeriv_apply, h2pi_hd.deriv, show (2 * (π : ℂ)) ^ (-w) * Complex.log (2 * (π : ℂ)) *
          -1 = (2 * (π : ℂ)) ^ (-w) * (-Complex.log (2 * (π : ℂ))) by ring,
          mul_div_cancel_left₀ _ h2pi_pow_ne, show (2 * (π : ℂ)) = ((2 * π : ℝ) : ℂ) by
            push_cast; ring, Complex.ofReal_log h2pi_pos.le],
      show logDeriv (fun u : ℂ ↦ Complex.cos (π * u / 2)) w =
          -((π : ℂ) / 2 * Complex.sin (π * w / 2) / Complex.cos (π * w / 2)) by
        rw [logDeriv_apply, hcos_hd.deriv]; ring,
      ← Complex.digamma_def]; ring
  have hT_bd : ‖-((π : ℂ) / 2 * Complex.sin (π * w / 2) / Complex.cos (π * w / 2))‖ ≤
      9 * (π / 2) := by
    rw [norm_neg, mul_div_assoc, norm_mul, show Complex.sin (π * w / 2) =
        Complex.cos (π * w / 2 - π / 2) from (Complex.cos_sub_pi_div_two _).symm,
      hcos_eq, div_neg, norm_neg, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos, Complex.norm_ofNat]; nlinarith [Real.pi_pos]
  rw [← norm_neg (logDeriv riemannZeta z), hfe]
  have htri : ‖-(Real.log (2 * π) : ℂ) + Complex.digamma w -
      ((π : ℂ) / 2 * Complex.sin (π * w / 2) / Complex.cos (π * w / 2)) +
      logDeriv riemannZeta w‖ ≤ ‖-(Real.log (2 * π) : ℂ)‖ + ‖Complex.digamma w‖ +
      ‖-((π : ℂ) / 2 * Complex.sin (π * w / 2) / Complex.cos (π * w / 2))‖ +
      ‖logDeriv riemannZeta w‖ := by
    refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
    rw [sub_eq_add_neg]; exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  have hmul : C_abs ≤ (C_abs / Real.log 2) * Real.log (‖z‖ + 4) :=
    ((mul_one C_abs).symm.trans_le (mul_le_mul_of_nonneg_left ((one_le_div hlog2).mpr hlog_ge)
      (by dsimp only [C_abs]; positivity))).trans_eq (by ring)
  dsimp only [C_abs] at hmul ⊢; linarith [hlog2.le.trans hlog_ge]

private lemma meromorphicAt_riemannZeta (s : ℂ) : MeromorphicAt riemannZeta s := by
  have hgerm : riemannZeta =ᶠ[𝓝[≠] s] fun z ↦ (z - 1)⁻¹ * riemannZeta₁ z := by
    by_cases hs : s = 1
    · subst hs; filter_upwards [self_mem_nhdsWithin] with z hz; exact riemannZeta_eq_inv_sub_mul hz
    · filter_upwards [nhdsWithin_le_nhds (eventually_ne_nhds hs)] with z hz
      exact riemannZeta_eq_inv_sub_mul hz
  exact (((analyticAt_id.sub analyticAt_const).meromorphicAt.inv).mul
    (RiemannZeta.analyticAt_riemannZeta₁ s).meromorphicAt).congr hgerm.symm

private lemma meromorphicAt_explicitIntegrand {x : ℝ} (hx : 0 < x) (s : ℂ) :
    MeromorphicAt (fun z : ℂ ↦ -logDeriv riemannZeta z * (x : ℂ) ^ z / z) s := by
  have hld : MeromorphicAt (logDeriv riemannZeta) s := by
    rw [funext (logDeriv_apply riemannZeta)]
    exact (meromorphicAt_riemannZeta s).deriv.div (meromorphicAt_riemannZeta s)
  exact (hld.neg.mul ((Differentiable.const_cpow (differentiable_id (𝕜 := ℂ))
    (Or.inl (ofReal_ne_zero.mpr hx.ne'))).analyticAt s).meromorphicAt).div
    analyticAt_id.meromorphicAt

private lemma residue_explicitIntegrand_zero {x : ℝ} (hx : 0 < x) :
    TauCeti.Contour.residue (fun z : ℂ ↦ -logDeriv riemannZeta z * (x : ℂ) ^ z / z) 0 =
      -(Real.log (2 * π) : ℂ) := by
  have hres0 : TauCeti.Contour.residue (fun z : ℂ ↦ -logDeriv riemannZeta z * (x : ℂ) ^ z / z) 0 =
      -logDeriv riemannZeta 0 := by
    refine TauCeti.Contour.residue_eq_of_tendsto_sub_mul (meromorphicAt_explicitIntegrand hx 0) ?_
    have hζ0 : riemannZeta 0 ≠ 0 := by rw [riemannZeta_zero]; norm_num
    have hcont : ContinuousAt (fun z : ℂ ↦ -logDeriv riemannZeta z * (x : ℂ) ^ z) 0 :=
      ((AnalyticAt.logDeriv
        (analyticOn_riemannZeta 0 zero_ne_one) hζ0).neg.mul
        ((Differentiable.const_cpow (differentiable_id (𝕜 := ℂ))
          (Or.inl (ofReal_ne_zero.mpr hx.ne'))).analyticAt 0)).continuousAt
    have hlim : Tendsto (fun z : ℂ ↦ -logDeriv riemannZeta z * (x : ℂ) ^ z) (𝓝[≠] 0)
        (𝓝 (-logDeriv riemannZeta 0)) := by
      simpa only [Complex.cpow_zero, mul_one] using
        hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := ({(0 : ℂ)} : Set ℂ)ᶜ))
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ 0); simp only [sub_zero]; field_simp [hz]
  rw [hres0, logDeriv_apply, deriv_riemannZeta_zero, riemannZeta_zero,
    show (2 : ℂ) * (π : ℂ) = ((2 * π : ℝ) : ℂ) by push_cast; ring,
    Complex.ofReal_log (by positivity : (0 : ℝ) ≤ 2 * π)]; ring

private lemma residue_explicitIntegrand_one {x : ℝ} (hx : 0 < x) :
    TauCeti.Contour.residue (fun z : ℂ ↦ -logDeriv riemannZeta z * (x : ℂ) ^ z / z) 1 =
      (x : ℂ) := by
  refine TauCeti.Contour.residue_eq_of_tendsto_sub_mul (meromorphicAt_explicitIntegrand hx 1) ?_
  have hlog1 : AnalyticAt ℂ (logDeriv riemannZeta₁) 1 :=
    AnalyticAt.logDeriv (RiemannZeta.analyticAt_riemannZeta₁ 1)
      (by rw [riemannZeta₁_one]; exact one_ne_zero)
  have hg_cont : ContinuousAt (fun z : ℂ ↦
      (1 - (z - 1) * logDeriv riemannZeta₁ z) * ((x : ℂ) ^ z / z)) 1 :=
    (continuousAt_const.sub ((continuousAt_id.sub continuousAt_const).mul hlog1.continuousAt)).mul
      (((Differentiable.const_cpow (differentiable_id (𝕜 := ℂ))
        (Or.inl (ofReal_ne_zero.mpr hx.ne'))).continuous.continuousAt).div
        continuousAt_id one_ne_zero)
  have hlim : Tendsto (fun z : ℂ ↦ (1 - (z - 1) * logDeriv riemannZeta₁ z) * ((x : ℂ) ^ z / z))
      (𝓝[≠] 1) (𝓝 (x : ℂ)) := by
    simpa only [sub_self, zero_mul, sub_zero, one_mul, Complex.cpow_one, div_one] using
      hg_cont.tendsto.mono_left (nhdsWithin_le_nhds (s := ({(1 : ℂ)} : Set ℂ)ᶜ))
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin,
    riemannZeta₁_ne_zero_of_near_one.filter_mono nhdsWithin_le_nhds] with z (hz1 : z ≠ 1) hζ₁
  have hsub1 : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
  rw [show logDeriv riemannZeta z = -(z - 1)⁻¹ + logDeriv riemannZeta₁ z by
    rw [logDeriv_apply, logDeriv_apply, deriv_riemannZeta_eq_neg_inv_sub_sq_mul_add hz1,
      riemannZeta_eq_inv_sub_mul hz1]; field_simp [hsub1, hζ₁]]; field_simp [hsub1]; ring

private lemma residue_explicitIntegrand_zero_point {x : ℝ} (hx : 0 < x) {ρ : ℂ}
    (hρ0 : ρ ≠ 0) (hρ1 : ρ ≠ 1) :
    TauCeti.Contour.residue (fun z : ℂ ↦ -logDeriv riemannZeta z * (x : ℂ) ^ z / z) ρ =
      -(RiemannZeta.zetaZeroOrder ρ : ℂ) * (x : ℂ) ^ ρ / ρ := by
  refine TauCeti.Contour.residue_eq_of_tendsto_sub_mul (meromorphicAt_explicitIntegrand hx ρ) ?_
  have hord : meromorphicOrderAt riemannZeta ρ =
      ((RiemannZeta.zetaZeroOrder ρ : ℤ) : WithTop ℤ) := by
    have hinv_an : AnalyticAt ℂ (fun z : ℂ ↦ (z - 1)⁻¹) ρ :=
      (analyticAt_id.sub analyticAt_const).inv (sub_ne_zero.mpr hρ1)
    have hgerm : riemannZeta =ᶠ[𝓝[≠] ρ] (fun z : ℂ ↦ (z - 1)⁻¹) * riemannZeta₁ := by
      filter_upwards [nhdsWithin_le_nhds (eventually_ne_nhds hρ1)] with z hz
      exact riemannZeta_eq_inv_sub_mul hz
    rw [meromorphicOrderAt_congr hgerm,
      meromorphicOrderAt_mul hinv_an.meromorphicAt
        (RiemannZeta.analyticAt_riemannZeta₁ ρ).meromorphicAt,
      show meromorphicOrderAt (fun z : ℂ ↦ (z - 1)⁻¹) ρ = 0 by
        rw [hinv_an.meromorphicOrderAt_eq, hinv_an.analyticOrderAt_eq_zero.mpr
          (inv_ne_zero (sub_ne_zero.mpr hρ1))]; rfl,
      zero_add, RiemannZeta.meromorphicOrderAt_riemannZeta₁_eq]
  obtain ⟨g, hg_an, hg_ne, hgerm⟩ :=
    TauCeti.Contour.logDeriv_eventuallyEq_principalPart (meromorphicAt_riemannZeta ρ) hord
  have hf_cont : ContinuousAt (fun z : ℂ ↦ (-((RiemannZeta.zetaZeroOrder ρ : ℂ) +
      (z - ρ) * logDeriv g z)) * ((x : ℂ) ^ z / z)) ρ :=
    ((continuousAt_const.add ((continuousAt_id.sub continuousAt_const).mul
      (AnalyticAt.logDeriv hg_an hg_ne).continuousAt)).neg).mul
      (((Differentiable.const_cpow (differentiable_id (𝕜 := ℂ))
        (Or.inl (ofReal_ne_zero.mpr hx.ne'))).continuous.continuousAt).div continuousAt_id hρ0)
  have hlim : Tendsto (fun z : ℂ ↦ (-((RiemannZeta.zetaZeroOrder ρ : ℂ) +
      (z - ρ) * logDeriv g z)) * ((x : ℂ) ^ z / z)) (𝓝[≠] ρ)
      (𝓝 (-(RiemannZeta.zetaZeroOrder ρ : ℂ) * (x : ℂ) ^ ρ / ρ)) := by
    have h := hf_cont.tendsto.mono_left (nhdsWithin_le_nhds (s := ({ρ} : Set ℂ)ᶜ))
    rwa [show (-((RiemannZeta.zetaZeroOrder ρ : ℂ) + (ρ - ρ) * logDeriv g ρ)) *
        ((x : ℂ) ^ ρ / ρ) = -(RiemannZeta.zetaZeroOrder ρ : ℂ) * (x : ℂ) ^ ρ / ρ by ring] at h
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hgerm] with z (hzρ : z ≠ ρ) hgz
  rw [show logDeriv riemannZeta z = (RiemannZeta.zetaZeroOrder ρ : ℂ) * (z - ρ)⁻¹ + logDeriv g z by
    simpa only [Int.cast_natCast] using hgz]; field_simp [sub_ne_zero.mpr hzρ]

/-! ### Section 3: Trivial-zero residue limit, `M → ∞` contour shift, and horizontal edges -/

private lemma tendsto_sum_negTrivialZero_residue {x : ℝ} (hx : 1 < x) :
    Tendsto (fun M : ℕ ↦ ∑ k ∈ Finset.range M,
        TauCeti.Contour.residue (fun z : ℂ ↦ -logDeriv riemannZeta z * (x : ℂ) ^ z / z)
          (-(2 * ((k + 1 : ℕ) : ℂ))))
      atTop (𝓝 (-(((1 / 2 : ℝ) * Real.log (1 - 1 / x ^ 2)) : ℂ))) := by
  have hx_pos : 0 < x := by linarith
  have hsum := ((Real.hasSum_pow_div_log_of_abs_lt_one (x := (x ^ 2)⁻¹) (by
    rw [abs_of_pos (inv_pos.mpr (sq_pos_of_pos hx_pos))]
    exact inv_lt_one_of_one_lt₀ (by nlinarith))).tendsto_sum_nat).const_mul (1 / 2 : ℝ)
  have hterm : ∀ k : ℕ,
      TauCeti.Contour.residue (fun z : ℂ ↦ -logDeriv riemannZeta z * (x : ℂ) ^ z / z)
        (-(2 * ((k + 1 : ℕ) : ℂ))) =
      ((((1 / 2 : ℝ) * (((x ^ 2)⁻¹) ^ (k + 1) / ((k : ℝ) + 1)) : ℝ) : ℂ)) := fun k ↦ by
    have hs₀ : -(2 * ((k + 1 : ℕ) : ℂ)) ≠ 0 := fun h0 ↦ by
      have := congrArg Complex.re h0; rw [neg_re, mul_re] at this; norm_num at this
      have : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      linarith
    have hs₁ : -(2 * ((k + 1 : ℕ) : ℂ)) ≠ 1 := fun h1 ↦ by
      have := congrArg Complex.re h1; rw [neg_re, mul_re] at this; norm_num at this
      have : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      linarith
    rw [residue_explicitIntegrand_zero_point hx_pos hs₀ hs₁,
      zetaZeroOrder_neg_two_mul_nat_add_one k, Nat.cast_one, neg_one_mul, neg_div_neg_eq,
      show -(2 * ((k + 1 : ℕ) : ℂ)) = -((2 * (k + 1) : ℕ) : ℂ) by push_cast; ring,
      Complex.cpow_neg, Complex.cpow_natCast, pow_mul, ← inv_pow]
    push_cast; field_simp [show (k : ℂ) + 1 ≠ 0 by exact_mod_cast (by positivity : (k : ℝ) + 1 ≠ 0)]
  simp_rw [hterm, ← Complex.ofReal_sum]
  have hlim_real : Tendsto (fun M : ℕ ↦
      ∑ k ∈ Finset.range M, (1 / 2 : ℝ) * (((x ^ 2)⁻¹) ^ (k + 1) / ((k : ℝ) + 1))) atTop
      (𝓝 (-((1 / 2 : ℝ) * Real.log (1 - 1 / x ^ 2)))) := by
    rw [show -((1 / 2 : ℝ) * Real.log (1 - 1 / x ^ 2)) =
        (1 / 2 : ℝ) * (-Real.log (1 - (x ^ 2)⁻¹)) by
      rw [show 1 / x ^ 2 = (x ^ 2)⁻¹ from one_div _]; ring]
    refine hsum.congr fun M ↦ ?_
    rw [Finset.mul_sum]
  exact ((Complex.continuous_ofReal.tendsto _).comp hlim_real).trans
    (le_of_eq (congrArg 𝓝 (by push_cast; rfl)))

private lemma rect_contour_shift_explicitIntegrand {x c₀ T' : ℝ}
    (hx : 1 < x) (hc₀ : 1 < c₀) (hT'_pos : 0 < T')
    (hno_zero : ∀ ρ : ℂ, riemannZeta ρ = 0 → |ρ.im| ≠ T') (M : ℕ) :
    let F : ℂ → ℂ := fun s ↦ -logDeriv riemannZeta s * (x : ℂ) ^ s / s
    let a : ℝ := -(2 * (M : ℝ) + 1 / 2)
    ((2 * π : ℝ) : ℂ)⁻¹ *
        (∫ t in (-T')..T', (-logDeriv riemannZeta ((c₀ : ℂ) + (t : ℂ) * I)) *
          TauCeti.perronIntegrand x c₀ t) =
      ((x : ℂ) - (Real.log (2 * π) : ℂ) +
          ∑ k ∈ Finset.range M, TauCeti.Contour.residue F (-(2 * ((k + 1 : ℕ) : ℂ))) -
          ∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 T',
            (RiemannZeta.zetaZeroOrder ρ : ℂ) * (x : ℂ) ^ ρ / ρ) +
      (2 * (π : ℂ) * I)⁻¹ *
        ((∫ σ in a..c₀, F ((σ : ℂ) + (T' : ℂ) * I)) -
         (∫ σ in a..c₀, F ((σ : ℂ) + ((-T' : ℝ) : ℂ) * I)) +
         I * ∫ y in (-T')..T', F ((a : ℂ) + (y : ℂ) * I)) := by
  classical
  have hx_pos : 0 < x := by linarith
  set F : ℂ → ℂ := fun s ↦ -logDeriv riemannZeta s * (x : ℂ) ^ s / s
  set a : ℝ := -(2 * (M : ℝ) + 1 / 2)
  have ha_lt : a < 0 := by dsimp only [a]; linarith [Nat.cast_nonneg (α := ℝ) M]
  set z_bl : ℂ := (a : ℂ) - (T' : ℂ) * I; set w_tr : ℂ := (c₀ : ℂ) + (T' : ℂ) * I
  obtain ⟨hz_re, hz_im, hw_re, hw_im⟩ :
      z_bl.re = a ∧ z_bl.im = -T' ∧ w_tr.re = c₀ ∧ w_tr.im = T' := by simp [z_bl, w_tr]
  set U : Set ℂ := Set.Ioo (-(2 * (M : ℝ) + 1)) (c₀ + 1) ×ℂ Set.Ioo (-(T' + 1)) (T' + 1)
  have hRect_sub : Complex.Rectangle z_bl w_tr ⊆ U := fun s hs ↦ by
    rw [Complex.Rectangle, Complex.mem_reProdIm, Set.uIcc_of_le (by rw [hz_re, hw_re]; linarith),
      Set.uIcc_of_le (by rw [hz_im, hw_im]; linarith)] at hs
    exact ⟨⟨by dsimp only [a] at hz_re; linarith [hs.1.1, hz_re],
      by linarith [hs.1.2, hw_re]⟩, ⟨by linarith [hs.2.1, hz_im], by linarith [hs.2.2, hw_im]⟩⟩
  set S_triv : Finset ℂ := (Finset.range M).image (fun k : ℕ ↦ -(2 * ((k + 1 : ℕ) : ℂ)))
  set S_fixed : Finset ℂ := insert 0 (insert 1 S_triv)
  set S_nontriv : Finset ℂ := RiemannZeta.zetaZerosInBox 0 (T' + 1)
  set S_all : Finset ℂ := S_fixed ∪ S_nontriv
  have htriv_box : ∀ s ∈ S_triv, a < s.re ∧ s.re ≤ -2 ∧ s.im = 0 := fun s hs ↦ by
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hs
    have hkM : (k : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast Finset.mem_range.mp hk
    have hre : (-(2 * ((k + 1 : ℕ) : ℂ))).re = -(2 * ((k : ℝ) + 1)) := by
      rw [neg_re, mul_re]; norm_num
    have him : (-(2 * ((k + 1 : ℕ) : ℂ))).im = 0 := by rw [neg_im, mul_im]; norm_num
    exact ⟨by dsimp only [a]; linarith, by linarith [Nat.cast_nonneg (α := ℝ) k], him⟩
  have hdisj : Disjoint S_fixed S_nontriv := Finset.disjoint_left.mpr fun s hs_fix hs_nt ↦ by
    obtain ⟨hgt0, _⟩ := RiemannZeta.re_mem_Ioo_of_mem_zetaZerosInBox le_rfl hs_nt
    rcases Finset.mem_insert.mp hs_fix with rfl | hs_fix'
    · rw [zero_re] at hgt0; linarith
    · rcases Finset.mem_insert.mp hs_fix' with rfl | hs_triv
      · exact riemannZeta_one_ne_zero (RiemannZeta.mem_zetaZerosInBox.mp hs_nt).1
      · linarith [(htriv_box s hs_triv).2.1]
  have h0_not : (0 : ℂ) ∉ insert (1 : ℂ) S_triv := fun h0 ↦ by
    rcases Finset.mem_insert.mp h0 with h01 | htr
    · exact zero_ne_one h01
    · have := (htriv_box 0 htr).2.1; rw [zero_re] at this; linarith
  have h1_not : (1 : ℂ) ∉ S_triv := fun h1 ↦ by
    have := (htriv_box 1 h1).2.1; rw [one_re] at this; linarith
  have hF_diff : DifferentiableOn ℂ F (U \ (S_all : Set ℂ)) := fun s ⟨hsU, hsS⟩ ↦ by
    rw [Complex.mem_reProdIm, Set.mem_Ioo, Set.mem_Ioo] at hsU
    have hs0 : s ≠ 0 := fun h ↦ hsS <| Finset.mem_coe.mpr <| Finset.mem_union_left _ <|
      by rw [h]; exact Finset.mem_insert_self _ _
    have hs1 : s ≠ 1 := fun h ↦ hsS <| Finset.mem_coe.mpr <| Finset.mem_union_left _ <|
      by rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    have hζs : riemannZeta s ≠ 0 := fun h0 ↦ hsS <| Finset.mem_coe.mpr <| by
      by_cases hre0 : s.re ≤ 0
      · obtain ⟨k, rfl⟩ := (riemannZeta_eq_zero_iff_of_re_nonpos hre0).mp h0
        have hre_lo := hsU.1.1
        rw [neg_re, mul_re] at hre_lo; norm_num at hre_lo
        exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr
            (Nat.cast_lt.mp (by linarith : (k : ℝ) < (M : ℝ))), rfl⟩)))
      · push Not at hre0
        exact Finset.mem_union_right _ (RiemannZeta.mem_zetaZerosInBox.mpr ⟨h0, hre0.le,
          by by_contra hgt; push Not at hgt; exact riemannZeta_ne_zero_of_one_le_re hgt.le h0,
          abs_le.mpr ⟨hsU.2.1.le, hsU.2.2.le⟩⟩)
    exact (((AnalyticAt.logDeriv
      (analyticOn_riemannZeta s hs1) hζs).differentiableAt.neg.mul
      ((Differentiable.const_cpow (differentiable_id (𝕜 := ℂ))
        (Or.inl (ofReal_ne_zero.mpr hx_pos.ne'))) s)).div
      differentiableAt_id hs0).differentiableWithinAt
  have hfront_off : ∀ s ∈ frontier (Complex.Rectangle z_bl w_tr), s ∉ (S_all : Set ℂ) := by
    intro s hs hmem
    rw [Complex.frontier_rectangle z_bl w_tr, hz_re, hw_re, hz_im, hw_im,
      Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith)] at hs
    simp only [Set.mem_union, Complex.mem_reProdIm, Set.mem_insert_iff, Set.mem_singleton_iff,
      Set.mem_Icc] at hs
    rcases Finset.mem_union.mp (Finset.mem_coe.mp hmem) with hfix | hnt
    · rcases Finset.mem_insert.mp hfix with rfl | hfix'
      · rcases hs with ⟨_, him | him⟩ | ⟨hre | hre, _⟩ <;> linarith [zero_re, zero_im]
      · rcases Finset.mem_insert.mp hfix' with rfl | htriv
        · rcases hs with ⟨_, him | him⟩ | ⟨hre | hre, _⟩ <;> linarith [one_re, one_im]
        · obtain ⟨_, _, _⟩ := htriv_box s htriv
          rcases hs with ⟨_, him | him⟩ | ⟨hre | hre, _⟩ <;> linarith
    · have hζ := (RiemannZeta.mem_zetaZerosInBox.mp hnt).1
      obtain ⟨_, _⟩ := RiemannZeta.re_mem_Ioo_of_mem_zetaZerosInBox le_rfl hnt
      rcases hs with ⟨_, him | him⟩ | ⟨hre | hre, _⟩
      · exact hno_zero s hζ (by rw [him, abs_neg, abs_of_pos hT'_pos])
      · exact hno_zero s hζ (by rw [him, abs_of_pos hT'_pos])
      · linarith
      · linarith
  have hres := TauCeti.Contour.classicalResidueTheorem_nullHomologous
    (isOpen_Ioo.reProdIm isOpen_Ioo) hF_diff (fun s _ _ ↦ meromorphicAt_explicitIntegrand hx_pos s)
    (Complex.isPiecewiseC1On_rectBoundary z_bl w_tr) (fun t _ ↦ hRect_sub
      (Complex.rectBoundary_mem_rectangle t)) (by simp)
    (fun t _ ↦ hfront_off _ (Complex.rectBoundary_mem_frontier t))
    (TauCeti.Contour.isNullHomologous_rectBoundary hRect_sub)
  set R_rhs : ℂ := (x : ℂ) - (Real.log (2 * π) : ℂ) +
      ∑ k ∈ Finset.range M, TauCeti.Contour.residue F (-(2 * ((k + 1 : ℕ) : ℂ))) -
      ∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 T', (RiemannZeta.zetaZeroOrder ρ : ℂ) * (x : ℂ) ^ ρ / ρ
  have hsum_res : ∑ s ∈ S_all,
      TauCeti.Contour.windingNumber (Complex.rectBoundary z_bl w_tr) 0 4 s *
        TauCeti.Contour.residue F s = R_rhs := by
    rw [Finset.sum_union hdisj, Finset.sum_insert h0_not, Finset.sum_insert h1_not,
      TauCeti.Contour.windingNumber_rectBoundary_eq_one (by
        rw [Complex.mem_reProdIm, hz_re, hw_re, hz_im, hw_im]
        exact ⟨⟨ha_lt, by simp; linarith⟩, ⟨by simp; linarith, by simp; linarith⟩⟩),
      TauCeti.Contour.windingNumber_rectBoundary_eq_one (by
        rw [Complex.mem_reProdIm, hz_re, hw_re, hz_im, hw_im]
        exact ⟨⟨by simp; linarith, by simp; linarith⟩, ⟨by simp; linarith, by simp; linarith⟩⟩),
      one_mul, one_mul, residue_explicitIntegrand_zero hx_pos, residue_explicitIntegrand_one hx_pos]
    have htriv_sum : ∑ s ∈ S_triv,
        TauCeti.Contour.windingNumber (Complex.rectBoundary z_bl w_tr) 0 4 s *
          TauCeti.Contour.residue F s =
        ∑ k ∈ Finset.range M, TauCeti.Contour.residue F (-(2 * ((k + 1 : ℕ) : ℂ))) := by
      rw [Finset.sum_congr rfl fun s hs ↦ by
        obtain ⟨h1, _, h3⟩ := htriv_box s hs
        rw [TauCeti.Contour.windingNumber_rectBoundary_eq_one (by
          rw [Complex.mem_reProdIm, hz_re, hw_re, hz_im, hw_im, h3]
          exact ⟨⟨h1, by linarith⟩, ⟨by linarith, by linarith⟩⟩), one_mul]]
      exact Finset.sum_image fun a _ b _ hab ↦ nat_eq_of_neg_two_mul_add_two_eq hab
    have hsub_box : RiemannZeta.zetaZerosInBox 0 T' ⊆ S_nontriv := fun ρ hρ ↦ by
      obtain ⟨hζ, hlo, hhi, him⟩ := RiemannZeta.mem_zetaZerosInBox.mp hρ
      exact RiemannZeta.mem_zetaZerosInBox.mpr ⟨hζ, hlo, hhi, by linarith⟩
    have hsum_zeros : ∑ ρ ∈ S_nontriv,
        TauCeti.Contour.windingNumber (Complex.rectBoundary z_bl w_tr) 0 4 ρ *
          TauCeti.Contour.residue F ρ =
        -(∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 T',
          (RiemannZeta.zetaZeroOrder ρ : ℂ) * (x : ℂ) ^ ρ / ρ) := by
      rw [← Finset.sum_subset hsub_box, ← Finset.sum_neg_distrib]
      · refine Finset.sum_congr rfl fun ρ hρ ↦ ?_
        obtain ⟨hζ, _, _, him⟩ := RiemannZeta.mem_zetaZerosInBox.mp hρ
        obtain ⟨hgt0, hlt1⟩ := RiemannZeta.re_mem_Ioo_of_mem_zetaZerosInBox le_rfl hρ
        rw [TauCeti.Contour.windingNumber_rectBoundary_eq_one (by
          rw [Complex.mem_reProdIm, hz_re, hw_re, hz_im, hw_im]
          exact ⟨⟨by linarith, by linarith⟩, abs_lt.mp (lt_of_le_of_ne him (hno_zero ρ hζ))⟩),
          one_mul, residue_explicitIntegrand_zero_point hx_pos
            (fun h ↦ by rw [h, zero_re] at hgt0; linarith)
            (fun h ↦ by rw [h, one_re] at hlt1; linarith)]; ring
      · intro ρ hρ hnot
        obtain ⟨hζ, hlo, hhi, _⟩ := RiemannZeta.mem_zetaZerosInBox.mp hρ
        have him_gt : T' < |ρ.im| := by
          by_contra hle; push Not at hle
          exact hnot (RiemannZeta.mem_zetaZerosInBox.mpr ⟨hζ, hlo, hhi, hle⟩)
        rw [TauCeti.Contour.windingNumber_rectBoundary_eq_zero fun hmem ↦ by
          rw [Complex.Rectangle, Complex.mem_reProdIm, hz_re, hw_re, hz_im, hw_im,
            Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith)] at hmem
          linarith [abs_le.mpr hmem.2], zero_mul]
    rw [htriv_sum, hsum_zeros]; dsimp only [R_rhs]; ring
  have hrect_int := Complex.integral_rectBoundary (hF_diff.continuousOn.mono fun s hs ↦
    ⟨hRect_sub ((Complex.isClosed_rectangle z_bl w_tr).frontier_subset hs), hfront_off s hs⟩)
  rw [hz_re, hw_re, hz_im, hw_im] at hrect_int; rw [hrect_int, hsum_res] at hres; dsimp only
  rw [intervalIntegral.integral_congr (g := fun y : ℝ ↦ F ((c₀ : ℂ) + (y : ℂ) * I)) fun t _ ↦ by
    simp only [F, TauCeti.perronIntegrand_def, mul_div_assoc]]
  have h2piI_ne : (2 * (π : ℂ) * I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  have hres' : (∫ σ in a..c₀, F ((σ : ℂ) + ((-T' : ℝ) : ℂ) * I)) - (∫ σ in a..c₀,
      F ((σ : ℂ) + (T' : ℂ) * I)) + I * (∫ y in (-T')..T', F ((c₀ : ℂ) + (y : ℂ) * I)) -
      I * (∫ y in (-T')..T', F ((a : ℂ) + (y : ℂ) * I)) = 2 * (π : ℂ) * I * R_rhs := by
    simpa only [smul_eq_mul, ofReal_neg] using hres
  have hmul := congrArg (fun u ↦ (2 * (π : ℂ) * I)⁻¹ * u) (show
      I * (∫ y in (-T')..T', F ((c₀ : ℂ) + (y : ℂ) * I)) = 2 * (π : ℂ) * I * R_rhs +
        ((∫ σ in a..c₀, F ((σ : ℂ) + (T' : ℂ) * I)) - (∫ σ in a..c₀,
          F ((σ : ℂ) + ((-T' : ℝ) : ℂ) * I)) + I * ∫ y in (-T')..T', F ((a : ℂ) + (y : ℂ) * I))
      by linear_combination hres')
  rw [show (2 * (π : ℂ) * I)⁻¹ * (I * ∫ y in (-T')..T', F ((c₀ : ℂ) + (y : ℂ) * I)) =
      ((2 * π : ℝ) : ℂ)⁻¹ * ∫ y in (-T')..T', F ((c₀ : ℂ) + (y : ℂ) * I) by
    push_cast; field_simp [Real.pi_ne_zero, Complex.I_ne_zero],
    mul_add, ← mul_assoc, inv_mul_cancel₀ h2piI_ne, one_mul] at hmul; exact hmul

private lemma tendsto_left_vertical_integral_zero {x T' : ℝ} (hx : 1 < x) (hT'_pos : 0 < T') :
    Tendsto (fun M : ℕ ↦ ∫ y in (-T')..T',
        (-logDeriv riemannZeta (((-(2 * (M : ℝ) + 1 / 2) : ℝ) : ℂ) + (y : ℂ) * I) *
          (x : ℂ) ^ (((-(2 * (M : ℝ) + 1 / 2) : ℝ) : ℂ) + (y : ℂ) * I) /
          (((-(2 * (M : ℝ) + 1 / 2) : ℝ) : ℂ) + (y : ℂ) * I))) atTop (𝓝 0) := by
  set F : ℂ → ℂ := fun s ↦ -logDeriv riemannZeta s * (x : ℂ) ^ s / s
  obtain ⟨C_lhs, hC_lhs, hlhs⟩ := exists_norm_logDeriv_riemannZeta_left_halfPlane_le
  have hx_pos : 0 < x := by linarith
  have hbd : ∀ M : ℕ, 1 ≤ M →
      ‖∫ y in (-T')..T', F (((-(2 * (M : ℝ) + 1 / 2) : ℝ) : ℂ) + (y : ℂ) * I)‖ ≤
        (2 * T' * C_lhs) * ((T' + 5) + 2 * (M : ℝ)) * x ^ (-(2 * (M : ℝ))) := fun M hM1 ↦ by
    set a : ℝ := -(2 * (M : ℝ) + 1 / 2)
    have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
    have hpt : ∀ y ∈ Set.uIoc (-T') T', ‖F ((a : ℂ) + (y : ℂ) * I)‖ ≤
        C_lhs * ((T' + 5) + 2 * (M : ℝ)) * x ^ (-(2 * (M : ℝ))) := fun y hy ↦ by
      rw [Set.uIoc_of_le (by linarith)] at hy
      set z : ℂ := (a : ℂ) + (y : ℂ) * I
      have hz_re : z.re = a := by simp [z]
      have hdist : ∀ n : ℕ, (1 / 4 : ℝ) ≤ ‖z + (n : ℂ)‖ := fun n ↦ by
        have hre := Complex.abs_re_le_norm (z + (n : ℂ))
        rw [show (z + (n : ℂ)).re = (n : ℝ) - 2 * (M : ℝ) - 1 / 2 by simp [z, a]; ring] at hre
        by_cases hle : n ≤ 2 * M
        · have : (n : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast hle
          rw [abs_of_neg (by linarith)] at hre; linarith
        · have : 2 * (M : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 * M + 1 ≤ n)
          rw [abs_of_pos (by linarith)] at hre; linarith
      have hnorm_z_le : ‖z‖ + 4 ≤ (T' + 5) + 2 * (M : ℝ) := by
        have htri : ‖z‖ ≤ |a| + |y| := by
          simpa [z] using Complex.norm_le_abs_re_add_abs_im z
        have ha_abs : |a| = 2 * (M : ℝ) + 1 / 2 := by
          dsimp only [a]; rw [abs_neg, abs_of_pos (by positivity)]
        linarith [abs_le.mpr ⟨hy.1.le, hy.2⟩]
      have hpow_le : ‖(x : ℂ) ^ z‖ ≤ x ^ (-(2 * (M : ℝ))) := (Complex.norm_cpow_eq_rpow_re_of_pos
        hx_pos _).symm ▸ hz_re ▸ Real.rpow_le_rpow_of_exponent_le (by linarith)
        (by dsimp only [a]; linarith)
      have hden_ge : (1 : ℝ) ≤ ‖z‖ := by
        have hre := Complex.abs_re_le_norm z
        rw [hz_re, abs_of_neg (by dsimp only [a]; linarith)] at hre; dsimp only [a] at hre; linarith
      dsimp only [F]; rw [norm_div, norm_mul, norm_neg]
      have hz_re_le : z.re ≤ -1 / 2 := by rw [hz_re]; dsimp only [a]; linarith
      exact (div_le_div₀ (by positivity) (mul_le_mul ((hlhs z hz_re_le hdist).trans
        (mul_le_mul_of_nonneg_left ((Real.log_le_self (by positivity)).trans hnorm_z_le)
        hC_lhs.le)) hpow_le (norm_nonneg _) (by positivity)) zero_lt_one hden_ge).trans_eq
        (div_one _)
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    rw [sub_neg_eq_add, show T' + T' = 2 * T' by ring, abs_of_pos (by linarith : 0 < 2 * T')] at h1
    exact h1.trans_eq (by ring)
  set r : ℝ := (x ^ (2 : ℕ))⁻¹
  have hr_pos : 0 < r := by dsimp only [r]; positivity
  have hr_lt1 : r < 1 := by dsimp only [r]; exact inv_lt_one_of_one_lt₀ (by nlinarith)
  refine squeeze_zero_norm' (by filter_upwards [eventually_ge_atTop 1] with M hM; exact hbd M hM) ?_
  simp_rw [show ∀ M : ℕ, x ^ (-(2 * (M : ℝ))) = r ^ M from fun M ↦ by
    rw [Real.rpow_neg hx_pos.le, show 2 * (M : ℝ) = ((2 * M : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast, pow_mul, inv_pow]]
  have hcomb := ((tendsto_const_nhds (x := (2 * T' * C_lhs) * (T' + 5))).mul
    (tendsto_pow_atTop_nhds_zero_of_lt_one hr_pos.le hr_lt1)).add ((tendsto_const_nhds
    (x := (2 * T' * C_lhs) * 2)).mul (by simpa using
    tendsto_pow_const_mul_const_pow_of_lt_one 1 hr_pos.le hr_lt1))
  simp only [mul_zero, add_zero] at hcomb; exact hcomb.congr fun M ↦ by ring

private lemma integral_rpow_exp_line {r : ℝ} (hr : 0 < r) (hr1 : r ≠ 1) (a b : ℝ) :
    ∫ σ in a..b, r ^ σ = (r ^ b - r ^ a) / Real.log r := by
  have hlog : Real.log r ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hr hr1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun σ : ℝ ↦ r ^ σ / Real.log r)
    (f' := fun σ : ℝ ↦ r ^ σ) (fun σ _ ↦ (((hasDerivAt_id σ).const_rpow hr).div_const
      (Real.log r)).congr_deriv (by dsimp; field_simp [hlog]))
    ((Continuous.rpow continuous_const continuous_id fun _ ↦ Or.inl hr.ne').intervalIntegrable a b),
    sub_div]

private lemma integral_neg_mul_rpow_le {c : ℝ} (hc : 1 < c) (a : ℝ) (ha : a ≤ -1 / 2) :
    ∫ σ in a..(-1 / 2 : ℝ), (-σ) * c ^ σ ≤ (Real.log c / 2 + 1) / (Real.log c) ^ 2 := by
  have hc_pos : 0 < c := by linarith
  have hlogc : 0 < Real.log c := Real.log_pos hc
  have hcont : Continuous fun σ : ℝ ↦ c ^ σ :=
    Continuous.rpow continuous_const continuous_id fun _ ↦ Or.inl hc_pos.ne'
  set F_anti : ℝ → ℝ := fun σ ↦ ((-σ) * Real.log c + 1) * c ^ σ / (Real.log c) ^ 2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F_anti) (f' := fun σ : ℝ ↦ (-σ) * c ^ σ)
    (a := a) (b := -1 / 2) (fun σ _ ↦ by
      have hd1 : HasDerivAt (fun u : ℝ ↦ (-u) * Real.log c + 1) (-Real.log c) σ := by
        simpa using ((hasDerivAt_id σ).neg.mul_const (Real.log c)).add_const 1
      have hd2 : HasDerivAt (fun u : ℝ ↦ c ^ u) (c ^ σ * Real.log c) σ := by
        simpa [mul_comm] using (hasDerivAt_id σ).const_rpow hc_pos
      exact ((hd1.mul hd2).div_const ((Real.log c) ^ 2)).congr_deriv
        (by field_simp [hlogc.ne']; ring))
    ((continuous_id.neg.mul hcont).intervalIntegrable _ _)]
  have hFa_nn : 0 ≤ F_anti a := by
    dsimp only [F_anti]; exact div_nonneg (mul_nonneg (add_nonneg (mul_nonneg (by linarith)
      hlogc.le) zero_le_one) (Real.rpow_nonneg hc_pos.le a)) (sq_nonneg _)
  have hF_top : F_anti (-1 / 2) ≤ (Real.log c / 2 + 1) / (Real.log c) ^ 2 := by
    dsimp only [F_anti]
    rw [show -(-1 / 2 : ℝ) * Real.log c + 1 = Real.log c / 2 + 1 by ring]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (by linarith)
      (Real.rpow_le_one_of_one_le_of_nonpos hc.le (by norm_num : (-1 / 2 : ℝ) ≤ 0))) (by positivity)
  linarith

private lemma norm_horizontal_explicitIntegrand_all_T_le {c x T y C_hor C_lhs : ℝ}
    (hc : 1 < c) (hcx : c ≤ x) (hT : 2 ≤ T) (hy_lo : T ≤ |y|) (hy_hi : |y| ≤ T + 1)
    (hno_y : ∀ ρ : ℂ, riemannZeta ρ = 0 → ρ.im ≠ y) (hC_hor : 0 < C_hor) (hC_lhs : 0 < C_lhs)
    (hhor_bd : ∀ σ : ℝ, (-1 / 2 : ℝ) ≤ σ → σ ≤ 3 →
      ‖logDeriv riemannZeta ((σ : ℂ) + (y : ℂ) * I)‖ ≤ C_hor * (Real.log T) ^ 2)
    (hlhs_bd : ∀ z : ℂ, z.re ≤ -1 / 2 → (∀ n : ℕ, (1 / 4 : ℝ) ≤ ‖z + (n : ℂ)‖) →
      ‖logDeriv riemannZeta z‖ ≤ C_lhs * Real.log (‖z‖ + 4)) (M : ℕ) :
    let c₀ : ℝ := if 2 ≤ x then 1 + 1 / Real.log x else 2
    ‖∫ σ in (-(2 * (M : ℝ) + 1 / 2))..c₀,
        -logDeriv riemannZeta ((σ : ℂ) + (y : ℂ) * I) *
          (x : ℂ) ^ ((σ : ℂ) + (y : ℂ) * I) / ((σ : ℂ) + (y : ℂ) * I)‖ ≤
      (C_hor * max (Real.exp 1 / Real.log 2) (2 / Real.log c) +
        C_lhs * (3 / (Real.log c * Real.log 2) +
          (Real.log c / 2 + 1) / ((Real.log c) ^ 2 * (Real.log 2) ^ 2))) *
        (x / T * (Real.log (x * T)) ^ 2) := by
  have hx_pos : 0 < x := by linarith
  have hc_pos : 0 < c := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogc : 0 < Real.log c := Real.log_pos hc
  have hlogx : 0 < Real.log x := hlogc.trans_le (Real.log_le_log hc_pos hcx)
  set c₀ : ℝ := if 2 ≤ x then 1 + 1 / Real.log x else 2
  set a : ℝ := -(2 * (M : ℝ) + 1 / 2)
  set F : ℂ → ℂ := fun s ↦ -logDeriv riemannZeta s * (x : ℂ) ^ s / s
  have ha_le : a ≤ -1 / 2 := by dsimp only [a]; linarith [Nat.cast_nonneg (α := ℝ) M]
  have hc₀_ge : (-1 / 2 : ℝ) ≤ c₀ := by
    dsimp only [c₀]; split_ifs <;> linarith [div_pos one_pos hlogx]
  have hc₀_le3 : c₀ ≤ 3 := by
    dsimp only [c₀]; split_ifs with hx2
    · have : (1 / 2 : ℝ) < Real.log 2 := by
        rw [Real.lt_log_iff_exp_lt zero_lt_two]
        have : (Real.exp (1 / 2 : ℝ)) ^ 2 < 4 := by
          rw [← Real.exp_nat_mul]; norm_num; linarith [Real.exp_one_lt_d9]
        nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      have hinv : 1 / Real.log x ≤ 2 := (one_div_le_one_div_of_le hlog2
        (Real.log_le_log zero_lt_two hx2)).trans ((div_le_iff₀ hlog2).mpr (by linarith))
      linarith
    · norm_num
  have hcont_line : Continuous fun σ : ℝ ↦ F ((σ : ℂ) + (y : ℂ) * I) := by
    refine continuous_iff_continuousAt.mpr fun σ ↦ ?_
    set z : ℂ := (σ : ℂ) + (y : ℂ) * I
    have hzim0 : z.im ≠ 0 := by simpa [z] using fun h ↦ by rw [h, abs_zero] at hy_lo; linarith
    exact ContinuousAt.comp (g := F) (f := fun u : ℝ ↦ (u : ℂ) + (y : ℂ) * I)
      (((AnalyticAt.logDeriv (analyticOn_riemannZeta z
        fun h ↦ hzim0 (by rw [h, one_im])) (fun h0 ↦ hno_y z h0 (by simp [z]))).continuousAt.neg.mul
        ((Differentiable.const_cpow (differentiable_id (𝕜 := ℂ))
          (Or.inl (ofReal_ne_zero.mpr hx_pos.ne'))).continuous.continuousAt)).div
        continuousAt_id (fun h ↦ hzim0 (by rw [h, zero_im])))
      ((Complex.continuous_ofReal.add continuous_const).continuousAt (x := σ))
  dsimp only; change ‖∫ σ in a..c₀, F ((σ : ℂ) + (y : ℂ) * I)‖ ≤ _
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont_line.intervalIntegrable a (-1 / 2)) (hcont_line.intervalIntegrable (-1 / 2) c₀)]
  have hlogxT_ge : Real.log 2 ≤ Real.log (x * T) := Real.log_le_log zero_lt_two (by nlinarith)
  have hlogT5_le : Real.log (T + 5) ≤ 3 * Real.log (x * T) := by
    have hT3 : T + 5 ≤ (x * T) ^ (3 : ℕ) := by
      have h1 : T + 5 ≤ 4 * T := by linarith
      have : 4 ≤ T ^ (2 : ℕ) := by nlinarith
      have h2 : 4 * T ≤ T ^ (3 : ℕ) := by rw [show T ^ (3 : ℕ) = T ^ (2 : ℕ) * T by ring]; nlinarith
      exact h1.trans (h2.trans (pow_le_pow_left₀ (by linarith) (by nlinarith) 3))
    exact (Real.log_le_log (by linarith) hT3).trans_eq (by rw [Real.log_pow]; push_cast; ring)
  have hcont_x : Continuous fun σ : ℝ ↦ x ^ σ :=
    Continuous.rpow continuous_const continuous_id fun _ ↦ Or.inl hx_pos.ne'
  have hcont_c : Continuous fun σ : ℝ ↦ c ^ σ :=
    Continuous.rpow continuous_const continuous_id fun _ ↦ Or.inl hc_pos.ne'
  have hpart_right : ‖∫ σ in (-1 / 2 : ℝ)..c₀, F ((σ : ℂ) + (y : ℂ) * I)‖ ≤
      (C_hor * max (Real.exp 1 / Real.log 2) (2 / Real.log c)) *
        (x / T * (Real.log (x * T)) ^ 2) := by
    have hle_int : ‖∫ σ in (-1 / 2 : ℝ)..c₀, F ((σ : ℂ) + (y : ℂ) * I)‖ ≤
        ∫ σ in (-1 / 2 : ℝ)..c₀, (C_hor * (Real.log (x * T)) ^ 2 / T) * x ^ σ := by
      refine intervalIntegral.norm_integral_le_of_norm_le hc₀_ge ?_
        ((continuous_const.mul hcont_x).intervalIntegrable _ _)
      filter_upwards with σ hσ
      have hsq : (Real.log T) ^ 2 ≤ (Real.log (x * T)) ^ 2 := pow_le_pow_left₀
        (Real.log_nonneg (by linarith)) (Real.log_le_log (by linarith) (by nlinarith)) 2
      have hpow : ‖(x : ℂ) ^ ((σ : ℂ) + (y : ℂ) * I)‖ = x ^ σ := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hx_pos]; simp
      dsimp only [F]; rw [norm_div, norm_mul, norm_neg, hpow]
      exact (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right
        ((hhor_bd σ hσ.1.le (hσ.2.trans hc₀_le3)).trans (mul_le_mul_of_nonneg_left hsq hC_hor.le))
        (by positivity)) (by linarith)
        (hy_lo.trans (by simpa using Complex.abs_im_le_norm ((σ : ℂ) + (y : ℂ) * I)))).trans_eq
        (by ring)
    rw [intervalIntegral.integral_const_mul,
      integral_rpow_exp_line hx_pos (by linarith) (-1 / 2) c₀] at hle_int
    have hrpow_bound : (x ^ c₀ - x ^ (-1 / 2 : ℝ)) / Real.log x ≤
        max (Real.exp 1 / Real.log 2) (2 / Real.log c) * x := by
      refine (div_le_div_of_nonneg_right (sub_le_self _ (by positivity)) hlogx.le).trans ?_
      dsimp only [c₀]; split_ifs with hx2
      · rw [Real.rpow_add hx_pos, Real.rpow_one, Real.rpow_def_of_pos hx_pos,
          mul_one_div_cancel hlogx.ne']
        exact ((div_le_div_of_nonneg_left (by positivity) hlog2
          (Real.log_le_log zero_lt_two hx2)).trans_eq (by ring)).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) hx_pos.le)
      · push Not at hx2; rw [Real.rpow_two]
        have hsq_le : x ^ 2 ≤ 2 * x := by nlinarith
        exact ((div_le_div₀ (by positivity) hsq_le hlogc
          (Real.log_le_log hc_pos hcx)).trans_eq (by ring)).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) hx_pos.le)
    exact hle_int.trans ((mul_le_mul_of_nonneg_left hrpow_bound (by positivity)).trans_eq (by ring))
  have hpart_left : ‖∫ σ in a..(-1 / 2 : ℝ), F ((σ : ℂ) + (y : ℂ) * I)‖ ≤
      C_lhs * (3 / (Real.log c * Real.log 2) +
        (Real.log c / 2 + 1) / ((Real.log c) ^ 2 * (Real.log 2) ^ 2)) *
        (x / T * (Real.log (x * T)) ^ 2) := by
    have hcont_g1 : Continuous fun u : ℝ ↦ 3 * Real.log (x * T) * c ^ u :=
      continuous_const.mul hcont_c
    have hcont_g2 : Continuous fun u : ℝ ↦ (-u) * c ^ u := continuous_id.neg.mul hcont_c
    have hle_int : ‖∫ σ in a..(-1 / 2 : ℝ), F ((σ : ℂ) + (y : ℂ) * I)‖ ≤
        ∫ σ in a..(-1 / 2 : ℝ), (C_lhs / T) * (3 * Real.log (x * T) * c ^ σ + (-σ) * c ^ σ) := by
      refine intervalIntegral.norm_integral_le_of_norm_le ha_le ?_
        ((continuous_const.mul (hcont_g1.add hcont_g2)).intervalIntegrable _ _)
      filter_upwards with σ hσ
      set z : ℂ := (σ : ℂ) + (y : ℂ) * I
      have hz_re : z.re = σ := by simp [z]
      have hz_im : z.im = y := by simp [z]
      have hdist : ∀ n : ℕ, (1 / 4 : ℝ) ≤ ‖z + (n : ℂ)‖ := fun n ↦ by
        have him := Complex.abs_im_le_norm (z + (n : ℂ))
        rw [show (z + (n : ℂ)).im = y by simp [z]] at him; linarith
      have hσ_neg : σ < 0 := by linarith [hσ.2]
      have hnorm_z_le : ‖z‖ + 4 ≤ (T + 5) + (-σ) := by
        have htri := (Complex.norm_le_abs_re_add_abs_im z).trans_eq (by rw [hz_re, hz_im])
        rw [abs_of_neg hσ_neg] at htri; linarith [hy_hi]
      have hlog_z : Real.log (‖z‖ + 4) ≤ 3 * Real.log (x * T) + (-σ) := by
        have hmul_le : ‖z‖ + 4 ≤ (T + 5) * (1 + (-σ)) := by
          have : (-σ) ≤ (T + 5) * (-σ) := le_mul_of_one_le_left (by linarith) (by linarith)
          linarith
        have hlog_1s := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + (-σ))
        exact (Real.log_le_log (by positivity) hmul_le).trans
          ((Real.log_mul (by positivity) (by linarith)).trans_le (by linarith))
      have hpow_le : ‖(x : ℂ) ^ z‖ ≤ c ^ σ := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hx_pos, hz_re, show σ = -(-σ) by ring,
          Real.rpow_neg hx_pos.le, Real.rpow_neg hc_pos.le]
        exact inv_anti₀ (by positivity) (Real.rpow_le_rpow hc_pos.le hcx (by linarith))
      have hfac_nn : 0 ≤ C_lhs * (3 * Real.log (x * T) + (-σ)) :=
        mul_nonneg hC_lhs.le (by linarith [hlog2.le.trans hlogxT_ge])
      dsimp only [F]; rw [norm_div, norm_mul, norm_neg]
      exact (div_le_div₀ (mul_nonneg hfac_nn (Real.rpow_nonneg hc_pos.le σ))
        (mul_le_mul ((hlhs_bd z (by rw [hz_re]; exact hσ.2) hdist).trans
          (mul_le_mul_of_nonneg_left hlog_z hC_lhs.le)) hpow_le (norm_nonneg _) hfac_nn)
        (by linarith) (hy_lo.trans (by simpa [z] using Complex.abs_im_le_norm z))).trans_eq
        (by ring)
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (hcont_g1.intervalIntegrable a (-1 / 2))
        (hcont_g2.intervalIntegrable a (-1 / 2)), intervalIntegral.integral_const_mul,
      integral_rpow_exp_line hc_pos hc.ne' a (-1 / 2)] at hle_int
    have hint1 : (c ^ (-1 / 2 : ℝ) - c ^ a) / Real.log c ≤ 1 / Real.log c := by
      have h1 : c ^ (-1 / 2 : ℝ) - c ^ a ≤ 1 := by
        have := Real.rpow_le_one_of_one_le_of_nonpos hc.le (by norm_num : (-1 / 2 : ℝ) ≤ 0)
        linarith [Real.rpow_pos_of_pos hc_pos a]
      exact div_le_div_of_nonneg_right h1 hlogc.le
    set LxT : ℝ := Real.log (x * T)
    have hL_sq : LxT ≤ LxT ^ 2 / Real.log 2 := (le_mul_of_one_le_right (hlog2.le.trans hlogxT_ge)
      ((one_le_div hlog2).mpr hlogxT_ge)).trans_eq (by ring)
    have h1_sq : (1 : ℝ) ≤ LxT ^ 2 / (Real.log 2) ^ 2 := by
      rw [one_le_div (sq_pos_of_pos hlog2)]; exact sq_le_sq' (by linarith) hlogxT_ge
    have hterm1 : 3 * LxT * ((c ^ (-1 / 2 : ℝ) - c ^ a) / Real.log c) ≤
        3 / (Real.log c * Real.log 2) * LxT ^ 2 :=
      (mul_le_mul (mul_le_mul_of_nonneg_left hL_sq zero_le_three) hint1 (div_nonneg
        (sub_nonneg.mpr (Real.rpow_le_rpow_of_exponent_le hc.le ha_le)) hlogc.le)
        (by positivity)).trans_eq (by ring)
    have hterm2 : ∫ σ in a..(-1 / 2 : ℝ), (-σ) * c ^ σ ≤
        (Real.log c / 2 + 1) / ((Real.log c) ^ 2 * (Real.log 2) ^ 2) * LxT ^ 2 :=
      ((integral_neg_mul_rpow_le hc a ha_le).trans (le_mul_of_one_le_right
        (by positivity) h1_sq)).trans_eq (by ring)
    have hsum_int : 3 * LxT * ((c ^ (-1 / 2 : ℝ) - c ^ a) / Real.log c) +
          ∫ σ in a..(-1 / 2 : ℝ), (-σ) * c ^ σ ≤
        (3 / (Real.log c * Real.log 2) +
          (Real.log c / 2 + 1) / ((Real.log c) ^ 2 * (Real.log 2) ^ 2)) * (x * LxT ^ 2) := by
      have h1 : 3 * LxT * ((c ^ (-1 / 2 : ℝ) - c ^ a) / Real.log c) +
            ∫ σ in a..(-1 / 2 : ℝ), (-σ) * c ^ σ ≤
          (3 / (Real.log c * Real.log 2) +
            (Real.log c / 2 + 1) / ((Real.log c) ^ 2 * (Real.log 2) ^ 2)) * LxT ^ 2 :=
        (add_le_add hterm1 hterm2).trans_eq (by ring)
      exact h1.trans (mul_le_mul_of_nonneg_left
        ((one_mul _).symm.trans_le (mul_le_mul_of_nonneg_right (by linarith : (1 : ℝ) ≤ x)
          (sq_nonneg LxT))) (by positivity))
    exact hle_int.trans ((mul_le_mul_of_nonneg_left hsum_int (by positivity)).trans_eq (by ring))
  exact (norm_add_le _ _).trans ((add_le_add hpart_left hpart_right).trans_eq (by ring))

private lemma norm_zero_sum_sdiff_all_T_le {c x T T' C_cnt : ℝ}
    (hc : 1 < c) (hcx : c ≤ x) (hT : 2 ≤ T) (hT'hi : T' ≤ T + 1) (hC_cnt : 0 < C_cnt)
    (hcnt : ∀ u : ℝ, 0 ≤ u →
      ((RiemannZeta.zetaZeroCount 0 (u + 1) - RiemannZeta.zetaZeroCount 0 u : ℕ) : ℝ) ≤
        C_cnt * Real.log (u + 2)) :
    ‖∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 T' \ RiemannZeta.zetaZerosInBox 0 T,
        (RiemannZeta.zetaZeroOrder ρ : ℂ) * (x : ℂ) ^ ρ / ρ‖ ≤
      (2 * C_cnt / Real.log 2) * (x / T * (Real.log (x * T)) ^ 2) := by
  classical
  have hx_pos : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogxT_ge : Real.log 2 ≤ Real.log (x * T) := Real.log_le_log zero_lt_two (by nlinarith)
  have hlogT2_le : Real.log (T + 2) ≤ 2 * Real.log (x * T) := by
    have hT2 : T + 2 ≤ (x * T) ^ (2 : ℕ) := by
      have : 2 * T ≤ T ^ (2 : ℕ) := by nlinarith
      exact (by linarith : T + 2 ≤ 2 * T).trans (this.trans (pow_le_pow_left₀ (by linarith)
        (by nlinarith) 2))
    exact (Real.log_le_log (by linarith) hT2).trans_eq (by rw [Real.log_pow]; push_cast; ring)
  set S_diff : Finset ℂ := RiemannZeta.zetaZerosInBox 0 T' \ RiemannZeta.zetaZerosInBox 0 T
  have hsub1 : RiemannZeta.zetaZerosInBox 0 T ⊆ RiemannZeta.zetaZerosInBox 0 (T + 1) := fun ρ hρ ↦
    by obtain ⟨hζ, hlo, hhi, him⟩ := RiemannZeta.mem_zetaZerosInBox.mp hρ
       exact RiemannZeta.mem_zetaZerosInBox.mpr ⟨hζ, hlo, hhi, by linarith⟩
  have hsub_diff : S_diff ⊆ RiemannZeta.zetaZerosInBox 0 (T + 1) \ RiemannZeta.zetaZerosInBox 0 T :=
    fun ρ hρ ↦ by obtain ⟨hT', hnotT⟩ := Finset.mem_sdiff.mp hρ
                  obtain ⟨hζ, hlo, hhi, him⟩ := RiemannZeta.mem_zetaZerosInBox.mp hT'
                  exact Finset.mem_sdiff.mpr ⟨RiemannZeta.mem_zetaZerosInBox.mpr
                    ⟨hζ, hlo, hhi, by linarith⟩, hnotT⟩
  have hdiff_nat : ∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 (T + 1) \ RiemannZeta.zetaZerosInBox 0 T,
      RiemannZeta.zetaZeroOrder ρ =
      RiemannZeta.zetaZeroCount 0 (T + 1) - RiemannZeta.zetaZeroCount 0 T := by
    rw [RiemannZeta.zetaZeroCount_def, RiemannZeta.zetaZeroCount_def]
    have hadd := Finset.sum_sdiff (f := RiemannZeta.zetaZeroOrder) hsub1; omega
  have hcnt_sum : ((∑ ρ ∈ S_diff, RiemannZeta.zetaZeroOrder ρ : ℕ) : ℝ) ≤
      2 * C_cnt * Real.log (x * T) :=
    ((by exact_mod_cast (Finset.sum_le_sum_of_subset hsub_diff).trans_eq hdiff_nat :
      ((∑ ρ ∈ S_diff, RiemannZeta.zetaZeroOrder ρ : ℕ) : ℝ) ≤
        ((RiemannZeta.zetaZeroCount 0 (T + 1) - RiemannZeta.zetaZeroCount 0 T : ℕ) : ℝ)).trans
      (hcnt T (by linarith))).trans ((mul_le_mul_of_nonneg_left hlogT2_le hC_cnt.le).trans_eq
        (by ring))
  have hlog_sq : Real.log (x * T) ≤ (Real.log (x * T)) ^ 2 / Real.log 2 :=
    (le_mul_of_one_le_right (hlog2.le.trans hlogxT_ge)
      ((one_le_div hlog2).mpr hlogxT_ge)).trans_eq (by ring)
  calc ‖∑ ρ ∈ S_diff, (RiemannZeta.zetaZeroOrder ρ : ℂ) * (x : ℂ) ^ ρ / ρ‖
      ≤ ∑ ρ ∈ S_diff, (RiemannZeta.zetaZeroOrder ρ : ℝ) * (x / T) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun ρ hρ ↦ by
          obtain ⟨hT', hnotT⟩ := Finset.mem_sdiff.mp hρ
          obtain ⟨hζ, hlo, hhi, _⟩ := RiemannZeta.mem_zetaZerosInBox.mp hT'
          have him_gt : T < |ρ.im| := by
            by_contra hle; push Not at hle
            exact hnotT (RiemannZeta.mem_zetaZerosInBox.mpr ⟨hζ, hlo, hhi, hle⟩)
          have hpow : ‖(x : ℂ) ^ ρ‖ ≤ x := (Complex.norm_cpow_eq_rpow_re_of_pos hx_pos _).symm ▸
            (Real.rpow_le_rpow_of_exponent_le hx1 hhi).trans_eq (Real.rpow_one x)
          rw [norm_div, norm_mul, Complex.norm_natCast, mul_div_assoc]
          exact mul_le_mul_of_nonneg_left (div_le_div₀ hx_pos.le hpow (by linarith : 0 < T)
            (him_gt.le.trans (Complex.abs_im_le_norm ρ))) (Nat.cast_nonneg _))
    _ = ((∑ ρ ∈ S_diff, RiemannZeta.zetaZeroOrder ρ : ℕ) : ℝ) * (x / T) := by
        rw [← Finset.sum_mul]; push_cast; rfl
    _ ≤ (2 * C_cnt * ((Real.log (x * T)) ^ 2 / Real.log 2)) * (x / T) := by
        gcongr; exact hcnt_sum.trans (mul_le_mul_of_nonneg_left hlog_sq (by positivity))
    _ = (2 * C_cnt / Real.log 2) * (x / T * (Real.log (x * T)) ^ 2) := by ring

private lemma exists_contour_shift_explicit_formula_all_T {c : ℝ} (hc : 1 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ x T : ℝ, c ≤ x → 2 ≤ T →
      ∃ T' : ℝ, T ≤ T' ∧ T' ≤ T + 1 ∧
        let c₀ : ℝ := if 2 ≤ x then 1 + 1 / Real.log x else 2
        ‖((2 * π : ℝ) : ℂ)⁻¹ *
            (∫ t in (-T')..T', (-logDeriv riemannZeta ((c₀ : ℂ) + (t : ℂ) * I)) *
              TauCeti.perronIntegrand x c₀ t) -
          ((x : ℂ) - ∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 T,
              (RiemannZeta.zetaZeroOrder ρ : ℂ) * (x : ℂ) ^ ρ / ρ -
            (Real.log (2 * π) : ℂ) -
            (((1 / 2 : ℝ) * Real.log (1 - 1 / x ^ 2)) : ℂ))‖ ≤
          C * (x / T * (Real.log (x * T)) ^ 2) := by
  classical
  obtain ⟨C_hor, hC_hor, hhor⟩ := RiemannZeta.exists_good_height_and_logDeriv_bound
  obtain ⟨C_lhs, hC_lhs, hlhs⟩ := exists_norm_logDeriv_riemannZeta_left_halfPlane_le
  obtain ⟨C_cnt, hC_cnt, hcnt⟩ := RiemannZeta.exists_zetaZeroCount_unit_strip_le
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogc : 0 < Real.log c := Real.log_pos hc
  set C_edge : ℝ := C_hor * max (Real.exp 1 / Real.log 2) (2 / Real.log c) +
    C_lhs * (3 / (Real.log c * Real.log 2) +
      (Real.log c / 2 + 1) / ((Real.log c) ^ 2 * (Real.log 2) ^ 2))
  set C_tot : ℝ := (2 * C_edge) / (2 * π) + 2 * C_cnt / Real.log 2
  refine ⟨C_tot, by positivity, fun x T hcx hT ↦ ?_⟩
  have hx1 : 1 < x := hc.trans_le hcx
  have hlogx : 0 < Real.log x := hlogc.trans_le (Real.log_le_log (by linarith) hcx)
  set c₀ : ℝ := if 2 ≤ x then 1 + 1 / Real.log x else 2
  have hc₀_gt1 : 1 < c₀ := by dsimp only [c₀]; split_ifs <;> linarith [div_pos one_pos hlogx]
  obtain ⟨T', hT'lo, hT'hi, hno_zero, hhor_bd⟩ := hhor T hT
  have hT'_pos : 0 < T' := by linarith
  refine ⟨T', hT'lo, hT'hi, ?_⟩
  set F : ℂ → ℂ := fun s ↦ -logDeriv riemannZeta s * (x : ℂ) ^ s / s
  set I_per : ℂ := ((2 * π : ℝ) : ℂ)⁻¹ * (∫ t in (-T')..T',
    (-logDeriv riemannZeta ((c₀ : ℂ) + (t : ℂ) * I)) * TauCeti.perronIntegrand x c₀ t)
  set Z_T : ℂ := ∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 T,
    (RiemannZeta.zetaZeroOrder ρ : ℂ) * (x : ℂ) ^ ρ / ρ
  set Z_main : ℂ := (x : ℂ) - Z_T - (Real.log (2 * π) : ℂ) -
    (((1 / 2 : ℝ) * Real.log (1 - 1 / x ^ 2)) : ℂ)
  dsimp only; change ‖I_per - Z_main‖ ≤ C_tot * (x / T * (Real.log (x * T)) ^ 2)
  have hsplit_Z : ∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 T',
        (RiemannZeta.zetaZeroOrder ρ : ℂ) * (x : ℂ) ^ ρ / ρ =
      Z_T + ∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 T' \ RiemannZeta.zetaZerosInBox 0 T,
        (RiemannZeta.zetaZeroOrder ρ : ℂ) * (x : ℂ) ^ ρ / ρ :=
    (Finset.sum_sdiff (fun ρ hρ ↦ by
      obtain ⟨hζ, hlo, hhi, him⟩ := RiemannZeta.mem_zetaZerosInBox.mp hρ
      exact RiemannZeta.mem_zetaZerosInBox.mpr ⟨hζ, hlo, hhi, him.trans hT'lo⟩)).symm.trans
      (add_comm _ _)
  have hshift_bd := norm_zero_sum_sdiff_all_T_le hc hcx hT hT'hi hC_cnt hcnt
  set R_triv : ℕ → ℂ := fun M ↦
    ∑ k ∈ Finset.range M, TauCeti.Contour.residue F (-(2 * ((k + 1 : ℕ) : ℂ)))
  set I_left : ℕ → ℂ := fun M ↦
    ∫ y in (-T')..T', F (((-(2 * (M : ℝ) + 1 / 2) : ℝ) : ℂ) + (y : ℂ) * I)
  set E_seq : ℕ → ℂ := fun M ↦ I_per - ((x : ℂ) - (Real.log (2 * π) : ℂ) + R_triv M - Z_T) -
    (2 * (π : ℂ) * I)⁻¹ * (I * I_left M)
  have hE_lim : Tendsto E_seq atTop (𝓝 (I_per - Z_main)) :=
    (((tendsto_const_nhds (x := I_per)).sub ((((tendsto_const_nhds (x := (x : ℂ) -
      (Real.log (2 * π) : ℂ))).add (tendsto_sum_negTrivialZero_residue hx1)).sub
      (tendsto_const_nhds (x := Z_T))))).sub ((tendsto_const_nhds (x :=
      (2 * (π : ℂ) * I)⁻¹)).mul ((tendsto_const_nhds (x := (I : ℂ))).mul
      (tendsto_left_vertical_integral_zero hx1 hT'_pos)))).trans
      (le_of_eq (congrArg 𝓝 (by dsimp only [Z_main]; ring)))
  refine le_of_tendsto hE_lim.norm (Eventually.of_forall fun M ↦ ?_)
  have hrect := rect_contour_shift_explicitIntegrand hx1 hc₀_gt1 hT'_pos hno_zero M
  set a : ℝ := -(2 * (M : ℝ) + 1 / 2)
  set I_top : ℂ := ∫ σ in a..c₀, F ((σ : ℂ) + (T' : ℂ) * I)
  set I_bot : ℂ := ∫ σ in a..c₀, F ((σ : ℂ) + ((-T' : ℝ) : ℂ) * I)
  have hI_top := norm_horizontal_explicitIntegrand_all_T_le hc hcx hT (by rwa [abs_of_pos hT'_pos])
    (by rwa [abs_of_pos hT'_pos]) (fun ρ hζ hEq ↦ hno_zero ρ hζ (by rw [hEq, abs_of_pos hT'_pos]))
    hC_hor hC_lhs (fun σ h1 h2 ↦ (hhor_bd σ h1 h2).1) hlhs M
  have hI_bot : ‖I_bot‖ ≤ C_edge * (x / T * (Real.log (x * T)) ^ 2) :=
    norm_horizontal_explicitIntegrand_all_T_le hc hcx hT (by rwa [abs_neg, abs_of_pos hT'_pos])
      (by rwa [abs_neg, abs_of_pos hT'_pos]) (fun ρ hζ hEq ↦ hno_zero ρ hζ (by
        rw [hEq, abs_neg, abs_of_pos hT'_pos])) hC_hor hC_lhs (fun σ h1 h2 ↦ by
        rw [show (σ : ℂ) + ((-T' : ℝ) : ℂ) * I = (σ : ℂ) - (T' : ℂ) * I by push_cast; ring]
        exact (hhor_bd σ h1 h2).2) hlhs M
  have h2pi_edge : ‖(2 * (π : ℂ) * I)⁻¹ * (I_top - I_bot)‖ ≤
      ((2 * C_edge) / (2 * π)) * (x / T * (Real.log (x * T)) ^ 2) := by
    rw [norm_mul, norm_inv, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I, mul_one]
    exact (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add hI_top hI_bot))
      (by positivity)).trans_eq (by ring)
  rw [show E_seq M = (2 * (π : ℂ) * I)⁻¹ * (I_top - I_bot) -
      ∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 T' \ RiemannZeta.zetaZerosInBox 0 T,
        (RiemannZeta.zetaZeroOrder ρ : ℂ) * (x : ℂ) ^ ρ / ρ by
      dsimp only [E_seq, I_per, R_triv, I_left, I_top, I_bot, a]
      linear_combination hrect - hsplit_Z]
  exact (norm_sub_le _ _).trans ((add_le_add h2pi_edge hshift_bd).trans_eq (by ring))

/-! ### Section 4: Main truncated explicit formulas and concrete witness -/

/-- **Full truncated explicit formula for `Chebyshev.psiZero`** (Montgomery--Vaughan Theorem 12.5)
for all `x ≥ c > 1` and `T ≥ 2`. -/
theorem exists_psiZero_truncated_explicit_formula {c : ℝ} (hc : 1 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ x T : ℝ, c ≤ x → 2 ≤ T →
      ‖(psiZero x : ℂ) - (x : ℂ) + ∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 T,
          (RiemannZeta.zetaZeroOrder ρ : ℂ) * (x : ℂ) ^ ρ / ρ + (Real.log (2 * Real.pi) : ℂ) +
        (((1 / 2 : ℝ) * Real.log (1 - 1 / x ^ 2)) : ℂ)‖ ≤
        C * (Real.log x * min 1 (x / (T * Real.distOtherPrimePow x)) +
          x / T * (Real.log (x * T)) ^ 2) := by
  obtain ⟨C_per, hC_per, hper⟩ := exists_perron_vonMangoldt_all_x_error_le hc
  obtain ⟨C_sh, hC_sh, hsh⟩ := exists_contour_shift_explicit_formula_all_T hc
  refine ⟨4 * C_per + C_sh, by positivity, fun x T hcx hT ↦ ?_⟩
  obtain ⟨T', hT'lo, hT'hi, hsh_bd⟩ := hsh x T hcx hT
  have hper_bd := hper x T' hcx (hT.trans hT'lo)
  have hx_pos : 0 < x := by linarith
  have hlogx_nn : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hd_pos : 0 < Real.distOtherPrimePow x := Real.distOtherPrimePow_pos x
  have hmin_le : Real.log x * min 1 (x / (T' * Real.distOtherPrimePow x)) ≤
      Real.log x * min 1 (x / (T * Real.distOtherPrimePow x)) :=
    mul_le_mul_of_nonneg_left (min_le_min_left 1 (div_le_div_of_nonneg_left hx_pos.le
      (by positivity) (mul_le_mul_of_nonneg_right hT'lo hd_pos.le))) hlogx_nn
  have htail_le : x / T' * (Real.log (x * T')) ^ 2 ≤ 4 * (x / T * (Real.log (x * T)) ^ 2) := by
    have hT'_pos : 0 < T' := by linarith
    have hlog_T' : Real.log (x * T') ≤ 2 * Real.log (x * T) := by
      have hle : x * T' ≤ (x * T) ^ (2 : ℕ) := by
        have : 2 ≤ x * T := by nlinarith
        rw [sq]; nlinarith
      exact (Real.log_le_log (by positivity) hle).trans_eq (by rw [Real.log_pow]; push_cast; ring)
    have hsq : (Real.log (x * T')) ^ 2 ≤ 4 * (Real.log (x * T)) ^ 2 := by
      have : 0 ≤ Real.log (x * T') := Real.log_nonneg (by nlinarith)
      nlinarith
    exact (mul_le_mul (div_le_div_of_nonneg_left hx_pos.le (by linarith) hT'lo) hsq
      (by positivity) (by positivity)).trans_eq (by ring)
  set c₀ : ℝ := if 2 ≤ x then 1 + 1 / Real.log x else 2
  set I_per : ℂ := ((2 * π : ℝ) : ℂ)⁻¹ * (∫ t in (-T')..T',
    (-logDeriv riemannZeta ((c₀ : ℂ) + (t : ℂ) * I)) * TauCeti.perronIntegrand x c₀ t)
  set Z_main : ℂ := (x : ℂ) - ∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 T,
      (RiemannZeta.zetaZeroOrder ρ : ℂ) * (x : ℂ) ^ ρ / ρ -
    (Real.log (2 * π) : ℂ) - (((1 / 2 : ℝ) * Real.log (1 - 1 / x ^ 2)) : ℂ)
  have htri : ‖(psiZero x : ℂ) - Z_main‖ ≤ ‖I_per - (psiZero x : ℂ)‖ + ‖I_per - Z_main‖ := by
    rw [norm_sub_rev I_per (psiZero x : ℂ)]
    exact (norm_add_le ((psiZero x : ℂ) - I_per) (I_per - Z_main)).trans_eq'
      (congrArg norm (by ring))
  set A : ℝ := Real.log x * min 1 (x / (T * Real.distOtherPrimePow x))
  set B : ℝ := x / T * (Real.log (x * T)) ^ 2
  have hA_nn : 0 ≤ A := mul_nonneg hlogx_nn (le_min zero_le_one (by positivity))
  have hper_AB : ‖I_per - (psiZero x : ℂ)‖ ≤ 4 * C_per * (A + B) := by
    have h1 : Real.log x * min 1 (x / (T' * Real.distOtherPrimePow x)) +
        x / T' * (Real.log (x * T')) ^ 2 ≤ 4 * (A + B) := by dsimp only [A, B]; linarith
    exact hper_bd.trans ((mul_le_mul_of_nonneg_left h1 hC_per.le).trans_eq (by ring))
  have hsh_AB : ‖I_per - Z_main‖ ≤ C_sh * (A + B) :=
    hsh_bd.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hA_nn) hC_sh.le)
  have hfinal : ‖(psiZero x : ℂ) - Z_main‖ ≤ (4 * C_per + C_sh) * (A + B) :=
    htri.trans ((add_le_add hper_AB hsh_AB).trans_eq (by ring))
  simpa only [Z_main, sub_sub, add_assoc] using hfinal.trans_eq' (congrArg norm (by
    dsimp only [Z_main]; ring))

/-- **Real-valued truncated explicit formula for `Chebyshev.psiZero`**: real-part corollary of
`Chebyshev.exists_psiZero_truncated_explicit_formula` for all `x ≥ c > 1` and `T ≥ 2`. -/
theorem exists_abs_psiZero_explicit_formula_le {c : ℝ} (hc : 1 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ x T : ℝ, c ≤ x → 2 ≤ T →
      |psiZero x - x + (∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 T,
          (RiemannZeta.zetaZeroOrder ρ : ℂ) * (x : ℂ) ^ ρ / ρ).re +
        Real.log (2 * Real.pi) + (1 / 2 : ℝ) * Real.log (1 - 1 / x ^ 2)| ≤
        C * (Real.log x * min 1 (x / (T * Real.distOtherPrimePow x)) +
          x / T * (Real.log (x * T)) ^ 2) := by
  obtain ⟨C, hC, hbound⟩ := exists_psiZero_truncated_explicit_formula hc
  refine ⟨C, hC, fun x T hcx hT ↦ ?_⟩
  have hre := (Complex.abs_re_le_norm _).trans (hbound x T hcx hT)
  simpa only [add_re, sub_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero] using hre

/-- **Real-valued truncated explicit formula for `Chebyshev.psi`** for all `x ≥ c > 1` and `T ≥ 2`
via `Chebyshev.abs_psi_sub_psiZero_le`. -/
theorem exists_abs_psi_explicit_formula_le {c : ℝ} (hc : 1 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ x T : ℝ, c ≤ x → 2 ≤ T →
      |Chebyshev.psi x - x + (∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 T,
          (RiemannZeta.zetaZeroOrder ρ : ℂ) * (x : ℂ) ^ ρ / ρ).re +
        Real.log (2 * Real.pi) + (1 / 2 : ℝ) * Real.log (1 - 1 / x ^ 2)| ≤
        C * (Real.log x + x / T * (Real.log (x * T)) ^ 2) := by
  obtain ⟨C, hC, hbound⟩ := exists_abs_psiZero_explicit_formula_le hc
  refine ⟨C + 1, by positivity, fun x T hcx hT ↦ ?_⟩
  have hx_pos : 0 < x := by linarith
  have hT_pos : 0 < T := by linarith
  have hdiff := abs_psi_sub_psiZero_le (by linarith : 1 ≤ x)
  have hlogx_nn : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have htail_nn : 0 ≤ x / T * (Real.log (x * T)) ^ 2 := by positivity
  have hmin_le : Real.log x * min 1 (x / (T * Real.distOtherPrimePow x)) ≤ Real.log x :=
    (mul_le_mul_of_nonneg_left (min_le_left _ _) hlogx_nn).trans_eq (mul_one _)
  have htri : |Chebyshev.psi x - x + (∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 T,
      (RiemannZeta.zetaZeroOrder ρ : ℂ) * (x : ℂ) ^ ρ / ρ).re + Real.log (2 * Real.pi) +
      (1 / 2 : ℝ) * Real.log (1 - 1 / x ^ 2)| ≤ |Chebyshev.psi x - psiZero x| +
      |psiZero x - x + (∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 T,
        (RiemannZeta.zetaZeroOrder ρ : ℂ) * (x : ℂ) ^ ρ / ρ).re + Real.log (2 * Real.pi) +
        (1 / 2 : ℝ) * Real.log (1 - 1 / x ^ 2)| := by
    rw [show Chebyshev.psi x - x + (∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 T,
          (RiemannZeta.zetaZeroOrder ρ : ℂ) * (x : ℂ) ^ ρ / ρ).re + Real.log (2 * Real.pi) +
          (1 / 2 : ℝ) * Real.log (1 - 1 / x ^ 2) = (Chebyshev.psi x - psiZero x) +
          (psiZero x - x + (∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 T,
            (RiemannZeta.zetaZeroOrder ρ : ℂ) * (x : ℂ) ^ ρ / ρ).re + Real.log (2 * Real.pi) +
            (1 / 2 : ℝ) * Real.log (1 - 1 / x ^ 2)) by ring]
    exact abs_add_le _ _
  calc |Chebyshev.psi x - x + (∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 T,
        (RiemannZeta.zetaZeroOrder ρ : ℂ) * (x : ℂ) ^ ρ / ρ).re + Real.log (2 * Real.pi) +
        (1 / 2 : ℝ) * Real.log (1 - 1 / x ^ 2)|
      ≤ Real.log x / 2 + C * (Real.log x * min 1 (x / (T * Real.distOtherPrimePow x)) +
          x / T * (Real.log (x * T)) ^ 2) := htri.trans (add_le_add hdiff (hbound x T hcx hT))
    _ ≤ Real.log x + C * (Real.log x + x / T * (Real.log (x * T)) ^ 2) := by gcongr; linarith
    _ ≤ (C + 1) * (Real.log x + x / T * (Real.log (x * T)) ^ 2) := by nlinarith

/-- Concrete non-degeneracy witness for `Chebyshev.exists_psiZero_truncated_explicit_formula` at
`c = 2`, `x = 5 / 2`, and `T = 2`. -/
theorem psiZero_explicit_formula_witness :
    ∃ C : ℝ, 0 < C ∧
      ‖(psiZero (5 / 2) : ℂ) - ((5 / 2 : ℝ) : ℂ) + ∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 2,
          (RiemannZeta.zetaZeroOrder ρ : ℂ) * ((5 / 2 : ℝ) : ℂ) ^ ρ / ρ +
        (Real.log (2 * Real.pi) : ℂ) + (((1 / 2 : ℝ) * Real.log (1 - 1 / (5 / 2 : ℝ) ^ 2)) : ℂ)‖ ≤
        C * (Real.log (5 / 2) * min 1 ((5 / 2 : ℝ) / (2 * Real.distOtherPrimePow (5 / 2))) +
          (5 / 2 : ℝ) / 2 * (Real.log ((5 / 2 : ℝ) * 2)) ^ 2) ∧
      |Real.log 2 - 5 / 2 + Real.log (2 * Real.pi) + (1 / 2 : ℝ) * Real.log (21 / 25)| ≤
        C * (Real.log (5 / 2) + (5 / 4 : ℝ) * (Real.log 5) ^ 2) := by
  obtain ⟨C, hC, hbound⟩ := exists_psiZero_truncated_explicit_formula (by norm_num : (1 : ℝ) < 2)
  have hspec := hbound (5 / 2) 2 (by norm_num) (by norm_num)
  have hbox : RiemannZeta.zetaZerosInBox 0 2 = ∅ := RiemannZeta.zetaZeroCount_eq_zero_iff.mp
    (RiemannZeta.zetaZeroCount_eq_zero_of_le_twenty_seven_halves le_rfl (by norm_num))
  refine ⟨C, hC, hspec, ?_⟩
  have hre := (Complex.abs_re_le_norm _).trans hspec
  rw [psiZero_five_halves, Real.distOtherPrimePow_five_halves, hbox] at hre
  simpa only [Finset.sum_empty, add_zero, add_re, sub_re, mul_re, ofReal_re, ofReal_im, mul_zero,
    sub_zero, show min (1 : ℝ) ((5 / 2 : ℝ) / (2 * (1 / 2 : ℝ))) = 1 by norm_num, mul_one,
    show (1 : ℝ) - 1 / (5 / 2 : ℝ) ^ 2 = 21 / 25 by norm_num,
    show (5 / 2 : ℝ) / 2 = 5 / 4 by norm_num, show (5 / 2 : ℝ) * 2 = 5 by norm_num] using hre

end Chebyshev
