module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Measure

import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import TauCeti.Analysis.Calculus.Deriv.Polynomial
import TauCeti.Analysis.InnerProductSpace.L2.Product

/-!
# Chebyshev Iterated Derivative Expansions and Bivariate Nikolskii Inequalities

This module develops two analytic pillars for orthonormal Chebyshev polynomials
`TauCeti.normalizedChebyshevT` with respect to the Chebyshev measure `Polynomial.Chebyshev.measureT`
and its bivariate product `measureT.prod measureT`:

1. **Pointwise bounds and iterated derivative expansions of orthonormal Chebyshev modes**:
   endpoint evaluation and uniform supremum on `[-1, 1]`, the first-derivative Chebyshev expansion
   with constant-mode weight `chebyshevDerivZeta 0 = 1 / √2`, recursive iterated-derivative
   transition coefficients `chebyshevIteratedDerivB`, exact `r`-th derivative expansions, and
   Markov-type uniform bounds growing like `k ^ (2 * r)` on `[-1, 1]`.
2. **Bivariate coordinate-degree polynomial spaces and the Chebyshev Nikolskii inequality**:
   the subspace `bivarDegreeLE n m` of `MvPolynomial (Fin 2) ℝ` of coordinate degrees at most
   `(n, m)`, continuous evaluation `bivarPolyEval`, identification of the `L^∞(measureT × measureT)`
   essential supremum of continuous functions with the uniform supremum over `[-1, 1] × [-1, 1]`,
   and the Ditzian–Tikhonov bivariate Chebyshev Nikolskii inequality across the full range
   `0 < p' ≤ q ≤ ∞` with clamped degree factor `(max 1 n * max 1 m) ^ (1 / p' - 1 / q)`, together
   with sharpness counterexamples.

## Main definitions

* `PaperLib.Polynomial.Chebyshev.chebyshevDerivZeta`: derivative weight `ζ_0 = 1 / √2`, `ζ_l = 1`.
* `PaperLib.Polynomial.Chebyshev.chebyshevIteratedDerivB`: recursive iterated-derivative
  transition coefficients.
* `PaperLib.Polynomial.Chebyshev.bivarDegreeLE`: subspace of bivariate polynomials of bounded
  coordinate degrees.
* `PaperLib.Polynomial.Chebyshev.bivarPolyEval`: continuous evaluation of bivariate polynomials on
  `ℝ × ℝ`.

## Main results

* Pointwise bounds on `[-1, 1]`: `PaperLib.Polynomial.Chebyshev.normalizedChebyshevT_eval_one`,
  `PaperLib.Polynomial.Chebyshev.abs_normalizedChebyshevT_le_on_Icc`,
  `PaperLib.Polynomial.Chebyshev.abs_normalizedChebyshevT_le_sqrt_two_div_pi`,
  `PaperLib.Polynomial.Chebyshev.sSup_abs_normalizedChebyshevT_Icc`.
* First and iterated derivative expansions:
  `PaperLib.Polynomial.Chebyshev.deriv_normalizedChebyshevT_eq_sum`,
  `PaperLib.Polynomial.Chebyshev.deriv_normalizedChebyshevT_one_ne_sqrt_two`,
  `PaperLib.Polynomial.Chebyshev.chebyshevIteratedDerivB_nonneg`,
  `PaperLib.Polynomial.Chebyshev.chebyshevIteratedDerivB_eq_zero_of_lt`,
  `PaperLib.Polynomial.Chebyshev.chebyshevIteratedDerivB_le_pow`,
  `PaperLib.Polynomial.Chebyshev.iteratedDeriv_normalizedChebyshevT_eq_sum`,
  `PaperLib.Polynomial.Chebyshev.abs_iteratedDeriv_normalizedChebyshevT_le`.
* Bivariate coordinate-degree polynomials and Chebyshev Nikolskii inequality:
  `PaperLib.Polynomial.Chebyshev.pow_mem_bivarDegreeLE`,
  `PaperLib.Polynomial.Chebyshev.eLpNorm_top_measureT_prod_of_continuous`,
  `PaperLib.Polynomial.Chebyshev.exists_eLpNorm_bivarPolyEval_le`,
  `PaperLib.Polynomial.Chebyshev.exists_toReal_eLpNorm_bivarPolyEval_le`,
  `PaperLib.Polynomial.Chebyshev.not_exists_bivarPolyEval_nikolskii_unclamped`.

## References

* Wenjie Liu, Li-Lian Wang, and Huiyuan Li, *Optimal error estimates for Chebyshev approximations
  of functions with limited regularity in fractional Sobolev-type spaces*, Math. Comp. 88 (2019),
  no. 320, 2857–2895, DOI `10.1090/mcom/3456`.
* R. J. Nessel and G. Wilmes, *Nikolskii-type inequalities for trigonometric polynomials and
  entire functions of exponential type*, J. Aust. Math. Soc. 25 (1978), no. 1, 7–18,
  DOI `10.1017/s1446788700038878`.
* Loukas Grafakos, *Classical Fourier Analysis*, Springer, 2014,
  DOI `10.1007/978-1-4939-1194-3`.
-/

public section

namespace PaperLib.Polynomial.Chebyshev

open MeasureTheory _root_.Polynomial _root_.Polynomial.Chebyshev TauCeti
open scoped ENNReal NNReal

/-! ### Section 1: Pointwise Bounds and Uniform Supremum of Orthonormal Chebyshev Modes -/

section PointwiseBounds

private lemma abs_eval_T_real_le_one (k : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    |(T ℝ k).eval t| ≤ 1 := by
  rw [← Real.cos_arccos ht.1 ht.2, T_real_cos]
  exact Real.abs_cos_le_one _

/-- Right-endpoint evaluation of the `k`-th orthonormal Chebyshev mode:
`normalizedChebyshevT 0 1 = 1 / √π` and `normalizedChebyshevT k 1 = √(2 / π)` for `k ≥ 1`. -/
theorem normalizedChebyshevT_eval_one (k : ℕ) :
    normalizedChebyshevT k 1 =
      if k = 0 then 1 / Real.sqrt Real.pi else Real.sqrt (2 / Real.pi) := by
  rw [normalizedChebyshevT_def, T_eval_one]
  by_cases hk : k = 0
  · subst hk
    simp
  · rw [ite_eq_right hk, chebyshevTNormSq_of_ne_zero hk, Real.sqrt_div Real.pi_pos.le,
      Real.sqrt_div zero_le_two]
    have hpi : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
    have h2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr zero_lt_two
    field_simp [hpi, h2]

/-- On `[-1, 1]`, each orthonormal Chebyshev mode is bounded in absolute value by its value at `1`.
-/
theorem abs_normalizedChebyshevT_le_on_Icc (k : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    |normalizedChebyshevT k t| ≤ normalizedChebyshevT k 1 := by
  have hpos : 0 < Real.sqrt (chebyshevTNormSq k) := Real.sqrt_pos.mpr (chebyshevTNormSq_pos k)
  rw [normalizedChebyshevT_def, normalizedChebyshevT_def, T_eval_one, abs_div, abs_of_pos hpos]
  exact div_le_div_of_nonneg_right (abs_eval_T_real_le_one k ht) hpos.le

/-- Uniform bound `|normalizedChebyshevT k t| ≤ √(2 / π)` for all `k : ℕ` and `t ∈ [-1, 1]`. -/
theorem abs_normalizedChebyshevT_le_sqrt_two_div_pi (k : ℕ) {t : ℝ}
    (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    |normalizedChebyshevT k t| ≤ Real.sqrt (2 / Real.pi) := by
  refine (abs_normalizedChebyshevT_le_on_Icc k ht).trans ?_
  rw [normalizedChebyshevT_eval_one]
  split_ifs
  · rw [← Real.sqrt_one, ← Real.sqrt_div zero_le_one]
    exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right one_le_two Real.pi_pos.le)
  · exact le_rfl

/-- The supremum of `|normalizedChebyshevT k t|` over `t ∈ [-1, 1]` equals
`normalizedChebyshevT k 1`. -/
theorem sSup_abs_normalizedChebyshevT_Icc (k : ℕ) :
    sSup ((fun t ↦ |normalizedChebyshevT k t|) '' Set.Icc (-1 : ℝ) 1) =
      normalizedChebyshevT k 1 := by
  refine IsGreatest.csSup_eq ⟨⟨1, ⟨by norm_num, le_rfl⟩, ?_⟩, ?_⟩
  · have hpos : 0 < normalizedChebyshevT k 1 := by
      rw [normalizedChebyshevT_def, T_eval_one]
      exact div_pos one_pos (Real.sqrt_pos.mpr (chebyshevTNormSq_pos k))
    exact abs_of_pos hpos
  · rintro _ ⟨t, ht, rfl⟩
    exact abs_normalizedChebyshevT_le_on_Icc k ht

end PointwiseBounds

/-! ### Section 2: First and Iterated Derivative Expansions of Orthonormal Chebyshev Modes -/

section IteratedDerivatives

/-- Normalization weight in the orthonormal Chebyshev derivative expansion:
`1 / √2` at mode `l = 0` and `1` for all `l ≥ 1`. -/
noncomputable def chebyshevDerivZeta (l : ℕ) : ℝ :=
  if l = 0 then 1 / Real.sqrt 2 else 1

/-- Defining equation for `chebyshevDerivZeta`. -/
theorem chebyshevDerivZeta_def (l : ℕ) :
    chebyshevDerivZeta l = if l = 0 then 1 / Real.sqrt 2 else 1 :=
  chebyshevDerivZeta.eq_1 l

@[simp, grind =]
theorem chebyshevDerivZeta_zero : chebyshevDerivZeta 0 = 1 / Real.sqrt 2 := by
  simp [chebyshevDerivZeta_def]

@[simp, grind =]
theorem chebyshevDerivZeta_of_ne_zero {l : ℕ} (hl : l ≠ 0) : chebyshevDerivZeta l = 1 := by
  simp [chebyshevDerivZeta_def, hl]

/-- Every Chebyshev derivative weight `chebyshevDerivZeta l` is strictly positive. -/
theorem chebyshevDerivZeta_pos (l : ℕ) : 0 < chebyshevDerivZeta l := by
  rw [chebyshevDerivZeta_def]
  split_ifs
  · positivity
  · exact one_pos

/-- Every Chebyshev derivative weight `chebyshevDerivZeta l` is at most `1`. -/
theorem chebyshevDerivZeta_le_one (l : ℕ) : chebyshevDerivZeta l ≤ 1 := by
  rw [chebyshevDerivZeta_def]
  split_ifs
  · rw [div_le_one (Real.sqrt_pos.mpr zero_lt_two), ← Real.sqrt_one]
    exact Real.sqrt_le_sqrt one_le_two
  · exact le_rfl

private lemma U_real_eq_sum_T (m : ℕ) :
    U ℝ m =
      2 * ∑ l ∈ (Finset.Icc 1 m).filter (fun l ↦ Even (m + l)), T ℝ l +
        if Even m then T ℝ 0 else 0 := by
  induction m using Nat.twoStepInduction with
  | zero => simp
  | one =>
    have hone : (Finset.Icc 1 1).filter (fun l ↦ Even (1 + l)) = {1} := by decide
    rw [hone, ite_eq_right Nat.not_even_one, Finset.sum_singleton, add_zero]
    simp
  | more m ih0 _ =>
    have hrec : U ℝ (m + 2 : ℕ) = 2 * T ℝ (m + 2 : ℕ) + U ℝ (m : ℕ) := by
      simpa using U_eq_two_mul_T_add_U (R := ℝ) (m : ℤ)
    have hfilt :
        (Finset.Icc 1 (m + 2)).filter (fun l ↦ Even (m + 2 + l)) =
          insert (m + 2) ((Finset.Icc 1 m).filter (fun l ↦ Even (m + l))) := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert]
      constructor
      · rintro ⟨⟨hl1, hlm2⟩, c, hc⟩
        rcases eq_or_lt_of_le hlm2 with rfl | hlt
        · exact Or.inl rfl
        · rcases eq_or_lt_of_le (Nat.le_of_lt_succ hlt) with rfl | hlt'
          · omega
          · exact Or.inr ⟨⟨hl1, Nat.le_of_lt_succ hlt'⟩, ⟨c - 1, by omega⟩⟩
      · rintro (rfl | ⟨⟨hl1, hlm⟩, c, hc⟩)
        · exact ⟨⟨by omega, le_rfl⟩, ⟨m + 2, by omega⟩⟩
        · exact ⟨⟨hl1, by omega⟩, ⟨c + 1, by omega⟩⟩
    have hnotmem : m + 2 ∉ (Finset.Icc 1 m).filter (fun l ↦ Even (m + l)) := by simp
    have hev0 : Even (m + 2) ↔ Even m :=
      ⟨fun ⟨c, hc⟩ ↦ ⟨c - 1, by omega⟩, fun ⟨c, hc⟩ ↦ ⟨c + 1, by omega⟩⟩
    rw [hrec, ih0, hfilt, Finset.sum_insert hnotmem]
    by_cases hm : Even m
    · rw [ite_eq_left (hev0.mpr hm), ite_eq_left hm]
      ring
    · rw [ite_eq_right (mt hev0.mp hm), ite_eq_right hm]
      ring

private lemma contDiff_normalizedChebyshevT (k : ℕ) (n : WithTop ℕ∞) :
    ContDiff ℝ n (normalizedChebyshevT k) := by
  have hfun : normalizedChebyshevT k =
      fun x : ℝ ↦ (T ℝ k).eval x / Real.sqrt (chebyshevTNormSq k) :=
    _root_.funext (normalizedChebyshevT_def k)
  rw [hfun]
  exact ((T ℝ k).contDiff_aeval (𝕜 := ℝ) n).div_const _

/-- First-derivative expansion of the `k`-th orthonormal Chebyshev polynomial (`k ≥ 1`) in terms of
lower-degree orthonormal Chebyshev modes of opposite parity. -/
theorem deriv_normalizedChebyshevT_eq_sum {k : ℕ} (hk : 1 ≤ k) (t : ℝ) :
    deriv (normalizedChebyshevT k) t =
      2 * (k : ℝ) * ∑ l ∈ (Finset.range k).filter (fun l ↦ Odd (k + l)),
        chebyshevDerivZeta l * normalizedChebyshevT l t := by
  have hk0 : k ≠ 0 := by omega
  have hfun : normalizedChebyshevT k =
      fun x : ℝ ↦ (T ℝ k).eval x / Real.sqrt (chebyshevTNormSq k) :=
    _root_.funext (normalizedChebyshevT_def k)
  have hderiv : deriv (normalizedChebyshevT k) t =
      (derivative (T ℝ k)).eval t / Real.sqrt (Real.pi / 2) := by
    rw [hfun, deriv_div_const, (T ℝ k).deriv, chebyshevTNormSq_of_ne_zero hk0]
  have hU : (derivative (T ℝ k)).eval t = (k : ℝ) * (U ℝ (k - 1 : ℕ)).eval t := by
    have h1 := congrArg (eval t) (T_derivative_eq_U (R := ℝ) (k : ℤ))
    rw [show (k : ℤ) - 1 = ((k - 1 : ℕ) : ℤ) by omega] at h1
    simpa using h1
  rw [hderiv, hU, U_real_eq_sum_T (k - 1)]
  simp only [eval_add, eval_mul, eval_ofNat, eval_finsetSum]
  have hpos_part :
      ∑ l ∈ (Finset.Icc 1 (k - 1)).filter (fun l ↦ Even (k - 1 + l)),
          (T ℝ l).eval t / Real.sqrt (Real.pi / 2) =
        ∑ l ∈ (Finset.range k).filter (fun l ↦ 1 ≤ l ∧ Odd (k + l)),
          chebyshevDerivZeta l * normalizedChebyshevT l t := by
    have hset :
        (Finset.Icc 1 (k - 1)).filter (fun l ↦ Even (k - 1 + l)) =
          (Finset.range k).filter (fun l ↦ 1 ≤ l ∧ Odd (k + l)) := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
      exact ⟨fun ⟨⟨hl1, _hlk⟩, c, hc⟩ ↦ ⟨by omega, hl1, c, by omega⟩,
        fun ⟨_hlk, hl1, c, hc⟩ ↦ ⟨⟨hl1, by omega⟩, c, by omega⟩⟩
    rw [hset]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    simp only [Finset.mem_filter] at hl
    have hl0 : l ≠ 0 := by omega
    rw [chebyshevDerivZeta_of_ne_zero hl0, one_mul, normalizedChebyshevT_def,
      chebyshevTNormSq_of_ne_zero hl0]
  have hT0 : (T ℝ (0 : ℕ)).eval t = 1 := by simp
  have hzero_term :
      (1 : ℝ) / Real.sqrt (Real.pi / 2) =
        2 * (chebyshevDerivZeta 0 * normalizedChebyshevT 0 t) := by
    rw [chebyshevDerivZeta_zero, normalizedChebyshevT_def, chebyshevTNormSq_zero, hT0,
      Real.sqrt_div Real.pi_pos.le]
    have hpi : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
    have h2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr zero_lt_two
    field_simp [hpi, h2]
    rw [Real.sq_sqrt zero_le_two]
  have hev_iff : Even (k - 1) ↔ Odd k :=
    ⟨fun ⟨c, hc⟩ ↦ ⟨c, by omega⟩, fun ⟨c, hc⟩ ↦ ⟨c, by omega⟩⟩
  by_cases hodd : Odd k
  · have hsplit :
        (Finset.range k).filter (fun l ↦ Odd (k + l)) =
          insert 0 ((Finset.range k).filter (fun l ↦ 1 ≤ l ∧ Odd (k + l))) := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
      constructor
      · rintro ⟨hlk, hkl⟩
        rcases eq_or_ne l 0 with rfl | hl0
        · exact Or.inl rfl
        · exact Or.inr ⟨hlk, Nat.one_le_iff_ne_zero.mpr hl0, hkl⟩
      · rintro (rfl | ⟨hlk, _, hkl⟩)
        · exact ⟨hk, by simpa using hodd⟩
        · exact ⟨hlk, hkl⟩
    have h0not : 0 ∉ (Finset.range k).filter (fun l ↦ 1 ≤ l ∧ Odd (k + l)) := by simp
    rw [ite_eq_left (hev_iff.mpr hodd), T_zero, eval_one, hsplit, Finset.sum_insert h0not,
      ← hpos_part, ← Finset.sum_div]
    linear_combination (k : ℝ) * hzero_term
  · have hsplit :
        (Finset.range k).filter (fun l ↦ Odd (k + l)) =
          (Finset.range k).filter (fun l ↦ 1 ≤ l ∧ Odd (k + l)) := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨hlk, hkl⟩
        rcases eq_or_ne l 0 with rfl | hl0
        · exact absurd (by simpa using hkl) hodd
        · exact ⟨hlk, Nat.one_le_iff_ne_zero.mpr hl0, hkl⟩
      · rintro ⟨hlk, _, hkl⟩
        exact ⟨hlk, hkl⟩
    rw [ite_eq_right (mt hev_iff.mp hodd), eval_zero, add_zero, hsplit, ← hpos_part,
      ← Finset.sum_div]
    ring

/-- Sharpness of `chebyshevDerivZeta 0 = 1 / √2`: replacing the `l = 0` weight with `√2` fails at
degree `k = 1` for every `t : ℝ`. -/
theorem deriv_normalizedChebyshevT_one_ne_sqrt_two (t : ℝ) :
    deriv (normalizedChebyshevT 1) t ≠
      2 * (1 : ℝ) * (Real.sqrt 2 * normalizedChebyshevT 0 t) := by
  rw [deriv_normalizedChebyshevT_eq_sum le_rfl t]
  have hfilt : (Finset.range 1).filter (fun l ↦ Odd (1 + l)) = {0} := by decide
  rw [hfilt, Finset.sum_singleton, chebyshevDerivZeta_zero]
  have hT0 : (T ℝ (0 : ℕ)).eval t = 1 := by simp
  have h0pos : 0 < normalizedChebyshevT 0 t := by
    rw [normalizedChebyshevT_def, chebyshevTNormSq_zero, hT0]
    exact div_pos one_pos (Real.sqrt_pos.mpr Real.pi_pos)
  intro heq
  have h2 : (1 : ℝ) / Real.sqrt 2 = Real.sqrt 2 := by
    have hmul : 2 * 1 * (1 / Real.sqrt 2) * normalizedChebyshevT 0 t =
        2 * 1 * Real.sqrt 2 * normalizedChebyshevT 0 t := by linear_combination heq
    linarith [mul_right_cancel₀ h0pos.ne' hmul]
  have hsq : (1 : ℝ) = 2 := by
    have hrt : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr zero_lt_two
    have hmul := congrArg (· * Real.sqrt 2) h2
    rw [div_mul_cancel₀ _ hrt, Real.mul_self_sqrt zero_le_two] at hmul
    exact hmul
  norm_num at hsq

/-- Recursive transition coefficient `B_{r, k, l}` governing the expansion of the `r`-th derivative
of `normalizedChebyshevT k` in terms of `normalizedChebyshevT l`. -/
noncomputable def chebyshevIteratedDerivB : ℕ → ℕ → ℕ → ℝ
  | 0, k, l => if k = l then 1 else 0
  | 1, k, l => if l < k ∧ Odd (k + l) then 1 else 0
  | r + 2, k, l =>
      ∑ m ∈ (Finset.Ico (l + r + 1) k).filter (fun m ↦ Odd (k + m)),
        (m : ℝ) * chebyshevIteratedDerivB (r + 1) m l

/-- Defining recurrence for `chebyshevIteratedDerivB`. -/
theorem chebyshevIteratedDerivB_def (r k l : ℕ) :
    chebyshevIteratedDerivB r k l =
      match r with
      | 0 => if k = l then 1 else 0
      | 1 => if l < k ∧ Odd (k + l) then 1 else 0
      | r + 2 =>
          ∑ m ∈ (Finset.Ico (l + r + 1) k).filter (fun m ↦ Odd (k + m)),
            (m : ℝ) * chebyshevIteratedDerivB (r + 1) m l := by
  match r with
  | 0 => exact chebyshevIteratedDerivB.eq_1 k l
  | 1 => exact chebyshevIteratedDerivB.eq_2 k l
  | r + 2 => exact chebyshevIteratedDerivB.eq_3 k l r

@[simp, grind =]
theorem chebyshevIteratedDerivB_zero (k l : ℕ) :
    chebyshevIteratedDerivB 0 k l = if k = l then 1 else 0 :=
  chebyshevIteratedDerivB.eq_1 k l

@[simp, grind =]
theorem chebyshevIteratedDerivB_one (k l : ℕ) :
    chebyshevIteratedDerivB 1 k l = if l < k ∧ Odd (k + l) then 1 else 0 :=
  chebyshevIteratedDerivB.eq_2 k l

@[simp, grind =]
theorem chebyshevIteratedDerivB_add_two (r k l : ℕ) :
    chebyshevIteratedDerivB (r + 2) k l =
      ∑ m ∈ (Finset.Ico (l + r + 1) k).filter (fun m ↦ Odd (k + m)),
        (m : ℝ) * chebyshevIteratedDerivB (r + 1) m l :=
  chebyshevIteratedDerivB.eq_3 k l r

/-- Every iterated Chebyshev derivative coefficient `chebyshevIteratedDerivB r k l` is nonnegative.
-/
theorem chebyshevIteratedDerivB_nonneg (r k l : ℕ) :
    0 ≤ chebyshevIteratedDerivB r k l := by
  induction r generalizing k l with
  | zero =>
    rw [chebyshevIteratedDerivB_zero]
    split_ifs <;> norm_num
  | succ r ih =>
    cases r with
    | zero =>
      rw [chebyshevIteratedDerivB_one]
      split_ifs <;> norm_num
    | succ r =>
      rw [chebyshevIteratedDerivB_add_two]
      exact Finset.sum_nonneg fun m _ ↦ mul_nonneg (Nat.cast_nonneg m) (ih m l)

/-- For `r ≥ 1`, `chebyshevIteratedDerivB r k l` vanishes whenever `k < l + r`. -/
theorem chebyshevIteratedDerivB_eq_zero_of_lt {r k l : ℕ} (hr : 1 ≤ r) (hkl : k < l + r) :
    chebyshevIteratedDerivB r k l = 0 := by
  match r, hr with
  | 0, hr => exact absurd hr (by omega)
  | 1, _ =>
    rw [chebyshevIteratedDerivB_one, ite_eq_right]
    omega
  | r + 2, _ =>
    rw [chebyshevIteratedDerivB_add_two, Finset.Ico_eq_empty (by omega)]
    simp

/-- Polynomial growth bound `chebyshevIteratedDerivB r k l ≤ k ^ (2 * (r - 1))` for all `r ≥ 1`. -/
theorem chebyshevIteratedDerivB_le_pow {r : ℕ} (hr : 1 ≤ r) (k l : ℕ) :
    chebyshevIteratedDerivB r k l ≤ (k : ℝ) ^ (2 * (r - 1)) := by
  induction r generalizing k l with
  | zero => exact absurd hr (by omega)
  | succ r ih =>
    cases r with
    | zero =>
      rw [chebyshevIteratedDerivB_one]
      split_ifs <;> norm_num
    | succ r =>
      rw [chebyshevIteratedDerivB_add_two]
      have hsub : (Finset.Ico (l + r + 1) k).filter (fun m ↦ Odd (k + m)) ⊆ Finset.range k := by
        intro m hm
        simp only [Finset.mem_filter, Finset.mem_Ico] at hm
        exact Finset.mem_range.mpr hm.1.2
      calc
        ∑ m ∈ (Finset.Ico (l + r + 1) k).filter (fun m ↦ Odd (k + m)),
            (m : ℝ) * chebyshevIteratedDerivB (r + 1) m l
          ≤ ∑ _ ∈ Finset.range k, (k : ℝ) * (k : ℝ) ^ (2 * r) := by
            refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun m _ _ ↦
              mul_nonneg (Nat.cast_nonneg m) (chebyshevIteratedDerivB_nonneg _ _ _)).trans ?_
            refine Finset.sum_le_sum fun m hm ↦ ?_
            have hmk : (m : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_range.mp hm).le
            have hih : chebyshevIteratedDerivB (r + 1) m l ≤ (k : ℝ) ^ (2 * r) :=
              (ih (by omega) m l).trans (by simpa using pow_le_pow_left₀ (Nat.cast_nonneg m) hmk _)
            exact mul_le_mul hmk hih (chebyshevIteratedDerivB_nonneg _ _ _) (Nat.cast_nonneg k)
        _ = (k : ℝ) * ((k : ℝ) * (k : ℝ) ^ (2 * r)) := by simp [Finset.sum_const]
        _ = (k : ℝ) ^ (2 * (r + 2 - 1)) := by
            rw [show 2 * (r + 2 - 1) = 2 * r + 2 by omega, pow_add, sq]
            ring

private lemma iteratedDeriv_const_mul_sum_chebyshev (d : ℕ) (S : Finset ℕ) (c : ℕ → ℝ) (t : ℝ) :
    iteratedDeriv d (fun s ↦ ∑ m ∈ S, c m * normalizedChebyshevT m s) t =
      ∑ m ∈ S, c m * iteratedDeriv d (normalizedChebyshevT m) t := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    have hfun : (fun s ↦ ∑ m ∈ insert a S, c m * normalizedChebyshevT m s) =
        (fun s ↦ c a * normalizedChebyshevT a s) +
          (fun s ↦ ∑ m ∈ S, c m * normalizedChebyshevT m s) := by
      funext s
      exact Finset.sum_insert ha
    have hca : ContDiff ℝ d (fun s ↦ c a * normalizedChebyshevT a s) :=
      contDiff_const.mul (contDiff_normalizedChebyshevT a d)
    have hcS : ContDiff ℝ d (fun s ↦ ∑ m ∈ S, c m * normalizedChebyshevT m s) :=
      ContDiff.sum fun m _ ↦ contDiff_const.mul (contDiff_normalizedChebyshevT m d)
    rw [hfun, iteratedDeriv_add hca.contDiffAt hcS.contDiffAt,
      iteratedDeriv_const_mul (c a) (contDiff_normalizedChebyshevT a d).contDiffAt, ih,
      Finset.sum_insert ha]

/-- Exact expansion of the `r`-th derivative (`r ≥ 1`) of `normalizedChebyshevT k` in terms of
orthonormal Chebyshev modes `normalizedChebyshevT l` (`0 ≤ l ≤ k - r`). -/
theorem iteratedDeriv_normalizedChebyshevT_eq_sum {r : ℕ} (hr : 1 ≤ r) (k : ℕ) (t : ℝ) :
    iteratedDeriv r (normalizedChebyshevT k) t =
      (2 : ℝ) ^ r * (k : ℝ) * ∑ l ∈ Finset.range (k + 1 - r),
        chebyshevDerivZeta l * chebyshevIteratedDerivB r k l * normalizedChebyshevT l t := by
  induction r generalizing k t with
  | zero => exact absurd hr (by omega)
  | succ r ih =>
    cases r with
    | zero =>
      rw [iteratedDeriv_one, pow_one]
      rcases eq_or_ne k 0 with rfl | hk0
      · have hconst : normalizedChebyshevT 0 = fun _ ↦ 1 / Real.sqrt Real.pi := by
          funext s
          rw [normalizedChebyshevT_def, chebyshevTNormSq_zero]
          simp
        rw [hconst, deriv_const]
        simp
      · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
        rw [deriv_normalizedChebyshevT_eq_sum hk1 t, show k + 1 - 1 = k by omega]
        congr 1
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun l hl ↦ ?_
        have hlk : l < k := Finset.mem_range.mp hl
        rw [chebyshevIteratedDerivB_one]
        by_cases hodd : Odd (k + l) <;> simp [hlk, hodd]
    | succ r =>
      rcases eq_or_ne k 0 with rfl | hk0
      · have hconst : normalizedChebyshevT 0 = fun _ ↦ 1 / Real.sqrt Real.pi := by
          funext s
          rw [normalizedChebyshevT_def, chebyshevTNormSq_zero]
          simp
        rw [hconst, iteratedDeriv_const]
        simp
      · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
        have hfun : deriv (normalizedChebyshevT k) =
            fun s ↦ ∑ m ∈ (Finset.range k).filter (fun m ↦ Odd (k + m)),
              (2 * (k : ℝ) * chebyshevDerivZeta m) * normalizedChebyshevT m s := by
          funext s
          rw [deriv_normalizedChebyshevT_eq_sum hk1 s, Finset.mul_sum]
          exact Finset.sum_congr rfl fun m _ ↦ by ring
        rw [iteratedDeriv_succ', hfun, iteratedDeriv_const_mul_sum_chebyshev]
        simp_rw [ih (by omega : 1 ≤ r + 1) _ t]
        have hdrop :
            ∑ m ∈ (Finset.range k).filter (fun m ↦ Odd (k + m)),
                2 * (k : ℝ) * chebyshevDerivZeta m *
                  ((2 : ℝ) ^ (r + 1) * (m : ℝ) *
                    ∑ l ∈ Finset.range (m + 1 - (r + 1)),
                      chebyshevDerivZeta l * chebyshevIteratedDerivB (r + 1) m l *
                        normalizedChebyshevT l t) =
              (2 : ℝ) ^ (r + 2) * (k : ℝ) *
                ∑ m ∈ (Finset.range k).filter (fun m ↦ Odd (k + m)),
                  ∑ l ∈ Finset.range (m + 1 - (r + 1)),
                    chebyshevDerivZeta l *
                      ((m : ℝ) * chebyshevIteratedDerivB (r + 1) m l) *
                      normalizedChebyshevT l t := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          by_cases hmr : m < r + 1
          · rw [show m + 1 - (r + 1) = 0 by omega]
            simp
          · have hm0 : m ≠ 0 := by omega
            rw [chebyshevDerivZeta_of_ne_zero hm0, Finset.mul_sum, Finset.mul_sum,
              Finset.mul_sum]
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            rw [pow_succ]
            ring
        rw [hdrop]
        congr 1
        rw [Finset.sum_sigma']
        symm
        calc
          ∑ l ∈ Finset.range (k + 1 - (r + 2)),
              chebyshevDerivZeta l * chebyshevIteratedDerivB (r + 2) k l *
                normalizedChebyshevT l t
            = ∑ l ∈ Finset.range (k + 1 - (r + 2)),
                ∑ m ∈ (Finset.Ico (l + r + 1) k).filter (fun m ↦ Odd (k + m)),
                  chebyshevDerivZeta l *
                    ((m : ℝ) * chebyshevIteratedDerivB (r + 1) m l) *
                    normalizedChebyshevT l t := by
                refine Finset.sum_congr rfl fun l _ ↦ ?_
                rw [chebyshevIteratedDerivB_add_two, Finset.mul_sum, Finset.sum_mul]
          _ = ∑ x ∈ (Finset.range (k + 1 - (r + 2))).sigma
                (fun l ↦ (Finset.Ico (l + r + 1) k).filter (fun m ↦ Odd (k + m))),
                chebyshevDerivZeta x.1 *
                  ((x.2 : ℝ) * chebyshevIteratedDerivB (r + 1) x.2 x.1) *
                  normalizedChebyshevT x.1 t := Finset.sum_sigma' _ _ _
          _ = _ := by
                refine Finset.sum_bij (fun x _ ↦ ⟨x.2, x.1⟩) ?_ ?_ ?_ ?_
                · intro x hx
                  simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter,
                    Finset.mem_Ico] at hx ⊢
                  exact ⟨⟨hx.2.1.2, hx.2.2⟩, by omega⟩
                · intro x₁ _ x₂ _ h
                  simp only [Sigma.mk.injEq] at h
                  exact Sigma.ext (eq_of_heq h.2) (heq_of_eq h.1)
                · intro y hy
                  simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_range,
                    Finset.mem_Ico] at hy ⊢
                  have hyr : r + 1 ≤ y.1 := by
                    by_contra hlt
                    have hz : y.1 + 1 - (r + 1) = 0 := by omega
                    omega
                  have hy2 : y.2 + r + 1 ≤ y.1 := by omega
                  have hy1 : y.2 < k + 1 - (r + 2) := by omega
                  exact ⟨⟨y.2, y.1⟩, ⟨hy1, ⟨hy2, hy.1.1⟩, hy.1.2⟩, rfl⟩
                · intro _ _
                  rfl

/-- Uniform Markov-type bound on `[-1, 1]` for the `r`-th derivative (`r ≥ 1`) of the `k`-th
orthonormal Chebyshev mode: `|D^r T_k(t)| ≤ 2^r √(2 / π) k^(2 r)`. -/
theorem abs_iteratedDeriv_normalizedChebyshevT_le {r : ℕ} (hr : 1 ≤ r) (k : ℕ)
    {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    |iteratedDeriv r (normalizedChebyshevT k) t| ≤
      (2 : ℝ) ^ r * Real.sqrt (2 / Real.pi) * (k : ℝ) ^ (2 * r) := by
  rw [iteratedDeriv_normalizedChebyshevT_eq_sum hr k t]
  by_cases hkr : k < r
  · rw [show k + 1 - r = 0 by omega]
    simp only [Finset.range_zero, Finset.sum_empty, mul_zero, abs_zero]
    positivity
  · have hk_nonneg : (0 : ℝ) ≤ (2 : ℝ) ^ r * (k : ℝ) := by positivity
    rw [abs_mul, abs_of_nonneg hk_nonneg]
    refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hk_nonneg).trans ?_
    have hterm :
        ∀ l ∈ Finset.range (k + 1 - r),
          |chebyshevDerivZeta l * chebyshevIteratedDerivB r k l * normalizedChebyshevT l t| ≤
            (k : ℝ) ^ (2 * (r - 1)) * Real.sqrt (2 / Real.pi) := by
      intro l _
      rw [abs_mul, abs_mul, abs_of_pos (chebyshevDerivZeta_pos l),
        abs_of_nonneg (chebyshevIteratedDerivB_nonneg r k l)]
      have h1 : chebyshevDerivZeta l * chebyshevIteratedDerivB r k l ≤ (k : ℝ) ^ (2 * (r - 1)) := by
        simpa only [one_mul] using
          mul_le_mul (chebyshevDerivZeta_le_one l) (chebyshevIteratedDerivB_le_pow hr k l)
            (chebyshevIteratedDerivB_nonneg r k l) zero_le_one
      exact mul_le_mul h1 (abs_normalizedChebyshevT_le_sqrt_two_div_pi l ht) (abs_nonneg _)
        (by positivity)
    have hcard : ((k + 1 - r : ℕ) : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast (by omega : k + 1 - r ≤ k)
    have hsum_le :
        ∑ l ∈ Finset.range (k + 1 - r),
            |chebyshevDerivZeta l * chebyshevIteratedDerivB r k l * normalizedChebyshevT l t| ≤
          (k : ℝ) * ((k : ℝ) ^ (2 * (r - 1)) * Real.sqrt (2 / Real.pi)) := by
      calc
        ∑ l ∈ Finset.range (k + 1 - r),
            |chebyshevDerivZeta l * chebyshevIteratedDerivB r k l * normalizedChebyshevT l t|
          ≤ ∑ _l ∈ Finset.range (k + 1 - r),
              (k : ℝ) ^ (2 * (r - 1)) * Real.sqrt (2 / Real.pi) := Finset.sum_le_sum hterm
        _ = ((k + 1 - r : ℕ) : ℝ) * ((k : ℝ) ^ (2 * (r - 1)) * Real.sqrt (2 / Real.pi)) := by
            simp [Finset.sum_const]
        _ ≤ (k : ℝ) * ((k : ℝ) ^ (2 * (r - 1)) * Real.sqrt (2 / Real.pi)) :=
            mul_le_mul_of_nonneg_right hcard (by positivity)
    calc
      (2 : ℝ) ^ r * (k : ℝ) *
          ∑ l ∈ Finset.range (k + 1 - r),
            |chebyshevDerivZeta l * chebyshevIteratedDerivB r k l * normalizedChebyshevT l t|
        ≤ (2 : ℝ) ^ r * (k : ℝ) *
            ((k : ℝ) * ((k : ℝ) ^ (2 * (r - 1)) * Real.sqrt (2 / Real.pi))) :=
          mul_le_mul_of_nonneg_left hsum_le hk_nonneg
      _ = (2 : ℝ) ^ r * Real.sqrt (2 / Real.pi) * ((k : ℝ) ^ 2 * (k : ℝ) ^ (2 * (r - 1))) := by
          ring
      _ = (2 : ℝ) ^ r * Real.sqrt (2 / Real.pi) * (k : ℝ) ^ (2 * r) := by
          rw [← pow_add, show 2 + 2 * (r - 1) = 2 * r by omega]

end IteratedDerivatives

/-! ### Section 3: Bivariate Coordinate-Degree Polynomials and Chebyshev Nikolskii Inequality -/

section BivarNikolskii

/-- The real linear subspace `Π_{n, m}` of bivariate polynomials in `MvPolynomial (Fin 2) ℝ` having
coordinate degree at most `n` in variable `0` and at most `m` in variable `1`. -/
def bivarDegreeLE (n m : ℕ) : Submodule ℝ (MvPolynomial (Fin 2) ℝ) where
  carrier := {P | P.degreeOf 0 ≤ n ∧ P.degreeOf 1 ≤ m}
  zero_mem' := by simp [MvPolynomial.degreeOf_zero]
  add_mem' {P Q} hP hQ :=
    ⟨(MvPolynomial.degreeOf_add_le 0 P Q).trans (max_le hP.1 hQ.1),
      (MvPolynomial.degreeOf_add_le 1 P Q).trans (max_le hP.2 hQ.2)⟩
  smul_mem' c {P} hP := by
    rw [Algebra.smul_def]
    refine ⟨?_, ?_⟩
    · calc
        (MvPolynomial.C c * P).degreeOf (0 : Fin 2)
          ≤ (MvPolynomial.C c).degreeOf (0 : Fin 2) + P.degreeOf (0 : Fin 2) :=
            MvPolynomial.degreeOf_mul_le (0 : Fin 2) _ _
        _ ≤ n := by simp [MvPolynomial.degreeOf_C, hP.1]
    · calc
        (MvPolynomial.C c * P).degreeOf (1 : Fin 2)
          ≤ (MvPolynomial.C c).degreeOf (1 : Fin 2) + P.degreeOf (1 : Fin 2) :=
            MvPolynomial.degreeOf_mul_le (1 : Fin 2) _ _
        _ ≤ m := by simp [MvPolynomial.degreeOf_C, hP.2]

@[simp, grind =]
theorem mem_bivarDegreeLE_iff {n m : ℕ} {P : MvPolynomial (Fin 2) ℝ} :
    P ∈ bivarDegreeLE n m ↔ P.degreeOf 0 ≤ n ∧ P.degreeOf 1 ≤ m :=
  Iff.rfl

/-- Raising a polynomial `P ∈ Π_{n, m}` to the `j`-th power yields a polynomial in `Π_{j n, j m}`.
-/
theorem pow_mem_bivarDegreeLE {n m : ℕ} {P : MvPolynomial (Fin 2) ℝ}
    (hP : P ∈ bivarDegreeLE n m) (j : ℕ) :
    P ^ j ∈ bivarDegreeLE (j * n) (j * m) := by
  rw [mem_bivarDegreeLE_iff] at hP ⊢
  induction j with
  | zero => simp [MvPolynomial.degreeOf_one]
  | succ j ih =>
    rw [pow_succ, Nat.succ_mul, Nat.succ_mul]
    exact ⟨(MvPolynomial.degreeOf_mul_le (0 : Fin 2) _ _).trans (Nat.add_le_add ih.1 hP.1),
      (MvPolynomial.degreeOf_mul_le (1 : Fin 2) _ _).trans (Nat.add_le_add ih.2 hP.2)⟩

/-- Pointwise evaluation of a bivariate polynomial `P : MvPolynomial (Fin 2) ℝ` on `ℝ × ℝ`. -/
noncomputable def bivarPolyEval (P : MvPolynomial (Fin 2) ℝ) (x : ℝ × ℝ) : ℝ :=
  MvPolynomial.eval ![x.1, x.2] P

/-- Defining equation for `bivarPolyEval`. -/
theorem bivarPolyEval_def (P : MvPolynomial (Fin 2) ℝ) (x : ℝ × ℝ) :
    bivarPolyEval P x = MvPolynomial.eval ![x.1, x.2] P :=
  bivarPolyEval.eq_1 P x

@[simp, grind =]
theorem bivarPolyEval_zero (x : ℝ × ℝ) : bivarPolyEval 0 x = 0 := by
  simp [bivarPolyEval_def]

@[simp, grind =]
theorem bivarPolyEval_one (x : ℝ × ℝ) : bivarPolyEval 1 x = 1 := by
  simp [bivarPolyEval_def]

@[simp, grind =]
theorem bivarPolyEval_add (P Q : MvPolynomial (Fin 2) ℝ) (x : ℝ × ℝ) :
    bivarPolyEval (P + Q) x = bivarPolyEval P x + bivarPolyEval Q x := by
  simp [bivarPolyEval_def]

@[simp, grind =]
theorem bivarPolyEval_sub (P Q : MvPolynomial (Fin 2) ℝ) (x : ℝ × ℝ) :
    bivarPolyEval (P - Q) x = bivarPolyEval P x - bivarPolyEval Q x := by
  simp [bivarPolyEval_def]

@[simp, grind =]
theorem bivarPolyEval_mul (P Q : MvPolynomial (Fin 2) ℝ) (x : ℝ × ℝ) :
    bivarPolyEval (P * Q) x = bivarPolyEval P x * bivarPolyEval Q x := by
  simp [bivarPolyEval_def]

@[simp, grind =]
theorem bivarPolyEval_pow (P : MvPolynomial (Fin 2) ℝ) (j : ℕ) (x : ℝ × ℝ) :
    bivarPolyEval (P ^ j) x = bivarPolyEval P x ^ j := by
  simp [bivarPolyEval_def]

@[simp, grind =]
theorem bivarPolyEval_smul (c : ℝ) (P : MvPolynomial (Fin 2) ℝ) (x : ℝ × ℝ) :
    bivarPolyEval (c • P) x = c * bivarPolyEval P x := by
  simp [bivarPolyEval_def, Algebra.smul_def]

/-- Evaluation of any bivariate polynomial `bivarPolyEval P` is continuous on `ℝ × ℝ`. -/
@[fun_prop]
theorem continuous_bivarPolyEval (P : MvPolynomial (Fin 2) ℝ) :
    Continuous (bivarPolyEval P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    have h : bivarPolyEval (MvPolynomial.C a) = fun _ ↦ a := by
      funext x
      simp [bivarPolyEval_def]
    rw [h]
    exact continuous_const
  | add p q hp hq =>
    have h : bivarPolyEval (p + q) = fun x ↦ bivarPolyEval p x + bivarPolyEval q x :=
      _root_.funext (bivarPolyEval_add p q)
    rw [h]
    exact hp.add hq
  | mul_X p i hp =>
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · have h : bivarPolyEval (p * MvPolynomial.X 0) = fun x ↦ bivarPolyEval p x * x.1 := by
        funext x
        simp [bivarPolyEval_def]
      rw [h]
      exact hp.mul continuous_fst
    · have h : bivarPolyEval (p * MvPolynomial.X 1) = fun x ↦ bivarPolyEval p x * x.2 := by
        funext x
        simp [bivarPolyEval_def]
      rw [h]
      exact hp.mul continuous_snd

private lemma ae_mem_Icc_prod_measureT :
    ∀ᵐ x ∂(measureT.prod measureT), x ∈ Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1 := by
  have h1 : ∀ᵐ x : ℝ × ℝ ∂(measureT.prod measureT), x.1 ∈ Set.Icc (-1 : ℝ) 1 :=
    Measure.quasiMeasurePreserving_fst.ae ae_mem_Icc_measureT
  have h2 : ∀ᵐ x : ℝ × ℝ ∂(measureT.prod measureT), x.2 ∈ Set.Icc (-1 : ℝ) 1 :=
    Measure.quasiMeasurePreserving_snd.ae ae_mem_Icc_measureT
  filter_upwards [h1, h2] with x hx1 hx2
  exact ⟨hx1, hx2⟩

private lemma measureT_Ioo_ne_zero {a b : ℝ} (ha : -1 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    measureT (Set.Ioo a b) ≠ 0 := by
  intro hzero
  have hvol := volume_restrict_absolutelyContinuous_measureT hzero
  have hsub : Set.Ioo a b ⊆ Set.Ioc (-1 : ℝ) 1 := fun x hx ↦ ⟨ha.trans_lt hx.1, hx.2.le.trans hb⟩
  rw [Measure.restrict_apply measurableSet_Ioo, Set.inter_eq_self_of_subset_left hsub,
    Real.volume_Ioo] at hvol
  exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne' hvol

/-- For every continuous function `F : ℝ × ℝ → ℝ`, its `L^∞` norm with respect to the product
Chebyshev measure `measureT.prod measureT` equals the uniform supremum of `|F|` on
`[-1, 1] × [-1, 1]`. -/
theorem eLpNorm_top_measureT_prod_of_continuous {F : ℝ × ℝ → ℝ} (hF : Continuous F) :
    eLpNorm F ⊤ (measureT.prod measureT) =
      ENNReal.ofReal (sSup ((fun x ↦ |F x|) '' (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1))) := by
  let Q : Set (ℝ × ℝ) := Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1
  have hQ_compact : IsCompact Q := isCompact_Icc.prod isCompact_Icc
  have hQ_ne : Q.Nonempty := ⟨(0, 0), ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
  have himg_bdd : BddAbove ((fun x ↦ |F x|) '' Q) := (hQ_compact.image hF.abs).bddAbove
  have himg_ne : ((fun x ↦ |F x|) '' Q).Nonempty := hQ_ne.image _
  let M : ℝ := sSup ((fun x ↦ |F x|) '' Q)
  apply le_antisymm
  · rw [eLpNorm_exponent_top hF.aestronglyMeasurable, eLpNormEssSup_eq_essSup_eNorm]
    refine essSup_le_of_ae_le _ ?_
    filter_upwards [ae_mem_Icc_prod_measureT] with x hx
    rw [Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (le_csSup himg_bdd (Set.mem_image_of_mem _ hx))
  · rcases eq_top_or_lt_top (eLpNorm F ⊤ (measureT.prod measureT)) with htop | hlt
    · rw [htop]
      exact le_top
    have hae : ∀ᵐ x ∂(measureT.prod measureT),
        ‖F x‖ₑ ≤ eLpNorm F ⊤ (measureT.prod measureT) := by
      rw [eLpNorm_exponent_top hF.aestronglyMeasurable]
      exact ae_le_eLpNormEssSup
    let L := eLpNorm F ⊤ (measureT.prod measureT)
    let S : Set (ℝ × ℝ) := {x | ‖F x‖ₑ ≤ L}
    have hS_closed : IsClosed S := isClosed_le hF.eNorm continuous_const
    have hSc_null : (measureT.prod measureT) Sᶜ = 0 := by rwa [ae_iff] at hae
    have hIoo_sub : Set.Ioo (-1 : ℝ) 1 ×ˢ Set.Ioo (-1 : ℝ) 1 ⊆ S := by
      rintro x₀ ⟨⟨hx₀1_lo, hx₀1_hi⟩, ⟨hx₀2_lo, hx₀2_hi⟩⟩
      by_contra hx₀S
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hS_closed.isOpen_compl x₀ hx₀S
      let a₁ := max (-1 : ℝ) (x₀.1 - ε / 2)
      let b₁ := min (1 : ℝ) (x₀.1 + ε / 2)
      let a₂ := max (-1 : ℝ) (x₀.2 - ε / 2)
      let b₂ := min (1 : ℝ) (x₀.2 + ε / 2)
      have hab₁ : a₁ < b₁ := by
        simp only [a₁, b₁, lt_min_iff, max_lt_iff]
        exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      have hab₂ : a₂ < b₂ := by
        simp only [a₂, b₂, lt_min_iff, max_lt_iff]
        exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      have hbox_sub : Set.Ioo a₁ b₁ ×ˢ Set.Ioo a₂ b₂ ⊆ Sᶜ := by
        intro y hy
        refine hball ?_
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
        have hy1_lo : x₀.1 - ε / 2 < y.1 := (le_max_right _ _).trans_lt hy.1.1
        have hy1_hi : y.1 < x₀.1 + ε / 2 := hy.1.2.trans_le (min_le_right _ _)
        have hy2_lo : x₀.2 - ε / 2 < y.2 := (le_max_right _ _).trans_lt hy.2.1
        have hy2_hi : y.2 < x₀.2 + ε / 2 := hy.2.2.trans_le (min_le_right _ _)
        constructor <;> rw [Real.dist_eq, abs_lt] <;> constructor <;> linarith
      have hbox_null : (measureT.prod measureT) (Set.Ioo a₁ b₁ ×ˢ Set.Ioo a₂ b₂) = 0 :=
        measure_mono_null hbox_sub hSc_null
      rw [Measure.prod_prod] at hbox_null
      exact mul_ne_zero (measureT_Ioo_ne_zero (le_max_left _ _) hab₁ (min_le_left _ _))
        (measureT_Ioo_ne_zero (le_max_left _ _) hab₂ (min_le_left _ _)) hbox_null
    have hQ_sub : Q ⊆ S := by
      have hcl : closure (Set.Ioo (-1 : ℝ) 1 ×ˢ Set.Ioo (-1 : ℝ) 1) = Q := by
        rw [closure_prod_eq, closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)]
      rw [← hcl]
      exact hS_closed.closure_subset_iff.mpr hIoo_sub
    have hM_le : M ≤ L.toReal := by
      refine csSup_le himg_ne ?_
      rintro _ ⟨x, hxQ, rfl⟩
      have hxS : ‖F x‖ₑ ≤ L := hQ_sub hxQ
      have hval : ENNReal.ofReal |F x| ≤ L := by simpa [Real.eNorm_eq_ofReal_abs] using hxS
      exact (ENNReal.ofReal_le_iff_le_toReal hlt.ne).mp hval
    exact ENNReal.ofReal_le_of_le_toReal hM_le

private lemma memLp_bivarPolyEval (P : MvPolynomial (Fin 2) ℝ) (p : ℝ≥0∞) :
    MemLp (bivarPolyEval P) p (measureT.prod measureT) := by
  have hcont := continuous_bivarPolyEval P
  have htop : eLpNorm (bivarPolyEval P) ⊤ (measureT.prod measureT) < ⊤ := by
    rw [eLpNorm_top_measureT_prod_of_continuous hcont]
    exact ENNReal.ofReal_lt_top
  exact (memLp_iff.mpr htop).mono_exponent le_top

private lemma eLpNorm_bivarPolyEval_lt_top (P : MvPolynomial (Fin 2) ℝ) (p : ℝ≥0∞) :
    eLpNorm (bivarPolyEval P) p (measureT.prod measureT) < ⊤ :=
  (memLp_bivarPolyEval P p).eLpNorm_lt_top

private lemma exists_eval_eq_sum_normalizedChebyshevT (d : ℕ) :
    ∀ p : ℝ[X], p.natDegree ≤ d →
      ∃ c : ℕ → ℝ, ∀ t : ℝ,
        p.eval t = ∑ k ∈ Finset.range (d + 1), c k * normalizedChebyshevT k t := by
  induction d with
  | zero =>
    intro p hp
    rw [Nat.le_zero] at hp
    let a₀ := p.coeff 0
    refine ⟨fun _ ↦ a₀ * Real.sqrt Real.pi, fun t ↦ ?_⟩
    have hpC : p.eval t = a₀ := by
      rw [_root_.Polynomial.eq_C_of_natDegree_eq_zero hp, eval_C]
    have hT0 : (T ℝ (0 : ℕ)).eval t = 1 := by simp
    have hpi : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
    rw [hpC, show Finset.range (0 + 1) = {0} from rfl, Finset.sum_singleton,
      normalizedChebyshevT_def, chebyshevTNormSq_zero, hT0]
    field_simp [hpi]
  | succ d ih =>
    intro p hp
    have hdeg_T : (T ℝ (d + 1 : ℕ)).natDegree = d + 1 := by
      simp only [natDegree_T]
      omega
    have hlc_ne : (T ℝ (d + 1 : ℕ)).leadingCoeff ≠ 0 := by
      rw [leadingCoeff_T]
      positivity
    let α : ℝ := p.coeff (d + 1) / (T ℝ (d + 1 : ℕ)).leadingCoeff
    let q : ℝ[X] := p - _root_.Polynomial.C α * T ℝ (d + 1 : ℕ)
    have hq_deg : q.natDegree ≤ d := by
      rw [_root_.Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro k hk
      simp only [q, coeff_sub, coeff_C_mul]
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk) with rfl | hgt
      · have hlc : (T ℝ (d + 1 : ℕ)).coeff (d + 1) = (T ℝ (d + 1 : ℕ)).leadingCoeff := by
          rw [← _root_.Polynomial.coeff_natDegree, hdeg_T]
        rw [hlc, div_mul_cancel₀ _ hlc_ne, sub_self]
      · rw [_root_.Polynomial.coeff_eq_zero_of_natDegree_lt (hp.trans_lt hgt),
          _root_.Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg_T.trans_lt hgt)]
        ring
    obtain ⟨c₀, hc₀⟩ := ih q hq_deg
    refine ⟨fun k ↦ if k = d + 1 then α * Real.sqrt (chebyshevTNormSq (d + 1)) else c₀ k,
      fun t ↦ ?_⟩
    rw [Finset.sum_range_succ]
    dsimp only
    rw [ite_eq_left rfl]
    have hsum_congr :
        ∑ k ∈ Finset.range (d + 1),
            (if k = d + 1 then α * Real.sqrt (chebyshevTNormSq (d + 1)) else c₀ k) *
              normalizedChebyshevT k t =
          ∑ k ∈ Finset.range (d + 1), c₀ k * normalizedChebyshevT k t := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [ite_eq_right (Finset.mem_range.mp hk).ne]
    rw [hsum_congr, ← hc₀ t]
    simp only [q, eval_sub, eval_mul, eval_C, normalizedChebyshevT_def]
    have hrt : Real.sqrt (chebyshevTNormSq (d + 1)) ≠ 0 :=
      Real.sqrt_ne_zero'.mpr (chebyshevTNormSq_pos (d + 1))
    field_simp [hrt]
    ring

private lemma exists_bivarPolyEval_eq_sum_normalizedChebyshevT {n m : ℕ}
    {P : MvPolynomial (Fin 2) ℝ} (hP : P ∈ bivarDegreeLE n m) :
    ∃ a : ℕ → ℕ → ℝ, ∀ x : ℝ × ℝ,
      bivarPolyEval P x = ∑ k ∈ Finset.range (n + 1), ∑ l ∈ Finset.range (m + 1),
        a k l * (normalizedChebyshevT k x.1 * normalizedChebyshevT l x.2) := by
  classical
  rw [mem_bivarDegreeLE_iff] at hP
  have hpow0 : ∀ s ∈ P.support, ∃ c : ℕ → ℝ, ∀ t : ℝ,
      t ^ (s 0) = ∑ k ∈ Finset.range (n + 1), c k * normalizedChebyshevT k t := by
    intro s hs
    have hs0 : (X ^ (s 0) : ℝ[X]).natDegree ≤ n := by
      rw [natDegree_X_pow]
      exact (MvPolynomial.le_degreeOf_of_mem_support 0 hs).trans hP.1
    obtain ⟨c, hc⟩ := exists_eval_eq_sum_normalizedChebyshevT n (X ^ (s 0)) hs0
    exact ⟨c, fun t ↦ by simpa using hc t⟩
  have hpow1 : ∀ s ∈ P.support, ∃ d : ℕ → ℝ, ∀ τ : ℝ,
      τ ^ (s 1) = ∑ l ∈ Finset.range (m + 1), d l * normalizedChebyshevT l τ := by
    intro s hs
    have hs1 : (X ^ (s 1) : ℝ[X]).natDegree ≤ m := by
      rw [natDegree_X_pow]
      exact (MvPolynomial.le_degreeOf_of_mem_support 1 hs).trans hP.2
    obtain ⟨d, hd⟩ := exists_eval_eq_sum_normalizedChebyshevT m (X ^ (s 1)) hs1
    exact ⟨d, fun τ ↦ by simpa using hd τ⟩
  choose c hc using fun s : P.support ↦ hpow0 s.1 s.2
  choose d hd using fun s : P.support ↦ hpow1 s.1 s.2
  refine ⟨fun k l ↦ ∑ s : P.support, P.coeff s.1 * c s k * d s l, fun x ↦ ?_⟩
  conv_lhs => rw [bivarPolyEval_def, MvPolynomial.eval_eq']
  rw [← Finset.sum_attach (s := P.support)]
  calc
    ∑ s ∈ P.support.attach, P.coeff s.1 * ∏ i : Fin 2, ![x.1, x.2] i ^ s.1 i
      = ∑ s ∈ P.support.attach,
          P.coeff s.1 *
            ((∑ k ∈ Finset.range (n + 1), c s k * normalizedChebyshevT k x.1) *
              (∑ l ∈ Finset.range (m + 1), d s l * normalizedChebyshevT l x.2)) := by
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [Fin.prod_univ_two]
          change P.coeff s.1 * (x.1 ^ s.1 0 * x.2 ^ s.1 1) = _
          rw [hc s x.1, hd s x.2]
    _ = ∑ s ∈ P.support.attach,
          ∑ k ∈ Finset.range (n + 1), ∑ l ∈ Finset.range (m + 1),
            (P.coeff s.1 * c s k * d s l) *
              (normalizedChebyshevT k x.1 * normalizedChebyshevT l x.2) := by
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun l _ ↦ by ring
    _ = ∑ k ∈ Finset.range (n + 1), ∑ l ∈ Finset.range (m + 1),
          (∑ s : P.support, P.coeff s.1 * c s k * d s l) *
            (normalizedChebyshevT k x.1 * normalizedChebyshevT l x.2) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [Finset.sum_mul]
          rfl

private lemma eLpNorm_top_bivarPolyEval_le_two (n m : ℕ) {P : MvPolynomial (Fin 2) ℝ}
    (hP : P ∈ bivarDegreeLE n m) :
    eLpNorm (bivarPolyEval P) ⊤ (measureT.prod measureT) ≤
      ENNReal.ofReal ((4 / Real.pi) * ((max 1 n * max 1 m : ℕ) : ℝ) ^ (1 / 2 : ℝ)) *
        eLpNorm (bivarPolyEval P) 2 (measureT.prod measureT) := by
  obtain ⟨a, ha⟩ := exists_bivarPolyEval_eq_sum_normalizedChebyshevT hP
  let S : Finset (ℕ × ℕ) := Finset.range (n + 1) ×ˢ Finset.range (m + 1)
  let e : ℕ × ℕ → Lp ℝ 2 (measureT.prod measureT) :=
    fun kl ↦ Lp.prodMul (normalizedChebyshevTLp ℝ kl.1) (normalizedChebyshevTLp ℝ kl.2)
  have horth : Orthonormal ℝ e :=
    orthonormal_normalizedChebyshevTLp_real.prodMul orthonormal_normalizedChebyshevTLp_real
  let v : Lp ℝ 2 (measureT.prod measureT) := ∑ kl ∈ S, a kl.1 kl.2 • e kl
  have hv_ae : ⇑v =ᵐ[measureT.prod measureT] bivarPolyEval P := by
    have hsum_ae := Lp.coeFn_finsetSum S (fun kl ↦ a kl.1 kl.2 • e kl)
    have hterm_ae : ∀ kl ∈ S,
        ∀ᵐ x ∂(measureT.prod measureT),
          (a kl.1 kl.2 • e kl) x =
            a kl.1 kl.2 * (normalizedChebyshevT kl.1 x.1 * normalizedChebyshevT kl.2 x.2) := by
      intro kl _
      have h1 := Measure.quasiMeasurePreserving_fst (ν := measureT).ae
        (coeFn_normalizedChebyshevTLp (𝕜 := ℝ) kl.1)
      have h2 := Measure.quasiMeasurePreserving_snd (μ := measureT).ae
        (coeFn_normalizedChebyshevTLp (𝕜 := ℝ) kl.2)
      filter_upwards [Lp.coeFn_smul (a kl.1 kl.2) (e kl),
        Lp.coeFn_prodMul (normalizedChebyshevTLp ℝ kl.1) (normalizedChebyshevTLp ℝ kl.2),
        h1, h2] with x hsmul hprod hx1 hx2
      rw [hsmul, Pi.smul_apply, smul_eq_mul]
      dsimp only [e]
      rw [hprod, hx1, hx2]
      simp
    rw [← Finset.eventually_all] at hterm_ae
    filter_upwards [hsum_ae, hterm_ae] with x hx hterms
    rw [hx, ha x, Finset.sum_product]
    simp only [Finset.sum_apply]
    exact Finset.sum_congr rfl fun k hk ↦ Finset.sum_congr rfl fun l hl ↦
      hterms (k, l) (Finset.mem_product.mpr ⟨hk, hl⟩)
  have hv_norm_sq : ‖v‖ ^ 2 = ∑ kl ∈ S, (a kl.1 kl.2) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, horth.inner_sum]
    exact Finset.sum_congr rfl fun kl _ ↦ by simp [sq]
  have hv_eLp : eLpNorm (bivarPolyEval P) 2 (measureT.prod measureT) = ENNReal.ofReal ‖v‖ := by
    rw [← eLpNorm_congr_ae hv_ae, Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_lt_top v).ne]
  have hpt : ∀ x ∈ Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1,
      |bivarPolyEval P x| ≤
        (4 / Real.pi) * ((max 1 n * max 1 m : ℕ) : ℝ) ^ (1 / 2 : ℝ) * ‖v‖ := by
    intro x hx
    have hcs_sq :
        |bivarPolyEval P x| ^ 2 ≤
          (∑ kl ∈ S, (a kl.1 kl.2) ^ 2) *
            (∑ kl ∈ S, (normalizedChebyshevT kl.1 x.1 * normalizedChebyshevT kl.2 x.2) ^ 2) := by
      have hsum_eq : bivarPolyEval P x =
          ∑ kl ∈ S, a kl.1 kl.2 *
            (normalizedChebyshevT kl.1 x.1 * normalizedChebyshevT kl.2 x.2) := by
        rw [ha x, Finset.sum_product]
      rw [sq_abs, hsum_eq]
      exact Finset.sum_mul_sq_le_sq_mul_sq S (fun kl ↦ a kl.1 kl.2)
        (fun kl ↦ normalizedChebyshevT kl.1 x.1 * normalizedChebyshevT kl.2 x.2)
    have hbasis_sum :
        ∑ kl ∈ S, (normalizedChebyshevT kl.1 x.1 * normalizedChebyshevT kl.2 x.2) ^ 2 ≤
          ((4 / Real.pi) * ((max 1 n * max 1 m : ℕ) : ℝ) ^ (1 / 2 : ℝ)) ^ 2 := by
      have hterm_le : ∀ kl ∈ S,
          (normalizedChebyshevT kl.1 x.1 * normalizedChebyshevT kl.2 x.2) ^ 2 ≤
            (2 / Real.pi) ^ 2 := by
        intro kl _
        have h1 := abs_normalizedChebyshevT_le_sqrt_two_div_pi kl.1 hx.1
        have h2 := abs_normalizedChebyshevT_le_sqrt_two_div_pi kl.2 hx.2
        have hmul : |normalizedChebyshevT kl.1 x.1 * normalizedChebyshevT kl.2 x.2| ≤
            Real.sqrt (2 / Real.pi) * Real.sqrt (2 / Real.pi) := by
          rw [abs_mul]
          exact mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
        rw [Real.mul_self_sqrt (by positivity)] at hmul
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hmul 2
      have hn_le : ((n + 1 : ℕ) : ℝ) ≤ 2 * ((max 1 n : ℕ) : ℝ) := by
        exact_mod_cast (show n + 1 ≤ 2 * max 1 n by omega)
      have hm_le : ((m + 1 : ℕ) : ℝ) ≤ 2 * ((max 1 m : ℕ) : ℝ) := by
        exact_mod_cast (show m + 1 ≤ 2 * max 1 m by omega)
      have hcard_le : (S.card : ℝ) ≤ 4 * ((max 1 n * max 1 m : ℕ) : ℝ) := by
        have hcard : (S.card : ℝ) = ((n + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) := by simp [S]
        rw [hcard, Nat.cast_mul]
        nlinarith
      have hrpow_sq : (((max 1 n * max 1 m : ℕ) : ℝ) ^ (1 / 2 : ℝ)) ^ 2 =
          ((max 1 n * max 1 m : ℕ) : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
        norm_num
      calc
        ∑ kl ∈ S, (normalizedChebyshevT kl.1 x.1 * normalizedChebyshevT kl.2 x.2) ^ 2
          ≤ ∑ _kl ∈ S, (2 / Real.pi) ^ 2 := Finset.sum_le_sum hterm_le
        _ = (S.card : ℝ) * (2 / Real.pi) ^ 2 := by simp [Finset.sum_const]
        _ ≤ 4 * ((max 1 n * max 1 m : ℕ) : ℝ) * (2 / Real.pi) ^ 2 :=
            mul_le_mul_of_nonneg_right hcard_le (by positivity)
        _ = ((4 / Real.pi) * ((max 1 n * max 1 m : ℕ) : ℝ) ^ (1 / 2 : ℝ)) ^ 2 := by
            rw [mul_pow, hrpow_sq]
            ring
    have hsq_le :
        |bivarPolyEval P x| ^ 2 ≤
          ((4 / Real.pi) * ((max 1 n * max 1 m : ℕ) : ℝ) ^ (1 / 2 : ℝ) * ‖v‖) ^ 2 := by
      calc
        |bivarPolyEval P x| ^ 2
          ≤ (‖v‖ ^ 2) *
              (∑ kl ∈ S, (normalizedChebyshevT kl.1 x.1 * normalizedChebyshevT kl.2 x.2) ^ 2) := by
            rwa [← hv_norm_sq] at hcs_sq
        _ ≤ (‖v‖ ^ 2) *
              (((4 / Real.pi) * ((max 1 n * max 1 m : ℕ) : ℝ) ^ (1 / 2 : ℝ)) ^ 2) :=
            mul_le_mul_of_nonneg_left hbasis_sum (sq_nonneg _)
        _ = ((4 / Real.pi) * ((max 1 n * max 1 m : ℕ) : ℝ) ^ (1 / 2 : ℝ) * ‖v‖) ^ 2 := by ring
    exact le_of_sq_le_sq hsq_le (by positivity)
  rw [eLpNorm_top_measureT_prod_of_continuous (continuous_bivarPolyEval P), hv_eLp,
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hne : ((fun x ↦ |bivarPolyEval P x|) ''
      (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1)).Nonempty :=
    ⟨|bivarPolyEval P (0, 0)|, (0, 0), ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩,
      rfl⟩
  refine csSup_le hne ?_
  rintro _ ⟨x, hx, rfl⟩
  exact hpt x hx

private lemma eLpNorm_top_bivarPolyEval_pow (P : MvPolynomial (Fin 2) ℝ) (j : ℕ) :
    eLpNorm (bivarPolyEval (P ^ j)) ⊤ (measureT.prod measureT) =
      eLpNorm (bivarPolyEval P) ⊤ (measureT.prod measureT) ^ j := by
  let Q : Set (ℝ × ℝ) := Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1
  have hQ_compact : IsCompact Q := isCompact_Icc.prod isCompact_Icc
  have hQ_ne : Q.Nonempty := ⟨(0, 0), ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
  have hcont := continuous_bivarPolyEval P
  obtain ⟨x₀, hx₀Q, hx₀max⟩ := hQ_compact.exists_isMaxOn hQ_ne hcont.abs.continuousOn
  have hsSup_P : sSup ((fun x ↦ |bivarPolyEval P x|) '' Q) = |bivarPolyEval P x₀| :=
    IsGreatest.csSup_eq ⟨⟨x₀, hx₀Q, rfl⟩, by rintro _ ⟨x, hx, rfl⟩; exact hx₀max hx⟩
  have hsSup_Pj : sSup ((fun x ↦ |bivarPolyEval (P ^ j) x|) '' Q) = |bivarPolyEval P x₀| ^ j := by
    refine IsGreatest.csSup_eq ⟨⟨x₀, hx₀Q, by simp [abs_pow]⟩, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    simp only [bivarPolyEval_pow, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hx₀max hx) j
  rw [eLpNorm_top_measureT_prod_of_continuous (continuous_bivarPolyEval (P ^ j)),
    eLpNorm_top_measureT_prod_of_continuous hcont, hsSup_Pj, hsSup_P,
    ENNReal.ofReal_pow (abs_nonneg _)]

private lemma exists_eLpNorm_top_bivarPolyEval_le {p' : ℝ≥0∞} (hp'0 : 0 < p') (hp'top : p' < ⊤) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n m : ℕ) {P : MvPolynomial (Fin 2) ℝ}, P ∈ bivarDegreeLE n m →
      eLpNorm (bivarPolyEval P) ⊤ (measureT.prod measureT) ≤
        ENNReal.ofReal (C * ((max 1 n * max 1 m : ℕ) : ℝ) ^ (p'⁻¹).toReal) *
          eLpNorm (bivarPolyEval P) p' (measureT.prod measureT) := by
  let p₀ : ℝ := p'.toReal
  have hp₀_pos : 0 < p₀ := ENNReal.toReal_pos hp'0.ne' hp'top.ne
  let j : ℕ := max 1 ⌈p₀ / 2⌉₊
  have hj1 : 1 ≤ j := le_max_left _ _
  have hp₀_le_2j : p₀ ≤ 2 * (j : ℝ) := by
    have hceil : p₀ / 2 ≤ (j : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 ⌈p₀ / 2⌉₊)
    linarith
  let C : ℝ := ((4 / Real.pi) * (j : ℝ)) ^ (2 / p₀)
  have hC_pos : 0 < C := Real.rpow_pos_of_pos (by positivity) _
  refine ⟨C, hC_pos, fun n m P hP ↦ ?_⟩
  let μ := measureT.prod measureT
  let Ltop := eLpNorm (bivarPolyEval P) ⊤ μ
  let Lp' := eLpNorm (bivarPolyEval P) p' μ
  have hLtop_fin : Ltop < ⊤ := eLpNorm_bivarPolyEval_lt_top P ⊤
  rcases eq_zero_or_pos Ltop with hL0 | hLpos
  · change Ltop ≤ _
    rw [hL0]
    exact zero_le
  have hPj_mem : P ^ j ∈ bivarDegreeLE (j * n) (j * m) := pow_mem_bivarDegreeLE hP j
  have hstep1 := eLpNorm_top_bivarPolyEval_le_two (j * n) (j * m) hPj_mem
  rw [eLpNorm_top_bivarPolyEval_pow P j] at hstep1
  have hdeg_j :
      ((max 1 (j * n) * max 1 (j * m) : ℕ) : ℝ) ^ (1 / 2 : ℝ) ≤
        (j : ℝ) * ((max 1 n * max 1 m : ℕ) : ℝ) ^ (1 / 2 : ℝ) := by
    have hjn : max 1 (j * n) ≤ j * max 1 n := by
      rcases eq_or_ne n 0 with rfl | hn0
      · simp [hj1]
      · have h1n : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
        rw [max_eq_right (Nat.mul_le_mul hj1 h1n), max_eq_right h1n]
    have hjm : max 1 (j * m) ≤ j * max 1 m := by
      rcases eq_or_ne m 0 with rfl | hm0
      · simp [hj1]
      · have h1m : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
        rw [max_eq_right (Nat.mul_le_mul hj1 h1m), max_eq_right h1m]
    have hprod : ((max 1 (j * n) * max 1 (j * m) : ℕ) : ℝ) ≤
        (j : ℝ) ^ 2 * ((max 1 n * max 1 m : ℕ) : ℝ) := by
      have hnat : max 1 (j * n) * max 1 (j * m) ≤ (j * j) * (max 1 n * max 1 m) := by
        calc
          max 1 (j * n) * max 1 (j * m)
            ≤ (j * max 1 n) * (j * max 1 m) := Nat.mul_le_mul hjn hjm
          _ = (j * j) * (max 1 n * max 1 m) := by ring
      exact_mod_cast (by simpa [sq] using hnat)
    calc
      ((max 1 (j * n) * max 1 (j * m) : ℕ) : ℝ) ^ (1 / 2 : ℝ)
        ≤ ((j : ℝ) ^ 2 * ((max 1 n * max 1 m : ℕ) : ℝ)) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) hprod (by positivity)
      _ = ((j : ℝ) ^ 2) ^ (1 / 2 : ℝ) * ((max 1 n * max 1 m : ℕ) : ℝ) ^ (1 / 2 : ℝ) :=
          Real.mul_rpow (sq_nonneg _) (Nat.cast_nonneg _)
      _ = (j : ℝ) * ((max 1 n * max 1 m : ℕ) : ℝ) ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg j)]
          norm_num
  have hPj_L2 :
      eLpNorm (bivarPolyEval (P ^ j)) 2 μ ≤
        Ltop ^ ((j : ℝ) - p₀ / 2) * Lp' ^ (p₀ / 2) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      (continuous_bivarPolyEval (P ^ j)).aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat, one_div]
    have hae_top : ∀ᵐ x ∂μ, ‖bivarPolyEval P x‖ₑ ≤ Ltop := by
      dsimp only [Ltop]
      rw [eLpNorm_exponent_top (continuous_bivarPolyEval P).aestronglyMeasurable]
      exact ae_le_eLpNormEssSup
    have hlint :
        ∫⁻ x, ‖bivarPolyEval (P ^ j) x‖ₑ ^ (2 : ℝ) ∂μ ≤
          Ltop ^ (2 * (j : ℝ) - p₀) * ∫⁻ x, ‖bivarPolyEval P x‖ₑ ^ p₀ ∂μ := by
      rw [← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by linarith) hLtop_fin.ne)]
      refine lintegral_mono_ae ?_
      filter_upwards [hae_top] with x hx
      have hpow_eq : ‖bivarPolyEval (P ^ j) x‖ₑ ^ (2 : ℝ) =
          ‖bivarPolyEval P x‖ₑ ^ (2 * (j : ℝ) - p₀) * ‖bivarPolyEval P x‖ₑ ^ p₀ := by
        rw [bivarPolyEval_pow, eNorm_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
          ← ENNReal.rpow_add_of_nonneg _ _ (by linarith) hp₀_pos.le]
        ring_nf
      rw [hpow_eq]
      exact mul_le_mul_of_nonneg_right (ENNReal.rpow_le_rpow hx (by linarith)) zero_le
    have hp'_eq : Lp' ^ p₀ = ∫⁻ x, ‖bivarPolyEval P x‖ₑ ^ p₀ ∂μ := by
      have h := eLpNorm_eq_lintegral_rpow_eNorm_toReal (μ := μ) hp'0.ne' hp'top.ne
        (continuous_bivarPolyEval P).aestronglyMeasurable
      change Lp' = (∫⁻ x, ‖bivarPolyEval P x‖ₑ ^ p₀ ∂μ) ^ (1 / p₀) at h
      rw [h, ← ENNReal.rpow_mul, one_div_mul_cancel hp₀_pos.ne', ENNReal.rpow_one]
    calc
      (∫⁻ x, ‖bivarPolyEval (P ^ j) x‖ₑ ^ (2 : ℝ) ∂μ) ^ (2 : ℝ)⁻¹
        ≤ (Ltop ^ (2 * (j : ℝ) - p₀) * Lp' ^ p₀) ^ (2 : ℝ)⁻¹ := by
          rw [hp'_eq]
          exact ENNReal.rpow_le_rpow hlint (by positivity)
      _ = (Ltop ^ (2 * (j : ℝ) - p₀)) ^ (2 : ℝ)⁻¹ * (Lp' ^ p₀) ^ (2 : ℝ)⁻¹ :=
          ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
      _ = Ltop ^ ((j : ℝ) - p₀ / 2) * Lp' ^ (p₀ / 2) := by
          rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
          congr 2
          ring
  let K : ℝ := (4 / Real.pi) * (j : ℝ) * ((max 1 n * max 1 m : ℕ) : ℝ) ^ (1 / 2 : ℝ)
  have hK_pos : 0 < K := by
    have _hmax_pos : (0 : ℝ) < ((max 1 n * max 1 m : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_pos (lt_of_lt_of_le zero_lt_one (le_max_left 1 n))
        (lt_of_lt_of_le zero_lt_one (le_max_left 1 m))
    positivity
  have hcomb :
      Ltop ^ (p₀ / 2) * Ltop ^ ((j : ℝ) - p₀ / 2) ≤
        (ENNReal.ofReal K * Lp' ^ (p₀ / 2)) * Ltop ^ ((j : ℝ) - p₀ / 2) := by
    have hsplit : Ltop ^ j = Ltop ^ (p₀ / 2) * Ltop ^ ((j : ℝ) - p₀ / 2) := by
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_add _ _ hLpos.ne' hLtop_fin.ne]
      ring_nf
    rw [← hsplit]
    calc
      Ltop ^ j
        ≤ ENNReal.ofReal
            ((4 / Real.pi) * ((max 1 (j * n) * max 1 (j * m) : ℕ) : ℝ) ^ (1 / 2 : ℝ)) *
            eLpNorm (bivarPolyEval (P ^ j)) 2 μ := hstep1
      _ ≤ ENNReal.ofReal K * (Ltop ^ ((j : ℝ) - p₀ / 2) * Lp' ^ (p₀ / 2)) := by
          refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) hPj_L2
          have := mul_le_mul_of_nonneg_left hdeg_j (by positivity : (0 : ℝ) ≤ 4 / Real.pi)
          linarith
      _ = (ENNReal.ofReal K * Lp' ^ (p₀ / 2)) * Ltop ^ ((j : ℝ) - p₀ / 2) := by ring
  have hfactor_ne0 : Ltop ^ ((j : ℝ) - p₀ / 2) ≠ 0 :=
    (ENNReal.rpow_pos hLpos hLtop_fin.ne).ne'
  have hfactor_netop : Ltop ^ ((j : ℝ) - p₀ / 2) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by linarith) hLtop_fin.ne
  have hcancel : Ltop ^ (p₀ / 2) ≤ ENNReal.ofReal K * Lp' ^ (p₀ / 2) :=
    (ENNReal.mul_le_mul_iff_left hfactor_ne0 hfactor_netop).1 hcomb
  have hrpow := ENNReal.rpow_le_rpow hcancel (by positivity : 0 ≤ 2 / p₀)
  have hexp_cancel : p₀ / 2 * (2 / p₀) = 1 := by field_simp [hp₀_pos.ne']
  rw [← ENNReal.rpow_mul, hexp_cancel, ENNReal.rpow_one,
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul, hexp_cancel,
    ENNReal.rpow_one, ENNReal.ofReal_rpow_of_pos hK_pos] at hrpow
  have hK_pow : K ^ (2 / p₀) = C * ((max 1 n * max 1 m : ℕ) : ℝ) ^ (p'⁻¹).toReal := by
    rw [ENNReal.toReal_inv, ← one_div, Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul (Nat.cast_nonneg _)]
    congr 2
    ring
  rwa [hK_pow] at hrpow

/-- **Bivariate Chebyshev Nikolskii Inequality** (`0 < p' ≤ q ≤ ∞`): there exists `C > 0`
depending only on `(p', q)` such that for all coordinate degrees `(n, m)` and every polynomial
`P ∈ bivarDegreeLE n m`, the `L^q(measureT × measureT)` norm of `bivarPolyEval P` is bounded by
`C * (max 1 n * max 1 m) ^ (1 / p' - 1 / q)` times its `L^{p'}(measureT × measureT)` norm. -/
theorem exists_eLpNorm_bivarPolyEval_le {p' q : ℝ≥0∞} (hp' : 0 < p') (hpq : p' ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n m : ℕ) {P : MvPolynomial (Fin 2) ℝ}, P ∈ bivarDegreeLE n m →
      eLpNorm (bivarPolyEval P) q (measureT.prod measureT) ≤
        ENNReal.ofReal (C * ((max 1 n * max 1 m : ℕ) : ℝ) ^ ((p'⁻¹).toReal - (q⁻¹).toReal)) *
          eLpNorm (bivarPolyEval P) p' (measureT.prod measureT) := by
  rcases hpq.eq_or_lt with rfl | hpq_lt
  · refine ⟨1, one_pos, fun n m P _ ↦ ?_⟩
    simp
  have hp'_lt_top : p' < ⊤ := hpq_lt.trans_le le_top
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_eLpNorm_top_bivarPolyEval_le hp' hp'_lt_top
  rcases eq_top_or_lt_top q with rfl | hq_lt_top
  · refine ⟨C₀, hC₀_pos, fun n m P hP ↦ ?_⟩
    simpa using hC₀ n m hP
  let p₀ : ℝ := p'.toReal
  let q₀ : ℝ := q.toReal
  have hp₀_pos : 0 < p₀ := ENNReal.toReal_pos hp'.ne' hp'_lt_top.ne
  have hq₀_pos : 0 < q₀ := ENNReal.toReal_pos (hp'.trans hpq_lt).ne' hq_lt_top.ne
  have hp₀q₀ : p₀ < q₀ := (ENNReal.toReal_lt_toReal hp'_lt_top.ne hq_lt_top.ne).mpr hpq_lt
  let θ : ℝ := 1 - p₀ / q₀
  have hθ_pos : 0 < θ := sub_pos.mpr ((div_lt_one hq₀_pos).mpr hp₀q₀)
  refine ⟨C₀ ^ θ, Real.rpow_pos_of_pos hC₀_pos _, fun n m P hP ↦ ?_⟩
  let μ := measureT.prod measureT
  let Ltop := eLpNorm (bivarPolyEval P) ⊤ μ
  let Lp' := eLpNorm (bivarPolyEval P) p' μ
  have hLtop_fin : Ltop < ⊤ := eLpNorm_bivarPolyEval_lt_top P ⊤
  have hae_top : ∀ᵐ x ∂μ, ‖bivarPolyEval P x‖ₑ ≤ Ltop := by
    dsimp only [Ltop]
    rw [eLpNorm_exponent_top (continuous_bivarPolyEval P).aestronglyMeasurable]
    exact ae_le_eLpNormEssSup
  have hlint :
      ∫⁻ x, ‖bivarPolyEval P x‖ₑ ^ q₀ ∂μ ≤
        Ltop ^ (q₀ - p₀) * ∫⁻ x, ‖bivarPolyEval P x‖ₑ ^ p₀ ∂μ := by
    rw [← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by linarith) hLtop_fin.ne)]
    refine lintegral_mono_ae ?_
    filter_upwards [hae_top] with x hx
    have hsplit : ‖bivarPolyEval P x‖ₑ ^ q₀ =
        ‖bivarPolyEval P x‖ₑ ^ (q₀ - p₀) * ‖bivarPolyEval P x‖ₑ ^ p₀ := by
      rw [← ENNReal.rpow_add_of_nonneg _ _ (by linarith) hp₀_pos.le]
      ring_nf
    rw [hsplit]
    exact mul_le_mul_of_nonneg_right (ENNReal.rpow_le_rpow hx (by linarith)) zero_le
  have hp'_eq : Lp' ^ p₀ = ∫⁻ x, ‖bivarPolyEval P x‖ₑ ^ p₀ ∂μ := by
    have h := eLpNorm_eq_lintegral_rpow_eNorm_toReal (μ := μ) hp'.ne' hp'_lt_top.ne
      (continuous_bivarPolyEval P).aestronglyMeasurable
    change Lp' = (∫⁻ x, ‖bivarPolyEval P x‖ₑ ^ p₀ ∂μ) ^ (1 / p₀) at h
    rw [h, ← ENNReal.rpow_mul, one_div_mul_cancel hp₀_pos.ne', ENNReal.rpow_one]
  have hinterp : eLpNorm (bivarPolyEval P) q μ ≤ Ltop ^ θ * Lp' ^ (p₀ / q₀) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (hp'.trans hpq_lt).ne' hq_lt_top.ne
      (continuous_bivarPolyEval P).aestronglyMeasurable]
    calc
      (∫⁻ x, ‖bivarPolyEval P x‖ₑ ^ q₀ ∂μ) ^ (1 / q₀)
        ≤ (Ltop ^ (q₀ - p₀) * Lp' ^ p₀) ^ (1 / q₀) := by
          rw [hp'_eq]
          exact ENNReal.rpow_le_rpow hlint (by positivity)
      _ = (Ltop ^ (q₀ - p₀)) ^ (1 / q₀) * (Lp' ^ p₀) ^ (1 / q₀) :=
          ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
      _ = Ltop ^ θ * Lp' ^ (p₀ / q₀) := by
          rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
          congr 2
          · simp only [θ]
            field_simp [hq₀_pos.ne']
          · ring
  let N : ℝ := ((max 1 n * max 1 m : ℕ) : ℝ)
  have hN_pos : 0 < N := by
    dsimp only [N]
    exact_mod_cast Nat.mul_pos (lt_of_lt_of_le zero_lt_one (le_max_left 1 n))
      (lt_of_lt_of_le zero_lt_one (le_max_left 1 m))
  have htop_bound : Ltop ≤ ENNReal.ofReal (C₀ * N ^ (p'⁻¹).toReal) * Lp' := hC₀ n m hP
  calc
    eLpNorm (bivarPolyEval P) q μ
      ≤ Ltop ^ θ * Lp' ^ (p₀ / q₀) := hinterp
    _ ≤ (ENNReal.ofReal (C₀ * N ^ (p'⁻¹).toReal) * Lp') ^ θ * Lp' ^ (p₀ / q₀) :=
        mul_le_mul_of_nonneg_right (ENNReal.rpow_le_rpow htop_bound hθ_pos.le) zero_le
    _ = ENNReal.ofReal (C₀ * N ^ (p'⁻¹).toReal) ^ θ * (Lp' ^ θ * Lp' ^ (p₀ / q₀)) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hθ_pos.le, mul_assoc]
    _ = ENNReal.ofReal ((C₀ * N ^ (p'⁻¹).toReal) ^ θ) * Lp' := by
        rw [ENNReal.ofReal_rpow_of_pos (by positivity),
          ← ENNReal.rpow_add_of_nonneg _ _ hθ_pos.le (by positivity)]
        have hsum : θ + p₀ / q₀ = 1 := by simp [θ]
        rw [hsum, ENNReal.rpow_one]
    _ = ENNReal.ofReal (C₀ ^ θ * N ^ ((p'⁻¹).toReal - (q⁻¹).toReal)) * Lp' := by
        congr 2
        rw [Real.mul_rpow hC₀_pos.le (by positivity), ← Real.rpow_mul hN_pos.le]
        congr 1
        have hp_inv : (p'⁻¹).toReal = 1 / p₀ := by rw [ENNReal.toReal_inv, one_div]
        have hq_inv : (q⁻¹).toReal = 1 / q₀ := by rw [ENNReal.toReal_inv, one_div]
        rw [hp_inv, hq_inv]
        simp only [θ]
        field_simp [hp₀_pos.ne', hq₀_pos.ne']

/-- Real-valued (`toReal`) form of the bivariate Chebyshev Nikolskii inequality for
`0 < p' ≤ q ≤ ∞`. -/
theorem exists_toReal_eLpNorm_bivarPolyEval_le {p' q : ℝ≥0∞} (hp' : 0 < p') (hpq : p' ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n m : ℕ) {P : MvPolynomial (Fin 2) ℝ}, P ∈ bivarDegreeLE n m →
      (eLpNorm (bivarPolyEval P) q (measureT.prod measureT)).toReal ≤
        C * ((max 1 n * max 1 m : ℕ) : ℝ) ^ ((p'⁻¹).toReal - (q⁻¹).toReal) *
          (eLpNorm (bivarPolyEval P) p' (measureT.prod measureT)).toReal := by
  obtain ⟨C, hC_pos, hC⟩ := exists_eLpNorm_bivarPolyEval_le hp' hpq
  refine ⟨C, hC_pos, fun n m P hP ↦ ?_⟩
  have hcoef_nonneg : 0 ≤ C * ((max 1 n * max 1 m : ℕ) : ℝ) ^ ((p'⁻¹).toReal - (q⁻¹).toReal) :=
    mul_nonneg hC_pos.le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hfin_p : eLpNorm (bivarPolyEval P) p' (measureT.prod measureT) ≠ ⊤ :=
    (eLpNorm_bivarPolyEval_lt_top P p').ne
  have hfin_rhs :
      ENNReal.ofReal (C * ((max 1 n * max 1 m : ℕ) : ℝ) ^ ((p'⁻¹).toReal - (q⁻¹).toReal)) *
        eLpNorm (bivarPolyEval P) p' (measureT.prod measureT) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin_p
  have hmono := ENNReal.toReal_mono hfin_rhs (hC n m hP)
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hcoef_nonneg] at hmono

/-- Sharpness of the clamped degree factor `max 1 n * max 1 m` in the bivariate Chebyshev Nikolskii
inequality: replacing it with the unclamped product `n * m` fails on `bivarDegreeLE 1 0` for the
coordinate polynomial `P = X_0`. -/
theorem not_exists_bivarPolyEval_nikolskii_unclamped :
    ¬ ∃ C : ℝ, ∀ (n m : ℕ) {P : MvPolynomial (Fin 2) ℝ}, P ∈ bivarDegreeLE n m →
      eLpNorm (bivarPolyEval P) ⊤ (measureT.prod measureT) ≤
        ENNReal.ofReal (C * (n * m : ℝ) ^ (1 / 2 : ℝ)) *
          eLpNorm (bivarPolyEval P) 2 (measureT.prod measureT) := by
  rintro ⟨C, hC⟩
  let P : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 0
  have hP_mem : P ∈ bivarDegreeLE 1 0 := by
    rw [mem_bivarDegreeLE_iff]
    simp [P, MvPolynomial.degreeOf_X]
  have hspec := hC 1 0 hP_mem
  have hrhs : ENNReal.ofReal (C * ((1 : ℕ) * (0 : ℕ) : ℝ) ^ (1 / 2 : ℝ)) *
      eLpNorm (bivarPolyEval P) 2 (measureT.prod measureT) = 0 := by simp
  rw [hrhs] at hspec
  have heval : bivarPolyEval P = fun x : ℝ × ℝ ↦ x.1 := by
    funext x
    simp [P, bivarPolyEval_def]
  rw [heval, eLpNorm_top_measureT_prod_of_continuous continuous_fst] at hspec
  let Q : Set (ℝ × ℝ) := Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1
  have hbdd : BddAbove ((fun x : ℝ × ℝ ↦ |x.1|) '' Q) :=
    ((isCompact_Icc.prod isCompact_Icc).image continuous_fst.abs).bddAbove
  have hmem : (1 : ℝ) ∈ (fun x : ℝ × ℝ ↦ |x.1|) '' Q :=
    ⟨(1, 0), ⟨⟨by norm_num, le_rfl⟩, ⟨by norm_num, by norm_num⟩⟩, by norm_num⟩
  have h1le : (1 : ℝ) ≤ sSup ((fun x : ℝ × ℝ ↦ |x.1|) '' Q) := le_csSup hbdd hmem
  have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (sSup ((fun x : ℝ × ℝ ↦ |x.1|) '' Q)) :=
    ENNReal.ofReal_pos.mpr (lt_of_lt_of_le zero_lt_one h1le)
  exact not_lt_of_ge hspec hpos

end BivarNikolskii

end PaperLib.Polynomial.Chebyshev
