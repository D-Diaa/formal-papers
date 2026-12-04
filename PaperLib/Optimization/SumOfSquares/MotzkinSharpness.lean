module

public import PaperLib.Optimization.SumOfSquares.GramMatrix

import PaperLib.Optimization.SumOfSquares.SOSConvex
import Mathlib.Analysis.Polynomial.Basic

/-!
# Motzkin's Bivariate Degree-6 Non-SOS Polynomial and Hilbert Sharpness

This module establishes the sharpness of Hilbert's 1888 theorem in bivariate degree `6` via
Motzkin's polynomial
`motzkinBivariate = X 0 ^ 4 * X 1 ^ 2 + X 0 ^ 2 * X 1 ^ 4 - 3 * X 0 ^ 2 * X 1 ^ 2 + 1`:

- `motzkinBivariate`, `motzkinBivariate_def`: Motzkin's degree-6 polynomial over `ℝ`.
- `eval_motzkinBivariate_nonneg`: global nonnegativity of `motzkinBivariate` on `ℝ²`.
- `not_isSumSq_motzkinBivariate`: proof via degree-exact SOS descent
  (`isBoundedDegreeSOS_of_isSumSq_of_totalDegree_le`) that `motzkinBivariate` is not a sum of
  squares in `MvPolynomial (Fin 2) ℝ`.

## Main declarations

- `Optimization.SumOfSquares.motzkinBivariate`,
  `Optimization.SumOfSquares.motzkinBivariate_def`,
  `Optimization.SumOfSquares.eval_motzkinBivariate_nonneg`,
  `Optimization.SumOfSquares.not_isSumSq_motzkinBivariate`.
-/

@[expose] public section

open MvPolynomial

namespace Optimization.SumOfSquares

section MotzkinSharpness

/-- **Motzkin's bivariate degree-6 polynomial**
`X 0 ^ 4 * X 1 ^ 2 + X 0 ^ 2 * X 1 ^ 4 - 3 * X 0 ^ 2 * X 1 ^ 2 + 1` over `ℝ`, demonstrating that
Hilbert's 1888 theorem fails in bivariate degree `6`. -/
noncomputable def motzkinBivariate : MvPolynomial (Fin 2) ℝ :=
  X 0 ^ 4 * X 1 ^ 2 + X 0 ^ 2 * X 1 ^ 4 - 3 * X 0 ^ 2 * X 1 ^ 2 + 1

/-- Definitional formula for `Optimization.SumOfSquares.motzkinBivariate`. -/
theorem motzkinBivariate_def :
    motzkinBivariate = X 0 ^ 4 * X 1 ^ 2 + X 0 ^ 2 * X 1 ^ 4 - 3 * X 0 ^ 2 * X 1 ^ 2 + 1 := rfl

/-- Motzkin's polynomial `motzkinBivariate` is everywhere nonnegative on `ℝ²`. -/
theorem eval_motzkinBivariate_nonneg (x : Fin 2 → ℝ) : 0 ≤ eval x motzkinBivariate := by
  simp only [motzkinBivariate_def, map_add, map_sub, map_mul, map_pow, map_ofNat, map_one, eval_X]
  set a : ℝ := x 0 ^ 2
  set b : ℝ := x 1 ^ 2
  have ha : 0 ≤ a := sq_nonneg _
  have hb : 0 ≤ b := sq_nonneg _
  have hrew : x 0 ^ 4 * x 1 ^ 2 + x 0 ^ 2 * x 1 ^ 4 - 3 * x 0 ^ 2 * x 1 ^ 2 + 1 =
      a ^ 2 * b + a * b ^ 2 - 3 * a * b + 1 := by dsimp [a, b]; ring
  rw [hrew]
  rcases eq_or_lt_of_le hb with hb0 | hb_pos
  · rw [← hb0]; norm_num
  · by_cases hb3 : 3 ≤ b
    · have : a ^ 2 * b + a * b ^ 2 - 3 * a * b + 1 = a ^ 2 * b + a * b * (b - 3) + 1 := by ring
      rw [this]; nlinarith [mul_nonneg ha hb, mul_nonneg (mul_nonneg ha hb) (sub_nonneg.mpr hb3)]
    · push Not at hb3
      have hmul : 4 * b * (a ^ 2 * b + a * b ^ 2 - 3 * a * b + 1) =
          (2 * b * a + b * (b - 3)) ^ 2 + b * (b - 1) ^ 2 * (4 - b) := by ring
      have hnn : 0 ≤ 4 * b * (a ^ 2 * b + a * b ^ 2 - 3 * a * b + 1) := by
        rw [hmul]
        exact add_nonneg (sq_nonneg _)
          (mul_nonneg (mul_nonneg hb_pos.le (sq_nonneg _)) (by linarith))
      exact nonneg_of_mul_nonneg_right hnn (by linarith)

/-- **Sharpness of Hilbert's 1888 Theorem**: Motzkin's degree-6 bivariate polynomial
`motzkinBivariate` is globally nonnegative on `ℝ²` (`eval_motzkinBivariate_nonneg`) yet is not a
sum of squares (`¬ IsSumSq motzkinBivariate`). -/
theorem not_isSumSq_motzkinBivariate : ¬ IsSumSq motzkinBivariate := by
  intro hsos
  have hdeg_m : motzkinBivariate.totalDegree ≤ 2 * 3 := by
    rw [motzkinBivariate_def]
    refine (totalDegree_add _ _).trans (max_le ?_ (by simp))
    rw [sub_eq_add_neg, neg_eq_neg_one_mul, show (-1 : MvPolynomial (Fin 2) ℝ) = C (-1) by simp]
    refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · refine (totalDegree_add _ _).trans (max_le ?_ ?_)
      · have h1 : ((X 0 : MvPolynomial (Fin 2) ℝ) ^ 4).totalDegree ≤ 4 :=
          (totalDegree_pow _ _).trans (by simp)
        have h2 : ((X 1 : MvPolynomial (Fin 2) ℝ) ^ 2).totalDegree ≤ 2 :=
          (totalDegree_pow _ _).trans (by simp)
        exact ((totalDegree_mul _ _).trans (Nat.add_le_add h1 h2)).trans (by decide)
      · have h1 : ((X 0 : MvPolynomial (Fin 2) ℝ) ^ 2).totalDegree ≤ 2 :=
          (totalDegree_pow _ _).trans (by simp)
        have h2 : ((X 1 : MvPolynomial (Fin 2) ℝ) ^ 4).totalDegree ≤ 4 :=
          (totalDegree_pow _ _).trans (by simp)
        exact ((totalDegree_mul _ _).trans (Nat.add_le_add h1 h2)).trans (by decide)
    · refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, zero_add]
      have h3_deg : (3 : MvPolynomial (Fin 2) ℝ).totalDegree = 0 := by
        rw [show (3 : MvPolynomial (Fin 2) ℝ) = C 3 from (map_ofNat C 3).symm, totalDegree_C]
      have h_3x0 : (3 * (X 0 : MvPolynomial (Fin 2) ℝ) ^ 2).totalDegree ≤ 2 := by
        refine (totalDegree_mul _ _).trans ?_
        rw [h3_deg, zero_add]
        exact (totalDegree_pow _ _).trans (by simp)
      have h_x1 : ((X 1 : MvPolynomial (Fin 2) ℝ) ^ 2).totalDegree ≤ 2 :=
        (totalDegree_pow _ _).trans (by simp)
      exact ((totalDegree_mul _ _).trans (Nat.add_le_add h_3x0 h_x1)).trans (by decide)
  obtain ⟨k, h, hdeg, hsum⟩ := isBoundedDegreeSOS_of_isSumSq_of_totalDegree_le hsos hdeg_m
  let bideg : ℕ → ℕ → Fin 2 →₀ ℕ := fun a b ↦ Finsupp.single 0 a + Finsupp.single 1 b
  have hbideg_app : ∀ a b : ℕ, bideg a b 0 = a ∧ bideg a b 1 = b := fun a b ↦
    ⟨by simp [bideg], by simp [bideg]⟩
  have heq_bideg : ∀ m : Fin 2 →₀ ℕ, m = bideg (m 0) (m 1) := fun m ↦ by
    ext i; fin_cases i <;> simp [bideg]
  have hconst_of_bdd : ∀ P : Polynomial ℝ, (∀ t : ℝ, P.eval t ^ 2 ≤ 1) → P.natDegree = 0 :=
    fun P hP ↦ by
      by_contra hne
      have hdeg_pos : 0 < P.degree :=
        Polynomial.natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero hne)
      obtain ⟨t, ht⟩ := ((Polynomial.abs_tendsto_atTop hdeg_pos).eventually_gt_atTop 2).exists
      have hsq : 4 < P.eval t ^ 2 := by nlinarith [sq_abs (P.eval t)]
      linarith [hP t]
  have hcoeff_axis : ∀ (j : Fin k) (v : Fin 2 → Polynomial ℝ) (pt : ℝ → Fin 2 → ℝ) (idx_v : ℕ),
      (∀ t, eval (pt t) motzkinBivariate = 1) →
      (∀ t, (aeval v (h j)).eval t = eval (pt t) (h j)) →
      1 ≤ idx_v → (aeval v (h j)).coeff idx_v = 0 := fun j v pt a hm1 hP_ev ha ↦ by
    have hP_bdd : ∀ t : ℝ, (aeval v (h j)).eval t ^ 2 ≤ 1 := fun t ↦ by
      rw [hP_ev t]
      have hle : eval (pt t) (h j) ^ 2 ≤ ∑ i : Fin k, eval (pt t) (h i) ^ 2 :=
        Finset.single_le_sum (f := fun i : Fin k ↦ eval (pt t) (h i) ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
      have hsum_ev : ∑ i : Fin k, eval (pt t) (h i) ^ 2 = 1 := by
        have := congrArg (eval (pt t)) hsum
        simpa only [hm1 t, map_sum, map_pow] using this.symm
      linarith
    have hP_deg0 : (aeval v (h j)).natDegree = 0 := hconst_of_bdd _ hP_bdd
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hcoeff_axis0 : ∀ (j : Fin k) (a : ℕ), 1 ≤ a → (h j).coeff (bideg a 0) = 0 := fun j a ha ↦ by
    have h0 := hcoeff_axis j ![Polynomial.X, 0] (fun t ↦ ![t, 0]) a
      (fun t ↦ by simp [motzkinBivariate_def])
      (fun t ↦ by
        have hcomp : (Polynomial.aeval t).comp (aeval ![Polynomial.X, (0 : Polynomial ℝ)]) =
            aeval ![t, 0] := algHom_ext fun i ↦ by fin_cases i <;> simp
        exact AlgHom.congr_fun hcomp (h j)) ha
    have hP_coeff : (aeval ![Polynomial.X, (0 : Polynomial ℝ)] (h j)).coeff a =
        (h j).coeff (bideg a 0) := by
      change Polynomial.lcoeff ℝ a (aeval ![Polynomial.X, (0 : Polynomial ℝ)] (h j)) = _
      conv_lhs => rw [(h j).as_sum, map_sum, map_sum]
      rw [Finset.sum_eq_single (bideg a 0)]
      · simp only [Polynomial.lcoeff_apply, aeval_monomial, Polynomial.algebraMap_eq,
          Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two,
          (hbideg_app a 0).1, (hbideg_app a 0).2, Matrix.cons_val_zero, Matrix.cons_val_one,
          pow_zero, mul_one, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ↓reduceIte]
      · intro s _ hne
        simp only [Polynomial.lcoeff_apply, aeval_monomial, Polynomial.algebraMap_eq,
          Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        by_cases hs1 : s 1 = 0
        · have hs0_ne : s 0 ≠ a := fun hs0 ↦ hne (by rw [heq_bideg s, hs0, hs1])
          simp [hs1, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Ne.symm hs0_ne]
        · simp [zero_pow hs1]
      · intro hnot
        simp [notMem_support_iff.mp hnot]
    exact hP_coeff.symm.trans h0
  have hcoeff_axis1 : ∀ (j : Fin k) (b : ℕ), 1 ≤ b → (h j).coeff (bideg 0 b) = 0 := fun j b hb ↦ by
    have h0 := hcoeff_axis j ![0, Polynomial.X] (fun t ↦ ![0, t]) b
      (fun t ↦ by simp [motzkinBivariate_def])
      (fun t ↦ by
        have hcomp : (Polynomial.aeval t).comp (aeval ![(0 : Polynomial ℝ), Polynomial.X]) =
            aeval ![0, t] := algHom_ext fun i ↦ by fin_cases i <;> simp
        exact AlgHom.congr_fun hcomp (h j)) hb
    have hP_coeff : (aeval ![(0 : Polynomial ℝ), Polynomial.X] (h j)).coeff b =
        (h j).coeff (bideg 0 b) := by
      change Polynomial.lcoeff ℝ b (aeval ![(0 : Polynomial ℝ), Polynomial.X] (h j)) = _
      conv_lhs => rw [(h j).as_sum, map_sum, map_sum]
      rw [Finset.sum_eq_single (bideg 0 b)]
      · simp only [Polynomial.lcoeff_apply, aeval_monomial, Polynomial.algebraMap_eq,
          Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two,
          (hbideg_app 0 b).1, (hbideg_app 0 b).2, Matrix.cons_val_zero, Matrix.cons_val_one,
          pow_zero, one_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ↓reduceIte, mul_one]
      · intro s _ hne
        simp only [Polynomial.lcoeff_apply, aeval_monomial, Polynomial.algebraMap_eq,
          Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        by_cases hs0 : s 0 = 0
        · have hs1_ne : s 1 ≠ b := fun hs1 ↦ hne (by rw [heq_bideg s, hs0, hs1])
          simp [hs0, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Ne.symm hs1_ne]
        · simp [zero_pow hs0]
      · intro hnot
        simp [notMem_support_iff.mp hnot]
    exact hP_coeff.symm.trans h0
  have hcoeff_sq22 : ∀ j : Fin k, (h j ^ 2).coeff (bideg 2 2) = (h j).coeff (bideg 1 1) ^ 2 :=
    fun j ↦ by
      rw [sq, coeff_mul, sq]
      rw [Finset.sum_eq_single (bideg 1 1, bideg 1 1)]
      · intro p hp hne
        rw [Finset.mem_antidiagonal] at hp
        have h0s : p.1 0 + p.2 0 = 2 := by
          have := DFunLike.congr_fun hp 0
          simpa [(hbideg_app 2 2).1] using this
        have h1s : p.1 1 + p.2 1 = 2 := by
          have := DFunLike.congr_fun hp 1
          simpa [(hbideg_app 2 2).2] using this
        have hnot11 : ¬(p.1 0 = 1 ∧ p.1 1 = 1) := fun ⟨h0, h1⟩ ↦ hne <| by
          have hp1 : p.1 = bideg 1 1 := by rw [heq_bideg p.1, h0, h1]
          have hp2 : p.2 = bideg 1 1 := by
            have h20 : p.2 0 = 1 := by omega
            have h21 : p.2 1 = 1 := by omega
            rw [heq_bideg p.2, h20, h21]
          exact Prod.ext hp1 hp2
        have hcases :
            (p.1 0 = 2 ∧ p.1 1 = 2) ∨ (p.2 0 = 2 ∧ p.2 1 = 2) ∨
            (p.1 1 = 0 ∧ 1 ≤ p.1 0) ∨ (p.2 1 = 0 ∧ 1 ≤ p.2 0) ∨
            (p.1 0 = 0 ∧ 1 ≤ p.1 1) ∨ (p.2 0 = 0 ∧ 1 ≤ p.2 1) := by omega
        rcases hcases with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨hb, ha⟩ | ⟨hb, ha⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
        · have hlt : (h j).totalDegree < p.1.degree := by
            have hdp : p.1.degree = 4 := by
              rw [Finsupp.degree_eq_sum, Fin.sum_univ_two]; omega
            exact (hdeg j).trans_lt (by omega)
          rw [coeff_eq_zero_of_totalDegree_lt hlt, zero_mul]
        · have hlt : (h j).totalDegree < p.2.degree := by
            have hdp : p.2.degree = 4 := by
              rw [Finsupp.degree_eq_sum, Fin.sum_univ_two]; omega
            exact (hdeg j).trans_lt (by omega)
          rw [coeff_eq_zero_of_totalDegree_lt hlt, mul_zero]
        · rw [heq_bideg p.1, hb, hcoeff_axis0 j _ ha, zero_mul]
        · rw [heq_bideg p.2, hb, hcoeff_axis0 j _ ha, mul_zero]
        · rw [heq_bideg p.1, ha, hcoeff_axis1 j _ hb, zero_mul]
        · rw [heq_bideg p.2, ha, hcoeff_axis1 j _ hb, mul_zero]
      · intro hnot
        exfalso; apply hnot
        rw [Finset.mem_antidiagonal]
        ext i; fin_cases i <;> simp [bideg]
  have hm22 : motzkinBivariate.coeff (bideg 2 2) = -3 := by
    have hmon : ∀ a b : ℕ, (X 0 ^ a * X 1 ^ b : MvPolynomial (Fin 2) ℝ) = monomial (bideg a b) 1 :=
      fun a b ↦ by rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, mul_one]
    have h3 : (3 * X 0 ^ 2 * X 1 ^ 2 : MvPolynomial (Fin 2) ℝ) = monomial (bideg 2 2) 3 := by
      have hC3 : (3 : MvPolynomial (Fin 2) ℝ) = C 3 := (map_ofNat C 3).symm
      rw [mul_assoc, hmon 2 2, hC3, C_mul_monomial, mul_one]
    have h1 : (1 : MvPolynomial (Fin 2) ℝ) = monomial (bideg 0 0) 1 := by simp [bideg]
    have hne42 : bideg 4 2 ≠ bideg 2 2 := fun h ↦ by
      have := DFunLike.congr_fun h 0; rw [(hbideg_app 4 2).1, (hbideg_app 2 2).1] at this; omega
    have hne24 : bideg 2 4 ≠ bideg 2 2 := fun h ↦ by
      have := DFunLike.congr_fun h 1; rw [(hbideg_app 2 4).2, (hbideg_app 2 2).2] at this; omega
    have hne00 : bideg 0 0 ≠ bideg 2 2 := fun h ↦ by
      have := DFunLike.congr_fun h 0; rw [(hbideg_app 0 0).1, (hbideg_app 2 2).1] at this; omega
    change coeffAddMonoidHom (bideg 2 2) motzkinBivariate = -3
    rw [motzkinBivariate_def, hmon 4 2, hmon 2 4, h3, h1]
    simp only [map_add, map_sub, coeffAddMonoidHom_apply, coeff_monomial, hne42, hne24, hne00,
      ↓reduceIte]
    norm_num
  have hsum22 : motzkinBivariate.coeff (bideg 2 2) = ∑ j : Fin k, (h j).coeff (bideg 1 1) ^ 2 := by
    have := congrArg (coeffAddMonoidHom (bideg 2 2)) hsum
    simp only [map_sum, coeffAddMonoidHom_apply, hcoeff_sq22] at this
    exact this
  have hnn : (0 : ℝ) ≤ ∑ j : Fin k, (h j).coeff (bideg 1 1) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  linarith

end MotzkinSharpness

end Optimization.SumOfSquares
