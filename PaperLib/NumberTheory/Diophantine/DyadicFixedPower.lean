module

public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Set.Finite.Basic

import PaperLib.NumberTheory.Diophantine.BinomialPade
import PaperLib.NumberTheory.Diophantine.DyadicSubspace
import PaperLib.NumberTheory.Diophantine.LacunaryPowerPoly
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Fixed-Exponent Finiteness for Four-Binary-Digit Powers

This module proves the fixed-prime-exponent Corvaja–Zannier finiteness theorem
`Nat.finite_four_binary_digit_pow_of_prime`: for every prime `q`, only finitely many ordered
triples `(a, b, c)` with `0 < a < b < c` satisfy `z ^ q = 1 + 2 ^ a + 2 ^ b + 2 ^ c` for some odd
`z : ℕ`.

The exponent domain `0 < a < b < c` is covered by three regimes with gap parameter
`θ = 1 / (16 * q)`:

1. **Middle-clump regime** (`16 * q * a < c` and `16 * q * (c - b) < c`):
   * bounded `a ≤ 64 * (q + 4)` reduces to `2`-adic Roth–Ridout finiteness
     (`PaperLib.Nat.finite_setOf_odd_padicNorm_two_pow_sub_le`);
   * large `a > 64 * (q + 4)` has **no** solutions at all
     (`Nat.not_odd_pow_eq_four_binary_digits_middle_clump`), ruled out unconditionally by
     non-diagonal Jacobi binomial Padé approximants (`Nat.dyadic_binomialPade_obstruction_odd`,
     `Nat.dyadic_binomialPade_obstruction_sq`).
2. **Archimedean large-top-gap regime** (`c ≤ 16 * q * (c - b)`): degree-`64 * q` binomial
   truncation around `2 ^ c` combined with
   `PaperLib.Rat.exists_finset_dyadicOptionTuple_archimedean` and induction on affine subspace
   dimension via `PaperLib.Rat.exists_finset_affine_descent_or_pow_poly_of_pow_sum_zpow_eq` and
   `Polynomial.not_pow_eq_X_pow_mul_one_add_three_two_pow_monomials`.
3. **`2`-adic large-bottom-gap regime** (`16 * q * (c - b) < c` and `c ≤ 16 * q * a`):
   degree-`64 * q` binomial truncation around `1` combined with
   `PaperLib.Rat.exists_finset_dyadicOptionTuple_padic_two` and affine subspace dimension induction.
-/

public section

open Finset Module Polynomial Real
open scoped IntermediateField

section PrivateHelpers

private def vecOfTriple (t : ℕ × ℕ × ℕ) : Fin 3 → ℚ :=
  ![(t.1 : ℚ), (t.2.1 : ℚ), (t.2.2 : ℚ)]

private def proj3 (i : Fin 3) : Dual ℚ (Fin 3 → ℚ) where
  toFun v := v i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
private lemma proj3_apply (i : Fin 3) (v : Fin 3 → ℚ) : proj3 i v = v i := rfl

private lemma natAbs_le_of_bounds {x : ℤ} {B : ℕ} (h1 : -(B : ℤ) ≤ x) (h2 : x ≤ B) :
    x.natAbs ≤ B := by
  omega

private lemma finite_triples_lt (C₀ : ℕ) :
    {t : ℕ × ℕ × ℕ | t.1 < C₀ ∧ t.2.1 < C₀ ∧ t.2.2 < C₀}.Finite := by
  refine ((Finset.range C₀ ×ˢ (Finset.range C₀ ×ˢ Finset.range C₀)).finite_toSet).subset ?_
  intro t ⟨h1, h2, h3⟩
  simp [h1, h2, h3]

private lemma prod_two_zpow_eq_zpow_sum {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    (∏ i ∈ s, (2 : ℚ) ^ (f i)) = (2 : ℚ) ^ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add₀ (by norm_num)]

private lemma eval_sum_rat {ι : Type*} (s : Finset ι) (f : ι → ℚ[X]) (x : ℚ) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [sum_insert ha, eval_add, ih, sum_insert ha]

private lemma binomialTrunc_eval_three_zpow (N : ℕ) (ν : ℚ) (g : Fin 3 → ℤ) :
    (Polynomial.binomialTrunc N ν).eval (∑ j : Fin 3, (2 : ℚ) ^ (g j)) =
      ∑ w : (Σ k : Fin (N + 1), (Fin k.1 → Fin 3)),
        Ring.choose ν w.1.1 * (2 : ℚ) ^ (∑ m : Fin w.1.1, g (w.2 m)) := by
  rw [Polynomial.binomialTrunc_def, eval_sum_rat, ← Fin.sum_univ_eq_sum_range,
    Fintype.sum_sigma]
  refine sum_congr rfl fun k _ ↦ ?_
  simp only [eval_mul, eval_C, eval_pow, eval_X, Fintype.sum_pow, Finset.mul_sum]
  refine sum_congr rfl fun f _ ↦ ?_
  rw [prod_two_zpow_eq_zpow_sum]

private lemma poly_eval_abs_le_of_abs_le_one (P : ℚ[X]) {u : ℚ} (hu : |(u : ℝ)| ≤ 1) :
    |((P.eval u : ℚ) : ℝ)| ≤ (∑ k ∈ range (P.natDegree + 1), |(P.coeff k : ℝ)|) + 1 := by
  have heval : ((P.eval u : ℚ) : ℝ) =
      ∑ k ∈ range (P.natDegree + 1), (P.coeff k : ℝ) * (u : ℝ) ^ k := by
    rw [Polynomial.eval_eq_sum_range]
    push_cast; rfl
  rw [heval]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hle : (∑ k ∈ range (P.natDegree + 1), |(P.coeff k : ℝ) * (u : ℝ) ^ k|) ≤
      ∑ k ∈ range (P.natDegree + 1), |(P.coeff k : ℝ)| := by
    refine sum_le_sum fun k _ ↦ ?_
    rw [abs_mul, abs_pow]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hu)
  linarith

private lemma binomialTrunc_archimedean_approx {q : ℕ} (hq : 2 ≤ q) (N : ℕ) :
    ∃ (δ₀ C_arch : ℝ), 0 < δ₀ ∧ 1 ≤ C_arch ∧
      ∀ u : ℚ, 0 ≤ (u : ℝ) → (u : ℝ) ≤ δ₀ →
        |(((Polynomial.binomialTrunc N (1 / (q : ℚ))).eval u : ℚ) : ℝ) -
          (1 + (u : ℝ)) ^ (1 / (q : ℝ))| ≤ C_arch * (u : ℝ) ^ (N + 1) := by
  set S_poly : ℚ[X] := Polynomial.binomialTrunc N (1 / (q : ℚ))
  obtain ⟨R_poly, hR_poly⟩ :=
    Polynomial.X_pow_dvd_binomialTrunc_pow_sub_one_add_X N (by omega : 1 ≤ q)
  have hS0 : (S_poly - 1).coeff 0 = 0 := by
    simp [S_poly]
  obtain ⟨S₁_poly, hS₁_poly⟩ := Polynomial.X_dvd_iff.mpr hS0
  set C_R : ℝ := (∑ k ∈ range (R_poly.natDegree + 1), |(R_poly.coeff k : ℝ)|) + 1
  set C_S1 : ℝ := (∑ k ∈ range (S₁_poly.natDegree + 1), |(S₁_poly.coeff k : ℝ)|) + 1
  have hC_R_ge1 : 1 ≤ C_R := by
    dsimp [C_R]; linarith [sum_nonneg fun k (_ : k ∈ range (R_poly.natDegree + 1)) ↦
      abs_nonneg (R_poly.coeff k : ℝ)]
  have hC_S1_ge1 : 1 ≤ C_S1 := by
    dsimp [C_S1]; linarith [sum_nonneg fun k (_ : k ∈ range (S₁_poly.natDegree + 1)) ↦
      abs_nonneg (S₁_poly.coeff k : ℝ)]
  refine ⟨1 / (2 * C_S1), C_R, by positivity, hC_R_ge1, fun u hu_nn hu_le ↦ ?_⟩
  have hu_le1 : |(u : ℝ)| ≤ 1 := by
    rw [abs_of_nonneg hu_nn]
    exact hu_le.trans ((div_le_one (by linarith)).mpr (by linarith))
  have hR_bound : |((R_poly.eval u : ℚ) : ℝ)| ≤ C_R :=
    poly_eval_abs_le_of_abs_le_one R_poly hu_le1
  have hS1_bound : |((S₁_poly.eval u : ℚ) : ℝ)| ≤ C_S1 :=
    poly_eval_abs_le_of_abs_le_one S₁_poly hu_le1
  set A : ℝ := ((S_poly.eval u : ℚ) : ℝ)
  set B : ℝ := (1 + (u : ℝ)) ^ (1 / (q : ℝ))
  have hA_sub_one : |A - 1| ≤ 1 / 2 := by
    have h1 : A - 1 = (u : ℝ) * ((S₁_poly.eval u : ℚ) : ℝ) := by
      have hq_eq := congrArg (Polynomial.eval u) hS₁_poly
      simp only [eval_sub, eval_one, eval_mul, eval_X] at hq_eq
      dsimp [A]
      rw [← Rat.cast_one, ← Rat.cast_sub, ← Rat.cast_mul]
      exact congrArg ((↑) : ℚ → ℝ) hq_eq
    rw [h1, abs_mul, abs_of_nonneg hu_nn]
    calc (u : ℝ) * |((S₁_poly.eval u : ℚ) : ℝ)|
      _ ≤ (1 / (2 * C_S1)) * C_S1 :=
          mul_le_mul hu_le hS1_bound (abs_nonneg _) (by positivity)
      _ = 1 / 2 := by field_simp [show C_S1 ≠ 0 by positivity]
  have hA_pos : 0 < A := by linarith [(abs_le.mp hA_sub_one).1]
  have hB_ge1 : 1 ≤ B := Real.one_le_rpow (by linarith) (by positivity)
  have hBq : B ^ q = 1 + (u : ℝ) := by
    dsimp [B]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith),
      one_div_mul_cancel (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one]
  have hpow_diff : |A ^ q - B ^ q| ≤ C_R * (u : ℝ) ^ (N + 1) := by
    have hq_eq := congrArg (Polynomial.eval u) hR_poly
    simp only [eval_sub, eval_pow, eval_add, eval_one, eval_X, eval_mul] at hq_eq
    have hR_eq : A ^ q - (1 + (u : ℝ)) = (u : ℝ) ^ (N + 1) * ((R_poly.eval u : ℚ) : ℝ) := by
      dsimp [A, S_poly]; exact_mod_cast hq_eq
    rw [hBq, hR_eq, abs_mul, abs_of_nonneg (pow_nonneg hu_nn _), mul_comm]
    exact mul_le_mul_of_nonneg_right hR_bound (pow_nonneg hu_nn _)
  set G : ℝ := ∑ j ∈ range q, A ^ j * B ^ (q - 1 - j)
  have hgeom_ge1 : 1 ≤ G := by
    dsimp [G]
    have h0_mem : 0 ∈ range q := mem_range.mpr (by omega)
    rw [← add_sum_erase _ _ h0_mem]
    have h0_val : 1 ≤ A ^ 0 * B ^ (q - 1 - 0) := by
      rw [pow_zero, one_mul]; exact one_le_pow₀ hB_ge1
    have hrest_nn : 0 ≤ ∑ j ∈ (range q).erase 0, A ^ j * B ^ (q - 1 - j) :=
      sum_nonneg fun j _ ↦ mul_nonneg (pow_nonneg hA_pos.le _) (pow_nonneg (by linarith) _)
    linarith
  have hfac : A ^ q - B ^ q = (A - B) * G := by
    dsimp [G]; rw [mul_comm]; exact (geom_sum₂_mul A B q).symm
  have habs_le : |A - B| ≤ |A ^ q - B ^ q| := by
    have hG_nn : 0 ≤ G := by linarith
    rw [hfac, abs_mul, abs_of_nonneg hG_nn]
    exact le_mul_of_one_le_right (abs_nonneg _) hgeom_ge1
  exact habs_le.trans hpow_diff

private lemma poly_eval_padicNorm_two_le (P : ℚ[X]) {t : ℚ}
    (ht : (padicNorm 2 t : ℝ) ≤ 1) :
    (padicNorm 2 (P.eval t) : ℝ) ≤
      (∑ k ∈ range (P.natDegree + 1), (padicNorm 2 (P.coeff k) : ℝ)) + 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [Polynomial.eval_eq_sum_range]
  have htri : ∀ s : Finset ℕ,
      (padicNorm 2 (∑ k ∈ s, P.coeff k * t ^ k) : ℝ) ≤
        ∑ k ∈ s, (padicNorm 2 (P.coeff k * t ^ k) : ℝ) := by
    intro s
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
      rw [sum_insert ha, sum_insert ha]
      have hna : padicNorm 2 (P.coeff a * t ^ a + ∑ k ∈ s, P.coeff k * t ^ k) ≤
          padicNorm 2 (P.coeff a * t ^ a) + padicNorm 2 (∑ k ∈ s, P.coeff k * t ^ k) :=
        padicNorm.nonarchimedean.trans (max_le
          (le_add_of_nonneg_right (padicNorm.nonneg _))
          (le_add_of_nonneg_left (padicNorm.nonneg _)))
      have hadd : (padicNorm 2 (P.coeff a * t ^ a + ∑ k ∈ s, P.coeff k * t ^ k) : ℝ) ≤
          (padicNorm 2 (P.coeff a * t ^ a) : ℝ) +
            (padicNorm 2 (∑ k ∈ s, P.coeff k * t ^ k) : ℝ) := by exact_mod_cast hna
      linarith
  refine (htri _).trans ?_
  have ht_pow : ∀ m : ℕ, padicNorm 2 (t ^ m) = (padicNorm 2 t) ^ m := by
    intro m; induction m with
    | zero => simp
    | succ m ihm => rw [pow_succ, padicNorm.mul, ihm, pow_succ]
  have hle : (∑ k ∈ range (P.natDegree + 1), (padicNorm 2 (P.coeff k * t ^ k) : ℝ)) ≤
      ∑ k ∈ range (P.natDegree + 1), (padicNorm 2 (P.coeff k) : ℝ) := by
    refine sum_le_sum fun k _ ↦ ?_
    rw [padicNorm.mul, ht_pow k, Rat.cast_mul, Rat.cast_pow]
    exact mul_le_of_le_one_right (Rat.cast_nonneg.mpr (padicNorm.nonneg _))
      (pow_le_one₀ (Rat.cast_nonneg.mpr (padicNorm.nonneg _)) ht)
  linarith

private lemma binomialTrunc_padic_two_approx {q : ℕ} (hq : q.Prime) (N : ℕ) :
    ∃ (a_min : ℕ) (C_padic : ℝ), 2 ≤ a_min ∧ 1 ≤ C_padic ∧
      ∀ (a : ℕ) (t_int z' : ℤ), a_min ≤ a → ((2 ^ a : ℕ) : ℤ) ∣ t_int →
        (4 : ℤ) ∣ z' - 1 → (z' : ℚ) ^ q = 1 + (t_int : ℚ) →
        (padicNorm 2 ((z' : ℚ) -
          (Polynomial.binomialTrunc N (1 / (q : ℚ))).eval (t_int : ℚ)) : ℝ) ≤
            C_padic * (2 : ℝ) ^ (-(((N + 1) * a : ℕ) : ℤ)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hq2 : 2 ≤ q := hq.two_le
  set S_poly : ℚ[X] := Polynomial.binomialTrunc N (1 / (q : ℚ))
  obtain ⟨R_poly, hR_poly⟩ :=
    Polynomial.X_pow_dvd_binomialTrunc_pow_sub_one_add_X N (by omega : 1 ≤ q)
  have hS0 : (S_poly - 1).coeff 0 = 0 := by
    simp [S_poly]
  obtain ⟨S₁_poly, hS₁_poly⟩ := Polynomial.X_dvd_iff.mpr hS0
  set C_R2 : ℝ := (∑ k ∈ range (R_poly.natDegree + 1), (padicNorm 2 (R_poly.coeff k) : ℝ)) + 1
  set C_S1 : ℝ := (∑ k ∈ range (S₁_poly.natDegree + 1), (padicNorm 2 (S₁_poly.coeff k) : ℝ)) + 1
  have hC_R2_ge1 : 1 ≤ C_R2 := by
    have hnn : 0 ≤ ∑ k ∈ range (R_poly.natDegree + 1), (padicNorm 2 (R_poly.coeff k) : ℝ) :=
      sum_nonneg fun k _ ↦ Rat.cast_nonneg.mpr (padicNorm.nonneg (p := 2) (R_poly.coeff k))
    dsimp [C_R2]; linarith
  have hC_S1_ge1 : 1 ≤ C_S1 := by
    have hnn : 0 ≤ ∑ k ∈ range (S₁_poly.natDegree + 1), (padicNorm 2 (S₁_poly.coeff k) : ℝ) :=
      sum_nonneg fun k _ ↦ Rat.cast_nonneg.mpr (padicNorm.nonneg (p := 2) (S₁_poly.coeff k))
    dsimp [C_S1]; linarith
  set a_min : ℕ := max 2 (⌈4 * (q : ℝ) * C_S1⌉₊ + 2)
  refine ⟨a_min, 2 * C_R2, le_max_left _ _, by linarith,
    fun a t_int z' ha_ge hdvd_t hz'4 hz'q ↦ ?_⟩
  have ht_norm : (padicNorm 2 (t_int : ℚ) : ℝ) ≤ (2 : ℝ) ^ (-(a : ℤ)) := by
    obtain ⟨m_t, hm_t⟩ := hdvd_t
    have hcast : (t_int : ℚ) = (2 : ℚ) ^ a * (m_t : ℚ) := by rw [hm_t]; push_cast; rfl
    have h2_norm : padicNorm 2 ((2 : ℚ) ^ a) = ((2 : ℚ) ^ a)⁻¹ := by
      have hv : padicValRat 2 2 = 1 := padicValRat.self (by norm_num)
      simp [hv]
    have hq_le : padicNorm 2 (t_int : ℚ) ≤ ((2 : ℚ) ^ a)⁻¹ := by
      rw [hcast, padicNorm.mul, h2_norm]
      exact mul_le_of_le_one_right (by positivity) (padicNorm.of_int m_t)
    simpa [zpow_neg, zpow_natCast] using (Rat.cast_le (K := ℝ).mpr hq_le)
  have ht_le1 : (padicNorm 2 (t_int : ℚ) : ℝ) ≤ 1 :=
    ht_norm.trans (zpow_le_one_of_nonpos₀ (by norm_num) (by omega))
  have hR_le : (padicNorm 2 (R_poly.eval (t_int : ℚ)) : ℝ) ≤ C_R2 :=
    poly_eval_padicNorm_two_le R_poly ht_le1
  have hS1_le : (padicNorm 2 (S₁_poly.eval (t_int : ℚ)) : ℝ) ≤ C_S1 :=
    poly_eval_padicNorm_two_le S₁_poly ht_le1
  set A : ℚ := S_poly.eval (t_int : ℚ)
  set B : ℚ := (z' : ℚ)
  have hA_sub1 : padicNorm 2 (A - 1) ≤ (4 : ℚ)⁻¹ := by
    have h1 : A - 1 = (t_int : ℚ) * S₁_poly.eval (t_int : ℚ) := by
      have hq_eq := congrArg (Polynomial.eval (t_int : ℚ)) hS₁_poly
      simpa [A] using hq_eq
    have ha_gt : ⌈4 * (q : ℝ) * C_S1⌉₊ < a := by omega
    have hpow_gt : 4 * C_S1 ≤ (2 : ℝ) ^ a := by
      have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
      have h1' : 4 * C_S1 ≤ 4 * (q : ℝ) * C_S1 := by nlinarith
      have h2' : 4 * (q : ℝ) * C_S1 ≤ (a : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast ha_gt.le)
      have h3' : (a : ℝ) ≤ (2 : ℝ) ^ a := by exact_mod_cast Nat.lt_two_pow_self.le
      linarith
    have hR_ineq : (padicNorm 2 (A - 1) : ℝ) ≤ (((4 : ℚ)⁻¹ : ℚ) : ℝ) := by
      rw [h1, padicNorm.mul, Rat.cast_mul]
      calc (padicNorm 2 (t_int : ℚ) : ℝ) * (padicNorm 2 (S₁_poly.eval (t_int : ℚ)) : ℝ)
        _ ≤ (2 : ℝ) ^ (-(a : ℤ)) * C_S1 :=
            mul_le_mul ht_norm hS1_le (Rat.cast_nonneg.mpr (padicNorm.nonneg _)) (by positivity)
        _ = C_S1 / (2 : ℝ) ^ a := by rw [zpow_neg, zpow_natCast, inv_mul_eq_div]
        _ ≤ (1 / 4 : ℝ) := by
            rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ a)]
            linarith
        _ = (((4 : ℚ)⁻¹ : ℚ) : ℝ) := by norm_num
    exact Rat.cast_le.mp hR_ineq
  have hB_sub1 : padicNorm 2 (B - 1) ≤ (4 : ℚ)⁻¹ := by
    obtain ⟨m4, hm4⟩ := hz'4
    have hcast : B - 1 = (4 : ℚ) * (m4 : ℚ) := by dsimp [B]; exact_mod_cast hm4
    have h4n : padicNorm 2 (4 : ℚ) = (4 : ℚ)⁻¹ := by
      have h2 : padicNorm 2 (2 : ℚ) = (2 : ℚ)⁻¹ := by
        simpa using padicNorm.padicNorm_p (p := 2)
      rw [show (4 : ℚ) = 2 * 2 by norm_num, padicNorm.mul, h2]; norm_num
    rw [hcast, padicNorm.mul, h4n]
    exact mul_le_of_le_one_right (by positivity) (padicNorm.of_int m4)
  have hpow_close : ∀ {w : ℚ}, padicNorm 2 (w - 1) ≤ (4 : ℚ)⁻¹ →
      ∀ j : ℕ, padicNorm 2 (w ^ j - 1) ≤ (4 : ℚ)⁻¹ := by
    intro w hw j
    have hw_le1 : padicNorm 2 w ≤ 1 := by
      rw [show w = (w - 1) + 1 by ring]
      exact padicNorm.nonarchimedean.trans (max_le (hw.trans (by norm_num)) (by simp))
    induction j with
    | zero => simp
    | succ j ihj =>
      rw [show w ^ (j + 1) - 1 = w * (w ^ j - 1) + (w - 1) by ring]
      refine padicNorm.nonarchimedean.trans (max_le ?_ hw)
      rw [padicNorm.mul]
      exact (mul_le_of_le_one_left (padicNorm.nonneg _) hw_le1).trans ihj
  set W : ℚ := ∑ j ∈ range q, A ^ j * B ^ (q - 1 - j)
  have hW_sub_q : padicNorm 2 (W - (q : ℚ)) ≤ (4 : ℚ)⁻¹ := by
    have hrew : W - (q : ℚ) = ∑ j ∈ range q, (A ^ j * B ^ (q - 1 - j) - 1) := by
      simp [W, sum_sub_distrib]
    rw [hrew]
    have hsum_nonarch : ∀ s : Finset ℕ,
        (∀ j ∈ s, padicNorm 2 (A ^ j * B ^ (q - 1 - j) - 1) ≤ (4 : ℚ)⁻¹) →
          padicNorm 2 (∑ j ∈ s, (A ^ j * B ^ (q - 1 - j) - 1)) ≤ (4 : ℚ)⁻¹ := by
      intro s hs
      induction s using Finset.induction with
      | empty => simp
      | insert j s hj ih =>
        rw [sum_insert hj]
        exact padicNorm.nonarchimedean.trans
          (max_le (hs j (mem_insert_self j s)) (ih fun k hk ↦ hs k (mem_insert_of_mem hk)))
    refine hsum_nonarch _ fun j _ ↦ ?_
    have hAj := hpow_close hA_sub1 j
    have hBj := hpow_close hB_sub1 (q - 1 - j)
    have hAj_le1 : padicNorm 2 (A ^ j) ≤ 1 := by
      rw [show A ^ j = (A ^ j - 1) + 1 by ring]
      exact padicNorm.nonarchimedean.trans (max_le (hAj.trans (by norm_num)) (by simp))
    rw [show A ^ j * B ^ (q - 1 - j) - 1 =
      A ^ j * (B ^ (q - 1 - j) - 1) + (A ^ j - 1) by ring]
    refine padicNorm.nonarchimedean.trans (max_le ?_ hAj)
    rw [padicNorm.mul]
    exact (mul_le_of_le_one_left (padicNorm.nonneg _) hAj_le1).trans hBj
  have hq_norm_ge : (2 : ℚ)⁻¹ ≤ padicNorm 2 (q : ℚ) := by
    rcases hq.eq_two_or_odd' with rfl | hq_odd
    · have hv : padicValRat 2 2 = 1 := padicValRat.self (by norm_num)
      simp [padicNorm.eq_zpow_of_ne_zero, hv]
    · have hndvd : ¬ 2 ∣ q := even_iff_two_dvd.not.mp (Nat.not_even_iff_odd.mpr hq_odd)
      rw [padicNorm.eq_zpow_of_ne_zero (by positivity), padicValRat.of_nat,
        multiplicity_eq_zero_of_not_dvd hndvd]
      norm_num
  have hW_ge_half : (1 / 2 : ℝ) ≤ (padicNorm 2 W : ℝ) := by
    have hne : padicNorm 2 (W - (q : ℚ)) ≠ padicNorm 2 (q : ℚ) := by linarith
    have hmax := padicNorm.add_eq_max_of_ne hne
    rw [sub_add_cancel] at hmax
    have hge : (2 : ℚ)⁻¹ ≤ padicNorm 2 W := by
      rw [hmax, max_eq_right (by linarith)]
      exact hq_norm_ge
    simpa using (Rat.cast_le (K := ℝ).mpr hge)
  have hprod_eq : (A - B) * W = (t_int : ℚ) ^ (N + 1) * R_poly.eval (t_int : ℚ) := by
    have hfac : (A - B) * W = A ^ q - B ^ q := by
      rw [mul_comm]; exact geom_sum₂_mul A B q
    have hq_eq := congrArg (Polynomial.eval (t_int : ℚ)) hR_poly
    simp only [eval_sub, eval_pow, eval_add, eval_one, eval_X, eval_mul] at hq_eq
    rw [hfac, show B ^ q = 1 + (t_int : ℚ) from hz'q]
    exact hq_eq
  have hprod_norm : (padicNorm 2 (B - A) : ℝ) * (padicNorm 2 W : ℝ) ≤
      C_R2 * (2 : ℝ) ^ (-(((N + 1) * a : ℕ) : ℤ)) := by
    have hn_eq : padicNorm 2 ((A - B) * W) =
        padicNorm 2 ((t_int : ℚ) ^ (N + 1) * R_poly.eval (t_int : ℚ)) :=
      congrArg (padicNorm 2) hprod_eq
    have hBA : padicNorm 2 (A - B) = padicNorm 2 (B - A) := by
      rw [← neg_sub B A, padicNorm.neg]
    have ht_pow : ∀ m : ℕ, padicNorm 2 ((t_int : ℚ) ^ m) = (padicNorm 2 (t_int : ℚ)) ^ m := by
      intro m; induction m with
      | zero => simp
      | succ m ih => rw [pow_succ, padicNorm.mul, ih, pow_succ]
    rw [padicNorm.mul, hBA, padicNorm.mul, ht_pow] at hn_eq
    have hR_eq : (padicNorm 2 (B - A) : ℝ) * (padicNorm 2 W : ℝ) =
        (padicNorm 2 (t_int : ℚ) : ℝ) ^ (N + 1) * (padicNorm 2 (R_poly.eval (t_int : ℚ)) : ℝ) := by
      exact_mod_cast hn_eq
    rw [hR_eq, mul_comm C_R2]
    refine mul_le_mul ?_ hR_le (Rat.cast_nonneg.mpr (padicNorm.nonneg _)) (by positivity)
    calc (padicNorm 2 (t_int : ℚ) : ℝ) ^ (N + 1)
      _ ≤ ((2 : ℝ) ^ (-(a : ℤ))) ^ (N + 1) :=
          pow_le_pow_left₀ (Rat.cast_nonneg.mpr (padicNorm.nonneg _)) ht_norm (N + 1)
      _ = (2 : ℝ) ^ (-(((N + 1) * a : ℕ) : ℤ)) := by
          rw [← zpow_natCast ((2 : ℝ) ^ (-(a : ℤ))), ← zpow_mul]
          congr 1; push_cast; ring
  have h1 : (padicNorm 2 (B - A) : ℝ) * (1 / 2 : ℝ) ≤
      (padicNorm 2 (B - A) : ℝ) * (padicNorm 2 W : ℝ) :=
    mul_le_mul_of_nonneg_left hW_ge_half (Rat.cast_nonneg.mpr (padicNorm.nonneg _))
  have h2 := h1.trans hprod_norm
  linarith

private lemma finite_of_finset_option_relations
    {Φ : Type*} [Fintype Φ] {q : ℕ} (hq : 2 ≤ q)
    (p₀ : Fin 3 → ℚ) (V : Submodule ℚ (Fin 3 → ℚ))
    (L : Φ → Dual ℚ (Fin 3 → ℚ))
    (hL_inj : ∀ φ₁ φ₂ : Φ, φ₁ ≠ φ₂ → (L φ₁ - L φ₂).domRestrict V ≠ 0)
    (e : Φ → ℕ × ℕ × ℕ → ℤ)
    {S : Set (ℕ × ℕ × ℕ)}
    (hS_ord : ∀ t ∈ S, 0 < t.1 ∧ t.1 < t.2.1 ∧ t.2.1 < t.2.2)
    (hS_aff : ∀ t ∈ S, vecOfTriple t - p₀ ∈ V)
    (hS_lin : ∀ t₁ ∈ S, ∀ t₂ ∈ S, ∀ φ : Φ,
      ((e φ t₂ - e φ t₁ : ℤ) : ℚ) = L φ (vecOfTriple t₂ - vecOfTriple t₁))
    (H : Finset (Option Φ → ℚ)) (hH_nz : ∀ c ∈ H, c ≠ 0)
    (hcov : ∀ t ∈ S, ∃ c ∈ H, ∃ z' : ℤ,
      (z' : ℚ) ^ q = 1 + (2 : ℚ) ^ t.1 + (2 : ℚ) ^ t.2.1 + (2 : ℚ) ^ t.2.2 ∧
        c none * (z' : ℚ) + ∑ φ : Φ, c (some φ) * (2 : ℚ) ^ (e φ t) = 0)
    (ih : ∀ (p' : Fin 3 → ℚ) (V' : Submodule ℚ (Fin 3 → ℚ)),
      Module.finrank ℚ V' < Module.finrank ℚ V →
        {t : ℕ × ℕ × ℕ | t ∈ S ∧ vecOfTriple t - p' ∈ V'}.Finite) :
    S.Finite := by
  classical
  let Sh (c : Option Φ → ℚ) : Set (ℕ × ℕ × ℕ) :=
    {t ∈ S | ∃ z' : ℤ,
      (z' : ℚ) ^ q = 1 + (2 : ℚ) ^ t.1 + (2 : ℚ) ^ t.2.1 + (2 : ℚ) ^ t.2.2 ∧
        c none * (z' : ℚ) + ∑ φ : Φ, c (some φ) * (2 : ℚ) ^ (e φ t) = 0}
  suffices hfin_all : ∀ c ∈ H, (Sh c).Finite by
    refine (Set.Finite.biUnion (Finset.finite_toSet H) hfin_all).subset fun t ht ↦ ?_
    obtain ⟨c, hcH, z', hz'q, hrel⟩ := hcov t ht
    exact Set.mem_biUnion hcH ⟨ht, z', hz'q, hrel⟩
  intro c hcH
  have hc_ne : c ≠ 0 := hH_nz c hcH
  by_cases hc0 : c none = 0
  · have hcsome_ne : (fun φ : Φ ↦ c (some φ)) ≠ 0 := fun h0 ↦ hc_ne <| by
      ext o; cases o with
      | none => exact hc0
      | some φ => exact congrFun h0 φ
    obtain ⟨D, hD_ne, hD_cov⟩ :=
      PaperLib.Rat.exists_finset_diff_of_sum_mul_two_zpow_eq_zero hcsome_ne
    let D_act : Finset (Φ × Φ × ℤ) :=
      D.filter fun d ↦ ∃ td ∈ Sh c, e d.1 td - e d.2.1 td = d.2.2
    choose tdFn htd_mem htd_eq using fun d : D_act ↦ (mem_filter.mp d.2).2
    let subSet (d : D_act) : Set (ℕ × ℕ × ℕ) :=
      {t ∈ S | vecOfTriple t - vecOfTriple (tdFn d) ∈
        (V ⊓ LinearMap.ker (L d.1.1 - L d.1.2.1) : Submodule ℚ (Fin 3 → ℚ))}
    have hsub_fin (d : D_act) : (subSet d).Finite := by
      set V' : Submodule ℚ (Fin 3 → ℚ) := V ⊓ LinearMap.ker (L d.1.1 - L d.1.2.1)
      have hne_res : (L d.1.1 - L d.1.2.1).domRestrict V ≠ 0 :=
        hL_inj d.1.1 d.1.2.1 (hD_ne d.1 (mem_filter.mp d.2).1)
      have hex_v : ∃ v ∈ V, (L d.1.1 - L d.1.2.1) v ≠ 0 := by
        by_contra hall; push Not at hall
        exact hne_res (LinearMap.ext fun x ↦ hall x.1 x.2)
      obtain ⟨v, hvV, hv_ne⟩ := hex_v
      have hlt_V : V' < V := lt_of_le_of_ne inf_le_left fun heq ↦ hv_ne <| by
        have hv_in : v ∈ V' := heq.symm ▸ hvV
        exact hv_in.2
      exact ih (vecOfTriple (tdFn d)) V' (Submodule.finrank_lt_finrank_of_lt hlt_V)
    refine (Set.finite_iUnion hsub_fin).subset fun t ht ↦ ?_
    have ht_orig : t ∈ Sh c := ht
    obtain ⟨htS, z', -, hrel⟩ := ht
    rw [hc0, zero_mul, zero_add] at hrel
    obtain ⟨d, hdD, hd_eq⟩ := hD_cov (fun φ ↦ e φ t) hrel
    let dAct : D_act := ⟨d, mem_filter.mpr ⟨hdD, t, ht_orig, hd_eq⟩⟩
    refine Set.mem_iUnion.mpr ⟨dAct, htS, ?_, ?_⟩
    · have h1 := hS_aff (tdFn dAct) (htd_mem dAct).1
      have h2 := hS_aff t htS
      simpa [sub_sub_sub_cancel_right] using V.sub_mem h2 h1
    · change (L d.1 - L d.2.1) (vecOfTriple t - vecOfTriple (tdFn dAct)) = 0
      rw [LinearMap.sub_apply, ← hS_lin (tdFn dAct) (htd_mem dAct).1 t htS d.1,
        ← hS_lin (tdFn dAct) (htd_mem dAct).1 t htS d.2.1]
      have htd : e d.1 (tdFn dAct) - e d.2.1 (tdFn dAct) = d.2.2 := htd_eq dAct
      exact_mod_cast (by omega :
        (e d.1 t - e d.1 (tdFn dAct)) - (e d.2.1 t - e d.2.1 (tdFn dAct)) = 0)
  · let c' : Φ → ℚ := fun φ ↦ -c (some φ) / c none
    have hpow_Sh : ∀ t ∈ Sh c,
        (∑ φ : Φ, c' φ * (2 : ℚ) ^ (e φ t)) ^ q =
          1 + (2 : ℚ) ^ t.1 + (2 : ℚ) ^ t.2.1 + (2 : ℚ) ^ t.2.2 := by
      intro t ⟨_, z', hz'q, hrel⟩
      have hz'_eq : (z' : ℚ) = ∑ φ : Φ, c' φ * (2 : ℚ) ^ (e φ t) := by
        apply mul_left_cancel₀ hc0
        rw [Finset.mul_sum]
        have hsum_eq : (∑ φ : Φ, c none * (c' φ * (2 : ℚ) ^ (e φ t))) =
            -(∑ φ : Φ, c (some φ) * (2 : ℚ) ^ (e φ t)) := by
          rw [← Finset.sum_neg_distrib]
          refine sum_congr rfl fun φ _ ↦ ?_
          dsimp [c']; field_simp [hc0]
        linarith
      rwa [← hz'_eq]
    let u : ℕ × ℕ × ℕ → Fin 3 → ℕ := fun t ↦ ![t.1, t.2.1 - t.1, t.2.2 - t.2.1]
    let g : Fin 4 → ℕ × ℕ × ℕ → ℤ :=
      ![fun _ ↦ 0, fun t ↦ (t.1 : ℤ), fun t ↦ (t.2.1 : ℤ), fun t ↦ (t.2.2 : ℤ)]
    rcases PaperLib.Rat.exists_finset_affine_descent_or_pow_poly_of_pow_sum_zpow_eq
        (α := ℕ × ℕ × ℕ) (κ := Φ) (τ := Fin 4) (d := 3) (m := 3) (q := q) (hq := by omega)
        (b := (2 : ℚ)) (hb0 := by norm_num) (hb1 := by norm_num) (hbn1 := by norm_num)
        vecOfTriple u p₀ V c' L e (fun _ ↦ 1) ![0, proj3 0, proj3 1, proj3 2] g (S := Sh c)
        (fun t ht ↦ hS_aff t ht.1)
        (fun t₁ ht₁ t₂ ht₂ φ ↦ hS_lin t₁ ht₁.1 t₂ ht₂.1 φ)
        (fun t₁ _ t₂ _ j ↦ by fin_cases j <;> simp [g, vecOfTriple])
        (fun t ht ↦ by rw [hpow_Sh t ht, Fin.sum_univ_four]; simp [g]) with
      ⟨F₀, A, hF₀_fin, hA_lt, hA_cov⟩ | ⟨t₁, ht₁, t₂, ht₂, hne12, hu_le, M, P, -, hP⟩
    · refine (hF₀_fin.union (Set.Finite.biUnion (Finset.finite_toSet A)
        fun pv hpv ↦ ih pv.1 pv.2 (hA_lt pv hpv))).subset fun t ht ↦ ?_
      rcases hA_cov t ht with htF₀ | ⟨pv, hpvA, ht_pv⟩
      · exact Or.inl htF₀
      · exact Or.inr (Set.mem_biUnion hpvA ⟨ht.1, ht_pv⟩)
    · exfalso
      have ht₁_ord := hS_ord t₁ ht₁.1
      have hu0 : t₁.1 ≤ t₂.1 := hu_le 0
      have hu1 : t₁.2.1 - t₁.1 ≤ t₂.2.1 - t₂.1 := hu_le 1
      have hu2 : t₁.2.2 - t₁.2.1 ≤ t₂.2.2 - t₂.2.1 := hu_le 2
      set α₁ : ℕ := t₂.1 - t₁.1
      set α₂ : ℕ := t₂.2.1 - t₁.2.1
      set α₃ : ℕ := t₂.2.2 - t₁.2.2
      have hα12 : α₁ ≤ α₂ := by omega
      have hα23 : α₂ ≤ α₃ := by omega
      have hα3 : 1 ≤ α₃ := by
        by_contra h0
        exact hne12 (Prod.ext (by omega) (Prod.ext (by omega) (by omega)))
      have hg0 : ∀ t, g 0 t = 0 := fun _ ↦ rfl
      have hg1 : ∀ t, g 1 t = (t.1 : ℤ) := fun _ ↦ rfl
      have hg2 : ∀ t, g 2 t = (t.2.1 : ℤ) := fun _ ↦ rfl
      have hg3 : ∀ t, g 3 t = (t.2.2 : ℤ) := fun _ ↦ rfl
      have hd0 : ((q : ℤ) * (M : ℤ) + (g 0 t₂ - g 0 t₁)).toNat = q * M := by
        have h : (q : ℤ) * (M : ℤ) + (g 0 t₂ - g 0 t₁) = ((q * M : ℕ) : ℤ) := by
          rw [hg0, hg0]; push_cast; ring
        rw [h, Int.toNat_natCast]
      have hd1 : ((q : ℤ) * (M : ℤ) + (g 1 t₂ - g 1 t₁)).toNat = q * M + α₁ := by
        have h : (q : ℤ) * (M : ℤ) + (g 1 t₂ - g 1 t₁) = ((q * M + α₁ : ℕ) : ℤ) := by
          rw [hg1, hg1]; push_cast; omega
        rw [h, Int.toNat_natCast]
      have hd2 : ((q : ℤ) * (M : ℤ) + (g 2 t₂ - g 2 t₁)).toNat = q * M + α₂ := by
        have h : (q : ℤ) * (M : ℤ) + (g 2 t₂ - g 2 t₁) = ((q * M + α₂ : ℕ) : ℤ) := by
          rw [hg2, hg2]; push_cast; omega
        rw [h, Int.toNat_natCast]
      have hd3 : ((q : ℤ) * (M : ℤ) + (g 3 t₂ - g 3 t₁)).toNat = q * M + α₃ := by
        have h : (q : ℤ) * (M : ℤ) + (g 3 t₂ - g 3 t₁) = ((q * M + α₃ : ℕ) : ℤ) := by
          rw [hg3, hg3]; push_cast; omega
        rw [h, Int.toNat_natCast]
      have hP_eq : P ^ q = X ^ (q * M) * (1 + C ((2 ^ t₁.1 : ℕ) : ℚ) * X ^ α₁ +
          C ((2 ^ t₁.2.1 : ℕ) : ℚ) * X ^ α₂ + C ((2 ^ t₁.2.2 : ℕ) : ℚ) * X ^ α₃) := by
        rw [hP, Fin.sum_univ_four, hd0, hd1, hd2, hd3, hg0, hg1, hg2, hg3]
        simp only [zpow_zero, zpow_natCast, one_mul, C_1, pow_add,
          Nat.cast_pow, Nat.cast_ofNat]
        ring
      exact Polynomial.not_pow_eq_X_pow_mul_one_add_three_two_pow_monomials hq hα12 hα23 hα3
        (fun _ ↦ ht₁_ord.1) (fun _ ↦ ht₁_ord.2.1) (fun _ ↦ ht₁_ord.2.2) P hP_eq

end PrivateHelpers

namespace Nat

/-- **Effective middle-clump obstruction**: for any prime `q` and odd `z : ℕ`, there are no
solutions to `z ^ q = 1 + 2 ^ a + 2 ^ b + 2 ^ c` with `0 < a < b < c`, `64 * (q + 4) < a`,
`16 * q * a < c`, and `16 * q * (c - b) < c`. -/
theorem not_odd_pow_eq_four_binary_digits_middle_clump {q z a b c : ℕ} (hq : q.Prime)
    (hz : Odd z) (hab : a < b) (hbc : b < c) (ha_big : 64 * (q + 4) < a)
    (hac : 16 * q * a < c) (hcb : 16 * q * (c - b) < c) :
    z ^ q ≠ 1 + 2 ^ a + 2 ^ b + 2 ^ c := by
  intro heq
  have hq2 : 2 ≤ q := hq.two_le
  have ha_pos : 0 < a := by omega
  set q₀ : ℕ := c / (8 * a)
  set r₀ : ℕ := c / (q * a)
  set p₀ : ℕ := q₀ + r₀
  set N : ℕ := p₀ + q₀ + 1
  have h8a_pos : 0 < 8 * a := by omega
  have hqa_pos : 0 < q * a := Nat.mul_pos (by omega) ha_pos
  have hq₀_ge4 : 4 ≤ q₀ := by
    dsimp [q₀]
    exact (Nat.le_div_iff_mul_le h8a_pos).mpr (by nlinarith)
  have hr₀_le : r₀ ≤ 4 * q₀ + 3 := by
    have hlt1 : c < 8 * a * (q₀ + 1) := Nat.lt_mul_div_succ c h8a_pos
    have hle2 : 8 * a * (q₀ + 1) ≤ (4 * q₀ + 4) * (q * a) := by nlinarith
    have hdiv : c / (q * a) < 4 * q₀ + 4 :=
      (Nat.div_lt_iff_lt_mul hqa_pos).mpr (hlt1.trans_le hle2)
    dsimp [r₀]; omega
  have hN_le : N ≤ 7 * q₀ := by dsimp [N, p₀]; omega
  have hM_le_b : (p₀ + q₀ + 2) * a ≤ b := by
    have h1 : 8 * (q₀ * a) ≤ c := by
      have := Nat.div_mul_le_self c (8 * a); dsimp [q₀]; linarith
    have h2 : r₀ * (q * a) ≤ c := Nat.div_mul_le_self c (q * a)
    have h2' : 2 * (r₀ * a) ≤ c := by nlinarith
    have h3 : 32 * a < c := by nlinarith
    have h4 : 16 * (c - b) ≤ 16 * q * (c - b) := Nat.mul_le_mul_right (c - b) (by omega)
    have h5 : 15 * c < 16 * b := by omega
    have h16 : 16 * ((p₀ + q₀ + 2) * a) < 16 * b := by
      have hlin : (p₀ + q₀ + 2) * a = 2 * (q₀ * a) + r₀ * a + 2 * a := by dsimp [p₀]; ring
      rw [hlin]; linarith
    omega
  have hz_le : z ≤ 2 ^ (c / q + 2) := by
    by_contra hgt; push Not at hgt
    have hpow_gt : (2 ^ (c / q + 2)) ^ q < z ^ q := Nat.pow_lt_pow_left hgt (by omega)
    have hexp_ge : c + 2 ≤ (c / q + 2) * q := by
      have hdiv : c < q * (c / q + 1) := Nat.lt_mul_div_succ c (by omega)
      nlinarith
    have hpow_ge : 2 ^ (c + 2) ≤ (2 ^ (c / q + 2)) ^ q := by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by norm_num) hexp_ge
    have hpow_lt : z ^ q < 2 ^ (c + 2) := by
      have ha_lt : 2 ^ a < 2 ^ c := Nat.pow_lt_pow_right (by norm_num) (hab.trans hbc)
      have hb_lt : 2 ^ b < 2 ^ c := Nat.pow_lt_pow_right (by norm_num) hbc
      have h1_lt : 1 ≤ 2 ^ c := Nat.one_le_pow c 2 (by norm_num)
      rw [heq, pow_add]; norm_num; omega
    omega
  have hcq_le : q₀ * a + (c / q + 2) ≤ (p₀ + 1) * a + 2 := by
    have h1 : (c / q) * q ≤ c := Nat.div_mul_le_self c q
    have h2 : c < q * a * (r₀ + 1) := Nat.lt_mul_div_succ c hqa_pos
    have h3 : c / q < (r₀ + 1) * a := by nlinarith
    have hlin : (p₀ + 1) * a = q₀ * a + (r₀ + 1) * a := by dsimp [p₀]; ring
    linarith
  have hdvd : ((2 ^ b : ℕ) : ℤ) ∣ (z : ℤ) ^ q - (1 + (2 ^ a : ℕ)) := by
    refine ⟨1 + (2 : ℤ) ^ (c - b), ?_⟩
    have hc_eq : 2 ^ c = 2 ^ b * 2 ^ (c - b) := by rw [← pow_add]; congr 1; omega
    have heqZ : (z : ℤ) ^ q = 1 + ((2 ^ a : ℕ) : ℤ) + ((2 ^ b : ℕ) : ℤ) + ((2 ^ c : ℕ) : ℤ) := by
      exact_mod_cast heq
    rw [heqZ, hc_eq]; push_cast; ring
  have hrhs_bound : 2 ^ ((p₀ + 1) * a + 3 * N + 1) + z * 2 ^ (q₀ * a + 3 * N + 1) <
      2 ^ ((p₀ + 1) * a + 3 * N + 4) := by
    have hterm2 : z * 2 ^ (q₀ * a + 3 * N + 1) ≤ 2 ^ ((p₀ + 1) * a + 3 * N + 3) := by
      calc z * 2 ^ (q₀ * a + 3 * N + 1)
        _ ≤ 2 ^ (c / q + 2) * 2 ^ (q₀ * a + 3 * N + 1) := Nat.mul_le_mul_right _ hz_le
        _ = 2 ^ ((q₀ * a + (c / q + 2)) + 3 * N + 1) := by rw [← pow_add]; ring_nf
        _ ≤ 2 ^ ((p₀ + 1) * a + 3 * N + 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hterm1 : 2 ^ ((p₀ + 1) * a + 3 * N + 1) < 2 ^ ((p₀ + 1) * a + 3 * N + 3) :=
      Nat.pow_lt_pow_right (by norm_num) (by omega)
    have hsum : 2 ^ ((p₀ + 1) * a + 3 * N + 3) + 2 ^ ((p₀ + 1) * a + 3 * N + 3) =
        2 ^ ((p₀ + 1) * a + 3 * N + 4) := by
      rw [show (p₀ + 1) * a + 3 * N + 4 = ((p₀ + 1) * a + 3 * N + 3) + 1 by omega, pow_succ]
      ring
    omega
  rcases hq.eq_two_or_odd' with hq_eq2 | hq_odd
  · have ha3 : 3 ≤ a := by omega
    have hM2 : (p₀ + q₀ + 2) * (a - 2) + 2 ≤ b := by
      have hstep : (p₀ + q₀ + 2) * (a - 2) + 2 ≤ (p₀ + q₀ + 2) * a := by
        have hsplit : (p₀ + q₀ + 2) * a = (p₀ + q₀ + 2) * (a - 2) + 2 * (p₀ + q₀ + 2) := by
          rw [mul_comm 2 (p₀ + q₀ + 2), ← mul_add, Nat.sub_add_cancel (by omega : 2 ≤ a)]
        have hge2 : 2 ≤ p₀ + q₀ + 2 := Nat.le_add_left 2 (p₀ + q₀)
        linarith
      exact hstep.trans hM_le_b
    have hdvd2 : ((2 ^ b : ℕ) : ℤ) ∣ (z : ℤ) ^ 2 - (1 + (2 ^ a : ℕ)) := hq_eq2 ▸ hdvd
    have hpade := Nat.dyadic_binomialPade_obstruction_sq hz ha3 p₀ q₀ hM2 hdvd2
    have hlt_pow : 2 ^ (N * (a - 2)) < 2 ^ ((p₀ + 1) * a + 3 * N + 4) :=
      hpade.trans_lt hrhs_bound
    have hexp_lt : N * (a - 2) < (p₀ + 1) * a + 3 * N + 4 :=
      (Nat.pow_lt_pow_iff_right (by norm_num)).mp hlt_pow
    have hNa2 : N * (a - 2) + 2 * N = (p₀ + 1) * a + q₀ * a := by
      calc N * (a - 2) + 2 * N = N * (a - 2 + 2) := by ring
        _ = N * a := by congr 1; omega
        _ = (p₀ + 1) * a + q₀ * a := by dsimp [N]; ring
    have ha_gt384 : 384 < a := by omega
    have hqa_gt : 384 * q₀ < q₀ * a := by
      rw [mul_comm 384 q₀]
      exact Nat.mul_lt_mul_of_pos_left ha_gt384 (by omega : 0 < q₀)
    linarith only [hexp_lt, hNa2, hN_le, hq₀_ge4, hqa_gt]
  · have hq_ne2 : q ≠ 2 := by rintro rfl; exact absurd hq_odd (by decide)
    have hq3 : 3 ≤ q := by omega
    have hpade := Nat.dyadic_binomialPade_obstruction_odd hq3 hq_odd hz
      ha_pos p₀ q₀ hM_le_b hdvd
    have hq_pow : q ^ (2 * N) ≤ 2 ^ (2 * q * N) := by
      calc q ^ (2 * N)
        _ ≤ (2 ^ q) ^ (2 * N) := Nat.pow_le_pow_left Nat.lt_two_pow_self.le (2 * N)
        _ = 2 ^ (2 * q * N) := by rw [← pow_mul]; ring_nf
    have hlt_pow : 2 ^ (N * a) < 2 ^ (2 * q * N + ((p₀ + 1) * a + 3 * N + 4)) := by
      calc 2 ^ (N * a)
        _ ≤ q ^ (2 * N) * (2 ^ ((p₀ + 1) * a + 3 * N + 1) + z * 2 ^ (q₀ * a + 3 * N + 1)) := hpade
        _ < 2 ^ (2 * q * N) * 2 ^ ((p₀ + 1) * a + 3 * N + 4) :=
            Nat.mul_lt_mul_of_le_of_lt hq_pow hrhs_bound (by positivity)
        _ = 2 ^ (2 * q * N + ((p₀ + 1) * a + 3 * N + 4)) := (pow_add _ _ _).symm
    have hexp_lt : N * a < 2 * q * N + ((p₀ + 1) * a + 3 * N + 4) :=
      (Nat.pow_lt_pow_iff_right (by norm_num)).mp hlt_pow
    have hNa : N * a = (p₀ + 1) * a + q₀ * a := by dsimp [N]; ring
    have hqN : 2 * q * N + 3 * N + 4 ≤ (14 * q + 25) * q₀ := by
      have h1 : 2 * q * N ≤ 2 * q * (7 * q₀) := Nat.mul_le_mul_left (2 * q) hN_le
      linarith only [h1, hN_le, hq₀_ge4]
    have hqa : (14 * q + 25) * q₀ ≤ q₀ * a := by
      rw [mul_comm _ q₀]; exact Nat.mul_le_mul_left q₀ (by omega)
    linarith only [hexp_lt, hNa, hqN, hqa]

private lemma finite_branch1 {q : ℕ} (hq : q.Prime) :
    {t : ℕ × ℕ × ℕ | 0 < t.1 ∧ t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧
      16 * q * t.1 < t.2.2 ∧ 16 * q * (t.2.2 - t.2.1) < t.2.2 ∧
      ∃ z : ℕ, Odd z ∧ z ^ q = 1 + 2 ^ t.1 + 2 ^ t.2.1 + 2 ^ t.2.2}.Finite := by
  have hq2 : 2 ≤ q := hq.two_le
  set A_q : ℕ := 64 * (q + 4)
  suffices hfin_a : ∀ a₀ ∈ Icc 1 A_q,
      {t : ℕ × ℕ × ℕ | t.1 = a₀ ∧ 0 < t.1 ∧ t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧
        16 * q * (t.2.2 - t.2.1) < t.2.2 ∧
        ∃ z : ℕ, Odd z ∧ z ^ q = 1 + 2 ^ t.1 + 2 ^ t.2.1 + 2 ^ t.2.2}.Finite by
    refine (Set.Finite.biUnion (Finset.finite_toSet (Icc 1 A_q)) hfin_a).subset ?_
    rintro t ⟨ha0, hab, hbc, hac, hcb, z, hz, heq⟩
    by_cases ha_le : t.1 ≤ A_q
    · exact Set.mem_biUnion (mem_Icc.mpr ⟨ha0, ha_le⟩) ⟨rfl, ha0, hab, hbc, hcb, z, hz, heq⟩
    · push Not at ha_le
      exact (not_odd_pow_eq_four_binary_digits_middle_clump hq hz hab hbc ha_le hac hcb heq).elim
  intro a₀ ha₀
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set m₀ : ℕ := 1 + 2 ^ a₀
  have hroth := PaperLib.Nat.finite_setOf_odd_padicNorm_two_pow_sub_le (q := q) (m₀ := m₀) hq2
    (by dsimp [m₀]; exact Nat.le_add_right 1 _) (ε := 1 / 4) (by norm_num)
  set Z_max : ℕ := hroth.toFinset.sup id + 2
  set C₀ : ℕ := max 32 (Z_max ^ q + 1)
  refine (finite_triples_lt C₀).subset ?_
  rintro ⟨a, b, c⟩ ⟨ha_eq, ha_pos, hab, hbc, hcb, z, hz, heq⟩
  dsimp only at ha_eq ha_pos hab hbc hcb heq
  change a < C₀ ∧ b < C₀ ∧ c < C₀
  subst ha_eq
  suffices hc_lt : c < C₀ from ⟨by omega, by omega, hc_lt⟩
  by_cases hc32 : c < 32
  · exact hc32.trans_le (le_max_left _ _)
  push Not at hc32
  have hz_mem : z ∈ hroth.toFinset := by
    rw [Set.Finite.mem_toFinset]
    refine ⟨hz, ?_⟩
    have hdvd : ((2 ^ b : ℕ) : ℤ) ∣ (z : ℤ) ^ q - (m₀ : ℤ) := by
      refine ⟨1 + (2 : ℤ) ^ (c - b), ?_⟩
      have hc_eq : 2 ^ c = 2 ^ b * 2 ^ (c - b) := by rw [← pow_add]; congr 1; omega
      have heqZ : (z : ℤ) ^ q = (m₀ : ℤ) + ((2 ^ b : ℕ) : ℤ) + ((2 ^ c : ℕ) : ℤ) := by
        dsimp [m₀]; exact_mod_cast heq
      rw [heqZ, hc_eq]; push_cast; ring
    obtain ⟨k_z, hk_z⟩ := hdvd
    have hnorm_le : (padicNorm 2 ((z : ℚ) ^ q - (m₀ : ℚ)) : ℝ) ≤ (2 : ℝ) ^ (-(b : ℤ)) := by
      have hcast : (z : ℚ) ^ q - (m₀ : ℚ) = (2 : ℚ) ^ b * (k_z : ℚ) := by exact_mod_cast hk_z
      have h2_norm : padicNorm 2 ((2 : ℚ) ^ b) = ((2 : ℚ) ^ b)⁻¹ := by
        have hv : padicValRat 2 2 = 1 := padicValRat.self (by norm_num)
        simp [hv]
      have hq_le : padicNorm 2 ((z : ℚ) ^ q - (m₀ : ℚ)) ≤ ((2 : ℚ) ^ b)⁻¹ := by
        rw [hcast, padicNorm.mul, h2_norm]
        exact mul_le_of_le_one_right (by positivity) (padicNorm.of_int k_z)
      simpa [zpow_neg, zpow_natCast] using (Rat.cast_le (K := ℝ).mpr hq_le)
    have hz_lt_pow : (z : ℝ) ≤ (2 : ℝ) ^ (((c : ℝ) + 2) / 2) := by
      have hz2 : z ^ 2 ≤ 2 ^ (c + 2) := by
        have hzq : z ^ 2 ≤ z ^ q := Nat.pow_le_pow_right (Odd.pos hz) hq2
        have hlt : z ^ q < 2 ^ (c + 2) := by
          have ha_lt : 2 ^ a < 2 ^ c := Nat.pow_lt_pow_right (by norm_num) (hab.trans hbc)
          have hb_lt : 2 ^ b < 2 ^ c := Nat.pow_lt_pow_right (by norm_num) hbc
          have h1_lt : 1 ≤ 2 ^ c := Nat.one_le_pow c 2 (by norm_num)
          rw [heq, pow_add]; norm_num; omega
        omega
      have hR2 : (z : ℝ) ^ 2 ≤ ((2 : ℝ) ^ (((c : ℝ) + 2) / 2)) ^ 2 := by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num),
          show ((2 : ℕ) : ℝ) = (2 : ℝ) by norm_num, div_mul_cancel₀ _ (by norm_num),
          show (c : ℝ) + 2 = ((c + 2 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
        exact_mod_cast hz2
      nlinarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (((c : ℝ) + 2) / 2)]
    have hb_big : 31 * c < 32 * b := by
      have h32 : 32 * (c - b) ≤ 16 * q * (c - b) := Nat.mul_le_mul_right (c - b) (by omega)
      omega
    have hexp_ineq : -(b : ℝ) ≤ -(1 + (1 / 4 : ℝ)) * (((c : ℝ) + 2) / 2) := by
      have hbR : (31 : ℝ) * c ≤ 32 * (b : ℝ) := by exact_mod_cast hb_big.le
      have hcR : (32 : ℝ) ≤ c := by exact_mod_cast hc32
      linarith
    have hzR_pos : (0 : ℝ) < z := Nat.cast_pos.mpr (Odd.pos hz)
    calc (padicNorm 2 ((z : ℚ) ^ q - (m₀ : ℚ)) : ℝ)
      _ ≤ (2 : ℝ) ^ (-(b : ℤ)) := hnorm_le
      _ = (2 : ℝ) ^ (-(b : ℝ)) := by rw [← Real.rpow_intCast]; simp
      _ ≤ (2 : ℝ) ^ (-(1 + (1 / 4 : ℝ)) * (((c : ℝ) + 2) / 2)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_ineq
      _ = ((2 : ℝ) ^ (((c : ℝ) + 2) / 2)) ^ (-(1 + (1 / 4 : ℝ))) := by
          rw [← Real.rpow_mul (by norm_num), mul_comm]
      _ ≤ (z : ℝ) ^ (-(1 + (1 / 4 : ℝ))) :=
          Real.rpow_le_rpow_of_nonpos hzR_pos hz_lt_pow (by norm_num)
  have hz_le_max : z ≤ Z_max := by
    have hle : z ≤ hroth.toFinset.sup id := Finset.le_sup (f := id) hz_mem
    dsimp [Z_max]; omega
  have hc_lt_2c : c < 2 ^ c := Nat.lt_two_pow_self
  have h2c_lt : 2 ^ c < z ^ q := by
    rw [heq]; have : 0 < 1 + 2 ^ a + 2 ^ b := by positivity
    omega
  have hzq_le : z ^ q ≤ Z_max ^ q := Nat.pow_le_pow_left hz_le_max q
  exact lt_of_lt_of_le (by omega : c < Z_max ^ q + 1) (le_max_right _ _)

end Nat

private def stepExpB2 : Fin 3 → ℕ × ℕ × ℕ → ℤ
  | 0, t => (t.1 : ℤ) - t.2.2
  | 1, t => (t.2.1 : ℤ) - t.2.2
  | 2, t => -(t.2.2 : ℤ)

private lemma archimedean_trunc_err_le {q : ℕ} (hq_pos : 0 < q) (r_mod : Fin q)
    {δ₀ C_arch : ℝ} (hδ₀_pos : 0 < δ₀) (hC_arch_pos : 0 < C_arch)
    (happrox_arch : ∀ u : ℚ, 0 ≤ (u : ℝ) → (u : ℝ) ≤ δ₀ →
      |(((Polynomial.binomialTrunc (64 * q) (1 / (q : ℚ))).eval u : ℚ) : ℝ) -
        (1 + (u : ℝ)) ^ (1 / (q : ℝ))| ≤ C_arch * (u : ℝ) ^ (64 * q + 1))
    {t : ℕ × ℕ × ℕ} (hab : t.1 < t.2.1) (hbc : t.2.1 < t.2.2)
    (hgap_c : t.2.2 ≤ 16 * q * (t.2.2 - t.2.1)) (hc_mod : t.2.2 % q = r_mod.1)
    (hc_thresh : max (16 * q * max 2 (⌈3 / δ₀⌉₊ + 1) + 1)
      (⌈C_arch * (3 : ℝ) ^ (64 * q) * 3⌉₊ + 4) ≤ t.2.2)
    {z : ℕ} (heq : z ^ q = 1 + 2 ^ t.1 + 2 ^ t.2.1 + 2 ^ t.2.2) :
    |(z : ℝ) - (2 : ℝ) ^ ((r_mod.1 : ℝ) / (q : ℝ)) * (2 : ℝ) ^ (t.2.2 / q) *
      (((Polynomial.binomialTrunc (64 * q) (1 / (q : ℚ))).eval
        (∑ j : Fin 3, (2 : ℚ) ^ (stepExpB2 j t)) : ℚ) : ℝ)| ≤
      (2 : ℝ) ^ (-(t.2.2 : ℤ)) := by
  set N₀ : ℕ := 64 * q
  set C_err : ℝ := C_arch * (3 : ℝ) ^ N₀ * 3
  set g_min : ℕ := max 2 (⌈3 / δ₀⌉₊ + 1)
  let ζ_r : ℝ := (2 : ℝ) ^ ((r_mod.1 : ℝ) / (q : ℝ))
  set a := t.1; set b := t.2.1; set c := t.2.2
  set g : ℕ := c - b
  have hg_ge : g_min < g := by
    have h1 : 16 * q * g_min < max (16 * q * g_min + 1) (⌈C_err⌉₊ + 4) :=
      lt_of_lt_of_le (by omega) (le_max_left _ _)
    nlinarith
  let u_t : ℚ := ∑ j : Fin 3, (2 : ℚ) ^ (stepExpB2 j t)
  have hu_nn : 0 ≤ (u_t : ℝ) := by
    dsimp [u_t]; push_cast
    exact sum_nonneg fun j _ ↦ by positivity
  have hu_le_3g : (u_t : ℝ) ≤ 3 * (2 : ℝ) ^ (-(g : ℤ)) := by
    dsimp [u_t]; rw [Fin.sum_univ_three]; push_cast
    have h0 : (2 : ℝ) ^ (stepExpB2 0 t) ≤ (2 : ℝ) ^ (-(g : ℤ)) :=
      zpow_le_zpow_right₀ (by norm_num) (by dsimp [stepExpB2]; omega)
    have h1 : (2 : ℝ) ^ (stepExpB2 1 t) ≤ (2 : ℝ) ^ (-(g : ℤ)) :=
      zpow_le_zpow_right₀ (by norm_num) (by dsimp [stepExpB2]; omega)
    have h2 : (2 : ℝ) ^ (stepExpB2 2 t) ≤ (2 : ℝ) ^ (-(g : ℤ)) :=
      zpow_le_zpow_right₀ (by norm_num) (by dsimp [stepExpB2]; omega)
    linarith
  have hu_le_δ₀ : (u_t : ℝ) ≤ δ₀ := by
    refine hu_le_3g.trans ?_
    have hg_ceil : ⌈3 / δ₀⌉₊ < g := by
      have := le_max_right 2 (⌈3 / δ₀⌉₊ + 1)
      dsimp [g_min] at hg_ge; omega
    have hpow_g : 3 / δ₀ ≤ (2 : ℝ) ^ g := by
      have h1 : 3 / δ₀ ≤ (g : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hg_ceil.le)
      have h2 : (g : ℝ) ≤ (2 : ℝ) ^ g := by exact_mod_cast Nat.lt_two_pow_self.le
      linarith
    rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    have h3 := mul_le_mul_of_nonneg_right hpow_g hδ₀_pos.le
    rw [div_mul_cancel₀ _ hδ₀_pos.ne'] at h3
    linarith
  have hz_formula : (z : ℝ) =
      ζ_r * (2 : ℝ) ^ (c / q) * (1 + (u_t : ℝ)) ^ (1 / (q : ℝ)) := by
    have hzqR : (z : ℝ) ^ q = (2 : ℝ) ^ c * (1 + (u_t : ℝ)) := by
      have heqR : (z : ℝ) ^ q = 1 + (2 : ℝ) ^ a + (2 : ℝ) ^ b + (2 : ℝ) ^ c := by
        exact_mod_cast heq
      dsimp [u_t]; rw [Fin.sum_univ_three]; push_cast
      simp only [stepExpB2]
      rw [zpow_sub₀ (by norm_num), zpow_sub₀ (by norm_num), zpow_neg, zpow_natCast,
        zpow_natCast, zpow_natCast, heqR]
      have h2c : (2 : ℝ) ^ c ≠ 0 := by positivity
      field_simp [h2c]; ring
    have hc_split : ζ_r * (2 : ℝ) ^ (c / q) = (2 : ℝ) ^ ((c : ℝ) / (q : ℝ)) := by
      dsimp [ζ_r]
      rw [← Real.rpow_natCast (2 : ℝ) (c / q), ← Real.rpow_add (by norm_num)]
      congr 1
      have hd := (Nat.div_add_mod c q).symm
      rw [hc_mod] at hd
      have hdR : (c : ℝ) = (q : ℝ) * ((c / q : ℕ) : ℝ) + (r_mod.1 : ℝ) := by
        exact_mod_cast hd
      have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq_pos.ne'
      rw [hdR]; field_simp [hqR]; ring
    rw [hc_split]
    have hrhs_nn : 0 ≤ (2 : ℝ) ^ ((c : ℝ) / (q : ℝ)) * (1 + (u_t : ℝ)) ^ (1 / (q : ℝ)) := by
      positivity
    have hrhs_pow : ((2 : ℝ) ^ ((c : ℝ) / (q : ℝ)) * (1 + (u_t : ℝ)) ^ (1 / (q : ℝ))) ^ q =
        (z : ℝ) ^ q := by
      rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
        div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hq_pos.ne'), Real.rpow_natCast,
        ← Real.rpow_natCast ((1 + _) ^ _), ← Real.rpow_mul (by linarith),
        one_div_mul_cancel (Nat.cast_ne_zero.mpr hq_pos.ne'), Real.rpow_one, hzqR]
    exact (pow_left_inj₀ (Nat.cast_nonneg z) hrhs_nn hq_pos.ne').mp hrhs_pow.symm
  have hζc_le : ζ_r * (2 : ℝ) ^ (c / q) ≤ (2 : ℝ) ^ c := by
    dsimp [ζ_r]
    rw [← Real.rpow_natCast (2 : ℝ) (c / q), ← Real.rpow_add (by norm_num),
      ← Real.rpow_natCast (2 : ℝ) c]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have hd := (Nat.div_add_mod c q).symm
    rw [hc_mod] at hd
    have hdR : (c : ℝ) = (q : ℝ) * ((c / q : ℕ) : ℝ) + (r_mod.1 : ℝ) := by exact_mod_cast hd
    have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq_pos
    have hqR_pos : (0 : ℝ) < q := by positivity
    rw [div_add' _ _ _ hqR_pos.ne', div_le_iff₀ hqR_pos]
    nlinarith [Nat.cast_nonneg (α := ℝ) r_mod.1, Nat.cast_nonneg (α := ℝ) (c / q)]
  rw [hz_formula, ← mul_sub, abs_mul, abs_of_pos (by dsimp [ζ_r]; positivity), abs_sub_comm]
  calc (ζ_r * (2 : ℝ) ^ (c / q)) *
        |(((Polynomial.binomialTrunc N₀ (1 / (q : ℚ))).eval u_t : ℚ) : ℝ) -
          (1 + (u_t : ℝ)) ^ (1 / (q : ℝ))|
    _ ≤ (2 : ℝ) ^ c * (C_arch * (u_t : ℝ) ^ (N₀ + 1)) :=
        mul_le_mul hζc_le (happrox_arch u_t hu_nn hu_le_δ₀) (abs_nonneg _) (by positivity)
    _ ≤ (2 : ℝ) ^ c * (C_arch * (3 * (2 : ℝ) ^ (-(g : ℤ))) ^ (N₀ + 1)) := by
        gcongr
    _ = C_err * ((2 : ℝ) ^ (c : ℤ) * (2 : ℝ) ^ (-(((N₀ + 1) * g : ℕ) : ℤ))) := by
        have hexp_eq :
            ((2 : ℝ) ^ (-(g : ℤ))) ^ (N₀ + 1) = (2 : ℝ) ^ (-(((N₀ + 1) * g : ℕ) : ℤ)) := by
          rw [← zpow_natCast, ← zpow_mul]; congr 1; push_cast; ring
        dsimp only [C_err]
        rw [mul_pow, pow_succ (3 : ℝ) N₀, zpow_natCast (2 : ℝ) c, hexp_eq]; ring
    _ ≤ C_err * (2 : ℝ) ^ (-(3 * (c : ℤ))) := by
        rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        refine mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ (by norm_num) ?_)
          (by dsimp [C_err]; positivity)
        have hNg : 4 * c ≤ (N₀ + 1) * g := by dsimp [N₀]; nlinarith
        omega
    _ ≤ (2 : ℝ) ^ (2 * c) * (2 : ℝ) ^ (-(3 * (c : ℤ))) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have hc_gt : ⌈C_err⌉₊ < c := lt_of_lt_of_le (by omega)
          ((le_max_right _ _).trans hc_thresh)
        have h1 : C_err ≤ (c : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hc_gt.le)
        have h2 : (c : ℝ) ≤ (2 : ℝ) ^ (2 * c) := by
          exact_mod_cast (by omega : c ≤ 2 * c).trans Nat.lt_two_pow_self.le
        linarith
    _ = (2 : ℝ) ^ (-(c : ℤ)) := by
        rw [← zpow_natCast (2 : ℝ) (2 * c), ← zpow_add₀ (by norm_num)]
        congr 1; push_cast; omega

private lemma finite_branch2_subspace {q : ℕ} (hq : q.Prime) :
    ∀ (r : ℕ) (p₀ : Fin 3 → ℚ) (V : Submodule ℚ (Fin 3 → ℚ)),
      Module.finrank ℚ V = r →
        {t : ℕ × ℕ × ℕ | 0 < t.1 ∧ t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧
          t.2.2 ≤ 16 * q * (t.2.2 - t.2.1) ∧ vecOfTriple t - p₀ ∈ V ∧
          ∃ z : ℕ, Odd z ∧ z ^ q = 1 + 2 ^ t.1 + 2 ^ t.2.1 + 2 ^ t.2.2}.Finite := by
  classical
  have hq2 : 2 ≤ q := hq.two_le
  have hq_pos : 0 < q := by omega
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro p₀ V hr_eq
    suffices hmod : ∀ r_mod : Fin q,
        {t : ℕ × ℕ × ℕ | 0 < t.1 ∧ t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧
          t.2.2 ≤ 16 * q * (t.2.2 - t.2.1) ∧ t.2.2 % q = r_mod.1 ∧
          vecOfTriple t - p₀ ∈ V ∧
          ∃ z : ℕ, Odd z ∧ z ^ q = 1 + 2 ^ t.1 + 2 ^ t.2.1 + 2 ^ t.2.2}.Finite by
      refine (Set.finite_iUnion hmod).subset ?_
      intro t ⟨h1, h2, h3, h4, h5, h6⟩
      exact Set.mem_iUnion.mpr
        ⟨⟨t.2.2 % q, Nat.mod_lt _ hq_pos⟩, h1, h2, h3, h4, rfl, h5, h6⟩
    intro r_mod
    set N₀ : ℕ := 64 * q
    obtain ⟨δ₀, C_arch, hδ₀_pos, hC_arch_ge1, happrox_arch⟩ :=
      binomialTrunc_archimedean_approx hq2 N₀
    set C_err : ℝ := C_arch * (3 : ℝ) ^ N₀ * 3
    set g_min : ℕ := max 2 (⌈3 / δ₀⌉₊ + 1)
    set C_thresh : ℕ := max (16 * q * g_min + 1) (⌈C_err⌉₊ + 4)
    let S_all : Set (ℕ × ℕ × ℕ) :=
      {t | 0 < t.1 ∧ t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧
        t.2.2 ≤ 16 * q * (t.2.2 - t.2.1) ∧ t.2.2 % q = r_mod.1 ∧
        vecOfTriple t - p₀ ∈ V ∧
        ∃ z : ℕ, Odd z ∧ z ^ q = 1 + 2 ^ t.1 + 2 ^ t.2.1 + 2 ^ t.2.2}
    let S_large : Set (ℕ × ℕ × ℕ) := {t ∈ S_all | C_thresh ≤ t.2.2}
    suffices hlarge_fin : S_large.Finite by
      refine ((finite_triples_lt C_thresh).union hlarge_fin).subset fun t ht ↦ ?_
      by_cases hlt : t.2.2 < C_thresh
      · have hord := ht.1; have hab := ht.2.1; have hbc := ht.2.2.1
        exact Or.inl ⟨by omega, by omega, hlt⟩
      · exact Or.inr ⟨ht, by omega⟩
    by_cases hne_S : S_large.Nonempty
    swap
    · rw [Set.not_nonempty_iff_eq_empty.mp hne_S]; exact Set.finite_empty
    obtain ⟨t₀, ht₀⟩ := hne_S
    let WIdx := Σ k : Fin (N₀ + 1), (Fin k.1 → Fin 3)
    let stepLin : Fin 3 → Dual ℚ (Fin 3 → ℚ)
      | 0 => proj3 0 - proj3 2
      | 1 => proj3 1 - proj3 2
      | 2 => -proj3 2
    let expW : WIdx → ℕ × ℕ × ℕ → ℤ := fun w t ↦
      ((t.2.2 / q : ℕ) : ℤ) + ∑ m : Fin w.1.1, stepExpB2 (w.2 m) t
    let linW : WIdx → Dual ℚ (Fin 3 → ℚ) := fun w ↦
      (1 / (q : ℚ)) • proj3 2 +
        ∑ m : Fin w.1.1, stepLin (w.2 m)
    have hstep_lin_j (t₁ t₂ : ℕ × ℕ × ℕ) (j : Fin 3) :
        ((stepExpB2 j t₂ - stepExpB2 j t₁ : ℤ) : ℚ) =
          stepLin j (vecOfTriple t₂ - vecOfTriple t₁) := by
      fin_cases j <;> simp [stepExpB2, stepLin, vecOfTriple] <;> ring
    have hexpW_lin {t₁ t₂ : ℕ × ℕ × ℕ} (ht₁ : t₁ ∈ S_large) (ht₂ : t₂ ∈ S_large) (w : WIdx) :
        ((expW w t₂ - expW w t₁ : ℤ) : ℚ) = linW w (vecOfTriple t₂ - vecOfTriple t₁) := by
      have hm1 : t₁.2.2 % q = r_mod.1 := ht₁.1.2.2.2.2.1
      have hm2 : t₂.2.2 % q = r_mod.1 := ht₂.1.2.2.2.2.1
      have hdiv_eq : (((t₂.2.2 / q : ℕ) : ℤ) - ((t₁.2.2 / q : ℕ) : ℤ) : ℚ) =
          (1 / (q : ℚ)) * ((t₂.2.2 : ℚ) - (t₁.2.2 : ℚ)) := by
        have hd1 := (Nat.div_add_mod t₁.2.2 q).symm
        have hd2 := (Nat.div_add_mod t₂.2.2 q).symm
        rw [hm1] at hd1; rw [hm2] at hd2
        have hd1Q : (t₁.2.2 : ℚ) = (q : ℚ) * ((t₁.2.2 / q : ℕ) : ℚ) + (r_mod.1 : ℚ) := by
          exact_mod_cast hd1
        have hd2Q : (t₂.2.2 : ℚ) = (q : ℚ) * ((t₂.2.2 / q : ℕ) : ℚ) + (r_mod.1 : ℚ) := by
          exact_mod_cast hd2
        have hqQ : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq_pos.ne'
        simp only [Int.cast_natCast]
        rw [hd1Q, hd2Q]; field_simp [hqQ]; ring
      dsimp only [expW, linW]
      rw [add_sub_add_comm, Int.cast_add, Int.cast_sub, hdiv_eq]
      simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.sum_apply]
      refine congrArg₂ (· + ·) ?_ ?_
      · simp [vecOfTriple]
      · rw [← sum_sub_distrib, Int.cast_sum]
        exact sum_congr rfl fun m _ ↦ hstep_lin_j t₁ t₂ (w.2 m)
    let Φ : Finset (Dual ℚ V) := univ.image fun w : WIdx ↦ (linW w).domRestrict V
    choose rep hrep using fun (f : Φ) ↦ mem_image.mp f.2
    have hfiber_shift {t : ℕ × ℕ × ℕ} (ht : t ∈ S_large) (φ : Φ) {w : WIdx}
        (hw : (linW w).domRestrict V = φ.1) :
        expW w t - expW (rep φ) t = expW w t₀ - expW (rep φ) t₀ := by
      have hQ : (((expW w t - expW w t₀) - (expW (rep φ) t - expW (rep φ) t₀) : ℤ) : ℚ) = 0 := by
        rw [Int.cast_sub, hexpW_lin ht₀ ht w, hexpW_lin ht₀ ht (rep φ)]
        have hvV : vecOfTriple t - vecOfTriple t₀ ∈ V := by
          simpa [sub_sub_sub_cancel_right] using V.sub_mem ht.1.2.2.2.2.2.1 ht₀.1.2.2.2.2.2.1
        change (linW w).domRestrict V ⟨_, hvV⟩ - (linW (rep φ)).domRestrict V ⟨_, hvV⟩ = 0
        rw [hw, (hrep φ).2, sub_self]
      have hZ : (expW w t - expW w t₀) - (expW (rep φ) t - expW (rep φ) t₀) = 0 := by
        exact_mod_cast hQ
      omega
    let B_coeff : Φ → ℚ := fun φ ↦
      ∑ w ∈ univ.filter (fun w : WIdx ↦ (linW w).domRestrict V = φ.1),
        Ring.choose (1 / (q : ℚ)) w.1.1 * (2 : ℚ) ^ (expW w t₀ - expW (rep φ) t₀)
    let Φ_nz : Finset Φ := univ.filter fun φ : Φ ↦ B_coeff φ ≠ 0
    have hsum_eval {t : ℕ × ℕ × ℕ} (ht : t ∈ S_large) :
        (2 : ℚ) ^ (t.2.2 / q) *
          (Polynomial.binomialTrunc N₀ (1 / (q : ℚ))).eval
            (∑ j : Fin 3, (2 : ℚ) ^ (stepExpB2 j t)) =
          ∑ φ : Φ_nz, B_coeff φ.1 * (2 : ℚ) ^ (expW (rep φ.1) t) := by
      rw [binomialTrunc_eval_three_zpow, Finset.mul_sum]
      have hterm_eq : (∑ w : WIdx,
          (2 : ℚ) ^ (t.2.2 / q) *
            (Ring.choose (1 / (q : ℚ)) w.1.1 * (2 : ℚ) ^ (∑ m : Fin w.1.1, stepExpB2 (w.2 m) t))) =
          ∑ w : WIdx, Ring.choose (1 / (q : ℚ)) w.1.1 * (2 : ℚ) ^ (expW w t) := by
        refine sum_congr rfl fun w _ ↦ ?_
        dsimp only [expW]
        rw [zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0), zpow_natCast]; ring
      rw [hterm_eq]
      have hpart := (Finset.sum_fiberwise_of_maps_to (s := (univ : Finset WIdx)) (t := Φ)
        (g := fun w : WIdx ↦ (linW w).domRestrict V)
        (fun w _ ↦ mem_image_of_mem _ (mem_univ w))
        (fun w ↦ Ring.choose (1 / (q : ℚ)) w.1.1 * (2 : ℚ) ^ (expW w t))).symm
      rw [hpart, ← Finset.sum_coe_sort Φ]
      have hΦ_eq : (∑ φ : Φ,
          ∑ w ∈ univ.filter (fun w : WIdx ↦ (linW w).domRestrict V = φ.1),
            Ring.choose (1 / (q : ℚ)) w.1.1 * (2 : ℚ) ^ (expW w t)) =
          ∑ φ : Φ, B_coeff φ * (2 : ℚ) ^ (expW (rep φ) t) := by
        refine sum_congr rfl fun φ _ ↦ ?_
        simp only [B_coeff, Finset.sum_mul]
        refine sum_congr rfl fun w hw ↦ ?_
        have hexp_sh : expW w t = (expW w t₀ - expW (rep φ) t₀) + expW (rep φ) t := by
          have := hfiber_shift ht φ (mem_filter.mp hw).2; omega
        rw [hexp_sh, zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0), mul_assoc]
      rw [hΦ_eq, Finset.sum_coe_sort Φ_nz (f := fun φ ↦ B_coeff φ * (2 : ℚ) ^ (expW (rep φ) t))]
      exact (Finset.sum_subset (subset_univ Φ_nz) fun φ _ hφ ↦ by
        have h0 : B_coeff φ = 0 := by simpa [Φ_nz] using hφ
        simp [h0]).symm
    let ζ_r : ℝ := (2 : ℝ) ^ ((r_mod.1 : ℝ) / (q : ℝ))
    have h_err_bound {t : ℕ × ℕ × ℕ} (ht : t ∈ S_large) {z : ℕ}
        (heq : z ^ q = 1 + 2 ^ t.1 + 2 ^ t.2.1 + 2 ^ t.2.2) :
        |(z : ℝ) - ∑ φ : Φ_nz,
          ((B_coeff φ.1 : ℝ) * ζ_r) * (2 : ℝ) ^ (expW (rep φ.1) t)| ≤
            (2 : ℝ) ^ (-(t.2.2 : ℤ)) := by
      have hsum_real : ∑ φ : Φ_nz, ((B_coeff φ.1 : ℝ) * ζ_r) * (2 : ℝ) ^ (expW (rep φ.1) t) =
          ζ_r * (2 : ℝ) ^ (t.2.2 / q) *
            (((Polynomial.binomialTrunc N₀ (1 / (q : ℚ))).eval
              (∑ j : Fin 3, (2 : ℚ) ^ (stepExpB2 j t)) : ℚ) : ℝ) := by
        have hQ := congrArg ((↑) : ℚ → ℝ) (hsum_eval ht)
        simp only [Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_sum,
          Rat.cast_zpow] at hQ
        calc ∑ φ : Φ_nz, ((B_coeff φ.1 : ℝ) * ζ_r) * (2 : ℝ) ^ (expW (rep φ.1) t)
          _ = ζ_r * ∑ φ : Φ_nz, (B_coeff φ.1 : ℝ) * (2 : ℝ) ^ (expW (rep φ.1) t) := by
              rw [Finset.mul_sum]; refine sum_congr rfl fun φ _ ↦ by ring
          _ = ζ_r * ((2 : ℝ) ^ (t.2.2 / q) *
                (((Polynomial.binomialTrunc N₀ (1 / (q : ℚ))).eval
                  (∑ j : Fin 3, (2 : ℚ) ^ (stepExpB2 j t)) : ℚ) : ℝ)) := by
              rw [← hQ]
          _ = _ := by ring
      rw [hsum_real]
      exact archimedean_trunc_err_le hq_pos r_mod hδ₀_pos (by linarith) happrox_arch
        ht.1.2.1 ht.1.2.2.1 ht.1.2.2.2.1 ht.1.2.2.2.2.1 ht.2 heq
    have hΦ_ne : Nonempty Φ_nz := by
      by_contra hempty
      rw [not_nonempty_iff] at hempty
      obtain ⟨z₀, hz₀, heq₀⟩ := ht₀.1.2.2.2.2.2.2
      have herr₀ := h_err_bound ht₀ heq₀
      have hsum0 : (∑ φ : Φ_nz, ((B_coeff φ.1 : ℝ) * ζ_r) * (2 : ℝ) ^ (expW (rep φ.1) t₀)) = 0 :=
        Finset.sum_eq_zero fun φ _ ↦ (hempty.elim φ)
      rw [hsum0, sub_zero, abs_of_nonneg (Nat.cast_nonneg z₀)] at herr₀
      have hz₀_ge1 : (1 : ℝ) ≤ z₀ := Nat.one_le_cast.mpr (Odd.pos hz₀)
      have hpow_lt1 : (2 : ℝ) ^ (-(t₀.2.2 : ℤ)) < 1 :=
        zpow_lt_one_of_neg₀ (by norm_num) (by have := ht₀.2; dsimp [C_thresh] at this; omega)
      linarith
    have hζ_int : IsIntegral ℚ ζ_r := by
      refine ⟨X ^ q - C ((2 ^ r_mod.1 : ℕ) : ℚ), monic_X_pow_sub_C _ hq_pos.ne', ?_⟩
      have hpow : ζ_r ^ q = (2 : ℝ) ^ r_mod.1 := by
        dsimp [ζ_r]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
          div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hq_pos.ne'), Real.rpow_natCast]
      simp [eval₂_sub, eval₂_X_pow, hpow]
    let F : IntermediateField ℚ ℝ := ℚ⟮ζ_r⟯
    have : FiniteDimensional ℚ F := IntermediateField.adjoin.finiteDimensional hζ_int
    let ζF : F := ⟨ζ_r, IntermediateField.mem_adjoin_simple_self ℚ ζ_r⟩
    let γ : Φ_nz → F := fun φ ↦ algebraMap ℚ F (B_coeff φ.1) * ζF
    set ε : ℝ := 1 / (2 * ((N₀ + 1 : ℕ) : ℝ))
    have hε_pos : 0 < ε := by dsimp [ε]; positivity
    obtain ⟨H, hH_nz, hH_cov⟩ :=
      PaperLib.Rat.exists_finset_dyadicOptionTuple_archimedean γ hε_pos
    refine finite_of_finset_option_relations (Φ := Φ_nz) (S := S_large) hq2 p₀ V
      (fun φ ↦ linW (rep φ.1))
      (fun φ₁ φ₂ hne h0 ↦ by
        have h1 : (linW (rep φ₁.1)).domRestrict V = φ₁.1.1 := (hrep φ₁.1).2
        have h2 : (linW (rep φ₂.1)).domRestrict V = φ₂.1.1 := (hrep φ₂.1).2
        have heq_f : φ₁.1.1 = φ₂.1.1 := LinearMap.ext fun x ↦ by
          have hx := LinearMap.congr_fun h0 x
          have hx1 := LinearMap.congr_fun h1 x
          have hx2 := LinearMap.congr_fun h2 x
          simp only [LinearMap.domRestrict_apply, LinearMap.sub_apply,
            LinearMap.zero_apply] at hx hx1 hx2
          linarith
        exact hne (Subtype.ext (Subtype.ext heq_f)))
      (fun φ t ↦ expW (rep φ.1) t)
      (fun t ht ↦ ⟨ht.1.1, ht.1.2.1, ht.1.2.2.1⟩)
      (fun t ht ↦ ht.1.2.2.2.2.2.1)
      (fun _ ht₁ _ ht₂ φ ↦ hexpW_lin ht₁ ht₂ (rep φ.1))
      H hH_nz
      (fun t ht ↦ ?_)
      (fun p' V' hlt_V ↦ ?_)
    · obtain ⟨z, hz, heq⟩ := ht.1.2.2.2.2.2.2
      have hzZ_odd : Odd (z : ℤ) := by obtain ⟨u, rfl⟩ := hz; exact ⟨u, by push_cast; ring⟩
      set B_t : ℕ := (N₀ + 1) * t.2.2
      have hzB : |((z : ℤ) : ℝ)| ≤ (2 : ℝ) ^ B_t := by
        rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg z)]
        have hz2 : z ^ 2 ≤ 2 ^ (2 * B_t) := by
          have hzq : z ^ 2 ≤ z ^ q := Nat.pow_le_pow_right (Odd.pos hz) hq2
          have hlt : z ^ q < 2 ^ (t.2.2 + 2) := by
            have ha_lt : 2 ^ t.1 < 2 ^ t.2.2 :=
              Nat.pow_lt_pow_right (by norm_num) (ht.1.2.1.trans ht.1.2.2.1)
            have hb_lt : 2 ^ t.2.1 < 2 ^ t.2.2 := Nat.pow_lt_pow_right (by norm_num) ht.1.2.2.1
            have h1_lt : 1 ≤ 2 ^ t.2.2 := Nat.one_le_pow t.2.2 2 (by norm_num)
            rw [heq, pow_add]; norm_num; omega
          have hle_exp : t.2.2 + 2 ≤ 2 * B_t := by
            have h4 : 4 ≤ t.2.2 :=
              (Nat.le_add_left 4 _).trans ((le_max_right _ _).trans ht.2)
            dsimp only [B_t]; nlinarith
          exact (hzq.trans hlt.le).trans (Nat.pow_le_pow_right (by norm_num) hle_exp)
        have hR2 : (z : ℝ) ^ 2 ≤ ((2 : ℝ) ^ B_t) ^ 2 := by
          rw [← pow_mul, mul_comm B_t 2]; exact_mod_cast hz2
        nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) B_t]
      have heB (φ : Φ_nz) : (expW (rep φ.1) t).natAbs ≤ B_t := by
        set w := rep φ.1
        have hstep_bd_j (j : Fin 3) : -(t.2.2 : ℤ) ≤ stepExpB2 j t ∧ stepExpB2 j t ≤ 0 := by
          have ha0 := ht.1.1; have hab := ht.1.2.1; have hbc := ht.1.2.2.1
          fin_cases j <;> dsimp [stepExpB2] <;> omega
        have hstep_bd (m : Fin w.1.1) : -(t.2.2 : ℤ) ≤ stepExpB2 (w.2 m) t ∧
            stepExpB2 (w.2 m) t ≤ 0 := hstep_bd_j (w.2 m)
        have hsum_low : -(w.1.1 : ℤ) * (t.2.2 : ℤ) ≤ ∑ m : Fin w.1.1, stepExpB2 (w.2 m) t := by
          have h := sum_le_sum fun m (_ : m ∈ (univ : Finset (Fin w.1.1))) ↦ (hstep_bd m).1
          simpa [mul_comm] using h
        have hsum_high : ∑ m : Fin w.1.1, stepExpB2 (w.2 m) t ≤ 0 :=
          sum_nonpos fun m _ ↦ (hstep_bd m).2
        have hdiv_le : t.2.2 / q ≤ t.2.2 := Nat.div_le_self _ _
        have hw_le : w.1.1 ≤ N₀ := Nat.lt_succ_iff.mp w.1.2
        have hBtZ : ((B_t : ℕ) : ℤ) = ((N₀ : ℤ) + 1) * (t.2.2 : ℤ) := by
          dsimp only [B_t]; push_cast; ring
        have hlow : -((B_t : ℕ) : ℤ) ≤ expW w t := by
          have hwZ : (w.1.1 : ℤ) ≤ N₀ := by exact_mod_cast hw_le
          have hdiv_nn : (0 : ℤ) ≤ ((t.2.2 / q : ℕ) : ℤ) := Nat.cast_nonneg _
          dsimp only [expW]; rw [hBtZ]
          nlinarith [Nat.cast_nonneg (α := ℤ) t.2.2]
        have hhigh : expW w t ≤ (B_t : ℤ) := by
          have hdivZ : ((t.2.2 / q : ℕ) : ℤ) ≤ t.2.2 := by exact_mod_cast hdiv_le
          dsimp only [expW]; rw [hBtZ]
          nlinarith [Nat.cast_nonneg (α := ℤ) N₀, Nat.cast_nonneg (α := ℤ) t.2.2]
        exact natAbs_le_of_bounds hlow hhigh
      have hH_le := PaperLib.Rat.mulHeight_dyadicOptionTuple_le hzZ_odd hzB heB
      have hpow_rpow : ((2 : ℝ) ^ (2 * B_t)) ^ (-ε) = (2 : ℝ) ^ (-(t.2.2 : ℤ)) := by
        rw [← Real.rpow_natCast (2 : ℝ) (2 * B_t), ← Real.rpow_mul (by norm_num),
          ← Real.rpow_intCast]
        congr 1
        dsimp [ε, B_t]
        have hne : ((N₀ + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        push_cast; field_simp [hne]
      have herr_H :
          |((z : ℤ) : ℝ) - ∑ φ : Φ_nz, (γ φ : ℝ) * (2 : ℝ) ^ (expW (rep φ.1) t)| ≤
            Height.mulHeight
              (PaperLib.Rat.dyadicOptionTuple (z : ℤ)
                (fun (φ : Φ_nz) ↦ expW (rep φ.1) t)) ^ (-ε) := by
        have hγ_coe (φ : Φ_nz) : (γ φ : ℝ) = (B_coeff φ.1 : ℝ) * ζ_r := by
          change algebraMap F ℝ (algebraMap ℚ F (B_coeff φ.1) * ζF) = _
          rw [map_mul, ← IsScalarTower.algebraMap_apply ℚ F ℝ]; rfl
        simp only [Int.cast_natCast, hγ_coe]
        exact (h_err_bound ht heq).trans
          ((Real.rpow_le_rpow_of_nonpos (Height.mulHeight_pos _) hH_le (by linarith)).trans_eq'
            hpow_rpow)
      obtain ⟨c, hcH, hrel⟩ := hH_cov (z : ℤ) (fun φ ↦ expW (rep φ.1) t) hzZ_odd herr_H
      exact ⟨c, hcH, (z : ℤ), by exact_mod_cast heq, hrel⟩
    · refine (ih (Module.finrank ℚ V') (hr_eq ▸ hlt_V) p' V' rfl).subset ?_
      intro t ⟨htL, htV'⟩
      exact ⟨htL.1.1, htL.1.2.1, htL.1.2.2.1, htL.1.2.2.2.1, htV', htL.1.2.2.2.2.2.2⟩

private lemma finite_branch3_subspace {q : ℕ} (hq : q.Prime) :
    ∀ (r : ℕ) (p₀ : Fin 3 → ℚ) (V : Submodule ℚ (Fin 3 → ℚ)),
      Module.finrank ℚ V = r →
        {t : ℕ × ℕ × ℕ | 0 < t.1 ∧ t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧
          t.2.2 ≤ 16 * q * t.1 ∧ vecOfTriple t - p₀ ∈ V ∧
          ∃ z : ℕ, Odd z ∧ z ^ q = 1 + 2 ^ t.1 + 2 ^ t.2.1 + 2 ^ t.2.2}.Finite := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hq2 : 2 ≤ q := hq.two_le
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro p₀ V hr_eq
    set N₀ : ℕ := 64 * q
    obtain ⟨a_min, C_padic, ha_min_ge2, hC_padic_ge1, happrox_padic⟩ :=
      binomialTrunc_padic_two_approx hq N₀
    set C_thresh : ℕ := max (16 * q * a_min + 1) (⌈C_padic⌉₊ + 4)
    let S_all : Set (ℕ × ℕ × ℕ) :=
      {t | 0 < t.1 ∧ t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧
        t.2.2 ≤ 16 * q * t.1 ∧ vecOfTriple t - p₀ ∈ V ∧
        ∃ z : ℕ, Odd z ∧ z ^ q = 1 + 2 ^ t.1 + 2 ^ t.2.1 + 2 ^ t.2.2}
    let S_large : Set (ℕ × ℕ × ℕ) := {t ∈ S_all | C_thresh ≤ t.2.2}
    suffices hlarge_fin : S_large.Finite by
      refine ((finite_triples_lt C_thresh).union hlarge_fin).subset fun t ht ↦ ?_
      by_cases hlt : t.2.2 < C_thresh
      · have hab := ht.2.1; have hbc := ht.2.2.1
        exact Or.inl ⟨by omega, by omega, hlt⟩
      · exact Or.inr ⟨ht, by omega⟩
    by_cases hne_S : S_large.Nonempty
    swap
    · rw [Set.not_nonempty_iff_eq_empty.mp hne_S]; exact Set.finite_empty
    obtain ⟨t₀, ht₀⟩ := hne_S
    let WIdx := Σ k : Fin (N₀ + 1), (Fin k.1 → Fin 3)
    let stepExp3 : Fin 3 → ℕ × ℕ × ℕ → ℤ
      | 0, t => (t.1 : ℤ)
      | 1, t => (t.2.1 : ℤ)
      | 2, t => (t.2.2 : ℤ)
    let expW3 : WIdx → ℕ × ℕ × ℕ → ℤ := fun w t ↦
      ∑ m : Fin w.1.1, stepExp3 (w.2 m) t
    let linW3 : WIdx → Dual ℚ (Fin 3 → ℚ) := fun w ↦
      ∑ m : Fin w.1.1, proj3 (w.2 m)
    have hstep3_j (t₁ t₂ : ℕ × ℕ × ℕ) (j : Fin 3) :
        ((stepExp3 j t₂ - stepExp3 j t₁ : ℤ) : ℚ) =
          proj3 j (vecOfTriple t₂ - vecOfTriple t₁) := by
      fin_cases j <;> simp [stepExp3, vecOfTriple]
    have hexpW3_lin {t₁ t₂ : ℕ × ℕ × ℕ} (w : WIdx) :
        ((expW3 w t₂ - expW3 w t₁ : ℤ) : ℚ) = linW3 w (vecOfTriple t₂ - vecOfTriple t₁) := by
      dsimp only [expW3, linW3]
      simp only [LinearMap.sum_apply, ← sum_sub_distrib, Int.cast_sum]
      exact sum_congr rfl fun m _ ↦ hstep3_j t₁ t₂ (w.2 m)
    let Φ : Finset (Dual ℚ V) := univ.image fun w : WIdx ↦ (linW3 w).domRestrict V
    choose rep hrep using fun (f : Φ) ↦ mem_image.mp f.2
    have hfiber_shift {t : ℕ × ℕ × ℕ} (ht : t ∈ S_large) (φ : Φ) {w : WIdx}
        (hw : (linW3 w).domRestrict V = φ.1) :
        expW3 w t - expW3 (rep φ) t = expW3 w t₀ - expW3 (rep φ) t₀ := by
      have hQ :
          (((expW3 w t - expW3 w t₀) - (expW3 (rep φ) t - expW3 (rep φ) t₀) : ℤ) : ℚ) = 0 := by
        rw [Int.cast_sub, hexpW3_lin w, hexpW3_lin (rep φ)]
        have hvV : vecOfTriple t - vecOfTriple t₀ ∈ V := by
          simpa [sub_sub_sub_cancel_right] using V.sub_mem ht.1.2.2.2.2.1 ht₀.1.2.2.2.2.1
        change (linW3 w).domRestrict V ⟨_, hvV⟩ - (linW3 (rep φ)).domRestrict V ⟨_, hvV⟩ = 0
        rw [hw, (hrep φ).2, sub_self]
      have hZ : (expW3 w t - expW3 w t₀) - (expW3 (rep φ) t - expW3 (rep φ) t₀) = 0 := by
        exact_mod_cast hQ
      omega
    let β_coeff : Φ → ℚ := fun φ ↦
      ∑ w ∈ univ.filter (fun w : WIdx ↦ (linW3 w).domRestrict V = φ.1),
        Ring.choose (1 / (q : ℚ)) w.1.1 * (2 : ℚ) ^ (expW3 w t₀ - expW3 (rep φ) t₀)
    let Φ_nz : Finset Φ := univ.filter fun φ : Φ ↦ β_coeff φ ≠ 0
    have hsum_eval {t : ℕ × ℕ × ℕ} (ht : t ∈ S_large) :
        (Polynomial.binomialTrunc N₀ (1 / (q : ℚ))).eval
          (∑ j : Fin 3, (2 : ℚ) ^ (stepExp3 j t)) =
          ∑ φ : Φ_nz, β_coeff φ.1 * (2 : ℚ) ^ (expW3 (rep φ.1) t) := by
      rw [binomialTrunc_eval_three_zpow]
      have hpart := (Finset.sum_fiberwise_of_maps_to (s := (univ : Finset WIdx)) (t := Φ)
        (g := fun w : WIdx ↦ (linW3 w).domRestrict V)
        (fun w _ ↦ mem_image_of_mem _ (mem_univ w))
        (fun w ↦ Ring.choose (1 / (q : ℚ)) w.1.1 * (2 : ℚ) ^ (expW3 w t))).symm
      rw [hpart, ← Finset.sum_coe_sort Φ]
      have hΦ_eq : (∑ φ : Φ,
          ∑ w ∈ univ.filter (fun w : WIdx ↦ (linW3 w).domRestrict V = φ.1),
            Ring.choose (1 / (q : ℚ)) w.1.1 * (2 : ℚ) ^ (expW3 w t)) =
          ∑ φ : Φ, β_coeff φ * (2 : ℚ) ^ (expW3 (rep φ) t) := by
        refine sum_congr rfl fun φ _ ↦ ?_
        simp only [β_coeff, Finset.sum_mul]
        refine sum_congr rfl fun w hw ↦ ?_
        have hexp_sh : expW3 w t = (expW3 w t₀ - expW3 (rep φ) t₀) + expW3 (rep φ) t := by
          have := hfiber_shift ht φ (mem_filter.mp hw).2; omega
        rw [hexp_sh, zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0), mul_assoc]
      rw [hΦ_eq, Finset.sum_coe_sort Φ_nz (f := fun φ ↦ β_coeff φ * (2 : ℚ) ^ (expW3 (rep φ) t))]
      exact (Finset.sum_subset (subset_univ Φ_nz) fun φ _ hφ ↦ by
        have h0 : β_coeff φ = 0 := by simpa [Φ_nz] using hφ
        simp [h0]).symm
    have hex_z' {t : ℕ × ℕ × ℕ} (ht : t ∈ S_large) :
        ∃ z' : ℤ, Odd z' ∧ z'.natAbs ^ q = 1 + 2 ^ t.1 + 2 ^ t.2.1 + 2 ^ t.2.2 ∧
          (4 : ℤ) ∣ z' - 1 ∧
          (z' : ℚ) ^ q = 1 + (2 : ℚ) ^ t.1 + (2 : ℚ) ^ t.2.1 + (2 : ℚ) ^ t.2.2 ∧
          (padicNorm 2 ((z' : ℚ) - ∑ φ : Φ_nz, β_coeff φ.1 * (2 : ℚ) ^ (expW3 (rep φ.1) t)) : ℝ) ≤
            (2 : ℝ) ^ (-(2 * (t.2.2 : ℤ))) := by
      obtain ⟨z, hz, heq⟩ := ht.1.2.2.2.2.2
      have hab : t.1 < t.2.1 := ht.1.2.1
      have hbc : t.2.1 < t.2.2 := ht.1.2.2.1
      have hca : t.2.2 ≤ 16 * q * t.1 := ht.1.2.2.2.1
      have hc_thresh : C_thresh ≤ t.2.2 := ht.2
      have ha_ge_min : a_min ≤ t.1 := by
        have h1 : 16 * q * a_min < C_thresh := lt_of_lt_of_le (by omega) (le_max_left _ _)
        nlinarith
      let t_int : ℤ := (2 : ℤ) ^ t.1 + (2 : ℤ) ^ t.2.1 + (2 : ℤ) ^ t.2.2
      have ht_cast : (t_int : ℚ) = ∑ j : Fin 3, (2 : ℚ) ^ (stepExp3 j t) := by
        rw [Fin.sum_univ_three]; simp [t_int, stepExp3]
      have hdvd_t : ((2 ^ t.1 : ℕ) : ℤ) ∣ t_int := by
        refine ⟨1 + (2 : ℤ) ^ (t.2.1 - t.1) + (2 : ℤ) ^ (t.2.2 - t.1), ?_⟩
        have hb_eq : (2 : ℤ) ^ t.2.1 = (2 : ℤ) ^ t.1 * (2 : ℤ) ^ (t.2.1 - t.1) := by
          rw [← pow_add]; congr 1; omega
        have hc_eq : (2 : ℤ) ^ t.2.2 = (2 : ℤ) ^ t.1 * (2 : ℤ) ^ (t.2.2 - t.1) := by
          rw [← pow_add]; congr 1; omega
        dsimp [t_int]; rw [hb_eq, hc_eq]; ring
      have heq_t : (z : ℤ) ^ q = 1 + t_int := by
        have hZ : (z : ℤ) ^ q = 1 + (2 : ℤ) ^ t.1 + (2 : ℤ) ^ t.2.1 + (2 : ℤ) ^ t.2.2 := by
          exact_mod_cast heq
        dsimp [t_int]; linarith
      have hex_sign : ∃ z' : ℤ, Odd z' ∧ z'.natAbs = z ∧ (4 : ℤ) ∣ z' - 1 ∧
          (z' : ℚ) ^ q = 1 + (t_int : ℚ) := by
        rcases hq.eq_two_or_odd' with rfl | hq_odd
        · obtain ⟨u, rfl⟩ := hz
          rcases Nat.even_or_odd u with ⟨v, rfl⟩ | ⟨v, rfl⟩
          · refine ⟨((2 * (v + v) + 1 : ℕ) : ℤ), ?_, Int.natAbs_natCast _,
              ⟨v, by push_cast; ring⟩, ?_⟩
            · exact ⟨v + v, by push_cast; ring⟩
            · exact_mod_cast heq_t
          · refine ⟨-(((2 * (2 * v + 1) + 1 : ℕ) : ℤ)), ?_,
              (Int.natAbs_neg _).trans (Int.natAbs_natCast _),
              ⟨-(v : ℤ) - 1, by push_cast; ring⟩, ?_⟩
            · exact ⟨-(2 * (v : ℤ) + 2), by push_cast; ring⟩
            · rw [Int.cast_neg, even_two.neg_pow]; exact_mod_cast heq_t
        · refine ⟨(z : ℤ), ?_, Int.natAbs_natCast z, ?_, ?_⟩
          · obtain ⟨u, rfl⟩ := hz; exact ⟨u, by push_cast; ring⟩
          · have ha2 : 2 ≤ t.1 := ha_min_ge2.trans ha_ge_min
            have h4_dvd_t : (4 : ℤ) ∣ t_int := by
              refine dvd_trans ⟨(2 : ℤ) ^ (t.1 - 2), ?_⟩ hdvd_t
              have hp : 2 ^ t.1 = 4 * 2 ^ (t.1 - 2) := by
                rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]; congr 1; omega
              exact_mod_cast hp
            have hfacZ : (z : ℤ) ^ q - 1 = ((z : ℤ) - 1) * ∑ j ∈ range q, (z : ℤ) ^ j := by
              rw [mul_comm]; exact (geom_sum_mul (z : ℤ) q).symm
            have hzq_sub : (z : ℤ) ^ q - 1 = t_int := by linarith [heq_t]
            have hsum_odd : Odd (∑ j ∈ range q, (z : ℤ) ^ j) := by
              have hzZ : Odd (z : ℤ) := by obtain ⟨u, rfl⟩ := hz; exact ⟨u, by push_cast; ring⟩
              have hmod2 : (∑ j ∈ range q, (z : ℤ) ^ j) % 2 = 1 := by
                have hterm : ∀ j ∈ range q, (z : ℤ) ^ j % 2 = 1 := fun j _ ↦
                  Int.odd_iff.mp (hzZ.pow)
                rw [Finset.sum_int_mod, sum_congr rfl hterm, sum_const, card_range,
                  nsmul_eq_mul, mul_one]
                exact_mod_cast Nat.odd_iff.mp hq_odd
              exact Int.odd_iff.mpr hmod2
            have hcop : IsCoprime (4 : ℤ) (∑ j ∈ range q, (z : ℤ) ^ j) := by
              have hcop2 : IsCoprime (2 : ℤ) (∑ j ∈ range q, (z : ℤ) ^ j) := by
                obtain ⟨k_o, hk_o⟩ := hsum_odd
                exact ⟨-(k_o : ℤ), 1, by rw [hk_o]; ring⟩
              rw [show (4 : ℤ) = (2 : ℤ) ^ 2 by norm_num]; exact hcop2.pow_left
            rw [hzq_sub] at hfacZ
            exact hcop.dvd_of_dvd_mul_right (hfacZ ▸ h4_dvd_t)
          · exact_mod_cast heq_t
      obtain ⟨z', hz'_odd, hz'_abs, hz'4, hz'q⟩ := hex_sign
      refine ⟨z', hz'_odd, hz'_abs.symm ▸ heq, hz'4, ?_, ?_⟩
      · rw [hz'q]; dsimp [t_int]; push_cast; ring
      · have hp := happrox_padic t.1 t_int z' ha_ge_min hdvd_t hz'4 hz'q
        rw [ht_cast, hsum_eval ht] at hp
        refine hp.trans ?_
        have hNa : 4 * t.2.2 ≤ (N₀ + 1) * t.1 := by dsimp [N₀]; nlinarith
        have hC_le : C_padic ≤ (2 : ℝ) ^ (2 * t.2.2) := by
          have hc_gt : ⌈C_padic⌉₊ < t.2.2 :=
            lt_of_lt_of_le (by omega) ((le_max_right _ _).trans hc_thresh)
          have h1 : C_padic ≤ (t.2.2 : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hc_gt.le)
          have h2 : (t.2.2 : ℝ) ≤ (2 : ℝ) ^ (2 * t.2.2) := by
            exact_mod_cast (by omega : t.2.2 ≤ 2 * t.2.2).trans Nat.lt_two_pow_self.le
          linarith
        calc C_padic * (2 : ℝ) ^ (-(((N₀ + 1) * t.1 : ℕ) : ℤ))
          _ ≤ (2 : ℝ) ^ (2 * t.2.2) * (2 : ℝ) ^ (-(4 * (t.2.2 : ℤ))) :=
              mul_le_mul hC_le (zpow_le_zpow_right₀ (by norm_num) (by omega))
                (by positivity) (by positivity)
          _ = (2 : ℝ) ^ (-(2 * (t.2.2 : ℤ))) := by
              rw [← zpow_natCast (2 : ℝ) (2 * t.2.2), ← zpow_add₀ (by norm_num)]
              congr 1; push_cast; omega
    have hΦ_ne : Nonempty Φ_nz := by
      by_contra hempty
      rw [not_nonempty_iff] at hempty
      obtain ⟨z'₀, hz'₀_odd, -, -, -, hnorm₀⟩ := hex_z' ht₀
      have hsum0 : (∑ φ : Φ_nz, β_coeff φ.1 * (2 : ℚ) ^ (expW3 (rep φ.1) t₀)) = 0 :=
        Finset.sum_eq_zero fun φ _ ↦ (hempty.elim φ)
      rw [hsum0, sub_zero] at hnorm₀
      have hz'₀_norm1 : (padicNorm 2 (z'₀ : ℚ) : ℝ) = 1 := by
        have hndvd : ¬ (2 : ℕ) ∣ z'₀.natAbs := fun hdvd ↦
          Int.not_even_iff_odd.mpr hz'₀_odd (Int.natAbs_even.mp (even_iff_two_dvd.mpr hdvd))
        have hz_ne : z'₀ ≠ 0 := by rintro rfl; simp at hz'₀_odd
        have h1 : padicNorm 2 (z'₀ : ℚ) = 1 := by
          rw [padicNorm.eq_zpow_of_ne_zero (Int.cast_ne_zero.mpr hz_ne), padicValRat.of_int,
            padicValInt, multiplicity_eq_zero_of_not_dvd hndvd]; simp
        exact_mod_cast h1
      have hlt1 : (2 : ℝ) ^ (-(2 * (t₀.2.2 : ℤ))) < 1 :=
        zpow_lt_one_of_neg₀ (by norm_num) (by have := ht₀.2; dsimp [C_thresh] at this; omega)
      linarith
    set ε : ℝ := 1 / (2 * ((N₀ + 1 : ℕ) : ℝ))
    have hε_pos : 0 < ε := by dsimp [ε]; positivity
    obtain ⟨H, hH_nz, hH_cov⟩ :=
      PaperLib.Rat.exists_finset_dyadicOptionTuple_padic_two
        (fun φ : Φ_nz ↦ β_coeff φ.1) hε_pos
    refine finite_of_finset_option_relations (Φ := Φ_nz) (S := S_large) hq2 p₀ V
      (fun φ ↦ linW3 (rep φ.1))
      (fun φ₁ φ₂ hne h0 ↦ by
        have h1 : (linW3 (rep φ₁.1)).domRestrict V = φ₁.1.1 := (hrep φ₁.1).2
        have h2 : (linW3 (rep φ₂.1)).domRestrict V = φ₂.1.1 := (hrep φ₂.1).2
        have heq_f : φ₁.1.1 = φ₂.1.1 := LinearMap.ext fun x ↦ by
          have hx := LinearMap.congr_fun h0 x
          have hx1 := LinearMap.congr_fun h1 x
          have hx2 := LinearMap.congr_fun h2 x
          simp only [LinearMap.domRestrict_apply, LinearMap.sub_apply,
            LinearMap.zero_apply] at hx hx1 hx2
          linarith
        exact hne (Subtype.ext (Subtype.ext heq_f)))
      (fun φ t ↦ expW3 (rep φ.1) t)
      (fun t ht ↦ ⟨ht.1.1, ht.1.2.1, ht.1.2.2.1⟩)
      (fun t ht ↦ ht.1.2.2.2.2.1)
      (fun _ _ _ _ φ ↦ hexpW3_lin (rep φ.1))
      H hH_nz
      (fun t ht ↦ ?_)
      (fun p' V' hlt_V ↦ ?_)
    · obtain ⟨z', hz'_odd, hz'_abs_eq, -, hz'q, hnorm_le⟩ := hex_z' ht
      set B_t : ℕ := (N₀ + 1) * t.2.2
      have hz'_le_c : |(z' : ℝ)| ≤ (2 : ℝ) ^ t.2.2 := by
        have habs : |(z' : ℝ)| = (z'.natAbs : ℝ) := by
          rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        rw [habs]
        have hz2 : z'.natAbs ^ 2 ≤ 2 ^ (2 * t.2.2) := by
          have hpos : 0 < z'.natAbs := Int.natAbs_pos.mpr (by rintro rfl; simp at hz'_odd)
          have hzq : z'.natAbs ^ 2 ≤ z'.natAbs ^ q := Nat.pow_le_pow_right hpos hq2
          have hlt : z'.natAbs ^ q < 2 ^ (t.2.2 + 2) := by
            have ha_lt : 2 ^ t.1 < 2 ^ t.2.2 :=
              Nat.pow_lt_pow_right (by norm_num) (ht.1.2.1.trans ht.1.2.2.1)
            have hb_lt : 2 ^ t.2.1 < 2 ^ t.2.2 := Nat.pow_lt_pow_right (by norm_num) ht.1.2.2.1
            have h1_lt : 1 ≤ 2 ^ t.2.2 := Nat.one_le_pow t.2.2 2 (by norm_num)
            rw [hz'_abs_eq, pow_add]; norm_num; omega
          have h2c : t.2.2 + 2 ≤ 2 * t.2.2 := by
            have := ht.2; dsimp [C_thresh] at this; omega
          exact (hzq.trans hlt.le).trans (Nat.pow_le_pow_right (by norm_num) h2c)
        have hR2 : (z'.natAbs : ℝ) ^ 2 ≤ ((2 : ℝ) ^ t.2.2) ^ 2 := by
          rw [← pow_mul, mul_comm t.2.2 2]; exact_mod_cast hz2
        nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) t.2.2]
      have hzB : |(z' : ℝ)| ≤ (2 : ℝ) ^ B_t :=
        hz'_le_c.trans (pow_le_pow_right₀ (by norm_num) (by dsimp [B_t]; nlinarith))
      have heB (φ : Φ_nz) : (expW3 (rep φ.1) t).natAbs ≤ B_t := by
        set w := rep φ.1
        have hnn_j (j : Fin 3) : 0 ≤ stepExp3 j t := by
          fin_cases j <;> dsimp [stepExp3] <;> positivity
        have hnn : 0 ≤ expW3 w t := sum_nonneg fun m _ ↦ hnn_j (w.2 m)
        have hle : expW3 w t ≤ (B_t : ℤ) := by
          have hstep_j (j : Fin 3) : stepExp3 j t ≤ (t.2.2 : ℤ) := by
            have hab := ht.1.2.1; have hbc := ht.1.2.2.1
            fin_cases j <;> dsimp [stepExp3] <;> omega
          have hstep (m : Fin w.1.1) : stepExp3 (w.2 m) t ≤ (t.2.2 : ℤ) := hstep_j (w.2 m)
          have hs := sum_le_sum fun m (_ : m ∈ (univ : Finset (Fin w.1.1))) ↦ hstep m
          have hw_le : w.1.1 ≤ N₀ := Nat.lt_succ_iff.mp w.1.2
          dsimp [expW3] at hs ⊢
          simp only [sum_const, card_fin, nsmul_eq_mul] at hs
          dsimp [B_t]; nlinarith
        exact natAbs_le_of_bounds (by linarith) hle
      have hH_le := PaperLib.Rat.mulHeight_dyadicOptionTuple_le hz'_odd hzB heB
      have hpow_rpow : ((2 : ℝ) ^ (2 * B_t)) ^ (-ε) = (2 : ℝ) ^ (-(t.2.2 : ℤ)) := by
        rw [← Real.rpow_natCast (2 : ℝ) (2 * B_t), ← Real.rpow_mul (by norm_num),
          ← Real.rpow_intCast]
        congr 1
        dsimp [ε, B_t]
        have hne : ((N₀ + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        push_cast; field_simp [hne]
      have herr_H :
          |(z' : ℝ)| * (padicNorm 2 ((z' : ℚ) -
              ∑ φ : Φ_nz, β_coeff φ.1 * (2 : ℚ) ^ (expW3 (rep φ.1) t)) : ℝ) ≤
            Height.mulHeight
              (PaperLib.Rat.dyadicOptionTuple z'
                (fun (φ : Φ_nz) ↦ expW3 (rep φ.1) t)) ^ (-ε) := by
        have hprod_le : |(z' : ℝ)| * (padicNorm 2 ((z' : ℚ) -
            ∑ φ : Φ_nz, β_coeff φ.1 * (2 : ℚ) ^ (expW3 (rep φ.1) t)) : ℝ) ≤
            (2 : ℝ) ^ (-(t.2.2 : ℤ)) := by
          calc |(z' : ℝ)| * _
            _ ≤ (2 : ℝ) ^ t.2.2 * (2 : ℝ) ^ (-(2 * (t.2.2 : ℤ))) :=
                mul_le_mul hz'_le_c hnorm_le (Rat.cast_nonneg.mpr (padicNorm.nonneg _))
                  (by positivity)
            _ = (2 : ℝ) ^ (-(t.2.2 : ℤ)) := by
                rw [← zpow_natCast (2 : ℝ) t.2.2, ← zpow_add₀ (by norm_num)]
                congr 1; omega
        exact hprod_le.trans
          (hpow_rpow ▸ Real.rpow_le_rpow_of_nonpos
            (Height.mulHeight_pos _) hH_le (by linarith))
      obtain ⟨c, hcH, hrel⟩ := hH_cov z' (fun φ ↦ expW3 (rep φ.1) t) hz'_odd herr_H
      exact ⟨c, hcH, z', hz'q, hrel⟩
    · refine (ih (Module.finrank ℚ V') (hr_eq ▸ hlt_V) p' V' rfl).subset ?_
      intro t ⟨htL, htV'⟩
      exact ⟨htL.1.1, htL.1.2.1, htL.1.2.2.1, htL.1.2.2.2.1, htV', htL.1.2.2.2.2.2⟩

namespace Nat

/-- **Corvaja–Zannier fixed-exponent finiteness**: for every prime exponent `q`, only finitely
many ordered triples `(a, b, c) : ℕ × ℕ × ℕ` with `0 < a < b < c` satisfy
`z ^ q = 1 + 2 ^ a + 2 ^ b + 2 ^ c` for some odd `z : ℕ`. -/
theorem finite_four_binary_digit_pow_of_prime {q : ℕ} (hq : q.Prime) :
    {t : ℕ × ℕ × ℕ | 0 < t.1 ∧ t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧
      ∃ z : ℕ, Odd z ∧ z ^ q = 1 + 2 ^ t.1 + 2 ^ t.2.1 + 2 ^ t.2.2}.Finite := by
  have hfin_top : Module.finrank ℚ (⊤ : Submodule ℚ (Fin 3 → ℚ)) = 3 := by
    rw [finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have hB1 := finite_branch1 hq
  have hB2 := finite_branch2_subspace hq 3 0 ⊤ hfin_top
  have hB3 := finite_branch3_subspace hq 3 0 ⊤ hfin_top
  refine ((hB1.union hB2).union hB3).subset ?_
  intro t ⟨ha0, hab, hbc, hex_z⟩
  by_cases hca : t.2.2 ≤ 16 * q * t.1
  · exact Or.inr ⟨ha0, hab, hbc, hca, Submodule.mem_top, hex_z⟩
  · by_cases hcb : t.2.2 ≤ 16 * q * (t.2.2 - t.2.1)
    · exact Or.inl (Or.inr ⟨ha0, hab, hbc, hcb, Submodule.mem_top, hex_z⟩)
    · exact Or.inl (Or.inl ⟨ha0, hab, hbc, by omega, by omega, hex_z⟩)

end Nat
