module

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
public import Mathlib.RingTheory.Polynomial.Chebyshev

import PaperLib.Algebra.Polynomial.Parity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Shifted Chebyshev Polynomials of the First Kind and Affine Involution Eigenpolynomials

This module develops the shifted Chebyshev polynomials of the first kind
`Polynomial.chebyshevFirstShift R k` (`P_k(T) = T_k((1 / 2) T + 1)`) over any commutative
`ℚ`-algebra `R`, together with the parity structure of univariate polynomials satisfying an
affine involution symmetry `P(-X - 2c) = (-1)^n P(X)`.

## Main declarations

* `Polynomial.chebyshevFirstShift`, `Polynomial.chebyshevFirstShift_def`,
  `Polynomial.chebyshevFirstShift_eq`, `Polynomial.chebyshevFirstShift_zero`,
  `Polynomial.chebyshevFirstShift_one`, `Polynomial.chebyshevFirstShift_two`,
  `Polynomial.chebyshevFirstShift_add_two`, `Polynomial.chebyshevFirstShift_map`,
  `Polynomial.aeval_chebyshevFirstShift`, `Polynomial.two_mul_chebyshevFirstShift_eq_C_comp`.
* `Polynomial.eval_chebyshevFirstShift_zero`, `Polynomial.coeff_zero_chebyshevFirstShift`,
  `Polynomial.eval_chebyshevFirstShift_neg_four`,
  `Polynomial.eval_chebyshevFirstShift_neg_two`,
  `Polynomial.isRoot_chebyshevFirstShift_neg_two_of_odd`.
* `Polynomial.chebyshevFirstShift_comp_four_mul_X_sq_sub_one`,
  `Polynomial.chebyshevFirstShift_mul`, `Polynomial.two_mul_chebyshevFirstShift_mul`,
  `Polynomial.two_mul_chebyshevFirstShift_mul_of_le`,
  `Polynomial.coeff_chebyshevFirstShift_self`, `Polynomial.degree_chebyshevFirstShift`,
  `Polynomial.natDegree_chebyshevFirstShift`, `Polynomial.chebyshevFirstShift_ne_zero`,
  `Polynomial.leadingCoeff_chebyshevFirstShift`,
  `Polynomial.leadingCoeff_chebyshevFirstShift_of_pos`,
  `Polynomial.linearIndependent_chebyshevFirstShift`.
* `Polynomial.eval_chebyshevFirstShift_neg_four_mul_sin_sq`,
  `Polynomial.eval_chebyshevFirstShift_four_mul_cos_sq_sub_one`,
  `Polynomial.eval_chebyshevFirstShift_four_mul_sinh_sq`,
  `Polynomial.abs_eval_chebyshevFirstShift_le_one`.
* `Polynomial.chebyshevFirstShift_comp_neg_X_sub_four`,
  `Polynomial.eval_chebyshevFirstShift_neg_sub_four`,
  `Polynomial.chebyshevFirstShift_prod_comp_neg_X_sub_four`.
* `Polynomial.comp_neg_X_sub_two_mul_iff`,
  `Polynomial.eval_neg_eq_zero_of_comp_neg_X_sub_two_mul_eq_of_odd`,
  `Polynomial.isRoot_neg_of_comp_neg_X_sub_two_mul_eq_of_odd`,
  `Polynomial.eq_sum_X_add_C_pow_of_comp_neg_X_sub_two_mul_eq`,
  `Polynomial.exists_sum_X_add_C_pow_of_comp_neg_X_sub_two_mul_eq`,
  `Polynomial.eq_C_mul_X_add_C_pow_of_comp_neg_X_sub_two_mul_eq_of_le_one`,
  `Polynomial.natDegree_sub_leading_le_of_comp_neg_X_sub_two_mul_eq`,
  `Polynomial.coeff_sub_one_of_comp_neg_X_sub_two_mul_eq`,
  `Polynomial.coeff_sub_one_of_comp_neg_X_sub_four_eq`,
  `Polynomial.coeff_chebyshevFirstShift_sub_one`.
-/

public section

namespace Polynomial

section DefinitionAndBasic

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- The `k`-th shifted Chebyshev polynomial of the first kind over a commutative `ℚ`-algebra `R`,
defined by `P_k(T) = T_k((1 / 2) T + 1)` so that `P_k(4(Y ^ 2 - 1)) = T_{2k}(Y)`. -/
noncomputable def chebyshevFirstShift (k : ℕ) : R[X] :=
  (Chebyshev.T R k).comp (C (algebraMap ℚ R (1 / 2)) * X + 1)

/-- Unapplied unfolding equation for `Polynomial.chebyshevFirstShift`. -/
theorem chebyshevFirstShift_def :
    chebyshevFirstShift R = fun k : ℕ ↦
      (Chebyshev.T R k).comp (C (algebraMap ℚ R (1 / 2)) * X + 1) := by
  funext k; unfold chebyshevFirstShift; rfl

/-- Applied unfolding equation for `Polynomial.chebyshevFirstShift`. -/
theorem chebyshevFirstShift_eq (k : ℕ) :
    chebyshevFirstShift R k =
      (Chebyshev.T R k).comp (C (algebraMap ℚ R (1 / 2)) * X + 1) := by
  unfold chebyshevFirstShift; rfl

/-- Base value `chebyshevFirstShift R 0 = 1`. -/
@[simp, grind =]
theorem chebyshevFirstShift_zero : chebyshevFirstShift R 0 = 1 := by
  rw [chebyshevFirstShift_eq, Nat.cast_zero, Chebyshev.T_zero, one_comp]

/-- Linear term `chebyshevFirstShift R 1 = C (algebraMap ℚ R (1 / 2)) * X + 1`. -/
theorem chebyshevFirstShift_one :
    chebyshevFirstShift R 1 = C (algebraMap ℚ R (1 / 2)) * X + 1 := by
  rw [chebyshevFirstShift_eq, Nat.cast_one, Chebyshev.T_one, X_comp]

private lemma two_mul_algebraMap_half :
    (2 : R) * algebraMap ℚ R (1 / 2) = 1 := by
  rw [← map_ofNat (algebraMap ℚ R) 2, ← map_mul]
  norm_num

private lemma algebraMap_half_mul_two :
    algebraMap ℚ R (1 / 2) * (2 : R) = 1 := by
  rw [mul_comm, two_mul_algebraMap_half]

private lemma two_mul_half_mul_X_add_one :
    (2 : R[X]) * (C (algebraMap ℚ R (1 / 2)) * X + 1) = X + 2 := by
  calc (2 : R[X]) * (C (algebraMap ℚ R (1 / 2)) * X + 1)
      = C (2 : R) * C (algebraMap ℚ R (1 / 2)) * X + 2 := by
        rw [mul_add, mul_one, C_ofNat, mul_assoc]
    _ = C ((2 : R) * algebraMap ℚ R (1 / 2)) * X + 2 := by rw [← C_mul]
    _ = X + 2 := by rw [two_mul_algebraMap_half, C_1, one_mul]

private lemma two_comp_linear :
    (2 : R[X]).comp (C (algebraMap ℚ R (1 / 2)) * X + 1) = 2 := by
  rw [← C_ofNat (R := R) 2, C_comp, C_ofNat 2]

/-- Quadratic shifted Chebyshev polynomial: `P_2(T) = (1 / 2) T ^ 2 + 2 T + 1`. -/
theorem chebyshevFirstShift_two :
    chebyshevFirstShift R 2 = C (algebraMap ℚ R (1 / 2)) * X ^ 2 + 2 * X + 1 := by
  rw [chebyshevFirstShift_eq, Nat.cast_ofNat, Chebyshev.T_two, sub_comp, mul_comp, pow_comp,
    two_comp_linear, X_comp, one_comp, pow_two, ← mul_assoc, two_mul_half_mul_X_add_one]
  have hc : (2 : R[X]) * C (algebraMap ℚ R (1 / 2)) = 1 := by
    rw [← C_ofNat, ← C_mul, two_mul_algebraMap_half, C_1]
  calc (X + 2) * (C (algebraMap ℚ R (1 / 2)) * X + 1) - 1
      = C (algebraMap ℚ R (1 / 2)) * X ^ 2 + X +
          (2 * C (algebraMap ℚ R (1 / 2))) * X + 1 := by ring
    _ = C (algebraMap ℚ R (1 / 2)) * X ^ 2 + 2 * X + 1 := by
          rw [hc, one_mul]; ring

/-- Three-term recurrence `P_{k+2}(T) = (T + 2) P_{k+1}(T) - P_k(T)`. -/
theorem chebyshevFirstShift_add_two (k : ℕ) :
    chebyshevFirstShift R (k + 2) =
      (X + 2) * chebyshevFirstShift R (k + 1) - chebyshevFirstShift R k := by
  simp only [chebyshevFirstShift_eq, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
  rw [Chebyshev.T_add_two, sub_comp, mul_comp, mul_comp, two_comp_linear, X_comp,
    two_mul_half_mul_X_add_one]

variable {R}

/-- Ring-homomorphism functoriality for `Polynomial.chebyshevFirstShift`. -/
@[simp]
theorem chebyshevFirstShift_map {S : Type*} [CommRing S] [Algebra ℚ S]
    (f : R →+* S) (k : ℕ) :
    (chebyshevFirstShift R k).map f = chebyshevFirstShift S k := by
  rw [chebyshevFirstShift_eq, chebyshevFirstShift_eq, map_comp, Chebyshev.map_T,
    Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
    Polynomial.map_one, RingHom.map_rat_algebraMap]

/-- `Polynomial.aeval` evaluation of `Polynomial.chebyshevFirstShift`. -/
@[simp]
theorem aeval_chebyshevFirstShift {S : Type*} [CommRing S] [Algebra ℚ S] [Algebra R S]
    (x : S) (k : ℕ) :
    aeval x (chebyshevFirstShift R k) = (chebyshevFirstShift S k).eval x := by
  rw [aeval_def, eval₂_eq_eval_map, chebyshevFirstShift_map]

/-- Relation with Vieta--Lucas polynomials: `2 * P_k(T) = C_k(T + 2)`. -/
theorem two_mul_chebyshevFirstShift_eq_C_comp (k : ℕ) :
    2 * chebyshevFirstShift R k = (Chebyshev.C R k).comp (X + 2) := by
  have hC := congrArg (·.comp (C (algebraMap ℚ R (1 / 2)) * X + 1))
    (Chebyshev.C_comp_two_mul_X R k)
  rw [comp_assoc, mul_comp, mul_comp, two_comp_linear, X_comp,
    two_mul_half_mul_X_add_one, ← chebyshevFirstShift_eq] at hC
  exact hC.symm

/-- Evaluation at `0`: `(chebyshevFirstShift R k).eval 0 = 1`. -/
@[simp]
theorem eval_chebyshevFirstShift_zero (k : ℕ) : (chebyshevFirstShift R k).eval 0 = 1 := by
  rw [chebyshevFirstShift_eq, eval_comp, eval_add, eval_mul, eval_C, eval_X, eval_one,
    mul_zero, zero_add, Chebyshev.T_eval_one]

/-- Constant coefficient of `chebyshevFirstShift R k` is `1`. -/
@[simp]
theorem coeff_zero_chebyshevFirstShift (k : ℕ) : (chebyshevFirstShift R k).coeff 0 = 1 := by
  rw [coeff_zero_eq_eval_zero, eval_chebyshevFirstShift_zero]

/-- Evaluation at `-4`: `(chebyshevFirstShift R k).eval (-4) = (-1 : R) ^ k`. -/
@[simp]
theorem eval_chebyshevFirstShift_neg_four (k : ℕ) :
    (chebyshevFirstShift R k).eval (-4) = (-1 : R) ^ k := by
  have harg : algebraMap ℚ R (1 / 2) * (-4 : R) + 1 = -1 := by
    have h4 : (-4 : R) = (2 : R) * (-2 : R) := by ring
    rw [h4, ← mul_assoc, algebraMap_half_mul_two]; ring
  rw [chebyshevFirstShift_eq, eval_comp, eval_add, eval_mul, eval_C, eval_X, eval_one,
    harg, Chebyshev.T_eval_neg_one]
  norm_cast

/-- Evaluation at `-2`: `(-1) ^ (k / 2)` for even `k` and `0` for odd `k`. -/
theorem eval_chebyshevFirstShift_neg_two (k : ℕ) :
    (chebyshevFirstShift R k).eval (-2) = if Even k then (-1 : R) ^ (k / 2) else 0 := by
  have harg : algebraMap ℚ R (1 / 2) * (-2 : R) + 1 = 0 := by
    have h2 : (-2 : R) = (2 : R) * (-1 : R) := by ring
    rw [h2, ← mul_assoc, algebraMap_half_mul_two]; ring
  rw [chebyshevFirstShift_eq, eval_comp, eval_add, eval_mul, eval_C, eval_X, eval_one, harg]
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hm : Even (m + m) := ⟨m, rfl⟩
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hm h), show (m + m : ℕ) / 2 = m by omega,
      show ((m + m : ℕ) : ℤ) = 2 * m by omega, Chebyshev.T_eval_two_mul_zero,
      Int.cast_negOnePow_natCast]
  · have ho : ¬ Even (2 * m + 1) := Nat.not_even_iff_odd.mpr ⟨m, rfl⟩
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h ho)]
    exact Chebyshev.T_eval_zero_of_odd R ⟨(m : ℤ), by push_cast; ring⟩

/-- For odd `k`, `-2` is a root of `chebyshevFirstShift R k`. -/
theorem isRoot_chebyshevFirstShift_neg_two_of_odd {k : ℕ} (hk : Odd k) :
    (chebyshevFirstShift R k).IsRoot (-2) := by
  rw [IsRoot.def, eval_chebyshevFirstShift_neg_two,
    ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.not_even_iff_odd.mpr hk))]

end DefinitionAndBasic

section CompositionAndDegree

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Fundamental defining identity:
`(chebyshevFirstShift R k).comp (4 * (X ^ 2 - 1)) = Chebyshev.T R (2 * k)`. -/
theorem chebyshevFirstShift_comp_four_mul_X_sq_sub_one (k : ℕ) :
    (chebyshevFirstShift R k).comp (4 * (X ^ 2 - 1)) = Chebyshev.T R (2 * k) := by
  rw [chebyshevFirstShift_eq, comp_assoc]
  have hlin : (C (algebraMap ℚ R (1 / 2)) * X + 1).comp (4 * (X ^ 2 - 1)) = 2 * X ^ 2 - 1 := by
    rw [add_comp, mul_comp, C_comp, X_comp, one_comp]
    have h4 : (4 : R[X]) * (X ^ 2 - 1) = 2 * (2 * (X ^ 2 - 1)) := by ring
    have hc : C (algebraMap ℚ R (1 / 2)) * 2 = 1 := by
      rw [← C_ofNat, ← C_mul, algebraMap_half_mul_two, C_1]
    rw [h4, ← mul_assoc, hc, one_mul]
    ring
  rw [hlin, ← Chebyshev.T_two, ← Chebyshev.T_mul, mul_comm (k : ℤ) 2]

/-- Multiplicativity under index multiplication:
`chebyshevFirstShift R (m * k) = (Chebyshev.T R m).comp (chebyshevFirstShift R k)`. -/
theorem chebyshevFirstShift_mul (m k : ℕ) :
    chebyshevFirstShift R (m * k) = (Chebyshev.T R m).comp (chebyshevFirstShift R k) := by
  rw [chebyshevFirstShift_eq, chebyshevFirstShift_eq, ← comp_assoc, ← Chebyshev.T_mul]
  norm_cast

/-- Product-to-sum identity: `2 * P_m * P_k = P_{m + k} + P_{|m - k|}`. -/
theorem two_mul_chebyshevFirstShift_mul (m k : ℕ) :
    2 * chebyshevFirstShift R m * chebyshevFirstShift R k =
      chebyshevFirstShift R (m + k) +
        chebyshevFirstShift R (Int.natAbs ((m : ℤ) - k)) := by
  have hT := Chebyshev.T_mul_T R (m : ℤ) (k : ℤ)
  have hcomp := congrArg (·.comp (C (algebraMap ℚ R (1 / 2)) * X + 1)) hT
  simp only [mul_comp, add_comp, ofNat_comp, Nat.cast_ofNat] at hcomp
  rw [← Chebyshev.T_natAbs R ((m : ℤ) - (k : ℤ))] at hcomp
  simpa only [chebyshevFirstShift_eq, Int.natCast_add] using hcomp

/-- Product-to-sum identity for `k ≤ m`: `2 * P_m * P_k = P_{m + k} + P_{m - k}`. -/
theorem two_mul_chebyshevFirstShift_mul_of_le {m k : ℕ} (hk : k ≤ m) :
    2 * chebyshevFirstShift R m * chebyshevFirstShift R k =
      chebyshevFirstShift R (m + k) + chebyshevFirstShift R (m - k) := by
  rw [two_mul_chebyshevFirstShift_mul]
  congr 2
  omega

private lemma chebyshevFirstShift_natDegree_le (k : ℕ) :
    (chebyshevFirstShift R k).natDegree ≤ k := by
  rw [chebyshevFirstShift_eq]
  refine natDegree_comp_le.trans ?_
  have hlin : (C (algebraMap ℚ R (1 / 2)) * X + 1).natDegree ≤ 1 :=
    natDegree_add_le_of_le ((natDegree_C_mul_le _ _).trans natDegree_X_le)
      (natDegree_one (R := R)).le
  have hT : (Chebyshev.T R k).natDegree ≤ k := by
    calc (Chebyshev.T R k).natDegree
        = ((Chebyshev.T ℤ k).map (algebraMap ℤ R)).natDegree := by rw [Chebyshev.map_T]
      _ ≤ (Chebyshev.T ℤ k).natDegree := natDegree_map_le
      _ = k := by simp
  exact (Nat.mul_le_mul_left _ hlin).trans (by simpa using hT)

/-- Exact coefficient of `X ^ k` in `chebyshevFirstShift R k`. -/
theorem coeff_chebyshevFirstShift_self (k : ℕ) :
    (chebyshevFirstShift R k).coeff k = if k = 0 then 1 else algebraMap ℚ R (1 / 2) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | k
    · simp
    · rw [chebyshevFirstShift_one, coeff_add, coeff_C_mul, coeff_X, ← C_1, coeff_C]
      simp
    · rw [chebyshevFirstShift_add_two]
      have hk0 : (chebyshevFirstShift R k).coeff (k + 2) = 0 :=
        coeff_eq_zero_of_natDegree_lt
          (lt_of_le_of_lt (chebyshevFirstShift_natDegree_le k) (by omega))
      have hk1 : (chebyshevFirstShift R (k + 1)).coeff (k + 2) = 0 :=
        coeff_eq_zero_of_natDegree_lt
          (lt_of_le_of_lt (chebyshevFirstShift_natDegree_le (k + 1)) (by omega))
      rw [coeff_sub, hk0, sub_zero, add_mul, coeff_add, mul_comm X, coeff_mul_X,
        show (2 : R[X]) = C (2 : R) from rfl, coeff_C_mul, hk1, mul_zero, add_zero,
        ih (k + 1) (by omega)]
      simp

private lemma algebraMap_half_ne_zero [Nontrivial R] : algebraMap ℚ R (1 / 2) ≠ 0 := by
  intro h
  have h1 := two_mul_algebraMap_half R
  rw [h, mul_zero] at h1
  exact zero_ne_one h1

/-- Exact `natDegree` of `chebyshevFirstShift R k` over any nontrivial commutative
`ℚ`-algebra `R`. -/
@[simp]
theorem natDegree_chebyshevFirstShift [Nontrivial R] (k : ℕ) :
    (chebyshevFirstShift R k).natDegree = k := by
  refine natDegree_eq_of_le_of_coeff_ne_zero (chebyshevFirstShift_natDegree_le k) ?_
  rw [coeff_chebyshevFirstShift_self]
  split_ifs
  · exact one_ne_zero
  · exact algebraMap_half_ne_zero

/-- Nonvanishing of `chebyshevFirstShift R k` over any nontrivial commutative `ℚ`-algebra. -/
theorem chebyshevFirstShift_ne_zero [Nontrivial R] (k : ℕ) :
    chebyshevFirstShift R k ≠ 0 := by
  rcases k with _ | k
  · simp
  · intro h0
    have hdeg := natDegree_chebyshevFirstShift (R := R) (k + 1)
    rw [h0, natDegree_zero] at hdeg
    omega

/-- Exact `degree` of `chebyshevFirstShift R k` over any nontrivial commutative `ℚ`-algebra. -/
@[simp]
theorem degree_chebyshevFirstShift [Nontrivial R] (k : ℕ) :
    (chebyshevFirstShift R k).degree = k := by
  rw [degree_eq_natDegree (chebyshevFirstShift_ne_zero k), natDegree_chebyshevFirstShift]

/-- Leading coefficient of `chebyshevFirstShift R k`: `1` for `k = 0` and
`algebraMap ℚ R (1 / 2)` for `k ≥ 1`. -/
theorem leadingCoeff_chebyshevFirstShift [Nontrivial R] (k : ℕ) :
    (chebyshevFirstShift R k).leadingCoeff =
      if k = 0 then 1 else algebraMap ℚ R (1 / 2) := by
  rw [leadingCoeff, natDegree_chebyshevFirstShift, coeff_chebyshevFirstShift_self]

/-- Leading coefficient of `chebyshevFirstShift R k` for `0 < k` is `algebraMap ℚ R (1 / 2)`. -/
theorem leadingCoeff_chebyshevFirstShift_of_pos [Nontrivial R] {k : ℕ} (hk : 0 < k) :
    (chebyshevFirstShift R k).leadingCoeff = algebraMap ℚ R (1 / 2) := by
  rw [leadingCoeff_chebyshevFirstShift, ite_eq_right_iff.mpr (fun h ↦ absurd h hk.ne')]

/-- The family `{chebyshevFirstShift R k}_{k ∈ ℕ}` is `R`-linearly independent over any
nontrivial commutative `ℚ`-algebra `R`. -/
theorem linearIndependent_chebyshevFirstShift [Nontrivial R] :
    LinearIndependent R (chebyshevFirstShift R) := by
  classical
  rw [linearIndependent_iff']
  intro s g hg i hi
  by_contra hgi
  have hne : (s.filter fun j ↦ g j ≠ 0).Nonempty := ⟨i, Finset.mem_filter.mpr ⟨hi, hgi⟩⟩
  obtain ⟨m, hm, hm_max⟩ := Finset.exists_max_image (s.filter fun j ↦ g j ≠ 0) id hne
  have hm_mem : m ∈ s := (Finset.mem_filter.mp hm).1
  have hm_ne : g m ≠ 0 := (Finset.mem_filter.mp hm).2
  have hcoeff : (∑ j ∈ s, g j • chebyshevFirstShift R j).coeff m = 0 := by
    rw [hg, coeff_zero]
  rw [finsetSum_coeff, Finset.sum_eq_single m] at hcoeff
  · rw [smul_eq_C_mul, coeff_C_mul, coeff_chebyshevFirstShift_self] at hcoeff
    split_ifs at hcoeff with hm0
    · exact hm_ne (by simpa using hcoeff)
    · have hmul := congrArg ((2 : R) * ·) hcoeff
      rw [mul_zero, mul_left_comm, two_mul_algebraMap_half, mul_one] at hmul
      exact hm_ne hmul
  · intro j hjs hjm
    by_cases hgj : g j = 0
    · simp [hgj]
    · have hjm_lt : j < m :=
        lt_of_le_of_ne (hm_max j (Finset.mem_filter.mpr ⟨hjs, hgj⟩)) hjm
      rw [smul_eq_C_mul, coeff_C_mul, coeff_eq_zero_of_natDegree_lt, mul_zero]
      rwa [natDegree_chebyshevFirstShift]
  · intro hms; exact absurd hm_mem hms

end CompositionAndDegree

section TrigonometricEvaluations

/-- Trigonometric evaluation at `-4 * sin^2 θ`:
`(chebyshevFirstShift ℝ k).eval (-4 * Real.sin θ ^ 2) = Real.cos (2 * k * θ)`. -/
theorem eval_chebyshevFirstShift_neg_four_mul_sin_sq (k : ℕ) (θ : ℝ) :
    (chebyshevFirstShift ℝ k).eval (-4 * Real.sin θ ^ 2) = Real.cos (2 * k * θ) := by
  have harg : algebraMap ℚ ℝ (1 / 2) * (-4 * Real.sin θ ^ 2) + 1 = Real.cos (2 * θ) := by
    have hcos : Real.cos (2 * θ) = 1 - 2 * Real.sin θ ^ 2 := by
      have h1 := Real.cos_two_mul θ
      have h2 := Real.sin_sq_add_cos_sq θ
      linarith
    rw [hcos, eq_ratCast, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
    ring
  rw [chebyshevFirstShift_eq, eval_comp, eval_add, eval_mul, eval_C, eval_X, eval_one, harg,
    Chebyshev.T_real_cos]
  congr 1
  push_cast
  ring

/-- Trigonometric evaluation at `4 * (cos^2 θ - 1)`:
`(chebyshevFirstShift ℝ k).eval (4 * (Real.cos θ ^ 2 - 1)) = Real.cos (2 * k * θ)`. -/
theorem eval_chebyshevFirstShift_four_mul_cos_sq_sub_one (k : ℕ) (θ : ℝ) :
    (chebyshevFirstShift ℝ k).eval (4 * (Real.cos θ ^ 2 - 1)) = Real.cos (2 * k * θ) := by
  have hsin : 4 * (Real.cos θ ^ 2 - 1) = -4 * Real.sin θ ^ 2 := by
    have := Real.sin_sq_add_cos_sq θ
    linarith
  rw [hsin, eval_chebyshevFirstShift_neg_four_mul_sin_sq]

/-- Hyperbolic evaluation at `4 * sinh^2 θ`:
`(chebyshevFirstShift ℝ k).eval (4 * Real.sinh θ ^ 2) = Real.cosh (2 * k * θ)`. -/
theorem eval_chebyshevFirstShift_four_mul_sinh_sq (k : ℕ) (θ : ℝ) :
    (chebyshevFirstShift ℝ k).eval (4 * Real.sinh θ ^ 2) = Real.cosh (2 * k * θ) := by
  have harg : algebraMap ℚ ℝ (1 / 2) * (4 * Real.sinh θ ^ 2) + 1 = Real.cosh (2 * θ) := by
    have hcosh : Real.cosh (2 * θ) = 2 * Real.sinh θ ^ 2 + 1 := by
      have h1 := Real.cosh_two_mul θ
      have h2 := Real.cosh_sq_sub_sinh_sq θ
      linarith
    rw [hcosh, eq_ratCast, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
    ring
  rw [chebyshevFirstShift_eq, eval_comp, eval_add, eval_mul, eval_C, eval_X, eval_one, harg,
    Chebyshev.T_real_cosh]
  congr 1
  push_cast
  ring

/-- Uniform equioscillation bound on `[-4, 0]`: `|(chebyshevFirstShift ℝ k).eval t| ≤ 1`. -/
theorem abs_eval_chebyshevFirstShift_le_one (k : ℕ) {t : ℝ} (ht₁ : -4 ≤ t) (ht₂ : t ≤ 0) :
    |(chebyshevFirstShift ℝ k).eval t| ≤ 1 := by
  let s := Real.sqrt (-t / 4)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs1 : s ≤ 1 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
  let θ := Real.arcsin s
  have hsin : Real.sin θ = s := Real.sin_arcsin (by linarith) hs1
  have ht : t = -4 * Real.sin θ ^ 2 := by
    rw [hsin, Real.sq_sqrt (by linarith)]
    ring
  rw [ht, eval_chebyshevFirstShift_neg_four_mul_sin_sq]
  exact Real.abs_cos_le_one _

end TrigonometricEvaluations

section ShiftInvolution

variable {R : Type*} [CommRing R]

private lemma chebyshevT_comp_neg_X (k : ℕ) :
    (Chebyshev.T R k).comp (-X) = (-1 : R) ^ k • Chebyshev.T R k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | k
    · simp
    · rw [Nat.cast_one, Chebyshev.T_one, X_comp, pow_one, neg_one_smul]
    · have hrec := Chebyshev.T_add_two R k
      have hcomp := congrArg (·.comp (-X)) hrec
      simp only [sub_comp, mul_comp, ofNat_comp, Nat.cast_ofNat, X_comp] at hcomp
      have h1 := ih (k + 1) (by omega)
      have h0 := ih k (by omega)
      have hk1 : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by push_cast; rfl
      have hk2 : ((k + 2 : ℕ) : ℤ) = (k : ℤ) + 2 := by push_cast; rfl
      rw [hk2, hcomp, ← hk1, h1, h0]
      simp only [smul_eq_C_mul]
      have hpow1 : (-1 : R) ^ (k + 1) = (-1 : R) ^ k * (-1 : R) := pow_succ _ _
      have hpow2 : (-1 : R) ^ (k + 2) = (-1 : R) ^ k := by
        rw [pow_add, neg_one_sq, mul_one]
      rw [Chebyshev.T_add_two, ← hk1, show k + 1 + 1 = k + 2 from rfl, hpow2, hpow1]
      simp only [C_mul, C_neg, C_1]
      ring

variable [Algebra ℚ R]

/-- Shift-involution symmetry:
`(chebyshevFirstShift R k).comp (-X - 4) = (-1 : R) ^ k • chebyshevFirstShift R k`. -/
theorem chebyshevFirstShift_comp_neg_X_sub_four (k : ℕ) :
    (chebyshevFirstShift R k).comp (-X - 4) = (-1 : R) ^ k • chebyshevFirstShift R k := by
  have harg : (C (algebraMap ℚ R (1 / 2)) * X + 1).comp (-X - 4) =
      (-X).comp (C (algebraMap ℚ R (1 / 2)) * X + 1) := by
    rw [add_comp, mul_comp, C_comp, X_comp, one_comp, neg_comp, X_comp]
    have h4 : C (algebraMap ℚ R (1 / 2)) * (4 : R[X]) = 2 := by
      have h4' : (4 : R[X]) = 2 * 2 := by ring
      rw [h4', ← mul_assoc, ← C_ofNat, ← C_mul, algebraMap_half_mul_two, C_1, one_mul]
    calc C (algebraMap ℚ R (1 / 2)) * (-X - 4) + 1
        = -(C (algebraMap ℚ R (1 / 2)) * X) - C (algebraMap ℚ R (1 / 2)) * 4 + 1 := by ring
      _ = -(C (algebraMap ℚ R (1 / 2)) * X + 1) := by rw [h4]; ring
  rw [chebyshevFirstShift_eq, comp_assoc, harg, ← comp_assoc, chebyshevT_comp_neg_X,
    smul_eq_C_mul, mul_comp, C_comp, ← smul_eq_C_mul, ← chebyshevFirstShift_eq]

/-- Pointwise evaluation under `x ↦ -x - 4`:
`(chebyshevFirstShift R k).eval (-x - 4) = (-1 : R) ^ k * (chebyshevFirstShift R k).eval x`. -/
theorem eval_chebyshevFirstShift_neg_sub_four (k : ℕ) (x : R) :
    (chebyshevFirstShift R k).eval (-x - 4) =
      (-1 : R) ^ k * (chebyshevFirstShift R k).eval x := by
  have h := congrArg (·.eval x) (chebyshevFirstShift_comp_neg_X_sub_four (R := R) k)
  simpa [eval_comp, eval_sub, eval_neg, eval_X, eval_ofNat, smul_eq_C_mul] using h

/-- Weighted product symmetry under `T ↦ -T - 4`:
`(∏ i ∈ s, P_{f i}).comp (-X - 4) = (-1) ^ (∑ i ∈ s, f i) • ∏ i ∈ s, P_{f i}`. -/
theorem chebyshevFirstShift_prod_comp_neg_X_sub_four {ι : Type*} (s : Finset ι)
    (f : ι → ℕ) :
    (∏ i ∈ s, chebyshevFirstShift R (f i)).comp (-X - 4) =
      (-1 : R) ^ (∑ i ∈ s, f i) • ∏ i ∈ s, chebyshevFirstShift R (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.prod_insert has, Finset.sum_insert has, mul_comp,
      chebyshevFirstShift_comp_neg_X_sub_four, ih, smul_eq_C_mul, smul_eq_C_mul,
      smul_eq_C_mul, pow_add, C_mul]
    ring

end ShiftInvolution

section AffineInvolutionEigenpolynomials

/-- Shift equivalence: `P.comp (-X - C (2 * c)) = (-1)^n • P` if and only if
`(P.comp (X - C c)).comp (-X) = (-1)^n • P.comp (X - C c)`. -/
theorem comp_neg_X_sub_two_mul_iff {R : Type*} [CommRing R] (P : R[X]) (c : R) (n : ℕ) :
    P.comp (-X - C (2 * c)) = (-1 : R) ^ n • P ↔
      (P.comp (X - C c)).comp (-X) = (-1 : R) ^ n • P.comp (X - C c) := by
  have h1 : (X - C c).comp (-X) = (-X - C (2 * c)).comp (X - C c) := by
    simp only [sub_comp, neg_comp, X_comp, C_comp]
    rw [C_mul, C_ofNat]
    ring
  have hcompP : (P.comp (X - C c)).comp (X + C c) = P := by
    rw [comp_assoc]
    have hxc : (X - C c).comp (X + C c) = X := by
      simp only [sub_comp, X_comp, C_comp]; ring
    rw [hxc, comp_X]
  constructor
  · intro h
    calc (P.comp (X - C c)).comp (-X)
        = P.comp ((X - C c).comp (-X)) := comp_assoc _ _ _
      _ = P.comp ((-X - C (2 * c)).comp (X - C c)) := by rw [h1]
      _ = (P.comp (-X - C (2 * c))).comp (X - C c) := (comp_assoc _ _ _).symm
      _ = ((-1 : R) ^ n • P).comp (X - C c) := by rw [h]
      _ = (-1 : R) ^ n • P.comp (X - C c) := by simp [smul_eq_C_mul, mul_comp]
  · intro h
    have h2 : (-X - C c : R[X]) = (-X).comp (X + C c) := by
      simp only [neg_comp, X_comp]; ring
    have h3 : (X + C c).comp (-X - C (2 * c)) = (-X).comp (X + C c) := by
      simp only [add_comp, neg_comp, X_comp, C_comp]
      rw [C_mul, C_ofNat]
      ring
    calc P.comp (-X - C (2 * c))
        = ((P.comp (X - C c)).comp (X + C c)).comp (-X - C (2 * c)) := by rw [hcompP]
      _ = (P.comp (X - C c)).comp ((X + C c).comp (-X - C (2 * c))) := comp_assoc _ _ _
      _ = (P.comp (X - C c)).comp ((-X).comp (X + C c)) := by rw [h3]
      _ = ((P.comp (X - C c)).comp (-X)).comp (X + C c) := (comp_assoc _ _ _).symm
      _ = ((-1 : R) ^ n • P.comp (X - C c)).comp (X + C c) := by rw [h]
      _ = (-1 : R) ^ n • ((P.comp (X - C c)).comp (X + C c)) := by
            simp [smul_eq_C_mul, mul_comp]
      _ = (-1 : R) ^ n • P := by rw [hcompP]

/-- Over a `ℕ`-torsion-free commutative ring `R`, an odd-parity affine involution eigenpolynomial
`P.comp (-X - C (2 * c)) = (-1)^n • P` (`Odd n`) vanishes at `-c`. -/
theorem eval_neg_eq_zero_of_comp_neg_X_sub_two_mul_eq_of_odd {R : Type*} [CommRing R]
    [NoZeroSMulDivisors ℕ R] {P : R[X]} {c : R} {n : ℕ} (hn : Odd n)
    (hP : P.comp (-X - C (2 * c)) = (-1 : R) ^ n • P) : P.eval (-c) = 0 := by
  have hev := congrArg (·.eval (-c)) hP
  have hfix : (-X - C (2 * c)).eval (-c) = -c := by
    simp only [eval_sub, eval_neg, eval_X, eval_C]; ring
  rw [eval_comp, hfix, smul_eq_C_mul, eval_mul, eval_C, hn.neg_one_pow, neg_one_mul] at hev
  have h2 : (2 : ℕ) • P.eval (-c) = 0 := by
    rw [two_nsmul, ← neg_eq_iff_add_eq_zero.mp hev.symm]
  exact (smul_eq_zero.mp h2).resolve_left (by decide)

/-- Over a `ℕ`-torsion-free commutative ring `R`, `-c` is a root of any odd-parity affine
involution eigenpolynomial `P.comp (-X - C (2 * c)) = (-1)^n • P`. -/
theorem isRoot_neg_of_comp_neg_X_sub_two_mul_eq_of_odd {R : Type*} [CommRing R]
    [NoZeroSMulDivisors ℕ R] {P : R[X]} {c : R} {n : ℕ} (hn : Odd n)
    (hP : P.comp (-X - C (2 * c)) = (-1 : R) ^ n • P) : P.IsRoot (-c) :=
  eval_neg_eq_zero_of_comp_neg_X_sub_two_mul_eq_of_odd hn hP

private lemma comp_X_sub_C_coeff_eq_zero_of_opposite_parity {R : Type*} [CommRing R]
    [NoZeroSMulDivisors ℕ R] {P : R[X]} {c : R} {n k : ℕ}
    (hP : P.comp (-X - C (2 * c)) = (-1 : R) ^ n • P)
    (hpar : (Even n ∧ Odd k) ∨ (Odd n ∧ Even k)) :
    (P.comp (X - C c)).coeff k = 0 := by
  have hQ := (comp_neg_X_sub_two_mul_iff P c n).mp hP
  rcases hpar with ⟨hn, hk⟩ | ⟨hn, hk⟩
  · rw [hn.neg_one_pow, one_smul] at hQ
    exact isEven_of_comp_neg_X hQ k hk
  · rw [hn.neg_one_pow, neg_one_smul] at hQ
    exact isOdd_of_comp_neg_X hQ k hk

/-- Canonical centered power expansion of an affine involution eigenpolynomial of degree `≤ n`. -/
theorem eq_sum_X_add_C_pow_of_comp_neg_X_sub_two_mul_eq {R : Type*} [CommRing R]
    [NoZeroSMulDivisors ℕ R] {P : R[X]} {c : R} {n : ℕ} (hdeg : P.natDegree ≤ n)
    (hP : P.comp (-X - C (2 * c)) = (-1 : R) ^ n • P) :
    P = ∑ j ∈ Finset.range (n / 2 + 1),
      C ((P.comp (X - C c)).coeff (n - 2 * j)) * (X + C c) ^ (n - 2 * j) := by
  set Q := P.comp (X - C c)
  have hQdeg : Q.natDegree ≤ n := by
    refine natDegree_comp_le.trans ?_
    have hlin : (X - C c).natDegree ≤ 1 := natDegree_X_sub_C_le c
    exact (Nat.mul_le_mul_left _ hlin).trans (by simpa using hdeg)
  have hQeq : Q = ∑ j ∈ Finset.range (n / 2 + 1),
      C (Q.coeff (n - 2 * j)) * X ^ (n - 2 * j) := by
    ext k
    rw [finsetSum_coeff]
    simp only [coeff_C_mul_X_pow]
    by_cases hkn : k ≤ n
    · by_cases hev : Even (n - k)
      · have hj_lt : (n - k) / 2 ∈ Finset.range (n / 2 + 1) := by
          rw [Finset.mem_range]; omega
        rw [Finset.sum_eq_single ((n - k) / 2)]
        · have hidx : n - 2 * ((n - k) / 2) = k := by obtain ⟨m, hm⟩ := hev; omega
          simp [hidx]
        · intro j hj hne
          rw [Finset.mem_range] at hj
          split_ifs with h
          · exfalso; apply hne; omega
          · rfl
        · intro hmem; exact absurd hj_lt hmem
      · rw [Finset.sum_eq_zero fun j hj ↦ ?_]
        · refine comp_X_sub_C_coeff_eq_zero_of_opposite_parity hP ?_
          rcases Nat.even_or_odd n with ⟨a, rfl⟩ | hn <;>
            rcases Nat.even_or_odd k with ⟨b, rfl⟩ | hk
          · exfalso; exact hev ⟨a - b, by omega⟩
          · exact Or.inl ⟨⟨a, rfl⟩, hk⟩
          · exact Or.inr ⟨hn, ⟨b, rfl⟩⟩
          · exfalso; exact hev (Nat.Odd.sub_odd hn hk)
        · rw [Finset.mem_range] at hj
          split_ifs with h
          · exfalso; exact hev ⟨j, by omega⟩
          · rfl
    · rw [Finset.sum_eq_zero fun j _ ↦ ?_]
      · exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hQdeg (Nat.lt_of_not_le hkn))
      · split_ifs with h
        · exfalso; omega
        · rfl
  have hcomp := congrArg (·.comp (X + C c)) hQeq
  have hcan : Q.comp (X + C c) = P := by
    rw [show Q = P.comp (X - C c) from rfl, comp_assoc]
    have hxc : (X - C c).comp (X + C c) = X := by
      simp only [sub_comp, X_comp, C_comp]; ring
    rw [hxc, comp_X]
  rw [hcan, sum_comp] at hcomp
  simpa [mul_comp, C_comp, pow_comp, add_comp, X_comp] using hcomp

/-- Existence form of the centered power expansion in `(X + C c) ^ (n - 2 * j)`. -/
theorem exists_sum_X_add_C_pow_of_comp_neg_X_sub_two_mul_eq {R : Type*} [CommRing R]
    [NoZeroSMulDivisors ℕ R] {P : R[X]} {c : R} {n : ℕ} (hdeg : P.natDegree ≤ n)
    (hP : P.comp (-X - C (2 * c)) = (-1 : R) ^ n • P) :
    ∃ d : ℕ → R, P = ∑ j ∈ Finset.range (n / 2 + 1), C (d j) * (X + C c) ^ (n - 2 * j) :=
  ⟨fun j ↦ (P.comp (X - C c)).coeff (n - 2 * j),
    eq_sum_X_add_C_pow_of_comp_neg_X_sub_two_mul_eq hdeg hP⟩

private lemma coeff_comp_X_sub_C_top {R : Type*} [CommRing R] {P : R[X]} {c : R} {n : ℕ}
    (hdeg : P.natDegree ≤ n) : (P.comp (X - C c)).coeff n = P.coeff n := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact Subsingleton.elim _ _
  conv_lhs =>
    rw [as_sum_range_C_mul_X_pow' P (lt_of_le_of_lt hdeg (Nat.lt_succ_self n)), sum_comp]
  rw [finsetSum_coeff, Finset.sum_eq_single n]
  · have hmon : ((X - C c) ^ n).Monic := (monic_X_sub_C c).pow n
    have hdeg_pow : ((X - C c) ^ n).natDegree = n := by
      rw [(monic_X_sub_C c).natDegree_pow, natDegree_X_sub_C, mul_one]
    have hcoeff : ((X - C c) ^ n).coeff n = 1 := by
      simpa [hdeg_pow] using hmon.coeff_natDegree
    simp only [mul_comp, C_comp, pow_comp, X_comp, coeff_C_mul, hcoeff, mul_one]
  · intro i hi hni
    rw [Finset.mem_range] at hi
    have hilt : ((X - C c) ^ i).natDegree < n := by
      calc ((X - C c) ^ i).natDegree
          ≤ i * (X - C c).natDegree := natDegree_pow_le
        _ ≤ i * 1 := Nat.mul_le_mul_left i (natDegree_X_sub_C_le c)
        _ < n := by omega
    simp only [mul_comp, C_comp, pow_comp, X_comp, coeff_C_mul,
      coeff_eq_zero_of_natDegree_lt hilt, mul_zero]
  · intro hmem; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) hmem

/-- For `n ≤ 1`, an affine involution eigenpolynomial `P` of degree `≤ n` equals
`C (P.coeff n) * (X + C c) ^ n`. -/
theorem eq_C_mul_X_add_C_pow_of_comp_neg_X_sub_two_mul_eq_of_le_one {R : Type*} [CommRing R]
    [NoZeroSMulDivisors ℕ R] {P : R[X]} {c : R} {n : ℕ} (hn : n ≤ 1) (hdeg : P.natDegree ≤ n)
    (hP : P.comp (-X - C (2 * c)) = (-1 : R) ^ n • P) :
    P = C (P.coeff n) * (X + C c) ^ n := by
  have hexp := eq_sum_X_add_C_pow_of_comp_neg_X_sub_two_mul_eq hdeg hP
  have hdiv : n / 2 + 1 = 1 := by omega
  rwa [hdiv, Finset.sum_range_one, Nat.mul_zero, Nat.sub_zero,
    coeff_comp_X_sub_C_top hdeg] at hexp

/-- For `2 ≤ n`, subtracting the leading `(X + C c) ^ n` term from an affine involution
eigenpolynomial `P` of degree `≤ n` drops its degree to at most `n - 2`. -/
theorem natDegree_sub_leading_le_of_comp_neg_X_sub_two_mul_eq {R : Type*} [CommRing R]
    [NoZeroSMulDivisors ℕ R] {P : R[X]} {c : R} {n : ℕ} (hn : 2 ≤ n) (hdeg : P.natDegree ≤ n)
    (hP : P.comp (-X - C (2 * c)) = (-1 : R) ^ n • P) :
    (P - C (P.coeff n) * (X + C c) ^ n).natDegree ≤ n - 2 := by
  have hexp := eq_sum_X_add_C_pow_of_comp_neg_X_sub_two_mul_eq hdeg hP
  have hsplit : Finset.range (n / 2 + 1) = insert 0 (Finset.Ico 1 (n / 2 + 1)) := by
    ext k; simp; omega
  rw [hsplit, Finset.sum_insert (by simp : 0 ∉ Finset.Ico 1 (n / 2 + 1)), Nat.mul_zero,
    Nat.sub_zero, coeff_comp_X_sub_C_top hdeg] at hexp
  have hsub : P - C (P.coeff n) * (X + C c) ^ n =
      ∑ j ∈ Finset.Ico 1 (n / 2 + 1),
        C ((P.comp (X - C c)).coeff (n - 2 * j)) * (X + C c) ^ (n - 2 * j) := by
    nth_rw 1 [hexp]
    ring
  rw [hsub]
  refine natDegree_sum_le_of_forall_le _ _ fun j hj ↦ ?_
  rw [Finset.mem_Ico] at hj
  refine (natDegree_C_mul_le _ _).trans (natDegree_pow_le.trans ?_)
  have hlin : (X + C c).natDegree ≤ 1 :=
    natDegree_add_le_of_le natDegree_X_le (natDegree_C c).le
  exact (Nat.mul_le_mul_left _ hlin).trans (by omega)

/-- Sub-leading coefficient identity: for `1 ≤ n`, `P.natDegree ≤ n`, and
`P.comp (-X - C (2 * c)) = (-1)^n • P`, we have `P.coeff (n - 1) = (n : R) * c * P.coeff n`. -/
theorem coeff_sub_one_of_comp_neg_X_sub_two_mul_eq {R : Type*} [CommRing R]
    [NoZeroSMulDivisors ℕ R] {P : R[X]} {c : R} {n : ℕ} (hn : 1 ≤ n) (hdeg : P.natDegree ≤ n)
    (hP : P.comp (-X - C (2 * c)) = (-1 : R) ^ n • P) :
    P.coeff (n - 1) = (n : R) * c * P.coeff n := by
  have hpow : ((X + C c) ^ n).coeff (n - 1) = (n : R) * c := by
    rw [add_pow, finsetSum_coeff, Finset.sum_eq_single (n - 1)]
    · have hsub : n - (n - 1) = 1 := by omega
      have hchoose : n.choose (n - 1) = n := by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
        simp
      rw [hsub, pow_one, mul_assoc, ← C_eq_natCast, ← C_mul, mul_comm (X ^ (n - 1)),
        coeff_C_mul_X_pow]
      simp [hchoose, mul_comm]
    · intro k hk hne
      rw [Finset.mem_range] at hk
      rw [mul_assoc, ← C_pow, ← C_eq_natCast, ← C_mul, mul_comm (X ^ k), coeff_C_mul_X_pow,
        ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hne)]
    · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem
  rcases le_or_gt n 1 with hn1 | hn2
  · have hP1 := eq_C_mul_X_add_C_pow_of_comp_neg_X_sub_two_mul_eq_of_le_one hn1 hdeg hP
    conv_lhs => rw [hP1]
    rw [coeff_C_mul, hpow]
    ring
  · have hcoeff_sub : (P - C (P.coeff n) * (X + C c) ^ n).coeff (n - 1) = 0 :=
      coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt
        (natDegree_sub_leading_le_of_comp_neg_X_sub_two_mul_eq hn2 hdeg hP) (by omega))
    rw [coeff_sub, coeff_C_mul, hpow, sub_eq_zero] at hcoeff_sub
    rw [hcoeff_sub]
    ring

/-- Sub-leading coefficient identity specialized to `c = 2` (`X ↦ -X - 4`):
`P.coeff (n - 1) = 2 * (n : R) * P.coeff n`. -/
theorem coeff_sub_one_of_comp_neg_X_sub_four_eq {R : Type*} [CommRing R]
    [NoZeroSMulDivisors ℕ R] {P : R[X]} {n : ℕ} (hn : 1 ≤ n) (hdeg : P.natDegree ≤ n)
    (hP : P.comp (-X - 4) = (-1 : R) ^ n • P) :
    P.coeff (n - 1) = 2 * (n : R) * P.coeff n := by
  have h4 : (-X - C (2 * (2 : R))) = -X - 4 := by
    have h4' : (2 * (2 : R)) = (4 : R) := by ring
    rw [h4', C_ofNat]
  rw [← h4] at hP
  rw [coeff_sub_one_of_comp_neg_X_sub_two_mul_eq hn hdeg hP]
  ring

/-- Sub-leading coefficient of `chebyshevFirstShift R k` for `1 ≤ k`:
`(chebyshevFirstShift R k).coeff (k - 1) = (k : R)`. -/
theorem coeff_chebyshevFirstShift_sub_one {R : Type*} [CommRing R] [Algebra ℚ R] {k : ℕ}
    (hk : 1 ≤ k) : (chebyshevFirstShift R k).coeff (k - 1) = (k : R) := by
  have hnt : NoZeroSMulDivisors ℕ R := by
    refine ⟨fun {n r} hnr ↦ ?_⟩
    by_cases hn : n = 0
    · exact Or.inl hn
    · right
      have hmul : (n : R) * r = 0 := by simpa [nsmul_eq_mul] using hnr
      have hq : algebraMap ℚ R (1 / (n : ℚ)) * (n : R) = 1 := by
        rw [← map_natCast (algebraMap ℚ R) n, ← map_mul, one_div_mul_cancel (by positivity),
          map_one]
      calc r = 1 * r := (one_mul r).symm
        _ = (algebraMap ℚ R (1 / (n : ℚ)) * (n : R)) * r := by rw [hq]
        _ = algebraMap ℚ R (1 / (n : ℚ)) * ((n : R) * r) := mul_assoc _ _ _
        _ = 0 := by rw [hmul, mul_zero]
  have h := coeff_sub_one_of_comp_neg_X_sub_four_eq hk (chebyshevFirstShift_natDegree_le k)
    (chebyshevFirstShift_comp_neg_X_sub_four (R := R) k)
  rw [h, coeff_chebyshevFirstShift_self, ite_eq_right_iff.mpr (by omega), mul_right_comm,
    two_mul_algebraMap_half, one_mul]

end AffineInvolutionEigenpolynomials

end Polynomial
