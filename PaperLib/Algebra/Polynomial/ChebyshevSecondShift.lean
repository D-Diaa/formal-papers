module

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
public import Mathlib.RingTheory.Polynomial.Chebyshev

import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shifted Chebyshev Polynomials of the Second Kind

This module develops the shifted Chebyshev polynomials of the second kind
`Polynomial.chebyshevSecondShift R k` over an arbitrary commutative ring `R`, defined directly by
the integer-coefficient binomial expansion
`Q_k(T) = ∑ j ∈ Finset.range (k + 1), C ((Nat.choose (k + j + 1) (2 * j + 1) : ℕ) : R) * X ^ j`,
so that `Q_k(T) = S_k(T + 2)` in terms of the Vieta--Fibonacci polynomials `Chebyshev.S R k`, and
over any commutative `ℚ`-algebra `R`, `Q_k(T) = U_k((1 / 2) * (T + 2))`.

## Main declarations

* `Polynomial.chebyshevSecondShift`, `Polynomial.chebyshevSecondShift_def`,
  `Polynomial.chebyshevSecondShift_eq`: definition and unfolding equations.
* `Polynomial.chebyshevSecondShift_zero`, `Polynomial.chebyshevSecondShift_one`,
  `Polynomial.chebyshevSecondShift_two`, `Polynomial.chebyshevSecondShift_three`: small-degree
  closed forms.
* `Polynomial.chebyshevSecondShift_eq_sum_sub`,
  `Polynomial.eval_chebyshevSecondShift_eq_sum_sub`: reversed-index binomial summation identities.
* `Polynomial.chebyshevSecondShift_map`, `Polynomial.aeval_chebyshevSecondShift`,
  `Polynomial.algebraMap_eval_chebyshevSecondShift`: ring-homomorphism and algebra functoriality.
* `Polynomial.coeff_chebyshevSecondShift`, `Polynomial.coeff_chebyshevSecondShift_self`,
  `Polynomial.monic_chebyshevSecondShift`, `Polynomial.chebyshevSecondShift_ne_zero`,
  `Polynomial.natDegree_chebyshevSecondShift`, `Polynomial.degree_chebyshevSecondShift`,
  `Polynomial.coeff_zero_chebyshevSecondShift`, `Polynomial.eval_chebyshevSecondShift_zero`,
  `Polynomial.coeff_chebyshevSecondShift_sub_one`, `Polynomial.coeff_chebyshevSecondShift_pos`,
  `Polynomial.eval_chebyshevSecondShift_pos_of_nonneg`,
  `Polynomial.linearIndependent_chebyshevSecondShift`: coefficient formulas, monicity, exact
  degrees, positivity, and linear independence.
* `Polynomial.chebyshevSecondShift_add_two`, `Polynomial.chebyshevSecondShift_eq_S_comp`,
  `Polynomial.chebyshevSecondShift_eq_U_comp`,
  `Polynomial.two_mul_X_mul_chebyshevSecondShift_comp_four_mul_X_sq_sub_one`: three-term recurrence
  and bridges to `Polynomial.Chebyshev.S` and `Polynomial.Chebyshev.U`.
* `Polynomial.eval_chebyshevSecondShift_unit_add_inv_sub_two`,
  `Polynomial.eval_chebyshevSecondShift_add_inv_sub_two`,
  `Polynomial.chebyshevSecondShift_comp_neg_X_sub_four`,
  `Polynomial.eval_chebyshevSecondShift_neg_sub_four`,
  `Polynomial.eval_chebyshevSecondShift_neg_four`,
  `Polynomial.eval_chebyshevSecondShift_neg_two`: Laurent unit evaluation, affine involution
  symmetry `T ↦ -T - 4`, and special evaluations at `-4` and `-2`.
* `Polynomial.eval_chebyshevSecondShift_neg_four_mul_sin_sq_half_mul`,
  `Polynomial.eval_chebyshevSecondShift_neg_four_mul_sin_sq_half`,
  `Polynomial.isRoot_chebyshevSecondShift`, `Polynomial.chebyshevSecondShift_eq_prod_roots`:
  trigonometric evaluation and complete real linear-factor decomposition.
* `Polynomial.isRoot_chebyshevSecondShift_one_neg_two`,
  `Polynomial.isRoot_chebyshevSecondShift_two_neg_one`,
  `Polynomial.chebyshevSecondShift_three_neg_one_ne_zero`: concrete base and separation witnesses.
-/

public section

namespace Polynomial

section DefinitionAndBasic

variable (R : Type*) [CommRing R]

/-- The `k`-th shifted Chebyshev polynomial of the second kind over a commutative ring `R`,
defined by `Q_k(T) = ∑ j ∈ Finset.range (k + 1), C (Nat.choose (k + j + 1) (2 * j + 1)) * T ^ j`,
satisfying `Q_k(T) = S_k(T + 2)`. -/
noncomputable def chebyshevSecondShift (k : ℕ) : R[X] :=
  ∑ j ∈ Finset.range (k + 1), C ((Nat.choose (k + j + 1) (2 * j + 1) : ℕ) : R) * X ^ j

/-- Unapplied unfolding equation for `Polynomial.chebyshevSecondShift`. -/
theorem chebyshevSecondShift_def :
    chebyshevSecondShift R = fun k : ℕ ↦
      ∑ j ∈ Finset.range (k + 1), C ((Nat.choose (k + j + 1) (2 * j + 1) : ℕ) : R) * X ^ j := by
  rfl

/-- Applied unfolding equation for `Polynomial.chebyshevSecondShift`. -/
theorem chebyshevSecondShift_eq (k : ℕ) :
    chebyshevSecondShift R k =
      ∑ j ∈ Finset.range (k + 1), C ((Nat.choose (k + j + 1) (2 * j + 1) : ℕ) : R) * X ^ j := by
  rfl

/-- Base value `chebyshevSecondShift R 0 = 1`. -/
@[simp]
theorem chebyshevSecondShift_zero : chebyshevSecondShift R 0 = 1 := by
  rw [chebyshevSecondShift_eq]
  simp

/-- Linear term `chebyshevSecondShift R 1 = X + 2`. -/
@[simp]
theorem chebyshevSecondShift_one : chebyshevSecondShift R 1 = X + 2 := by
  rw [chebyshevSecondShift_eq, Finset.sum_range_succ, Finset.sum_range_one]
  norm_num [Nat.choose]
  simp only [C_ofNat]
  ring

/-- Quadratic shifted Chebyshev polynomial of the second kind: `Q_2(T) = T ^ 2 + 4 T + 3`. -/
theorem chebyshevSecondShift_two : chebyshevSecondShift R 2 = X ^ 2 + 4 * X + 3 := by
  rw [chebyshevSecondShift_eq, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  norm_num [Nat.choose]
  simp only [C_ofNat]
  ring

/-- Cubic shifted Chebyshev polynomial of the second kind:
`Q_3(T) = T ^ 3 + 6 T ^ 2 + 10 T + 4`. -/
theorem chebyshevSecondShift_three :
    chebyshevSecondShift R 3 = X ^ 3 + 6 * X ^ 2 + 10 * X + 4 := by
  rw [chebyshevSecondShift_eq, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one]
  norm_num [Nat.choose]
  simp only [C_ofNat]
  ring

variable {R}

/-- Reversed-index binomial summation identity:
`Q_k(T) = ∑ m ∈ Finset.range (k + 1), C ((Nat.choose (2 * k - m + 1) m : ℕ) : R) * X ^ (k - m)`. -/
theorem chebyshevSecondShift_eq_sum_sub (k : ℕ) :
    chebyshevSecondShift R k =
      ∑ m ∈ Finset.range (k + 1),
        C ((Nat.choose (2 * k - m + 1) m : ℕ) : R) * X ^ (k - m) := by
  rw [chebyshevSecondShift_eq]
  conv_rhs => rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  have hjk : j ≤ k := Nat.le_of_lt_succ hj
  have hsub : k + 1 - 1 - j = k - j := by omega
  have hexp : k - (k - j) = j := by omega
  have htop : 2 * k - (k - j) + 1 = k + j + 1 := by omega
  have hchoose : Nat.choose (k + j + 1) (2 * j + 1) = Nat.choose (k + j + 1) (k - j) := by
    have hle : 2 * j + 1 ≤ k + j + 1 := by omega
    have hsym := (Nat.choose_symm hle).symm
    rwa [show k + j + 1 - (2 * j + 1) = k - j by omega] at hsym
  rw [hsub, hexp, htop, hchoose]

/-- Reversed-index binomial summation identity for polynomial evaluation:
`(chebyshevSecondShift R k).eval x` equals
`∑ m ∈ Finset.range (k + 1), ((Nat.choose (2 * k - m + 1) m : ℕ) : R) * x ^ (k - m)`. -/
theorem eval_chebyshevSecondShift_eq_sum_sub (k : ℕ) (x : R) :
    (chebyshevSecondShift R k).eval x =
      ∑ m ∈ Finset.range (k + 1), ((Nat.choose (2 * k - m + 1) m : ℕ) : R) * x ^ (k - m) := by
  rw [chebyshevSecondShift_eq_sum_sub, eval_finsetSum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp

/-- Ring-homomorphism functoriality for `Polynomial.chebyshevSecondShift`. -/
@[simp]
theorem chebyshevSecondShift_map {S : Type*} [CommRing S] (f : R →+* S) (k : ℕ) :
    (chebyshevSecondShift R k).map f = chebyshevSecondShift S k := by
  simp [chebyshevSecondShift_eq, Polynomial.map_sum]

/-- `Polynomial.aeval` evaluation of `Polynomial.chebyshevSecondShift`. -/
@[simp]
theorem aeval_chebyshevSecondShift {S : Type*} [CommRing S] [Algebra R S]
    (x : S) (k : ℕ) :
    aeval x (chebyshevSecondShift R k) = (chebyshevSecondShift S k).eval x := by
  rw [aeval_def, eval₂_eq_eval_map, chebyshevSecondShift_map]

/-- Compatibility of `algebraMap` with evaluation of `Polynomial.chebyshevSecondShift`. -/
@[simp]
theorem algebraMap_eval_chebyshevSecondShift {S : Type*} [CommRing S] [Algebra R S]
    (x : R) (k : ℕ) :
    algebraMap R S ((chebyshevSecondShift R k).eval x) =
      (chebyshevSecondShift S k).eval (algebraMap R S x) := by
  rw [← aeval_algebraMap_apply_eq_algebraMap_eval, aeval_chebyshevSecondShift]

end DefinitionAndBasic

section CoefficientsAndDegree

variable {R : Type*} [CommRing R]

/-- Exact coefficient formula for `Polynomial.chebyshevSecondShift`. -/
theorem coeff_chebyshevSecondShift (k j : ℕ) :
    (chebyshevSecondShift R k).coeff j =
      if j ≤ k then ((Nat.choose (k + j + 1) (2 * j + 1) : ℕ) : R) else 0 := by
  rw [chebyshevSecondShift_eq, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  split_ifs with hjk
  · rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      simp [hij.symm]
    · intro hjmem
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hjk)) hjmem
  · refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    rw [ite_eq_right_iff.mpr (by omega)]

private lemma coeff_chebyshevSecondShift_eq_choose (k j : ℕ) :
    (chebyshevSecondShift R k).coeff j =
      ((Nat.choose (k + j + 1) (2 * j + 1) : ℕ) : R) := by
  rw [coeff_chebyshevSecondShift]
  split_ifs with hjk
  · rfl
  · have hlt : k + j + 1 < 2 * j + 1 := by omega
    rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero]

/-- Leading term coefficient `(chebyshevSecondShift R k).coeff k = 1`. -/
theorem coeff_chebyshevSecondShift_self (k : ℕ) :
    (chebyshevSecondShift R k).coeff k = 1 := by
  rw [coeff_chebyshevSecondShift, ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h),
    show k + k + 1 = 2 * k + 1 by omega, Nat.choose_self, Nat.cast_one]

private lemma chebyshevSecondShift_natDegree_le (k : ℕ) :
    (chebyshevSecondShift R k).natDegree ≤ k := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro j hj
  rw [coeff_chebyshevSecondShift, ite_eq_right_iff.mpr (by omega)]

/-- `chebyshevSecondShift R k` is monic over every commutative ring `R`. -/
theorem monic_chebyshevSecondShift (k : ℕ) : (chebyshevSecondShift R k).Monic := by
  rcases subsingleton_or_nontrivial R with hsub | _
  · exact Subsingleton.elim _ _
  · have hdeg : (chebyshevSecondShift R k).natDegree = k :=
      natDegree_eq_of_le_of_coeff_ne_zero (chebyshevSecondShift_natDegree_le k)
        (by rw [coeff_chebyshevSecondShift_self]; exact one_ne_zero)
    rw [Monic, leadingCoeff, hdeg, coeff_chebyshevSecondShift_self]

/-- Nonvanishing of `chebyshevSecondShift R k` over any nontrivial commutative ring `R`. -/
theorem chebyshevSecondShift_ne_zero [Nontrivial R] (k : ℕ) :
    chebyshevSecondShift R k ≠ 0 :=
  (monic_chebyshevSecondShift k).ne_zero

/-- Exact `natDegree` of `chebyshevSecondShift R k` over any nontrivial commutative ring `R`. -/
@[simp]
theorem natDegree_chebyshevSecondShift [Nontrivial R] (k : ℕ) :
    (chebyshevSecondShift R k).natDegree = k :=
  natDegree_eq_of_le_of_coeff_ne_zero (chebyshevSecondShift_natDegree_le k)
    (by rw [coeff_chebyshevSecondShift_self]; exact one_ne_zero)

/-- Exact `degree` of `chebyshevSecondShift R k` over any nontrivial commutative ring `R`. -/
@[simp]
theorem degree_chebyshevSecondShift [Nontrivial R] (k : ℕ) :
    (chebyshevSecondShift R k).degree = k := by
  rw [degree_eq_natDegree (chebyshevSecondShift_ne_zero k), natDegree_chebyshevSecondShift]

/-- Constant coefficient `(chebyshevSecondShift R k).coeff 0 = (k : R) + 1`. -/
@[simp]
theorem coeff_zero_chebyshevSecondShift (k : ℕ) :
    (chebyshevSecondShift R k).coeff 0 = (k : R) + 1 := by
  rw [coeff_chebyshevSecondShift, ite_eq_left_iff.mpr (fun h ↦ absurd (Nat.zero_le k) h),
    mul_zero, add_zero, Nat.choose_one_right, Nat.cast_add, Nat.cast_one]

/-- Evaluation at `0`: `(chebyshevSecondShift R k).eval 0 = (k : R) + 1`. -/
@[simp]
theorem eval_chebyshevSecondShift_zero (k : ℕ) :
    (chebyshevSecondShift R k).eval 0 = (k : R) + 1 := by
  rw [← coeff_zero_eq_eval_zero, coeff_zero_chebyshevSecondShift]

/-- Sub-leading coefficient of `chebyshevSecondShift R k` for `1 ≤ k`:
`(chebyshevSecondShift R k).coeff (k - 1) = 2 * (k : R)`. -/
theorem coeff_chebyshevSecondShift_sub_one {k : ℕ} (hk : 1 ≤ k) :
    (chebyshevSecondShift R k).coeff (k - 1) = 2 * (k : R) := by
  rw [coeff_chebyshevSecondShift, ite_eq_left_iff.mpr (fun h ↦ absurd (Nat.sub_le k 1) h)]
  have htop : k + (k - 1) + 1 = 2 * k := by omega
  have hbot : 2 * (k - 1) + 1 = 2 * k - 1 := by omega
  have hsym : Nat.choose (2 * k) (2 * k - 1) = Nat.choose (2 * k) 1 := by
    have h := (Nat.choose_symm (by omega : 2 * k - 1 ≤ 2 * k)).symm
    rwa [show 2 * k - (2 * k - 1) = 1 by omega] at h
  rw [htop, hbot, hsym, Nat.choose_one_right, Nat.cast_mul, Nat.cast_ofNat]

/-- Strict positivity of every coefficient of `chebyshevSecondShift R k` in degrees `j ≤ k`
over a strictly ordered commutative ring `R`. -/
theorem coeff_chebyshevSecondShift_pos [PartialOrder R] [IsStrictOrderedRing R]
    {k j : ℕ} (hj : j ≤ k) :
    0 < (chebyshevSecondShift R k).coeff j := by
  rw [coeff_chebyshevSecondShift, ite_eq_left_iff.mpr (fun h ↦ absurd hj h)]
  exact Nat.cast_pos.mpr (Nat.choose_pos (by omega))

/-- Strict positivity of `(chebyshevSecondShift R k).eval x` for every `0 ≤ x`
over a strictly ordered commutative ring `R`. -/
theorem eval_chebyshevSecondShift_pos_of_nonneg [PartialOrder R] [IsStrictOrderedRing R]
    (k : ℕ) {x : R} (hx : 0 ≤ x) :
    0 < (chebyshevSecondShift R k).eval x := by
  rw [chebyshevSecondShift_eq, eval_finsetSum, Finset.sum_range_succ']
  refine add_pos_of_nonneg_of_pos ?_ ?_
  · refine Finset.sum_nonneg fun j _ ↦ ?_
    simp only [eval_mul, eval_C, eval_pow, eval_X]
    exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx _)
  · rw [eval_mul, eval_C, eval_pow, eval_X, pow_zero, mul_one, mul_zero, add_zero,
      Nat.choose_one_right, Nat.cast_add, Nat.cast_one]
    exact add_pos_of_nonneg_of_pos (Nat.cast_nonneg k) (zero_lt_one : (0 : R) < 1)

/-- The family `{chebyshevSecondShift R k}_{k ∈ ℕ}` is `R`-linearly independent over any
nontrivial commutative ring `R`. -/
theorem linearIndependent_chebyshevSecondShift [Nontrivial R] :
    LinearIndependent R (chebyshevSecondShift R) := by
  classical
  rw [linearIndependent_iff']
  intro s g hg i hi
  by_contra hgi
  have hne : (s.filter fun j ↦ g j ≠ 0).Nonempty := ⟨i, Finset.mem_filter.mpr ⟨hi, hgi⟩⟩
  obtain ⟨m, hm, hm_max⟩ := Finset.exists_max_image (s.filter fun j ↦ g j ≠ 0) id hne
  have hm_mem : m ∈ s := (Finset.mem_filter.mp hm).1
  have hm_ne : g m ≠ 0 := (Finset.mem_filter.mp hm).2
  have hcoeff : (∑ j ∈ s, g j • chebyshevSecondShift R j).coeff m = 0 := by
    rw [hg, coeff_zero]
  rw [finsetSum_coeff, Finset.sum_eq_single m] at hcoeff
  · rw [smul_eq_C_mul, coeff_C_mul, coeff_chebyshevSecondShift_self, mul_one] at hcoeff
    exact hm_ne hcoeff
  · intro j hjs hjm
    by_cases hgj : g j = 0
    · simp [hgj]
    · have hjm_lt : j < m :=
        lt_of_le_of_ne (hm_max j (Finset.mem_filter.mpr ⟨hjs, hgj⟩)) hjm
      rw [smul_eq_C_mul, coeff_C_mul, coeff_eq_zero_of_natDegree_lt, mul_zero]
      rwa [natDegree_chebyshevSecondShift]
  · intro hms
    exact absurd hm_mem hms

end CoefficientsAndDegree

section RecurrenceAndChebyshevBridges

variable (R : Type*) [CommRing R]

private lemma choose_add_two_recurrence (N M : ℕ) :
    Nat.choose (N + 2) (M + 2) + Nat.choose N (M + 2) =
      2 * Nat.choose (N + 1) (M + 2) + Nat.choose N M := by
  have h1 : Nat.choose (N + 2) (M + 2) =
      Nat.choose (N + 1) (M + 1) + Nat.choose (N + 1) (M + 2) :=
    Nat.choose_succ_succ' (N + 1) (M + 1)
  have h2 : Nat.choose (N + 1) (M + 1) = Nat.choose N M + Nat.choose N (M + 1) :=
    Nat.choose_succ_succ' N M
  have h3 : Nat.choose (N + 1) (M + 2) = Nat.choose N (M + 1) + Nat.choose N (M + 2) :=
    Nat.choose_succ_succ' N (M + 1)
  omega

/-- Three-term recurrence `Q_{k + 2}(T) = (T + 2) Q_{k + 1}(T) - Q_k(T)`. -/
theorem chebyshevSecondShift_add_two (k : ℕ) :
    chebyshevSecondShift R (k + 2) =
      (X + 2) * chebyshevSecondShift R (k + 1) - chebyshevSecondShift R k := by
  apply eq_sub_iff_add_eq.mpr
  ext j
  rw [coeff_add, coeff_chebyshevSecondShift_eq_choose, coeff_chebyshevSecondShift_eq_choose,
    add_mul, coeff_add, show (2 : R[X]) = C (2 : R) from rfl, coeff_C_mul,
    coeff_chebyshevSecondShift_eq_choose]
  rcases j with _ | j
  · simp only [zero_add, mul_zero, add_zero, coeff_X_mul_zero]
    rw [Nat.choose_one_right, Nat.choose_one_right, Nat.choose_one_right]
    push_cast
    ring
  · rw [mul_comm X, coeff_mul_X, coeff_chebyshevSecondShift_eq_choose]
    have hchoose := choose_add_two_recurrence (k + j + 2) (2 * j + 1)
    rw [show k + 2 + (j + 1) + 1 = k + j + 2 + 2 by omega,
      show 2 * (j + 1) + 1 = 2 * j + 1 + 2 by omega,
      show k + (j + 1) + 1 = k + j + 2 by omega,
      show k + 1 + (j + 1) + 1 = k + j + 2 + 1 by omega,
      show k + 1 + j + 1 = k + j + 2 by omega]
    have hR := congrArg (fun n : ℕ ↦ (n : R)) hchoose
    push_cast at hR
    linear_combination hR

/-- Bridge to Vieta--Fibonacci polynomials: `Q_k(T) = S_k(T + 2)`. -/
theorem chebyshevSecondShift_eq_S_comp (k : ℕ) :
    chebyshevSecondShift R k = (Chebyshev.S R k).comp (X + 2) := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more k ih1 ih2 =>
    push_cast at ih2 ⊢
    rw [chebyshevSecondShift_add_two, ih1, ih2, Chebyshev.S_add_two, sub_comp, mul_comp, X_comp]

variable {R}

/-- Bridge to Chebyshev polynomials of the second kind over any commutative `ℚ`-algebra `R`:
`Q_k(T) = U_k((1 / 2) (T + 2))`. -/
theorem chebyshevSecondShift_eq_U_comp [Algebra ℚ R] (k : ℕ) :
    chebyshevSecondShift R k =
      (Chebyshev.U R k).comp (C (algebraMap ℚ R (1 / 2)) * (X + 2)) := by
  have htwo : (2 : R[X]) * (C (algebraMap ℚ R (1 / 2)) * (X + 2)) = X + 2 := by
    have hc : (2 : R) * algebraMap ℚ R (1 / 2) = 1 := by
      rw [← map_ofNat (algebraMap ℚ R) 2, ← map_mul]
      norm_num
    rw [← mul_assoc, show (2 : R[X]) = C (2 : R) from rfl, ← C_mul, hc, C_1, one_mul]
  rw [chebyshevSecondShift_eq_S_comp, ← Chebyshev.S_comp_two_mul_X, comp_assoc]
  have hcomp : (2 * X : R[X]).comp (C (algebraMap ℚ R (1 / 2)) * (X + 2)) = X + 2 := by
    rw [show (2 : R[X]) = C (2 : R) from rfl, mul_comp, C_comp, X_comp,
      ← show (2 : R[X]) = C (2 : R) from rfl, htwo]
  rw [hcomp]

private lemma chebyshevU_add_four_step (n : ℤ) :
    Chebyshev.U R (n + 4) = (4 * X ^ 2 - 2) * Chebyshev.U R (n + 2) - Chebyshev.U R n := by
  have h1 := Chebyshev.U_add_two R (n + 2)
  have h2 := Chebyshev.U_add_two R (n + 1)
  have h3 := Chebyshev.U_add_two R n
  linear_combination (norm := ring_nf) h1 + 2 * (X : R[X]) * h2 + h3

/-- Fundamental quadratic composition identity over any commutative ring `R`:
`2 * X * Q_k(4 * (X ^ 2 - 1)) = U_{2k + 1}(X)`. -/
theorem two_mul_X_mul_chebyshevSecondShift_comp_four_mul_X_sq_sub_one (k : ℕ) :
    2 * X * (chebyshevSecondShift R k).comp (4 * (X ^ 2 - 1)) =
      Chebyshev.U R (2 * k + 1) := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one =>
    rw [show (2 : ℤ) * ((1 : ℕ) : ℤ) + 1 = 1 + 2 by norm_num]
    simp only [chebyshevSecondShift_one, add_comp, X_comp, ofNat_comp, Nat.cast_ofNat]
    rw [Chebyshev.U_add_two, show (1 : ℤ) + 1 = 2 by norm_num, Chebyshev.U_two, Chebyshev.U_one]
    ring
  | more k ih1 ih2 =>
    have hcomp := congrArg (·.comp (4 * (X ^ 2 - 1))) (chebyshevSecondShift_add_two R k)
    simp only [sub_comp, mul_comp, add_comp, X_comp, ofNat_comp, Nat.cast_ofNat] at hcomp
    have hmul :
        2 * X * (chebyshevSecondShift R (k + 2)).comp (4 * (X ^ 2 - 1)) =
          (4 * X ^ 2 - 2) * (2 * X * (chebyshevSecondShift R (k + 1)).comp (4 * (X ^ 2 - 1))) -
            2 * X * (chebyshevSecondShift R k).comp (4 * (X ^ 2 - 1)) := by
      rw [hcomp]
      ring
    have hz1 : (2 * ((k : ℤ) + 1) + 1 : ℤ) = 2 * (k : ℤ) + 1 + 2 := by omega
    have hz2 : (2 * ((k : ℤ) + 2) + 1 : ℤ) = (2 * (k : ℤ) + 1) + 4 := by omega
    push_cast at ih2 ⊢
    rw [hmul, ih1, ih2, hz1, hz2, chebyshevU_add_four_step]

end RecurrenceAndChebyshevBridges

section LaurentAndInvolution

variable {R : Type*} [CommRing R]

/-- Laurent evaluation over any commutative ring `R`: for any unit `u : Rˣ`,
`Q_k(u + u⁻¹ - 2) * u ^ k = ∑ j ∈ Finset.range (k + 1), u ^ (2 * j)`. -/
theorem eval_chebyshevSecondShift_unit_add_inv_sub_two (k : ℕ) (u : Rˣ) :
    (chebyshevSecondShift R k).eval ((u : R) + ((u⁻¹ : Rˣ) : R) - 2) * (u : R) ^ k =
      ∑ j ∈ Finset.range (k + 1), (u : R) ^ (2 * j) := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one =>
    simp only [chebyshevSecondShift_one, eval_add, eval_X, eval_ofNat, pow_one,
      Finset.sum_range_succ, Finset.sum_range_zero, zero_add, mul_zero, pow_zero, mul_one]
    have hu : ((u⁻¹ : Rˣ) : R) * (u : R) = 1 := u.inv_mul
    calc ((u : R) + ((u⁻¹ : Rˣ) : R) - 2 + 2) * (u : R)
        = (u : R) * (u : R) + ((u⁻¹ : Rˣ) : R) * (u : R) := by ring
      _ = 1 + (u : R) ^ 2 := by rw [hu]; ring
  | more k ih1 ih2 =>
    have huv : ((u⁻¹ : Rˣ) : R) * (u : R) = 1 := u.inv_mul
    have hrec := congrArg (·.eval ((u : R) + ((u⁻¹ : Rˣ) : R) - 2))
      (chebyshevSecondShift_add_two R k)
    simp only [eval_sub, eval_mul, eval_add, eval_X, eval_ofNat] at hrec
    have hstep :
        (chebyshevSecondShift R (k + 2)).eval ((u : R) + ((u⁻¹ : Rˣ) : R) - 2) *
            (u : R) ^ (k + 2) =
          ((u : R) ^ 2 + 1) *
              ((chebyshevSecondShift R (k + 1)).eval ((u : R) + ((u⁻¹ : Rˣ) : R) - 2) *
                (u : R) ^ (k + 1)) -
            (u : R) ^ 2 *
              ((chebyshevSecondShift R k).eval ((u : R) + ((u⁻¹ : Rˣ) : R) - 2) *
                (u : R) ^ k) := by
      rw [hrec]
      calc (((u : R) + ((u⁻¹ : Rˣ) : R) - 2 + 2) *
              (chebyshevSecondShift R (k + 1)).eval ((u : R) + ((u⁻¹ : Rˣ) : R) - 2) -
              (chebyshevSecondShift R k).eval ((u : R) + ((u⁻¹ : Rˣ) : R) - 2)) *
              (u : R) ^ (k + 2)
          = ((u : R) * (u : R) + ((u⁻¹ : Rˣ) : R) * (u : R)) *
                ((chebyshevSecondShift R (k + 1)).eval ((u : R) + ((u⁻¹ : Rˣ) : R) - 2) *
                  (u : R) ^ (k + 1)) -
              (u : R) ^ 2 *
                ((chebyshevSecondShift R k).eval ((u : R) + ((u⁻¹ : Rˣ) : R) - 2) *
                  (u : R) ^ k) := by ring
        _ = ((u : R) ^ 2 + 1) *
                ((chebyshevSecondShift R (k + 1)).eval ((u : R) + ((u⁻¹ : Rˣ) : R) - 2) *
                  (u : R) ^ (k + 1)) -
              (u : R) ^ 2 *
                ((chebyshevSecondShift R k).eval ((u : R) + ((u⁻¹ : Rˣ) : R) - 2) *
                  (u : R) ^ k) := by rw [huv]; ring
    rw [hstep, ih1, ih2]
    rw [Finset.sum_range_succ (fun j ↦ (u : R) ^ (2 * j)) (k + 2),
      Finset.sum_range_succ (fun j ↦ (u : R) ^ (2 * j)) (k + 1),
      add_mul, one_mul, mul_add, Finset.mul_sum]
    have hpow : (u : R) ^ 2 * (u : R) ^ (2 * (k + 1)) = (u : R) ^ (2 * (k + 2)) := by
      rw [← pow_add]
      congr 1
      omega
    rw [hpow]
    ring

/-- Laurent evaluation over any field `K`: for `t ≠ 0`,
`Q_k(t + t⁻¹ - 2) = ∑ j ∈ Finset.range (k + 1), t ^ (2 * (j : ℤ) - k)`. -/
theorem eval_chebyshevSecondShift_add_inv_sub_two {K : Type*} [Field K] (k : ℕ) {t : K}
    (ht : t ≠ 0) :
    (chebyshevSecondShift K k).eval (t + t⁻¹ - 2) =
      ∑ j ∈ Finset.range (k + 1), t ^ (2 * (j : ℤ) - k) := by
  let u : Kˣ := Units.mk0 t ht
  have hu := eval_chebyshevSecondShift_unit_add_inv_sub_two k u
  have huk : t ^ k ≠ 0 := pow_ne_zero k ht
  calc (chebyshevSecondShift K k).eval (t + t⁻¹ - 2)
      = ((chebyshevSecondShift K k).eval ((u : K) + ((u⁻¹ : Kˣ) : K) - 2) *
          (u : K) ^ k) * (t ^ k)⁻¹ := by
        simp only [u, Units.val_mk0, Units.val_inv_eq_inv_val]
        rw [mul_assoc, mul_inv_cancel₀ huk, mul_one]
    _ = (∑ j ∈ Finset.range (k + 1), t ^ (2 * j)) * (t ^ k)⁻¹ := by
        rw [hu]
        simp [u]
    _ = ∑ j ∈ Finset.range (k + 1), t ^ (2 * j) * (t ^ k)⁻¹ := Finset.sum_mul _ _ _
    _ = ∑ j ∈ Finset.range (k + 1), t ^ (2 * (j : ℤ) - k) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← zpow_natCast t (2 * j), ← zpow_natCast t k, ← zpow_neg, ← zpow_add₀ ht,
          Nat.cast_mul, Nat.cast_ofNat, sub_eq_add_neg]

/-- Shift-involution symmetry:
`(chebyshevSecondShift R k).comp (-X - 4) = (-1 : R) ^ k • chebyshevSecondShift R k`. -/
theorem chebyshevSecondShift_comp_neg_X_sub_four (k : ℕ) :
    (chebyshevSecondShift R k).comp (-X - 4) = (-1 : R) ^ k • chebyshevSecondShift R k := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one =>
    simp only [chebyshevSecondShift_one, add_comp, X_comp, ofNat_comp, pow_one, smul_eq_C_mul,
      C_neg, C_1]
    ring
  | more k ih1 ih2 =>
    rw [chebyshevSecondShift_add_two, sub_comp, mul_comp, add_comp, X_comp, ofNat_comp,
      ih1, ih2]
    simp only [smul_eq_C_mul, C_pow, C_neg, C_1]
    have hp1 : (-1 : R[X]) ^ (k + 1) = (-1 : R[X]) ^ k * (-1) := pow_succ _ _
    have hp2 : (-1 : R[X]) ^ (k + 2) = (-1 : R[X]) ^ k := by
      rw [pow_add, neg_one_sq, mul_one]
    rw [hp1, hp2]
    ring

/-- Pointwise evaluation under `x ↦ -x - 4`:
`(chebyshevSecondShift R k).eval (-x - 4) = (-1 : R) ^ k * (chebyshevSecondShift R k).eval x`. -/
theorem eval_chebyshevSecondShift_neg_sub_four (k : ℕ) (x : R) :
    (chebyshevSecondShift R k).eval (-x - 4) =
      (-1 : R) ^ k * (chebyshevSecondShift R k).eval x := by
  have h := congrArg (·.eval x) (chebyshevSecondShift_comp_neg_X_sub_four (R := R) k)
  simpa [eval_comp, eval_sub, eval_neg, eval_X, eval_ofNat, smul_eq_C_mul] using h

/-- Evaluation at `-4`: `(chebyshevSecondShift R k).eval (-4) = (-1 : R) ^ k * ((k : R) + 1)`. -/
@[simp]
theorem eval_chebyshevSecondShift_neg_four (k : ℕ) :
    (chebyshevSecondShift R k).eval (-4) = (-1 : R) ^ k * ((k : R) + 1) := by
  have h := eval_chebyshevSecondShift_neg_sub_four (R := R) k 0
  simpa using h

/-- Evaluation at `-2`: `(-1) ^ (k / 2)` for even `k` and `0` for odd `k`. -/
theorem eval_chebyshevSecondShift_neg_two (k : ℕ) :
    (chebyshevSecondShift R k).eval (-2) = if Even k then (-1 : R) ^ (k / 2) else 0 := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more k ih1 _ =>
    have hrec := congrArg (·.eval (-2)) (chebyshevSecondShift_add_two R k)
    simp only [eval_sub, eval_mul, eval_add, eval_X, eval_ofNat, neg_add_cancel, zero_mul,
      zero_sub] at hrec
    rw [hrec, ih1]
    have hev : Even (k + 2) ↔ Even k := by
      constructor <;> intro ⟨m, hm⟩
      · exact ⟨m - 1, by omega⟩
      · exact ⟨m + 1, by omega⟩
    by_cases hk : Even k
    · have hk2 : Even (k + 2) := hev.mpr hk
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hk2 h),
        show (k + 2) / 2 = k / 2 + 1 by omega, pow_succ]
      ring
    · have hk2 : ¬ Even (k + 2) := fun h ↦ hk (hev.mp h)
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hk2), neg_zero]

end LaurentAndInvolution

section TrigonometricAndRoots

/-- Multiplicative trigonometric identity for `chebyshevSecondShift ℝ k`:
`(chebyshevSecondShift ℝ k).eval (-4 * Real.sin (θ / 2) ^ 2) * Real.sin θ =
  Real.sin (((k : ℝ) + 1) * θ)`. -/
theorem eval_chebyshevSecondShift_neg_four_mul_sin_sq_half_mul (k : ℕ) (θ : ℝ) :
    (chebyshevSecondShift ℝ k).eval (-4 * Real.sin (θ / 2) ^ 2) * Real.sin θ =
      Real.sin (((k : ℝ) + 1) * θ) := by
  have harg : -4 * Real.sin (θ / 2) ^ 2 + 2 = 2 * Real.cos θ := by
    have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
      have h1 : Real.cos (2 * (θ / 2)) = 2 * Real.cos (θ / 2) ^ 2 - 1 := by
        simpa [pow_two] using Real.cos_two_mul (θ / 2)
      have h2 := Real.sin_sq_add_cos_sq (θ / 2)
      have h3 : 2 * (θ / 2) = θ := by ring
      rw [h3] at h1
      linarith
    linarith
  rw [chebyshevSecondShift_eq_S_comp, eval_comp, eval_add, eval_X, eval_ofNat, harg]
  simp

/-- Trigonometric evaluation at `-4 * sin^2 (θ / 2)`: for `Real.sin θ ≠ 0`,
`(chebyshevSecondShift ℝ k).eval (-4 * Real.sin (θ / 2) ^ 2)` equals
`Real.sin (((k : ℝ) + 1) * θ) / Real.sin θ`. -/
theorem eval_chebyshevSecondShift_neg_four_mul_sin_sq_half (k : ℕ) {θ : ℝ}
    (hθ : Real.sin θ ≠ 0) :
    (chebyshevSecondShift ℝ k).eval (-4 * Real.sin (θ / 2) ^ 2) =
      Real.sin (((k : ℝ) + 1) * θ) / Real.sin θ :=
  eq_div_of_mul_eq hθ (eval_chebyshevSecondShift_neg_four_mul_sin_sq_half_mul k θ)

/-- Real roots of `chebyshevSecondShift ℝ k`: for `1 ≤ j ≤ k`,
`-4 * Real.sin (j * Real.pi / (2 * (k + 1))) ^ 2` is a root of `chebyshevSecondShift ℝ k`. -/
theorem isRoot_chebyshevSecondShift {k j : ℕ} (hj₁ : 1 ≤ j) (hj₂ : j ≤ k) :
    (chebyshevSecondShift ℝ k).IsRoot
      (-4 * Real.sin ((j : ℝ) * Real.pi / (2 * ((k : ℝ) + 1))) ^ 2) := by
  let θ : ℝ := (j : ℝ) * Real.pi / ((k : ℝ) + 1)
  have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hjpos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
  have hjlt : (j : ℝ) < (k : ℝ) + 1 := by exact_mod_cast (by omega : j < k + 1)
  have hθ0 : 0 < θ := div_pos (mul_pos hjpos Real.pi_pos) hkpos
  have hθpi : θ < Real.pi := by
    have hdiv : (j : ℝ) / ((k : ℝ) + 1) < 1 := (div_lt_one hkpos).mpr hjlt
    calc θ = ((j : ℝ) / ((k : ℝ) + 1)) * Real.pi := by simp only [θ]; ring
      _ < 1 * Real.pi := mul_lt_mul_of_pos_right hdiv Real.pi_pos
      _ = Real.pi := one_mul _
  have hsin_ne : Real.sin θ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hθ0 hθpi).ne'
  have hhalf : θ / 2 = (j : ℝ) * Real.pi / (2 * ((k : ℝ) + 1)) := by
    simp only [θ]
    field_simp
  rw [IsRoot.def, ← hhalf, eval_chebyshevSecondShift_neg_four_mul_sin_sq_half k hsin_ne]
  have hmul : ((k : ℝ) + 1) * θ = (j : ℝ) * Real.pi := by
    simp only [θ]
    field_simp [hkpos.ne']
  rw [hmul, Real.sin_nat_mul_pi, zero_div]

private lemma chebyshevSecondShift_root_strictAnti (k : ℕ) :
    ∀ ⦃i j : ℕ⦄, 1 ≤ i → i < j → j ≤ k →
      -4 * Real.sin ((j : ℝ) * Real.pi / (2 * ((k : ℝ) + 1))) ^ 2 <
        -4 * Real.sin ((i : ℝ) * Real.pi / (2 * ((k : ℝ) + 1))) ^ 2 := by
  intro i j hi hij hj
  let φ : ℕ → ℝ := fun m ↦ (m : ℝ) * Real.pi / (2 * ((k : ℝ) + 1))
  have hkpos : (0 : ℝ) < 2 * ((k : ℝ) + 1) := by positivity
  have hφ_lt : φ i < φ j := by
    refine div_lt_div_of_pos_right ?_ hkpos
    exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hij) Real.pi_pos
  have hφi_mem : φ i ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    have hi0 : 0 ≤ φ i := by positivity
    have hil : φ i ≤ Real.pi / 2 := by
      have hle : (i : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast (by omega : i ≤ k + 1)
      calc φ i = ((i : ℝ) / ((k : ℝ) + 1)) * (Real.pi / 2) := by
            simp only [φ]
            field_simp
        _ ≤ 1 * (Real.pi / 2) :=
          mul_le_mul_of_nonneg_right ((div_le_one (by positivity)).mpr hle) (by positivity)
        _ = Real.pi / 2 := one_mul _
    exact ⟨le_trans (by linarith [Real.pi_pos]) hi0, hil⟩
  have hφj_mem : φ j ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    have hj0 : 0 ≤ φ j := by positivity
    have hjl : φ j ≤ Real.pi / 2 := by
      have hle : (j : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast (by omega : j ≤ k + 1)
      calc φ j = ((j : ℝ) / ((k : ℝ) + 1)) * (Real.pi / 2) := by
            simp only [φ]
            field_simp
        _ ≤ 1 * (Real.pi / 2) :=
          mul_le_mul_of_nonneg_right ((div_le_one (by positivity)).mpr hle) (by positivity)
        _ = Real.pi / 2 := one_mul _
    exact ⟨le_trans (by linarith [Real.pi_pos]) hj0, hjl⟩
  have hsin_lt : Real.sin (φ i) < Real.sin (φ j) :=
    Real.strictMonoOn_sin hφi_mem hφj_mem hφ_lt
  have hsin_pos : 0 < Real.sin (φ i) := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · have hipos : (0 : ℝ) < i := Nat.cast_pos.mpr (by omega)
      positivity
    · have hil : φ i ≤ Real.pi / 2 := hφi_mem.2
      linarith [Real.pi_pos]
  have hsq_lt : Real.sin (φ i) ^ 2 < Real.sin (φ j) ^ 2 := by nlinarith
  linarith

/-- Complete real linear-factor decomposition of `chebyshevSecondShift ℝ k`:
`Q_k(T) = ∏ j ∈ Finset.Icc 1 k, (T + 4 * sin^2 (j * π / (2 * (k + 1))))`. -/
theorem chebyshevSecondShift_eq_prod_roots (k : ℕ) :
    chebyshevSecondShift ℝ k =
      ∏ j ∈ Finset.Icc 1 k,
        (X + C (4 * Real.sin ((j : ℝ) * Real.pi / (2 * ((k : ℝ) + 1))) ^ 2)) := by
  let r : ℕ → ℝ := fun j ↦ -4 * Real.sin ((j : ℝ) * Real.pi / (2 * ((k : ℝ) + 1))) ^ 2
  have hfac : ∀ j : ℕ,
      (X + C (4 * Real.sin ((j : ℝ) * Real.pi / (2 * ((k : ℝ) + 1))) ^ 2) : ℝ[X]) =
        X - C (r j) := by
    intro j
    simp [r, sub_neg_eq_add]
  simp_rw [hfac]
  set P : ℝ[X] := ∏ j ∈ Finset.Icc 1 k, (X - C (r j))
  have hmonP : P.Monic := monic_prod_of_monic _ _ fun j _ ↦ monic_X_sub_C (r j)
  have hdegP : P.natDegree = k := by
    rw [natDegree_prod_of_monic _ _ fun j _ ↦ monic_X_sub_C (r j)]
    simp [Nat.card_Icc]
  have hdvd : P ∣ chebyshevSecondShift ℝ k := by
    refine Finset.prod_dvd_of_coprime (fun i hi j hj hij ↦ ?_) (fun j hj ↦ ?_)
    · rw [Finset.coe_Icc, Set.mem_Icc] at hi hj
      have hne : r i ≠ r j := by
        rcases lt_or_gt_of_ne hij with hlt | hlt
        · exact (chebyshevSecondShift_root_strictAnti k hi.1 hlt hj.2).ne'
        · exact (chebyshevSecondShift_root_strictAnti k hj.1 hlt hi.2).ne
      exact pairwise_coprime_X_sub_C Function.injective_id hne
    · rw [Finset.mem_Icc] at hj
      exact dvd_iff_isRoot.mpr (isRoot_chebyshevSecondShift hj.1 hj.2)
  exact eq_of_monic_of_dvd_of_natDegree_le hmonP (monic_chebyshevSecondShift k) hdvd
    (by rw [hdegP, natDegree_chebyshevSecondShift])

end TrigonometricAndRoots

section Witnesses

/-- Base root witness: `-2` is a root of `chebyshevSecondShift R 1` over any
commutative ring `R`. -/
theorem isRoot_chebyshevSecondShift_one_neg_two (R : Type*) [CommRing R] :
    (chebyshevSecondShift R 1).IsRoot (-2) := by
  simp [IsRoot.def]

/-- Root witness: `-1` is a root of `chebyshevSecondShift R 2` over any
commutative ring `R`. -/
theorem isRoot_chebyshevSecondShift_two_neg_one (R : Type*) [CommRing R] :
    (chebyshevSecondShift R 2).IsRoot (-1) := by
  rw [IsRoot.def, chebyshevSecondShift_two]
  simp only [eval_add, eval_pow, eval_X, eval_mul, eval_ofNat]
  ring

/-- Sharpness witness: `-1` is not a root of `chebyshevSecondShift ℤ 3`. -/
theorem chebyshevSecondShift_three_neg_one_ne_zero :
    (chebyshevSecondShift ℤ 3).eval (-1) ≠ 0 := by
  rw [chebyshevSecondShift_three]
  norm_num

end Witnesses

end Polynomial
