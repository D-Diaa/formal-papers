module

public import PaperLib.Analysis.SpecialFunctions.Racah

/-!
# Continuous Hahn Polynomials

This module defines the continuous Hahn polynomials `Polynomial.continuousHahnPoly a b c d n`
in `ℂ[X]` via their pole-free polynomial expansion valid for all complex parameters
`a b c d : ℂ`:
$$p_n(X; a, b, c, d) = \frac{i^n}{n!} \sum_{k=0}^n \binom{n}{k} (-1)^k
  (n + a + b + c + d - 1)_k (a + c + k)_{n - k} (a + d + k)_{n - k} (a + i X)_k,$$
establishes their low-degree formulas, parameter symmetry in `(c, d)`, exact degree and leading
coefficient under nonvanishing top Pochhammer factor, normalization at `x = i a`, and the
Koekoek–Lesky–Swarttouw terminating and full `₃F₂(1)` hypergeometric representations via
`Hypergeometric.terminatingGeneralized` and `Hypergeometric.generalized` whenever `(a + c)_n ≠ 0`
and `(a + d)_n ≠ 0`.

## Main declarations

* `Polynomial.continuousHahnPoly`, `Polynomial.continuousHahnPoly_def`,
  `Polynomial.continuousHahnPoly_zero`, `Polynomial.continuousHahnPoly_one`,
  `Polynomial.continuousHahnPoly_swap_cd`, `Polynomial.eval_continuousHahnPoly`,
  `Polynomial.eval_continuousHahnPoly_I_mul`: definition, low-degree evaluations, `(c, d)`
  symmetry, and point evaluations.
* `Polynomial.degree_continuousHahnPoly_le`, `Polynomial.natDegree_continuousHahnPoly_le`,
  `Polynomial.coeff_continuousHahnPoly_self`, `Polynomial.degree_continuousHahnPoly`,
  `Polynomial.natDegree_continuousHahnPoly`, `Polynomial.leadingCoeff_continuousHahnPoly`:
  degree bounds, top-degree coefficient, and exact degree / leading coefficient formulas.
* `Polynomial.eval_continuousHahnPoly_eq_terminatingGeneralized`,
  `Polynomial.eval_continuousHahnPoly_eq_generalized`: terminating and full `₃F₂(1)`
  hypergeometric representations under `(a + c)_n ≠ 0` and `(a + d)_n ≠ 0`.
* `Polynomial.continuousHahnPoly_witness_one`, `Polynomial.continuousHahnPoly_witness_two`:
  concrete non-vacuity witnesses at degrees `1` and `2`.
-/

@[expose] public section

open Finset
open scoped Nat

namespace Polynomial

/-! ### Private Pochhammer Helpers -/

private lemma ascPochhammer_eval_neg_natCast {R : Type*} [CommRing R] (n k : ℕ) :
    (ascPochhammer R k).eval (-(n : R)) = (-1 : R) ^ k * (k ! : R) * (n.choose k : R) := by
  rw [ascPochhammer_eval_neg_eq_descPochhammer, descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, mul_assoc]

private lemma ascPochhammer_eval_add_split {R : Type*} [CommSemiring R] (w : R) {k n : ℕ}
    (hk : k ≤ n) :
    (ascPochhammer R k).eval w * (ascPochhammer R (n - k)).eval (w + (k : R)) =
      (ascPochhammer R n).eval w := by
  have h := congrArg (eval w) (ascPochhammer_mul R k (n - k))
  rw [Nat.add_sub_of_le hk, eval_mul, eval_comp, eval_add, eval_X, eval_natCast] at h
  exact h

private lemma natDegree_C_add_C_I_mul_X (a : ℂ) :
    (C a + C Complex.I * X).natDegree = 1 := by
  rw [add_comm, natDegree_add_C, natDegree_C_mul_X Complex.I Complex.I_ne_zero]

private lemma leadingCoeff_C_add_C_I_mul_X (a : ℂ) :
    (C a + C Complex.I * X).leadingCoeff = Complex.I := by
  rw [leadingCoeff, natDegree_C_add_C_I_mul_X, coeff_add, coeff_C,
    ite_eq_right Nat.one_ne_zero, zero_add, coeff_C_mul, coeff_X_one, mul_one]

private lemma natDegree_ascPochhammer_comp_I_mul_X (a : ℂ) (k : ℕ) :
    ((ascPochhammer ℂ k).comp (C a + C Complex.I * X)).natDegree = k := by
  rw [natDegree_comp, ascPochhammer_natDegree, natDegree_C_add_C_I_mul_X, mul_one]

private lemma leadingCoeff_ascPochhammer_comp_I_mul_X (a : ℂ) (k : ℕ) :
    ((ascPochhammer ℂ k).comp (C a + C Complex.I * X)).leadingCoeff = Complex.I ^ k := by
  have hdeg : (C a + C Complex.I * X).natDegree ≠ 0 := by
    rw [natDegree_C_add_C_I_mul_X]; exact Nat.one_ne_zero
  rw [leadingCoeff_comp hdeg, (monic_ascPochhammer ℂ k).leadingCoeff, one_mul,
    leadingCoeff_C_add_C_I_mul_X, ascPochhammer_natDegree]

private lemma degree_ascPochhammer_comp_I_mul_X (a : ℂ) (k : ℕ) :
    ((ascPochhammer ℂ k).comp (C a + C Complex.I * X)).degree = k := by
  have hne : (ascPochhammer ℂ k).comp (C a + C Complex.I * X) ≠ 0 := by
    intro h0
    have hlc := leadingCoeff_ascPochhammer_comp_I_mul_X a k
    rw [h0, leadingCoeff_zero] at hlc
    exact pow_ne_zero k Complex.I_ne_zero hlc.symm
  rw [degree_eq_natDegree hne, natDegree_ascPochhammer_comp_I_mul_X]

/-! ### Section 1: Definition, Low Degrees, Symmetry, and Evaluations -/

/-- The `n`-th continuous Hahn polynomial $p_n(X; a, b, c, d) \in \mathbb{C}[X]$ defined in
pole-free polynomial form for all complex parameters `a b c d : ℂ`. -/
noncomputable def continuousHahnPoly (a b c d : ℂ) (n : ℕ) : ℂ[X] :=
  C (Complex.I ^ n / (n ! : ℂ)) *
    ∑ k ∈ range (n + 1),
      C ((n.choose k : ℂ) * (-1 : ℂ) ^ k *
          (ascPochhammer ℂ k).eval ((n : ℂ) + a + b + c + d - 1) *
          (ascPochhammer ℂ (n - k)).eval (a + c + (k : ℂ)) *
          (ascPochhammer ℂ (n - k)).eval (a + d + (k : ℂ))) *
        (ascPochhammer ℂ k).comp (C a + C Complex.I * X)

/-- Definitional expansion of `Polynomial.continuousHahnPoly`. -/
theorem continuousHahnPoly_def (a b c d : ℂ) (n : ℕ) :
    continuousHahnPoly a b c d n =
      C (Complex.I ^ n / (n ! : ℂ)) *
        ∑ k ∈ range (n + 1),
          C ((n.choose k : ℂ) * (-1 : ℂ) ^ k *
              (ascPochhammer ℂ k).eval ((n : ℂ) + a + b + c + d - 1) *
              (ascPochhammer ℂ (n - k)).eval (a + c + (k : ℂ)) *
              (ascPochhammer ℂ (n - k)).eval (a + d + (k : ℂ))) *
            (ascPochhammer ℂ k).comp (C a + C Complex.I * X) :=
  rfl

/-- The degree-`0` continuous Hahn polynomial is `1`. -/
@[simp, grind =]
theorem continuousHahnPoly_zero (a b c d : ℂ) : continuousHahnPoly a b c d 0 = 1 := by
  rw [continuousHahnPoly_def, range_one, sum_singleton]
  simp

/-- The degree-`1` continuous Hahn polynomial is `i (c d - a b) + (a + b + c + d) X`. -/
theorem continuousHahnPoly_one (a b c d : ℂ) :
    continuousHahnPoly a b c d 1 = C (Complex.I * (c * d - a * b)) + C (a + b + c + d) * X := by
  rw [continuousHahnPoly_def, sum_range_succ, sum_range_one]
  simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, Nat.cast_zero, Nat.sub_zero,
    Nat.sub_self, pow_zero, pow_one, Nat.factorial_one, div_one, ascPochhammer_zero,
    ascPochhammer_one, eval_one, eval_X, one_comp, X_comp, add_zero, mul_one, one_mul]
  have hI2 : C Complex.I * C Complex.I = (-1 : ℂ[X]) := by
    rw [← map_mul, Complex.I_mul_I, map_neg, map_one]
  simp only [map_mul, map_sub, map_add, map_neg, map_one]
  linear_combination -(C a + C b + C c + C d) * X * hI2

/-- Symmetry of `continuousHahnPoly` under swapping the parameters `c` and `d`. -/
theorem continuousHahnPoly_swap_cd (a b c d : ℂ) (n : ℕ) :
    continuousHahnPoly a b c d n = continuousHahnPoly a b d c n := by
  rw [continuousHahnPoly_def, continuousHahnPoly_def]
  congr 1
  refine sum_congr rfl fun k _ ↦ ?_
  have hsum : (n : ℂ) + a + b + c + d - 1 = (n : ℂ) + a + b + d + c - 1 := by ring
  rw [hsum]
  congr 1
  apply congrArg C
  ring

/-- Pointwise evaluation formula for `continuousHahnPoly a b c d n`. -/
theorem eval_continuousHahnPoly (a b c d x : ℂ) (n : ℕ) :
    (continuousHahnPoly a b c d n).eval x =
      (Complex.I ^ n / (n ! : ℂ)) *
        ∑ k ∈ range (n + 1),
          (n.choose k : ℂ) * (-1 : ℂ) ^ k *
            (ascPochhammer ℂ k).eval ((n : ℂ) + a + b + c + d - 1) *
            (ascPochhammer ℂ (n - k)).eval (a + c + (k : ℂ)) *
            (ascPochhammer ℂ (n - k)).eval (a + d + (k : ℂ)) *
            (ascPochhammer ℂ k).eval (a + Complex.I * x) := by
  rw [continuousHahnPoly_def, eval_mul, eval_C]
  congr 1
  rw [← coe_evalRingHom, map_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [coe_evalRingHom, eval_mul, eval_C, eval_comp, eval_add, eval_mul, eval_C, eval_C, eval_X]

/-- Normalization value at `x = i * a`:
`p_n(i a; a, b, c, d) = i^n (a + c)_n (a + d)_n / n!`. -/
theorem eval_continuousHahnPoly_I_mul (a b c d : ℂ) (n : ℕ) :
    (continuousHahnPoly a b c d n).eval (Complex.I * a) =
      Complex.I ^ n * (ascPochhammer ℂ n).eval (a + c) *
        (ascPochhammer ℂ n).eval (a + d) / (n ! : ℂ) := by
  have harg : a + Complex.I * (Complex.I * a) = 0 := by
    rw [← mul_assoc, Complex.I_mul_I]; ring
  rw [eval_continuousHahnPoly, harg, sum_eq_single 0]
  · simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, ascPochhammer_zero, eval_one,
      Nat.sub_zero, Nat.cast_zero, add_zero, mul_one, one_mul]
    ring
  · intro k _ hk
    rw [ascPochhammer_ne_zero_eval_zero ℂ hk, mul_zero]
  · simp

/-! ### Section 2: Degree Bounds and Leading Coefficient -/

/-- The degree of `continuousHahnPoly a b c d n` is at most `n`. -/
theorem degree_continuousHahnPoly_le (a b c d : ℂ) (n : ℕ) :
    (continuousHahnPoly a b c d n).degree ≤ n := by
  rw [continuousHahnPoly_def]
  have hsum :
      (∑ k ∈ range (n + 1),
        C ((n.choose k : ℂ) * (-1 : ℂ) ^ k *
            (ascPochhammer ℂ k).eval ((n : ℂ) + a + b + c + d - 1) *
            (ascPochhammer ℂ (n - k)).eval (a + c + (k : ℂ)) *
            (ascPochhammer ℂ (n - k)).eval (a + d + (k : ℂ))) *
          (ascPochhammer ℂ k).comp (C a + C Complex.I * X)).degree ≤ (n : WithBot ℕ) := by
    refine (degree_sum_le (range (n + 1)) _).trans (Finset.sup_le fun k hk ↦ ?_)
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    refine (degree_mul_le _ _).trans ?_
    rw [degree_ascPochhammer_comp_I_mul_X]
    exact (add_le_add degree_C_le le_rfl).trans (by simpa using WithBot.coe_le_coe.mpr hkn)
  exact (degree_mul_le _ _).trans ((add_le_add degree_C_le hsum).trans (by simp))

/-- The `natDegree` of `continuousHahnPoly a b c d n` is at most `n`. -/
theorem natDegree_continuousHahnPoly_le (a b c d : ℂ) (n : ℕ) :
    (continuousHahnPoly a b c d n).natDegree ≤ n :=
  natDegree_le_iff_degree_le.mpr (degree_continuousHahnPoly_le a b c d n)

/-- The `X ^ n`-coefficient of `continuousHahnPoly a b c d n` is
`(n + a + b + c + d - 1)_n / n!`. -/
theorem coeff_continuousHahnPoly_self (a b c d : ℂ) (n : ℕ) :
    (continuousHahnPoly a b c d n).coeff n =
      (ascPochhammer ℂ n).eval ((n : ℂ) + a + b + c + d - 1) / (n ! : ℂ) := by
  rw [continuousHahnPoly_def, coeff_C_mul, finsetSum_coeff, sum_eq_single n]
  · simp only [coeff_C_mul, Nat.choose_self, Nat.cast_one, Nat.sub_self, ascPochhammer_zero,
      eval_one, mul_one, one_mul]
    have hcoeff : ((ascPochhammer ℂ n).comp (C a + C Complex.I * X)).coeff n = Complex.I ^ n := by
      have hlc := leadingCoeff_ascPochhammer_comp_I_mul_X a n
      rw [leadingCoeff, natDegree_ascPochhammer_comp_I_mul_X] at hlc
      exact hlc
    rw [hcoeff]
    have hI : Complex.I ^ n * ((-1 : ℂ) ^ n * Complex.I ^ n) = 1 := by
      calc Complex.I ^ n * ((-1 : ℂ) ^ n * Complex.I ^ n)
          = (Complex.I * Complex.I * (-1 : ℂ)) ^ n := by ring
        _ = 1 ^ n := by rw [Complex.I_mul_I]; ring
        _ = 1 := one_pow n
    rw [div_mul_eq_mul_div]
    congr 1
    linear_combination (ascPochhammer ℂ n).eval ((n : ℂ) + a + b + c + d - 1) * hI
  · intro k hk hkn
    have hlt : k < n := lt_of_le_of_ne (Nat.lt_succ_iff.mp (mem_range.mp hk)) hkn
    rw [coeff_C_mul, coeff_eq_zero_of_natDegree_lt
      (by rwa [natDegree_ascPochhammer_comp_I_mul_X]), mul_zero]
  · simp

/-- When `(n + a + b + c + d - 1)_n ≠ 0`, `continuousHahnPoly a b c d n` has exact degree `n`. -/
theorem degree_continuousHahnPoly (a b c d : ℂ) (n : ℕ)
    (h : (ascPochhammer ℂ n).eval ((n : ℂ) + a + b + c + d - 1) ≠ 0) :
    (continuousHahnPoly a b c d n).degree = n := by
  refine le_antisymm (degree_continuousHahnPoly_le a b c d n) (le_degree_of_ne_zero ?_)
  rw [coeff_continuousHahnPoly_self]
  exact div_ne_zero h (Nat.cast_ne_zero.mpr n.factorial_ne_zero)

/-- When `(n + a + b + c + d - 1)_n ≠ 0`, `continuousHahnPoly a b c d n` has exact `natDegree`
equal to `n`. -/
theorem natDegree_continuousHahnPoly (a b c d : ℂ) (n : ℕ)
    (h : (ascPochhammer ℂ n).eval ((n : ℂ) + a + b + c + d - 1) ≠ 0) :
    (continuousHahnPoly a b c d n).natDegree = n :=
  natDegree_eq_of_degree_eq_some (degree_continuousHahnPoly a b c d n h)

/-- When `(n + a + b + c + d - 1)_n ≠ 0`, the leading coefficient of
`continuousHahnPoly a b c d n` is `(n + a + b + c + d - 1)_n / n!`. -/
theorem leadingCoeff_continuousHahnPoly (a b c d : ℂ) (n : ℕ)
    (h : (ascPochhammer ℂ n).eval ((n : ℂ) + a + b + c + d - 1) ≠ 0) :
    (continuousHahnPoly a b c d n).leadingCoeff =
      (ascPochhammer ℂ n).eval ((n : ℂ) + a + b + c + d - 1) / (n ! : ℂ) := by
  rw [leadingCoeff, natDegree_continuousHahnPoly a b c d n h, coeff_continuousHahnPoly_self]

/-! ### Section 3: Hypergeometric `₃F₂(1)` Representations -/

/-- Koekoek–Lesky–Swarttouw terminating `₃F₂(1)` representation of `continuousHahnPoly`:
whenever `(a + c)_n ≠ 0` and `(a + d)_n ≠ 0`, `p_n(x; a, b, c, d)` equals
`i^n * ((a + c)_n * (a + d)_n / n!) * ₃F₂(-n, n + a + b + c + d - 1, a + i x; a + c, a + d; 1)`.
-/
theorem eval_continuousHahnPoly_eq_terminatingGeneralized (a b c d x : ℂ) (n : ℕ)
    (hac : (ascPochhammer ℂ n).eval (a + c) ≠ 0)
    (had : (ascPochhammer ℂ n).eval (a + d) ≠ 0) :
    (continuousHahnPoly a b c d n).eval x =
      Complex.I ^ n *
          ((ascPochhammer ℂ n).eval (a + c) * (ascPochhammer ℂ n).eval (a + d) /
            (n.factorial : ℂ)) *
        Hypergeometric.terminatingGeneralized n
          ![-(n : ℂ), (n : ℂ) + a + b + c + d - 1, a + Complex.I * x] ![a + c, a + d] 1 := by
  rw [eval_continuousHahnPoly, Hypergeometric.terminatingGeneralized_def, mul_sum, mul_sum]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have hsplit_c := ascPochhammer_eval_add_split (a + c) hkn
  have hsplit_d := ascPochhammer_eval_add_split (a + d) hkn
  have hck : (ascPochhammer ℂ k).eval (a + c) ≠ 0 :=
    left_ne_zero_of_mul (hsplit_c.symm ▸ hac)
  have hdk : (ascPochhammer ℂ k).eval (a + d) ≠ 0 :=
    left_ne_zero_of_mul (hsplit_d.symm ▸ had)
  have hkf : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hnf : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  rw [Hypergeometric.generalizedCoeff_def, Fin.prod_univ_three, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, one_pow, mul_one]
  rw [ascPochhammer_eval_neg_natCast, ← hsplit_c, ← hsplit_d]
  field_simp [hck, hdk, hkf, hnf]

/-- Full `Hypergeometric.generalized` `₃F₂(1)` representation of `continuousHahnPoly` whenever
`(a + c)_n ≠ 0` and `(a + d)_n ≠ 0`. -/
theorem eval_continuousHahnPoly_eq_generalized (a b c d x : ℂ) (n : ℕ)
    (hac : (ascPochhammer ℂ n).eval (a + c) ≠ 0)
    (had : (ascPochhammer ℂ n).eval (a + d) ≠ 0) :
    (continuousHahnPoly a b c d n).eval x =
      Complex.I ^ n *
          ((ascPochhammer ℂ n).eval (a + c) * (ascPochhammer ℂ n).eval (a + d) /
            (n.factorial : ℂ)) *
        Hypergeometric.generalized
          ![-(n : ℂ), (n : ℂ) + a + b + c + d - 1, a + Complex.I * x] ![a + c, a + d] 1 := by
  rw [eval_continuousHahnPoly_eq_terminatingGeneralized a b c d x n hac had,
    Hypergeometric.terminatingGeneralized_eq_generalized (i₀ := 0) (ha := rfl)]

/-! ### Section 4: Non-Vacuity Witnesses -/

/-- Concrete degree-`1` non-vacuity witness: `p_1(X; 1, 1, 1, 1) = 4 X` has `natDegree` `1` and
satisfies the nonvanishing denominator conditions for the `₃F₂(1)` bridge. -/
theorem continuousHahnPoly_witness_one :
    continuousHahnPoly 1 1 1 1 1 = C 4 * X ∧
      (continuousHahnPoly 1 1 1 1 1).natDegree = 1 ∧
      (ascPochhammer ℂ 1).eval (1 + 1) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [continuousHahnPoly_one]
    norm_num
  · refine natDegree_continuousHahnPoly 1 1 1 1 1 ?_
    simp only [ascPochhammer_one, eval_X, Nat.cast_one]
    norm_num
  · simp only [ascPochhammer_one, eval_X]
    norm_num

/-- Concrete degree-`2` non-vacuity witness: `p_2(X; 1, 1, 1, 1) = -3 + 15 X^2` has `natDegree`
`2` and satisfies `(2)_2 ≠ 0` for the `₃F₂(1)` hypergeometric bridge. -/
theorem continuousHahnPoly_witness_two :
    continuousHahnPoly 1 1 1 1 2 = C (-3) + C 15 * X ^ 2 ∧
      (continuousHahnPoly 1 1 1 1 2).natDegree = 2 ∧
      (ascPochhammer ℂ 2).eval (1 + 1) ≠ 0 := by
  have hp2 : continuousHahnPoly 1 1 1 1 2 = C (-3) + C 15 * X ^ 2 := by
    rw [continuousHahnPoly_def, sum_range_succ, sum_range_succ, sum_range_one]
    have hpoch2 : ∀ w : ℂ, (ascPochhammer ℂ 2).eval w = w * (w + 1) := fun w ↦ by
      rw [ascPochhammer_succ_eval, ascPochhammer_one, eval_X, Nat.cast_one]
    have hcomp2 : (ascPochhammer ℂ 2).comp (C 1 + C Complex.I * X) =
        (C 1 + C Complex.I * X) * (C 2 + C Complex.I * X) := by
      rw [ascPochhammer_succ_right, ascPochhammer_one, mul_comp, add_comp, X_comp,
        Nat.cast_one, one_comp]
      congr 1
      rw [show (1 : ℂ[X]) = C 1 from map_one C, show (2 : ℂ) = 1 + 1 by norm_num, map_add]
      ring
    have hI2 : C Complex.I * C Complex.I = (-1 : ℂ[X]) := by
      rw [← map_mul, Complex.I_mul_I, map_neg, map_one]
    simp only [hcomp2, hpoch2, ascPochhammer_zero, ascPochhammer_one, eval_one, eval_X,
      one_comp, X_comp, Nat.choose_zero_right, Nat.choose_self, Nat.sub_zero, Nat.sub_self,
      Nat.factorial_two, pow_zero, pow_one, mul_one, one_mul, Nat.cast_zero, Nat.cast_one,
      Nat.cast_ofNat]
    have hch : ((2 : ℕ).choose 1 : ℂ) = 2 := by norm_num
    have hsub : 2 - 1 = 1 := rfl
    rw [hch, hsub, ascPochhammer_one, eval_X, Complex.I_sq]
    norm_num
    simp only [C_ofNat]
    have hhalf : C (1 / 2 : ℂ) * 2 = (1 : ℂ[X]) := by
      rw [show (2 : ℂ[X]) = C 2 from (map_ofNat C 2).symm, ← map_mul]
      norm_num
    linear_combination (-30 * C (1 / 2 : ℂ) * X ^ 2) * hI2 + (-3 + 15 * X ^ 2) * hhalf
  refine ⟨hp2, ?_, ?_⟩
  · refine natDegree_continuousHahnPoly 1 1 1 1 2 ?_
    rw [ascPochhammer_succ_eval, ascPochhammer_one, eval_X]
    norm_num
  · rw [ascPochhammer_succ_eval, ascPochhammer_one, eval_X]
    norm_num

end Polynomial
