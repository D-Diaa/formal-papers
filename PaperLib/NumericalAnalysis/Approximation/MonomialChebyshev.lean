module

public import PaperLib.NumericalAnalysis.Approximation.Equioscillation.Alternation
public import Mathlib.Analysis.Complex.Exponential

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Chebyshev Expansion and Uniform Approximation of Monomials

This module establishes the exact expansion of real monomials `X ^ m` in the first-kind Chebyshev
polynomial basis `Polynomial.Chebyshev.T`, defines the degree-`d` truncated Chebyshev approximant,
derives exponential uniform approximation bounds on `[-1, 1]` and `[-ρ, ρ]` via an elementary
Chernoff--Hoeffding bound for symmetric binomial tails, proves the sharp `1 / 2` elementary bound
and the `d = 0` odd-degree obstruction, transfers both best uniform errors and best approximants
across `[-1, 1] ↔ [-ρ, ρ]`, recovers the exact `d = m - 1` error from monic Chebyshev minimax
optimality, and provides a concrete sharpness witness at `(m, d) = (6, 5)` showing that the factor
of `2` in the exponent denominator `2 * m` is essential.

## Main declarations

* `Polynomial.X_pow_eq_chebyshevSum`: exact binomial--Chebyshev expansion
  `X ^ m = 2⁻¹ ^ m * ∑ j ∈ Finset.range (m + 1), m.choose j * T_{|m - 2j|}`.
* `Polynomial.monomialChebyshevTrunc`: degree-`d` truncated Chebyshev approximant of `X ^ m`,
  together with `Polynomial.monomialChebyshevTrunc_def`,
  `Polynomial.monomialChebyshevTrunc_mem_degreeLE`,
  `Polynomial.monomialChebyshevTrunc_eq_X_pow_of_le`,
  `Polynomial.X_pow_sub_monomialChebyshevTrunc`, and
  `Polynomial.norm_X_pow_sub_monomialChebyshevTrunc_le`.
* `Polynomial.binomial_symmetric_tail_le_two_mul_exp`: elementary Chernoff--Hoeffding upper bound
  `2⁻¹ ^ m * ∑_{0 ≤ j ≤ m, s ≤ |m - 2j|} m.choose j ≤ 2 * exp (-s ^ 2 / (2 * m))`.
* `Polynomial.bestUniformError_X_pow_Icc_unit_le_two_mul_exp_succ` and
  `Polynomial.bestUniformError_X_pow_Icc_unit_le_two_mul_exp`: Sachdeva--Vishnoi exponential
  uniform approximation bounds for `X ^ m` on `[-1, 1]`.
* `Polynomial.bestUniformError_X_pow_Icc_unit_le_half_of_even`,
  `Polynomial.bestUniformError_X_pow_Icc_unit_le_half_of_odd`,
  `Polynomial.bestUniformError_X_pow_Icc_unit_le_half`, and
  `Polynomial.bestUniformError_X_pow_Icc_unit_zero_of_odd`: elementary `1 / 2` uniform bounds on
  `[-1, 1]` and the exact `d = 0` error `1` for odd `m`.
* `Polynomial.bestUniformError_X_pow_Icc_neg_self`,
  `Polynomial.norm_sub_scale_eq_bestUniformError`,
  `Polynomial.bestUniformError_X_pow_Icc_le_two_mul_exp_succ`,
  `Polynomial.bestUniformError_X_pow_Icc_le_two_mul_exp`,
  `Polynomial.bestUniformError_X_pow_Icc_le_half`, and
  `Polynomial.bestUniformError_X_pow_Icc_le_min`: dilation scaling transfer across
  `[-1, 1] ↔ [-ρ, ρ]` and combined scaled uniform approximation bounds.
* `Polynomial.bestUniformError_X_pow_Icc_unit_pred`, `Polynomial.bestUniformError_X_pow_Icc_pred`,
  and `Polynomial.bestUniformError_X_pow_six_Icc_unit_five_gt_two_mul_exp`: exact `d = m - 1`
  error formulas and the `(m, d) = (6, 5)` denominator-sharpness counterexample.
-/

public section

open scoped Polynomial

namespace Polynomial

/-! ### Exact Chebyshev Expansion and Truncated Approximant -/

private lemma two_mul_X_pow_eq_chebyshevSum (m : ℕ) :
    ((2 : ℝ[X]) * Polynomial.X) ^ m =
      ∑ j ∈ Finset.range (m + 1),
        Polynomial.C ((Nat.choose m j : ℝ)) * Polynomial.Chebyshev.T ℝ ((m : ℤ) - 2 * j) := by
  induction m with
  | zero =>
    simp
  | succ m ih =>
    have hrec : ∀ k : ℤ,
        (2 : ℝ[X]) * Polynomial.X * Polynomial.Chebyshev.T ℝ k =
          Polynomial.Chebyshev.T ℝ (k + 1) + Polynomial.Chebyshev.T ℝ (k - 1) := by
      intro k
      linear_combination -Polynomial.Chebyshev.T_add_one ℝ k
    have hmul :
        ((2 : ℝ[X]) * Polynomial.X) ^ (m + 1) =
          (∑ j ∈ Finset.range (m + 1),
            Polynomial.C ((Nat.choose m j : ℝ)) *
              Polynomial.Chebyshev.T ℝ ((m : ℤ) + 1 - 2 * j)) +
          ∑ j ∈ Finset.range (m + 1),
            Polynomial.C ((Nat.choose m j : ℝ)) *
              Polynomial.Chebyshev.T ℝ ((m : ℤ) + 1 - 2 * (j + 1)) := by
      rw [pow_succ', ih, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have h1 : (m : ℤ) - 2 * j + 1 = (m : ℤ) + 1 - 2 * j := by ring
      have h2 : (m : ℤ) - 2 * j - 1 = (m : ℤ) + 1 - 2 * (j + 1) := by ring
      calc (2 : ℝ[X]) * Polynomial.X *
              (Polynomial.C ((Nat.choose m j : ℝ)) *
                Polynomial.Chebyshev.T ℝ ((m : ℤ) - 2 * j))
          = Polynomial.C ((Nat.choose m j : ℝ)) *
              ((2 : ℝ[X]) * Polynomial.X *
                Polynomial.Chebyshev.T ℝ ((m : ℤ) - 2 * j)) := by ring
        _ = Polynomial.C ((Nat.choose m j : ℝ)) *
              (Polynomial.Chebyshev.T ℝ ((m : ℤ) - 2 * j + 1) +
                Polynomial.Chebyshev.T ℝ ((m : ℤ) - 2 * j - 1)) := by
            rw [hrec]
        _ = Polynomial.C ((Nat.choose m j : ℝ)) *
              Polynomial.Chebyshev.T ℝ ((m : ℤ) + 1 - 2 * j) +
            Polynomial.C ((Nat.choose m j : ℝ)) *
              Polynomial.Chebyshev.T ℝ ((m : ℤ) + 1 - 2 * (j + 1)) := by
            rw [h1, h2, mul_add]
    rw [hmul]
    have hleft :
        ∑ j ∈ Finset.range (m + 1),
            Polynomial.C ((Nat.choose m j : ℝ)) *
              Polynomial.Chebyshev.T ℝ ((m : ℤ) + 1 - 2 * j) =
          Polynomial.Chebyshev.T ℝ ((m : ℤ) + 1) +
            ∑ j ∈ Finset.range m,
              Polynomial.C ((Nat.choose m (j + 1) : ℝ)) *
                Polynomial.Chebyshev.T ℝ ((m : ℤ) + 1 - 2 * (j + 1 : ℕ)) := by
      rw [Finset.sum_range_succ']
      simp [add_comm]
    have hright :
        ∑ j ∈ Finset.range (m + 1),
            Polynomial.C ((Nat.choose m j : ℝ)) *
              Polynomial.Chebyshev.T ℝ ((m : ℤ) + 1 - 2 * (j + 1)) =
          (∑ j ∈ Finset.range m,
              Polynomial.C ((Nat.choose m j : ℝ)) *
                Polynomial.Chebyshev.T ℝ ((m : ℤ) + 1 - 2 * (j + 1 : ℕ))) +
            Polynomial.Chebyshev.T ℝ ((m : ℤ) + 1 - 2 * (m + 1 : ℕ)) := by
      rw [Finset.sum_range_succ]
      simp [Nat.cast_add]
    have htarget :
        ∑ j ∈ Finset.range (m + 1 + 1),
            Polynomial.C ((Nat.choose (m + 1) j : ℝ)) *
              Polynomial.Chebyshev.T ℝ (((m + 1 : ℕ) : ℤ) - 2 * j) =
          Polynomial.Chebyshev.T ℝ ((m : ℤ) + 1) +
            (∑ j ∈ Finset.range m,
              Polynomial.C ((Nat.choose (m + 1) (j + 1) : ℝ)) *
                Polynomial.Chebyshev.T ℝ ((m : ℤ) + 1 - 2 * (j + 1 : ℕ))) +
            Polynomial.Chebyshev.T ℝ ((m : ℤ) + 1 - 2 * (m + 1 : ℕ)) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ']
      simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, mul_zero, sub_zero,
        Nat.choose_zero_right, Nat.choose_self, map_one, one_mul]
      ring
    rw [hleft, hright, htarget]
    have hmid :
        (∑ j ∈ Finset.range m,
            Polynomial.C ((Nat.choose m (j + 1) : ℝ)) *
              Polynomial.Chebyshev.T ℝ ((m : ℤ) + 1 - 2 * (j + 1 : ℕ))) +
          ∑ j ∈ Finset.range m,
            Polynomial.C ((Nat.choose m j : ℝ)) *
              Polynomial.Chebyshev.T ℝ ((m : ℤ) + 1 - 2 * (j + 1 : ℕ)) =
          ∑ j ∈ Finset.range m,
            Polynomial.C ((Nat.choose (m + 1) (j + 1) : ℝ)) *
              Polynomial.Chebyshev.T ℝ ((m : ℤ) + 1 - 2 * (j + 1 : ℕ)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hch : ((Nat.choose (m + 1) (j + 1) : ℕ) : ℝ) =
          (Nat.choose m j : ℝ) + (Nat.choose m (j + 1) : ℝ) := by
        rw [Nat.choose_succ_succ]
        push_cast
        rfl
      rw [hch, map_add]
      ring
    linear_combination hmid

/-- **Binomial--Chebyshev expansion of monomials**: for every `m : ℕ`, the monomial `X ^ m`
expands exactly in the first-kind Chebyshev basis as
`2⁻¹ ^ m * ∑ j ∈ Finset.range (m + 1), m.choose j * T_{|m - 2j|}`. -/
theorem X_pow_eq_chebyshevSum (m : ℕ) :
    (Polynomial.X ^ m : ℝ[X]) =
      Polynomial.C ((2 : ℝ)⁻¹ ^ m) *
        ∑ j ∈ Finset.range (m + 1),
          Polynomial.C ((Nat.choose m j : ℝ)) *
            Polynomial.Chebyshev.T ℝ (Int.natAbs ((m : ℤ) - 2 * j)) := by
  have h2 : (2 : ℝ[X]) = Polynomial.C (2 : ℝ) := (map_ofNat Polynomial.C 2).symm
  have hpow : (Polynomial.X ^ m : ℝ[X]) =
      Polynomial.C ((2 : ℝ)⁻¹ ^ m) * ((2 : ℝ[X]) * Polynomial.X) ^ m := by
    rw [mul_pow, ← mul_assoc, h2, ← map_pow, ← map_mul, ← mul_pow]
    norm_num
  rw [hpow, two_mul_X_pow_eq_chebyshevSum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Polynomial.Chebyshev.T_natAbs]

/-- The degree-`d` truncated Chebyshev approximant of the monomial `X ^ m`, obtained by retaining
all terms with `|m - 2j| ≤ d` in the exact binomial--Chebyshev expansion. -/
noncomputable def monomialChebyshevTrunc (m d : ℕ) : ℝ[X] :=
  Polynomial.C ((2 : ℝ)⁻¹ ^ m) *
    ∑ j ∈ (Finset.range (m + 1)).filter (fun j : ℕ ↦ Int.natAbs ((m : ℤ) - 2 * j) ≤ d),
      Polynomial.C ((Nat.choose m j : ℝ)) *
        Polynomial.Chebyshev.T ℝ (Int.natAbs ((m : ℤ) - 2 * j))

/-- Definitional unfolding of `Polynomial.monomialChebyshevTrunc`. -/
theorem monomialChebyshevTrunc_def (m d : ℕ) :
    monomialChebyshevTrunc m d =
      Polynomial.C ((2 : ℝ)⁻¹ ^ m) *
        ∑ j ∈ (Finset.range (m + 1)).filter (fun j : ℕ ↦ Int.natAbs ((m : ℤ) - 2 * j) ≤ d),
          Polynomial.C ((Nat.choose m j : ℝ)) *
            Polynomial.Chebyshev.T ℝ (Int.natAbs ((m : ℤ) - 2 * j)) := by
  rfl

/-- The truncated Chebyshev approximant `Polynomial.monomialChebyshevTrunc m d` has degree at most
`d`. -/
theorem monomialChebyshevTrunc_mem_degreeLE (m d : ℕ) :
    monomialChebyshevTrunc m d ∈ Polynomial.degreeLE ℝ d := by
  rw [monomialChebyshevTrunc_def, ← Polynomial.smul_eq_C_mul]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j hj ↦ ?_)
  have hle : Int.natAbs ((m : ℤ) - 2 * j) ≤ d := (Finset.mem_filter.mp hj).2
  rw [← Polynomial.smul_eq_C_mul]
  refine Submodule.smul_mem _ _ ?_
  rw [Polynomial.mem_degreeLE, Polynomial.Chebyshev.degree_T, Int.natAbs_natCast]
  exact Nat.cast_le.mpr hle

/-- Whenever `m ≤ d`, the truncated Chebyshev approximant `Polynomial.monomialChebyshevTrunc m d`
reproduces `X ^ m` exactly. -/
theorem monomialChebyshevTrunc_eq_X_pow_of_le {m d : ℕ} (hmd : m ≤ d) :
    monomialChebyshevTrunc m d = Polynomial.X ^ m := by
  rw [monomialChebyshevTrunc_def, X_pow_eq_chebyshevSum]
  congr 1
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  refine Finset.filter_true_of_mem fun j hj ↦ ?_
  have hj_le : j ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  omega

/-- Exact remainder formula expressing `X ^ m - Polynomial.monomialChebyshevTrunc m d` as the
high-degree Chebyshev tail sum over indices `j` with `d < Int.natAbs ((m : ℤ) - 2 * j)`. -/
theorem X_pow_sub_monomialChebyshevTrunc (m d : ℕ) :
    (Polynomial.X ^ m : ℝ[X]) - monomialChebyshevTrunc m d =
      Polynomial.C ((2 : ℝ)⁻¹ ^ m) *
        ∑ j ∈ (Finset.range (m + 1)).filter (fun j : ℕ ↦ d < Int.natAbs ((m : ℤ) - 2 * j)),
          Polynomial.C ((Nat.choose m j : ℝ)) *
            Polynomial.Chebyshev.T ℝ (Int.natAbs ((m : ℤ) - 2 * j)) := by
  rw [X_pow_eq_chebyshevSum, monomialChebyshevTrunc_def, ← mul_sub]
  congr 1
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.range (m + 1))
    (fun j : ℕ ↦ Int.natAbs ((m : ℤ) - 2 * j) ≤ d)
    (fun j : ℕ ↦ Polynomial.C ((Nat.choose m j : ℝ)) *
      Polynomial.Chebyshev.T ℝ (Int.natAbs ((m : ℤ) - 2 * j)))
  have hnot :
      (Finset.range (m + 1)).filter (fun j : ℕ ↦ ¬ Int.natAbs ((m : ℤ) - 2 * j) ≤ d) =
        (Finset.range (m + 1)).filter (fun j : ℕ ↦ d < Int.natAbs ((m : ℤ) - 2 * j)) := by
    ext j
    simp [not_le]
  rw [hnot] at hsplit
  exact sub_eq_of_eq_add' hsplit.symm

/-- Uniform norm bound on `[-1, 1]` for `X ^ m - Polynomial.monomialChebyshevTrunc m d` by the
symmetric binomial tail sum. -/
theorem norm_X_pow_sub_monomialChebyshevTrunc_le (m d : ℕ) :
    ‖(Polynomial.X ^ m : ℝ[X]).toContinuousMapOn (Set.Icc (-1 : ℝ) 1) -
        (monomialChebyshevTrunc m d).toContinuousMapOn (Set.Icc (-1 : ℝ) 1)‖ ≤
      (2 : ℝ)⁻¹ ^ m *
        ∑ j ∈ (Finset.range (m + 1)).filter (fun j : ℕ ↦ d < Int.natAbs ((m : ℤ) - 2 * j)),
          (Nat.choose m j : ℝ) := by
  have hrhs_nonneg :
      0 ≤ (2 : ℝ)⁻¹ ^ m *
        ∑ j ∈ (Finset.range (m + 1)).filter (fun j : ℕ ↦ d < Int.natAbs ((m : ℤ) - 2 * j)),
          (Nat.choose m j : ℝ) := by
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦ Nat.cast_nonneg _)
  refine (ContinuousMap.norm_le _ hrhs_nonneg).mpr fun t ↦ ?_
  have heval :
      ((Polynomial.X ^ m : ℝ[X]).toContinuousMapOn (Set.Icc (-1 : ℝ) 1) -
        (monomialChebyshevTrunc m d).toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) t =
      (2 : ℝ)⁻¹ ^ m *
        ∑ j ∈ (Finset.range (m + 1)).filter (fun j : ℕ ↦ d < Int.natAbs ((m : ℤ) - 2 * j)),
          (Nat.choose m j : ℝ) *
            (Polynomial.Chebyshev.T ℝ (Int.natAbs ((m : ℤ) - 2 * j))).eval t.1 := by
    have hdiff :
        ((Polynomial.X ^ m : ℝ[X]).toContinuousMapOn (Set.Icc (-1 : ℝ) 1) -
          (monomialChebyshevTrunc m d).toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) t =
        ((Polynomial.X ^ m : ℝ[X]) - monomialChebyshevTrunc m d).eval t.1 := by
      change (Polynomial.X ^ m : ℝ[X]).eval t.1 - (monomialChebyshevTrunc m d).eval t.1 = _
      rw [Polynomial.eval_sub]
    rw [hdiff, X_pow_sub_monomialChebyshevTrunc, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_finsetSum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C]
  rw [heval, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ m)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc |∑ j ∈ (Finset.range (m + 1)).filter (fun j : ℕ ↦ d < Int.natAbs ((m : ℤ) - 2 * j)),
          (Nat.choose m j : ℝ) *
            (Polynomial.Chebyshev.T ℝ (Int.natAbs ((m : ℤ) - 2 * j))).eval t.1|
      ≤ ∑ j ∈ (Finset.range (m + 1)).filter (fun j : ℕ ↦ d < Int.natAbs ((m : ℤ) - 2 * j)),
          |(Nat.choose m j : ℝ) *
            (Polynomial.Chebyshev.T ℝ (Int.natAbs ((m : ℤ) - 2 * j))).eval t.1| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ (Finset.range (m + 1)).filter (fun j : ℕ ↦ d < Int.natAbs ((m : ℤ) - 2 * j)),
          (Nat.choose m j : ℝ) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        exact mul_le_of_le_one_right (Nat.cast_nonneg _)
          (Polynomial.Chebyshev.abs_eval_T_real_le_one _ (abs_le.mpr t.2))

/-! ### Symmetric Binomial Tail Hoeffding Bound and Exponential Monomial Estimates -/

/-- **Chernoff--Hoeffding bound for symmetric binomial tails**: for `0 < m` and `0 ≤ s`,
`2⁻¹ ^ m * ∑_{0 ≤ j ≤ m, s ≤ |m - 2j|} m.choose j ≤ 2 * Real.exp (-s ^ 2 / (2 * m))`. -/
theorem binomial_symmetric_tail_le_two_mul_exp {m : ℕ} (hm : 0 < m) {s : ℝ} (hs : 0 ≤ s) :
    (2 : ℝ)⁻¹ ^ m *
        ∑ j ∈ (Finset.range (m + 1)).filter (fun j : ℕ ↦ s ≤ |(m : ℝ) - 2 * j|),
          (Nat.choose m j : ℝ) ≤
      2 * Real.exp (-(s ^ 2) / (2 * (m : ℝ))) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  let t : ℝ := s / (m : ℝ)
  have ht_nonneg : 0 ≤ t := div_nonneg hs hm_pos.le
  have hind : ∀ j : ℕ, s ≤ |(m : ℝ) - 2 * j| →
      (1 : ℝ) ≤ Real.exp (t * ((m : ℝ) - 2 * j - s)) + Real.exp (t * (2 * j - (m : ℝ) - s)) := by
    intro j hj
    rcases le_abs.mp hj with hpos | hneg
    · have h1 : (1 : ℝ) ≤ Real.exp (t * ((m : ℝ) - 2 * j - s)) :=
        Real.one_le_exp (mul_nonneg ht_nonneg (sub_nonneg.mpr hpos))
      linarith [Real.exp_pos (t * (2 * j - (m : ℝ) - s))]
    · have h2 : (1 : ℝ) ≤ Real.exp (t * (2 * j - (m : ℝ) - s)) :=
        Real.one_le_exp (mul_nonneg ht_nonneg (by linarith))
      linarith [Real.exp_pos (t * ((m : ℝ) - 2 * j - s))]
  have hsum_le :
      ∑ j ∈ (Finset.range (m + 1)).filter (fun j : ℕ ↦ s ≤ |(m : ℝ) - 2 * j|),
          (Nat.choose m j : ℝ) ≤
        ∑ j ∈ Finset.range (m + 1),
          (Nat.choose m j : ℝ) *
            (Real.exp (t * ((m : ℝ) - 2 * j - s)) + Real.exp (t * (2 * j - (m : ℝ) - s))) := by
    calc ∑ j ∈ (Finset.range (m + 1)).filter (fun j : ℕ ↦ s ≤ |(m : ℝ) - 2 * j|),
            (Nat.choose m j : ℝ)
        ≤ ∑ j ∈ (Finset.range (m + 1)).filter (fun j : ℕ ↦ s ≤ |(m : ℝ) - 2 * j|),
            (Nat.choose m j : ℝ) *
              (Real.exp (t * ((m : ℝ) - 2 * j - s)) + Real.exp (t * (2 * j - (m : ℝ) - s))) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          simpa only [mul_one] using
            mul_le_mul_of_nonneg_left (hind j (Finset.mem_filter.mp hj).2) (Nat.cast_nonneg _)
      _ ≤ ∑ j ∈ Finset.range (m + 1),
            (Nat.choose m j : ℝ) *
              (Real.exp (t * ((m : ℝ) - 2 * j - s)) + Real.exp (t * (2 * j - (m : ℝ) - s))) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun j _ _ ↦ ?_
          positivity
  have hbinom_pos :
      ∑ j ∈ Finset.range (m + 1), (Nat.choose m j : ℝ) * Real.exp (t * ((m : ℝ) - 2 * j)) =
        (Real.exp t + Real.exp (-t)) ^ m := by
    rw [add_comm (Real.exp t), add_pow]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_le : j ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
    have hexp :
        (j : ℝ) * (-t) + ((m - j : ℕ) : ℝ) * t = t * ((m : ℝ) - 2 * j) := by
      rw [Nat.cast_sub hj_le]
      ring
    rw [hexp, mul_comm]
  have hbinom_neg :
      ∑ j ∈ Finset.range (m + 1), (Nat.choose m j : ℝ) * Real.exp (t * (2 * j - (m : ℝ))) =
        (Real.exp t + Real.exp (-t)) ^ m := by
    rw [add_pow]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_le : j ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
    have hexp :
        (j : ℝ) * t + ((m - j : ℕ) : ℝ) * (-t) = t * (2 * j - (m : ℝ)) := by
      rw [Nat.cast_sub hj_le]
      ring
    rw [hexp, mul_comm]
  have hmgf :
      ∑ j ∈ Finset.range (m + 1),
          (Nat.choose m j : ℝ) *
            (Real.exp (t * ((m : ℝ) - 2 * j - s)) + Real.exp (t * (2 * j - (m : ℝ) - s))) =
        2 * Real.exp (-(t * s)) * (Real.exp t + Real.exp (-t)) ^ m := by
    have hsplit :
        ∀ j : ℕ,
          (Nat.choose m j : ℝ) *
              (Real.exp (t * ((m : ℝ) - 2 * j - s)) + Real.exp (t * (2 * j - (m : ℝ) - s))) =
            Real.exp (-(t * s)) *
              ((Nat.choose m j : ℝ) * Real.exp (t * ((m : ℝ) - 2 * j)) +
                (Nat.choose m j : ℝ) * Real.exp (t * (2 * j - (m : ℝ)))) := by
      intro j
      have h1 : t * ((m : ℝ) - 2 * j - s) = -(t * s) + t * ((m : ℝ) - 2 * j) := by ring
      have h2 : t * (2 * j - (m : ℝ) - s) = -(t * s) + t * (2 * j - (m : ℝ)) := by ring
      rw [h1, h2, Real.exp_add, Real.exp_add]
      ring
    simp_rw [hsplit]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, hbinom_pos, hbinom_neg]
    ring
  have hcosh : (2 : ℝ)⁻¹ ^ m * (Real.exp t + Real.exp (-t)) ^ m = (Real.cosh t) ^ m := by
    rw [← mul_pow, Real.cosh_eq]
    congr 1
    ring
  have hexp_opt : -(t * s) + (m : ℝ) * (t ^ 2 / 2) = -(s ^ 2) / (2 * (m : ℝ)) := by
    dsimp only [t]
    field_simp [hm_pos.ne']
    ring
  calc (2 : ℝ)⁻¹ ^ m *
          ∑ j ∈ (Finset.range (m + 1)).filter (fun j : ℕ ↦ s ≤ |(m : ℝ) - 2 * j|),
            (Nat.choose m j : ℝ)
      ≤ (2 : ℝ)⁻¹ ^ m *
          ∑ j ∈ Finset.range (m + 1),
            (Nat.choose m j : ℝ) *
              (Real.exp (t * ((m : ℝ) - 2 * j - s)) + Real.exp (t * (2 * j - (m : ℝ) - s))) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = 2 * Real.exp (-(t * s)) * ((2 : ℝ)⁻¹ ^ m * (Real.exp t + Real.exp (-t)) ^ m) := by
        rw [hmgf]; ring
    _ = 2 * Real.exp (-(t * s)) * (Real.cosh t) ^ m := by rw [hcosh]
    _ ≤ 2 * Real.exp (-(t * s)) * (Real.exp (t ^ 2 / 2)) ^ m := by
        gcongr
        exact Real.cosh_le_exp_half_sq t
    _ = 2 * Real.exp (-(t * s) + (m : ℝ) * (t ^ 2 / 2)) := by
        rw [← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
    _ = 2 * Real.exp (-(s ^ 2) / (2 * (m : ℝ))) := by rw [hexp_opt]

/-- **Sharp Sachdeva--Vishnoi / Saibaba monomial approximation bound on `[-1, 1]`**: for `0 < m`
and every `d : ℕ`, the degree-`d` best uniform error of `X ^ m` on `[-1, 1]` is at most
`2 * Real.exp (-((d + 1 : ℝ) ^ 2) / (2 * m))`. -/
theorem bestUniformError_X_pow_Icc_unit_le_two_mul_exp_succ {m : ℕ} (hm : 0 < m) (d : ℕ) :
    bestUniformError (-1) 1 d
        ((Polynomial.X ^ m : ℝ[X]).toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) ≤
      2 * Real.exp (-((d + 1 : ℝ) ^ 2) / (2 * (m : ℝ))) := by
  have hfilter :
      (Finset.range (m + 1)).filter (fun j : ℕ ↦ d < Int.natAbs ((m : ℤ) - 2 * j)) =
        (Finset.range (m + 1)).filter (fun j : ℕ ↦ (d + 1 : ℝ) ≤ |(m : ℝ) - 2 * j|) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, and_congr_right_iff]
    intro _
    have habs : (Int.natAbs ((m : ℤ) - 2 * j) : ℝ) = |(m : ℝ) - 2 * j| := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
      push_cast
      rfl
    rw [← habs, show (d + 1 : ℝ) = ((d + 1 : ℕ) : ℝ) by push_cast; rfl, Nat.cast_le,
      Nat.succ_le_iff]
  calc bestUniformError (-1) 1 d
          ((Polynomial.X ^ m : ℝ[X]).toContinuousMapOn (Set.Icc (-1 : ℝ) 1))
      ≤ ‖(Polynomial.X ^ m : ℝ[X]).toContinuousMapOn (Set.Icc (-1 : ℝ) 1) -
          (monomialChebyshevTrunc m d).toContinuousMapOn (Set.Icc (-1 : ℝ) 1)‖ :=
        bestUniformError_le_of_mem_degreeLE _ (monomialChebyshevTrunc_mem_degreeLE m d)
    _ ≤ (2 : ℝ)⁻¹ ^ m *
          ∑ j ∈ (Finset.range (m + 1)).filter (fun j : ℕ ↦ d < Int.natAbs ((m : ℤ) - 2 * j)),
            (Nat.choose m j : ℝ) :=
        norm_X_pow_sub_monomialChebyshevTrunc_le m d
    _ = (2 : ℝ)⁻¹ ^ m *
          ∑ j ∈ (Finset.range (m + 1)).filter (fun j : ℕ ↦ (d + 1 : ℝ) ≤ |(m : ℝ) - 2 * j|),
            (Nat.choose m j : ℝ) := by rw [hfilter]
    _ ≤ 2 * Real.exp (-((d + 1 : ℝ) ^ 2) / (2 * (m : ℝ))) :=
        binomial_symmetric_tail_le_two_mul_exp hm (by positivity : (0 : ℝ) ≤ (d + 1 : ℝ))

/-- **Sachdeva--Vishnoi monomial approximation bound on `[-1, 1]`**: for `0 < m` and every `d : ℕ`,
the degree-`d` best uniform error of `X ^ m` on `[-1, 1]` is at most
`2 * Real.exp (-((d : ℝ) ^ 2) / (2 * m))`. -/
theorem bestUniformError_X_pow_Icc_unit_le_two_mul_exp {m : ℕ} (hm : 0 < m) (d : ℕ) :
    bestUniformError (-1) 1 d
        ((Polynomial.X ^ m : ℝ[X]).toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) ≤
      2 * Real.exp (-((d : ℝ) ^ 2) / (2 * (m : ℝ))) := by
  refine (bestUniformError_X_pow_Icc_unit_le_two_mul_exp_succ hm d).trans ?_
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  gcongr
  have hd : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  nlinarith

/-! ### Elementary `1 / 2` Uniform Bounds and Sharpness at `d = 0` -/

/-- For even `m` and every `d : ℕ`, the degree-`d` best uniform error of `X ^ m` on `[-1, 1]` is
at most `1 / 2` (witnessed by the constant polynomial `C (1 / 2)`). -/
theorem bestUniformError_X_pow_Icc_unit_le_half_of_even {m : ℕ} (hm : Even m) (d : ℕ) :
    bestUniformError (-1) 1 d
        ((Polynomial.X ^ m : ℝ[X]).toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) ≤
      1 / 2 := by
  have hc_mem : (Polynomial.C (1 / 2 : ℝ) : ℝ[X]) ∈ Polynomial.degreeLE ℝ d := by
    rw [Polynomial.mem_degreeLE]
    exact Polynomial.degree_C_le.trans (Nat.cast_nonneg d)
  refine (bestUniformError_le_of_mem_degreeLE _ hc_mem).trans ?_
  refine (ContinuousMap.norm_le _ (by norm_num)).mpr fun t ↦ ?_
  have heval :
      ((Polynomial.X ^ m : ℝ[X]).toContinuousMapOn (Set.Icc (-1 : ℝ) 1) -
        (Polynomial.C (1 / 2 : ℝ)).toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) t =
      t.1 ^ m - 1 / 2 := by
    change (Polynomial.X ^ m : ℝ[X]).eval t.1 - (Polynomial.C (1 / 2 : ℝ)).eval t.1 = _
    simp
  rw [heval, Real.norm_eq_abs, abs_le]
  have hnonneg : 0 ≤ t.1 ^ m := hm.pow_nonneg t.1
  have hle_one : t.1 ^ m ≤ 1 := by
    calc t.1 ^ m
        ≤ |t.1 ^ m| := le_abs_self _
      _ = |t.1| ^ m := abs_pow _ _
      _ ≤ 1 ^ m := pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr t.2) m
      _ = 1 := one_pow m
  constructor <;> linarith

/-- For odd `m` and `1 ≤ d`, the degree-`d` best uniform error of `X ^ m` on `[-1, 1]` is at most
`1 / 2` (witnessed by the linear polynomial `C (1 / 2) * X`). -/
theorem bestUniformError_X_pow_Icc_unit_le_half_of_odd {m d : ℕ} (hm : Odd m) (hd : 1 ≤ d) :
    bestUniformError (-1) 1 d
        ((Polynomial.X ^ m : ℝ[X]).toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) ≤
      1 / 2 := by
  have hp_mem : (Polynomial.C (1 / 2 : ℝ) * Polynomial.X : ℝ[X]) ∈ Polynomial.degreeLE ℝ d := by
    rw [← Polynomial.smul_eq_C_mul]
    refine Submodule.smul_mem _ _ ?_
    rw [Polynomial.mem_degreeLE, Polynomial.degree_X]
    exact_mod_cast hd
  refine (bestUniformError_le_of_mem_degreeLE _ hp_mem).trans ?_
  refine (ContinuousMap.norm_le _ (by norm_num)).mpr fun t ↦ ?_
  have heval :
      ((Polynomial.X ^ m : ℝ[X]).toContinuousMapOn (Set.Icc (-1 : ℝ) 1) -
        (Polynomial.C (1 / 2 : ℝ) * Polynomial.X).toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) t =
      t.1 ^ m - 1 / 2 * t.1 := by
    change (Polynomial.X ^ m : ℝ[X]).eval t.1 -
      (Polynomial.C (1 / 2 : ℝ) * Polynomial.X).eval t.1 = _
    simp
  rw [heval, Real.norm_eq_abs]
  have hm_pos : 1 ≤ m := by
    rcases hm with ⟨k, rfl⟩
    omega
  have hnonneg_case : ∀ u : ℝ, 0 ≤ u → u ≤ 1 → |u ^ m - 1 / 2 * u| ≤ 1 / 2 := by
    intro u hu0 hu1
    have hpow_le : u ^ m ≤ u := by
      calc u ^ m
          = u ^ (m - 1 + 1) := by rw [Nat.sub_add_cancel hm_pos]
        _ = u ^ (m - 1) * u := pow_succ u (m - 1)
        _ ≤ 1 * u := mul_le_mul_of_nonneg_right (pow_le_one₀ hu0 hu1) hu0
        _ = u := one_mul u
    have hpow_nonneg : 0 ≤ u ^ m := pow_nonneg hu0 m
    rw [abs_le]
    constructor <;> linarith
  by_cases ht : 0 ≤ t.1
  · exact hnonneg_case t.1 ht t.2.2
  · have hneg : (-t.1) ^ m - 1 / 2 * (-t.1) = -(t.1 ^ m - 1 / 2 * t.1) := by
      rw [hm.neg_pow]
      ring
    rw [← abs_neg, ← hneg]
    exact hnonneg_case (-t.1) (by linarith) (by linarith [t.2.1])

/-- For every `m : ℕ` and `1 ≤ d`, the degree-`d` best uniform error of `X ^ m` on `[-1, 1]` is
at most `1 / 2`. -/
theorem bestUniformError_X_pow_Icc_unit_le_half (m : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    bestUniformError (-1) 1 d
        ((Polynomial.X ^ m : ℝ[X]).toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) ≤
      1 / 2 := by
  rcases Nat.even_or_odd m with hm | hm
  · exact bestUniformError_X_pow_Icc_unit_le_half_of_even hm d
  · exact bestUniformError_X_pow_Icc_unit_le_half_of_odd hm hd

/-- Sharpness of the hypothesis `1 ≤ d` in `Polynomial.bestUniformError_X_pow_Icc_unit_le_half`:
for every odd `m`, the degree-`0` best uniform error of `X ^ m` on `[-1, 1]` equals `1`. -/
theorem bestUniformError_X_pow_Icc_unit_zero_of_odd {m : ℕ} (hm : Odd m) :
    bestUniformError (-1) 1 0
        ((Polynomial.X ^ m : ℝ[X]).toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) =
      1 := by
  let f : C(Set.Icc (-1 : ℝ) 1, ℝ) :=
    (Polynomial.X ^ m : ℝ[X]).toContinuousMapOn (Set.Icc (-1 : ℝ) 1)
  refine le_antisymm ?_ ?_
  · refine (bestUniformError_le_norm (-1) 1 0 f).trans ?_
    refine (ContinuousMap.norm_le f zero_le_one).mpr fun t ↦ ?_
    have hft : f t = t.1 ^ m := by simp [f]
    rw [hft, Real.norm_eq_abs, abs_pow]
    calc |t.1| ^ m
        ≤ 1 ^ m := pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr t.2) m
      _ = 1 := one_pow m
  · obtain ⟨p, hp, hp_err⟩ := exists_bestUniformApproximant (-1) 1 0 f
    let c : ℝ := p.coeff 0
    have hp_eq : p = Polynomial.C c :=
      Polynomial.eq_C_of_degree_le_zero (Polynomial.mem_degreeLE.mp hp)
    have h1 : |1 - c| ≤ bestUniformError (-1) 1 0 f := by
      rw [← hp_err, hp_eq]
      have hle := ContinuousMap.norm_coe_le_norm
        (f - (Polynomial.C c).toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) ⟨1, by norm_num⟩
      simpa [f, Real.norm_eq_abs] using hle
    have hm1 : |-1 - c| ≤ bestUniformError (-1) 1 0 f := by
      rw [← hp_err, hp_eq]
      have hle := ContinuousMap.norm_coe_le_norm
        (f - (Polynomial.C c).toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) ⟨-1, by norm_num⟩
      simpa [f, Real.norm_eq_abs, hm.neg_one_pow] using hle
    have h2 : (2 : ℝ) ≤ |1 - c| + |-1 - c| := by
      calc (2 : ℝ) = |(1 - c) - (-1 - c)| := by norm_num
        _ ≤ |1 - c| + |-1 - c| := abs_sub _ _
    linarith

/-! ### Dilation Scaling Transfer `[-1, 1] ↔ [-ρ, ρ]` -/

private lemma scale_mem_degreeLE {d : ℕ} {a b : ℝ} {p : ℝ[X]}
    (hp : p ∈ Polynomial.degreeLE ℝ d) :
    Polynomial.C a * p.comp (Polynomial.C b * Polynomial.X) ∈ Polynomial.degreeLE ℝ d := by
  rw [← Polynomial.smul_eq_C_mul]
  refine Submodule.smul_mem _ _ ?_
  rw [Polynomial.mem_degreeLE] at hp ⊢
  by_cases hp0 : p = 0
  · simp [hp0]
  · have hnat_p : p.natDegree ≤ d := by
      rw [Polynomial.degree_eq_natDegree hp0] at hp
      exact Nat.cast_le.mp hp
    have hnat_lin : (Polynomial.C b * Polynomial.X : ℝ[X]).natDegree ≤ 1 := by
      by_cases hb : b = 0
      · simp [hb]
      · rw [Polynomial.natDegree_C_mul hb, Polynomial.natDegree_X]
    refine Polynomial.degree_le_natDegree.trans (Nat.cast_le.mpr ?_)
    calc (p.comp (Polynomial.C b * Polynomial.X)).natDegree
        ≤ p.natDegree * (Polynomial.C b * Polynomial.X).natDegree :=
          Polynomial.natDegree_comp_le
      _ ≤ d * 1 := Nat.mul_le_mul hnat_p hnat_lin
      _ = d := Nat.mul_one d

private lemma norm_X_pow_sub_scale_eq {ρ : ℝ} (hρ : 0 < ρ) (m : ℕ) (p : ℝ[X]) :
    ‖(Polynomial.X ^ m : ℝ[X]).toContinuousMapOn (Set.Icc (-ρ) ρ) -
        (Polynomial.C (ρ ^ m) * p.comp (Polynomial.C ρ⁻¹ * Polynomial.X)).toContinuousMapOn
          (Set.Icc (-ρ) ρ)‖ =
      ρ ^ m *
        ‖(Polynomial.X ^ m : ℝ[X]).toContinuousMapOn (Set.Icc (-1 : ℝ) 1) -
          p.toContinuousMapOn (Set.Icc (-1 : ℝ) 1)‖ := by
  have hρm_pos : 0 < ρ ^ m := pow_pos hρ m
  let q : ℝ[X] := Polynomial.C (ρ ^ m) * p.comp (Polynomial.C ρ⁻¹ * Polynomial.X)
  have hq_eval : ∀ x : ℝ, q.eval x = ρ ^ m * p.eval (ρ⁻¹ * x) := fun x ↦ by
    simp [q, Polynomial.eval_comp]
  refine le_antisymm ?_ ?_
  · refine (ContinuousMap.norm_le _ (mul_nonneg hρm_pos.le (norm_nonneg _))).mpr fun x ↦ ?_
    have htx : ρ⁻¹ * x.1 ∈ Set.Icc (-1 : ℝ) 1 := by
      constructor
      · have h1 := mul_le_mul_of_nonneg_left x.2.1 (inv_nonneg.mpr hρ.le)
        rwa [mul_neg, inv_mul_cancel₀ hρ.ne'] at h1
      · have h2 := mul_le_mul_of_nonneg_left x.2.2 (inv_nonneg.mpr hρ.le)
        rwa [inv_mul_cancel₀ hρ.ne'] at h2
    have heval :
        ((Polynomial.X ^ m : ℝ[X]).toContinuousMapOn (Set.Icc (-ρ) ρ) -
          q.toContinuousMapOn (Set.Icc (-ρ) ρ)) x =
        ρ ^ m * ((ρ⁻¹ * x.1) ^ m - p.eval (ρ⁻¹ * x.1)) := by
      change (Polynomial.X ^ m : ℝ[X]).eval x.1 - q.eval x.1 = _
      rw [Polynomial.eval_pow, Polynomial.eval_X, hq_eval, mul_sub, mul_pow, ← mul_assoc,
        ← mul_pow, mul_inv_cancel₀ hρ.ne', one_pow, one_mul]
    rw [heval, Real.norm_eq_abs, abs_mul, abs_of_pos hρm_pos]
    refine mul_le_mul_of_nonneg_left ?_ hρm_pos.le
    have hle := ContinuousMap.norm_coe_le_norm
      ((Polynomial.X ^ m : ℝ[X]).toContinuousMapOn (Set.Icc (-1 : ℝ) 1) -
        p.toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) ⟨ρ⁻¹ * x.1, htx⟩
    simpa [Real.norm_eq_abs] using hle
  · rw [← le_div_iff₀' hρm_pos]
    refine (ContinuousMap.norm_le _ (div_nonneg (norm_nonneg _) hρm_pos.le)).mpr fun t ↦ ?_
    rw [le_div_iff₀' hρm_pos]
    have hxt : ρ * t.1 ∈ Set.Icc (-ρ) ρ := by
      constructor
      · nlinarith [t.2.1]
      · nlinarith [t.2.2]
    have heval :
        ((Polynomial.X ^ m : ℝ[X]).toContinuousMapOn (Set.Icc (-ρ) ρ) -
          q.toContinuousMapOn (Set.Icc (-ρ) ρ)) ⟨ρ * t.1, hxt⟩ =
        ρ ^ m * (t.1 ^ m - p.eval t.1) := by
      change (Polynomial.X ^ m : ℝ[X]).eval (ρ * t.1) - q.eval (ρ * t.1) = _
      rw [Polynomial.eval_pow, Polynomial.eval_X, hq_eval, ← mul_assoc, inv_mul_cancel₀ hρ.ne',
        one_mul, mul_pow, mul_sub]
    have hle := ContinuousMap.norm_coe_le_norm
      ((Polynomial.X ^ m : ℝ[X]).toContinuousMapOn (Set.Icc (-ρ) ρ) -
        q.toContinuousMapOn (Set.Icc (-ρ) ρ)) ⟨ρ * t.1, hxt⟩
    rw [heval, Real.norm_eq_abs, abs_mul, abs_of_pos hρm_pos] at hle
    have hnorm_t : ‖((Polynomial.X ^ m : ℝ[X]).toContinuousMapOn (Set.Icc (-1 : ℝ) 1) -
        p.toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) t‖ = |t.1 ^ m - p.eval t.1| := by
      change |(Polynomial.X ^ m : ℝ[X]).eval t.1 - p.eval t.1| = _
      rw [Polynomial.eval_pow, Polynomial.eval_X]
    rw [hnorm_t]
    exact hle

/-- **Homogeneous dilation scaling of monomial approximation error**: for every `0 < ρ` and
`m, d : ℕ`, the degree-`d` best uniform error of `X ^ m` on `[-ρ, ρ]` equals `ρ ^ m` times its
degree-`d` best uniform error on `[-1, 1]`. -/
theorem bestUniformError_X_pow_Icc_neg_self {ρ : ℝ} (hρ : 0 < ρ) (m d : ℕ) :
    bestUniformError (-ρ) ρ d
        ((Polynomial.X ^ m : ℝ[X]).toContinuousMapOn (Set.Icc (-ρ) ρ)) =
      ρ ^ m *
        bestUniformError (-1) 1 d
          ((Polynomial.X ^ m : ℝ[X]).toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) := by
  have hρm_pos : 0 < ρ ^ m := pow_pos hρ m
  refine le_antisymm ?_ ?_
  · obtain ⟨p, hp, hp_err⟩ := exists_bestUniformApproximant (-1) 1 d
      ((Polynomial.X ^ m : ℝ[X]).toContinuousMapOn (Set.Icc (-1 : ℝ) 1))
    calc bestUniformError (-ρ) ρ d
            ((Polynomial.X ^ m : ℝ[X]).toContinuousMapOn (Set.Icc (-ρ) ρ))
        ≤ ‖(Polynomial.X ^ m : ℝ[X]).toContinuousMapOn (Set.Icc (-ρ) ρ) -
            (Polynomial.C (ρ ^ m) * p.comp (Polynomial.C ρ⁻¹ * Polynomial.X)).toContinuousMapOn
              (Set.Icc (-ρ) ρ)‖ :=
          bestUniformError_le_of_mem_degreeLE _ (scale_mem_degreeLE hp)
      _ = ρ ^ m *
            ‖(Polynomial.X ^ m : ℝ[X]).toContinuousMapOn (Set.Icc (-1 : ℝ) 1) -
              p.toContinuousMapOn (Set.Icc (-1 : ℝ) 1)‖ :=
          norm_X_pow_sub_scale_eq hρ m p
      _ = ρ ^ m *
            bestUniformError (-1) 1 d
              ((Polynomial.X ^ m : ℝ[X]).toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) := by
          rw [hp_err]
  · obtain ⟨q, hq, hq_err⟩ := exists_bestUniformApproximant (-ρ) ρ d
      ((Polynomial.X ^ m : ℝ[X]).toContinuousMapOn (Set.Icc (-ρ) ρ))
    let p : ℝ[X] := Polynomial.C ((ρ ^ m)⁻¹) * q.comp (Polynomial.C ρ * Polynomial.X)
    have hp_mem : p ∈ Polynomial.degreeLE ℝ d := scale_mem_degreeLE hq
    have hp_back : Polynomial.C (ρ ^ m) * p.comp (Polynomial.C ρ⁻¹ * Polynomial.X) = q := by
      dsimp only [p]
      rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.comp_assoc, Polynomial.mul_comp,
        Polynomial.C_comp, Polynomial.X_comp, ← mul_assoc (Polynomial.C ρ), ← map_mul,
        mul_inv_cancel₀ hρ.ne', map_one, one_mul, Polynomial.comp_X, ← mul_assoc, ← map_mul,
        mul_inv_cancel₀ hρm_pos.ne', map_one, one_mul]
    have hnorm_eq :
        ρ ^ m *
            ‖(Polynomial.X ^ m : ℝ[X]).toContinuousMapOn (Set.Icc (-1 : ℝ) 1) -
              p.toContinuousMapOn (Set.Icc (-1 : ℝ) 1)‖ =
          bestUniformError (-ρ) ρ d
            ((Polynomial.X ^ m : ℝ[X]).toContinuousMapOn (Set.Icc (-ρ) ρ)) := by
      rw [← norm_X_pow_sub_scale_eq hρ m p, hp_back, hq_err]
    calc ρ ^ m *
            bestUniformError (-1) 1 d
              ((Polynomial.X ^ m : ℝ[X]).toContinuousMapOn (Set.Icc (-1 : ℝ) 1))
        ≤ ρ ^ m *
            ‖(Polynomial.X ^ m : ℝ[X]).toContinuousMapOn (Set.Icc (-1 : ℝ) 1) -
              p.toContinuousMapOn (Set.Icc (-1 : ℝ) 1)‖ :=
          mul_le_mul_of_nonneg_left (bestUniformError_le_of_mem_degreeLE _ hp_mem) hρm_pos.le
      _ = bestUniformError (-ρ) ρ d
            ((Polynomial.X ^ m : ℝ[X]).toContinuousMapOn (Set.Icc (-ρ) ρ)) := hnorm_eq

/-- **Dilation transfer of the best uniform approximant of `X ^ m`**: for `0 < ρ`, if
`p ∈ Polynomial.degreeLE ℝ d` attains the degree-`d` best uniform error of `X ^ m` on `[-1, 1]`,
then `C (ρ ^ m) * p.comp (C ρ⁻¹ * X)` belongs to `Polynomial.degreeLE ℝ d` and attains the
degree-`d` best uniform error of `X ^ m` on `[-ρ, ρ]`. -/
theorem norm_sub_scale_eq_bestUniformError {ρ : ℝ} (hρ : 0 < ρ) {m d : ℕ} {p : ℝ[X]}
    (hp : p ∈ Polynomial.degreeLE ℝ d)
    (hopt : ‖(Polynomial.X ^ m : ℝ[X]).toContinuousMapOn (Set.Icc (-1 : ℝ) 1) -
        p.toContinuousMapOn (Set.Icc (-1 : ℝ) 1)‖ =
      bestUniformError (-1) 1 d
        ((Polynomial.X ^ m : ℝ[X]).toContinuousMapOn (Set.Icc (-1 : ℝ) 1))) :
    Polynomial.C (ρ ^ m) * p.comp (Polynomial.C ρ⁻¹ * Polynomial.X) ∈ Polynomial.degreeLE ℝ d ∧
      ‖(Polynomial.X ^ m : ℝ[X]).toContinuousMapOn (Set.Icc (-ρ) ρ) -
          (Polynomial.C (ρ ^ m) * p.comp (Polynomial.C ρ⁻¹ * Polynomial.X)).toContinuousMapOn
            (Set.Icc (-ρ) ρ)‖ =
        bestUniformError (-ρ) ρ d
          ((Polynomial.X ^ m : ℝ[X]).toContinuousMapOn (Set.Icc (-ρ) ρ)) := by
  refine ⟨scale_mem_degreeLE hp, ?_⟩
  rw [norm_X_pow_sub_scale_eq hρ m p, hopt, bestUniformError_X_pow_Icc_neg_self hρ m d]

/-- Sharp scaled Sachdeva--Vishnoi monomial approximation bound on `[-ρ, ρ]` for `0 < ρ` and
`0 < m`. -/
theorem bestUniformError_X_pow_Icc_le_two_mul_exp_succ {ρ : ℝ} (hρ : 0 < ρ) {m : ℕ} (hm : 0 < m)
    (d : ℕ) :
    bestUniformError (-ρ) ρ d
        ((Polynomial.X ^ m : ℝ[X]).toContinuousMapOn (Set.Icc (-ρ) ρ)) ≤
      2 * ρ ^ m * Real.exp (-((d + 1 : ℝ) ^ 2) / (2 * (m : ℝ))) := by
  rw [bestUniformError_X_pow_Icc_neg_self hρ m d]
  have hle := mul_le_mul_of_nonneg_left
    (bestUniformError_X_pow_Icc_unit_le_two_mul_exp_succ hm d) (pow_nonneg hρ.le m)
  linarith

/-- Scaled Sachdeva--Vishnoi monomial approximation bound on `[-ρ, ρ]` for `0 < ρ` and `0 < m`. -/
theorem bestUniformError_X_pow_Icc_le_two_mul_exp {ρ : ℝ} (hρ : 0 < ρ) {m : ℕ} (hm : 0 < m)
    (d : ℕ) :
    bestUniformError (-ρ) ρ d
        ((Polynomial.X ^ m : ℝ[X]).toContinuousMapOn (Set.Icc (-ρ) ρ)) ≤
      2 * ρ ^ m * Real.exp (-((d : ℝ) ^ 2) / (2 * (m : ℝ))) := by
  rw [bestUniformError_X_pow_Icc_neg_self hρ m d]
  have hle := mul_le_mul_of_nonneg_left
    (bestUniformError_X_pow_Icc_unit_le_two_mul_exp hm d) (pow_nonneg hρ.le m)
  linarith

/-- Scaled elementary `1 / 2` monomial approximation bound on `[-ρ, ρ]` for `0 < ρ` and `1 ≤ d`. -/
theorem bestUniformError_X_pow_Icc_le_half {ρ : ℝ} (hρ : 0 < ρ) (m : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    bestUniformError (-ρ) ρ d
        ((Polynomial.X ^ m : ℝ[X]).toContinuousMapOn (Set.Icc (-ρ) ρ)) ≤
      (1 / 2) * ρ ^ m := by
  rw [bestUniformError_X_pow_Icc_neg_self hρ m d]
  have hle := mul_le_mul_of_nonneg_left
    (bestUniformError_X_pow_Icc_unit_le_half m hd) (pow_nonneg hρ.le m)
  linarith

/-- Combined scaled monomial approximation bound on `[-ρ, ρ]` taking the minimum of the sharp
exponential bound and `1 / 2` for `0 < ρ`, `0 < m`, and `1 ≤ d`. -/
theorem bestUniformError_X_pow_Icc_le_min {ρ : ℝ} (hρ : 0 < ρ) {m d : ℕ} (hm : 0 < m)
    (hd : 1 ≤ d) :
    bestUniformError (-ρ) ρ d
        ((Polynomial.X ^ m : ℝ[X]).toContinuousMapOn (Set.Icc (-ρ) ρ)) ≤
      ρ ^ m * min (2 * Real.exp (-((d + 1 : ℝ) ^ 2) / (2 * (m : ℝ)))) (1 / 2) := by
  rw [bestUniformError_X_pow_Icc_neg_self hρ m d]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hρ.le m)
  exact le_min (bestUniformError_X_pow_Icc_unit_le_two_mul_exp_succ hm d)
    (bestUniformError_X_pow_Icc_unit_le_half m hd)

/-! ### Exact `d = m - 1` Error Formulas and Denominator Sharpness -/

/-- **Exact degree-`(m - 1)` best uniform error of `X ^ m` on `[-1, 1]`**: for `1 ≤ m`,
`bestUniformError (-1) 1 (m - 1) (X ^ m) = 2⁻¹ ^ (m - 1)`. -/
theorem bestUniformError_X_pow_Icc_unit_pred {m : ℕ} (hm : 1 ≤ m) :
    bestUniformError (-1) 1 (m - 1)
        ((Polynomial.X ^ m : ℝ[X]).toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) =
      (2 : ℝ)⁻¹ ^ (m - 1) := by
  let f : C(Set.Icc (-1 : ℝ) 1, ℝ) :=
    (Polynomial.X ^ m : ℝ[X]).toContinuousMapOn (Set.Icc (-1 : ℝ) 1)
  have hmap_sub : ∀ q : ℝ[X],
      f - q.toContinuousMapOn (Set.Icc (-1 : ℝ) 1) =
        (Polynomial.X ^ m - q).toContinuousMapOn (Set.Icc (-1 : ℝ) 1) := fun q ↦ by
    change Polynomial.toContinuousMapOnAlgHom (Set.Icc (-1 : ℝ) 1) (Polynomial.X ^ m) -
      Polynomial.toContinuousMapOnAlgHom (Set.Icc (-1 : ℝ) 1) q = _
    rw [← map_sub]; rfl
  refine le_antisymm ?_ ?_
  · let pStar : ℝ[X] := Polynomial.X ^ m - monicChebyshevT m
    have hpStar_mem : pStar ∈ Polynomial.degreeLE ℝ ((m - 1 : ℕ) : WithBot ℕ) := by
      rw [Polynomial.mem_degreeLE]
      by_cases hsub : pStar = 0
      · rw [hsub, Polynomial.degree_zero]; exact bot_le
      · have hxm_monic : (Polynomial.X ^ m : ℝ[X]).Monic := Polynomial.monic_X_pow m
        have hxm_deg : (Polynomial.X ^ m : ℝ[X]).degree = (m : WithBot ℕ) := by simp
        have hT_monic := monic_monicChebyshevT m
        have hT_deg : (monicChebyshevT m).degree = (m : WithBot ℕ) := by
          rw [Polynomial.degree_eq_natDegree hT_monic.ne_zero, natDegree_monicChebyshevT]
        have hdeg_lt : pStar.degree < (m : WithBot ℕ) := by
          rw [← hxm_deg]
          exact Polynomial.degree_sub_lt_left (hxm_deg.trans hT_deg.symm) hxm_monic.ne_zero
            (hxm_monic.leadingCoeff.trans hT_monic.leadingCoeff.symm)
        rw [Polynomial.degree_eq_natDegree hsub] at hdeg_lt ⊢
        exact Nat.cast_le.mpr (Nat.le_sub_one_of_lt (Nat.cast_lt.mp hdeg_lt))
    calc bestUniformError (-1) 1 (m - 1) f
        ≤ ‖f - pStar.toContinuousMapOn (Set.Icc (-1 : ℝ) 1)‖ :=
          bestUniformError_le_of_mem_degreeLE f hpStar_mem
      _ = ‖(monicChebyshevT m).toContinuousMapOn (Set.Icc (-1 : ℝ) 1)‖ := by
          rw [hmap_sub, show Polynomial.X ^ m - pStar = monicChebyshevT m by simp [pStar]]
      _ = (2 : ℝ)⁻¹ ^ (m - 1) := norm_monicChebyshevT_Icc m
  · obtain ⟨p, hp, hp_err⟩ := exists_bestUniformApproximant (-1) 1 (m - 1) f
    have hp_deg_lt : p.degree < (Polynomial.X ^ m : ℝ[X]).degree := by
      rw [Polynomial.degree_X_pow]
      exact (Polynomial.mem_degreeLE.mp hp).trans_lt (by exact_mod_cast Nat.sub_lt hm zero_lt_one)
    have hq_monic : (Polynomial.X ^ m - p).Monic :=
      (Polynomial.monic_X_pow m).sub_of_left hp_deg_lt
    have hq_deg : (Polynomial.X ^ m - p).natDegree = m := by
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
      · simp
      · by_cases hp0 : p = 0
        · simp [hp0]; omega
        · rw [Polynomial.degree_eq_natDegree hp0, Polynomial.degree_X_pow] at hp_deg_lt
          simpa using Nat.cast_lt.mp hp_deg_lt
    calc (2 : ℝ)⁻¹ ^ (m - 1)
        = ‖(monicChebyshevT m).toContinuousMapOn (Set.Icc (-1 : ℝ) 1)‖ :=
          (norm_monicChebyshevT_Icc m).symm
      _ ≤ ‖(Polynomial.X ^ m - p).toContinuousMapOn (Set.Icc (-1 : ℝ) 1)‖ :=
          norm_monicChebyshevT_le_of_monic hm hq_monic hq_deg
      _ = ‖f - p.toContinuousMapOn (Set.Icc (-1 : ℝ) 1)‖ := by rw [hmap_sub]
      _ = bestUniformError (-1) 1 (m - 1) f := hp_err

/-- **Exact degree-`(m - 1)` best uniform error of `X ^ m` on `[-ρ, ρ]`**: for `0 < ρ` and
`1 ≤ m`, `bestUniformError (-ρ) ρ (m - 1) (X ^ m) = ρ ^ m * 2⁻¹ ^ (m - 1)`. -/
theorem bestUniformError_X_pow_Icc_pred {ρ : ℝ} (hρ : 0 < ρ) {m : ℕ} (hm : 1 ≤ m) :
    bestUniformError (-ρ) ρ (m - 1)
        ((Polynomial.X ^ m : ℝ[X]).toContinuousMapOn (Set.Icc (-ρ) ρ)) =
      ρ ^ m * (2 : ℝ)⁻¹ ^ (m - 1) := by
  rw [bestUniformError_X_pow_Icc_neg_self hρ m (m - 1),
    bestUniformError_X_pow_Icc_unit_pred hm]

/-- **Sharpness witness for the denominator `2 * m`**: at `m = 6` and `d = 5`, dropping the factor
of `2` from the exponent denominator produces an estimate strictly smaller than the true best
uniform error `2⁻¹ ^ 5 = 1 / 32`. -/
theorem bestUniformError_X_pow_six_Icc_unit_five_gt_two_mul_exp :
    2 * Real.exp (-((5 : ℝ) ^ 2) / (6 : ℝ)) <
      bestUniformError (-1) 1 5
        ((Polynomial.X ^ 6 : ℝ[X]).toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) := by
  have herr :
      bestUniformError (-1) 1 5
          ((Polynomial.X ^ 6 : ℝ[X]).toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) =
        (2 : ℝ)⁻¹ ^ 5 :=
    bestUniformError_X_pow_Icc_unit_pred (m := 6) (by decide)
  rw [herr]
  have hexp1 : (2718 / 1000 : ℝ) < Real.exp 1 := by
    linarith [Real.exp_one_gt_d9]
  have hpow25 : (64 : ℝ) ^ 6 < (Real.exp 1) ^ 25 := by
    have hnum : (64 : ℝ) ^ 6 < (2718 / 1000 : ℝ) ^ 25 := by norm_num
    exact hnum.trans (pow_lt_pow_left₀ hexp1 (by norm_num) (by norm_num))
  have hexp25 : (64 : ℝ) ^ 6 < Real.exp (25 : ℝ) := by
    rwa [← Real.exp_nat_mul, Nat.cast_ofNat, mul_one] at hpow25
  have h64_lt : (64 : ℝ) < Real.exp ((25 : ℝ) / 6) := by
    have h6 : (64 : ℝ) ^ 6 < (Real.exp ((25 : ℝ) / 6)) ^ 6 := by
      rwa [← Real.exp_nat_mul, show ((6 : ℕ) : ℝ) * ((25 : ℝ) / 6) = 25 by norm_num]
    exact lt_of_pow_lt_pow_left₀ 6 (Real.exp_pos _).le h6
  have hrecip : Real.exp (-((5 : ℝ) ^ 2) / (6 : ℝ)) < (64 : ℝ)⁻¹ := by
    rw [show -((5 : ℝ) ^ 2) / (6 : ℝ) = -((25 : ℝ) / 6) by norm_num, Real.exp_neg]
    exact inv_strictAnti₀ (by norm_num) h64_lt
  calc 2 * Real.exp (-((5 : ℝ) ^ 2) / (6 : ℝ))
      < 2 * (64 : ℝ)⁻¹ := by linarith
    _ = (2 : ℝ)⁻¹ ^ 5 := by norm_num

end Polynomial

end
