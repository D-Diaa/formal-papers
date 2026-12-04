module

public import PaperLib.Analysis.OrthogonalPolynomials.Jacobi
public import PaperLib.Analysis.OrthogonalPolynomials.JacobiZeros
public import Mathlib.LinearAlgebra.Lagrange

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Algebra.Polynomial

/-!
# Gauss–Jacobi Quadrature, Discrete Orthogonality, and Nodal-to-Modal Inversion

Develops the Jacobi weight `Polynomial.jacobiWeight`, squared `L²` norms `Polynomial.jacobiNormSq`
and their closed-form specializations, Gauss–Jacobi quadrature weights
`Polynomial.gaussJacobiWeight` with degree-`(2n - 1)` exactness and strict positivity, discrete
orthogonality of Jacobi polynomials on the Gauss–Jacobi nodes, unique Fourier–Jacobi polynomial
expansions, explicit nodal-to-modal matrix inversion (`Polynomial.gaussJacobiEvalMatrix` and
`Polynomial.gaussJacobiModalMatrix`), and invertibility of general Jacobi Vandermonde evaluation
matrices.

## Main declarations

* `Polynomial.jacobiWeight`, `Polynomial.jacobiWeight_def`, `Polynomial.jacobiWeight_pos`,
  `Polynomial.jacobiWeight_nonneg`, `Polynomial.continuousOn_jacobiWeight`.
* `Polynomial.jacobiNormSq`, `Polynomial.jacobiNormSq_def`, `Polynomial.jacobiNormSq_zero_eq`,
  `Polynomial.jacobiNormSq_eq`, `Polynomial.jacobiNormSq_pos`, `Polynomial.jacobiNormSq_ne_zero`,
  `Polynomial.jacobiNormSq_neg_self`, `Polynomial.jacobiNormSq_zero_zero`,
  `Polynomial.jacobiNormSq_one_one`.
* `Polynomial.gaussJacobiWeight`, `Polynomial.gaussJacobiWeight_def`,
  `Polynomial.integral_jacobiWeight_mul_eq_sum_gaussJacobiWeight`,
  `Polynomial.integral_jacobiWeight_mul_eq_sum_gaussJacobiWeight_of_natDegree_lt`,
  `Polynomial.gaussJacobiWeight_eq_integral_basis_sq`, `Polynomial.gaussJacobiWeight_pos`,
  `Polynomial.sum_gaussJacobiWeight`.
* `Polynomial.sum_gaussJacobiWeight_mul_jacobiPoly_mul`,
  `Polynomial.jacobiPoly_expansion_coeff_eq`, `Polynomial.poly_eq_sum_jacobiPoly`,
  `Polynomial.existsUnique_poly_eq_sum_jacobiPoly`,
  `Polynomial.lagrangeBasis_jacobiZero_eq_sum_jacobiPoly`,
  `Polynomial.gaussJacobiEvalMatrix`, `Polynomial.gaussJacobiEvalMatrix_apply`,
  `Polynomial.gaussJacobiModalMatrix`, `Polynomial.gaussJacobiModalMatrix_apply`,
  `Polynomial.gaussJacobiModalMatrix_mul_evalMatrix`,
  `Polynomial.gaussJacobiEvalMatrix_mul_modalMatrix`,
  `Polynomial.isUnit_jacobiEvalMatrix`.
* `Polynomial.gaussJacobiWeight_legendre_one`, `Polynomial.jacobiNormSq_one_one_zero`.
-/

public section

noncomputable section

open Finset MeasureTheory
open scoped Nat

namespace Polynomial

section WeightAndNorm

/-- The classical Jacobi weight function `w_{α, β}(x) = (1 - x) ^ α * (1 + x) ^ β`. -/
noncomputable def jacobiWeight (α β : ℝ) (x : ℝ) : ℝ :=
  (1 - x) ^ α * (1 + x) ^ β

/-- Definitional unfolding of `jacobiWeight`. -/
theorem jacobiWeight_def (α β x : ℝ) :
    jacobiWeight α β x = (1 - x) ^ α * (1 + x) ^ β :=
  (rfl)

/-- Strict positivity of the Jacobi weight on the open interval `(-1, 1)`. -/
theorem jacobiWeight_pos (α β : ℝ) {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    0 < jacobiWeight α β x :=
  mul_pos (Real.rpow_pos_of_pos (sub_pos.mpr hx.2) α)
    (Real.rpow_pos_of_pos (by linarith [hx.1]) β)

/-- Nonnegativity of the Jacobi weight on the closed interval `[-1, 1]`. -/
theorem jacobiWeight_nonneg (α β : ℝ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    0 ≤ jacobiWeight α β x :=
  mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hx.2) α)
    (Real.rpow_nonneg (by linarith [hx.1]) β)

/-- Continuity of the Jacobi weight on the open interval `(-1, 1)`. -/
theorem continuousOn_jacobiWeight (α β : ℝ) :
    ContinuousOn (jacobiWeight α β) (Set.Ioo (-1 : ℝ) 1) := by
  have h1 : ContinuousOn (fun x : ℝ ↦ (1 - x) ^ α) (Set.Ioo (-1 : ℝ) 1) :=
    (continuousOn_const.sub continuousOn_id).rpow_const fun x hx ↦
      Or.inl (by dsimp; linarith [hx.2])
  have h2 : ContinuousOn (fun x : ℝ ↦ (1 + x) ^ β) (Set.Ioo (-1 : ℝ) 1) :=
    (continuousOn_const.add continuousOn_id).rpow_const fun x hx ↦
      Or.inl (by dsimp; linarith [hx.1])
  exact h1.mul h2

/-- Squared `L²([-1, 1], w_{α, β})` norm of the `n`-th classical Jacobi polynomial
`jacobiPoly ℝ α β n`. -/
noncomputable def jacobiNormSq (α β : ℝ) (n : ℕ) : ℝ :=
  ∫ x in (-1 : ℝ)..1, jacobiWeight α β x * (jacobiPoly ℝ α β n).eval x ^ 2

/-- Definitional characterization of `jacobiNormSq`. -/
theorem jacobiNormSq_def (α β : ℝ) (n : ℕ) :
    jacobiNormSq α β n =
      ∫ x in (-1 : ℝ)..1, jacobiWeight α β x * (jacobiPoly ℝ α β n).eval x ^ 2 :=
  (rfl)

/-- Exact degree-zero squared `L²` norm `jacobiNormSq α β 0`, valid unconditionally for
`-1 < α` and `-1 < β`. -/
theorem jacobiNormSq_zero_eq {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) :
    jacobiNormSq α β 0 = 2 ^ (α + β + 1) * ProbabilityTheory.beta (α + 1) (β + 1) :=
  integral_jacobiPoly_zero_sq hα hβ

/-- Closed-form Gamma expression for `jacobiNormSq α β n` for `-1 < α`, `-1 < β`, and
`n ≠ 0 ∨ α + β + 1 ≠ 0`. -/
theorem jacobiNormSq_eq {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ)
    (hn : n ≠ 0 ∨ α + β + 1 ≠ 0) :
    jacobiNormSq α β n =
      2 ^ (α + β + 1) / (2 * n + α + β + 1) *
        (Real.Gamma (n + α + 1) * Real.Gamma (n + β + 1) /
          (Real.Gamma (n + α + β + 1) * (n ! : ℝ))) :=
  integral_jacobiPoly_sq hα hβ n hn

/-- Strict positivity of `jacobiNormSq α β n` for all `-1 < α`, `-1 < β`, and `n : ℕ`. -/
theorem jacobiNormSq_pos {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    0 < jacobiNormSq α β n := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [jacobiNormSq_zero_eq hα hβ, ProbabilityTheory.beta]
    exact mul_pos (Real.rpow_pos_of_pos two_pos _)
      (div_pos (mul_pos (Real.Gamma_pos_of_pos (by linarith))
        (Real.Gamma_pos_of_pos (by linarith)))
        (Real.Gamma_pos_of_pos (by linarith)))
  · rw [jacobiNormSq_eq hα hβ n (Or.inl hn)]
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero hn
    exact mul_pos
      (div_pos (Real.rpow_pos_of_pos two_pos _) (by linarith))
      (div_pos
        (mul_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos (by linarith)))
        (mul_pos (Real.Gamma_pos_of_pos (by linarith)) (Nat.cast_pos.mpr n.factorial_pos)))

/-- Nonvanishing of `jacobiNormSq α β n` for all `-1 < α`, `-1 < β`, and `n : ℕ`. -/
theorem jacobiNormSq_ne_zero {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    jacobiNormSq α β n ≠ 0 :=
  (jacobiNormSq_pos hα hβ n).ne'

/-- Closed-form squared `L²` norm for the anti-symmetric weight parameters `(-μ, μ)` with
`-1 < μ < 1`. -/
theorem jacobiNormSq_neg_self {μ : ℝ} (hμ1 : -1 < μ) (hμ2 : μ < 1) (n : ℕ) :
    jacobiNormSq (-μ) μ n =
      2 / (2 * (n : ℝ) + 1) *
        (Real.Gamma ((n : ℝ) + 1 - μ) * Real.Gamma ((n : ℝ) + 1 + μ) /
          ((n.factorial : ℝ) ^ 2)) := by
  rw [jacobiNormSq_eq (by linarith) hμ1 n (Or.inr (by ring_nf; norm_num)),
    show -μ + μ + 1 = (1 : ℝ) by ring, show 2 * (n : ℝ) + -μ + μ + 1 = 2 * (n : ℝ) + 1 by ring,
    show (n : ℝ) + -μ + 1 = (n : ℝ) + 1 - μ by ring,
    show (n : ℝ) + μ + 1 = (n : ℝ) + 1 + μ by ring,
    show (n : ℝ) + -μ + μ + 1 = (n : ℝ) + 1 by ring,
    Real.rpow_one, Real.Gamma_nat_eq_factorial, sq]

/-- Closed-form Legendre squared `L²` norm `jacobiNormSq 0 0 n = 2 / (2 * n + 1)`. -/
theorem jacobiNormSq_zero_zero (n : ℕ) :
    jacobiNormSq 0 0 n = 2 / (2 * (n : ℝ) + 1) := by
  have h := jacobiNormSq_neg_self (μ := 0) (by norm_num) (by norm_num) n
  have hfac : ((n.factorial : ℝ) ^ 2) ≠ 0 :=
    pow_ne_zero 2 (Nat.cast_ne_zero.mpr n.factorial_ne_zero)
  simpa only [neg_zero, sub_zero, add_zero, Real.Gamma_nat_eq_factorial, ← sq, div_self hfac,
    mul_one] using h

/-- Closed-form `(1, 1)` Jacobi squared `L²` norm
`jacobiNormSq 1 1 n = 8 * (n + 1) / ((2 * n + 3) * (n + 2))`. -/
theorem jacobiNormSq_one_one (n : ℕ) :
    jacobiNormSq 1 1 n = 8 * ((n : ℝ) + 1) / ((2 * (n : ℝ) + 3) * ((n : ℝ) + 2)) := by
  rw [jacobiNormSq_eq (by norm_num) (by norm_num) n (Or.inr (by norm_num))]
  have hΓ1 : Real.Gamma ((n : ℝ) + 1 + 1) = ((n : ℝ) + 1) * (n ! : ℝ) := by
    rw [show (n : ℝ) + 1 + 1 = ((n + 1 : ℕ) : ℝ) + 1 by push_cast; ring,
      Real.Gamma_nat_eq_factorial, Nat.factorial_succ]; push_cast; ring
  have hΓ2 : Real.Gamma ((n : ℝ) + 1 + 1 + 1) = ((n : ℝ) + 2) * ((n : ℝ) + 1) * (n ! : ℝ) := by
    rw [show (n : ℝ) + 1 + 1 + 1 = ((n + 2 : ℕ) : ℝ) + 1 by push_cast; ring,
      Real.Gamma_nat_eq_factorial, Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
  have hfac : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  rw [show (2 : ℝ) ^ ((1 : ℝ) + 1 + 1) = 8 by norm_num, hΓ1, hΓ2,
    show 2 * (n : ℝ) + 1 + 1 + 1 = 2 * (n : ℝ) + 3 by ring]
  field_simp [hfac, (by positivity : ((n : ℝ) + 1) ≠ 0), (by positivity : ((n : ℝ) + 2) ≠ 0),
    (by positivity : 2 * (n : ℝ) + 3 ≠ 0)]

end WeightAndNorm

section GaussJacobiQuadrature

private lemma integral_jacobiWeight_mul_pos_of_nonneg_on_Ioo {α β : ℝ} (hα : -1 < α)
    (hβ : -1 < β) {f : ℝ → ℝ} (hfcont : Continuous f)
    (hfnonneg : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, 0 ≤ f x)
    (hfpos : ∃ c ∈ Set.Ioo (-1 : ℝ) 1, 0 < f c) :
    0 < ∫ x in (-1 : ℝ)..1, jacobiWeight α β x * f x := by
  let g : ℝ → ℝ := fun x ↦ jacobiWeight α β x * f x
  have hint : IntervalIntegrable g volume (-1) 1 :=
    intervalIntegrable_jacobiWeight_mul hα hβ hfcont.continuousOn
  have hnonneg : 0 ≤ᵐ[volume.restrict (Set.uIoc (-1 : ℝ) 1)] g := by
    rw [Filter.EventuallyLE, Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    refine ae_restrict_of_ae_eq_of_ae_restrict Ioo_ae_eq_Ioc ?_
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards with x hx
    exact mul_nonneg (jacobiWeight_pos α β hx).le (hfnonneg x hx)
  rw [intervalIntegral.integral_pos_iff_support_of_nonneg_ae' hnonneg hint]
  refine ⟨by norm_num, ?_⟩
  rcases hfpos with ⟨c, hc, hfc⟩
  have hgcont : ContinuousOn g (Set.Ioo (-1 : ℝ) 1) :=
    (continuousOn_jacobiWeight α β).mul hfcont.continuousOn
  let U : Set ℝ := Set.Ioo (-1 : ℝ) 1 ∩ g ⁻¹' Set.Ioi 0
  have hUopen : IsOpen U := hgcont.isOpen_inter_preimage isOpen_Ioo isOpen_Ioi
  have hUne : U.Nonempty := ⟨c, hc, mul_pos (jacobiWeight_pos α β hc) hfc⟩
  have hUsub : U ⊆ Function.support g ∩ Set.Ioc (-1 : ℝ) 1 := fun x hx ↦
    ⟨Function.mem_support.mpr (ne_of_gt hx.2), Set.Ioo_subset_Ioc_self hx.1⟩
  exact (hUopen.measure_pos volume hUne).trans_le (measure_mono hUsub)

/-- The `j`-th Gauss–Jacobi quadrature weight on `n` nodes, defined as the weighted integral
of the `j`-th Lagrange basis polynomial on the Jacobi zeros `jacobiZero α β n`. -/
noncomputable def gaussJacobiWeight (α β : ℝ) (n : ℕ) (j : Fin n) : ℝ :=
  ∫ x in (-1 : ℝ)..1,
    jacobiWeight α β x * (Lagrange.basis Finset.univ (jacobiZero α β n) j).eval x

/-- Definitional characterization of `gaussJacobiWeight`. -/
theorem gaussJacobiWeight_def (α β : ℝ) (n : ℕ) (j : Fin n) :
    gaussJacobiWeight α β n j =
      ∫ x in (-1 : ℝ)..1,
        jacobiWeight α β x * (Lagrange.basis Finset.univ (jacobiZero α β n) j).eval x :=
  (rfl)

/-- **Gauss–Jacobi quadrature exactness**: for `-1 < α`, `-1 < β`, and any real polynomial `p` of
degree `< 2 * n`, the weighted integral of `p` against `jacobiWeight α β` equals the `n`-point
Gauss–Jacobi quadrature sum on `jacobiZero α β n`. -/
theorem integral_jacobiWeight_mul_eq_sum_gaussJacobiWeight {α β : ℝ} (hα : -1 < α)
    (hβ : -1 < β) (n : ℕ) {p : ℝ[X]} (hp : p.degree < (2 * n : ℕ)) :
    ∫ x in (-1 : ℝ)..1, jacobiWeight α β x * p.eval x =
      ∑ j : Fin n, gaussJacobiWeight α β n j * p.eval (jacobiZero α β n j) := by
  let P := jacobiPoly ℝ α β n
  have hPne : P ≠ 0 := jacobiPoly_ne_zero_of_gt_neg_one hα β n
  have hPdeg : P.degree = (n : ℕ) := by
    rw [degree_eq_natDegree hPne, natDegree_jacobiPoly_of_gt_neg_one hα hβ n]
  let q := p / P
  let r := p % P
  have hp_div : P * q + r = p := EuclideanDomain.div_add_mod p P
  have hr_deg : r.degree < (n : ℕ) := by
    simpa [hPdeg] using degree_mod_lt p hPne
  have hq_deg : q.degree < (n : ℕ) := by
    by_cases hq0 : q = 0
    · simp [hq0]
    · have hPq_eq : P * q = p - r := eq_sub_of_add_eq hp_div
      have hr2n : r.degree < (2 * n : ℕ) :=
        lt_of_lt_of_le hr_deg (by exact_mod_cast (by omega : n ≤ 2 * n))
      have hPq_lt : (P * q).degree < (2 * n : ℕ) := by
        rw [hPq_eq]
        exact (degree_sub_le p r).trans_lt (max_lt hp hr2n)
      rw [degree_mul, hPdeg, degree_eq_natDegree hq0] at hPq_lt
      have hnat : n + q.natDegree < 2 * n := by exact_mod_cast hPq_lt
      rw [degree_eq_natDegree hq0]
      exact_mod_cast (by omega : q.natDegree < n)
  have hPq_int : ∫ x in (-1 : ℝ)..1, jacobiWeight α β x * (P * q).eval x = 0 := by
    have hcongr : (fun x ↦ jacobiWeight α β x * (P * q).eval x) =
        fun x ↦ (1 - x) ^ α * (1 + x) ^ β * q.eval x * P.eval x := by
      ext x; simp only [jacobiWeight_def, eval_mul]; ring
    rw [hcongr]
    exact integral_jacobiWeight_mul_poly_eq_zero hα hβ n hq_deg
  have hinj : Set.InjOn (jacobiZero α β n) (Finset.univ : Finset (Fin n)) :=
    (strictMono_jacobiZero hα hβ n).injective.injOn
  have hr_interp : r = ∑ j : Fin n,
      C (p.eval (jacobiZero α β n j)) * Lagrange.basis Finset.univ (jacobiZero α β n) j := by
    have hr_card : r.degree < #(Finset.univ : Finset (Fin n)) := by simpa using hr_deg
    rw [Lagrange.eq_interpolate_of_eval_eq (fun j ↦ p.eval (jacobiZero α β n j)) hinj hr_card]
    · rfl
    · intro j _
      have hev := congrArg (eval (jacobiZero α β n j)) hp_div
      simp only [eval_add, eval_mul, P, eval_jacobiZero hα hβ n j, zero_mul, zero_add] at hev
      exact hev
  have hsplit : (fun x ↦ jacobiWeight α β x * p.eval x) =
      fun x ↦ jacobiWeight α β x * (P * q).eval x + jacobiWeight α β x * r.eval x := by
    ext x; rw [← hp_div, eval_add, mul_add]
  have hintPq : IntervalIntegrable (fun x ↦ jacobiWeight α β x * (P * q).eval x) volume (-1) 1 :=
    intervalIntegrable_jacobiWeight_mul hα hβ (P * q).continuous.continuousOn
  have hintr : IntervalIntegrable (fun x ↦ jacobiWeight α β x * r.eval x) volume (-1) 1 :=
    intervalIntegrable_jacobiWeight_mul hα hβ r.continuous.continuousOn
  rw [hsplit, intervalIntegral.integral_add hintPq hintr, hPq_int, zero_add]
  have hr_fun : (fun x ↦ jacobiWeight α β x * r.eval x) =
      fun x ↦ ∑ j : Fin n, p.eval (jacobiZero α β n j) *
        (jacobiWeight α β x * (Lagrange.basis Finset.univ (jacobiZero α β n) j).eval x) := by
    ext x
    rw [hr_interp, eval_finsetSum, mul_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    simp only [eval_mul, eval_C]; ring
  rw [hr_fun, intervalIntegral.integral_finsetSum]
  · refine sum_congr rfl fun j _ ↦ ?_
    rw [intervalIntegral.integral_const_mul, ← gaussJacobiWeight_def, mul_comm]
  · intro j _
    exact (intervalIntegrable_jacobiWeight_mul hα hβ
      (Lagrange.basis Finset.univ (jacobiZero α β n) j).continuous.continuousOn).const_mul _

/-- Convenience corollary of `integral_jacobiWeight_mul_eq_sum_gaussJacobiWeight` phrased via
`Polynomial.natDegree` (note `p.natDegree < 2 * n` automatically implies `0 < n`). -/
theorem integral_jacobiWeight_mul_eq_sum_gaussJacobiWeight_of_natDegree_lt {α β : ℝ}
    (hα : -1 < α) (hβ : -1 < β) {n : ℕ} {p : ℝ[X]} (hp : p.natDegree < 2 * n) :
    ∫ x in (-1 : ℝ)..1, jacobiWeight α β x * p.eval x =
      ∑ j : Fin n, gaussJacobiWeight α β n j * p.eval (jacobiZero α β n j) :=
  integral_jacobiWeight_mul_eq_sum_gaussJacobiWeight hα hβ n
    (lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast hp))

/-- Every Gauss–Jacobi quadrature weight equals the weighted `L²` norm squared of the
corresponding Lagrange basis polynomial on `jacobiZero α β n`. -/
theorem gaussJacobiWeight_eq_integral_basis_sq {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (n : ℕ) (j : Fin n) :
    gaussJacobiWeight α β n j =
      ∫ x in (-1 : ℝ)..1,
        jacobiWeight α β x * (Lagrange.basis Finset.univ (jacobiZero α β n) j).eval x ^ 2 := by
  let L := Lagrange.basis Finset.univ (jacobiZero α β n) j
  have hinj : Set.InjOn (jacobiZero α β n) (Finset.univ : Finset (Fin n)) :=
    (strictMono_jacobiZero hα hβ n).injective.injOn
  have hLdeg : L.degree = ((n - 1 : ℕ) : WithBot ℕ) := by
    simpa [L] using Lagrange.degree_basis hinj (mem_univ j)
  have hdeg : (L ^ 2).degree < (2 * n : ℕ) := by
    have hn : 0 < n := Fin.pos j
    rw [sq, degree_mul, hLdeg]
    exact_mod_cast (by omega : (n - 1) + (n - 1) < 2 * n)
  have hquad := integral_jacobiWeight_mul_eq_sum_gaussJacobiWeight hα hβ n hdeg
  have heval : (fun x ↦ jacobiWeight α β x * (L ^ 2).eval x) =
      fun x ↦ jacobiWeight α β x * L.eval x ^ 2 := by
    ext x; simp [eval_pow]
  rw [heval] at hquad
  rw [hquad, Finset.sum_eq_single j]
  · simp [L, eval_pow, Lagrange.eval_basis_self hinj (mem_univ j)]
  · intro i _ hij
    rw [eval_pow, Lagrange.eval_basis_of_ne hij.symm (mem_univ i), zero_pow two_ne_zero, mul_zero]
  · intro hj; exact absurd (mem_univ j) hj

/-- Strict positivity of every Gauss–Jacobi quadrature weight for `-1 < α` and `-1 < β`. -/
theorem gaussJacobiWeight_pos {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ) (j : Fin n) :
    0 < gaussJacobiWeight α β n j := by
  rw [gaussJacobiWeight_eq_integral_basis_sq hα hβ n j]
  let L := Lagrange.basis Finset.univ (jacobiZero α β n) j
  have hinj : Set.InjOn (jacobiZero α β n) (Finset.univ : Finset (Fin n)) :=
    (strictMono_jacobiZero hα hβ n).injective.injOn
  refine integral_jacobiWeight_mul_pos_of_nonneg_on_Ioo hα hβ (L.continuous.pow 2)
    (fun x _ ↦ sq_nonneg _) ⟨jacobiZero α β n j, jacobiZero_mem_Ioo hα hβ n j, ?_⟩
  rw [Lagrange.eval_basis_self hinj (mem_univ j)]
  norm_num

/-- The sum of the `n` Gauss–Jacobi quadrature weights equals the total weight mass
`jacobiNormSq α β 0` whenever `0 < n`. -/
theorem sum_gaussJacobiWeight {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) {n : ℕ} (hn : 0 < n) :
    ∑ j : Fin n, gaussJacobiWeight α β n j = jacobiNormSq α β 0 := by
  have h1deg : (1 : ℝ[X]).degree < (2 * n : ℕ) := by
    rw [degree_one]
    exact_mod_cast (by omega : 0 < 2 * n)
  have hquad := integral_jacobiWeight_mul_eq_sum_gaussJacobiWeight hα hβ n h1deg
  simpa [jacobiNormSq_def, jacobiPoly_zero] using hquad.symm

end GaussJacobiQuadrature

section DiscreteOrthogonalityAndModalInversion

/-- **Discrete orthogonality** of classical Jacobi polynomials of degrees `< n` with respect to
the `n`-point Gauss–Jacobi quadrature weights and nodes. -/
theorem sum_gaussJacobiWeight_mul_jacobiPoly_mul {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    {n m k : ℕ} (hm : m < n) (hk : k < n) :
    ∑ j : Fin n, gaussJacobiWeight α β n j *
        (jacobiPoly ℝ α β m).eval (jacobiZero α β n j) *
        (jacobiPoly ℝ α β k).eval (jacobiZero α β n j) =
      if m = k then jacobiNormSq α β m else 0 := by
  let P := jacobiPoly ℝ α β m
  let Q := jacobiPoly ℝ α β k
  have hdeg : (P * Q).degree < (2 * n : ℕ) := by
    refine (degree_mul_le P Q).trans_lt ?_
    have hP : P.degree ≤ (m : ℕ) := degree_jacobiPoly_le ℝ α β m
    have hQ : Q.degree ≤ (k : ℕ) := degree_jacobiPoly_le ℝ α β k
    exact (add_le_add hP hQ).trans_lt (by exact_mod_cast (by omega : m + k < 2 * n))
  have hquad := integral_jacobiWeight_mul_eq_sum_gaussJacobiWeight hα hβ n hdeg
  have hsum : ∑ j : Fin n, gaussJacobiWeight α β n j *
      P.eval (jacobiZero α β n j) * Q.eval (jacobiZero α β n j) =
      ∫ x in (-1 : ℝ)..1, jacobiWeight α β x * (P * Q).eval x := by
    rw [hquad]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [eval_mul, mul_assoc]
  rw [hsum]
  split_ifs with hmk
  · subst hmk
    simp [jacobiNormSq_def, P, Q, sq]
  · have hcongr : (fun x ↦ jacobiWeight α β x * (P * Q).eval x) =
        fun x ↦ (1 - x) ^ α * (1 + x) ^ β * P.eval x * Q.eval x := by
      ext x; simp [jacobiWeight_def, eval_mul, mul_assoc]
    rw [hcongr]
    exact integral_jacobiPoly_mul_eq_zero hα hβ hmk

/-- Explicit Fourier–Jacobi integral formula for the coefficients of any finite Jacobi expansion
`p = ∑ k : Fin n, C (c k) * jacobiPoly ℝ α β k`. -/
theorem jacobiPoly_expansion_coeff_eq {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) {n : ℕ}
    {p : ℝ[X]} {c : Fin n → ℝ} (hp : p = ∑ k : Fin n, C (c k) * jacobiPoly ℝ α β k)
    (k : Fin n) :
    c k = (jacobiNormSq α β k)⁻¹ *
      ∫ x in (-1 : ℝ)..1, jacobiWeight α β x * p.eval x * (jacobiPoly ℝ α β k).eval x := by
  have hint_eq : ∫ x in (-1 : ℝ)..1,
      jacobiWeight α β x * p.eval x * (jacobiPoly ℝ α β k).eval x =
      c k * jacobiNormSq α β k := by
    have hfun : (fun x ↦ jacobiWeight α β x * p.eval x * (jacobiPoly ℝ α β k).eval x) =
        fun x ↦ ∑ j : Fin n, c j *
          ((1 - x) ^ α * (1 + x) ^ β * (jacobiPoly ℝ α β j).eval x *
            (jacobiPoly ℝ α β k).eval x) := by
      ext x
      rw [hp, eval_finsetSum, mul_sum, sum_mul]
      refine sum_congr rfl fun j _ ↦ ?_
      simp only [eval_mul, eval_C, jacobiWeight_def]
      ring
    rw [hfun, intervalIntegral.integral_finsetSum]
    · rw [Finset.sum_eq_single k]
      · rw [intervalIntegral.integral_const_mul, jacobiNormSq_def]
        congr 1
        refine intervalIntegral.integral_congr fun x _ ↦ ?_
        simp [jacobiWeight_def, sq, mul_assoc]
      · intro j _ hjk
        rw [intervalIntegral.integral_const_mul,
          integral_jacobiPoly_mul_eq_zero hα hβ (Fin.val_ne_of_ne hjk), mul_zero]
      · intro hk; exact absurd (mem_univ k) hk
    · intro j _
      exact (intervalIntegrable_one_sub_rpow_mul_one_add_rpow_mul_jacobi hα hβ j k).const_mul _
  rw [hint_eq, ← mul_assoc, mul_comm (jacobiNormSq α β k)⁻¹ (c k), mul_assoc,
    inv_mul_cancel₀ (jacobiNormSq_ne_zero hα hβ k), mul_one]

private lemma exists_poly_eq_sum_jacobiPoly {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) :
    ∀ (n : ℕ) (p : ℝ[X]), p.degree < (n : ℕ) →
      ∃ c : Fin n → ℝ, p = ∑ k : Fin n, C (c k) * jacobiPoly ℝ α β k := by
  intro n
  induction n with
  | zero =>
    intro p hp
    have hp0 : p = 0 := by
      by_contra hne
      rw [degree_eq_natDegree hne] at hp
      exact Nat.not_lt_zero p.natDegree (by exact_mod_cast hp)
    exact ⟨Fin.elim0, by simp [hp0]⟩
  | succ n ih =>
    intro p hp
    let P := jacobiPoly ℝ α β n
    have hPnd : P.natDegree = n := natDegree_jacobiPoly_of_gt_neg_one hα hβ n
    have hPcoeff : P.coeff n ≠ 0 := by
      rw [← hPnd]; exact leadingCoeff_ne_zero.mpr (jacobiPoly_ne_zero_of_gt_neg_one hα β n)
    let a := p.coeff n / P.coeff n
    let q := p - C a * P
    have hp_le : p.natDegree ≤ n := by
      by_cases hp0 : p = 0
      · simp [hp0]
      · rw [degree_eq_natDegree hp0] at hp
        have hlt : p.natDegree < n + 1 := by exact_mod_cast hp
        omega
    have hq_le : q.natDegree ≤ n :=
      natDegree_sub_le_iff_left ((natDegree_C_mul_le a P).trans hPnd.le) |>.mpr hp_le
    have hq_coeff : q.coeff n = 0 := by
      simp only [q, a, coeff_sub, coeff_C_mul, div_mul_cancel₀ _ hPcoeff, sub_self]
    have hq_deg : q.degree < (n : ℕ) := by
      by_cases hq0 : q = 0
      · simp [hq0]
      · have hq_lt : q.natDegree < n := lt_of_le_of_ne hq_le fun heq ↦
          leadingCoeff_ne_zero.mpr hq0 (by rw [leadingCoeff, heq]; exact hq_coeff)
        rw [degree_eq_natDegree hq0]; exact_mod_cast hq_lt
    rcases ih q hq_deg with ⟨c₀, hq_sum⟩
    refine ⟨Fin.snoc c₀ a, ?_⟩
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last]
    rw [← hq_sum]; simp [q, P]

/-- Explicit Fourier–Jacobi basis expansion of any polynomial `p : ℝ[X]` of degree `< n` in terms
of `jacobiPoly ℝ α β k` (`k : Fin n`). -/
theorem poly_eq_sum_jacobiPoly {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ)
    {p : ℝ[X]} (hp : p.degree < (n : ℕ)) :
    p = ∑ k : Fin n,
      C ((jacobiNormSq α β k)⁻¹ *
        ∫ x in (-1 : ℝ)..1, jacobiWeight α β x * p.eval x * (jacobiPoly ℝ α β k).eval x) *
      jacobiPoly ℝ α β k := by
  rcases exists_poly_eq_sum_jacobiPoly hα hβ n p hp with ⟨c, hc⟩
  conv_lhs => rw [hc]
  exact sum_congr rfl fun k _ ↦ by rw [jacobiPoly_expansion_coeff_eq hα hβ hc k]

/-- Existence and uniqueness of the Jacobi polynomial expansion for every `p : ℝ[X]` of degree
`< n`. The unique coefficients are given explicitly by `jacobiPoly_expansion_coeff_eq`. -/
theorem existsUnique_poly_eq_sum_jacobiPoly {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ)
    {p : ℝ[X]} (hp : p.degree < (n : ℕ)) :
    ∃! c : Fin n → ℝ, p = ∑ k : Fin n, C (c k) * jacobiPoly ℝ α β k :=
  ⟨fun k ↦ (jacobiNormSq α β k)⁻¹ *
      ∫ x in (-1 : ℝ)..1, jacobiWeight α β x * p.eval x * (jacobiPoly ℝ α β k).eval x,
    poly_eq_sum_jacobiPoly hα hβ n hp,
    fun _ hc ↦ _root_.funext fun k ↦ jacobiPoly_expansion_coeff_eq hα hβ hc k⟩

/-- Explicit Jacobi-basis expansion of the `j`-th Lagrange basis polynomial on the Gauss–Jacobi
nodes `jacobiZero α β n`. -/
theorem lagrangeBasis_jacobiZero_eq_sum_jacobiPoly {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (n : ℕ) (j : Fin n) :
    Lagrange.basis Finset.univ (jacobiZero α β n) j =
      ∑ k : Fin n,
        C ((jacobiNormSq α β k)⁻¹ * gaussJacobiWeight α β n j *
          (jacobiPoly ℝ α β k).eval (jacobiZero α β n j)) *
        jacobiPoly ℝ α β k := by
  let L := Lagrange.basis Finset.univ (jacobiZero α β n) j
  have hinj : Set.InjOn (jacobiZero α β n) (Finset.univ : Finset (Fin n)) :=
    (strictMono_jacobiZero hα hβ n).injective.injOn
  have hLdeg : L.degree = ((n - 1 : ℕ) : WithBot ℕ) := by
    simpa [L] using Lagrange.degree_basis hinj (mem_univ j)
  have hL_lt : L.degree < (n : ℕ) := by
    have hn : 0 < n := Fin.pos j
    rw [hLdeg]; exact_mod_cast (by omega : n - 1 < n)
  change L = _
  rw [poly_eq_sum_jacobiPoly hα hβ n hL_lt]
  refine sum_congr rfl fun k _ ↦ ?_
  have hprod_deg : (L * jacobiPoly ℝ α β k).degree < (2 * n : ℕ) := by
    refine (degree_mul_le L _).trans_lt ?_
    have hk_le : (jacobiPoly ℝ α β k).degree ≤ ((k : ℕ) : WithBot ℕ) :=
      degree_jacobiPoly_le ℝ α β k
    exact (add_le_add hLdeg.le hk_le).trans_lt
      (by exact_mod_cast (by omega : (n - 1) + k.val < 2 * n))
  have hquad := integral_jacobiWeight_mul_eq_sum_gaussJacobiWeight hα hβ n hprod_deg
  have hint_eq : ∫ x in (-1 : ℝ)..1,
      jacobiWeight α β x * L.eval x * (jacobiPoly ℝ α β k).eval x =
      gaussJacobiWeight α β n j * (jacobiPoly ℝ α β k).eval (jacobiZero α β n j) := by
    have hfun : (fun x ↦ jacobiWeight α β x * L.eval x * (jacobiPoly ℝ α β k).eval x) =
        fun x ↦ jacobiWeight α β x * (L * jacobiPoly ℝ α β k).eval x := by
      ext x; simp [eval_mul, mul_assoc]
    rw [hfun, hquad, Finset.sum_eq_single j]
    · simp [L, eval_mul, Lagrange.eval_basis_self hinj (mem_univ j)]
    · intro i _ hij; simp [L, eval_mul, Lagrange.eval_basis_of_ne hij.symm (mem_univ i)]
    · intro hj; exact absurd (mem_univ j) hj
  rw [hint_eq, mul_assoc]

/-- The `n × n` Gauss–Jacobi evaluation (modal-to-nodal) matrix with `(i, k)` entry
`(jacobiPoly ℝ α β k).eval (jacobiZero α β n i)`. -/
noncomputable def gaussJacobiEvalMatrix (α β : ℝ) (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i k ↦ (jacobiPoly ℝ α β k).eval (jacobiZero α β n i)

@[simp]
theorem gaussJacobiEvalMatrix_apply (α β : ℝ) (n : ℕ) (i k : Fin n) :
    gaussJacobiEvalMatrix α β n i k = (jacobiPoly ℝ α β k).eval (jacobiZero α β n i) :=
  (rfl)

/-- The `n × n` explicit Gauss–Jacobi nodal-to-modal transform matrix with `(k, j)` entry
`(jacobiNormSq α β k)⁻¹ * gaussJacobiWeight α β n j * P_k(x_j)`. -/
noncomputable def gaussJacobiModalMatrix (α β : ℝ) (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun k j ↦
    (jacobiNormSq α β k)⁻¹ * gaussJacobiWeight α β n j *
      (jacobiPoly ℝ α β k).eval (jacobiZero α β n j)

@[simp]
theorem gaussJacobiModalMatrix_apply (α β : ℝ) (n : ℕ) (k j : Fin n) :
    gaussJacobiModalMatrix α β n k j =
      (jacobiNormSq α β k)⁻¹ * gaussJacobiWeight α β n j *
        (jacobiPoly ℝ α β k).eval (jacobiZero α β n j) :=
  (rfl)

/-- Left inverse identity `gaussJacobiModalMatrix α β n * gaussJacobiEvalMatrix α β n = 1`. -/
theorem gaussJacobiModalMatrix_mul_evalMatrix {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (n : ℕ) :
    gaussJacobiModalMatrix α β n * gaussJacobiEvalMatrix α β n = 1 := by
  ext m k
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hsum : ∑ j : Fin n, gaussJacobiModalMatrix α β n m j * gaussJacobiEvalMatrix α β n j k =
      (jacobiNormSq α β m)⁻¹ * ∑ j : Fin n, gaussJacobiWeight α β n j *
        (jacobiPoly ℝ α β m).eval (jacobiZero α β n j) *
        (jacobiPoly ℝ α β k).eval (jacobiZero α β n j) := by
    rw [mul_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    simp only [gaussJacobiModalMatrix_apply, gaussJacobiEvalMatrix_apply]; ring
  rw [hsum, sum_gaussJacobiWeight_mul_jacobiPoly_mul hα hβ m.isLt k.isLt]
  by_cases hmk : m = k
  · subst hmk; simp [inv_mul_cancel₀ (jacobiNormSq_ne_zero hα hβ m)]
  · simp [hmk, Fin.val_ne_of_ne hmk]

/-- Right inverse identity `gaussJacobiEvalMatrix α β n * gaussJacobiModalMatrix α β n = 1`. -/
theorem gaussJacobiEvalMatrix_mul_modalMatrix {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (n : ℕ) :
    gaussJacobiEvalMatrix α β n * gaussJacobiModalMatrix α β n = 1 :=
  mul_eq_one_comm.mp (gaussJacobiModalMatrix_mul_evalMatrix hα hβ n)

/-- Invertibility of the Jacobi Vandermonde evaluation matrix on any `n` distinct real nodes
`x : Fin n → ℝ` for `-1 < α` and `-1 < β`. -/
theorem isUnit_jacobiEvalMatrix {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) {n : ℕ}
    {x : Fin n → ℝ} (hx : Function.Injective x) :
    IsUnit (Matrix.of fun i k : Fin n ↦ (jacobiPoly ℝ α β k).eval (x i)) := by
  let M : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i k ↦ (jacobiPoly ℝ α β k).eval (x i)
  let N : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun k j ↦ (jacobiNormSq α β k)⁻¹ *
      ∫ t in (-1 : ℝ)..1, jacobiWeight α β t *
        (Lagrange.basis Finset.univ x j).eval t * (jacobiPoly ℝ α β k).eval t
  have hMN : M * N = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hLdeg : (Lagrange.basis Finset.univ x j).degree < (n : ℕ) := by
      have hn : 0 < n := Fin.pos j
      have hd := Lagrange.degree_basis hx.injOn (mem_univ j)
      simp only [card_univ, Fintype.card_fin] at hd
      rw [hd]; exact_mod_cast (by omega : n - 1 < n)
    have hev := congrArg (eval (x i)) (poly_eq_sum_jacobiPoly hα hβ n hLdeg)
    rw [eval_finsetSum] at hev
    have hsum : ∑ k : Fin n, M i k * N k j = (Lagrange.basis Finset.univ x j).eval (x i) := by
      rw [hev]
      refine sum_congr rfl fun k _ ↦ ?_
      simp only [M, N, Matrix.of_apply, eval_mul, eval_C]; ring
    rw [hsum]
    split_ifs with hij
    · subst hij; exact Lagrange.eval_basis_self hx.injOn (mem_univ i)
    · exact Lagrange.eval_basis_of_ne (Ne.symm hij) (mem_univ i)
  exact ⟨⟨M, N, hMN, mul_eq_one_comm.mp hMN⟩, rfl⟩

end DiscreteOrthogonalityAndModalInversion

section Witnesses

/-- Concrete witness: the unique `1`-point Gauss–Legendre quadrature weight equals `2`. -/
theorem gaussJacobiWeight_legendre_one : gaussJacobiWeight 0 0 1 0 = 2 := by
  have h := sum_gaussJacobiWeight (α := 0) (β := 0) (by norm_num) (by norm_num) Nat.zero_lt_one
  rw [Fin.sum_univ_one, jacobiNormSq_zero_zero] at h
  norm_num at h; exact h

/-- Concrete witness: `jacobiNormSq 1 1 0 = 4 / 3`. -/
theorem jacobiNormSq_one_one_zero : jacobiNormSq 1 1 0 = 4 / 3 := by
  rw [jacobiNormSq_one_one]; norm_num

end Witnesses

end Polynomial
