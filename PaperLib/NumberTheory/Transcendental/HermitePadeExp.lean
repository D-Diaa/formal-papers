module

public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# General Hermite–Mahler Exponential Padé Approximation System

This module develops the simultaneous Hermite–Mahler Padé approximation system for the
exponential function at general real nodes $\alpha : \mathrm{Fin}\,(m + 1) \to \mathbb{R}$ with
multiplicity weights $\ell : \mathrm{Fin}\,(m + 1) \to \mathbb{N}$ (total weight
$L = \sum_j \ell_j$) and specializes it to equispaced rational grids $\alpha_s = s / n$, under
standard Lean axioms.

## Main declarations

* `Real.hermitePadeShiftNodes`, `Polynomial.hermitePadeOmega`, `Polynomial.hermitePadePoly`:
  shifted nodes $s \mapsto \alpha_s - \alpha_j$, generating polynomial
  $\Omega(X) = \prod_s (\alpha_s - X)^{\ell_s}$, and Padé polynomials
  $P_j(t) = \sum_{i=0}^L \Omega^{(i)}(\alpha_j) t^{L-i}$ with exact degree $L - \ell_j$ and
  nonvanishing leading coefficient for injective nodes.
* `Real.hermitePadeRemainder`, `Real.hermitePadeRemainder_eq_integral`,
  `Real.exists_pos_abs_hermitePadeRemainder_le`, `Polynomial.eval_hermitePadePoly_eq_integral`:
  linear-form remainders $R_j(t) = \exp((\alpha_j - \alpha_0) t) P_0(t) - P_j(t)$, Hermite's
  interval-integral representation on $(\alpha_0)..(\alpha_j)$, local vanishing bound
  $|R_j(t)| \le C |t|^{L+1}$ on $[-1, 1]$, and Laplace integral representation on
  $\mathrm{Set.Ioi}\, 0$ for $0 < t$.
* `Real.hermitePadeRedWeight`, `Polynomial.hermitePadePolyMatrix`,
  `Polynomial.eq_monomial_of_abs_eval_le_pow`, `Polynomial.det_hermitePadePolyMatrix`,
  `Polynomial.det_map_eval_hermitePadePolyMatrix_ne_zero`: reduced weight profiles
  $\ell^{(u)}$, polynomial Padé determinant $\det(P_{u,j}(t)) = C_0 t^{m L}$, and nonvanishing
  at every $t \ne 0$ for injective nodes.
* `Real.ratGridNodes`, `Real.uniformRedWeight`, `Polynomial.clearedRatGridPoly`,
  `Real.clearedRatGridRemainder`, `Polynomial.intClearedRatGridOmega`,
  `Polynomial.intClearedRatGridPoly`, `Polynomial.map_intClearedRatGridPoly`,
  `Polynomial.exists_intPoly_clearedRatGridPoly`, `Real.ratGridApproxMatrix`,
  `Real.ratGridApproxMatrix_det_ne_zero`, `Real.integrableOn_exp_neg_clearedRatGrid_Ioi`,
  `Polynomial.eval_clearedRatGridPoly_zero_one`, `Real.clearedRatGridRemainder_succ_one`:
  equispaced rational-grid specialization $\alpha_s = s / n$, denominator-cleared integer
  polynomials, nonsingular integer approximation matrix at $t = 1$, and explicit Laplace and
  interval integral formulas.
-/

@[expose] public section

open scoped BigOperators

/-! ### Part 1: General Hermite–Mahler Exponential Padé Polynomials -/

section HermitePadeSystem

namespace Real

/-- Shifted real nodes $s \mapsto \alpha_s - \alpha_j$ centered at the $j$-th node $\alpha_j$. -/
def hermitePadeShiftNodes {m : ℕ} (α : Fin (m + 1) → ℝ) (j : Fin (m + 1)) :
    Fin (m + 1) → ℝ :=
  fun s ↦ α s - α j

/-- Definitional expansion of `Real.hermitePadeShiftNodes`. -/
lemma hermitePadeShiftNodes_def {m : ℕ} (α : Fin (m + 1) → ℝ) (j : Fin (m + 1)) :
    hermitePadeShiftNodes α j = fun s ↦ α s - α j :=
  rfl

/-- Componentwise evaluation of `Real.hermitePadeShiftNodes`. -/
@[simp, grind =]
lemma hermitePadeShiftNodes_apply {m : ℕ} (α : Fin (m + 1) → ℝ) (j s : Fin (m + 1)) :
    hermitePadeShiftNodes α j s = α s - α j :=
  rfl

/-- At the center index $j$, the shifted node `Real.hermitePadeShiftNodes α j j` vanishes. -/
lemma hermitePadeShiftNodes_self {m : ℕ} (α : Fin (m + 1) → ℝ) (j : Fin (m + 1)) :
    hermitePadeShiftNodes α j j = 0 := by
  simp

/-- Node shifting preserves injectivity. -/
lemma hermitePadeShiftNodes_injective {m : ℕ} {α : Fin (m + 1) → ℝ} (j : Fin (m + 1)) :
    Function.Injective (hermitePadeShiftNodes α j) ↔ Function.Injective α := by
  refine ⟨fun h a b hab ↦ h ?_, fun h a b hab ↦ h ?_⟩
  · simp [hermitePadeShiftNodes_apply, hab]
  · simpa [hermitePadeShiftNodes_apply] using hab

end Real

namespace Polynomial

/-- Generating polynomial $\Omega(X) = \prod_{j=0}^m (\alpha_j - X)^{\ell_j} \in \mathbb{R}[X]$
for nodes $\alpha : \mathrm{Fin}\,(m + 1) \to \mathbb{R}$ and weights
$\ell : \mathrm{Fin}\,(m + 1) \to \mathbb{N}$. -/
noncomputable def hermitePadeOmega {m : ℕ} (α : Fin (m + 1) → ℝ)
    (ℓ : Fin (m + 1) → ℕ) : ℝ[X] :=
  ∏ j : Fin (m + 1), (Polynomial.C (α j) - Polynomial.X) ^ (ℓ j)

/-- Definitional expansion of `Polynomial.hermitePadeOmega`. -/
lemma hermitePadeOmega_def {m : ℕ} (α : Fin (m + 1) → ℝ) (ℓ : Fin (m + 1) → ℕ) :
    hermitePadeOmega α ℓ = ∏ j : Fin (m + 1), (Polynomial.C (α j) - Polynomial.X) ^ (ℓ j) :=
  rfl

/-- Pointwise evaluation of `Polynomial.hermitePadeOmega`. -/
@[simp, grind =]
theorem eval_hermitePadeOmega {m : ℕ} (α : Fin (m + 1) → ℝ) (ℓ : Fin (m + 1) → ℕ) (y : ℝ) :
    (hermitePadeOmega α ℓ).eval y = ∏ j : Fin (m + 1), (α j - y) ^ (ℓ j) := by
  simp [hermitePadeOmega, eval_prod]

private lemma C_sub_X_ne_zero (a : ℝ) : (C a - X : ℝ[X]) ≠ 0 := by
  intro h
  have h1 := congrArg (fun p : ℝ[X] ↦ p.coeff 1) h
  simp at h1

private lemma natDegree_C_sub_X (a : ℝ) : (C a - X : ℝ[X]).natDegree = 1 := by
  rw [show C a - X = -(X - C a) by ring, natDegree_neg, natDegree_X_sub_C]

private lemma leadingCoeff_C_sub_X (a : ℝ) : (C a - X : ℝ[X]).leadingCoeff = -1 := by
  rw [show C a - X = -(X - C a) by ring, leadingCoeff_neg, (monic_X_sub_C a).leadingCoeff]

/-- Taylor shift of `Polynomial.hermitePadeOmega α ℓ` at $\alpha_j$ equals
`Polynomial.hermitePadeOmega` at the shifted nodes `Real.hermitePadeShiftNodes α j`. -/
theorem taylor_hermitePadeOmega {m : ℕ} (α : Fin (m + 1) → ℝ) (ℓ : Fin (m + 1) → ℕ)
    (j : Fin (m + 1)) :
    taylor (α j) (hermitePadeOmega α ℓ) =
      hermitePadeOmega (Real.hermitePadeShiftNodes α j) ℓ := by
  rw [hermitePadeOmega_def, hermitePadeOmega_def]
  change (taylorAlgHom (α j)) (∏ s : Fin (m + 1), (C (α s) - X) ^ (ℓ s)) = _
  rw [map_prod]
  refine Finset.prod_congr rfl fun s _ ↦ ?_
  rw [map_pow, map_sub]
  simp only [Real.hermitePadeShiftNodes_apply, C_sub]
  change (taylor (α j) (C (α s)) - taylor (α j) X) ^ (ℓ s) = _
  rw [taylor_C, taylor_X]
  ring

/-- Evaluating `Polynomial.hermitePadeOmega` at the shifted nodes and $y$ agrees with evaluating
`Polynomial.hermitePadeOmega α ℓ` at $y + \alpha_j$. -/
theorem eval_hermitePadeOmega_shiftNodes {m : ℕ} (α : Fin (m + 1) → ℝ)
    (ℓ : Fin (m + 1) → ℕ) (j : Fin (m + 1)) (y : ℝ) :
    (hermitePadeOmega (Real.hermitePadeShiftNodes α j) ℓ).eval y =
      (hermitePadeOmega α ℓ).eval (y + α j) := by
  rw [← taylor_hermitePadeOmega, taylor_eval]

/-- `Polynomial.hermitePadeOmega` is always nonzero over $\mathbb{R}$. -/
theorem hermitePadeOmega_ne_zero {m : ℕ} (α : Fin (m + 1) → ℝ) (ℓ : Fin (m + 1) → ℕ) :
    hermitePadeOmega α ℓ ≠ 0 := by
  rw [hermitePadeOmega, Finset.prod_ne_zero_iff]
  intro j _
  exact pow_ne_zero _ (C_sub_X_ne_zero _)

/-- The degree of `Polynomial.hermitePadeOmega α ℓ` is the total weight $\sum_j \ell_j$. -/
theorem natDegree_hermitePadeOmega {m : ℕ} (α : Fin (m + 1) → ℝ) (ℓ : Fin (m + 1) → ℕ) :
    (hermitePadeOmega α ℓ).natDegree = ∑ j : Fin (m + 1), ℓ j := by
  rw [hermitePadeOmega, natDegree_prod _ _ (fun j _ ↦ pow_ne_zero _ (C_sub_X_ne_zero _))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [natDegree_pow, natDegree_C_sub_X, mul_one]

/-- The leading coefficient of `Polynomial.hermitePadeOmega α ℓ` is $(-1)^{\sum_j \ell_j}$. -/
theorem leadingCoeff_hermitePadeOmega {m : ℕ} (α : Fin (m + 1) → ℝ) (ℓ : Fin (m + 1) → ℕ) :
    (hermitePadeOmega α ℓ).leadingCoeff = (-1 : ℝ) ^ (∑ j : Fin (m + 1), ℓ j) := by
  rw [hermitePadeOmega, leadingCoeff_prod]
  simp [leadingCoeff_pow, leadingCoeff_C_sub_X, Finset.prod_pow_eq_pow_sum]

private lemma hermitePadeOmega_shiftNodes_eq_mul_X_pow {m : ℕ} (α : Fin (m + 1) → ℝ)
    (ℓ : Fin (m + 1) → ℕ) (j : Fin (m + 1)) :
    hermitePadeOmega (Real.hermitePadeShiftNodes α j) ℓ =
      (C ((-1 : ℝ) ^ (ℓ j)) *
        ∏ s ∈ Finset.univ.erase j, (C (α s - α j) - X) ^ (ℓ s)) * X ^ (ℓ j) := by
  rw [hermitePadeOmega_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  have hj0 : (C (Real.hermitePadeShiftNodes α j j) - X) ^ (ℓ j) =
      C ((-1 : ℝ) ^ (ℓ j)) * X ^ (ℓ j) := by
    rw [Real.hermitePadeShiftNodes_self, C_0, zero_sub,
      show (-X : ℝ[X]) = C (-1 : ℝ) * X by simp, mul_pow, ← C_pow]
  rw [hj0]
  simp only [Real.hermitePadeShiftNodes_apply]
  ring

/-- Every coefficient of `Polynomial.hermitePadeOmega (Real.hermitePadeShiftNodes α j) ℓ` of
index $i < \ell_j$ vanishes. -/
theorem coeff_hermitePadeOmega_shiftNodes_eq_zero {m : ℕ} (α : Fin (m + 1) → ℝ)
    (ℓ : Fin (m + 1) → ℕ) (j : Fin (m + 1)) {i : ℕ} (hi : i < ℓ j) :
    (hermitePadeOmega (Real.hermitePadeShiftNodes α j) ℓ).coeff i = 0 := by
  rw [hermitePadeOmega_shiftNodes_eq_mul_X_pow, coeff_mul_X_pow',
    ite_eq_right (Nat.not_le.mpr hi)]

/-- The $\ell_j$-th coefficient of `Polynomial.hermitePadeOmega (Real.hermitePadeShiftNodes α j) ℓ`
is $(-1)^{\ell_j} \prod_{s \ne j} (\alpha_s - \alpha_j)^{\ell_s}$. -/
theorem coeff_hermitePadeOmega_shiftNodes_self {m : ℕ} (α : Fin (m + 1) → ℝ)
    (ℓ : Fin (m + 1) → ℕ) (j : Fin (m + 1)) :
    (hermitePadeOmega (Real.hermitePadeShiftNodes α j) ℓ).coeff (ℓ j) =
      (-1 : ℝ) ^ (ℓ j) * ∏ s ∈ Finset.univ.erase j, (α s - α j) ^ (ℓ s) := by
  rw [hermitePadeOmega_shiftNodes_eq_mul_X_pow, coeff_mul_X_pow', ite_eq_left le_rfl, tsub_self,
    coeff_zero_eq_eval_zero, eval_mul, eval_C, eval_prod]
  congr 1
  refine Finset.prod_congr rfl fun s _ ↦ ?_
  simp

/-- Factorial-Taylor identity relating coefficients of the shifted generating polynomial to
iterated derivatives at $\alpha_j$:
$i! \cdot \mathrm{coeff}_i(\Omega(\cdot + \alpha_j)) = (\Omega^{(i)})(\alpha_j)$. -/
theorem factorial_mul_coeff_hermitePadeOmega_shiftNodes {m : ℕ} (α : Fin (m + 1) → ℝ)
    (ℓ : Fin (m + 1) → ℕ) (j : Fin (m + 1)) (i : ℕ) :
    (i.factorial : ℝ) * (hermitePadeOmega (Real.hermitePadeShiftNodes α j) ℓ).coeff i =
      (derivative^[i] (hermitePadeOmega α ℓ)).eval (α j) := by
  rw [← taylor_hermitePadeOmega, taylor_coeff]
  have hfac := congrArg (evalRingHom (α j))
    (congrFun (factorial_smul_hasseDeriv (R := ℝ) (k := i)) (hermitePadeOmega α ℓ))
  simpa [nsmul_eq_mul] using hfac

/-- The $j$-th Hermite–Mahler Padé polynomial
$P_j(t) = \sum_{i=0}^L i! \, c_i \, t^{L-i} \in \mathbb{R}[X]$, where
$L = \sum_s \ell_s$ and $c_i$ is the $i$-th coefficient of $\Omega(X + \alpha_j)$. -/
noncomputable def hermitePadePoly {m : ℕ} (α : Fin (m + 1) → ℝ) (ℓ : Fin (m + 1) → ℕ)
    (j : Fin (m + 1)) : ℝ[X] :=
  ∑ i ∈ Finset.range ((∑ s : Fin (m + 1), ℓ s) + 1),
    monomial ((∑ s : Fin (m + 1), ℓ s) - i)
      ((i.factorial : ℝ) * (hermitePadeOmega (Real.hermitePadeShiftNodes α j) ℓ).coeff i)

/-- Definitional expansion of `Polynomial.hermitePadePoly`. -/
lemma hermitePadePoly_def {m : ℕ} (α : Fin (m + 1) → ℝ) (ℓ : Fin (m + 1) → ℕ)
    (j : Fin (m + 1)) :
    hermitePadePoly α ℓ j =
      ∑ i ∈ Finset.range ((∑ s : Fin (m + 1), ℓ s) + 1),
        monomial ((∑ s : Fin (m + 1), ℓ s) - i)
          ((i.factorial : ℝ) *
            (hermitePadeOmega (Real.hermitePadeShiftNodes α j) ℓ).coeff i) :=
  rfl

/-- Truncated sum representation of `Polynomial.hermitePadePoly` over
$\mathrm{Icc}(\ell_j, \sum_s \ell_s)$. -/
theorem hermitePadePoly_eq_sum_Icc {m : ℕ} (α : Fin (m + 1) → ℝ) (ℓ : Fin (m + 1) → ℕ)
    (j : Fin (m + 1)) :
    hermitePadePoly α ℓ j =
      ∑ i ∈ Finset.Icc (ℓ j) (∑ s : Fin (m + 1), ℓ s),
        monomial ((∑ s : Fin (m + 1), ℓ s) - i)
          ((i.factorial : ℝ) *
            (hermitePadeOmega (Real.hermitePadeShiftNodes α j) ℓ).coeff i) := by
  rw [hermitePadePoly]
  refine (Finset.sum_subset (fun i hi ↦ ?_) (fun i hi hnot ↦ ?_)).symm
  · exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hi).2)
  · have hle : i ≤ ∑ s : Fin (m + 1), ℓ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hlt : i < ℓ j := by
      by_contra! hge
      exact hnot (Finset.mem_Icc.mpr ⟨hge, hle⟩)
    rw [coeff_hermitePadeOmega_shiftNodes_eq_zero α ℓ j hlt, mul_zero, monomial_zero_right]

/-- Iterated-derivative expansion of `Polynomial.hermitePadePoly`:
$P_j(X) = \sum_{i=0}^L (\Omega^{(i)})(\alpha_j) X^{L-i}$. -/
theorem hermitePadePoly_eq_sum_iterate_derivative {m : ℕ} (α : Fin (m + 1) → ℝ)
    (ℓ : Fin (m + 1) → ℕ) (j : Fin (m + 1)) :
    hermitePadePoly α ℓ j =
      ∑ i ∈ Finset.range ((∑ s : Fin (m + 1), ℓ s) + 1),
        monomial ((∑ s : Fin (m + 1), ℓ s) - i)
          ((derivative^[i] (hermitePadeOmega α ℓ)).eval (α j)) := by
  rw [hermitePadePoly]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [factorial_mul_coeff_hermitePadeOmega_shiftNodes]

/-- Exact coefficient formula for `Polynomial.hermitePadePoly`. -/
@[simp, grind =]
theorem coeff_hermitePadePoly {m : ℕ} (α : Fin (m + 1) → ℝ) (ℓ : Fin (m + 1) → ℕ)
    (j : Fin (m + 1)) (k : ℕ) :
    (hermitePadePoly α ℓ j).coeff k =
      if k ≤ ∑ s : Fin (m + 1), ℓ s then
        (((∑ s : Fin (m + 1), ℓ s - k).factorial : ℝ) *
          (hermitePadeOmega (Real.hermitePadeShiftNodes α j) ℓ).coeff
            (∑ s : Fin (m + 1), ℓ s - k))
      else 0 := by
  set L := ∑ s : Fin (m + 1), ℓ s
  rw [hermitePadePoly_def, finsetSum_coeff]
  split_ifs with hk
  · rw [Finset.sum_eq_single (L - k)]
    · rw [coeff_monomial_apply, ite_eq_left (Nat.sub_sub_self hk)]
    · intro i hi hne
      have hiL : i ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [coeff_monomial_apply, ite_eq_right (by omega)]
    · intro hnot
      exfalso
      exact hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.sub_le L k)))
  · refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hiL : i ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [coeff_monomial_apply, ite_eq_right (by omega)]

/-- Evaluation of `Polynomial.hermitePadePoly α ℓ j` at $t \in \mathbb{R}$ in terms of
iterated derivatives of `Polynomial.hermitePadeOmega α ℓ` at $\alpha_j$. -/
theorem eval_hermitePadePoly_eq_sum_iterate_derivative {m : ℕ} (α : Fin (m + 1) → ℝ)
    (ℓ : Fin (m + 1) → ℕ) (j : Fin (m + 1)) (t : ℝ) :
    (hermitePadePoly α ℓ j).eval t =
      ∑ i ∈ Finset.range ((∑ s : Fin (m + 1), ℓ s) + 1),
        t ^ ((∑ s : Fin (m + 1), ℓ s) - i) *
          (derivative^[i] (hermitePadeOmega α ℓ)).eval (α j) := by
  rw [hermitePadePoly_eq_sum_iterate_derivative, eval_finsetSum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [eval_monomial, mul_comm]

/-- Degree upper bound `(hermitePadePoly α ℓ j).natDegree ≤ (∑ s, ℓ s) - ℓ j`. -/
theorem natDegree_hermitePadePoly_le {m : ℕ} (α : Fin (m + 1) → ℝ) (ℓ : Fin (m + 1) → ℕ)
    (j : Fin (m + 1)) :
    (hermitePadePoly α ℓ j).natDegree ≤ (∑ s : Fin (m + 1), ℓ s) - ℓ j := by
  refine natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
  rw [coeff_hermitePadePoly]
  split_ifs with hkL
  · have hlt : ∑ s : Fin (m + 1), ℓ s - k < ℓ j := by
      have hle : ℓ j ≤ ∑ s : Fin (m + 1), ℓ s :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
      omega
    rw [coeff_hermitePadeOmega_shiftNodes_eq_zero α ℓ j hlt, mul_zero]
  · rfl

/-- Top-index coefficient of `Polynomial.hermitePadePoly α ℓ j` at index
$(\sum_s \ell_s) - \ell_j$. -/
theorem coeff_hermitePadePoly_top {m : ℕ} (α : Fin (m + 1) → ℝ) (ℓ : Fin (m + 1) → ℕ)
    (j : Fin (m + 1)) :
    (hermitePadePoly α ℓ j).coeff ((∑ s : Fin (m + 1), ℓ s) - ℓ j) =
      ((ℓ j).factorial : ℝ) * (-1 : ℝ) ^ (ℓ j) *
        ∏ s ∈ Finset.univ.erase j, (α s - α j) ^ (ℓ s) := by
  have hle : ℓ j ≤ ∑ s : Fin (m + 1), ℓ s :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
  rw [coeff_hermitePadePoly, ite_eq_left (Nat.sub_le _ _), Nat.sub_sub_self hle,
    coeff_hermitePadeOmega_shiftNodes_self, mul_assoc]

/-- For injective nodes $\alpha$, the top coefficient of `Polynomial.hermitePadePoly α ℓ j`
at index $(\sum_s \ell_s) - \ell_j$ is nonzero. -/
theorem coeff_hermitePadePoly_top_ne_zero {m : ℕ} {α : Fin (m + 1) → ℝ}
    (hα : Function.Injective α) (ℓ : Fin (m + 1) → ℕ) (j : Fin (m + 1)) :
    (hermitePadePoly α ℓ j).coeff ((∑ s : Fin (m + 1), ℓ s) - ℓ j) ≠ 0 := by
  rw [coeff_hermitePadePoly_top]
  refine mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
    (pow_ne_zero _ (by norm_num))) ?_
  rw [Finset.prod_ne_zero_iff]
  intro s hs
  refine pow_ne_zero _ (sub_ne_zero.mpr ?_)
  exact hα.ne (Finset.ne_of_mem_erase hs)

/-- For injective nodes $\alpha$, `Polynomial.hermitePadePoly α ℓ j` is nonzero. -/
theorem hermitePadePoly_ne_zero {m : ℕ} {α : Fin (m + 1) → ℝ} (hα : Function.Injective α)
    (ℓ : Fin (m + 1) → ℕ) (j : Fin (m + 1)) :
    hermitePadePoly α ℓ j ≠ 0 := by
  intro h
  have h0 := coeff_hermitePadePoly_top_ne_zero hα ℓ j
  rw [h, coeff_zero] at h0
  exact h0 rfl

/-- For injective nodes $\alpha$, `Polynomial.hermitePadePoly α ℓ j` has exact degree
$(\sum_s \ell_s) - \ell_j$. -/
theorem natDegree_hermitePadePoly {m : ℕ} {α : Fin (m + 1) → ℝ} (hα : Function.Injective α)
    (ℓ : Fin (m + 1) → ℕ) (j : Fin (m + 1)) :
    (hermitePadePoly α ℓ j).natDegree = (∑ s : Fin (m + 1), ℓ s) - ℓ j :=
  le_antisymm (natDegree_hermitePadePoly_le α ℓ j)
    (le_natDegree_of_ne_zero (coeff_hermitePadePoly_top_ne_zero hα ℓ j))

/-- For injective nodes $\alpha$, the leading coefficient of `Polynomial.hermitePadePoly α ℓ j`
equals $(\ell_j)! (-1)^{\ell_j} \prod_{s \ne j} (\alpha_s - \alpha_j)^{\ell_s}$. -/
theorem leadingCoeff_hermitePadePoly {m : ℕ} {α : Fin (m + 1) → ℝ}
    (hα : Function.Injective α) (ℓ : Fin (m + 1) → ℕ) (j : Fin (m + 1)) :
    (hermitePadePoly α ℓ j).leadingCoeff =
      ((ℓ j).factorial : ℝ) * (-1 : ℝ) ^ (ℓ j) *
        ∏ s ∈ Finset.univ.erase j, (α s - α j) ^ (ℓ s) := by
  rw [leadingCoeff, natDegree_hermitePadePoly hα, coeff_hermitePadePoly_top]

/-- For injective nodes $\alpha$, the leading coefficient of `Polynomial.hermitePadePoly α ℓ j`
is nonzero. -/
theorem leadingCoeff_hermitePadePoly_ne_zero {m : ℕ} {α : Fin (m + 1) → ℝ}
    (hα : Function.Injective α) (ℓ : Fin (m + 1) → ℕ) (j : Fin (m + 1)) :
    (hermitePadePoly α ℓ j).leadingCoeff ≠ 0 := by
  rw [leadingCoeff, natDegree_hermitePadePoly hα]
  exact coeff_hermitePadePoly_top_ne_zero hα ℓ j

end Polynomial

end HermitePadeSystem

/-! ### Part 2: Laplace & Hermite Remainder Integral Representations -/

section HermitePadeIntegrals

namespace Real

/-- The $j$-th Hermite–Mahler exponential Padé remainder
$R_j(t) = \exp((\alpha_j - \alpha_0) t) P_0(t) - P_j(t)$. -/
noncomputable def hermitePadeRemainder {m : ℕ} (α : Fin (m + 1) → ℝ)
    (ℓ : Fin (m + 1) → ℕ) (j : Fin (m + 1)) (t : ℝ) : ℝ :=
  Real.exp ((α j - α 0) * t) * (Polynomial.hermitePadePoly α ℓ 0).eval t -
    (Polynomial.hermitePadePoly α ℓ j).eval t

/-- Definitional expansion of `Real.hermitePadeRemainder`. -/
lemma hermitePadeRemainder_def {m : ℕ} (α : Fin (m + 1) → ℝ) (ℓ : Fin (m + 1) → ℕ)
    (j : Fin (m + 1)) (t : ℝ) :
    hermitePadeRemainder α ℓ j t =
      Real.exp ((α j - α 0) * t) * (Polynomial.hermitePadePoly α ℓ 0).eval t -
        (Polynomial.hermitePadePoly α ℓ j).eval t :=
  rfl

/-- Simplified form of `Real.hermitePadeRemainder` when $\alpha_0 = 0$. -/
theorem hermitePadeRemainder_of_zero {m : ℕ} {α : Fin (m + 1) → ℝ} (h0 : α 0 = 0)
    (ℓ : Fin (m + 1) → ℕ) (j : Fin (m + 1)) (t : ℝ) :
    hermitePadeRemainder α ℓ j t =
      Real.exp (α j * t) * (Polynomial.hermitePadePoly α ℓ 0).eval t -
        (Polynomial.hermitePadePoly α ℓ j).eval t := by
  rw [hermitePadeRemainder, h0, sub_zero]

/-- The $0$-th Hermite–Mahler remainder vanishes identically. -/
@[simp, grind =]
theorem hermitePadeRemainder_zero_idx {m : ℕ} (α : Fin (m + 1) → ℝ)
    (ℓ : Fin (m + 1) → ℕ) (t : ℝ) :
    hermitePadeRemainder α ℓ 0 t = 0 := by
  simp [hermitePadeRemainder]

private lemma hasDerivAt_hermitePadeAntideriv {m : ℕ} (α : Fin (m + 1) → ℝ)
    (ℓ : Fin (m + 1) → ℕ) (j : Fin (m + 1)) (t x : ℝ) :
    HasDerivAt
      (fun u : ℝ ↦ -Real.exp ((α j - u) * t) *
        ∑ i ∈ Finset.range ((∑ s : Fin (m + 1), ℓ s) + 1),
          t ^ ((∑ s : Fin (m + 1), ℓ s) - i) *
            (Polynomial.derivative^[i] (Polynomial.hermitePadeOmega α ℓ)).eval u)
      (t ^ ((∑ s : Fin (m + 1), ℓ s) + 1) *
        (Real.exp ((α j - x) * t) * (Polynomial.hermitePadeOmega α ℓ).eval x)) x := by
  set L := ∑ s : Fin (m + 1), ℓ s
  set Ω := Polynomial.hermitePadeOmega α ℓ
  let S : ℝ → ℝ := fun u ↦
    ∑ i ∈ Finset.range (L + 1), t ^ (L - i) * (Polynomial.derivative^[i] Ω).eval u
  have hexp : HasDerivAt (fun u : ℝ ↦ -Real.exp ((α j - u) * t))
      (t * Real.exp ((α j - x) * t)) x := by
    have h := (((hasDerivAt_id x).const_sub (α j)).mul_const t).exp.neg
    refine h.congr_deriv ?_
    simp only [id_eq]; ring
  have hS : HasDerivAt S
      (∑ i ∈ Finset.range (L + 1),
        t ^ (L - i) * (Polynomial.derivative^[i + 1] Ω).eval x) x := by
    refine HasDerivAt.fun_sum fun i _ ↦ ?_
    have hd := ((Polynomial.derivative^[i] Ω).hasDerivAt x).const_mul (t ^ (L - i))
    rwa [Function.iterate_succ_apply']
  refine (hexp.mul hS).congr_deriv ?_
  have htS : t * S x = t ^ (L + 1) * Ω.eval x +
      ∑ k ∈ Finset.range L, t ^ (L - k) * (Polynomial.derivative^[k + 1] Ω).eval x := by
    dsimp [S]
    rw [Finset.mul_sum, Finset.sum_range_succ']
    simp only [Nat.sub_zero, Function.iterate_zero, id_eq, ← mul_assoc]
    rw [add_comm, ← pow_succ']
    refine congrArg (t ^ (L + 1) * Ω.eval x + ·) (Finset.sum_congr rfl fun k hk ↦ ?_)
    have hkL : k < L := Finset.mem_range.mp hk
    rw [show L - k = (L - (k + 1)) + 1 by omega, pow_succ']; rfl
  have hS' : (∑ i ∈ Finset.range (L + 1),
      t ^ (L - i) * (Polynomial.derivative^[i + 1] Ω).eval x) =
      ∑ k ∈ Finset.range L, t ^ (L - k) * (Polynomial.derivative^[k + 1] Ω).eval x := by
    rw [Finset.sum_range_succ]
    have hdeg : Ω.natDegree < L + 1 :=
      (Polynomial.natDegree_hermitePadeOmega α ℓ).symm ▸ Nat.lt_succ_self L
    rw [Polynomial.iterate_derivative_eq_zero hdeg, Polynomial.eval_zero, mul_zero, add_zero]
  have hsub : t * S x - ∑ i ∈ Finset.range (L + 1),
      t ^ (L - i) * (Polynomial.derivative^[i + 1] Ω).eval x = t ^ (L + 1) * Ω.eval x := by
    rw [htS, hS', add_sub_cancel_right]
  calc t * Real.exp ((α j - x) * t) * S x +
        -Real.exp ((α j - x) * t) *
          ∑ i ∈ Finset.range (L + 1),
            t ^ (L - i) * (Polynomial.derivative^[i + 1] Ω).eval x
      = Real.exp ((α j - x) * t) * (t * S x - ∑ i ∈ Finset.range (L + 1),
          t ^ (L - i) * (Polynomial.derivative^[i + 1] Ω).eval x) := by ring
    _ = t ^ (L + 1) * (Real.exp ((α j - x) * t) * Ω.eval x) := by rw [hsub]; ring

/-- **Hermite's interval-integral representation** of the Padé remainder: for every
$t \in \mathbb{R}$,
$R_j(t) = t^{L+1} \int_{\alpha_0}^{\alpha_j} \exp((\alpha_j - x) t) \Omega(x) \, dx$. -/
theorem hermitePadeRemainder_eq_integral {m : ℕ} (α : Fin (m + 1) → ℝ)
    (ℓ : Fin (m + 1) → ℕ) (j : Fin (m + 1)) (t : ℝ) :
    hermitePadeRemainder α ℓ j t =
      t ^ ((∑ s : Fin (m + 1), ℓ s) + 1) *
        ∫ x in (α 0)..(α j),
          Real.exp ((α j - x) * t) * (Polynomial.hermitePadeOmega α ℓ).eval x := by
  set L := ∑ s : Fin (m + 1), ℓ s
  set Ω := Polynomial.hermitePadeOmega α ℓ
  have hcont : Continuous (fun x : ℝ ↦
      t ^ (L + 1) * (Real.exp ((α j - x) * t) * Ω.eval x)) := by
    fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ ↦ hasDerivAt_hermitePadeAntideriv α ℓ j t x)
    (hcont.intervalIntegrable (α 0) (α j))
  rw [intervalIntegral.integral_const_mul] at hftc
  rw [hftc, hermitePadeRemainder]
  simp only [sub_self, zero_mul, Real.exp_zero, neg_one_mul,
    Polynomial.eval_hermitePadePoly_eq_sum_iterate_derivative]
  ring

/-- Vanishing of `Real.hermitePadeRemainder` at $t = 0$. -/
@[simp, grind =]
theorem hermitePadeRemainder_eval_zero {m : ℕ} (α : Fin (m + 1) → ℝ)
    (ℓ : Fin (m + 1) → ℕ) (j : Fin (m + 1)) :
    hermitePadeRemainder α ℓ j 0 = 0 := by
  rw [hermitePadeRemainder_eq_integral, zero_pow (Nat.succ_ne_zero _), zero_mul]

/-- Local vanishing-order bound on $[-1, 1]$: there exists $C > 0$ such that
$|R_j(t)| \le C |t|^{L+1}$ for all $t \in [-1, 1]$. -/
theorem exists_pos_abs_hermitePadeRemainder_le {m : ℕ} (α : Fin (m + 1) → ℝ)
    (ℓ : Fin (m + 1) → ℕ) (j : Fin (m + 1)) :
    ∃ C > 0, ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      |hermitePadeRemainder α ℓ j t| ≤ C * |t| ^ ((∑ s : Fin (m + 1), ℓ s) + 1) := by
  set L := ∑ s : Fin (m + 1), ℓ s
  set R := max |α 0| |α j|
  set M_Ω : ℝ := ∏ s : Fin (m + 1), (|α s| + R) ^ (ℓ s)
  set K : ℝ := Real.exp (|α j| + R) * M_Ω
  refine ⟨K * |α j - α 0| + 1, by positivity, fun t ht ↦ ?_⟩
  have ht_abs : |t| ≤ 1 := abs_le.mpr ht
  have hint_le : |∫ x in (α 0)..(α j),
      Real.exp ((α j - x) * t) * (Polynomial.hermitePadeOmega α ℓ).eval x| ≤
      K * |α j - α 0| := by
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := α 0) (b := α j)
      (C := K) (f := fun x ↦ Real.exp ((α j - x) * t) * (Polynomial.hermitePadeOmega α ℓ).eval x)
      fun x hx ↦ ?_
    · simpa only [Real.norm_eq_abs, abs_sub_comm] using hnorm
    have hx_le : |x| ≤ R := by
      have h0 : |α 0| ≤ R := le_max_left _ _
      have hj : |α j| ≤ R := le_max_right _ _
      rcases Set.mem_uIcc.mp (Set.uIoc_subset_uIcc hx) with h1 | h1 <;>
        exact abs_le.mpr ⟨by linarith [neg_abs_le (α 0), neg_abs_le (α j)],
          by linarith [le_abs_self (α 0), le_abs_self (α j)]⟩
    have hexp_le : Real.exp ((α j - x) * t) ≤ Real.exp (|α j| + R) :=
      Real.exp_le_exp.mpr <| (le_abs_self _).trans <| by
        rw [abs_mul]
        exact (mul_le_of_le_one_right (abs_nonneg _) ht_abs).trans
          ((abs_sub _ _).trans (by linarith))
    have hΩ_le : |(Polynomial.hermitePadeOmega α ℓ).eval x| ≤ M_Ω := by
      rw [Polynomial.eval_hermitePadeOmega, Finset.abs_prod]
      exact Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun s _ ↦ by
        rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub (α s) x).trans (by linarith)) _
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul hexp_le hΩ_le (abs_nonneg _) (Real.exp_pos _).le
  rw [hermitePadeRemainder_eq_integral, abs_mul, abs_pow, mul_comm (|t| ^ (L + 1))]
  exact mul_le_mul_of_nonneg_right (hint_le.trans (by linarith)) (pow_nonneg (abs_nonneg _) _)

private lemma integrableOn_exp_neg_mul_pow_Ioi {t : ℝ} (ht : 0 < t) (i : ℕ) :
    MeasureTheory.IntegrableOn (fun y : ℝ ↦ Real.exp (-y * t) * y ^ i) (Set.Ioi 0) := by
  have h := TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi
    (a := (i : ℝ) + 1) (r := t) (by positivity) ht
  refine h.congr_fun (fun y _ ↦ ?_) measurableSet_Ioi
  simp only [add_sub_cancel_right, Real.rpow_natCast]
  ring_nf

private lemma integral_exp_neg_mul_pow_Ioi {t : ℝ} (ht : 0 < t) (i : ℕ) :
    ∫ y in Set.Ioi (0 : ℝ), Real.exp (-y * t) * y ^ i = (i.factorial : ℝ) / t ^ (i + 1) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (i : ℝ) + 1) (r := t)
    (by positivity) ht
  have heq : ∫ y in Set.Ioi (0 : ℝ), Real.exp (-y * t) * y ^ i =
      ∫ y in Set.Ioi (0 : ℝ), y ^ ((i : ℝ) + 1 - 1) * Real.exp (-(t * y)) := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
    simp only [add_sub_cancel_right, Real.rpow_natCast]
    ring_nf
  rw [heq, h, Real.Gamma_nat_eq_factorial, ← Nat.cast_one, ← Nat.cast_add, Real.rpow_natCast,
    Nat.cast_one, one_div, inv_pow]
  ring

/-- For $0 < t$, the Laplace integrand $y \mapsto \exp(-y t) \Omega(y + \alpha_j)$ is
integrable on $\mathrm{Set.Ioi}\, 0$. -/
theorem integrableOn_exp_neg_mul_hermitePadeOmega {m : ℕ} (α : Fin (m + 1) → ℝ)
    (ℓ : Fin (m + 1) → ℕ) (j : Fin (m + 1)) {t : ℝ} (ht : 0 < t) :
    MeasureTheory.IntegrableOn
      (fun y : ℝ ↦ Real.exp (-y * t) * (Polynomial.hermitePadeOmega α ℓ).eval (y + α j))
      (Set.Ioi 0) := by
  set L := ∑ s : Fin (m + 1), ℓ s
  set Ω_j := Polynomial.hermitePadeOmega (hermitePadeShiftNodes α j) ℓ
  have hdeg : Ω_j.natDegree < L + 1 := by
    rw [Polynomial.natDegree_hermitePadeOmega]
    exact Nat.lt_succ_self L
  have hsum : (fun y : ℝ ↦ Real.exp (-y * t) * (Polynomial.hermitePadeOmega α ℓ).eval (y + α j)) =
      (fun y : ℝ ↦ ∑ i ∈ Finset.range (L + 1), Ω_j.coeff i * (Real.exp (-y * t) * y ^ i)) := by
    funext y
    rw [← Polynomial.eval_hermitePadeOmega_shiftNodes, Ω_j.eval_eq_sum_range' hdeg y,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hsum]
  exact MeasureTheory.integrable_finsetSum _ fun i _ ↦
    (integrableOn_exp_neg_mul_pow_Ioi ht i).const_mul _

end Real

namespace Polynomial

/-- **Laplace improper-integral representation** of `Polynomial.hermitePadePoly`: for $0 < t$,
$P_j(t) = t^{L+1} \int_0^\infty \exp(-y t) \Omega(y + \alpha_j) \, dy$. -/
theorem eval_hermitePadePoly_eq_integral {m : ℕ} (α : Fin (m + 1) → ℝ)
    (ℓ : Fin (m + 1) → ℕ) (j : Fin (m + 1)) {t : ℝ} (ht : 0 < t) :
    (hermitePadePoly α ℓ j).eval t =
      t ^ ((∑ s : Fin (m + 1), ℓ s) + 1) *
        ∫ y in Set.Ioi (0 : ℝ),
          Real.exp (-y * t) * (hermitePadeOmega α ℓ).eval (y + α j) := by
  set L := ∑ s : Fin (m + 1), ℓ s
  set Ω_j := hermitePadeOmega (Real.hermitePadeShiftNodes α j) ℓ
  have hdeg : Ω_j.natDegree < L + 1 := by
    rw [natDegree_hermitePadeOmega]
    exact Nat.lt_succ_self L
  have hcongr : ∫ y in Set.Ioi (0 : ℝ),
        Real.exp (-y * t) * (hermitePadeOmega α ℓ).eval (y + α j) =
      ∫ y in Set.Ioi (0 : ℝ),
        ∑ i ∈ Finset.range (L + 1), Ω_j.coeff i * (Real.exp (-y * t) * y ^ i) := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
    rw [← eval_hermitePadeOmega_shiftNodes, Ω_j.eval_eq_sum_range' hdeg y, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hcongr, MeasureTheory.integral_finsetSum _ (fun i _ ↦
    (Real.integrableOn_exp_neg_mul_pow_Ioi ht i).const_mul _)]
  simp_rw [MeasureTheory.integral_const_mul, Real.integral_exp_neg_mul_pow_Ioi ht]
  rw [hermitePadePoly_def, eval_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hiL : i ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [eval_monomial]
  have hpow : t ^ (L + 1) / t ^ (i + 1) = t ^ (L - i) := by
    rw [div_eq_iff (pow_ne_zero _ ht.ne'), ← pow_add,
      show L - i + (i + 1) = L + 1 by omega]
  calc (i.factorial : ℝ) * Ω_j.coeff i * t ^ (L - i)
      = (i.factorial : ℝ) * Ω_j.coeff i * (t ^ (L + 1) / t ^ (i + 1)) := by rw [hpow]
    _ = t ^ (L + 1) * (Ω_j.coeff i * ((i.factorial : ℝ) / t ^ (i + 1))) := by ring

end Polynomial

end HermitePadeIntegrals

/-! ### Part 3: Exact Polynomial Determinant & Nonvanishing -/

section HermitePadeDet

namespace Real

/-- Reduced weight vector $\ell^{(u)}$ obtained by decrementing the weight at index $u$ by $1$. -/
def hermitePadeRedWeight {m : ℕ} (ℓ : Fin (m + 1) → ℕ) (u : Fin (m + 1)) :
    Fin (m + 1) → ℕ :=
  fun s ↦ if s = u then ℓ s - 1 else ℓ s

/-- Definitional expansion of `Real.hermitePadeRedWeight`. -/
lemma hermitePadeRedWeight_def {m : ℕ} (ℓ : Fin (m + 1) → ℕ) (u : Fin (m + 1)) :
    hermitePadeRedWeight ℓ u = fun s ↦ if s = u then ℓ s - 1 else ℓ s :=
  rfl

/-- Componentwise evaluation of `Real.hermitePadeRedWeight`. -/
@[simp, grind =]
lemma hermitePadeRedWeight_apply {m : ℕ} (ℓ : Fin (m + 1) → ℕ) (u s : Fin (m + 1)) :
    hermitePadeRedWeight ℓ u s = if s = u then ℓ s - 1 else ℓ s :=
  rfl

/-- Total reduced weight $\sum_s \ell^{(u)}_s = (\sum_s \ell_s) - 1$ when $1 \le \ell_u$. -/
lemma sum_hermitePadeRedWeight {m : ℕ} (ℓ : Fin (m + 1) → ℕ) {u : Fin (m + 1)}
    (hℓ : 1 ≤ ℓ u) :
    ∑ s : Fin (m + 1), hermitePadeRedWeight ℓ u s = (∑ s : Fin (m + 1), ℓ s) - 1 := by
  have hadd : ∑ s : Fin (m + 1), (hermitePadeRedWeight ℓ u s + if s = u then 1 else 0) =
      ∑ s : Fin (m + 1), ℓ s := by
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    by_cases hs : s = u
    · subst hs
      simp only [hermitePadeRedWeight_apply, ↓reduceIte]
      omega
    · simp [hs]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ u)] at hadd
  omega

end Real

namespace Polynomial

/-- The $(m + 1) \times (m + 1)$ polynomial Padé matrix $M_{u,j} = P_j(\alpha, \ell^{(u)})$
over $\mathbb{R}[X]$. -/
noncomputable def hermitePadePolyMatrix {m : ℕ} (α : Fin (m + 1) → ℝ)
    (ℓ : Fin (m + 1) → ℕ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ[X] :=
  fun u j ↦ hermitePadePoly α (Real.hermitePadeRedWeight ℓ u) j

/-- Definitional expansion of `Polynomial.hermitePadePolyMatrix`. -/
lemma hermitePadePolyMatrix_def {m : ℕ} (α : Fin (m + 1) → ℝ) (ℓ : Fin (m + 1) → ℕ) :
    hermitePadePolyMatrix α ℓ =
      fun u j ↦ hermitePadePoly α (Real.hermitePadeRedWeight ℓ u) j :=
  rfl

/-- Entrywise evaluation of `Polynomial.hermitePadePolyMatrix`. -/
@[simp, grind =]
lemma hermitePadePolyMatrix_apply {m : ℕ} (α : Fin (m + 1) → ℝ) (ℓ : Fin (m + 1) → ℕ)
    (u j : Fin (m + 1)) :
    hermitePadePolyMatrix α ℓ u j = hermitePadePoly α (Real.hermitePadeRedWeight ℓ u) j :=
  rfl

private lemma coeff_mul_add_of_natDegree_le {p q : ℝ[X]} {a b : ℕ}
    (hp : p.natDegree ≤ a) (hq : q.natDegree ≤ b) :
    (p * q).coeff (a + b) = p.coeff a * q.coeff b := by
  rw [coeff_mul]
  refine Finset.sum_eq_single (a, b) (fun ⟨x, y⟩ hxy hne ↦ ?_) (fun hnot ↦ ?_)
  · have hsum : x + y = a + b := Finset.mem_antidiagonal.mp hxy
    rcases lt_trichotomy x a with hlt | heq | hgt
    · have hy : b < y := by omega
      rw [coeff_eq_zero_of_natDegree_lt (hq.trans_lt hy), mul_zero]
    · exfalso
      exact hne (Prod.ext heq (by omega))
    · rw [coeff_eq_zero_of_natDegree_lt (hp.trans_lt hgt), zero_mul]
  · exfalso
    exact hnot (Finset.mem_antidiagonal.mpr rfl)

private lemma natDegree_prod_le_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ[X])
    (d : ι → ℕ) (hf : ∀ i ∈ s, (f i).natDegree ≤ d i) :
    (∏ i ∈ s, f i).natDegree ≤ ∑ i ∈ s, d i :=
  (natDegree_prod_le s f).trans (Finset.sum_le_sum hf)

private lemma coeff_prod_sum_of_natDegree_le {ι : Type*} (s : Finset ι) (f : ι → ℝ[X])
    (d : ι → ℕ) (hf : ∀ i ∈ s, (f i).natDegree ≤ d i) :
    (∏ i ∈ s, f i).coeff (∑ i ∈ s, d i) = ∏ i ∈ s, (f i).coeff (d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa : (f a).natDegree ≤ d a := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, (f i).natDegree ≤ d i := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha,
      coeff_mul_add_of_natDegree_le hfa (natDegree_prod_le_sum s f d hfs), ih hfs]

private lemma hermitePadePolyMatrix_entry_natDegree_le {m : ℕ} (α : Fin (m + 1) → ℝ)
    {ℓ : Fin (m + 1) → ℕ} (hℓ : ∀ s, 1 ≤ ℓ s) (u j : Fin (m + 1)) :
    (hermitePadePolyMatrix α ℓ u j).natDegree ≤
      (∑ s : Fin (m + 1), ℓ s) - 1 - Real.hermitePadeRedWeight ℓ u j := by
  rw [hermitePadePolyMatrix_apply]
  have h := natDegree_hermitePadePoly_le α (Real.hermitePadeRedWeight ℓ u) j
  rwa [Real.sum_hermitePadeRedWeight ℓ (hℓ u)] at h

private lemma sum_sub_weight_eq {m : ℕ} (ℓ : Fin (m + 1) → ℕ) :
    ∑ j : Fin (m + 1), ((∑ s : Fin (m + 1), ℓ s) - ℓ j) = m * ∑ s : Fin (m + 1), ℓ s := by
  set L := ∑ s : Fin (m + 1), ℓ s
  have hadd : ∑ j : Fin (m + 1), ((L - ℓ j) + ℓ j) = ∑ _j : Fin (m + 1), L := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hle : ℓ j ≤ L := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
    omega
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, smul_eq_mul] at hadd
  change (∑ j : Fin (m + 1), (L - ℓ j)) + L = (m + 1) * L at hadd
  rw [Nat.add_mul, one_mul] at hadd
  omega

private lemma perm_prod_natDegree_lt_of_ne_one {m : ℕ} (α : Fin (m + 1) → ℝ)
    {ℓ : Fin (m + 1) → ℕ} (hℓ : ∀ s, 1 ≤ ℓ s) {σ : Equiv.Perm (Fin (m + 1))}
    (hσ : σ ≠ 1) :
    (∏ j : Fin (m + 1), hermitePadePolyMatrix α ℓ (σ j) j).natDegree <
      m * ∑ s : Fin (m + 1), ℓ s := by
  set L := ∑ s : Fin (m + 1), ℓ s
  have hle : ∀ j : Fin (m + 1),
      (L - 1 - Real.hermitePadeRedWeight ℓ (σ j) j) ≤ L - ℓ j := by
    intro j
    by_cases hj : j = σ j
    · rw [Real.hermitePadeRedWeight_apply, ite_eq_left hj]
      have h1 : 1 ≤ ℓ j := hℓ j
      have hL : ℓ j ≤ L := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
      omega
    · rw [Real.hermitePadeRedWeight_apply, ite_eq_right hj]
      omega
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin (m + 1), σ j₀ ≠ j₀ := by
    by_contra! hall
    exact hσ (Equiv.ext hall)
  have hlt : (L - 1 - Real.hermitePadeRedWeight ℓ (σ j₀) j₀) < L - ℓ j₀ := by
    rw [Real.hermitePadeRedWeight_apply, ite_eq_right hj₀.symm]
    have hsum2 : ℓ j₀ + ℓ (σ j₀) ≤ L := by
      rw [← Finset.sum_pair hj₀.symm]
      exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
    have h1 : 1 ≤ ℓ (σ j₀) := hℓ (σ j₀)
    omega
  refine lt_of_le_of_lt (natDegree_prod_le_sum Finset.univ _ _ (fun j _ ↦
    hermitePadePolyMatrix_entry_natDegree_le α hℓ (σ j) j)) ?_
  rw [← sum_sub_weight_eq ℓ]
  exact Finset.sum_lt_sum (fun j _ ↦ hle j) ⟨j₀, Finset.mem_univ j₀, hlt⟩

private lemma natDegree_sign_mul_le {m : ℕ} (σ : Equiv.Perm (Fin (m + 1))) (p : ℝ[X]) :
    ((Equiv.Perm.sign σ : ℝ[X]) * p).natDegree ≤ p.natDegree := by
  refine (natDegree_mul_le).trans ?_
  have hsign : ((Equiv.Perm.sign σ : ℝ[X])).natDegree = 0 := by
    rw [show (Equiv.Perm.sign σ : ℝ[X]) = C ((Equiv.Perm.sign σ : ℤ) : ℝ) by simp, natDegree_C]
  simp [hsign]

/-- Degree upper bound on the determinant of `Polynomial.hermitePadePolyMatrix`:
`natDegree ≤ m * ∑ s, ℓ s` whenever `∀ s, 1 ≤ ℓ s`. -/
theorem natDegree_det_hermitePadePolyMatrix_le {m : ℕ} (α : Fin (m + 1) → ℝ)
    {ℓ : Fin (m + 1) → ℕ} (hℓ : ∀ s, 1 ≤ ℓ s) :
    (hermitePadePolyMatrix α ℓ).det.natDegree ≤ m * ∑ s : Fin (m + 1), ℓ s := by
  classical
  rw [Matrix.det_apply']
  refine natDegree_sum_le_of_forall_le _ _ fun σ _ ↦ (natDegree_sign_mul_le σ _).trans ?_
  by_cases hσ : σ = 1
  · subst hσ
    refine (natDegree_prod_le_sum Finset.univ _ _ (fun j _ ↦
      hermitePadePolyMatrix_entry_natDegree_le α hℓ j j)).trans_eq ?_
    rw [← sum_sub_weight_eq ℓ]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Real.hermitePadeRedWeight_apply, ite_eq_left rfl]
    have h1 : 1 ≤ ℓ j := hℓ j
    have hL : ℓ j ≤ ∑ s : Fin (m + 1), ℓ s :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
    omega
  · exact (perm_prod_natDegree_lt_of_ne_one α hℓ hσ).le

/-- Exact `(m * ∑ s, ℓ s)`-th coefficient of `(Polynomial.hermitePadePolyMatrix α ℓ).det`
whenever `∀ s, 1 ≤ ℓ s`. -/
theorem coeff_det_hermitePadePolyMatrix {m : ℕ} (α : Fin (m + 1) → ℝ)
    {ℓ : Fin (m + 1) → ℕ} (hℓ : ∀ s, 1 ≤ ℓ s) :
    (hermitePadePolyMatrix α ℓ).det.coeff (m * ∑ s : Fin (m + 1), ℓ s) =
      ∏ j : Fin (m + 1),
        (((ℓ j - 1).factorial : ℝ) * (-1 : ℝ) ^ (ℓ j - 1) *
          ∏ s ∈ Finset.univ.erase j, (α s - α j) ^ (ℓ s)) := by
  classical
  set L := ∑ s : Fin (m + 1), ℓ s
  rw [Matrix.det_apply', finsetSum_coeff, Finset.sum_eq_single (1 : Equiv.Perm (Fin (m + 1)))]
  · simp only [map_one, Units.val_one, Int.cast_one, one_mul, Equiv.Perm.coe_one, id_eq]
    have hdeg_diag : ∀ j ∈ (Finset.univ : Finset (Fin (m + 1))),
        (hermitePadePolyMatrix α ℓ j j).natDegree ≤ L - ℓ j := fun j _ ↦ by
      have h := hermitePadePolyMatrix_entry_natDegree_le α hℓ j j
      rw [Real.hermitePadeRedWeight_apply, ite_eq_left rfl] at h
      have h1 : 1 ≤ ℓ j := hℓ j
      have hL : ℓ j ≤ L := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
      rwa [show L - 1 - (ℓ j - 1) = L - ℓ j by omega] at h
    rw [← sum_sub_weight_eq ℓ, coeff_prod_sum_of_natDegree_le Finset.univ _ _ hdeg_diag]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have h1 : 1 ≤ ℓ j := hℓ j
    have hL : ℓ j ≤ L := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
    have htop := coeff_hermitePadePoly_top α (Real.hermitePadeRedWeight ℓ j) j
    rw [Real.sum_hermitePadeRedWeight ℓ h1, Real.hermitePadeRedWeight_apply, ite_eq_left rfl,
      show L - 1 - (ℓ j - 1) = L - ℓ j by omega] at htop
    rw [hermitePadePolyMatrix_apply, htop]
    congr 1
    exact Finset.prod_congr rfl fun s hs ↦ by
      rw [Real.hermitePadeRedWeight_apply, ite_eq_right (Finset.ne_of_mem_erase hs)]
  · intro σ _ hσ
    exact coeff_eq_zero_of_natDegree_lt
      ((natDegree_sign_mul_le σ _).trans_lt (perm_prod_natDegree_lt_of_ne_one α hℓ hσ))
  · intro hnot; exact absurd (Finset.mem_univ _) hnot

/-- Local vanishing-order bound on $[-1, 1]$ for the polynomial Padé determinant:
there exists $K > 0$ such that $|\det(M(t))| \le K |t|^{m L}$ for all $t \in [-1, 1]$. -/
theorem exists_pos_abs_eval_det_hermitePadePolyMatrix_le {m : ℕ} (α : Fin (m + 1) → ℝ)
    {ℓ : Fin (m + 1) → ℕ} (hℓ : ∀ s, 1 ≤ ℓ s) :
    ∃ K > 0, ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      |((hermitePadePolyMatrix α ℓ).det).eval t| ≤ K * |t| ^ (m * ∑ s : Fin (m + 1), ℓ s) := by
  classical
  set L := ∑ s : Fin (m + 1), ℓ s
  have hL_pos : 1 ≤ L :=
    (hℓ 0).trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ 0))
  have hcol0 : ∀ u : Fin (m + 1), ∃ M₀ > 0, ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      |(hermitePadePoly α (Real.hermitePadeRedWeight ℓ u) 0).eval t| ≤ M₀ := fun u ↦ by
    obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((hermitePadePoly α (Real.hermitePadeRedWeight ℓ u) 0).continuous.continuousOn)
    refine ⟨max M₀ 0 + 1, by positivity, fun t ht ↦ ?_⟩
    exact (Real.norm_eq_abs _ ▸ hM₀ t ht).trans (by linarith [le_max_left M₀ 0])
  have hrem : ∀ u j : Fin (m + 1), ∃ C > 0, ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      |Real.hermitePadeRemainder α (Real.hermitePadeRedWeight ℓ u) j t| ≤ C * |t| ^ L := by
    intro u j
    obtain ⟨C, hCpos, hC⟩ :=
      Real.exists_pos_abs_hermitePadeRemainder_le α (Real.hermitePadeRedWeight ℓ u) j
    refine ⟨C, hCpos, fun t ht ↦ ?_⟩
    have hsum : (∑ s : Fin (m + 1), Real.hermitePadeRedWeight ℓ u s) + 1 = L := by
      rw [Real.sum_hermitePadeRedWeight ℓ (hℓ u)]; omega
    simpa only [hsum] using hC t ht
  choose M₀ _ hM₀ using hcol0
  choose C hC_pos hC using hrem
  let base : ℝ := (∏ u : Fin (m + 1), max (M₀ u) 1) *
    ∏ j : Fin m, (∑ u : Fin (m + 1), C u j.succ)
  let K : ℝ := (∑ _σ : Equiv.Perm (Fin (m + 1)), base) + 1
  have hbase_nn : 0 ≤ base := mul_nonneg
    (Finset.prod_nonneg fun _ _ ↦ le_max_of_le_right zero_le_one)
    (Finset.prod_nonneg fun j _ ↦ Finset.sum_nonneg fun u _ ↦ (hC_pos u j.succ).le)
  have hsum_nn : 0 ≤ ∑ _σ : Equiv.Perm (Fin (m + 1)), base :=
    Finset.sum_nonneg fun _ _ ↦ hbase_nn
  refine ⟨K, by linarith, fun t ht ↦ ?_⟩
  let A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := (hermitePadePolyMatrix α ℓ).map (evalRingHom t)
  let B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := fun u j ↦
    if j = 0 then A u 0 else -Real.hermitePadeRemainder α (Real.hermitePadeRedWeight ℓ u) j t
  have hdet_eval : ((hermitePadePolyMatrix α ℓ).det).eval t = A.det :=
    RingHom.map_det (evalRingHom t) (hermitePadePolyMatrix α ℓ)
  have hdet_AB : A.det = B.det := by
    rw [← Matrix.det_transpose A, ← Matrix.det_transpose B]
    refine Matrix.det_eq_of_forall_row_eq_smul_add_const
      (fun j ↦ if j = 0 then 0 else Real.exp ((α j - α 0) * t)) 0 (ite_eq_left rfl) fun j u ↦ ?_
    simp only [Matrix.transpose_apply]
    by_cases hj : j = 0
    · subst hj; simp [B]
    · simp only [B, ite_eq_right hj, ite_eq_left rfl, Real.hermitePadeRemainder_def,
        A, Matrix.map_apply, coe_evalRingHom, hermitePadePolyMatrix_apply]
      ring
  rw [hdet_eval, hdet_AB, Matrix.det_apply']
  have hperm_bound : ∀ σ : Equiv.Perm (Fin (m + 1)),
      |(Equiv.Perm.sign σ : ℝ) * ∏ j : Fin (m + 1), B (σ j) j| ≤ base * |t| ^ (m * L) := by
    intro σ
    have hsign_abs : |(Equiv.Perm.sign σ : ℝ)| = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [abs_mul, hsign_abs, one_mul, Finset.abs_prod, Fin.prod_univ_succ]
    have h0 : |B (σ 0) 0| ≤ ∏ u : Fin (m + 1), max (M₀ u) 1 := by
      simp only [B, ite_eq_left rfl, A, Matrix.map_apply, coe_evalRingHom,
        hermitePadePolyMatrix_apply]
      exact (hM₀ (σ 0) t ht).trans (Finset.le_prod_max_one (Finset.mem_univ _) M₀)
    have hsucc : ∏ j : Fin m, |B (σ j.succ) j.succ| ≤
        (∏ j : Fin m, ∑ u : Fin (m + 1), C u j.succ) * |t| ^ (m * L) := by
      have hprod_le : ∏ j : Fin m, |B (σ j.succ) j.succ| ≤
          ∏ j : Fin m, ((∑ u : Fin (m + 1), C u j.succ) * |t| ^ L) := by
        refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun j _ ↦ ?_
        simp only [B, ite_eq_right (Fin.succ_ne_zero j), abs_neg]
        exact (hC (σ j.succ) j.succ t ht).trans (mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (fun u _ ↦ (hC_pos u j.succ).le) (Finset.mem_univ (σ j.succ)))
          (pow_nonneg (abs_nonneg _) _))
      refine hprod_le.trans_eq ?_
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, ← pow_mul, mul_comm L m]
    have hmul := mul_le_mul h0 hsucc (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)
      (Finset.prod_nonneg fun _ _ ↦ le_max_of_le_right zero_le_one)
    simpa only [base, mul_assoc] using hmul
  calc |∑ σ : Equiv.Perm (Fin (m + 1)),
        (Equiv.Perm.sign σ : ℝ) * ∏ j : Fin (m + 1), B (σ j) j|
      ≤ ∑ σ : Equiv.Perm (Fin (m + 1)),
          |(Equiv.Perm.sign σ : ℝ) * ∏ j : Fin (m + 1), B (σ j) j| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ (∑ _σ : Equiv.Perm (Fin (m + 1)), base) * |t| ^ (m * L) := by
        rw [Finset.sum_mul]; exact Finset.sum_le_sum fun σ _ ↦ hperm_bound σ
    _ ≤ K * |t| ^ (m * L) := by gcongr; dsimp [K]; linarith

/-- If $P \in \mathbb{R}[X]$ has degree at most $D$ and satisfies $|P(t)| \le K |t|^D$ on
$[-1, 1]$ for some $K > 0$, then $P = \mathrm{monomial}\, D \, (P.\mathrm{coeff}\, D)$. -/
theorem eq_monomial_of_abs_eval_le_pow {P : ℝ[X]} {D : ℕ} (hdeg : P.natDegree ≤ D)
    (hbound : ∃ K > 0, ∀ t ∈ Set.Icc (-1 : ℝ) 1, |P.eval t| ≤ K * |t| ^ D) :
    P = monomial D (P.coeff D) := by
  obtain ⟨K, hKpos, hK⟩ := hbound
  have hzero : ∀ d < D, P.coeff d = 0 := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro hdD
      by_contra hne
      let B : ℝ := ∑ k ∈ Finset.Ico (d + 1) (D + 1), |P.coeff k|
      have hB_nonneg : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      have hBK_pos : 0 < B + K := by linarith
      let t : ℝ := min 1 (|P.coeff d| / (2 * (B + K)))
      have ht_pos : 0 < t := lt_min one_pos (div_pos (abs_pos.mpr hne) (by positivity))
      have ht_le_one : t ≤ 1 := min_le_left _ _
      have ht_mem : t ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith, ht_le_one⟩
      have heval : P.eval t = P.coeff d * t ^ d +
          ∑ k ∈ Finset.Ico (d + 1) (D + 1), P.coeff k * t ^ k := by
        rw [P.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg),
          ← Finset.sum_range_add_sum_Ico (fun k ↦ P.coeff k * t ^ k) (by omega : d ≤ D + 1)]
        have hlt_d : ∑ k ∈ Finset.range d, P.coeff k * t ^ k = 0 := by
          refine Finset.sum_eq_zero fun k hk ↦ ?_
          have hkd : k < d := Finset.mem_range.mp hk
          rw [ih k hkd (hkd.trans hdD), zero_mul]
        rw [hlt_d, zero_add]
        exact Finset.sum_eq_sum_Ico_succ_bot (by omega : d < D + 1) (fun k ↦ P.coeff k * t ^ k)
      have htri : |P.coeff d| * t ^ d ≤
          |P.eval t| + ∑ k ∈ Finset.Ico (d + 1) (D + 1), |P.coeff k| * t ^ k := by
        have h1 : P.coeff d * t ^ d =
            P.eval t - ∑ k ∈ Finset.Ico (d + 1) (D + 1), P.coeff k * t ^ k := by linarith
        have h2 : |P.coeff d * t ^ d| ≤
            |P.eval t| + |∑ k ∈ Finset.Ico (d + 1) (D + 1), P.coeff k * t ^ k| :=
          h1 ▸ abs_sub _ _
        rw [abs_mul, abs_of_pos (pow_pos ht_pos d)] at h2
        refine h2.trans ?_
        gcongr
        refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun k _ ↦ ?_)
        rw [abs_mul, abs_of_pos (pow_pos ht_pos k)]
      have hsum_le : ∑ k ∈ Finset.Ico (d + 1) (D + 1), |P.coeff k| * t ^ k ≤
          B * t ^ (d + 1) := by
        rw [show B * t ^ (d + 1) = ∑ k ∈ Finset.Ico (d + 1) (D + 1), |P.coeff k| * t ^ (d + 1) by
          rw [Finset.sum_mul]]
        refine Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one ht_pos.le ht_le_one (Finset.mem_Ico.mp hk).1) (abs_nonneg _)
      have hK_le : |P.eval t| ≤ K * t ^ (d + 1) := by
        calc |P.eval t| ≤ K * |t| ^ D := hK t ht_mem
          _ = K * t ^ D := by rw [abs_of_pos ht_pos]
          _ ≤ K * t ^ (d + 1) := mul_le_mul_of_nonneg_left
              (pow_le_pow_of_le_one ht_pos.le ht_le_one (Nat.succ_le_of_lt hdD)) hKpos.le
      have hcomb : |P.coeff d| * t ^ d ≤ (B + K) * t * t ^ d := by
        have hsum : |P.coeff d| * t ^ d ≤ (B + K) * t ^ (d + 1) := by linarith
        simpa only [pow_succ', mul_assoc] using hsum
      have hdiv := le_of_mul_le_mul_right hcomb (pow_pos ht_pos d)
      have ht_ub : (B + K) * t ≤ |P.coeff d| / 2 := by
        calc (B + K) * t ≤ (B + K) * (|P.coeff d| / (2 * (B + K))) :=
              mul_le_mul_of_nonneg_left (min_le_right _ _) hBK_pos.le
          _ = |P.coeff d| / 2 := by field_simp [hBK_pos.ne']
      linarith [abs_pos.mpr hne]
  ext k
  rcases lt_trichotomy k D with hlt | rfl | hgt
  · rw [coeff_monomial_apply, ite_eq_right hlt.ne', hzero k hlt]
  · rw [coeff_monomial_apply, ite_eq_left rfl]
  · rw [coeff_monomial_apply, ite_eq_right hgt.ne,
      coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt hgt)]

/-- **Exact polynomial Padé determinant formula**: whenever `∀ s, 1 ≤ ℓ s`,
$\det(M(X)) = C_0 X^{m L}$ where $L = \sum_s \ell_s$ and
$C_0 = \prod_j (\ell_j - 1)! (-1)^{\ell_j - 1} \prod_{s \ne j} (\alpha_s - \alpha_j)^{\ell_s}$. -/
theorem det_hermitePadePolyMatrix {m : ℕ} (α : Fin (m + 1) → ℝ) {ℓ : Fin (m + 1) → ℕ}
    (hℓ : ∀ s, 1 ≤ ℓ s) :
    (hermitePadePolyMatrix α ℓ).det =
      monomial (m * ∑ s : Fin (m + 1), ℓ s)
        (∏ j : Fin (m + 1),
          (((ℓ j - 1).factorial : ℝ) * (-1 : ℝ) ^ (ℓ j - 1) *
            ∏ s ∈ Finset.univ.erase j, (α s - α j) ^ (ℓ s))) := by
  rw [eq_monomial_of_abs_eval_le_pow (natDegree_det_hermitePadePolyMatrix_le α hℓ)
    (exists_pos_abs_eval_det_hermitePadePolyMatrix_le α hℓ),
    coeff_det_hermitePadePolyMatrix α hℓ]

/-- **Determinant nonvanishing**: for injective nodes $\alpha$, positive weights
`∀ s, 1 ≤ ℓ s`, and nonzero $t \in \mathbb{R}$, the evaluated Padé matrix
`(hermitePadePolyMatrix α ℓ).map (Polynomial.eval t)` is nonsingular. -/
theorem det_map_eval_hermitePadePolyMatrix_ne_zero {m : ℕ} {α : Fin (m + 1) → ℝ}
    (hα : Function.Injective α) {ℓ : Fin (m + 1) → ℕ} (hℓ : ∀ s, 1 ≤ ℓ s)
    {t : ℝ} (ht : t ≠ 0) :
    ((hermitePadePolyMatrix α ℓ).map (eval t)).det ≠ 0 := by
  have hdet : ((hermitePadePolyMatrix α ℓ).map (eval t)).det =
      ((hermitePadePolyMatrix α ℓ).det).eval t := by
    have hmap : (hermitePadePolyMatrix α ℓ).map (eval t) =
        (evalRingHom t).mapMatrix (hermitePadePolyMatrix α ℓ) := rfl
    rw [hmap, ← RingHom.map_det, coe_evalRingHom]
  rw [hdet, det_hermitePadePolyMatrix α hℓ, eval_monomial]
  refine mul_ne_zero ?_ (pow_ne_zero _ ht)
  rw [Finset.prod_ne_zero_iff]
  intro j _
  refine mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
    (pow_ne_zero _ (by norm_num))) ?_
  rw [Finset.prod_ne_zero_iff]
  intro s hs
  exact pow_ne_zero _ (sub_ne_zero.mpr (hα.ne (Finset.ne_of_mem_erase hs)))

end Polynomial

end HermitePadeDet

/-! ### Part 4: Equispaced Rational-Grid Specialization -/

section RatGridPade

namespace Real

/-- Equispaced rational nodes $s \mapsto s / n$ for $s \in \mathrm{Fin}\,(k + 1)$. -/
noncomputable def ratGridNodes (n k : ℕ) : Fin (k + 1) → ℝ :=
  fun s ↦ ((s : ℕ) : ℝ) / (n : ℝ)

/-- Definitional expansion of `Real.ratGridNodes`. -/
lemma ratGridNodes_def (n k : ℕ) :
    ratGridNodes n k = fun s : Fin (k + 1) ↦ ((s : ℕ) : ℝ) / (n : ℝ) :=
  rfl

/-- Componentwise evaluation of `Real.ratGridNodes`. -/
@[simp, grind =]
lemma ratGridNodes_apply (n k : ℕ) (s : Fin (k + 1)) :
    ratGridNodes n k s = ((s : ℕ) : ℝ) / (n : ℝ) :=
  rfl

/-- The initial rational-grid node vanishes: `Real.ratGridNodes n k 0 = 0`. -/
lemma ratGridNodes_zero (n k : ℕ) : ratGridNodes n k 0 = 0 := by
  simp

/-- When $1 \le n$, the rational grid `Real.ratGridNodes n k` is injective. -/
theorem ratGridNodes_injective {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    Function.Injective (ratGridNodes n k) := by
  intro a b hab
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcast : ((a : ℕ) : ℝ) = ((b : ℕ) : ℝ) := by
    simpa [ratGridNodes_apply, div_eq_mul_inv, hn_ne] using hab
  exact Fin.ext (Nat.cast_injective hcast)

/-- Reduced uniform weight vector on `Fin (k + 1)` with weight $\ell - 1$ at $u$ and $\ell$
elsewhere. -/
def uniformRedWeight (k ℓ : ℕ) (u : Fin (k + 1)) : Fin (k + 1) → ℕ :=
  hermitePadeRedWeight (fun _ ↦ ℓ) u

/-- Definitional expansion of `Real.uniformRedWeight`. -/
lemma uniformRedWeight_def (k ℓ : ℕ) (u : Fin (k + 1)) :
    uniformRedWeight k ℓ u = hermitePadeRedWeight (fun _ ↦ ℓ) u :=
  rfl

/-- Componentwise evaluation of `Real.uniformRedWeight`. -/
@[simp, grind =]
lemma uniformRedWeight_apply (k ℓ : ℕ) (u s : Fin (k + 1)) :
    uniformRedWeight k ℓ u s = if s = u then ℓ - 1 else ℓ :=
  rfl

/-- Total reduced uniform weight is $(k + 1) \ell - 1$ whenever $1 \le \ell$. -/
lemma sum_uniformRedWeight (k : ℕ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (u : Fin (k + 1)) :
    ∑ s : Fin (k + 1), uniformRedWeight k ℓ u s = (k + 1) * ℓ - 1 := by
  rw [uniformRedWeight, hermitePadeRedWeight_def]
  have h := sum_hermitePadeRedWeight (fun _ : Fin (k + 1) ↦ ℓ) (u := u) hℓ
  simpa [Finset.sum_const, Finset.card_fin, smul_eq_mul] using h

end Real

namespace Polynomial

/-- Denominator-cleared rational-grid Padé polynomial
$\frac{n^{k \ell}}{(\ell - 1)!} P_j(\alpha^{(n)}, \ell^{(u)})$. -/
noncomputable def clearedRatGridPoly (n k ℓ : ℕ) (u j : Fin (k + 1)) : ℝ[X] :=
  C (((n : ℝ) ^ (k * ℓ)) / (((ℓ - 1).factorial : ℝ))) *
    hermitePadePoly (Real.ratGridNodes n k) (Real.uniformRedWeight k ℓ u) j

/-- Definitional expansion of `Polynomial.clearedRatGridPoly`. -/
lemma clearedRatGridPoly_def (n k ℓ : ℕ) (u j : Fin (k + 1)) :
    clearedRatGridPoly n k ℓ u j =
      C (((n : ℝ) ^ (k * ℓ)) / (((ℓ - 1).factorial : ℝ))) *
        hermitePadePoly (Real.ratGridNodes n k) (Real.uniformRedWeight k ℓ u) j :=
  rfl

/-- Pointwise evaluation of `Polynomial.clearedRatGridPoly`. -/
@[simp, grind =]
theorem eval_clearedRatGridPoly (n k ℓ : ℕ) (u j : Fin (k + 1)) (t : ℝ) :
    (clearedRatGridPoly n k ℓ u j).eval t =
      ((n : ℝ) ^ (k * ℓ) / ((ℓ - 1).factorial : ℝ)) *
        (hermitePadePoly (Real.ratGridNodes n k) (Real.uniformRedWeight k ℓ u) j).eval t := by
  simp [clearedRatGridPoly]

end Polynomial

namespace Real

/-- Denominator-cleared rational-grid Padé remainder
$\frac{n^{k \ell}}{(\ell - 1)!} R_j(\alpha^{(n)}, \ell^{(u)}; t)$. -/
noncomputable def clearedRatGridRemainder (n k ℓ : ℕ) (u j : Fin (k + 1)) (t : ℝ) : ℝ :=
  ((n : ℝ) ^ (k * ℓ) / ((ℓ - 1).factorial : ℝ)) *
    hermitePadeRemainder (ratGridNodes n k) (uniformRedWeight k ℓ u) j t

/-- Definitional expansion of `Real.clearedRatGridRemainder`. -/
lemma clearedRatGridRemainder_def (n k ℓ : ℕ) (u j : Fin (k + 1)) (t : ℝ) :
    clearedRatGridRemainder n k ℓ u j t =
      ((n : ℝ) ^ (k * ℓ) / ((ℓ - 1).factorial : ℝ)) *
        hermitePadeRemainder (ratGridNodes n k) (uniformRedWeight k ℓ u) j t :=
  rfl

/-- Expression of `Real.clearedRatGridRemainder` as a linear form in
$\exp((j / n) t)$ with coefficients given by `Polynomial.clearedRatGridPoly`. -/
theorem clearedRatGridRemainder_eq_sub (n k ℓ : ℕ) (u j : Fin (k + 1)) (t : ℝ) :
    clearedRatGridRemainder n k ℓ u j t =
      Real.exp (((j : ℕ) : ℝ) / (n : ℝ) * t) *
          (Polynomial.clearedRatGridPoly n k ℓ u 0).eval t -
        (Polynomial.clearedRatGridPoly n k ℓ u j).eval t := by
  rw [clearedRatGridRemainder, hermitePadeRemainder_of_zero (ratGridNodes_zero n k),
    ratGridNodes_apply, Polynomial.eval_clearedRatGridPoly, Polynomial.eval_clearedRatGridPoly]
  ring

/-- The $0$-th cleared rational-grid remainder vanishes identically. -/
@[simp, grind =]
theorem clearedRatGridRemainder_zero_idx (n k ℓ : ℕ) (u : Fin (k + 1)) (t : ℝ) :
    clearedRatGridRemainder n k ℓ u 0 t = 0 := by
  simp [clearedRatGridRemainder]

end Real

namespace Polynomial

/-- Integer shifted generating polynomial
$\prod_{s=0}^k ((s - j) - X)^{\ell^{(u)}_s} \in \mathbb{Z}[X]$ for the equispaced rational grid. -/
noncomputable def intClearedRatGridOmega (k ℓ : ℕ) (u j : Fin (k + 1)) : ℤ[X] :=
  ∏ s : Fin (k + 1), (C ((s : ℤ) - (j : ℤ)) - X) ^ (Real.uniformRedWeight k ℓ u s)

/-- Definitional expansion of `Polynomial.intClearedRatGridOmega`. -/
lemma intClearedRatGridOmega_def (k ℓ : ℕ) (u j : Fin (k + 1)) :
    intClearedRatGridOmega k ℓ u j =
      ∏ s : Fin (k + 1), (C ((s : ℤ) - (j : ℤ)) - X) ^ (Real.uniformRedWeight k ℓ u s) :=
  rfl

/-- Explicit integer polynomial in $\mathbb{Z}[X]$ whose image in $\mathbb{R}[X]$ equals
`Polynomial.clearedRatGridPoly n k ℓ u j` whenever $1 \le n$ and $1 \le \ell$. -/
noncomputable def intClearedRatGridPoly (n k ℓ : ℕ) (u j : Fin (k + 1)) : ℤ[X] :=
  ∑ i ∈ Finset.Icc (Real.uniformRedWeight k ℓ u j) ((k + 1) * ℓ - 1),
    monomial (((k + 1) * ℓ - 1) - i)
      (((i.factorial / (ℓ - 1).factorial : ℕ) : ℤ) *
        (n : ℤ) ^ (k * ℓ - (((k + 1) * ℓ - 1) - i)) *
        (intClearedRatGridOmega k ℓ u j).coeff i)

/-- Definitional expansion of `Polynomial.intClearedRatGridPoly`. -/
lemma intClearedRatGridPoly_def (n k ℓ : ℕ) (u j : Fin (k + 1)) :
    intClearedRatGridPoly n k ℓ u j =
      ∑ i ∈ Finset.Icc (Real.uniformRedWeight k ℓ u j) ((k + 1) * ℓ - 1),
        monomial (((k + 1) * ℓ - 1) - i)
          (((i.factorial / (ℓ - 1).factorial : ℕ) : ℤ) *
            (n : ℤ) ^ (k * ℓ - (((k + 1) * ℓ - 1) - i)) *
            (intClearedRatGridOmega k ℓ u j).coeff i) :=
  rfl

private lemma coeff_comp_C_mul_X {R : Type*} [CommRing R] (Q : R[X]) (c : R) (i : ℕ) :
    (Q.comp (C c * X)).coeff i = Q.coeff i * c ^ i := by
  rw [comp_eq_sum_left, sum_def, finsetSum_coeff, Finset.sum_eq_single i]
  · rw [mul_pow, ← C_pow, ← mul_assoc, ← C_mul, C_mul_X_pow_eq_monomial, coeff_monomial_apply,
      ite_eq_left rfl]
  · intro r _ hri
    rw [mul_pow, ← C_pow, ← mul_assoc, ← C_mul, C_mul_X_pow_eq_monomial, coeff_monomial_apply,
      ite_eq_right hri]
  · intro hnot
    simp [notMem_support_iff.mp hnot]

/-- Mapping `Polynomial.intClearedRatGridPoly n k ℓ u j` along `algebraMap ℤ ℝ` recovers
`Polynomial.clearedRatGridPoly n k ℓ u j` whenever $1 \le n$ and $1 \le \ell$. -/
theorem map_intClearedRatGridPoly {n k ℓ : ℕ} (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ)
    (u j : Fin (k + 1)) :
    (intClearedRatGridPoly n k ℓ u j).map (algebraMap ℤ ℝ) =
      clearedRatGridPoly n k ℓ u j := by
  set L_red := (k + 1) * ℓ - 1
  set w := Real.uniformRedWeight k ℓ u
  set Ω_j := hermitePadeOmega (Real.hermitePadeShiftNodes (Real.ratGridNodes n k) j) w
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum_w : ∑ s : Fin (k + 1), w s = L_red := Real.sum_uniformRedWeight k hℓ u
  have hcomp : ((intClearedRatGridOmega k ℓ u j).map (algebraMap ℤ ℝ)).comp
      (C (n : ℝ) * X) = C ((n : ℝ) ^ L_red) * Ω_j := by
    rw [intClearedRatGridOmega, Polynomial.map_prod, prod_comp]
    have hprod_eq : ∏ s : Fin (k + 1),
        (((C ((s : ℤ) - (j : ℤ)) - X) ^ w s).map (algebraMap ℤ ℝ)).comp (C (n : ℝ) * X) =
        ∏ s : Fin (k + 1), (C (n : ℝ) ^ w s *
          (C (Real.hermitePadeShiftNodes (Real.ratGridNodes n k) j s) - X) ^ w s) := by
      refine Finset.prod_congr rfl fun s _ ↦ ?_
      rw [Polynomial.map_pow, pow_comp, Polynomial.map_sub, map_C, map_X, sub_comp, C_comp,
        X_comp, Real.hermitePadeShiftNodes_apply, Real.ratGridNodes_apply,
        Real.ratGridNodes_apply]
      have hfac : C ((algebraMap ℤ ℝ) ((s : ℤ) - (j : ℤ))) - C (n : ℝ) * X =
          C (n : ℝ) * (C (((s : ℕ) : ℝ) / (n : ℝ) - ((j : ℕ) : ℝ) / (n : ℝ)) - X) := by
        rw [eq_intCast, Int.cast_sub, Int.cast_natCast, Int.cast_natCast, mul_sub, ← C_mul]
        congr 2
        field_simp [hn_ne]
      rw [hfac, mul_pow]
    rw [hprod_eq, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hsum_w, ← C_pow,
      ← hermitePadeOmega_def]
  have hcoeff : ∀ i : ℕ, (n : ℝ) ^ L_red * Ω_j.coeff i =
      (((intClearedRatGridOmega k ℓ u j).coeff i : ℤ) : ℝ) * (n : ℝ) ^ i := by
    intro i
    have h1 := congrArg (fun p : ℝ[X] ↦ p.coeff i) hcomp
    rw [coeff_comp_C_mul_X, coeff_map, eq_intCast, coeff_C_mul] at h1
    exact h1.symm
  rw [clearedRatGridPoly, hermitePadePoly_eq_sum_Icc, hsum_w, Finset.mul_sum,
    intClearedRatGridPoly, Polynomial.map_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hwi : w j ≤ i := (Finset.mem_Icc.mp hi).1
  have hiL : i ≤ L_red := (Finset.mem_Icc.mp hi).2
  have hℓ1_le_w : ℓ - 1 ≤ w j := by
    change ℓ - 1 ≤ Real.uniformRedWeight k ℓ u j
    rw [Real.uniformRedWeight_apply]
    split_ifs <;> omega
  have hdvd : (ℓ - 1).factorial ∣ i.factorial :=
    Nat.factorial_dvd_factorial (hℓ1_le_w.trans hwi)
  have hfac_ne : (((ℓ - 1).factorial : ℝ)) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfac_eq : ((i.factorial : ℝ) / ((ℓ - 1).factorial : ℝ)) =
      ((i.factorial / (ℓ - 1).factorial : ℕ) : ℝ) := by
    rw [div_eq_iff hfac_ne, ← Nat.cast_mul, Nat.div_mul_cancel hdvd]
  have hdeg_le : L_red - i ≤ k * ℓ := by
    have hL : L_red = (k + 1) * ℓ - 1 := rfl
    rw [hL, Nat.add_mul, one_mul]
    omega
  have hpow_exp : (k * ℓ - (L_red - i)) + L_red = k * ℓ + i := by omega
  have hreal_coeff : ((n : ℝ) ^ (k * ℓ) / ((ℓ - 1).factorial : ℝ)) *
        ((i.factorial : ℝ) * Ω_j.coeff i) =
      (((i.factorial / (ℓ - 1).factorial : ℕ) : ℝ) * (n : ℝ) ^ (k * ℓ - (L_red - i)) *
        (((intClearedRatGridOmega k ℓ u j).coeff i : ℤ) : ℝ)) := by
    apply mul_left_cancel₀ (pow_ne_zero L_red hn_ne)
    calc (n : ℝ) ^ L_red *
          (((n : ℝ) ^ (k * ℓ) / ((ℓ - 1).factorial : ℝ)) * ((i.factorial : ℝ) * Ω_j.coeff i))
        = ((i.factorial : ℝ) / ((ℓ - 1).factorial : ℝ)) * (n : ℝ) ^ (k * ℓ) *
            ((n : ℝ) ^ L_red * Ω_j.coeff i) := by ring
      _ = ((i.factorial / (ℓ - 1).factorial : ℕ) : ℝ) * (n : ℝ) ^ (k * ℓ + i) *
            (((intClearedRatGridOmega k ℓ u j).coeff i : ℤ) : ℝ) := by
            rw [hfac_eq, hcoeff i, pow_add]; ring
      _ = (n : ℝ) ^ L_red *
            (((i.factorial / (ℓ - 1).factorial : ℕ) : ℝ) * (n : ℝ) ^ (k * ℓ - (L_red - i)) *
              (((intClearedRatGridOmega k ℓ u j).coeff i : ℤ) : ℝ)) := by
            rw [← hpow_exp, pow_add]; ring
  rw [map_monomial, C_mul_monomial, eq_intCast]
  congr 1
  simpa only [Int.cast_mul, Int.cast_pow, Int.cast_natCast] using hreal_coeff.symm

/-- **Integrality of denominator-cleared rational-grid Padé polynomials**: whenever
$1 \le n$ and $1 \le \ell$, `Polynomial.clearedRatGridPoly n k ℓ u j` lies in the image of
$\mathbb{Z}[X] \to \mathbb{R}[X]$. -/
theorem exists_intPoly_clearedRatGridPoly {n k ℓ : ℕ} (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ)
    (u j : Fin (k + 1)) :
    ∃ P : ℤ[X], P.map (algebraMap ℤ ℝ) = clearedRatGridPoly n k ℓ u j :=
  ⟨intClearedRatGridPoly n k ℓ u j, map_intClearedRatGridPoly hn hℓ u j⟩

end Polynomial

namespace Real

/-- Explicit $(k + 1) \times (k + 1)$ integer approximation matrix at $t = 1$ for the equispaced
rational grid $s \mapsto s / n$: column $0$ holds `P_0(1)` and column $j + 1$ holds
`-P_{j+1}(1)`. -/
noncomputable def ratGridApproxMatrix (n k ℓ : ℕ) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ :=
  fun u j ↦
    if j = 0 then (Polynomial.intClearedRatGridPoly n k ℓ u 0).eval 1
    else -(Polynomial.intClearedRatGridPoly n k ℓ u j).eval 1

/-- Definitional expansion of `Real.ratGridApproxMatrix`. -/
lemma ratGridApproxMatrix_def (n k ℓ : ℕ) :
    ratGridApproxMatrix n k ℓ =
      fun u j ↦
        if j = 0 then (Polynomial.intClearedRatGridPoly n k ℓ u 0).eval 1
        else -(Polynomial.intClearedRatGridPoly n k ℓ u j).eval 1 :=
  rfl

/-- Entrywise evaluation of `Real.ratGridApproxMatrix`. -/
@[simp, grind =]
lemma ratGridApproxMatrix_apply (n k ℓ : ℕ) (u j : Fin (k + 1)) :
    ratGridApproxMatrix n k ℓ u j =
      if j = 0 then (Polynomial.intClearedRatGridPoly n k ℓ u 0).eval 1
      else -(Polynomial.intClearedRatGridPoly n k ℓ u j).eval 1 :=
  rfl

/-- Column $0$ of `Real.ratGridApproxMatrix` casts to `(clearedRatGridPoly n k ℓ u 0).eval 1`
whenever $1 \le n$ and $1 \le \ell$. -/
theorem ratGridApproxMatrix_zero {n k ℓ : ℕ} (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ)
    (u : Fin (k + 1)) :
    (ratGridApproxMatrix n k ℓ u 0 : ℝ) =
      (Polynomial.clearedRatGridPoly n k ℓ u 0).eval 1 := by
  rw [ratGridApproxMatrix_apply, ite_eq_left rfl,
    ← Polynomial.map_intClearedRatGridPoly hn hℓ u 0]
  simp

/-- Column $j + 1$ of `Real.ratGridApproxMatrix` casts to
`-(clearedRatGridPoly n k ℓ u j.succ).eval 1` whenever $1 \le n$ and $1 \le \ell$. -/
theorem ratGridApproxMatrix_succ {n k ℓ : ℕ} (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ)
    (u : Fin (k + 1)) (j : Fin k) :
    (ratGridApproxMatrix n k ℓ u j.succ : ℝ) =
      -(Polynomial.clearedRatGridPoly n k ℓ u j.succ).eval 1 := by
  rw [ratGridApproxMatrix_apply, ite_eq_right (Fin.succ_ne_zero j), Int.cast_neg,
    ← Polynomial.map_intClearedRatGridPoly hn hℓ u j.succ]
  simp

/-- Linear-form identity for `Real.ratGridApproxMatrix` at $t = 1$:
$A_{u,0} \exp((j + 1) / n) + A_{u, j+1}$ equals
`Real.clearedRatGridRemainder n k ℓ u j.succ 1`. -/
theorem ratGridApproxMatrix_linearForm {n k ℓ : ℕ} (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ)
    (u : Fin (k + 1)) (j : Fin k) :
    (ratGridApproxMatrix n k ℓ u 0 : ℝ) * Real.exp (((j.succ : ℕ) : ℝ) / (n : ℝ)) +
        (ratGridApproxMatrix n k ℓ u j.succ : ℝ) =
      clearedRatGridRemainder n k ℓ u j.succ 1 := by
  rw [ratGridApproxMatrix_zero hn hℓ u, ratGridApproxMatrix_succ hn hℓ u j,
    clearedRatGridRemainder_eq_sub, mul_one]
  ring

/-- Nonsingularity of `Real.ratGridApproxMatrix` whenever $1 \le n$ and $1 \le \ell$. -/
theorem ratGridApproxMatrix_det_ne_zero {n k ℓ : ℕ} (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ) :
    (ratGridApproxMatrix n k ℓ).det ≠ 0 := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let c : ℝ := (n : ℝ) ^ (k * ℓ) / ((ℓ - 1).factorial : ℝ)
  have hc_ne : c ≠ 0 :=
    div_ne_zero (pow_ne_zero _ hn_ne) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  let colScale : Fin (k + 1) → ℝ := fun j ↦ if j = 0 then c else -c
  let A : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
    (Polynomial.hermitePadePolyMatrix (ratGridNodes n k) (fun _ ↦ ℓ)).map (Polynomial.eval 1)
  have hmap : (ratGridApproxMatrix n k ℓ).map (Int.castRingHom ℝ) =
      A * Matrix.diagonal colScale := by
    ext u j
    rw [Matrix.map_apply, Int.coe_castRingHom, Matrix.mul_diagonal]
    dsimp only
    by_cases hj : j = 0
    · subst hj
      rw [ratGridApproxMatrix_zero hn hℓ u, Polynomial.eval_clearedRatGridPoly]
      simp [A, colScale, c, uniformRedWeight, mul_comm]
    · obtain ⟨j', rfl⟩ := Fin.eq_succ_of_ne_zero hj
      rw [ratGridApproxMatrix_succ hn hℓ u j', Polynomial.eval_clearedRatGridPoly]
      simp [A, colScale, c, uniformRedWeight, Fin.succ_ne_zero, mul_comm]
  have hdetA : A.det ≠ 0 :=
    Polynomial.det_map_eval_hermitePadePolyMatrix_ne_zero
      (ratGridNodes_injective hn k) (fun _ ↦ hℓ) one_ne_zero
  have hdet_diag : (Matrix.diagonal colScale).det ≠ 0 := by
    rw [Matrix.det_diagonal, Finset.prod_ne_zero_iff]
    intro j _
    by_cases hj : j = 0
    · simp [colScale, hj, hc_ne]
    · simp [colScale, hj, hc_ne]
  have hdetR : (((ratGridApproxMatrix n k ℓ).det : ℤ) : ℝ) ≠ 0 := by
    change ((Int.castRingHom ℝ) (ratGridApproxMatrix n k ℓ).det) ≠ 0
    rw [RingHom.map_det]
    have hmap' : (Int.castRingHom ℝ).mapMatrix (ratGridApproxMatrix n k ℓ) =
        A * Matrix.diagonal colScale := hmap
    rw [hmap', Matrix.det_mul]
    exact mul_ne_zero hdetA hdet_diag
  exact_mod_cast hdetR

private lemma eval_hermitePadeOmega_ratGrid_uniformRedWeight (n k ℓ : ℕ) (u : Fin (k + 1))
    (x : ℝ) :
    (Polynomial.hermitePadeOmega (ratGridNodes n k) (uniformRedWeight k ℓ u)).eval x =
      (∏ s ∈ Finset.univ.erase u, (((s : ℕ) : ℝ) / (n : ℝ) - x) ^ ℓ) *
        (((u : ℕ) : ℝ) / (n : ℝ) - x) ^ (ℓ - 1) := by
  rw [Polynomial.eval_hermitePadeOmega,
    ← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ u),
    uniformRedWeight_apply, ite_eq_left rfl, ratGridNodes_apply]
  congr 1
  refine Finset.prod_congr rfl fun s hs ↦ ?_
  rw [uniformRedWeight_apply, ite_eq_right (Finset.ne_of_mem_erase hs), ratGridNodes_apply]

/-- Integrability on $\mathrm{Set.Ioi}\, 0$ of the rational-grid Laplace integrand
$y \mapsto \exp(-y) \prod_{s \ne u} (s/n - y)^\ell \cdot (u/n - y)^{\ell - 1}$. -/
theorem integrableOn_exp_neg_clearedRatGrid_Ioi (n k ℓ : ℕ) (u : Fin (k + 1)) :
    MeasureTheory.IntegrableOn
      (fun y : ℝ ↦ Real.exp (-y) *
        ((∏ s ∈ Finset.univ.erase u, (((s : ℕ) : ℝ) / (n : ℝ) - y) ^ ℓ) *
          (((u : ℕ) : ℝ) / (n : ℝ) - y) ^ (ℓ - 1)))
      (Set.Ioi 0) := by
  have h := integrableOn_exp_neg_mul_hermitePadeOmega
    (ratGridNodes n k) (uniformRedWeight k ℓ u) 0 zero_lt_one
  refine h.congr_fun (fun y _ ↦ ?_) measurableSet_Ioi
  simp only [mul_one, ratGridNodes_zero, add_zero,
    eval_hermitePadeOmega_ratGrid_uniformRedWeight]

/-- Interval-integral formula for `Real.clearedRatGridRemainder n k ℓ u j.succ 1` over
$(0)..((j + 1) / n)$ with nonsingular product integrand. -/
theorem clearedRatGridRemainder_succ_one (n k ℓ : ℕ) (u : Fin (k + 1)) (j : Fin k) :
    clearedRatGridRemainder n k ℓ u j.succ 1 =
      ((n : ℝ) ^ (k * ℓ) / ((ℓ - 1).factorial : ℝ)) *
        ∫ x in (0 : ℝ)..(((j.succ : ℕ) : ℝ) / (n : ℝ)),
          Real.exp (((j.succ : ℕ) : ℝ) / (n : ℝ) - x) *
            ((∏ s ∈ Finset.univ.erase u, (((s : ℕ) : ℝ) / (n : ℝ) - x) ^ ℓ) *
              (((u : ℕ) : ℝ) / (n : ℝ) - x) ^ (ℓ - 1)) := by
  rw [clearedRatGridRemainder, hermitePadeRemainder_eq_integral, one_pow, one_mul,
    ratGridNodes_zero, ratGridNodes_apply]
  congr 1
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  simp only [mul_one, eval_hermitePadeOmega_ratGrid_uniformRedWeight]

end Real

namespace Polynomial

/-- Laplace improper-integral formula for `(Polynomial.clearedRatGridPoly n k ℓ u 0).eval 1`
on $\mathrm{Set.Ioi}\, 0$ with nonsingular product integrand. -/
theorem eval_clearedRatGridPoly_zero_one (n k ℓ : ℕ) (u : Fin (k + 1)) :
    (clearedRatGridPoly n k ℓ u 0).eval 1 =
      ((n : ℝ) ^ (k * ℓ) / ((ℓ - 1).factorial : ℝ)) *
        ∫ y in Set.Ioi (0 : ℝ),
          Real.exp (-y) *
            ((∏ s ∈ Finset.univ.erase u, (((s : ℕ) : ℝ) / (n : ℝ) - y) ^ ℓ) *
              (((u : ℕ) : ℝ) / (n : ℝ) - y) ^ (ℓ - 1)) := by
  rw [eval_clearedRatGridPoly, eval_hermitePadePoly_eq_integral _ _ _ zero_lt_one,
    one_pow, one_mul]
  congr 1
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
  rw [mul_one, Real.ratGridNodes_zero, add_zero,
    Real.eval_hermitePadeOmega_ratGrid_uniformRedWeight]

end Polynomial

end RatGridPade
