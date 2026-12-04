module

public import PaperLib.Analysis.OrthogonalPolynomials.FavardMomentHankel.FavardHankelRecurrence
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.FieldTheory.Separable

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.EuclideanDomain.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Topology.Algebra.Order.Polynomial
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue

/-!
# Christoffel–Darboux Kernels, Real Simple Zeros, Interlacing, and Extremal Characterization

This module develops the Christoffel–Darboux theory and zero distribution of orthogonal polynomials
associated with a positive-definite moment functional $L \colon \mathbb{R}[X] \to \mathbb{R}$,
using standard Lean axioms.

## Main declarations

* `Analysis.FavardChristoffelGauss.orthonormPoly`: orthonormal polynomials $p_n$ obtained by
  normalizing `monicOrthogPoly`, together with their orthonormality, three-term recurrence,
  exact Fourier expansion `eq_sum_orthonormPoly_proj`, and Parseval identity.
* `Analysis.FavardChristoffelGauss.cdKernel`,
  `Analysis.FavardChristoffelGauss.christoffelDarboux_kernel_identity`,
  `Analysis.FavardChristoffelGauss.christoffelDarboux_confluent_pos`: the reproducing
  Christoffel–Darboux kernel $K_n(x, y) = \sum_{k < n} p_k(x) p_k(y)$, its algebraic
  Christoffel–Darboux and confluent identities, positivity on the diagonal, derivative-sign
  corollary `monicOrthogPoly_deriv_mul_prev_pos`, and coprimality of consecutive orthogonal
  polynomials.
* `Analysis.FavardChristoffelGauss.apply_pos_of_eval_nonneg`,
  `Analysis.FavardChristoffelGauss.orthogZero`,
  `Analysis.FavardChristoffelGauss.orthogPoly_roots_real_simple_in_support`,
  `Analysis.FavardChristoffelGauss.orthogPoly_consecutive_roots_strictInterlace`: sum-of-two-squares
  positivity of $L$, real simplicity and splitting of `monicOrthogPoly L n`, canonical strictly
  increasing zero enumeration, strict localization inside the interior of the measure support
  interval, and strict interlacing of consecutive zero sets.
* `Analysis.FavardChristoffelGauss.christoffelFunction`,
  `Analysis.FavardChristoffelGauss.christoffelFunction_eq_sInf`: the Christoffel function
  $\lambda_n(x_0) = K_n(x_0, x_0)^{-1}$ and its variational extremal characterization as the
  infimum of $L(P^2)$ over polynomials of degree $< n$ with $P(x_0) = 1$.
* `Analysis.FavardChristoffelGauss.legendre_zeros_interlacing_christoffel_witness`: concrete
  Legendre witness on $(-1, 1)$ computing explicit zeros, strict interlacing, and
  $\lambda_2(0) = 2$.
-/

public section

namespace Analysis.FavardChristoffelGauss

open Polynomial MeasureTheory Finset

/-! ### Section 1: Orthonormal Polynomials -/

/-- The `n`-th orthonormal polynomial associated with a positive-definite moment functional `L`,
defined by rescaling `monicOrthogPoly L n` by the reciprocal square root of its norm-square. -/
noncomputable def orthonormPoly (L : PositiveMomentFunctional) (n : ℕ) : ℝ[X] :=
  C (Real.sqrt (L (monicOrthogPoly L n ^ 2)))⁻¹ * monicOrthogPoly L n

/-- Definitional expansion of `orthonormPoly`. -/
theorem orthonormPoly_def (L : PositiveMomentFunctional) (n : ℕ) :
    orthonormPoly L n =
      C (Real.sqrt (L (monicOrthogPoly L n ^ 2)))⁻¹ * monicOrthogPoly L n := by rfl

private lemma normSq_monicOrthogPoly_pos (L : PositiveMomentFunctional) (n : ℕ) :
    0 < L (monicOrthogPoly L n ^ 2) :=
  (hankelMomentDet_pos_ratio_normSq L n).2

private lemma sqrt_normSq_monicOrthogPoly_pos (L : PositiveMomentFunctional) (n : ℕ) :
    0 < Real.sqrt (L (monicOrthogPoly L n ^ 2)) :=
  Real.sqrt_pos.mpr (normSq_monicOrthogPoly_pos L n)

private lemma inv_sqrt_normSq_monicOrthogPoly_pos (L : PositiveMomentFunctional) (n : ℕ) :
    0 < (Real.sqrt (L (monicOrthogPoly L n ^ 2)))⁻¹ :=
  inv_pos.mpr (sqrt_normSq_monicOrthogPoly_pos L n)

/-- The degree-`0` orthonormal polynomial is the constant `(√(L 1))⁻¹`. -/
@[simp, grind =]
theorem orthonormPoly_zero (L : PositiveMomentFunctional) :
    orthonormPoly L 0 = C (Real.sqrt (L 1))⁻¹ := by
  rw [orthonormPoly_def, monicOrthogPoly_zero]
  simp

/-- The `n`-th orthonormal polynomial has natural degree `n`. -/
theorem natDegree_orthonormPoly (L : PositiveMomentFunctional) (n : ℕ) :
    (orthonormPoly L n).natDegree = n := by
  rw [orthonormPoly_def, natDegree_C_mul (inv_sqrt_normSq_monicOrthogPoly_pos L n).ne',
    natDegree_monicOrthogPoly]

/-- The leading coefficient of `orthonormPoly L n` is `(√(L (P_n ^ 2)))⁻¹`. -/
theorem leadingCoeff_orthonormPoly (L : PositiveMomentFunctional) (n : ℕ) :
    (orthonormPoly L n).leadingCoeff = (Real.sqrt (L (monicOrthogPoly L n ^ 2)))⁻¹ := by
  rw [orthonormPoly_def, leadingCoeff_mul, leadingCoeff_C,
    (monicOrthogPoly_monic L n).leadingCoeff, mul_one]

/-- The leading coefficient of every orthonormal polynomial is strictly positive. -/
theorem leadingCoeff_orthonormPoly_pos (L : PositiveMomentFunctional) (n : ℕ) :
    0 < (orthonormPoly L n).leadingCoeff := by
  rw [leadingCoeff_orthonormPoly]
  exact inv_sqrt_normSq_monicOrthogPoly_pos L n

/-- Every orthonormal polynomial is nonzero. -/
theorem orthonormPoly_ne_zero (L : PositiveMomentFunctional) (n : ℕ) :
    orthonormPoly L n ≠ 0 := by
  intro h
  have hpos := leadingCoeff_orthonormPoly_pos L n
  rw [h, leadingCoeff_zero] at hpos
  exact lt_irrefl 0 hpos

/-- Orthonormality relation `L (p_m * p_n) = δ_{m, n}`. -/
theorem apply_orthonormPoly_mul (L : PositiveMomentFunctional) (m n : ℕ) :
    L (orthonormPoly L m * orthonormPoly L n) = if m = n then 1 else 0 := by
  rw [orthonormPoly_def, orthonormPoly_def]
  have hmul :
      (C (Real.sqrt (L (monicOrthogPoly L m ^ 2)))⁻¹ * monicOrthogPoly L m) *
        (C (Real.sqrt (L (monicOrthogPoly L n ^ 2)))⁻¹ * monicOrthogPoly L n) =
      ((Real.sqrt (L (monicOrthogPoly L m ^ 2)))⁻¹ *
        (Real.sqrt (L (monicOrthogPoly L n ^ 2)))⁻¹) •
        (monicOrthogPoly L m * monicOrthogPoly L n) := by
    rw [Polynomial.smul_eq_C_mul, map_mul]
    ring
  rw [hmul, L.apply_smul, apply_monicOrthogPoly_mul]
  split_ifs with hmn
  · subst hmn
    have hpos := normSq_monicOrthogPoly_pos L m
    rw [← (hankelMomentDet_pos_ratio_normSq L m).1, ← mul_inv, Real.mul_self_sqrt hpos.le,
      inv_mul_cancel₀ hpos.ne']
  · simp

/-- Three-term recurrence for the orthonormal polynomials. -/
theorem orthonormPoly_threeTermRecurrence (L : PositiveMomentFunctional) (n : ℕ) :
    X * orthonormPoly L n =
      C (Real.sqrt (recurrenceBeta L (n + 1))) * orthonormPoly L (n + 1) +
        C (recurrenceAlpha L n) * orthonormPoly L n +
        if n = 0 then 0
        else C (Real.sqrt (recurrenceBeta L n)) * orthonormPoly L (n - 1) := by
  have hrec := monicOrthogPoly_threeTermRecurrence L n
  have hXp :
      X * monicOrthogPoly L n =
        monicOrthogPoly L (n + 1) + C (recurrenceAlpha L n) * monicOrthogPoly L n +
          C (recurrenceBeta L n) * monicOrthogPoly L (n - 1) := by
    linear_combination -hrec
  have hhn : 0 < L (monicOrthogPoly L n ^ 2) := normSq_monicOrthogPoly_pos L n
  have hhn1 : 0 < L (monicOrthogPoly L (n + 1) ^ 2) := normSq_monicOrthogPoly_pos L (n + 1)
  have hsn : 0 < Real.sqrt (L (monicOrthogPoly L n ^ 2)) := Real.sqrt_pos.mpr hhn
  have hsn1 : 0 < Real.sqrt (L (monicOrthogPoly L (n + 1) ^ 2)) := Real.sqrt_pos.mpr hhn1
  have hterm1 :
      C (Real.sqrt (L (monicOrthogPoly L n ^ 2)))⁻¹ * monicOrthogPoly L (n + 1) =
        C (Real.sqrt (recurrenceBeta L (n + 1))) * orthonormPoly L (n + 1) := by
    rw [orthonormPoly_def, ← mul_assoc, ← map_mul, recurrenceBeta_succ,
      Real.sqrt_div hhn1.le, div_mul_eq_mul_div, mul_inv_cancel₀ hsn1.ne', one_div]
  have hterm2 :
      C (Real.sqrt (L (monicOrthogPoly L n ^ 2)))⁻¹ *
          (C (recurrenceAlpha L n) * monicOrthogPoly L n) =
        C (recurrenceAlpha L n) * orthonormPoly L n := by
    rw [orthonormPoly_def]; ring
  have hterm3 :
      C (Real.sqrt (L (monicOrthogPoly L n ^ 2)))⁻¹ *
          (C (recurrenceBeta L n) * monicOrthogPoly L (n - 1)) =
        if n = 0 then 0
        else C (Real.sqrt (recurrenceBeta L n)) * orthonormPoly L (n - 1) := by
    cases n with
    | zero => simp [recurrenceBeta_zero]
    | succ m =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        have hhm : 0 < L (monicOrthogPoly L m ^ 2) := normSq_monicOrthogPoly_pos L m
        have hsm : 0 < Real.sqrt (L (monicOrthogPoly L m ^ 2)) := Real.sqrt_pos.mpr hhm
        rw [orthonormPoly_def, ← mul_assoc, ← map_mul, ← mul_assoc, ← map_mul]
        congr 2
        rw [recurrenceBeta_succ, Real.sqrt_div hhn.le]
        have hsq := Real.sq_sqrt hhn.le
        have hsqm := Real.sq_sqrt hhm.le
        field_simp [hsn.ne', hsm.ne']
        rw [hsq, hsqm]
  calc
    X * orthonormPoly L n
        = C (Real.sqrt (L (monicOrthogPoly L n ^ 2)))⁻¹ * (X * monicOrthogPoly L n) := by
          rw [orthonormPoly_def]; ring
    _ = C (Real.sqrt (L (monicOrthogPoly L n ^ 2)))⁻¹ * monicOrthogPoly L (n + 1) +
          C (Real.sqrt (L (monicOrthogPoly L n ^ 2)))⁻¹ *
            (C (recurrenceAlpha L n) * monicOrthogPoly L n) +
          C (Real.sqrt (L (monicOrthogPoly L n ^ 2)))⁻¹ *
            (C (recurrenceBeta L n) * monicOrthogPoly L (n - 1)) := by
          rw [hXp]; ring
    _ = C (Real.sqrt (recurrenceBeta L (n + 1))) * orthonormPoly L (n + 1) +
          C (recurrenceAlpha L n) * orthonormPoly L n +
          if n = 0 then 0
          else C (Real.sqrt (recurrenceBeta L n)) * orthonormPoly L (n - 1) := by
          rw [hterm1, hterm2, hterm3]

private lemma exists_eq_sum_range_orthonormPoly (L : PositiveMomentFunctional) :
    ∀ (n : ℕ) {p : ℝ[X]}, p.degree < (n : WithBot ℕ) →
      ∃ c : ℕ → ℝ, p = ∑ k ∈ Finset.range n, C (c k) * orthonormPoly L k
  | 0, p, hp => by
      have hp0 : p = 0 := by
        by_contra hne
        have hle : (0 : WithBot ℕ) ≤ p.degree := by
          rw [degree_eq_natDegree hne]
          exact WithBot.coe_le_coe.mpr (Nat.zero_le _)
        exact not_lt_of_ge hle hp
      exact ⟨fun _ ↦ 0, by simp [hp0]⟩
  | n + 1, p, hp => by
      by_cases hpdeg : p.degree < (n : WithBot ℕ)
      · obtain ⟨c, hc⟩ := exists_eq_sum_range_orthonormPoly L n hpdeg
        refine ⟨fun k ↦ if k < n then c k else 0, ?_⟩
        rw [Finset.sum_range_succ]
        simp only [lt_irrefl, ↓reduceIte, map_zero, zero_mul, add_zero, hc]
        exact Finset.sum_congr rfl fun k hk ↦ by simp only [Finset.mem_range.mp hk, ↓reduceIte]
      · have hpne : p ≠ 0 := by rintro rfl; exact hpdeg (by simp)
        have hnat : p.natDegree = n := by
          rw [degree_eq_natDegree hpne] at hp hpdeg
          have h1 : p.natDegree < n + 1 := WithBot.coe_lt_coe.mp hp
          have h2 : ¬ p.natDegree < n := fun h ↦ hpdeg (WithBot.coe_lt_coe.mpr h)
          omega
        set α := p.leadingCoeff / (orthonormPoly L n).leadingCoeff
        set r := p - C α * orthonormPoly L n
        have hrdeg : r.degree < (n : WithBot ℕ) := by
          by_cases hr0 : r = 0
          · simp [hr0]
          · rw [degree_eq_natDegree hr0]
            refine WithBot.coe_lt_coe.mpr ?_
            have hle : r.natDegree ≤ n := by
              refine (natDegree_sub_le _ _).trans (max_le (le_of_eq hnat) ?_)
              by_cases hα : α = 0
              · simp [hα]
              · rw [natDegree_C_mul hα, natDegree_orthonormPoly]
            have hne_coeff : r.coeff n = 0 := by
              simp only [r, coeff_sub, coeff_C_mul]
              have hp_coeff : p.coeff n = p.leadingCoeff := by rw [← hnat, coeff_natDegree]
              have hq_coeff : (orthonormPoly L n).coeff n = (orthonormPoly L n).leadingCoeff := by
                have h := (orthonormPoly L n).coeff_natDegree
                rwa [natDegree_orthonormPoly] at h
              rw [hp_coeff, hq_coeff, div_mul_cancel₀ _ (leadingCoeff_orthonormPoly_pos L n).ne',
                sub_self]
            have hlt : r.natDegree ≠ n := fun hEq ↦
              (by rw [← hEq]; exact leadingCoeff_ne_zero.mpr hr0 : r.coeff n ≠ 0) hne_coeff
            exact Nat.lt_of_le_of_ne hle hlt
        obtain ⟨c, hc⟩ := exists_eq_sum_range_orthonormPoly L n hrdeg
        refine ⟨fun k ↦ if k < n then c k else α, ?_⟩
        rw [Finset.sum_range_succ]
        simp only [lt_irrefl, ↓reduceIte]
        have hsum :
            ∑ k ∈ Finset.range n, C (if k < n then c k else α) * orthonormPoly L k = r := by
          rw [hc]
          exact Finset.sum_congr rfl fun k hk ↦ by simp only [Finset.mem_range.mp hk, ↓reduceIte]
        rw [hsum]
        simp [r]

/-- Exact Fourier expansion of any polynomial of degree `< n` in the orthonormal basis
`{orthonormPoly L k}_{k < n}`. -/
theorem eq_sum_orthonormPoly_proj (L : PositiveMomentFunctional) {n : ℕ} {p : ℝ[X]}
    (hp : p.degree < (n : WithBot ℕ)) :
    p = ∑ k ∈ Finset.range n, C (L (p * orthonormPoly L k)) * orthonormPoly L k := by
  obtain ⟨c, hc⟩ := exists_eq_sum_range_orthonormPoly L n hp
  have hcoeff : ∀ j ∈ Finset.range n, L (p * orthonormPoly L j) = c j := by
    intro j hj
    rw [hc, Finset.sum_mul, map_sum]
    have hterm :
        ∀ k ∈ Finset.range n,
          L (C (c k) * orthonormPoly L k * orthonormPoly L j) = if k = j then c k else 0 := by
      intro k _
      rw [mul_assoc, ← Polynomial.smul_eq_C_mul, L.apply_smul, apply_orthonormPoly_mul]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' (Finset.range n) j c]
    simp only [hj, ↓reduceIte]
  conv_lhs => rw [hc]
  exact Finset.sum_congr rfl fun k hk ↦ by rw [hcoeff k hk]

/-- Existence of a `Fin n`-indexed orthonormal expansion for polynomials of degree `< n`. -/
theorem exists_eq_sum_orthonormPoly (L : PositiveMomentFunctional) {n : ℕ} {p : ℝ[X]}
    (hp : p.degree < (n : WithBot ℕ)) :
    ∃ c : Fin n → ℝ, p = ∑ k : Fin n, C (c k) * orthonormPoly L k.1 := by
  refine ⟨fun k ↦ L (p * orthonormPoly L k.1), ?_⟩
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ C (L (p * orthonormPoly L k)) * orthonormPoly L k) n]
  exact eq_sum_orthonormPoly_proj L hp

/-- Parseval identity for polynomials of degree `< n` in the orthonormal basis. -/
theorem apply_sq_eq_sum_sq_proj (L : PositiveMomentFunctional) {n : ℕ} {p : ℝ[X]}
    (hp : p.degree < (n : WithBot ℕ)) :
    L (p ^ 2) = ∑ k ∈ Finset.range n, L (p * orthonormPoly L k) ^ 2 := by
  have hsq :
      p ^ 2 = p * ∑ k ∈ Finset.range n, C (L (p * orthonormPoly L k)) * orthonormPoly L k := by
    rw [sq]
    exact congrArg (p * ·) (eq_sum_orthonormPoly_proj L hp)
  rw [hsq, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hmul :
      p * (C (L (p * orthonormPoly L k)) * orthonormPoly L k) =
        L (p * orthonormPoly L k) • (p * orthonormPoly L k) := by
    rw [Polynomial.smul_eq_C_mul]; ring
  rw [hmul, L.apply_smul, ← sq]

/-! ### Section 2: Christoffel–Darboux Reproducing Kernel and Confluent Identity -/

/-- The `n`-th Christoffel–Darboux kernel `K_n(x, y) = ∑_{k < n} p_k(x) p_k(y)`. -/
noncomputable def cdKernel (L : PositiveMomentFunctional) (n : ℕ) (x y : ℝ) : ℝ :=
  ∑ k ∈ Finset.range n, (orthonormPoly L k).eval x * (orthonormPoly L k).eval y

/-- Definitional expansion of `cdKernel`. -/
theorem cdKernel_def (L : PositiveMomentFunctional) (n : ℕ) (x y : ℝ) :
    cdKernel L n x y =
      ∑ k ∈ Finset.range n, (orthonormPoly L k).eval x * (orthonormPoly L k).eval y := by rfl

/-- The `0`-th Christoffel–Darboux kernel vanishes identically. -/
@[simp, grind =]
theorem cdKernel_zero (L : PositiveMomentFunctional) (x y : ℝ) :
    cdKernel L 0 x y = 0 := by
  simp [cdKernel_def]

/-- Recurrence step for the Christoffel–Darboux kernel. -/
theorem cdKernel_succ (L : PositiveMomentFunctional) (n : ℕ) (x y : ℝ) :
    cdKernel L (n + 1) x y =
      cdKernel L n x y + (orthonormPoly L n).eval x * (orthonormPoly L n).eval y := by
  simp [cdKernel_def, Finset.sum_range_succ]

/-- Symmetry of the Christoffel–Darboux kernel in its two arguments. -/
theorem cdKernel_symm (L : PositiveMomentFunctional) (n : ℕ) (x y : ℝ) :
    cdKernel L n x y = cdKernel L n y x := by
  simp only [cdKernel_def]
  exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

/-- Positivity of the Christoffel–Darboux kernel on the diagonal for `n ≥ 1`. -/
theorem cdKernel_diag_pos (L : PositiveMomentFunctional) {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    0 < cdKernel L n x x := by
  rw [cdKernel_def]
  have h0mem : 0 ∈ Finset.range n := Finset.mem_range.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  have h0pos : 0 < (orthonormPoly L 0).eval x * (orthonormPoly L 0).eval x := by
    rw [orthonormPoly_zero, eval_C]
    exact mul_self_pos.mpr (inv_ne_zero (Real.sqrt_pos.mpr L.apply_one_pos).ne')
  exact Finset.sum_pos' (fun k _ ↦ mul_self_nonneg _) ⟨0, h0mem, h0pos⟩

/-- Reproducing property of the Christoffel–Darboux kernel on polynomials of degree `< n`. -/
theorem cdKernel_reproducing (L : PositiveMomentFunctional) {n : ℕ} {q : ℝ[X]}
    (hq : q.degree < (n : WithBot ℕ)) (x : ℝ) :
    L (q * ∑ k ∈ Finset.range n, C ((orthonormPoly L k).eval x) * orthonormPoly L k) =
      q.eval x := by
  rw [Finset.mul_sum, map_sum]
  have hlhs :
      ∑ k ∈ Finset.range n, L (q * (C ((orthonormPoly L k).eval x) * orthonormPoly L k)) =
        ∑ k ∈ Finset.range n, L (q * orthonormPoly L k) * (orthonormPoly L k).eval x := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hmul :
        q * (C ((orthonormPoly L k).eval x) * orthonormPoly L k) =
          (orthonormPoly L k).eval x • (q * orthonormPoly L k) := by
      rw [Polynomial.smul_eq_C_mul]; ring
    rw [hmul, L.apply_smul, mul_comm]
  rw [hlhs]
  conv_rhs => rw [eq_sum_orthonormPoly_proj L hq]
  rw [← coe_evalRingHom, map_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by simp

private noncomputable def cdKernelPoly (L : PositiveMomentFunctional) (n : ℕ) (y : ℝ) : ℝ[X] :=
  ∑ k ∈ Finset.range n, C ((orthonormPoly L k).eval y) * orthonormPoly L k

private lemma eval_cdKernelPoly (L : PositiveMomentFunctional) (n : ℕ) (x y : ℝ) :
    (cdKernelPoly L n y).eval x = cdKernel L n x y := by
  rw [cdKernelPoly, cdKernel_def, ← coe_evalRingHom, map_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by simp [mul_comm]

private lemma X_sub_C_mul_cdKernelPoly (L : PositiveMomentFunctional) (n : ℕ) (y : ℝ) :
    (X - C y) * cdKernelPoly L n y =
      if n = 0 then 0
      else C (Real.sqrt (recurrenceBeta L n)) *
        (C ((orthonormPoly L (n - 1)).eval y) * orthonormPoly L n -
          C ((orthonormPoly L n).eval y) * orthonormPoly L (n - 1)) := by
  induction n with
  | zero => simp [cdKernelPoly]
  | succ n ih =>
      have hstep :
          cdKernelPoly L (n + 1) y =
            cdKernelPoly L n y + C ((orthonormPoly L n).eval y) * orthonormPoly L n := by
        simp [cdKernelPoly, Finset.sum_range_succ]
      rw [hstep, mul_add, ih]
      have hrecX := orthonormPoly_threeTermRecurrence L n
      have hrecy := congrArg (Polynomial.eval y) hrecX
      simp only [eval_mul, eval_X, eval_add, eval_C] at hrecy
      have hdiff :
          (X - C y) * (C ((orthonormPoly L n).eval y) * orthonormPoly L n) =
            C ((orthonormPoly L n).eval y) * (X * orthonormPoly L n) -
              C (y * (orthonormPoly L n).eval y) * orthonormPoly L n := by
        rw [map_mul]; ring
      rw [hdiff, hrecX, hrecy]
      by_cases hn0 : n = 0
      · subst hn0
        simp only [↓reduceIte, add_zero, eval_zero, map_add, map_mul, Nat.add_sub_cancel,
          Nat.succ_ne_zero]
        ring
      · simp only [hn0, ↓reduceIte, eval_mul, eval_C, map_add, map_mul, Nat.add_sub_cancel,
          Nat.succ_ne_zero]
        ring

/-- Algebraic Christoffel–Darboux identity without division. -/
theorem mul_cdKernel_eq (L : PositiveMomentFunctional) (n : ℕ) (x y : ℝ) :
    (x - y) * cdKernel L n x y =
      if n = 0 then 0
      else Real.sqrt (recurrenceBeta L n) *
        ((orthonormPoly L n).eval x * (orthonormPoly L (n - 1)).eval y -
          (orthonormPoly L (n - 1)).eval x * (orthonormPoly L n).eval y) := by
  have h := congrArg (Polynomial.eval x) (X_sub_C_mul_cdKernelPoly L n y)
  rw [eval_mul, eval_sub, eval_X, eval_C, eval_cdKernelPoly] at h
  rw [h]
  split_ifs with hn0
  · simp
  · simp only [eval_mul, eval_sub, eval_C]
    ring

/-- The Christoffel–Darboux kernel identity for `n ≥ 1` and distinct points `x ≠ y`. -/
theorem christoffelDarboux_kernel_identity (L : PositiveMomentFunctional) {n : ℕ} (hn : 1 ≤ n)
    {x y : ℝ} (hxy : x ≠ y) :
    cdKernel L n x y =
      Real.sqrt (recurrenceBeta L n) *
        ((orthonormPoly L n).eval x * (orthonormPoly L (n - 1)).eval y -
          (orthonormPoly L (n - 1)).eval x * (orthonormPoly L n).eval y) / (x - y) := by
  have hn0 : n ≠ 0 := by omega
  have h := mul_cdKernel_eq L n x y
  simp only [hn0, ↓reduceIte] at h
  rw [eq_div_iff (sub_ne_zero.mpr hxy), mul_comm, h]

/-- Confluent Christoffel–Darboux identity on the diagonal together with strict positivity. -/
theorem christoffelDarboux_confluent_pos (L : PositiveMomentFunctional) {n : ℕ} (hn : 1 ≤ n)
    (x : ℝ) :
    cdKernel L n x x =
        Real.sqrt (recurrenceBeta L n) *
          ((orthonormPoly L n).derivative.eval x * (orthonormPoly L (n - 1)).eval x -
            (orthonormPoly L (n - 1)).derivative.eval x * (orthonormPoly L n).eval x) ∧
      0 < cdKernel L n x x := by
  refine ⟨?_, cdKernel_diag_pos L hn x⟩
  have hn0 : n ≠ 0 := by omega
  have hpoly := X_sub_C_mul_cdKernelPoly L n x
  simp only [hn0, ↓reduceIte] at hpoly
  have hderiv := congrArg (fun p ↦ (Polynomial.derivative p).eval x) hpoly
  simp only [derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul,
    zero_mul, zero_add, add_zero, eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self,
    eval_cdKernelPoly] at hderiv
  rw [hderiv]
  ring

/-- At every real root `x` of `monicOrthogPoly L (n + 1)`, the product
`P_{n+1}'(x) * P_n(x)` is strictly positive. -/
theorem monicOrthogPoly_deriv_mul_prev_pos (L : PositiveMomentFunctional) (n : ℕ) {x : ℝ}
    (hx : (monicOrthogPoly L (n + 1)).eval x = 0) :
    0 < (monicOrthogPoly L (n + 1)).derivative.eval x * (monicOrthogPoly L n).eval x := by
  have hcd := christoffelDarboux_confluent_pos L (Nat.succ_pos n) x
  have hpos :
      0 < Real.sqrt (recurrenceBeta L (n + 1)) *
        ((orthonormPoly L (n + 1)).derivative.eval x * (orthonormPoly L n).eval x -
          (orthonormPoly L n).derivative.eval x * (orthonormPoly L (n + 1)).eval x) := by
    simpa [Nat.add_sub_cancel] using hcd.1 ▸ hcd.2
  have hp_zero : (orthonormPoly L (n + 1)).eval x = 0 := by
    rw [orthonormPoly_def, eval_mul, eval_C, hx, mul_zero]
  have hp_deriv :
      (orthonormPoly L (n + 1)).derivative.eval x =
        (Real.sqrt (L (monicOrthogPoly L (n + 1) ^ 2)))⁻¹ *
          (monicOrthogPoly L (n + 1)).derivative.eval x := by
    rw [orthonormPoly_def, derivative_C_mul, eval_mul, eval_C]
  have hp_prev :
      (orthonormPoly L n).eval x =
        (Real.sqrt (L (monicOrthogPoly L n ^ 2)))⁻¹ * (monicOrthogPoly L n).eval x := by
    rw [orthonormPoly_def, eval_mul, eval_C]
  rw [hp_zero, mul_zero, sub_zero, hp_deriv, hp_prev] at hpos
  have hfactor :
      0 < Real.sqrt (recurrenceBeta L (n + 1)) *
        (Real.sqrt (L (monicOrthogPoly L (n + 1) ^ 2)))⁻¹ *
        (Real.sqrt (L (monicOrthogPoly L n ^ 2)))⁻¹ :=
    mul_pos
      (mul_pos (Real.sqrt_pos.mpr (recurrenceBeta_pos L (Nat.succ_pos n)))
        (inv_sqrt_normSq_monicOrthogPoly_pos L (n + 1)))
      (inv_sqrt_normSq_monicOrthogPoly_pos L n)
  have hrew :
      Real.sqrt (recurrenceBeta L (n + 1)) *
        ((Real.sqrt (L (monicOrthogPoly L (n + 1) ^ 2)))⁻¹ *
          (monicOrthogPoly L (n + 1)).derivative.eval x *
          ((Real.sqrt (L (monicOrthogPoly L n ^ 2)))⁻¹ * (monicOrthogPoly L n).eval x)) =
      (Real.sqrt (recurrenceBeta L (n + 1)) *
        (Real.sqrt (L (monicOrthogPoly L (n + 1) ^ 2)))⁻¹ *
        (Real.sqrt (L (monicOrthogPoly L n ^ 2)))⁻¹) *
        ((monicOrthogPoly L (n + 1)).derivative.eval x * (monicOrthogPoly L n).eval x) := by
    ring
  rw [hrew] at hpos
  exact pos_of_mul_pos_right hpos hfactor.le

/-- Consecutive monic orthogonal polynomials are coprime in `ℝ[X]`. -/
theorem isCoprime_monicOrthogPoly_succ (L : PositiveMomentFunctional) (n : ℕ) :
    IsCoprime (monicOrthogPoly L (n + 1)) (monicOrthogPoly L n) := by
  induction n with
  | zero =>
      rw [monicOrthogPoly_zero]
      exact isCoprime_one_right
  | succ n ih =>
      rcases ih with ⟨a, b, hab⟩
      have hbeta : recurrenceBeta L (n + 1) ≠ 0 := (recurrenceBeta_pos L (Nat.succ_pos n)).ne'
      have hrec := monicOrthogPoly_add_two L n
      refine ⟨-(b * C (recurrenceBeta L (n + 1))⁻¹),
        a + b * C (recurrenceBeta L (n + 1))⁻¹ * (X - C (recurrenceAlpha L (n + 1))), ?_⟩
      have hcancel :
          C (recurrenceBeta L (n + 1))⁻¹ * C (recurrenceBeta L (n + 1)) = (1 : ℝ[X]) := by
        rw [← map_mul, inv_mul_cancel₀ hbeta, map_one]
      calc
        -(b * C (recurrenceBeta L (n + 1))⁻¹) * monicOrthogPoly L (n + 2) +
            (a + b * C (recurrenceBeta L (n + 1))⁻¹ * (X - C (recurrenceAlpha L (n + 1)))) *
              monicOrthogPoly L (n + 1)
            = a * monicOrthogPoly L (n + 1) +
                b * (C (recurrenceBeta L (n + 1))⁻¹ * C (recurrenceBeta L (n + 1))) *
                  monicOrthogPoly L n := by
              rw [hrec]
              ring
        _ = a * monicOrthogPoly L (n + 1) + b * monicOrthogPoly L n := by
              rw [hcancel, mul_one]
        _ = 1 := hab

/-- The Euclidean gcd of consecutive monic orthogonal polynomials is a unit in `ℝ[X]`. -/
theorem gcd_monicOrthogPoly_succ (L : PositiveMomentFunctional) (n : ℕ) :
    IsUnit (EuclideanDomain.gcd (monicOrthogPoly L (n + 1)) (monicOrthogPoly L n)) := by
  classical
  rcases isCoprime_monicOrthogPoly_succ L n with ⟨a, b, hab⟩
  set g := EuclideanDomain.gcd (monicOrthogPoly L (n + 1)) (monicOrthogPoly L n)
  have h1 : g ∣ monicOrthogPoly L (n + 1) := EuclideanDomain.gcd_dvd_left _ _
  have h2 : g ∣ monicOrthogPoly L n := EuclideanDomain.gcd_dvd_right _ _
  have hdvd1 : g ∣ 1 := by
    rw [← hab]
    exact dvd_add (dvd_mul_of_dvd_right h1 a) (dvd_mul_of_dvd_right h2 b)
  exact isUnit_of_dvd_one hdvd1

/-! ### Section 3: Real Simple Zeros, Ordered Enumeration, Support Localization, and Interlacing -/

private lemma exists_eq_sq_add_sq_aux (d : ℕ) (p : ℝ[X]) (hdeg : p.natDegree ≤ d)
    (hnonneg : ∀ x : ℝ, 0 ≤ p.eval x) : ∃ A B : ℝ[X], p = A ^ 2 + B ^ 2 := by
  by_cases hp0 : p = 0
  · exact ⟨0, 0, by simp [hp0]⟩
  by_cases hnat0 : p.natDegree = 0
  · have hpC : p = C (p.eval 0) := by
      rw [eq_C_of_natDegree_eq_zero hnat0, eval_C]
    refine ⟨C (Real.sqrt (p.eval 0)), 0, ?_⟩
    conv_lhs => rw [hpC]
    rw [zero_pow two_ne_zero, add_zero, ← map_pow, Real.sq_sqrt (hnonneg 0)]
  · have hposdeg : 0 < p.natDegree := Nat.pos_of_ne_zero hnat0
    by_cases hroot : ∃ r : ℝ, p.eval r = 0
    · obtain ⟨r, hr⟩ := hroot
      obtain ⟨q, hq⟩ := dvd_iff_isRoot.mpr hr
      have hqne : q ≠ 0 := by rintro rfl; rw [mul_zero] at hq; exact hp0 hq
      have hqr : q.eval r = 0 := by
        have hcont : Continuous fun x : ℝ ↦ q.eval x := q.continuous
        have hge : 0 ≤ q.eval r := by
          have hten : Filter.Tendsto (fun n : ℕ ↦ q.eval (r + 1 / ((n : ℝ) + 1)))
              Filter.atTop (nhds (q.eval r)) := by
            refine (hcont.tendsto r).comp ?_
            have h0 : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1))
                Filter.atTop (nhds 0) :=
              tendsto_one_div_add_atTop_nhds_zero_nat
            simpa using tendsto_const_nhds.add h0
          refine ge_of_tendsto hten (Filter.Eventually.of_forall fun n ↦ ?_)
          have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
          have hpval := hnonneg (r + 1 / ((n : ℝ) + 1))
          rw [hq, eval_mul, eval_sub, eval_X, eval_C, add_sub_cancel_left] at hpval
          exact nonneg_of_mul_nonneg_right hpval hpos
        have hle : q.eval r ≤ 0 := by
          have hten : Filter.Tendsto (fun n : ℕ ↦ q.eval (r - 1 / ((n : ℝ) + 1)))
              Filter.atTop (nhds (q.eval r)) := by
            refine (hcont.tendsto r).comp ?_
            have h0 : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1))
                Filter.atTop (nhds 0) :=
              tendsto_one_div_add_atTop_nhds_zero_nat
            simpa using tendsto_const_nhds.sub h0
          refine le_of_tendsto hten (Filter.Eventually.of_forall fun n ↦ ?_)
          have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
          have hpval := hnonneg (r - 1 / ((n : ℝ) + 1))
          rw [hq, eval_mul, eval_sub, eval_X, eval_C, sub_sub_cancel_left] at hpval
          nlinarith
        exact le_antisymm hle hge
      obtain ⟨s, hs⟩ := dvd_iff_isRoot.mpr hqr
      have hps : p = (X - C r) ^ 2 * s := by rw [hq, hs]; ring
      have hsne : s ≠ 0 := by rintro rfl; rw [mul_zero] at hps; exact hp0 hps
      have hs_nonneg : ∀ x : ℝ, 0 ≤ s.eval x := by
        intro x
        by_cases hxr : x = r
        · subst hxr
          have hten : Filter.Tendsto (fun n : ℕ ↦ s.eval (x + 1 / ((n : ℝ) + 1)))
              Filter.atTop (nhds (s.eval x)) := by
            refine (s.continuous.tendsto x).comp ?_
            have h0 : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1))
                Filter.atTop (nhds 0) :=
              tendsto_one_div_add_atTop_nhds_zero_nat
            simpa using tendsto_const_nhds.add h0
          refine ge_of_tendsto hten (Filter.Eventually.of_forall fun n ↦ ?_)
          have hpos : (0 : ℝ) < (1 / ((n : ℝ) + 1)) ^ 2 := by positivity
          have hpval := hnonneg (x + 1 / ((n : ℝ) + 1))
          rw [hps, eval_mul, eval_pow, eval_sub, eval_X, eval_C, add_sub_cancel_left] at hpval
          exact nonneg_of_mul_nonneg_right hpval hpos
        · have hpos : (0 : ℝ) < (x - r) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hxr)
          have hpval := hnonneg x
          rw [hps, eval_mul, eval_pow, eval_sub, eval_X, eval_C] at hpval
          exact nonneg_of_mul_nonneg_right hpval hpos
      have hsdeg : s.natDegree + 2 = p.natDegree := by
        have hlin : ((X - C r) ^ 2 : ℝ[X]).natDegree = 2 := by
          rw [natDegree_pow, natDegree_X_sub_C]
        have hlin_ne : ((X - C r) ^ 2 : ℝ[X]) ≠ 0 :=
          pow_ne_zero 2 (X_sub_C_ne_zero r)
        rw [hps, natDegree_mul hlin_ne hsne, hlin, add_comm]
      have hd_pos : 2 ≤ d := by omega
      obtain ⟨d', rfl⟩ := Nat.exists_eq_add_of_le' hd_pos
      obtain ⟨A, B, hAB⟩ := exists_eq_sq_add_sq_aux d' s (by omega) hs_nonneg
      refine ⟨(X - C r) * A, (X - C r) * B, ?_⟩
      rw [hps, hAB]
      ring
    · have hdegC : (p.map (algebraMap ℝ ℂ)).degree ≠ 0 := by
        rw [degree_map_eq_of_injective Complex.ofReal_injective, degree_eq_natDegree hp0]
        intro h
        exact hnat0 (WithBot.coe_eq_coe.mp h)
      obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (p.map (algebraMap ℝ ℂ)) hdegC
      have hz_im : z.im ≠ 0 := by
        intro him
        have hzreal : z = (z.re : ℂ) := Complex.ext rfl (by simp [him])
        have haeval : Polynomial.aeval (algebraMap ℝ ℂ z.re) p = 0 := by
          change Polynomial.aeval (z.re : ℂ) p = 0
          rw [← hzreal, Polynomial.aeval_def, ← Polynomial.eval_map]
          exact hz
        rw [Polynomial.aeval_algebraMap_apply] at haeval
        exact hroot ⟨z.re, Complex.ofReal_eq_zero.mp haeval⟩
      set Q : ℝ[X] := (X - C z.re) ^ 2 + C (z.im ^ 2)
      have hQmonic : Q.Monic := by
        have h1 : ((X - C z.re) ^ 2 : ℝ[X]).Monic := (monic_X_sub_C z.re).pow 2
        have hdeg_lt : (C (z.im ^ 2) : ℝ[X]).degree < ((X - C z.re) ^ 2 : ℝ[X]).degree := by
          have hsqdeg : ((X - C z.re) ^ 2 : ℝ[X]).degree = 2 := by
            rw [degree_pow, degree_X_sub_C]
            norm_num
          rw [hsqdeg]
          exact lt_of_le_of_lt degree_C_le (by decide)
        exact h1.add_of_left hdeg_lt
      have hQdeg : Q.natDegree = 2 := by
        have h1 : ((X - C z.re) ^ 2 : ℝ[X]).natDegree = 2 := by
          rw [natDegree_pow, natDegree_X_sub_C]
        have hdeg_lt :
            (C (z.im ^ 2) : ℝ[X]).natDegree < ((X - C z.re) ^ 2 : ℝ[X]).natDegree := by
          rw [h1, natDegree_C]
          decide
        rw [natDegree_add_eq_left_of_natDegree_lt hdeg_lt, h1]
      set R := p %ₘ Q
      set s := p /ₘ Q
      have hdiv : R + Q * s = p := modByMonic_add_div p Q
      have hRdeg : R.degree < Q.degree := degree_modByMonic_lt p hQmonic
      have hQaeval : Polynomial.aeval z Q = 0 := by
        simp only [Q, map_add, map_pow, map_sub, aeval_X, aeval_C]
        apply Complex.ext <;> simp [sq]
      have hpaeval : Polynomial.aeval z p = 0 := by
        simpa [Polynomial.aeval_def, IsRoot, eval_map] using hz
      have hRaeval : Polynomial.aeval z R = 0 := by
        have h1 := congrArg (Polynomial.aeval z) hdiv
        rw [map_add, map_mul, hQaeval, zero_mul, add_zero, hpaeval] at h1
        exact h1
      have hR_eq : R = C (R.coeff 0) + C (R.coeff 1) * X := by
        have hRnat : R.natDegree < 2 := by
          by_cases hR0 : R = 0
          · simp [hR0]
          · rw [degree_eq_natDegree hR0, degree_eq_natDegree hQmonic.ne_zero, hQdeg] at hRdeg
            exact WithBot.coe_lt_coe.mp hRdeg
        ext k
        rcases k with _ | _ | k
        · simp
        · simp
        · simp [coeff_eq_zero_of_natDegree_lt (by omega : R.natDegree < k + 2)]
      have hR0 : R = 0 := by
        rw [hR_eq] at hRaeval
        simp only [map_add, map_mul, aeval_C, aeval_X] at hRaeval
        have him := congrArg Complex.im hRaeval
        have hre := congrArg Complex.re hRaeval
        have hc1 : R.coeff 1 = 0 :=
          (by simpa using him : R.coeff 1 = 0 ∨ z.im = 0).resolve_right hz_im
        have hc0 : R.coeff 0 = 0 := by simpa [hc1] using hre
        rw [hR_eq, hc0, hc1]
        simp
      have hps : p = Q * s := by
        rw [← hdiv, hR0, zero_add]
      have hsne : s ≠ 0 := by
        intro hs0
        rw [hs0, mul_zero] at hps
        exact hp0 hps
      have hs_nonneg : ∀ x : ℝ, 0 ≤ s.eval x := by
        intro x
        have hQx : 0 < Q.eval x := by
          simp only [Q, eval_add, eval_pow, eval_sub, eval_X, eval_C]
          have h1 : 0 ≤ (x - z.re) ^ 2 := sq_nonneg _
          have h2 : 0 < z.im ^ 2 := sq_pos_of_ne_zero hz_im
          linarith
        have hpval := hnonneg x
        rw [hps, eval_mul] at hpval
        exact nonneg_of_mul_nonneg_right hpval hQx
      have hsdeg : s.natDegree + 2 = p.natDegree := by
        rw [hps, natDegree_mul hQmonic.ne_zero hsne, hQdeg, add_comm]
      have hd_pos : 2 ≤ d := by omega
      obtain ⟨d', rfl⟩ := Nat.exists_eq_add_of_le' hd_pos
      obtain ⟨A, B, hAB⟩ := exists_eq_sq_add_sq_aux d' s (by omega) hs_nonneg
      refine ⟨(X - C z.re) * A - C z.im * B, (X - C z.re) * B + C z.im * A, ?_⟩
      rw [hps, hAB]
      simp only [Q, map_pow]
      ring
termination_by d

/-- Every everywhere-nonnegative real polynomial is a sum of two squares in `ℝ[X]`. -/
theorem exists_eq_sq_add_sq_of_nonneg {p : ℝ[X]} (hp : ∀ x : ℝ, 0 ≤ p.eval x) :
    ∃ A B : ℝ[X], p = A ^ 2 + B ^ 2 :=
  exists_eq_sq_add_sq_aux p.natDegree p le_rfl hp

/-- Strict positivity of a positive-definite moment functional on nonzero nonnegative
real polynomials. -/
theorem apply_pos_of_eval_nonneg (L : PositiveMomentFunctional) {p : ℝ[X]} (hp0 : p ≠ 0)
    (hp : ∀ x : ℝ, 0 ≤ p.eval x) : 0 < L p := by
  obtain ⟨A, B, rfl⟩ := exists_eq_sq_add_sq_of_nonneg hp
  rw [L.apply_add]
  by_cases hA : A = 0
  · subst hA
    have hB : B ≠ 0 := by rintro rfl; simp at hp0
    have h0 : L (0 ^ 2) = 0 := by simp
    rw [h0, zero_add]
    exact L.apply_sq_pos hB
  · exact add_pos_of_pos_of_nonneg (L.apply_sq_pos hA) (L.apply_sq_nonneg B)

private lemma eval_pos_of_monic_of_roots_eq_zero {W : ℝ[X]} (hmon : W.Monic) (hroots : W.roots = 0)
    (x : ℝ) : 0 < W.eval x := by
  have hne : ∀ y : ℝ, W.eval y ≠ 0 := by
    intro y hy
    have hmem : y ∈ W.roots := (mem_roots hmon.ne_zero).mpr hy
    rw [hroots] at hmem
    exact Multiset.notMem_zero y hmem
  by_cases hdeg0 : W.natDegree = 0
  · have hW1 : W = 1 := eq_one_of_monic_natDegree_zero hmon hdeg0
    simp [hW1]
  · have hdeg_pos : 0 < W.degree := by
      rw [degree_eq_natDegree hmon.ne_zero]
      exact WithBot.coe_pos.mpr (Nat.pos_of_ne_zero hdeg0)
    have htend : Filter.Tendsto W.eval Filter.atTop Filter.atTop :=
      Polynomial.tendsto_atTop_of_leadingCoeff_nonneg hdeg_pos (by simp [hmon.leadingCoeff])
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp htend 1)
    set y := max x M
    have hypos : 0 < W.eval y := by have := hM y (le_max_right x M); linarith
    by_contra hle
    push Not at hle
    have hxneg : W.eval x < 0 := lt_of_le_of_ne hle (hne x)
    have h0mem : (0 : ℝ) ∈ Set.Ioo (W.eval x) (W.eval y) := ⟨hxneg, hypos⟩
    obtain ⟨c, -, hc⟩ := intermediate_value_Ioo (le_max_left x M) W.continuousOn h0mem
    exact hne c hc

private lemma multiset_prod_sub_nonneg_of_even_count (n : ℕ) (m : Multiset ℝ) (hm : m.card ≤ n)
    (heven : ∀ a : ℝ, Even (m.count a)) (x : ℝ) :
    0 ≤ (m.map fun a ↦ x - a).prod := by
  classical
  by_cases hm0 : m = 0
  · simp [hm0]
  · obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hm0
    have hpos : 0 < m.count a := Multiset.count_pos.mpr ha
    have hge2 : 2 ≤ m.count a := by rcases heven a with ⟨k, hk⟩; omega
    have ha2 : a ∈ m.erase a := by rw [← Multiset.count_pos, Multiset.count_erase_self]; omega
    set m' := (m.erase a).erase a
    have hm_eq : m = a ::ₘ a ::ₘ m' := by rw [Multiset.cons_erase ha2, Multiset.cons_erase ha]
    have hcard : m'.card + 2 = m.card := by rw [hm_eq, Multiset.card_cons, Multiset.card_cons]
    have heven' : ∀ b : ℝ, Even (m'.count b) := by
      intro b
      have hcnt : m.count b = m'.count b + (if b = a then 2 else 0) := by
        rw [hm_eq, Multiset.count_cons, Multiset.count_cons]
        split_ifs <;> omega
      rcases heven b with ⟨k, hk⟩
      by_cases hba : b = a
      · subst hba; simp only [↓reduceIte] at hcnt; exact ⟨k - 1, by omega⟩
      · simp only [hba, ↓reduceIte, add_zero] at hcnt; exact ⟨k, by omega⟩
    have hn_ge2 : 2 ≤ n := by omega
    obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le' hn_ge2
    have hrec := multiset_prod_sub_nonneg_of_even_count n' m' (by omega) heven' x
    rw [hm_eq, Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons,
      ← mul_assoc]
    exact mul_nonneg (mul_self_nonneg _) hrec
termination_by n

private lemma eval_nonneg_of_monic_of_even_rootMultiplicity {R : ℝ[X]} (hmon : R.Monic)
    (heven : ∀ r : ℝ, Even (R.rootMultiplicity r)) (x : ℝ) : 0 ≤ R.eval x := by
  classical
  obtain ⟨W, hmul, -, hWroots⟩ := Polynomial.exists_prod_multiset_X_sub_C_mul R
  have hprod_monic : (R.roots.map fun a ↦ X - C a).prod.Monic :=
    Polynomial.monic_multisetProd_X_sub_C R.roots
  have hWmonic : W.Monic := by
    have hlc := congrArg Polynomial.leadingCoeff hmul
    rw [leadingCoeff_mul, hprod_monic.leadingCoeff, one_mul, hmon.leadingCoeff] at hlc
    exact hlc
  rw [← hmul, eval_mul]
  refine mul_nonneg ?_ (eval_pos_of_monic_of_roots_eq_zero hWmonic hWroots x).le
  rw [eval_multiset_prod, Multiset.map_map]
  have hfun : ((Polynomial.eval x) ∘ fun a : ℝ ↦ (X - C a : ℝ[X])) = fun a ↦ x - a :=
    funext fun a ↦ by simp
  rw [hfun]
  refine multiset_prod_sub_nonneg_of_even_count R.roots.card R.roots le_rfl (fun a ↦ ?_) x
  rw [Polynomial.count_roots]
  exact heven a

private lemma card_odd_roots_monicOrthogPoly (L : PositiveMomentFunctional) (n : ℕ) :
    ((monicOrthogPoly L n).roots.toFinset.filter
      (fun r ↦ Odd ((monicOrthogPoly L n).rootMultiplicity r))).card = n := by
  classical
  set P := monicOrthogPoly L n
  set S := P.roots.toFinset.filter (fun r ↦ Odd (P.rootMultiplicity r))
  set Q : ℝ[X] := ∏ r ∈ S, (X - C r)
  have hPmon : P.Monic := monicOrthogPoly_monic L n
  have hQmon : Q.Monic := Polynomial.monic_prod_X_sub_C id S
  have hPQmon : (P * Q).Monic := hPmon.mul hQmon
  have hQroots : Q.roots = S.val := Polynomial.roots_prod_X_sub_C S
  have heven : ∀ r : ℝ, Even ((P * Q).rootMultiplicity r) := by
    intro r
    rw [Polynomial.rootMultiplicity_mul (mul_ne_zero hPmon.ne_zero hQmon.ne_zero),
      ← Polynomial.count_roots Q, hQroots]
    by_cases hr : r ∈ S
    · rw [Multiset.count_eq_one_of_mem S.nodup hr]
      exact ((Finset.mem_filter.mp hr).2).add_one
    · rw [Multiset.count_eq_zero.mpr hr, add_zero]
      by_cases hmem : r ∈ P.roots.toFinset
      · exact Nat.not_odd_iff_even.mp (fun h ↦ hr (Finset.mem_filter.mpr ⟨hmem, h⟩))
      · have hrm0 : P.rootMultiplicity r = 0 := by
          rw [← Polynomial.count_roots]
          exact Multiset.count_eq_zero.mpr (fun h ↦ hmem (Multiset.mem_toFinset.mpr h))
        rw [hrm0]
        exact ⟨0, rfl⟩
  have hnonneg : ∀ x : ℝ, 0 ≤ (P * Q).eval x :=
    eval_nonneg_of_monic_of_even_rootMultiplicity hPQmon heven
  have hpos : 0 < L (P * Q) := apply_pos_of_eval_nonneg L hPQmon.ne_zero hnonneg
  have hQdeg : Q.natDegree = S.card := by
    have hlen : Q.natDegree = ∑ r ∈ S, (X - C r : ℝ[X]).natDegree :=
      Polynomial.natDegree_prod_of_monic S (fun r ↦ X - C r) (fun r _ ↦ monic_X_sub_C r)
    simpa [natDegree_X_sub_C] using hlen
  have hge : n ≤ S.card := by
    by_contra hlt
    push Not at hlt
    have hdeg_lt : Q.degree < (n : WithBot ℕ) := by
      rw [degree_eq_natDegree hQmon.ne_zero, hQdeg]
      exact WithBot.coe_lt_coe.mpr hlt
    have hzero : L (P * Q) = 0 := apply_monicOrthogPoly_mul_eq_zero_of_degree_lt L hdeg_lt
    linarith
  have hle : S.card ≤ n := by
    calc
      S.card ≤ P.roots.toFinset.card := Finset.card_filter_le _ _
      _ ≤ P.roots.card := Multiset.toFinset_card_le P.roots
      _ ≤ P.natDegree := Polynomial.card_roots' P
      _ = n := natDegree_monicOrthogPoly L n
  omega

/-- Every monic orthogonal polynomial `monicOrthogPoly L n` has `n` real roots counted with
multiplicity. -/
theorem card_roots_monicOrthogPoly (L : PositiveMomentFunctional) (n : ℕ) :
    (monicOrthogPoly L n).roots.card = n := by
  classical
  have h1 := card_odd_roots_monicOrthogPoly L n
  have h2 : ((monicOrthogPoly L n).roots.toFinset.filter
      (fun r ↦ Odd ((monicOrthogPoly L n).rootMultiplicity r))).card ≤
      (monicOrthogPoly L n).roots.toFinset.card := Finset.card_filter_le _ _
  have h3 : (monicOrthogPoly L n).roots.toFinset.card ≤ (monicOrthogPoly L n).roots.card :=
    Multiset.toFinset_card_le _
  have h4 : (monicOrthogPoly L n).roots.card ≤ n := by
    simpa [natDegree_monicOrthogPoly L n] using Polynomial.card_roots' (monicOrthogPoly L n)
  omega

/-- The set of distinct real roots of `monicOrthogPoly L n` has cardinality `n`. -/
theorem card_roots_toFinset_monicOrthogPoly (L : PositiveMomentFunctional) (n : ℕ) :
    (monicOrthogPoly L n).roots.toFinset.card = n := by
  classical
  have h1 := card_odd_roots_monicOrthogPoly L n
  have h2 : ((monicOrthogPoly L n).roots.toFinset.filter
      (fun r ↦ Odd ((monicOrthogPoly L n).rootMultiplicity r))).card ≤
      (monicOrthogPoly L n).roots.toFinset.card := Finset.card_filter_le _ _
  have h3 : (monicOrthogPoly L n).roots.toFinset.card ≤ (monicOrthogPoly L n).roots.card :=
    Multiset.toFinset_card_le _
  have h4 := card_roots_monicOrthogPoly L n
  omega

/-- All real roots of `monicOrthogPoly L n` are simple (no repeated roots). -/
theorem nodup_roots_monicOrthogPoly (L : PositiveMomentFunctional) (n : ℕ) :
    (monicOrthogPoly L n).roots.Nodup := by
  classical
  rw [← Multiset.toFinset_card_eq_card_iff_nodup, card_roots_toFinset_monicOrthogPoly,
    card_roots_monicOrthogPoly]

/-- Every monic orthogonal polynomial splits completely over `ℝ`. -/
theorem splits_monicOrthogPoly (L : PositiveMomentFunctional) (n : ℕ) :
    (monicOrthogPoly L n).Splits := by
  rw [Polynomial.splits_iff_card_roots, card_roots_monicOrthogPoly, natDegree_monicOrthogPoly]

/-- Every monic orthogonal polynomial is separable over `ℝ`. -/
theorem separable_monicOrthogPoly (L : PositiveMomentFunctional) (n : ℕ) :
    (monicOrthogPoly L n).Separable := by
  rw [← Polynomial.nodup_roots_iff_of_splits (monicOrthogPoly_ne_zero L n)
    (splits_monicOrthogPoly L n)]
  exact nodup_roots_monicOrthogPoly L n

/-- Canonical strictly increasing enumeration of the `n` real simple zeros of
`monicOrthogPoly L n`. -/
noncomputable def orthogZero (L : PositiveMomentFunctional) (n : ℕ) (j : Fin n) : ℝ :=
  (monicOrthogPoly L n).roots.toFinset.orderEmbOfFin
    (card_roots_toFinset_monicOrthogPoly L n) j

/-- Definitional expansion of `orthogZero`. -/
theorem orthogZero_def (L : PositiveMomentFunctional) (n : ℕ) (j : Fin n) :
    orthogZero L n j =
      (monicOrthogPoly L n).roots.toFinset.orderEmbOfFin
        (card_roots_toFinset_monicOrthogPoly L n) j := by rfl

/-- The zeros `orthogZero L n` are strictly increasing in their index `j : Fin n`. -/
theorem strictMono_orthogZero (L : PositiveMomentFunctional) (n : ℕ) :
    StrictMono (orthogZero L n) :=
  ((monicOrthogPoly L n).roots.toFinset.orderEmbOfFin
    (card_roots_toFinset_monicOrthogPoly L n)).strictMono

/-- The zero enumeration `orthogZero L n` is injective. -/
theorem injective_orthogZero (L : PositiveMomentFunctional) (n : ℕ) :
    Function.Injective (orthogZero L n) :=
  (strictMono_orthogZero L n).injective

/-- Every `orthogZero L n j` is a root of `monicOrthogPoly L n`. -/
theorem eval_monicOrthogPoly_orthogZero (L : PositiveMomentFunctional) (n : ℕ) (j : Fin n) :
    (monicOrthogPoly L n).eval (orthogZero L n j) = 0 := by
  have hmem : orthogZero L n j ∈ (monicOrthogPoly L n).roots.toFinset :=
    Finset.orderEmbOfFin_mem _ _ j
  exact (Polynomial.mem_roots (monicOrthogPoly_ne_zero L n)).mp (Multiset.mem_toFinset.mp hmem)

/-- Membership in the root multiset of `monicOrthogPoly L n` is equivalent to lying in the range
of `orthogZero L n`. -/
theorem mem_roots_monicOrthogPoly_iff (L : PositiveMomentFunctional) (n : ℕ) {x : ℝ} :
    x ∈ (monicOrthogPoly L n).roots ↔ ∃ j : Fin n, orthogZero L n j = x := by
  classical
  constructor
  · intro hx
    have hx' : x ∈ ((monicOrthogPoly L n).roots.toFinset : Set ℝ) := Multiset.mem_toFinset.mpr hx
    have hrange :
        Set.range ((monicOrthogPoly L n).roots.toFinset.orderEmbOfFin
          (card_roots_toFinset_monicOrthogPoly L n)) =
          ((monicOrthogPoly L n).roots.toFinset : Set ℝ) :=
      Finset.range_orderEmbOfFin _ _
    rw [← hrange] at hx'
    exact hx'
  · rintro ⟨j, rfl⟩
    exact (Polynomial.mem_roots (monicOrthogPoly_ne_zero L n)).mpr
      (eval_monicOrthogPoly_orthogZero L n j)

/-- Complete linear factorization of `monicOrthogPoly L n` over its ordered zeros. -/
theorem monicOrthogPoly_eq_prod_X_sub_orthogZero (L : PositiveMomentFunctional) (n : ℕ) :
    monicOrthogPoly L n = ∏ j : Fin n, (X - C (orthogZero L n j)) := by
  classical
  have hfac := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq
    (monicOrthogPoly_monic L n)
    (by rw [card_roots_monicOrthogPoly, natDegree_monicOrthogPoly])
  have hval : (monicOrthogPoly L n).roots.toFinset.val = (monicOrthogPoly L n).roots := by
    rw [Multiset.toFinset_val, (nodup_roots_monicOrthogPoly L n).dedup]
  have hfin :
      ∏ j : Fin n, (X - C (orthogZero L n j)) =
        ∏ a ∈ (monicOrthogPoly L n).roots.toFinset, (X - C a) := by
    refine Finset.prod_bij (fun j _ ↦ orthogZero L n j)
      (fun j _ ↦ Finset.orderEmbOfFin_mem _ _ j)
      (fun j₁ _ j₂ _ h ↦ injective_orthogZero L n h)
      (fun a ha ↦ ?_)
      (fun _ _ ↦ rfl)
    obtain ⟨j, hj⟩ := (mem_roots_monicOrthogPoly_iff L n).mp (Multiset.mem_toFinset.mp ha)
    exact ⟨j, Finset.mem_univ j, hj⟩
  rw [hfin]
  conv_lhs => rw [← hfac]
  exact congrArg (fun m ↦ (m.map fun a ↦ X - C a).prod) hval.symm

/-- For a finite Borel measure on `[a, b]` with infinite support, all zeros of `monicOrthogPoly`
are real, simple, strictly increasing, and lie strictly in the open interval `(a, b)`. -/
theorem orthogPoly_roots_real_simple_in_support (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hmom : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) μ) (hinf : (Measure.support μ).Infinite)
    {a b : ℝ} (hsupp : Measure.support μ ⊆ Set.Icc a b) (n : ℕ) :
    let L := PositiveMomentFunctional.ofMeasure μ hmom hinf
    (monicOrthogPoly L n).Splits ∧
      (monicOrthogPoly L n).Separable ∧
      (monicOrthogPoly L n).roots.Nodup ∧
      (monicOrthogPoly L n).roots.card = n ∧
      StrictMono (orthogZero L n) ∧
      ∀ j : Fin n, orthogZero L n j ∈ Set.Ioo a b := by
  classical
  intro L
  refine ⟨splits_monicOrthogPoly L n, separable_monicOrthogPoly L n,
    nodup_roots_monicOrthogPoly L n, card_roots_monicOrthogPoly L n,
    strictMono_orthogZero L n, ?_⟩
  set P := monicOrthogPoly L n
  set R := P.roots.toFinset
  set S := R.filter (fun r ↦ r ∈ Set.Ioo a b)
  set Q : ℝ[X] := ∏ r ∈ S, (X - C r)
  have hPfac : P = ∏ r ∈ R, (X - C r) := by
    change monicOrthogPoly L n = ∏ r ∈ R, (X - C r)
    rw [monicOrthogPoly_eq_prod_X_sub_orthogZero L n]
    refine Finset.prod_bij (fun j _ ↦ orthogZero L n j)
      (fun j _ ↦ Finset.orderEmbOfFin_mem _ _ j)
      (fun j₁ _ j₂ _ h ↦ injective_orthogZero L n h)
      (fun r hr ↦ ?_)
      (fun _ _ ↦ rfl)
    obtain ⟨j, hj⟩ := (mem_roots_monicOrthogPoly_iff L n).mp (Multiset.mem_toFinset.mp hr)
    exact ⟨j, Finset.mem_univ j, hj⟩
  have hPQ_fac : P * Q = Q ^ 2 * ∏ r ∈ R \ S, (X - C r) := by
    have hsplit : R = S ∪ (R \ S) := (Finset.union_sdiff_of_subset (Finset.filter_subset _ R)).symm
    have hdisj : Disjoint S (R \ S) := Finset.disjoint_sdiff
    have hPsplit : P = Q * ∏ r ∈ R \ S, (X - C r) := by
      conv_lhs => rw [hPfac, hsplit]
      rw [Finset.prod_union hdisj]
    rw [hPsplit]
    ring
  set ε : ℝ := ∏ r ∈ R \ S, (if r ≤ a then (1 : ℝ) else -1)
  have hε_ne : ε ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun r _ ↦ ?_
    split_ifs <;> norm_num
  have hIcc_nonneg : ∀ x ∈ Set.Icc a b, 0 ≤ ε * (P * Q).eval x := by
    intro x hx
    rw [hPQ_fac, eval_mul, eval_pow, Polynomial.eval_prod (s := R \ S)]
    have hmul :
        ε * (Q.eval x ^ 2 * ∏ r ∈ R \ S, (X - C r).eval x) =
          Q.eval x ^ 2 * ∏ r ∈ R \ S, ((if r ≤ a then (1 : ℝ) else -1) * (x - r)) := by
      rw [Finset.prod_mul_distrib]
      simp only [eval_sub, eval_X, eval_C]
      ring
    rw [hmul]
    refine mul_nonneg (sq_nonneg _) (Finset.prod_nonneg fun r hr ↦ ?_)
    have hnot : r ∉ Set.Ioo a b := by
      intro hmem
      have hR : r ∈ R := (Finset.mem_sdiff.mp hr).1
      exact (Finset.mem_sdiff.mp hr).2 (Finset.mem_filter.mpr ⟨hR, hmem⟩)
    split_ifs with hra
    · linarith [hx.1]
    · have hbr : b ≤ r := by
        by_contra hlt
        push Not at hlt
        exact hnot ⟨lt_of_not_ge hra, hlt⟩
      linarith [hx.2]
  have hQmon : Q.Monic := Polynomial.monic_prod_X_sub_C id S
  have hPQ_ne : P * Q ≠ 0 := mul_ne_zero (monicOrthogPoly_ne_zero L n) hQmon.ne_zero
  have hfin_roots : ({x : ℝ | (P * Q).eval x = 0}).Finite := by
    have hsub : {x : ℝ | (P * Q).eval x = 0} ⊆ ((P * Q).roots.toFinset : Set ℝ) := fun x hx ↦
      Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hPQ_ne).mpr hx)
    exact (P * Q).roots.toFinset.finite_toSet.subset hsub
  obtain ⟨x₀, hx₀_supp, hx₀_ne⟩ : ∃ x₀ ∈ Measure.support μ, (P * Q).eval x₀ ≠ 0 :=
    (hinf.sdiff hfin_roots).nonempty
  have hx₀_pos : 0 < ε * (P * Q).eval x₀ :=
    lt_of_le_of_ne (hIcc_nonneg x₀ (hsupp hx₀_supp)) (mul_ne_zero hε_ne hx₀_ne).symm
  have hcont : Continuous fun x : ℝ ↦ ε * (P * Q).eval x :=
    continuous_const.mul (P * Q).continuous
  have hU_open : IsOpen {x : ℝ | 0 < ε * (P * Q).eval x} :=
    isOpen_lt continuous_const hcont
  have hU_pos : 0 < μ {x : ℝ | 0 < ε * (P * Q).eval x} :=
    (Measure.mem_support_iff_forall x₀).mp hx₀_supp _ (hU_open.mem_nhds hx₀_pos)
  have hae_nonneg : 0 ≤ᵐ[μ] fun x : ℝ ↦ ε * (P * Q).eval x := by
    filter_upwards [Measure.support_mem_ae (μ := μ)] with x hx
    exact hIcc_nonneg x (hsupp hx)
  have hint_PQ : Integrable (fun x : ℝ ↦ (P * Q).eval x) μ := by
    have hpoly_int : ∀ p : ℝ[X], Integrable (fun x : ℝ ↦ p.eval x) μ := by
      intro p
      induction p using Polynomial.induction_on' with
      | add p₁ p₂ h₁ h₂ =>
          have hsum : (fun x : ℝ ↦ (p₁ + p₂).eval x) =
              (fun x ↦ p₁.eval x) + (fun x ↦ p₂.eval x) := funext fun _ ↦ eval_add
          rw [hsum]
          exact h₁.add h₂
      | monomial k c =>
          simpa [eval_monomial] using (hmom k).const_mul c
    exact hpoly_int (P * Q)
  have hint_pos : 0 < ∫ x : ℝ, ε * (P * Q).eval x ∂μ := by
    rw [MeasureTheory.integral_pos_iff_support_of_nonneg_ae hae_nonneg (hint_PQ.const_mul ε)]
    have hsub : {x : ℝ | 0 < ε * (P * Q).eval x} ⊆ Function.support (fun x ↦ ε * (P * Q).eval x) :=
      fun x hx ↦ ne_of_gt hx
    exact lt_of_lt_of_le hU_pos (measure_mono hsub)
  have hLPQ_ne : L (P * Q) ≠ 0 := by
    rw [PositiveMomentFunctional.ofMeasure_apply]
    intro h0
    rw [MeasureTheory.integral_const_mul, h0, mul_zero] at hint_pos
    exact lt_irrefl 0 hint_pos
  have hQdeg : Q.natDegree = S.card := by
    have hlen : Q.natDegree = ∑ r ∈ S, (X - C r : ℝ[X]).natDegree :=
      Polynomial.natDegree_prod_of_monic S (fun r ↦ X - C r) (fun r _ ↦ monic_X_sub_C r)
    simpa [natDegree_X_sub_C] using hlen
  have hScard_ge : n ≤ S.card := by
    by_contra hlt
    push Not at hlt
    have hdeg_lt : Q.degree < (n : WithBot ℕ) := by
      rw [degree_eq_natDegree hQmon.ne_zero, hQdeg]
      exact WithBot.coe_lt_coe.mpr hlt
    exact hLPQ_ne (apply_monicOrthogPoly_mul_eq_zero_of_degree_lt L hdeg_lt)
  have hSR : S = R := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ R)
    (by rw [card_roots_toFinset_monicOrthogPoly L n]; exact hScard_ge)
  intro j
  have hjR : orthogZero L n j ∈ R := Finset.orderEmbOfFin_mem _ _ j
  rw [← hSR] at hjR
  exact (Finset.mem_filter.mp hjR).2

private lemma deriv_monicOrthogPoly_eval_orthogZero (L : PositiveMomentFunctional) (n : ℕ)
    (i : Fin n) :
    (monicOrthogPoly L n).derivative.eval (orthogZero L n i) =
      ∏ k ∈ Finset.univ.erase i, (orthogZero L n i - orthogZero L n k) := by
  classical
  rw [monicOrthogPoly_eq_prod_X_sub_orthogZero L n, Polynomial.derivative_prod_finset,
    ← coe_evalRingHom, map_sum]
  rw [Finset.sum_eq_single i]
  · simp
  · intro a _ hai
    simp only [coe_evalRingHom, eval_mul, Polynomial.eval_prod]
    have hi_mem : i ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hai.symm, Finset.mem_univ i⟩
    have hprod0 : ∏ b ∈ univ.erase a, (X - C (orthogZero L n b)).eval (orthogZero L n i) = 0 :=
      Finset.prod_eq_zero hi_mem (by simp)
    rw [hprod0, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ i) h

private lemma sign_deriv_monicOrthogPoly_orthogZero (L : PositiveMomentFunctional) (n : ℕ)
    (i : Fin (n + 1)) :
    0 < (-1 : ℝ) ^ (n - i.1) *
      (monicOrthogPoly L (n + 1)).derivative.eval (orthogZero L (n + 1) i) := by
  classical
  rw [deriv_monicOrthogPoly_eval_orthogZero L (n + 1) i]
  set sLt := Finset.univ.filter (fun k : Fin (n + 1) ↦ k < i)
  set sGt := Finset.univ.filter (fun k : Fin (n + 1) ↦ i < k)
  have hsplit : Finset.univ.erase i = sLt ∪ sGt := by
    ext k
    simp only [sLt, sGt, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
      Finset.mem_filter, true_and]
    exact ne_iff_lt_or_gt
  have hdisj : Disjoint sLt sGt := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    exact lt_asymm (Finset.mem_filter.mp hk1).2 (Finset.mem_filter.mp hk2).2
  have hcard_gt : sGt.card = n - i.1 := by
    have hbij : sGt.card = (Finset.Ioo i.1 (n + 1)).card := by
      refine Finset.card_bij (fun k _ ↦ k.1)
        (fun k hk ↦ Finset.mem_Ioo.mpr ⟨(Finset.mem_filter.mp hk).2, k.2⟩)
        (fun k₁ _ k₂ _ h ↦ Fin.ext h)
        (fun m hm ↦ ?_)
      have hm' := Finset.mem_Ioo.mp hm
      exact ⟨⟨m, hm'.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm'.1⟩, rfl⟩
    rw [hbij, Nat.card_Ioo]
    omega
  rw [hsplit, Finset.prod_union hdisj, ← hcard_gt, ← Finset.prod_const (-1 : ℝ)]
  have hmul :
      (∏ _k ∈ sGt, (-1 : ℝ)) *
          ((∏ k ∈ sLt, (orthogZero L (n + 1) i - orthogZero L (n + 1) k)) *
            (∏ k ∈ sGt, (orthogZero L (n + 1) i - orthogZero L (n + 1) k))) =
        (∏ k ∈ sLt, (orthogZero L (n + 1) i - orthogZero L (n + 1) k)) *
          (∏ k ∈ sGt, (orthogZero L (n + 1) k - orthogZero L (n + 1) i)) := by
    have hgt :
        (∏ _k ∈ sGt, (-1 : ℝ)) * (∏ k ∈ sGt, (orthogZero L (n + 1) i - orthogZero L (n + 1) k)) =
          ∏ k ∈ sGt, (orthogZero L (n + 1) k - orthogZero L (n + 1) i) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k _ ↦ by ring
    rw [← mul_assoc, mul_comm (∏ _k ∈ sGt, (-1 : ℝ)), mul_assoc, hgt]
  rw [hmul]
  refine mul_pos (Finset.prod_pos fun k hk ↦ ?_) (Finset.prod_pos fun k hk ↦ ?_)
  · exact sub_pos.mpr (strictMono_orthogZero L (n + 1) (Finset.mem_filter.mp hk).2)
  · exact sub_pos.mpr (strictMono_orthogZero L (n + 1) (Finset.mem_filter.mp hk).2)

/-- Strict interlacing of the zeros of consecutive orthogonal polynomials: between any two
consecutive zeros of `monicOrthogPoly L (n + 1)` lies the corresponding zero of
`monicOrthogPoly L n`. -/
theorem orthogPoly_consecutive_roots_strictInterlace (L : PositiveMomentFunctional) (n : ℕ)
    (j : Fin n) :
    orthogZero L (n + 1) j.castSucc < orthogZero L n j ∧
      orthogZero L n j < orthogZero L (n + 1) j.succ := by
  have hsign : ∀ i : Fin (n + 1),
      0 < (-1 : ℝ) ^ (n - i.1) * (monicOrthogPoly L n).eval (orthogZero L (n + 1) i) := by
    intro i
    have h1 := sign_deriv_monicOrthogPoly_orthogZero L n i
    have h2 := monicOrthogPoly_deriv_mul_prev_pos L n (eval_monicOrthogPoly_orthogZero L (n + 1) i)
    have h3 : 0 < ((monicOrthogPoly L (n + 1)).derivative.eval (orthogZero L (n + 1) i)) ^ 2 *
        ((-1 : ℝ) ^ (n - i.1) * (monicOrthogPoly L n).eval (orthogZero L (n + 1) i)) := by
      have hprod := mul_pos h1 h2
      have hrew :
          ((-1 : ℝ) ^ (n - i.1) *
              (monicOrthogPoly L (n + 1)).derivative.eval (orthogZero L (n + 1) i)) *
            ((monicOrthogPoly L (n + 1)).derivative.eval (orthogZero L (n + 1) i) *
              (monicOrthogPoly L n).eval (orthogZero L (n + 1) i)) =
          ((monicOrthogPoly L (n + 1)).derivative.eval (orthogZero L (n + 1) i)) ^ 2 *
            ((-1 : ℝ) ^ (n - i.1) * (monicOrthogPoly L n).eval (orthogZero L (n + 1) i)) := by
        ring
      rwa [hrew] at hprod
    exact pos_of_mul_pos_right h3 (sq_nonneg _)
  have hex : ∀ k : Fin n,
      ∃ y ∈ Set.Ioo (orthogZero L (n + 1) k.castSucc) (orthogZero L (n + 1) k.succ),
        (monicOrthogPoly L n).eval y = 0 := by
    intro k
    have hlt : orthogZero L (n + 1) k.castSucc < orthogZero L (n + 1) k.succ :=
      strictMono_orthogZero L (n + 1) Fin.castSucc_lt_succ
    have hs1 := hsign k.castSucc
    have hs2 := hsign k.succ
    have hexp : n - k.castSucc.1 = (n - k.succ.1) + 1 := by
      simp only [Fin.val_castSucc, Fin.val_succ]
      omega
    rw [hexp, pow_succ, mul_neg_one, neg_mul] at hs1
    by_cases hpar : 0 < (-1 : ℝ) ^ (n - k.succ.1)
    · have ha : (monicOrthogPoly L n).eval (orthogZero L (n + 1) k.castSucc) < 0 := by
        have hpos' : 0 < (-1 : ℝ) ^ (n - k.succ.1) *
            (-(monicOrthogPoly L n).eval (orthogZero L (n + 1) k.castSucc)) := by linarith
        linarith [pos_of_mul_pos_right hpos' hpar.le]
      have hb : 0 < (monicOrthogPoly L n).eval (orthogZero L (n + 1) k.succ) :=
        pos_of_mul_pos_right hs2 hpar.le
      exact intermediate_value_Ioo hlt.le (monicOrthogPoly L n).continuousOn ⟨ha, hb⟩
    · have hpar_neg : (-1 : ℝ) ^ (n - k.succ.1) < 0 := by
        rcases neg_one_pow_eq_or ℝ (n - k.succ.1) with h1 | h1
        · exact absurd (by linarith : (0 : ℝ) < (-1) ^ (n - k.succ.1)) hpar
        · linarith
      have ha : 0 < (monicOrthogPoly L n).eval (orthogZero L (n + 1) k.castSucc) := by nlinarith
      have hb : (monicOrthogPoly L n).eval (orthogZero L (n + 1) k.succ) < 0 := by nlinarith
      exact intermediate_value_Ioo' hlt.le (monicOrthogPoly L n).continuousOn ⟨hb, ha⟩
  choose y hy_mem hy_eval using hex
  have hy_mono : StrictMono y := by
    intro k₁ k₂ hk
    have hle : k₁.succ ≤ k₂.castSucc := hk
    have hmid : orthogZero L (n + 1) k₁.succ ≤ orthogZero L (n + 1) k₂.castSucc :=
      (strictMono_orthogZero L (n + 1)).monotone hle
    exact lt_trans (lt_of_lt_of_le (hy_mem k₁).2 hmid) (hy_mem k₂).1
  have hy_in : ∀ k : Fin n, y k ∈ (monicOrthogPoly L n).roots.toFinset := fun k ↦
    Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (monicOrthogPoly_ne_zero L n)).mpr (hy_eval k))
  have hy_eq : y = orthogZero L n :=
    Finset.orderEmbOfFin_unique (card_roots_toFinset_monicOrthogPoly L n) hy_in hy_mono
  simpa [hy_eq] using hy_mem j

/-! ### Section 4: Christoffel Function and Extremal Variational Characterization -/

/-- The `n`-th Christoffel function `λ_n(x₀) = K_n(x₀, x₀)⁻¹`. -/
noncomputable def christoffelFunction (L : PositiveMomentFunctional) (n : ℕ) (x₀ : ℝ) : ℝ :=
  (cdKernel L n x₀ x₀)⁻¹

/-- Definitional expansion of `christoffelFunction`. -/
theorem christoffelFunction_def (L : PositiveMomentFunctional) (n : ℕ) (x₀ : ℝ) :
    christoffelFunction L n x₀ = (cdKernel L n x₀ x₀)⁻¹ := by rfl

/-- The Christoffel function is strictly positive for `n ≥ 1`. -/
theorem christoffelFunction_pos (L : PositiveMomentFunctional) {n : ℕ} (hn : 1 ≤ n) (x₀ : ℝ) :
    0 < christoffelFunction L n x₀ :=
  inv_pos.mpr (cdKernel_diag_pos L hn x₀)

/-- Extremal lower bound: for every polynomial `P` of degree `< n` with `P(x₀) = 1`,
`christoffelFunction L n x₀ ≤ L (P ^ 2)`. -/
theorem christoffelFunction_le_apply_sq (L : PositiveMomentFunctional) {n : ℕ} (hn : 1 ≤ n)
    (x₀ : ℝ) {P : ℝ[X]} (hdeg : P.degree < (n : WithBot ℕ)) (heval : P.eval x₀ = 1) :
    christoffelFunction L n x₀ ≤ L (P ^ 2) := by
  have hKpos : 0 < cdKernel L n x₀ x₀ := cdKernel_diag_pos L hn x₀
  have hsum :
      ∑ k ∈ Finset.range n, L (P * orthonormPoly L k) * (orthonormPoly L k).eval x₀ = 1 := by
    have hP := congrArg (Polynomial.eval x₀) (eq_sum_orthonormPoly_proj L hdeg)
    rw [heval, ← coe_evalRingHom, map_sum] at hP
    simpa using hP.symm
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range n)
    (fun k ↦ L (P * orthonormPoly L k)) (fun k ↦ (orthonormPoly L k).eval x₀)
  rw [hsum, one_pow, ← apply_sq_eq_sum_sq_proj L hdeg] at hcs
  have hKeq : ∑ k ∈ Finset.range n, (orthonormPoly L k).eval x₀ ^ 2 = cdKernel L n x₀ x₀ := by
    simp [cdKernel_def, sq]
  rw [hKeq] at hcs
  rw [christoffelFunction_def, inv_eq_one_div, div_le_iff₀ hKpos]
  exact hcs

/-- Attainment of the Christoffel function extremal value by the normalized reproducing kernel. -/
theorem christoffelFunction_attained (L : PositiveMomentFunctional) {n : ℕ} (hn : 1 ≤ n)
    (x₀ : ℝ) :
    ∃ P : ℝ[X], P.degree < (n : WithBot ℕ) ∧ P.eval x₀ = 1 ∧
      L (P ^ 2) = christoffelFunction L n x₀ := by
  have hKpos : 0 < cdKernel L n x₀ x₀ := cdKernel_diag_pos L hn x₀
  set Kpoly : ℝ[X] := cdKernelPoly L n x₀
  set P : ℝ[X] := C (christoffelFunction L n x₀) * Kpoly
  have hKdeg : Kpoly.degree < (n : WithBot ℕ) := by
    have hle : Kpoly.degree ≤ ((n - 1 : ℕ) : WithBot ℕ) := by
      refine (Polynomial.degree_sum_le _ _).trans (Finset.sup_le fun k hk ↦ ?_)
      have hkn : k ≤ n - 1 := by have := Finset.mem_range.mp hk; omega
      refine (Polynomial.degree_mul_le _ _).trans ?_
      have hC : (C ((orthonormPoly L k).eval x₀)).degree ≤ 0 := Polynomial.degree_C_le
      have hpk : (orthonormPoly L k).degree = (k : WithBot ℕ) := by
        rw [degree_eq_natDegree (orthonormPoly_ne_zero L k), natDegree_orthonormPoly]
      rw [hpk]
      calc (C ((orthonormPoly L k).eval x₀)).degree + (k : WithBot ℕ)
          ≤ 0 + ((n - 1 : ℕ) : WithBot ℕ) := add_le_add hC (WithBot.coe_le_coe.mpr hkn)
        _ = ((n - 1 : ℕ) : WithBot ℕ) := zero_add _
    exact hle.trans_lt (WithBot.coe_lt_coe.mpr (Nat.sub_lt hn Nat.zero_lt_one))
  have hPdeg : P.degree < (n : WithBot ℕ) := by
    refine (Polynomial.degree_mul_le _ _).trans_lt ?_
    have hC : (C (christoffelFunction L n x₀)).degree ≤ 0 := Polynomial.degree_C_le
    exact (add_le_add hC le_rfl).trans_lt (by simpa using hKdeg)
  have hPeval : P.eval x₀ = 1 := by
    simp only [P, Kpoly, eval_mul, eval_C, eval_cdKernelPoly, christoffelFunction_def]
    exact inv_mul_cancel₀ hKpos.ne'
  have hLsq : L (P ^ 2) = christoffelFunction L n x₀ := by
    have hrep := cdKernel_reproducing L hPdeg x₀
    have hPsq : P ^ 2 = christoffelFunction L n x₀ • (P * Kpoly) := by
      rw [Polynomial.smul_eq_C_mul]
      simp only [P]
      ring
    rw [hPsq, L.apply_smul]
    dsimp only [Kpoly, cdKernelPoly]
    rw [hrep, hPeval, mul_one]
  exact ⟨P, hPdeg, hPeval, hLsq⟩

/-- Variational characterization of the Christoffel function as an infimum over polynomials of
degree `< n` taking value `1` at `x₀`. -/
theorem christoffelFunction_eq_sInf (L : PositiveMomentFunctional) {n : ℕ} (hn : 1 ≤ n)
    (x₀ : ℝ) :
    christoffelFunction L n x₀ =
      sInf {y : ℝ | ∃ P : ℝ[X], P.degree < (n : WithBot ℕ) ∧ P.eval x₀ = 1 ∧ y = L (P ^ 2)} := by
  set S : Set ℝ :=
    {y : ℝ | ∃ P : ℝ[X], P.degree < (n : WithBot ℕ) ∧ P.eval x₀ = 1 ∧ y = L (P ^ 2)}
  obtain ⟨P₀, hdeg₀, heval₀, hval₀⟩ := christoffelFunction_attained L hn x₀
  have hmem : christoffelFunction L n x₀ ∈ S := ⟨P₀, hdeg₀, heval₀, hval₀.symm⟩
  have hlb : ∀ y ∈ S, christoffelFunction L n x₀ ≤ y := by
    rintro y ⟨P, hdeg, heval, rfl⟩
    exact christoffelFunction_le_apply_sq L hn x₀ hdeg heval
  exact le_antisymm (le_csInf ⟨_, hmem⟩ hlb) (csInf_le ⟨_, hlb⟩ hmem)

/-! ### Section 5: Concrete Legendre Witness on `(-1, 1)` -/

/-- Concrete non-vacuity and sharpness witness for Legendre polynomials on `(-1, 1)`:
explicit zeros `orthogZero L 1 0 = 0`, `orthogZero L 2 0 = -(√3)⁻¹`,
`orthogZero L 2 1 = (√3)⁻¹`, strict interlacing `-(√3)⁻¹ < 0 < (√3)⁻¹`, and
`christoffelFunction L 2 0 = 2`. -/
theorem legendre_zeros_interlacing_christoffel_witness :
    ∃ L : PositiveMomentFunctional,
      (∀ p : ℝ[X], L p = ∫ x in Set.Ioo (-1 : ℝ) 1, p.eval x) ∧
      orthogZero L 1 0 = 0 ∧
      orthogZero L 2 0 = -(Real.sqrt 3)⁻¹ ∧
      orthogZero L 2 1 = (Real.sqrt 3)⁻¹ ∧
      orthogZero L 2 0 < orthogZero L 1 0 ∧
      orthogZero L 1 0 < orthogZero L 2 1 ∧
      christoffelFunction L 2 0 = 2 := by
  obtain ⟨L, hL, hP0, hP1, hP2⟩ := positiveMomentFunctional_lebesgueIoo_witness
  have hz1 : orthogZero L 1 0 = 0 := by
    simpa [hP1] using eval_monicOrthogPoly_orthogZero L 1 0
  have hroot_neg : (monicOrthogPoly L 2).eval (-(Real.sqrt 3)⁻¹) = 0 := by
    rw [hP2]
    simp only [eval_sub, eval_pow, eval_X, eval_C, neg_sq, inv_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  have hroot_pos : (monicOrthogPoly L 2).eval ((Real.sqrt 3)⁻¹) = 0 := by
    rw [hP2]
    simp only [eval_sub, eval_pow, eval_X, eval_C, inv_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  set f : Fin 2 → ℝ := ![-(Real.sqrt 3)⁻¹, (Real.sqrt 3)⁻¹]
  have hf_mem : ∀ i : Fin 2, f i ∈ (monicOrthogPoly L 2).roots.toFinset := by
    intro i
    fin_cases i
    · exact Multiset.mem_toFinset.mpr
        ((Polynomial.mem_roots (monicOrthogPoly_ne_zero L 2)).mpr hroot_neg)
    · exact Multiset.mem_toFinset.mpr
        ((Polynomial.mem_roots (monicOrthogPoly_ne_zero L 2)).mpr hroot_pos)
  have hf_mono : StrictMono f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [f]
  have hf_eq : f = orthogZero L 2 :=
    Finset.orderEmbOfFin_unique (card_roots_toFinset_monicOrthogPoly L 2) hf_mem hf_mono
  have hz20 : orthogZero L 2 0 = -(Real.sqrt 3)⁻¹ := by
    simpa [f] using (congrFun hf_eq 0).symm
  have hz21 : orthogZero L 2 1 = (Real.sqrt 3)⁻¹ := by
    simpa [f] using (congrFun hf_eq 1).symm
  have hinter := orthogPoly_consecutive_roots_strictInterlace L 1 0
  have hL1 : L 1 = 2 := by
    rw [hL]
    simp only [eval_one]
    rw [setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioo_of_le (by norm_num)]
    norm_num
  have hchrist : christoffelFunction L 2 0 = 2 := by
    rw [christoffelFunction_def, cdKernel_succ, cdKernel_succ, cdKernel_zero, zero_add,
      orthonormPoly_zero, eval_C, hL1]
    have hp1_zero : (orthonormPoly L 1).eval 0 = 0 := by
      rw [orthonormPoly_def, hP1, eval_mul, eval_X, mul_zero]
    rw [hp1_zero, mul_zero, add_zero, ← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2),
      inv_inv]
  exact ⟨L, hL, hz1, hz20, hz21, hinter.1, hinter.2, hchrist⟩

end Analysis.FavardChristoffelGauss

end
