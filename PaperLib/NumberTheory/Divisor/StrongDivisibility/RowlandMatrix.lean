module

public import PaperLib.Computability.RegularSequence.Closure
public import Mathlib.Algebra.Order.Antidiag.Pi
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Rowland's Digit Matrices and $p$-Adic Valuation Generating Polynomials

This module formalizes Rowland's universal $2 \times 2$ and $k \times k$ base-$p$ digit matrices
$M_p(d)$ and $M_{p,k}(d)$, the ordinary and supplemental binomial/multinomial $p$-adic valuation
generating polynomials $T_p(n, X)$, $T_{p,k}(n, X)$, and $T_{p,k,\lambda}(n, X)$ in
$\mathbb{Z}[X]$, Rowland's matrix product identities, and the $(R, p)$-regularity of digit-matrix
product sequences:

- `PaperLib.NumberTheory.StrongDivisibility.binomialValPoly`,
  `PaperLib.NumberTheory.StrongDivisibility.multinomialValPoly`,
  `PaperLib.NumberTheory.StrongDivisibility.supplementalMultinomialPoly`: the generating
  polynomials $T_p(n, X) = \sum_{m=0}^n X^{v_p\binom{n}{m}}$,
  $T_{p,k}(n, X) = \sum_{m_0 + \dots + m_{k-1} = n} X^{v_p\binom{n}{m_0, \dots, m_{k-1}}}$, and
  $T_{p,k,\lambda}(n, X) = X^{\lambda + v_p(n!/(n-\lambda)!)} T_{p,k}(n - \lambda, X)$ for
  $n \ge \lambda$ (and $0$ for $n < \lambda$).
- `PaperLib.NumberTheory.StrongDivisibility.boundedDigitTupleCount` and
  `PaperLib.NumberTheory.StrongDivisibility.boundedDigitTupleCount_eq_alternating_sum`:
  the count of $k$-tuples in $\{0, \dots, p-1\}^k$ summing to $s$ and its inclusion-exclusion
  alternating binomial formula.
- `PaperLib.NumberTheory.StrongDivisibility.rowlandMatrix2`,
  `PaperLib.NumberTheory.StrongDivisibility.rowlandMatrix`,
  `PaperLib.NumberTheory.StrongDivisibility.rowlandMatrix_two_eq_rowlandMatrix2`, and
  `PaperLib.NumberTheory.StrongDivisibility.rowlandMatrix_zero_mulVec_single`: Rowland's
  $2 \times 2$ and $k \times k$ digit matrices $M_p(d)$ and $M_{p,k}(d)$, their specialization at
  $k = 2$, and the eigenvector relation $M_{p,k}(0) e_0 = e_0$.
- `PaperLib.NumberTheory.StrongDivisibility.digitMatrixProd` and
  `PaperLib.NumberTheory.StrongDivisibility.digitMatrixProdPadded`: matrix products along the
  base-$p$ expansion of $n$ and zero-padded base-$p$ blocks.
- `PaperLib.NumberTheory.StrongDivisibility.digitMatrixProd_rowlandMatrix_mulVec_single`,
  `PaperLib.NumberTheory.StrongDivisibility.multinomialValPoly_eq_matrixProd`,
  `PaperLib.NumberTheory.StrongDivisibility.digitMatrixProd_rowlandMatrix2_mulVec_one_zero`, and
  `PaperLib.NumberTheory.StrongDivisibility.binomialValPoly_eq_matrixProd`: Rowland's matrix
  product identities expressing $T_{p,k,\lambda}(n, X)$, $T_{p,k}(n, X)$, and $T_p(n, X)$ as
  base-$p$ digit matrix products.
- `PaperLib.NumberTheory.StrongDivisibility.isKRegular_dotProduct_digitMatrixProd`,
  `PaperLib.NumberTheory.StrongDivisibility.isKRegular_multinomialValPoly`, and
  `PaperLib.NumberTheory.StrongDivisibility.isKRegular_binomialValPoly`: `(R, p)`-regularity of
  digit-matrix product sequences over commutative Noetherian rings and of the valuation generating
  polynomials.

## Main declarations

- `PaperLib.NumberTheory.StrongDivisibility.binomialValPoly`,
  `PaperLib.NumberTheory.StrongDivisibility.binomialValPoly_def`,
  `PaperLib.NumberTheory.StrongDivisibility.binomialValPoly_zero`
- `PaperLib.NumberTheory.StrongDivisibility.multinomialValPoly`,
  `PaperLib.NumberTheory.StrongDivisibility.multinomialValPoly_def`,
  `PaperLib.NumberTheory.StrongDivisibility.multinomialValPoly_zero`,
  `PaperLib.NumberTheory.StrongDivisibility.multinomialValPoly_two_eq_binomialValPoly`
- `PaperLib.NumberTheory.StrongDivisibility.supplementalMultinomialPoly`,
  `PaperLib.NumberTheory.StrongDivisibility.supplementalMultinomialPoly_def`,
  `PaperLib.NumberTheory.StrongDivisibility.supplementalMultinomialPoly_of_lt`,
  `PaperLib.NumberTheory.StrongDivisibility.supplementalMultinomialPoly_of_le`,
  `PaperLib.NumberTheory.StrongDivisibility.supplementalMultinomialPoly_zero_index`
- `PaperLib.NumberTheory.StrongDivisibility.boundedDigitTupleCount`,
  `PaperLib.NumberTheory.StrongDivisibility.boundedDigitTupleCount_def`,
  `PaperLib.NumberTheory.StrongDivisibility.boundedDigitTupleCount_eq_alternating_sum`
- `PaperLib.NumberTheory.StrongDivisibility.rowlandMatrix2`,
  `PaperLib.NumberTheory.StrongDivisibility.rowlandMatrix2_def`,
  `PaperLib.NumberTheory.StrongDivisibility.rowlandMatrix`,
  `PaperLib.NumberTheory.StrongDivisibility.rowlandMatrix_def`,
  `PaperLib.NumberTheory.StrongDivisibility.rowlandMatrix_two_eq_rowlandMatrix2`,
  `PaperLib.NumberTheory.StrongDivisibility.rowlandMatrix_zero_mulVec_single`
- `PaperLib.NumberTheory.StrongDivisibility.digitMatrixProd`,
  `PaperLib.NumberTheory.StrongDivisibility.digitMatrixProd_def`,
  `PaperLib.NumberTheory.StrongDivisibility.digitMatrixProd_zero`,
  `PaperLib.NumberTheory.StrongDivisibility.digitMatrixProd_mul_add`,
  `PaperLib.NumberTheory.StrongDivisibility.digitMatrixProdPadded`,
  `PaperLib.NumberTheory.StrongDivisibility.digitMatrixProd_pow_mul_add`
- `PaperLib.NumberTheory.StrongDivisibility.digitMatrixProd_rowlandMatrix_mulVec_single`,
  `PaperLib.NumberTheory.StrongDivisibility.multinomialValPoly_eq_matrixProd`,
  `PaperLib.NumberTheory.StrongDivisibility.digitMatrixProd_rowlandMatrix2_mulVec_one_zero`,
  `PaperLib.NumberTheory.StrongDivisibility.binomialValPoly_eq_matrixProd`
- `PaperLib.NumberTheory.StrongDivisibility.isKRegular_dotProduct_digitMatrixProd`,
  `PaperLib.NumberTheory.StrongDivisibility.isKRegular_supplementalMultinomialPoly`,
  `PaperLib.NumberTheory.StrongDivisibility.isKRegular_multinomialValPoly`,
  `PaperLib.NumberTheory.StrongDivisibility.isKRegular_binomialValPoly`

## References

- E. Rowland, *A matrix generalization of a theorem of Fine*, Int. J. Number Theory 14 (2018),
  no. 3, 745–765.
-/

public section

namespace PaperLib.NumberTheory.StrongDivisibility

open Finset Matrix Polynomial
open PaperLib.Computability

/-! ### Ordinary and supplemental $p$-adic valuation generating polynomials -/

section GeneratingPolynomials

/-- The ordinary binomial $p$-adic valuation generating polynomial
$T_p(n, X) = \sum_{m=0}^n X^{v_p\binom{n}{m}} \in \mathbb{Z}[X]$. -/
@[expose]
noncomputable def binomialValPoly (p n : ℕ) : Polynomial ℤ :=
  ∑ m ∈ Finset.range (n + 1), Polynomial.monomial (padicValNat p (n.choose m)) 1

/-- Definitional unfolding of `PaperLib.NumberTheory.StrongDivisibility.binomialValPoly`. -/
theorem binomialValPoly_def (p n : ℕ) :
    binomialValPoly p n =
      ∑ m ∈ Finset.range (n + 1), Polynomial.monomial (padicValNat p (n.choose m)) 1 :=
  rfl

/-- At `n = 0`, `binomialValPoly p 0 = 1`. -/
@[simp]
theorem binomialValPoly_zero (p : ℕ) : binomialValPoly p 0 = 1 := by
  simp [binomialValPoly, Nat.padicValNat_def]

/-- The ordinary multinomial $p$-adic valuation generating polynomial
$T_{p,k}(n, X) = \sum_{m_0 + \dots + m_{k-1} = n} X^{v_p\binom{n}{m_0, \dots, m_{k-1}}} \in
\mathbb{Z}[X]$. -/
@[expose]
noncomputable def multinomialValPoly (p k n : ℕ) : Polynomial ℤ :=
  ∑ m ∈ Finset.finAntidiagonal k n,
    Polynomial.monomial (padicValNat p (Nat.multinomial Finset.univ m)) 1

/-- Definitional unfolding of `PaperLib.NumberTheory.StrongDivisibility.multinomialValPoly`. -/
theorem multinomialValPoly_def (p k n : ℕ) :
    multinomialValPoly p k n =
      ∑ m ∈ Finset.finAntidiagonal k n,
        Polynomial.monomial (padicValNat p (Nat.multinomial Finset.univ m)) 1 :=
  rfl

/-- At `n = 0`, `multinomialValPoly p k 0 = 1` for every `k : ℕ`. -/
@[simp]
theorem multinomialValPoly_zero (p k : ℕ) : multinomialValPoly p k 0 = 1 := by
  have h0 : Finset.finAntidiagonal k 0 = {0} := by
    ext m
    simp only [Finset.mem_finAntidiagonal, Finset.mem_singleton, funext_iff, Pi.zero_apply]
    exact Finset.sum_eq_zero_iff.trans (forall_congr' fun _ ↦ by simp)
  simp [multinomialValPoly, h0, Nat.multinomial, Nat.padicValNat_def]

/-- For `k = 2`, the multinomial valuation generating polynomial `multinomialValPoly p 2 n`
coincides with `binomialValPoly p n`. -/
theorem multinomialValPoly_two_eq_binomialValPoly (p n : ℕ) :
    multinomialValPoly p 2 n = binomialValPoly p n := by
  rw [multinomialValPoly_def, binomialValPoly_def]
  refine Finset.sum_bij (fun m _ ↦ m 0) ?_ ?_ ?_ ?_
  · intro m hm
    rw [Finset.mem_finAntidiagonal, Fin.sum_univ_two] at hm
    exact Finset.mem_range.mpr (by omega)
  · intro m₁ hm₁ m₂ hm₂ h0
    rw [Finset.mem_finAntidiagonal, Fin.sum_univ_two] at hm₁ hm₂
    ext i
    fin_cases i
    · exact h0
    · dsimp; omega
  · intro a ha
    have han : a ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    refine ⟨![a, n - a], ?_, rfl⟩
    rw [Finset.mem_finAntidiagonal, Fin.sum_univ_two]
    dsimp
    omega
  · intro m hm
    rw [Finset.mem_finAntidiagonal, Fin.sum_univ_two] at hm
    have hm1 : m 1 = n - m 0 := by omega
    have hmult : Nat.multinomial Finset.univ m = n.choose (m 0) := by
      rw [Nat.multinomial, Fin.sum_univ_two, Fin.prod_univ_two, hm, hm1,
        Nat.choose_eq_factorial_div_factorial (by omega)]
    rw [hmult]

/-- Rowland's supplemental multinomial $p$-adic valuation generating polynomial
$T_{p,k,\lambda}(n, X)$, defined as `0` for `n < lam` and as
`X ^ (lam + padicValNat p (n! / (n - lam)!)) * multinomialValPoly p k (n - lam)` for `lam ≤ n`. -/
@[expose]
noncomputable def supplementalMultinomialPoly (p k lam n : ℕ) : Polynomial ℤ :=
  if n < lam then 0
  else Polynomial.X ^ (lam + padicValNat p (n.factorial / (n - lam).factorial)) *
    multinomialValPoly p k (n - lam)

/-- Definitional unfolding of
`PaperLib.NumberTheory.StrongDivisibility.supplementalMultinomialPoly`. -/
theorem supplementalMultinomialPoly_def (p k lam n : ℕ) :
    supplementalMultinomialPoly p k lam n =
      if n < lam then 0
      else Polynomial.X ^ (lam + padicValNat p (n.factorial / (n - lam).factorial)) *
        multinomialValPoly p k (n - lam) :=
  rfl

/-- When `n < lam`, `supplementalMultinomialPoly p k lam n = 0`. -/
theorem supplementalMultinomialPoly_of_lt {p k lam n : ℕ} (h : n < lam) :
    supplementalMultinomialPoly p k lam n = 0 := by
  unfold supplementalMultinomialPoly
  split_ifs
  rfl

/-- When `lam ≤ n`, `supplementalMultinomialPoly p k lam n` expands as a power of `X` times
`multinomialValPoly p k (n - lam)`. -/
theorem supplementalMultinomialPoly_of_le {p k lam n : ℕ} (h : lam ≤ n) :
    supplementalMultinomialPoly p k lam n =
      Polynomial.X ^ (lam + padicValNat p (n.factorial / (n - lam).factorial)) *
        multinomialValPoly p k (n - lam) := by
  unfold supplementalMultinomialPoly
  split_ifs with hlt
  · exact (not_lt.mpr h hlt).elim
  · rfl

/-- At `lam = 0`, `supplementalMultinomialPoly p k 0 n` equals `multinomialValPoly p k n`. -/
@[simp]
theorem supplementalMultinomialPoly_zero_index (p k n : ℕ) :
    supplementalMultinomialPoly p k 0 n = multinomialValPoly p k n := by
  simp [supplementalMultinomialPoly, Nat.div_self (Nat.factorial_pos n), Nat.padicValNat_def]

/-- At `n = 0` and `0 < lam`, `supplementalMultinomialPoly p k lam 0 = 0`. -/
@[simp]
theorem supplementalMultinomialPoly_zero_of_pos {p k lam : ℕ} (hlam : 0 < lam) :
    supplementalMultinomialPoly p k lam 0 = 0 :=
  supplementalMultinomialPoly_of_lt hlam

/-- Monomial-sum expansion of `supplementalMultinomialPoly p k lam n` for `lam ≤ n` and prime `p`:
$T_{p,k,\lambda}(n, X) = \sum_{m_0 + \dots + m_{k-1} = n - \lambda}
X^{\lambda + v_p(n! / \prod_i m_i!)}$. -/
theorem supplementalMultinomialPoly_eq_sum {p k lam n : ℕ} [Fact p.Prime] (h : lam ≤ n) :
    supplementalMultinomialPoly p k lam n =
      ∑ m ∈ Finset.finAntidiagonal k (n - lam),
        Polynomial.monomial (lam + padicValNat p (n.factorial / ∏ i, (m i).factorial)) 1 := by
  rw [supplementalMultinomialPoly_of_le h, multinomialValPoly_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [Finset.mem_finAntidiagonal] at hm
  simp only [Polynomial.X_pow_mul_monomial, ← add_assoc]
  congr 2
  have hprod_pos : 0 < ∏ i : Fin k, (m i).factorial :=
    Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _
  have hdvd₁ : (n - lam).factorial ∣ n.factorial :=
    Nat.factorial_dvd_factorial (Nat.sub_le n lam)
  have hdvd₂ : (∏ i : Fin k, (m i).factorial) ∣ (n - lam).factorial := by
    rw [← hm]
    exact Nat.prod_factorial_dvd_factorial_sum Finset.univ m
  have hmul : (n.factorial / (n - lam).factorial) * Nat.multinomial Finset.univ m =
      n.factorial / ∏ i : Fin k, (m i).factorial := by
    rw [Nat.multinomial, hm]
    have h1 : (n.factorial / (n - lam).factorial) * ((n - lam).factorial /
        ∏ i : Fin k, (m i).factorial) * (∏ i : Fin k, (m i).factorial) = n.factorial := by
      calc
        (n.factorial / (n - lam).factorial) * ((n - lam).factorial /
            ∏ i : Fin k, (m i).factorial) * (∏ i : Fin k, (m i).factorial)
          = (n.factorial / (n - lam).factorial) * (((n - lam).factorial /
              ∏ i : Fin k, (m i).factorial) * (∏ i : Fin k, (m i).factorial)) := by ring
        _ = (n.factorial / (n - lam).factorial) * (n - lam).factorial := by
            rw [Nat.div_mul_cancel hdvd₂]
        _ = n.factorial := Nat.div_mul_cancel hdvd₁
    exact (Nat.div_eq_of_eq_mul_left hprod_pos h1.symm).symm
  have hne₁ : n.factorial / (n - lam).factorial ≠ 0 :=
    Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd (Nat.factorial_pos n) hdvd₁) (Nat.factorial_pos _))
  have hne₂ : Nat.multinomial Finset.univ m ≠ 0 := Nat.ne_of_gt (Nat.multinomial_pos _ _)
  rw [← hmul, Nat.padicValNat_def, Nat.padicValNat_def, Nat.padicValNat_def,
    Nat.multiplicity_mul hne₁ hne₂]
  ring

end GeneratingPolynomials

/-! ### Bounded digit-sum counts and Rowland's universal digit matrices -/

section BoundedDigitCounts

/-- The number of $k$-tuples $(r_0, \dots, r_{k-1}) \in \{0, \dots, p-1\}^k$ of base-$p$ digits
whose sum equals $s$. -/
@[expose]
def boundedDigitTupleCount (p k s : ℕ) : ℕ :=
  #{r : Fin k → Fin p | ∑ a, (r a : ℕ) = s}

/-- Definitional unfolding of `PaperLib.NumberTheory.StrongDivisibility.boundedDigitTupleCount`. -/
theorem boundedDigitTupleCount_def (p k s : ℕ) :
    boundedDigitTupleCount p k s = #{r : Fin k → Fin p | ∑ a, (r a : ℕ) = s} :=
  rfl

/-- For `1 ≤ p`, the unique $k$-tuple of base-$p$ digits summing to `0` is the all-zero tuple. -/
@[simp]
theorem boundedDigitTupleCount_zero_of_pos {p k : ℕ} (hp : 1 ≤ p) :
    boundedDigitTupleCount p k 0 = 1 := by
  rw [boundedDigitTupleCount_def, Finset.card_eq_one]
  refine ⟨fun _ ↦ ⟨0, by omega⟩, ?_⟩
  ext r
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, funext_iff,
    Fin.ext_iff]
  exact Finset.sum_eq_zero_iff.trans (forall_congr' fun _ ↦ by simp)

/-- If `s > k * (p - 1)`, no $k$-tuple of elements in `{0, ..., p - 1}` can sum to `s`. -/
theorem boundedDigitTupleCount_eq_zero_of_gt {p k s : ℕ} (hs : k * (p - 1) < s) :
    boundedDigitTupleCount p k s = 0 := by
  rw [boundedDigitTupleCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro r _ hsum
  have hle : ∑ a : Fin k, (r a : ℕ) ≤ k * (p - 1) := by
    calc
      ∑ a : Fin k, (r a : ℕ) ≤ ∑ _a : Fin k, (p - 1) :=
        Finset.sum_le_sum fun a _ ↦ Nat.le_sub_one_of_lt (r a).isLt
      _ = k * (p - 1) := by simp
  omega

/-- Stars-and-bars cardinality of weak compositions of `s` into `k ≥ 1` natural parts. -/
private lemma card_finAntidiagonal_of_pos {k s : ℕ} (hk : 1 ≤ k) :
    #(Finset.finAntidiagonal k s) = (s + k - 1).choose (k - 1) := by
  induction k, hk using Nat.le_induction generalizing s with
  | base =>
    have h1 : Finset.finAntidiagonal 1 s = {fun _ ↦ s} := by
      ext f
      simp only [Finset.mem_finAntidiagonal, Fin.sum_univ_one, Finset.mem_singleton, funext_iff,
        Fin.forall_fin_one]
    simp [h1]
  | succ k hk ih =>
    have hsplit : #(Finset.finAntidiagonal (k + 1) s) =
        #((Finset.range (s + 1)).sigma fun a ↦ Finset.finAntidiagonal k (s - a)) := by
      refine Finset.card_bij
        (fun (f : Fin (k + 1) → ℕ) _ ↦ ⟨f 0, fun i ↦ f i.succ⟩) ?_ ?_ ?_
      · intro f hf
        rw [Finset.mem_finAntidiagonal, Fin.sum_univ_succ] at hf
        refine Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩
        · dsimp; omega
        · rw [Finset.mem_finAntidiagonal]; dsimp; omega
      · intro f₁ _ f₂ _ h
        have h0 : f₁ 0 = f₂ 0 := congrArg Sigma.fst h
        have htail : (fun i : Fin k ↦ f₁ i.succ) = (fun i : Fin k ↦ f₂ i.succ) := by
          have hs := Sigma.mk.inj_iff.mp h
          exact eq_of_heq hs.2
        ext i
        refine Fin.cases h0 (fun j ↦ congrFun htail j) i
      · intro p hp
        obtain ⟨ha, hq⟩ := Finset.mem_sigma.mp hp
        have has : p.1 ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
        rw [Finset.mem_finAntidiagonal] at hq
        refine ⟨Fin.cons p.1 p.2, ?_, ?_⟩
        · rw [Finset.mem_finAntidiagonal, Fin.sum_univ_succ]
          simp only [Fin.cons_zero, Fin.cons_succ]
          omega
        · ext <;> rfl
    rw [hsplit, Finset.card_sigma]
    simp_rw [ih]
    have hrefl : ∑ j ∈ Finset.range (s + 1), (s - j + k - 1).choose (k - 1) =
        ∑ j ∈ Finset.range (s + 1), (j + (k - 1)).choose (k - 1) := by
      rw [← Finset.sum_range_reflect (fun j ↦ (j + (k - 1)).choose (k - 1)) (s + 1)]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjs : j ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      congr 1
      omega
    rw [hrefl]
    have hhockey : ∀ n m : ℕ,
        ∑ j ∈ Finset.range (n + 1), (j + m).choose m = (n + m + 1).choose (m + 1) := by
      intro n m
      induction n with
      | zero => simp
      | succ n ihn =>
        rw [Finset.sum_range_succ, ihn]
        have hidx : n + 1 + m = n + m + 1 := by omega
        have hidx2 : n + 1 + m + 1 = n + m + 1 + 1 := by omega
        rw [hidx2, hidx, Nat.choose_succ_succ (n + m + 1) m, add_comm]
    rw [hhockey s (k - 1)]
    congr 1 <;> omega

/-- Counting weak compositions of `s` into `k ≥ 1` parts constrained by `p ≤ m a` on `a ∈ I`. -/
private lemma card_finAntidiagonal_filter_ge {p k s : ℕ} (hk : 1 ≤ k) (I : Finset (Fin k)) :
    (#{m ∈ Finset.finAntidiagonal k s | ∀ a ∈ I, p ≤ m a} : ℤ) =
      if p * #I ≤ s then ((s - p * #I + k - 1).choose (k - 1) : ℤ) else 0 := by
  split_ifs with hps
  · norm_cast
    have hbij : #{m ∈ Finset.finAntidiagonal k s | ∀ a ∈ I, p ≤ m a} =
        #(Finset.finAntidiagonal k (s - p * #I)) := by
      refine Finset.card_bij (fun m _ a ↦ if a ∈ I then m a - p else m a) ?_ ?_ ?_
      · intro m hm
        simp only [Finset.mem_filter, Finset.mem_finAntidiagonal] at hm ⊢
        have hsum : ∑ a : Fin k, (if a ∈ I then m a - p else m a) + p * #I =
            ∑ a : Fin k, m a := by
          calc
            ∑ a : Fin k, (if a ∈ I then m a - p else m a) + p * #I
              = ∑ a : Fin k, ((if a ∈ I then m a - p else m a) + if a ∈ I then p else 0) := by
                simp [Finset.sum_add_distrib, mul_comm]
            _ = ∑ a : Fin k, m a := by
                refine Finset.sum_congr rfl fun a _ ↦ ?_
                split_ifs with ha
                · exact Nat.sub_add_cancel (hm.2 a ha)
                · simp
        omega
      · intro m₁ hm₁ m₂ hm₂ h
        simp only [Finset.mem_filter] at hm₁ hm₂
        ext a
        have ha := congrFun h a
        split_ifs at ha with haI
        · have h1 := hm₁.2 a haI
          have h2 := hm₂.2 a haI
          omega
        · exact ha
      · intro q hq
        rw [Finset.mem_finAntidiagonal] at hq
        refine ⟨fun a ↦ if a ∈ I then q a + p else q a, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_finAntidiagonal]
          refine ⟨?_, fun a ha ↦ by simp [ha]⟩
          calc
            ∑ a : Fin k, (if a ∈ I then q a + p else q a)
              = ∑ a : Fin k, (q a + if a ∈ I then p else 0) := by
                refine Finset.sum_congr rfl fun a _ ↦ ?_
                split_ifs <;> simp
            _ = ∑ a : Fin k, q a + p * #I := by
                simp [Finset.sum_add_distrib, mul_comm]
            _ = s := by omega
        · ext a
          dsimp
          split_ifs <;> simp
    rw [hbij, card_finAntidiagonal_of_pos hk]
  · suffices #{m ∈ Finset.finAntidiagonal k s | ∀ a ∈ I, p ≤ m a} = 0 by simp [this]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro m hm hge
    rw [Finset.mem_finAntidiagonal] at hm
    have hle : p * #I ≤ s := by
      calc
        p * #I = ∑ _a ∈ I, p := by simp [mul_comm]
        _ ≤ ∑ a ∈ I, m a := Finset.sum_le_sum hge
        _ ≤ ∑ a : Fin k, m a :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I) fun _ _ _ ↦ Nat.zero_le _
        _ = s := hm
    omega

/-- Expansion of `∏ a ∈ s, (1 - f a)` as an alternating sum over subsets of `s`. -/
private lemma prod_one_sub_eq_sum_powerset {α R : Type*} [CommRing R]
    (s : Finset α) (f : α → R) :
    ∏ a ∈ s, (1 - f a) = ∑ I ∈ s.powerset, (-1 : R) ^ #I * ∏ a ∈ I, f a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hdisj : Disjoint s.powerset (s.powerset.image (insert a)) := by
      refine Finset.disjoint_left.mpr fun I hI₁ hI₂ ↦ ?_
      obtain ⟨J, _, rfl⟩ := Finset.mem_image.mp hI₂
      exact ha (Finset.mem_powerset.mp hI₁ (Finset.mem_insert_self a J))
    have hinj : Set.InjOn (insert a) (s.powerset : Set (Finset α)) := by
      intro I hI J hJ hIJ
      have haI : a ∉ I := fun h ↦ ha (Finset.mem_powerset.mp hI h)
      have haJ : a ∉ J := fun h ↦ ha (Finset.mem_powerset.mp hJ h)
      rw [← Finset.erase_insert haI, hIJ, Finset.erase_insert haJ]
    rw [Finset.prod_insert ha, ih, Finset.powerset_insert, Finset.sum_union hdisj,
      Finset.sum_image hinj, sub_mul, one_mul, sub_eq_add_neg, Finset.mul_sum,
      ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun I hI ↦ ?_
    have haI : a ∉ I := fun h ↦ ha (Finset.mem_powerset.mp hI h)
    rw [Finset.card_insert_of_notMem haI, Finset.prod_insert haI, pow_succ']
    ring

/-- **Inclusion-exclusion formula for bounded digit-sum counts**: for `1 ≤ p` and `1 ≤ k`,
the number of $k$-tuples in $\{0, \dots, p-1\}^k$ summing to $s$ equals
$\sum_{t=0}^{\lfloor s / p \rfloor} (-1)^t \binom{k}{t} \binom{s - p t + k - 1}{k - 1}$. -/
theorem boundedDigitTupleCount_eq_alternating_sum {p k s : ℕ} (hp : 1 ≤ p) (hk : 1 ≤ k) :
    (boundedDigitTupleCount p k s : ℤ) =
      ∑ t ∈ Finset.range (s / p + 1),
        (-1 : ℤ) ^ t * (k.choose t : ℤ) * ((s - p * t + k - 1).choose (k - 1) : ℤ) := by
  have hbij : boundedDigitTupleCount p k s =
      #{m ∈ Finset.finAntidiagonal k s | ∀ a, m a < p} := by
    rw [boundedDigitTupleCount_def]
    refine Finset.card_bij (fun r _ a ↦ (r a : ℕ)) ?_ ?_ ?_
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
      simp only [Finset.mem_filter, Finset.mem_finAntidiagonal]
      exact ⟨hr, fun a ↦ (r a).isLt⟩
    · intro r₁ _ r₂ _ h
      ext a
      exact congrFun h a
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_finAntidiagonal] at hm
      refine ⟨fun a ↦ ⟨m a, hm.2 a⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hm.1
  rw [hbij]
  have hind : (#{m ∈ Finset.finAntidiagonal k s | ∀ a, m a < p} : ℤ) =
      ∑ m ∈ Finset.finAntidiagonal k s,
        ∏ a : Fin k, (1 - if p ≤ m a then (1 : ℤ) else 0) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    split_ifs with hall
    · rw [Nat.cast_one]
      symm
      refine Finset.prod_eq_one fun a _ ↦ ?_
      have hle : ¬ p ≤ m a := not_le.mpr (hall a)
      split_ifs
      norm_num
    · rw [Nat.cast_zero]
      push Not at hall
      obtain ⟨a₀, ha₀⟩ := hall
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ a₀) ?_
      split_ifs
      · exact sub_self (1 : ℤ)
      · contradiction
  rw [hind]
  have hexp : ∀ m : Fin k → ℕ,
      (∏ a : Fin k, (1 - if p ≤ m a then (1 : ℤ) else 0)) =
        ∑ I : Finset (Fin k),
          (-1 : ℤ) ^ #I * (if ∀ a ∈ I, p ≤ m a then (1 : ℤ) else 0) := by
    intro m
    rw [prod_one_sub_eq_sum_powerset, Finset.powerset_univ]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    split_ifs with hI
    · have hprod : ∏ a ∈ I, (if p ≤ m a then (1 : ℤ) else 0) = 1 :=
        Finset.prod_eq_one fun a ha ↦ by
          have := hI a ha
          split_ifs
          rfl
      rw [hprod]
    · push Not at hI
      obtain ⟨a₀, ha₀I, ha₀⟩ := hI
      have hprod : ∏ a ∈ I, (if p ≤ m a then (1 : ℤ) else 0) = 0 :=
        Finset.prod_eq_zero ha₀I (by split_ifs <;> omega)
      rw [hprod]
  simp_rw [hexp]
  rw [Finset.sum_comm]
  have hterm : ∀ I : Finset (Fin k),
      (∑ m ∈ Finset.finAntidiagonal k s,
        (-1 : ℤ) ^ #I * (if ∀ a ∈ I, p ≤ m a then (1 : ℤ) else 0)) =
      (-1 : ℤ) ^ #I *
        (if p * #I ≤ s then ((s - p * #I + k - 1).choose (k - 1) : ℤ) else 0) := by
    intro I
    rw [← Finset.mul_sum]
    congr 1
    rw [← card_finAntidiagonal_filter_ge hk I, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    split_ifs <;> simp
  simp_rw [hterm]
  have hfib : (∑ I : Finset (Fin k),
        (-1 : ℤ) ^ #I *
          (if p * #I ≤ s then ((s - p * #I + k - 1).choose (k - 1) : ℤ) else 0)) =
      ∑ t ∈ Finset.range (k + 1),
        (k.choose t : ℤ) * ((-1 : ℤ) ^ t *
          (if p * t ≤ s then ((s - p * t + k - 1).choose (k - 1) : ℤ) else 0)) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card)
      (t := Finset.range (k + 1)) (fun I _ ↦ Finset.mem_range.mpr
        (Nat.lt_succ_of_le (le_trans (Finset.card_le_univ I) (by simp))))]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Finset.sum_congr rfl (g := fun _ ↦ (-1 : ℤ) ^ t *
        (if p * t ≤ s then ((s - p * t + k - 1).choose (k - 1) : ℤ) else 0))
      (fun I hI ↦ by
        have ht : #I = t := (Finset.mem_filter.mp hI).2
        rw [ht])]
    rw [Finset.sum_const, nsmul_eq_mul]
    congr 1
    have hcard : #{I : Finset (Fin k) | #I = t} = k.choose t := by
      have hpc : Finset.univ.filter (fun I : Finset (Fin k) ↦ #I = t) =
          Finset.univ.powersetCard t := by
        ext I; simp
      rw [hpc, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    exact congrArg Nat.cast hcard
  rw [hfib]
  have hzero_of_gt_k : ∀ t : ℕ, k < t →
      (k.choose t : ℤ) * ((-1 : ℤ) ^ t *
        (if p * t ≤ s then ((s - p * t + k - 1).choose (k - 1) : ℤ) else 0)) = 0 := by
    intro t ht
    rw [Nat.choose_eq_zero_of_lt ht, Nat.cast_zero, zero_mul]
  let N := max (k + 1) (s / p + 1)
  have h1 : ∑ t ∈ Finset.range (k + 1),
      (k.choose t : ℤ) * ((-1 : ℤ) ^ t *
        (if p * t ≤ s then ((s - p * t + k - 1).choose (k - 1) : ℤ) else 0)) =
      ∑ t ∈ Finset.range N,
        (k.choose t : ℤ) * ((-1 : ℤ) ^ t *
          (if p * t ≤ s then ((s - p * t + k - 1).choose (k - 1) : ℤ) else 0)) := by
    refine Finset.sum_subset (Finset.range_mono (le_max_left _ _)) fun t _ ht ↦ ?_
    rw [Finset.mem_range, not_lt] at ht
    exact hzero_of_gt_k t (Nat.lt_of_succ_le ht)
  have h2 : ∑ t ∈ Finset.range (s / p + 1),
      (-1 : ℤ) ^ t * (k.choose t : ℤ) * ((s - p * t + k - 1).choose (k - 1) : ℤ) =
      ∑ t ∈ Finset.range N,
        (k.choose t : ℤ) * ((-1 : ℤ) ^ t *
          (if p * t ≤ s then ((s - p * t + k - 1).choose (k - 1) : ℤ) else 0)) := by
    rw [← Finset.sum_subset (Finset.range_mono (le_max_right _ _))]
    · refine Finset.sum_congr rfl fun t ht ↦ ?_
      have hts : t ≤ s / p := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
      have hpt : p * t ≤ s := mul_comm p t ▸ (Nat.le_div_iff_mul_le hp).mp hts
      split_ifs
      ring
    · intro t _ ht
      rw [Finset.mem_range, not_lt] at ht
      have hpt : ¬ p * t ≤ s := by
        rw [not_le]
        have hlt := (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_of_succ_le ht)
        nlinarith
      split_ifs
      ring
  rw [h1, h2]

end BoundedDigitCounts

/-! ### Rowland's universal $2 \times 2$ and $k \times k$ digit matrices -/

section RowlandMatrices

/-- Rowland's $2 \times 2$ base-$p$ digit matrix
$$M_p(d) = \begin{pmatrix} d + 1 & p - d - 1 \\ d X & (p - d) X \end{pmatrix}$$
over $\mathbb{Z}[X]$. -/
@[expose]
noncomputable def rowlandMatrix2 (p d : ℕ) : Matrix (Fin 2) (Fin 2) (Polynomial ℤ) :=
  Matrix.of fun i j : Fin 2 ↦
    match i, j with
    | 0, 0 => ((d + 1 : ℕ) : Polynomial ℤ)
    | 0, 1 => ((p - d - 1 : ℕ) : Polynomial ℤ)
    | 1, 0 => ((d : ℕ) : Polynomial ℤ) * Polynomial.X
    | 1, 1 => ((p - d : ℕ) : Polynomial ℤ) * Polynomial.X

/-- Definitional unfolding of `PaperLib.NumberTheory.StrongDivisibility.rowlandMatrix2`. -/
theorem rowlandMatrix2_def (p d : ℕ) :
    rowlandMatrix2 p d =
      Matrix.of fun i j : Fin 2 ↦
        match i, j with
        | 0, 0 => ((d + 1 : ℕ) : Polynomial ℤ)
        | 0, 1 => ((p - d - 1 : ℕ) : Polynomial ℤ)
        | 1, 0 => ((d : ℕ) : Polynomial ℤ) * Polynomial.X
        | 1, 1 => ((p - d : ℕ) : Polynomial ℤ) * Polynomial.X :=
  rfl

/-- Rowland's $k \times k$ base-$p$ digit matrix $M_{p,k}(d)$ over $\mathbb{Z}[X]$, whose
$(i, j)$-entry is `0` when $p j + d < i$ and otherwise
$\#\{r \in \{0, \dots, p-1\}^k \mid \sum_a r_a = p j + d - i\} \cdot X^i$. -/
@[expose]
noncomputable def rowlandMatrix (p k d : ℕ) : Matrix (Fin k) (Fin k) (Polynomial ℤ) :=
  Matrix.of fun i j : Fin k ↦
    if p * (j : ℕ) + d < (i : ℕ) then 0
    else ((boundedDigitTupleCount p k (p * (j : ℕ) + d - (i : ℕ)) : ℕ) : Polynomial ℤ) *
      Polynomial.X ^ (i : ℕ)

/-- Definitional unfolding of `PaperLib.NumberTheory.StrongDivisibility.rowlandMatrix`. -/
theorem rowlandMatrix_def (p k d : ℕ) :
    rowlandMatrix p k d =
      Matrix.of fun i j : Fin k ↦
        if p * (j : ℕ) + d < (i : ℕ) then 0
        else ((boundedDigitTupleCount p k (p * (j : ℕ) + d - (i : ℕ)) : ℕ) : Polynomial ℤ) *
          Polynomial.X ^ (i : ℕ) :=
  rfl

/-- When `p * j + d < i`, the `(i, j)`-entry of `rowlandMatrix p k d` is `0`. -/
theorem rowlandMatrix_apply_of_lt {p k d : ℕ} {i j : Fin k} (h : p * (j : ℕ) + d < (i : ℕ)) :
    rowlandMatrix p k d i j = 0 := by
  simp [rowlandMatrix, h]

/-- When `i ≤ p * j + d`, the `(i, j)`-entry of `rowlandMatrix p k d` is
`(boundedDigitTupleCount p k (p * j + d - i)) * X ^ i`. -/
theorem rowlandMatrix_apply_of_le {p k d : ℕ} {i j : Fin k} (h : (i : ℕ) ≤ p * (j : ℕ) + d) :
    rowlandMatrix p k d i j =
      ((boundedDigitTupleCount p k (p * (j : ℕ) + d - (i : ℕ)) : ℕ) : Polynomial ℤ) *
        Polynomial.X ^ (i : ℕ) := by
  simp [rowlandMatrix, not_lt.mpr h]

/-- Helper evaluating `boundedDigitTupleCount p 2 s` for `s < p`. -/
private lemma boundedDigitTupleCount_two_of_lt {p s : ℕ} (hs : s < p) :
    boundedDigitTupleCount p 2 s = s + 1 := by
  rw [boundedDigitTupleCount_def, ← Finset.card_range (s + 1)]
  refine Finset.card_bij (fun (r : Fin 2 → Fin p) _ ↦ (r 0 : ℕ)) ?_ ?_ ?_
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.sum_univ_two] at hr
    exact Finset.mem_range.mpr (by omega)
  · intro r₁ hr₁ r₂ hr₂ h0
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.sum_univ_two] at hr₁ hr₂
    ext i
    fin_cases i
    · exact h0
    · dsimp; omega
  · intro a ha
    have has : a ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    refine ⟨![⟨a, by omega⟩, ⟨s - a, by omega⟩], ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.sum_univ_two]
    dsimp
    omega

/-- Helper evaluating `boundedDigitTupleCount p 2 s` for `p - 1 ≤ s` and `s ≤ 2 * (p - 1)`. -/
private lemma boundedDigitTupleCount_two_of_ge {p s : ℕ} (hp : 1 ≤ p) (hs₁ : p - 1 ≤ s)
    (hs₂ : s ≤ 2 * (p - 1)) :
    boundedDigitTupleCount p 2 s = 2 * p - 1 - s := by
  have hp_sub : p - 1 + 1 = p := Nat.sub_add_cancel hp
  rw [boundedDigitTupleCount_def, ← Finset.card_range (2 * p - 1 - s)]
  refine Finset.card_bij (fun (r : Fin 2 → Fin p) _ ↦ p - 1 - (r 0 : ℕ)) ?_ ?_ ?_
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.sum_univ_two] at hr
    have : (r 0 : ℕ) < p := (r 0).isLt
    have : (r 1 : ℕ) < p := (r 1).isLt
    exact Finset.mem_range.mpr (by omega)
  · intro r₁ hr₁ r₂ hr₂ h0
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.sum_univ_two] at hr₁ hr₂
    have : (r₁ 0 : ℕ) < p := (r₁ 0).isLt
    have : (r₂ 0 : ℕ) < p := (r₂ 0).isLt
    ext i
    fin_cases i
    · dsimp at h0 ⊢; omega
    · dsimp at h0 ⊢; omega
  · intro a ha
    have has : a < 2 * p - 1 - s := Finset.mem_range.mp ha
    refine ⟨![⟨p - 1 - a, by omega⟩, ⟨s - (p - 1 - a), by omega⟩], ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.sum_univ_two]
      dsimp
      omega
    · dsimp
      omega

/-- For `d < p`, Rowland's $k = 2$ matrix `rowlandMatrix p 2 d` coincides with
`rowlandMatrix2 p d`. -/
theorem rowlandMatrix_two_eq_rowlandMatrix2 {p d : ℕ} (hd : d < p) :
    rowlandMatrix p 2 d = rowlandMatrix2 p d := by
  have hp : 1 ≤ p := by omega
  have hp_sub : p - 1 + 1 = p := Nat.sub_add_cancel hp
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j
  · rw [rowlandMatrix_apply_of_le (by simp)]
    simp [rowlandMatrix2, boundedDigitTupleCount_two_of_lt hd]
  · rw [rowlandMatrix_apply_of_le (by simp)]
    have hcnt : boundedDigitTupleCount p 2 (p + d) = p - d - 1 := by
      rcases Nat.eq_or_lt_of_le (Nat.le_sub_one_of_lt hd) with rfl | hd_lt
      · have hgt : 2 * (p - 1) < p + (p - 1) := by omega
        rw [boundedDigitTupleCount_eq_zero_of_gt hgt]
        omega
      · have hs₂ : p + d ≤ 2 * (p - 1) := by
          have := two_mul (p - 1)
          omega
        have hs₁ : p - 1 ≤ p + d := by
          have := Nat.sub_le p 1
          omega
        rw [boundedDigitTupleCount_two_of_ge hp hs₁ hs₂]
        omega
    simp [rowlandMatrix2, hcnt]
  · rcases Nat.eq_zero_or_pos d with rfl | hd0
    · rw [rowlandMatrix_apply_of_lt (by simp)]
      simp [rowlandMatrix2]
    · rw [rowlandMatrix_apply_of_le (by simp; omega)]
      have hcnt : boundedDigitTupleCount p 2 (d - 1) = d := by
        rw [boundedDigitTupleCount_two_of_lt (by omega)]
        omega
      simp [rowlandMatrix2, hcnt]
  · rw [rowlandMatrix_apply_of_le (by simp; omega)]
    have hcnt : boundedDigitTupleCount p 2 (p + d - 1) = p - d := by
      have hs₂ : p + d - 1 ≤ 2 * (p - 1) := by
        have := two_mul (p - 1)
        omega
      have hs₁ : p - 1 ≤ p + d - 1 := by
        have := Nat.sub_le p 1
        omega
      rw [boundedDigitTupleCount_two_of_ge hp hs₁ hs₂]
      omega
    simp [rowlandMatrix2, hcnt]

/-- For `1 ≤ p` and `1 ≤ k`, the first standard basis vector `Pi.single ⟨0, hk⟩ 1` is fixed by
`rowlandMatrix p k 0`. -/
theorem rowlandMatrix_zero_mulVec_single {p k : ℕ} (hp : 1 ≤ p) (hk : 1 ≤ k) :
    (rowlandMatrix p k 0).mulVec (Pi.single ⟨0, hk⟩ 1) = Pi.single ⟨0, hk⟩ 1 := by
  funext i
  by_cases hi : i = ⟨0, hk⟩
  · subst hi
    simp [Matrix.mulVec_single, rowlandMatrix_apply_of_le, Pi.single_eq_same, hp]
  · have hi0 : 0 < (i : ℕ) := by
      rcases i with ⟨iv, hiv⟩
      dsimp
      have hiv0 : iv ≠ 0 := fun h ↦ hi (Fin.ext h)
      omega
    simp [Matrix.mulVec_single, rowlandMatrix_apply_of_lt, hi0, Pi.single_eq_of_ne hi]

/-- `![1, 0]` is fixed by `rowlandMatrix2 p 0`. -/
theorem rowlandMatrix2_zero_mulVec_one_zero (p : ℕ) :
    (rowlandMatrix2 p 0).mulVec ![1, 0] = ![1, 0] := by
  funext i
  fin_cases i <;> simp [rowlandMatrix2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

end RowlandMatrices

/-! ### Digit-list matrix products and padded base-$p$ products -/

section DigitMatrixProd

variable {R : Type*} [Semiring R] {k : ℕ}

/-- The product `M(d_0) * M(d_1) * ... * M(d_l)` along the little-endian base-$p$ digits
`Nat.digits p n = [d_0, d_1, ..., d_l]` of `n`. -/
@[expose]
def digitMatrixProd (M : ℕ → Matrix (Fin k) (Fin k) R) (p n : ℕ) : Matrix (Fin k) (Fin k) R :=
  ((Nat.digits p n).map M).prod

/-- Definitional unfolding of `PaperLib.NumberTheory.StrongDivisibility.digitMatrixProd`. -/
theorem digitMatrixProd_def (M : ℕ → Matrix (Fin k) (Fin k) R) (p n : ℕ) :
    digitMatrixProd M p n = ((Nat.digits p n).map M).prod :=
  rfl

/-- For `n = 0`, `digitMatrixProd M p 0 = 1`. -/
@[simp]
theorem digitMatrixProd_zero (M : ℕ → Matrix (Fin k) (Fin k) R) (p : ℕ) :
    digitMatrixProd M p 0 = 1 := by
  simp [digitMatrixProd]

/-- Base-$p$ digit recurrence for `digitMatrixProd`: when `1 < p`, `d < p`, and `¬(n = 0 ∧ d = 0)`,
`digitMatrixProd M p (p * n + d) = M d * digitMatrixProd M p n`. -/
theorem digitMatrixProd_mul_add (M : ℕ → Matrix (Fin k) (Fin k) R) {p n d : ℕ}
    (hp : 1 < p) (hd : d < p) (hnd : ¬(n = 0 ∧ d = 0)) :
    digitMatrixProd M p (p * n + d) = M d * digitMatrixProd M p n := by
  have hdn : d ≠ 0 ∨ n ≠ 0 := by
    by_cases hd0 : d = 0
    · exact Or.inr fun hn0 ↦ hnd ⟨hn0, hd0⟩
    · exact Or.inl hd0
  rw [digitMatrixProd_def, add_comm (p * n) d, Nat.digits_add p hp d n hd hdn, List.map_cons,
    List.prod_cons, digitMatrixProd_def]

/-- Fixed-length `e`-digit matrix product `M(i_0) * ... * M(i_{e-1})` for `i < p ^ e`, obtained by
padding the little-endian base-$p$ expansion of `i` with trailing zeros to length `e`. -/
@[expose]
def digitMatrixProdPadded (M : ℕ → Matrix (Fin k) (Fin k) R) (p : ℕ) :
    ℕ → ℕ → Matrix (Fin k) (Fin k) R
  | 0, _ => 1
  | e + 1, i => M (i % p) * digitMatrixProdPadded M p e (i / p)

/-- At `e = 0`, `digitMatrixProdPadded M p 0 i = 1`. -/
@[simp]
theorem digitMatrixProdPadded_zero (M : ℕ → Matrix (Fin k) (Fin k) R) (p i : ℕ) :
    digitMatrixProdPadded M p 0 i = 1 :=
  rfl

/-- Recursive step of `digitMatrixProdPadded`. -/
@[simp]
theorem digitMatrixProdPadded_succ (M : ℕ → Matrix (Fin k) (Fin k) R) (p e i : ℕ) :
    digitMatrixProdPadded M p (e + 1) i = M (i % p) * digitMatrixProdPadded M p e (i / p) :=
  rfl

/-- If `M 0 *ᵥ w = w`, then `digitMatrixProdPadded M p e 0 *ᵥ w = w` for every `e : ℕ`. -/
private lemma digitMatrixProdPadded_zero_mulVec (M : ℕ → Matrix (Fin k) (Fin k) R) (p : ℕ)
    {w : Fin k → R} (hw : M 0 *ᵥ w = w) (e : ℕ) :
    (digitMatrixProdPadded M p e 0).mulVec w = w := by
  induction e with
  | zero => simp
  | succ e ih =>
    simp only [digitMatrixProdPadded_succ, Nat.zero_mod, Nat.zero_div, ← Matrix.mulVec_mulVec,
      ih, hw]

/-- Decomposition of `(digitMatrixProd M p (p ^ e * n + i)).mulVec w` for `i < p ^ e` whenever
`M 0 *ᵥ w = w`. -/
theorem digitMatrixProd_pow_mul_add (M : ℕ → Matrix (Fin k) (Fin k) R) {p e n i : ℕ}
    (hp : 1 < p) (hi : i < p ^ e) {w : Fin k → R} (hw : M 0 *ᵥ w = w) :
    (digitMatrixProd M p (p ^ e * n + i)).mulVec w =
      (digitMatrixProdPadded M p e i * digitMatrixProd M p n).mulVec w := by
  induction e generalizing n i with
  | zero =>
    have hi0 : i = 0 := Nat.lt_one_iff.mp hi
    subst hi0
    simp
  | succ e ih =>
    have hp0 : 0 < p := by omega
    have hdecomp : p ^ (e + 1) * n + i = p * (p ^ e * n + i / p) + i % p := by
      have hdiv := Nat.div_add_mod i p
      calc
        p ^ (e + 1) * n + i = (p * p ^ e) * n + (p * (i / p) + i % p) := by
          rw [pow_succ', hdiv]
        _ = p * (p ^ e * n + i / p) + i % p := by ring
    have hidiv : i / p < p ^ e := by
      rw [pow_succ'] at hi
      exact (Nat.div_lt_iff_lt_mul hp0).mpr (by simpa [mul_comm] using hi)
    have himod : i % p < p := Nat.mod_lt i hp0
    by_cases hzero : p ^ e * n + i / p = 0 ∧ i % p = 0
    · obtain ⟨h1, h2⟩ := hzero
      have hpn0 : p ^ e * n = 0 := Nat.eq_zero_of_add_eq_zero_right h1
      have hidiv0 : i / p = 0 := Nat.eq_zero_of_add_eq_zero_left h1
      have hn0 : n = 0 := (mul_eq_zero.mp hpn0).resolve_left (pow_ne_zero e hp0.ne')
      have hi0 : i = 0 := by
        have hdiv := Nat.div_add_mod i p
        rw [hidiv0, h2, mul_zero, zero_add] at hdiv
        exact hdiv.symm
      subst hn0 hi0
      simp only [mul_zero, add_zero, digitMatrixProd_zero, Matrix.one_mulVec,
        digitMatrixProdPadded_succ, Nat.zero_mod, Nat.zero_div, ← Matrix.mulVec_mulVec,
        digitMatrixProdPadded_zero_mulVec M p hw, hw]
    · rw [hdecomp, digitMatrixProd_mul_add M hp himod hzero, ← Matrix.mulVec_mulVec,
        ih hidiv, Matrix.mulVec_mulVec, digitMatrixProdPadded_succ, Matrix.mul_assoc]

end DigitMatrixProd

/-! ### Rowland's multinomial and binomial matrix product theorems -/

section MatrixProductIdentities

/-- Digit-sum additivity `((Nat.digits p (p * q + r)).sum = (Nat.digits p q).sum + r)` for
`1 < p` and `r < p`. -/
private lemma digits_sum_mul_add {p q r : ℕ} (hp : 1 < p) (hr : r < p) :
    (Nat.digits p (p * q + r)).sum = (Nat.digits p q).sum + r := by
  by_cases hqr : r ≠ 0 ∨ q ≠ 0
  · rw [add_comm (p * q) r, Nat.digits_add p hp r q hr hqr, List.sum_cons, add_comm]
  · push Not at hqr
    obtain ⟨rfl, rfl⟩ := hqr
    simp

/-- Additivity of prime `multiplicity` over a `Finset` product of positive natural numbers. -/
private lemma multiplicity_prod_eq_sum {p : ℕ} [Fact p.Prime] {ι : Type*} (s : Finset ι)
    (f : ι → ℕ) (hf : ∀ a ∈ s, f a ≠ 0) :
    multiplicity p (∏ a ∈ s, f a) = ∑ a ∈ s, multiplicity p (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa : f a ≠ 0 := hf a (Finset.mem_insert_self a s)
    have hfs : ∏ b ∈ s, f b ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)
    rw [Finset.prod_insert ha, Nat.multiplicity_mul hfa hfs, Finset.sum_insert ha,
      ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)]

/-- Valuation identity relating the multinomial factor at `p * n + d` for
`m a = p * q a + r a` with the multinomial factor at `n` for `q a`, proved via Legendre's
digit-sum formula. -/
private lemma valuation_step_eq {p k d n lam i : ℕ} [hp : Fact p.Prime] (hd : d < p)
    (q r : Fin k → ℕ) (hr : ∀ a, r a < p) (hsum_q : ∑ a, q a = n - i)
    (hsum_r : ∑ a, r a = p * i + d - lam) (hi : i ≤ n) (hlam_pi : lam ≤ p * i + d)
    (hlam_pn : lam ≤ p * n + d) :
    lam + padicValNat p ((p * n + d).factorial / ∏ a, (p * q a + r a).factorial) =
      lam + i + padicValNat p (n.factorial / ∏ a, (q a).factorial) := by
  have hp1 : 1 < p := hp.out.one_lt
  have hsub_pos : 0 < p - 1 := by omega
  have hsum_m : ∑ a : Fin k, (p * q a + r a) = p * n + d - lam := by
    calc
      ∑ a : Fin k, (p * q a + r a)
        = p * ∑ a : Fin k, q a + ∑ a : Fin k, r a := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ = p * (n - i) + (p * i + d - lam) := by rw [hsum_q, hsum_r]
      _ = p * n + d - lam := by
          zify [hi, hlam_pi, hlam_pn]
          ring
  have hdvd_m : (∏ a : Fin k, (p * q a + r a).factorial) ∣ (p * n + d).factorial := by
    refine dvd_trans ?_ (Nat.factorial_dvd_factorial (Nat.sub_le (p * n + d) lam))
    rw [← hsum_m]
    exact Nat.prod_factorial_dvd_factorial_sum Finset.univ (fun a ↦ p * q a + r a)
  have hdvd_q : (∏ a : Fin k, (q a).factorial) ∣ n.factorial := by
    refine dvd_trans ?_ (Nat.factorial_dvd_factorial (Nat.sub_le n i))
    rw [← hsum_q]
    exact Nat.prod_factorial_dvd_factorial_sum Finset.univ q
  have hval_m : (p - 1) * padicValNat p ((p * n + d).factorial /
      ∏ a, (p * q a + r a).factorial) =
      (p - 1) * padicValNat p (p * n + d).factorial -
        ∑ a : Fin k, (p - 1) * padicValNat p (p * q a + r a).factorial := by
    rw [Nat.padicValNat_def, Nat.multiplicity_div_of_dvd hdvd_m, Nat.mul_sub_left_distrib,
      multiplicity_prod_eq_sum _ _ (fun _ _ ↦ Nat.factorial_ne_zero _), Finset.mul_sum]
    simp [Nat.padicValNat_def]
  have hval_q : (p - 1) * padicValNat p (n.factorial / ∏ a, (q a).factorial) =
      (p - 1) * padicValNat p n.factorial -
        ∑ a : Fin k, (p - 1) * padicValNat p (q a).factorial := by
    rw [Nat.padicValNat_def, Nat.multiplicity_div_of_dvd hdvd_q, Nat.mul_sub_left_distrib,
      multiplicity_prod_eq_sum _ _ (fun _ _ ↦ Nat.factorial_ne_zero _), Finset.mul_sum]
    simp [Nat.padicValNat_def]
  have hleg_pn : (p - 1) * padicValNat p (p * n + d).factorial =
      p * n + d - ((Nat.digits p n).sum + d) := by
    rw [Nat.padicValNat_def, hp.out.sub_one_mul_multiplicity_factorial,
      digits_sum_mul_add hp1 hd]
  have hleg_n : (p - 1) * padicValNat p n.factorial = n - (Nat.digits p n).sum := by
    rw [Nat.padicValNat_def, hp.out.sub_one_mul_multiplicity_factorial]
  have hleg_m : ∑ a : Fin k, (p - 1) * padicValNat p (p * q a + r a).factorial =
      ∑ a : Fin k, (p * q a + r a - ((Nat.digits p (q a)).sum + r a)) := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Nat.padicValNat_def, hp.out.sub_one_mul_multiplicity_factorial,
      digits_sum_mul_add hp1 (hr a)]
  have hleg_q : ∑ a : Fin k, (p - 1) * padicValNat p (q a).factorial =
      ∑ a : Fin k, (q a - (Nat.digits p (q a)).sum) := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Nat.padicValNat_def, hp.out.sub_one_mul_multiplicity_factorial]
  have hle_m : ∀ a : Fin k, (Nat.digits p (q a)).sum + r a ≤ p * q a + r a := fun a ↦ by
    have := Nat.digit_sum_le p (q a)
    nlinarith
  have hle_q : ∀ a : Fin k, (Nat.digits p (q a)).sum ≤ q a := fun a ↦
    Nat.digit_sum_le p (q a)
  have hle_sum_m : ∑ a : Fin k, ((Nat.digits p (q a)).sum + r a) ≤
      ∑ a : Fin k, (p * q a + r a) :=
    Finset.sum_le_sum fun a _ ↦ hle_m a
  have hle_sum_q : ∑ a : Fin k, (Nat.digits p (q a)).sum ≤ ∑ a : Fin k, q a :=
    Finset.sum_le_sum fun a _ ↦ hle_q a
  have hle_pn : (Nat.digits p n).sum + d ≤ p * n + d := by
    have := Nat.digit_sum_le p n
    nlinarith
  have hle_n : (Nat.digits p n).sum ≤ n := Nat.digit_sum_le p n
  have hsum_split_m : ∑ a : Fin k, ((Nat.digits p (q a)).sum + r a) =
      (∑ a : Fin k, (Nat.digits p (q a)).sum) + (p * i + d - lam) := by
    rw [Finset.sum_add_distrib, hsum_r]
  refine Nat.eq_of_mul_eq_mul_left hsub_pos ?_
  calc
    (p - 1) * (lam + padicValNat p ((p * n + d).factorial /
        ∏ a, (p * q a + r a).factorial))
      = (p - 1) * lam +
          ((p * n + d - ((Nat.digits p n).sum + d)) -
            ∑ a : Fin k, (p * q a + r a - ((Nat.digits p (q a)).sum + r a))) := by
        rw [Nat.mul_add, hval_m, hleg_pn, hleg_m]
    _ = (p - 1) * (lam + i) +
          ((n - (Nat.digits p n).sum) -
            ∑ a : Fin k, (q a - (Nat.digits p (q a)).sum)) := by
        have hsum_term : ∑ a : Fin k, (p * q a + r a - ((Nat.digits p (q a)).sum + r a)) =
            (p - 1) * (n - i) + ∑ a : Fin k, (q a - (Nat.digits p (q a)).sum) := by
          calc
            ∑ a : Fin k, (p * q a + r a - ((Nat.digits p (q a)).sum + r a))
              = ∑ a : Fin k, ((p - 1) * q a + (q a - (Nat.digits p (q a)).sum)) := by
                refine Finset.sum_congr rfl fun a _ ↦ ?_
                have hqa := hle_q a
                have hpq : p * q a = (p - 1) * q a + q a := by
                  cases p with
                  | zero => omega
                  | succ p' => simp [Nat.succ_mul, add_comm]
                omega
            _ = (p - 1) * ∑ a : Fin k, q a + ∑ a : Fin k, (q a - (Nat.digits p (q a)).sum) := by
                rw [Finset.sum_add_distrib, Finset.mul_sum]
            _ = (p - 1) * (n - i) + ∑ a : Fin k, (q a - (Nat.digits p (q a)).sum) := by
                rw [hsum_q]
        have hpn_eq : p * n = (p - 1) * n + n := by
          cases p with
          | zero => omega
          | succ p' => simp [Nat.succ_mul, add_comm]
        have hmul1 : (p - 1) * n = (p - 1) * i + (p - 1) * (n - i) := by
          rw [← Nat.mul_add, Nat.add_sub_of_le hi]
        have hle_outer : ∑ a : Fin k, (p * q a + r a - ((Nat.digits p (q a)).sum + r a)) ≤
            p * n + d - ((Nat.digits p n).sum + d) := by
          rw [← hleg_m, ← hleg_pn, ← Finset.mul_sum]
          refine Nat.mul_le_mul_left (p - 1) ?_
          simp only [Nat.padicValNat_def,
            ← multiplicity_prod_eq_sum _ _ (fun _ _ ↦ Nat.factorial_ne_zero _)]
          rcases hdvd_m with ⟨c, hc⟩
          have hc0 : c ≠ 0 := by
            rintro rfl
            simp only [mul_zero] at hc
            exact Nat.factorial_ne_zero _ hc
          rw [hc, Nat.multiplicity_mul
            (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Nat.factorial_ne_zero _) hc0]
          exact Nat.le_add_right _ _
        rw [hsum_term, hpn_eq] at hle_outer
        rw [hsum_term, hpn_eq]
        simp only [Nat.add_sub_add_right] at hle_outer ⊢
        rw [Nat.sub_sub ((p - 1) * n + n) (Nat.digits p n).sum]
        have hle_inner :
            ∑ a : Fin k, (q a - (Nat.digits p (q a)).sum) ≤ n - (Nat.digits p n).sum := by
          rw [← hleg_q, ← hleg_n, ← Finset.mul_sum]
          refine Nat.mul_le_mul_left (p - 1) ?_
          simp only [Nat.padicValNat_def,
            ← multiplicity_prod_eq_sum _ _ (fun _ _ ↦ Nat.factorial_ne_zero _)]
          rcases hdvd_q with ⟨c, hc⟩
          have hc0 : c ≠ 0 := by
            rintro rfl
            simp only [mul_zero] at hc
            exact Nat.factorial_ne_zero _ hc
          rw [hc, Nat.multiplicity_mul
            (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Nat.factorial_ne_zero _) hc0]
          exact Nat.le_add_right _ _
        have hle_outer' :=
          Nat.add_le_of_le_sub (by omega : (Nat.digits p n).sum ≤ (p - 1) * n + n) hle_outer
        rw [hmul1] at hle_outer' ⊢
        have hmul2' : (p - 1) * (lam + i) = (p - 1) * lam + (p - 1) * i := Nat.mul_add _ _ _
        rw [hmul2']
        have h1 : (p - 1) * (n - i) + ∑ a : Fin k, (q a - (Nat.digits p (q a)).sum) +
            (Nat.digits p n).sum ≤ (p - 1) * i + (p - 1) * (n - i) + n := hle_outer'
        have h2 : ∑ a : Fin k, (q a - (Nat.digits p (q a)).sum) + (Nat.digits p n).sum ≤ n :=
          Nat.add_le_of_le_sub hle_n hle_inner
        revert h1 h2
        generalize (p - 1) * lam = A; generalize (p - 1) * i = B
        generalize (p - 1) * (n - i) = C; generalize (Nat.digits p n).sum = D
        generalize ∑ a : Fin k, (q a - (Nat.digits p (q a)).sum) = E
        intro h1 h2
        omega
    _ = (p - 1) * (lam + i + padicValNat p (n.factorial / ∏ a, (q a).factorial)) := by
        symm
        rw [Nat.mul_add, hval_q, hleg_n, hleg_q]

/-- One-step base-$p$ matrix-vector identity for Rowland's $k \times k$ matrix: for prime `p`
and `d < p`, `rowlandMatrix p k d` maps `(T_{p,k,i}(n, X))_{i < k}` to
`(T_{p,k,lam}(p * n + d, X))_{lam < k}`. -/
theorem rowlandMatrix_mulVec_supplemental {p k d n : ℕ} [hp : Fact p.Prime] (hd : d < p) :
    (rowlandMatrix p k d).mulVec (fun i : Fin k ↦ supplementalMultinomialPoly p k i.1 n) =
      fun lam : Fin k ↦ supplementalMultinomialPoly p k lam.1 (p * n + d) := by
  funext lam
  rw [Matrix.mulVec, dotProduct]
  by_cases hlam : p * n + d < lam.1
  · rw [supplementalMultinomialPoly_of_lt hlam]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hi : n < i.1
    · rw [supplementalMultinomialPoly_of_lt hi, mul_zero]
    · have hpi : p * i.1 + d < lam.1 := by nlinarith
      rw [rowlandMatrix_apply_of_lt hpi, zero_mul]
  · push Not at hlam
    rw [supplementalMultinomialPoly_eq_sum hlam]
    let validI : Finset (Fin k) :=
      Finset.univ.filter fun i : Fin k ↦ i.1 ≤ n ∧ lam.1 ≤ p * i.1 + d
    let digitSet (i : Fin k) : Finset (Fin k → Fin p) :=
      Finset.univ.filter fun r : Fin k → Fin p ↦ ∑ a, (r a : ℕ) = p * i.1 + d - lam.1
    have hLHS : (∑ i : Fin k, rowlandMatrix p k d lam i *
          supplementalMultinomialPoly p k i.1 n) =
        ∑ i ∈ validI,
          ∑ _r ∈ digitSet i,
            ∑ q ∈ Finset.finAntidiagonal k (n - i.1),
              Polynomial.monomial
                (lam.1 + i.1 + padicValNat p (n.factorial / ∏ a, (q a).factorial)) (1 : ℤ) := by
      rw [← Finset.sum_subset
        (Finset.filter_subset (fun i : Fin k ↦ i.1 ≤ n ∧ lam.1 ≤ p * i.1 + d) Finset.univ)]
      · refine Finset.sum_congr rfl fun i hi ↦ ?_
        obtain ⟨_, hin, hlami⟩ := Finset.mem_filter.mp hi
        rw [rowlandMatrix_apply_of_le hlami, supplementalMultinomialPoly_eq_sum hin,
          boundedDigitTupleCount_def]
        calc
          ((#(digitSet i) : ℕ) : Polynomial ℤ) * Polynomial.X ^ lam.1 *
              (∑ q ∈ Finset.finAntidiagonal k (n - i.1),
                Polynomial.monomial
                  (i.1 + padicValNat p (n.factorial / ∏ a, (q a).factorial)) (1 : ℤ))
            = (∑ _r ∈ digitSet i, (1 : Polynomial ℤ)) *
                (Polynomial.X ^ lam.1 *
                  ∑ q ∈ Finset.finAntidiagonal k (n - i.1),
                    Polynomial.monomial
                      (i.1 + padicValNat p (n.factorial / ∏ a, (q a).factorial)) (1 : ℤ)) := by
              simp [mul_assoc]
          _ = ∑ _r ∈ digitSet i,
                (Polynomial.X ^ lam.1 *
                  ∑ q ∈ Finset.finAntidiagonal k (n - i.1),
                    Polynomial.monomial
                      (i.1 + padicValNat p (n.factorial / ∏ a, (q a).factorial)) (1 : ℤ)) := by
              rw [Finset.sum_mul, one_mul]
          _ = ∑ _r ∈ digitSet i,
                ∑ q ∈ Finset.finAntidiagonal k (n - i.1),
                  Polynomial.monomial
                    (lam.1 + i.1 + padicValNat p (n.factorial / ∏ a, (q a).factorial)) (1 : ℤ) := by
              refine Finset.sum_congr rfl fun _r _ ↦ ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun q _ ↦ ?_
              rw [Polynomial.X_pow_mul_monomial]
              congr 1
              exact congrArg _ (by omega)
      · intro i _ hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_le] at hi
        rcases hi with hni | hlami
        · rw [supplementalMultinomialPoly_of_lt hni, mul_zero]
        · rw [rowlandMatrix_apply_of_lt hlami, zero_mul]
    rw [hLHS]
    let fiber (i : Fin k) := digitSet i ×ˢ Finset.finAntidiagonal k (n - i.1)
    have hsigma : (∑ i ∈ validI,
          ∑ _r ∈ digitSet i,
            ∑ q ∈ Finset.finAntidiagonal k (n - i.1),
              Polynomial.monomial
                (lam.1 + i.1 + padicValNat p (n.factorial / ∏ a, (q a).factorial)) (1 : ℤ)) =
        ∑ x ∈ validI.sigma fiber,
          Polynomial.monomial
            (lam.1 + x.1.1 + padicValNat p (n.factorial / ∏ a, (x.2.2 a).factorial)) (1 : ℤ) := by
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_product]
    refine hsigma.trans (Finset.sum_bij
      (fun x _ a ↦ p * x.2.2 a + (x.2.1 a : ℕ)) ?_ ?_ ?_ ?_)
    · intro x hx
      obtain ⟨hi_mem, hpair⟩ := Finset.mem_sigma.mp hx
      obtain ⟨_, hin, hlami⟩ := Finset.mem_filter.mp hi_mem
      obtain ⟨hr_mem, hq_mem⟩ := Finset.mem_product.mp hpair
      have hr : ∑ a : Fin k, (x.2.1 a : ℕ) = p * x.1.1 + d - lam.1 :=
        (Finset.mem_filter.mp hr_mem).2
      have hq : ∑ a : Fin k, x.2.2 a = n - x.1.1 :=
        Finset.mem_finAntidiagonal.mp hq_mem
      rw [Finset.mem_finAntidiagonal]
      calc
        ∑ a : Fin k, (p * x.2.2 a + (x.2.1 a : ℕ))
          = p * ∑ a : Fin k, x.2.2 a + ∑ a : Fin k, (x.2.1 a : ℕ) := by
            rw [Finset.sum_add_distrib, Finset.mul_sum]
        _ = p * (n - x.1.1) + (p * x.1.1 + d - lam.1) := by rw [hq, hr]
        _ = p * n + d - lam.1 := by
            zify [hin, hlami, hlam]
            ring
    · intro x₁ hx₁ x₂ hx₂ heq
      obtain ⟨_, hq₁_mem⟩ := Finset.mem_product.mp (Finset.mem_sigma.mp hx₁).2
      obtain ⟨_, hq₂_mem⟩ := Finset.mem_product.mp (Finset.mem_sigma.mp hx₂).2
      have hq_eq : x₁.2.2 = x₂.2.2 := by
        ext a
        have ha := congrFun heq a
        have hr1 : (x₁.2.1 a : ℕ) < p := (x₁.2.1 a).isLt
        have hr2 : (x₂.2.1 a : ℕ) < p := (x₂.2.1 a).isLt
        rcases lt_trichotomy (x₁.2.2 a) (x₂.2.2 a) with hlt | heq' | hgt
        · have : p * (x₁.2.2 a + 1) ≤ p * x₂.2.2 a := Nat.mul_le_mul_left p hlt
          nlinarith
        · exact heq'
        · have : p * (x₂.2.2 a + 1) ≤ p * x₁.2.2 a := Nat.mul_le_mul_left p hgt
          nlinarith
      have hr_eq : x₁.2.1 = x₂.2.1 := by
        ext a
        have ha := congrFun heq a
        have hqa := congrFun hq_eq a
        rw [hqa] at ha
        omega
      have hi_eq : x₁.1 = x₂.1 := by
        have hin₁ : x₁.1.1 ≤ n := (Finset.mem_filter.mp (Finset.mem_sigma.mp hx₁).1).2.1
        have hin₂ : x₂.1.1 ≤ n := (Finset.mem_filter.mp (Finset.mem_sigma.mp hx₂).1).2.1
        have hs1 := Finset.mem_finAntidiagonal.mp hq₁_mem
        have hs2 := Finset.mem_finAntidiagonal.mp hq₂_mem
        rw [hq_eq] at hs1
        apply Fin.ext
        omega
      rcases x₁ with ⟨i₁, r₁, q₁⟩
      rcases x₂ with ⟨i₂, r₂, q₂⟩
      dsimp at hi_eq hr_eq hq_eq
      subst hi_eq hr_eq hq_eq
      rfl
    · intro m hm
      rw [Finset.mem_finAntidiagonal] at hm
      have hp_pos : 0 < p := hp.out.pos
      let q : Fin k → ℕ := fun a ↦ m a / p
      let r : Fin k → Fin p := fun a ↦ ⟨m a % p, Nat.mod_lt (m a) hp_pos⟩
      have hdecomp : ∑ a : Fin k, m a = p * ∑ a : Fin k, q a + ∑ a : Fin k, (r a : ℕ) := by
        calc
          ∑ a : Fin k, m a = ∑ a : Fin k, (p * q a + (r a : ℕ)) := by
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            exact (Nat.div_add_mod (m a) p).symm
          _ = p * ∑ a : Fin k, q a + ∑ a : Fin k, (r a : ℕ) := by
            rw [Finset.sum_add_distrib, Finset.mul_sum]
      have hq_le_n : ∑ a : Fin k, q a ≤ n := by
        have hmul : p * ∑ a : Fin k, q a < p * (n + 1) := by
          calc
            p * ∑ a : Fin k, q a ≤ ∑ a : Fin k, m a := by omega
            _ = p * n + d - lam.1 := hm
            _ < p * (n + 1) := by
              have hmul_succ : p * (n + 1) = p * n + p := by rw [Nat.mul_add, mul_one]
              omega
        exact Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_left hmul)
      let i0 : ℕ := n - ∑ a : Fin k, q a
      have hr_le : ∑ a : Fin k, (r a : ℕ) ≤ k * (p - 1) := by
        calc
          ∑ a : Fin k, (r a : ℕ) ≤ ∑ _a : Fin k, (p - 1) :=
            Finset.sum_le_sum fun a _ ↦ Nat.le_sub_one_of_lt (r a).isLt
          _ = k * (p - 1) := by simp
      have hpi0_add : p * i0 + d = lam.1 + ∑ a : Fin k, (r a : ℕ) := by
        have hpi0_eq : p * i0 = p * n - p * ∑ a : Fin k, q a := Nat.mul_sub_left_distrib _ _ _
        have hpn_ge : p * ∑ a : Fin k, q a ≤ p * n := Nat.mul_le_mul_left p hq_le_n
        omega
      have hi0_lt : i0 < k := by
        have : lam.1 + 1 ≤ k := lam.isLt
        have hmul : p * i0 < p * k := by
          calc
            p * i0 ≤ p * i0 + d := Nat.le_add_right _ _
            _ = lam.1 + ∑ a : Fin k, (r a : ℕ) := hpi0_add
            _ ≤ lam.1 + k * (p - 1) := Nat.add_le_add_left hr_le _
            _ < k + k * (p - 1) := by omega
            _ = k * p := by
              have hp_sub : p - 1 + 1 = p := Nat.sub_add_cancel hp.out.one_lt.le
              calc
                k + k * (p - 1) = k * (1 + (p - 1)) := by ring
                _ = k * p := by rw [add_comm 1 (p - 1), hp_sub]
            _ = p * k := mul_comm k p
        exact Nat.lt_of_mul_lt_mul_left hmul
      let i : Fin k := ⟨i0, hi0_lt⟩
      refine ⟨⟨i, (r, q)⟩, ?_, ?_⟩
      · refine Finset.mem_sigma.mpr ⟨?_, Finset.mem_product.mpr ⟨?_, ?_⟩⟩
        · simp only [validI, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨Nat.sub_le _ _, ?_⟩
          change lam.1 ≤ p * i0 + d
          omega
        · simp only [digitSet, Finset.mem_filter, Finset.mem_univ, true_and]
          change ∑ a : Fin k, (r a : ℕ) = p * i0 + d - lam.1
          omega
        · rw [Finset.mem_finAntidiagonal]
          change ∑ a : Fin k, q a = n - (n - ∑ a : Fin k, q a)
          omega
      · ext a
        exact Nat.div_add_mod (m a) p
    · intro x hx
      obtain ⟨hi_mem, hpair⟩ := Finset.mem_sigma.mp hx
      obtain ⟨_, hin, hlami⟩ := Finset.mem_filter.mp hi_mem
      obtain ⟨hr_mem, hq_mem⟩ := Finset.mem_product.mp hpair
      have hr : ∑ a : Fin k, (x.2.1 a : ℕ) = p * x.1.1 + d - lam.1 :=
        (Finset.mem_filter.mp hr_mem).2
      have hq : ∑ a : Fin k, x.2.2 a = n - x.1.1 :=
        Finset.mem_finAntidiagonal.mp hq_mem
      congr 2
      exact (valuation_step_eq hd x.2.2 (fun a ↦ (x.2.1 a : ℕ)) (fun a ↦ (x.2.1 a).isLt)
        hq hr hin hlami hlam).symm

/-- **Rowland's $k \times k$ multinomial matrix product theorem**: for a prime $p$, $k \ge 1$,
and $n \ge 0$, applying the digit-list product `digitMatrixProd (rowlandMatrix p k) p n` to the
first standard basis vector $e_0$ produces the vector of supplemental multinomial generating
polynomials $(T_{p,k,\lambda}(n, X))_{0 \le \lambda < k}$. -/
theorem digitMatrixProd_rowlandMatrix_mulVec_single {p k n : ℕ} [hp : Fact p.Prime] (hk : 1 ≤ k) :
    (digitMatrixProd (rowlandMatrix p k) p n).mulVec (Pi.single ⟨0, hk⟩ 1) =
      fun lam : Fin k ↦ supplementalMultinomialPoly p k lam.1 n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · rw [digitMatrixProd_zero, Matrix.one_mulVec]
      funext lam
      by_cases hlam : lam = ⟨0, hk⟩
      · subst hlam
        simp
      · have hlam0 : 0 < lam.1 := by
          rcases lam with ⟨lv, hlv⟩
          dsimp
          have hlv0 : lv ≠ 0 := fun h ↦ hlam (Fin.ext h)
          omega
        rw [Pi.single_eq_of_ne hlam, supplementalMultinomialPoly_zero_of_pos hlam0]
    · have hp1 : 1 < p := hp.out.one_lt
      have hp0 : 0 < p := hp.out.pos
      have hdiv_lt : n / p < n := Nat.div_lt_self hn0 hp1
      have hmod_lt : n % p < p := Nat.mod_lt n hp0
      have hnd : ¬(n / p = 0 ∧ n % p = 0) := by
        rintro ⟨h1, h2⟩
        have hdiv := Nat.div_add_mod n p
        nlinarith
      have hn_eq : n = p * (n / p) + n % p := (Nat.div_add_mod n p).symm
      rw [hn_eq, digitMatrixProd_mul_add (rowlandMatrix p k) hp1 hmod_lt hnd,
        ← Matrix.mulVec_mulVec, ih (n / p) hdiv_lt, rowlandMatrix_mulVec_supplemental hmod_lt]

/-- **Rowland's multinomial identity**: for a prime $p$, $k \ge 1$, and $n \ge 0$,
$$T_{p,k}(n, X) = e_0^T M_{p,k}(n_0) \cdots M_{p,k}(n_\ell) e_0.$$ -/
theorem multinomialValPoly_eq_matrixProd {p k n : ℕ} [Fact p.Prime] (hk : 1 ≤ k) :
    multinomialValPoly p k n =
      (Pi.single ⟨0, hk⟩ 1) ⬝ᵥ
        (digitMatrixProd (rowlandMatrix p k) p n).mulVec (Pi.single ⟨0, hk⟩ 1) := by
  rw [digitMatrixProd_rowlandMatrix_mulVec_single hk, single_dotProduct, one_mul,
    supplementalMultinomialPoly_zero_index]

/-- Specialization of Rowland's matrix product theorem to $k = 2$ and `rowlandMatrix2`:
$$M_p(n_0) \cdots M_p(n_\ell) \begin{bmatrix} 1 \\ 0 \end{bmatrix} =
\begin{bmatrix} T_p(n, X) \\ T_{p,2,1}(n, X) \end{bmatrix}.$$ -/
theorem digitMatrixProd_rowlandMatrix2_mulVec_one_zero {p n : ℕ} [hp : Fact p.Prime] :
    (digitMatrixProd (rowlandMatrix2 p) p n).mulVec ![1, 0] =
      ![binomialValPoly p n, supplementalMultinomialPoly p 2 1 n] := by
  have heq_mat : digitMatrixProd (rowlandMatrix2 p) p n =
      digitMatrixProd (rowlandMatrix p 2) p n := by
    rw [digitMatrixProd_def, digitMatrixProd_def]
    congr 1
    refine List.map_congr_left fun d hd ↦ ?_
    exact (rowlandMatrix_two_eq_rowlandMatrix2 (Nat.digits_lt_base hp.out.one_lt hd)).symm
  have he0 : (![1, 0] : Fin 2 → Polynomial ℤ) = Pi.single ⟨0, by decide⟩ 1 := by
    funext i; fin_cases i <;> rfl
  rw [heq_mat, he0, digitMatrixProd_rowlandMatrix_mulVec_single (by decide)]
  funext i
  fin_cases i
  · simp [multinomialValPoly_two_eq_binomialValPoly]
  · simp

/-- **Rowland's $2 \times 2$ binomial valuation generating polynomial identity**:
$$T_p(n, X) = \begin{bmatrix} 1 & 0 \end{bmatrix} M_p(n_0) \cdots M_p(n_\ell)
\begin{bmatrix} 1 \\ 0 \end{bmatrix}.$$ -/
theorem binomialValPoly_eq_matrixProd {p n : ℕ} [Fact p.Prime] :
    binomialValPoly p n =
      ![1, 0] ⬝ᵥ (digitMatrixProd (rowlandMatrix2 p) p n).mulVec ![1, 0] := by
  rw [digitMatrixProd_rowlandMatrix2_mulVec_one_zero]
  simp [dotProduct, Fin.sum_univ_two]

end MatrixProductIdentities

/-! ### $p$-regularity of digit-matrix product sequences and concrete witnesses -/

section RegularityAndWitnesses

/-- For any commutative Noetherian ring `R`, `2 ≤ p`, sequence of `k × k` matrices `M`, and
vectors `v, w : Fin k → R` with `M 0 *ᵥ w = w`, the sequence
`n ↦ v ⬝ᵥ (digitMatrixProd M p n).mulVec w` is `(R, p)`-regular. -/
theorem isKRegular_dotProduct_digitMatrixProd {R : Type*} [CommRing R] [IsNoetherianRing R]
    {k p : ℕ} (hp : 2 ≤ p) (M : ℕ → Matrix (Fin k) (Fin k) R) (v w : Fin k → R)
    (hw : M 0 *ᵥ w = w) :
    IsKRegular R p (fun n ↦ v ⬝ᵥ (digitMatrixProd M p n).mulVec w) := by
  let L : (Fin k → R) →ₗ[R] (ℕ → R) :=
    { toFun := fun u n ↦ u ⬝ᵥ (digitMatrixProd M p n).mulVec w
      map_add' := fun u₁ u₂ ↦ by
        funext n
        simp [dotProduct, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c u ↦ by
        funext n
        simp [dotProduct, smul_eq_mul, mul_assoc, Finset.mul_sum] }
  rw [isKRegular_iff_exists_submodule_fg]
  refine ⟨(⊤ : Submodule R (Fin k → R)).map L,
    Submodule.FG.map L Module.Finite.fg_top,
    Submodule.mem_map_of_mem trivial, ?_⟩
  rintro b hb d hd
  obtain ⟨u, -, rfl⟩ := Submodule.mem_map.mp hb
  refine Submodule.mem_map.mpr ⟨Matrix.vecMul u (M d), trivial, ?_⟩
  funext n
  dsimp [L]
  by_cases hnd : n = 0 ∧ d = 0
  · obtain ⟨rfl, rfl⟩ := hnd
    rw [mul_zero, add_zero, digitMatrixProd_zero, Matrix.one_mulVec,
      ← Matrix.dotProduct_mulVec, hw]
  · rw [digitMatrixProd_mul_add M (by omega) hd hnd, ← Matrix.mulVec_mulVec,
      ← Matrix.dotProduct_mulVec]

/-- For every prime `p`, `1 ≤ k`, and `lam : Fin k`, the supplemental multinomial valuation
generating sequence `n ↦ T_{p,k,lam}(n, X)` is `(ℤ[X], p)`-regular. -/
theorem isKRegular_supplementalMultinomialPoly {p k : ℕ} [hp : Fact p.Prime] (hk : 1 ≤ k)
    (lam : Fin k) :
    IsKRegular (Polynomial ℤ) p (supplementalMultinomialPoly p k lam.1) := by
  have hfun : supplementalMultinomialPoly p k lam.1 =
      fun n ↦ (Pi.single lam 1) ⬝ᵥ
        (digitMatrixProd (rowlandMatrix p k) p n).mulVec (Pi.single ⟨0, hk⟩ 1) := by
    funext n
    rw [digitMatrixProd_rowlandMatrix_mulVec_single hk, single_dotProduct, one_mul]
  rw [hfun]
  exact isKRegular_dotProduct_digitMatrixProd hp.out.two_le (rowlandMatrix p k)
    (Pi.single lam 1) (Pi.single ⟨0, hk⟩ 1)
    (rowlandMatrix_zero_mulVec_single hp.out.one_lt.le hk)

/-- For every prime `p` and `1 ≤ k`, the multinomial valuation generating sequence
`n ↦ T_{p,k}(n, X)` is `(ℤ[X], p)`-regular. -/
theorem isKRegular_multinomialValPoly {p k : ℕ} [Fact p.Prime] (hk : 1 ≤ k) :
    IsKRegular (Polynomial ℤ) p (multinomialValPoly p k) := by
  have hfun : multinomialValPoly p k = supplementalMultinomialPoly p k (⟨0, hk⟩ : Fin k).1 := by
    funext n
    exact (supplementalMultinomialPoly_zero_index p k n).symm
  rw [hfun]
  exact isKRegular_supplementalMultinomialPoly hk ⟨0, hk⟩

/-- For every prime `p`, the binomial valuation generating sequence `n ↦ T_p(n, X)` is
`(ℤ[X], p)`-regular. -/
theorem isKRegular_binomialValPoly {p : ℕ} [Fact p.Prime] :
    IsKRegular (Polynomial ℤ) p (binomialValPoly p) := by
  have hfun : binomialValPoly p = multinomialValPoly p 2 := by
    funext n
    exact (multinomialValPoly_two_eq_binomialValPoly p n).symm
  rw [hfun]
  exact isKRegular_multinomialValPoly (by decide)

/-- Concrete witness: $T_2(1, X) = 2$. -/
theorem binomialValPoly_two_one : binomialValPoly 2 1 = 2 := by
  rw [binomialValPoly_def, Finset.sum_range_succ, Finset.sum_range_one]
  norm_num [Nat.padicValNat_def]

/-- Concrete witness: $T_2(3, X) = 4$. -/
theorem binomialValPoly_two_three : binomialValPoly 2 3 = 4 := by
  have h23 : multiplicity 2 3 = 0 := multiplicity_eq_zero_of_not_dvd (by decide)
  rw [binomialValPoly_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  simp only [Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_self,
    show Nat.choose 3 2 = 3 by decide, Nat.padicValNat_def, h23, Polynomial.monomial_zero_left]
  norm_num

/-- Concrete witness: $M_2(1) = \begin{pmatrix} 2 & 0 \\ X & X \end{pmatrix}$. -/
theorem rowlandMatrix2_two_one :
    rowlandMatrix2 2 1 =
      Matrix.of fun i j : Fin 2 ↦
        match i, j with
        | 0, 0 => (2 : Polynomial ℤ)
        | 0, 1 => 0
        | 1, 0 => Polynomial.X
        | 1, 1 => Polynomial.X := by
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp [rowlandMatrix2]

end RegularityAndWitnesses

end PaperLib.NumberTheory.StrongDivisibility
