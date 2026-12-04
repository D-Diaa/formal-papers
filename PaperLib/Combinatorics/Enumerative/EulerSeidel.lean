module

public import PaperLib.Combinatorics.Enumerative.BinomialTransform.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Data.Matrix.Basic
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.RingTheory.PowerSeries.Substitution
public import Mathlib.RingTheory.PowerSeries.WellKnown

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# The Euler–Seidel Matrix and Seidel's Generating Function Formula

Given a sequence $a : \mathbb{N} \to R$ in an additive commutative monoid $R$, the *Euler–Seidel
array* $(a_n^k)_{n, k \ge 0}$ is defined recursively by setting the initial row $a_n^0 = a_n$ and
iterating adjacent sums $a_n^{k+1} = a_n^k + a_{n+1}^k$ (D. Dumont, *Matrices d'Euler--Seidel*,
Sémin. Lothar. Comb. 5 (1981), B05c; L. Comtet, *Advanced Combinatorics*, Reidel (1974); P. Barry
and A. Hennessy, *J. Integer Seq.* 13 (2010), 10.8.2).

Over a commutative ring $R$, the initial row $(a_n^0)_{n \ge 0}$ and the initial column
$(a_0^n)_{n \ge 0}$ are mutually inverse under `PaperLib.Combinatorics.binomialTransform` and
`PaperLib.Combinatorics.invBinomialTransform`, and every entry $a_n^k$ admits both a forward
binomial expansion in the initial row and Dumont's alternating binomial expansion in the initial
column. Passing to generating functions yields Euler's formal and real-analytic ordinary generating
function transformations and Seidel's formal and real-analytic exponential generating function
formulas.

## Main declarations

- **Core recurrence and matrix (`Combinatorics`)**:
  `Combinatorics.eulerSeidel`, `Combinatorics.eulerSeidel_def`, `Combinatorics.eulerSeidel_zero`,
  `Combinatorics.eulerSeidel_succ`, `Combinatorics.eulerSeidelMatrix`,
  `Combinatorics.eulerSeidelMatrix_def`, `Combinatorics.eulerSeidelMatrix_apply`.
- **Linearity, naturality, and shift identities (`Combinatorics`)**:
  `Combinatorics.eulerSeidel_zero_seq`, `Combinatorics.eulerSeidel_add`,
  `Combinatorics.eulerSeidel_smul`, `Combinatorics.map_eulerSeidel`,
  `Combinatorics.eulerSeidel_shift`, `Combinatorics.eulerSeidel_add_right`,
  `Combinatorics.eulerSeidel_neg`, `Combinatorics.eulerSeidel_sub`.
- **Binomial identities and Dumont inversion (`Combinatorics`)**:
  `Combinatorics.eulerSeidel_eq_sum_choose`, `Combinatorics.eulerSeidel_zero_left`,
  `Combinatorics.eulerSeidel_zero_left_eq_binomialTransform`,
  `Combinatorics.eulerSeidel_zero_right_eq_invBinomialTransform`,
  `Combinatorics.eulerSeidel_zero_right_eq_sum`,
  `Combinatorics.eulerSeidel_eq_alternating_sum_choose`,
  `Combinatorics.eulerSeidel_const`, `Combinatorics.eulerSeidel_pow`.
- **Formal generating functions (`PowerSeries`)**:
  `PowerSeries.eulerSeidel_ogf`, `PowerSeries.eulerSeidel_egf`.
- **Convergent real generating functions (`Real`)**:
  `Real.hasSum_eulerSeidel_egf`, `Real.tsum_eulerSeidel_egf`,
  `Real.hasSum_eulerSeidel_ogf`, `Real.tsum_eulerSeidel_ogf`,
  `Real.hasSum_eulerSeidel_ogf_of_bounded`.
- **Non-vacuity and sharpness witnesses**:
  `Combinatorics.exists_eulerSeidel_witness`, `Real.exists_eulerSeidel_ogf_guard_witness`.
-/

public section

open scoped PowerSeries

namespace Combinatorics

open PaperLib.Combinatorics

/-! ### 1. Core Euler–Seidel recurrence, matrix, and linearity -/

section AddCommMonoid

variable {R : Type*} [AddCommMonoid R]

/-- The Euler–Seidel array $a_n^k$ associated with an initial sequence $a : \mathbb{N} \to R$,
defined recursively on the row index $k$ by $a_n^0 = a_n$ and $a_n^{k+1} = a_n^k + a_{n+1}^k$. -/
def eulerSeidel (a : ℕ → R) : ℕ → ℕ → R
  | n, 0 => a n
  | n, k + 1 => eulerSeidel a n k + eulerSeidel a (n + 1) k

/-- Structural unfolding equation for `Combinatorics.eulerSeidel`. -/
theorem eulerSeidel_def (a : ℕ → R) (n k : ℕ) :
    eulerSeidel a n k =
      match k with
      | 0 => a n
      | k + 1 => eulerSeidel a n k + eulerSeidel a (n + 1) k := by
  cases k <;> rfl

@[simp, grind =]
theorem eulerSeidel_zero (a : ℕ → R) (n : ℕ) :
    eulerSeidel a n 0 = a n := by
  rw [eulerSeidel_def]

@[simp, grind =]
theorem eulerSeidel_succ (a : ℕ → R) (n k : ℕ) :
    eulerSeidel a n (k + 1) = eulerSeidel a n k + eulerSeidel a (n + 1) k := by
  rw [eulerSeidel_def]

/-- The infinite Euler–Seidel matrix `Matrix ℕ ℕ R` whose row-`k`, column-`n` entry is
`eulerSeidel a n k`. -/
def eulerSeidelMatrix (a : ℕ → R) : Matrix ℕ ℕ R :=
  fun k n ↦ eulerSeidel a n k

/-- Definitional equation for `Combinatorics.eulerSeidelMatrix`. -/
theorem eulerSeidelMatrix_def (a : ℕ → R) :
    eulerSeidelMatrix a = fun k n ↦ eulerSeidel a n k := by
  unfold eulerSeidelMatrix
  rfl

@[simp, grind =]
theorem eulerSeidelMatrix_apply (a : ℕ → R) (k n : ℕ) :
    eulerSeidelMatrix a k n = eulerSeidel a n k := by
  rw [eulerSeidelMatrix_def]

/-- The Euler–Seidel array of the zero sequence vanishes identically. -/
@[simp]
theorem eulerSeidel_zero_seq (n k : ℕ) :
    eulerSeidel (0 : ℕ → R) n k = 0 := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp [ih]

/-- Additivity of `eulerSeidel` in the initial sequence. -/
@[simp]
theorem eulerSeidel_add (a b : ℕ → R) (n k : ℕ) :
    eulerSeidel (a + b) n k = eulerSeidel a n k + eulerSeidel b n k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    simp only [eulerSeidel_succ, ih]
    exact add_add_add_comm _ _ _ _

/-- Compatibility of `eulerSeidel` with distributive scalar multiplication. -/
@[simp]
theorem eulerSeidel_smul {M : Type*} [Monoid M] [DistribMulAction M R]
    (c : M) (a : ℕ → R) (n k : ℕ) :
    eulerSeidel (c • a) n k = c • eulerSeidel a n k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp [ih, smul_add]

/-- Naturality of `eulerSeidel` under any additive monoid homomorphism (including ring and algebra
homomorphisms). -/
theorem map_eulerSeidel {S F : Type*} [AddCommMonoid S] [FunLike F R S]
    [AddMonoidHomClass F R S] (f : F) (a : ℕ → R) (n k : ℕ) :
    f (eulerSeidel a n k) = eulerSeidel (f ∘ a) n k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp [ih, map_add]

/-- Horizontal index-shift invariance of the Euler–Seidel array: shifting the column index $n$ by
$m$ coincides with shifting the input sequence by $m$. -/
theorem eulerSeidel_shift (a : ℕ → R) (m n k : ℕ) :
    eulerSeidel a (n + m) k = eulerSeidel (fun i ↦ a (i + m)) n k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    simp only [eulerSeidel_succ, ← ih, Nat.add_right_comm n 1 m]

/-- Vertical cocycle law of the Euler–Seidel array: advancing $k + l$ rows coincides with
advancing $l$ rows starting from row $k$. -/
theorem eulerSeidel_add_right (a : ℕ → R) (n k l : ℕ) :
    eulerSeidel a n (k + l) = eulerSeidel (fun m ↦ eulerSeidel a m k) n l := by
  induction l generalizing n with
  | zero => rfl
  | succ l ih => simp [← Nat.add_assoc, ih]

end AddCommMonoid

section AddCommGroup

variable {R : Type*} [AddCommGroup R]

/-- Compatibility of `eulerSeidel` with negation of the initial sequence. -/
@[simp]
theorem eulerSeidel_neg (a : ℕ → R) (n k : ℕ) :
    eulerSeidel (-a) n k = -eulerSeidel a n k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    simp only [eulerSeidel_succ, ih, neg_add_rev, add_comm]

/-- Compatibility of `eulerSeidel` with subtraction of initial sequences. -/
@[simp]
theorem eulerSeidel_sub (a b : ℕ → R) (n k : ℕ) :
    eulerSeidel (a - b) n k = eulerSeidel a n k - eulerSeidel b n k := by
  rw [sub_eq_add_neg, eulerSeidel_add, eulerSeidel_neg, ← sub_eq_add_neg]

end AddCommGroup

/-! ### 2. Binomial expansions and Dumont inversion -/

section Semiring

variable {R : Type*} [Semiring R]

/-- Explicit binomial expansion of every Euler–Seidel entry in terms of the initial row:
$a_n^k = \sum_{j=0}^{k} \binom{k}{j} a_{n+j}$. -/
theorem eulerSeidel_eq_sum_choose (a : ℕ → R) (n k : ℕ) :
    eulerSeidel a n k = ∑ j ∈ Finset.range (k + 1), (k.choose j : R) * a (n + j) := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [eulerSeidel_succ, ih n, ih (n + 1), Finset.sum_range_succ' _ k,
      Finset.sum_range_succ _ k, Finset.sum_range_succ' _ (k + 1), Finset.sum_range_succ]
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.add_zero, Nat.choose_self]
    have hmid :
        ∑ j ∈ Finset.range k, (k.choose (j + 1) : R) * a (n + (j + 1)) +
            ∑ j ∈ Finset.range k, (k.choose j : R) * a (n + 1 + j) =
          ∑ j ∈ Finset.range k, ((k + 1).choose (j + 1) : R) * a (n + (j + 1)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Nat.choose_succ_succ, Nat.cast_add, add_mul, Nat.add_assoc n 1 j, Nat.add_comm 1 j,
        ← Nat.add_assoc n j 1, add_comm ((k.choose j : R) * _)]
    rw [show a (n + 1 + k) = a (n + (k + 1)) by rw [Nat.add_assoc, Nat.add_comm 1 k]]
    calc
      (∑ j ∈ Finset.range k, (k.choose (j + 1) : R) * a (n + (j + 1)) + a n) +
          (∑ j ∈ Finset.range k, (k.choose j : R) * a (n + 1 + j) + a (n + (k + 1)))
        = (∑ j ∈ Finset.range k, (k.choose (j + 1) : R) * a (n + (j + 1)) +
            ∑ j ∈ Finset.range k, (k.choose j : R) * a (n + 1 + j)) +
            a (n + (k + 1)) + a n := by
          ac_rfl
      _ = ∑ j ∈ Finset.range k, ((k + 1).choose (j + 1) : R) * a (n + (j + 1)) +
            a (n + (k + 1)) + a n := by
          rw [hmid]

/-- Binomial expression for the initial column $a_0^n$ in terms of the initial row $a_k^0$:
$a_0^n = \sum_{k=0}^{n} \binom{n}{k} a_k^0$. -/
theorem eulerSeidel_zero_left (a : ℕ → R) (n : ℕ) :
    eulerSeidel a 0 n = ∑ k ∈ Finset.range (n + 1), (n.choose k : R) * eulerSeidel a k 0 := by
  simpa using eulerSeidel_eq_sum_choose a 0 n

/-- Closed form of the Euler–Seidel array for a constant sequence $a_i = c$:
$a_n^k = 2^k c$. -/
theorem eulerSeidel_const (c : R) (n k : ℕ) :
    eulerSeidel (fun _ ↦ c) n k = (2 : R) ^ k * c := by
  rw [eulerSeidel_eq_sum_choose, ← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose,
    Nat.cast_pow, Nat.cast_ofNat]

end Semiring

section CommRing

variable {R : Type*} [CommRing R]

/-- The initial column `eulerSeidel a 0` is the binomial transform of the initial sequence `a`. -/
theorem eulerSeidel_zero_left_eq_binomialTransform (a : ℕ → R) (n : ℕ) :
    eulerSeidel a 0 n = binomialTransform a n := by
  rw [eulerSeidel_eq_sum_choose, binomialTransform_apply]
  simp

/-- The initial row `eulerSeidel a · 0` is recovered from the initial column `eulerSeidel a 0` via
`PaperLib.Combinatorics.invBinomialTransform`. -/
theorem eulerSeidel_zero_right_eq_invBinomialTransform (a : ℕ → R) (n : ℕ) :
    eulerSeidel a n 0 = invBinomialTransform (eulerSeidel a 0) n := by
  have hcol : eulerSeidel a 0 = binomialTransform a :=
    funext (eulerSeidel_zero_left_eq_binomialTransform a)
  rw [hcol, invBinomialTransform_binomialTransform, eulerSeidel_zero]

/-- Alternating binomial inversion recovering the initial row $a_n^0$ from the initial column
$a_0^k$: $a_n^0 = \sum_{k=0}^{n} \binom{n}{k} (-1)^{n-k} a_0^k$. -/
theorem eulerSeidel_zero_right_eq_sum (a : ℕ → R) (n : ℕ) :
    eulerSeidel a n 0 =
      ∑ k ∈ Finset.range (n + 1), (n.choose k : R) * (-1 : R) ^ (n - k) * eulerSeidel a 0 k := by
  rw [eulerSeidel_zero_right_eq_invBinomialTransform, invBinomialTransform_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Dumont's general alternating binomial formula expressing an arbitrary entry $a_n^k$ in terms
of the initial column: $a_n^k = \sum_{j=0}^{n} \binom{n}{j} (-1)^{n-j} a_0^{k+j}$. -/
theorem eulerSeidel_eq_alternating_sum_choose (a : ℕ → R) (n k : ℕ) :
    eulerSeidel a n k =
      ∑ j ∈ Finset.range (n + 1),
        (n.choose j : R) * (-1 : R) ^ (n - j) * eulerSeidel a 0 (k + j) := by
  let b : ℕ → R := fun m ↦ eulerSeidel a m k
  simpa [b, eulerSeidel_add_right] using eulerSeidel_zero_right_eq_sum b n

/-- Closed form of the Euler–Seidel array for a geometric sequence $a_i = x^i$:
$a_n^k = x^n (x + 1)^k$. -/
theorem eulerSeidel_pow (x : R) (n k : ℕ) :
    eulerSeidel (fun i ↦ x ^ i) n k = x ^ n * (x + 1) ^ k := by
  rw [eulerSeidel_eq_sum_choose, add_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [pow_add]
  ring

/-- Concrete non-vacuity witness confirming distinct nontrivial evaluations of `eulerSeidel`,
`eulerSeidelMatrix`, and Dumont inversion on non-constant sequences over `ℤ`. -/
theorem exists_eulerSeidel_witness :
    eulerSeidel (fun n : ℕ ↦ (n : ℤ) + 1) 0 3 = 20 ∧
      eulerSeidel (fun n : ℕ ↦ (n : ℤ) ^ 2) 1 2 = 18 ∧
      eulerSeidelMatrix (fun _ : ℕ ↦ (1 : ℤ)) 4 2 = 16 := by
  decide

end CommRing

end Combinatorics

/-! ### 3. Formal power series identities (Euler OGF and Seidel EGF) -/

namespace PowerSeries

private lemma invOneSubPow_one_mul_pow {R : Type*} [CommRing R] (d : ℕ) :
    (invOneSubPow R 1).val * (invOneSubPow R 1).val ^ d = (invOneSubPow R (d + 1)).val := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ, ← mul_assoc, ih, ← Units.val_mul, ← invOneSubPow_add]

/-- **Euler's formal ordinary generating function transformation** for the Euler–Seidel array:
$$\sum_{n=0}^{\infty} a_0^n X^n = \frac{1}{1 - X} A\!\left(\frac{X}{1 - X}\right), \qquad
A(X) = \sum_{n=0}^{\infty} a_n X^n.$$ -/
theorem eulerSeidel_ogf {R : Type*} [CommRing R] (a : ℕ → R) :
    PowerSeries.mk (Combinatorics.eulerSeidel a 0) =
      (PowerSeries.invOneSubPow R 1).val *
        (PowerSeries.mk a).subst (PowerSeries.X * (PowerSeries.invOneSubPow R 1).val) := by
  let b : R⟦X⟧ := X * (invOneSubPow R 1).val
  have hb : HasSubst b := HasSubst.of_constantCoeff_zero' (by simp [b])
  ext n
  let P : R⟦X⟧ := ∑ d ∈ Finset.range (n + 1), C (a d) * X ^ d
  have htrunc : ∀ m ≤ n, coeff m ((PowerSeries.mk a).subst b) = coeff m (P.subst b) := by
    intro m hmn
    rw [← sub_eq_zero, ← map_sub, ← subst_sub hb, coeff_subst' hb]
    refine finsum_eq_zero_of_forall_eq_zero fun d ↦ ?_
    by_cases hdn : d ≤ n
    · have hcoeffP : coeff d P = a d := by
        simp only [P, map_sum, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq, Finset.mem_range, Nat.lt_succ_iff, hdn, ↓reduceIte]
      simp [hcoeffP]
    · have hmd : ¬ d ≤ m := by omega
      have hbpow : coeff m (b ^ d) = 0 := by
        rw [show b ^ d = X ^ d * (invOneSubPow R 1).val ^ d from mul_pow _ _ _,
          coeff_X_pow_mul', ite_eq_right hmd]
      simp [hbpow]
  have hmul : coeff n ((invOneSubPow R 1).val * (PowerSeries.mk a).subst b) =
      coeff n ((invOneSubPow R 1).val * P.subst b) := by
    simp only [coeff_mul]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [htrunc p.2 (Finset.HasAntidiagonal.antidiagonal.snd_le hp)]
  rw [hmul]
  have hP : (invOneSubPow R 1).val * P.subst b =
      ∑ d ∈ Finset.range (n + 1), C (a d) * (X ^ d * (invOneSubPow R (d + 1)).val) := by
    rw [← coe_substAlgHom hb]
    simp only [P, map_sum, map_mul, map_pow, substAlgHom_X, C_eq_algebraMap, AlgHom.commutes,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [show b ^ d = X ^ d * (invOneSubPow R 1).val ^ d from mul_pow _ _ _,
      ← invOneSubPow_one_mul_pow d]
    ring
  rw [hP, coeff_mk, Combinatorics.eulerSeidel_eq_sum_choose, map_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hdn : d ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
  rw [coeff_C_mul, coeff_X_pow_mul', ite_eq_left hdn, invOneSubPow_val_succ_eq_mk_add_choose,
    coeff_mk, Nat.add_sub_of_le hdn, Nat.zero_add, mul_comm]

/-- **Seidel's formal exponential generating function formula** for the Euler–Seidel array over
any $\mathbb{Q}$-algebra $R$:
$$\sum_{n=0}^{\infty} a_0^n \frac{X^n}{n!} =
  \exp(X) \sum_{n=0}^{\infty} a_n^0 \frac{X^n}{n!}.$$ -/
theorem eulerSeidel_egf {R : Type*} [CommRing R] [Algebra ℚ R] (a : ℕ → R) :
    (PowerSeries.mk fun n ↦
        algebraMap ℚ R (n.factorial : ℚ)⁻¹ * Combinatorics.eulerSeidel a 0 n) =
      PowerSeries.exp R *
        (PowerSeries.mk fun n ↦
          algebraMap ℚ R (n.factorial : ℚ)⁻¹ * Combinatorics.eulerSeidel a n 0) := by
  ext n
  rw [coeff_mk, Combinatorics.eulerSeidel_zero_left, Finset.mul_sum, coeff_mul,
    ← Finset.Nat.sum_antidiagonal_swap, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [coeff_exp, coeff_mk]
  dsimp only [Prod.swap]
  rw [← mul_assoc, ← mul_assoc]
  congr 1
  rw [show (n.choose k : R) = algebraMap ℚ R (n.choose k : ℚ) by simp, ← map_mul, ← map_mul]
  congr 1
  have hchoose : (n.choose k : ℚ) * (k.factorial : ℚ) * ((n - k).factorial : ℚ) =
      (n.factorial : ℚ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
  have hnf : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hkf : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hnkf : ((n - k).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
  field_simp [hnf, hkf, hnkf]
  linear_combination hchoose

end PowerSeries

/-! ### 4. Convergent real generating functions and sharpness -/

namespace Real

private lemma hasSum_choose_add_mul_pow_aux (d : ℕ) {x : ℝ} (hx : |x| < 1) :
    HasSum (fun m : ℕ ↦ ((m + d).choose m : ℝ) * x ^ m) ((1 - x)⁻¹ ^ (d + 1)) := by
  have hmem : x ∈ Metric.eball (0 : ℝ) ‖(1 : ℝ)‖ₑ := by
    rw [Metric.mem_eball, edist_zero_right, eNorm_one, Real.eNorm_eq_ofReal_abs,
      ← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff zero_lt_one]
    exact hx
  refine ((Real.one_div_sub_pow_hasFPowerSeriesOnBall_zero d one_ne_zero).hasSum_sub
    hmem).congr_fun (fun m ↦ by
      simp [FormalMultilinearSeries.coeff_ofScalars, Nat.add_comm d m,
        Nat.choose_symm_add, mul_comm]) |>.trans_eq (by simp [one_div, inv_pow])

private lemma hasSum_choose_mul_pow_col (c : ℝ) (k : ℕ) {x : ℝ} (hx : |x| < 1) :
    HasSum (fun n : ℕ ↦ (n.choose k : ℝ) * c * x ^ n)
      ((1 - x)⁻¹ * (c * (x / (1 - x)) ^ k)) := by
  have hm := (hasSum_choose_add_mul_pow_aux k hx).mul_left (c * x ^ k)
  have hshift : HasSum (fun m : ℕ ↦ ((m + k).choose k : ℝ) * c * x ^ (m + k))
      ((1 - x)⁻¹ * (c * (x / (1 - x)) ^ k)) := by
    refine hm.congr_fun (fun m ↦ ?_) |>.trans_eq (congrArg nhds ?_)
    · rw [Nat.choose_symm_add, pow_add]
      ring
    · rw [pow_succ', div_eq_mul_inv, mul_pow]
      ring
  have hinit : ∑ s ∈ Finset.range k, (s.choose k : ℝ) * c * x ^ s = 0 :=
    Finset.sum_eq_zero fun s hs ↦ by
      simp [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hs)]
  rw [← sub_zero ((1 - x)⁻¹ * (c * (x / (1 - x)) ^ k)), ← hinit] at hshift
  exact (hasSum_nat_add_iff' k).mp hshift

/-- **Convergent real Seidel exponential generating function formula**: whenever
$\sum_{n=0}^{\infty} |a_n t^n / n!| < \infty$, the exponential generating series of the initial
column $(a_0^n)_{n \ge 0}$ converges to $\mathrm{e}^t \sum_{n=0}^{\infty} a_n t^n / n!$. -/
theorem hasSum_eulerSeidel_egf (a : ℕ → ℝ) (t : ℝ)
    (ha : Summable fun n : ℕ ↦ ‖a n * (t ^ n / (n.factorial : ℝ))‖) :
    HasSum (fun n : ℕ ↦ Combinatorics.eulerSeidel a 0 n * (t ^ n / (n.factorial : ℝ)))
      (Real.exp t * ∑' n : ℕ, a n * (t ^ n / (n.factorial : ℝ))) := by
  let f : ℕ → ℝ := fun m ↦ t ^ m / (m.factorial : ℝ)
  let g : ℕ → ℝ := fun k ↦ a k * (t ^ k / (k.factorial : ℝ))
  have hf_hasSum : HasSum f (Real.exp t) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp t
  have hf_norm : Summable fun m : ℕ ↦ ‖f m‖ := by
    have habs : HasSum (fun m : ℕ ↦ |t| ^ m / (m.factorial : ℝ)) (Real.exp |t|) := by
      rw [Real.exp_eq_exp_ℝ]
      exact NormedSpace.expSeries_div_hasSum_exp |t|
    refine habs.summable.congr fun m ↦ ?_
    simp [f, Real.norm_eq_abs]
  have hcauchy := hasSum_sum_range_mul_of_summable_norm (f := g) (g := f) ha hf_norm
  rw [hf_hasSum.tsum_eq, mul_comm] at hcauchy
  refine hcauchy.congr_fun fun n ↦ ?_
  rw [Combinatorics.eulerSeidel_eq_sum_choose, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  dsimp only [f, g]
  have hchoose : (n.choose k : ℝ) * (k.factorial : ℝ) * ((n - k).factorial : ℝ) =
      (n.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
  have hpow : t ^ k * t ^ (n - k) = t ^ n := by
    rw [← pow_add, Nat.add_sub_of_le hkn]
  have hnf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hnkf : ((n - k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
  simp only [Nat.zero_add]
  field_simp [hnf, hkf, hnkf]
  linear_combination a k * t ^ n * hchoose -
    a k * (n.factorial : ℝ) * hpow

/-- `tsum` form of `Real.hasSum_eulerSeidel_egf`. -/
theorem tsum_eulerSeidel_egf (a : ℕ → ℝ) (t : ℝ)
    (ha : Summable fun n : ℕ ↦ ‖a n * (t ^ n / (n.factorial : ℝ))‖) :
    (∑' n : ℕ, Combinatorics.eulerSeidel a 0 n * (t ^ n / (n.factorial : ℝ))) =
      Real.exp t * ∑' n : ℕ, a n * (t ^ n / (n.factorial : ℝ)) :=
  (hasSum_eulerSeidel_egf a t ha).tsum_eq

/-- **Convergent real Euler ordinary generating function transformation**: for $|t| < 1$, whenever
$\sum_{k=0}^{\infty} \|a_k\| \bigl(|t| / (1 - |t|)\bigr)^k < \infty$, the ordinary generating
series of $(a_0^n)_{n \ge 0}$ converges to $(1 - t)^{-1} \sum_{k=0}^{\infty} a_k (t / (1 - t))^k$.
-/
theorem hasSum_eulerSeidel_ogf (a : ℕ → ℝ) {t : ℝ} (ht : |t| < 1)
    (ha : Summable fun k : ℕ ↦ ‖a k‖ * (|t| / (1 - |t|)) ^ k) :
    HasSum (fun n : ℕ ↦ Combinatorics.eulerSeidel a 0 n * t ^ n)
      ((1 - t)⁻¹ * ∑' k : ℕ, a k * (t / (1 - t)) ^ k) := by
  have htabs : ‖t‖ < 1 := by simpa using ht
  have hpos : 0 < 1 - |t| := sub_pos.mpr ht
  have h1sub : 1 - |t| ≤ |1 - t| := by
    have htri := abs_add_le (1 - t) t
    rw [sub_add_cancel, abs_one] at htri
    linarith
  let f : ℕ × ℕ → ℝ := fun p ↦ (p.2.choose p.1 : ℝ) * a p.1 * t ^ p.2
  let g : ℕ × ℕ → ℝ := fun p ↦ (p.2.choose p.1 : ℝ) * ‖a p.1‖ * |t| ^ p.2
  have hg_nonneg : ∀ p : ℕ × ℕ, 0 ≤ g p := fun p ↦
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)) (pow_nonneg (abs_nonneg t) _)
  have hg_col : ∀ k : ℕ,
      HasSum (fun n : ℕ ↦ g (k, n)) ((1 - |t|)⁻¹ * (‖a k‖ * (|t| / (1 - |t|)) ^ k)) :=
    fun k ↦ hasSum_choose_mul_pow_col ‖a k‖ k (by simpa using htabs)
  have hg_outer : Summable fun k : ℕ ↦ ∑' n : ℕ, g (k, n) :=
    (ha.mul_left (1 - |t|)⁻¹).congr fun k ↦ ((hg_col k).tsum_eq).symm
  have hg_sum : Summable g :=
    (summable_prod_of_nonneg hg_nonneg).mpr ⟨fun k ↦ (hg_col k).summable, hg_outer⟩
  have hf_sum : Summable f := Summable.of_norm_bounded hg_sum fun p ↦ by
    dsimp only [f, g]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _), ← Real.norm_eq_abs]
  have hf_col : ∀ k : ℕ,
      HasSum (fun n : ℕ ↦ f (k, n)) ((1 - t)⁻¹ * (a k * (t / (1 - t)) ^ k)) :=
    fun k ↦ hasSum_choose_mul_pow_col (a k) k ht
  have ha_sub : Summable fun k : ℕ ↦ a k * (t / (1 - t)) ^ k := by
    refine Summable.of_norm_bounded ha fun k ↦ ?_
    rw [norm_mul, norm_pow, Real.norm_eq_abs (t / (1 - t)), abs_div]
    have hdiv : |t| / |1 - t| ≤ |t| / (1 - |t|) :=
      div_le_div_of_nonneg_left (abs_nonneg t) hpos h1sub
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (div_nonneg (abs_nonneg t) (abs_nonneg _)) hdiv k) (norm_nonneg _)
  have hf_outer : HasSum (fun k : ℕ ↦ ∑' n : ℕ, f (k, n))
      ((1 - t)⁻¹ * ∑' k : ℕ, a k * (t / (1 - t)) ^ k) :=
    (ha_sub.hasSum.mul_left (1 - t)⁻¹).congr_fun fun k ↦ (hf_col k).tsum_eq
  have hrow : ∀ n : ℕ, ∑' k : ℕ, f (k, n) = Combinatorics.eulerSeidel a 0 n * t ^ n := fun n ↦ by
    rw [tsum_eq_sum (s := Finset.range (n + 1))]
    · rw [Combinatorics.eulerSeidel_eq_sum_choose, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ ↦ by simp [f]
    · intro k hk
      rw [Finset.mem_range, not_lt] at hk
      simp [f, Nat.choose_eq_zero_of_lt (Nat.lt_of_succ_le hk)]
  have hcomm := hf_sum.tsum_comm' (fun k ↦ (hf_col k).summable)
    (fun n ↦ hf_sum.prod_symm.prod_factor n)
  have hprod := hf_sum.prod_symm.prod.hasSum
  simp only [Prod.swap_prod_mk] at hprod
  rw [hcomm, hf_outer.tsum_eq] at hprod
  exact hprod.congr_fun fun n ↦ (hrow n).symm

/-- `tsum` form of `Real.hasSum_eulerSeidel_ogf`. -/
theorem tsum_eulerSeidel_ogf (a : ℕ → ℝ) {t : ℝ} (ht : |t| < 1)
    (ha : Summable fun k : ℕ ↦ ‖a k‖ * (|t| / (1 - |t|)) ^ k) :
    (∑' n : ℕ, Combinatorics.eulerSeidel a 0 n * t ^ n) =
      (1 - t)⁻¹ * ∑' k : ℕ, a k * (t / (1 - t)) ^ k :=
  (hasSum_eulerSeidel_ogf a ht ha).tsum_eq

/-- Specialization of `Real.hasSum_eulerSeidel_ogf` to bounded sequences: if $\|a_k\| \le C$ for
all $k$ and $|t| < 1 / 2$, then $|t| / (1 - |t|) < 1$ and Euler's ordinary generating function
series converges on $(-1/2, 1/2)$. -/
theorem hasSum_eulerSeidel_ogf_of_bounded (a : ℕ → ℝ) {C t : ℝ} (hC : ∀ k : ℕ, ‖a k‖ ≤ C)
    (ht : |t| < 1 / 2) :
    HasSum (fun n : ℕ ↦ Combinatorics.eulerSeidel a 0 n * t ^ n)
      ((1 - t)⁻¹ * ∑' k : ℕ, a k * (t / (1 - t)) ^ k) := by
  have ht1 : |t| < 1 := by linarith
  have hC0 : 0 ≤ C := le_trans (norm_nonneg (a 0)) (hC 0)
  have hpos : 0 < 1 - |t| := by linarith
  have hratio_nonneg : 0 ≤ |t| / (1 - |t|) := div_nonneg (abs_nonneg t) hpos.le
  have hratio_lt : |t| / (1 - |t|) < 1 := (div_lt_one hpos).mpr (by linarith)
  have ha : Summable fun k : ℕ ↦ ‖a k‖ * (|t| / (1 - |t|)) ^ k := by
    refine Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hratio_nonneg k))
      (fun k ↦ mul_le_mul_of_nonneg_right (hC k) (pow_nonneg hratio_nonneg k))
      ((summable_geometric_of_lt_one hratio_nonneg hratio_lt).mul_left C)
  exact hasSum_eulerSeidel_ogf a ht1 ha

/-- Sharpness witness for the convergence guards in `Real.hasSum_eulerSeidel_ogf` and
`Real.hasSum_eulerSeidel_ogf_of_bounded`:
1. For the bounded sequence $a_k = 1$ at the boundary point $t = 1 / 2$ (where $|t| < 1$ holds
   but $|t| / (1 - |t|) = 1$), $a_0^n t^n = 2^n (1/2)^n = 1$ fails to be summable.
2. For the finitely supported sequence $a_0 = 1$, $a_{k+1} = 0$ at $t = 1$ (where $|t| < 1$
   fails), $a_0^n t^n = 1$ fails to be summable. -/
theorem exists_eulerSeidel_ogf_guard_witness :
    ¬ Summable (fun n : ℕ ↦
        Combinatorics.eulerSeidel (fun _ : ℕ ↦ (1 : ℝ)) 0 n * (1 / 2 : ℝ) ^ n) ∧
      ¬ Summable (fun n : ℕ ↦
          Combinatorics.eulerSeidel (fun k : ℕ ↦ if k = 0 then (1 : ℝ) else 0) 0 n *
            (1 : ℝ) ^ n) := by
  refine ⟨?_, ?_⟩
  · intro h
    have hlim := h.tendsto_atTop_zero
    have heq : (fun n : ℕ ↦
          Combinatorics.eulerSeidel (fun _ : ℕ ↦ (1 : ℝ)) 0 n * (1 / 2 : ℝ) ^ n) =
        fun _ : ℕ ↦ (1 : ℝ) := by
      ext n
      rw [Combinatorics.eulerSeidel_const, mul_one, ← mul_pow]
      norm_num
    rw [heq] at hlim
    exact zero_ne_one (tendsto_nhds_unique hlim tendsto_const_nhds)
  · intro h
    have hlim := h.tendsto_atTop_zero
    have heq : (fun n : ℕ ↦
          Combinatorics.eulerSeidel (fun k : ℕ ↦ if k = 0 then (1 : ℝ) else 0) 0 n *
            (1 : ℝ) ^ n) = fun _ : ℕ ↦ (1 : ℝ) := by
      ext n
      rw [Combinatorics.eulerSeidel_eq_sum_choose]
      simp
    rw [heq] at hlim
    exact zero_ne_one (tendsto_nhds_unique hlim tendsto_const_nhds)

end Real
