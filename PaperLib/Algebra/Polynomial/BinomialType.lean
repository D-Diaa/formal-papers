module

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Algebra.Polynomial.Sequence
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.Cast
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Tokens and Polynomial Sequences of Binomial Type

This module formalizes Rota's polynomial sequences of binomial type and their divided-power
counterparts (called *tokens* in Kisil's umbral calculus), together with their exponential
generating function characterization and classical polynomial examples.

A polynomial sequence `q : Polynomial.Sequence R` (so `(q n).degree = n`) is a *token* if
`q_n(x + y) = ∑_{k=0}^n q_k(y) q_{n-k}(x)` for all `x, y : R`. Over a field `K` of characteristic
zero, `q` is a token if and only if `p_n(x) = n! q_n(x)` is a polynomial sequence of *binomial
type*, i.e., `p_n(x + y) = ∑_{k=0}^n C(n, k) p_k(x) p_{n-k}(y)`.

## Main definitions

- `PaperLib.Algebra.IsToken`: divided-power convolution identity for a `Polynomial.Sequence R`.
- `PaperLib.Algebra.IsBinomialType`: binomial-type identity for a `Polynomial.Sequence R`.
- `PaperLib.Algebra.factorialScale`: scales a polynomial sequence `q` to `n ↦ n! • q n`.
- `PaperLib.Algebra.tokenGenFun`: the formal power series `∑_n q_n(x) T^n`.
- `PaperLib.Algebra.tokenHamiltonianSeries`: the formal power series `∑_k q_k'(0) T^k`.
- `PaperLib.Algebra.expTokenSequence`: constructs a token from any sequence `c : ℕ → K` with
  `c 0 = 0` and `c 1 ≠ 0` via the coefficients of `exp(X · ∑_k c_k T^k)`.
- `PaperLib.Algebra.monomialBinomialSeq`, `fallingFactorialBinomialSeq`,
  `risingFactorialBinomialSeq`, `abelBinomialSeq`, `laguerreBinomialSeq`: classical families of
  polynomial sequences of binomial type.

## Main results

- `PaperLib.Algebra.isToken_iff_factorialScale_isBinomialType`: `q` is a token iff
  `factorialScale q` is of binomial type.
- `PaperLib.Algebra.isToken_eval_zero_eq_one` and `isToken_eval_zero_of_pos`: `q_0 = 1` and
  `q_n(0) = 0` for `n > 0`.
- `PaperLib.Algebra.isToken_derivative_eval`: `q_n'(x) = ∑_{k=0}^n q_k'(0) q_{n-k}(x)`.
- `PaperLib.Algebra.isToken_eq_expTokenSequence`: Rota's exponential generating function
  characterization, `tokenGenFun q x = PowerSeries.subst (x • tokenHamiltonianSeries q) (exp K)`.
- `PaperLib.Algebra.isToken_sum_eval`: multi-step convolution / discrete path-sum formula for
  tokens.
- `PaperLib.Algebra.isBinomialType_monomial`, `isBinomialType_fallingFactorial`,
  `isBinomialType_risingFactorial`, `isBinomialType_abel`, `isBinomialType_laguerre`: binomial-type
  proofs for the five classical families.

## References

- Joseph P. S. Kung, Gian-Carlo Rota, and Catherine H. Yan (2009), *Combinatorics: The Rota Way*,
  Cambridge University Press, §4.3, ISBN 978-0-521-73794-4.
- Vladimir V. Kisil (2002), *Polynomial sequences of binomial type and path integrals*, Ann. Comb.
  6(1), 45–56, arXiv:math/9808040.
- Vladimir V. Kisil (2010), *Computation and Dynamics: Classical and Quantum*, AIP Conf. Proc.
  1232, pp. 306–312, doi:10.1063/1.3431506.
-/

public section

namespace PaperLib.Algebra

open Polynomial

/-- A polynomial sequence `q` is a *token* (divided-power sequence of binomial type) if it
satisfies the convolution identity `q_n(x + y) = ∑_{k=0}^n q_k(y) q_{n-k}(x)` for all `x, y`. -/
def IsToken {R : Type*} [Semiring R] (q : Polynomial.Sequence R) : Prop :=
  ∀ (n : ℕ) (x y : R),
    (q n).eval (x + y) = ∑ k ∈ Finset.range (n + 1), (q k).eval y * (q (n - k)).eval x

/-- Characterization of `IsToken`. -/
theorem isToken_iff {R : Type*} [Semiring R] (q : Polynomial.Sequence R) :
    IsToken q ↔
      ∀ (n : ℕ) (x y : R),
        (q n).eval (x + y) = ∑ k ∈ Finset.range (n + 1), (q k).eval y * (q (n - k)).eval x :=
  Iff.rfl

/-- Evaluation of a token at a sum `x + y`. -/
theorem IsToken.eval_add {R : Type*} [Semiring R] {q : Polynomial.Sequence R}
    (hq : IsToken q) (n : ℕ) (x y : R) :
    (q n).eval (x + y) = ∑ k ∈ Finset.range (n + 1), (q k).eval y * (q (n - k)).eval x :=
  hq n x y

/-- A polynomial sequence `p` is of *binomial type* if it satisfies
`p_n(x + y) = ∑_{k=0}^n C(n, k) p_k(x) p_{n-k}(y)` for all `x, y`. -/
def IsBinomialType {R : Type*} [Semiring R] (p : Polynomial.Sequence R) : Prop :=
  ∀ (n : ℕ) (x y : R),
    (p n).eval (x + y) =
      ∑ k ∈ Finset.range (n + 1), (n.choose k : R) * (p k).eval x * (p (n - k)).eval y

/-- Characterization of `IsBinomialType`. -/
theorem isBinomialType_iff {R : Type*} [Semiring R] (p : Polynomial.Sequence R) :
    IsBinomialType p ↔
      ∀ (n : ℕ) (x y : R),
        (p n).eval (x + y) =
          ∑ k ∈ Finset.range (n + 1), (n.choose k : R) * (p k).eval x * (p (n - k)).eval y :=
  Iff.rfl

/-- Evaluation of a binomial-type sequence at a sum `x + y`. -/
theorem IsBinomialType.eval_add {R : Type*} [Semiring R] {p : Polynomial.Sequence R}
    (hp : IsBinomialType p) (n : ℕ) (x y : R) :
    (p n).eval (x + y) =
      ∑ k ∈ Finset.range (n + 1), (n.choose k : R) * (p k).eval x * (p (n - k)).eval y :=
  hp n x y

/-- The factorial-scaled polynomial sequence `n ↦ n! • q n` over a characteristic-zero field. -/
noncomputable def factorialScale {K : Type*} [Field K] [CharZero K]
    (q : Polynomial.Sequence K) : Polynomial.Sequence K where
  elems' n := (n.factorial : K) • q n
  degree_eq' n := by
    rw [Polynomial.degree_smul_of_smul_regular]
    · exact q.degree_eq n
    · have hne : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      exact IsSMulRegular.of_mul_eq_one (inv_mul_cancel₀ hne)

@[simp]
theorem factorialScale_apply {K : Type*} [Field K] [CharZero K]
    (q : Polynomial.Sequence K) (n : ℕ) :
    factorialScale q n = (n.factorial : K) • q n := by
  rfl

/-- Inverse scaling `n ↦ (n!)⁻¹ • p n` turning a binomial-type sequence into a token. -/
noncomputable def invFactorialScale {K : Type*} [Field K] [CharZero K]
    (p : Polynomial.Sequence K) : Polynomial.Sequence K where
  elems' n := ((n.factorial : K)⁻¹) • p n
  degree_eq' n := by
    rw [Polynomial.degree_smul_of_smul_regular]
    · exact p.degree_eq n
    · have hne : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      exact IsSMulRegular.of_mul_eq_one (mul_inv_cancel₀ hne)

@[simp]
theorem invFactorialScale_apply {K : Type*} [Field K] [CharZero K]
    (p : Polynomial.Sequence K) (n : ℕ) :
    invFactorialScale p n = ((n.factorial : K)⁻¹) • p n := by
  rfl

theorem invFactorialScale_factorialScale {K : Type*} [Field K] [CharZero K]
    (q : Polynomial.Sequence K) (n : ℕ) :
    invFactorialScale (factorialScale q) n = q n := by
  simp only [invFactorialScale_apply, factorialScale_apply, smul_smul]
  rw [inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), one_smul]

theorem factorialScale_invFactorialScale {K : Type*} [Field K] [CharZero K]
    (p : Polynomial.Sequence K) (n : ℕ) :
    factorialScale (invFactorialScale p) n = p n := by
  simp only [factorialScale_apply, invFactorialScale_apply, smul_smul]
  rw [mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), one_smul]

/-- A polynomial sequence `q` over a characteristic-zero field is a token if and only if
`p_n(x) = n! q_n(x)` is a polynomial sequence of binomial type. -/
theorem isToken_iff_factorialScale_isBinomialType {K : Type*} [Field K] [CharZero K]
    (q : Polynomial.Sequence K) :
    IsToken q ↔ IsBinomialType (factorialScale q) := by
  constructor
  · intro hq n x y
    simp only [factorialScale_apply, Polynomial.eval_smul, smul_eq_mul]
    rw [hq n x y, Finset.mul_sum]
    have hrefl :
        ∑ k ∈ Finset.range (n + 1), (n.factorial : K) * ((q k).eval y * (q (n - k)).eval x) =
          ∑ k ∈ Finset.range (n + 1),
            (n.factorial : K) * ((q (n - k)).eval y * (q k).eval x) := by
      have h := Finset.sum_range_reflect
        (fun k ↦ (n.factorial : K) * ((q k).eval y * (q (n - k)).eval x)) (n + 1)
      rw [← h]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      simp [Nat.sub_sub_self hkn]
    rw [hrefl]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hchoose : (n.choose k : K) * (k.factorial : K) * ((n - k).factorial : K) =
        (n.factorial : K) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
    rw [← hchoose]
    ring
  · intro hp n x y
    have h := hp n x y
    simp only [factorialScale_apply, Polynomial.eval_smul, smul_eq_mul] at h
    have hfn : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hdiv :
        (q n).eval (x + y) =
          ∑ k ∈ Finset.range (n + 1), (q k).eval x * (q (n - k)).eval y := by
      apply mul_left_cancel₀ hfn
      rw [h, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hchoose : (n.choose k : K) * (k.factorial : K) * ((n - k).factorial : K) =
          (n.factorial : K) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
      rw [← hchoose]
      ring
    rw [hdiv]
    have h := Finset.sum_range_reflect
      (fun k ↦ (q k).eval y * (q (n - k)).eval x) (n + 1)
    rw [← h]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    simp [Nat.sub_sub_self hkn, mul_comm]

theorem isToken_comm {R : Type*} [CommSemiring R] {q : Polynomial.Sequence R}
    (hq : IsToken q) (n : ℕ) (x y : R) :
    (q n).eval (x + y) = ∑ k ∈ Finset.range (n + 1), (q k).eval x * (q (n - k)).eval y := by
  rw [hq n x y]
  have h := Finset.sum_range_reflect (fun k ↦ (q k).eval y * (q (n - k)).eval x) (n + 1)
  rw [← h]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  simp [Nat.sub_sub_self hkn, mul_comm]

/-- For any token `q` over an integral domain, `q 0 = 1`. -/
theorem isToken_zero_eq_one {R : Type*} [CommRing R] [IsDomain R] {q : Polynomial.Sequence R}
    (hq : IsToken q) : q 0 = 1 := by
  set c : R := (q 0).coeff 0
  have hc : q 0 = C c := Polynomial.eq_C_of_degree_le_zero (le_of_eq (q.degree_eq 0))
  have hc0 : c ≠ 0 := by
    intro h0
    exact q.ne_zero 0 (by rw [hc, h0, map_zero])
  have hmul : c = c * c := by
    have h := hq 0 0 0
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_zero, hc,
      Polynomial.eval_C] at h
    exact h
  have hc1 : c = 1 := by
    have : c * (c - 1) = 0 := by linear_combination -hmul
    rcases mul_eq_zero.mp this with h0 | h1
    · exact absurd h0 hc0
    · exact sub_eq_zero.mp h1
  rw [hc, hc1, map_one]

/-- For any token `q` over an integral domain, `(q 0).eval x = 1`. -/
theorem isToken_eval_zero_eq_one {R : Type*} [CommRing R] [IsDomain R] {q : Polynomial.Sequence R}
    (hq : IsToken q) (x : R) : (q 0).eval x = 1 := by
  rw [isToken_zero_eq_one hq, Polynomial.eval_one]

/-- For any token `q` over an integral domain and `n > 0`, `(q n).eval 0 = 0`. -/
theorem isToken_eval_zero_of_pos {R : Type*} [CommRing R] [IsDomain R] {q : Polynomial.Sequence R}
    (hq : IsToken q) {n : ℕ} (hn : 0 < n) : (q n).eval 0 = 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have h := hq n 0 0
    rw [zero_add, Finset.sum_range_succ'] at h
    have hsplit :
        ∑ k ∈ Finset.range n, (q (k + 1)).eval 0 * (q (n - (k + 1))).eval 0 =
          (q n).eval 0 * (q 0).eval 0 := by
      cases n with
      | zero => omega
      | succ m =>
        rw [Finset.sum_range_succ]
        have hzero :
            ∑ x ∈ Finset.range m, (q (x + 1)).eval 0 * (q (m + 1 - (x + 1))).eval 0 = 0 := by
          refine Finset.sum_eq_zero fun x hx ↦ ?_
          have hxlt : x + 1 < m + 1 := Nat.succ_lt_succ (Finset.mem_range.mp hx)
          rw [ih (x + 1) hxlt (Nat.succ_pos x), zero_mul]
        rw [hzero, zero_add, Nat.sub_self]
    rw [hsplit, Nat.sub_zero, isToken_eval_zero_eq_one hq, one_mul, mul_one] at h
    have h' : (q n).eval 0 + (q n).eval 0 = (q n).eval 0 + 0 := by
      simpa using h.symm
    exact add_left_cancel h'

private theorem eval_sum_eq {R ι : Type*} [CommSemiring R] (s : Finset ι) (f : ι → R[X]) (x : R) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x :=
  map_sum (Polynomial.evalRingHom x) f s

/-- Over a characteristic-zero field, the pointwise token identity lifts to a polynomial identity
in `K[X]`. -/
theorem isToken_comp_add_C {K : Type*} [Field K] [CharZero K] {q : Polynomial.Sequence K}
    (hq : IsToken q) (n : ℕ) (y : K) :
    (q n).comp (X + C y) =
      ∑ k ∈ Finset.range (n + 1), C ((q k).eval y) * q (n - k) := by
  apply Polynomial.funext
  intro x
  rw [eval_sum_eq]
  simp only [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
    Polynomial.eval_mul]
  exact hq n x y

/-- Derivative recurrence of a token: `q_n'(x) = ∑_{k=0}^n q_k'(0) q_{n-k}(x)`. -/
theorem isToken_derivative_eval {K : Type*} [Field K] [CharZero K] {q : Polynomial.Sequence K}
    (hq : IsToken q) (n : ℕ) (x : K) :
    (Polynomial.derivative (q n)).eval x =
      ∑ k ∈ Finset.range (n + 1), (Polynomial.derivative (q k)).eval 0 * (q (n - k)).eval x := by
  have hcomp :
      (q n).comp (C x + X) =
        ∑ k ∈ Finset.range (n + 1), C ((q (n - k)).eval x) * q k := by
    apply Polynomial.funext
    intro y
    rw [eval_sum_eq]
    simp only [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
      Polynomial.eval_mul]
    rw [hq n x y]
    refine Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  have hderiv := congrArg Polynomial.derivative hcomp
  rw [Polynomial.derivative_comp, Polynomial.derivative_add, Polynomial.derivative_C,
    Polynomial.derivative_X, zero_add, one_mul, map_sum] at hderiv
  have heval := congrArg (Polynomial.eval (0 : K)) hderiv
  rw [eval_sum_eq] at heval
  simp only [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X,
    add_zero] at heval
  rw [heval]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
    Polynomial.eval_mul, Polynomial.eval_C, mul_comm]

/-- Formal power series generating function `∑_n q_n(x) T^n` of a polynomial sequence `q`. -/
noncomputable def tokenGenFun {R : Type*} [Semiring R] (q : Polynomial.Sequence R) (x : R) :
    PowerSeries R :=
  PowerSeries.mk fun n ↦ (q n).eval x

@[simp]
theorem coeff_tokenGenFun {R : Type*} [Semiring R] (q : Polynomial.Sequence R) (x : R) (n : ℕ) :
    PowerSeries.coeff n (tokenGenFun q x) = (q n).eval x :=
  PowerSeries.coeff_mk n _

/-- The formal Hamiltonian series `∑_k q_k'(0) T^k` attached to a polynomial sequence `q`. -/
noncomputable def tokenHamiltonianSeries {R : Type*} [CommSemiring R]
    (q : Polynomial.Sequence R) : PowerSeries R :=
  PowerSeries.mk fun k ↦ (Polynomial.derivative (q k)).eval 0

@[simp]
theorem coeff_tokenHamiltonianSeries {R : Type*} [CommSemiring R]
    (q : Polynomial.Sequence R) (k : ℕ) :
    PowerSeries.coeff k (tokenHamiltonianSeries q) = (Polynomial.derivative (q k)).eval 0 :=
  PowerSeries.coeff_mk k _

theorem constantCoeff_tokenHamiltonianSeries {R : Type*} [CommRing R] [IsDomain R]
    {q : Polynomial.Sequence R} (hq : IsToken q) :
    PowerSeries.constantCoeff (tokenHamiltonianSeries q) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_tokenHamiltonianSeries,
    isToken_zero_eq_one hq, Polynomial.derivative_one, Polynomial.eval_zero]

theorem tokenGenFun_add {R : Type*} [CommRing R] {q : Polynomial.Sequence R} (hq : IsToken q)
    (x y : R) : tokenGenFun q (x + y) = tokenGenFun q x * tokenGenFun q y := by
  ext n
  rw [coeff_tokenGenFun, PowerSeries.coeff_mul, isToken_comm hq]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ PowerSeries.coeff i (tokenGenFun q x) * PowerSeries.coeff j (tokenGenFun q y))]
  simp only [coeff_tokenGenFun]

theorem tokenGenFun_zero {R : Type*} [CommRing R] [IsDomain R] {q : Polynomial.Sequence R}
    (hq : IsToken q) : tokenGenFun q 0 = 1 := by
  ext n
  rw [coeff_tokenGenFun, PowerSeries.coeff_one]
  cases n with
  | zero => simp [isToken_eval_zero_eq_one hq]
  | succ m => simp [isToken_eval_zero_of_pos hq (Nat.succ_pos m)]

/-- Multi-step convolution (discrete path-sum) formula for a token: evaluating `q_n` at a sum
`∑_{j=0}^{N-1} t_j` sums the product `∏_j q_{d_j}(t_j)` over all compositions `∑_j d_j = n`. -/
theorem isToken_sum_eval {R : Type*} [CommRing R] [IsDomain R] {q : Polynomial.Sequence R}
    (hq : IsToken q) :
    ∀ (N : ℕ) (t : Fin N → R) (n : ℕ),
      (q n).eval (∑ j : Fin N, t j) =
        ∑ d ∈ (Finset.univ.pi fun _ : Fin N ↦ Finset.range (n + 1)) |>.filter
            (fun d ↦ ∑ j : Fin N, d j (Finset.mem_univ j) = n),
          ∏ j : Fin N, (q (d j (Finset.mem_univ j))).eval (t j) := by
  intro N
  induction N with
  | zero =>
    intro t n
    simp only [Finset.univ_eq_empty, Finset.sum_empty, Finset.prod_empty]
    cases n with
    | zero =>
      rw [isToken_eval_zero_eq_one hq]
      have hcard :
          ((Finset.univ.pi fun _ : Fin 0 ↦ Finset.range (0 + 1)).filter
              (fun _ ↦ (0 : ℕ) = 0)).card = 1 := by
        decide
      rw [Finset.sum_const, hcard, one_smul]
    | succ m =>
      rw [isToken_eval_zero_of_pos hq (Nat.succ_pos m)]
      symm
      apply Finset.sum_eq_zero
      intro d hd
      simp only [Finset.mem_filter] at hd
      have h0 : (0 : ℕ) = m + 1 := hd.2
      omega
  | succ N ih =>
    intro t n
    rw [Fin.sum_univ_castSucc, hq n (∑ j : Fin N, t j.castSucc) (t (Fin.last N))]
    have h1 :
        ∀ k ∈ Finset.range (n + 1),
          (q k).eval (t (Fin.last N)) * (q (n - k)).eval (∑ j : Fin N, t j.castSucc) =
            ∑ d ∈ (Finset.univ.pi fun _ : Fin N ↦ Finset.range (n - k + 1)).filter
                (fun d ↦ ∑ j : Fin N, d j (Finset.mem_univ j) = n - k),
              (q k).eval (t (Fin.last N)) *
                ∏ j : Fin N, (q (d j (Finset.mem_univ j))).eval (t j.castSucc) := by
      intro k _
      rw [ih (fun j ↦ t j.castSucc) (n - k), Finset.mul_sum]
    rw [Finset.sum_congr rfl h1, Finset.sum_sigma']
    refine Finset.sum_bij
      (fun x _ j _ ↦ if h : j = Fin.last N then x.1 else x.2 (j.castPred h) (Finset.mem_univ _))
      ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter, Finset.mem_pi] at hx ⊢
      rcases hx with ⟨hx1, hx2, hxsum⟩
      refine ⟨fun j _ ↦ ?_, ?_⟩
      · split_ifs with h
        · exact hx1
        · exact Nat.lt_of_lt_of_le (hx2 _ (Finset.mem_univ _))
            (Nat.succ_le_succ (Nat.sub_le n x.1))
      · rw [Fin.sum_univ_castSucc]
        simp only [Fin.castSucc_ne_last, ↓reduceDIte, Fin.castPred_castSucc]
        rw [hxsum]
        omega
    · intro x₁ hx₁ x₂ hx₂ heq
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter, Finset.mem_pi] at hx₁ hx₂
      have hfst : x₁.1 = x₂.1 := by
        have := congrFun (congrFun heq (Fin.last N)) (Finset.mem_univ _)
        simpa using this
      refine Sigma.ext hfst (heq_of_eq ?_)
      funext j hj
      have := congrFun (congrFun heq j.castSucc) (Finset.mem_univ _)
      simpa [Fin.castSucc_ne_last, hfst] using this
    · intro d hd
      simp only [Finset.mem_filter, Finset.mem_pi, Finset.mem_range] at hd
      rcases hd with ⟨hd_lt, hd_sum⟩
      rw [Fin.sum_univ_castSucc] at hd_sum
      have hlast_le : d (Fin.last N) (Finset.mem_univ _) ≤ n := by omega
      refine ⟨⟨d (Fin.last N) (Finset.mem_univ _), fun j _ ↦ d j.castSucc (Finset.mem_univ _)⟩,
        ?_, ?_⟩
      · simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter, Finset.mem_pi]
        refine ⟨Nat.lt_succ_of_le hlast_le, ⟨fun j _ ↦ ?_, by omega⟩⟩
        have hle : d j.castSucc (Finset.mem_univ _) ≤
            ∑ i : Fin N, d i.castSucc (Finset.mem_univ _) :=
          Finset.single_le_sum (f := fun i : Fin N ↦ d i.castSucc (Finset.mem_univ _))
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
        omega
      · funext j hj
        by_cases h : j = Fin.last N
        · subst h; simp
        · simp [h]
    · intro x _
      rw [Fin.prod_univ_castSucc, mul_comm]
      simp [Fin.castSucc_ne_last]

private theorem coeff_pow_eq_zero_of_lt {K : Type*} [CommRing K] {h : PowerSeries K}
    (hc0 : PowerSeries.constantCoeff h = 0) {m n : ℕ} (hmn : n < m) :
    PowerSeries.coeff n (h ^ m) = 0 := by
  induction m generalizing n with
  | zero => omega
  | succ m ih =>
    rw [pow_succ, PowerSeries.coeff_mul]
    apply Finset.sum_eq_zero
    intro ij hij
    rw [Finset.mem_antidiagonal] at hij
    by_cases hi : ij.1 < m
    · rw [ih hi, zero_mul]
    · have hj : ij.2 = 0 := by omega
      rw [hj, PowerSeries.coeff_zero_eq_constantCoeff, hc0, mul_zero]

private theorem coeff_pow_self_of_constantCoeff_zero {K : Type*} [CommRing K] {h : PowerSeries K}
    (hc0 : PowerSeries.constantCoeff h = 0) (n : ℕ) :
    PowerSeries.coeff n (h ^ n) = (PowerSeries.coeff 1 h) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ, PowerSeries.coeff_mul]
    have hsplit :
        ∑ ij ∈ Finset.antidiagonal (n + 1),
          PowerSeries.coeff ij.1 (h ^ n) * PowerSeries.coeff ij.2 h =
        PowerSeries.coeff n (h ^ n) * PowerSeries.coeff 1 h := by
      rw [Finset.sum_eq_single (n, 1)]
      · intro ij hij hne
        rw [Finset.mem_antidiagonal] at hij
        by_cases h1 : ij.1 < n
        · rw [coeff_pow_eq_zero_of_lt hc0 h1, zero_mul]
        · have h2 : ij.2 = 0 := by
            have : ij.1 ≠ n := by
              intro heq
              apply hne
              exact Prod.ext heq (by omega)
            omega
          rw [h2, PowerSeries.coeff_zero_eq_constantCoeff, hc0, mul_zero]
      · simp
    rw [hsplit, ih]

/-- Explicit polynomial formula for the token generated by `c : ℕ → K` with `c 0 = 0`, `c 1 ≠ 0`:
`q_n(X) = ∑_{m=0}^n (m!)⁻¹ • ([T^n] (h^m)) • X^m`, where `h = ∑_k c_k T^k`. -/
noncomputable def expTokenPoly {K : Type*} [Field K] (c : ℕ → K) (n : ℕ) : K[X] :=
  ∑ m ∈ Finset.range (n + 1),
    ((m.factorial : K)⁻¹ * PowerSeries.coeff n ((PowerSeries.mk c) ^ m)) • Polynomial.X ^ m

theorem eval_expTokenPoly {K : Type*} [Field K] (c : ℕ → K) (n : ℕ) (x : K) :
    (expTokenPoly c n).eval x =
      ∑ m ∈ Finset.range (n + 1),
        (m.factorial : K)⁻¹ * PowerSeries.coeff n ((PowerSeries.mk c) ^ m) * x ^ m := by
  rw [expTokenPoly, eval_sum_eq]
  simp only [Polynomial.eval_smul, Polynomial.eval_pow, Polynomial.eval_X, smul_eq_mul]

theorem degree_expTokenPoly {K : Type*} [Field K] [CharZero K] {c : ℕ → K}
    (hc0 : c 0 = 0) (hc1 : c 1 ≠ 0) (n : ℕ) :
    (expTokenPoly c n).degree = n := by
  have hconst : PowerSeries.constantCoeff (PowerSeries.mk c) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_mk, hc0]
  have hlead_ne :
      (n.factorial : K)⁻¹ * PowerSeries.coeff n ((PowerSeries.mk c) ^ n) ≠ 0 := by
    rw [coeff_pow_self_of_constantCoeff_zero hconst, PowerSeries.coeff_mk]
    exact mul_ne_zero (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)))
      (pow_ne_zero n hc1)
  have hsplit :
      expTokenPoly c n =
        (∑ m ∈ Finset.range n,
          ((m.factorial : K)⁻¹ * PowerSeries.coeff n ((PowerSeries.mk c) ^ m)) •
            Polynomial.X ^ m) +
        ((n.factorial : K)⁻¹ * PowerSeries.coeff n ((PowerSeries.mk c) ^ n)) •
          Polynomial.X ^ n :=
    Finset.sum_range_succ _ n
  rw [hsplit]
  have hdeg_tail :
      (((n.factorial : K)⁻¹ * PowerSeries.coeff n ((PowerSeries.mk c) ^ n)) •
        (Polynomial.X : K[X]) ^ n).degree = n := by
    rw [Polynomial.degree_smul_of_smul_regular _
        (IsSMulRegular.of_mul_eq_one (inv_mul_cancel₀ hlead_ne)),
      Polynomial.degree_X_pow]
  have hdeg_init :
      (∑ m ∈ Finset.range n,
        ((m.factorial : K)⁻¹ * PowerSeries.coeff n ((PowerSeries.mk c) ^ m)) •
          (Polynomial.X : K[X]) ^ m).degree < n := by
    refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
    apply (Finset.sup_lt_iff (WithBot.bot_lt_coe n)).mpr
    intro m hm
    have hmn : m < n := Finset.mem_range.mp hm
    refine lt_of_le_of_lt (Polynomial.degree_smul_le _ _) ?_
    rw [Polynomial.degree_X_pow]
    exact WithBot.coe_lt_coe.mpr hmn
  rw [Polynomial.degree_add_eq_right_of_degree_lt (hdeg_tail ▸ hdeg_init), hdeg_tail]

/-- The polynomial sequence of tokens constructed from `c : ℕ → K` with `c 0 = 0` and `c 1 ≠ 0`. -/
noncomputable def expTokenSequence {K : Type*} [Field K] [CharZero K] (c : ℕ → K)
    (hc0 : c 0 = 0) (hc1 : c 1 ≠ 0) : Polynomial.Sequence K where
  elems' := expTokenPoly c
  degree_eq' := degree_expTokenPoly hc0 hc1

@[simp]
theorem expTokenSequence_apply {K : Type*} [Field K] [CharZero K] (c : ℕ → K)
    (hc0 : c 0 = 0) (hc1 : c 1 ≠ 0) (n : ℕ) :
    expTokenSequence c hc0 hc1 n = expTokenPoly c n := by
  rfl

/-- Every sequence `c : ℕ → K` with `c 0 = 0` and `c 1 ≠ 0` generates a token via
`expTokenSequence`. -/
theorem isToken_expTokenSequence {K : Type*} [Field K] [CharZero K] (c : ℕ → K)
    (hc0 : c 0 = 0) (hc1 : c 1 ≠ 0) :
    IsToken (expTokenSequence c hc0 hc1) := by
  intro n x y
  set h : PowerSeries K := PowerSeries.mk c
  have hconst : PowerSeries.constantCoeff h = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_mk, hc0]
  simp only [expTokenSequence_apply, eval_expTokenPoly]
  have hlhs :
      ∑ m ∈ Finset.range (n + 1), (m.factorial : K)⁻¹ * PowerSeries.coeff n (h ^ m) * (x + y) ^ m =
        ∑ m ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (m + 1),
          ((j.factorial : K)⁻¹ * ((m - j).factorial : K)⁻¹) *
            PowerSeries.coeff n (h ^ m) * (y ^ j * x ^ (m - j)) := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [add_comm x y, add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hchoose : (m.choose j : K) * (j.factorial : K) * ((m - j).factorial : K) =
        (m.factorial : K) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjm
    have hfj : (j.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    have hfmj : ((m - j).factorial : K) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - j))
    have hfm : (m.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hch_ne : (m.choose j : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hjm).ne'
    rw [← hchoose]
    field_simp [hfj, hfmj, hfm, hch_ne]
  rw [hlhs]
  have hrhs :
      ∑ k ∈ Finset.range (n + 1),
        (∑ a ∈ Finset.range (k + 1), (a.factorial : K)⁻¹ * PowerSeries.coeff k (h ^ a) * y ^ a) *
        (∑ b ∈ Finset.range (n - k + 1),
          (b.factorial : K)⁻¹ * PowerSeries.coeff (n - k) (h ^ b) * x ^ b) =
      ∑ m ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (m + 1),
        ((j.factorial : K)⁻¹ * ((m - j).factorial : K)⁻¹) *
          PowerSeries.coeff n (h ^ m) * (y ^ j * x ^ (m - j)) := by
    have hmul_coeff :
        ∀ (m j : ℕ), j ≤ m →
          PowerSeries.coeff n (h ^ m) =
            ∑ k ∈ Finset.range (n + 1),
              PowerSeries.coeff k (h ^ j) * PowerSeries.coeff (n - k) (h ^ (m - j)) := by
      intro m j hjm
      have hpow : h ^ m = h ^ j * h ^ (m - j) := by
        rw [← pow_add, Nat.add_sub_of_le hjm]
      rw [hpow, PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun p q ↦ PowerSeries.coeff p (h ^ j) * PowerSeries.coeff q (h ^ (m - j)))]
    have hswap :
        ∑ m ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (m + 1),
          ((j.factorial : K)⁻¹ * ((m - j).factorial : K)⁻¹) *
            PowerSeries.coeff n (h ^ m) * (y ^ j * x ^ (m - j)) =
        ∑ m ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (m + 1), ∑ k ∈ Finset.range (n + 1),
          ((j.factorial : K)⁻¹ * PowerSeries.coeff k (h ^ j) * y ^ j) *
          (((m - j).factorial : K)⁻¹ * PowerSeries.coeff (n - k) (h ^ (m - j)) * x ^ (m - j)) := by
      refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun j hj ↦ ?_
      rw [hmul_coeff m j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)), Finset.mul_sum,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    rw [hswap]
    have hpull :
        ∑ k ∈ Finset.range (n + 1),
          (∑ a ∈ Finset.range (k + 1), (a.factorial : K)⁻¹ * PowerSeries.coeff k (h ^ a) * y ^ a) *
          (∑ b ∈ Finset.range (n - k + 1),
            (b.factorial : K)⁻¹ * PowerSeries.coeff (n - k) (h ^ b) * x ^ b) =
        ∑ k ∈ Finset.range (n + 1), ∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1 - a),
          ((a.factorial : K)⁻¹ * PowerSeries.coeff k (h ^ a) * y ^ a) *
          ((b.factorial : K)⁻¹ * PowerSeries.coeff (n - k) (h ^ b) * x ^ b) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [Finset.sum_mul]
      have h1 :
          ∑ a ∈ Finset.range (k + 1),
            ((a.factorial : K)⁻¹ * PowerSeries.coeff k (h ^ a) * y ^ a) *
              ∑ b ∈ Finset.range (n - k + 1),
                (b.factorial : K)⁻¹ * PowerSeries.coeff (n - k) (h ^ b) * x ^ b =
          ∑ a ∈ Finset.range (n + 1),
            ((a.factorial : K)⁻¹ * PowerSeries.coeff k (h ^ a) * y ^ a) *
              ∑ b ∈ Finset.range (n - k + 1),
                (b.factorial : K)⁻¹ * PowerSeries.coeff (n - k) (h ^ b) * x ^ b := by
        refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hkn)) fun a ha hnot ↦ ?_
        have hka : k < a := by
          have := Finset.mem_range.mp ha
          have : ¬ a < k + 1 := fun hl ↦ hnot (Finset.mem_range.mpr hl)
          omega
        rw [coeff_pow_eq_zero_of_lt hconst hka, mul_zero, zero_mul, zero_mul]
      rw [h1]
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      have han : a ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      rw [Finset.mul_sum]
      by_cases hka : k < a
      · simp [coeff_pow_eq_zero_of_lt hconst hka]
      · have hak : a ≤ k := Nat.le_of_not_lt hka
        have hsub : n - k + 1 ≤ n + 1 - a := by omega
        refine Finset.sum_subset (Finset.range_mono hsub) fun b hb hnot ↦ ?_
        have hlt : n - k < b := by
          have : ¬ b < n - k + 1 := fun hl ↦ hnot (Finset.mem_range.mpr hl)
          omega
        rw [coeff_pow_eq_zero_of_lt hconst hlt, mul_zero, zero_mul, mul_zero]
    rw [hpull]
    have hreidx :
        ∑ m ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (m + 1), ∑ k ∈ Finset.range (n + 1),
          ((j.factorial : K)⁻¹ * PowerSeries.coeff k (h ^ j) * y ^ j) *
          (((m - j).factorial : K)⁻¹ * PowerSeries.coeff (n - k) (h ^ (m - j)) * x ^ (m - j)) =
        ∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1 - a), ∑ k ∈ Finset.range (n + 1),
          ((a.factorial : K)⁻¹ * PowerSeries.coeff k (h ^ a) * y ^ a) *
          ((b.factorial : K)⁻¹ * PowerSeries.coeff (n - k) (h ^ b) * x ^ b) := by
      conv_lhs =>
        rw [Finset.sum_sigma' (s := Finset.range (n + 1)) (t := fun m ↦ Finset.range (m + 1))]
      conv_rhs =>
        rw [Finset.sum_sigma' (s := Finset.range (n + 1)) (t := fun a ↦ Finset.range (n + 1 - a))]
      refine Finset.sum_bij (fun x _ ↦ ⟨x.2, x.1 - x.2⟩) ?_ ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_sigma, Finset.mem_range] at hx ⊢
        omega
      · intro x₁ hx₁ x₂ hx₂ heq
        simp only [Finset.mem_sigma, Finset.mem_range] at hx₁ hx₂
        have h2 : x₁.2 = x₂.2 := congrArg Sigma.fst heq
        have h1 : x₁.1 - x₁.2 = x₂.1 - x₂.2 := by
          have := congrArg Sigma.snd heq
          simpa [h2] using this
        exact Sigma.ext (by omega) (heq_of_eq h2)
      · intro y hy
        simp only [Finset.mem_sigma, Finset.mem_range] at hy
        refine ⟨⟨y.1 + y.2, y.1⟩, ?_, ?_⟩
        · simp only [Finset.mem_sigma, Finset.mem_range]
          omega
        · ext <;> simp
      · intro x _
        rfl
    rw [hreidx]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_comm]
  rw [hrhs]

/-- The derivative at `0` of `expTokenSequence c` recovers `c`. -/
theorem derivative_eval_zero_expTokenSequence {K : Type*} [Field K] [CharZero K] (c : ℕ → K)
    (hc0 : c 0 = 0) (hc1 : c 1 ≠ 0) (k : ℕ) :
    (Polynomial.derivative (expTokenSequence c hc0 hc1 k)).eval 0 = c k := by
  simp only [expTokenSequence_apply, expTokenPoly, map_sum]
  rw [eval_sum_eq]
  simp only [Polynomial.derivative_smul, Polynomial.derivative_X_pow, Polynomial.eval_smul,
    Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, smul_eq_mul]
  cases k with
  | zero => simp [hc0]
  | succ k =>
    rw [Finset.sum_eq_single 1]
    · simp [PowerSeries.coeff_mk]
    · intro m _ hne
      cases m with
      | zero => simp
      | succ m =>
        cases m with
        | zero => exact absurd rfl hne
        | succ m => simp [zero_pow (Nat.succ_ne_zero m)]
    · intro hnot
      exact absurd (Finset.mem_range.mpr (by omega)) hnot

/-- Uniqueness of tokens from their derivatives at `0`: any token `q` equals
`expTokenSequence (fun k ↦ (derivative (q k)).eval 0)`. -/
theorem isToken_eq_expTokenSequence {K : Type*} [Field K] [CharZero K]
    {q : Polynomial.Sequence K} (hq : IsToken q) (n : ℕ) :
    q n = expTokenPoly (fun k ↦ (Polynomial.derivative (q k)).eval 0) n := by
  have hc0 : (Polynomial.derivative (q 0)).eval 0 = 0 := by
    rw [isToken_zero_eq_one hq, Polynomial.derivative_one, Polynomial.eval_zero]
  have hc1 : (Polynomial.derivative (q 1)).eval 0 ≠ 0 := by
    have hdeg1 : (q 1).natDegree = 1 := q.natDegree_eq 1
    have hderiv : Polynomial.derivative (q 1) = C ((q 1).leadingCoeff) := by
      have h1 : q 1 = C ((q 1).coeff 0) + C ((q 1).coeff 1) * X := by
        ext k
        cases k with
        | zero => simp
        | succ k =>
          cases k with
          | zero => simp
          | succ k =>
            have hlt : (q 1).natDegree < k + 2 := by omega
            simp [Polynomial.coeff_eq_zero_of_natDegree_lt hlt]
      have hcoeff : (q 1).coeff 1 = (q 1).leadingCoeff := by
        rw [← Polynomial.coeff_natDegree, hdeg1]
      nth_rw 1 [h1]
      rw [Polynomial.derivative_add, Polynomial.derivative_C, zero_add,
        Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
        Polynomial.derivative_X, mul_one, hcoeff]
    rw [hderiv, Polynomial.eval_C]
    exact Polynomial.leadingCoeff_ne_zero.mpr (q.ne_zero 1)
  set r : Polynomial.Sequence K :=
    expTokenSequence (fun k ↦ (Polynomial.derivative (q k)).eval 0) hc0 hc1
  have hr : IsToken r := isToken_expTokenSequence _ hc0 hc1
  have hrderiv : ∀ k, (Polynomial.derivative (r k)).eval 0 = (Polynomial.derivative (q k)).eval 0 :=
    derivative_eval_zero_expTokenSequence _ hc0 hc1
  change q n = r n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => rw [isToken_zero_eq_one hq, isToken_zero_eq_one hr]
    | succ m =>
      have hdiff_deriv : Polynomial.derivative (q (m + 1) - r (m + 1)) = 0 := by
        apply Polynomial.funext
        intro x
        rw [Polynomial.derivative_sub, Polynomial.eval_sub, Polynomial.eval_zero,
          isToken_derivative_eval hq, isToken_derivative_eval hr]
        rw [sub_eq_zero]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkm : k ≤ m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [hrderiv k]
        cases k with
        | zero => simp [hc0]
        | succ k' =>
          have hlt : m + 1 - (k' + 1) < m + 1 := by omega
          rw [ih _ hlt]
      have ha := Polynomial.eq_C_of_derivative_eq_zero hdiff_deriv
      have ha0 : (q (m + 1) - r (m + 1)).coeff 0 = 0 := by
        have h0 := congrArg (Polynomial.eval (0 : K)) ha
        rw [Polynomial.eval_sub, isToken_eval_zero_of_pos hq (Nat.succ_pos m),
          isToken_eval_zero_of_pos hr (Nat.succ_pos m), sub_self, Polynomial.eval_C] at h0
        exact h0.symm
      rw [ha0, map_zero] at ha
      exact sub_eq_zero.mp ha

/-- Rota's exponential generating function theorem: for any token `q` over a characteristic-zero
field, `∑_n q_n(x) T^n = exp(x · ∑_k q_k'(0) T^k)`. -/
theorem tokenGenFun_eq_subst_exp {K : Type*} [Field K] [CharZero K]
    {q : Polynomial.Sequence K} (hq : IsToken q) (x : K) :
    tokenGenFun q x =
      PowerSeries.subst (x • tokenHamiltonianSeries q) (PowerSeries.exp K) := by
  have hconst : PowerSeries.constantCoeff (x • tokenHamiltonianSeries q) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, map_smul,
      PowerSeries.coeff_zero_eq_constantCoeff,
      constantCoeff_tokenHamiltonianSeries hq, smul_zero]
  have hsub : PowerSeries.HasSubst (x • tokenHamiltonianSeries q) :=
    PowerSeries.HasSubst.of_constantCoeff_zero hconst
  ext n
  rw [coeff_tokenGenFun, isToken_eq_expTokenSequence hq n, eval_expTokenPoly]
  change _ = MvPowerSeries.coeff (Finsupp.single () n)
    (PowerSeries.subst (x • tokenHamiltonianSeries q) (PowerSeries.exp K))
  rw [PowerSeries.coeff_subst hsub]
  change _ = ∑ᶠ d : ℕ, PowerSeries.coeff d (PowerSeries.exp K) •
    PowerSeries.coeff n ((x • tokenHamiltonianSeries q) ^ d)
  have hfin :
      (∑ᶠ d : ℕ, PowerSeries.coeff d (PowerSeries.exp K) •
          PowerSeries.coeff n ((x • tokenHamiltonianSeries q) ^ d)) =
        ∑ d ∈ Finset.range (n + 1),
          PowerSeries.coeff d (PowerSeries.exp K) •
            PowerSeries.coeff n ((x • tokenHamiltonianSeries q) ^ d) := by
    apply finsum_eq_sum_of_support_subset
    intro d hd
    rw [Finset.mem_coe, Finset.mem_range]
    by_contra hge
    have hlt : n < d := by omega
    simp only [Function.mem_support, ne_eq] at hd
    exact hd (by rw [coeff_pow_eq_zero_of_lt hconst hlt, smul_zero])
  rw [hfin]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [PowerSeries.coeff_exp, smul_pow, map_smul, smul_eq_mul, smul_eq_mul]
  change ((d.factorial : K)⁻¹ * PowerSeries.coeff n (tokenHamiltonianSeries q ^ d)) * x ^ d =
    algebraMap ℚ K (1 / (d.factorial : ℚ)) *
      (x ^ d * PowerSeries.coeff n (tokenHamiltonianSeries q ^ d))
  have halg : (algebraMap ℚ K) (1 / (d.factorial : ℚ)) = (d.factorial : K)⁻¹ := by
    rw [one_div, map_inv₀, map_natCast]
  rw [halg]
  ring

/-! ### Classical polynomial sequences of binomial type -/

/-- The power monomial sequence `n ↦ X^n`. -/
noncomputable def monomialBinomialSeq (R : Type*) [Semiring R] [Nontrivial R] :
    Polynomial.Sequence R where
  elems' n := Polynomial.X ^ n
  degree_eq' n := Polynomial.degree_X_pow n

@[simp]
theorem monomialBinomialSeq_apply (R : Type*) [Semiring R] [Nontrivial R] (n : ℕ) :
    monomialBinomialSeq R n = Polynomial.X ^ n := by
  rfl

/-- Power monomials `X^n` form a polynomial sequence of binomial type. -/
theorem isBinomialType_monomial (R : Type*) [CommSemiring R] [Nontrivial R] :
    IsBinomialType (monomialBinomialSeq R) := by
  intro n x y
  simp only [monomialBinomialSeq_apply, Polynomial.eval_pow, Polynomial.eval_X]
  rw [add_pow]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

private theorem monic_descPochhammer (R : Type*) [CommRing R] (n : ℕ) :
    (descPochhammer R n).Monic := by
  induction n with
  | zero => simp [Polynomial.monic_one]
  | succ n ih =>
    rw [descPochhammer_succ_right]
    exact ih.mul (Polynomial.monic_X_sub_C _)

private theorem monic_ascPochhammer (R : Type*) [CommRing R] (n : ℕ) :
    (ascPochhammer R n).Monic := by
  induction n with
  | zero => simp [Polynomial.monic_one]
  | succ n ih =>
    rw [ascPochhammer_succ_right]
    exact ih.mul (Polynomial.monic_X_add_C _)

/-- The falling factorial sequence `n ↦ descPochhammer R n` (`x(x-1)⋯(x-n+1)`). -/
noncomputable def fallingFactorialBinomialSeq (R : Type*) [CommRing R] [IsDomain R] :
    Polynomial.Sequence R where
  elems' n := descPochhammer R n
  degree_eq' n := by
    rw [Polynomial.degree_eq_natDegree (monic_descPochhammer R n).ne_zero,
      descPochhammer_natDegree]

@[simp]
theorem fallingFactorialBinomialSeq_apply (R : Type*) [CommRing R] [IsDomain R] (n : ℕ) :
    fallingFactorialBinomialSeq R n = descPochhammer R n := by
  rfl

/-- Falling factorials `descPochhammer R n` form a polynomial sequence of binomial type
(Chu–Vandermonde identity). -/
theorem isBinomialType_fallingFactorial (R : Type*) [CommRing R] [IsDomain R] :
    IsBinomialType (fallingFactorialBinomialSeq R) := by
  intro n
  induction n with
  | zero =>
    intro x y
    simp
  | succ n ih =>
    intro x y
    simp only [fallingFactorialBinomialSeq_apply] at ih ⊢
    simp only [descPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_natCast]
    rw [ih x y, Finset.sum_mul]
    have hsplit :
        ∑ k ∈ Finset.range (n + 1),
          (n.choose k : R) * (descPochhammer R k).eval x * (descPochhammer R (n - k)).eval y *
            (x + y - (n : R)) =
        (∑ k ∈ Finset.range (n + 1),
          (n.choose k : R) * (descPochhammer R (k + 1)).eval x *
            (descPochhammer R (n - k)).eval y) +
        (∑ k ∈ Finset.range (n + 1),
          (n.choose k : R) * (descPochhammer R k).eval x *
            (descPochhammer R (n - k + 1)).eval y) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      simp only [descPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_natCast]
      have hn : (n : R) = (k : R) + ((n - k : ℕ) : R) := by
        rw [← Nat.cast_add, Nat.add_sub_of_le hkn]
      rw [hn]
      ring
    rw [hsplit]
    have hshift :
        ∑ k ∈ Finset.range (n + 1),
          (n.choose k : R) * (descPochhammer R (k + 1)).eval x *
            (descPochhammer R (n - k)).eval y =
        ∑ k ∈ Finset.range (n + 2),
          (if k = 0 then (0 : R) else (n.choose (k - 1) : R)) *
            (descPochhammer R k).eval x * (descPochhammer R (n + 1 - k)).eval y := by
      conv_rhs => rw [Finset.sum_range_succ']
      simp only [↓reduceIte, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_succ, Nat.sub_zero]
    have hextend :
        ∑ k ∈ Finset.range (n + 1),
          (n.choose k : R) * (descPochhammer R k).eval x *
            (descPochhammer R (n - k + 1)).eval y =
        ∑ k ∈ Finset.range (n + 2),
          (if k = n + 1 then (0 : R) else (n.choose k : R)) *
            (descPochhammer R k).eval x * (descPochhammer R (n + 1 - k)).eval y := by
      conv_rhs => rw [Finset.sum_range_succ]
      simp only [↓reduceIte, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hne : k ≠ n + 1 := by omega
      have hsub : n + 1 - k = n - k + 1 := by omega
      simp only [hne, ↓reduceIte, hsub]
    rw [hshift, hextend, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    cases k with
    | zero => simp
    | succ k' =>
      by_cases hlast : k' = n
      · subst hlast; simp
      · have hne : k' + 1 ≠ n + 1 := by omega
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, hne]
        rw [← add_mul, ← add_mul]
        congr 2
        rw [← Nat.cast_add, Nat.choose_succ_succ]

/-- The rising factorial sequence `n ↦ ascPochhammer R n` (`x(x+1)⋯(x+n-1)`). -/
noncomputable def risingFactorialBinomialSeq (R : Type*) [CommRing R] [IsDomain R] :
    Polynomial.Sequence R where
  elems' n := ascPochhammer R n
  degree_eq' n := by
    rw [Polynomial.degree_eq_natDegree (monic_ascPochhammer R n).ne_zero,
      ascPochhammer_natDegree]

@[simp]
theorem risingFactorialBinomialSeq_apply (R : Type*) [CommRing R] [IsDomain R] (n : ℕ) :
    risingFactorialBinomialSeq R n = ascPochhammer R n := by
  rfl

/-- Rising factorials `ascPochhammer R n` form a polynomial sequence of binomial type. -/
theorem isBinomialType_risingFactorial (R : Type*) [CommRing R] [IsDomain R] :
    IsBinomialType (risingFactorialBinomialSeq R) := by
  intro n
  induction n with
  | zero =>
    intro x y
    simp
  | succ n ih =>
    intro x y
    simp only [risingFactorialBinomialSeq_apply] at ih ⊢
    simp only [ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_natCast]
    rw [ih x y, Finset.sum_mul]
    have hsplit :
        ∑ k ∈ Finset.range (n + 1),
          (n.choose k : R) * (ascPochhammer R k).eval x * (ascPochhammer R (n - k)).eval y *
            (x + y + (n : R)) =
        (∑ k ∈ Finset.range (n + 1),
          (n.choose k : R) * (ascPochhammer R (k + 1)).eval x *
            (ascPochhammer R (n - k)).eval y) +
        (∑ k ∈ Finset.range (n + 1),
          (n.choose k : R) * (ascPochhammer R k).eval x *
            (ascPochhammer R (n - k + 1)).eval y) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      simp only [ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_natCast]
      have hn : (n : R) = (k : R) + ((n - k : ℕ) : R) := by
        rw [← Nat.cast_add, Nat.add_sub_of_le hkn]
      rw [hn]
      ring
    rw [hsplit]
    have hshift :
        ∑ k ∈ Finset.range (n + 1),
          (n.choose k : R) * (ascPochhammer R (k + 1)).eval x *
            (ascPochhammer R (n - k)).eval y =
        ∑ k ∈ Finset.range (n + 2),
          (if k = 0 then (0 : R) else (n.choose (k - 1) : R)) *
            (ascPochhammer R k).eval x * (ascPochhammer R (n + 1 - k)).eval y := by
      conv_rhs => rw [Finset.sum_range_succ']
      simp only [↓reduceIte, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_succ, Nat.sub_zero]
    have hextend :
        ∑ k ∈ Finset.range (n + 1),
          (n.choose k : R) * (ascPochhammer R k).eval x *
            (ascPochhammer R (n - k + 1)).eval y =
        ∑ k ∈ Finset.range (n + 2),
          (if k = n + 1 then (0 : R) else (n.choose k : R)) *
            (ascPochhammer R k).eval x * (ascPochhammer R (n + 1 - k)).eval y := by
      conv_rhs => rw [Finset.sum_range_succ]
      simp only [↓reduceIte, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hne : k ≠ n + 1 := by omega
      have hsub : n + 1 - k = n - k + 1 := by omega
      simp only [hne, ↓reduceIte, hsub]
    rw [hshift, hextend, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    cases k with
    | zero => simp
    | succ k' =>
      by_cases hlast : k' = n
      · subst hlast; simp
      · have hne : k' + 1 ≠ n + 1 := by omega
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, hne]
        rw [← add_mul, ← add_mul]
        congr 2
        rw [← Nat.cast_add, Nat.choose_succ_succ]

/-- The Abel polynomial `A_0(X) = 1`, `A_n(X) = X (X - a n)^(n - 1)` for `n ≥ 1`. -/
noncomputable def abelPoly {R : Type*} [CommRing R] (a : R) : ℕ → R[X]
  | 0 => 1
  | n + 1 => Polynomial.X * (Polynomial.X - Polynomial.C (a * (n + 1 : R))) ^ n

/-- The Abel polynomial sequence of parameter `a`. -/
noncomputable def abelBinomialSeq {R : Type*} [CommRing R] [IsDomain R] (a : R) :
    Polynomial.Sequence R where
  elems' := abelPoly a
  degree_eq' n := by
    cases n with
    | zero => simp [abelPoly]
    | succ n =>
      have hmonic : ((Polynomial.X : R[X]) - Polynomial.C (a * (n + 1 : R))).Monic :=
        Polynomial.monic_X_sub_C _
      have hpow : ((Polynomial.X : R[X]) - Polynomial.C (a * (n + 1 : R))) ^ n ≠ 0 :=
        (hmonic.pow n).ne_zero
      rw [abelPoly, Polynomial.degree_mul, Polynomial.degree_X,
        Polynomial.degree_eq_natDegree hpow, hmonic.natDegree_pow,
        Polynomial.natDegree_X_sub_C, mul_one]
      norm_cast
      omega

@[simp]
theorem abelBinomialSeq_apply {R : Type*} [CommRing R] [IsDomain R] (a : R) (n : ℕ) :
    abelBinomialSeq a n = abelPoly a n := by
  rfl

private theorem derivative_abelPoly_comp_add {K : Type*} [Field K] [CharZero K] (a : K) (n : ℕ) :
    (Polynomial.derivative (abelPoly a (n + 1))).comp (Polynomial.X + Polynomial.C a) =
      ((n + 1 : ℕ) : K) • abelPoly a n := by
  cases n with
  | zero =>
    simp [abelPoly]
  | succ n =>
    simp only [abelPoly, Polynomial.derivative_mul, Polynomial.derivative_X, one_mul,
      Polynomial.derivative_pow, Polynomial.derivative_sub, Polynomial.derivative_C, sub_zero,
      mul_one, Nat.add_sub_cancel]
    have hfactor :
        (Polynomial.X - Polynomial.C (a * ((n + 1 : ℕ) + 1 : K))) ^ (n + 1) +
          Polynomial.X *
            (Polynomial.C ((n + 1 : ℕ) : K) *
              (Polynomial.X - Polynomial.C (a * ((n + 1 : ℕ) + 1 : K))) ^ n) =
        (((n + 1 : ℕ) + 1 : K[X]) * (Polynomial.X - Polynomial.C a)) *
          (Polynomial.X - Polynomial.C (a * ((n + 1 : ℕ) + 1 : K))) ^ n := by
      rw [pow_succ]
      simp only [map_mul, map_add, map_natCast, map_one]
      ring
    rw [hfactor]
    simp only [Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.sub_comp, Polynomial.X_comp,
      Polynomial.C_comp, Polynomial.add_comp, Polynomial.natCast_comp, Polynomial.one_comp]
    have h1 : Polynomial.X + Polynomial.C a - Polynomial.C a = (Polynomial.X : K[X]) := by ring
    have h2 :
        Polynomial.X + Polynomial.C a - Polynomial.C (a * ((n + 1 : ℕ) + 1 : K)) =
          Polynomial.X - Polynomial.C (a * (n + 1 : K)) := by
      rw [show a * ((n + 1 : ℕ) + 1 : K) = a * (n + 1 : K) + a by push_cast; ring, map_add]
      ring
    rw [h1, h2]
    rw [show (((n + 1 : ℕ) + 1 : K[X])) = Polynomial.C (((n + 1 + 1 : ℕ) : K)) by
      rw [map_natCast]; push_cast; rfl]
    rw [Polynomial.C_mul', smul_mul_assoc]

private theorem choose_succ_mul (n k : ℕ) :
    (n + 1).choose (k + 1) * (k + 1) = (n + 1) * n.choose k := by
  rcases Nat.lt_or_ge n k with hlt | hle
  · rw [Nat.choose_eq_zero_of_lt (Nat.succ_lt_succ hlt), Nat.choose_eq_zero_of_lt hlt,
      zero_mul, mul_zero]
  · have hpos : 0 < k.factorial * (n - k).factorial :=
      Nat.mul_pos (Nat.factorial_pos k) (Nat.factorial_pos (n - k))
    apply Nat.mul_right_cancel hpos
    have h1 := Nat.choose_mul_factorial_mul_factorial (Nat.succ_le_succ hle)
    have h2 := Nat.choose_mul_factorial_mul_factorial hle
    rw [Nat.succ_sub_succ] at h1
    calc
      (n + 1).choose (k + 1) * (k + 1) * (k.factorial * (n - k).factorial)
          = (n + 1).choose (k + 1) * (k + 1).factorial * (n - k).factorial := by
        rw [Nat.factorial_succ]; ring
      _ = (n + 1).factorial := h1
      _ = (n + 1) * n.factorial := Nat.factorial_succ n
      _ = (n + 1) * (n.choose k * k.factorial * (n - k).factorial) := by rw [h2]
      _ = (n + 1) * n.choose k * (k.factorial * (n - k).factorial) := by ring

/-- Abel polynomials `A_n(x) = x(x - an)^(n-1)` form a polynomial sequence of binomial type
(Abel's binomial theorem). -/
theorem isBinomialType_abel {K : Type*} [Field K] [CharZero K] (a : K) :
    IsBinomialType (abelBinomialSeq a) := by
  intro n
  induction n with
  | zero =>
    intro x y
    simp [abelPoly]
  | succ n ih =>
    intro x y
    set F : K[X] :=
      (∑ k ∈ Finset.range (n + 2),
        ((n + 1).choose k : K) • C ((abelPoly a (n + 1 - k)).eval y) * abelPoly a k) -
      (abelPoly a (n + 1)).comp (X + C y)
    have hderiv_shift : (Polynomial.derivative F).comp (X + C a) = 0 := by
      simp only [F, Polynomial.derivative_sub, Polynomial.sub_comp, map_sum]
      rw [Polynomial.derivative_comp, Polynomial.derivative_add, Polynomial.derivative_X,
        Polynomial.derivative_C, add_zero, one_mul, Polynomial.comp_assoc,
        show ((X : K[X]) + C y).comp (X + C a) = (X + C a).comp (X + C y) by
          simp [Polynomial.add_comp]; ring]
      rw [← Polynomial.comp_assoc, derivative_abelPoly_comp_add]
      have hsum_comp :
          (∑ k ∈ Finset.range (n + 2),
              Polynomial.derivative
                (((n + 1).choose k : K) • C ((abelPoly a (n + 1 - k)).eval y) *
                  abelPoly a k)).comp (X + C a) =
            ∑ k ∈ Finset.range (n + 2),
              (Polynomial.derivative
                (((n + 1).choose k : K) • C ((abelPoly a (n + 1 - k)).eval y) *
                  abelPoly a k)).comp (X + C a) :=
        map_sum (Polynomial.compRingHom (X + C a)) _ _
      rw [hsum_comp, Finset.sum_range_succ']
      have h0term :
          (Polynomial.derivative
            (((n + 1).choose 0 : K) • C ((abelPoly a (n + 1 - 0)).eval y) *
              abelPoly a 0)).comp (X + C a) = 0 := by
        have hbase : abelPoly a 0 = 1 := rfl
        rw [hbase, mul_one, Polynomial.derivative_smul, Polynomial.derivative_C, smul_zero,
          Polynomial.zero_comp]
      rw [h0term, add_zero]
      have hterm :
          ∑ k ∈ Finset.range (n + 1),
            (Polynomial.derivative
              (((n + 1).choose (k + 1) : K) • C ((abelPoly a (n + 1 - (k + 1))).eval y) *
                abelPoly a (k + 1))).comp (X + C a) =
          (((n + 1 : ℕ) : K) •
            ∑ k ∈ Finset.range (n + 1),
              ((n.choose k : K) • C ((abelPoly a (n - k)).eval y) * abelPoly a k)) := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Nat.succ_sub_succ]
        rw [Polynomial.derivative_mul, Polynomial.derivative_smul, Polynomial.derivative_C,
          smul_zero, zero_mul, zero_add, Polynomial.mul_comp, Polynomial.smul_comp,
          Polynomial.C_comp, derivative_abelPoly_comp_add]
        have hchoose : ((n + 1).choose (k + 1) : K) * ((k + 1 : ℕ) : K) =
            ((n + 1 : ℕ) : K) * (n.choose k : K) := by
          exact_mod_cast choose_succ_mul n k
        simp only [Polynomial.smul_eq_C_mul]
        rw [show C ((n + 1).choose (k + 1) : K) * C ((abelPoly a (n - k)).eval y) *
            (C ((k + 1 : ℕ) : K) * abelPoly a k) =
          C (((n + 1).choose (k + 1) : K) * ((k + 1 : ℕ) : K)) *
            (C ((abelPoly a (n - k)).eval y) * abelPoly a k) by rw [map_mul]; ring]
        rw [hchoose, map_mul]
        ring
      rw [hterm, sub_eq_zero, Polynomial.smul_comp]
      congr 1
      apply Polynomial.funext
      intro z
      rw [eval_sum_eq]
      simp only [Polynomial.eval_mul, Polynomial.eval_smul, Polynomial.eval_C,
        Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, smul_eq_mul]
      have hih := ih z y
      simp only [abelBinomialSeq_apply] at hih
      rw [hih]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    have hderiv : Polynomial.derivative F = 0 := by
      have h := congrArg (fun p ↦ p.comp (X - C a)) hderiv_shift
      rw [Polynomial.zero_comp, Polynomial.comp_assoc,
        show ((X : K[X]) + C a).comp (X - C a) = X by simp [Polynomial.add_comp],
        Polynomial.comp_X] at h
      exact h
    have hc0 := Polynomial.eq_C_of_derivative_eq_zero hderiv
    have hc0_zero : F.coeff 0 = 0 := by
      have hev := congrArg (Polynomial.eval (0 : K)) hc0
      rw [Polynomial.eval_C] at hev
      rw [← hev]
      simp only [F, Polynomial.eval_sub]
      rw [eval_sum_eq]
      simp only [Polynomial.eval_mul, Polynomial.eval_smul, Polynomial.eval_C,
        Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, zero_add, smul_eq_mul]
      rw [Finset.sum_range_succ']
      simp only [abelPoly, Polynomial.eval_one, mul_one, Nat.choose_zero_right, Nat.cast_one,
        Nat.sub_zero, one_mul, Polynomial.eval_mul, Polynomial.eval_X, zero_mul, mul_zero,
        Finset.sum_const_zero, zero_add, sub_self]
    rw [hc0_zero, map_zero] at hc0
    have hev := congrArg (Polynomial.eval x) hc0
    simp only [F, Polynomial.eval_sub] at hev
    rw [eval_sum_eq] at hev
    simp only [Polynomial.eval_mul, Polynomial.eval_smul, Polynomial.eval_C,
      Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_zero,
      smul_eq_mul, sub_eq_zero] at hev
    simp only [abelBinomialSeq_apply]
    rw [← hev]
    refine Finset.sum_congr rfl fun k _ ↦ by ring

/-- The binomial-type Laguerre polynomial sequence `L_0(x) = 1`,
`L_n(x) = ∑_{k=1}^n (n! / k!) C(n - 1, k - 1) (-x)^k` (generated by `exp(-x T / (1 - T))`). -/
noncomputable def laguerreBinomialSeq (K : Type*) [Field K] [CharZero K] : Polynomial.Sequence K :=
  factorialScale (expTokenSequence (fun k ↦ if k = 0 then (0 : K) else -1) rfl (by norm_num))

/-- Binomial-type Laguerre polynomials form a polynomial sequence of binomial type. -/
theorem isBinomialType_laguerre (K : Type*) [Field K] [CharZero K] :
    IsBinomialType (laguerreBinomialSeq K) :=
  (isToken_iff_factorialScale_isBinomialType _).mp (isToken_expTokenSequence _ rfl (by norm_num))

private theorem sum_range_choose_eq (n m : ℕ) :
    ∑ j ∈ Finset.range n, j.choose m = n.choose (m + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, add_comm, Nat.choose_succ_succ]

private theorem coeff_neg_geometric_pow {K : Type*} [Field K] [CharZero K] :
    ∀ (m n : ℕ),
      PowerSeries.coeff n ((PowerSeries.mk (fun k ↦ if k = 0 then (0 : K) else -1)) ^ m) =
        if m = 0 then (if n = 0 then 1 else 0)
        else if m ≤ n then (-1 : K) ^ m * ((n - 1).choose (m - 1) : K) else 0 := by
  intro m
  set h : PowerSeries K := PowerSeries.mk (fun k ↦ if k = 0 then (0 : K) else -1)
  induction m with
  | zero =>
    intro n
    simp [PowerSeries.coeff_one]
  | succ m ih =>
    intro n
    rw [pow_succ, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j ↦ PowerSeries.coeff i (h ^ m) * PowerSeries.coeff j h)]
    cases m with
    | zero =>
      simp only [pow_zero, PowerSeries.coeff_one, Nat.succ_ne_zero, ↓reduceIte,
        Nat.add_sub_cancel]
      cases n with
      | zero => simp [h, PowerSeries.coeff_mk]
      | succ n' =>
        rw [Finset.sum_eq_single 0]
        · simp [h, PowerSeries.coeff_mk]
        · intro k _ hk; simp [hk]
        · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h0
    | succ m' =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      by_cases hle : m' + 2 ≤ n
      · simp only [hle, ↓reduceIte]
        have hsum :
            ∑ k ∈ Finset.range (n + 1),
              PowerSeries.coeff k (h ^ (m' + 1)) * PowerSeries.coeff (n - k) h =
            ∑ k ∈ Finset.Ico (m' + 1) n,
              ((-1 : K) ^ (m' + 1) * ((k - 1).choose m' : K)) * (-1) := by
          have hsub : Finset.Ico (m' + 1) n ⊆ Finset.range (n + 1) := fun k hk ↦
            Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hk; omega)
          rw [← Finset.sum_subset hsub]
          · refine Finset.sum_congr rfl fun k hk ↦ ?_
            rcases Finset.mem_Ico.mp hk with ⟨hk1, hk2⟩
            rw [ih k]
            have hne : n - k ≠ 0 := by omega
            simp [hk1, h, PowerSeries.coeff_mk, hne]
          · intro k hk hnot
            have hk_lt : k < n + 1 := Finset.mem_range.mp hk
            by_cases hk1 : m' + 1 ≤ k
            · have hkn : k = n := by
                simp only [Finset.mem_Ico, not_and, not_lt] at hnot
                have := hnot hk1
                omega
              subst hkn
              simp [h, PowerSeries.coeff_mk]
            · rw [ih k]
              simp [hk1]
        rw [hsum, ← Finset.sum_mul, ← Finset.mul_sum]
        have hshift :
            ∑ k ∈ Finset.Ico (m' + 1) n, ((k - 1).choose m' : K) =
              ∑ j ∈ Finset.range (n - 1), (j.choose m' : K) := by
          have h1 :
              ∑ k ∈ Finset.Ico (m' + 1) n, ((k - 1).choose m' : K) =
                ∑ j ∈ Finset.Ico m' (n - 1), (j.choose m' : K) := by
            refine Finset.sum_bij (fun k _ ↦ k - 1) ?_ ?_ ?_ ?_
            · intro k hk
              rcases Finset.mem_Ico.mp hk with ⟨h1, h2⟩
              exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
            · intro k₁ hk₁ k₂ hk₂ heq
              rcases Finset.mem_Ico.mp hk₁ with ⟨h1, _⟩
              rcases Finset.mem_Ico.mp hk₂ with ⟨h2, _⟩
              omega
            · intro j hj
              rcases Finset.mem_Ico.mp hj with ⟨h1, h2⟩
              exact ⟨j + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
            · intro _ _; rfl
          rw [h1]
          refine Finset.sum_subset (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2) ?_
          intro j hj hnot
          have hlt : j < m' := by
            have := Finset.mem_range.mp hj
            simp only [Finset.mem_Ico, not_and, not_lt] at hnot
            omega
          simp [Nat.choose_eq_zero_of_lt hlt]
        rw [hshift]
        have hhockey : (∑ j ∈ Finset.range (n - 1), (j.choose m' : K)) =
            ((n - 1).choose (m' + 1) : K) := by
          exact_mod_cast sum_range_choose_eq (n - 1) m'
        rw [hhockey]
        ring
      · simp only [hle, ↓reduceIte]
        apply Finset.sum_eq_zero
        intro k hk
        rw [ih k]
        by_cases hk1 : m' + 1 ≤ k
        · have hkn : n - k = 0 := by omega
          simp [hk1, h, PowerSeries.coeff_mk, hkn]
        · simp [hk1]

/-- Closed-form expansion of the binomial-type Laguerre polynomial: for `n ≥ 1`,
`L_n(x) = ∑_{k=1}^n (n! / k!) C(n - 1, k - 1) (-x)^k`. -/
theorem laguerreBinomialSeq_eval_succ (K : Type*) [Field K] [CharZero K] (n : ℕ) (x : K) :
    (laguerreBinomialSeq K (n + 1)).eval x =
      ∑ k ∈ Finset.Ico 1 (n + 2),
        ((n + 1).factorial : K) / (k.factorial : K) * (n.choose (k - 1) : K) * (-x) ^ k := by
  simp only [laguerreBinomialSeq, factorialScale_apply, expTokenSequence_apply,
    Polynomial.eval_smul, smul_eq_mul]
  rw [eval_expTokenPoly, Finset.mul_sum]
  have hsub : Finset.Ico 1 (n + 2) ⊆ Finset.range (n + 2) := fun k hk ↦
    Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    rcases Finset.mem_Ico.mp hk with ⟨hk1, hk2⟩
    have hkn : k ≤ n + 1 := by omega
    rw [coeff_neg_geometric_pow k (n + 1)]
    have hk0 : k ≠ 0 := by omega
    simp only [hk0, ↓reduceIte, hkn, Nat.add_sub_cancel]
    rw [div_eq_mul_inv, show (-x) ^ k = (-1 : K) ^ k * x ^ k by rw [← mul_pow]; simp]
    ring
  · intro k hk hnot
    have hk0 : k = 0 := by
      have := Finset.mem_range.mp hk
      simp only [Finset.mem_Ico, not_and, not_lt] at hnot
      omega
    subst hk0
    rw [coeff_neg_geometric_pow 0 (n + 1)]
    simp

end PaperLib.Algebra
