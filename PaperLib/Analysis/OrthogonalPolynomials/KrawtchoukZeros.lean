/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Data.Finset.Sort
public import Mathlib.FieldTheory.Separable
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import PaperLib.Combinatorics.Krawtchouk.Orthogonality
public import PaperLib.InformationTheory.Coding.LinearProgrammingBound.RealKrawtchouk

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Topology.Algebra.Polynomial

/-!
# Krawtchouk Polynomials over Characteristic-Zero Fields, Real Roots, and Asymptotics

Formalizes the univariate polynomial realization of the $q$-ary Krawtchouk family both over
general fields (`PaperLib.Polynomial.krawtchoukFieldPoly`) via falling-factorial binomial
polynomials `PaperLib.Polynomial.polyChoose` and over `ℝ` (`PaperLib.Polynomial.krawtchoukPoly`),
establishes the exact polynomial bridge `krawtchoukPoly (s : ℝ) N m = krawtchoukFieldPoly ℝ N s m`,
proves point-evaluation identities (`Real.krawtchoukEval`, `Krawtchouk.coeff`, `TauCeti.krawtchouk`,
generating functions, partial sums, binary reflection, and values at `0`, `1`, `n`) and finite
weighted orthogonality, and develops real-rootedness, ordered zeros, Rolle derivative roots, and
the uniform $O(1 / n)$ root asymptotics `(r_n / n) → (q - 1) / q` for `1 < q` and `k ≤ n` under
standard Lean axioms.

## Main definitions

* `PaperLib.Polynomial.polyChoose`: falling-factorial binomial polynomial $\binom{P}{j}$ in `R[X]`.
* `PaperLib.Polynomial.krawtchoukFieldPoly`: $s$-ary Krawtchouk polynomial $K_{m,N,s} \in R[X]$.
* `PaperLib.Polynomial.krawtchoukPoly`: real Krawtchouk polynomial $K_k^{(q, n)} \in \mathbb{R}[X]$.
* `PaperLib.Polynomial.krawtchoukZero`, `PaperLib.Polynomial.krawtchoukSmallestZero`,
  `PaperLib.Polynomial.krawtchoukLargestZero`: ascending real zeros of `krawtchoukPoly q n k`.
* `PaperLib.Polynomial.krawtchoukDerivSmallestZero`: smallest real root of the derivative.
* `PaperLib.Polynomial.krawtchoukRescaledEval`: rescaled evaluation
  `(krawtchoukPoly q n k).eval (n * y) / n ^ k`.

## Main results

* `PaperLib.Polynomial.natDegree_krawtchoukFieldPoly`,
  `PaperLib.Polynomial.coeff_krawtchoukFieldPoly_self`,
  `PaperLib.Polynomial.eval_natCast_krawtchoukFieldPoly_eq_coeff`,
  `PaperLib.Polynomial.eval_natCast_krawtchoukFieldPoly_eq_tauCeti`,
  `PaperLib.Polynomial.eval_zero_krawtchoukFieldPoly`,
  `PaperLib.Polynomial.eval_one_krawtchoukFieldPoly`,
  `PaperLib.Polynomial.sum_choose_mul_krawtchoukFieldPoly`: general-field degree, evaluations, and
  weighted orthogonality.
* `PaperLib.Polynomial.krawtchoukPoly_eq_krawtchoukFieldPoly`,
  `PaperLib.Polynomial.degree_krawtchoukPoly`, `PaperLib.Polynomial.natDegree_krawtchoukPoly`,
  `PaperLib.Polynomial.leadingCoeff_krawtchoukPoly`,
  `PaperLib.Polynomial.eval_natCast_krawtchoukPoly`,
  `PaperLib.Polynomial.eval_natCast_krawtchoukPoly_eq_coeff_gen`,
  `PaperLib.Polynomial.sum_eval_krawtchoukPoly`, `PaperLib.Polynomial.eval_sub_krawtchoukPoly_two`:
  real Krawtchouk bridge, degree, evaluations, generating functions, partial sums, and symmetry.
* `PaperLib.Polynomial.binomialInner_krawtchoukPoly_mul_poly_eq_zero`,
  `PaperLib.Polynomial.splits_krawtchoukPoly`, `PaperLib.Polynomial.separable_krawtchoukPoly`,
  `PaperLib.Polynomial.mem_Ioo_of_mem_roots_krawtchoukPoly`,
  `PaperLib.Polynomial.strictMono_krawtchoukZero`: real splitting, simplicity, and `(0, n)`
  localization.
* `PaperLib.Polynomial.splits_derivative_krawtchoukPoly`,
  `PaperLib.Polynomial.nodup_roots_derivative_krawtchoukPoly`,
  `PaperLib.Polynomial.krawtchoukSmallestZero_lt_krawtchoukDerivSmallestZero`,
  `PaperLib.Polynomial.krawtchoukDerivSmallestZero_lt_krawtchoukLargestZero`: Rolle derivative
  interlacing.
* `PaperLib.Polynomial.abs_krawtchoukRescaledEval_sub_le`,
  `PaperLib.Polynomial.pow_abs_root_div_sub_le_of_mem_roots`,
  `PaperLib.Polynomial.tendsto_krawtchoukZero_div`: uniform $O(1 / n)$ rescaled approximation and
  root limit `(q - 1) / q`.

## References

* G. Szegő, *Orthogonal Polynomials*, Amer. Math. Soc. Colloq. Publ., Vol. 23, 1939,
  `doi:10.1090/coll/023`.
* V. I. Levenshtein, *Krawtchouk polynomials and universal bounds for codes and designs in
  Hamming spaces*, IEEE Trans. Inform. Theory **41** (1995), no. 5, 1303–1321,
  `doi:10.1109/18.412678`.
* I. Krasikov and S. Litsyn, *On integral zeros of Krawtchouk polynomials*, J. Combin. Theory Ser.
  A **74** (1996), no. 1, 71–99, `doi:10.1006/jcta.1996.0038`.
* M. E. H. Ismail, *Classical and Quantum Orthogonal Polynomials in One Variable*, Cambridge
  University Press, 2005, `doi:10.1017/cbo9781107325982`.
* R. Koekoek, P. A. Lesky, and R. F. Swarttouw, *Hypergeometric Orthogonal Polynomials and Their
  q-Analogues*, Springer, 2010, `doi:10.1007/978-3-642-05014-5`.

## Tags

Krawtchouk polynomials, orthogonal polynomials, real roots, Rolle theorem, root asymptotics
-/

public section

open Filter Finset Polynomial
open scoped Nat Polynomial

namespace PaperLib.Polynomial

/-! ### Section 1: Falling-Factorial Binomial and General-Field Krawtchouk Polynomials -/

section PolyChoose

variable {R : Type*} [Field R]

/-- Falling-factorial binomial polynomial $\binom{P}{j} = \frac{1}{j!} P(P - 1)\cdots(P - j + 1)$
in `R[X]`. -/
@[expose]
noncomputable def polyChoose (P : R[X]) (j : ℕ) : R[X] :=
  C (((j ! : ℕ) : R)⁻¹) * (descPochhammer R j).comp P

/-- Definitional unfolding of `PaperLib.Polynomial.polyChoose`. -/
theorem polyChoose_def (P : R[X]) (j : ℕ) :
    polyChoose P j = C (((j ! : ℕ) : R)⁻¹) * (descPochhammer R j).comp P :=
  rfl

/-- At $j = 0$, `polyChoose P 0` is identically $1$. -/
@[simp, grind =]
theorem polyChoose_zero (P : R[X]) : polyChoose P 0 = 1 := by
  simp [polyChoose_def]

private lemma inv_factorial_ne_zero [CharZero R] (j : ℕ) : (((j ! : ℕ) : R)⁻¹) ≠ 0 :=
  inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j))

private lemma natDegree_polyChoose_of_natDegree_one [CharZero R] {P : R[X]}
    (hP : P.natDegree = 1) (j : ℕ) : (polyChoose P j).natDegree = j := by
  rw [polyChoose_def, natDegree_C_mul (inv_factorial_ne_zero j), natDegree_comp,
    descPochhammer_natDegree, hP, mul_one]

private lemma leadingCoeff_polyChoose_of_natDegree_one {P : R[X]}
    (hP : P.natDegree = 1) (j : ℕ) :
    (polyChoose P j).leadingCoeff = (((j ! : ℕ) : R)⁻¹) * P.leadingCoeff ^ j := by
  rw [polyChoose_def, leadingCoeff_mul, leadingCoeff_C,
    leadingCoeff_comp (by rw [hP]; exact Nat.one_ne_zero),
    descPochhammer_natDegree, (monic_descPochhammer R j).leadingCoeff, one_mul]

/-- When a polynomial $P$ evaluates to a natural number $k$ at $x$, `polyChoose P j` evaluates to
the binomial coefficient $\binom{k}{j}$. -/
theorem polyChoose_eval_natCast_of_eval_eq [CharZero R] {P : R[X]} {x : R} {k : ℕ}
    (hx : P.eval x = (k : R)) (j : ℕ) :
    (polyChoose P j).eval x = (k.choose j : R) := by
  rw [polyChoose_def, eval_mul, eval_C, eval_comp, hx, descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, ← mul_assoc,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)), one_mul]

end PolyChoose

section KrawtchoukFieldPoly

variable (R : Type*) [Field R]

/-- Univariate $s$-ary Krawtchouk polynomial of degree $m$ and ambient parameter $N$ over a
field `R`:
$$K_{m,N,s}(X) = \sum_{j=0}^m (-1)^j \binom{X}{j} \binom{N - X}{m - j} (s - 1)^{m - j}.$$ -/
@[expose]
noncomputable def krawtchoukFieldPoly (N s m : ℕ) : R[X] :=
  ∑ j ∈ range (m + 1),
    (-1 : R[X]) ^ j * polyChoose X j *
      polyChoose (C (N : R) - X) (m - j) * C (((s : R) - 1) ^ (m - j))

/-- Definitional unfolding of `PaperLib.Polynomial.krawtchoukFieldPoly`. -/
theorem krawtchoukFieldPoly_def (N s m : ℕ) :
    krawtchoukFieldPoly R N s m =
      ∑ j ∈ range (m + 1),
        (-1 : R[X]) ^ j * polyChoose X j *
          polyChoose (C (N : R) - X) (m - j) * C (((s : R) - 1) ^ (m - j)) :=
  rfl

/-- At $m = 0$, `krawtchoukFieldPoly R N s 0` is identically $1$. -/
@[simp, grind =]
theorem krawtchoukFieldPoly_zero (N s : ℕ) : krawtchoukFieldPoly R N s 0 = 1 := by
  simp [krawtchoukFieldPoly_def]

/-- Explicit linear formula for the degree-$1$ Krawtchouk polynomial over `R`:
$K_{1,N,s}(X) = N(s - 1) - s X$. -/
theorem krawtchoukFieldPoly_one (N s : ℕ) :
    krawtchoukFieldPoly R N s 1 = C ((N : R) * ((s : R) - 1)) - C (s : R) * X := by
  rw [krawtchoukFieldPoly_def, sum_range_succ, sum_range_one]
  simp only [pow_zero, one_mul, tsub_zero, pow_one, mul_one, tsub_self, polyChoose_def,
    Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one, map_one,
    descPochhammer_zero, descPochhammer_one, comp_X, one_comp, C_mul, C_sub, X_comp]
  ring

private lemma natDegree_C_sub_X (N : ℕ) : (C (N : R) - X).natDegree = 1 := by
  rw [show C (N : R) - X = -(X - C (N : R)) by ring, natDegree_neg, natDegree_X_sub_C]

private lemma leadingCoeff_C_sub_X (N : ℕ) : (C (N : R) - X).leadingCoeff = -1 := by
  rw [show C (N : R) - X = -(X - C (N : R)) by ring, leadingCoeff_neg,
    (monic_X_sub_C (N : R)).leadingCoeff]

private lemma natDegree_krawtchoukFieldTerm_le [CharZero R] (N s m j : ℕ) (hj : j ≤ m) :
    ((-1 : R[X]) ^ j * polyChoose X j *
      polyChoose (C (N : R) - X) (m - j) * C (((s : R) - 1) ^ (m - j))).natDegree ≤ m := by
  have h1 : ((-1 : R[X]) ^ j).natDegree ≤ 0 := by
    rw [show (-1 : R[X]) ^ j = C ((-1 : R) ^ j) by simp, natDegree_C]
  have h2 : (polyChoose (X : R[X]) j).natDegree = j :=
    natDegree_polyChoose_of_natDegree_one natDegree_X j
  have h3 : (polyChoose (C (N : R) - X) (m - j)).natDegree = m - j :=
    natDegree_polyChoose_of_natDegree_one (natDegree_C_sub_X R N) (m - j)
  have hterm1 := natDegree_mul_le
    (p := (-1 : R[X]) ^ j * polyChoose X j * polyChoose (C (N : R) - X) (m - j))
    (q := C (((s : R) - 1) ^ (m - j)))
  have hterm2 := natDegree_mul_le (p := (-1 : R[X]) ^ j * polyChoose X j)
    (q := polyChoose (C (N : R) - X) (m - j))
  have hterm3 := natDegree_mul_le (p := (-1 : R[X]) ^ j) (q := polyChoose X j)
  rw [natDegree_C, add_zero] at hterm1; rw [h3] at hterm2; rw [h2] at hterm3; omega

/-- Upper bound $\deg(K_{m,N,s}) \le m$ for all $N, s, m \in \mathbb{N}$. -/
theorem natDegree_krawtchoukFieldPoly_le [CharZero R] (N s m : ℕ) :
    (krawtchoukFieldPoly R N s m).natDegree ≤ m := by
  rw [krawtchoukFieldPoly_def]
  exact natDegree_sum_le_of_forall_le _ _ fun j hj ↦
    natDegree_krawtchoukFieldTerm_le R N s m j (Nat.lt_succ_iff.mp (mem_range.mp hj))

private lemma coeff_krawtchoukFieldTerm_self [CharZero R] (N s m j : ℕ) (hj : j ≤ m) :
    ((-1 : R[X]) ^ j * polyChoose X j *
      polyChoose (C (N : R) - X) (m - j) * C (((s : R) - 1) ^ (m - j))).coeff m =
      (-1 : R) ^ m * (((m ! : ℕ) : R)⁻¹) * (m.choose j : R) * ((s : R) - 1) ^ (m - j) := by
  set P1 : R[X] := polyChoose X j
  set P2 : R[X] := polyChoose (C (N : R) - X) (m - j)
  have hlc1 : P1.leadingCoeff = (((j ! : ℕ) : R)⁻¹) := by
    rw [leadingCoeff_polyChoose_of_natDegree_one natDegree_X j, leadingCoeff_X, one_pow, mul_one]
  have hlc2 : P2.leadingCoeff = (((((m - j)! : ℕ) : R)⁻¹)) * (-1 : R) ^ (m - j) := by
    rw [leadingCoeff_polyChoose_of_natDegree_one (natDegree_C_sub_X R N) (m - j),
      leadingCoeff_C_sub_X R N]
  have hne1 : P1 ≠ 0 := leadingCoeff_ne_zero.mp (by rw [hlc1]; exact inv_factorial_ne_zero j)
  have hne2 : P2 ≠ 0 := leadingCoeff_ne_zero.mp (by
    rw [hlc2]; exact mul_ne_zero (inv_factorial_ne_zero (m - j)) (pow_ne_zero _ (by norm_num)))
  have hdeg12 : (P1 * P2).natDegree = m := by
    rw [natDegree_mul hne1 hne2, natDegree_polyChoose_of_natDegree_one natDegree_X j,
      natDegree_polyChoose_of_natDegree_one (natDegree_C_sub_X R N) (m - j)]; omega
  have hcoeff12 : (P1 * P2).coeff m = P1.leadingCoeff * P2.leadingCoeff := by
    rw [← hdeg12, coeff_natDegree, leadingCoeff_mul]
  have hrew : (-1 : R[X]) ^ j * P1 * P2 * C (((s : R) - 1) ^ (m - j)) =
      C ((-1 : R) ^ j * ((s : R) - 1) ^ (m - j)) * (P1 * P2) := by
    rw [show (-1 : R[X]) ^ j = C ((-1 : R) ^ j) by simp, C_mul]; ring
  have hch : (((m ! : ℕ) : R)⁻¹) * (m.choose j : R) =
      (((j ! : ℕ) : R)⁻¹) * ((((m - j)! : ℕ) : R)⁻¹) := by
    have hfac : (m.choose j : R) * ((j ! : ℕ) : R) * (((m - j)! : ℕ) : R) = ((m ! : ℕ) : R) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hj
    field_simp [Nat.cast_ne_zero.mpr m.factorial_ne_zero,
      Nat.cast_ne_zero.mpr j.factorial_ne_zero, Nat.cast_ne_zero.mpr (m - j).factorial_ne_zero]
    linear_combination hfac
  have hsign : (-1 : R) ^ j * (-1 : R) ^ (m - j) = (-1 : R) ^ m := by
    rw [← pow_add, Nat.add_sub_of_le hj]
  rw [hrew, coeff_C_mul, hcoeff12, hlc1, hlc2]
  rw [show (-1 : R) ^ j * ((s : R) - 1) ^ (m - j) *
      ((((j ! : ℕ) : R)⁻¹) * (((((m - j)! : ℕ) : R)⁻¹) * (-1 : R) ^ (m - j))) =
    ((-1 : R) ^ j * (-1 : R) ^ (m - j)) *
      ((((j ! : ℕ) : R)⁻¹) * ((((m - j)! : ℕ) : R)⁻¹)) * ((s : R) - 1) ^ (m - j) by ring,
    hsign, ← hch]; ring

/-- Coefficient of $X^m$ in $K_{m,N,s}(X)$:
`coeff (krawtchoukFieldPoly R N s m) m = (-1)^m * (m!)⁻¹ * s^m`. -/
theorem coeff_krawtchoukFieldPoly_self [CharZero R] (N s m : ℕ) :
    (krawtchoukFieldPoly R N s m).coeff m = (-1 : R) ^ m * (((m ! : ℕ) : R)⁻¹) * (s : R) ^ m := by
  rw [krawtchoukFieldPoly_def, finsetSum_coeff]
  have hsum :
      (∑ j ∈ range (m + 1),
        ((-1 : R[X]) ^ j * polyChoose X j *
          polyChoose (C (N : R) - X) (m - j) * C (((s : R) - 1) ^ (m - j))).coeff m) =
      (-1 : R) ^ m * (((m ! : ℕ) : R)⁻¹) *
        ∑ j ∈ range (m + 1), (1 : R) ^ j * ((s : R) - 1) ^ (m - j) * (m.choose j : R) := by
    rw [mul_sum]
    refine sum_congr rfl fun j hj ↦ ?_
    rw [coeff_krawtchoukFieldTerm_self R N s m j (Nat.lt_succ_iff.mp (mem_range.mp hj))]; ring
  rw [hsum, ← add_pow (1 : R) ((s : R) - 1) m]; ring

/-- Exact degree of $K_{m,N,s}(X)$: whenever $s \ne 0$, $\deg(K_{m,N,s}) = m$. -/
theorem natDegree_krawtchoukFieldPoly [CharZero R] (N : ℕ) {s : ℕ} (hs : s ≠ 0) (m : ℕ) :
    (krawtchoukFieldPoly R N s m).natDegree = m := by
  refine le_antisymm (natDegree_krawtchoukFieldPoly_le R N s m) (le_natDegree_of_ne_zero ?_)
  rw [coeff_krawtchoukFieldPoly_self]
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) (inv_factorial_ne_zero m))
    (pow_ne_zero _ (Nat.cast_ne_zero.mpr hs))

/-- Whenever $s \ne 0$, $K_{m,N,s}(X)$ is a nonzero polynomial in `R[X]`. -/
theorem krawtchoukFieldPoly_ne_zero [CharZero R] (N : ℕ) {s : ℕ} (hs : s ≠ 0) (m : ℕ) :
    krawtchoukFieldPoly R N s m ≠ 0 := by
  intro h0
  have hcoef := congrArg (fun P : R[X] ↦ P.coeff m) h0
  rw [coeff_krawtchoukFieldPoly_self, Polynomial.coeff_zero] at hcoef
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) (inv_factorial_ne_zero m))
    (pow_ne_zero _ (Nat.cast_ne_zero.mpr hs)) hcoef

/-- For every integer point $x \le N$, `krawtchoukFieldPoly R N s m` agrees with
`Krawtchouk.coeff` at $(\lambda, p, q) = (1, 1, s - 1)$. -/
theorem eval_natCast_krawtchoukFieldPoly_eq_coeff [CharZero R] (N s m : ℕ) {x : ℕ}
    (hx : x ≤ N) :
    (krawtchoukFieldPoly R N s m).eval (x : R) =
      Krawtchouk.coeff (1 : R) 1 ((s : R) - 1) m x N := by
  rw [krawtchoukFieldPoly_def, ← coe_evalRingHom, map_sum, Krawtchouk.coeff_def, one_pow, one_mul]
  refine sum_congr rfl fun j _ ↦ ?_
  have hx_eval : (X : R[X]).eval (x : R) = (x : R) := eval_X
  have hnx_eval : (C (N : R) - X).eval (x : R) = ((N - x : ℕ) : R) := by
    simp [Nat.cast_sub hx]
  simp only [coe_evalRingHom, eval_mul, eval_pow, eval_neg, eval_one, eval_C]
  rw [polyChoose_eval_natCast_of_eval_eq hx_eval j,
    polyChoose_eval_natCast_of_eval_eq hnx_eval (m - j), one_pow, mul_one]; ring

/-- For every integer point $x \le N$, `krawtchoukFieldPoly R N s m` agrees with
`TauCeti.krawtchouk`. -/
theorem eval_natCast_krawtchoukFieldPoly_eq_tauCeti [CharZero R] (N s m : ℕ) {x : ℕ}
    (hx : x ≤ N) :
    (krawtchoukFieldPoly R N s m).eval (x : R) = (TauCeti.krawtchouk s N m x : R) := by
  rw [eval_natCast_krawtchoukFieldPoly_eq_coeff R N s m hx, Krawtchouk.tauCeti_cast_eq_coeff]

/-- Evaluation at $0$: $K_{m,N,s}(0) = \binom{N}{m}(s - 1)^m$. -/
theorem eval_zero_krawtchoukFieldPoly [CharZero R] (N s m : ℕ) :
    (krawtchoukFieldPoly R N s m).eval 0 = (N.choose m : R) * ((s : R) - 1) ^ m := by
  have h := eval_natCast_krawtchoukFieldPoly_eq_coeff R N s m (Nat.zero_le N)
  rw [Nat.cast_zero] at h
  rw [h, Krawtchouk.coeff_def, one_pow, one_mul, Nat.sub_zero, sum_eq_single 0]
  · simp
  · intro j _ hj0; rw [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hj0)]; simp
  · intro h0; exact absurd (mem_range.mpr (Nat.succ_pos m)) h0

/-- Evaluation at $1$ for $1 \le N$ and $1 \le m$:
$K_{m,N,s}(1) = \binom{N - 1}{m}(s - 1)^m - \binom{N - 1}{m - 1}(s - 1)^{m - 1}$. -/
theorem eval_one_krawtchoukFieldPoly [CharZero R] {N s m : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m) :
    (krawtchoukFieldPoly R N s m).eval 1 =
      ((N - 1).choose m : R) * ((s : R) - 1) ^ m -
        ((N - 1).choose (m - 1) : R) * ((s : R) - 1) ^ (m - 1) := by
  have h := eval_natCast_krawtchoukFieldPoly_eq_coeff R N s m hN
  rw [Nat.cast_one] at h
  rw [h, Krawtchouk.coeff_def, one_pow, one_mul]
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hm)
  rw [sum_range_succ', sum_range_succ']
  have hzero :
      (∑ x ∈ range m',
        ((N - 1).choose (m' + 1 - (x + 2)) : R) * (Nat.choose 1 (x + 2) : R) *
          (-1 : R) ^ (x + 2) * (1 : R) ^ (x + 2) * ((s : R) - 1) ^ (m' + 1 - (x + 2))) = 0 := by
    refine sum_eq_zero fun x _ ↦ ?_
    rw [Nat.choose_eq_zero_of_lt (by omega : 1 < x + 2)]; simp
  rw [hzero]
  simp only [Nat.choose_zero_right, Nat.choose_self, Nat.sub_zero,
    Nat.cast_one, pow_zero, pow_one, mul_one, zero_add]; ring

/-- Weighted finite orthogonality of `krawtchoukFieldPoly R N s m` on `Fin (N + 1)` when
$s \ne 0$:
$$\sum_{j=0}^N \binom{N}{j} (s - 1)^j K_{m,N,s}(j) K_{k,N,s}(j) =
  \delta_{mk} s^N \binom{N}{m} (s - 1)^m.$$ -/
theorem sum_choose_mul_krawtchoukFieldPoly [CharZero R] (N : ℕ) {s : ℕ} (hs : s ≠ 0)
    (m k : Fin (N + 1)) :
    (∑ j : Fin (N + 1),
      (N.choose (j : ℕ) : R) * ((s : R) - 1) ^ (j : ℕ) *
        (krawtchoukFieldPoly R N s (m : ℕ)).eval (j : R) *
        (krawtchoukFieldPoly R N s (k : ℕ)).eval (j : R)) =
      if m = k then (s : R) ^ N * (N.choose (m : ℕ) : R) * ((s : R) - 1) ^ (m : ℕ) else 0 := by
  have hsR : (s : R) ≠ 0 := Nat.cast_ne_zero.mpr hs
  let p : R := (s : R)⁻¹
  let q : R := ((s : R) - 1) * (s : R)⁻¹
  have hpq : p + q = 1 := by dsimp [p, q]; field_simp [hsR]; ring
  have horth := Krawtchouk.binomialInner_coeff (1 : R) m k hpq
  rw [Krawtchouk.binomialInner_def, Krawtchouk.binomialExpectation_def] at horth
  have hcoeff_rel (n j : ℕ) (hj : j ≤ N) :
      Krawtchouk.coeff (1 : R) p q n j N =
        (s : R)⁻¹ ^ n * (krawtchoukFieldPoly R N s n).eval (j : R) := by
    rw [eval_natCast_krawtchoukFieldPoly_eq_coeff R N s n hj,
      Krawtchouk.coeff_def, Krawtchouk.coeff_def]
    simp only [one_pow, one_mul, mul_sum]
    refine sum_congr rfl fun i hi ↦ ?_
    have him : i ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hi)
    dsimp [p, q]
    rw [show (s : R)⁻¹ ^ n = (s : R)⁻¹ ^ i * (s : R)⁻¹ ^ (n - i) by
      rw [← pow_add, Nat.add_sub_of_le him], mul_pow]; ring
  have hsum_rel :
      (∑ j : Fin (N + 1),
        (N.choose (j : ℕ) : R) *
          (Krawtchouk.coeff (1 : R) p q (m : ℕ) (j : ℕ) N *
            Krawtchouk.coeff (1 : R) p q (k : ℕ) (j : ℕ) N) *
          p ^ (N - (j : ℕ)) * q ^ (j : ℕ)) =
      (s : R)⁻¹ ^ (N + (m : ℕ) + (k : ℕ)) *
        ∑ j : Fin (N + 1),
          (N.choose (j : ℕ) : R) * ((s : R) - 1) ^ (j : ℕ) *
            (krawtchoukFieldPoly R N s (m : ℕ)).eval (j : R) *
            (krawtchoukFieldPoly R N s (k : ℕ)).eval (j : R) := by
    rw [mul_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    have hj_le : (j : ℕ) ≤ N := Nat.lt_succ_iff.mp j.isLt
    rw [hcoeff_rel (m : ℕ) (j : ℕ) hj_le, hcoeff_rel (k : ℕ) (j : ℕ) hj_le]
    dsimp [p, q]
    have hpN : (s : R)⁻¹ ^ N = (s : R)⁻¹ ^ (N - (j : ℕ)) * (s : R)⁻¹ ^ (j : ℕ) := by
      rw [← pow_add, Nat.sub_add_cancel hj_le]
    rw [mul_pow, show (s : R)⁻¹ ^ (N + (m : ℕ) + (k : ℕ)) =
      (s : R)⁻¹ ^ (N - (j : ℕ)) * (s : R)⁻¹ ^ (j : ℕ) *
        (s : R)⁻¹ ^ (m : ℕ) * (s : R)⁻¹ ^ (k : ℕ) by rw [← hpN, ← pow_add, ← pow_add]]; ring
  rw [hsum_rel] at horth
  by_cases hmk : m = k
  · subst hmk
    simp only [↓reduceIte] at horth ⊢
    have hvar : Krawtchouk.bernoulliVar (1 : R) p q ^ (m : ℕ) =
        (s : R)⁻¹ ^ (2 * (m : ℕ)) * ((s : R) - 1) ^ (m : ℕ) := by
      rw [Krawtchouk.bernoulliVar_eq]; dsimp [p, q]
      rw [show (1 : R) ^ 2 * (s : R)⁻¹ * (((s : R) - 1) * (s : R)⁻¹) =
        (s : R)⁻¹ ^ 2 * ((s : R) - 1) by ring, mul_pow, ← pow_mul]
    rw [hvar] at horth
    have hmul := congrArg ((s : R) ^ (N + (m : ℕ) + (m : ℕ)) * ·) horth
    have hcancel : (s : R) ^ (N + (m : ℕ) + (m : ℕ)) * (s : R)⁻¹ ^ (N + (m : ℕ) + (m : ℕ)) = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ hsR, one_pow]
    have hcancel2 :
        (s : R) ^ (N + (m : ℕ) + (m : ℕ)) * (s : R)⁻¹ ^ (2 * (m : ℕ)) = (s : R) ^ N := by
      rw [show N + (m : ℕ) + (m : ℕ) = N + 2 * (m : ℕ) by omega, pow_add, mul_assoc,
        ← mul_pow, mul_inv_cancel₀ hsR, one_pow, mul_one]
    rw [← mul_assoc, hcancel, one_mul] at hmul
    rw [hmul, show (s : R) ^ (N + (m : ℕ) + (m : ℕ)) *
        ((N.choose (m : ℕ) : R) * ((s : R)⁻¹ ^ (2 * (m : ℕ)) * ((s : R) - 1) ^ (m : ℕ))) =
      ((s : R) ^ (N + (m : ℕ) + (m : ℕ)) * (s : R)⁻¹ ^ (2 * (m : ℕ))) *
        (N.choose (m : ℕ) : R) * ((s : R) - 1) ^ (m : ℕ) by ring, hcancel2]
  · simp only [hmk, ↓reduceIte] at horth ⊢
    exact (mul_eq_zero.mp horth).resolve_left (pow_ne_zero _ (inv_ne_zero hsR))

end KrawtchoukFieldPoly

/-! ### Section 2: Real Krawtchouk Polynomials, Degree, and Bridge to General Fields -/

/-- Polynomial realization of the Krawtchouk polynomial $K_k^{(q, n)}(X) \in \mathbb{R}[X]$. -/
@[expose]
noncomputable def krawtchoukPoly (q : ℝ) (n k : ℕ) : ℝ[X] :=
  C ((-1 : ℝ) ^ k / (k ! : ℝ)) * ∑ t ∈ range (k + 1),
    C ((k.choose t : ℝ) * (q - 1) ^ (k - t)) *
      (∏ i ∈ range t, (X - C (i : ℝ))) *
      (∏ i ∈ range (k - t), (X - C ((n : ℝ) - (i : ℝ))))

/-- Definitional expansion of `PaperLib.Polynomial.krawtchoukPoly`. -/
theorem krawtchoukPoly_def (q : ℝ) (n k : ℕ) : krawtchoukPoly q n k =
    C ((-1 : ℝ) ^ k / (k ! : ℝ)) * ∑ t ∈ range (k + 1),
      C ((k.choose t : ℝ) * (q - 1) ^ (k - t)) *
        (∏ i ∈ range t, (X - C (i : ℝ))) *
        (∏ i ∈ range (k - t), (X - C ((n : ℝ) - (i : ℝ)))) := (rfl)

/-- The degree-`0` Krawtchouk polynomial is `1`. -/
@[simp] theorem krawtchoukPoly_zero (q : ℝ) (n : ℕ) : krawtchoukPoly q n 0 = 1 := by
  simp [krawtchoukPoly_def]

/-- The degree-`1` Krawtchouk polynomial is `C (-q) * X + C ((n : ℝ) * (q - 1))`. -/
theorem krawtchoukPoly_one (q : ℝ) (n : ℕ) :
    krawtchoukPoly q n 1 = C (-q) * X + C ((n : ℝ) * (q - 1)) := by
  rw [krawtchoukPoly_def, sum_range_succ, sum_range_one]
  simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one, Nat.choose_zero_right,
    Nat.sub_zero, range_zero, prod_empty, mul_one, one_mul, range_one, prod_singleton,
    Nat.choose_self, Nat.sub_self, pow_zero, Nat.cast_zero, sub_zero, map_zero, C_1]
  simp only [C_neg, C_sub, C_mul, C_1]; ring

private lemma descPochhammer_comp_eq_prod {R : Type*} [CommRing R] (P : R[X]) :
    ∀ j : ℕ, (descPochhammer R j).comp P = ∏ i ∈ range j, (P - C (i : R))
  | 0 => by simp
  | j + 1 => by
    rw [descPochhammer_succ_right, mul_comp, descPochhammer_comp_eq_prod P j,
      sub_comp, X_comp, natCast_comp, prod_range_succ, C_eq_natCast]

/-- Exact polynomial bridge identifying the real realization `krawtchoukPoly (s : ℝ) N m` with the
general-field realization `krawtchoukFieldPoly ℝ N s m`. -/
theorem krawtchoukPoly_eq_krawtchoukFieldPoly (N s m : ℕ) :
    krawtchoukPoly (s : ℝ) N m = krawtchoukFieldPoly ℝ N s m := by
  rw [krawtchoukPoly_def, krawtchoukFieldPoly_def, mul_sum]
  refine sum_congr rfl fun t ht ↦ ?_
  have htm : t ≤ m := Nat.lt_succ_iff.mp (mem_range.mp ht)
  have hneg : (-1 : ℝ[X]) ^ t = C ((-1 : ℝ) ^ t) := by simp
  have hfac : (m.choose t : ℝ) * (m ! : ℝ)⁻¹ = (t ! : ℝ)⁻¹ * ((m - t)! : ℝ)⁻¹ := by
    have hm0 : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
    have ht0 : (t ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr t.factorial_ne_zero
    have hmt0 : ((m - t)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (m - t).factorial_ne_zero
    have hmul : (m.choose t : ℝ) * (t ! : ℝ) * ((m - t)! : ℝ) = (m ! : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial htm
    field_simp [hm0, ht0, hmt0]; nlinarith
  have hsign : (-1 : ℝ) ^ m = (-1 : ℝ) ^ t * (-1 : ℝ) ^ (m - t) := by
    rw [← pow_add, Nat.add_sub_of_le htm]
  have hp1 : (descPochhammer ℝ t).comp (X : ℝ[X]) = ∏ i ∈ range t, (X - C (i : ℝ)) := by
    rw [descPochhammer_comp_eq_prod]
  have hp2 : (descPochhammer ℝ (m - t)).comp (C (N : ℝ) - X) =
      C ((-1 : ℝ) ^ (m - t)) * ∏ i ∈ range (m - t), (X - C ((N : ℝ) - (i : ℝ))) := by
    rw [descPochhammer_comp_eq_prod, show C ((-1 : ℝ) ^ (m - t)) =
        ∏ _ ∈ range (m - t), C (-1 : ℝ) by rw [prod_const, card_range, ← C_pow],
      ← prod_mul_distrib]
    exact prod_congr rfl fun i _ ↦ by rw [C_neg, C_1, C_sub]; ring
  rw [polyChoose_def, polyChoose_def, hneg, hp1, hp2]
  have hc : (-1 : ℝ) ^ m / (m ! : ℝ) * ((m.choose t : ℝ) * ((s : ℝ) - 1) ^ (m - t)) =
      (-1 : ℝ) ^ t * (t ! : ℝ)⁻¹ * ((m - t)! : ℝ)⁻¹ * (-1 : ℝ) ^ (m - t) *
        ((s : ℝ) - 1) ^ (m - t) := by
    rw [div_eq_mul_inv, show (-1 : ℝ) ^ m * (m ! : ℝ)⁻¹ *
        ((m.choose t : ℝ) * ((s : ℝ) - 1) ^ (m - t)) =
      (-1 : ℝ) ^ m * ((m.choose t : ℝ) * (m ! : ℝ)⁻¹) * ((s : ℝ) - 1) ^ (m - t) by ring,
      hfac, hsign]; ring
  set P1 : ℝ[X] := ∏ i ∈ range t, (X - C (i : ℝ))
  set P2 : ℝ[X] := ∏ i ∈ range (m - t), (X - C ((N : ℝ) - (i : ℝ)))
  have hL : C ((-1 : ℝ) ^ m / (m ! : ℝ)) *
      (C ((m.choose t : ℝ) * ((s : ℝ) - 1) ^ (m - t)) * P1 * P2) =
      C ((-1 : ℝ) ^ m / (m ! : ℝ) * ((m.choose t : ℝ) * ((s : ℝ) - 1) ^ (m - t))) *
        (P1 * P2) := by
    rw [show C ((-1 : ℝ) ^ m / (m ! : ℝ)) *
        (C ((m.choose t : ℝ) * ((s : ℝ) - 1) ^ (m - t)) * P1 * P2) =
      (C ((-1 : ℝ) ^ m / (m ! : ℝ)) * C ((m.choose t : ℝ) * ((s : ℝ) - 1) ^ (m - t))) *
        (P1 * P2) by ring, ← C_mul]
  have hR : C ((-1 : ℝ) ^ t) * (C ((t ! : ℝ)⁻¹) * P1) *
      (C (((m - t)! : ℝ)⁻¹) * (C ((-1 : ℝ) ^ (m - t)) * P2)) * C (((s : ℝ) - 1) ^ (m - t)) =
      C ((-1 : ℝ) ^ t * (t ! : ℝ)⁻¹ * ((m - t)! : ℝ)⁻¹ * (-1 : ℝ) ^ (m - t) *
        ((s : ℝ) - 1) ^ (m - t)) * (P1 * P2) := by
    rw [show C ((-1 : ℝ) ^ t) * (C ((t ! : ℝ)⁻¹) * P1) *
        (C (((m - t)! : ℝ)⁻¹) * (C ((-1 : ℝ) ^ (m - t)) * P2)) * C (((s : ℝ) - 1) ^ (m - t)) =
      (C ((-1 : ℝ) ^ t) * C ((t ! : ℝ)⁻¹) * C (((m - t)! : ℝ)⁻¹) * C ((-1 : ℝ) ^ (m - t)) *
        C (((s : ℝ) - 1) ^ (m - t))) * (P1 * P2) by ring]
    simp only [← C_mul]
  rw [hL, hR, hc]

private lemma term_monic (n k t : ℕ) : ((∏ i ∈ range t, (X - C (i : ℝ))) *
    ∏ i ∈ range (k - t), (X - C ((n : ℝ) - (i : ℝ)))).Monic :=
  (monic_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _).mul
    (monic_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _)

private lemma term_natDegree {n k t : ℕ} (ht : t ≤ k) : ((∏ i ∈ range t, (X - C (i : ℝ))) *
    ∏ i ∈ range (k - t), (X - C ((n : ℝ) - (i : ℝ)))).natDegree = k := by
  have hm : ∀ m (f : ℕ → ℝ), (∏ i ∈ range m, (X - C (f i))).Monic :=
    fun _ _ ↦ monic_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _
  have hd : ∀ m (f : ℕ → ℝ), (∏ i ∈ range m, (X - C (f i))).natDegree = m :=
    fun _ _ ↦ by rw [natDegree_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _]; simp
  rw [natDegree_mul (hm t _).ne_zero (hm (k - t) _).ne_zero, hd t _, hd (k - t) _]; omega

/-- The degree of `krawtchoukPoly q n k` is at most `k`. -/
theorem degree_krawtchoukPoly_le (q : ℝ) (n k : ℕ) : (krawtchoukPoly q n k).degree ≤ k := by
  rw [krawtchoukPoly_def]
  refine (degree_mul_le _ _).trans ((add_le_add degree_C_le ((degree_sum_le (range (k + 1))
    _).trans (Finset.sup_le fun t ht ↦ ?_))).trans_eq (zero_add _))
  rw [mul_assoc]
  exact (degree_mul_le _ _).trans ((add_le_add degree_C_le (degree_le_of_natDegree_le
    (term_natDegree (Nat.lt_succ_iff.mp (mem_range.mp ht))).le)).trans_eq (zero_add _))

/-- The `natDegree` of `krawtchoukPoly q n k` is at most `k`. -/
theorem natDegree_krawtchoukPoly_le (q : ℝ) (n k : ℕ) : (krawtchoukPoly q n k).natDegree ≤ k :=
  natDegree_le_iff_degree_le.mpr (degree_krawtchoukPoly_le q n k)

/-- The `X ^ k`-coefficient of `krawtchoukPoly q n k` is `(-q) ^ k / k!`. -/
theorem coeff_krawtchoukPoly_self (q : ℝ) (n k : ℕ) :
    (krawtchoukPoly q n k).coeff k = (-q) ^ k / (k ! : ℝ) := by
  rw [krawtchoukPoly_def, coeff_C_mul, finsetSum_coeff]
  have hsum : (∑ t ∈ range (k + 1), (C ((k.choose t : ℝ) * (q - 1) ^ (k - t)) *
      (∏ i ∈ range t, (X - C (i : ℝ))) * (∏ i ∈ range (k - t),
      (X - C ((n : ℝ) - (i : ℝ))))).coeff k) = q ^ k := by
    calc (∑ t ∈ range (k + 1), _)
        = ∑ t ∈ range (k + 1), (1 : ℝ) ^ t * (q - 1) ^ (k - t) * (k.choose t : ℝ) :=
          sum_congr rfl fun t ht ↦ by
            have hlc := (term_monic n k t).leadingCoeff
            rw [leadingCoeff, term_natDegree (Nat.lt_succ_iff.mp (mem_range.mp ht))] at hlc
            rw [mul_assoc, coeff_C_mul, hlc, one_pow]; ring
      _ = q ^ k := by rw [← add_pow, show (1 : ℝ) + (q - 1) = q by ring]
  rw [hsum, neg_eq_neg_one_mul q, mul_pow]; ring

/-- For `q ≠ 0`, `krawtchoukPoly q n k` has exact degree `k`. -/
theorem degree_krawtchoukPoly {q : ℝ} (hq : q ≠ 0) (n k : ℕ) :
    (krawtchoukPoly q n k).degree = k := by
  refine le_antisymm (degree_krawtchoukPoly_le q n k) (le_degree_of_ne_zero ?_)
  rw [coeff_krawtchoukPoly_self]
  exact div_ne_zero (pow_ne_zero k (neg_ne_zero.mpr hq)) (by positivity)

/-- For `q ≠ 0`, `krawtchoukPoly q n k` has exact `natDegree` equal to `k`. -/
theorem natDegree_krawtchoukPoly {q : ℝ} (hq : q ≠ 0) (n k : ℕ) :
    (krawtchoukPoly q n k).natDegree = k :=
  natDegree_eq_of_degree_eq_some (degree_krawtchoukPoly hq n k)

/-- For `q ≠ 0`, the leading coefficient of `krawtchoukPoly q n k` is `(-q) ^ k / k!`. -/
theorem leadingCoeff_krawtchoukPoly {q : ℝ} (hq : q ≠ 0) (n k : ℕ) :
    (krawtchoukPoly q n k).leadingCoeff = (-q) ^ k / (k ! : ℝ) := by
  rw [leadingCoeff, natDegree_krawtchoukPoly hq n k, coeff_krawtchoukPoly_self]

/-- For `q ≠ 0`, `krawtchoukPoly q n k` is nonzero. -/
theorem krawtchoukPoly_ne_zero {q : ℝ} (hq : q ≠ 0) (n k : ℕ) : krawtchoukPoly q n k ≠ 0 := by
  intro h0
  have hc := coeff_krawtchoukPoly_self q n k; rw [h0, coeff_zero] at hc
  exact div_ne_zero (pow_ne_zero k (neg_ne_zero.mpr hq))
    (Nat.cast_ne_zero.mpr k.factorial_ne_zero) hc.symm

/-! ### Section 3: Evaluations and Algebraic Identities -/

private lemma prod_range_natCast_sub (m a : ℕ) :
    ∏ i ∈ range a, ((m : ℝ) - (i : ℝ)) = (a ! : ℝ) * (m.choose a : ℝ) := by
  by_cases ham : m < a
  · rw [prod_eq_zero (mem_range.mpr ham) (sub_self _), Nat.choose_eq_zero_of_lt ham]; simp
  · have hd : ∀ k ≤ m, ∏ i ∈ range k, ((m : ℝ) - (i : ℝ)) = (m.descFactorial k : ℝ) :=
      fun k hk ↦ by induction k with
      | zero => simp
      | succ k ih => rw [prod_range_succ, ih (Nat.le_of_succ_le hk), Nat.descFactorial_succ,
          Nat.cast_mul, Nat.cast_sub (Nat.le_of_succ_le hk), mul_comm]
    rw [hd a (not_lt.mp ham), Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]

/-- At `s ≤ n`, `(krawtchoukPoly q n k).eval (s : ℝ)` equals `Real.krawtchoukEval q n k s`. -/
theorem eval_natCast_krawtchoukPoly (q : ℝ) {n s : ℕ} (k : ℕ) (hs : s ≤ n) :
    (krawtchoukPoly q n k).eval (s : ℝ) = Real.krawtchoukEval q n k s := by
  rw [krawtchoukPoly_def, eval_mul, eval_C, eval_finsetSum, mul_sum, Real.krawtchoukEval_def]
  refine sum_congr rfl fun t ht ↦ ?_
  have htk : t ≤ k := Nat.lt_succ_iff.mp (mem_range.mp ht)
  rw [eval_mul, eval_mul, eval_C, eval_prod, eval_prod]
  have hp1 : ∏ i ∈ range t, (X - C (i : ℝ)).eval (s : ℝ) = (t ! : ℝ) * (s.choose t : ℝ) := by
    simp_rw [eval_sub, eval_X, eval_C]; exact prod_range_natCast_sub s t
  have hp2 : ∏ i ∈ range (k - t), (X - C ((n : ℝ) - (i : ℝ))).eval (s : ℝ) =
      (-1 : ℝ) ^ (k - t) * (((k - t)! : ℝ) * ((n - s).choose (k - t) : ℝ)) := by
    simp_rw [eval_sub, eval_X, eval_C, show ∀ i : ℕ, (s : ℝ) - ((n : ℝ) - (i : ℝ)) =
      (-1 : ℝ) * (((n - s : ℕ) : ℝ) - (i : ℝ)) from fun i ↦ by rw [Nat.cast_sub hs]; ring]
    rw [prod_mul_distrib, prod_const, card_range, prod_range_natCast_sub]
  have hfac : (k.choose t : ℝ) * (t ! : ℝ) * ((k - t)! : ℝ) = (k ! : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial htk
  have hneg : (-1 : ℝ) ^ k * (-1 : ℝ) ^ (k - t) = (-1 : ℝ) ^ t := by
    rw [← pow_add, show k + (k - t) = 2 * (k - t) + t by omega, pow_add, pow_mul]; simp
  rw [hp1, hp2]; field_simp [k.factorial_ne_zero]; rw [← hfac, ← hneg]; ring

private lemma coeff_one_add_C_mul_X_pow (c : ℝ) (m a : ℕ) :
    ((1 + C c * X) ^ m).coeff a = c ^ a * (m.choose a : ℝ) := by
  rw [add_comm (1 : ℝ[X]) (C c * X), add_pow, finsetSum_coeff, sum_congr rfl fun i _ ↦ by
    rw [one_pow, mul_one, mul_pow, ← C_pow, ← C_eq_natCast, mul_right_comm, ← C_mul,
      coeff_C_mul_X_pow]]
  by_cases ha : a ≤ m
  · refine (sum_eq_single a (fun i _ hia ↦ by simp [Ne.symm hia])
      fun h ↦ absurd (mem_range.mpr (Nat.lt_succ_of_le ha)) h).trans (by simp)
  · rw [Nat.choose_eq_zero_of_lt (not_le.mp ha), Nat.cast_zero, mul_zero]
    exact sum_eq_zero fun i hi ↦ by
      have := Nat.lt_succ_iff.mp (mem_range.mp hi); simp [show a ≠ i by omega]

/-- Generating-function coefficient representation for `s ≤ n`. -/
theorem eval_natCast_krawtchoukPoly_eq_coeff_gen (q : ℝ) {n s : ℕ} (k : ℕ) (hs : s ≤ n) :
    (krawtchoukPoly q n k).eval (s : ℝ) =
      ((1 - X) ^ s * (1 + C (q - 1) * X) ^ (n - s)).coeff k := by
  rw [eval_natCast_krawtchoukPoly q k hs, Real.krawtchoukEval_def, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [show (1 - X : ℝ[X]) = 1 + C (-1 : ℝ) * X by rw [C_neg, C_1, neg_one_mul, sub_eq_add_neg],
    coeff_one_add_C_mul_X_pow (-1) s a, coeff_one_add_C_mul_X_pow (q - 1) (n - s) (k - a)]; ring

/-- Bridge to `Krawtchouk.coeff` for `q ≠ 0` and `s ≤ n`. -/
theorem eval_natCast_krawtchoukPoly_eq_krawtchoukCoeff {q : ℝ} (hq : q ≠ 0) {n s : ℕ} (k : ℕ)
    (hs : s ≤ n) :
    (krawtchoukPoly q n k).eval (s : ℝ) = Krawtchouk.coeff q (1 / q) ((q - 1) / q) k s n := by
  rw [eval_natCast_krawtchoukPoly q k hs, Real.krawtchoukEval_def, Krawtchouk.coeff_def, mul_sum]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [← show q ^ k * (1 / q) ^ i * ((q - 1) / q) ^ (k - i) = (q - 1) ^ (k - i) by
    rw [one_div, inv_pow, div_pow, show q ^ k * (q ^ i)⁻¹ * ((q - 1) ^ (k - i) / q ^ (k - i)) =
      (q ^ k / (q ^ i * q ^ (k - i))) * (q - 1) ^ (k - i) by ring, ← pow_add,
      Nat.add_sub_of_le (Nat.lt_succ_iff.mp (mem_range.mp hi)),
      div_self (pow_ne_zero k hq), one_mul]]; ring

/-- Bridge to `TauCeti.krawtchouk` for natural-number `q` and `s ≤ n`. -/
theorem eval_natCast_krawtchoukPoly_natCast (q : ℕ) {n s : ℕ} (k : ℕ) (hs : s ≤ n) :
    (krawtchoukPoly (q : ℝ) n k).eval (s : ℝ) = (TauCeti.krawtchouk q n k s : ℝ) := by
  rw [eval_natCast_krawtchoukPoly (q : ℝ) k hs, Real.krawtchoukEval_natCast]

/-- Partial-sum identity along the degree index for `1 ≤ n` and `1 ≤ s ≤ n`. -/
theorem sum_eval_krawtchoukPoly (q : ℝ) {n s : ℕ} (hn : 1 ≤ n) (hs1 : 1 ≤ s) (hsn : s ≤ n)
    (k : ℕ) : ∑ l ∈ range (k + 1), (krawtchoukPoly q n l).eval (s : ℝ) =
      (krawtchoukPoly q (n - 1) k).eval ((s - 1 : ℕ) : ℝ) := by
  let F : ℝ[X] := (1 - X) ^ (s - 1) * (1 + C (q - 1) * X) ^ (n - s)
  have hmul : (1 - X : ℝ[X]) ^ s * (1 + C (q - 1) * X) ^ (n - s) = (1 - X) * F := by
    rw [show (1 - X : ℝ[X]) ^ s = (1 - X) * (1 - X) ^ (s - 1) by
      rw [← pow_succ', Nat.sub_add_cancel hs1]]; dsimp only [F]; ring
  have hstep : ∀ l, (krawtchoukPoly q n l).eval (s : ℝ) =
      if l = 0 then F.coeff 0 else F.coeff l - F.coeff (l - 1) := fun l ↦ by
    rw [eval_natCast_krawtchoukPoly_eq_coeff_gen q l hsn, hmul, sub_mul, one_mul, coeff_sub,
      mul_comm X F]; cases l <;> simp [coeff_mul_X]
  rw [← show F.coeff k = (krawtchoukPoly q (n - 1) k).eval ((s - 1 : ℕ) : ℝ) by
    rw [eval_natCast_krawtchoukPoly_eq_coeff_gen q k (by omega : s - 1 ≤ n - 1),
      show n - 1 - (s - 1) = n - s by omega]]
  induction k with
  | zero => rw [sum_range_one, hstep 0]; simp
  | succ k ih => rw [sum_range_succ, ih, hstep (k + 1)]; simp

private lemma coeff_comp_neg_X (P : ℝ[X]) (k : ℕ) :
    (P.comp (-X)).coeff k = (-1 : ℝ) ^ k * P.coeff k := by
  induction P using Polynomial.induction_on' generalizing k with
  | add P Q ihP ihQ => rw [add_comp, coeff_add, coeff_add, ihP k, ihQ k, mul_add]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, pow_comp, X_comp,
      show (-X : ℝ[X]) = C (-1 : ℝ) * X by rw [C_neg, C_1, neg_one_mul],
      mul_pow, ← C_pow, ← mul_assoc, ← C_mul, coeff_C_mul_X_pow, coeff_C_mul_X_pow]
    split_ifs with h <;> simp [h, mul_comm]

/-- Reflection symmetry for `q = 2` at integer arguments `s ≤ n`. -/
theorem eval_sub_krawtchoukPoly_two {n s : ℕ} (k : ℕ) (hs : s ≤ n) :
    (krawtchoukPoly 2 n k).eval ((n - s : ℕ) : ℝ) =
      (-1 : ℝ) ^ k * (krawtchoukPoly 2 n k).eval (s : ℝ) := by
  rw [eval_natCast_krawtchoukPoly_eq_coeff_gen 2 k (Nat.sub_le n s),
    eval_natCast_krawtchoukPoly_eq_coeff_gen 2 k hs, Nat.sub_sub_self hs,
    show (2 : ℝ) - 1 = 1 by norm_num, C_1, one_mul, ← show
      ((1 - X : ℝ[X]) ^ s * (1 + X) ^ (n - s)).comp (-X) =
        (1 - X : ℝ[X]) ^ (n - s) * (1 + X) ^ s by
      rw [mul_comp, pow_comp, pow_comp, sub_comp, add_comp, one_comp, X_comp,
        sub_neg_eq_add, ← sub_eq_add_neg, mul_comm], coeff_comp_neg_X]

/-- Evaluation at `0`: `(krawtchoukPoly q n k).eval 0 = n.choose k * (q - 1) ^ k`. -/
theorem eval_zero_krawtchoukPoly (q : ℝ) (n k : ℕ) :
    (krawtchoukPoly q n k).eval 0 = (n.choose k : ℝ) * (q - 1) ^ k := by
  rw [show (0 : ℝ) = ((0 : ℕ) : ℝ) from Nat.cast_zero.symm,
    eval_natCast_krawtchoukPoly q k (Nat.zero_le n), Real.krawtchoukEval_zero_wt]

/-- Endpoint positivity at `0` for `1 < q` and `k ≤ n`. -/
theorem eval_zero_krawtchoukPoly_pos {q : ℝ} (hq : 1 < q) {n k : ℕ} (hkn : k ≤ n) :
    0 < (krawtchoukPoly q n k).eval 0 := by
  rw [eval_zero_krawtchoukPoly]
  exact mul_pos (Nat.cast_pos.mpr (Nat.choose_pos hkn)) (pow_pos (by linarith) k)

/-- Evaluation at `n`: `(krawtchoukPoly q n k).eval (n : ℝ) = (-1) ^ k * n.choose k`. -/
theorem eval_natCast_self_krawtchoukPoly (q : ℝ) (n k : ℕ) :
    (krawtchoukPoly q n k).eval (n : ℝ) = (-1 : ℝ) ^ k * (n.choose k : ℝ) := by
  rw [eval_natCast_krawtchoukPoly q k le_rfl, Real.krawtchoukEval_def, sum_eq_single k]
  · simp
  · intro a ha _; have := Nat.lt_succ_iff.mp (mem_range.mp ha)
    simp [Nat.choose_eq_zero_of_lt (by omega : 0 < k - a)]
  · intro h; exact absurd (mem_range.mpr (Nat.lt_succ_self k)) h

/-- Endpoint non-vanishing at `n` for `k ≤ n`. -/
theorem eval_natCast_self_krawtchoukPoly_ne_zero (q : ℝ) {n k : ℕ} (hkn : k ≤ n) :
    (krawtchoukPoly q n k).eval (n : ℝ) ≠ 0 := by
  rw [eval_natCast_self_krawtchoukPoly]
  exact mul_ne_zero (pow_ne_zero k (by norm_num)) (Nat.cast_ne_zero.mpr (Nat.choose_pos hkn).ne')

/-! ### Section 4: Binomial Orthogonality and Real-Rootedness in `(0, n)` -/

/-- Orthogonality of distinct Krawtchouk polynomials under `Krawtchouk.binomialInner`. -/
theorem binomialInner_krawtchoukPoly_eq_zero {q : ℝ} (hq : 1 < q) {n k i : ℕ} (hik : i < k)
    (hkn : k ≤ n) : Krawtchouk.binomialInner (1 / q) ((q - 1) / q) n
      (fun j ↦ (krawtchoukPoly q n k).eval (j : ℝ))
      (fun j ↦ (krawtchoukPoly q n i).eval (j : ℝ)) = 0 := by
  have hq0 : q ≠ 0 := by linarith
  have hpq : 1 / q + (q - 1) / q = 1 := by field_simp [hq0]; ring
  have hev : ∀ m (j : Fin (n + 1)), (krawtchoukPoly q n m).eval ((j : ℕ) : ℝ) =
      Krawtchouk.coeff q (1 / q) ((q - 1) / q) m (j : ℕ) n := fun m j ↦
    eval_natCast_krawtchoukPoly_eq_krawtchoukCoeff hq0 m (Nat.lt_succ_iff.mp j.isLt)
  rw [Krawtchouk.binomialInner_def, Krawtchouk.binomialExpectation_def]; simp_rw [hev k, hev i]
  have hbi := Krawtchouk.binomialInner_coeff_of_ne q (fun h ↦ hik.ne' (congrArg Fin.val h) :
    (⟨k, Nat.lt_succ_of_le hkn⟩ : Fin (n + 1)) ≠ ⟨i, Nat.lt_succ_of_le (hik.le.trans hkn)⟩) hpq
  rwa [Krawtchouk.binomialInner_def, Krawtchouk.binomialExpectation_def] at hbi

private lemma exists_coeffs_krawtchoukPoly_of_degree_le {q : ℝ} (hq : q ≠ 0) (n : ℕ) :
    ∀ (m : ℕ) (Q : ℝ[X]), Q.degree ≤ (m : WithBot ℕ) →
      ∃ c : ℕ → ℝ, Q = ∑ i ∈ range (m + 1), C (c i) * krawtchoukPoly q n i
  | 0, Q, hQ => ⟨fun _ ↦ Q.coeff 0, by
      rw [range_one, sum_singleton, krawtchoukPoly_zero, mul_one]
      exact eq_C_of_degree_le_zero hQ⟩
  | m + 1, Q, hQ => by
    let a : ℝ := Q.coeff (m + 1) / (krawtchoukPoly q n (m + 1)).coeff (m + 1)
    have hne : (krawtchoukPoly q n (m + 1)).coeff (m + 1) ≠ 0 := by
      rw [coeff_krawtchoukPoly_self]
      exact div_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr hq)) (by positivity)
    let Q' : ℝ[X] := Q - C a * krawtchoukPoly q n (m + 1)
    have hQ'deg : Q'.degree ≤ (m : WithBot ℕ) := by
      by_cases hQ'0 : Q' = 0
      · simp [hQ'0]
      · have hle : Q'.natDegree ≤ m + 1 :=
          natDegree_le_iff_degree_le.mpr ((degree_sub_le _ _).trans (max_le hQ
            ((degree_mul_le _ _).trans ((add_le_add degree_C_le
            (degree_krawtchoukPoly_le q n (m + 1))).trans (by simp)))))
        have hz : Q'.coeff (m + 1) = 0 := by
          simp only [Q', coeff_sub, coeff_C_mul, a, div_mul_cancel₀ _ hne, sub_self]
        exact degree_le_of_natDegree_le (Nat.lt_succ_iff.mp (lt_of_le_of_ne hle fun heq ↦
          leadingCoeff_ne_zero.mpr hQ'0 (by rw [leadingCoeff, heq, hz])))
    obtain ⟨c', hc'⟩ := exists_coeffs_krawtchoukPoly_of_degree_le hq n m Q' hQ'deg
    refine ⟨fun i ↦ if i = m + 1 then a else c' i, ?_⟩
    rw [sum_range_succ, sum_congr rfl (g := fun i ↦ C (c' i) * krawtchoukPoly q n i)
      fun i hi ↦ by simp [(mem_range.mp hi).ne], ← hc']
    simp only [Q', ↓reduceIte]; ring

/-- Orthogonality of `krawtchoukPoly q n k` to every polynomial `Q` of degree `< k`. -/
theorem binomialInner_krawtchoukPoly_mul_poly_eq_zero {q : ℝ} (hq : 1 < q) {n k : ℕ} (hkn : k ≤ n)
    {Q : ℝ[X]} (hQ : Q.degree < k) :
    Krawtchouk.binomialInner (1 / q) ((q - 1) / q) n
      (fun j ↦ (krawtchoukPoly q n k).eval (j : ℝ)) (fun j ↦ Q.eval (j : ℝ)) = 0 := by
  have hq0 : q ≠ 0 := by linarith
  cases k with
  | zero =>
    have hQ0 : Q = 0 := by_contra fun hne ↦
      not_le_of_gt hQ (degree_eq_natDegree hne ▸ WithBot.coe_le_coe.mpr (Nat.zero_le _))
    subst hQ0
    simp only [Krawtchouk.binomialInner_def, Krawtchouk.binomialExpectation_def, eval_zero,
      mul_zero, zero_mul, Finset.sum_const_zero]
  | succ m =>
    have hQle : Q.degree ≤ (m : WithBot ℕ) := by
      by_cases hQ0 : Q = 0
      · simp [hQ0]
      · rw [degree_eq_natDegree hQ0] at hQ ⊢
        exact WithBot.coe_le_coe.mpr (Nat.lt_succ_iff.mp (WithBot.coe_lt_coe.mp hQ))
    obtain ⟨c, hc⟩ := exists_coeffs_krawtchoukPoly_of_degree_le hq0 n m Q hQle
    rw [Krawtchouk.binomialInner_def, Krawtchouk.binomialExpectation_def]
    simp_rw [show ∀ j : Fin (n + 1), Q.eval (j : ℝ) =
        ∑ i ∈ range (m + 1), c i * (krawtchoukPoly q n i).eval (j : ℝ) from fun j ↦ by
      rw [hc, eval_finsetSum]; exact sum_congr rfl fun i _ ↦ by rw [eval_mul, eval_C],
      mul_sum, sum_mul]; rw [sum_comm]
    refine sum_eq_zero fun i hi ↦ ?_
    have hbi := binomialInner_krawtchoukPoly_eq_zero hq (mem_range.mp hi) hkn
    rw [Krawtchouk.binomialInner_def, Krawtchouk.binomialExpectation_def] at hbi
    rw [← mul_zero (c i), ← hbi, mul_sum]; exact sum_congr rfl fun j _ ↦ by ring

private lemma eval_constant_sign_on_Icc {R : ℝ[X]} {b : ℝ} (hb : 0 ≤ b)
    (hR : ∀ x ∈ Set.Icc (0 : ℝ) b, R.eval x ≠ 0) :
    (∀ x ∈ Set.Icc (0 : ℝ) b, 0 < R.eval x) ∨ (∀ x ∈ Set.Icc (0 : ℝ) b, R.eval x < 0) := by
  rcases lt_or_gt_of_ne (hR 0 ⟨le_rfl, hb⟩) with hneg | hpos
  · right; intro x hx; by_contra hge; push Not at hge
    obtain ⟨c, hc, hce⟩ := intermediate_value_Icc hx.1 R.continuous.continuousOn
      ⟨hneg.le, (lt_of_le_of_ne hge (hR x hx).symm).le⟩
    exact hR c ⟨hc.1, hc.2.trans hx.2⟩ hce
  · left; intro x hx; by_contra hle; push Not at hle
    obtain ⟨c, hc, hce⟩ := intermediate_value_Icc' hx.1 R.continuous.continuousOn
      ⟨(lt_of_le_of_ne hle (hR x hx)).le, hpos.le⟩
    exact hR c ⟨hc.1, hc.2.trans hx.2⟩ hce

private lemma krawtchoukPoly_odd_Ioo_roots_card_ge {q : ℝ} (hq : 1 < q) {n k : ℕ}
    (hkn : k ≤ n) :
    k ≤ ((krawtchoukPoly q n k).roots.toFinset.filter
      (fun r ↦ 0 < r ∧ r < (n : ℝ) ∧ Odd ((krawtchoukPoly q n k).rootMultiplicity r))).card := by
  classical
  set P := krawtchoukPoly q n k
  have hPne : P ≠ 0 := krawtchoukPoly_ne_zero (by linarith) n k
  set S := P.roots.toFinset.filter (fun r ↦ 0 < r ∧ r < (n : ℝ) ∧ Odd (P.rootMultiplicity r))
  by_contra hlt; push Not at hlt
  let Q : ℝ[X] := ∏ r ∈ S, (X - C r)
  have horth := binomialInner_krawtchoukPoly_mul_poly_eq_zero hq hkn
    (show Q.degree < (k : WithBot ℕ) by
      rw [degree_eq_natDegree (monic_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _).ne_zero,
        natDegree_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _]
      simpa using WithBot.coe_lt_coe.mpr hlt)
  obtain ⟨q₀, hqp, _, hqroots⟩ := P.exists_prod_multiset_X_sub_C_mul
  have hPfac : P = (∏ r ∈ P.roots.toFinset, (X - C r) ^ P.rootMultiplicity r) * q₀ := by
    rw [← prod_multiset_root_eq_finset_root, hqp]
  have hqne : q₀ ≠ 0 := fun hq0' ↦ hPne (by rw [hPfac, hq0', mul_zero])
  set A : Finset ℝ := P.roots.toFinset.filter (fun r ↦ 0 < r ∧ r < (n : ℝ))
  set B : Finset ℝ := P.roots.toFinset.filter (fun r ↦ ¬ (0 < r ∧ r < (n : ℝ)))
  have hSA : S ⊆ A := fun r hr ↦
    mem_filter.mpr ⟨(mem_filter.mp hr).1, (mem_filter.mp hr).2.1, (mem_filter.mp hr).2.2.1⟩
  let R : ℝ[X] := (∏ r ∈ B, (X - C r) ^ P.rootMultiplicity r) * q₀
  have hRno : ∀ x ∈ Set.Icc (0 : ℝ) (n : ℝ), R.eval x ≠ 0 := fun x hx hRx ↦ by
    rw [eval_mul, eval_prod] at hRx
    rcases mul_eq_zero.mp hRx with hB0 | hq0'
    · rcases Finset.prod_eq_zero_iff.mp hB0 with ⟨r, hrB, hr0⟩
      rw [eval_pow, eval_sub, eval_X, eval_C] at hr0
      obtain rfl : x = r := sub_eq_zero.mp (eq_zero_of_pow_eq_zero hr0)
      have hev := ((mem_roots hPne).mp (Multiset.mem_toFinset.mp (mem_filter.mp hrB).1)).eq_zero
      rcases eq_or_lt_of_le hx.1 with rfl | hxpos
      · exact (eval_zero_krawtchoukPoly_pos hq hkn).ne' hev
      · have hxn : x = (n : ℝ) := by
          by_contra hne; exact (mem_filter.mp hrB).2 ⟨hxpos, lt_of_le_of_ne hx.2 hne⟩
        exact eval_natCast_self_krawtchoukPoly_ne_zero q hkn (hxn ▸ hev)
    · exact Multiset.notMem_zero x (hqroots ▸ (mem_roots hqne).mpr hq0')
  have hPQeval : ∀ x : ℝ, (P * Q).eval x =
      (∏ r ∈ A, (x - r) ^ (P.rootMultiplicity r + if r ∈ S then 1 else 0)) *
        R.eval x := fun x ↦ by
    have hPev : P.eval x = (∏ r ∈ A, (x - r) ^ P.rootMultiplicity r) * R.eval x := by
      conv_lhs => rw [hPfac]
      rw [← (Finset.filter_union_filter_not_eq (fun r ↦ 0 < r ∧ r < (n : ℝ)) P.roots.toFinset),
        Finset.prod_union (Finset.disjoint_filter_filter_not _ _ _)]
      simp only [R, A, B, eval_mul, eval_prod, eval_pow, eval_sub, eval_X, eval_C, mul_assoc]
    rw [eval_mul, hPev, show Q.eval x = ∏ r ∈ A, (x - r) ^ (if r ∈ S then 1 else 0) by
      rw [← Finset.prod_subset hSA (fun r _ hrS ↦ by simp [hrS])]; simp [Q, eval_prod],
      mul_right_comm, ← Finset.prod_mul_distrib]
    exact congrArg (· * R.eval x) (Finset.prod_congr rfl fun r _ ↦ (pow_add _ _ _).symm)
  have heven : ∀ r ∈ A, Even (P.rootMultiplicity r + if r ∈ S then 1 else 0) := fun r hr ↦ by
    by_cases hodd : Odd (P.rootMultiplicity r)
    · simp [show r ∈ S from mem_filter.mpr ⟨(mem_filter.mp hr).1, (mem_filter.mp hr).2.1,
        (mem_filter.mp hr).2.2, hodd⟩, hodd.add_odd odd_one]
    · simp [show r ∉ S from fun h ↦ hodd (mem_filter.mp h).2.2.2, Nat.not_odd_iff_even.mp hodd]
  have hprod_nn : ∀ x : ℝ,
      0 ≤ ∏ r ∈ A, (x - r) ^ (P.rootMultiplicity r + if r ∈ S then 1 else 0) :=
    fun x ↦ Finset.prod_nonneg fun r hr ↦ (heven r hr).pow_nonneg (x - r)
  have hPQ0 : (P * Q).eval 0 ≠ 0 := by
    rw [eval_mul, eval_prod]
    exact mul_ne_zero (eval_zero_krawtchoukPoly_pos hq hkn).ne' (Finset.prod_ne_zero_iff.mpr
      fun r hr ↦ by rw [eval_sub, eval_X, eval_C]; linarith [(mem_filter.mp hr).2.1])
  let w : Fin (n + 1) → ℝ := fun j ↦
    (n.choose (j : ℕ) : ℝ) * (1 / q) ^ (n - (j : ℕ)) * ((q - 1) / q) ^ (j : ℕ)
  have hw_pos : ∀ j : Fin (n + 1), 0 < w j := fun j ↦ mul_pos (mul_pos (Nat.cast_pos.mpr
    (Nat.choose_pos (Nat.lt_succ_iff.mp j.isLt))) (by positivity))
    (pow_pos (div_pos (by linarith) (by linarith)) _)
  have hsum_eq : ∑ j : Fin (n + 1), w j * (P * Q).eval (j : ℝ) = 0 := by
    rw [Krawtchouk.binomialInner_def, Krawtchouk.binomialExpectation_def] at horth
    convert horth using 1; exact sum_congr rfl fun j _ ↦ by rw [eval_mul]; dsimp only [w]; ring
  have hcontra : ∀ c : ℝ, c ≠ 0 → (∀ x ∈ Set.Icc (0 : ℝ) (n : ℝ), 0 < c * R.eval x) → False :=
    fun c hc0 hc ↦ by
      have hnn : ∀ j ∈ (univ : Finset (Fin (n + 1))), 0 ≤ c * (w j * (P * Q).eval (j : ℝ)) :=
        fun j _ ↦ by
          rw [hPQeval, show c * (w j * ((∏ r ∈ A, _) * R.eval (j : ℝ))) =
            w j * (∏ r ∈ A, _) * (c * R.eval (j : ℝ)) by ring]
          exact mul_nonneg (mul_nonneg (hw_pos j).le (hprod_nn _))
            (hc _ ⟨Nat.cast_nonneg _, Nat.cast_le.mpr (Nat.lt_succ_iff.mp j.isLt)⟩).le
      have hsp := Finset.sum_pos' hnn ⟨⟨0, Nat.succ_pos n⟩, mem_univ _, lt_of_le_of_ne
        (hnn _ (mem_univ _)) (by simpa using (mul_ne_zero hc0
          (mul_ne_zero (hw_pos ⟨0, Nat.succ_pos n⟩).ne' hPQ0)).symm)⟩
      rw [← mul_sum, hsum_eq, mul_zero] at hsp; exact lt_irrefl 0 hsp
  exact (eval_constant_sign_on_Icc (Nat.cast_nonneg n) hRno).elim
    (fun h ↦ hcontra 1 one_ne_zero fun x hx ↦ by simpa using h x hx)
    fun h ↦ hcontra (-1) (by norm_num) fun x hx ↦ by linarith [h x hx]

/-- For `1 < q` and `k ≤ n`, `krawtchoukPoly q n k` has `k` roots counted with multiplicity. -/
theorem card_roots_krawtchoukPoly {q : ℝ} (hq : 1 < q) {n k : ℕ} (hkn : k ≤ n) :
    (krawtchoukPoly q n k).roots.card = k := by
  classical
  have h1 := (krawtchoukPoly_odd_Ioo_roots_card_ge hq hkn).trans
    ((Finset.card_filter_le _ _).trans (Multiset.toFinset_card_le _))
  have h2 := (card_roots' (krawtchoukPoly q n k)).trans_eq
    (natDegree_krawtchoukPoly (by linarith) n k)
  omega

/-- For `1 < q` and `k ≤ n`, `krawtchoukPoly q n k` has `k` distinct real roots. -/
theorem card_roots_toFinset_krawtchoukPoly {q : ℝ} (hq : 1 < q) {n k : ℕ} (hkn : k ≤ n) :
    (krawtchoukPoly q n k).roots.toFinset.card = k := by
  classical
  have h1 := (krawtchoukPoly_odd_Ioo_roots_card_ge hq hkn).trans (Finset.card_filter_le _ _)
  have h2 := (Multiset.toFinset_card_le _).trans_eq (card_roots_krawtchoukPoly hq hkn); omega

/-- For `1 < q` and `k ≤ n`, `krawtchoukPoly q n k` splits completely over `ℝ`. -/
theorem splits_krawtchoukPoly {q : ℝ} (hq : 1 < q) {n k : ℕ} (hkn : k ≤ n) :
    (krawtchoukPoly q n k).Splits :=
  splits_iff_card_roots.mpr
    ((card_roots_krawtchoukPoly hq hkn).trans (natDegree_krawtchoukPoly (by linarith) n k).symm)

/-- For `1 < q` and `k ≤ n`, all roots of `krawtchoukPoly q n k` are simple. -/
theorem nodup_roots_krawtchoukPoly {q : ℝ} (hq : 1 < q) {n k : ℕ} (hkn : k ≤ n) :
    (krawtchoukPoly q n k).roots.Nodup := by
  classical
  exact Multiset.toFinset_card_eq_card_iff_nodup.mp
    ((card_roots_toFinset_krawtchoukPoly hq hkn).trans (card_roots_krawtchoukPoly hq hkn).symm)

/-- For `1 < q` and `k ≤ n`, `krawtchoukPoly q n k` is separable over `ℝ`. -/
theorem separable_krawtchoukPoly {q : ℝ} (hq : 1 < q) {n k : ℕ} (hkn : k ≤ n) :
    (krawtchoukPoly q n k).Separable :=
  (nodup_roots_iff_of_splits (krawtchoukPoly_ne_zero (by linarith) n k)
    (splits_krawtchoukPoly hq hkn)).mp (nodup_roots_krawtchoukPoly hq hkn)

/-- For `1 < q` and `k ≤ n`, every root of `krawtchoukPoly q n k` lies strictly in `(0, n)`. -/
theorem mem_Ioo_of_mem_roots_krawtchoukPoly {q : ℝ} (hq : 1 < q) {n k : ℕ} (hkn : k ≤ n)
    {r : ℝ} (hr : r ∈ (krawtchoukPoly q n k).roots) : 0 < r ∧ r < (n : ℝ) := by
  classical
  have hx := (Finset.mem_filter.mp (Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
    (by rw [card_roots_toFinset_krawtchoukPoly hq hkn]
        exact krawtchoukPoly_odd_Ioo_roots_card_ge hq hkn) ▸ Multiset.mem_toFinset.mpr hr)).2
  exact ⟨hx.1, hx.2.1⟩

/-- The `i`-th smallest real zero of `krawtchoukPoly q n k` for `i : Fin k`. -/
@[expose]
noncomputable def krawtchoukZero (q : ℝ) (n k : ℕ) (i : Fin k) : ℝ :=
  if h : (krawtchoukPoly q n k).roots.toFinset.card = k then
    (krawtchoukPoly q n k).roots.toFinset.orderEmbOfFin h i
  else 0

/-- Definitional expansion of `PaperLib.Polynomial.krawtchoukZero`. -/
theorem krawtchoukZero_def (q : ℝ) (n k : ℕ) (i : Fin k) : krawtchoukZero q n k i =
    if h : (krawtchoukPoly q n k).roots.toFinset.card = k then
      (krawtchoukPoly q n k).roots.toFinset.orderEmbOfFin h i
    else 0 := (rfl)

private lemma krawtchoukZero_eq_orderEmbOfFin {q : ℝ} (hq : 1 < q) {n k : ℕ} (hkn : k ≤ n)
    (i : Fin k) : krawtchoukZero q n k i = (krawtchoukPoly q n k).roots.toFinset.orderEmbOfFin
      (card_roots_toFinset_krawtchoukPoly hq hkn) i := by
  simp only [krawtchoukZero_def, card_roots_toFinset_krawtchoukPoly hq hkn, ↓reduceDIte]

/-- For `1 < q` and `k ≤ n`, `krawtchoukZero q n k` is strictly increasing in `i : Fin k`. -/
theorem strictMono_krawtchoukZero {q : ℝ} (hq : 1 < q) {n k : ℕ} (hkn : k ≤ n) :
    StrictMono (krawtchoukZero q n k) := fun i j hij ↦ by
  simp only [krawtchoukZero_eq_orderEmbOfFin hq hkn]
  exact ((krawtchoukPoly q n k).roots.toFinset.orderEmbOfFin _).strictMono hij

/-- For `1 < q` and `k ≤ n`, every `krawtchoukZero q n k i` is a root. -/
theorem krawtchoukZero_mem_roots {q : ℝ} (hq : 1 < q) {n k : ℕ} (hkn : k ≤ n) (i : Fin k) :
    krawtchoukZero q n k i ∈ (krawtchoukPoly q n k).roots :=
  krawtchoukZero_eq_orderEmbOfFin hq hkn i ▸ Multiset.mem_toFinset.mp (orderEmbOfFin_mem _ _ i)

/-- For `1 < q` and `k ≤ n`, `krawtchoukPoly q n k` vanishes at `krawtchoukZero q n k i`. -/
@[simp] theorem eval_krawtchoukZero {q : ℝ} (hq : 1 < q) {n k : ℕ} (hkn : k ≤ n) (i : Fin k) :
    (krawtchoukPoly q n k).eval (krawtchoukZero q n k i) = 0 :=
  ((mem_roots (krawtchoukPoly_ne_zero (by linarith) n k)).mp
    (krawtchoukZero_mem_roots hq hkn i)).eq_zero

/-- For `1 < q` and `k ≤ n`, every `krawtchoukZero q n k i` lies in `Set.Ioo 0 (n : ℝ)`. -/
theorem krawtchoukZero_mem_Ioo {q : ℝ} (hq : 1 < q) {n k : ℕ} (hkn : k ≤ n) (i : Fin k) :
    krawtchoukZero q n k i ∈ Set.Ioo (0 : ℝ) (n : ℝ) :=
  mem_Ioo_of_mem_roots_krawtchoukPoly hq hkn (krawtchoukZero_mem_roots hq hkn i)

/-- Root-enumeration equivalence for `krawtchoukPoly q n k` when `1 < q` and `k ≤ n`. -/
theorem mem_roots_krawtchoukPoly_iff_exists_krawtchoukZero {q : ℝ} (hq : 1 < q) {n k : ℕ}
    (hkn : k ≤ n) {x : ℝ} :
    x ∈ (krawtchoukPoly q n k).roots ↔ ∃ i : Fin k, krawtchoukZero q n k i = x := by
  refine ⟨fun hx ↦ ?_, fun ⟨i, hi⟩ ↦ hi ▸ krawtchoukZero_mem_roots hq hkn i⟩
  have hx' : x ∈ ((krawtchoukPoly q n k).roots.toFinset : Set ℝ) := Multiset.mem_toFinset.mpr hx
  rw [← range_orderEmbOfFin _ (card_roots_toFinset_krawtchoukPoly hq hkn)] at hx'
  rcases hx' with ⟨i, rfl⟩; exact ⟨i, krawtchoukZero_eq_orderEmbOfFin hq hkn i⟩

/-- The smallest real zero of `krawtchoukPoly q n k` for `0 < k` (and `0` at `k = 0`). -/
@[expose]
noncomputable def krawtchoukSmallestZero (q : ℝ) (n k : ℕ) : ℝ :=
  if h : 0 < k then krawtchoukZero q n k ⟨0, h⟩ else 0

/-- Definitional expansion of `PaperLib.Polynomial.krawtchoukSmallestZero`. -/
theorem krawtchoukSmallestZero_def (q : ℝ) (n k : ℕ) :
    krawtchoukSmallestZero q n k = if h : 0 < k then krawtchoukZero q n k ⟨0, h⟩ else 0 := (rfl)

/-- The largest real zero of `krawtchoukPoly q n k` for `0 < k` (and `0` at `k = 0`). -/
@[expose]
noncomputable def krawtchoukLargestZero (q : ℝ) (n k : ℕ) : ℝ :=
  if h : 0 < k then krawtchoukZero q n k ⟨k - 1, Nat.sub_lt h zero_lt_one⟩ else 0

/-- Definitional expansion of `PaperLib.Polynomial.krawtchoukLargestZero`. -/
theorem krawtchoukLargestZero_def (q : ℝ) (n k : ℕ) : krawtchoukLargestZero q n k =
    if h : 0 < k then krawtchoukZero q n k ⟨k - 1, Nat.sub_lt h zero_lt_one⟩ else 0 := (rfl)

/-- For `1 < q` and `1 ≤ k ≤ n`, `krawtchoukSmallestZero q n k` is a root. -/
theorem krawtchoukSmallestZero_mem_roots {q : ℝ} (hq : 1 < q) {n k : ℕ} (hk : 1 ≤ k)
    (hkn : k ≤ n) : krawtchoukSmallestZero q n k ∈ (krawtchoukPoly q n k).roots := by
  simp only [krawtchoukSmallestZero_def, show 0 < k from hk, ↓reduceDIte]
  exact krawtchoukZero_mem_roots hq hkn ⟨0, hk⟩

/-- For `1 < q` and `1 ≤ k ≤ n`, `krawtchoukPoly q n k` vanishes at `krawtchoukSmallestZero`. -/
@[simp] theorem eval_krawtchoukSmallestZero {q : ℝ} (hq : 1 < q) {n k : ℕ} (hk : 1 ≤ k)
    (hkn : k ≤ n) : (krawtchoukPoly q n k).eval (krawtchoukSmallestZero q n k) = 0 := by
  simp only [krawtchoukSmallestZero_def, show 0 < k from hk, ↓reduceDIte]
  exact eval_krawtchoukZero hq hkn ⟨0, hk⟩

/-- For `1 < q` and `1 ≤ k ≤ n`, `krawtchoukSmallestZero q n k ∈ Set.Ioo 0 (n : ℝ)`. -/
theorem krawtchoukSmallestZero_mem_Ioo {q : ℝ} (hq : 1 < q) {n k : ℕ} (hk : 1 ≤ k)
    (hkn : k ≤ n) : krawtchoukSmallestZero q n k ∈ Set.Ioo (0 : ℝ) (n : ℝ) :=
  mem_Ioo_of_mem_roots_krawtchoukPoly hq hkn (krawtchoukSmallestZero_mem_roots hq hk hkn)

/-- For `1 < q` and `1 ≤ k ≤ n`, `krawtchoukLargestZero q n k` is a root. -/
theorem krawtchoukLargestZero_mem_roots {q : ℝ} (hq : 1 < q) {n k : ℕ} (hk : 1 ≤ k)
    (hkn : k ≤ n) : krawtchoukLargestZero q n k ∈ (krawtchoukPoly q n k).roots := by
  simp only [krawtchoukLargestZero_def, show 0 < k from hk, ↓reduceDIte]
  exact krawtchoukZero_mem_roots hq hkn ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩

/-- For `1 < q` and `1 ≤ k ≤ n`, `krawtchoukPoly q n k` vanishes at `krawtchoukLargestZero`. -/
@[simp] theorem eval_krawtchoukLargestZero {q : ℝ} (hq : 1 < q) {n k : ℕ} (hk : 1 ≤ k)
    (hkn : k ≤ n) : (krawtchoukPoly q n k).eval (krawtchoukLargestZero q n k) = 0 := by
  simp only [krawtchoukLargestZero_def, show 0 < k from hk, ↓reduceDIte]
  exact eval_krawtchoukZero hq hkn ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩

/-- For `1 < q` and `1 ≤ k ≤ n`, `krawtchoukLargestZero q n k ∈ Set.Ioo 0 (n : ℝ)`. -/
theorem krawtchoukLargestZero_mem_Ioo {q : ℝ} (hq : 1 < q) {n k : ℕ} (hk : 1 ≤ k)
    (hkn : k ≤ n) : krawtchoukLargestZero q n k ∈ Set.Ioo (0 : ℝ) (n : ℝ) :=
  mem_Ioo_of_mem_roots_krawtchoukPoly hq hkn (krawtchoukLargestZero_mem_roots hq hk hkn)

/-- Lower extremity: `krawtchoukSmallestZero q n k ≤ krawtchoukZero q n k i`. -/
theorem krawtchoukSmallestZero_le {q : ℝ} (hq : 1 < q) {n k : ℕ} (hkn : k ≤ n) (i : Fin k) :
    krawtchoukSmallestZero q n k ≤ krawtchoukZero q n k i := by
  simp only [krawtchoukSmallestZero_def, i.pos, ↓reduceDIte]
  exact (strictMono_krawtchoukZero hq hkn).monotone (Fin.mk_le_mk.mpr (Nat.zero_le i.val))

/-- Upper extremity: `krawtchoukZero q n k i ≤ krawtchoukLargestZero q n k`. -/
theorem le_krawtchoukLargestZero {q : ℝ} (hq : 1 < q) {n k : ℕ} (hkn : k ≤ n) (i : Fin k) :
    krawtchoukZero q n k i ≤ krawtchoukLargestZero q n k := by
  simp only [krawtchoukLargestZero_def, i.pos, ↓reduceDIte]
  exact (strictMono_krawtchoukZero hq hkn).monotone (Fin.mk_le_mk.mpr (by omega))

/-- Lower-bound characterization of `krawtchoukSmallestZero q n k`. -/
theorem le_krawtchoukSmallestZero_iff {q : ℝ} (hq : 1 < q) {n k : ℕ} (hk : 1 ≤ k)
    (hkn : k ≤ n) {B : ℝ} :
    B ≤ krawtchoukSmallestZero q n k ↔ ∀ r ∈ (krawtchoukPoly q n k).roots, B ≤ r :=
  ⟨fun hB _ hr ↦ let ⟨i, hi⟩ := (mem_roots_krawtchoukPoly_iff_exists_krawtchoukZero hq hkn).mp hr
    hi ▸ hB.trans (krawtchoukSmallestZero_le hq hkn i),
   fun hall ↦ hall _ (krawtchoukSmallestZero_mem_roots hq hk hkn)⟩

/-- Upper-bound characterization of `krawtchoukLargestZero q n k`. -/
theorem krawtchoukLargestZero_le_iff {q : ℝ} (hq : 1 < q) {n k : ℕ} (hk : 1 ≤ k)
    (hkn : k ≤ n) {B : ℝ} :
    krawtchoukLargestZero q n k ≤ B ↔ ∀ r ∈ (krawtchoukPoly q n k).roots, r ≤ B :=
  ⟨fun hB _ hr ↦ let ⟨i, hi⟩ := (mem_roots_krawtchoukPoly_iff_exists_krawtchoukZero hq hkn).mp hr
    hi ▸ (le_krawtchoukLargestZero hq hkn i).trans hB,
   fun hall ↦ hall _ (krawtchoukLargestZero_mem_roots hq hk hkn)⟩

/-! ### Section 5: Derivative Roots by Rolle's Theorem -/

private lemma derivative_krawtchoukPoly_coeff {q : ℝ} (hq : q ≠ 0) (n : ℕ) {k : ℕ}
    (hk : 1 ≤ k) : (krawtchoukPoly q n k).derivative.coeff (k - 1) ≠ 0 := by
  rw [coeff_derivative, show k - 1 + 1 = k by omega, coeff_krawtchoukPoly_self,
    show ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) by rw [Nat.cast_sub hk, Nat.cast_one]; ring]
  exact mul_ne_zero (div_ne_zero (pow_ne_zero k (neg_ne_zero.mpr hq)) (by positivity))
    (Nat.cast_ne_zero.mpr (by omega))

private lemma natDegree_derivative_krawtchoukPoly {q : ℝ} (hq : q ≠ 0) (n : ℕ) {k : ℕ}
    (hk : 1 ≤ k) : (krawtchoukPoly q n k).derivative.natDegree = k - 1 :=
  le_antisymm ((natDegree_derivative_le _).trans_eq (congrArg (· - 1)
    (natDegree_krawtchoukPoly hq n k)))
    (le_natDegree_of_ne_zero (derivative_krawtchoukPoly_coeff hq n hk))

private lemma exists_deriv_zero_between {q : ℝ} (hq : 1 < q) {n k : ℕ} (hkn : k ≤ n)
    (j : Fin (k - 1)) :
    ∃ c ∈ Set.Ioo (krawtchoukZero q n k ⟨j.val, by omega⟩)
        (krawtchoukZero q n k ⟨j.val + 1, by omega⟩),
      (krawtchoukPoly q n k).derivative.eval c = 0 := by
  have hlt := strictMono_krawtchoukZero hq hkn (Fin.mk_lt_mk.mpr (Nat.lt_succ_self j.val) :
    (⟨j.val, by omega⟩ : Fin k) < ⟨j.val + 1, by omega⟩)
  obtain ⟨c, hc, hdc⟩ := exists_deriv_eq_zero hlt (krawtchoukPoly q n k).continuous.continuousOn
    (by rw [eval_krawtchoukZero hq hkn, eval_krawtchoukZero hq hkn])
  exact ⟨c, hc, Polynomial.deriv (krawtchoukPoly q n k) ▸ hdc⟩

private noncomputable def rolleDerivWitness {q : ℝ} (hq : 1 < q) {n k : ℕ} (hkn : k ≤ n)
    (j : Fin (k - 1)) : ℝ := (exists_deriv_zero_between hq hkn j).choose

private lemma strictMono_rolleDerivWitness {q : ℝ} (hq : 1 < q) {n k : ℕ} (hkn : k ≤ n) :
    StrictMono (rolleDerivWitness hq hkn) := fun i j hij ↦
  (exists_deriv_zero_between hq hkn i).choose_spec.1.2.trans_le
    (((strictMono_krawtchoukZero hq hkn).monotone (Fin.mk_le_mk.mpr hij)).trans
      (exists_deriv_zero_between hq hkn j).choose_spec.1.1.le)

private lemma rolleDerivWitness_image_eq {q : ℝ} (hq : 1 < q) {n k : ℕ} (hk : 1 ≤ k)
    (hkn : k ≤ n) : Finset.univ.image (rolleDerivWitness hq hkn) =
      (krawtchoukPoly q n k).derivative.roots.toFinset := by
  classical
  have hne : (krawtchoukPoly q n k).derivative ≠ 0 := fun h0 ↦
    derivative_krawtchoukPoly_coeff (by linarith) n hk (by rw [h0, coeff_zero])
  refine Finset.eq_of_subset_of_card_le (fun r hr ↦ ?_) (by
    rw [card_image_of_injective _ (strictMono_rolleDerivWitness hq hkn).injective, card_fin]
    exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans_eq
      (natDegree_derivative_krawtchoukPoly (by linarith) n hk)))
  rcases mem_image.mp hr with ⟨j, _, rfl⟩
  rw [Multiset.mem_toFinset, mem_roots hne, IsRoot.def]
  exact (exists_deriv_zero_between hq hkn j).choose_spec.2

/-- For `1 < q` and `1 ≤ k ≤ n`, `(krawtchoukPoly q n k).derivative` has `k - 1` distinct
real roots. -/
theorem card_roots_toFinset_derivative_krawtchoukPoly {q : ℝ} (hq : 1 < q) {n k : ℕ}
    (hk : 1 ≤ k) (hkn : k ≤ n) :
    (krawtchoukPoly q n k).derivative.roots.toFinset.card = k - 1 := by
  classical
  rw [← rolleDerivWitness_image_eq hq hk hkn,
    card_image_of_injective _ (strictMono_rolleDerivWitness hq hkn).injective, card_fin]

/-- For `1 < q` and `1 ≤ k ≤ n`, `(krawtchoukPoly q n k).derivative` has `k - 1` roots counted
with multiplicity. -/
theorem card_roots_derivative_krawtchoukPoly {q : ℝ} (hq : 1 < q) {n k : ℕ} (hk : 1 ≤ k)
    (hkn : k ≤ n) : (krawtchoukPoly q n k).derivative.roots.card = k - 1 := by
  classical
  have h1 := (card_roots_toFinset_derivative_krawtchoukPoly hq hk hkn).symm.le.trans
    (Multiset.toFinset_card_le _)
  have h2 := (card_roots' (krawtchoukPoly q n k).derivative).trans_eq
    (natDegree_derivative_krawtchoukPoly (by linarith) n hk)
  omega

/-- For `1 < q` and `1 ≤ k ≤ n`, `(krawtchoukPoly q n k).derivative` splits over `ℝ`. -/
theorem splits_derivative_krawtchoukPoly {q : ℝ} (hq : 1 < q) {n k : ℕ} (hk : 1 ≤ k)
    (hkn : k ≤ n) : (krawtchoukPoly q n k).derivative.Splits :=
  splits_iff_card_roots.mpr ((card_roots_derivative_krawtchoukPoly hq hk hkn).trans
    (natDegree_derivative_krawtchoukPoly (by linarith) n hk).symm)

/-- For `1 < q` and `1 ≤ k ≤ n`, all roots of `(krawtchoukPoly q n k).derivative` are simple. -/
theorem nodup_roots_derivative_krawtchoukPoly {q : ℝ} (hq : 1 < q) {n k : ℕ} (hk : 1 ≤ k)
    (hkn : k ≤ n) : (krawtchoukPoly q n k).derivative.roots.Nodup := by
  classical
  exact Multiset.toFinset_card_eq_card_iff_nodup.mp
    ((card_roots_toFinset_derivative_krawtchoukPoly hq hk hkn).trans
      (card_roots_derivative_krawtchoukPoly hq hk hkn).symm)

/-- Every root of `(krawtchoukPoly q n k).derivative` lies strictly between
`krawtchoukSmallestZero q n k` and `krawtchoukLargestZero q n k` (`1 < q`, `1 ≤ k ≤ n`). -/
theorem mem_Ioo_of_mem_roots_derivative_krawtchoukPoly {q : ℝ} (hq : 1 < q) {n k : ℕ}
    (hk : 1 ≤ k) (hkn : k ≤ n) {r : ℝ} (hr : r ∈ (krawtchoukPoly q n k).derivative.roots) :
    krawtchoukSmallestZero q n k < r ∧ r < krawtchoukLargestZero q n k := by
  classical
  rcases mem_image.mp (rolleDerivWitness_image_eq hq hk hkn ▸ Multiset.mem_toFinset.mpr hr)
    with ⟨j, _, rfl⟩
  have hj := (exists_deriv_zero_between hq hkn j).choose_spec.1
  exact ⟨(krawtchoukSmallestZero_le hq hkn _).trans_lt hj.1,
    hj.2.trans_le (le_krawtchoukLargestZero hq hkn _)⟩

/-- The smallest real zero of `(krawtchoukPoly q n k).derivative` when `1 < k`. -/
@[expose]
noncomputable def krawtchoukDerivSmallestZero (q : ℝ) (n k : ℕ) : ℝ :=
  if h : (krawtchoukPoly q n k).derivative.roots.toFinset.card = k - 1 then
    if hk : 0 < k - 1 then
      (krawtchoukPoly q n k).derivative.roots.toFinset.orderEmbOfFin h ⟨0, hk⟩
    else 0
  else 0

/-- Definitional expansion of `PaperLib.Polynomial.krawtchoukDerivSmallestZero`. -/
theorem krawtchoukDerivSmallestZero_def (q : ℝ) (n k : ℕ) : krawtchoukDerivSmallestZero q n k =
    if h : (krawtchoukPoly q n k).derivative.roots.toFinset.card = k - 1 then
      if hk : 0 < k - 1 then
        (krawtchoukPoly q n k).derivative.roots.toFinset.orderEmbOfFin h ⟨0, hk⟩
      else 0
    else 0 := (rfl)

/-- For `1 < q` and `2 ≤ k ≤ n`, `krawtchoukDerivSmallestZero q n k` is a derivative root. -/
theorem krawtchoukDerivSmallestZero_mem_roots {q : ℝ} (hq : 1 < q) {n k : ℕ} (hk : 2 ≤ k)
    (hkn : k ≤ n) :
    krawtchoukDerivSmallestZero q n k ∈ (krawtchoukPoly q n k).derivative.roots := by
  simp only [krawtchoukDerivSmallestZero_def,
    card_roots_toFinset_derivative_krawtchoukPoly hq (by omega) hkn,
    show 0 < k - 1 by omega, ↓reduceDIte]
  exact Multiset.mem_toFinset.mp (orderEmbOfFin_mem _ _ ⟨0, by omega⟩)

/-- For `1 < q` and `2 ≤ k ≤ n`, `(krawtchoukPoly q n k).derivative` vanishes at
`krawtchoukDerivSmallestZero q n k`. -/
@[simp] theorem eval_krawtchoukDerivSmallestZero {q : ℝ} (hq : 1 < q) {n k : ℕ} (hk : 2 ≤ k)
    (hkn : k ≤ n) :
    (krawtchoukPoly q n k).derivative.eval (krawtchoukDerivSmallestZero q n k) = 0 :=
  ((mem_roots fun h0 ↦ derivative_krawtchoukPoly_coeff (by linarith) n (Nat.one_le_of_lt hk)
    (by rw [h0, coeff_zero])).mp (krawtchoukDerivSmallestZero_mem_roots hq hk hkn)).eq_zero

/-- For `1 < q` and `2 ≤ k ≤ n`, `krawtchoukSmallestZero q n k < krawtchoukDerivSmallestZero`. -/
theorem krawtchoukSmallestZero_lt_krawtchoukDerivSmallestZero {q : ℝ} (hq : 1 < q) {n k : ℕ}
    (hk : 2 ≤ k) (hkn : k ≤ n) :
    krawtchoukSmallestZero q n k < krawtchoukDerivSmallestZero q n k :=
  (mem_Ioo_of_mem_roots_derivative_krawtchoukPoly hq (by omega) hkn
    (krawtchoukDerivSmallestZero_mem_roots hq hk hkn)).1

/-- For `1 < q` and `2 ≤ k ≤ n`, `krawtchoukDerivSmallestZero < krawtchoukLargestZero q n k`. -/
theorem krawtchoukDerivSmallestZero_lt_krawtchoukLargestZero {q : ℝ} (hq : 1 < q) {n k : ℕ}
    (hk : 2 ≤ k) (hkn : k ≤ n) :
    krawtchoukDerivSmallestZero q n k < krawtchoukLargestZero q n k :=
  (mem_Ioo_of_mem_roots_derivative_krawtchoukPoly hq (by omega) hkn
    (krawtchoukDerivSmallestZero_mem_roots hq hk hkn)).2

/-! ### Section 6: Uniform Rescaled Approximation and Root Asymptotic Limit -/

/-- Rescaled Krawtchouk evaluation `(krawtchoukPoly q n k).eval (n * y) / n ^ k`. -/
@[expose]
noncomputable def krawtchoukRescaledEval (q : ℝ) (n k : ℕ) (y : ℝ) : ℝ :=
  (krawtchoukPoly q n k).eval ((n : ℝ) * y) / (n : ℝ) ^ k

/-- Definitional expansion of `PaperLib.Polynomial.krawtchoukRescaledEval`. -/
theorem krawtchoukRescaledEval_def (q : ℝ) (n k : ℕ) (y : ℝ) : krawtchoukRescaledEval q n k y =
    (krawtchoukPoly q n k).eval ((n : ℝ) * y) / (n : ℝ) ^ k := (rfl)

private lemma abs_prod_sub_prod_le (u v : ℕ → ℝ) : ∀ r : ℕ, (∀ i ∈ range r, |u i| ≤ 1) →
    (∀ i ∈ range r, |v i| ≤ 1) → |∏ i ∈ range r, u i| ≤ 1 ∧
      |∏ i ∈ range r, u i - ∏ i ∈ range r, v i| ≤ ∑ i ∈ range r, |u i - v i|
  | 0, _, _ => by simp
  | r + 1, hu, hv => by
    have hr : r ∈ range (r + 1) := mem_range.mpr (Nat.lt_succ_self r)
    obtain ⟨hp, hd⟩ := abs_prod_sub_prod_le u v r
      (fun i hi ↦ hu i (mem_range.mpr ((mem_range.mp hi).trans (Nat.lt_succ_self r))))
      (fun i hi ↦ hv i (mem_range.mpr ((mem_range.mp hi).trans (Nat.lt_succ_self r))))
    refine ⟨?_, ?_⟩
    · rw [prod_range_succ, abs_mul]
      exact (mul_le_mul hp (hu r hr) (abs_nonneg _) zero_le_one).trans_eq (mul_one _)
    · rw [prod_range_succ, prod_range_succ, sum_range_succ, add_comm,
        show (∏ i ∈ range r, u i) * u r - (∏ i ∈ range r, v i) * v r =
          (∏ i ∈ range r, u i) * (u r - v r) +
          ((∏ i ∈ range r, u i) - ∏ i ∈ range r, v i) * v r by ring]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul]; exact (mul_le_mul_of_nonneg_right hp (abs_nonneg _)).trans_eq (one_mul _)
      · rw [abs_mul]; exact (mul_le_mul hd (hv r hr) (abs_nonneg _)
          (sum_nonneg fun _ _ ↦ abs_nonneg _)).trans_eq (mul_one _)

private lemma abs_prod_shift_sub_pow_le {n k m : ℕ} (hm : m ≤ k) (hn : (0 : ℝ) < n)
    (a s : ℝ) (ha0 : |a| ≤ 1) (hs : |s| = 1)
    (has : ∀ i ∈ range m, |a + s * ((i : ℝ) / (n : ℝ))| ≤ 1) :
    |∏ i ∈ range m, (a + s * ((i : ℝ) / (n : ℝ)))| ≤ 1 ∧
      |∏ i ∈ range m, (a + s * ((i : ℝ) / (n : ℝ))) - a ^ m| ≤ (m : ℝ) * ((k : ℝ) / (n : ℝ)) := by
  obtain ⟨h1, hdiff⟩ := abs_prod_sub_prod_le
    (fun i ↦ a + s * ((i : ℝ) / (n : ℝ))) (fun _ ↦ a) m has (fun _ _ ↦ ha0)
  rw [prod_const, card_range] at hdiff
  have hbd : ∀ i ∈ range m, |a + s * ((i : ℝ) / (n : ℝ)) - a| ≤ (k : ℝ) / (n : ℝ) := fun i hi ↦ by
    rw [add_sub_cancel_left, abs_mul, hs, one_mul, abs_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (by have := mem_range.mp hi; omega)) hn.le
  exact ⟨h1, hdiff.trans ((sum_le_sum hbd).trans_eq (by simp))⟩

/-- Uniform `O(1 / n)` approximation of `krawtchoukRescaledEval q n k y` on `[0, 1]`
for `1 < q` and `1 ≤ k ≤ n`. -/
theorem abs_krawtchoukRescaledEval_sub_le {q : ℝ} (hq : 1 < q) {n k : ℕ} (hk : 1 ≤ k)
    (hkn : k ≤ n) {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    |krawtchoukRescaledEval q n k y - ((-1 : ℝ) ^ k / (k ! : ℝ)) * (q * y - (q - 1)) ^ k| ≤
      ((k : ℝ) ^ 2 * q ^ k / (k ! : ℝ)) / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let P1 : ℕ → ℝ := fun t ↦ ∏ i ∈ range t, (y + (-1 : ℝ) * ((i : ℝ) / (n : ℝ)))
  let P2 : ℕ → ℝ := fun t ↦ ∏ i ∈ range (k - t), ((y - 1) + (1 : ℝ) * ((i : ℝ) / (n : ℝ)))
  let S1 : ℝ := ∑ t ∈ range (k + 1), (k.choose t : ℝ) * (q - 1) ^ (k - t) * (P1 t * P2 t)
  let S2 : ℝ :=
    ∑ t ∈ range (k + 1), (k.choose t : ℝ) * (q - 1) ^ (k - t) * (y ^ t * (y - 1) ^ (k - t))
  have hrescaled : krawtchoukRescaledEval q n k y = ((-1 : ℝ) ^ k / (k ! : ℝ)) * S1 := by
    rw [krawtchoukRescaledEval_def, krawtchoukPoly_def, eval_mul, eval_C, eval_finsetSum,
      mul_div_assoc]; congr 1; rw [sum_div]; refine sum_congr rfl fun t ht ↦ ?_
    have htk : t ≤ k := Nat.lt_succ_iff.mp (mem_range.mp ht)
    rw [eval_mul, eval_mul, eval_C, eval_prod, eval_prod, show (n : ℝ) ^ k =
        (n : ℝ) ^ t * (n : ℝ) ^ (k - t) by rw [← pow_add, Nat.add_sub_of_le htk],
      ← show (∏ i ∈ range t, (X - C (i : ℝ)).eval ((n : ℝ) * y)) / (n : ℝ) ^ t = P1 t by
        rw [show (n : ℝ) ^ t = ∏ _ ∈ range t, (n : ℝ) by simp, ← prod_div_distrib]
        exact prod_congr rfl fun i _ ↦ by
          rw [eval_sub, eval_X, eval_C]; field_simp [hn_pos.ne']; ring,
      ← show (∏ i ∈ range (k - t), (X - C ((n : ℝ) - (i : ℝ))).eval ((n : ℝ) * y)) /
          (n : ℝ) ^ (k - t) = P2 t by
        rw [show (n : ℝ) ^ (k - t) = ∏ _ ∈ range (k - t), (n : ℝ) by simp, ← prod_div_distrib]
        exact prod_congr rfl fun i _ ↦ by
          rw [eval_sub, eval_X, eval_C]; field_simp [hn_pos.ne']; ring]; ring
  have hbinom : (q * y - (q - 1)) ^ k = S2 := by
    rw [show q * y - (q - 1) = y + (q - 1) * (y - 1) by ring, add_pow]
    exact sum_congr rfl fun t _ ↦ by rw [mul_pow]; ring
  have hterm : ∀ t ∈ range (k + 1),
      |P1 t * P2 t - y ^ t * (y - 1) ^ (k - t)| ≤ (k : ℝ) ^ 2 / (n : ℝ) := fun t ht ↦ by
    have htk : t ≤ k := Nat.lt_succ_iff.mp (mem_range.mp ht)
    have hy1 : |y| ≤ 1 := abs_le.mpr ⟨by linarith [hy.1], hy.2⟩
    have hy2 : |y - 1| ≤ 1 := abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hbd : ∀ m ≤ k, ∀ i ∈ range m, (0 : ℝ) ≤ (i : ℝ) / n ∧ (i : ℝ) / n ≤ 1 := fun m _ i hi ↦
      ⟨by positivity, div_le_one_of_le₀ (Nat.cast_le.mpr (by have := mem_range.mp hi; omega))
        hn_pos.le⟩
    obtain ⟨_, hAB⟩ := abs_prod_shift_sub_pow_le htk hn_pos y (-1) hy1 (by norm_num) fun i hi ↦
      abs_le.mpr ⟨by linarith [(hbd t htk i hi).2, hy.1], by linarith [(hbd t htk i hi).1, hy.2]⟩
    obtain ⟨hC1, hCD⟩ := abs_prod_shift_sub_pow_le (Nat.sub_le k t) hn_pos (y - 1) 1 hy2
      (by norm_num) fun i hi ↦ abs_le.mpr ⟨by linarith [(hbd _ (Nat.sub_le k t) i hi).1, hy.1],
        by linarith [(hbd _ (Nat.sub_le k t) i hi).2, hy.2]⟩
    rw [show P1 t * P2 t - y ^ t * (y - 1) ^ (k - t) =
      (P1 t - y ^ t) * P2 t + y ^ t * (P2 t - (y - 1) ^ (k - t)) by ring]
    have h1 : |(P1 t - y ^ t) * P2 t| ≤ (t : ℝ) * ((k : ℝ) / n) * 1 := by
      rw [abs_mul]; exact mul_le_mul hAB hC1 (abs_nonneg _) (by positivity)
    have h2 :
        |y ^ t * (P2 t - (y - 1) ^ (k - t))| ≤ 1 * (((k - t : ℕ) : ℝ) * ((k : ℝ) / n)) := by
      rw [abs_mul]
      exact mul_le_mul ((abs_pow y t).symm ▸ pow_le_one₀ (abs_nonneg _) hy1)
        hCD (abs_nonneg _) zero_le_one
    refine (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq ?_)
    rw [show (t : ℝ) * ((k : ℝ) / n) * 1 + 1 * (((k - t : ℕ) : ℝ) * ((k : ℝ) / n)) =
      (((t + (k - t) : ℕ) : ℝ) * ((k : ℝ) / n)) by push_cast; ring, Nat.add_sub_of_le htk]; ring
  have hsum_abs : |S1 - S2| ≤ q ^ k * ((k : ℝ) ^ 2 / (n : ℝ)) := by
    have hq1 : 0 ≤ q - 1 := sub_nonneg.mpr hq.le
    rw [show S1 - S2 = ∑ t ∈ range (k + 1), (k.choose t : ℝ) * (q - 1) ^ (k - t) *
        (P1 t * P2 t - y ^ t * (y - 1) ^ (k - t)) by
      dsimp only [S1, S2]; rw [← sum_sub_distrib]; exact sum_congr rfl fun t _ ↦ by ring]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun t ↦ (k.choose t : ℝ) *
        (q - 1) ^ (k - t) * ((k : ℝ) ^ 2 / (n : ℝ))) fun t ht ↦ by
      have hw : 0 ≤ (k.choose t : ℝ) * (q - 1) ^ (k - t) :=
        mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq1 _)
      rw [abs_mul, abs_of_nonneg hw]
      exact mul_le_mul_of_nonneg_left (hterm t ht) hw).trans_eq ?_)
    rw [← sum_mul, show ∑ t ∈ range (k + 1), (k.choose t : ℝ) * (q - 1) ^ (k - t) =
        ∑ t ∈ range (k + 1), (1 : ℝ) ^ t * (q - 1) ^ (k - t) * (k.choose t : ℝ) from
      sum_congr rfl fun t _ ↦ by simp [mul_comm], ← add_pow, show (1 : ℝ) + (q - 1) = q by ring]
  rw [hrescaled, hbinom, ← mul_sub, abs_mul, show |(-1 : ℝ) ^ k / (k ! : ℝ)| = 1 / (k ! : ℝ) by
    rw [abs_div, abs_pow, abs_neg, abs_one, one_pow,
      abs_of_pos (Nat.cast_pos.mpr k.factorial_pos)]]
  exact (mul_le_mul_of_nonneg_left hsum_abs (by positivity)).trans_eq (by ring)

/-- Quantitative convergence rate for every root `r` of `krawtchoukPoly q n k`
(`1 < q`, `1 ≤ k ≤ n`): `|r / n - (q - 1) / q| ^ k ≤ k ^ 2 / n`. -/
theorem pow_abs_root_div_sub_le_of_mem_roots {q : ℝ} (hq : 1 < q) {n k : ℕ} (hk : 1 ≤ k)
    (hkn : k ≤ n) {r : ℝ} (hr : r ∈ (krawtchoukPoly q n k).roots) :
    |r / (n : ℝ) - (q - 1) / q| ^ k ≤ (k : ℝ) ^ 2 / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr_Ioo := mem_Ioo_of_mem_roots_krawtchoukPoly hq hkn hr
  have hbound := abs_krawtchoukRescaledEval_sub_le hq hk hkn
    ⟨div_nonneg hr_Ioo.1.le hn_pos.le, (div_le_one hn_pos).mpr hr_Ioo.2.le⟩
  rw [show krawtchoukRescaledEval q n k (r / (n : ℝ)) = 0 by
      rw [krawtchoukRescaledEval_def, mul_div_cancel₀ _ hn_pos.ne',
        ((mem_roots (krawtchoukPoly_ne_zero (by linarith) n k)).mp hr).eq_zero, zero_div],
    zero_sub, abs_neg, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
    abs_of_pos (Nat.cast_pos.mpr k.factorial_pos), abs_pow] at hbound
  have hkf : (0 : ℝ) < (k ! : ℝ) := Nat.cast_pos.mpr k.factorial_pos
  have hq_pos : 0 < q := by linarith
  refine le_of_mul_le_mul_left ?_ (pow_pos hq_pos k)
  rw [show q ^ k * |r / (n : ℝ) - (q - 1) / q| ^ k = |q * (r / (n : ℝ)) - (q - 1)| ^ k by
    rw [show q * (r / (n : ℝ)) - (q - 1) = q * (r / (n : ℝ) - (q - 1) / q) by
      field_simp [hq_pos.ne'], abs_mul, abs_of_pos hq_pos, mul_pow]]
  have hm := mul_le_mul_of_nonneg_left hbound hkf.le
  rwa [← mul_assoc, mul_one_div_cancel hkf.ne', one_mul, show (k ! : ℝ) * ((k : ℝ) ^ 2 *
    q ^ k / (k ! : ℝ) / (n : ℝ)) = q ^ k * ((k : ℝ) ^ 2 / (n : ℝ)) by field_simp [hkf.ne']] at hm

/-- Every ordered zero `krawtchoukZero q n k (i n) / n` converges to `(q - 1) / q` as `n → ∞`
for fixed `q > 1` and `1 ≤ k`. -/
theorem tendsto_krawtchoukZero_div {q : ℝ} (hq : 1 < q) {k : ℕ} (hk : 1 ≤ k) (i : ℕ → Fin k) :
    Tendsto (fun n : ℕ ↦ krawtchoukZero q n k (i n) / (n : ℝ)) atTop (nhds ((q - 1) / q)) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨M, hM⟩ := exists_nat_gt ((k : ℝ) ^ 2 / ε ^ k)
  refine ⟨max k M, fun n hn ↦ ?_⟩
  have hkn : k ≤ n := (le_max_left k M).trans hn
  have hlt : |krawtchoukZero q n k (i n) / (n : ℝ) - (q - 1) / q| ^ k < ε ^ k :=
    (pow_abs_root_div_sub_le_of_mem_roots hq hk hkn
      (krawtchoukZero_mem_roots hq hkn (i n))).trans_lt (by
        rw [div_lt_iff₀ (Nat.cast_pos.mpr (by omega)), mul_comm]
        exact (div_lt_iff₀ (pow_pos hε k)).mp
          (hM.trans_le (Nat.cast_le.mpr ((le_max_right k M).trans hn))))
  rw [Real.dist_eq]; by_contra hge; push Not at hge
  exact not_lt_of_ge (pow_le_pow_left₀ hε.le hge k) hlt

/-- Asymptotic limit of the smallest zero: `krawtchoukSmallestZero q n k / n → (q - 1) / q`. -/
theorem tendsto_krawtchoukSmallestZero_div {q : ℝ} (hq : 1 < q) {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun n : ℕ ↦ krawtchoukSmallestZero q n k / (n : ℝ)) atTop (nhds ((q - 1) / q)) := by
  simpa [krawtchoukSmallestZero_def, show 0 < k from hk] using
    tendsto_krawtchoukZero_div hq hk (fun _ ↦ ⟨0, hk⟩)

/-- Asymptotic limit of the largest zero: `krawtchoukLargestZero q n k / n → (q - 1) / q`. -/
theorem tendsto_krawtchoukLargestZero_div {q : ℝ} (hq : 1 < q) {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun n : ℕ ↦ krawtchoukLargestZero q n k / (n : ℝ)) atTop (nhds ((q - 1) / q)) := by
  simpa [krawtchoukLargestZero_def, show 0 < k from hk] using
    tendsto_krawtchoukZero_div hq hk (fun _ ↦ ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩)

/-! ### Section 7: Concrete Witnesses and Parameter Sharpness -/

private lemma krawtchoukPoly_two_two (q : ℝ) : krawtchoukPoly q 2 2 =
    C (q ^ 2 / 2) * X ^ 2 - C ((3 * q ^ 2 - 2 * q) / 2) * X + C ((q - 1) ^ 2) := by
  rw [krawtchoukPoly_def, sum_range_succ, sum_range_succ, sum_range_one]
  simp only [prod_range_succ, range_zero, prod_empty, Nat.cast_zero, sub_zero, Nat.cast_one,
    Nat.cast_ofNat, Nat.sub_zero, Nat.sub_self, mul_one, one_mul, pow_zero, pow_one,
    Nat.factorial_two, C_0, C_1, show (2 : ℕ) - 1 = 1 by rfl, show (2 : ℝ) - 1 = 1 by norm_num,
    show ((2 : ℕ).choose 0 : ℝ) = 1 by norm_num, show ((2 : ℕ).choose 1 : ℝ) = 2 by norm_num,
    show ((2 : ℕ).choose 2 : ℝ) = 1 by norm_num, show (-1 : ℝ) ^ 2 / 2 = 1 / 2 by norm_num]
  conv_rhs =>
    rw [show C (q ^ 2 / 2) = C (1 / 2 : ℝ) * C (q ^ 2) by rw [← C_mul]; congr 1; ring,
      show C ((3 * q ^ 2 - 2 * q) / 2) = C (1 / 2 : ℝ) * C (3 * q ^ 2 - 2 * q) by
        rw [← C_mul]; congr 1; ring,
      show C ((q - 1) ^ 2) = C (1 / 2 : ℝ) * C (2 * (q - 1) ^ 2) by rw [← C_mul]; congr 1; ring]
  simp only [C_sub, C_mul, C_pow, C_1, map_ofNat]; ring

/-- Positive witness over `ℚ`: at $(N, s, m) = (2, 3, 1)$, $\deg(K_{1,2,3}) = 1$,
$K_{1,2,3}(0) = 4$, $K_{1,2,3}(1) = 1$, and the squared $\ell^2$ norm equals $36$. -/
example :
    (krawtchoukFieldPoly ℚ 2 3 1).natDegree = 1 ∧
      (krawtchoukFieldPoly ℚ 2 3 1).eval 0 = 4 ∧
      (krawtchoukFieldPoly ℚ 2 3 1).eval 1 = 1 ∧
      (∑ j : Fin 3, (Nat.choose 2 (j : ℕ) : ℚ) * ((3 : ℚ) - 1) ^ (j : ℕ) *
        (krawtchoukFieldPoly ℚ 2 3 1).eval ((j : ℕ) : ℚ) *
        (krawtchoukFieldPoly ℚ 2 3 1).eval ((j : ℕ) : ℚ)) = 36 := by
  refine ⟨natDegree_krawtchoukFieldPoly ℚ 2 (by decide) 1, ?_, ?_, ?_⟩
  · norm_num [eval_zero_krawtchoukFieldPoly]
  · norm_num [eval_one_krawtchoukFieldPoly]
  · have h := sum_choose_mul_krawtchoukFieldPoly ℚ 2 (s := 3) (by decide) (1 : Fin 3) (1 : Fin 3)
    simpa [Fin.val_one] using h.trans (by norm_num)

/-- Sharpness witness for $s \ne 0$ in `natDegree_krawtchoukFieldPoly`: when $s = 0$ and $m = 1$,
$\deg(K_{1,2,0}) = 0 \ne 1$. -/
example :
    (krawtchoukFieldPoly ℚ 2 0 1).natDegree = 0 ∧
      (krawtchoukFieldPoly ℚ 2 0 1).natDegree ≠ 1 := by
  have h : krawtchoukFieldPoly ℚ 2 0 1 = C (-2 : ℚ) := by
    rw [krawtchoukFieldPoly_one]
    simp
  rw [h, natDegree_C]
  exact ⟨rfl, by decide⟩

/-- Concrete witness for `krawtchoukPoly 2 2 1 = -C 2 * X + C 2`: unique zero at `1`. -/
example :
    krawtchoukPoly 2 2 1 = -C 2 * X + C 2 ∧
      krawtchoukSmallestZero 2 2 1 = 1 ∧ krawtchoukLargestZero 2 2 1 = 1 := by
  have hp : krawtchoukPoly 2 2 1 = -C 2 * X + C 2 := by rw [krawtchoukPoly_one, C_neg]; norm_num
  have hs := eval_krawtchoukSmallestZero (by norm_num : (1 : ℝ) < 2)
    (by decide) (by decide : 1 ≤ 2)
  have hl := eval_krawtchoukLargestZero (by norm_num : (1 : ℝ) < 2)
    (by decide) (by decide : 1 ≤ 2)
  rw [hp] at hs hl; simp only [eval_add, eval_mul, eval_neg, eval_C, eval_X] at hs hl
  exact ⟨hp, by linarith, by linarith⟩

/-- Concrete witness for `krawtchoukPoly 2 2 2 = C 2 * X ^ 2 - C 4 * X + 1`:
ordered zeros `(2 - √2) / 2` and `(2 + √2) / 2`, with derivative smallest zero `1`. -/
example :
    krawtchoukPoly 2 2 2 = C 2 * X ^ 2 - C 4 * X + 1 ∧
      krawtchoukSmallestZero 2 2 2 = (2 - Real.sqrt 2) / 2 ∧
      krawtchoukLargestZero 2 2 2 = (2 + Real.sqrt 2) / 2 ∧
      krawtchoukDerivSmallestZero 2 2 2 = 1 := by
  have hp : krawtchoukPoly 2 2 2 = C 2 * X ^ 2 - C 4 * X + 1 := by
    rw [krawtchoukPoly_two_two 2]; norm_num [C_1]
  let r : Fin 2 → ℝ := fun i ↦ if i.val = 0 then (2 - Real.sqrt 2) / 2 else (2 + Real.sqrt 2) / 2
  have hmem : ∀ i : Fin 2, r i ∈ (krawtchoukPoly 2 2 2).roots.toFinset := fun i ↦ by
    rw [Multiset.mem_toFinset, mem_roots (krawtchoukPoly_ne_zero (by norm_num) 2 2),
      IsRoot.def, hp]
    simp only [eval_add, eval_sub, eval_mul, eval_C, eval_pow, eval_X, eval_one]
    fin_cases i <;> dsimp [r] <;> nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hmono : StrictMono r := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
    dsimp [r]; linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
  have huniq := Finset.orderEmbOfFin_unique (card_roots_toFinset_krawtchoukPoly
    (by norm_num : (1 : ℝ) < 2) (by decide : 2 ≤ 2)) hmem hmono
  have hev := eval_krawtchoukDerivSmallestZero (by norm_num : (1 : ℝ) < 2)
    (by decide : 2 ≤ 2) (by decide : 2 ≤ 2)
  rw [show (krawtchoukPoly 2 2 2).derivative = C 4 * X - C 4 by
    rw [hp]; simp [map_ofNat]; ring, eval_sub, eval_mul, eval_C, eval_X] at hev
  exact ⟨hp,
    by simpa [krawtchoukSmallestZero_def, krawtchoukZero_eq_orderEmbOfFin
        (by norm_num : (1 : ℝ) < 2) (by decide : 2 ≤ 2), r] using (congrFun huniq 0).symm,
    by simpa [krawtchoukLargestZero_def, krawtchoukZero_eq_orderEmbOfFin
        (by norm_num : (1 : ℝ) < 2) (by decide : 2 ≤ 2), r] using (congrFun huniq 1).symm,
    by linarith⟩

/-- Parameter sharpness witnesses for `q ≤ 1`:
at `q = 1`, endpoint root `0` violates `0 < r < 2`; at `q = 1 / 2`, no real roots;
at `q = 0`, constant `1`. -/
example :
    (krawtchoukPoly 1 2 2 = C (1 / 2 : ℝ) * (X * (X - 1)) ∧
      (0 : ℝ) ∈ (krawtchoukPoly 1 2 2).roots) ∧
    (krawtchoukPoly (1 / 2) 2 2 = C (1 / 8 : ℝ) * (X ^ 2 + X + 2) ∧
      (krawtchoukPoly (1 / 2) 2 2).roots = 0) ∧
    krawtchoukPoly 0 2 2 = 1 := by
  have h1 : krawtchoukPoly 1 2 2 = C (1 / 2 : ℝ) * (X * (X - 1)) := by
    rw [krawtchoukPoly_two_two 1]; norm_num [C_0]; ring
  have hh : krawtchoukPoly (1 / 2) 2 2 = C (1 / 8 : ℝ) * (X ^ 2 + X + 2) := by
    rw [krawtchoukPoly_two_two (1 / 2), show (2 : ℝ[X]) = C 2 from (map_ofNat C 2).symm,
      mul_add, mul_add, ← C_mul]; norm_num [C_neg]
  refine ⟨⟨h1, by rw [mem_roots (krawtchoukPoly_ne_zero one_ne_zero 2 2), IsRoot.def, h1]; simp⟩,
    ⟨hh, by rw [Multiset.eq_zero_iff_forall_notMem]; intro r hr
            have hev := ((mem_roots (krawtchoukPoly_ne_zero (by norm_num) 2 2)).mp hr).eq_zero
            rw [hh, eval_mul, eval_C, eval_add, eval_add, eval_pow, eval_X, eval_ofNat] at hev
            nlinarith⟩, by rw [krawtchoukPoly_two_two 0]; norm_num [C_0, C_1]⟩

end PaperLib.Polynomial
