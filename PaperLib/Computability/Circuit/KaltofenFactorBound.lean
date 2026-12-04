/-
Copyright (c) 2026 The FormalPapers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.RingTheory.Coprime.Basic
public import PaperLib.Computability.Circuit.ArithmeticCircuitComplexity

import CslibFrontier.Computability.Circuit.Arithmetic.ComputedWithin
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PaperLib.Computability.Circuit.BivarSeriesCircuit
import PaperLib.Computability.Circuit.HenselCircuitLifting
import PaperLib.Computability.Circuit.HenselFactorPrep
import PaperLib.Computability.Circuit.HenselModEval
import PaperLib.Computability.Circuit.PolyMulTransfer

/-!
# Kaltofen's Single-Factor Hensel-Lifting Complexity Bound

This module establishes Kaltofen's multivariate polynomial factoring complexity theorem
(`PaperLib.Computability.kaltofen_factor_bound`) over fields of characteristic zero unconditionally
under standard Lean axioms, accompanied by direct base-case bounds (`\deg g = 0` and `e = 1, h = 1`)
and a hypothesis-sharpness counterexample showing that the nonzero-dividend hypothesis `f ≠ 0` is
essential for any dimension-independent factor complexity bound.

## Main results

* `PaperLib.Computability.arithCircuitSize_factor_of_totalDegree_eq_zero`: unconditional base case
  when $\deg g = 0$.
* `PaperLib.Computability.arithCircuitSize_factor_of_eq_one_right`: unconditional base case when
  $e = 1$ and $h = 1$.
* `PaperLib.Computability.not_factor_bound_without_ne_zero`: sharpness counterexample refuting the
  Factor Conjecture bound when $f = 0$ is permitted.
* `PaperLib.Computability.kaltofen_factor_bound`: unconditional proof of Kaltofen's single-factor
  Hensel-lifting bound
  $L(g) \le C \cdot M(d)^2 M(de) (L(f) + n + d \lfloor \log_2 e \rfloor)$.

## References

* E. Kaltofen (1987), *Single-factor Hensel lifting and its application to the straight-line
  complexity of certain polynomials*, in Proceedings of the Nineteenth Annual ACM Symposium on
  Theory of Computing (STOC '87), pp. 443–452, `doi:10.1145/28395.28443`.
* P. Bürgisser (2000), *Completeness and Reduction in Algebraic Complexity Theory*, Algorithms and
  Computation in Mathematics, vol. 7, Springer, Theorem 7.12, `doi:10.1007/978-3-662-04179-6`.
-/

public section

namespace PaperLib.Computability

/-- Unconditional base case $\deg g = 0$ of Kaltofen's factor bound: a constant polynomial $g$ has
circuit size $L(g) = 1$, which is bounded by $M(0)^2 M(0) (L(f) + n + 0)$ over every field $F$. -/
theorem arithCircuitSize_factor_of_totalDegree_eq_zero (F : Type*) [Field F] {n : ℕ}
    (f g : MvPolynomial (Fin n) F) (e : ℕ) (hg : g.totalDegree = 0) :
    arithCircuitSize g ≤
      polyMulComplexity F g.totalDegree ^ 2 * polyMulComplexity F (g.totalDegree * e) *
        (arithCircuitSize f + n + g.totalDegree * Nat.log 2 e) := by
  have hconst : g = MvPolynomial.C g.constantCoeff :=
    MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hg
  have hLg : arithCircuitSize g ≤ 1 := by
    rw [hconst]
    exact arithCircuitSize_le_of_computedWithin (Cslib.Circuits.Arithmetic.computedWithin_C _)
  have hM1 : 1 ≤ polyMulComplexity F g.totalDegree := one_le_polyMulComplexity F _
  have hM2 : 1 ≤ polyMulComplexity F (g.totalDegree * e) := one_le_polyMulComplexity F _
  have hLf : 1 ≤ arithCircuitSize f := one_le_arithCircuitSize f
  have hprod : 1 ≤ polyMulComplexity F g.totalDegree ^ 2 *
      polyMulComplexity F (g.totalDegree * e) := by
    have : 1 ≤ polyMulComplexity F g.totalDegree ^ 2 := by nlinarith
    exact Nat.mul_le_mul this hM2
  calc
    arithCircuitSize g ≤ 1 := hLg
    _ ≤ 1 * (arithCircuitSize f + n + g.totalDegree * Nat.log 2 e) := by omega
    _ ≤ _ := Nat.mul_le_mul_right _ hprod

/-- Unconditional base case $e = 1, h = 1$ ($f = g$) of Kaltofen's factor bound over any field $F$:
$L(g) = L(f) \le M(d)^2 M(d) (L(f) + n + 0)$. -/
theorem arithCircuitSize_factor_of_eq_one_right (F : Type*) [Field F] {n : ℕ}
    (f g : MvPolynomial (Fin n) F) (hf : f = g ^ 1 * 1) :
    arithCircuitSize g ≤
      polyMulComplexity F g.totalDegree ^ 2 * polyMulComplexity F (g.totalDegree * 1) *
        (arithCircuitSize f + n + g.totalDegree * Nat.log 2 1) := by
  have hfg : f = g := by simpa using hf
  subst hfg
  have hM1 : 1 ≤ polyMulComplexity F f.totalDegree := one_le_polyMulComplexity F _
  have hM2 : 1 ≤ polyMulComplexity F (f.totalDegree * 1) := one_le_polyMulComplexity F _
  have hprod : 1 ≤ polyMulComplexity F f.totalDegree ^ 2 *
      polyMulComplexity F (f.totalDegree * 1) := by
    have : 1 ≤ polyMulComplexity F f.totalDegree ^ 2 := by nlinarith
    exact Nat.mul_le_mul this hM2
  calc
    arithCircuitSize f ≤ 1 * (arithCircuitSize f + n + f.totalDegree * Nat.log 2 1) := by omega
    _ ≤ _ := Nat.mul_le_mul_right _ hprod

/-- Hypothesis-sharpness counterexample: when $f = 0$ is permitted (dropping `f ≠ 0` from
`FactorConjecture` or dropping `+ n` and `IsRelPrime g h` at $h = 0$), the linear form
$g = \sum_{i < N} X_i$ divides $f = 0$ with $\deg g = 1$ and $L(0) = 1$, yet $L(g) \ge N$. -/
theorem not_factor_bound_without_ne_zero (F : Type*) [Field F] (C c : ℕ) :
    ∃ (n : ℕ) (f g : MvPolynomial (Fin n) F),
      g ∣ f ∧ C * (arithCircuitSize f + g.totalDegree) ^ c < arithCircuitSize g := by
  let N := C * 2 ^ c + 1
  let f : MvPolynomial (Fin N) F := 0
  let g : MvPolynomial (Fin N) F := ∑ i : Fin N, MvPolynomial.X i
  have hf_size : arithCircuitSize f ≤ 1 := by
    simpa [f] using arithCircuitSize_le_of_computedWithin
      (Cslib.Circuits.Arithmetic.computedWithin_C (σ := Fin N) (0 : F))
  have hg_deg : g.totalDegree ≤ 1 := by
    refine (MvPolynomial.totalDegree_finsetSum Finset.univ _).trans ?_
    simp [MvPolynomial.totalDegree_X]
  have hg_vars : g.vars = Finset.univ := by
    ext i
    simp only [Finset.mem_univ, iff_true, MvPolynomial.mem_vars_iff_mem_support]
    refine ⟨Finsupp.single i 1, ?_, by simp⟩
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sum, Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [hji]
    · simp
  have hg_size : N ≤ arithCircuitSize g := by
    have hcard := card_vars_le_arithCircuitSize g
    simpa [hg_vars] using hcard
  refine ⟨N, f, g, dvd_zero g, ?_⟩
  have hbase : arithCircuitSize f + g.totalDegree ≤ 2 := by omega
  have hpow : (arithCircuitSize f + g.totalDegree) ^ c ≤ 2 ^ c := Nat.pow_le_pow_left hbase c
  have hmul : C * (arithCircuitSize f + g.totalDegree) ^ c ≤ C * 2 ^ c :=
    Nat.mul_le_mul_left C hpow
  omega

private theorem mvPolynomial_totalDegree_eq_zero_of_isUnit {F : Type*} [Field F] {n : ℕ}
    {g : MvPolynomial (Fin n) F} (hg : IsUnit g) : g.totalDegree = 0 := by
  let φ : MvPolynomial (Fin n) F →ₐ[F] Polynomial (MvPolynomial (Fin n) F) :=
    MvPolynomial.aeval fun j ↦ Polynomial.C (MvPolynomial.X j) * Polynomial.X
  have hcoeff : ∀ (p : MvPolynomial (Fin n) F) (k : ℕ) (s : Fin n →₀ ℕ),
      ((φ p).coeff k).coeff s =
        if s.sum (fun _ e ↦ e) = k then p.coeff s else 0 := by
    intro p
    induction p using MvPolynomial.induction_on' with
    | monomial t a =>
      intro k s
      have hφ : φ (MvPolynomial.monomial t a) =
          Polynomial.C (MvPolynomial.monomial t a) * Polynomial.X ^ (t.sum fun _ e ↦ e) := by
        rw [MvPolynomial.monomial_eq]
        simp only [φ, map_mul, MvPolynomial.aeval_C, Finsupp.prod, map_prod, map_pow,
          MvPolynomial.aeval_X, mul_pow, Finset.prod_mul_distrib, Polynomial.algebraMap_apply,
          MvPolynomial.algebraMap_eq]
        have hprodC : (∏ x ∈ t.support, (Polynomial.C (MvPolynomial.X x)) ^ t x) =
            Polynomial.C (∏ x ∈ t.support, (MvPolynomial.X x : MvPolynomial (Fin n) F) ^ t x) := by
          rw [map_prod]
          exact Finset.prod_congr rfl fun _ _ ↦ (map_pow Polynomial.C _ _).symm
        rw [hprodC, Finset.prod_pow_eq_pow_sum, ← mul_assoc]
        rfl
      rw [hφ, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      by_cases hk : k = t.sum fun _ e ↦ e
      · subst hk
        simp only [↓reduceIte, mul_one, MvPolynomial.coeff_monomial]
        by_cases hst : t = s
        · subst hst; simp
        · simp [hst]
      · simp only [hk, ↓reduceIte, mul_zero, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero,
          Pi.zero_apply, MvPolynomial.coeff_monomial]
        by_cases hst : t = s
        · subst hst; simp [Ne.symm hk]
        · simp [hst]
    | add p q ihp ihq =>
      intro k s
      simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.coe_add,
        Pi.add_apply, ihp, ihq]
      split_ifs <;> simp
  obtain ⟨u, hu⟩ := hg.exists_right_inv
  have hφmul : φ g * φ u = 1 := by rw [← map_mul, hu, map_one]
  have hφg_ne : φ g ≠ 0 := by intro h0; rw [h0, zero_mul] at hφmul; exact zero_ne_one hφmul
  have hφu_ne : φ u ≠ 0 := by intro h0; rw [h0, mul_zero] at hφmul; exact zero_ne_one hφmul
  have hnd : (φ g).natDegree = 0 := by
    have h1 := Polynomial.natDegree_mul hφg_ne hφu_ne
    rw [hφmul, Polynomial.natDegree_one] at h1
    omega
  refine Nat.le_zero.mp (Finset.sup_le fun s hs ↦ ?_)
  by_contra hpos
  have hgt : 0 < s.sum fun _ e ↦ e := by omega
  have h0 : (φ g).coeff (s.sum fun _ e ↦ e) = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hc := hcoeff g (s.sum fun _ e ↦ e) s
  rw [h0, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply, ite_eq_left rfl] at hc
  exact MvPolynomial.mem_support_iff.mp hs hc.symm

private theorem kaltofen_final_tally (F : Type*) [Field F] [CharZero F]
    {d e m s l_inv1 l_i2 l_final : ℕ}
    (hd : 1 ≤ d) (he : 1 ≤ e) (hLf : 1 ≤ s)
    (hLi1 : l_inv1 ≤ (m + 1) + 9 * m)
    (hLi2 : l_i2 ≤ m + 1 + (d + 1) + d)
    (hfinal_len : l_final ≤
      l_inv1 + l_i2 + 1 + (d + 1) * (d + 1) + (2 * (d + 1) + 1) + 2 +
        (Nat.log 2 d + 1) * (2 *
          (200 * (s + m + 3) * (polyMulComplexity F (2 * d) + 1) *
            (polyMulComplexity F (d * (e + 1) + 1) + 1) +
          200 * (Nat.log 2 (d * (e + 1)) + Nat.log 2 e + 4) *
            (polyMulComplexity F (2 * d) + 1) *
            (polyMulComplexity F (d * (e + 1) + 1) + 1)))) :
    l_final ≤ 2000000 * polyMulComplexity F d ^ 2 * polyMulComplexity F (d * e) *
      (s + (m + 1) + d * Nat.log 2 e) := by
  let K := Nat.log 2 d + 1
  let stepBound :=
    200 * (s + m + 3) * (polyMulComplexity F (2 * d) + 1) *
      (polyMulComplexity F (d * (e + 1) + 1) + 1) +
    200 * (Nat.log 2 (d * (e + 1)) + Nat.log 2 e + 4) *
      (polyMulComplexity F (2 * d) + 1) *
      (polyMulComplexity F (d * (e + 1) + 1) + 1)
  set M1 := polyMulComplexity F d
  set M2 := polyMulComplexity F (d * e)
  set Base := M1 ^ 2 * M2 * (s + (m + 1) + d * Nat.log 2 e)
  have hM1 : 1 ≤ M1 := one_le_polyMulComplexity F d
  have hM2 : 1 ≤ M2 := one_le_polyMulComplexity F (d * e)
  have h2d1 : 2 * d + 1 ≤ M1 := two_mul_add_one_le_polyMulComplexity F d
  have hM2d : polyMulComplexity F (2 * d) + 1 ≤ 8 * M1 := by
    have := polyMulComplexity_two_mul F d; omega
  have hMdep1 : polyMulComplexity F (d * (e + 1) + 1) + 1 ≤ 15 * M2 := by
    have hde_ge : d ≤ d * e := Nat.le_mul_of_pos_right d he
    have h1 : d * (e + 1) + 1 ≤ 2 * (d * e) + 1 := by
      have : d * (e + 1) = d * e + d := by ring
      omega
    have h2 := polyMulComplexity_le_two_mul F h1
    have h3 := polyMulComplexity_two_mul_add_one F (d * e)
    omega
  have hK_le_M1 : K ≤ M1 := by
    have h1 : Nat.log 2 d ≤ d := Nat.log_le_self 2 d
    omega
  have hK_le_2d : K ≤ 2 * d := by
    have h1 : Nat.log 2 d ≤ d := Nat.log_le_self 2 d
    omega
  have hlog_dep1 : Nat.log 2 (d * (e + 1)) ≤ Nat.log 2 d + Nat.log 2 e + 3 := by
    have h1 : d * (e + 1) ≤ 2 ^ (Nat.log 2 d + 1) * 2 ^ (Nat.log 2 e + 2) := by
      have hd_pow : d ≤ 2 ^ (Nat.log 2 d + 1) :=
        (Nat.lt_pow_succ_log_self (by decide) d).le
      have he_pow : e + 1 ≤ 2 ^ (Nat.log 2 e + 2) := by
        have hlt : e < 2 ^ (Nat.log 2 e + 1) := Nat.lt_pow_succ_log_self (by decide) e
        have : 2 ^ (Nat.log 2 e + 2) = 2 * 2 ^ (Nat.log 2 e + 1) := by rw [pow_succ']
        omega
      exact Nat.mul_le_mul hd_pow he_pow
    rw [← pow_add] at h1
    have h2 := Nat.log_mono_right (b := 2) h1
    rw [Nat.log_pow (by decide)] at h2
    omega
  have hlog_sq_le : (Nat.log 2 d + 1) * (Nat.log 2 d + 7) ≤ 20 * M1 := by
    have hpow_le : ∀ L : ℕ, (L + 1) * (L + 7) ≤ 20 * 2 ^ L := by
      intro L
      induction L with
      | zero => decide
      | succ L ih =>
        rcases L with _ | L'
        · decide
        · calc (L' + 1 + 1 + 1) * (L' + 1 + 1 + 7)
              ≤ 2 * ((L' + 1 + 1) * (L' + 1 + 7)) := by nlinarith
            _ ≤ 2 * (20 * 2 ^ (L' + 1)) := Nat.mul_le_mul_left 2 ih
            _ = 20 * 2 ^ (L' + 1 + 1) := by rw [pow_succ']; ring
    have h1 := hpow_le (Nat.log 2 d)
    have h2 : 2 ^ Nat.log 2 d ≤ d := Nat.pow_log_le_self 2 (by omega)
    omega
  have hstep_bd : K * (2 * stepBound) ≤ 1500000 * Base := by
    set PP := (polyMulComplexity F (2 * d) + 1) * (polyMulComplexity F (d * (e + 1) + 1) + 1)
    have hP_bd : PP ≤ 120 * M1 * M2 := by
      calc PP ≤ (8 * M1) * (15 * M2) := Nat.mul_le_mul hM2d hMdep1
        _ = 120 * M1 * M2 := by ring
    have hT1 : 1 ≤ s + (m + 1) + d * Nat.log 2 e := by omega
    have hA : K * (400 * (s + m + 3) * PP) ≤ 144000 * Base := by
      have hsm : s + m + 3 ≤ 3 * (s + (m + 1) + d * Nat.log 2 e) := by omega
      calc K * (400 * (s + m + 3) * PP)
          = K * (400 * (s + m + 3)) * PP := by ring
        _ ≤ M1 * (400 * (3 * (s + (m + 1) + d * Nat.log 2 e))) * (120 * M1 * M2) :=
            Nat.mul_le_mul (Nat.mul_le_mul hK_le_M1 (Nat.mul_le_mul_left 400 hsm)) hP_bd
        _ = 144000 * Base := by dsimp only [Base]; ring
    have hB1 : K * (400 * (Nat.log 2 d + 7) * PP) ≤ 960000 * Base := by
      calc K * (400 * (Nat.log 2 d + 7) * PP)
          = 400 * (K * (Nat.log 2 d + 7)) * PP := by ring
        _ ≤ 400 * (20 * M1) * (120 * M1 * M2) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 400 hlog_sq_le) hP_bd
        _ = 960000 * M1 ^ 2 * M2 * 1 := by ring
        _ ≤ 960000 * M1 ^ 2 * M2 * (s + (m + 1) + d * Nat.log 2 e) :=
            Nat.mul_le_mul_left _ hT1
        _ = 960000 * Base := by dsimp only [Base]; ring
    have hB2 : K * (400 * (2 * Nat.log 2 e) * PP) ≤ 192000 * Base := by
      have hKd : K * Nat.log 2 e ≤ 2 * (d * Nat.log 2 e) :=
        (Nat.mul_le_mul_right (Nat.log 2 e) hK_le_2d).trans_eq (by ring)
      have hKdT : K * Nat.log 2 e ≤ 2 * (s + (m + 1) + d * Nat.log 2 e) := by omega
      have hM1sq : M1 ≤ M1 ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_right M1 hM1
      calc K * (400 * (2 * Nat.log 2 e) * PP)
          = 800 * (K * Nat.log 2 e) * PP := by ring
        _ ≤ 800 * (2 * (s + (m + 1) + d * Nat.log 2 e)) * (120 * M1 * M2) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 800 hKdT) hP_bd
        _ = 192000 * M1 * (M2 * (s + (m + 1) + d * Nat.log 2 e)) := by ring
        _ ≤ 192000 * M1 ^ 2 * (M2 * (s + (m + 1) + d * Nat.log 2 e)) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 192000 hM1sq)
        _ = 192000 * Base := by dsimp only [Base]; ring
    have hlog_sum : Nat.log 2 (d * (e + 1)) + Nat.log 2 e + 4 ≤
        (Nat.log 2 d + 7) + 2 * Nat.log 2 e := by omega
    have hstep2 : 2 * stepBound ≤
        400 * (s + m + 3) * PP + 400 * (Nat.log 2 d + 7) * PP + 400 * (2 * Nat.log 2 e) * PP := by
      have h1 : 400 * (Nat.log 2 (d * (e + 1)) + Nat.log 2 e + 4) * PP ≤
          400 * ((Nat.log 2 d + 7) + 2 * Nat.log 2 e) * PP :=
        Nat.mul_le_mul_right PP (Nat.mul_le_mul_left 400 hlog_sum)
      calc 2 * stepBound
          = 400 * (s + m + 3) * PP + 400 * (Nat.log 2 (d * (e + 1)) + Nat.log 2 e + 4) * PP := by
              dsimp only [stepBound, PP]; ring
        _ ≤ 400 * (s + m + 3) * PP + 400 * ((Nat.log 2 d + 7) + 2 * Nat.log 2 e) * PP :=
              Nat.add_le_add_left h1 _
        _ = 400 * (s + m + 3) * PP + 400 * (Nat.log 2 d + 7) * PP +
              400 * (2 * Nat.log 2 e) * PP := by ring
    have hstep_le : K * (2 * stepBound) ≤
        K * (400 * (s + m + 3) * PP) + K * (400 * (Nat.log 2 d + 7) * PP) +
          K * (400 * (2 * Nat.log 2 e) * PP) := by
      calc K * (2 * stepBound)
          ≤ K * (400 * (s + m + 3) * PP + 400 * (Nat.log 2 d + 7) * PP +
              400 * (2 * Nat.log 2 e) * PP) := Nat.mul_le_mul_left K hstep2
        _ = _ := by ring
    calc K * (2 * stepBound)
        ≤ 144000 * Base + 960000 * Base + 192000 * Base :=
          hstep_le.trans (Nat.add_le_add (Nat.add_le_add hA hB1) hB2)
      _ = 1296000 * Base := by ring
      _ ≤ 1500000 * Base := Nat.mul_le_mul_right Base (by decide)
  have hover : l_inv1 + l_i2 + 1 + (d + 1) * (d + 1) + (2 * (d + 1) + 1) + 2 ≤ 100000 * Base := by
    have hd1_sq : (d + 1) * (d + 1) ≤ M1 ^ 2 := by
      rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
    have hM1sq : 1 ≤ M1 ^ 2 := by rw [sq]; exact Nat.mul_le_mul hM1 hM1
    have hMprod : M1 ^ 2 ≤ M1 ^ 2 * M2 := Nat.le_mul_of_pos_right _ hM2
    have hT1 : 1 ≤ s + (m + 1) + d * Nat.log 2 e := by omega
    have hmT : m + 1 ≤ s + (m + 1) + d * Nat.log 2 e := by omega
    have h1M : 1 ≤ M1 ^ 2 * M2 := Nat.mul_le_mul hM1sq hM2
    have h1P : 1 ≤ Base := Nat.mul_le_mul h1M hT1
    have hmP : m + 1 ≤ Base := by simpa [Base] using Nat.mul_le_mul h1M hmT
    have hd2P : (d + 1) * (d + 1) ≤ Base := by
      simpa [Base] using Nat.mul_le_mul (hd1_sq.trans hMprod) hT1
    have hdP : d + 1 ≤ Base := (Nat.le_mul_self (d + 1)).trans hd2P
    have hcomb : l_inv1 + l_i2 + 1 + (d + 1) * (d + 1) + (2 * (d + 1) + 1) + 2 ≤
        11 * (m + 1) + 4 * (d + 1) + (d + 1) * (d + 1) + 4 * 1 := by linarith only [hLi1, hLi2]
    calc l_inv1 + l_i2 + 1 + (d + 1) * (d + 1) + (2 * (d + 1) + 1) + 2
        ≤ 11 * (m + 1) + 4 * (d + 1) + (d + 1) * (d + 1) + 4 * 1 := hcomb
      _ ≤ 11 * Base + 4 * Base + Base + 4 * Base :=
          Nat.add_le_add (Nat.add_le_add
            (Nat.add_le_add (Nat.mul_le_mul_left 11 hmP) (Nat.mul_le_mul_left 4 hdP)) hd2P)
            (Nat.mul_le_mul_left 4 h1P)
      _ = 20 * Base := by ring
      _ ≤ 100000 * Base := Nat.mul_le_mul_right Base (by decide)
  have hfin' : l_final ≤
      l_inv1 + l_i2 + 1 + (d + 1) * (d + 1) + (2 * (d + 1) + 1) + 2 + K * (2 * stepBound) :=
    hfinal_len
  calc l_final
      ≤ 100000 * Base + 1500000 * Base := hfin'.trans (Nat.add_le_add hover hstep_bd)
    _ = 1600000 * Base := by ring
    _ ≤ 2000000 * Base := Nat.mul_le_mul_right Base (by decide)
    _ = 2000000 * polyMulComplexity F d ^ 2 * polyMulComplexity F (d * e) *
          (s + (m + 1) + d * Nat.log 2 e) := by dsimp only [Base, M1, M2]; ring

/-- **Kaltofen's single-factor Hensel-lifting bound** (Kaltofen 1987, STOC '87, pp. 443–452,
`doi:10.1145/28395.28443`; Bürgisser 2000, *Completeness and Reduction in Algebraic Complexity
Theory*, Springer, Theorem 7.12, `doi:10.1007/978-3-662-04179-6`): there exists an absolute
constant `C ≥ 1` such that over any field `F` of characteristic zero, whenever
`f = g ^ e * h` in `MvPolynomial (Fin n) F` with `1 ≤ e` and `IsRelPrime g h`, setting
`d = g.totalDegree`, we have
`arithCircuitSize g ≤
  C * polyMulComplexity F d ^ 2 * polyMulComplexity F (d * e) * (arithCircuitSize f + n +
    d * Nat.log 2 e)`. -/
theorem kaltofen_factor_bound :
    ∃ C : ℕ, 1 ≤ C ∧
      ∀ (F : Type*) [Field F] [CharZero F] {n : ℕ}
        (f g h : MvPolynomial (Fin n) F) (e : ℕ),
        1 ≤ e → IsRelPrime g h → f = g ^ e * h →
          arithCircuitSize g ≤
            C * polyMulComplexity F g.totalDegree ^ 2 *
              polyMulComplexity F (g.totalDegree * e) *
              (arithCircuitSize f + n + g.totalDegree * Nat.log 2 e) := by
  classical
  refine ⟨2000000, by decide, fun F _ _ n f g h e he hrel hfe ↦ ?_⟩
  set d := g.totalDegree
  have hM1 : 1 ≤ polyMulComplexity F d := one_le_polyMulComplexity F d
  have hM2 : 1 ≤ polyMulComplexity F (d * e) := one_le_polyMulComplexity F (d * e)
  have hLf : 1 ≤ arithCircuitSize f := one_le_arithCircuitSize f
  have h2d1 : 2 * d + 1 ≤ polyMulComplexity F d := two_mul_add_one_le_polyMulComplexity F d
  have h2de1 : 2 * (d * e) + 1 ≤ polyMulComplexity F (d * e) :=
    two_mul_add_one_le_polyMulComplexity F (d * e)
  -- Case 1: `d = 0` (includes `n = 0`, `g = 0`, and `h = 0` since `IsRelPrime g 0 → IsUnit g`)
  by_cases hd0 : d = 0
  · have hconst : g = MvPolynomial.C g.constantCoeff :=
      MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hd0
    have hLg : arithCircuitSize g ≤ 1 := by
      rw [hconst]
      exact arithCircuitSize_le_of_computedWithin (Cslib.Circuits.Arithmetic.computedWithin_C _)
    have hprod : 1 ≤ 2000000 * polyMulComplexity F d ^ 2 * polyMulComplexity F (d * e) := by
      have : 1 ≤ polyMulComplexity F d ^ 2 := by nlinarith
      nlinarith
    calc arithCircuitSize g ≤ 1 := hLg
      _ ≤ 1 * (arithCircuitSize f + n + d * Nat.log 2 e) := by omega
      _ ≤ _ := Nat.mul_le_mul_right _ hprod
  have hd : 1 ≤ d := by omega
  have hg0 : g ≠ 0 := by intro h0; simp [h0, d] at hd
  have hh0 : h ≠ 0 := by
    intro h0
    have hunit : IsUnit g := hrel dvd_rfl (h0 ▸ dvd_zero g)
    exact hd0 (mvPolynomial_totalDegree_eq_zero_of_isUnit hunit)
  -- Case 2: `n = 0` (contradicts `1 ≤ d`) or `n = 1` (direct Horner bound `4 * d + 5`)
  cases n with
  | zero =>
    exfalso
    have hdeg0 : g.totalDegree = 0 :=
      Nat.le_zero.mp (Finset.sup_le fun s _ ↦ by simp [Finsupp.sum_fintype])
    exact hd0 hdeg0
  | succ m =>
    cases m with
    | zero =>
      -- Univariate case `n = 1`: Horner's rule gives `L(g) ≤ 4 * d + 5`
      let p : Polynomial F := MvPolynomial.finSuccEquiv F 0 g |>.map (MvPolynomial.eval Fin.elim0)
      have hp_eq : g = Polynomial.aeval (MvPolynomial.X (0 : Fin 1)) p := by
        have hcomp :
            (Polynomial.aeval (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) F)).toRingHom.comp
              ((Polynomial.mapRingHom (MvPolynomial.eval (Fin.elim0 : Fin 0 → F))).comp
                (MvPolynomial.finSuccEquiv F 0).toRingHom) =
              RingHom.id (MvPolynomial (Fin 1) F) := by
          apply MvPolynomial.ringHom_ext
          · intro a; simp [MvPolynomial.finSuccEquiv_apply, Polynomial.map_C]
          · intro i; fin_cases i; simp [MvPolynomial.finSuccEquiv_X_zero]
        exact (RingHom.congr_fun hcomp g).symm
      have hp_deg : p.natDegree ≤ d := by
        refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj ↦ ?_
        dsimp only [p]; rw [Polynomial.coeff_map]
        by_cases h0 : (MvPolynomial.finSuccEquiv F 0 g).coeff j = 0
        · simp [h0]
        · have := MvPolynomial.totalDegree_coeff_finSuccEquiv_add_le g j h0; omega
      have hLg : arithCircuitSize g ≤ 4 * d + 5 := by
        rw [hp_eq]
        exact (univariate_arithCircuitSize_le p).trans (by omega)
      have hprod : 4 * d + 5 ≤
          2000000 * polyMulComplexity F d ^ 2 * polyMulComplexity F (d * e) *
            (arithCircuitSize f + 1 + d * Nat.log 2 e) := by
        have hsq : 1 ≤ polyMulComplexity F d ^ 2 := by nlinarith
        have hmul : 2000000 * polyMulComplexity F d ≤
            2000000 * polyMulComplexity F d ^ 2 * polyMulComplexity F (d * e) := by nlinarith
        have hge1 : 1 ≤ arithCircuitSize f + 1 + d * Nat.log 2 e := by omega
        calc 4 * d + 5 ≤ 2000000 * polyMulComplexity F d := by omega
          _ ≤ 2000000 * polyMulComplexity F d ^ 2 * polyMulComplexity F (d * e) * 1 := by omega
          _ ≤ _ := Nat.mul_le_mul_left _ hge1
      exact hLg.trans hprod
    | succ m' =>
      -- General multivariate case `n = m + 1` with `m = m' + 1 ≥ 1`, `d ≥ 1`, `e ≥ 1`
      let m := m' + 1
      obtain ⟨α, β, c, G, H, u₀, hc_ne, hfe_lift, hG_gt, hG_mon, hG_tdeg, hG0_const, hH0_const,
        hu₀_deg, ⟨v₀, huv₀⟩, hrec_g⟩ := exists_bivar_hensel_prep (m := m) hd hh0 hrel hfe
      -- Obtain optimal circuit `ComputedWithin f (arithCircuitSize f)`
      set s := arithCircuitSize f
      have hf_cw : Cslib.Circuits.Arithmetic.ComputedWithin f s :=
        exists_computedWithin_arithCircuitSize f
      let R := MvPolynomial (Fin m) F
      let RT := Polynomial R
      let K := Nat.log 2 d + 1
      have hK_pow : d + 1 ≤ 2 ^ K := Nat.lt_pow_succ_log_self (by decide) d
      have hK_le_2d : 2 ^ K ≤ 2 * d := by
        have h1 : 2 ^ Nat.log 2 d ≤ d := Nat.pow_log_le_self 2 (by omega)
        rw [show K = Nat.log 2 d + 1 from rfl, pow_succ']; omega
      -- Lift `(g₀, u₀)` for `j = 0, ..., K` with `r = 2^j`
      let g₀ : Polynomial RT :=
        (G.map ((MvPolynomial.eval (0 : Fin m → F)).comp (Polynomial.evalRingHom 0))).map
          (Polynomial.C.comp MvPolynomial.C)
      let u₀Lift : Polynomial RT := u₀.map (Polynomial.C.comp MvPolynomial.C)
      -- Base SLP `L_init` containing variables `X 0, ..., X (m-1)`, `g₀`, and `u₀Lift`
      let L_vars : List R := (List.finRange m).map fun i ↦ MvPolynomial.X i
      have hL_vars : IsArithSLPFrom m id L_vars := isArithSLPFrom_inputs m id
      -- Load `0`, `g₀`'s `d + 1` constants, and `u₀`'s `d` constants (`2 * d + 2` gates).
      obtain ⟨L_z, hL_z, hp_z, hl_z, h0_z⟩ := hL_vars.extend_const (0 : F)
      have hinit_poly : ∀ (q : Polynomial F) (D : ℕ) (La : List R), IsArithSLPFrom m id La →
          L_z <+: La → ∃ Lb, IsArithSLPFrom m id Lb ∧ La <+: Lb ∧ Lb.length ≤ La.length + D ∧
            ∀ M, BivarInSLP M D Lb (q.map (Polynomial.C.comp MvPolynomial.C)) := by
        intro q D La hLa hpa
        have hrec : ∀ t ≤ D, ∃ Lb, IsArithSLPFrom m id Lb ∧ La <+: Lb ∧
            Lb.length ≤ La.length + t ∧ ∀ j < t, MvPolynomial.C (q.coeff j) ∈ Lb := by
          intro t
          induction t with
          | zero => intro _; exact ⟨La, hLa, List.prefix_refl La, le_rfl, fun _ h ↦ by omega⟩
          | succ t ih =>
            intro ht
            obtain ⟨Lc, hLc, hpc, hlc, hmc⟩ := ih (by omega)
            obtain ⟨Ld, hLd, hpd, hld, hmd⟩ := hLc.extend_const (q.coeff t)
            refine ⟨Ld, hLd, hpc.trans hpd, by omega, fun j hj ↦ ?_⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
            · exact hpd.subset (hmc j hlt)
            · exact hmd
        obtain ⟨Lb, hLb, hpb, hlb, hmb⟩ := hrec D le_rfl
        refine ⟨Lb, hLb, hpb, hlb, fun M j hj i _ ↦ ?_⟩
        rw [Polynomial.coeff_map]
        simp only [RingHom.comp_apply, Polynomial.coeff_C]
        split_ifs
        · exact hmb j hj
        · simpa using hpb.subset (hpa.subset h0_z)
      obtain ⟨L_i1, hL_i1, hp_i1, hl_i1, hg0_in⟩ :=
        hinit_poly (G.map ((MvPolynomial.eval (0 : Fin m → F)).comp (Polynomial.evalRingHom 0)))
          (d + 1) L_z hL_z (List.prefix_refl L_z)
      obtain ⟨L_i2, hL_i2, hp_i2, hl_i2, hu0_in⟩ :=
        hinit_poly u₀ d L_i1 hL_i1 hp_i1
      -- Verify base invariants at `r = 2^0 = 1`
      have hg₀_deg : ∀ j > d, g₀.coeff j = 0 := fun j hj ↦ by
        simp [g₀, hG_gt j hj]
      have hg₀_mon : g₀.coeff d = 1 := by
        dsimp only [g₀]
        rw [Polynomial.coeff_map, Polynomial.coeff_map, hG_mon, map_one, map_one]
      have hg₀_eq : truncBivar 1 (d + 1) g₀ = truncBivar 1 (d + 1) G := by
        refine truncBivar_eq_of_coeff_eq fun j hj i hi ↦ ?_
        have hi0 : i = 0 := by omega
        subst hi0
        simp only [g₀, Polynomial.coeff_map, RingHom.comp_apply, Polynomial.coeff_C_zero,
          Polynomial.coe_evalRingHom, ← Polynomial.coeff_zero_eq_eval_zero]
        exact (hG0_const j).symm
      -- Iteration of `henselLiftStep_inSLP` from `j = 0` to `j = K`
      let stepBound :=
        200 * (s + m + 3) * (polyMulComplexity F (2 * d) + 1) *
          (polyMulComplexity F (d * (e + 1) + 1) + 1) +
        200 * (Nat.log 2 (d * (e + 1)) + Nat.log 2 e + 4) *
          (polyMulComplexity F (2 * d) + 1) *
          (polyMulComplexity F (d * (e + 1) + 1) + 1)
      have hstep_mono : ∀ r : ℕ, 2 * r ≤ 2 * d →
          200 * (s + m + 3) * (polyMulComplexity F (2 * r) + 1) *
            (polyMulComplexity F (d * (e + 1) + 1) + 1) +
          200 * (Nat.log 2 (d * (e + 1)) + Nat.log 2 e + 4) *
            (polyMulComplexity F (2 * r) + 1) *
            (polyMulComplexity F (d * (e + 1) + 1) + 1) ≤ 2 * stepBound := by
        intro r hr
        have hMr : polyMulComplexity F (2 * r) ≤ 2 * polyMulComplexity F (2 * d) :=
          polyMulComplexity_le_two_mul F hr
        have hMr1 : polyMulComplexity F (2 * r) + 1 ≤ 2 * (polyMulComplexity F (2 * d) + 1) := by
          omega
        have hA : 200 * (s + m + 3) * (polyMulComplexity F (2 * r) + 1) *
              (polyMulComplexity F (d * (e + 1) + 1) + 1) ≤
            2 * (200 * (s + m + 3) * (polyMulComplexity F (2 * d) + 1) *
              (polyMulComplexity F (d * (e + 1) + 1) + 1)) := by
          have := Nat.mul_le_mul_left (200 * (s + m + 3)) hMr1
          have := Nat.mul_le_mul_right (polyMulComplexity F (d * (e + 1) + 1) + 1) this
          linarith
        have hB : 200 * (Nat.log 2 (d * (e + 1)) + Nat.log 2 e + 4) *
              (polyMulComplexity F (2 * r) + 1) *
              (polyMulComplexity F (d * (e + 1) + 1) + 1) ≤
            2 * (200 * (Nat.log 2 (d * (e + 1)) + Nat.log 2 e + 4) *
              (polyMulComplexity F (2 * d) + 1) *
              (polyMulComplexity F (d * (e + 1) + 1) + 1)) := by
          have := Nat.mul_le_mul_left (200 * (Nat.log 2 (d * (e + 1)) + Nat.log 2 e + 4)) hMr1
          have := Nat.mul_le_mul_right (polyMulComplexity F (d * (e + 1) + 1) + 1) this
          linarith
        exact (Nat.add_le_add hA hB).trans_eq (by dsimp only [stepBound]; ring)
      have hlifts : ∀ j ≤ K, ∃ (gj uj : Polynomial RT) (Lj : List R),
          IsArithSLPFrom m id Lj ∧ L_i2 <+: Lj ∧
          Lj.length ≤ L_i2.length + j * (2 * stepBound) ∧
          (∀ k > d, gj.coeff k = 0) ∧ gj.coeff d = 1 ∧
          BivarInSLP (2 ^ j) (d + 1) Lj gj ∧
          truncBivar (2 ^ j) (d + 1) gj = truncBivar (2 ^ j) (d + 1) G ∧
          (∀ k ≥ d, uj.coeff k = 0) ∧
          BivarInSLP (2 ^ j) d Lj uj ∧
          BivarModEq (2 ^ j) gj (uj * H) 1 := by
        intro j
        induction j with
        | zero =>
          intro _
          refine ⟨g₀, u₀Lift, L_i2, hL_i2, List.prefix_refl L_i2, by simp, hg₀_deg, hg₀_mon,
            (hg0_in 1).mono_list hp_i2, hg₀_eq,
            fun k hk ↦ by simp [u₀Lift, hu₀_deg k hk], hu0_in 1, ?_⟩
          -- `u₀Lift * H ≡ 1 (mod (t^1, g₀))` from `huv₀`
          refine ⟨-v₀.map (Polynomial.C.comp MvPolynomial.C), fun k i hi ↦ ?_⟩
          have hi0 : i = 0 := by omega
          subst hi0
          have hH0_eq : ∀ j', (H.coeff j').coeff 0 =
              ((H.map ((MvPolynomial.eval (0 : Fin m → F)).comp (Polynomial.evalRingHom 0))).map
                (Polynomial.C.comp MvPolynomial.C) |>.coeff j').coeff 0 := fun j' ↦ by
            simp only [Polynomial.coeff_map, RingHom.comp_apply, Polynomial.coeff_C_zero,
              Polynomial.coe_evalRingHom, ← Polynomial.coeff_zero_eq_eval_zero]
            exact hH0_const j'
          let H₀Lift : Polynomial RT :=
            (H.map ((MvPolynomial.eval (0 : Fin m → F)).comp (Polynomial.evalRingHom 0))).map
              (Polynomial.C.comp MvPolynomial.C)
          have hHH0 : ∀ j' i', i' < 1 → ((H - H₀Lift).coeff j').coeff i' = 0 := fun j' i' hi' ↦ by
            have hi'0 : i' = 0 := by omega
            subst hi'0
            rw [Polynomial.coeff_sub, Polynomial.coeff_sub, hH0_eq j', sub_self]
          have hbase_id :
              u₀Lift * H₀Lift - 1 - (-v₀.map (Polynomial.C.comp MvPolynomial.C)) * g₀ = 0 := by
            have hmap :=
              congrArg (Polynomial.map (Polynomial.C.comp (MvPolynomial.C : F →+* R))) huv₀
            simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one] at hmap
            have : u₀Lift * H₀Lift + v₀.map (Polynomial.C.comp MvPolynomial.C) * g₀ = 1 := hmap
            linear_combination this
          have hsplit : u₀Lift * H - 1 - (-v₀.map (Polynomial.C.comp MvPolynomial.C)) * g₀ =
              (u₀Lift * H₀Lift - 1 - (-v₀.map (Polynomial.C.comp MvPolynomial.C)) * g₀) +
                u₀Lift * (H - H₀Lift) := by ring
          rw [hsplit, hbase_id, zero_add]
          exact coeff_mul_t_eq_zero_of_right hHH0 k 0 (by omega)
        | succ j ih =>
          intro hj
          obtain ⟨gj, uj, Lj, hLj, hpj, hlj, hgj_deg, hgj_mon, hgj_in, hgj_eq, huj_deg, huj_in,
            huj_inv⟩ := ih (by omega)
          have h2pow : 2 * 2 ^ j = 2 ^ (j + 1) := by rw [pow_succ']
          have h2r_le : 2 * 2 ^ j ≤ 2 * d := by
            rw [h2pow]
            exact (Nat.pow_le_pow_right (by decide) hj).trans hK_le_2d
          -- Zero-pad `gj` and `uj` to `2 * 2^j` via `truncBivar (2^j)` (preserving monicity).
          let gjT : Polynomial RT := truncBivar (2 ^ j) (d + 1) gj
          let ujT : Polynomial RT := truncBivar (2 ^ j) d uj
          have hgjT_deg : ∀ k > d, gjT.coeff k = 0 := fun k hk ↦ by
            dsimp only [gjT, RT, R]; rw [coeff_truncBivar]; simp [show ¬ k < d + 1 by omega]
          have hgjT_mon : gjT.coeff d = 1 := by
            refine AddMonoidAlgebra.ext (Finsupp.ext fun i ↦ ?_)
            change (gjT.coeff d).coeff i = (1 : RT).coeff i
            dsimp only [gjT, RT, R]
            rw [coeff_truncBivar]
            simp only [show d < d + 1 by omega, ↓reduceIte, coeff_truncPoly, hgj_mon,
              Polynomial.coeff_one]
            by_cases hi0 : i = 0
            · subst hi0; simp [show 0 < 2 ^ j from Nat.pos_of_ne_zero (by positivity)]
            · simp [hi0]
          have hgjT_in : BivarInSLP (2 * 2 ^ j) (d + 1) Lj gjT := fun k hk i _ ↦ by
            dsimp only [gjT, RT, R]
            rw [coeff_truncBivar]
            simp only [hk, ↓reduceIte, coeff_truncPoly]
            split_ifs with hi'
            · exact hgj_in k hk i hi'
            · simpa using hpj.subset (hp_i2.subset (hp_i1.subset h0_z))
          have hgjT_eq : truncBivar (2 ^ j) (d + 1) gjT = truncBivar (2 ^ j) (d + 1) G := by
            rw [← hgj_eq]
            exact truncBivar_eq_of_coeff_eq fun k hk i hi ↦ by
              dsimp only [gjT, RT, R]; simp [hk, hi]
          have hujT_deg : ∀ k ≥ d, ujT.coeff k = 0 := fun k hk ↦ by
            dsimp only [ujT, RT, R]; rw [coeff_truncBivar]; simp [show ¬ k < d by omega]
          have hujT_in : BivarInSLP (2 * 2 ^ j) d Lj ujT := fun k hk i _ ↦ by
            dsimp only [ujT, RT, R]
            rw [coeff_truncBivar]
            simp only [hk, ↓reduceIte, coeff_truncPoly]
            split_ifs with hi'
            · exact huj_in k hk i hi'
            · simpa using hpj.subset (hp_i2.subset (hp_i1.subset h0_z))
          have hujT_inv : BivarModEq (2 ^ j) gjT (ujT * H) 1 := by
            obtain ⟨W, hW⟩ := huj_inv
            refine ⟨W, fun k i hi ↦ ?_⟩
            have hgu : ∀ k' i', i' < 2 ^ j → ((gj - gjT).coeff k').coeff i' = 0 := by
              intro k' i' hi'
              dsimp only [gjT, RT, R]
              by_cases hk' : k' < d + 1
              · simp [hk', hi']
              · simp [hk', hgj_deg k' (by omega)]
            have huu : ∀ k' i', i' < 2 ^ j → ((uj - ujT).coeff k').coeff i' = 0 := by
              intro k' i' hi'
              dsimp only [ujT, RT, R]
              by_cases hk' : k' < d
              · simp [hk', hi']
              · simp [hk', huj_deg k' (by omega)]
            have hid : ujT * H - 1 - W * gjT =
                (uj * H - 1 - W * gj) - (uj - ujT) * H + W * (gj - gjT) := by ring
            rw [hid, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_add,
              Polynomial.coeff_sub, hW k i hi, coeff_mul_t_eq_zero_of_left huu k i hi,
              coeff_mul_t_eq_zero_of_right hgu k i hi]
            simp
          obtain ⟨g', u', L', hL', hp', hl', hg'_deg, hg'_mon, hg'_in, hg'_eq, hu'_deg, hu'_in,
            hu'_inv⟩ := henselLiftStep_inSLP hLj hd he Nat.one_le_two_pow α β hf_cw hfe_lift
              hG_gt hG_mon hgjT_deg hgjT_mon hgjT_in hgjT_eq hujT_deg hujT_in hujT_inv
          have hbd := hstep_mono (2 ^ j) h2r_le
          refine ⟨g', u', L', hL', hpj.trans hp', ?_, hg'_deg, hg'_mon,
            h2pow ▸ hg'_in, h2pow ▸ hg'_eq, hu'_deg, h2pow ▸ hu'_in, h2pow ▸ hu'_inv⟩
          calc L'.length
              ≤ Lj.length + (200 * (s + m + 3) * (polyMulComplexity F (2 * 2 ^ j) + 1) *
                  (polyMulComplexity F (d * (e + 1) + 1) + 1) +
                200 * (Nat.log 2 (d * (e + 1)) + Nat.log 2 e + 4) *
                  (polyMulComplexity F (2 * 2 ^ j) + 1) *
                  (polyMulComplexity F (d * (e + 1) + 1) + 1)) := by
                    simpa only [add_assoc] using hl'
            _ ≤ (L_i2.length + j * (2 * stepBound)) + 2 * stepBound := Nat.add_le_add hlj hbd
            _ = L_i2.length + (j + 1) * (2 * stepBound) := by ring
      obtain ⟨gK, _, LK, hLK, hpK, hlK, _, _, hgK_in, hgK_eq, _, _, _⟩ := hlifts K le_rfl
      -- Step 10: Recover `aeval (affineShiftFwd α β) g` in `MvPolynomial (Fin (m + 1)) F`
      -- Embed `LK` into `MvPolynomial (Fin (m + 1)) F` via `rename Fin.succ` (prepending `X 0`)!
      let L_emb : List (MvPolynomial (Fin (m + 1)) F) :=
        MvPolynomial.X 0 :: LK.map (MvPolynomial.rename Fin.succ)
      have hL_emb : IsArithSLPFrom (m + 1) id L_emb := by
        have hlenK := hLK.1
        refine ⟨by simp [L_emb]; omega, fun i ↦ ?_, fun k hk hge ↦ ?_⟩
        · refine Fin.cases (fun _ ↦ by simp [L_emb]) (fun j _ ↦ ?_) i
          have hj : j.val < LK.length := lt_of_lt_of_le j.isLt hlenK
          simp only [L_emb, Fin.val_succ, List.getElem_cons_succ, List.getElem_map,
            hLK.2.1 j hj, MvPolynomial.rename_X]
          rfl
        · cases k with
          | zero => omega
          | succ k' =>
            have hk' : k' < LK.length := by simp [L_emb] at hk; omega
            simp only [L_emb, List.getElem_cons_succ, List.getElem_map]
            rcases hLK.2.2 k' hk' (by omega) with ⟨a, ha⟩ | ⟨i, hi, j, hj, hij⟩ |
                ⟨i, hi, j, hj, hij⟩
            · exact Or.inl ⟨a, by rw [ha, MvPolynomial.rename_C]⟩
            · refine Or.inr (Or.inl ⟨i + 1, by omega, j + 1, by omega, ?_⟩)
              simp only [List.getElem_cons_succ, List.getElem_map, hij, map_add]
            · refine Or.inr (Or.inr ⟨i + 1, by omega, j + 1, by omega, ?_⟩)
              simp only [List.getElem_cons_succ, List.getElem_map, hij, map_mul]
      have hGcoeff_emb : ∀ j < d + 1, ∀ i < d + 1,
          MvPolynomial.rename Fin.succ ((G.coeff j).coeff i) ∈ L_emb := by
        intro j hj i hi
        have hEq := congrArg (fun Z ↦ (Z.coeff j).coeff i) hgK_eq
        have hiK : i < 2 ^ K := lt_of_lt_of_le hi hK_pow
        simp only [coeff_truncBivar, hj, ↓reduceIte, coeff_truncPoly, hiK] at hEq
        rw [← hEq]
        exact List.mem_cons_of_mem _ (List.mem_map_of_mem (hgK_in j hj i hiK))
      -- Sum `t`-coefficients `0..d` for each `j < d + 1`
      let coeffSum (j : ℕ) : MvPolynomial (Fin (m + 1)) F :=
        ∑ i ∈ Finset.range (d + 1), MvPolynomial.rename Fin.succ ((G.coeff j).coeff i)
      have hsum_t : ∀ j < d + 1, ∀ La, IsArithSLPFrom (m + 1) id La → L_emb <+: La →
          ∃ Lb, IsArithSLPFrom (m + 1) id Lb ∧ La <+: Lb ∧ Lb.length ≤ La.length + (d + 1) ∧
            coeffSum j ∈ Lb := by
        intro j hj La hLa hpa
        have hrec : ∀ t ≤ d + 1, ∃ Lb, IsArithSLPFrom (m + 1) id Lb ∧ La <+: Lb ∧
            Lb.length ≤ La.length + t ∧
            (∑ i ∈ Finset.range t, MvPolynomial.rename Fin.succ ((G.coeff j).coeff i)) ∈ Lb := by
          intro t
          induction t with
          | zero =>
            intro _
            have h0_emb : (0 : MvPolynomial (Fin (m + 1)) F) ∈ L_emb := by
              have h0_LK : (0 : R) ∈ LK := by
                simpa using hpK.subset (hp_i2.subset (hp_i1.subset h0_z))
              rw [← map_zero (MvPolynomial.rename (R := F) Fin.succ)]
              exact List.mem_cons_of_mem _ (List.mem_map_of_mem h0_LK)
            exact ⟨La, hLa, List.prefix_refl La, le_rfl, by simpa using hpa.subset h0_emb⟩
          | succ t ih =>
            intro ht
            obtain ⟨Lc, hLc, hpc, hlc, hmc⟩ := ih (by omega)
            obtain ⟨Ld, hLd, hpd, hld, hmd⟩ :=
              hLc.extend_add hmc (hpc.subset (hpa.subset (hGcoeff_emb j hj t (by omega))))
            refine ⟨Ld, hLd, hpc.trans hpd, by omega, ?_⟩
            rw [Finset.sum_range_succ]; exact hmd
        exact hrec (d + 1) le_rfl
      have hall_coeffs : ∀ r ≤ d + 1, ∃ Lb, IsArithSLPFrom (m + 1) id Lb ∧ L_emb <+: Lb ∧
          Lb.length ≤ L_emb.length + r * (d + 1) ∧ ∀ j < r, coeffSum j ∈ Lb := by
        intro r
        induction r with
        | zero =>
          intro _
          exact ⟨L_emb, hL_emb, List.prefix_refl L_emb, by simp, fun _ h ↦ by omega⟩
        | succ r ih =>
          intro hr
          obtain ⟨La, hLa, hpa, hla, hma⟩ := ih (by omega)
          obtain ⟨Lb, hLb, hpb, hlb, hmb⟩ := hsum_t r (by omega) La hLa hpa
          refine ⟨Lb, hLb, hpa.trans hpb, by rw [Nat.succ_mul]; omega, fun j hj ↦ ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
          · exact hpb.subset (hma j hlt)
          · exact hmb
      obtain ⟨L_c, hL_c, hp_c, hl_c, hm_c⟩ := hall_coeffs (d + 1) le_rfl
      -- Horner evaluation in `Y = X 0` to compute `∑ j ∈ range (d+1), coeffSum j * X 0 ^ j`
      have hhorner : ∀ r ≤ d + 1, ∃ Lb, IsArithSLPFrom (m + 1) id Lb ∧ L_c <+: Lb ∧
          Lb.length ≤ L_c.length + 2 * r + 1 ∧
          (∑ j ∈ Finset.range r, coeffSum (d + 1 - r + j) *
            (MvPolynomial.X 0 : MvPolynomial (Fin (m + 1)) F) ^ j) ∈ Lb := by
        intro r
        induction r with
        | zero =>
          intro _
          obtain ⟨Lb, hLb, hpb, hlb, hm0⟩ := hL_c.extend_const (0 : F)
          exact ⟨Lb, hLb, hpb, by omega, by simpa using hm0⟩
        | succ r ih =>
          intro hr
          obtain ⟨La, hLa, hpa, hla, hma⟩ := ih (by omega)
          obtain ⟨Lb, hLb, hpb, hlb, hmul⟩ :=
            hLa.extend_mul (mem_of_isArithSLPFrom_input hLa 0) hma
          obtain ⟨Lc, hLc, hpc, hlc, hadd⟩ :=
            hLb.extend_add (hpb.subset (hpa.subset (hm_c (d - r) (by omega)))) hmul
          refine ⟨Lc, hLc, hpa.trans (hpb.trans hpc), by omega, ?_⟩
          have heq : coeffSum (d - r) + MvPolynomial.X 0 *
              (∑ j ∈ Finset.range r, coeffSum (d + 1 - r + j) *
                (MvPolynomial.X 0 : MvPolynomial (Fin (m + 1)) F) ^ j) =
              ∑ j ∈ Finset.range (r + 1), coeffSum (d + 1 - (r + 1) + j) *
                (MvPolynomial.X 0 : MvPolynomial (Fin (m + 1)) F) ^ j := by
            rw [Finset.sum_range_succ', Finset.mul_sum]
            conv_rhs => rw [add_comm]
            congr 1
            · simp
            · refine Finset.sum_congr rfl fun j _ ↦ ?_
              have hk : d + 1 - (r + 1) + (j + 1) = d + 1 - r + j := by omega
              rw [hk, pow_succ']; ring
          exact heq ▸ hadd
      obtain ⟨L_h, hL_h, hp_h, hl_h, hm_h⟩ := hhorner (d + 1) le_rfl
      obtain ⟨L_c1, hL_c1, hp_c1, hl_c1, hmc⟩ := hL_h.extend_const c
      obtain ⟨L_fwd, hL_fwd, hp_fwd, hl_fwd, hm_fwd⟩ :=
        hL_c1.extend_mul hmc (hp_c1.subset hm_h)
      have hfwd_mem : MvPolynomial.aeval (affineShiftFwd α β) g ∈ L_fwd := by
        rw [hrec_g]
        simpa [coeffSum] using hm_fwd
      have hfwd_cw :
          Cslib.Circuits.Arithmetic.ComputedWithin
            (MvPolynomial.aeval (affineShiftFwd α β) g) L_fwd.length :=
        hL_fwd.computedWithin hfwd_mem
      -- Step 11: Apply inverse affine shift `affineShiftInv α β` to recover `g`!
      let L_inv0 : List (MvPolynomial (Fin (m + 1)) F) :=
        (List.finRange (m + 1)).map fun i ↦ MvPolynomial.X i
      have hL_inv0 : IsArithSLPFrom (m + 1) id L_inv0 := isArithSLPFrom_inputs (m + 1) id
      have haff_build : ∀ r (hr : r ≤ m), ∃ Lb, IsArithSLPFrom (m + 1) id Lb ∧ L_inv0 <+: Lb ∧
          Lb.length ≤ L_inv0.length + 9 * r ∧
          ∀ i : Fin r, affineShiftInv α β ⟨i.val + 1, by omega⟩ ∈ Lb := by
        intro r
        induction r with
        | zero =>
          intro _
          exact ⟨L_inv0, hL_inv0, List.prefix_refl L_inv0, by simp, fun i ↦ i.elim0⟩
        | succ r ih =>
          intro hr
          obtain ⟨La, hLa, hpa, hla, hma⟩ := ih (by omega)
          let jFin : Fin m := ⟨r, by omega⟩
          obtain ⟨L1, hL1, hp1, hl1, hm1⟩ := hLa.extend_const (α jFin)
          obtain ⟨L2, hL2, hp2, hl2, hm2⟩ :=
            hL1.extend_mul hm1 (mem_of_isArithSLPFrom_input hL1 0)
          obtain ⟨L3, hL3, hp3, hl3, hm3⟩ :=
            hL2.extend_sub (mem_of_isArithSLPFrom_input hL2 jFin.succ) hm2
          obtain ⟨L4, hL4, hp4, hl4, hm4⟩ := hL3.extend_const (β jFin)
          obtain ⟨L5, hL5, hp5, hl5, hm5⟩ := hL4.extend_sub (hp4.subset hm3) hm4
          refine ⟨L5, hL5, hpa.trans (hp1.trans (hp2.trans (hp3.trans (hp4.trans hp5)))),
            by omega, fun i ↦ ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp i.isLt with hlt | hEq
          · exact hp5.subset (hp4.subset (hp3.subset (hp2.subset (hp1.subset (hma ⟨i.val, hlt⟩)))))
          · have hidx : (⟨i.val + 1, by omega⟩ : Fin (m + 1)) = jFin.succ :=
              Fin.ext (by simp [jFin, hEq])
            rw [hidx]; simpa using hm5
      obtain ⟨L_inv1, hL_inv1, hp_inv1, hl_inv1, hm_inv1⟩ := haff_build m le_rfl
      have hsub_mem : ∀ i : Fin (m + 1), affineShiftInv α β i ∈ L_inv1 := fun i ↦ by
        refine Fin.cases ?_ ?_ i
        · simpa using mem_of_isArithSLPFrom_input hL_inv1 0
        · intro j; exact hm_inv1 j
      obtain ⟨L_final, hL_final, _, hl_final, hg_mem⟩ :=
        hL_inv1.extend_aeval_computedWithin hfwd_cw (affineShiftInv α β) hsub_mem
      rw [aeval_affineShiftInv_fwd] at hg_mem
      have hLg_le : arithCircuitSize g ≤ L_final.length :=
        arithCircuitSize_le_of_computedWithin (hL_final.computedWithin hg_mem)
      -- Step 12: Final arithmetic tally bounding `L_final.length`.
      have hLi1 : L_inv1.length ≤ (m + 1) + 9 * m := by
        have : L_inv0.length = m + 1 := by simp [L_inv0]
        omega
      have hLi2 : L_i2.length ≤ m + 1 + (d + 1) + d := by
        have : L_vars.length = m := by simp [L_vars]
        omega
      have hfinal_len : L_final.length ≤
          L_inv1.length + L_i2.length + 1 + (d + 1) * (d + 1) + (2 * (d + 1) + 1) + 2 +
            K * (2 * stepBound) := by
        have hL_emb_len : L_emb.length = LK.length + 1 := by simp [L_emb]
        omega
      exact hLg_le.trans (kaltofen_final_tally F hd he hLf hLi1 hLi2 hfinal_len)

end PaperLib.Computability
