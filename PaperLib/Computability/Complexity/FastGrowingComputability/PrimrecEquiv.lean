/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Computability.Primrec.Basic
public import PaperLib.Computability.Complexity.FastGrowing

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite-Level Fast-Growing Laws, Stack Evaluator, and Primitive Recursion Equivalence

This module establishes algebraic and growth laws for finite levels $\{F_k\}_{k \in \mathbb{N}}$
of the fast-growing hierarchy (`Computability.fastGrowingHierarchy`), proves a uniform iterate
upper bound for functions in any finite extended Grzegorczyk level $\mathscr{F}_k$
(`Computability.InExtGrzegorczyk`), defines the arity-graded multivariate primitive recursive
class $\mathscr{P}\mathscr{R}$ (`PaperLib.Computability.MultivariatePrimrec`), proves the
equivalence $\mathscr{F}_{<\omega} = \mathscr{P}\mathscr{R} = \mathscr{U}$ (`Nat.Primrec` /
`Primrec`), and defines and bounds the stack-evaluator semantics `evalStack` and step counter
`evalStackSteps` for $F_\omega(x) = F_{x+1}(x)$.

## Main definitions

* `PaperLib.Computability.MultivariatePrimrec`: arity-graded class $\mathscr{P}\mathscr{R}$ of
  multivariate primitive recursive functions $(\mathrm{Fin}\ m \to \mathbb{N}) \to \mathbb{N}$.
* `PaperLib.Computability.evalStack`: stack-evaluator functional $\Phi(s, v)$.
* `PaperLib.Computability.evalStackSteps`: stack-evaluator step counter $S_{\mathrm{eval}}(s, v)$.

## Main results

* `PaperLib.Computability.fastGrowingHierarchy_le_of_le`,
  `PaperLib.Computability.add_le_fastGrowingHierarchy_iterate`,
  `PaperLib.Computability.two_pow_mul_le_fastGrowingHierarchy_iterate`,
  `PaperLib.Computability.sum_fastGrowingHierarchy_iterate_le`,
  `PaperLib.Computability.fastGrowingHierarchy_iterate_add_le`,
  `PaperLib.Computability.linear_mul_fastGrowingHierarchy_absorb`,
  `PaperLib.Computability.sq_fastGrowingHierarchy_le`,
  `PaperLib.Computability.poly_eval_le_fastGrowingHierarchy_two`: finite-level monotonicity,
  iterate lower bounds, geometric sums, linear absorption, squaring, and polynomial domination.
* `PaperLib.Computability.inExtGrzegorczyk_nat_le_iterate`: uniform finite-level iterate growth
  bound for every $f \in \mathscr{F}_k$ ($k \in \mathbb{N}$).
* `PaperLib.Computability.inExtGrzegorczykLt_omega_iff_multivariatePrimrec`,
  `PaperLib.Computability.inExtGrzegorczykLt_omega_unary_iff_natPrimrec`,
  `PaperLib.Computability.inExtGrzegorczykLt_omega_unary_iff_primrec`: exact equivalence between
  $\mathscr{F}_{<\omega}$, $\mathscr{P}\mathscr{R}$, and `Nat.Primrec` / `Primrec`.
* `PaperLib.Computability.fastGrowingHierarchy_omega`,
  `PaperLib.Computability.evalStack_replicate_append`,
  `PaperLib.Computability.add_length_le_evalStack`,
  `PaperLib.Computability.evalStackSteps_append`,
  `PaperLib.Computability.evalStackSteps_singleton_le`: diagonal identity $F_\omega(x) =
  F_{x+1}(x)$ and stack-evaluator invariance, stack-size, append-additivity, and exponential
  step bounds ($S_{\mathrm{eval}}([k], v) \le 2^{k+1} F_k(v)$).

## References

* S. Schmitz, *Complexity Hierarchies beyond Elementary*, ACM Transactions on Computation Theory
  8(1), Article 3, 2016, `doi:10.1145/2858784`.
* H. E. Rose, *Subrecursion: Functions and Hierarchies*, Oxford Logic Guides, Clarendon Press, 1984.
-/

public section

namespace PaperLib.Computability

open Ordinal Order
open _root_.Computability

/-! ### Finite-Level Fast-Growing Laws -/

private lemma natCast_lt_epsilon_zero (n : ℕ) : (n : Ordinal.{0}) < Ordinal.epsilon 0 :=
  (Ordinal.natCast_lt_omega0 n).trans (Ordinal.omega0_lt_epsilon 0)

/-- Finite-level monotonicity of the fast-growing hierarchy: if `a ≤ b` in `ℕ`, then
`F_a x ≤ F_b x` for all `x : ℕ`. -/
theorem fastGrowingHierarchy_le_of_le {a b : ℕ} (hab : a ≤ b) (x : ℕ) :
    fastGrowingHierarchy a x ≤ fastGrowingHierarchy b x := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction k with
  | zero => simp
  | succ k ih =>
    have hpt : PointwiseOrdLt x ((a + k : ℕ) : Ordinal.{0}) ((a + k + 1 : ℕ) : Ordinal.{0}) := by
      simpa [Nat.cast_add, Nat.cast_one] using
        PointwiseOrdLt.succ ((a + k : ℕ) : Ordinal.{0})
    have hle := hpt.fastGrowingHierarchy_le (natCast_lt_epsilon_zero (a + k + 1))
    exact (ih (Nat.le_add_right a k)).trans hle

/-- Iterate lower bound for all finite levels: `y + m ≤ F_k^[m] y`. -/
theorem add_le_fastGrowingHierarchy_iterate (k m y : ℕ) :
    y + m ≤ (fastGrowingHierarchy k)^[m] y := by
  induction m generalizing y with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    have h1 := ih y
    have hlt := lt_fastGrowingHierarchy (natCast_lt_epsilon_zero k) ((fastGrowingHierarchy k)^[m] y)
    omega

/-- Exponential iterate lower bound for `k ≥ 1`: `2 ^ m * y + (2 ^ m - 1) ≤ F_k^[m] y`. -/
theorem two_pow_mul_le_fastGrowingHierarchy_iterate {k : ℕ} (hk : 1 ≤ k) (m y : ℕ) :
    2 ^ m * y + (2 ^ m - 1) ≤ (fastGrowingHierarchy k)^[m] y := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    have hmono := fastGrowingHierarchy_le_of_le hk ((fastGrowingHierarchy k)^[m] y)
    rw [Nat.cast_one, fastGrowingHierarchy_one] at hmono
    have hp : 1 ≤ 2 ^ m := Nat.one_le_pow _ _ (by decide)
    rw [pow_succ', mul_assoc]
    omega

/-- Geometric-sum bound on finite iterates (`k ≥ 1`):
`∑ i ∈ Finset.range (x + 1), F_k^[i + 1] x ≤ 2 * F_{k + 1} x - 1`. -/
theorem sum_fastGrowingHierarchy_iterate_le {k : ℕ} (hk : 1 ≤ k) (x : ℕ) :
    ∑ i ∈ Finset.range (x + 1), (fastGrowingHierarchy k)^[i + 1] x ≤
      2 * fastGrowingHierarchy (k + 1) x - 1 := by
  have hgen : ∀ m : ℕ,
      ∑ i ∈ Finset.range (m + 1), (fastGrowingHierarchy k)^[i + 1] x ≤
        2 * (fastGrowingHierarchy k)^[m + 1] x - 1 := by
    intro m
    induction m with
    | zero =>
      rw [Nat.zero_add, Finset.sum_range_one, Function.iterate_one]
      have hpos : 1 ≤ fastGrowingHierarchy k x :=
        Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _)
          (lt_fastGrowingHierarchy (natCast_lt_epsilon_zero k) x))
      omega
    | succ m ih =>
      rw [Finset.sum_range_succ]
      have hstep := fastGrowingHierarchy_le_of_le hk ((fastGrowingHierarchy k)^[m + 1] x)
      rw [Nat.cast_one, fastGrowingHierarchy_one] at hstep
      have hnext : (fastGrowingHierarchy k)^[m + 2] x =
          fastGrowingHierarchy k ((fastGrowingHierarchy k)^[m + 1] x) :=
        Function.iterate_succ_apply' _ _ _
      have hpos : 1 ≤ (fastGrowingHierarchy k)^[m + 1] x := by
        have := add_le_fastGrowingHierarchy_iterate k (m + 1) x; omega
      have hnext' : (fastGrowingHierarchy k)^[m + 1 + 1] x =
          (fastGrowingHierarchy k)^[m + 2] x := rfl
      rw [hnext']
      omega
  have h := hgen x
  rw [fastGrowingHierarchy_add_one]
  exact h

private lemma fastGrowingHierarchy_iterate_mono {k : ℕ} (m : ℕ) :
    Monotone ((fastGrowingHierarchy k)^[m]) :=
  (strictMono_fastGrowingHierarchy (natCast_lt_epsilon_zero k)).monotone.iterate m

private lemma fastGrowingHierarchy_iterate_le_of_le {k : ℕ} {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) (z : ℕ) :
    (fastGrowingHierarchy k)^[m₁] z ≤ (fastGrowingHierarchy k)^[m₂] z := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [Nat.add_comm, Function.iterate_add_apply]
  have h := add_le_fastGrowingHierarchy_iterate k r ((fastGrowingHierarchy k)^[m₁] z)
  omega

/-- Absorption of iterate count and additive shift into the next finite level:
`F_k^[m] (z + c) ≤ F_{k + 1} (z + m + c)`. -/
theorem fastGrowingHierarchy_iterate_add_le (k m z c : ℕ) :
    (fastGrowingHierarchy k)^[m] (z + c) ≤ fastGrowingHierarchy (k + 1) (z + m + c) := by
  have h1 : (fastGrowingHierarchy k)^[m] (z + c) ≤ (fastGrowingHierarchy k)^[m] (z + m + c) :=
    fastGrowingHierarchy_iterate_mono m (by omega)
  have h2 : (fastGrowingHierarchy k)^[m] (z + m + c) ≤
      (fastGrowingHierarchy k)^[z + m + c + 1] (z + m + c) :=
    fastGrowingHierarchy_iterate_le_of_le (by omega) _
  rw [fastGrowingHierarchy_add_one]
  exact h1.trans h2

/-- Linear-combination absorption (`k ≥ 1`): if `2 ^ r ≥ A + B + 1`, then
`A * F_k z + B ≤ F_k^[r + 1] z` and `F_k (A * F_k z + B) ≤ F_{k + 1} (z + r + 2)`. -/
theorem linear_mul_fastGrowingHierarchy_absorb {k : ℕ} (hk : 1 ≤ k) {r A B : ℕ}
    (hr : A + B + 1 ≤ 2 ^ r) (z : ℕ) :
    A * fastGrowingHierarchy k z + B ≤ (fastGrowingHierarchy k)^[r + 1] z ∧
      fastGrowingHierarchy k (A * fastGrowingHierarchy k z + B) ≤
        fastGrowingHierarchy (k + 1) (z + r + 2) := by
  have hpos : 1 ≤ fastGrowingHierarchy k z :=
    Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _)
      (lt_fastGrowingHierarchy (natCast_lt_epsilon_zero k) z))
  have hpow := two_pow_mul_le_fastGrowingHierarchy_iterate hk r (fastGrowingHierarchy k z)
  rw [← Function.iterate_succ_apply (fastGrowingHierarchy k) r z] at hpow
  have hmul : A * fastGrowingHierarchy k z + B ≤ 2 ^ r * fastGrowingHierarchy k z := by
    have hAB : (A + B) * fastGrowingHierarchy k z ≤ 2 ^ r * fastGrowingHierarchy k z :=
      Nat.mul_le_mul_right _ (by omega)
    have hB : B ≤ B * fastGrowingHierarchy k z := Nat.le_mul_of_pos_right B hpos
    rw [Nat.add_mul] at hAB
    omega
  have hmain : A * fastGrowingHierarchy k z + B ≤ (fastGrowingHierarchy k)^[r + 1] z :=
    hmul.trans (le_trans (Nat.le_add_right _ _) hpow)
  refine ⟨hmain, ?_⟩
  have hstep : fastGrowingHierarchy k (A * fastGrowingHierarchy k z + B) ≤
      (fastGrowingHierarchy k)^[r + 2] z := by
    rw [Function.iterate_succ_apply']
    exact (strictMono_fastGrowingHierarchy (natCast_lt_epsilon_zero k)).monotone hmain
  have habs := fastGrowingHierarchy_iterate_add_le k (r + 2) z 0
  simp only [Nat.add_zero] at habs
  exact hstep.trans habs

/-- Squaring bound (`k ≥ 2`): `(F_k z) ^ 2 ≤ F_2 (F_k z) ≤ F_{k + 1} (z + 1)`. -/
theorem sq_fastGrowingHierarchy_le {k : ℕ} (hk : 2 ≤ k) (z : ℕ) :
    fastGrowingHierarchy k z ^ 2 ≤ fastGrowingHierarchy 2 (fastGrowingHierarchy k z) ∧
      fastGrowingHierarchy 2 (fastGrowingHierarchy k z) ≤
        fastGrowingHierarchy (k + 1) (z + 1) := by
  have hsq : ∀ y : ℕ, y ^ 2 ≤ fastGrowingHierarchy 2 y := by
    intro y
    rw [fastGrowingHierarchy_two]
    cases y with
    | zero => decide
    | succ y =>
      have hpow : y + 2 ≤ 2 ^ (y + 2) := by
        induction y with
        | zero => decide
        | succ m ih => rw [pow_succ']; omega
      have h1 : (y + 2) * (y + 2) ≤ 2 ^ (y + 2) * (y + 2) := Nat.mul_le_mul_right _ hpow
      have h2 : (y + 1) ^ 2 + 1 ≤ (y + 2) * (y + 2) := by nlinarith
      have h3 : (y + 1) ^ 2 + 1 ≤ 2 ^ (y + 1 + 1) * (y + 1 + 1) := by
        simpa [Nat.add_assoc] using h2.trans h1
      omega
  refine ⟨hsq _, ?_⟩
  have h2k := fastGrowingHierarchy_le_of_le hk (fastGrowingHierarchy k z)
  simp only [Nat.cast_ofNat] at h2k
  have h2it : fastGrowingHierarchy k (fastGrowingHierarchy k z) =
      (fastGrowingHierarchy k)^[2] z := by
    rw [Function.iterate_succ_apply', Function.iterate_one]
  rw [h2it] at h2k
  have hle : (fastGrowingHierarchy k)^[2] z ≤ (fastGrowingHierarchy k)^[2] (z + 1) :=
    fastGrowingHierarchy_iterate_mono 2 (by omega)
  have hf2 : (fastGrowingHierarchy k)^[2] (z + 1) ≤
      fastGrowingHierarchy ((k : Ordinal.{0}) + 1) (z + 1) := by
    have h2' : 2 ≤ z + 2 := by omega
    have hle2 := fastGrowingHierarchy_iterate_le_of_le (k := k) h2' (z + 1)
    rwa [← fastGrowingHierarchy_add_one (k : Ordinal.{0}) (z + 1)] at hle2
  exact (h2k.trans hle).trans hf2

private lemma choose_le_pow (j i : ℕ) : j.choose i ≤ j ^ i := by
  induction j generalizing i with
  | zero =>
    cases i with
    | zero => simp
    | succ i => simp
  | succ j ih =>
    cases i with
    | zero => simp
    | succ i =>
      rw [Nat.choose_succ_succ]
      have h1 : j.choose i ≤ (j + 1) ^ i := (ih i).trans (Nat.pow_le_pow_left (by omega) i)
      have h2 : j.choose (i + 1) ≤ (j + 1) ^ i * j := by
        have := ih (i + 1)
        rw [pow_succ] at this
        exact this.trans (Nat.mul_le_mul_right j (Nat.pow_le_pow_left (by omega) i))
      rw [pow_succ]
      nlinarith

private lemma succ_pow_lt_two_mul_pow {j n : ℕ} (hj : 1 ≤ j) (hn : 2 * j ≤ n) :
    (n + 1) ^ j < 2 * n ^ j := by
  have hterm : ∀ i ∈ Finset.range (j + 1),
      2 ^ j * (j.choose i * n ^ (j - i)) ≤ 2 ^ (j - i) * n ^ j := by
    intro i hi
    have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hch : 2 ^ i * j.choose i ≤ n ^ i := by
      have h1 : 2 ^ i * j.choose i ≤ 2 ^ i * j ^ i :=
        Nat.mul_le_mul_left _ (choose_le_pow j i)
      have h2 : 2 ^ i * j ^ i = (2 * j) ^ i := by rw [mul_pow]
      exact h1.trans (h2 ▸ Nat.pow_le_pow_left hn i)
    have hmul : 2 ^ i * j.choose i * n ^ (j - i) ≤ n ^ j := by
      have := Nat.mul_le_mul_right (n ^ (j - i)) hch
      rwa [← pow_add, Nat.add_sub_of_le hij] at this
    have hmul2 := Nat.mul_le_mul_left (2 ^ (j - i)) hmul
    have hexp : 2 ^ (j - i) * (2 ^ i * j.choose i * n ^ (j - i)) =
        2 ^ j * (j.choose i * n ^ (j - i)) := by
      calc 2 ^ (j - i) * (2 ^ i * j.choose i * n ^ (j - i))
          = (2 ^ (j - i) * 2 ^ i) * (j.choose i * n ^ (j - i)) := by ring
        _ = 2 ^ ((j - i) + i) * (j.choose i * n ^ (j - i)) := by rw [pow_add]
        _ = 2 ^ j * (j.choose i * n ^ (j - i)) := by rw [Nat.sub_add_cancel hij]
    rwa [hexp] at hmul2
  have hsum : 2 ^ j * (n + 1) ^ j ≤
      (∑ i ∈ Finset.range (j + 1), 2 ^ (j - i)) * n ^ j := by
    rw [Nat.add_comm n 1, add_pow, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    simp only [one_pow, Nat.one_mul]
    simpa [mul_comm, mul_left_comm, mul_assoc] using hterm i hi
  have hgeom : ∀ m : ℕ, ∑ i ∈ Finset.range (m + 1), 2 ^ (m - i) < 2 ^ (m + 1) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ']
      simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub]
      have hpow : 2 ^ (m + 2) = 2 ^ (m + 1) + 2 ^ (m + 1) := by ring
      omega
  have hn_pos : 0 < n ^ j := pow_pos (by omega) j
  have hlt : 2 ^ j * (n + 1) ^ j < 2 ^ j * (2 * n ^ j) := by
    have h1 := Nat.mul_lt_mul_of_pos_right (hgeom j) hn_pos
    have h2 : 2 ^ (j + 1) * n ^ j = 2 ^ j * (2 * n ^ j) := by ring
    exact hsum.trans_lt (h2 ▸ h1)
  exact Nat.lt_of_mul_lt_mul_left hlt

private lemma pow_le_const_mul_two_pow (j n : ℕ) :
    n ^ j ≤ (2 * j + 1) ^ j * 2 ^ n := by
  induction n with
  | zero =>
    cases j with
    | zero => simp
    | succ j => simp
  | succ n ih =>
    by_cases hj : j = 0
    · subst hj; simp [Nat.one_le_pow]
    · have hj1 : 1 ≤ j := Nat.pos_of_ne_zero hj
      by_cases hn : n + 1 ≤ 2 * j
      · have h1 : (n + 1) ^ j ≤ (2 * j + 1) ^ j := Nat.pow_le_pow_left (by omega) j
        have h2 : 1 ≤ 2 ^ (n + 1) := Nat.one_le_pow _ _ (by decide)
        calc (n + 1) ^ j ≤ (2 * j + 1) ^ j * 1 := by omega
          _ ≤ (2 * j + 1) ^ j * 2 ^ (n + 1) := Nat.mul_le_mul_left _ h2
      · have hlt := succ_pow_lt_two_mul_pow hj1 (by omega : 2 * j ≤ n)
        rw [pow_succ']
        nlinarith

/-- Polynomial domination by `F_2`: for every `p : Polynomial ℕ`, there exists `C : ℕ` such
that `p.eval n ≤ C * F_2 n + C` for all `n : ℕ`. -/
theorem poly_eval_le_fastGrowingHierarchy_two (p : Polynomial ℕ) :
    ∃ C : ℕ, ∀ n : ℕ, p.eval n ≤ C * fastGrowingHierarchy 2 n + C := by
  have h2pow : ∀ n : ℕ, 2 ^ n ≤ fastGrowingHierarchy 2 n := by
    intro n
    rw [fastGrowingHierarchy_two]
    have h1 : 2 ^ n + 1 ≤ 2 ^ (n + 1) * (n + 1) := by
      have hge : 1 ≤ n + 1 := by omega
      have hmul : 2 ^ n * 2 ≤ 2 ^ n * 2 * (n + 1) := Nat.le_mul_of_pos_right _ hge
      rw [← pow_succ] at hmul
      have hpos : 1 ≤ 2 ^ n := Nat.one_le_pow _ _ (by decide)
      omega
    omega
  refine ⟨∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * (2 * i + 1) ^ i, fun n ↦ ?_⟩
  rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
  refine le_trans (Finset.sum_le_sum fun i _ ↦ ?_) (Nat.le_add_right _ _)
  calc p.coeff i * n ^ i
      ≤ p.coeff i * ((2 * i + 1) ^ i * 2 ^ n) :=
        Nat.mul_le_mul_left _ (pow_le_const_mul_two_pow i n)
    _ = (p.coeff i * (2 * i + 1) ^ i) * 2 ^ n := by ring
    _ ≤ (p.coeff i * (2 * i + 1) ^ i) * fastGrowingHierarchy 2 n :=
        Nat.mul_le_mul_left _ (h2pow n)

/-! ### Uniform Growth Bound for Finite Levels of $\mathscr{F}_{<\omega}$ -/

/-- Every function in a finite level `InExtGrzegorczyk (k : ℕ) f` satisfies
`f v ≤ F_K^[r] (sup v + c) ≤ F_{K + 1} (sup v + r + c)` for `K = max k 1` and constants
`r, c : ℕ`. -/
theorem inExtGrzegorczyk_nat_le_iterate {k m : ℕ} {f : (Fin m → ℕ) → ℕ}
    (hf : InExtGrzegorczyk (k : Ordinal.{0}) f) :
    ∃ r c : ℕ, ∀ v : Fin m → ℕ,
      f v ≤ (fastGrowingHierarchy ((max k 1 : ℕ) : Ordinal.{0}))^[r] (Finset.univ.sup v + c) ∧
        (fastGrowingHierarchy ((max k 1 : ℕ) : Ordinal.{0}))^[r] (Finset.univ.sup v + c) ≤
          fastGrowingHierarchy ((max k 1 + 1 : ℕ) : Ordinal.{0}) (Finset.univ.sup v + r + c) := by
  have hgen : ∀ {α : Ordinal.{0}} {m : ℕ} {f : (Fin m → ℕ) → ℕ},
      InExtGrzegorczyk α f → α ≤ (k : Ordinal.{0}) →
      ∃ r c : ℕ, ∀ v : Fin m → ℕ,
        f v ≤ (fastGrowingHierarchy ((max k 1 : ℕ) : Ordinal.{0}))^[r]
          (Finset.univ.sup v + c) := by
    intro α m f hf hα
    induction hf with
    | zero =>
      exact ⟨0, 0, fun _ ↦ Nat.zero_le _⟩
    | add =>
      refine ⟨1, 0, fun v ↦ ?_⟩
      simp only [Function.iterate_one, Nat.add_zero]
      have h1 : v 0 + v 1 ≤ 2 * Finset.univ.sup v + 1 := by
        have h0 : v 0 ≤ Finset.univ.sup v := Finset.le_sup (Finset.mem_univ (0 : Fin 2))
        have h1' : v 1 ≤ Finset.univ.sup v := Finset.le_sup (Finset.mem_univ (1 : Fin 2))
        omega
      rw [← fastGrowingHierarchy_one] at h1
      have hle := fastGrowingHierarchy_le_of_le (le_max_right k 1) (Finset.univ.sup v)
      simp only [Nat.cast_one] at hle
      exact h1.trans hle
    | proj i =>
      refine ⟨0, 0, fun v ↦ ?_⟩
      simpa using Finset.le_sup (f := v) (Finset.mem_univ i)
    | @fgh β hβ =>
      have hβk : β ≤ (k : Ordinal.{0}) := hβ.trans hα
      obtain ⟨b, rfl⟩ := Ordinal.lt_omega0.mp (hβk.trans_lt (Ordinal.natCast_lt_omega0 k))
      have hbk : b ≤ k := (Nat.cast_le (α := Ordinal.{0})).mp hβk
      refine ⟨1, 0, fun v ↦ ?_⟩
      simp only [Function.iterate_one, Nat.add_zero]
      have hsup : v 0 = Finset.univ.sup v := by
        apply le_antisymm
        · exact Finset.le_sup (Finset.mem_univ (0 : Fin 1))
        · exact Finset.sup_le fun i _ ↦ by rw [Fin.fin_one_eq_zero i]
      rw [← hsup]
      exact fastGrowingHierarchy_le_of_le (hbk.trans (le_max_left k 1)) (v 0)
    | @comp p m' h₀ hs _ _ ih₀ ihs =>
      obtain ⟨r₀, c₀, hr₀⟩ := ih₀
      choose r_vec c_vec hrc using ihs
      let R := Finset.univ.sup r_vec
      let C := Finset.univ.sup c_vec
      refine ⟨r₀ + R + c₀, C, fun v ↦ ?_⟩
      have hsup_le : Finset.univ.sup (fun i ↦ hs i v) ≤
          (fastGrowingHierarchy ((max k 1 : ℕ) : Ordinal.{0}))^[R]
            (Finset.univ.sup v + C) := by
        refine Finset.sup_le fun i _ ↦ ?_
        have hi := hrc i v
        have hc : Finset.univ.sup v + c_vec i ≤ Finset.univ.sup v + C :=
          Nat.add_le_add_left (Finset.le_sup (Finset.mem_univ i)) _
        have hm1 : (fastGrowingHierarchy ((max k 1 : ℕ) : Ordinal.{0}))^[r_vec i]
              (Finset.univ.sup v + c_vec i) ≤
            (fastGrowingHierarchy ((max k 1 : ℕ) : Ordinal.{0}))^[r_vec i]
              (Finset.univ.sup v + C) :=
          fastGrowingHierarchy_iterate_mono _ hc
        have hm2 := fastGrowingHierarchy_iterate_le_of_le (k := max k 1)
          (Finset.le_sup (f := r_vec) (Finset.mem_univ i)) (Finset.univ.sup v + C)
        exact hi.trans (hm1.trans hm2)
      have hadd : Finset.univ.sup (fun i ↦ hs i v) + c₀ ≤
          (fastGrowingHierarchy ((max k 1 : ℕ) : Ordinal.{0}))^[R + c₀]
            (Finset.univ.sup v + C) := by
        have h1 : Finset.univ.sup (fun i ↦ hs i v) + c₀ ≤
            (fastGrowingHierarchy ((max k 1 : ℕ) : Ordinal.{0}))^[R]
              (Finset.univ.sup v + C) + c₀ :=
          Nat.add_le_add_right hsup_le c₀
        have h2 := add_le_fastGrowingHierarchy_iterate (max k 1) c₀
          ((fastGrowingHierarchy ((max k 1 : ℕ) : Ordinal.{0}))^[R] (Finset.univ.sup v + C))
        rw [← Function.iterate_add_apply, Nat.add_comm c₀ R] at h2
        exact h1.trans h2
      have hfinal := (hr₀ (fun i ↦ hs i v)).trans (fastGrowingHierarchy_iterate_mono r₀ hadd)
      rw [← Function.iterate_add_apply, ← Nat.add_assoc] at hfinal
      exact hfinal
    | @limRec n h₀ h₁ g f _ _ _ _ _ hbound _ _ ihg =>
      obtain ⟨r, c, hrc⟩ := ihg
      refine ⟨r, c, fun v ↦ (hbound v).trans ?_⟩
      have hsup : Finset.univ.sup (fun _ : Fin 1 ↦ Finset.univ.sup v) = Finset.univ.sup v := by
        apply le_antisymm
        · exact Finset.sup_le fun _ _ ↦ le_rfl
        · exact Finset.le_sup (f := fun _ : Fin 1 ↦ Finset.univ.sup v) (Finset.mem_univ 0)
      simpa [hsup] using hrc (fun _ ↦ Finset.univ.sup v)
  obtain ⟨r, c, hrc⟩ := hgen hf le_rfl
  refine ⟨r, c, fun v ↦ ?_⟩
  have h1 : f v ≤ (fastGrowingHierarchy ((max k 1 : ℕ) : Ordinal.{0}))^[r]
      (Finset.univ.sup v + c) := hrc v
  have h2 := fastGrowingHierarchy_iterate_add_le (max k 1) r (Finset.univ.sup v) c
  refine ⟨h1, ?_⟩
  simpa [Nat.cast_add, Nat.cast_one] using h2

/-! ### Multivariate Primitive Recursive Functions and Equivalence with $\mathscr{F}_{<\omega}$ -/

/-- Arity-graded class $\mathscr{P}\mathscr{R}$ of multivariate primitive recursive functions
`(Fin m → ℕ) → ℕ`. -/
inductive MultivariatePrimrec : ∀ {m : ℕ}, ((Fin m → ℕ) → ℕ) → Prop
  | zero {m : ℕ} : MultivariatePrimrec (fun _ : Fin m → ℕ ↦ 0)
  | succ : MultivariatePrimrec (fun v : Fin 1 → ℕ ↦ v 0 + 1)
  | proj {m : ℕ} (i : Fin m) : MultivariatePrimrec (fun v : Fin m → ℕ ↦ v i)
  | comp {p m : ℕ} {h₀ : (Fin p → ℕ) → ℕ} {hs : Fin p → (Fin m → ℕ) → ℕ} :
      MultivariatePrimrec h₀ → (∀ i : Fin p, MultivariatePrimrec (hs i)) →
      MultivariatePrimrec (fun v ↦ h₀ (fun i ↦ hs i v))
  | prec {n : ℕ} {h₀ : (Fin n → ℕ) → ℕ} {h₁ : (Fin (n + 2) → ℕ) → ℕ}
      {f : (Fin (n + 1) → ℕ) → ℕ} :
      MultivariatePrimrec h₀ → MultivariatePrimrec h₁ →
      (∀ xs : Fin n → ℕ, f (Fin.cons 0 xs) = h₀ xs) →
      (∀ (y : ℕ) (xs : Fin n → ℕ),
        f (Fin.cons (y + 1) xs) = h₁ (Fin.cons y (Fin.snoc xs (f (Fin.cons y xs))))) →
      MultivariatePrimrec f

private lemma MultivariatePrimrec.comp₁ {m : ℕ} {h₀ : (Fin 1 → ℕ) → ℕ} {h₁ : (Fin m → ℕ) → ℕ}
    (hh₀ : MultivariatePrimrec h₀) (hh₁ : MultivariatePrimrec h₁) :
    MultivariatePrimrec (fun v ↦ h₀ (fun _ ↦ h₁ v)) :=
  .comp hh₀ (fun _ ↦ hh₁)

private lemma MultivariatePrimrec.comp₂ {m : ℕ} {h₀ : (Fin 2 → ℕ) → ℕ}
    {g₀ g₁ : (Fin m → ℕ) → ℕ} (hh₀ : MultivariatePrimrec h₀)
    (hg₀ : MultivariatePrimrec g₀) (hg₁ : MultivariatePrimrec g₁) :
    MultivariatePrimrec (fun v ↦ h₀ (fun i : Fin 2 ↦ match i with | 0 => g₀ v | 1 => g₁ v)) :=
  .comp hh₀ (fun i : Fin 2 ↦ match i with | 0 => hg₀ | 1 => hg₁)

private lemma MultivariatePrimrec.of_eq {m : ℕ} {f g : (Fin m → ℕ) → ℕ}
    (hf : MultivariatePrimrec f) (h : ∀ v, f v = g v) : MultivariatePrimrec g := by
  have heq : f = g := funext h
  rwa [← heq]

private lemma fin_cons_one {n : ℕ} (y : ℕ) (xs : Fin (n + 1) → ℕ) :
    (Fin.cons (α := fun _ ↦ ℕ) y xs : Fin (n + 2) → ℕ) 1 = xs 0 := by
  exact Fin.cons_succ (α := fun _ ↦ ℕ) y xs 0

private lemma fin_cons_snoc_one {n : ℕ} (y : ℕ) (xs : Fin (n + 1) → ℕ) (w : ℕ) :
    (Fin.cons y (Fin.snoc (α := fun _ ↦ ℕ) xs w) : Fin (n + 3) → ℕ) 1 = xs 0 := by
  rw [fin_cons_one]
  simp [Fin.snoc]

private lemma fin_cons_snoc_last {n : ℕ} (y : ℕ) (xs : Fin n → ℕ) (w : ℕ) :
    (Fin.cons y (Fin.snoc (α := fun _ ↦ ℕ) xs w) : Fin (n + 2) → ℕ) (Fin.last (n + 1)) = w := by
  have hlast : Fin.last (n + 1) = (Fin.last n).succ := rfl
  rw [hlast, Fin.cons_succ]
  simp

private lemma multivariatePrimrec_add :
    MultivariatePrimrec (fun v : Fin 2 → ℕ ↦ v 0 + v 1) := by
  let addSwap : (Fin 2 → ℕ) → ℕ := fun v ↦ v 1 + v 0
  have hswap : MultivariatePrimrec addSwap := by
    refine .prec (.proj (0 : Fin 1))
      ((MultivariatePrimrec.succ).comp₁ (.proj (2 : Fin 3)))
      (fun xs ↦ by simp [addSwap])
      (fun y xs ↦ by
        simp only [addSwap, Fin.cons_zero, fin_cons_one]
        change xs 0 + (y + 1) =
          (Fin.cons y (Fin.snoc (α := fun _ ↦ ℕ) xs (xs 0 + y)) : Fin 3 → ℕ) (Fin.last 2) + 1
        rw [fin_cons_snoc_last (n := 1) y xs (xs 0 + y)]
        omega)
  refine hswap.comp₂ (.proj 1) (.proj 0) |>.of_eq fun v ↦ ?_
  simp [addSwap, Nat.add_comm]

private lemma multivariatePrimrec_fgh (j : ℕ) :
    MultivariatePrimrec (fun v : Fin 1 → ℕ ↦ fastGrowingHierarchy j (v 0)) := by
  induction j with
  | zero =>
    simpa [fastGrowingHierarchy_zero] using MultivariatePrimrec.succ
  | succ j ih =>
    let iter : (Fin 2 → ℕ) → ℕ := fun v ↦ (fastGrowingHierarchy j)^[v 0] (v 1)
    have hiter : MultivariatePrimrec iter := by
      refine .prec (.proj (0 : Fin 1))
        (ih.comp₁ (.proj (2 : Fin 3)))
        (fun xs ↦ by simp [iter])
        (fun y xs ↦ by
          simp only [iter, Fin.cons_zero, fin_cons_one, Function.iterate_succ_apply']
          change fastGrowingHierarchy j ((fastGrowingHierarchy j)^[y] (xs 0)) =
            fastGrowingHierarchy j
              ((Fin.cons y (Fin.snoc (α := fun _ ↦ ℕ) xs
                ((fastGrowingHierarchy j)^[y] (xs 0))) : Fin 3 → ℕ) (Fin.last 2))
          rw [fin_cons_snoc_last (n := 1) y xs ((fastGrowingHierarchy j)^[y] (xs 0))])
    have hdiag : MultivariatePrimrec
        (fun v : Fin 1 → ℕ ↦ iter (fun i : Fin 2 ↦ match i with | 0 => v 0 + 1 | 1 => v 0)) :=
      hiter.comp₂ (MultivariatePrimrec.succ.comp₁ (.proj 0)) (.proj 0)
    refine hdiag.of_eq fun v ↦ ?_
    simp [iter, Nat.cast_add, Nat.cast_one, fastGrowingHierarchy_add_one]

private lemma inExtGrzegorczyk_add₂ {α : Ordinal.{0}} {k : ℕ} {f₁ f₂ : (Fin k → ℕ) → ℕ}
    (h₁ : InExtGrzegorczyk α f₁) (h₂ : InExtGrzegorczyk α f₂) :
    InExtGrzegorczyk α (fun v ↦ f₁ v + f₂ v) := by
  let hs : Fin 2 → (Fin k → ℕ) → ℕ := Fin.cases f₁ (fun _ ↦ f₂)
  have heq : (fun v ↦ f₁ v + f₂ v) = fun v ↦ (fun w : Fin 2 → ℕ ↦ w 0 + w 1) (fun i ↦ hs i v) := by
    funext v; rfl
  rw [heq]
  exact InExtGrzegorczyk.comp .add fun i ↦ Fin.cases h₁ (fun _ ↦ h₂) i

private lemma inExtGrzegorczyk_linear (K a b : ℕ) :
    InExtGrzegorczyk (K : Ordinal.{0}) (fun v : Fin 1 → ℕ ↦ a * v 0 + b) := by
  have hconst : ∀ c : ℕ, InExtGrzegorczyk (K : Ordinal.{0}) (fun _ : Fin 1 → ℕ ↦ c) := by
    intro c
    induction c with
    | zero => exact .zero
    | succ c ih =>
      have h1 : InExtGrzegorczyk (K : Ordinal.{0}) (fun _ : Fin 1 → ℕ ↦ 1) := by
        have hle0 : (0 : Ordinal.{0}) ≤ (K : Ordinal.{0}) := zero_le
        have := InExtGrzegorczyk.comp (.fgh hle0) (fun _ ↦ .zero (k := 1))
        simpa [fastGrowingHierarchy_zero] using this
      exact inExtGrzegorczyk_add₂ ih h1
  have hmul : ∀ c : ℕ, InExtGrzegorczyk (K : Ordinal.{0}) (fun v : Fin 1 → ℕ ↦ c * v 0) := by
    intro c
    induction c with
    | zero => simpa using InExtGrzegorczyk.zero (α := (K : Ordinal.{0})) (k := 1)
    | succ c ih =>
      have heq : (fun v : Fin 1 → ℕ ↦ (c + 1) * v 0) =
          fun v : Fin 1 → ℕ ↦ c * v 0 + v 0 := by
        funext v; ring
      rw [heq]
      exact inExtGrzegorczyk_add₂ ih (.proj 0)
  exact inExtGrzegorczyk_add₂ (hmul a) (hconst b)

private lemma multivariatePrimrec_subset_inExtGrzegorczykLt {m : ℕ} {f : (Fin m → ℕ) → ℕ}
    (hf : MultivariatePrimrec f) : InExtGrzegorczykLt ω f := by
  rw [inExtGrzegorczykLt_iff]
  induction hf with
  | zero => exact ⟨0, Ordinal.natCast_lt_omega0 0, .zero⟩
  | succ =>
    refine ⟨0, Ordinal.natCast_lt_omega0 0, ?_⟩
    have h0 : (fun v : Fin 1 → ℕ ↦ v 0 + 1) = fun v ↦ fastGrowingHierarchy 0 (v 0) := by
      funext v; simp
    rw [h0]
    exact .fgh le_rfl
  | proj i => exact ⟨0, Ordinal.natCast_lt_omega0 0, .proj i⟩
  | @comp p m' h₀ hs _ _ ih₀ ihs =>
    rcases ih₀ with ⟨β₀, hβ₀, h₀'⟩
    choose βs hβs hs' using ihs
    obtain ⟨k₀, rfl⟩ := Ordinal.lt_omega0.mp hβ₀
    let kVec : Fin p → ℕ := fun i ↦ (Ordinal.lt_omega0.mp (hβs i)).choose
    have hkVec : ∀ i, (kVec i : Ordinal.{0}) = βs i := fun i ↦
      (Ordinal.lt_omega0.mp (hβs i)).choose_spec.symm
    let K := max k₀ (Finset.univ.sup kVec)
    refine ⟨K, Ordinal.natCast_lt_omega0 K, .comp (h₀'.mono ?_) fun i ↦ (hs' i).mono ?_⟩
    · exact (Nat.cast_le (α := Ordinal.{0})).mpr (le_max_left _ _)
    · rw [← hkVec i]
      exact (Nat.cast_le (α := Ordinal.{0})).mpr
        (le_trans (Finset.le_sup (Finset.mem_univ i)) (le_max_right _ _))
  | @prec n h₀ h₁ f _ _ hf0 hf1 ih₀ ih₁ =>
    rcases ih₀ with ⟨β₀, hβ₀, h₀'⟩
    rcases ih₁ with ⟨β₁, hβ₁, h₁'⟩
    obtain ⟨k₀, rfl⟩ := Ordinal.lt_omega0.mp hβ₀
    obtain ⟨k₁, rfl⟩ := Ordinal.lt_omega0.mp hβ₁
    let K := max (max k₀ k₁) 1
    have hK1 : 1 ≤ K := le_max_right _ _
    have h0K : InExtGrzegorczyk (K : Ordinal.{0}) h₀ :=
      h₀'.mono ((Nat.cast_le (α := Ordinal.{0})).mpr
        (le_trans (le_max_left _ _) (le_max_left _ _)))
    have h1K : InExtGrzegorczyk (K : Ordinal.{0}) h₁ :=
      h₁'.mono ((Nat.cast_le (α := Ordinal.{0})).mpr
        (le_trans (le_max_right _ _) (le_max_left _ _)))
    obtain ⟨r₀, c₀, hr₀⟩ := inExtGrzegorczyk_nat_le_iterate h0K
    obtain ⟨r₁, c₁, hr₁⟩ := inExtGrzegorczyk_nat_le_iterate h1K
    have hK_eq : max K 1 = K := max_eq_left hK1
    rw [hK_eq] at hr₀ hr₁
    have hstep : ∀ (y : ℕ) (xs : Fin n → ℕ),
        f (Fin.cons y xs) ≤
          (fastGrowingHierarchy K)^[r₀ + y * (r₁ + c₁)]
            (max y (Finset.univ.sup xs) + c₀) := by
      intro y
      induction y with
      | zero =>
        intro xs
        rw [hf0 xs, Nat.zero_mul, Nat.add_zero]
        have h := (hr₀ xs).1
        have hle : Finset.univ.sup xs + c₀ ≤ max 0 (Finset.univ.sup xs) + c₀ := by omega
        exact h.trans (fastGrowingHierarchy_iterate_mono r₀ hle)
      | succ y ih =>
        intro xs
        rw [hf1 y xs]
        let M := max (y + 1) (Finset.univ.sup xs)
        let Ny := r₀ + y * (r₁ + c₁)
        have hfy : f (Fin.cons y xs) ≤ (fastGrowingHierarchy K)^[Ny] (M + c₀) := by
          have hle : max y (Finset.univ.sup xs) + c₀ ≤ M + c₀ := by
            dsimp [M]; omega
          exact (ih xs).trans (fastGrowingHierarchy_iterate_mono Ny hle)
        have hMy : max y (Finset.univ.sup xs) ≤ (fastGrowingHierarchy K)^[Ny] (M + c₀) := by
          have hadd := add_le_fastGrowingHierarchy_iterate K Ny (M + c₀)
          dsimp [M] at hadd ⊢; omega
        have hsup_arg : Finset.univ.sup
            (Fin.cons y (Fin.snoc xs (f (Fin.cons y xs)))) ≤
            (fastGrowingHierarchy K)^[Ny] (M + c₀) := by
          refine Finset.sup_le fun i _ ↦ ?_
          refine Fin.cases ?_ (fun j ↦ ?_) i
          · simp only [Fin.cons_zero]; exact le_trans (le_max_left _ _) hMy
          · refine Fin.lastCases ?_ (fun j' ↦ ?_) j
            · simp only [Fin.succ_last, Fin.cons_last, Fin.snoc_last]; exact hfy
            · simp only [Fin.cons_succ, Fin.snoc_castSucc]
              have hj := Finset.le_sup (f := xs) (Finset.mem_univ j')
              exact hj.trans ((le_max_right y _).trans hMy)
        have harg_c1 : Finset.univ.sup
            (Fin.cons y (Fin.snoc xs (f (Fin.cons y xs)))) + c₁ ≤
            (fastGrowingHierarchy K)^[Ny + c₁] (M + c₀) := by
          have h1 := Nat.add_le_add_right hsup_arg c₁
          have h2 := add_le_fastGrowingHierarchy_iterate K c₁
            ((fastGrowingHierarchy K)^[Ny] (M + c₀))
          rw [← Function.iterate_add_apply, Nat.add_comm c₁ Ny] at h2
          exact h1.trans h2
        have hmain := (hr₁ (Fin.cons y (Fin.snoc xs (f (Fin.cons y xs))))).1.trans
          (fastGrowingHierarchy_iterate_mono r₁ harg_c1)
        rw [← Function.iterate_add_apply] at hmain
        have hidx : r₁ + (Ny + c₁) = r₀ + (y + 1) * (r₁ + c₁) := by
          dsimp [Ny]; ring
        rwa [hidx] at hmain
    let g : (Fin 1 → ℕ) → ℕ :=
      fun w ↦ fastGrowingHierarchy ((K + 1 : ℕ) : Ordinal.{0})
        ((r₁ + c₁ + 1) * w 0 + (r₀ + c₀))
    have hg : InExtGrzegorczyk ((K + 1 : ℕ) : Ordinal.{0}) g :=
      .comp (.fgh le_rfl) (fun _ ↦ inExtGrzegorczyk_linear (K + 1) (r₁ + c₁ + 1) (r₀ + c₀))
    have hbound : ∀ v : Fin (n + 1) → ℕ, f v ≤ g (fun _ ↦ Finset.univ.sup v) := by
      intro v
      have hv : v = Fin.cons (v 0) (Fin.tail v) := (Fin.cons_self_tail v).symm
      rw [hv]
      let z := Finset.univ.sup (Fin.cons (v 0) (Fin.tail v))
      have hz0 : v 0 ≤ z := Finset.le_sup (f := Fin.cons (v 0) (Fin.tail v)) (Finset.mem_univ 0)
      have hzmax : max (v 0) (Finset.univ.sup (Fin.tail v)) ≤ z := by
        refine max_le hz0 (Finset.sup_le fun j _ ↦ ?_)
        have hj : (Fin.tail v) j = Fin.cons (v 0) (Fin.tail v) j.succ := by simp
        rw [hj]
        exact Finset.le_sup (Finset.mem_univ j.succ)
      have h1 := (hstep (v 0) (Fin.tail v)).trans
        (fastGrowingHierarchy_iterate_mono (r₀ + v 0 * (r₁ + c₁))
          (Nat.add_le_add_right hzmax c₀))
      have h2 := h1.trans (fastGrowingHierarchy_iterate_le_of_le
        (Nat.add_le_add_left (Nat.mul_le_mul_right _ hz0) r₀) (z + c₀))
      have h3 := h2.trans (fastGrowingHierarchy_iterate_add_le K (r₀ + z * (r₁ + c₁)) z c₀)
      have hidx : z + (r₀ + z * (r₁ + c₁)) + c₀ = (r₁ + c₁ + 1) * z + (r₀ + c₀) := by ring
      rw [hidx] at h3
      simpa [g, z, Nat.cast_add, Nat.cast_one] using h3
    refine ⟨K + 1, Ordinal.natCast_lt_omega0 (K + 1),
      .limRec (h0K.mono ?_) (h1K.mono ?_) hg hf0 hf1 hbound⟩
    · exact (Nat.cast_le (α := Ordinal.{0})).mpr (Nat.le_succ K)
    · exact (Nat.cast_le (α := Ordinal.{0})).mpr (Nat.le_succ K)

/-- Equivalence of $\mathscr{F}_{<\omega}$ and $\mathscr{P}\mathscr{R}$ at every arity `m`. -/
theorem inExtGrzegorczykLt_omega_iff_multivariatePrimrec {m : ℕ}
    {f : (Fin m → ℕ) → ℕ} :
    InExtGrzegorczykLt ω f ↔ MultivariatePrimrec f := by
  constructor
  · intro hf
    rw [inExtGrzegorczykLt_iff] at hf
    rcases hf with ⟨β, hβ, hf⟩
    obtain ⟨k, rfl⟩ := Ordinal.lt_omega0.mp hβ
    have hgen : ∀ {α : Ordinal.{0}} {m' : ℕ} {g : (Fin m' → ℕ) → ℕ},
        InExtGrzegorczyk α g → α ≤ (k : Ordinal.{0}) → MultivariatePrimrec g := by
      intro α m' g hg hα
      induction hg with
      | zero => exact .zero
      | add => exact multivariatePrimrec_add
      | proj i => exact .proj i
      | @fgh β' hβ' =>
        have hβk : β' ≤ (k : Ordinal.{0}) := hβ'.trans hα
        obtain ⟨j, rfl⟩ := Ordinal.lt_omega0.mp (hβk.trans_lt (Ordinal.natCast_lt_omega0 k))
        exact multivariatePrimrec_fgh j
      | comp _ _ ih₀ ihs => exact .comp ih₀ ihs
      | limRec _ _ _ hf0 hf1 _ ih₀ ih₁ _ => exact .prec ih₀ ih₁ hf0 hf1
    exact hgen hf le_rfl
  · exact multivariatePrimrec_subset_inExtGrzegorczykLt

/-! ### Equivalence with Cantor-Paired Unary Primitive Recursion (`Nat.Primrec` / `Primrec`) -/

private def encTuple : ∀ m : ℕ, (Fin m → ℕ) → ℕ
  | 0, _ => 0
  | _ + 1, v => Nat.pair (v 0) (encTuple _ (Fin.tail v))

private lemma natPrimrec_snoc (n : ℕ) :
    ∃ snoc : ℕ → ℕ, Nat.Primrec snoc ∧
      ∀ (x : Fin n → ℕ) (w : ℕ),
        snoc (Nat.pair (encTuple n x) w) = encTuple (n + 1) (Fin.snoc (α := fun _ ↦ ℕ) x w) := by
  induction n with
  | zero =>
    refine ⟨fun q ↦ Nat.pair (Nat.unpair q).2 0, .pair .right .zero, fun x w ↦ ?_⟩
    simp [encTuple, Nat.unpair_pair, Fin.snoc]
  | succ n ih =>
    obtain ⟨snoc, hsnoc, hspec⟩ := ih
    let f : ℕ → ℕ := fun q ↦
      Nat.pair (Nat.unpair (Nat.unpair q).1).1
        (snoc (Nat.pair (Nat.unpair (Nat.unpair q).1).2 (Nat.unpair q).2))
    refine ⟨f, .pair (.comp .left .left)
      (.comp hsnoc (.pair (.comp .right .left) .right)), fun x w ↦ ?_⟩
    have htail : Fin.tail (Fin.snoc (α := fun _ ↦ ℕ) x w) =
        Fin.snoc (α := fun _ ↦ ℕ) (Fin.tail x) w := by
      funext i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · change Fin.snoc (α := fun _ ↦ ℕ) x w (Fin.last (n + 1)) =
          Fin.snoc (α := fun _ ↦ ℕ) (Fin.tail x) w (Fin.last n)
        simp only [Fin.snoc_last]
      · simp only [Fin.tail, Fin.snoc_castSucc]
        rw [show j.castSucc.succ = j.succ.castSucc from rfl, Fin.snoc_castSucc]
    have h0 : Fin.snoc (α := fun _ ↦ ℕ) x w 0 = x 0 := by simp [Fin.snoc]
    simp only [f, encTuple, Nat.unpair_pair, h0, htail, hspec]

private lemma natPrimrec_simulates_multivariatePrimrec {m : ℕ} {f : (Fin m → ℕ) → ℕ}
    (hf : MultivariatePrimrec f) :
    ∃ f_u : ℕ → ℕ, Nat.Primrec f_u ∧ ∀ v : Fin m → ℕ, f_u (encTuple m v) = f v := by
  induction hf with
  | zero =>
    exact ⟨fun _ ↦ 0, .zero, fun _ ↦ rfl⟩
  | succ =>
    exact ⟨fun q ↦ (Nat.unpair q).1 + 1, .comp .succ .left, fun v ↦ by
      simp [encTuple, Nat.unpair_pair]⟩
  | @proj m' i =>
    have hgen : ∀ (m' : ℕ) (i : Fin m'),
        ∃ p_u : ℕ → ℕ, Nat.Primrec p_u ∧ ∀ v : Fin m' → ℕ, p_u (encTuple m' v) = v i := by
      intro m'
      induction m' with
      | zero => intro i; exact i.elim0
      | succ m' ih =>
        intro i
        refine Fin.cases ?_ (fun j ↦ ?_) i
        · exact ⟨fun q ↦ (Nat.unpair q).1, .left, fun v ↦ by simp [encTuple, Nat.unpair_pair]⟩
        · obtain ⟨pj, hpj, hspec⟩ := ih j
          exact ⟨fun q ↦ pj (Nat.unpair q).2, .comp hpj .right, fun v ↦ by
            simpa [encTuple, Nat.unpair_pair, Fin.tail] using hspec (Fin.tail v)⟩
    exact hgen m' i
  | @comp p m' h₀ hs _ _ ih₀ ihs =>
    obtain ⟨h₀_u, hh₀_u, hh₀_spec⟩ := ih₀
    choose hs_u hhs_u hhs_spec using ihs
    have hpack : ∀ (k : ℕ) (g : Fin k → ℕ → ℕ),
        (∀ i : Fin k, Nat.Primrec (g i)) →
        ∃ pk : ℕ → ℕ, Nat.Primrec pk ∧
          ∀ q : ℕ, pk q = encTuple k (fun i ↦ g i q) := by
      intro k
      induction k with
      | zero =>
        intro _ _; exact ⟨fun _ ↦ 0, .zero, fun _ ↦ rfl⟩
      | succ k ihk =>
        intro g hg
        obtain ⟨pk, hpk, hpk_spec⟩ := ihk (fun i ↦ g i.succ) (fun i ↦ hg i.succ)
        refine ⟨fun q ↦ Nat.pair (g 0 q) (pk q), .pair (hg 0) hpk, fun q ↦ ?_⟩
        simp [encTuple, hpk_spec q]
        rfl
    obtain ⟨pk, hpk, hpk_spec⟩ := hpack p hs_u hhs_u
    refine ⟨fun q ↦ h₀_u (pk q), .comp hh₀_u hpk, fun v ↦ ?_⟩
    dsimp only []
    rw [hpk_spec]
    have hvec : (fun i ↦ hs_u i (encTuple m' v)) = fun i ↦ hs i v := by
      funext i; exact hhs_spec i v
    rw [hvec, hh₀_spec]
  | @prec n h₀ h₁ f _ _ hf0 hf1 ih₀ ih₁ =>
    obtain ⟨h₀_u, hh₀_u, hh₀_spec⟩ := ih₀
    obtain ⟨h₁_u, hh₁_u, hh₁_spec⟩ := ih₁
    obtain ⟨snoc, hsnoc, hsnoc_spec⟩ := natPrimrec_snoc n
    let g_u : ℕ → ℕ := fun u ↦
      h₁_u (Nat.pair (Nat.unpair (Nat.unpair u).2).1
        (snoc (Nat.pair (Nat.unpair u).1 (Nat.unpair (Nat.unpair u).2).2)))
    have hg_u : Nat.Primrec g_u :=
      .comp hh₁_u (.pair (.comp .left .right) (.comp hsnoc (.pair .left (.comp .right .right))))
    let rec_u : ℕ → ℕ :=
      Nat.unpaired fun z y ↦ Nat.rec (h₀_u z) (fun j IH ↦ g_u (Nat.pair z (Nat.pair j IH))) y
    have hrec_u : Nat.Primrec rec_u := .prec hh₀_u hg_u
    let swap : ℕ → ℕ := fun q ↦ Nat.pair (Nat.unpair q).2 (Nat.unpair q).1
    have hswap : Nat.Primrec swap := .pair .right .left
    refine ⟨fun q ↦ rec_u (swap q), .comp hrec_u hswap, fun v ↦ ?_⟩
    have hv : v = Fin.cons (v 0) (Fin.tail v) := (Fin.cons_self_tail v).symm
    rw [hv]
    have hrec_eq : ∀ (y : ℕ) (xs : Fin n → ℕ),
        rec_u (swap (encTuple (n + 1) (Fin.cons y xs))) = f (Fin.cons y xs) := by
      intro y xs
      induction y with
      | zero =>
        have hsw : swap (encTuple (n + 1) (Fin.cons 0 xs)) = Nat.pair (encTuple n xs) 0 := by
          simp [swap, encTuple, Nat.unpair_pair]
        rw [hsw]
        simp [rec_u, Nat.unpaired, Nat.unpair_pair, hf0, hh₀_spec]
      | succ y ih =>
        have hsw : swap (encTuple (n + 1) (Fin.cons (y + 1) xs)) =
            Nat.pair (encTuple n xs) (y + 1) := by
          simp [swap, encTuple, Nat.unpair_pair]
        rw [hsw]
        simp only [rec_u, Nat.unpaired, Nat.unpair_pair]
        rw [hf1 y xs]
        have hsw_y : swap (encTuple (n + 1) (Fin.cons y xs)) = Nat.pair (encTuple n xs) y := by
          simp [swap, encTuple, Nat.unpair_pair]
        have ihy : Nat.rec (h₀_u (encTuple n xs))
            (fun j IH ↦ g_u (Nat.pair (encTuple n xs) (Nat.pair j IH))) y = f (Fin.cons y xs) := by
          simpa [rec_u, Nat.unpaired, Nat.unpair_pair, hsw_y] using ih
        rw [ihy]
        simp only [g_u, Nat.unpair_pair, hsnoc_spec]
        have harg : encTuple (n + 2)
            (Fin.cons y (Fin.snoc (α := fun _ ↦ ℕ) xs (f (Fin.cons y xs)))) =
            Nat.pair y (encTuple (n + 1) (Fin.snoc (α := fun _ ↦ ℕ) xs (f (Fin.cons y xs)))) := by
          simp [encTuple]
        rw [← harg, hh₁_spec]
    exact hrec_eq (v 0) (Fin.tail v)

private lemma natPrimrec_id : Nat.Primrec (fun x : ℕ ↦ x) := by
  have heq : (fun x : ℕ ↦ x) = fun x ↦ Nat.pair (Nat.unpair x).1 (Nat.unpair x).2 := by
    funext x; exact (Nat.pair_unpair x).symm
  rw [heq]
  exact .pair .left .right

private lemma multivariatePrimrec_pred :
    MultivariatePrimrec (fun v : Fin 1 → ℕ ↦ v 0 - 1) :=
  .prec (n := 0) .zero (.proj (0 : Fin 2)) (fun _ ↦ by simp) (fun _ _ ↦ by simp)

private lemma multivariatePrimrec_sub :
    MultivariatePrimrec (fun v : Fin 2 → ℕ ↦ v 1 - v 0) := by
  refine .prec (.proj (0 : Fin 1))
    (multivariatePrimrec_pred.comp₁ (.proj (2 : Fin 3)))
    (fun xs ↦ by simp)
    (fun y xs ↦ by
      simp only [Fin.cons_zero, fin_cons_one]
      change xs 0 - (y + 1) =
        (Fin.cons y (Fin.snoc (α := fun _ ↦ ℕ) xs (xs 0 - y)) : Fin 3 → ℕ) (Fin.last 2) - 1
      rw [fin_cons_snoc_last (n := 1) y xs (xs 0 - y)]
      omega)

private lemma multivariatePrimrec_sub_rev :
    MultivariatePrimrec (fun v : Fin 2 → ℕ ↦ v 0 - v 1) :=
  multivariatePrimrec_sub.comp₂ (.proj 1) (.proj 0) |>.of_eq fun _ ↦ rfl

private lemma multivariatePrimrec_mul :
    MultivariatePrimrec (fun v : Fin 2 → ℕ ↦ v 0 * v 1) := by
  refine .prec .zero
    (multivariatePrimrec_add.comp₂ (.proj (1 : Fin 3)) (.proj (2 : Fin 3)))
    (fun xs ↦ by simp)
    (fun y xs ↦ by
      simp only [Fin.cons_zero, fin_cons_one, Nat.succ_mul]
      change y * xs 0 + xs 0 =
        (Fin.cons y (Fin.snoc (α := fun _ ↦ ℕ) xs (y * xs 0)) : Fin 3 → ℕ) 1 +
          (Fin.cons y (Fin.snoc (α := fun _ ↦ ℕ) xs (y * xs 0)) : Fin 3 → ℕ) (Fin.last 2)
      rw [fin_cons_snoc_one (n := 0) y xs (y * xs 0),
        fin_cons_snoc_last (n := 1) y xs (y * xs 0)]
      omega)

private lemma multivariatePrimrec_const {m : ℕ} (c : ℕ) :
    MultivariatePrimrec (fun _ : Fin m → ℕ ↦ c) := by
  induction c with
  | zero => exact .zero
  | succ c ih => exact MultivariatePrimrec.succ.comp₁ ih

private lemma multivariatePrimrec_sg :
    MultivariatePrimrec (fun v : Fin 1 → ℕ ↦ if 0 < v 0 then 1 else 0) := by
  have h1 : MultivariatePrimrec (fun v : Fin 1 → ℕ ↦ 1 - v 0) :=
    multivariatePrimrec_sub_rev.comp₂ (multivariatePrimrec_const 1) (.proj 0)
  have h2 : MultivariatePrimrec (fun v : Fin 1 → ℕ ↦ 1 - (1 - v 0)) :=
    multivariatePrimrec_sub_rev.comp₂ (multivariatePrimrec_const 1) h1
  refine h2.of_eq fun v ↦ ?_
  cases v 0 <;> simp

private lemma multivariatePrimrec_lt_ind :
    MultivariatePrimrec (fun v : Fin 2 → ℕ ↦ if v 0 < v 1 then 1 else 0) := by
  have h1 : MultivariatePrimrec (fun v : Fin 2 → ℕ ↦ if 0 < (v 1 - v 0) then 1 else 0) :=
    multivariatePrimrec_sg.comp₁ multivariatePrimrec_sub
  refine h1.of_eq fun v ↦ ?_
  split_ifs with h1' h2' <;> omega

private lemma multivariatePrimrec_le_ind :
    MultivariatePrimrec (fun v : Fin 2 → ℕ ↦ if v 0 ≤ v 1 then 1 else 0) := by
  have h1 : MultivariatePrimrec (fun v : Fin 2 → ℕ ↦ if 0 < (v 0 - v 1) then 1 else 0) :=
    multivariatePrimrec_sg.comp₁ multivariatePrimrec_sub_rev
  have h2 : MultivariatePrimrec (fun v : Fin 2 → ℕ ↦ 1 - if 0 < (v 0 - v 1) then 1 else 0) :=
    multivariatePrimrec_sub_rev.comp₂ (multivariatePrimrec_const 1) h1
  refine h2.of_eq fun v ↦ ?_
  split_ifs with h1' h2' <;> omega

private lemma multivariatePrimrec_boundedSum {n : ℕ} {g : (Fin (n + 1) → ℕ) → ℕ}
    (hg : MultivariatePrimrec g) :
    MultivariatePrimrec
      (fun v : Fin (n + 1) → ℕ ↦ ∑ i ∈ Finset.range (v 0), g (Fin.cons i (Fin.tail v))) := by
  let gStep : (Fin (n + 2) → ℕ) → ℕ :=
    fun w ↦ w (Fin.last (n + 1)) + g (Fin.cons (w 0) (fun j : Fin n ↦ w j.succ.castSucc))
  have hgStep : MultivariatePrimrec gStep := by
    refine multivariatePrimrec_add.comp₂ (.proj (Fin.last (n + 1))) ?_
    refine .comp hg fun j ↦ ?_
    refine Fin.cases (.proj 0) (fun j' ↦ .proj j'.succ.castSucc) j
  refine .prec .zero hgStep (fun xs ↦ by simp) (fun y xs ↦ ?_)
  simp only [Fin.cons_zero, Fin.tail_cons, Finset.sum_range_succ, gStep]
  rw [fin_cons_snoc_last (n := n) y xs (∑ x ∈ Finset.range y, g (Fin.cons x xs))]
  congr 1
  refine congrArg g ?_
  funext j
  refine Fin.cases (by simp) (fun j' ↦ ?_) j
  simp [Fin.snoc]

private lemma multivariatePrimrec_pair :
    MultivariatePrimrec (fun v : Fin 2 → ℕ ↦ Nat.pair (v 0) (v 1)) := by
  let p₁ : (Fin 2 → ℕ) → ℕ := fun v ↦
    (if v 0 < v 1 then 1 else 0) * (v 1 * v 1 + v 0)
  let p₂ : (Fin 2 → ℕ) → ℕ := fun v ↦
    (1 - if v 0 < v 1 then 1 else 0) * (v 0 * v 0 + v 0 + v 1)
  have hp₁ : MultivariatePrimrec p₁ :=
    multivariatePrimrec_mul.comp₂ multivariatePrimrec_lt_ind
      (multivariatePrimrec_add.comp₂
        (multivariatePrimrec_mul.comp₂ (.proj 1) (.proj 1)) (.proj 0))
  have hp₂ : MultivariatePrimrec p₂ :=
    multivariatePrimrec_mul.comp₂
      (multivariatePrimrec_sub_rev.comp₂ (multivariatePrimrec_const 1) multivariatePrimrec_lt_ind)
      (multivariatePrimrec_add.comp₂
        (multivariatePrimrec_add.comp₂
          (multivariatePrimrec_mul.comp₂ (.proj 0) (.proj 0)) (.proj 0)) (.proj 1))
  refine (multivariatePrimrec_add.comp₂ hp₁ hp₂).of_eq fun v ↦ ?_
  simp only [p₁, p₂, Nat.pair]
  split_ifs <;> simp

private lemma multivariatePrimrec_sqrt :
    MultivariatePrimrec (fun v : Fin 1 → ℕ ↦ Nat.sqrt (v 0)) := by
  have hsqrt_eq : ∀ n : ℕ,
      Nat.sqrt n = ∑ i ∈ Finset.range n, if (i + 1) * (i + 1) ≤ n then 1 else 0 := by
    intro n
    have hiff : ∀ i : ℕ, (i + 1) * (i + 1) ≤ n ↔ i < Nat.sqrt n := fun i ↦
      Nat.le_sqrt.symm.trans Nat.lt_iff_add_one_le.symm
    have hsub : Nat.sqrt n ≤ n := Nat.sqrt_le_self n
    have hfilt : (Finset.range n).filter (fun i ↦ (i + 1) * (i + 1) ≤ n) =
        Finset.range (Nat.sqrt n) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range, hiff]
      exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨h.trans_le hsub, h⟩⟩
    rw [Finset.sum_ite, Finset.sum_const_zero, Nat.add_zero, Finset.sum_const, smul_eq_mul,
      Nat.mul_one, hfilt, Finset.card_range]
  let g : (Fin 2 → ℕ) → ℕ := fun w ↦ if (w 0 + 1) * (w 0 + 1) ≤ w 1 then 1 else 0
  have hg : MultivariatePrimrec g :=
    multivariatePrimrec_le_ind.comp₂
      (multivariatePrimrec_mul.comp₂
        (MultivariatePrimrec.succ.comp₁ (.proj 0))
        (MultivariatePrimrec.succ.comp₁ (.proj 0)))
      (.proj 1)
  have hsum : MultivariatePrimrec (fun v : Fin 2 → ℕ ↦
      ∑ i ∈ Finset.range (v 0), g (Fin.cons i (Fin.tail v))) :=
    multivariatePrimrec_boundedSum hg
  refine (hsum.comp₂ (.proj 0) (.proj 0)).of_eq fun v ↦ ?_
  have hv1 : ∀ i : ℕ,
      Fin.cons i (Fin.tail (fun j : Fin 2 ↦ match j with | 0 => v 0 | 1 => v 0)) 1 = v 0 := by
    intro i; simp [Fin.tail]
  simp only [g, Fin.cons_zero, hv1]
  exact (hsqrt_eq (v 0)).symm

private lemma multivariatePrimrec_unpair_left :
    MultivariatePrimrec (fun v : Fin 1 → ℕ ↦ (Nat.unpair (v 0)).1) := by
  let rem : (Fin 1 → ℕ) → ℕ := fun v ↦ v 0 - Nat.sqrt (v 0) * Nat.sqrt (v 0)
  have hrem : MultivariatePrimrec rem :=
    multivariatePrimrec_sub_rev.comp₂ (.proj 0)
      (multivariatePrimrec_mul.comp₂ multivariatePrimrec_sqrt multivariatePrimrec_sqrt)
  let hltFn : (Fin 1 → ℕ) → ℕ := fun v ↦ if rem v < Nat.sqrt (v 0) then 1 else 0
  have hlt : MultivariatePrimrec hltFn :=
    multivariatePrimrec_lt_ind.comp₂ hrem multivariatePrimrec_sqrt
  have hcomb : MultivariatePrimrec (fun v : Fin 1 → ℕ ↦
      hltFn v * rem v + (1 - hltFn v) * Nat.sqrt (v 0)) :=
    multivariatePrimrec_add.comp₂
      (multivariatePrimrec_mul.comp₂ hlt hrem)
      (multivariatePrimrec_mul.comp₂
        (multivariatePrimrec_sub_rev.comp₂ (multivariatePrimrec_const 1) hlt)
        multivariatePrimrec_sqrt)
  refine hcomb.of_eq fun v ↦ ?_
  simp only [hltFn, rem, Nat.unpair]
  split_ifs <;> simp

private lemma multivariatePrimrec_unpair_right :
    MultivariatePrimrec (fun v : Fin 1 → ℕ ↦ (Nat.unpair (v 0)).2) := by
  let rem : (Fin 1 → ℕ) → ℕ := fun v ↦ v 0 - Nat.sqrt (v 0) * Nat.sqrt (v 0)
  have hrem : MultivariatePrimrec rem :=
    multivariatePrimrec_sub_rev.comp₂ (.proj 0)
      (multivariatePrimrec_mul.comp₂ multivariatePrimrec_sqrt multivariatePrimrec_sqrt)
  let rem2 : (Fin 1 → ℕ) → ℕ := fun v ↦ rem v - Nat.sqrt (v 0)
  have hrem2 : MultivariatePrimrec rem2 :=
    multivariatePrimrec_sub_rev.comp₂ hrem multivariatePrimrec_sqrt
  let hltFn : (Fin 1 → ℕ) → ℕ := fun v ↦ if rem v < Nat.sqrt (v 0) then 1 else 0
  have hlt : MultivariatePrimrec hltFn :=
    multivariatePrimrec_lt_ind.comp₂ hrem multivariatePrimrec_sqrt
  have hcomb : MultivariatePrimrec (fun v : Fin 1 → ℕ ↦
      hltFn v * Nat.sqrt (v 0) + (1 - hltFn v) * rem2 v) :=
    multivariatePrimrec_add.comp₂
      (multivariatePrimrec_mul.comp₂ hlt multivariatePrimrec_sqrt)
      (multivariatePrimrec_mul.comp₂
        (multivariatePrimrec_sub_rev.comp₂ (multivariatePrimrec_const 1) hlt) hrem2)
  refine hcomb.of_eq fun v ↦ ?_
  simp only [hltFn, rem, rem2, Nat.unpair]
  split_ifs <;> simp

private lemma multivariatePrimrec_of_natPrimrec {h : ℕ → ℕ} (hh : Nat.Primrec h) :
    MultivariatePrimrec (fun v : Fin 1 → ℕ ↦ h (v 0)) := by
  induction hh with
  | zero => exact .zero
  | succ => exact .succ
  | left => exact multivariatePrimrec_unpair_left
  | right => exact multivariatePrimrec_unpair_right
  | pair _ _ ihf ihg => exact multivariatePrimrec_pair.comp₂ ihf ihg
  | comp _ _ ihf ihg => exact ihf.comp₁ ihg
  | @prec f g _ _ ihf ihg =>
    let R : (Fin 2 → ℕ) → ℕ :=
      fun w ↦ Nat.rec (f (w 1)) (fun y IH ↦ g (Nat.pair (w 1) (Nat.pair y IH))) (w 0)
    have hstep : MultivariatePrimrec (fun w : Fin 3 → ℕ ↦
        g (Nat.pair (w 1) (Nat.pair (w 0) (w 2)))) :=
      ihg.comp₁ (multivariatePrimrec_pair.comp₂ (.proj 1)
        (multivariatePrimrec_pair.comp₂ (.proj 0) (.proj 2)))
    have hR : MultivariatePrimrec R := by
      refine .prec ihf hstep (fun xs ↦ by simp [R]) (fun y xs ↦ ?_)
      simp only [R, Fin.cons_zero, fin_cons_one]
      let ih : ℕ := Nat.rec (f (xs 0)) (fun j IH ↦ g (Nat.pair (xs 0) (Nat.pair j IH))) y
      change g (Nat.pair (xs 0) (Nat.pair y ih)) =
        g (Nat.pair
          ((Fin.cons y (Fin.snoc (α := fun _ ↦ ℕ) xs ih) : Fin 3 → ℕ) 1)
          (Nat.pair y
            ((Fin.cons y (Fin.snoc (α := fun _ ↦ ℕ) xs ih) : Fin 3 → ℕ) (Fin.last 2))))
      rw [fin_cons_snoc_one (n := 0) y xs ih, fin_cons_snoc_last (n := 1) y xs ih]
    refine (hR.comp₂ multivariatePrimrec_unpair_right multivariatePrimrec_unpair_left).of_eq
      fun v ↦ ?_
    simp [R, Nat.unpaired]

/-- Equivalence of unary $\mathscr{F}_{<\omega}$ and `Nat.Primrec`. -/
theorem inExtGrzegorczykLt_omega_unary_iff_natPrimrec (h : ℕ → ℕ) :
    InExtGrzegorczykLt ω (fun v : Fin 1 → ℕ ↦ h (v 0)) ↔ Nat.Primrec h := by
  rw [inExtGrzegorczykLt_omega_iff_multivariatePrimrec]
  constructor
  · intro hh
    obtain ⟨hu, hhu, hspec⟩ := natPrimrec_simulates_multivariatePrimrec hh
    have heq : h = fun x ↦ hu (Nat.pair x 0) := by
      funext x
      exact (hspec (fun _ ↦ x)).symm
    rw [heq]
    exact .comp hhu (.pair natPrimrec_id .zero)
  · exact multivariatePrimrec_of_natPrimrec

/-- Equivalence of unary $\mathscr{F}_{<\omega}$ and Mathlib's `Primrec`. -/
theorem inExtGrzegorczykLt_omega_unary_iff_primrec (h : ℕ → ℕ) :
    InExtGrzegorczykLt ω (fun v : Fin 1 → ℕ ↦ h (v 0)) ↔ Primrec h :=
  (inExtGrzegorczykLt_omega_unary_iff_natPrimrec h).trans Primrec.nat_iff.symm

/-! ### Diagonal Level Identity $F_\omega(x) = F_{x+1}(x)$ and Stack Evaluator -/

/-- The $\omega$-th level of the fast-growing hierarchy satisfies $F_\omega(x) = F_{x+1}(x)$. -/
theorem fastGrowingHierarchy_omega (x : ℕ) :
    fastGrowingHierarchy ω x = fastGrowingHierarchy ((x + 1 : ℕ) : Ordinal.{0}) x := by
  rw [fastGrowingHierarchy_limit Ordinal.isSuccLimit_omega0 (Ordinal.omega0_lt_epsilon 0) x,
    schmitzFundSeq_omega]

/-- Evaluation functional $\Phi : \mathrm{List}(\mathbb{N}) \times \mathbb{N} \to \mathbb{N}$
defined by $\Phi([], v) = v$ and $\Phi(m :: s, v) = \Phi(s, F_m(v))$. -/
noncomputable def evalStack : List ℕ → ℕ → ℕ
  | [], v => v
  | m :: s, v => evalStack s (fastGrowingHierarchy m v)

@[simp]
lemma evalStack_nil (v : ℕ) : evalStack [] v = v := by
  rw [evalStack]

@[simp]
lemma evalStack_cons (m : ℕ) (s : List ℕ) (v : ℕ) :
    evalStack (m :: s) v = evalStack s (fastGrowingHierarchy m v) := by
  rw [evalStack]

private noncomputable def stackOrdinal : List ℕ → Ordinal.{0}
  | [] => 0
  | m :: s => stackOrdinal s + ω ^ (m : Ordinal.{0})

private lemma stackOrdinal_replicate_append (r k : ℕ) (s : List ℕ) :
    stackOrdinal (List.replicate r k ++ s) =
      stackOrdinal s + ω ^ (k : Ordinal.{0}) * (r : Ordinal.{0}) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [List.replicate_succ, List.cons_append, stackOrdinal, ih, add_assoc]
    congr 1
    rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one]

private lemma stackOrdinal_zero_decrease (s : List ℕ) :
    stackOrdinal s < stackOrdinal (0 :: s) := by
  simp only [stackOrdinal, Nat.cast_zero, Ordinal.opow_zero]
  exact Order.lt_succ (stackOrdinal s)

private lemma stackOrdinal_succ_decrease (j v : ℕ) (s : List ℕ) :
    stackOrdinal (List.replicate (v + 1) j ++ s) < stackOrdinal ((j + 1) :: s) := by
  rw [stackOrdinal_replicate_append, stackOrdinal]
  refine (add_lt_add_iff_left (stackOrdinal s)).mpr ?_
  rw [show ((j + 1 : ℕ) : Ordinal.{0}) = (j : Ordinal.{0}) + 1 from by
        rw [Nat.cast_add, Nat.cast_one],
    Ordinal.opow_add_one]
  exact mul_lt_mul_of_pos_left (Ordinal.natCast_lt_omega0 (v + 1))
    (Ordinal.opow_pos (j : Ordinal.{0}) Ordinal.omega0_pos)

/-- Evaluator step counter $S_{\mathrm{eval}} : \mathrm{List}(\mathbb{N}) \times \mathbb{N} \to
\mathbb{N}$, counting the reduction steps of the stack evaluator for finite fast-growing levels. -/
noncomputable def evalStackSteps : List ℕ → ℕ → ℕ
  | [], _ => 0
  | 0 :: s, v => 1 + evalStackSteps s (v + 1)
  | (j + 1) :: s, v => 1 + evalStackSteps (List.replicate (v + 1) j ++ s) v
termination_by s _ => stackOrdinal s
decreasing_by
  · exact stackOrdinal_zero_decrease s
  · exact stackOrdinal_succ_decrease j v s

@[simp]
lemma evalStackSteps_nil (v : ℕ) : evalStackSteps [] v = 0 := by
  rw [evalStackSteps]

lemma evalStackSteps_zero_cons (s : List ℕ) (v : ℕ) :
    evalStackSteps (0 :: s) v = 1 + evalStackSteps s (v + 1) := by
  rw [evalStackSteps]

lemma evalStackSteps_succ_cons (j : ℕ) (s : List ℕ) (v : ℕ) :
    evalStackSteps ((j + 1) :: s) v = 1 + evalStackSteps (List.replicate (v + 1) j ++ s) v := by
  rw [evalStackSteps]

/-- Replicated prefix evaluation:
$\Phi(\mathrm{replicate}(r, k) ++ s, v) = \Phi(s, F_k^{[r]}(v))$. -/
theorem evalStack_replicate_append (r k : ℕ) (s : List ℕ) (v : ℕ) :
    evalStack (List.replicate r k ++ s) v =
      evalStack s ((fastGrowingHierarchy (k : Ordinal.{0}))^[r] v) := by
  induction r generalizing v with
  | zero => simp
  | succ r ih =>
    rw [List.replicate_succ, List.cons_append, evalStack_cons, ih, Function.iterate_succ_apply]

/-- Zero-step invariance of $\Phi$: $\Phi(0 :: s, v) = \Phi(s, v + 1)$. -/
theorem evalStack_zero_cons (s : List ℕ) (v : ℕ) :
    evalStack (0 :: s) v = evalStack s (v + 1) := by
  simp [fastGrowingHierarchy_zero]

/-- Successor-step invariance of $\Phi$:
$\Phi((j + 1) :: s, v) = \Phi(\mathrm{replicate}(v + 1, j) ++ s, v)$. -/
theorem evalStack_succ_cons (j : ℕ) (s : List ℕ) (v : ℕ) :
    evalStack ((j + 1) :: s) v = evalStack (List.replicate (v + 1) j ++ s) v := by
  rw [evalStack_replicate_append, evalStack_cons, Nat.cast_add, Nat.cast_one,
    fastGrowingHierarchy_add_one]

/-- Stack-size lower bound on $\Phi$: $v + |s| \le \Phi(s, v)$. -/
theorem add_length_le_evalStack (s : List ℕ) (v : ℕ) : v + s.length ≤ evalStack s v := by
  induction s generalizing v with
  | nil => simp
  | cons m s ih =>
    rw [evalStack_cons, List.length_cons]
    have h1 := ih (fastGrowingHierarchy m v)
    have hlt := lt_fastGrowingHierarchy
      ((Ordinal.natCast_lt_omega0 m).trans (Ordinal.omega0_lt_epsilon 0)) v
    omega

/-- Append-additivity of `evalStackSteps`:
$S_{\mathrm{eval}}(s_1 ++ s_2, v) = S_{\mathrm{eval}}(s_1, v) +
S_{\mathrm{eval}}(s_2, \Phi(s_1, v))$. -/
theorem evalStackSteps_append (s₁ s₂ : List ℕ) (v : ℕ) :
    evalStackSteps (s₁ ++ s₂) v = evalStackSteps s₁ v + evalStackSteps s₂ (evalStack s₁ v) := by
  match s₁ with
  | [] => simp
  | 0 :: s₁' =>
    rw [List.cons_append, evalStackSteps_zero_cons, evalStackSteps_zero_cons, evalStack_zero_cons,
      evalStackSteps_append s₁' s₂ (v + 1), Nat.add_assoc]
  | (j + 1) :: s₁' =>
    rw [List.cons_append, evalStackSteps_succ_cons, evalStackSteps_succ_cons,
      evalStack_succ_cons, ← List.append_assoc,
      evalStackSteps_append (List.replicate (v + 1) j ++ s₁') s₂ v, Nat.add_assoc]
termination_by stackOrdinal s₁
decreasing_by
  · exact stackOrdinal_zero_decrease s₁'
  · exact stackOrdinal_succ_decrease j v s₁'

/-- Base singleton step count: $S_{\mathrm{eval}}([0], v) = 1$. -/
@[simp]
theorem evalStackSteps_singleton_zero (v : ℕ) : evalStackSteps [0] v = 1 := by
  rw [evalStackSteps_zero_cons, evalStackSteps_nil]

private lemma evalStackSteps_replicate (r k v : ℕ) :
    evalStackSteps (List.replicate r k) v =
      ∑ i ∈ Finset.range r,
        evalStackSteps [k] ((fastGrowingHierarchy (k : Ordinal.{0}))^[i] v) := by
  induction r generalizing v with
  | zero => simp
  | succ r ih =>
    rw [List.replicate_succ, show k :: List.replicate r k = [k] ++ List.replicate r k from rfl,
      evalStackSteps_append, evalStack_cons, evalStack_nil, ih (fastGrowingHierarchy k v),
      Finset.sum_range_succ']
    simp only [Function.iterate_zero, id_eq, Function.iterate_succ_apply, Nat.add_comm]

/-- Recursive singleton step count:
$S_{\mathrm{eval}}([k + 1], v) = 1 + \sum_{i = 0}^{v} S_{\mathrm{eval}}([k], F_k^{[i]}(v))$. -/
theorem evalStackSteps_singleton_succ (k v : ℕ) :
    evalStackSteps [k + 1] v =
      1 + ∑ i ∈ Finset.range (v + 1),
        evalStackSteps [k] ((fastGrowingHierarchy (k : Ordinal.{0}))^[i] v) := by
  rw [evalStackSteps_succ_cons, List.append_nil, evalStackSteps_replicate]

/-- Exponential-level step bound: $S_{\mathrm{eval}}([k], v) \le 2^{k+1} F_k(v)$. -/
theorem evalStackSteps_singleton_le (k v : ℕ) :
    evalStackSteps [k] v ≤ 2 ^ (k + 1) * fastGrowingHierarchy k v := by
  induction k generalizing v with
  | zero =>
    rw [evalStackSteps_singleton_zero, Nat.cast_zero, fastGrowingHierarchy_zero]
    omega
  | succ k ih =>
    cases k with
    | zero =>
      rw [evalStackSteps_singleton_succ]
      simp only [evalStackSteps_singleton_zero, Finset.sum_const, Finset.card_range, smul_eq_mul,
        Nat.mul_one, Nat.zero_add, Nat.cast_one, fastGrowingHierarchy_one]
      omega
    | succ k' =>
      let k := k' + 1
      have hk1 : 1 ≤ k := Nat.succ_le_succ (Nat.zero_le k')
      rw [evalStackSteps_singleton_succ]
      have hsum_le :
          ∑ i ∈ Finset.range (v + 1),
            evalStackSteps [k] ((fastGrowingHierarchy (k : Ordinal.{0}))^[i] v) ≤
          2 ^ (k + 1) * ∑ i ∈ Finset.range (v + 1),
            (fastGrowingHierarchy (k : Ordinal.{0}))^[i + 1] v := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have h := ih ((fastGrowingHierarchy (k : Ordinal.{0}))^[i] v)
        rwa [← Function.iterate_succ_apply' (fastGrowingHierarchy (k : Ordinal.{0})) i v] at h
      have hgeom := sum_fastGrowingHierarchy_iterate_le hk1 v
      have h2pos : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ _ (by decide)
      have hFpos : 1 ≤ fastGrowingHierarchy ((k : Ordinal.{0}) + 1) v := by
        have hlt := lt_fastGrowingHierarchy
          (((Ordinal.natCast_lt_omega0 (k + 1)).trans (Ordinal.omega0_lt_epsilon 0))) v
        rw [Nat.cast_add, Nat.cast_one] at hlt
        omega
      have hmul := Nat.mul_le_mul_left (2 ^ (k + 1)) hgeom
      have hpow : 2 ^ (k + 1 + 1) * fastGrowingHierarchy ((k : Ordinal.{0}) + 1) v =
          2 ^ (k + 1) * (2 * fastGrowingHierarchy ((k : Ordinal.{0}) + 1) v) := by
        rw [pow_succ, mul_assoc]
      have hsub : 1 + 2 ^ (k + 1) * (2 * fastGrowingHierarchy ((k : Ordinal.{0}) + 1) v - 1) ≤
          2 ^ (k + 1) * (2 * fastGrowingHierarchy ((k : Ordinal.{0}) + 1) v) := by
        rw [Nat.mul_sub_left_distrib, Nat.mul_one]
        have hle : 2 ^ (k + 1) ≤
            2 ^ (k + 1) * (2 * fastGrowingHierarchy ((k : Ordinal.{0}) + 1) v) :=
          Nat.le_mul_of_pos_right _ (by omega)
        omega
      have hcast : ((k + 1 : ℕ) : Ordinal.{0}) = (k : Ordinal.{0}) + 1 := by
        rw [Nat.cast_add, Nat.cast_one]
      rw [hcast]
      calc 1 + ∑ i ∈ Finset.range (v + 1),
              evalStackSteps [k] ((fastGrowingHierarchy (k : Ordinal.{0}))^[i] v)
          ≤ 1 + 2 ^ (k + 1) * ∑ i ∈ Finset.range (v + 1),
              (fastGrowingHierarchy (k : Ordinal.{0}))^[i + 1] v :=
            Nat.add_le_add_left hsum_le 1
        _ ≤ 1 + 2 ^ (k + 1) * (2 * fastGrowingHierarchy ((k : Ordinal.{0}) + 1) v - 1) :=
            Nat.add_le_add_left hmul 1
        _ ≤ 2 ^ (k + 1) * (2 * fastGrowingHierarchy ((k : Ordinal.{0}) + 1) v) := hsub
        _ = 2 ^ (k + 1 + 1) * fastGrowingHierarchy ((k : Ordinal.{0}) + 1) v := hpow.symm

/-! ### Base-Case Non-Vacuity Witnesses -/

example : InExtGrzegorczykLt ω (fun v : Fin 1 → ℕ ↦ v 0 + 1) :=
  (inExtGrzegorczykLt_omega_unary_iff_natPrimrec Nat.succ).mpr Nat.Primrec.succ

example : fastGrowingHierarchy ω 0 = 1 := by
  simp [fastGrowingHierarchy_omega, fastGrowingHierarchy_one]

end PaperLib.Computability
